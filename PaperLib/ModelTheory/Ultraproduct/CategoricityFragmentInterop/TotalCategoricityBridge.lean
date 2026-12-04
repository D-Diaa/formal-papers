/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Stability.Categoricity.Defs
public import PaperLib.ModelTheory.Stability.Categoricity.Spectrum
public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import PaperLib.ModelTheory.Infinitary.FragmentLattice
public import PaperLib.ModelTheory.Infinitary.LanguageEquivalence
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed

import PaperLib.ModelTheory.Stability.Categoricity.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.LanguageMap

/-!
# Categoricity, Łoś–Vaught Completeness, Effective QE, Infinitary Fragments, and `ACF`

This module provides modular interoperability bridges between categoricity in power
(`Cardinal.Categorical`), total categoricity
(`PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical`),
Łoś–Vaught completeness criteria, first-order language equivalences (`FirstOrder.Language.LEquiv`),
effective quantifier elimination (`FirstOrder.Language.Theory.EffectiveQE`), the first-order
embedding `BoundedFormula.toOmega` and negation-closed fragments (`Fragment.negationClosure`) in
$\mathcal{L}_{\omega_1\omega}$, and countable models of `FirstOrder.Language.Theory.ACF p`,
all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Language-equivalence transport**: `isTotallyCategorical_categorical_onTheory_of_small`,
  `lEquiv_onTheory_model_reduct_iff`, `lEquiv_elementarilyEquivalent_reduct_iff`,
  `lEquiv_completeTheory_reduct`, `lEquiv_onTheory_isSatisfiable_iff`,
  `lEquiv_onTheory_isComplete_iff`, `lEquiv_onTheory_models_sentence_iff`,
  `lEquiv_isTotallyCategorical_elementarilyEquivalent_onTheory`,
  `lEquiv_isTotallyCategorical_isComplete_onTheory`,
  `lEquiv_realize_toOmega_onSentence_reduct_iff`.
- **Łoś–Vaught completeness and deductive closure**:
  `isTotallyCategorical_deductiveClosure_eq_completeTheory`,
  `isTotallyCategorical_realize_sentence_iff_models`,
  `categorical_deductiveClosure_eq_completeTheory`, `completeTheory_deductiveClosure_eq`,
  `isComplete_iff_isSatisfiable_forall_models_or_not`,
  `isComplete_iff_isSatisfiable_elementarilyEquivalent_lift`,
  `isComplete_iff_isSatisfiable_completeTheory_eq`, `isComplete_iff_exists_universal_model`.
- **Infinitary fragment and effective QE bridges**:
  `toOmega_mem_negationClosure_singleton`, `theory_model_realize_image_toOmega`,
  `isTotallyCategorical_realize_toOmega_iff_of_infinite_models`,
  `effectiveQE_realize_toOmega_iff_decideSentence`, `decidableRealizeToOmegaOfEffectiveQE`.
- **Algebraically closed fields**: `cardinalMk_algebraicClosure_le_aleph0`,
  `not_aleph0_categorical_ACF_of_primeField`, `not_aleph0_categorical_ACF`,
  `elementarilyEquivalent_algebraicClosure_rat_fractionRing`.
-/

open Cardinal FirstOrder FirstOrder.Language

namespace PaperLib.ModelTheory.Ultraproduct.CategoricityFragmentInterop

open PaperLib.FirstOrder.Language.Theory (IsTotallyCategorical)
open PaperLib.FirstOrder.Language.Fragment (negationClosureOperator)

universe u v u' v' w w₁ w₂

section InternalHelpers

private lemma lEquiv_reduct_inv_reduct
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L')
    (M : Type w) [s : L.Structure M] :
    @LHom.reduct L L' e.toLHom M (e.invLHom.reduct M) = s := by
  apply FirstOrder.Language.Structure.ext
  · funext n f x
    change s.funMap ((e.invLHom.comp e.toLHom).onFunction f) x = s.funMap f x
    rw [e.left_inv]
    rfl
  · funext n r x
    exact propext (by
      change s.RelMap ((e.invLHom.comp e.toLHom).onRelation r) x ↔ s.RelMap r x
      rw [e.left_inv]
      rfl)

private lemma lEquiv_reduct_to_reduct
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L')
    (M : Type w) [s : L'.Structure M] :
    @LHom.reduct L' L e.invLHom M (e.toLHom.reduct M) = s :=
  lEquiv_reduct_inv_reduct e.symm M

private lemma lEquiv_onTheory_model_invReduct
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L') (T : L.Theory)
    (M : Type w) [s : L.Structure M] (hM : M ⊨ T) :
    @Theory.Model L' M (e.invLHom.reduct M) (e.toLHom.onTheory T) := by
  let _ : L'.Structure M := e.invLHom.reduct M
  have hMod : @Theory.Model L M (e.toLHom.reduct M) T := by
    rw [lEquiv_reduct_inv_reduct e M]
    exact hM
  let _ := e.toLHom.reduct M
  have _ : e.toLHom.IsExpansionOn M := e.toLHom.isExpansionOn_reduct M
  exact (e.toLHom.onTheory_model T).mpr hMod

private lemma exists_modelType_elementarilyEquivalent
    {L : Language.{u, v}} (T : L.Theory) (M : Type w)
    [L.Structure M] [M ⊨ T] [Nonempty M] :
    ∃ P : T.ModelType.{u, v, max u v}, M ≅[L] (P : Type (max u v)) := by
  by_cases hfin : Finite M
  · let f : M ≃ ULift.{max u v, 0} (Shrink.{0} M) :=
      (equivShrink.{0} M).trans Equiv.ulift.symm
    let _ : L.Structure (ULift.{max u v, 0} (Shrink.{0} M)) := f.inducedStructure
    have iso : M ≃[L] ULift.{max u v, 0} (Shrink.{0} M) := f.inducedStructureEquiv
    have hElem : M ≅[L] ULift.{max u v, 0} (Shrink.{0} M) :=
      StrongHomClass.elementarilyEquivalent iso
    have _ : ULift.{max u v, 0} (Shrink.{0} M) ⊨ T := hElem.theory_model
    have _ : Nonempty (ULift.{max u v, 0} (Shrink.{0} M)) := hElem.nonempty
    exact ⟨Theory.ModelType.of T (ULift.{max u v, 0} (Shrink.{0} M)), hElem⟩
  · have _ : Infinite M := not_finite_iff_infinite.mp hfin
    obtain ⟨P0, hMP0, _⟩ := exists_elementarilyEquivalent_card_eq L
      M (max ℵ₀ L.card) (le_max_left _ _) (by simp)
    have _ : Nonempty P0 := hMP0.nonempty
    have _ : P0 ⊨ T := hMP0.theory_model
    exact ⟨Theory.ModelType.of T P0, hMP0⟩

end InternalHelpers

/-! ## 1. Language-Equivalence Transport of Categoricity, Completeness, and Infinitary Semantics -/

/-- Cross-universe transfer of total categoricity along a language equivalence `e : L ≃ᴸ L'`:
if `T` is totally categorical, then `e.toLHom.onTheory T` is `κ`-categorical for every infinite
cardinal `κ ≥ L'.card` (up to universe lifts) whose representative is small relative to `max u v`.
-/
public theorem isTotallyCategorical_categorical_onTheory_of_small
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L') (T : L.Theory)
    [hT : IsTotallyCategorical T] (κ : Cardinal.{w}) [Small.{max u v} κ.out]
    (hinf : ℵ₀ ≤ κ) (hcard : Cardinal.lift.{w} L'.card ≤ Cardinal.lift.{max u' v'} κ) :
    κ.Categorical (e.toLHom.onTheory T) := by
  have hcardL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ := by
    have h1 : Cardinal.lift.{max u v} (Cardinal.lift.{w} L'.card) ≤
        Cardinal.lift.{max u v} (Cardinal.lift.{max u' v'} κ) :=
      Cardinal.lift_le.mpr hcard
    rw [Cardinal.lift_lift, Cardinal.lift_lift] at h1
    have h2 : Cardinal.lift.{w} (Cardinal.lift.{max u' v'} L.card) =
        Cardinal.lift.{w} (Cardinal.lift.{max u v} L'.card) :=
      congrArg Cardinal.lift
        (PaperLib.FirstOrder.Language.LEquiv.lift_card_eq_categoricity e)
    rw [Cardinal.lift_lift, Cardinal.lift_lift] at h2
    have h3 : Cardinal.lift.{max u' v'} (Cardinal.lift.{w} L.card) ≤
        Cardinal.lift.{max u' v'} (Cardinal.lift.{max u v} κ) := by
      rw [Cardinal.lift_lift, Cardinal.lift_lift, h2]
      exact h1
    exact Cardinal.lift_le.mp h3
  have hcatT : κ.Categorical T :=
    @IsTotallyCategorical.categorical_of_small L T hT κ _ hinf hcardL
  exact PaperLib.Cardinal.Categorical.onTheory e hcatT

/-- Modelhood of the pushed-forward theory `e.toLHom.onTheory T` in an `L'`-structure `M` reduces
to modelhood of `T` in the `e.toLHom.reduct` `L`-structure on `M`. -/
public theorem lEquiv_onTheory_model_reduct_iff
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L') (T : L.Theory)
    (M : Type w) [L'.Structure M] :
    M ⊨ e.toLHom.onTheory T ↔ @Theory.Model L M (e.toLHom.reduct M) T := by
  let _ := e.toLHom.reduct M
  have _ : e.toLHom.IsExpansionOn M := e.toLHom.isExpansionOn_reduct M
  exact e.toLHom.onTheory_model T

/-- Elementary equivalence of `L'`-structures reduces along `e.toLHom.reduct` for any language
equivalence `e : L ≃ᴸ L'`. -/
public theorem lEquiv_elementarilyEquivalent_reduct_iff
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L')
    (M : Type w₁) (N : Type w₂) [L'.Structure M] [L'.Structure N] :
    M ≅[L'] N ↔
      @ElementarilyEquivalent L M N (e.toLHom.reduct M) (e.toLHom.reduct N) := by
  let _ := e.toLHom.reduct M
  let _ := e.toLHom.reduct N
  rw [Language.elementarilyEquivalent_iff, Language.elementarilyEquivalent_iff]
  refine ⟨fun h φ ↦ ?_, fun h ψ ↦ ?_⟩
  · have hM := e.toLHom.realize_onSentence M φ
    have hN := e.toLHom.realize_onSentence N φ
    exact hM.symm.trans ((h (e.toLHom.onSentence φ)).trans hN)
  · have hψ : e.toLHom.onSentence (e.invLHom.onSentence ψ) = ψ := by
      have hcomp := congrFun
        (@LHom.comp_onBoundedFormula L' L Empty 0 L' e.toLHom e.invLHom) ψ
      calc
        e.toLHom.onSentence (e.invLHom.onSentence ψ) =
            ((e.toLHom.comp e.invLHom).onBoundedFormula ψ) := hcomp.symm
        _ = ψ := by
          rw [e.right_inv, LHom.id_onBoundedFormula]
          rfl
    have hM := e.toLHom.realize_onSentence M (e.invLHom.onSentence ψ)
    have hN := e.toLHom.realize_onSentence N (e.invLHom.onSentence ψ)
    rw [hψ] at hM hN
    exact hM.trans ((h (e.invLHom.onSentence ψ)).trans hN.symm)

/-- The complete theory `L'.completeTheory M` of an `L'`-structure `M` equals the pushforward
along `e.toLHom.onTheory` of the complete theory of the `e.toLHom.reduct` `L`-structure on `M`. -/
public theorem lEquiv_completeTheory_reduct
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L')
    (M : Type w) [L'.Structure M] :
    L'.completeTheory M =
      e.toLHom.onTheory (@Language.completeTheory L M (e.toLHom.reduct M)) := by
  let _ := e.toLHom.reduct M
  ext ψ
  rw [Language.mem_completeTheory, LHom.mem_onTheory]
  constructor
  · intro hψ
    refine ⟨e.invLHom.onSentence ψ, ?_, ?_⟩
    · rw [Language.mem_completeTheory]
      have h1 := e.toLHom.realize_onSentence M (e.invLHom.onSentence ψ)
      have heq : e.toLHom.onSentence (e.invLHom.onSentence ψ) = ψ := by
        have hcomp := congrFun
          (@LHom.comp_onBoundedFormula _ _ Empty 0 _ e.toLHom e.invLHom) ψ
        calc
          e.toLHom.onSentence (e.invLHom.onSentence ψ) =
              ((e.toLHom.comp e.invLHom).onBoundedFormula ψ) := hcomp.symm
          _ = ψ := by
            rw [e.right_inv, LHom.id_onBoundedFormula]
            rfl
      rw [heq] at h1
      exact h1.mp hψ
    · have hcomp := congrFun
        (@LHom.comp_onBoundedFormula _ _ Empty 0 _ e.toLHom e.invLHom) ψ
      calc
        e.toLHom.onSentence (e.invLHom.onSentence ψ) =
            ((e.toLHom.comp e.invLHom).onBoundedFormula ψ) := hcomp.symm
        _ = ψ := by
          rw [e.right_inv, LHom.id_onBoundedFormula]
          rfl
  · rintro ⟨φ, hφ, rfl⟩
    exact (e.toLHom.realize_onSentence M φ).mpr hφ

/-- Satisfiability of a first-order theory is invariant under pushing forward along a language
equivalence `e : L ≃ᴸ L'`. -/
public theorem lEquiv_onTheory_isSatisfiable_iff
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L') (T : L.Theory) :
    (e.toLHom.onTheory T).IsSatisfiable ↔ T.IsSatisfiable := by
  refine ⟨fun ⟨M⟩ ↦ ?_, fun ⟨M⟩ ↦ ?_⟩
  · let _ := e.toLHom.reduct (M : Type (max u' v'))
    have _ : (M : Type (max u' v')) ⊨ T :=
      (lEquiv_onTheory_model_reduct_iff e T (M : Type (max u' v'))).mp M.is_model
    exact Theory.Model.isSatisfiable (M : Type (max u' v'))
  · let _ : L'.Structure (M : Type (max u v)) := e.invLHom.reduct (M : Type (max u v))
    have _ : (M : Type (max u v)) ⊨ e.toLHom.onTheory T :=
      lEquiv_onTheory_model_invReduct e T (M : Type (max u v)) M.is_model
    exact Theory.Model.isSatisfiable (M : Type (max u v))

/-- Completeness of a first-order theory is invariant under pushing forward along a language
equivalence `e : L ≃ᴸ L'` across potentially distinct language universes. -/
public theorem lEquiv_onTheory_isComplete_iff
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L') (T : L.Theory) :
    (e.toLHom.onTheory T).IsComplete ↔ T.IsComplete := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent,
    Theory.IsComplete.isComplete_iff_models_elementarily_equivalent,
    lEquiv_onTheory_isSatisfiable_iff e T]
  refine and_congr_right fun _ ↦ ⟨fun h M N ↦ ?_, fun h M N ↦ ?_⟩
  · have hPair : ∀ (P : T.ModelType.{u, v, max u v}),
        ∃ P' : (e.toLHom.onTheory T).ModelType.{u', v', max u' v'},
          @ElementarilyEquivalent L (P : Type (max u v)) (P' : Type (max u' v'))
            P.struc (e.toLHom.reduct (P' : Type (max u' v'))) := by
      intro P
      let _ : L'.Structure (P : Type (max u v)) := e.invLHom.reduct (P : Type (max u v))
      have _ : (P : Type (max u v)) ⊨ e.toLHom.onTheory T :=
        lEquiv_onTheory_model_invReduct e T (P : Type (max u v)) P.is_model
      obtain ⟨P', hPP'⟩ :=
        exists_modelType_elementarilyEquivalent (e.toLHom.onTheory T) (P : Type (max u v))
      have hRed := (lEquiv_elementarilyEquivalent_reduct_iff e
        (P : Type (max u v)) (P' : Type (max u' v'))).mp hPP'
      rw [lEquiv_reduct_inv_reduct e (P : Type (max u v))] at hRed
      exact ⟨P', hRed⟩
    obtain ⟨M', hMM'⟩ := hPair M
    obtain ⟨N', hNN'⟩ := hPair N
    let _ : L.Structure (M' : Type (max u' v')) := e.toLHom.reduct (M' : Type (max u' v'))
    let _ : L.Structure (N' : Type (max u' v')) := e.toLHom.reduct (N' : Type (max u' v'))
    have hM'N' := (lEquiv_elementarilyEquivalent_reduct_iff e
      (M' : Type (max u' v')) (N' : Type (max u' v'))).mp (h M' N')
    exact hMM'.trans (hM'N'.trans hNN'.symm)
  · have hPair : ∀ (P : (e.toLHom.onTheory T).ModelType.{u', v', max u' v'}),
        ∃ P' : T.ModelType.{u, v, max u v},
          @ElementarilyEquivalent L' (P : Type (max u' v')) (P' : Type (max u v))
            P.struc (e.invLHom.reduct (P' : Type (max u v))) := by
      intro P
      let _ : L.Structure (P : Type (max u' v')) := e.toLHom.reduct (P : Type (max u' v'))
      have _ : (P : Type (max u' v')) ⊨ T :=
        (lEquiv_onTheory_model_reduct_iff e T (P : Type (max u' v'))).mp P.is_model
      obtain ⟨P', hPP'⟩ :=
        exists_modelType_elementarilyEquivalent T (P : Type (max u' v'))
      have hRed : @ElementarilyEquivalent L' (P : Type (max u' v')) (P' : Type (max u v))
          (@LHom.reduct L' L e.invLHom (P : Type (max u' v'))
            (e.toLHom.reduct (P : Type (max u' v'))))
          (e.invLHom.reduct (P' : Type (max u v))) :=
        (lEquiv_elementarilyEquivalent_reduct_iff e.symm
          (P : Type (max u' v')) (P' : Type (max u v))).mp hPP'
      rw [lEquiv_reduct_to_reduct e (P : Type (max u' v'))] at hRed
      exact ⟨P', hRed⟩
    obtain ⟨M', hMM'⟩ := hPair M
    obtain ⟨N', hNN'⟩ := hPair N
    let _ : L'.Structure (M' : Type (max u v)) := e.invLHom.reduct (M' : Type (max u v))
    let _ : L'.Structure (N' : Type (max u v)) := e.invLHom.reduct (N' : Type (max u v))
    have hM'N' : @ElementarilyEquivalent L' (M' : Type (max u v)) (N' : Type (max u v))
        (e.invLHom.reduct (M' : Type (max u v))) (e.invLHom.reduct (N' : Type (max u v))) :=
      (lEquiv_elementarilyEquivalent_reduct_iff e.symm
        (M' : Type (max u v)) (N' : Type (max u v))).mp (h M' N')
    exact hMM'.trans (hM'N'.trans hNN'.symm)

/-- Semantic entailment commutes with translating both the theory and the sentence along a language
equivalence `e : L ≃ᴸ L'`. -/
public theorem lEquiv_onTheory_models_sentence_iff
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L') (T : L.Theory)
    (φ : L.Sentence) :
    (e.toLHom.onTheory T ⊨ᵇ e.onSentence φ) ↔ (T ⊨ᵇ φ) := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · let _ : L'.Structure (M : Type (max u v)) := e.invLHom.reduct (M : Type (max u v))
    have _ : (M : Type (max u v)) ⊨ e.toLHom.onTheory T :=
      lEquiv_onTheory_model_invReduct e T (M : Type (max u v)) M.is_model
    obtain ⟨P', hMP'⟩ :=
      exists_modelType_elementarilyEquivalent (e.toLHom.onTheory T) (M : Type (max u v))
    have hReal : (M : Type (max u v)) ⊨ e.onSentence φ :=
      (hMP'.realize_sentence (e.onSentence φ)).mpr (h P')
    rw [LEquiv.onSentence_apply] at hReal
    have hRealL : @Sentence.Realize L (M : Type (max u v))
        (@LHom.reduct L L' e.toLHom (M : Type (max u v))
          (e.invLHom.reduct (M : Type (max u v)))) φ := by
      let _ : L.Structure (M : Type (max u v)) := e.toLHom.reduct (M : Type (max u v))
      exact (e.toLHom.realize_onSentence (M : Type (max u v)) φ).mp hReal
    rwa [lEquiv_reduct_inv_reduct e (M : Type (max u v))] at hRealL
  · let _ : L.Structure (M : Type (max u' v')) := e.toLHom.reduct (M : Type (max u' v'))
    have _ : (M : Type (max u' v')) ⊨ T :=
      (lEquiv_onTheory_model_reduct_iff e T (M : Type (max u' v'))).mp M.is_model
    obtain ⟨P', hMP'⟩ :=
      exists_modelType_elementarilyEquivalent T (M : Type (max u' v'))
    have hRealT : @Sentence.Realize L (M : Type (max u' v'))
        (e.toLHom.reduct (M : Type (max u' v'))) φ :=
      (hMP'.realize_sentence φ).mpr (h P')
    rw [LEquiv.onSentence_apply]
    exact (e.toLHom.realize_onSentence (M : Type (max u' v')) φ).mpr hRealT

/-- Any two infinite models across independent universes of `e.toLHom.onTheory T`, where `T` is
totally categorical and `e : L ≃ᴸ L'`, are elementarily equivalent over `L'`. -/
public theorem lEquiv_isTotallyCategorical_elementarilyEquivalent_onTheory
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L') (T : L.Theory)
    [hT : IsTotallyCategorical T] (M : Type w₁) (N : Type w₂)
    [L'.Structure M] [L'.Structure N]
    [hM : M ⊨ e.toLHom.onTheory T] [hN : N ⊨ e.toLHom.onTheory T]
    [Infinite M] [Infinite N] :
    M ≅[L'] N := by
  let _ := e.toLHom.reduct M
  let _ := e.toLHom.reduct N
  have hM' : M ⊨ T := (lEquiv_onTheory_model_reduct_iff e T M).mp hM
  have hN' : N ⊨ T := (lEquiv_onTheory_model_reduct_iff e T N).mp hN
  have hElem : M ≅[L] N :=
    @IsTotallyCategorical.elementarilyEquivalent_of_infinite L T hT M N _ _ hM' hN' _ _
  exact (lEquiv_elementarilyEquivalent_reduct_iff e M N).mpr hElem

/-- Łoś–Vaught completeness transported across `e : L ≃ᴸ L'`: if `T` is totally categorical and
satisfiable, and `e.toLHom.onTheory T` has no finite nonempty models in `Type (max u' v')`, then
`e.toLHom.onTheory T` is complete. -/
public theorem lEquiv_isTotallyCategorical_isComplete_onTheory
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L') (T : L.Theory)
    [hT : IsTotallyCategorical T] (hSat : T.IsSatisfiable)
    (hInf : ∀ (M : Type (max u' v')) [L'.Structure M] [M ⊨ e.toLHom.onTheory T] [Nonempty M],
      Infinite M) :
    (e.toLHom.onTheory T).IsComplete := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine ⟨(lEquiv_onTheory_isSatisfiable_iff e T).mpr hSat, fun M N ↦ ?_⟩
  have _ : Infinite (M : Type (max u' v')) := hInf (M : Type (max u' v'))
  have _ : Infinite (N : Type (max u' v')) := hInf (N : Type (max u' v'))
  exact lEquiv_isTotallyCategorical_elementarilyEquivalent_onTheory e T
    (M : Type (max u' v')) (N : Type (max u' v'))

/-- Infinitary realization of the $\mathcal{L}_{\omega_1\omega}$-embedding of
`e.toLHom.onSentence φ` in an `L'`-structure `M` coincides with infinitary realization of
`φ.toOmega` in `e.toLHom.reduct M`. -/
public theorem lEquiv_realize_toOmega_onSentence_reduct_iff
    {L : Language.{u, v}} {L' : Language.{u', v'}} (e : L ≃ᴸ L')
    (M : Type w) [L'.Structure M] (φ : L.Sentence) :
    SentenceInf.Realize (e.toLHom.onSentence φ).toOmega M ↔
      @SentenceInf.Realize L ℕ φ.toOmega M (e.toLHom.reduct M) := by
  let _ := e.toLHom.reduct M
  rw [Sentence.realize_toInf, Sentence.realize_toInf]
  exact e.toLHom.realize_onSentence M φ

/-! ## 2. Łoś–Vaught Completeness, Deductive Closure, and Infinitary Fragment Bridge -/

/-- For a totally categorical theory `T` with no finite nonempty models in `Type (max u v)`, the
semantic deductive closure `{φ : L.Sentence | T ⊨ᵇ φ}` equals `L.completeTheory M` for any
nonempty model `M ⊨ T`. -/
public theorem isTotallyCategorical_deductiveClosure_eq_completeTheory
    {L : Language.{u, v}} (T : L.Theory) [hT : IsTotallyCategorical T]
    (hInf : ∀ (N : Type (max u v)) [L.Structure N] [N ⊨ T] [Nonempty N], Infinite N)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    {φ : L.Sentence | T ⊨ᵇ φ} = L.completeTheory M := by
  have hComp : T.IsComplete :=
    @IsTotallyCategorical.isComplete_of_model_of_infinite_models _ T hT M _ _ _ hInf
  exact hComp.eq_complete_theory M

/-- For a totally categorical theory `T` with no finite nonempty models in `Type (max u v)`, truth
of any sentence `φ` in any nonempty model `M ⊨ T` coincides with semantic entailment `T ⊨ᵇ φ`. -/
public theorem isTotallyCategorical_realize_sentence_iff_models
    {L : Language.{u, v}} (T : L.Theory) [hT : IsTotallyCategorical T]
    (hInf : ∀ (N : Type (max u v)) [L.Structure N] [N ⊨ T] [Nonempty N], Infinite N)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] (φ : L.Sentence) :
    M ⊨ φ ↔ T ⊨ᵇ φ := by
  have hComp : T.IsComplete :=
    @IsTotallyCategorical.isComplete_of_model_of_infinite_models _ T hT M _ _ _ hInf
  exact hComp.realize_sentence_iff φ M

/-- For a `κ`-categorical theory `T` at an infinite cardinal `κ ≥ L.card` (up to universe lift)
with no finite nonempty models in `Type (max u v)`, `{φ : L.Sentence | T ⊨ᵇ φ} = L.completeTheory M`
for every nonempty model `M ⊨ T`. -/
public theorem categorical_deductiveClosure_eq_completeTheory
    {L : Language.{u, v}} (T : L.Theory) (κ : Cardinal.{w₁})
    (hcat : κ.Categorical T) (h1 : ℵ₀ ≤ κ)
    (h2 : Cardinal.lift.{w₁} L.card ≤ Cardinal.lift.{max u v} κ)
    (hInf : ∀ (N : Type (max u v)) [L.Structure N] [N ⊨ T] [Nonempty N], Infinite N)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    {φ : L.Sentence | T ⊨ᵇ φ} = L.completeTheory M := by
  have hComp : T.IsComplete :=
    PaperLib.Cardinal.Categorical.isComplete_of_model_of_infinite_models hcat h1 h2 M hInf
  exact hComp.eq_complete_theory M

/-- The complete theory `L.completeTheory M` of any nonempty `L`-structure `M` equals its own
semantic deductive closure. -/
public theorem completeTheory_deductiveClosure_eq
    {L : Language.{u, v}} (M : Type w) [L.Structure M] [Nonempty M] :
    {φ : L.Sentence | L.completeTheory M ⊨ᵇ φ} = L.completeTheory M := by
  have hSub : L.completeTheory M ⊆ {φ : L.Sentence | L.completeTheory M ⊨ᵇ φ} :=
    fun _ hφ ↦ Theory.models_sentence_of_mem hφ
  exact Set.Subset.antisymm (fun _ hφ ↦ hφ.realize_sentence M) hSub

/-- Completeness of `T` is equivalent to satisfiability together with semantic decision of every
sentence (`T ⊨ᵇ φ ∨ T ⊨ᵇ ∼φ`). -/
public theorem isComplete_iff_isSatisfiable_forall_models_or_not
    {L : Language.{u, v}} (T : L.Theory) :
    T.IsComplete ↔ T.IsSatisfiable ∧ ∀ φ : L.Sentence, (T ⊨ᵇ φ) ∨ (T ⊨ᵇ ∼φ) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Cross-universe semantic characterization of completeness: `T` is complete if and only if `T` is
satisfiable and all nonempty models of `T` in universes `max u v w₁` and `max u v w₂` are
elementarily equivalent. -/
public theorem isComplete_iff_isSatisfiable_elementarilyEquivalent_lift
    {L : Language.{u, v}} (T : L.Theory) :
    T.IsComplete ↔
      T.IsSatisfiable ∧
        ∀ (M : Type (max u v w₁)) (N : Type (max u v w₂)) [L.Structure M] [L.Structure N]
          [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N],
          M ≅[L] N := by
  refine ⟨fun hT ↦ ⟨hT.1, fun M N _ _ _ _ _ _ ↦ hT.models_elementarily_equivalent M N⟩,
    fun ⟨hSat, hEquiv⟩ ↦ ?_⟩
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine ⟨hSat, fun M N ↦ ?_⟩
  let fM : (M : Type (max u v)) ≃ ULift.{w₁, max u v} (M : Type (max u v)) := Equiv.ulift.symm
  let fN : (N : Type (max u v)) ≃ ULift.{w₂, max u v} (N : Type (max u v)) := Equiv.ulift.symm
  let _ : L.Structure (ULift.{w₁, max u v} (M : Type (max u v))) := fM.inducedStructure
  let _ : L.Structure (ULift.{w₂, max u v} (N : Type (max u v))) := fN.inducedStructure
  have isoM : (M : Type (max u v)) ≃[L] ULift.{w₁, max u v} (M : Type (max u v)) :=
    fM.inducedStructureEquiv
  have isoN : (N : Type (max u v)) ≃[L] ULift.{w₂, max u v} (N : Type (max u v)) :=
    fN.inducedStructureEquiv
  have _ : ULift.{w₁, max u v} (M : Type (max u v)) ⊨ T :=
    (StrongHomClass.elementarilyEquivalent isoM).theory_model
  have _ : ULift.{w₂, max u v} (N : Type (max u v)) ⊨ T :=
    (StrongHomClass.elementarilyEquivalent isoN).theory_model
  exact (StrongHomClass.elementarilyEquivalent isoM).trans
    ((hEquiv (ULift.{w₁, max u v} (M : Type (max u v)))
        (ULift.{w₂, max u v} (N : Type (max u v)))).trans
      (StrongHomClass.elementarilyEquivalent isoN).symm)

/-- Complete-theory characterization of completeness: `T` is complete if and only if `T` is
satisfiable and all nonempty models of `T` in `Type (max u v)` share the same complete theory. -/
public theorem isComplete_iff_isSatisfiable_completeTheory_eq
    {L : Language.{u, v}} (T : L.Theory) :
    T.IsComplete ↔
      T.IsSatisfiable ∧
        ∀ (M : Type (max u v)) (N : Type (max u v)) [L.Structure M] [L.Structure N]
          [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N],
          L.completeTheory M = L.completeTheory N := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine and_congr_right fun _ ↦
    ⟨fun h M N _ _ _ _ _ _ ↦ h (Theory.ModelType.of T M) (Theory.ModelType.of T N),
     fun h M N ↦ h M N⟩

/-- Universal-model characterization of completeness: `T` is complete if and only if there exists a
nonempty model `M ⊨ T` in `Type (max u v)` elementarily equivalent to every nonempty model of `T` in
`Type (max u v w₁)`. -/
public theorem isComplete_iff_exists_universal_model
    {L : Language.{u, v}} (T : L.Theory) :
    T.IsComplete ↔
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M),
        M ⊨ T ∧
        ∀ (N : Type (max u v w₁)) [L.Structure N] [N ⊨ T] [Nonempty N], M ≅[L] N := by
  constructor
  · intro hT
    obtain ⟨M₀⟩ := hT.1
    exact ⟨M₀, M₀.struc, M₀.nonempty', M₀.is_model,
      fun N _ _ _ ↦ hT.models_elementarily_equivalent M₀ N⟩
  · rintro ⟨M, _, _, hMT, hAll⟩
    rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
    refine ⟨Theory.Model.isSatisfiable M, fun N₁ N₂ ↦ ?_⟩
    have liftEquiv : ∀ (N : T.ModelType.{u, v, max u v}), M ≅[L] (N : Type (max u v)) := by
      intro N
      let fN : (N : Type (max u v)) ≃ ULift.{w₁, max u v} (N : Type (max u v)) := Equiv.ulift.symm
      let _ : L.Structure (ULift.{w₁, max u v} (N : Type (max u v))) := fN.inducedStructure
      have isoN : (N : Type (max u v)) ≃[L] ULift.{w₁, max u v} (N : Type (max u v)) :=
        fN.inducedStructureEquiv
      have _ : ULift.{w₁, max u v} (N : Type (max u v)) ⊨ T :=
        (StrongHomClass.elementarilyEquivalent isoN).theory_model
      exact (hAll (ULift.{w₁, max u v} (N : Type (max u v)))).trans
        (StrongHomClass.elementarilyEquivalent isoN).symm
    exact (liftEquiv N₁).symm.trans (liftEquiv N₂)

/-- Every first-order sentence embedded via `BoundedFormula.toOmega` belongs to the negation closure
of its singleton inside `Fragment L`. -/
public theorem toOmega_mem_negationClosure_singleton
    {L : Language.{u, v}} (φ : L.Sentence) :
    (⟨0, φ.toOmega⟩ : Σ n, L.BoundedFormulaω Empty n) ∈
      Fragment.negationClosure {(⟨0, φ.toOmega⟩ : Σ n, L.BoundedFormulaω Empty n)} :=
  (negationClosureOperator L).le_closure _ (Set.mem_singleton _)

/-- Any model `M ⊨ T` satisfies every sentence in the $\mathcal{L}_{\omega_1\omega}$-image
`BoundedFormula.toOmega '' T`. -/
public theorem theory_model_realize_image_toOmega
    {L : Language.{u, v}} (T : L.Theory) (M : Type w) [L.Structure M] [M ⊨ T] :
    ∀ ψ ∈ BoundedFormula.toOmega '' T, SentenceInf.Realize ψ M := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact (Sentence.realize_toInf (φ := φ) (M := M)).mpr (Theory.realize_sentence_of_mem T hφ)

/-- For a totally categorical theory `T` with no finite nonempty models in `Type (max u v)`, any
two nonempty models `M, N ⊨ T` across arbitrary universes agree on `SentenceInf.Realize φ.toOmega`
for every first-order sentence `φ`. -/
public theorem isTotallyCategorical_realize_toOmega_iff_of_infinite_models
    {L : Language.{u, v}} (T : L.Theory) [hT : IsTotallyCategorical T]
    (hInf : ∀ (P : Type (max u v)) [L.Structure P] [P ⊨ T] [Nonempty P], Infinite P)
    (M : Type w₁) (N : Type w₂) [L.Structure M] [L.Structure N]
    [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N] (φ : L.Sentence) :
    SentenceInf.Realize φ.toOmega M ↔ SentenceInf.Realize φ.toOmega N := by
  have hComp : T.IsComplete :=
    @IsTotallyCategorical.isComplete_of_model_of_infinite_models _ T hT M _ _ _ hInf
  rw [Sentence.realize_toInf, Sentence.realize_toInf]
  exact (hComp.models_elementarily_equivalent M N).realize_sentence φ

/-! ## 3. Constructive Effective Quantifier Elimination and Infinitary Realization -/

/-- For any nonempty model `M ⊨ T` of a theory equipped with a sound `EffectiveQE` procedure `P`,
infinitary realization `SentenceInf.Realize φ.toOmega M` agrees with `P.decideSentence φ = true`. -/
public theorem effectiveQE_realize_toOmega_iff_decideSentence
    {L : Language.{u, v}} {T : L.Theory} (P : T.EffectiveQE) (hP : P.IsSound)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] (φ : L.Sentence) :
    SentenceInf.Realize φ.toOmega M ↔ P.decideSentence φ = true := by
  rw [Sentence.realize_toInf]
  exact P.realize_sentence_iff_decideSentence hP M φ

/-- Constructive decision procedure for infinitary satisfaction of first-order sentences `φ.toOmega`
in any nonempty model `M ⊨ T` equipped with a sound `EffectiveQE` procedure `P`. -/
@[instance_reducible]
public def decidableRealizeToOmegaOfEffectiveQE
    {L : Language.{u, v}} {T : L.Theory} (P : T.EffectiveQE) (hP : P.IsSound)
    (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    DecidablePred (fun φ : L.Sentence ↦ SentenceInf.Realize φ.toOmega M) :=
  fun φ ↦ decidable_of_iff (P.decideSentence φ = true)
    (effectiveQE_realize_toOmega_iff_decideSentence P hP M φ).symm

/-! ## 4. Algebraically Closed Fields: Countable Bounds and Failure of `ℵ₀`-Categoricity -/

/-- The algebraic closure of any at-most-countable field has cardinality at most `ℵ₀`. -/
public theorem cardinalMk_algebraicClosure_le_aleph0
    (R : Type u) [_root_.Field R] (hR : #R ≤ ℵ₀) :
    #(AlgebraicClosure R) ≤ ℵ₀ := by
  classical
  let K := AlgebraicClosure R
  let ePoly : Polynomial R ≃ (ℕ →₀ R) :=
    { toFun := fun p ↦ (id p : AddMonoidAlgebra R ℕ).coeff
      invFun := fun f ↦ (id (AddMonoidAlgebra.ofCoeff f) : Polynomial R)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpoly : #(Polynomial R) ≤ ℵ₀ := by
    rw [Cardinal.mk_congr ePoly, Cardinal.mk_finsupp_lift_of_infinite ℕ R, Cardinal.mk_nat,
      Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact max_le le_rfl hR
  let f : K → Σ p : Polynomial R, { x : K // x ∈ p.aroots K } := fun x ↦
    let h := Classical.indefiniteDescription _ (Algebra.IsAlgebraic.isAlgebraic (R := R) x)
    ⟨h.1, x, by
      dsimp
      have hp0 : Polynomial.map (algebraMap R K) h.1 ≠ 0 :=
        (Polynomial.map_ne_zero_iff (RingHom.injective (algebraMap R K))).mpr h.2.1
      rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, Polynomial.eval_map,
        ← Polynomial.aeval_def, h.2.2]⟩
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Sigma.mk.inj_iff] at hxy
    refine (Subtype.heq_iff_coe_eq ?_).mp hxy.2
    intro z
    rw [hxy.1]
  calc
    #K ≤ #(Σ p : Polynomial R, { x : K // x ∈ p.aroots K }) := Cardinal.mk_le_of_injective hf
    _ = Cardinal.sum fun p : Polynomial R ↦ #{ x : K // x ∈ p.aroots K } := by
      rw [← Cardinal.mk_sigma]
    _ ≤ Cardinal.sum fun _ : Polynomial R ↦ (ℵ₀ : Cardinal.{u}) := by
      refine Cardinal.sum_le_sum _ _ fun p ↦ ?_
      exact (Multiset.finite_toSet (p.aroots K)).lt_aleph0.le
    _ = #(Polynomial R) * ℵ₀ := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    _ ≤ max (max #(Polynomial R) ℵ₀) ℵ₀ := Cardinal.mul_le_max _ _
    _ = max #(Polynomial R) ℵ₀ := by rw [max_assoc, max_self]
    _ ≤ ℵ₀ := max_le hpoly le_rfl

/-- Over any at-most-countable field `k` of characteristic `p` admitting a unique ring homomorphism
`k →+* AlgebraicClosure k` (in particular any prime field), `AlgebraicClosure k` and
`AlgebraicClosure (FractionRing (Polynomial k))` are non-isomorphic countable models of
`Theory.ACF p`, refuting `ℵ₀`-categoricity. -/
public theorem not_aleph0_categorical_ACF_of_primeField
    (p : ℕ) (k : Type) [_root_.Field k] [CharP k p]
    (hk : #k ≤ ℵ₀) [Subsingleton (k →+* AlgebraicClosure k)] :
    ¬ (ℵ₀ : Cardinal.{0}).Categorical (Theory.ACF p) := by
  intro hcat
  let F := FractionRing (Polynomial k)
  let K₁ := AlgebraicClosure k
  let K₂ := AlgebraicClosure F
  have hinj_kF : Function.Injective ((algebraMap (Polynomial k) F).comp Polynomial.C) :=
    (IsFractionRing.injective (Polynomial k) F).comp Polynomial.C_injective
  have _ : CharP F p := charP_of_injective_ringHom hinj_kF p
  have _ : CharP K₂ p := inferInstance
  let _ : FirstOrder.Ring.CompatibleRing K₁ := FirstOrder.Ring.compatibleRingOfRing K₁
  let _ : FirstOrder.Ring.CompatibleRing K₂ := FirstOrder.Ring.compatibleRingOfRing K₂
  have hK₁_card : #K₁ = ℵ₀ :=
    le_antisymm (cardinalMk_algebraicClosure_le_aleph0 k hk) (Cardinal.aleph0_le_mk K₁)
  let ePoly : Polynomial k ≃ (ℕ →₀ k) :=
    { toFun := fun q ↦ (id q : AddMonoidAlgebra k ℕ).coeff
      invFun := fun f ↦ (id (AddMonoidAlgebra.ofCoeff f) : Polynomial k)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpoly_card : #(Polynomial k) ≤ ℵ₀ := by
    rw [Cardinal.mk_congr ePoly, Cardinal.mk_finsupp_of_infinite ℕ k, Cardinal.mk_nat]
    exact max_le le_rfl hk
  have hF_card : #F ≤ ℵ₀ := by
    let mkF (x : Polynomial k × nonZeroDivisors (Polynomial k)) : F := Localization.mk x.1 x.2
    refine (Cardinal.mk_le_of_surjective (f := mkF)
      fun z ↦ Localization.ind (fun y ↦ ⟨y, rfl⟩) z).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    simpa using mul_le_mul' hpoly_card
      ((Cardinal.mk_le_of_injective Subtype.val_injective).trans hpoly_card)
  have hK₂_card : #K₂ = ℵ₀ :=
    le_antisymm (cardinalMk_algebraicClosure_le_aleph0 F hF_card) (Cardinal.aleph0_le_mk K₂)
  let M₁ : (Theory.ACF p).ModelType.{0, 0, 0} := Theory.ModelType.of (Theory.ACF p) K₁
  let M₂ : (Theory.ACF p).ModelType.{0, 0, 0} := Theory.ModelType.of (Theory.ACF p) K₂
  obtain ⟨e₀⟩ := hcat M₁ M₂ hK₁_card hK₂_card
  let e : K₂ ≃+* K₁ := (FirstOrder.Ring.languageEquivEquivRingEquiv e₀).symm
  let ι : Polynomial k →+* K₂ := (algebraMap F K₂).comp (algebraMap (Polynomial k) F)
  have hhom_eq : e.toRingHom.comp (ι.comp Polynomial.C) = algebraMap k K₁ :=
    Subsingleton.elim _ _
  obtain ⟨q, hq_ne, hq_eval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) (e (ι Polynomial.X))
  have hq_t : Polynomial.eval₂ (ι.comp Polynomial.C) (ι Polynomial.X) q = ι q := by
    have h := (Polynomial.hom_eval₂ q Polynomial.C ι Polynomial.X).symm
    rwa [Polynomial.eval₂_C_X] at h
  have hmap_q : e (ι q) = 0 := by
    rw [← hq_t]
    have h1 : e (Polynomial.eval₂ (ι.comp Polynomial.C) (ι Polynomial.X) q) =
        Polynomial.eval₂ (e.toRingHom.comp (ι.comp Polynomial.C)) (e (ι Polynomial.X)) q :=
      Polynomial.hom_eval₂ q (ι.comp Polynomial.C) e.toRingHom (ι Polynomial.X)
    rw [h1, hhom_eq]
    exact hq_eval
  have hinj_ι : Function.Injective ι :=
    (RingHom.injective (algebraMap F K₂)).comp (IsFractionRing.injective (Polynomial k) F)
  have hι0 : ι q = 0 := e.injective (hmap_q.trans (map_zero e).symm)
  exact hq_ne (hinj_ι (hι0.trans (map_zero ι).symm))

/-- For every prime `p` or `p = 0`, `Theory.ACF p` is not `ℵ₀`-categorical (in any universe `w`).
-/
public theorem not_aleph0_categorical_ACF {p : ℕ} (hp : p.Prime ∨ p = 0) :
    ¬ (ℵ₀ : Cardinal.{w}).Categorical (Theory.ACF p) := by
  have h0 : ¬ (ℵ₀ : Cardinal.{0}).Categorical (Theory.ACF p) := by
    rcases hp with hp | rfl
    · have _ : Fact p.Prime := ⟨hp⟩
      exact not_aleph0_categorical_ACF_of_primeField p (ZMod p)
        (Cardinal.lt_aleph0_of_finite _).le
    · refine not_aleph0_categorical_ACF_of_primeField 0 ℚ ?_
      refine (Cardinal.mk_le_of_surjective
        (f := fun x : ℤ × ℕ ↦ (x.1 : ℚ) / (x.2 : ℚ))
        fun q ↦ ⟨(q.num, q.den), Rat.num_div_den q⟩).trans ?_
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, ← Cardinal.aleph0_mul_aleph0]
      exact mul_le_mul' Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0
  intro hw
  apply h0
  exact (PaperLib.Cardinal.categorical_lift_iff.{0, 0, 0, w}
    (κ := (ℵ₀ : Cardinal.{0})) (T := Theory.ACF p)).mp (by
      simpa [Cardinal.lift_aleph0] using hw)

/-- Although `Theory.ACF 0` is not `ℵ₀`-categorical, its non-isomorphic countable models
`AlgebraicClosure ℚ` and `AlgebraicClosure (FractionRing (Polynomial ℚ))` are elementarily
equivalent over `FirstOrder.Language.ring`. -/
public theorem elementarilyEquivalent_algebraicClosure_rat_fractionRing :
    let _ := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
    let _ := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure (FractionRing (Polynomial ℚ)))
    AlgebraicClosure ℚ ≅[Language.ring] AlgebraicClosure (FractionRing (Polynomial ℚ)) := by
  let _ : FirstOrder.Ring.CompatibleRing (AlgebraicClosure ℚ) :=
    FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
  let _ : FirstOrder.Ring.CompatibleRing (AlgebraicClosure (FractionRing (Polynomial ℚ))) :=
    FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure (FractionRing (Polynomial ℚ)))
  have hinj : Function.Injective
      ((algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))).comp Polynomial.C) :=
    (IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ))).comp
      Polynomial.C_injective
  have _ : CharP (FractionRing (Polynomial ℚ)) 0 := charP_of_injective_ringHom hinj 0
  exact PaperLib.FirstOrder.Field.elementarilyEquivalent_ring_of_isAlgClosed 0
    (AlgebraicClosure ℚ) (AlgebraicClosure (FractionRing (Polynomial ℚ)))

end PaperLib.ModelTheory.Ultraproduct.CategoricityFragmentInterop
