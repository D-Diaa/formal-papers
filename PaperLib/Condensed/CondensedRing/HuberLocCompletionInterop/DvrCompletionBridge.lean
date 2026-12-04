/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.CompleteSeparated.RefinementCategory
public import PaperLib.RingTheory.DiscreteValuationRing.EquicharacteristicCompletion
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.Nonarchimedean.Bases
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Huber.Basic
import TauCeti.RingTheory.Huber.Bounded
import TauCeti.RingTheory.Huber.Completion.Basic
import TauCeti.RingTheory.Huber.LocalizationTopology.Basic
import TauCeti.RingTheory.Huber.LocalizationTopology.Completion
import TauCeti.RingTheory.Huber.LocalizationTopology.CompleteSeparated.Basic
import TauCeti.RingTheory.Huber.LocalizationTopology.CompleteSeparated.Restriction
import TauCeti.RingTheory.Huber.LocalizationTopology.Presentation
import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
import TauCeti.RingTheory.Huber.PowerBounded
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Category.TopCommRingCat.Basic

/-!
# Huber Rational Localization and DVR Completion Bridge

This module bridges TauCeti's completed rational localization theory for Huber rings, the
refinement category and functor `presentationFunctor`, truncated power-series evaluations on
adic completions, and Mathlib's formal Laurent series `κ⸨X⸩`.

## Main results

- `Condensed.HuberLocCompletionInterop.toCompletionLoc_universalContinuousLift`: bundled
  universal continuous lift from `A →+* B` out of a completed rational localization `A⟨T/s⟩`.
- `Condensed.HuberLocCompletionInterop.restrictionHom_refinementFunctor_comp_simp`: functorial
  simplification of composite restriction morphisms in `presentationFunctor`.
- `Condensed.HuberLocCompletionInterop.powerSeriesTruncEval_projectiveLimit_iso`: projective
  limit isomorphism `κ⟦X⟧ ≃ₐ[k] AdicCompletion (IsLocalRing.maximalIdeal R) R` whose `n`-th
  coordinate is `IsLocalRing.powerSeriesTruncEvalAlgHom`.
- `Condensed.HuberLocCompletionInterop.dvrPairOfDefinition_completion_eq_laurent`: topological
  ring isomorphism identifying the completed rational localization of an equicharacteristic DVR
  away from a uniformizer with formal Laurent series `κ⸨X⸩`.
-/

namespace Condensed.HuberLocCompletionInterop

open CategoryTheory Filter Pointwise Topology UniformSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization

public section

section UniversalLift

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]

section SetLift

variable (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
  (hden : HasDenominatorPower P T s S) {φ : A →+* B} (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
  (hpow : IsBounded (Submonoid.closure ((fun t ↦ φ t * ↑hs.unit⁻¹) '' T) : Set B))

/-- The unique continuous ring homomorphism `A⟨T/s⟩ →+* B` extending a continuous-at-0 ring
homomorphism `φ : A →+* B` sending `s` to a unit and the fractions `t/s` (`t ∈ T`) into a
bounded submonoid. -/
@[nolint defsWithUnderscore]
noncomputable def toCompletionLoc_universalContinuousLiftOfSet :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    UniformSpace.Completion S →+* B :=
  (existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
    P T s S hden hφ hs hpow).choose

/-- The universal continuous lift over an arbitrary numerator set is continuous. -/
theorem toCompletionLoc_universalContinuousLiftOfSet_continuous :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (toCompletionLoc_universalContinuousLiftOfSet P T s S hden hφ hs hpow) :=
  (existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
    P T s S hden hφ hs hpow).choose_spec.1.1

/-- The universal continuous lift over an arbitrary numerator set restricts to `φ` along
`toCompletionLoc`. -/
@[simp]
theorem toCompletionLoc_universalContinuousLiftOfSet_comp :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    (toCompletionLoc_universalContinuousLiftOfSet P T s S hden hφ hs hpow).comp
      (toCompletionLoc P T s S hden) = φ :=
  (existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
    P T s S hden hφ hs hpow).choose_spec.1.2

/-- Uniqueness of the universal continuous lift over an arbitrary numerator set. -/
theorem toCompletionLoc_universalContinuousLiftOfSet_unique :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g : UniformSpace.Completion S →+* B), Continuous g →
      g.comp (toCompletionLoc P T s S hden) = φ →
      g = toCompletionLoc_universalContinuousLiftOfSet P T s S hden hφ hs hpow := by
  intro _ _ _ g hg hcomp
  exact (existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
    P T s S hden hφ hs hpow).choose_spec.2 g ⟨hg, hcomp⟩

end SetLift
section FinsetLift

variable (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
  (hden : HasDenominatorPower P T s S) {φ : A →+* B} (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
  (hpow : ∀ t ∈ T, IsPowerBounded (φ t * ↑hs.unit⁻¹))

/-- The unique continuous ring homomorphism `A⟨T/s⟩ →+* B` extending a continuous-at-0 ring
homomorphism `φ : A →+* B` with `IsUnit (φ s)` and power-bounded fractions `φ t / φ s` for all
`t ∈ T`. -/
@[nolint defsWithUnderscore]
noncomputable def toCompletionLoc_universalContinuousLift :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    UniformSpace.Completion S →+* B :=
  (existsUnique_continuous_ringHom_completion_locTopology P T s S hden hφ hs hpow).choose

/-- `toCompletionLoc_universalContinuousLift` is continuous. -/
theorem toCompletionLoc_universalContinuousLift_continuous :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (toCompletionLoc_universalContinuousLift P T s S hden hφ hs hpow) :=
  (existsUnique_continuous_ringHom_completion_locTopology P T s S hden hφ hs hpow).choose_spec.1.1

/-- `toCompletionLoc_universalContinuousLift` restricts to `φ` along `toCompletionLoc`. -/
@[simp]
theorem toCompletionLoc_universalContinuousLift_comp :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    (toCompletionLoc_universalContinuousLift P T s S hden hφ hs hpow).comp
      (toCompletionLoc P T s S hden) = φ :=
  (existsUnique_continuous_ringHom_completion_locTopology P T s S hden hφ hs hpow).choose_spec.1.2

/-- Pointwise evaluation of `toCompletionLoc_universalContinuousLift` on `toCompletionLoc a`. -/
theorem toCompletionLoc_universalContinuousLift_apply (a : A) :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    toCompletionLoc_universalContinuousLift P T s S hden hφ hs hpow
      (toCompletionLoc P T s S hden a) = φ a :=
  RingHom.congr_fun (toCompletionLoc_universalContinuousLift_comp P T s S hden hφ hs hpow) a

/-- Uniqueness of `toCompletionLoc_universalContinuousLift`. -/
theorem toCompletionLoc_universalContinuousLift_unique :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g : UniformSpace.Completion S →+* B), Continuous g →
      g.comp (toCompletionLoc P T s S hden) = φ →
      g = toCompletionLoc_universalContinuousLift P T s S hden hφ hs hpow := by
  intro _ _ _ g hg hcomp
  exact (existsUnique_continuous_ringHom_completion_locTopology
    P T s S hden hφ hs hpow).choose_spec.2 g ⟨hg, hcomp⟩

end FinsetLift
end UniversalLift

open scoped Polynomial PowerSeries LaurentSeries WithZero

section PresentationIndependence

open TauCeti.CompleteSeparatedTopCommRingCat

universe u

/-- Lift of a continuous-at-0 ring homomorphism `A →+* Y.obj` (with `Y` in
`CompleteSeparatedTopCommRingCat`, nonarchimedean, sending `s` to a unit and `t/s` to
power-bounded elements) to a categorical morphism `P.completionLocObj T s S hden ⟶ Y`. -/
@[nolint defsWithUnderscore]
noncomputable def toCompletionLoc_completeSeparatedHom
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type u)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (Y : CompleteSeparatedTopCommRingCat.{u}) [NonarchimedeanRing Y.obj]
    {φ : A →+* Y.obj} (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
    (hpow : ∀ t ∈ T, IsPowerBounded (φ t * ↑hs.unit⁻¹)) :
    P.completionLocObj T s S hden ⟶ Y :=
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ : UniformSpace Y.obj := TopCommRingCat.uniformSpace Y.obj
  let _ : IsUniformAddGroup Y.obj := TopCommRingCat.isUniformAddGroup Y.obj
  InducedCategory.homMk
    (eqToHom (completionLocObj_obj P T s S hden) ≫
      (⟨toCompletionLoc_universalContinuousLift P T s S hden hφ hs hpow,
        toCompletionLoc_universalContinuousLift_continuous P T s S hden hφ hs hpow⟩ :
          TopCommRingCat.of (UniformSpace.Completion S) ⟶ Y.obj))

/-- The underlying ring homomorphism of `toCompletionLoc_completeSeparatedHom` restricts to `φ`
along `toCompletionLoc`. -/
theorem toCompletionLoc_completeSeparatedHom_comp
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type u)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (Y : CompleteSeparatedTopCommRingCat.{u}) [NonarchimedeanRing Y.obj]
    {φ : A →+* Y.obj} (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
    (hpow : ∀ t ∈ T, IsPowerBounded (φ t * ↑hs.unit⁻¹)) :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    (((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
      (toCompletionLoc_completeSeparatedHom P T s S hden Y hφ hs hpow)).hom).comp
      (RingHom.comp
        ((forget₂ TopCommRingCat CommRingCat).map
          (eqToHom (completionLocObj_obj P T s S hden).symm)).hom
        (toCompletionLoc P T s S hden)) = φ := by
  intro _ _ _
  let _ : UniformSpace Y.obj := TopCommRingCat.uniformSpace Y.obj
  let _ : IsUniformAddGroup Y.obj := TopCommRingCat.isUniformAddGroup Y.obj
  have hhom : ((forget₂ TopCommRingCat CommRingCat).map
      (eqToHom (completionLocObj_obj P T s S hden).symm)) ≫
      ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
        (toCompletionLoc_completeSeparatedHom P T s S hden Y hφ hs hpow)) =
      (forget₂ TopCommRingCat CommRingCat).map
        (⟨toCompletionLoc_universalContinuousLift P T s S hden hφ hs hpow,
          toCompletionLoc_universalContinuousLift_continuous P T s S hden hφ hs hpow⟩ :
          TopCommRingCat.of (UniformSpace.Completion S) ⟶ Y.obj) := by
    rw [Functor.comp_map, ObjectProperty.ι_map, ← Functor.map_comp]
    congr 1
    change eqToHom _ ≫ eqToHom _ ≫ _ = _
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  ext a
  change ((((forget₂ TopCommRingCat CommRingCat).map
      (eqToHom (completionLocObj_obj P T s S hden).symm)) ≫
      ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
        (toCompletionLoc_completeSeparatedHom P T s S hden Y hφ hs hpow))).hom)
        (toCompletionLoc P T s S hden a) = φ a
  rw [hhom]
  change toCompletionLoc_universalContinuousLift P T s S hden hφ hs hpow
      (toCompletionLoc P T s S hden a) = φ a
  exact toCompletionLoc_universalContinuousLift_apply P T s S hden hφ hs hpow a

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A)

/-- Topological ring homeomorphism underlying `presentationRingEquiv` between two compatible
presentations of `A⟨T/s⟩` and `A⟨T'/s'⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_homeomorph (T : Finset A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (T' : Finset A) (s' : A) (S' : Type*) [CommRing S'] [Algebra A S']
    [IsLocalization.Away s' S'] (hden' : HasDenominatorPower P T' s' S') :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    let _ := locUniformSpace P T' s' S' hden'
    let _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    let _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S')
      (h : UniformSpace.Completion S' →+* UniformSpace.Completion S),
      Continuous g → Continuous h →
      g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T' s' S' hden' →
      h.comp (toCompletionLoc P T' s' S' hden') = toCompletionLoc P T s S hden →
      UniformSpace.Completion S ≃ₜ UniformSpace.Completion S' := by
  intro _ _ _ _ _ _ g h hg hh hgc hhc
  exact ⟨(P.presentationRingEquiv T s S hden T' s' S' hden' g h hg hh hgc hhc).toEquiv,
    P.continuous_presentationRingEquiv T s S hden T' s' S' hden' g h hg hh hgc hhc,
    P.continuous_presentationRingEquiv_symm T s S hden T' s' S' hden' g h hg hh hgc hhc⟩

/-- Pointwise action of `presentation_homeomorph`. -/
@[simp]
theorem presentation_homeomorph_apply (T : Finset A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (T' : Finset A) (s' : A) (S' : Type*) [CommRing S'] [Algebra A S']
    [IsLocalization.Away s' S'] (hden' : HasDenominatorPower P T' s' S') :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    let _ := locUniformSpace P T' s' S' hden'
    let _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    let _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S')
      (h : UniformSpace.Completion S' →+* UniformSpace.Completion S)
      (hg : Continuous g) (hh : Continuous h)
      (hgc : g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T' s' S' hden')
      (hhc : h.comp (toCompletionLoc P T' s' S' hden') = toCompletionLoc P T s S hden)
      (x : UniformSpace.Completion S),
      presentation_homeomorph P T s S hden T' s' S' hden' g h hg hh hgc hhc x = g x := by
  intro _ _ _ _ _ _ g h hg hh hgc hhc x
  exact RingHom.congr_fun
    (P.presentationRingEquiv_coe T s S hden T' s' S' hden' g h hg hh hgc hhc) x

/-- Mutual refinements `p ≤ q` and `q ≤ p` induce a canonical categorical isomorphism
`p.completionLocObj ≅ q.completionLocObj` whose forward and inverse morphisms are the
restriction maps. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_isoOfAntisymm {p q : Presentation P} (hpq : p ≤ q) (hqp : q ≤ p) :
    p.completionLocObj ≅ q.completionLocObj where
  hom := Presentation.restrictionHom hpq
  inv := Presentation.restrictionHom hqp
  hom_inv_id := by rw [Presentation.restrictionHom_comp]; exact Presentation.restrictionHom_refl p
  inv_hom_id := by rw [Presentation.restrictionHom_comp]; exact Presentation.restrictionHom_refl q

/-- Mutual refinements `p ≤ q` and `q ≤ p` induce a canonical ring isomorphism between their
completed localizations. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_ringEquivOfAntisymm {p q : Presentation P}
    (hpq : p ≤ q) (hqp : q ≤ p) :
    let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    let _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    let _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    UniformSpace.Completion (Localization.Away p.den) ≃+*
      UniformSpace.Completion (Localization.Away q.den) := by
  intro _ _ _ _ _ _
  let w₁ := Presentation.le_def.mp hpq; let w₂ := Presentation.le_def.mp hqp
  exact P.presentationRingEquiv p.num p.den _ p.hasDenominatorPower q.num q.den _
    q.hasDenominatorPower
    (P.restrictionRingHom _ _ _ _ _ _ _ _ w₁.choose w₁.choose_spec.1 w₁.choose_spec.2)
    (P.restrictionRingHom _ _ _ _ _ _ _ _ w₂.choose w₂.choose_spec.1 w₂.choose_spec.2)
    (P.continuous_restrictionRingHom _ _ _ _ _ _ _ _ _ _ _)
    (P.continuous_restrictionRingHom _ _ _ _ _ _ _ _ _ _ _)
    (P.restrictionRingHom_comp_toCompletionLoc _ _ _ _ _ _ _ _ _ _ _)
    (P.restrictionRingHom_comp_toCompletionLoc _ _ _ _ _ _ _ _ _ _ _)

/-- Topological homeomorphism induced by mutual refinements `p ≤ q` and `q ≤ p`. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_homeomorphOfAntisymm {p q : Presentation P}
    (hpq : p ≤ q) (hqp : q ≤ p) :
    let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    let _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    let _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    UniformSpace.Completion (Localization.Away p.den) ≃ₜ
      UniformSpace.Completion (Localization.Away q.den) := by
  intro _ _ _ _ _ _
  let w₁ := Presentation.le_def.mp hpq; let w₂ := Presentation.le_def.mp hqp
  exact presentation_homeomorph P p.num p.den _ p.hasDenominatorPower q.num q.den _
    q.hasDenominatorPower
    (P.restrictionRingHom _ _ _ _ _ _ _ _ w₁.choose w₁.choose_spec.1 w₁.choose_spec.2)
    (P.restrictionRingHom _ _ _ _ _ _ _ _ w₂.choose w₂.choose_spec.1 w₂.choose_spec.2)
    (P.continuous_restrictionRingHom _ _ _ _ _ _ _ _ _ _ _)
    (P.continuous_restrictionRingHom _ _ _ _ _ _ _ _ _ _ _)
    (P.restrictionRingHom_comp_toCompletionLoc _ _ _ _ _ _ _ _ _ _ _)
    (P.restrictionRingHom_comp_toCompletionLoc _ _ _ _ _ _ _ _ _ _ _)

private noncomputable def ringEquivOfEqualUniformSpace {S : Type*} [CommRing S]
    (u₁ u₂ : UniformSpace S) (hu : u₁ = u₂)
    (g₁ : @IsUniformAddGroup S u₁ _) (t₁ : @IsTopologicalRing S u₁.toTopologicalSpace _)
    (g₂ : @IsUniformAddGroup S u₂ _) (t₂ : @IsTopologicalRing S u₂.toTopologicalSpace _) :
    @UniformSpace.Completion S u₁ ≃+* @UniformSpace.Completion S u₂ :=
  @UniformSpace.Completion.mapRingEquiv S _ u₁ t₁ g₁ S u₂ _ g₂ t₂ (RingEquiv.refl S)
    (by subst hu; exact @continuous_id S u₁.toTopologicalSpace)
    (by subst hu; exact @continuous_id S u₁.toTopologicalSpace)

private noncomputable def homeomorphOfEqualUniformSpace {S : Type*} [CommRing S]
    (u₁ u₂ : UniformSpace S) (hu : u₁ = u₂)
    (g₁ : @IsUniformAddGroup S u₁ _) (t₁ : @IsTopologicalRing S u₁.toTopologicalSpace _)
    (g₂ : @IsUniformAddGroup S u₂ _) (t₂ : @IsTopologicalRing S u₂.toTopologicalSpace _) :
    @UniformSpace.Completion S u₁ ≃ₜ @UniformSpace.Completion S u₂ := by
  subst hu
  exact @Homeomorph.mk (@UniformSpace.Completion S u₁) (@UniformSpace.Completion S u₁) _ _
    (ringEquivOfEqualUniformSpace u₁ u₁ rfl g₁ t₁ g₂ t₂).toEquiv
    (@UniformSpace.Completion.continuous_mapRingEquiv S S _ u₁ t₁ g₁ _ u₁ t₂
      g₂ (RingEquiv.refl S) (@continuous_id S u₁.toTopologicalSpace)
      (@continuous_id S u₁.toTopologicalSpace))
    (@UniformSpace.Completion.continuous_mapRingEquiv_symm S S _ u₁ t₁ g₁ _ u₁
      t₂ g₂ (RingEquiv.refl S) (@continuous_id S u₁.toTopologicalSpace)
      (@continuous_id S u₁.toTopologicalSpace))

/-- Two localizations on the same ring `S` with equal `locSubring` have canonically isomorphic
completions as rings (the identity on `S` extended to completions). -/
@[nolint defsWithUnderscore]
noncomputable def presentation_ringEquivOfLocSubringEq (T T' : Set A) (s s' : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] [IsLocalization.Away s' S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P T' s' S)
    (h : P.locSubring T' s' S = P.locSubring T s S) :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    let _ := locUniformSpace P T' s' S hden'
    let _ := isUniformAddGroup_locUniformSpace P T' s' S hden'
    let _ := isTopologicalRing_locUniformSpace P T' s' S hden'
    @UniformSpace.Completion S (locUniformSpace P T s S hden) ≃+*
      @UniformSpace.Completion S (locUniformSpace P T' s' S hden') := by
  intro u₁ g₁ t₁ u₂ g₂ t₂
  exact ringEquivOfEqualUniformSpace u₁ u₂
    (P.locUniformSpace_congr T T' s s' S hden hden' h).symm g₁ t₁ g₂ t₂

/-- Homeomorphism underlying `presentation_ringEquivOfLocSubringEq`. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_homeomorphOfLocSubringEq (T T' : Set A) (s s' : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] [IsLocalization.Away s' S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P T' s' S)
    (h : P.locSubring T' s' S = P.locSubring T s S) :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    let _ := locUniformSpace P T' s' S hden'
    let _ := isUniformAddGroup_locUniformSpace P T' s' S hden'
    let _ := isTopologicalRing_locUniformSpace P T' s' S hden'
    @UniformSpace.Completion S (locUniformSpace P T s S hden) ≃ₜ
      @UniformSpace.Completion S (locUniformSpace P T' s' S hden') := by
  intro u₁ g₁ t₁ u₂ g₂ t₂
  exact homeomorphOfEqualUniformSpace u₁ u₂
    (P.locUniformSpace_congr T T' s s' S hden hden' h).symm g₁ t₁ g₂ t₂

/-- Rescaling `(T, s)` by a unit `u` yields a canonical topological ring isomorphism
`A⟨T/s⟩ ≃ A⟨(u * ·) '' T / (u * s)⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_ringEquivOfUnitRescale (T T' : Set A) {u s : A} (hu : IsUnit u)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    [IsLocalization.Away (u * s) S] (hden : HasDenominatorPower P T s S)
    (hT' : T' = (u * ·) '' T) :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    let hden' : HasDenominatorPower P T' (u * s) S :=
      HasDenominatorPower.of_eq_image_mul_left hu hden hT'
    let _ := locUniformSpace P T' (u * s) S hden'
    let _ := isUniformAddGroup_locUniformSpace P T' (u * s) S hden'
    let _ := isTopologicalRing_locUniformSpace P T' (u * s) S hden'
    @UniformSpace.Completion S (locUniformSpace P T s S hden) ≃+*
      @UniformSpace.Completion S (locUniformSpace P T' (u * s) S hden') := by
  intro _ _ _ hden' _ _ _
  exact presentation_ringEquivOfLocSubringEq P T T' s (u * s) S hden hden'
    (P.locSubring_eq_of_eq_image_mul_left T T' u s S hT')

/-- Topological homeomorphism underlying `presentation_ringEquivOfUnitRescale`. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_homeomorphOfUnitRescale (T T' : Set A) {u s : A} (hu : IsUnit u)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    [IsLocalization.Away (u * s) S] (hden : HasDenominatorPower P T s S)
    (hT' : T' = (u * ·) '' T) :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    let hden' : HasDenominatorPower P T' (u * s) S :=
      HasDenominatorPower.of_eq_image_mul_left hu hden hT'
    let _ := locUniformSpace P T' (u * s) S hden'
    let _ := isUniformAddGroup_locUniformSpace P T' (u * s) S hden'
    let _ := isTopologicalRing_locUniformSpace P T' (u * s) S hden'
    @UniformSpace.Completion S (locUniformSpace P T s S hden) ≃ₜ
      @UniformSpace.Completion S (locUniformSpace P T' (u * s) S hden') := by
  intro _ _ _ hden' _ _ _
  exact presentation_homeomorphOfLocSubringEq P T T' s (u * s) S hden hden'
    (P.locSubring_eq_of_eq_image_mul_left T T' u s S hT')

/-- Changing the `PairOfDefinition` from `P` to `P'` induces a canonical ring isomorphism on
`UniformSpace.Completion S` (compatible with `toCompletionLoc`). -/
@[nolint defsWithUnderscore]
noncomputable def presentation_ringEquivOfPairOfDefinition (P' : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    let _ := locUniformSpace P' T s S hden'
    let _ := isUniformAddGroup_locUniformSpace P' T s S hden'
    let _ := isTopologicalRing_locUniformSpace P' T s S hden'
    @UniformSpace.Completion S (locUniformSpace P T s S hden) ≃+*
      @UniformSpace.Completion S (locUniformSpace P' T s S hden') := by
  intro u₁ g₁ t₁ u₂ g₂ t₂
  exact ringEquivOfEqualUniformSpace u₁ u₂
    (locUniformSpace_congr_pairOfDefinition P P' T s S hden hden') g₁ t₁ g₂ t₂

/-- Topological homeomorphism underlying `presentation_ringEquivOfPairOfDefinition`. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_homeomorphOfPairOfDefinition (P' : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    let _ := locUniformSpace P T s S hden
    let _ := isUniformAddGroup_locUniformSpace P T s S hden
    let _ := isTopologicalRing_locUniformSpace P T s S hden
    let _ := locUniformSpace P' T s S hden'
    let _ := isUniformAddGroup_locUniformSpace P' T s S hden'
    let _ := isTopologicalRing_locUniformSpace P' T s S hden'
    @UniformSpace.Completion S (locUniformSpace P T s S hden) ≃ₜ
      @UniformSpace.Completion S (locUniformSpace P' T s S hden') := by
  intro u₁ g₁ t₁ u₂ g₂ t₂
  exact homeomorphOfEqualUniformSpace u₁ u₂
    (locUniformSpace_congr_pairOfDefinition P P' T s S hden hden') g₁ t₁ g₂ t₂

/-- Categorical isomorphism in `CompleteSeparatedTopCommRingCat` witnessing independence of the
`PairOfDefinition`. -/
@[nolint defsWithUnderscore]
noncomputable def presentation_isoOfPairOfDefinition (P' : PairOfDefinition A)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    P.completionLocObj T s S hden ≅ P'.completionLocObj T s S hden' :=
  eqToIso (completionLocObj_congr_pairOfDefinition P P' T s S hden hden')

end PresentationIndependence

section RefinementFunctor

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A}

/-- Functoriality of `presentationFunctor` simplifies a composite of two mapped morphisms directly
to a single `Presentation.restrictionHom`. -/
theorem restrictionHom_refinementFunctor_comp_simp (P : PairOfDefinition A)
    {p q w : Presentation P} (f : p ⟶ q) (g : q ⟶ w) :
    (P.presentationFunctor.map f) ≫ (P.presentationFunctor.map g) =
      Presentation.restrictionHom (f.le.trans g.le) := by
  rw [← Functor.map_comp, presentationFunctor_map]

/-- Functoriality of `presentationFunctor` simplifies identity maps directly to
`𝟙 p.completionLocObj`. -/
theorem restrictionHom_refinementFunctor_id_simp (P : PairOfDefinition A) (p : Presentation P) :
    P.presentationFunctor.map (𝟙 p) = 𝟙 p.completionLocObj := by
  rw [presentationFunctor_map]
  exact Presentation.restrictionHom_refl p

/-- `Presentation.restrictionHom` does not depend on the refinement witness `h : p ≤ q` (any two
refinement proofs give the same morphism, and it matches `restrictionObjHom` for any cofactor). -/
theorem restrictionHom_cofactor_independent {p q : Presentation P} (h : p ≤ q) (r : A)
    (hr : q.den = p.den * r) (hT : ∀ t ∈ p.num, t * r ∈ q.num) :
    Presentation.restrictionHom h =
      P.restrictionObjHom p.num p.den _ p.hasDenominatorPower q.num q.den _
        q.hasDenominatorPower r hr hT :=
  Presentation.restrictionHom_eq h r hr hT

/-- Under `Presentation.completionLocObjCommRingCatIso`, `Presentation.restrictionHom h` forgets
to `P.restrictionRingHom` for any cofactor `r` witnessing `p ≤ q`. -/
theorem restrictionHom_forget₂_eq_restrictionRingHom {p q : Presentation P} (h : p ≤ q)
    (r : A) (hr : q.den = p.den * r) (hT : ∀ t ∈ p.num, t * r ∈ q.num) :
    let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    let _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    let _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    (p.completionLocObjCommRingCatIso.inv ≫
      (TauCeti.TopCommRingCat.isCompleteSeparated.ι ⋙
        forget₂ TopCommRingCat CommRingCat).map (Presentation.restrictionHom h) ≫
      q.completionLocObjCommRingCatIso.hom).hom =
      P.restrictionRingHom p.num p.den _ p.hasDenominatorPower q.num q.den _
        q.hasDenominatorPower r hr hT := by
  intro _ _ _ _ _ _
  have heq : Presentation.restrictionHom h =
      P.completionLocObjHom p.num p.den _ p.hasDenominatorPower q.num q.den _ q.hasDenominatorPower
        (P.restrictionRingHom p.num p.den _ p.hasDenominatorPower q.num q.den _
          q.hasDenominatorPower r hr hT)
        (P.continuous_restrictionRingHom p.num p.den _ p.hasDenominatorPower q.num q.den _
          q.hasDenominatorPower r hr hT) := by
    rw [Presentation.restrictionHom_eq h r hr hT, restrictionObjHom_eq_completionLocObjHom]
  have hp := completionLocObj_obj P p.num p.den (Localization.Away p.den) p.hasDenominatorPower
  have hq := completionLocObj_obj P q.num q.den (Localization.Away q.den) q.hasDenominatorPower
  set g := P.restrictionRingHom p.num p.den _ p.hasDenominatorPower q.num q.den _
    q.hasDenominatorPower r hr hT
  have hg := P.continuous_restrictionRingHom p.num p.den _ p.hasDenominatorPower q.num q.den _
    q.hasDenominatorPower r hr hT
  have hmap : (TauCeti.TopCommRingCat.isCompleteSeparated.ι ⋙
      forget₂ TopCommRingCat CommRingCat).map (Presentation.restrictionHom h) ≫
      q.completionLocObjCommRingCatIso.hom =
      (forget₂ TopCommRingCat CommRingCat).map (eqToHom hp) ≫ CommRingCat.ofHom g := by
    rw [heq, Functor.comp_map, ObjectProperty.ι_map, completionLocObjHom_hom,
      Presentation.completionLocObjCommRingCatIso_hom]
    exact TauCeti.TopCommRingCat.forget₂_map_eqToHom_comp_comp_eqToHom hp g hg hq
  have h1 : p.completionLocObjCommRingCatIso.hom ≫
      (p.completionLocObjCommRingCatIso.inv ≫
        (TauCeti.TopCommRingCat.isCompleteSeparated.ι ⋙
          forget₂ TopCommRingCat CommRingCat).map (Presentation.restrictionHom h) ≫
        q.completionLocObjCommRingCatIso.hom) =
      p.completionLocObjCommRingCatIso.hom ≫ CommRingCat.ofHom g := by
    rw [Iso.hom_inv_id_assoc, hmap, Presentation.completionLocObjCommRingCatIso_hom]; rfl
  exact congrArg CommRingCat.Hom.hom
    ((CategoryTheory.Iso.cancel_iso_hom_left p.completionLocObjCommRingCatIso _ _).mp h1)

/-- Compatibility of `Presentation.restrictionHom` with `toCompletionLoc`. -/
theorem restrictionHom_comp_toCompletionLoc {p q : Presentation P} (h : p ≤ q) :
    let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    let _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    let _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    (p.completionLocObjCommRingCatIso.inv ≫
      (TauCeti.TopCommRingCat.isCompleteSeparated.ι ⋙
        forget₂ TopCommRingCat CommRingCat).map (Presentation.restrictionHom h) ≫
      q.completionLocObjCommRingCatIso.hom).hom.comp
      (P.toCompletionLoc p.num p.den _ p.hasDenominatorPower) =
      P.toCompletionLoc q.num q.den _ q.hasDenominatorPower := by
  intro _ _ _ _ _ _
  obtain ⟨r, hr, hT⟩ := Presentation.le_def.mp h
  rw [restrictionHom_forget₂_eq_restrictionRingHom h r hr hT,
    P.restrictionRingHom_comp_toCompletionLoc]

end RefinementFunctor

section ProjectiveLimit

variable {k R κ : Type*} [CommRing k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra k R] [CommRing κ] [Algebra k κ] (ϖ : R)
  (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
  (eRes : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[k] κ)
  (s : κ →ₐ[k] AdicCompletion (IsLocalRing.maximalIdeal R) R)
  (hs : ((AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R)).restrictScalars k).comp s =
    eRes.symm.toAlgHom)

/-- Canonical `k`-algebra isomorphism `κ⟦X⟧ ≃ₐ[k] AdicCompletion (IsLocalRing.maximalIdeal R) R`
whose `n`-th projective-limit coordinate is `IsLocalRing.powerSeriesTruncEvalAlgHom ϖ hϖ s n`. -/
@[nolint defsWithUnderscore]
noncomputable def powerSeriesTruncEval_projectiveLimit_iso :
    κ⟦X⟧ ≃ₐ[k] AdicCompletion (IsLocalRing.maximalIdeal R) R :=
  (IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm

/-- The `n`-th projective-limit evaluation of `powerSeriesTruncEval_projectiveLimit_iso` equals
`IsLocalRing.powerSeriesTruncEvalAlgHom`. -/
@[simp]
theorem powerSeriesTruncEval_projectiveLimit_iso_eval (n : ℕ) (f : κ⟦X⟧) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n
      (powerSeriesTruncEval_projectiveLimit_iso ϖ hϖ eRes s hs f) =
      IsLocalRing.powerSeriesTruncEvalAlgHom ϖ hϖ s n f := by
  rw [powerSeriesTruncEval_projectiveLimit_iso,
    IsDiscreteValuationRing.adicCompletionAlgEquiv_symm_apply,
    IsLocalRing.evalₐ_powerSeriesToAdicCompletion]

/-- The inverse of `powerSeriesTruncEval_projectiveLimit_iso` is
`IsDiscreteValuationRing.adicCompletionAlgEquiv`. -/
@[simp]
theorem powerSeriesTruncEval_projectiveLimit_iso_symm_eq_adicCompletionAlgEquiv :
    (powerSeriesTruncEval_projectiveLimit_iso ϖ hϖ eRes s hs).symm =
      IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs := by
  rw [powerSeriesTruncEval_projectiveLimit_iso, AlgEquiv.symm_symm]

/-- Transition-map compatibility for `powerSeriesTruncEval_projectiveLimit_iso` along
`Ideal.Quotient.factorₐ`. -/
theorem powerSeriesTruncEval_projectiveLimit_iso_factor {a b : ℕ} (hab : a ≤ b) (f : κ⟦X⟧) :
    Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hab :
      IsLocalRing.maximalIdeal R ^ b ≤ IsLocalRing.maximalIdeal R ^ a)
      (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) b
        (powerSeriesTruncEval_projectiveLimit_iso ϖ hϖ eRes s hs f)) =
      IsLocalRing.powerSeriesTruncEvalAlgHom ϖ hϖ s a f := by
  rw [powerSeriesTruncEval_projectiveLimit_iso_eval]
  exact AlgHom.congr_fun (IsLocalRing.factor_powerSeriesTruncEvalAlgHom ϖ hϖ s hab) f

end ProjectiveLimit

section DVRPairOfDefinition

/-- The canonical Huber pair of definition on a discrete valuation ring `R` equipped with its
`(IsLocalRing.maximalIdeal R).adicTopology`: `ringOfDefinition = ⊤` and
`idealOfDefinition = (IsLocalRing.maximalIdeal R).comap Subring.subtype`. -/
@[expose]
noncomputable def dvrPairOfDefinition (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    @PairOfDefinition R _ (IsLocalRing.maximalIdeal R).adicTopology :=
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  have _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  { ringOfDefinition := ⊤
    isOpen_ringOfDefinition := isOpen_univ
    idealOfDefinition := (IsLocalRing.maximalIdeal R).comap (⊤ : Subring R).subtype
    fg_idealOfDefinition := by
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
      have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
      have hcomap : (IsLocalRing.maximalIdeal R).comap (⊤ : Subring R).subtype =
          Ideal.span {⟨ϖ, Subring.mem_top ϖ⟩} := by
        ext ⟨x, _⟩
        simp only [Ideal.mem_comap, Subring.coe_subtype, hm, Ideal.mem_span_singleton]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a, Subring.mem_top a⟩, Subtype.ext ha⟩,
          fun ⟨a, ha⟩ ↦ ⟨a.1, congrArg Subtype.val ha⟩⟩
      exact hcomap ▸ Submodule.fg_span_singleton _
    isAdic_idealOfDefinition := by
      have hadic : IsAdic (IsLocalRing.maximalIdeal R) := by
        rw [isAdic_iff]
        refine ⟨fun n ↦ ((IsLocalRing.maximalIdeal R).openAddSubgroup n).isOpen, fun s hs ↦ ?_⟩
        obtain ⟨n, -, hn⟩ :=
          (Ideal.hasBasis_nhds_zero_adic (IsLocalRing.maximalIdeal R)).mem_iff.mp hs
        exact ⟨n, hn⟩
      exact hadic.comap Subring.topEquiv Topology.IsInducing.subtypeVal }

/-- `dvrPairOfDefinition R` has `ringOfDefinition = ⊤`. -/
@[simp]
theorem dvrPairOfDefinition_ringOfDefinition (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    @PairOfDefinition.ringOfDefinition R _ (IsLocalRing.maximalIdeal R).adicTopology
      (dvrPairOfDefinition R) = ⊤ := rfl

/-- Membership in `(dvrPairOfDefinition R).idealOfDefinition` is membership in
`IsLocalRing.maximalIdeal R`. -/
@[simp]
theorem dvrPairOfDefinition_mem_idealOfDefinition (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    (x : @PairOfDefinition.ringOfDefinition R _ (IsLocalRing.maximalIdeal R).adicTopology
      (dvrPairOfDefinition R)) :
    x ∈ @PairOfDefinition.idealOfDefinition R _ (IsLocalRing.maximalIdeal R).adicTopology
      (dvrPairOfDefinition R) ↔ (x : R) ∈ IsLocalRing.maximalIdeal R := Iff.rfl

/-- For any uniformizer `ϖ` of `R` (`IsLocalRing.maximalIdeal R = Ideal.span {ϖ}`),
`dvrPairOfDefinition R` satisfies `HasDenominatorPower` with numerator `∅` and denominator `ϖ`. -/
theorem dvrPairOfDefinition_hasDenominatorPower (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (ϖ : R)
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) :
    let _ := (IsLocalRing.maximalIdeal R).adicTopology
    HasDenominatorPower (dvrPairOfDefinition R) ∅ ϖ (Localization.Away ϖ) := by
  intro _
  refine hasDenominatorPower_of_pow_le_span (dvrPairOfDefinition R) ∅ (Localization.Away ϖ)
    (Subring.mem_top ϖ) (N := 1) fun ⟨x, hx⟩ hmem ↦ ?_
  rw [pow_one, dvrPairOfDefinition_mem_idealOfDefinition R ⟨x, hx⟩] at hmem
  have hmem' : x ∈ Ideal.span {ϖ} := hϖ ▸ hmem
  rw [Ideal.mem_span_singleton] at hmem'
  obtain ⟨q, rfl⟩ := hmem'
  exact Ideal.mem_span_singleton.mpr ⟨⟨q, Subring.mem_top q⟩, rfl⟩

/-- Canonical localization uniform space on `Localization.Away ϖ` for `dvrPairOfDefinition R`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev dvrPairOfDefinition_locUniformSpace (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) :
    UniformSpace (Localization.Away ϖ) :=
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  locUniformSpace (dvrPairOfDefinition R) ∅ ϖ (Localization.Away ϖ)
    (dvrPairOfDefinition_hasDenominatorPower R ϖ hϖ)

/-- Uniform additive group structure for `dvrPairOfDefinition_locUniformSpace`. -/
theorem dvrPairOfDefinition_isUniformAddGroup (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    IsUniformAddGroup (Localization.Away ϖ) :=
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  isUniformAddGroup_locUniformSpace (dvrPairOfDefinition R) ∅ ϖ (Localization.Away ϖ)
    (dvrPairOfDefinition_hasDenominatorPower R ϖ hϖ)

/-- Topological ring structure for `dvrPairOfDefinition_locUniformSpace`. -/
theorem dvrPairOfDefinition_isTopologicalRing (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    IsTopologicalRing (Localization.Away ϖ) :=
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  isTopologicalRing_locUniformSpace (dvrPairOfDefinition R) ∅ ϖ (Localization.Away ϖ)
    (dvrPairOfDefinition_hasDenominatorPower R ϖ hϖ)

/-- Canonical ring homomorphism `R →+* UniformSpace.Completion (Localization.Away ϖ)` for
`dvrPairOfDefinition R`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev dvrPairOfDefinition_toCompletionLoc (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    R →+* UniformSpace.Completion (Localization.Away ϖ) :=
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  (dvrPairOfDefinition R).toCompletionLoc ∅ ϖ (Localization.Away ϖ)
    (dvrPairOfDefinition_hasDenominatorPower R ϖ hϖ)

end DVRPairOfDefinition

section DVRCompletionLaurent

private lemma mem_laurent_exp_neg_iff {κ : Type*} [Field κ] (m : ℕ) (f : κ⸨X⸩) :
    Valued.v f ≤ WithZero.exp (-(m : ℤ)) ↔
      ∃ g : κ⟦X⟧, HahnSeries.ofPowerSeries ℤ κ (PowerSeries.X ^ m * g) = f := by
  constructor
  · intro hf
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero] at hf
    refine ⟨PowerSeries.mk fun j ↦ f.coeff ((m : ℤ) + j), HahnSeries.ext (funext fun i ↦ ?_)⟩
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · exact (hf i (lt_of_lt_of_le hi (Int.natCast_nonneg m))).symm
    · have hi0 : 0 ≤ i := not_lt.mp hi
      rcases lt_or_ge i m with him | him
      · rw [hf i him, PowerSeries.coeff_X_pow_mul']
        split_ifs with hmi <;> [omega; rfl]
      · have hle : m ≤ i.natAbs := by omega
        rw [PowerSeries.coeff_X_pow_mul' _ m i.natAbs, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
          PowerSeries.coeff_mk]
        congr 1; omega
  · rintro ⟨g, rfl⟩
    rw [PowerSeries.coe_mul, map_mul, PowerSeries.coe_pow, LaurentSeries.valuation_X_pow]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((LaurentSeries.val_le_one_iff_eq_coe κ _).mpr ⟨g, rfl⟩) zero_le) (mul_one _).le

private lemma exists_nat_exp_neg_lt_valueGroup {κ : Type*} [Field κ]
    (γ : (Valued.v : Valuation κ⸨X⸩ ℤᵐ⁰).ValueGroup₀ˣ) :
    ∃ n : ℕ, ∀ f : κ⸨X⸩, Valued.v f ≤ WithZero.exp (-(n : ℤ)) → Valued.v.restrict f < γ.1 := by
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp
    (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
  refine ⟨Int.toNat (1 - Multiplicative.toAdd k), fun f hf ↦ ?_⟩
  rw [Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt hf ?_
  change WithZero.exp (-(Int.toNat (1 - Multiplicative.toAdd k) : ℤ)) <
    MonoidWithZeroHom.ValueGroup₀.embedding (γ.1 : _)
  rw [← hk]
  change WithZero.exp _ < WithZero.exp (Multiplicative.toAdd k)
  rw [WithZero.exp_lt_exp]; omega

private lemma adicJet_mem_maximalIdeal_pow_val {k R κ : Type*} [CommRing k] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R] [Field κ] [Algebra k κ]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[k] κ)
    (s : κ →ₐ[k] AdicCompletion (IsLocalRing.maximalIdeal R) R)
    (hs : ((AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom)
    (n : ℕ) (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R ^ n) :
    Valued.v (HahnSeries.ofPowerSeries ℤ κ (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs r)) ≤
      WithZero.exp (-(n : ℤ)) := by
  rw [hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
  obtain ⟨q, rfl⟩ := hr
  rw [map_mul, map_pow, IsDiscreteValuationRing.adicJet_uniformizer]
  exact (mem_laurent_exp_neg_iff n _).mpr ⟨IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs q, rfl⟩

private lemma adicCompletionAlgEquiv_symm_sub_algebraMap_mul {k R κ : Type*} [CommRing k]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R] [CommRing κ]
    [Algebra k κ] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (eRes : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[k] κ)
    (s : κ →ₐ[k] AdicCompletion (IsLocalRing.maximalIdeal R) R)
    (hs : ((AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R)).restrictScalars k).comp s =
      eRes.symm.toAlgHom) (n : ℕ) (f : κ⟦X⟧) :
    ∃ (r : R) (q : κ⟦X⟧),
      (IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm f -
        algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) r =
        algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) (ϖ ^ n) *
          (IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm q := by
  have heq := PowerSeries.eq_X_pow_mul_shift_add_trunc n f
  let e := IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (IsLocalRing.powerSeriesTruncEvalAlgHom ϖ hϖ s n ((f.trunc n : κ[X]) : κ⟦X⟧))
  let z := e.symm ((f.trunc n : κ[X]) : κ⟦X⟧) -
    algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) r
  have htz : IsLocalRing.powerSeriesTruncEvalAlgHom ϖ hϖ s n (e z) = 0 := by
    rw [← IsLocalRing.evalₐ_powerSeriesToAdicCompletion ϖ hϖ s n (e z),
      ← IsDiscreteValuationRing.adicCompletionAlgEquiv_symm_apply ϖ hϖ eRes s hs (e z),
      AlgEquiv.symm_apply_apply, map_sub, IsDiscreteValuationRing.adicCompletionAlgEquiv_symm_apply,
      IsLocalRing.evalₐ_powerSeriesToAdicCompletion, ← hr, AdicCompletion.algebraMap_apply,
      AdicCompletion.evalₐ_of, Algebra.algebraMap_self_apply, sub_self]
  have hgz_coeff : ∀ j < n, PowerSeries.coeff j (e z) = 0 := by
    intro j hj
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have hfac : IsLocalRing.powerSeriesTruncEvalAlgHom ϖ hϖ s (j + 1) (e z) = 0 := by
        have hcomp :=
          AlgHom.congr_fun (IsLocalRing.factor_powerSeriesTruncEvalAlgHom ϖ hϖ s hj) (e z)
        rw [AlgHom.comp_apply, htz, map_zero] at hcomp
        exact hcomp.symm
      rw [IsLocalRing.powerSeriesTruncEvalAlgHom_apply, Finset.sum_eq_single j] at hfac
      · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
          (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) (j + 1)
            (s (PowerSeries.coeff j (e z))))
        rw [← hc, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hfac
        have hc_mem :=
          TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_of_mul_pow_mem_maximalIdeal_pow_succ
            ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hϖ) hfac
        have h1 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ 1) c =
            AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) 1
              (s (PowerSeries.coeff j (e z))) := by
          rw [← AdicCompletion.factor_evalₐ (Nat.succ_pos j), ← hc, Ideal.Quotient.factor_mk]
        have hev1 : AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R)
            (s (PowerSeries.coeff j (e z))) = 0 := by
          change Ideal.Quotient.factor (Ideal.pow_le_self one_ne_zero)
            (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) 1
              (s (PowerSeries.coeff j (e z)))) = 0
          rw [← h1, Ideal.Quotient.factor_mk (Ideal.pow_le_self one_ne_zero) c,
            Ideal.Quotient.eq_zero_iff_mem]
          exact hc_mem
        have hsj := DFunLike.congr_fun hs (PowerSeries.coeff j (e z))
        exact eRes.symm.injective (by
          change eRes.symm.toAlgHom (PowerSeries.coeff j (e z)) = eRes.symm.toAlgHom 0
          rw [← hsj, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hev1, map_zero])
      · intro i hi hij
        have hijlt : i < j := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hij
        rw [ih i hijlt (lt_trans hijlt hj), map_zero, map_zero, zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hmem
  let q0 : κ⟦X⟧ := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) (e z)
  have hgz_eq : e z = PowerSeries.X ^ n * q0 := by
    ext m; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hm
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hm]
    · exact hgz_coeff m (not_le.mp hm)
  have hxpow : e.symm (PowerSeries.X ^ n) =
      algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) (ϖ ^ n) := by
    rw [map_pow, map_pow, IsDiscreteValuationRing.adicCompletionAlgEquiv_symm_apply,
      IsLocalRing.powerSeriesToAdicCompletion_X]
  refine ⟨r, (PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) f) + q0, ?_⟩
  rw [map_add, mul_add, ← hxpow, ← map_mul, ← map_mul, ← hgz_eq, e.symm_apply_apply]
  conv_lhs => rw [heq, map_add]; rw [add_sub_assoc]

private lemma nonarchimedeanRingLaurent (κ : Type*) [Field κ] : NonarchimedeanRing κ⸨X⸩ where
  is_nonarchimedean U hU := by
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero κ⸨X⸩ ℤᵐ⁰).mem_iff.mp hU
    exact ⟨⟨Valued.v.restrict.ltAddSubgroup γ, Valued.isOpen_ball κ⸨X⸩ γ.1⟩, fun x hx ↦ hγ hx⟩

private lemma adicCompletionLiftToAdicComplete_compat {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I ≤ J.comap φ) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp ((Ideal.quotientMap (J ^ n) φ
      ((Ideal.pow_right_mono hφ n).trans (Ideal.le_comap_pow φ n))).comp
      (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (J ^ m) φ
        ((Ideal.pow_right_mono hφ m).trans (Ideal.le_comap_pow φ m))).comp
        (AdicCompletion.evalₐ I m).toRingHom := by
  ext x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← AdicCompletion.factor_evalₐ hle x, ← hr, Ideal.Quotient.factor_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

private noncomputable def adicCompletionLiftToAdicComplete {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) [IsAdicComplete J S] (φ : R →+* S) (hφ : I ≤ J.comap φ) :
    AdicCompletion I R →+* S :=
  IsAdicComplete.liftRingHom J _ (fun hle ↦ adicCompletionLiftToAdicComplete_compat I J φ hφ hle)

private lemma adicCompletionLiftToAdicComplete_of {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) [IsAdicComplete J S] (φ : R →+* S) (hφ : I ≤ J.comap φ) (r : R) :
    adicCompletionLiftToAdicComplete I J φ hφ (AdicCompletion.of I R r) = φ r := by
  rw [IsHausdorff.eq_iff_smodEq (I := J)]
  intro n
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
    Submodule.restrictScalars_self, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    adicCompletionLiftToAdicComplete,
    IsAdicComplete.mk_liftRingHom J _
      (fun hle ↦ adicCompletionLiftToAdicComplete_compat I J φ hφ hle)]
  simp [AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

private lemma adicCompletionLiftToAdicComplete_mem_pow {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) [IsAdicComplete J S] (φ : R →+* S) (hφ : I ≤ J.comap φ)
    {n : ℕ} {x : AdicCompletion I R} (hx : AdicCompletion.evalₐ I n x = 0) :
    adicCompletionLiftToAdicComplete I J φ hφ x ∈ J ^ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, adicCompletionLiftToAdicComplete,
    IsAdicComplete.mk_liftRingHom J _
      (fun hle ↦ adicCompletionLiftToAdicComplete_compat I J φ hφ hle)]
  simp [hx]

section DVRLaurentSetup

variable {k R κ : Type*} [CommRing k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra k R] [Field κ] [Algebra k κ] (ϖ : R)
  (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
  (eRes : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[k] κ)
  (s : κ →ₐ[k] AdicCompletion (IsLocalRing.maximalIdeal R) R)
  (hs : ((AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R)).restrictScalars k).comp s =
    eRes.symm.toAlgHom)

private lemma dvrToLaurent_φ_data :
    let _ := (IsLocalRing.maximalIdeal R).adicTopology
    let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
    let _ : NonarchimedeanRing κ⸨X⸩ := nonarchimedeanRingLaurent κ
    let φ : R →+* κ⸨X⸩ :=
      (algebraMap κ⟦X⟧ κ⸨X⸩).comp (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs).toRingHom
    ContinuousAt φ 0 ∧
      ∃ hu : IsUnit (φ ϖ),
        IsBounded (Submonoid.closure ((fun t ↦ φ t * ↑hu.unit⁻¹) '' (∅ : Set R)) : Set κ⸨X⸩) := by
  intro _ _ _ φ
  have hφ_cont : ContinuousAt φ 0 := by
    rw [continuousAt_def]
    intro U hU
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero κ⸨X⸩ ℤᵐ⁰).mem_iff.mp (by simpa using hU)
    obtain ⟨n, hn⟩ := exists_nat_exp_neg_lt_valueGroup γ
    refine Filter.mem_of_superset
      (((IsLocalRing.maximalIdeal R).openAddSubgroup n).isOpen.mem_nhds (Ideal.zero_mem _))
      fun r hr ↦ hγ (hn _ ?_)
    simpa [φ, LaurentSeries.coe_algebraMap] using
      adicJet_mem_maximalIdeal_pow_val ϖ hϖ eRes s hs n r hr
  have hφ_unit : IsUnit (φ ϖ) := by
    change IsUnit ((algebraMap κ⟦X⟧ κ⸨X⸩) (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs ϖ))
    rw [IsDiscreteValuationRing.adicJet_uniformizer]
    exact IsLocalization.map_units κ⸨X⸩ ⟨PowerSeries.X, Submonoid.mem_powers PowerSeries.X⟩
  refine ⟨hφ_cont, hφ_unit, ?_⟩
  rw [Set.image_empty, Submonoid.closure_empty, Submonoid.coe_bot]
  exact TauCeti.Huber.isBounded_singleton (1 : κ⸨X⸩)

/-- Forward ring homomorphism `UniformSpace.Completion (Localization.Away ϖ) →+* κ⸨X⸩` for an
equicharacteristic DVR `R` with uniformizer `ϖ`. -/
@[nolint defsWithUnderscore]
noncomputable def dvrPairOfDefinition_toLaurent :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    UniformSpace.Completion (Localization.Away ϖ) →+* κ⸨X⸩ := by
  intro _ _ _
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  let _ : NonarchimedeanRing κ⸨X⸩ := nonarchimedeanRingLaurent κ
  let hd := dvrToLaurent_φ_data ϖ hϖ eRes s hs
  exact toCompletionLoc_universalContinuousLiftOfSet (dvrPairOfDefinition R) ∅ ϖ
    (Localization.Away ϖ) (dvrPairOfDefinition_hasDenominatorPower R ϖ hϖ)
    hd.1 hd.2.choose hd.2.choose_spec

/-- Continuity of `dvrPairOfDefinition_toLaurent`. -/
theorem dvrPairOfDefinition_toLaurent_continuous :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    Continuous (dvrPairOfDefinition_toLaurent ϖ hϖ eRes s hs) := by
  intro _ _ _
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  let _ : NonarchimedeanRing κ⸨X⸩ := nonarchimedeanRingLaurent κ
  let hd := dvrToLaurent_φ_data ϖ hϖ eRes s hs
  exact toCompletionLoc_universalContinuousLiftOfSet_continuous (dvrPairOfDefinition R) ∅ ϖ
    (Localization.Away ϖ) (dvrPairOfDefinition_hasDenominatorPower R ϖ hϖ)
    hd.1 hd.2.choose hd.2.choose_spec

/-- Compatibility of `dvrPairOfDefinition_toLaurent` with `toCompletionLoc` and
`IsDiscreteValuationRing.adicJet`. -/
@[simp]
theorem dvrPairOfDefinition_toLaurent_comp :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    (dvrPairOfDefinition_toLaurent ϖ hϖ eRes s hs).comp
      (dvrPairOfDefinition_toCompletionLoc R ϖ hϖ) =
      (algebraMap κ⟦X⟧ κ⸨X⸩).comp (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs).toRingHom := by
  intro _ _ _
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  let _ : NonarchimedeanRing κ⸨X⸩ := nonarchimedeanRingLaurent κ
  let hd := dvrToLaurent_φ_data ϖ hϖ eRes s hs
  exact toCompletionLoc_universalContinuousLiftOfSet_comp (dvrPairOfDefinition R) ∅ ϖ
    (Localization.Away ϖ) (dvrPairOfDefinition_hasDenominatorPower R ϖ hϖ)
    hd.1 hd.2.choose hd.2.choose_spec

private noncomputable def dvrFromLaurent_bundle :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    { Ψ : κ⸨X⸩ →+* UniformSpace.Completion (Localization.Away ϖ) //
      Continuous Ψ ∧
      Ψ.comp (dvrPairOfDefinition_toLaurent ϖ hϖ eRes s hs) =
        RingHom.id (UniformSpace.Completion (Localization.Away ϖ)) ∧
      (dvrPairOfDefinition_toLaurent ϖ hϖ eRes s hs).comp Ψ = RingHom.id κ⸨X⸩ } := by
  intro _ _ _
  let _ := (IsLocalRing.maximalIdeal R).adicTopology
  let _ := (IsLocalRing.maximalIdeal R).nonarchimedean.toIsTopologicalRing
  let hden := dvrPairOfDefinition_hasDenominatorPower R ϖ hϖ
  let P := dvrPairOfDefinition R
  let Q := P.localizationUniform ∅ ϖ (Localization.Away ϖ) hden
  let ι₀ : R →+* P.ringOfDefinition :=
    (RingHom.id R).codRestrict P.ringOfDefinition fun _ ↦ trivial
  let ι₁ : P.ringOfDefinition →+* Q.ringOfDefinition :=
    ((P.locSubring ∅ ϖ (Localization.Away ϖ)).subtype.comp
      (P.toLocSubring ∅ ϖ (Localization.Away ϖ))).codRestrict Q.ringOfDefinition fun a ↦ by
      rw [P.localizationUniform_ringOfDefinition]; exact (P.toLocSubring _ _ _ a).2
  let toQ : R →+* Q.completionRingOfDefinition := Q.toCompletionRingOfDefinition.comp (ι₁.comp ι₀)
  have htoQ_coe (r : R) : (toQ r : UniformSpace.Completion (Localization.Away ϖ)) =
      P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden r := by
    dsimp [toQ]
    rw [PairOfDefinition.toCompletionRingOfDefinition_apply]
    change ((P.toLocSubring ∅ ϖ (Localization.Away ϖ) ⟨r, _⟩ : Localization.Away ϖ) :
      UniformSpace.Completion (Localization.Away ϖ)) = _
    rw [PairOfDefinition.toLocSubring_apply, PairOfDefinition.toCompletionLoc_apply]
  have htoQ_ideal : IsLocalRing.maximalIdeal R ≤ Q.completionIdeal.comap toQ := by
    intro r hr
    change toQ r ∈ Q.completionIdeal
    dsimp [toQ]
    apply Q.toCompletionRingOfDefinition_mem_completionIdeal
    rw [P.mem_localizationUniform_idealOfDefinition, P.locIdeal_def]
    exact Ideal.mem_map_of_mem _
      ((dvrPairOfDefinition_mem_idealOfDefinition R ⟨r, Subring.mem_top r⟩).mpr hr)
  have _ : IsAdicComplete Q.completionIdeal Q.completionRingOfDefinition :=
    Q.isAdicComplete_completionIdeal
  let lift := adicCompletionLiftToAdicComplete (IsLocalRing.maximalIdeal R) Q.completionIdeal
    toQ htoQ_ideal
  let liftPS : κ⟦X⟧ →+* UniformSpace.Completion (Localization.Away ϖ) :=
    Q.completionRingOfDefinition.subtype.comp
      (lift.comp (IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm.toRingHom)
  have hlift_map (r : R) :
      (lift (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) r) :
        UniformSpace.Completion (Localization.Away ϖ)) =
        P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden r := by
    rw [AdicCompletion.algebraMap_apply]
    change (adicCompletionLiftToAdicComplete (IsLocalRing.maximalIdeal R) _ toQ _
      (AdicCompletion.of _ R r) : UniformSpace.Completion (Localization.Away ϖ)) = _
    rw [adicCompletionLiftToAdicComplete_of]
    exact htoQ_coe r
  have hliftPS_jet (r : R) : liftPS (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs r) =
      P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden r := by
    change (lift ((IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm
      (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs r)) :
      UniformSpace.Completion (Localization.Away ϖ)) = _
    rw [IsDiscreteValuationRing.adicJet_apply, AlgEquiv.symm_apply_apply]
    exact hlift_map r
  have hunitX : IsUnit (liftPS PowerSeries.X) := by
    have hx := hliftPS_jet ϖ
    rw [IsDiscreteValuationRing.adicJet_uniformizer] at hx
    rw [hx, PairOfDefinition.toCompletionLoc_apply]
    exact (IsLocalization.Away.algebraMap_isUnit ϖ).map UniformSpace.Completion.coeRingHom
  let Ψ : κ⸨X⸩ →+* UniformSpace.Completion (Localization.Away ϖ) :=
    IsLocalization.Away.lift PowerSeries.X hunitX
  have hΨ_coe (f : κ⟦X⟧) : Ψ (algebraMap κ⟦X⟧ κ⸨X⸩ f) = liftPS f :=
    IsLocalization.Away.lift_eq PowerSeries.X hunitX f
  have hΨ_cont : Continuous Ψ := by
    apply continuous_of_continuousAt_zero
    rw [continuousAt_def]
    intro U hU
    obtain ⟨n, -, hn⟩ := Q.hasBasis_nhds_zero_completion.mem_iff.mp (by simpa using hU)
    let γ₀ : (Valued.v : Valuation κ⸨X⸩ ℤᵐ⁰).ValueGroup₀ˣ :=
      Units.mk0 (Valued.v.restrict (HahnSeries.single (n : ℤ) (1 : κ))) (by
        rw [← pos_iff_ne_zero, Valuation.restrict_pos_iff, pos_iff_ne_zero]
        change Valued.v (HahnSeries.single (n : ℤ) (1 : κ)) ≠ 0
        rw [LaurentSeries.valuation_single_zpow]; exact WithZero.exp_ne_zero)
    refine Filter.mem_of_superset
      ((Valued.hasBasis_nhds_zero κ⸨X⸩ ℤᵐ⁰).mem_of_mem (i := γ₀) trivial) fun f hf ↦ ?_
    have hvf : Valued.v f ≤ WithZero.exp (-(n : ℤ)) := by
      have hlt := (Valuation.restrict_lt_iff_lt_embedding (Valued.v : Valuation κ⸨X⸩ ℤᵐ⁰)).mp hf
      have hγ₀ : MonoidWithZeroHom.ValueGroup₀.embedding γ₀.1 = WithZero.exp (-(n : ℤ)) := by
        rw [show γ₀.1 = Valued.v.restrict (HahnSeries.single (n : ℤ) (1 : κ)) from rfl,
          Valuation.embedding_restrict]
        exact LaurentSeries.valuation_single_zpow κ n
      exact le_of_lt (hγ₀ ▸ hlt)
    obtain ⟨g, rfl⟩ := (mem_laurent_exp_neg_iff n f).mp hvf
    apply hn
    rw [show Ψ (HahnSeries.ofPowerSeries ℤ κ (PowerSeries.X ^ n * g)) =
        liftPS (PowerSeries.X ^ n * g) from hΨ_coe _]
    have hev : AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n
        ((IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm
          (PowerSeries.X ^ n * g)) = 0 := by
      rw [IsDiscreteValuationRing.adicCompletionAlgEquiv_symm_apply,
        IsLocalRing.evalₐ_powerSeriesToAdicCompletion,
        IsLocalRing.powerSeriesTruncEvalAlgHom_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hc0 : PowerSeries.coeff j (PowerSeries.X ^ n * g) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff]
        intro hle; have := Finset.mem_range.mp hj; omega
      rw [hc0, map_zero, map_zero, zero_mul]
    have hmem := adicCompletionLiftToAdicComplete_mem_pow (IsLocalRing.maximalIdeal R)
      Q.completionIdeal toQ htoQ_ideal hev
    rwa [Q.completionIdeal_pow, Q.mem_completionIdealImageIdeal_iff] at hmem
  let Φ := dvrPairOfDefinition_toLaurent ϖ hϖ eRes s hs
  have hΨΦ : Ψ.comp Φ = RingHom.id _ := by
    refine PairOfDefinition.completion_locTopology_ringHom_ext_of_continuous
      P ∅ ϖ (Localization.Away ϖ) hden (Ψ.comp Φ) (RingHom.id _)
      (hΨ_cont.comp (dvrPairOfDefinition_toLaurent_continuous ϖ hϖ eRes s hs)) continuous_id ?_
    rw [RingHom.comp_assoc, dvrPairOfDefinition_toLaurent_comp, RingHom.id_comp]
    ext r
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hΨ_coe]; exact hliftPS_jet r
  have hΦΨ : Φ.comp Ψ = RingHom.id κ⸨X⸩ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : κ⟦X⟧))
      (RingHom.ext fun f ↦ ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, hΨ_coe f]
    by_contra hne
    have hsub0 : Φ (liftPS f) - algebraMap κ⟦X⟧ κ⸨X⸩ f ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp
      ((Valuation.ne_zero_iff (Valued.v : Valuation κ⸨X⸩ ℤᵐ⁰)).mpr hsub0)
    let n : ℕ := Int.toNat (1 - Multiplicative.toAdd k)
    suffices hle : Valued.v (Φ (liftPS f) - algebraMap κ⟦X⟧ κ⸨X⸩ f) ≤
        WithZero.exp (-(n : ℤ)) by
      have hlt : WithZero.exp (-(n : ℤ)) <
          Valued.v (Φ (liftPS f) - algebraMap κ⟦X⟧ κ⸨X⸩ f) := by
        rw [← hk]; change WithZero.exp _ < WithZero.exp (Multiplicative.toAdd k)
        rw [WithZero.exp_lt_exp]; omega
      exact lt_irrefl _ (lt_of_lt_of_le hlt hle)
    obtain ⟨r, q, hrq⟩ := adicCompletionAlgEquiv_symm_sub_algebraMap_mul ϖ hϖ eRes s hs n f
    have hlift_sub : liftPS f - P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden r =
        P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden (ϖ ^ n) * liftPS q := by
      rw [← hlift_map r, ← hlift_map (ϖ ^ n)]
      have hsub' := congrArg Q.completionRingOfDefinition.subtype
        (show lift ((IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm f) -
            lift (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) r) =
            lift (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) (ϖ ^ n)) *
            lift ((IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm q) by
          rw [← map_sub, ← map_mul, hrq])
      simpa [liftPS] using hsub'
    have hΦr : Φ (P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden r) =
        algebraMap κ⟦X⟧ κ⸨X⸩ (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs r) :=
      RingHom.congr_fun (dvrPairOfDefinition_toLaurent_comp ϖ hϖ eRes s hs) r
    have hΦϖ : Φ (P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden (ϖ ^ n)) =
        algebraMap κ⟦X⟧ κ⸨X⸩ (PowerSeries.X ^ n) := by
      have h : Φ (P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden (ϖ ^ n)) =
          algebraMap κ⟦X⟧ κ⸨X⸩ (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs (ϖ ^ n)) :=
        RingHom.congr_fun (dvrPairOfDefinition_toLaurent_comp ϖ hϖ eRes s hs) (ϖ ^ n)
      rw [h, map_pow, IsDiscreteValuationRing.adicJet_uniformizer, map_pow]
    have h_eq : Φ (liftPS f) - algebraMap κ⟦X⟧ κ⸨X⸩ f =
        algebraMap κ⟦X⟧ κ⸨X⸩ (PowerSeries.X ^ n) * (Φ (liftPS q) - algebraMap κ⟦X⟧ κ⸨X⸩ q) := by
      have hdiff_f : algebraMap κ⟦X⟧ κ⸨X⸩ (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs r) -
          algebraMap κ⟦X⟧ κ⸨X⸩ f =
          -(algebraMap κ⟦X⟧ κ⸨X⸩ (PowerSeries.X ^ n) * algebraMap κ⟦X⟧ κ⸨X⸩ q) := by
        rw [IsDiscreteValuationRing.adicJet_apply, ← map_sub, ← map_mul, ← map_neg]
        congr 1
        have hsub := congrArg (IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs) hrq
        rw [map_sub, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
          map_pow, map_pow, IsDiscreteValuationRing.adicCompletionAlgEquiv_uniformizer] at hsub
        linear_combination -hsub
      have hΦlift := congrArg Φ hlift_sub
      rw [map_sub, map_mul, hΦr, hΦϖ] at hΦlift
      linear_combination hΦlift + hdiff_f
    have hval_bd : Valued.v (Φ (liftPS q)) ≤ 1 := by
      have hq_mem : liftPS q ∈ Q.completionRingOfDefinition :=
        (lift ((IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs).symm q)).2
      rw [Q.mem_completionRingOfDefinition_iff] at hq_mem; dsimp only [Q] at hq_mem
      rw [P.localizationUniform_ringOfDefinition] at hq_mem
      have hsub_val : Φ '' (UniformSpace.Completion.coe' ''
          (P.locSubring ∅ ϖ (Localization.Away ϖ) : Set _)) ⊆
          ((Valued.v : Valuation κ⸨X⸩ ℤᵐ⁰).valuationSubring : Set κ⸨X⸩) := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [P.locSubring_empty, SetLike.mem_coe, Subring.mem_map] at hy
        obtain ⟨r₀, _, rfl⟩ := hy
        have hΦr₀ : Φ (P.toCompletionLoc ∅ ϖ (Localization.Away ϖ) hden r₀) =
            algebraMap κ⟦X⟧ κ⸨X⸩ (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs r₀) :=
          RingHom.congr_fun (dvrPairOfDefinition_toLaurent_comp ϖ hϖ eRes s hs) r₀
        rw [← PairOfDefinition.toCompletionLoc_apply P ∅ ϖ (Localization.Away ϖ) hden r₀, hΦr₀,
          SetLike.mem_coe, Valuation.mem_valuationSubring_iff]
        exact (LaurentSeries.val_le_one_iff_eq_coe κ _).mpr ⟨_, rfl⟩
      have hmap_mem : Φ (liftPS q) ∈ closure (Φ '' (UniformSpace.Completion.coe' ''
          (P.locSubring ∅ ϖ (Localization.Away ϖ) : Set _))) :=
        image_closure_subset_closure_image
          (dvrPairOfDefinition_toLaurent_continuous ϖ hϖ eRes s hs : Continuous Φ)
          (Set.mem_image_of_mem Φ hq_mem)
      exact (Valued.isClosed_valuationSubring κ⸨X⸩).closure_subset_iff.mpr hsub_val hmap_mem
    have hval_int : Valued.v (algebraMap κ⟦X⟧ κ⸨X⸩ q) ≤ 1 :=
      (LaurentSeries.val_le_one_iff_eq_coe κ _).mpr ⟨q, rfl⟩
    rw [h_eq, map_mul, show Valued.v (algebraMap κ⟦X⟧ κ⸨X⸩ (PowerSeries.X ^ n)) =
        WithZero.exp (-(n : ℤ)) from by
      rw [LaurentSeries.coe_algebraMap, PowerSeries.coe_pow, LaurentSeries.valuation_X_pow]]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Valued.v.map_sub_le hval_bd hval_int) zero_le) (mul_one _).le
  exact ⟨Ψ, hΨ_cont, hΨΦ, hΦΨ⟩

/-- Backward ring homomorphism `κ⸨X⸩ →+* UniformSpace.Completion (Localization.Away ϖ)` for an
equicharacteristic DVR `R` with uniformizer `ϖ`. -/
@[nolint defsWithUnderscore]
noncomputable def dvrPairOfDefinition_fromLaurent :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    κ⸨X⸩ →+* UniformSpace.Completion (Localization.Away ϖ) := by
  intro _ _ _; exact (dvrFromLaurent_bundle ϖ hϖ eRes s hs).1

/-- Continuity of `dvrPairOfDefinition_fromLaurent`. -/
theorem dvrPairOfDefinition_fromLaurent_continuous :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    Continuous (dvrPairOfDefinition_fromLaurent ϖ hϖ eRes s hs) := by
  intro _ _ _; exact (dvrFromLaurent_bundle ϖ hϖ eRes s hs).2.1

/-- Canonical ring isomorphism identifying the completed rational localization
`UniformSpace.Completion (Localization.Away ϖ)` of an equicharacteristic discrete valuation ring
`R` (with `dvrPairOfDefinition R` and uniformizer `ϖ`) with the formal Laurent series field
`κ⸨X⸩`. -/
@[nolint defsWithUnderscore]
noncomputable def dvrPairOfDefinition_completion_eq_laurent :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    UniformSpace.Completion (Localization.Away ϖ) ≃+* κ⸨X⸩ := by
  intro _ _ _
  exact RingEquiv.ofRingHom (dvrPairOfDefinition_toLaurent ϖ hϖ eRes s hs)
    (dvrPairOfDefinition_fromLaurent ϖ hϖ eRes s hs)
    (dvrFromLaurent_bundle ϖ hϖ eRes s hs).2.2.2 (dvrFromLaurent_bundle ϖ hϖ eRes s hs).2.2.1

/-- Forward continuity of `dvrPairOfDefinition_completion_eq_laurent`. -/
theorem dvrPairOfDefinition_completion_eq_laurent_continuous :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    Continuous (dvrPairOfDefinition_completion_eq_laurent ϖ hϖ eRes s hs) := by
  intro _ _ _; exact dvrPairOfDefinition_toLaurent_continuous ϖ hϖ eRes s hs

/-- Inverse continuity of `dvrPairOfDefinition_completion_eq_laurent`. -/
theorem dvrPairOfDefinition_completion_eq_laurent_continuous_symm :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    Continuous (dvrPairOfDefinition_completion_eq_laurent ϖ hϖ eRes s hs).symm := by
  intro _ _ _; exact dvrPairOfDefinition_fromLaurent_continuous ϖ hϖ eRes s hs

/-- Homeomorphism of topological rings identifying
`UniformSpace.Completion (Localization.Away ϖ)` with `κ⸨X⸩`. -/
@[nolint defsWithUnderscore]
noncomputable def dvrPairOfDefinition_completion_homeomorph_laurent :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    UniformSpace.Completion (Localization.Away ϖ) ≃ₜ κ⸨X⸩ := by
  intro _ _ _
  exact ⟨(dvrPairOfDefinition_completion_eq_laurent ϖ hϖ eRes s hs).toEquiv,
    dvrPairOfDefinition_completion_eq_laurent_continuous ϖ hϖ eRes s hs,
    dvrPairOfDefinition_completion_eq_laurent_continuous_symm ϖ hϖ eRes s hs⟩

/-- Compatibility of `dvrPairOfDefinition_completion_eq_laurent` with `toCompletionLoc` and
`IsDiscreteValuationRing.adicJet`. -/
theorem dvrPairOfDefinition_completion_eq_laurent_toCompletionLoc (r : R) :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    dvrPairOfDefinition_completion_eq_laurent ϖ hϖ eRes s hs
      (dvrPairOfDefinition_toCompletionLoc R ϖ hϖ r) =
      algebraMap κ⟦X⟧ κ⸨X⸩ (IsDiscreteValuationRing.adicJet ϖ hϖ eRes s hs r) := by
  intro _ _ _; exact RingHom.congr_fun (dvrPairOfDefinition_toLaurent_comp ϖ hϖ eRes s hs) r

/-- Compatibility of the inverse of `dvrPairOfDefinition_completion_eq_laurent` with
`IsDiscreteValuationRing.adicCompletionAlgEquiv`. -/
theorem dvrPairOfDefinition_completion_eq_laurent_symm_adicCompletionAlgEquiv (r : R) :
    let _ := dvrPairOfDefinition_locUniformSpace R ϖ hϖ
    let _ := dvrPairOfDefinition_isUniformAddGroup R ϖ hϖ
    let _ := dvrPairOfDefinition_isTopologicalRing R ϖ hϖ
    (dvrPairOfDefinition_completion_eq_laurent ϖ hϖ eRes s hs).symm
      (algebraMap κ⟦X⟧ κ⸨X⸩
        (IsDiscreteValuationRing.adicCompletionAlgEquiv ϖ hϖ eRes s hs
          (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) r))) =
      dvrPairOfDefinition_toCompletionLoc R ϖ hϖ r := by
  intro _ _ _
  rw [← IsDiscreteValuationRing.adicJet_apply,
    ← dvrPairOfDefinition_completion_eq_laurent_toCompletionLoc ϖ hϖ eRes s hs r,
    RingEquiv.symm_apply_apply]

end DVRLaurentSetup

end DVRCompletionLaurent

section Witnesses

/-- Residue-field identification `(k⟦X⟧ ⧸ IsLocalRing.maximalIdeal k⟦X⟧) ≃ₐ[k] k` via
`PowerSeries.constantCoeff`. -/
@[nolint defsWithUnderscore]
noncomputable def dvrPairOfDefinition_powerSeriesResidueEquiv (k : Type*) [Field k] :
    (k⟦X⟧ ⧸ IsLocalRing.maximalIdeal k⟦X⟧) ≃ₐ[k] k :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal k⟦X⟧)
      ({ toRingHom := PowerSeries.constantCoeff
         commutes' := fun c ↦ by simp [PowerSeries.algebraMap_eq] } : k⟦X⟧ →ₐ[k] k)
      (fun f hf ↦ by
        rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hf
        obtain ⟨q, rfl⟩ := hf
        change PowerSeries.constantCoeff (PowerSeries.X * q) = 0; simp))
    ⟨fun x y hxy ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq, PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton]
      have hsub : PowerSeries.constantCoeff (f - g) = 0 := by
        change PowerSeries.constantCoeff f = PowerSeries.constantCoeff g at hxy
        rw [map_sub, hxy, sub_self]
      exact ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (f - g), by
        simpa [hsub, map_zero, sub_zero] using PowerSeries.sub_const_eq_X_mul_shift (f - g)⟩,
     fun c ↦ ⟨Ideal.Quotient.mk _ (PowerSeries.C c), by
       change PowerSeries.constantCoeff (PowerSeries.C c) = c; simp⟩⟩

/-- Concrete non-vacuity witness instantiating `dvrPairOfDefinition` and
`dvrPairOfDefinition_completion_eq_laurent` on `k⟦X⟧` with uniformizer `PowerSeries.X`. -/
@[nolint defsWithUnderscore]
noncomputable def dvrPairOfDefinition_powerSeriesWitness (k : Type*) [Field k] :
    let _ := dvrPairOfDefinition_locUniformSpace k⟦X⟧ _ PowerSeries.maximalIdeal_eq_span_X
    let _ := dvrPairOfDefinition_isUniformAddGroup k⟦X⟧ _ PowerSeries.maximalIdeal_eq_span_X
    let _ := dvrPairOfDefinition_isTopologicalRing k⟦X⟧ _ PowerSeries.maximalIdeal_eq_span_X
    UniformSpace.Completion (Localization.Away (PowerSeries.X : k⟦X⟧)) ≃+* k⸨X⸩ := by
  intro _ _ _
  exact dvrPairOfDefinition_completion_eq_laurent (PowerSeries.X : k⟦X⟧)
    PowerSeries.maximalIdeal_eq_span_X (dvrPairOfDefinition_powerSeriesResidueEquiv k)
    (Algebra.ofId k (AdicCompletion (IsLocalRing.maximalIdeal k⟦X⟧) k⟦X⟧))
    (IsDiscreteValuationRing.rationalSection_comp_evalOne _)

/-- Concrete `Presentation` refinement witness on `ℤ` equipped with the discrete topology. -/
theorem presentation_discreteIntRefinementWitness :
    let _ : TopologicalSpace ℤ := ⊥
    let _ : DiscreteTopology ℤ := ⟨rfl⟩
    let _ : IsTopologicalRing ℤ := by infer_instance
    let P := PairOfDefinition.discrete ℤ
    let hden : ∀ T : Finset ℤ, P.HasDenominatorPower T 2 (Localization.Away (2 : ℤ)) := fun T ↦
      (hasDenominatorPower_iff P _ 2 (Localization.Away (2 : ℤ))).mpr ⟨1, fun b hb ↦ by
        rw [pow_one, PairOfDefinition.discrete_idealOfDefinition] at hb
        rw [hb]; simp [divBy_zero]⟩
    let p : Presentation P := ⟨{1}, 2, hden {1}⟩
    let q : Presentation P := ⟨{1, 2}, 2, hden {1, 2}⟩
    p ≤ q := by
  intro _ _ _ P _ p q
  refine Presentation.le_def.mpr ⟨1, (mul_one 2).symm, fun t ht ↦ ?_⟩
  rw [Finset.mem_singleton] at ht; subst ht; dsimp [q]; simp

end Witnesses

end
end Condensed.HuberLocCompletionInterop
