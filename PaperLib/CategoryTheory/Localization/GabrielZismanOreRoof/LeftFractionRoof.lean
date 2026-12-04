/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Sigma

/-!
# Gabriel–Zisman Left Calculus of Fractions, Roof Categories, and Finite-Colimit Exactness

This module develops the Gabriel–Zisman theory of left calculi of fractions on an arbitrary
category `C`, the cospan roof equivalence relation and roof composition laws, the strict
1-universal and full 2-universal properties of the roof localization category, exact criteria for
morphism equality and invertibility (including the two-out-of-six saturation theorem), the
filtered colimit presentation of localized Hom-sets in full universe generality, exactness with
respect to finite colimits without assuming finite cocompleteness of `C`, and positive and
negative sharpness witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
directly on Mathlib's canonical `MorphismProperty.HasLeftCalculusOfFractions`,
`MorphismProperty.LeftFraction`, `MorphismProperty.LeftFractionRel`,
`MorphismProperty.LeftFraction.Localization`, `CategoryTheory.IsFiltered`, and
`CategoryTheory.Limits.PreservesFiniteColimits` carriers.

## Main Definitions and Results

* `CategoryTheory.GaloisFractionJoyal.LeftCalculusOfFractions`: left calculus of fractions on a
  morphism property `W`.
* `CategoryTheory.GaloisFractionJoyal.leftCalculusOfFractions_iff`: four-axiom Gabriel–Zisman
  characterization (identities, composition, left Ore square completion, left coequalizing
  cancellation).
* `CategoryTheory.GaloisFractionJoyal.leftCalculusOfFractions_inverseImage_iff_of_equivalence`:
  invariance of left calculus of fractions along equivalences of categories.
* `CategoryTheory.GaloisFractionJoyal.leftFractionRel_iff` and
  `CategoryTheory.GaloisFractionJoyal.leftFractionRel_equivalence`: cospan roof equivalence
  relation without zigzag explosion.
* `CategoryTheory.GaloisFractionJoyal.idRoof`,
  `CategoryTheory.GaloisFractionJoyal.leftFraction_comp₀_rel_congr`, and
  `CategoryTheory.GaloisFractionJoyal.leftFraction_comp₀_assoc`: identity roof, congruence, and
  associativity of roof composition.
* `CategoryTheory.GaloisFractionJoyal.gabrielZisman_roofCategory_universalProp`: inversion, strict
  1-universal property, unique lifting of natural isomorphisms, and full 2-universal equivalence
  for the roof category.
* `CategoryTheory.GaloisFractionJoyal.gabrielZisman_map_eq_iff`,
  `CategoryTheory.GaloisFractionJoyal.gabrielZisman_isIso_iff_saturated`,
  `CategoryTheory.GaloisFractionJoyal.IsLeftTwoOutOfSixSaturated`, and
  `CategoryTheory.GaloisFractionJoyal.gabrielZisman_isIso_iff_mem_of_twoOutOfSix`: exact equality
  and two-out-of-six saturation criteria in any localization.
* `CategoryTheory.GaloisFractionJoyal.UnderW`,
  `CategoryTheory.GaloisFractionJoyal.isFiltered_underW`,
  `CategoryTheory.GaloisFractionJoyal.homDiagram`,
  `CategoryTheory.GaloisFractionJoyal.homDiagramCoconeIsColimit`, and
  `CategoryTheory.GaloisFractionJoyal.homEquivFilteredColimit`: filteredness of `Y ↓ W` and the
  filtered colimit presentation of localized Hom-sets.
* `CategoryTheory.GaloisFractionJoyal.gabrielZisman_localization_preservesFiniteColimits` and
  `CategoryTheory.GaloisFractionJoyal.preservesFiniteColimits_of_isLocalization`: Gabriel–Zisman
  exactness with respect to all finite colimits.
* `CategoryTheory.GaloisFractionJoyal.witness_nat_top_leftCalculusOfFractions`,
  `CategoryTheory.GaloisFractionJoyal.fin3NonSaturatedW`,
  `CategoryTheory.GaloisFractionJoyal.witness_fin3_leftCalculusOfFractions`,
  `CategoryTheory.GaloisFractionJoyal.witness_fin3_zeroToOne_isIso_in_localization`,
  `CategoryTheory.GaloisFractionJoyal.SpanPoset`, and
  `CategoryTheory.GaloisFractionJoyal.witness_spanPoset_not_leftCalculusOfFractions`: positive
  non-vacuity, non-saturated saturation witness, and negative Ore-failure witness.

## References

* P. Gabriel and M. Zisman, *Calculus of Fractions and Homotopy Theory*, Springer, 1967.
-/

public section

namespace CategoryTheory.GaloisFractionJoyal

open CategoryTheory

universe u₁ v₁ u₂ v₂ u₃ v₃

/-! ### Left Calculus of Fractions and Axiom Characterization -/

section Axioms

variable {C : Type u₁} [Category.{v₁} C]

/-- A class of morphisms `W` in `C` admits a Gabriel–Zisman left calculus of fractions. -/
abbrev LeftCalculusOfFractions (W : MorphismProperty C) : Prop :=
  W.HasLeftCalculusOfFractions

/-- Definitional unfolding of `LeftCalculusOfFractions`. -/
theorem leftCalculusOfFractions_def (W : MorphismProperty C) :
    LeftCalculusOfFractions W = W.HasLeftCalculusOfFractions :=
  rfl

/-- Four-axiom Gabriel–Zisman characterization of a left calculus of fractions:
identities, closure under composition, left Ore square completion, and left coequalizing
cancellation. -/
theorem leftCalculusOfFractions_iff (W : MorphismProperty C) :
    LeftCalculusOfFractions W ↔
      (∀ X : C, W (𝟙 X)) ∧
      (∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)) ∧
      (∀ ⦃X' X Y : C⦄ (s : X' ⟶ X) (f : X' ⟶ Y), W s →
        ∃ (Y' : C) (f' : X ⟶ Y') (s' : Y ⟶ Y'), W s' ∧ s ≫ f' = f ≫ s') ∧
      (∀ ⦃X' X Y : C⦄ (f₁ f₂ : X ⟶ Y) (s : X' ⟶ X), W s → s ≫ f₁ = s ≫ f₂ →
        ∃ (Y' : C) (t : Y ⟶ Y'), W t ∧ f₁ ≫ t = f₂ ≫ t) := by
  constructor
  · intro h
    refine ⟨fun X => h.id_mem X, fun _ _ _ f g hf hg => h.comp_mem f g hf hg, ?_, ?_⟩
    · intro X' X Y s f hs
      obtain ⟨ψ, hψ⟩ := h.exists_leftFraction (MorphismProperty.RightFraction.mk s hs f)
      exact ⟨ψ.Y', ψ.f, ψ.s, ψ.hs, hψ.symm⟩
    · intro X' X Y f₁ f₂ s hs hcomm
      obtain ⟨Y', t, ht, heq⟩ := h.ext f₁ f₂ s hs hcomm
      exact ⟨Y', t, ht, heq⟩
  · rintro ⟨hid, hcomp, hore, hcancel⟩
    have : W.ContainsIdentities := ⟨hid⟩
    have : W.IsStableUnderComposition := ⟨fun f g hf hg => hcomp f g hf hg⟩
    have : W.IsMultiplicative := ⟨⟩
    refine ⟨?_, ?_⟩
    · intro X Y φ
      obtain ⟨Y', f', s', hs', hcomm⟩ := hore φ.s φ.f φ.hs
      exact ⟨MorphismProperty.LeftFraction.mk f' s' hs', hcomm.symm⟩
    · intro X' X Y f₁ f₂ s hs hcomm
      obtain ⟨Y', t, ht, heq⟩ := hcancel f₁ f₂ s hs hcomm
      exact ⟨Y', t, ht, heq⟩

private theorem leftCalculusOfFractions_inverseImage_of_equivalence
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (W : MorphismProperty D) [W.RespectsIso]
    (hW : LeftCalculusOfFractions W) :
    LeftCalculusOfFractions (W.inverseImage e.functor) := by
  rw [leftCalculusOfFractions_iff] at hW ⊢
  obtain ⟨hid, hcomp, hore, hcancel⟩ := hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    change W (e.functor.map (𝟙 X))
    rw [Functor.map_id]
    exact hid (e.functor.obj X)
  · intro X Y Z f g hf hg
    change W (e.functor.map (f ≫ g))
    rw [Functor.map_comp]
    exact hcomp _ _ hf hg
  · intro X' X Y s f hs
    obtain ⟨Z, f', s', hs', hcomm⟩ := hore (e.functor.map s) (e.functor.map f) hs
    let Y' : C := e.inverse.obj Z
    let f'' : X ⟶ Y' := e.functor.preimage (f' ≫ e.counitInv.app Z)
    let s'' : Y ⟶ Y' := e.functor.preimage (s' ≫ e.counitInv.app Z)
    refine ⟨Y', f'', s'', ?_, ?_⟩
    · change W (e.functor.map s'')
      rw [Functor.map_preimage]
      exact (W.cancel_right_of_respectsIso s' (e.counitInv.app Z)).2 hs'
    · apply e.functor.map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
        ← Category.assoc, hcomm, Category.assoc]
  · intro X' X Y f₁ f₂ s hs hcomm
    have hcomm' : e.functor.map s ≫ e.functor.map f₁ = e.functor.map s ≫ e.functor.map f₂ := by
      rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
    obtain ⟨Z, t', ht', heq⟩ :=
      hcancel (e.functor.map f₁) (e.functor.map f₂) (e.functor.map s) hs hcomm'
    let Y' : C := e.inverse.obj Z
    let t : Y ⟶ Y' := e.functor.preimage (t' ≫ e.counitInv.app Z)
    refine ⟨Y', t, ?_, ?_⟩
    · change W (e.functor.map t)
      rw [Functor.map_preimage]
      exact (W.cancel_right_of_respectsIso t' (e.counitInv.app Z)).2 ht'
    · apply e.functor.map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, ← Category.assoc, heq,
        Category.assoc]

private theorem inverseImage_inverse_functor_eq
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (W : MorphismProperty D) [W.RespectsIso] :
    (W.inverseImage e.functor).inverseImage e.inverse = W := by
  ext X Y f
  change W (e.functor.map (e.inverse.map f)) ↔ W f
  rw [e.fun_inv_map X Y f]
  rw [W.cancel_left_of_respectsIso (e.counit.app X),
    W.cancel_right_of_respectsIso f (e.counitInv.app Y)]

/-- Invariance of left calculus of fractions under categorical equivalences for
isomorphism-invariant morphism classes. -/
theorem leftCalculusOfFractions_inverseImage_iff_of_equivalence
    {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (W : MorphismProperty D) [W.RespectsIso] :
    LeftCalculusOfFractions (W.inverseImage e.functor) ↔ LeftCalculusOfFractions W := by
  constructor
  · intro h
    have : (W.inverseImage e.functor).RespectsIso := inferInstance
    have hinv := leftCalculusOfFractions_inverseImage_of_equivalence e.symm
      (W.inverseImage e.functor) h
    have heq : (W.inverseImage e.functor).inverseImage e.symm.functor = W :=
      inverseImage_inverse_functor_eq e W
    rwa [heq] at hinv
  · exact leftCalculusOfFractions_inverseImage_of_equivalence e W

end Axioms

/-! ### Cospan Roof Equivalence and Roof Composition -/

section Roofs

variable {C : Type u₁} [Category.{v₁} C]

/-- Unpacking of the cospan roof equivalence relation on left fractions. -/
theorem leftFractionRel_iff {W : MorphismProperty C} {X Y : C}
    (z₁ z₂ : W.LeftFraction X Y) :
    MorphismProperty.LeftFractionRel z₁ z₂ ↔
      ∃ (Z : C) (t₁ : z₁.Y' ⟶ Z) (t₂ : z₂.Y' ⟶ Z),
        z₁.s ≫ t₁ = z₂.s ≫ t₂ ∧ z₁.f ≫ t₁ = z₂.f ≫ t₂ ∧ W (z₁.s ≫ t₁) := by
  constructor
  · rintro ⟨Z, t₁, t₂, hst, hft, ht⟩
    exact ⟨Z, t₁, t₂, hst, hft, ht⟩
  · rintro ⟨Z, t₁, t₂, hst, hft, ht⟩
    exact ⟨Z, t₁, t₂, hst, hft, ht⟩

/-- When `W` admits a left calculus of fractions, the cospan roof relation is an equivalence
relation on `W.LeftFraction X Y` without requiring zigzag chains. -/
theorem leftFractionRel_equivalence (W : MorphismProperty C)
    [LeftCalculusOfFractions W] (X Y : C) :
    _root_.Equivalence (MorphismProperty.LeftFractionRel (W := W) (X := X) (Y := Y)) :=
  MorphismProperty.equivalenceLeftFractionRel W X Y

/-- The identity roof `(𝟙 X, 𝟙 X)` on an object `X` when `W` contains identities. -/
@[expose]
def idRoof (W : MorphismProperty C) [W.ContainsIdentities] (X : C) :
    W.LeftFraction X X :=
  MorphismProperty.LeftFraction.ofHom W (𝟙 X)

/-- Definitional unfolding of `idRoof`. -/
theorem idRoof_def (W : MorphismProperty C) [W.ContainsIdentities] (X : C) :
    idRoof W X = MorphismProperty.LeftFraction.ofHom W (𝟙 X) :=
  rfl

/-- The apex of `idRoof W X` is `X`. -/
@[simp]
theorem idRoof_Y' (W : MorphismProperty C) [W.ContainsIdentities] (X : C) :
    (idRoof W X).Y' = X :=
  rfl

/-- The numerator of `idRoof W X` is `𝟙 X`. -/
@[simp]
theorem idRoof_f (W : MorphismProperty C) [W.ContainsIdentities] (X : C) :
    (idRoof W X).f = 𝟙 X :=
  rfl

/-- The denominator of `idRoof W X` is `𝟙 X`. -/
@[simp]
theorem idRoof_s (W : MorphismProperty C) [W.ContainsIdentities] (X : C) :
    (idRoof W X).s = 𝟙 X :=
  rfl

/-- Left unit law for roof composition with `idRoof`. -/
theorem leftFraction_comp₀_idRoof_left {W : MorphismProperty C} [LeftCalculusOfFractions W]
    {X Y : C} (z : W.LeftFraction X Y) (w : W.LeftFraction (idRoof W X).Y' z.Y')
    (hw : z.f ≫ w.s = (idRoof W X).s ≫ w.f) :
    MorphismProperty.LeftFractionRel ((idRoof W X).comp₀ z w) z := by
  rw [← MorphismProperty.LeftFraction.Localization.homMk_eq_iff_leftFractionRel,
    ← MorphismProperty.LeftFraction.Localization.homMk_comp_homMk (idRoof W X) z w hw]
  exact Category.id_comp (MorphismProperty.LeftFraction.Localization.homMk z)

/-- Right unit law for roof composition with `idRoof`. -/
theorem leftFraction_comp₀_idRoof_right {W : MorphismProperty C} [LeftCalculusOfFractions W]
    {X Y : C} (z : W.LeftFraction X Y) (w : W.LeftFraction z.Y' (idRoof W Y).Y')
    (hw : (idRoof W Y).f ≫ w.s = z.s ≫ w.f) :
    MorphismProperty.LeftFractionRel (z.comp₀ (idRoof W Y) w) z := by
  rw [← MorphismProperty.LeftFraction.Localization.homMk_eq_iff_leftFractionRel,
    ← MorphismProperty.LeftFraction.Localization.homMk_comp_homMk z (idRoof W Y) w hw]
  exact Category.comp_id (MorphismProperty.LeftFraction.Localization.homMk z)

/-- Roof composition respects cospan roof equivalence in both arguments independently of the choice
of left Ore completion squares. -/
theorem leftFraction_comp₀_rel_congr {W : MorphismProperty C} [LeftCalculusOfFractions W]
    {X Y Z : C} {z₁ z₁' : W.LeftFraction X Y} {z₂ z₂' : W.LeftFraction Y Z}
    (h₁ : MorphismProperty.LeftFractionRel z₁ z₁')
    (h₂ : MorphismProperty.LeftFractionRel z₂ z₂')
    (z₃ : W.LeftFraction z₁.Y' z₂.Y') (h₃ : z₂.f ≫ z₃.s = z₁.s ≫ z₃.f)
    (z₃' : W.LeftFraction z₁'.Y' z₂'.Y') (h₃' : z₂'.f ≫ z₃'.s = z₁'.s ≫ z₃'.f) :
    MorphismProperty.LeftFractionRel (z₁.comp₀ z₂ z₃) (z₁'.comp₀ z₂' z₃') := by
  rw [← MorphismProperty.LeftFraction.Localization.homMk_eq_iff_leftFractionRel,
    ← MorphismProperty.LeftFraction.Localization.homMk_comp_homMk z₁ z₂ z₃ h₃,
    ← MorphismProperty.LeftFraction.Localization.homMk_comp_homMk z₁' z₂' z₃' h₃',
    MorphismProperty.LeftFraction.Localization.homMk_eq_of_leftFractionRel z₁ z₁' h₁,
    MorphismProperty.LeftFraction.Localization.homMk_eq_of_leftFractionRel z₂ z₂' h₂]

/-- Associativity of roof composition up to cospan roof equivalence for any compatible choices of
left Ore completion squares. -/
theorem leftFraction_comp₀_assoc {W : MorphismProperty C} [LeftCalculusOfFractions W]
    {X₁ X₂ X₃ X₄ : C}
    (z₁ : W.LeftFraction X₁ X₂) (z₂ : W.LeftFraction X₂ X₃) (z₃ : W.LeftFraction X₃ X₄)
    (z₁₂ : W.LeftFraction z₁.Y' z₂.Y') (h₁₂ : z₂.f ≫ z₁₂.s = z₁.s ≫ z₁₂.f)
    (z₂₃ : W.LeftFraction z₂.Y' z₃.Y') (h₂₃ : z₃.f ≫ z₂₃.s = z₂.s ≫ z₂₃.f)
    (wL : W.LeftFraction (z₁.comp₀ z₂ z₁₂).Y' z₃.Y')
    (hwL : z₃.f ≫ wL.s = (z₁.comp₀ z₂ z₁₂).s ≫ wL.f)
    (wR : W.LeftFraction z₁.Y' (z₂.comp₀ z₃ z₂₃).Y')
    (hwR : (z₂.comp₀ z₃ z₂₃).f ≫ wR.s = z₁.s ≫ wR.f) :
    MorphismProperty.LeftFractionRel
      ((z₁.comp₀ z₂ z₁₂).comp₀ z₃ wL) (z₁.comp₀ (z₂.comp₀ z₃ z₂₃) wR) := by
  rw [← MorphismProperty.LeftFraction.Localization.homMk_eq_iff_leftFractionRel,
    ← MorphismProperty.LeftFraction.Localization.homMk_comp_homMk _ z₃ wL hwL,
    ← MorphismProperty.LeftFraction.Localization.homMk_comp_homMk z₁ z₂ z₁₂ h₁₂,
    Category.assoc,
    MorphismProperty.LeftFraction.Localization.homMk_comp_homMk z₂ z₃ z₂₃ h₂₃,
    MorphismProperty.LeftFraction.Localization.homMk_comp_homMk z₁ _ wR hwR]

end Roofs

/-! ### Universal Property of the Roof Category -/

section UniversalProperty

variable {C : Type u₁} [Category.{v₁} C]

/-- Gabriel–Zisman universal property of the roof localization category
`LeftFraction.Localization W` and its canonical functor `Q = LeftFraction.Localization.Q W`:
1. `Q` inverts every morphism in `W`;
2. strict 1-universal property: every functor `F : C ⥤ E` inverting `W` factors strictly uniquely
   as `Q ⋙ G`;
3. unique 2-cell lifting: every natural isomorphism `e : Q ⋙ G₁ ≅ Q ⋙ G₂` lifts uniquely to a
   natural isomorphism `η : G₁ ≅ G₂` with `isoWhiskerLeft Q η = e`;
4. 2-universal equivalence: precomposition with `Q` is fully faithful and induces an equivalence
   between `LeftFraction.Localization W ⥤ E` and `W.FunctorsInverting E`. -/
theorem gabrielZisman_roofCategory_universalProp (W : MorphismProperty C)
    [LeftCalculusOfFractions W] (E : Type u₂) [Category.{v₂} E] :
    let Q := MorphismProperty.LeftFraction.Localization.Q W
    W.IsInvertedBy Q ∧
      (∀ (F : C ⥤ E), W.IsInvertedBy F →
        ∃! (G : MorphismProperty.LeftFraction.Localization W ⥤ E), Q ⋙ G = F) ∧
      (∀ (G₁ G₂ : MorphismProperty.LeftFraction.Localization W ⥤ E)
        (e : Q ⋙ G₁ ≅ Q ⋙ G₂),
        ∃! (η : G₁ ≅ G₂), Functor.isoWhiskerLeft Q η = e) ∧
      (((Functor.whiskeringLeft C
            (MorphismProperty.LeftFraction.Localization W) E).obj Q).Full ∧
        ((Functor.whiskeringLeft C
            (MorphismProperty.LeftFraction.Localization W) E).obj Q).Faithful ∧
        (Localization.whiskeringLeftFunctor Q W E).IsEquivalence) := by
  intro Q
  let sup := MorphismProperty.LeftFraction.Localization.strictUniversalPropertyFixedTarget W E
  refine ⟨sup.inverts, ?_, ?_, ?_⟩
  · intro F hF
    refine ⟨sup.lift F hF, sup.fac F hF, ?_⟩
    intro G hG
    exact sup.uniq G (sup.lift F hF) (hG.trans (sup.fac F hF).symm)
  · intro G₁ G₂ e
    let ff := Localization.fullyFaithfulWhiskeringLeft Q W E
    let η : G₁ ≅ G₂ := ff.preimageIso e
    have hη : Functor.isoWhiskerLeft Q η = e := by
      ext X
      exact congrArg (fun τ : Q ⋙ G₁ ⟶ Q ⋙ G₂ => τ.app X) (ff.map_preimage e.hom)
    refine ⟨η, hη, ?_⟩
    intro η' hη'
    apply Iso.ext
    apply Localization.natTrans_ext Q W
    intro X
    have h1 := congrArg (fun i : Q ⋙ G₁ ≅ Q ⋙ G₂ => i.hom.app X) hη'
    have h2 := congrArg (fun i : Q ⋙ G₁ ≅ Q ⋙ G₂ => i.hom.app X) hη
    exact h1.trans h2.symm
  · exact ⟨Localization.full_whiskeringLeft Q W E,
      Localization.faithful_whiskeringLeft Q W E,
      inferInstance⟩

end UniversalProperty

/-! ### Morphism Equality and Two-out-of-Six Saturation -/

section Saturation

variable {C : Type u₁} [Category.{v₁} C]

/-- Exact criterion for equality of images of parallel morphisms in any localization when `W`
admits a left calculus of fractions. -/
theorem gabrielZisman_map_eq_iff {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [LeftCalculusOfFractions W] {X Y : C} (f g : X ⟶ Y) :
    L.map f = L.map g ↔ ∃ (Z : C) (t : Y ⟶ Z), W t ∧ f ≫ t = g ≫ t := by
  rw [MorphismProperty.map_eq_iff_postcomp L W f g]
  constructor
  · rintro ⟨Z, t, ht, hcomm⟩
    exact ⟨Z, t, ht, hcomm⟩
  · rintro ⟨Z, t, ht, hcomm⟩
    exact ⟨Z, t, ht, hcomm⟩

private theorem exists_postcomp_mem_of_isIso_map {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [LeftCalculusOfFractions W] {A B : C} (u : A ⟶ B) [IsIso (L.map u)] :
    ∃ (Z : C) (v : B ⟶ Z), W (u ≫ v) := by
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W (inv (L.map u))
  have heq : L.map (u ≫ φ.f) = L.map φ.s := by
    rw [Functor.map_comp, ← MorphismProperty.LeftFraction.map_comp_map_s φ L
      (Localization.inverts L W), ← hφ, IsIso.hom_inv_id_assoc]
  obtain ⟨Z, t, ht, hcomm⟩ := (gabrielZisman_map_eq_iff L W (u ≫ φ.f) φ.s).1 heq
  refine ⟨Z, φ.f ≫ t, ?_⟩
  rw [← Category.assoc, hcomm]
  exact W.comp_mem φ.s t φ.hs ht

/-- Two-out-of-six saturation criterion: in any localization along a left calculus of fractions,
`L.map f` is an isomorphism if and only if there exist `g` and `h` with `f ≫ g ∈ W` and
`g ≫ h ∈ W`. -/
theorem gabrielZisman_isIso_iff_saturated {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [LeftCalculusOfFractions W] {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔
      ∃ (Z Z' : C) (g : Y ⟶ Z) (h : Z ⟶ Z'), W (f ≫ g) ∧ W (g ≫ h) := by
  constructor
  · intro hf
    obtain ⟨Z, g, hfg⟩ := exists_postcomp_mem_of_isIso_map L W f
    have hIsoFg : IsIso (L.map (f ≫ g)) := Localization.inverts L W (f ≫ g) hfg
    have hIsoG : IsIso (L.map g) := by
      have hgEq : L.map g = inv (L.map f) ≫ L.map (f ≫ g) := by
        rw [Functor.map_comp, IsIso.inv_hom_id_assoc]
      rw [hgEq]
      infer_instance
    obtain ⟨Z', h, hgh⟩ := exists_postcomp_mem_of_isIso_map L W g
    exact ⟨Z, Z', g, h, hfg, hgh⟩
  · rintro ⟨Z, Z', g, h, hfg, hgh⟩
    have hIsoFg : IsIso (L.map f ≫ L.map g) := by
      rw [← Functor.map_comp]
      exact Localization.inverts L W (f ≫ g) hfg
    have hIsoGh : IsIso (L.map g ≫ L.map h) := by
      rw [← Functor.map_comp]
      exact Localization.inverts L W (g ≫ h) hgh
    let l : L.obj Z ⟶ L.obj Y := inv (L.map f ≫ L.map g) ≫ L.map f
    let r : L.obj Z ⟶ L.obj Y := L.map h ≫ inv (L.map g ≫ L.map h)
    have hlg : l ≫ L.map g = 𝟙 (L.obj Z) := by
      dsimp [l]
      rw [Category.assoc, IsIso.inv_hom_id]
    have hgr : L.map g ≫ r = 𝟙 (L.obj Y) := by
      dsimp [r]
      rw [← Category.assoc, IsIso.hom_inv_id]
    have hlr : l = r := by
      calc
        l = l ≫ 𝟙 (L.obj Y) := (Category.comp_id l).symm
        _ = l ≫ (L.map g ≫ r) := by rw [hgr]
        _ = (l ≫ L.map g) ≫ r := (Category.assoc l (L.map g) r).symm
        _ = r := by rw [hlg, Category.id_comp]
    have hIsoG : IsIso (L.map g) := ⟨⟨r, hgr, by rw [← hlr]; exact hlg⟩⟩
    have hfEq : L.map f = (L.map f ≫ L.map g) ≫ inv (L.map g) := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [hfEq]
    infer_instance

/-- A morphism property `W` is left two-out-of-six saturated if `f ≫ g ∈ W` and `g ≫ h ∈ W`
imply `f ∈ W`. -/
def IsLeftTwoOutOfSixSaturated (W : MorphismProperty C) : Prop :=
  ∀ ⦃A B C' D' : C⦄ (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D'),
    W (f ≫ g) → W (g ≫ h) → W f

/-- Definitional unfolding of `IsLeftTwoOutOfSixSaturated`. -/
theorem isLeftTwoOutOfSixSaturated_def (W : MorphismProperty C) :
    IsLeftTwoOutOfSixSaturated W =
      (∀ ⦃A B C' D' : C⦄ (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D'),
        W (f ≫ g) → W (g ≫ h) → W f) := by
  rfl

/-- Characterization of `IsLeftTwoOutOfSixSaturated`. -/
theorem isLeftTwoOutOfSixSaturated_iff (W : MorphismProperty C) :
    IsLeftTwoOutOfSixSaturated W ↔
      ∀ ⦃A B C' D' : C⦄ (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D'),
        W (f ≫ g) → W (g ≫ h) → W f := by
  rfl

/-- For a left calculus of fractions that is two-out-of-six saturated, a morphism becomes
invertible in any localization if and only if it belongs to `W`. -/
theorem gabrielZisman_isIso_iff_mem_of_twoOutOfSix {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [LeftCalculusOfFractions W] (hSat : IsLeftTwoOutOfSixSaturated W)
    {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ W f := by
  constructor
  · intro hf
    obtain ⟨Z, Z', g, h, hfg, hgh⟩ := (gabrielZisman_isIso_iff_saturated L W f).1 hf
    exact hSat f g h hfg hgh
  · exact Localization.inverts L W f

end Saturation

/-! ### Filtered Index Category and Hom-Set Colimit Presentation -/

section FilteredColimit

variable {C : Type u₁} [Category.{v₁} C]

/-- The category `Y ↓ W` of morphisms `s : Y ⟶ Z` belonging to `W` under a fixed object `Y`. -/
structure UnderW (W : MorphismProperty C) (Y : C) where
  /-- The target object `Z` of the morphism in `W`. -/
  right : C
  /-- The morphism `s : Y ⟶ Z`. -/
  hom : Y ⟶ right
  /-- Membership witness `W hom`. -/
  mem : W hom

/-- A morphism in `Y ↓ W` from `(Z₁, s₁)` to `(Z₂, s₂)` is a morphism `u : Z₁ ⟶ Z₂` satisfying
`s₁ ≫ u = s₂`. -/
@[ext]
structure UnderW.Hom {W : MorphismProperty C} {Y : C} (a b : UnderW W Y) where
  /-- The underlying morphism `a.right ⟶ b.right` in `C`. -/
  hom : a.right ⟶ b.right
  /-- Commutativity triangle `a.hom ≫ hom = b.hom`. -/
  w : a.hom ≫ hom = b.hom := by cat_disch

attribute [reassoc (attr := simp)] UnderW.Hom.w

/-- Category instance on `UnderW W Y`. -/
instance instCategoryUnderW (W : MorphismProperty C) (Y : C) : Category.{v₁} (UnderW W Y) where
  Hom a b := UnderW.Hom a b
  id a := ⟨𝟙 a.right, Category.comp_id a.hom⟩
  comp u v := ⟨u.hom ≫ v.hom, by rw [← Category.assoc, u.w, v.w]⟩
  id_comp u := by ext; exact Category.id_comp u.hom
  comp_id u := by ext; exact Category.comp_id u.hom
  assoc u v w := by ext; exact Category.assoc u.hom v.hom w.hom

/-- The underlying morphism of an identity in `UnderW W Y`. -/
@[simp]
theorem UnderW.id_hom {W : MorphismProperty C} {Y : C} (a : UnderW W Y) :
    UnderW.Hom.hom (𝟙 a) = 𝟙 a.right :=
  rfl

/-- The underlying morphism of a composite in `UnderW W Y`. -/
@[simp]
theorem UnderW.comp_hom {W : MorphismProperty C} {Y : C} {a b c : UnderW W Y}
    (u : a ⟶ b) (v : b ⟶ c) :
    UnderW.Hom.hom (u ≫ v) = u.hom ≫ v.hom :=
  rfl

/-- When `W` admits a left calculus of fractions, the index category `Y ↓ W` is filtered for every
object `Y` of `C`. -/
theorem isFiltered_underW (W : MorphismProperty C) [LeftCalculusOfFractions W] (Y : C) :
    IsFiltered (UnderW W Y) where
  nonempty := ⟨⟨Y, 𝟙 Y, W.id_mem Y⟩⟩
  cocone_objs a b := by
    obtain ⟨ψ, hψ⟩ := MorphismProperty.HasLeftCalculusOfFractions.exists_leftFraction
      (MorphismProperty.RightFraction.mk a.hom a.mem b.hom)
    let c : UnderW W Y := ⟨ψ.Y', b.hom ≫ ψ.s, W.comp_mem b.hom ψ.s b.mem ψ.hs⟩
    exact ⟨c, ⟨ψ.f, hψ.symm⟩, ⟨ψ.s, rfl⟩, trivial⟩
  cocone_maps {a b} u₁ u₂ := by
    have hcomm : a.hom ≫ u₁.hom = a.hom ≫ u₂.hom := u₁.w.trans u₂.w.symm
    obtain ⟨Z, t, ht, heq⟩ :=
      MorphismProperty.HasLeftCalculusOfFractions.ext u₁.hom u₂.hom a.hom a.mem hcomm
    let c : UnderW W Y := ⟨Z, b.hom ≫ t, W.comp_mem b.hom t b.mem ht⟩
    refine ⟨c, ⟨t, rfl⟩, ?_⟩
    exact UnderW.Hom.ext heq

/-- The diagram `H_{X, Y} : (Y ↓ W) ⥤ Type (max u₁ v₁)` sending `(Z, s)` to `ULift (X ⟶ Z)` and a
morphism `u` to post-composition with `u`. Using `ULift.{u₁}` places the diagram in the same
universe as `LeftFraction.Localization.Hom W X Y` in full universe generality. -/
@[expose]
def homDiagram (W : MorphismProperty C) (X Y : C) :
    UnderW W Y ⥤ Type (max u₁ v₁) where
  obj (a : UnderW W Y) := ULift.{u₁} (X ⟶ a.right)
  map {a b : UnderW W Y} (u : a ⟶ b) := TypeCat.ofHom fun f => ULift.up (f.down ≫ u.hom)
  map_id _ := by
    ext ⟨f⟩
    exact Category.comp_id f
  map_comp u v := by
    ext ⟨f⟩
    exact (Category.assoc f u.hom v.hom).symm

/-- Object action of `homDiagram`. -/
theorem homDiagram_obj (W : MorphismProperty C) (X Y : C) (a : UnderW W Y) :
    (homDiagram W X Y).obj a = ULift.{u₁} (X ⟶ a.right) :=
  rfl

/-- Morphism action of `homDiagram`. -/
@[simp]
theorem homDiagram_map (W : MorphismProperty C) (X Y : C) {a b : UnderW W Y}
    (u : a ⟶ b) (f : (homDiagram W X Y).obj a) :
    (homDiagram W X Y).map u f = ULift.up (f.down ≫ u.hom) :=
  rfl

/-- The canonical cocone on `homDiagram W X Y` with nadir `Hom(Q X, Q Y)` in the roof category. -/
@[expose]
noncomputable def homDiagramCocone (W : MorphismProperty C) [LeftCalculusOfFractions W]
    (X Y : C) : Limits.Cocone (homDiagram W X Y) where
  pt := (MorphismProperty.LeftFraction.Localization.Q W).obj X ⟶
    (MorphismProperty.LeftFraction.Localization.Q W).obj Y
  ι :=
    { app := fun a => TypeCat.ofHom fun f =>
        MorphismProperty.LeftFraction.Localization.homMk
          (MorphismProperty.LeftFraction.mk f.down a.hom a.mem)
      naturality := fun a b u => by
        ext ⟨f⟩
        change MorphismProperty.LeftFraction.Localization.homMk
            (MorphismProperty.LeftFraction.mk (f ≫ u.hom) b.hom b.mem) =
          MorphismProperty.LeftFraction.Localization.homMk
            (MorphismProperty.LeftFraction.mk f a.hom a.mem)
        apply MorphismProperty.LeftFraction.Localization.homMk_eq_of_leftFractionRel
        refine ⟨b.right, 𝟙 b.right, u.hom, ?_, ?_, ?_⟩
        · simp only [Category.comp_id, u.w]
        · simp only [Category.comp_id]
        · simpa only [Category.comp_id] using b.mem }

/-- The nadir of `homDiagramCocone W X Y` is `Q X ⟶ Q Y`. -/
theorem homDiagramCocone_pt (W : MorphismProperty C) [LeftCalculusOfFractions W] (X Y : C) :
    (homDiagramCocone W X Y).pt =
      ((MorphismProperty.LeftFraction.Localization.Q W).obj X ⟶
        (MorphismProperty.LeftFraction.Localization.Q W).obj Y) :=
  rfl

/-- Component formula of `homDiagramCocone W X Y`. -/
theorem homDiagramCocone_ι_app (W : MorphismProperty C) [LeftCalculusOfFractions W]
    (X Y : C) (a : UnderW W Y) (f : (homDiagram W X Y).obj a) :
    (homDiagramCocone W X Y).ι.app a f =
      MorphismProperty.LeftFraction.Localization.homMk
        (MorphismProperty.LeftFraction.mk f.down a.hom a.mem) :=
  rfl

/-- The canonical cocone `homDiagramCocone W X Y` is a colimit cocone in `Type (max u₁ v₁)`
in full universe generality. -/
noncomputable def homDiagramCoconeIsColimit (W : MorphismProperty C)
    [LeftCalculusOfFractions W] (X Y : C) :
    Limits.IsColimit (homDiagramCocone W X Y) where
  desc s :=
    let fn : MorphismProperty.LeftFraction.Localization.Hom W X Y → s.pt :=
      Quot.lift (fun z : W.LeftFraction X Y => s.ι.app ⟨z.Y', z.s, z.hs⟩ (ULift.up z.f)) (by
        rintro z₁ z₂ ⟨Z, t₁, t₂, hst, hft, ht⟩
        let c : UnderW W Y := ⟨Z, z₁.s ≫ t₁, ht⟩
        let u₁ : (⟨z₁.Y', z₁.s, z₁.hs⟩ : UnderW W Y) ⟶ c := ⟨t₁, rfl⟩
        let u₂ : (⟨z₂.Y', z₂.s, z₂.hs⟩ : UnderW W Y) ⟶ c := ⟨t₂, hst.symm⟩
        have h1 := congrArg (fun φ => φ (ULift.up z₁.f)) (s.w u₁)
        have h2 := congrArg (fun φ => φ (ULift.up z₂.f)) (s.w u₂)
        change s.ι.app c (ULift.up (z₁.f ≫ t₁)) = s.ι.app ⟨z₁.Y', z₁.s, z₁.hs⟩ (ULift.up z₁.f) at h1
        change s.ι.app c (ULift.up (z₂.f ≫ t₂)) = s.ι.app ⟨z₂.Y', z₂.s, z₂.hs⟩ (ULift.up z₂.f) at h2
        rw [← h1, ← h2, hft])
    TypeCat.ofHom fn
  fac s a := by
    ext ⟨f⟩
    rfl
  uniq s m hm := by
    ext x
    obtain ⟨z, rfl⟩ := MorphismProperty.LeftFraction.Localization.Hom.mk_surjective x
    exact congrArg (fun φ => φ (ULift.up z.f)) (hm ⟨z.Y', z.s, z.hs⟩)

/-- Whenever `homDiagram W X Y` admits a colimit in sets (in particular, whenever `C` is small),
there is a canonical bijection between `Hom(Q X, Q Y)` and `colimit (homDiagram W X Y)`. -/
noncomputable def homEquivFilteredColimit (W : MorphismProperty C)
    [LeftCalculusOfFractions W] (X Y : C) [Limits.HasColimit (homDiagram W X Y)] :
    ((MorphismProperty.LeftFraction.Localization.Q W).obj X ⟶
      (MorphismProperty.LeftFraction.Localization.Q W).obj Y) ≃
      Limits.colimit (homDiagram W X Y) :=
  (Limits.IsColimit.coconePointUniqueUpToIso
    (homDiagramCoconeIsColimit W X Y)
    (Limits.colimit.isColimit (homDiagram W X Y))).toEquiv

/-- Action of `homEquivFilteredColimit` on the class of a left fraction. -/
@[simp]
theorem homEquivFilteredColimit_homMk (W : MorphismProperty C)
    [LeftCalculusOfFractions W] {X Y : C} [Limits.HasColimit (homDiagram W X Y)]
    (z : W.LeftFraction X Y) :
    homEquivFilteredColimit W X Y (MorphismProperty.LeftFraction.Localization.homMk z) =
      Limits.colimit.ι (homDiagram W X Y) ⟨z.Y', z.s, z.hs⟩ (ULift.up z.f) :=
  congrArg (fun φ => φ (ULift.up z.f))
    (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (homDiagramCoconeIsColimit W X Y)
      (Limits.colimit.isColimit (homDiagram W X Y))
      ⟨z.Y', z.s, z.hs⟩)

end FilteredColimit

/-! ### Exactness: Preservation of Finite Colimits -/

section Exactness

variable {C : Type u₁} [Category.{v₁} C]

private theorem exists_common_denominator_fin {W : MorphismProperty C}
    [LeftCalculusOfFractions W] {ι : Type*} [Finite ι]
    (X : ι → C) (Y : C)
    (lam : ∀ i : ι, (MorphismProperty.LeftFraction.Localization.Q W).obj (X i) ⟶
      (MorphismProperty.LeftFraction.Localization.Q W).obj Y) :
    ∃ (B : UnderW W Y) (f : ∀ i : ι, X i ⟶ B.right),
      ∀ i : ι, lam i =
        (MorphismProperty.LeftFraction.Localization.Q W).map (f i) ≫
          MorphismProperty.LeftFraction.Localization.Qinv B.hom B.mem := by
  classical
  have := Fintype.ofFinite ι
  have hFilt : IsFiltered (UnderW W Y) := isFiltered_underW W Y
  let rep : ∀ i : ι, W.LeftFraction (X i) Y := fun i =>
    (MorphismProperty.LeftFraction.Localization.Hom.mk_surjective (lam i)).choose
  have hrep : ∀ i : ι, lam i = MorphismProperty.LeftFraction.Localization.homMk (rep i) :=
    fun i => (MorphismProperty.LeftFraction.Localization.Hom.mk_surjective (lam i)).choose_spec
  let a : ι → UnderW W Y := fun i => ⟨(rep i).Y', (rep i).s, (rep i).hs⟩
  let O : Finset (UnderW W Y) := Finset.univ.image a
  obtain ⟨B, hB⟩ := IsFiltered.sup_objs_exists O
  let u : ∀ i : ι, a i ⟶ B := fun i =>
    (hB (Finset.mem_image_of_mem a (Finset.mem_univ i))).some
  refine ⟨B, fun i => (rep i).f ≫ (u i).hom, fun i => ?_⟩
  rw [hrep i, MorphismProperty.LeftFraction.Localization.Q_map_comp_Qinv]
  apply MorphismProperty.LeftFraction.Localization.homMk_eq_of_leftFractionRel
  refine ⟨B.right, (u i).hom, 𝟙 B.right, ?_, ?_, ?_⟩
  · simpa only [Category.comp_id] using (u i).w
  · simp only [Category.comp_id]
  · rw [(u i).w]
    exact B.mem

private theorem exists_common_equalizer_fin {W : MorphismProperty C}
    [LeftCalculusOfFractions W] {ι : Type*} [Finite ι]
    {B : C} (X : ι → C) (g₁ g₂ : ∀ i : ι, X i ⟶ B)
    (h : ∀ i : ι, (MorphismProperty.LeftFraction.Localization.Q W).map (g₁ i) =
      (MorphismProperty.LeftFraction.Localization.Q W).map (g₂ i)) :
    ∃ E : UnderW W B, ∀ i : ι, g₁ i ≫ E.hom = g₂ i ≫ E.hom := by
  classical
  have := Fintype.ofFinite ι
  have hFilt : IsFiltered (UnderW W B) := isFiltered_underW W B
  have hex : ∀ i : ι, ∃ d : UnderW W B, g₁ i ≫ d.hom = g₂ i ≫ d.hom := by
    intro i
    obtain ⟨Z, t, ht, hcomm⟩ :=
      (gabrielZisman_map_eq_iff (MorphismProperty.LeftFraction.Localization.Q W) W
        (g₁ i) (g₂ i)).1 (h i)
    exact ⟨⟨Z, t, ht⟩, hcomm⟩
  let d : ι → UnderW W B := fun i => (hex i).choose
  have hd : ∀ i : ι, g₁ i ≫ (d i).hom = g₂ i ≫ (d i).hom := fun i => (hex i).choose_spec
  let O : Finset (UnderW W B) := Finset.univ.image d
  obtain ⟨E, hE⟩ := IsFiltered.sup_objs_exists O
  refine ⟨E, fun i => ?_⟩
  let v : d i ⟶ E := (hE (Finset.mem_image_of_mem d (Finset.mem_univ i))).some
  calc
    g₁ i ≫ E.hom = g₁ i ≫ ((d i).hom ≫ v.hom) := by rw [v.w]
    _ = (g₁ i ≫ (d i).hom) ≫ v.hom := (Category.assoc _ _ _).symm
    _ = (g₂ i ≫ (d i).hom) ≫ v.hom := by rw [hd i]
    _ = g₂ i ≫ ((d i).hom ≫ v.hom) := Category.assoc _ _ _
    _ = g₂ i ≫ E.hom := by rw [v.w]

private theorem q_map_comp_qinv_comp {W : MorphismProperty C} [LeftCalculusOfFractions W]
    {Y B E : C} (w₀ : Y ⟶ B) (hw₀ : W w₀) (t : B ⟶ E) (ht : W t) :
    (MorphismProperty.LeftFraction.Localization.Q W).map t ≫
        MorphismProperty.LeftFraction.Localization.Qinv (w₀ ≫ t) (W.comp_mem w₀ t hw₀ ht) =
      MorphismProperty.LeftFraction.Localization.Qinv w₀ hw₀ := by
  let Q := MorphismProperty.LeftFraction.Localization.Q W
  have hIso : IsIso (Q.map w₀) := Localization.inverts Q W w₀ hw₀
  rw [← cancel_epi (Q.map w₀), ← Functor.map_comp_assoc,
    MorphismProperty.LeftFraction.Localization.Qiso_hom_inv_id,
    MorphismProperty.LeftFraction.Localization.Qiso_hom_inv_id]

private theorem exists_desc_of_finCategory {W : MorphismProperty C}
    [LeftCalculusOfFractions W] {J : Type} [SmallCategory J] [FinCategory J]
    {K : J ⥤ C} {c : Limits.Cocone K} (hc : Limits.IsColimit c)
    (s : Limits.Cocone (K ⋙ MorphismProperty.LeftFraction.Localization.Q W)) :
    ∃ m : ((MorphismProperty.LeftFraction.Localization.Q W).mapCocone c).pt ⟶ s.pt,
      ∀ j : J, ((MorphismProperty.LeftFraction.Localization.Q W).mapCocone c).ι.app j ≫ m =
        s.ι.app j := by
  let Y : C := s.pt
  obtain ⟨B, f, hf⟩ := exists_common_denominator_fin (W := W) K.obj Y (fun j => s.ι.app j)
  let MorJ := Σ (j j' : J), (j ⟶ j')
  have hMorEq : ∀ α : MorJ,
      (MorphismProperty.LeftFraction.Localization.Q W).map (K.map α.2.2 ≫ f α.2.1) =
        (MorphismProperty.LeftFraction.Localization.Q W).map (f α.1) := by
    rintro ⟨j, j', α⟩
    have hw : (MorphismProperty.LeftFraction.Localization.Q W).map (K.map α) ≫
        ((MorphismProperty.LeftFraction.Localization.Q W).map (f j') ≫
          MorphismProperty.LeftFraction.Localization.Qinv B.hom B.mem) =
        (MorphismProperty.LeftFraction.Localization.Q W).map (f j) ≫
          MorphismProperty.LeftFraction.Localization.Qinv B.hom B.mem := by
      rw [← hf j', ← hf j]
      exact s.w α
    rw [← Functor.map_comp_assoc] at hw
    exact (cancel_mono (MorphismProperty.LeftFraction.Localization.Qinv B.hom B.mem)).1 hw
  obtain ⟨E, hE⟩ := exists_common_equalizer_fin (W := W)
    (fun α : MorJ => K.obj α.1)
    (fun α : MorJ => K.map α.2.2 ≫ f α.2.1)
    (fun α : MorJ => f α.1) hMorEq
  let c' : Limits.Cocone K :=
    { pt := E.right
      ι :=
        { app := fun j => f j ≫ E.hom
          naturality := fun j j' α => by
            dsimp
            rw [Category.comp_id, ← Category.assoc]
            exact hE ⟨j, j', α⟩ } }
  let d : c.pt ⟶ E.right := hc.desc c'
  let m : (MorphismProperty.LeftFraction.Localization.Q W).obj c.pt ⟶
      (MorphismProperty.LeftFraction.Localization.Q W).obj Y :=
    (MorphismProperty.LeftFraction.Localization.Q W).map d ≫
      MorphismProperty.LeftFraction.Localization.Qinv (B.hom ≫ E.hom)
        (W.comp_mem B.hom E.hom B.mem E.mem)
  refine ⟨m, fun j => ?_⟩
  change (MorphismProperty.LeftFraction.Localization.Q W).map (c.ι.app j) ≫
      ((MorphismProperty.LeftFraction.Localization.Q W).map d ≫
        MorphismProperty.LeftFraction.Localization.Qinv (B.hom ≫ E.hom)
          (W.comp_mem B.hom E.hom B.mem E.mem)) =
    s.ι.app j
  rw [← Functor.map_comp_assoc, hc.fac c' j]
  dsimp [c']
  rw [Functor.map_comp, Category.assoc,
    q_map_comp_qinv_comp B.hom B.mem E.hom E.mem, ← hf j]

private noncomputable def isColimit_mapCocone_of_finCategory {W : MorphismProperty C}
    [LeftCalculusOfFractions W] {J : Type} [SmallCategory J] [FinCategory J]
    {K : J ⥤ C} {c : Limits.Cocone K} (hc : Limits.IsColimit c) :
    Limits.IsColimit ((MorphismProperty.LeftFraction.Localization.Q W).mapCocone c) where
  desc s := (exists_desc_of_finCategory hc s).choose
  fac s j := (exists_desc_of_finCategory hc s).choose_spec j
  uniq s m hm := by
    let Q := MorphismProperty.LeftFraction.Localization.Q W
    let Y : C := s.pt
    let m₀ : Q.obj c.pt ⟶ Q.obj Y := (exists_desc_of_finCategory hc s).choose
    have hm₀ : ∀ j : J, Q.map (c.ι.app j) ≫ m₀ = s.ι.app j :=
      (exists_desc_of_finCategory hc s).choose_spec
    let m' : Q.obj c.pt ⟶ Q.obj Y := m
    obtain ⟨P, g, hg⟩ := exists_common_denominator_fin (W := W)
      (fun _ : Bool => c.pt) Y (fun b : Bool => if b then m' else m₀)
    have hmEq : m' = Q.map (g true) ≫
        MorphismProperty.LeftFraction.Localization.Qinv P.hom P.mem := by
      simpa using hg true
    have hm₀Eq : m₀ = Q.map (g false) ≫
        MorphismProperty.LeftFraction.Localization.Qinv P.hom P.mem := by
      simpa using hg false
    have hPair : ∀ j : J, Q.map (c.ι.app j ≫ g true) = Q.map (c.ι.app j ≫ g false) := by
      intro j
      have h1 : Q.map (c.ι.app j) ≫ m' = Q.map (c.ι.app j) ≫ m₀ := (hm j).trans (hm₀ j).symm
      rw [hmEq, hm₀Eq, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc] at h1
      exact (cancel_mono (MorphismProperty.LeftFraction.Localization.Qinv P.hom P.mem)).1 h1
    obtain ⟨Q', hQ'⟩ := exists_common_equalizer_fin (W := W)
      K.obj (fun j => c.ι.app j ≫ g true) (fun j => c.ι.app j ≫ g false) hPair
    have hColim : g true ≫ Q'.hom = g false ≫ Q'.hom := by
      apply hc.hom_ext
      intro j
      rw [← Category.assoc, ← Category.assoc]
      exact hQ' j
    have hIsoQ' : IsIso (Q.map Q'.hom) := Localization.inverts Q W Q'.hom Q'.mem
    have hMapEq : Q.map (g true) = Q.map (g false) := by
      apply (cancel_mono (Q.map Q'.hom)).1
      rw [← Functor.map_comp, ← Functor.map_comp, hColim]
    change m' = m₀
    rw [hmEq, hm₀Eq, hMapEq]

/-- Gabriel–Zisman finite-colimit exactness: if `W` admits a left calculus of fractions on `C`
(without assuming that `C` has finite colimits), then the roof localization functor
`Q : C ⥤ LeftFraction.Localization W` preserves all finite colimits. -/
theorem gabrielZisman_localization_preservesFiniteColimits (W : MorphismProperty C)
    [LeftCalculusOfFractions W] :
    Limits.PreservesFiniteColimits (MorphismProperty.LeftFraction.Localization.Q W) :=
  ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {_} hc => ⟨isColimit_mapCocone_of_finCategory hc⟩⟩⟩⟩

/-- Finite-colimit exactness for any localization functor `L : C ⥤ D` when `W` admits a left
calculus of fractions. -/
theorem preservesFiniteColimits_of_isLocalization {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [LeftCalculusOfFractions W] :
    Limits.PreservesFiniteColimits L := by
  have : Limits.PreservesFiniteColimits (MorphismProperty.LeftFraction.Localization.Q W) :=
    gabrielZisman_localization_preservesFiniteColimits W
  let E := Localization.uniq (MorphismProperty.LeftFraction.Localization.Q W) L W
  have : Limits.PreservesColimitsOfSize.{0, 0} E.functor := inferInstance
  have : Limits.PreservesFiniteColimits E.functor := inferInstance
  have : Limits.PreservesFiniteColimits
      (MorphismProperty.LeftFraction.Localization.Q W ⋙ E.functor) := inferInstance
  exact Limits.preservesFiniteColimits_of_natIso
    (Localization.compUniqFunctor (MorphismProperty.LeftFraction.Localization.Q W) L W)

end Exactness

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness: on the preorder category `(ℕ, ≤)`, the total class of all
morphisms admits a left calculus of fractions. -/
theorem witness_nat_top_leftCalculusOfFractions :
    LeftCalculusOfFractions (⊤ : MorphismProperty ℕ) := by
  rw [leftCalculusOfFractions_iff]
  refine ⟨fun _ => trivial, fun _ _ _ _ _ _ _ => trivial, ?_, ?_⟩
  · intro X' X Y _ _ _
    exact ⟨max X Y, homOfLE (le_max_left X Y), homOfLE (le_max_right X Y), trivial,
      Subsingleton.elim _ _⟩
  · intro X' X Y _ _ _ _ _
    exact ⟨Y, 𝟙 Y, trivial, Subsingleton.elim _ _⟩

/-- Non-saturated left calculus of fractions `W₃` on the 3-element chain `{0 ≤ 1 ≤ 2}`, consisting
of the three identities together with `0 → 2` and `1 → 2` (omitting `0 → 1`). -/
def fin3NonSaturatedW : MorphismProperty (Fin 3) :=
  fun X Y _ => X = Y ∨ Y = (2 : Fin 3)

/-- Definitional unfolding of `fin3NonSaturatedW`. -/
theorem fin3NonSaturatedW_def :
    fin3NonSaturatedW = fun X Y _ => X = Y ∨ Y = (2 : Fin 3) := by
  rfl

/-- Membership characterization for `fin3NonSaturatedW`. -/
@[simp]
theorem fin3NonSaturatedW_iff {X Y : Fin 3} (f : X ⟶ Y) :
    fin3NonSaturatedW f ↔ X = Y ∨ Y = (2 : Fin 3) := by
  rfl

/-- The non-saturated class `W₃` on `{0 ≤ 1 ≤ 2}` admits a left calculus of fractions. -/
theorem witness_fin3_leftCalculusOfFractions :
    LeftCalculusOfFractions fin3NonSaturatedW := by
  rw [leftCalculusOfFractions_iff]
  refine ⟨fun _ => Or.inl rfl, ?_, ?_, ?_⟩
  · intro X Y Z f g hf hg
    rcases hg with rfl | hZ
    · exact hf
    · exact Or.inr hZ
  · intro X' X Y _ _ _
    refine ⟨(2 : Fin 3), homOfLE ?_, homOfLE ?_, Or.inr rfl, Subsingleton.elim _ _⟩
    · exact Nat.le_of_lt_succ X.isLt
    · exact Nat.le_of_lt_succ Y.isLt
  · intro X' X Y _ _ _ _ _
    exact ⟨Y, 𝟙 Y, Or.inl rfl, Subsingleton.elim _ _⟩

/-- Scoped left-calculus instance on `fin3NonSaturatedW`. -/
scoped instance instHasLeftCalculusOfFractionsFin3NonSaturatedW :
    fin3NonSaturatedW.HasLeftCalculusOfFractions :=
  witness_fin3_leftCalculusOfFractions

/-- Sharpness witness for two-out-of-six saturation: `0 → 1` does not belong to `W₃`, yet its
image under the localization functor `Q : Fin 3 ⥤ LeftFraction.Localization fin3NonSaturatedW` is
an isomorphism. -/
theorem witness_fin3_zeroToOne_isIso_in_localization :
    ¬ fin3NonSaturatedW (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ∧
      IsIso ((MorphismProperty.LeftFraction.Localization.Q fin3NonSaturatedW).map
        (homOfLE (by decide : (0 : Fin 3) ≤ 1))) := by
  constructor
  · simp [fin3NonSaturatedW_iff]
  · rw [gabrielZisman_isIso_iff_saturated
      (MorphismProperty.LeftFraction.Localization.Q fin3NonSaturatedW) fin3NonSaturatedW]
    refine ⟨(2 : Fin 3), (2 : Fin 3),
      homOfLE (by decide : (1 : Fin 3) ≤ 2),
      𝟙 (2 : Fin 3), ?_, ?_⟩
    · exact Or.inr rfl
    · exact Or.inr rfl

/-- `fin3NonSaturatedW` is not left two-out-of-six saturated. -/
theorem witness_fin3_not_twoOutOfSixSaturated :
    ¬ IsLeftTwoOutOfSixSaturated fin3NonSaturatedW := by
  intro hSat
  have hmem := hSat
    (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    (𝟙 (2 : Fin 3))
    (Or.inr rfl)
    (Or.inr rfl)
  exact witness_fin3_zeroToOne_isIso_in_localization.1 hmem

/-- Three-object span poset `{⊥, ℓ, r}` with `⊥ ≤ x`, `x ≤ x`, and `ℓ, r` incomparable. -/
inductive SpanPoset : Type
  | bot
  | left
  | right
  deriving DecidableEq

/-- Partial order structure on `SpanPoset`. -/
instance instPartialOrderSpanPoset : PartialOrder SpanPoset where
  le a b := a = .bot ∨ a = b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with rfl | h
      · rfl
      · exact h.symm
    · rfl

/-- Order characterization on `SpanPoset`. -/
@[simp]
theorem SpanPoset.le_iff (a b : SpanPoset) : a ≤ b ↔ a = .bot ∨ a = b :=
  Iff.rfl

/-- Negative sharpness witness: on the span poset `SpanPoset`, the total class `⊤` fails left Ore
square completion and therefore does not admit a left calculus of fractions. -/
theorem witness_spanPoset_not_leftCalculusOfFractions :
    ¬ LeftCalculusOfFractions (⊤ : MorphismProperty SpanPoset) := by
  intro h
  rw [leftCalculusOfFractions_iff] at h
  obtain ⟨_, _, hore, _⟩ := h
  obtain ⟨Y', f', s', _, _⟩ := hore
    (homOfLE (Or.inl rfl : SpanPoset.bot ≤ .left))
    (homOfLE (Or.inl rfl : SpanPoset.bot ≤ .right))
    trivial
  have hL : SpanPoset.left ≤ Y' := leOfHom f'
  have hR : SpanPoset.right ≤ Y' := leOfHom s'
  cases Y' with
  | bot => simp at hL
  | left => simp at hR
  | right => simp at hL

end Witnesses

end CategoryTheory.GaloisFractionJoyal
