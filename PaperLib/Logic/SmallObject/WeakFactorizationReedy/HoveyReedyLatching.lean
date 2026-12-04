/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Reedy.ModelCategory.Basic
public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.CellularClosure
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

import PaperLib.AlgebraicTopology.ModelCategory.Basic.Extremal
import PaperLib.AlgebraicTopology.ModelCategory.Basic.Saturation
import PaperLib.AlgebraicTopology.Reedy.ModelCategory.CofibrantFibrant
import PaperLib.AlgebraicTopology.Reedy.Orthogonal
import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Factorization
import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Lifting
import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.WeakFactorization
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.AlgebraicTopology.Reedy.SimplexCategory
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Tactic.TFAE

/-!
# Weak Factorization Systems, Retract Closure, Hovey Recognition, and Reedy Latching/Matching

This module develops weak factorization systems via diagonal lifting orthogonality, the retract
argument and complete saturation of left and right lifting classes, relative cell complexes and
small-object cofibrant generation, Hovey's recognition theorem for cofibrantly generated model
categories, and Reedy degree induction via latching and matching objects, proved unconditionally
under standard Lean axioms.

## Main definitions

- `PaperLib.Logic.SmallObject.HoveyReedy.WeakFactorizationSystem`:
  orthogonality and factorization predicate for weak factorization systems `(L, R)`.
- `PaperLib.Logic.SmallObject.HoveyReedy.cellClass`,
  `PaperLib.Logic.SmallObject.HoveyReedy.cofClass`:
  relative `I`-cell complexes and cellular retract closure in universe `w`.
- `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognitionOfCofInfWELe`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognitionOfFibInfWELe`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognitionModelCategory`:
  cofibrantly generated model structures constructed from Hovey's Case A, Case B, or unified
  recognition hypotheses.

## Main results

- `PaperLib.Logic.SmallObject.HoveyReedy.weakFactorizationSystem_tfae`,
  `PaperLib.Logic.SmallObject.HoveyReedy.weakFactorizationSystem_left_eq_iff_right_eq`,
  `PaperLib.Logic.SmallObject.HoveyReedy.weakFactorizationSystem_op_iff`:
  orthogonality characterizations, mutual determination, and duality for weak factorization systems.
- `PaperLib.Logic.SmallObject.HoveyReedy.retractArgument_left`,
  `PaperLib.Logic.SmallObject.HoveyReedy.retractArgument_right`,
  `PaperLib.Logic.SmallObject.HoveyReedy.llp_rlp_eq_retracts_of_factorization`,
  `PaperLib.Logic.SmallObject.HoveyReedy.rlp_eq_retracts_of_factorization`,
  `PaperLib.Logic.SmallObject.HoveyReedy.leftLiftingClass_pushoutTransfiniteRetract_closed`,
  `PaperLib.Logic.SmallObject.HoveyReedy.rightLiftingClass_pullbackProductRetract_closed`:
  the Retract Argument and complete saturation of lifting classes.
- `PaperLib.Logic.SmallObject.HoveyReedy.cofClass_eq_llp_rlp`,
  `PaperLib.Logic.SmallObject.HoveyReedy.cofClass_minimal_leftSaturated`,
  `PaperLib.Logic.SmallObject.HoveyReedy.cofibrantlyGeneratedWFS`:
  minimality of cellular closure and small-object cofibrant generation.
- `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognitionModelCategory_unique`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognition_cofibrations`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognition_fibrations`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognition_weakEquivalences`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognition_trivialCofibrations`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognition_trivialFibrations`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognition_two_out_of_six`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognition_brown_factorization`,
  `PaperLib.Logic.SmallObject.HoveyReedy.hoveyRecognition_homotopyCategory_exists`:
  Hovey's recognition theorem, uniqueness, two-out-of-six, Brown factorizations, and homotopy
  category localization.
- `PaperLib.Logic.SmallObject.HoveyReedy.reedyCategory_latchingMatching_lifting`,
  `PaperLib.Logic.SmallObject.HoveyReedy.reedyCofibration_iff_relativeLatchingMap`,
  `PaperLib.Logic.SmallObject.HoveyReedy.reedyTrivialCofibration_iff_relativeLatchingMap`,
  `PaperLib.Logic.SmallObject.HoveyReedy.reedyFibration_iff_relativeMatchingMap`,
  `PaperLib.Logic.SmallObject.HoveyReedy.reedyTrivialFibration_iff_relativeMatchingMap`,
  `PaperLib.Logic.SmallObject.HoveyReedy.reedyCofibrant_iff_latchingMap`,
  `PaperLib.Logic.SmallObject.HoveyReedy.reedyFibrant_iff_matchingMap`:
  Reedy degree induction, inductive lifting, and latching/matching characterizations.
- `PaperLib.Logic.SmallObject.HoveyReedy.exists_nontrivial_hovey_type`,
  `PaperLib.Logic.SmallObject.HoveyReedy.exists_nontrivial_wfs_reedy`:
  non-degenerate witnesses on `Type u`, `SimplexCategory`, and `Fin 2 ⥤ Type 0`.

## References

- [Daniel G. Quillen, *Homotopical Algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43,
  Springer-Verlag, Ch. I--II, MR223432.
- [Kenneth S. Brown, *Abstract homotopy theory and generalized sheaf cohomology*][brown-1973]
  (1973), Trans. Amer. Math. Soc. 186, 419--458, doi:10.2307/1996573, MR341469.
- Mark Hovey, *Model Categories* (1999), Mathematical Surveys and Monographs 63, American
  Mathematical Society, Ch. 2 (Theorem 2.1.19) and Ch. 5.
- [Paul G. Goerss and John F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009),
  Modern Birkhäuser Classics, Birkhäuser Verlag, Ch. VII, doi:10.1007/978-3-0346-0189-4,
  ISBN 978-3-0346-0188-7, MR2840650.
- [Emily Riehl and Dominic Verity, *Elements of ∞-Category Theory*][RiehlVerity2022] (2022),
  Cambridge Studies in Advanced Mathematics, Cambridge University Press, Appendix C (§C.4),
  doi:10.1017/9781108936880.

## Tags

weak factorization system, small object argument, Hovey recognition, model category,
Reedy category, latching, matching
-/

universe w u v u₁ v₁ u₂ v₂

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra
open PaperLib.CategoryTheory PaperLib.CategoryTheory.MorphismProperty

namespace PaperLib.Logic.SmallObject.HoveyReedy

/-! ### Section 1: Weak Factorization Systems and Orthogonality -/

/-- A weak factorization system `(L, R)` on a category `C` consists of two morphism classes `L` and
`R` such that `L = {}^⊥ R`, `R = L^⊥`, and every morphism factors as a map in `L` followed by a
map in `R`. -/
abbrev WeakFactorizationSystem {C : Type u} [Category.{v} C]
    (L R : MorphismProperty C) : Prop :=
  MorphismProperty.IsWeakFactorizationSystem L R

/-- Definitional expansion of `WeakFactorizationSystem` via orthogonality and factorization. -/
theorem weakFactorizationSystem_def {C : Type u} [Category.{v} C] (L R : MorphismProperty C) :
    WeakFactorizationSystem L R = (R.llp = L ∧ L.rlp = R ∧ L.HasFactorization R) :=
  MorphismProperty.isWeakFactorizationSystem_def L R

/-- Orthogonality characterization of a weak factorization system: `L = {}^⊥ R`, `R = L^⊥`, and
`HasFactorization L R`. -/
theorem weakFactorizationSystem_iff_llp_rlp {C : Type u} [Category.{v} C]
    (L R : MorphismProperty C) :
    WeakFactorizationSystem L R ↔ R.llp = L ∧ L.rlp = R ∧ L.HasFactorization R :=
  MorphismProperty.isWeakFactorizationSystem_iff_llp_rlp L R

/-- Retract-argument characterization of a weak factorization system: both classes are closed under
retracts, every morphism in `L` has the left lifting property against every morphism in `R`, and
every morphism admits an `(L, R)`-factorization. -/
theorem weakFactorizationSystem_iff_retractArgument {C : Type u} [Category.{v} C]
    (L R : MorphismProperty C) :
    WeakFactorizationSystem L R ↔
      L.IsStableUnderRetracts ∧
      R.IsStableUnderRetracts ∧
      (∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y), L i → R p → HasLiftingProperty i p) ∧
      L.HasFactorization R :=
  MorphismProperty.isWeakFactorizationSystem_iff L R

/-- Four-way equivalence characterizing weak factorization systems via mutual lifting orthogonality,
retract closure with `L ≤ R.llp`, and retract closure with `R ≤ L.rlp`. -/
theorem weakFactorizationSystem_tfae {C : Type u} [Category.{v} C]
    (L R : MorphismProperty C) :
    List.TFAE [
      WeakFactorizationSystem L R,
      R.llp = L ∧ L.rlp = R ∧ L.HasFactorization R,
      L.IsStableUnderRetracts ∧ R.IsStableUnderRetracts ∧ L ≤ R.llp ∧ L.HasFactorization R,
      L.IsStableUnderRetracts ∧ R.IsStableUnderRetracts ∧ R ≤ L.rlp ∧ L.HasFactorization R
    ] := by
  tfae_have 1 ↔ 2 := weakFactorizationSystem_iff_llp_rlp L R
  tfae_have 1 ↔ 3 := MorphismProperty.isWeakFactorizationSystem_iff_le_llp L R
  tfae_have 3 ↔ 4 := by
    constructor <;> rintro ⟨hL, hR, hlift, hfac⟩
    · refine ⟨hL, hR, fun X Y p hp A B i hi ↦ ?_, hfac⟩
      exact hlift i hi p hp
    · refine ⟨hL, hR, fun A B i hi X Y p hp ↦ ?_, hfac⟩
      exact hlift p hp i hi
  tfae_finish

/-- In a weak factorization system `(L, R)`, the left class equals the left lifting class of `R`. -/
theorem weakFactorizationSystem_left_eq_llp {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    R.llp = L :=
  ((weakFactorizationSystem_iff_llp_rlp L R).mp h).1

/-- In a weak factorization system `(L, R)`, the right class equals the right lifting class of
`L`. -/
theorem weakFactorizationSystem_right_eq_rlp {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    L.rlp = R :=
  ((weakFactorizationSystem_iff_llp_rlp L R).mp h).2.1

/-- In a weak factorization system `(L, R)`, every morphism factors as an `L`-morphism followed by
an `R`-morphism. -/
theorem weakFactorizationSystem_exists_factorization {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) {X Y : C} (f : X ⟶ Y) :
    ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), L i ∧ R p ∧ i ≫ p = f := by
  have : L.HasFactorization R := ((weakFactorizationSystem_iff_llp_rlp L R).mp h).2.2
  let d := MorphismProperty.factorizationData L R f
  exact ⟨d.Z, d.i, d.p, d.hi, d.hp, d.fac⟩

/-- Antitone comparison of two weak factorization systems: `L ≤ L'` if and only if `R' ≤ R`. -/
theorem weakFactorizationSystem_left_le_iff_right_le {C : Type u} [Category.{v} C]
    {L R L' R' : MorphismProperty C}
    (h : WeakFactorizationSystem L R) (h' : WeakFactorizationSystem L' R') :
    L ≤ L' ↔ R' ≤ R := by
  have := h
  have := h'
  exact MorphismProperty.IsWeakFactorizationSystem.left_le_iff_right_le

/-- Mutual determination: two weak factorization systems have equal left classes if and only if
they have equal right classes. -/
theorem weakFactorizationSystem_left_eq_iff_right_eq {C : Type u} [Category.{v} C]
    {L R L' R' : MorphismProperty C}
    (h : WeakFactorizationSystem L R) (h' : WeakFactorizationSystem L' R') :
    L = L' ↔ R = R' := by
  have := h
  have := h'
  exact MorphismProperty.IsWeakFactorizationSystem.left_eq_iff_right_eq

/-- The intersection of the left and right classes of a weak factorization system is the class of
isomorphisms. -/
theorem weakFactorizationSystem_inf_eq_isomorphisms {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    L ⊓ R = MorphismProperty.isomorphisms C := by
  have := h
  exact MorphismProperty.inf_eq_isomorphisms_of_isWeakFactorizationSystem L R

/-- Duality of weak factorization systems under passage to the opposite category. -/
theorem weakFactorizationSystem_op_iff {C : Type u} [Category.{v} C]
    (L R : MorphismProperty C) :
    WeakFactorizationSystem R.op L.op ↔ WeakFactorizationSystem L R :=
  MorphismProperty.isWeakFactorizationSystem_op_iff

/-- Duality of weak factorization systems under `unop`. -/
theorem weakFactorizationSystem_unop_iff {C : Type u} [Category.{v} C]
    (L R : MorphismProperty Cᵒᵖ) :
    WeakFactorizationSystem R.unop L.unop ↔ WeakFactorizationSystem L R :=
  MorphismProperty.isWeakFactorizationSystem_unop_iff

/-- Trivial weak factorization system `(isomorphisms C, ⊤)`. -/
theorem weakFactorizationSystem_isomorphisms_top (C : Type u) [Category.{v} C] :
    WeakFactorizationSystem (MorphismProperty.isomorphisms C) (⊤ : MorphismProperty C) :=
  MorphismProperty.isWeakFactorizationSystem_isomorphisms_top C

/-- Trivial weak factorization system `(⊤, isomorphisms C)`. -/
theorem weakFactorizationSystem_top_isomorphisms (C : Type u) [Category.{v} C] :
    WeakFactorizationSystem (⊤ : MorphismProperty C) (MorphismProperty.isomorphisms C) :=
  MorphismProperty.isWeakFactorizationSystem_top_isomorphisms C

/-! ### Section 2: The Retract Argument and Complete Saturation -/

/-- **Left Retract Argument**: if `i ≫ p = f` and `f` has the left lifting property against `p`,
then `f` is a retract of `i` in the arrow category. -/
theorem retractArgument_left {C : Type u} [Category.{v} C]
    {X Y Z : C} {f : X ⟶ Z} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hfac : i ≫ p = f) (hlift : HasLiftingProperty f p) :
    Nonempty (RetractArrow f i) :=
  ⟨@RetractArrow.ofLeftLiftingProperty C _ X Y Z f i p hfac hlift⟩

/-- **Right Retract Argument**: if `i ≫ p = f` and `i` has the left lifting property against `f`,
then `f` is a retract of `p` in the arrow category. -/
theorem retractArgument_right {C : Type u} [Category.{v} C]
    {X Y Z : C} {f : X ⟶ Z} {i : X ⟶ Y} {p : Y ⟶ Z}
    (hfac : i ≫ p = f) (hlift : HasLiftingProperty i f) :
    Nonempty (RetractArrow f p) :=
  ⟨@RetractArrow.ofRightLiftingProperty C _ X Y Z f i p hfac hlift⟩

/-- Retract characterization of a left lifting class from a factorization: if `W ≤ R.llp` and
`HasFactorization W R`, then `R.llp = W.retracts`. -/
theorem llp_rlp_eq_retracts_of_factorization {C : Type u} [Category.{v} C]
    {W R : MorphismProperty C} [W.HasFactorization R] (hW : W ≤ R.llp) :
    R.llp = W.retracts := by
  apply le_antisymm
  · intro X Z f hf
    have data := MorphismProperty.factorizationData W R f
    have hlift : HasLiftingProperty f data.p := hf data.p data.hp
    obtain ⟨r⟩ := retractArgument_left data.fac hlift
    exact ⟨X, data.Z, data.i, r, data.hi⟩
  · intro X Y f hf
    obtain ⟨X', Y', g, r, hg⟩ := hf
    exact MorphismProperty.of_retract r (hW g hg)

/-- Dual retract characterization of a right lifting class from a factorization: if `W ≤ L.rlp` and
`HasFactorization L W`, then `L.rlp = W.retracts`. -/
theorem rlp_eq_retracts_of_factorization {C : Type u} [Category.{v} C]
    {L W : MorphismProperty C} [L.HasFactorization W] (hW : W ≤ L.rlp) :
    L.rlp = W.retracts := by
  apply le_antisymm
  · intro X Z f hf
    have data := MorphismProperty.factorizationData L W f
    have hlift : HasLiftingProperty data.i f := hf data.i data.hi
    obtain ⟨r⟩ := retractArgument_right data.fac hlift
    exact ⟨data.Z, Z, data.p, r, data.hp⟩
  · intro X Y f hf
    obtain ⟨X', Y', g, r, hg⟩ := hf
    exact MorphismProperty.of_retract r (hW g hg)

/-- Complete saturation of any left lifting class `R.llp`: closure under isomorphisms, identities,
composition, retracts, cobase change (pushouts), coproducts of arbitrary `w`-small shapes, and
`w`-indexed transfinite compositions. -/
theorem leftLiftingClass_pushoutTransfiniteRetract_closed {C : Type u} [Category.{v} C]
    (R : MorphismProperty C) :
    R.llp.RespectsIso ∧
    R.llp.ContainsIdentities ∧
    R.llp.IsStableUnderComposition ∧
    R.llp.IsStableUnderRetracts ∧
    R.llp.IsStableUnderCobaseChange ∧
    MorphismProperty.IsStableUnderCoproducts.{w} R.llp ∧
    MorphismProperty.IsStableUnderTransfiniteComposition.{w} R.llp := by
  have hSat : IsLeftSaturated R.llp := inferInstance
  have hMult : R.llp.IsMultiplicative := hSat.isMultiplicative
  exact ⟨hSat.respectsIso, hMult.toContainsIdentities, hMult.toIsStableUnderComposition,
    hSat.isStableUnderRetracts, hSat.isStableUnderCobaseChange,
    hSat.isStableUnderCoproducts.{w}, hSat.isStableUnderTransfiniteComposition.{w}⟩

/-- Any left lifting class is closed under cobase change (pushouts). -/
theorem leftLiftingClass_isStableUnderCobaseChange {C : Type u} [Category.{v} C]
    (R : MorphismProperty C) :
    R.llp.IsStableUnderCobaseChange :=
  IsLeftSaturated.isStableUnderCobaseChange R.llp

/-- Any left lifting class is closed under `w`-indexed coproducts. -/
theorem leftLiftingClass_isStableUnderCoproducts {C : Type u} [Category.{v} C]
    (R : MorphismProperty C) :
    MorphismProperty.IsStableUnderCoproducts.{w} R.llp :=
  IsLeftSaturated.isStableUnderCoproducts.{w} R.llp

/-- Any left lifting class is closed under `w`-indexed transfinite compositions. -/
theorem leftLiftingClass_isStableUnderTransfiniteComposition {C : Type u} [Category.{v} C]
    (R : MorphismProperty C) :
    MorphismProperty.IsStableUnderTransfiniteComposition.{w} R.llp :=
  IsLeftSaturated.isStableUnderTransfiniteComposition.{w} R.llp

/-- Complete saturation of the left class `L` in any weak factorization system `(L, R)`. -/
theorem wfs_left_pushoutTransfiniteRetract_closed {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    L.RespectsIso ∧
    L.ContainsIdentities ∧
    L.IsStableUnderComposition ∧
    L.IsStableUnderRetracts ∧
    L.IsStableUnderCobaseChange ∧
    MorphismProperty.IsStableUnderCoproducts.{w} L ∧
    MorphismProperty.IsStableUnderTransfiniteComposition.{w} L := by
  rw [← weakFactorizationSystem_left_eq_llp h]
  exact leftLiftingClass_pushoutTransfiniteRetract_closed.{w} R

/-- Complete right saturation of any right lifting class `L.rlp`: closure under isomorphisms,
identities, composition, retracts, base change (pullbacks), and products of arbitrary `w`-small
shapes. -/
theorem rightLiftingClass_pullbackProductRetract_closed {C : Type u} [Category.{v} C]
    (L : MorphismProperty C) :
    L.rlp.RespectsIso ∧
    L.rlp.ContainsIdentities ∧
    L.rlp.IsStableUnderComposition ∧
    L.rlp.IsStableUnderRetracts ∧
    L.rlp.IsStableUnderBaseChange ∧
    (∀ J : Type w, L.rlp.IsStableUnderProductsOfShape J) := by
  have hSat : IsRightSaturated L.rlp := inferInstance
  have hMult : L.rlp.IsMultiplicative := hSat.isMultiplicative
  exact ⟨hSat.respectsIso, hMult.toContainsIdentities, hMult.toIsStableUnderComposition,
    hSat.isStableUnderRetracts, hSat.isStableUnderBaseChange,
    fun J ↦ MorphismProperty.IsRightSaturated.isStableUnderProductsOfShape L.rlp J⟩

/-- Complete right saturation of the right class `R` in any weak factorization system `(L, R)`. -/
theorem wfs_right_pullbackProductRetract_closed {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} (h : WeakFactorizationSystem L R) :
    R.RespectsIso ∧
    R.ContainsIdentities ∧
    R.IsStableUnderComposition ∧
    R.IsStableUnderRetracts ∧
    R.IsStableUnderBaseChange ∧
    (∀ J : Type w, R.IsStableUnderProductsOfShape J) := by
  rw [← weakFactorizationSystem_right_eq_rlp h]
  exact rightLiftingClass_pullbackProductRetract_closed.{w} L

/-! ### Section 3: Relative Cell Complexes, Cellular Closure, and Small-Object Generation -/

/-- The class `cell(I)` of relative `I`-cell complexes: `w`-indexed transfinite compositions of
pushouts of `w`-coproducts of morphisms in `I`. -/
abbrev cellClass {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    MorphismProperty C :=
  MorphismProperty.relativeCellComplexes.{w} I

/-- Definitional expansion of `cellClass`. -/
theorem cellClass_def {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    cellClass.{w} I =
      MorphismProperty.transfiniteCompositions.{w} (MorphismProperty.coproducts.{w} I).pushouts :=
  MorphismProperty.relativeCellComplexes_def.{w} I

/-- The cellular closure `cof(I)`: arrow retracts of relative `I`-cell complexes. -/
abbrev cofClass {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    MorphismProperty C :=
  MorphismProperty.cellularClosure.{w} I

/-- Definitional expansion of `cofClass` as retracts of `cellClass`. -/
theorem cofClass_def {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    cofClass.{w} I = (cellClass.{w} I).retracts :=
  MorphismProperty.cellularClosure_def.{w} I

/-- Every generating morphism in `I` is a relative `I`-cell complex. -/
theorem le_cellClass {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    I ≤ cellClass.{w} I :=
  MorphismProperty.le_relativeCellComplexes.{w} I

/-- Every relative `I`-cell complex belongs to `cof(I)`. -/
theorem cellClass_le_cofClass {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    cellClass.{w} I ≤ cofClass.{w} I :=
  MorphismProperty.relativeCellComplexes_le_cellularClosure.{w} I

/-- Every generating morphism in `I` belongs to `cof(I)`. -/
theorem le_cofClass {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    I ≤ cofClass.{w} I :=
  MorphismProperty.le_cellularClosure.{w} I

/-- Relative `I`-cell complexes are always contained in `I.rlp.llp`. -/
theorem cellClass_le_llp_rlp {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    cellClass.{w} I ≤ I.rlp.llp := by
  rw [cellClass_def]
  exact MorphismProperty.transfiniteCompositions_pushouts_coproducts_le_llp_rlp.{w} I

/-- Monotonicity of `cellClass`. -/
theorem cellClass_monotone {C : Type u} [Category.{v} C] :
    Monotone (cellClass.{w} (C := C)) :=
  MorphismProperty.relativeCellComplexes_monotone.{w}

/-- Monotonicity of `cofClass`. -/
theorem cofClass_monotone {C : Type u} [Category.{v} C] :
    Monotone (cofClass.{w} (C := C)) :=
  MorphismProperty.cellularClosure_monotone.{w}

/-- Relative `I`-cell complexes determine the same right lifting class as `I`. -/
theorem rlp_cellClass {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    (cellClass.{w} I).rlp = I.rlp :=
  MorphismProperty.rlp_relativeCellComplexes.{w} I

/-- The cellular closure `cof(I)` determines the same right lifting class as `I`. -/
theorem rlp_cofClass {C : Type u} [Category.{v} C] (I : MorphismProperty C) :
    (cofClass.{w} I).rlp = I.rlp :=
  MorphismProperty.rlp_cellularClosure.{w} I

/-- When `I` satisfies the small object argument, `cof(I)` coincides with `I.rlp.llp`. -/
theorem cofClass_eq_llp_rlp {C : Type u} [Category.{v} C] (I : MorphismProperty C)
    [MorphismProperty.HasSmallObjectArgument.{w} I] :
    cofClass.{w} I = I.rlp.llp :=
  (MorphismProperty.llp_rlp_eq_cellularClosure.{w} I).symm

/-- Universal minimality of `cof(I)`: any left-saturated class contains `cof(I)` if and only if it
contains `I`. -/
theorem cofClass_minimal_leftSaturated {C : Type u} [Category.{v} C]
    {I W : MorphismProperty C} [IsLeftSaturated W] :
    cofClass.{w} I ≤ W ↔ I ≤ W :=
  MorphismProperty.cellularClosure_le_iff_of_isLeftSaturated.{w}

/-- **Small-Object Cofibrantly Generated Weak Factorization System**: whenever `I` permits the
small object argument, `(cofClass I, I.rlp)` is a weak factorization system on `C`. -/
theorem cofibrantlyGeneratedWFS {C : Type u} [Category.{v} C] (I : MorphismProperty C)
    [MorphismProperty.HasSmallObjectArgument.{w} I] :
    WeakFactorizationSystem (cofClass.{w} I) I.rlp :=
  MorphismProperty.instIsWeakFactorizationSystemCellularClosure.{w} I

/-- Every morphism factors as a relative `I`-cell complex followed by an `I`-injective morphism
whenever `I` permits the small object argument. -/
theorem cofibrantlyGeneratedWFS_factorization_cell {C : Type u} [Category.{v} C]
    (I : MorphismProperty C) [MorphismProperty.HasSmallObjectArgument.{w} I]
    {X Y : C} (f : X ⟶ Y) :
    ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y),
      i ≫ p = f ∧ cellClass.{w} I i ∧ I.rlp p :=
  MorphismProperty.exists_factorization_relativeCellComplexes.{w} I f

/-! ### Section 4: Hovey's Recognition Criterion for Cofibrantly Generated Model Structures -/

/-- Retract closure lifts `cell(J) ≤ W ⊓ cof(I)` to `cof(J) ≤ W ⊓ cof(I)` whenever `W` is stable
under retracts. -/
theorem cofClass_le_of_cellClass_le_inf {C : Type u} [Category.{v} C]
    {W I J : MorphismProperty C} [W.IsStableUnderRetracts]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I) :
    cofClass.{w} J ≤ W ⊓ cofClass.{w} I := by
  intro X Y f hf
  rw [cofClass_def] at hf
  obtain ⟨X', Y', g, r, hg⟩ := hf
  have hgw : W g := (hJ g hg).1
  have hgc : cofClass.{w} I g := (hJ g hg).2
  exact ⟨MorphismProperty.of_retract r hgw, MorphismProperty.of_retract r hgc⟩

/-- **Hovey Recognition Deduction (Case A ⇒ Case B)**: using the small object argument for `I`,
two-out-of-three for `W`, and the right Retract Argument, `cof(I) ⊓ W ≤ cof(J)` together with
`I.rlp ≤ W ⊓ J.rlp` implies `J.rlp ⊓ W ≤ I.rlp`. -/
theorem hoveyRecognition_rlp_inf_we_le {C : Type u} [Category.{v} C]
    ⦃W I J : MorphismProperty C⦄ [W.HasTwoOutOfThreeProperty]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hA : cofClass.{w} I ⊓ W ≤ cofClass.{w} J) :
    J.rlp ⊓ W ≤ I.rlp := by
  intro X Y p ⟨hpJ, hpW⟩
  obtain ⟨Z, i, q, hfac, hiCell, hqI⟩ :=
    cofibrantlyGeneratedWFS_factorization_cell.{w} I p
  have hqW : W q := (hI q hqI).1
  have hiW : W i := W.of_postcomp i q hqW (by rwa [hfac])
  have hiCofJ : cofClass.{w} J i :=
    hA i ⟨cellClass_le_cofClass.{w} I i hiCell, hiW⟩
  have : (cofClass.{w} J).IsWeakFactorizationSystem J.rlp := cofibrantlyGeneratedWFS.{w} J
  have hlift : HasLiftingProperty i p :=
    MorphismProperty.hasLiftingProperty_of_wfs i p hiCofJ hpJ
  obtain ⟨r⟩ := retractArgument_right hfac hlift
  exact MorphismProperty.of_retract r hqI

/-- **Hovey Recognition Deduction (Case B ⇒ Case A)**: using the small object argument for `J`,
two-out-of-three for `W`, and the left Retract Argument, `J.rlp ⊓ W ≤ I.rlp` together with
`cell(J) ≤ W ⊓ cof(I)` implies `cof(I) ⊓ W ≤ cof(J)`. -/
theorem hoveyRecognition_cof_inf_we_le {C : Type u} [Category.{v} C]
    ⦃W I J : MorphismProperty C⦄ [W.HasTwoOutOfThreeProperty]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hB : J.rlp ⊓ W ≤ I.rlp) :
    cofClass.{w} I ⊓ W ≤ cofClass.{w} J := by
  intro A B i ⟨hiCofI, hiW⟩
  obtain ⟨Z, j, p, hfac, hjCell, hpJ⟩ :=
    cofibrantlyGeneratedWFS_factorization_cell.{w} J i
  have hjW : W j := (hJ j hjCell).1
  have hpW : W p := W.of_precomp j p hjW (by rwa [hfac])
  have hpI : I.rlp p := hB p ⟨hpJ, hpW⟩
  have : (cofClass.{w} I).IsWeakFactorizationSystem I.rlp := cofibrantlyGeneratedWFS.{w} I
  have hlift : HasLiftingProperty i p :=
    MorphismProperty.hasLiftingProperty_of_wfs i p hiCofI hpI
  obtain ⟨r⟩ := retractArgument_left hfac hlift
  exact MorphismProperty.of_retract r (cellClass_le_cofClass.{w} J j hjCell)

/-- Under the common Hovey hypotheses `cell(J) ≤ W ⊓ cof(I)` and `I.rlp ≤ W ⊓ J.rlp`, Case A
(`cof(I) ⊓ W ≤ cof(J)`) and Case B (`J.rlp ⊓ W ≤ I.rlp`) are logically equivalent. -/
theorem hoveyRecognition_caseA_iff_caseB {C : Type u} [Category.{v} C]
    ⦃W I J : MorphismProperty C⦄ [W.HasTwoOutOfThreeProperty]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp) :
    cofClass.{w} I ⊓ W ≤ cofClass.{w} J ↔ J.rlp ⊓ W ≤ I.rlp :=
  ⟨hoveyRecognition_rlp_inf_we_le.{w} hI, hoveyRecognition_cof_inf_we_le.{w} hJ⟩

/-- Internal assembly of a `ModelCategory C` once both trivial-class identifications
`cof(I) ⊓ W = cof(J)` and `J.rlp ⊓ W = I.rlp` are established. -/
@[instance_reducible]
private def mkHoveyModelCategory {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (htc : cofClass.{w} I ⊓ W = cofClass.{w} J)
    (htf : J.rlp ⊓ W = I.rlp) :
    ModelCategory C := by
  let : CategoryWithCofibrations C := ⟨cofClass.{w} I⟩
  let : CategoryWithFibrations C := ⟨J.rlp⟩
  let : CategoryWithWeakEquivalences C := ⟨W⟩
  have : (weakEquivalences C).HasTwoOutOfThreeProperty := ‹W.HasTwoOutOfThreeProperty›
  have htf' : trivialFibrations C = I.rlp := htf
  have htc' : trivialCofibrations C = cofClass.{w} J := htc
  have : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    rw [htf']
    exact cofibrantlyGeneratedWFS.{w} I
  have : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    rw [htc']
    exact cofibrantlyGeneratedWFS.{w} J
  exact ModelCategory.mk' C

/-- **Hovey's Recognition Theorem (Case A, Hovey Thm 2.1.19)**: constructs a cofibrantly generated
model category structure on `C` with cofibrations `cof(I)`, fibrations `J.rlp`, and weak
equivalences `W` from `cell(J) ≤ W ⊓ cof(I)`, `I.rlp ≤ W ⊓ J.rlp`, and `cof(I) ⊓ W ≤ cof(J)`. -/
@[instance_reducible]
def hoveyRecognitionOfCofInfWELe {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hA : cofClass.{w} I ⊓ W ≤ cofClass.{w} J) :
    ModelCategory C := by
  have htc : cofClass.{w} I ⊓ W = cofClass.{w} J := by
    apply le_antisymm hA
    intro X Y f hf
    have h := cofClass_le_of_cellClass_le_inf.{w} hJ f hf
    exact ⟨h.2, h.1⟩
  have htf : J.rlp ⊓ W = I.rlp := by
    apply le_antisymm (hoveyRecognition_rlp_inf_we_le.{w} hI hA)
    intro X Y f hf
    have h := hI f hf
    exact ⟨h.2, h.1⟩
  exact mkHoveyModelCategory.{w} W I J htc htf

/-- **Hovey's Recognition Theorem (Case B, Hovey Thm 2.1.19)**: constructs a cofibrantly generated
model category structure on `C` with cofibrations `cof(I)`, fibrations `J.rlp`, and weak
equivalences `W` from `cell(J) ≤ W ⊓ cof(I)`, `I.rlp ≤ W ⊓ J.rlp`, and `J.rlp ⊓ W ≤ I.rlp`. -/
@[instance_reducible]
def hoveyRecognitionOfFibInfWELe {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hB : J.rlp ⊓ W ≤ I.rlp) :
    ModelCategory C :=
  hoveyRecognitionOfCofInfWELe.{w} (W := W) (I := I) (J := J) (hJ := hJ) (hI := hI)
    (hoveyRecognition_cof_inf_we_le.{w} hJ hB)

/-- **Unified Hovey Recognition Theorem (Hovey Thm 2.1.19)**: given either Case A
(`cof(I) ⊓ W ≤ cof(J)`) or Case B (`J.rlp ⊓ W ≤ I.rlp`), produces the cofibrantly generated
model category structure `(cof(I), J.rlp, W)` on `C`. -/
@[instance_reducible]
def hoveyRecognitionModelCategory {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp) :
    ModelCategory C :=
  hoveyRecognitionOfCofInfWELe.{w} (W := W) (I := I) (J := J) (hJ := hJ) (hI := hI)
    (hAB.elim id (hoveyRecognition_cof_inf_we_le.{w} hJ))

/-- Case A of Hovey's recognition theorem agrees with the left branch of
`hoveyRecognitionModelCategory`. -/
theorem hoveyRecognitionOfCofInfWELe_eq {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hA : cofClass.{w} I ⊓ W ≤ cofClass.{w} J) :
    hoveyRecognitionOfCofInfWELe.{w} (W := W) (I := I) (J := J) (hJ := hJ) (hI := hI) (hA := hA) =
      hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J) (hJ := hJ) (hI := hI)
        (Or.inl hA) :=
  ModelCategory.ext rfl rfl rfl

/-- Case B of Hovey's recognition theorem agrees with the right branch of
`hoveyRecognitionModelCategory`. -/
theorem hoveyRecognitionOfFibInfWELe_eq {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hB : J.rlp ⊓ W ≤ I.rlp) :
    hoveyRecognitionOfFibInfWELe.{w} (W := W) (I := I) (J := J) (hJ := hJ) (hI := hI) (hB := hB) =
      hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J) (hJ := hJ) (hI := hI)
        (Or.inr hB) :=
  ModelCategory.ext rfl rfl rfl

/-- The cofibrations of `hoveyRecognitionModelCategory` equal `cofClass I`. -/
@[simp]
theorem hoveyRecognition_cofibrations {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp) :
    @cofibrations C _
      (hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J)
        (hJ := hJ) (hI := hI) (hAB := hAB)).categoryWithCofibrations =
      cofClass.{w} I := by
  rw [hoveyRecognitionModelCategory, hoveyRecognitionOfCofInfWELe, mkHoveyModelCategory]
  rfl

/-- The fibrations of `hoveyRecognitionModelCategory` equal `J.rlp`. -/
@[simp]
theorem hoveyRecognition_fibrations {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp) :
    @fibrations C _
      (hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J)
        (hJ := hJ) (hI := hI) (hAB := hAB)).categoryWithFibrations =
      J.rlp := by
  rw [hoveyRecognitionModelCategory, hoveyRecognitionOfCofInfWELe, mkHoveyModelCategory]
  rfl

/-- The weak equivalences of `hoveyRecognitionModelCategory` equal `W`. -/
@[simp]
theorem hoveyRecognition_weakEquivalences {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp) :
    @weakEquivalences C _
      (hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J)
        (hJ := hJ) (hI := hI) (hAB := hAB)).categoryWithWeakEquivalences =
      W := by
  rw [hoveyRecognitionModelCategory, hoveyRecognitionOfCofInfWELe, mkHoveyModelCategory]
  rfl

/-- The trivial cofibrations of `hoveyRecognitionModelCategory` equal `cofClass J`. -/
@[simp]
theorem hoveyRecognition_trivialCofibrations {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp) :
    @trivialCofibrations C _
      (hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J)
        (hJ := hJ) (hI := hI) (hAB := hAB)).categoryWithCofibrations
      (hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J)
        (hJ := hJ) (hI := hI) (hAB := hAB)).categoryWithWeakEquivalences =
      cofClass.{w} J := by
  have hA : cofClass.{w} I ⊓ W ≤ cofClass.{w} J :=
    hAB.elim id (hoveyRecognition_cof_inf_we_le.{w} hJ)
  change cofClass.{w} I ⊓ W = cofClass.{w} J
  apply le_antisymm hA
  intro X Y f hf
  have h := cofClass_le_of_cellClass_le_inf.{w} hJ f hf
  exact ⟨h.2, h.1⟩

/-- The trivial fibrations of `hoveyRecognitionModelCategory` equal `I.rlp`. -/
@[simp]
theorem hoveyRecognition_trivialFibrations {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp) :
    @trivialFibrations C _
      (hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J)
        (hJ := hJ) (hI := hI) (hAB := hAB)).categoryWithFibrations
      (hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J)
        (hJ := hJ) (hI := hI) (hAB := hAB)).categoryWithWeakEquivalences =
      I.rlp := by
  have hB : J.rlp ⊓ W ≤ I.rlp :=
    hAB.elim (hoveyRecognition_rlp_inf_we_le.{w} hI) id
  change J.rlp ⊓ W = I.rlp
  apply le_antisymm hB
  intro X Y f hf
  have h := hI f hf
  exact ⟨h.2, h.1⟩

/-- Uniqueness of Hovey recognition: Case A and Case B construct the exact same
`ModelCategory C`. -/
theorem hoveyRecognition_of_cofInfWE_le_eq_of_fibInfWE_le {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hA : cofClass.{w} I ⊓ W ≤ cofClass.{w} J)
    (hB : J.rlp ⊓ W ≤ I.rlp) :
    hoveyRecognitionOfCofInfWELe.{w} (W := W) (I := I) (J := J) (hJ := hJ) (hI := hI) (hA := hA) =
      hoveyRecognitionOfFibInfWELe.{w} (W := W) (I := I) (J := J) (hJ := hJ) (hI := hI)
        (hB := hB) :=
  ModelCategory.ext rfl rfl rfl

/-- Uniqueness in Hovey's recognition theorem: any `ModelCategory C` with cofibrations
`cofClass I`, fibrations `J.rlp`, and weak equivalences `W` equals
`hoveyRecognitionModelCategory`. -/
theorem hoveyRecognitionModelCategory_unique {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (W I J : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp)
    (M : ModelCategory C)
    (hcof : @cofibrations C _ M.categoryWithCofibrations = cofClass.{w} I)
    (hfib : @fibrations C _ M.categoryWithFibrations = J.rlp)
    (hwe : @weakEquivalences C _ M.categoryWithWeakEquivalences = W) :
    M = hoveyRecognitionModelCategory.{w} (W := W) (I := I) (J := J)
      (hJ := hJ) (hI := hI) (hAB := hAB) :=
  ModelCategory.ext hcof hfib hwe

/-- Any weak equivalence class `W` satisfying Hovey's recognition hypotheses automatically satisfies
the two-out-of-six property. -/
theorem hoveyRecognition_two_out_of_six {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    ⦃W I J : MorphismProperty C⦄
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp)
    {A B X Y : C} (f : A ⟶ B) (g : B ⟶ X) (h : X ⟶ Y)
    (hfg : W (f ≫ g)) (hgh : W (g ≫ h)) :
    W f ∧ W g ∧ W h ∧ W (f ≫ g ≫ h) := by
  let : ModelCategory C := hoveyRecognitionModelCategory.{w} W I J hJ hI hAB
  have : WeakEquivalence (f ≫ g) := (weakEquivalence_iff _).mpr hfg
  have : WeakEquivalence (g ≫ h) := (weakEquivalence_iff _).mpr hgh
  have h6 := weakEquivalence_of_two_out_of_six f g h
  exact ⟨(weakEquivalence_iff f).mp h6.1, (weakEquivalence_iff g).mp h6.2.1,
    (weakEquivalence_iff h).mp h6.2.2.1, (weakEquivalence_iff (f ≫ g ≫ h)).mp h6.2.2.2⟩

/-- In a Hovey-recognized model category, every morphism between cofibrant objects admits a
cofibrant Brown factorization (and dually every morphism between fibrant objects admits a fibrant
Brown factorization). -/
theorem hoveyRecognition_brown_factorization {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    ⦃W I J : MorphismProperty C⦄
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp) :
    let : ModelCategory C := hoveyRecognitionModelCategory.{w} W I J hJ hI hAB
    (∀ ⦃X Y : C⦄ [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y),
      ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y) (s : Y ⟶ Z),
        i ≫ p = f ∧ s ≫ p = 𝟙 Y ∧ cofClass.{w} I i ∧ cofClass.{w} I s ∧ I.rlp p) ∧
    (∀ ⦃X Y : C⦄ [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y),
      ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y) (r : Z ⟶ X),
        i ≫ p = f ∧ i ≫ r = 𝟙 X ∧ cofClass.{w} J i ∧ J.rlp p ∧ J.rlp r) := by
  let : ModelCategory C := hoveyRecognitionModelCategory.{w} W I J hJ hI hAB
  have htc : trivialCofibrations C = cofClass.{w} J :=
    hoveyRecognition_trivialCofibrations.{w} W I J hJ hI hAB
  have htf : trivialFibrations C = I.rlp :=
    hoveyRecognition_trivialFibrations.{w} W I J hJ hI hAB
  constructor
  · intro X Y _ _ f
    obtain ⟨b⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
    refine ⟨b.Z, b.i, b.p, b.s, b.fac, b.s_p, b.hi, ?_, ?_⟩
    · exact (cofibration_iff b.s).mp b.cofibration_s
    · rw [← htf]; exact b.hp
  · intro X Y _ _ f
    obtain ⟨b⟩ := (inferInstance : Nonempty (FibrantBrownFactorization f))
    refine ⟨b.Z, b.i, b.p, b.r, b.fac, b.i_r, ?_, b.hp, ?_⟩
    · rw [← htc]; exact b.hi
    · exact (fibration_iff b.r).mp b.fibration_r

/-- In a Hovey-recognized model category, the homotopy category localization functor `L : C ⥤ H`
detects weak equivalences (`IsIso (L.map f) ↔ W f`) and is full on morphisms from cofibrant objects
to fibrant objects. -/
theorem hoveyRecognition_homotopyCategory_exists {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    ⦃W I J : MorphismProperty C⦄
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [MorphismProperty.HasSmallObjectArgument.{w} I]
    [MorphismProperty.HasSmallObjectArgument.{w} J]
    (hJ : cellClass.{w} J ≤ W ⊓ cofClass.{w} I)
    (hI : I.rlp ≤ W ⊓ J.rlp)
    (hAB : cofClass.{w} I ⊓ W ≤ cofClass.{w} J ∨ J.rlp ⊓ W ≤ I.rlp) :
    let : ModelCategory C := hoveyRecognitionModelCategory.{w} W I J hJ hI hAB
    ∃ (H : Type u) (_ : Category.{max u v} H) (L : C ⥤ H),
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (L.map f) ↔ W f) ∧
      (∀ ⦃X Y : C⦄ [IsCofibrant X] [IsFibrant Y],
        Function.Surjective (L.map : (X ⟶ Y) → (L.obj X ⟶ L.obj Y))) := by
  let : ModelCategory C := hoveyRecognitionModelCategory.{w} W I J hJ hI hAB
  refine ⟨(weakEquivalences C).Localization, inferInstance, (weakEquivalences C).Q, ?_, ?_⟩
  · intro X Y f
    exact (isIso_map_iff_weakEquivalence (weakEquivalences C).Q f).trans (weakEquivalence_iff f)
  · intro X Y _ _
    exact map_surjective_of_isLocalization (weakEquivalences C).Q X Y

/-! ### Section 5: Reedy Degree Induction and Latching/Matching Lifting -/

/-- Every Reedy structure `(W₁, W₂)` on `C` forms a weak factorization system on `C` itself (in
fact an orthogonal factorization system). -/
theorem reedyStructure_isWeakFactorizationSystem {C : Type u₁} [Category.{v₁} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) :
    WeakFactorizationSystem W₁ W₂ :=
  r.isWeakFactorizationSystem

/-- **Reedy Degree Induction and Latching/Matching Lifting Theorem**: for a Reedy structure
`r : ReedyStructure W₁ W₂ α` on `C` and a weak factorization system `(L, R)` on `D` (with latching
colimits, matching limits, pushouts, pullbacks, initial, and terminal objects), the Reedy classes
`reedyLeft W₂ L` and `reedyRight W₁ R` are characterized pointwise by relative latching and
matching maps, lift inductively against each other, form a weak factorization system on `C ⥤ D`,
and are contained in the corresponding levelwise classes. -/
theorem reedyCategory_latchingMatching_lifting
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α)
    (L R : MorphismProperty D) (hWFS : WeakFactorizationSystem L R)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
    [HasTerminal D] [HasInitial D] :
    (∀ ⦃A B : C ⥤ D⦄ (i : A ⟶ B),
      reedyLeft W₂ L i ↔ ∀ x : C, L (relativeLatchingMap W₂ i x)) ∧
    (∀ ⦃X Y : C ⥤ D⦄ (p : X ⟶ Y),
      reedyRight W₁ R p ↔ ∀ x : C, R (relativeMatchingMap W₁ p x)) ∧
    (∀ ⦃A B X Y : C ⥤ D⦄ (i : A ⟶ B) (p : X ⟶ Y),
      reedyLeft W₂ L i → reedyRight W₁ R p → HasLiftingProperty i p) ∧
    WeakFactorizationSystem (reedyLeft W₂ L) (reedyRight W₁ R) ∧
    reedyLeft W₂ L ≤ L.functorCategory C ∧
    reedyRight W₁ R ≤ R.functorCategory C := by
  have : L.IsWeakFactorizationSystem R := hWFS
  refine ⟨fun A B i ↦ mem_reedyLeft_iff W₂ L i, fun X Y p ↦ mem_reedyRight_iff W₁ R p, ?_,
    r.isWeakFactorizationSystem_reedy L R, r.reedyLeft_le_functorCategory L R,
    r.reedyRight_le_functorCategory L R⟩
  intro A B X Y i p hi hp
  exact r.hasLiftingProperty_of_reedyLeft_of_reedyRight
    (fun {U V S T} u v hu hv ↦
      ((weakFactorizationSystem_iff_retractArgument L R).mp hWFS).2.2.1 u v hu hv)
    hi hp

/-- Reedy left classes inherit complete saturation (isomorphisms, identities, composition, retracts,
pushouts, coproducts, and transfinite compositions) from the Reedy weak factorization system. -/
theorem reedyLeft_pushoutTransfiniteRetract_closed
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α)
    (L R : MorphismProperty D) (hWFS : WeakFactorizationSystem L R)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D] :
    (reedyLeft W₂ L).RespectsIso ∧
    (reedyLeft W₂ L).ContainsIdentities ∧
    (reedyLeft W₂ L).IsStableUnderComposition ∧
    (reedyLeft W₂ L).IsStableUnderRetracts ∧
    (reedyLeft W₂ L).IsStableUnderCobaseChange ∧
    MorphismProperty.IsStableUnderCoproducts.{w} (reedyLeft W₂ L) ∧
    MorphismProperty.IsStableUnderTransfiniteComposition.{w} (reedyLeft W₂ L) := by
  have : L.IsWeakFactorizationSystem R := hWFS
  exact wfs_left_pushoutTransfiniteRetract_closed.{w} (r.isWeakFactorizationSystem_reedy L R)

/-- Characterization of Reedy cofibrations in `r.modelCategory D` via relative latching maps. -/
theorem reedyCofibration_iff_relativeLatchingMap
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    {A B : C ⥤ D} (i : A ⟶ B) :
    (@cofibrations (C ⥤ D) _ (r.modelCategory D).categoryWithCofibrations) i ↔
      ∀ x : C, cofibrations D (relativeLatchingMap W₂ i x) := by
  rw [ReedyStructure.modelCategory_categoryWithCofibrations]
  exact mem_reedyLeft_iff W₂ (cofibrations D) i

/-- Characterization of Reedy trivial cofibrations in `r.modelCategory D` via relative latching
maps being trivial cofibrations in `D`. -/
theorem reedyTrivialCofibration_iff_relativeLatchingMap
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    {A B : C ⥤ D} (i : A ⟶ B) :
    (@trivialCofibrations (C ⥤ D) _
        (r.modelCategory D).categoryWithCofibrations
        (r.modelCategory D).categoryWithWeakEquivalences) i ↔
      ∀ x : C, trivialCofibrations D (relativeLatchingMap W₂ i x) := by
  change (reedyLeft W₂ (cofibrations D) ⊓ (weakEquivalences D).functorCategory C) i ↔ _
  rw [← r.reedyLeft_trivialCofibrations_eq]
  exact mem_reedyLeft_iff W₂ (trivialCofibrations D) i

/-- Characterization of Reedy fibrations in `r.modelCategory D` via relative matching maps. -/
theorem reedyFibration_iff_relativeMatchingMap
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    {X Y : C ⥤ D} (p : X ⟶ Y) :
    (@fibrations (C ⥤ D) _ (r.modelCategory D).categoryWithFibrations) p ↔
      ∀ x : C, fibrations D (relativeMatchingMap W₁ p x) := by
  rw [ReedyStructure.modelCategory_categoryWithFibrations]
  exact mem_reedyRight_iff W₁ (fibrations D) p

/-- Characterization of Reedy trivial fibrations in `r.modelCategory D` via relative matching maps
being trivial fibrations in `D`. -/
theorem reedyTrivialFibration_iff_relativeMatchingMap
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    {X Y : C ⥤ D} (p : X ⟶ Y) :
    (@trivialFibrations (C ⥤ D) _
        (r.modelCategory D).categoryWithFibrations
        (r.modelCategory D).categoryWithWeakEquivalences) p ↔
      ∀ x : C, trivialFibrations D (relativeMatchingMap W₁ p x) := by
  change (reedyRight W₁ (fibrations D) ⊓ (weakEquivalences D).functorCategory C) p ↔ _
  rw [← r.reedyRight_trivialFibrations_eq]
  exact mem_reedyRight_iff W₁ (trivialFibrations D) p

/-- Characterization of Reedy cofibrant objects in `r.modelCategory D`: a diagram `X : C ⥤ D` is
Reedy cofibrant if and only if every latching map `L_x X ⟶ X(x)` is a cofibration in `D`. -/
theorem reedyCofibrant_iff_latchingMap
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    (X : C ⥤ D) :
    @IsCofibrant (C ⥤ D) _ (r.modelCategory D).categoryWithCofibrations _ X ↔
      ∀ x : C, Cofibration (latchingMap W₂ X x) := by
  let : CategoryWithCofibrations (C ⥤ D) := (r.modelCategory D).categoryWithCofibrations
  exact isCofibrant_reedy_iff W₂ (hcof := rfl) X

/-- Characterization of Reedy fibrant objects in `r.modelCategory D`: a diagram `X : C ⥤ D` is
Reedy fibrant if and only if every matching map `X(x) ⟶ M_x X` is a fibration in `D`. -/
theorem reedyFibrant_iff_matchingMap
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) [ModelCategory D]
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    (X : C ⥤ D) :
    @IsFibrant (C ⥤ D) _ (r.modelCategory D).categoryWithFibrations _ X ↔
      ∀ x : C, Fibration (matchingMap W₁ X x) := by
  let : CategoryWithFibrations (C ⥤ D) := (r.modelCategory D).categoryWithFibrations
  exact isFibrant_reedy_iff W₁ (hfib := rfl) X

/-! ### Section 6: Non-Degenerate Concrete Witnesses -/

/-- The canonical generating cofibration `∅ ⟶ *` in `Type u`. -/
private def emptyToPUnit : (PEmpty.{u + 1} : Type u) ⟶ PUnit.{u + 1} :=
  TypeCat.ofHom PEmpty.elim

/-- Right lifting against `∅ ⟶ *` in `Type u` characterizes epimorphisms (surjections). -/
private theorem rlp_single_emptyToPUnit :
    (MorphismProperty.single (emptyToPUnit.{u})).rlp = MorphismProperty.epimorphisms (Type u) := by
  ext X Y p
  constructor
  · intro hp
    have hlift : HasLiftingProperty (emptyToPUnit.{u}) p :=
      hp (emptyToPUnit.{u}) (MorphismProperty.prop_single _)
    rw [MorphismProperty.epimorphisms.iff, epi_iff_surjective]
    intro y
    have sq : CommSq (TypeCat.ofHom PEmpty.elim : PEmpty.{u + 1} ⟶ X) (emptyToPUnit.{u}) p
        (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ y) := ⟨by ext x; exact x.elim⟩
    exact ⟨sq.lift PUnit.unit, congrArg (fun k : PUnit.{u + 1} ⟶ Y ↦ k PUnit.unit) sq.fac_right⟩
  · intro hp A B i hi
    cases hi
    rw [MorphismProperty.epimorphisms.iff, epi_iff_surjective] at hp
    refine ⟨fun {f g} sq ↦ ⟨⟨⟨TypeCat.ofHom fun _ ↦ (hp (g PUnit.unit)).choose, ?_, ?_⟩⟩⟩⟩
    · ext x; exact x.elim
    · ext u
      cases u
      exact (hp (g PUnit.unit)).choose_spec

/-- The cellular closure of `{∅ ⟶ *}` in `Type u` is precisely `monomorphisms (Type u)`. -/
private theorem cofClass_single_emptyToPUnit :
    cofClass.{u} (MorphismProperty.single (emptyToPUnit.{u})) =
      MorphismProperty.monomorphisms (Type u) := by
  have : MorphismProperty.HasSmallObjectArgument.{u}
      (MorphismProperty.single (emptyToPUnit.{u})) :=
    MorphismProperty.hasSmallObjectArgument_single_of_finite_type (emptyToPUnit.{u})
  rw [cofClass_eq_llp_rlp, rlp_single_emptyToPUnit,
    MorphismProperty.llp_epimorphisms_type]

/-- **Non-Extremal Cofibrantly Generated Model Structure on `Type u`**: applying Hovey's
recognition criterion with `I = J = {∅ ⟶ *}` and `W = ⊤` yields a model structure `M` on `Type u`
whose cofibrations are monomorphisms and whose fibrations are epimorphisms, forming four pairwise
distinct model structures on `Type u` together with the three extremal model structures. -/
theorem exists_nontrivial_hovey_type :
    ∃ (M M_disc M_left M_right : ModelCategory (Type u)),
      @cofibrations (Type u) _ M.categoryWithCofibrations =
        MorphismProperty.monomorphisms (Type u) ∧
      @fibrations (Type u) _ M.categoryWithFibrations =
        MorphismProperty.epimorphisms (Type u) ∧
      @weakEquivalences (Type u) _ M.categoryWithWeakEquivalences = ⊤ ∧
      @cofibrations (Type u) _ M_disc.categoryWithCofibrations = ⊤ ∧
      @fibrations (Type u) _ M_disc.categoryWithFibrations = ⊤ ∧
      @weakEquivalences (Type u) _ M_disc.categoryWithWeakEquivalences =
        MorphismProperty.isomorphisms (Type u) ∧
      @cofibrations (Type u) _ M_left.categoryWithCofibrations =
        MorphismProperty.isomorphisms (Type u) ∧
      @fibrations (Type u) _ M_left.categoryWithFibrations = ⊤ ∧
      @weakEquivalences (Type u) _ M_left.categoryWithWeakEquivalences = ⊤ ∧
      @cofibrations (Type u) _ M_right.categoryWithCofibrations = ⊤ ∧
      @fibrations (Type u) _ M_right.categoryWithFibrations =
        MorphismProperty.isomorphisms (Type u) ∧
      @weakEquivalences (Type u) _ M_right.categoryWithWeakEquivalences = ⊤ ∧
      M ≠ M_disc ∧ M ≠ M_left ∧ M ≠ M_right ∧
      M_disc ≠ M_left ∧ M_disc ≠ M_right ∧ M_left ≠ M_right := by
  -- Step 1: verify Hovey recognition hypotheses for `I = J = {∅ ⟶ *}` and `W = ⊤`
  let I : MorphismProperty (Type u) := MorphismProperty.single (emptyToPUnit.{u})
  have : MorphismProperty.HasSmallObjectArgument.{u} I :=
    MorphismProperty.hasSmallObjectArgument_single_of_finite_type (emptyToPUnit.{u})
  have hJ : cellClass.{u} I ≤ (⊤ : MorphismProperty (Type u)) ⊓ cofClass.{u} I :=
    fun X Y f hf ↦ ⟨trivial, cellClass_le_cofClass.{u} I f hf⟩
  have hI : I.rlp ≤ (⊤ : MorphismProperty (Type u)) ⊓ I.rlp :=
    fun X Y f hf ↦ ⟨trivial, hf⟩
  have hA : cofClass.{u} I ⊓ (⊤ : MorphismProperty (Type u)) ≤ cofClass.{u} I :=
    fun X Y f hf ↦ hf.1
  let M : ModelCategory (Type u) :=
    hoveyRecognitionModelCategory.{u} ⊤ I I hJ hI (Or.inl hA)
  have hcof : @cofibrations (Type u) _ M.categoryWithCofibrations =
      MorphismProperty.monomorphisms (Type u) :=
    (hoveyRecognition_cofibrations.{u} ⊤ I I hJ hI (Or.inl hA)).trans
      cofClass_single_emptyToPUnit.{u}
  have hfib : @fibrations (Type u) _ M.categoryWithFibrations =
      MorphismProperty.epimorphisms (Type u) :=
    (hoveyRecognition_fibrations.{u} ⊤ I I hJ hI (Or.inl hA)).trans
      rlp_single_emptyToPUnit.{u}
  have hwe : @weakEquivalences (Type u) _ M.categoryWithWeakEquivalences = ⊤ :=
    hoveyRecognition_weakEquivalences.{u} ⊤ I I hJ hI (Or.inl hA)
  have hExt := ModelCategory.extremal_pairwise_ne_type.{u}
  refine ⟨M, ModelCategory.discrete (Type u), ModelCategory.leftIndiscrete (Type u),
    ModelCategory.rightIndiscrete (Type u), hcof, hfib, hwe,
    ModelCategory.discrete_cofibrations (C := Type u),
    ModelCategory.discrete_fibrations (C := Type u),
    ModelCategory.discrete_weakEquivalences (C := Type u),
    ModelCategory.leftIndiscrete_cofibrations (C := Type u),
    ModelCategory.leftIndiscrete_fibrations (C := Type u),
    ModelCategory.leftIndiscrete_weakEquivalences (C := Type u),
    ModelCategory.rightIndiscrete_cofibrations (C := Type u),
    ModelCategory.rightIndiscrete_fibrations (C := Type u),
    ModelCategory.rightIndiscrete_weakEquivalences (C := Type u),
    ?_, ?_, ?_, hExt.1, hExt.2.1, hExt.2.2⟩
  · -- Step 2: separate `M` from `discrete (Type u)` using the constant map `ULift Bool → PUnit`
    intro hEq
    have h1 : MorphismProperty.monomorphisms (Type u) = ⊤ := by
      rw [← hcof, hEq, ModelCategory.discrete_cofibrations]
    have hconst : MorphismProperty.monomorphisms (Type u)
        (TypeCat.ofHom fun _ : ULift.{u} Bool ↦ PUnit.unit) := by
      rw [h1]; trivial
    rw [MorphismProperty.monomorphisms.iff, mono_iff_injective] at hconst
    have hinj := hconst (a₁ := ULift.up false) (a₂ := ULift.up true) rfl
    exact Bool.false_ne_true (congrArg ULift.down hinj)
  · -- Step 3: separate `M` from `leftIndiscrete (Type u)` using `PEmpty → PUnit`
    intro hEq
    have h1 : MorphismProperty.monomorphisms (Type u) =
        MorphismProperty.isomorphisms (Type u) := by
      rw [← hcof, hEq, ModelCategory.leftIndiscrete_cofibrations]
    have hempty : MorphismProperty.monomorphisms (Type u) (emptyToPUnit.{u}) := by
      rw [MorphismProperty.monomorphisms.iff, mono_iff_injective]
      intro a; exact a.elim
    rw [h1, MorphismProperty.isomorphisms.iff, isIso_iff_bijective] at hempty
    obtain ⟨a, _⟩ := hempty.2 PUnit.unit
    exact a.elim
  · -- Step 4: separate `M` from `rightIndiscrete (Type u)` using `ULift Bool → PUnit`
    intro hEq
    have h1 : MorphismProperty.epimorphisms (Type u) =
        MorphismProperty.isomorphisms (Type u) := by
      rw [← hfib, hEq, ModelCategory.rightIndiscrete_fibrations]
    have hconst : MorphismProperty.epimorphisms (Type u)
        (TypeCat.ofHom fun _ : ULift.{u} Bool ↦ PUnit.unit) := by
      rw [MorphismProperty.epimorphisms.iff, epi_iff_surjective]
      intro u; cases u; exact ⟨ULift.up true, rfl⟩
    rw [h1, MorphismProperty.isomorphisms.iff, isIso_iff_bijective] at hconst
    have hinj := hconst.1 (a₁ := ULift.up false) (a₂ := ULift.up true) rfl
    exact Bool.false_ne_true (congrArg ULift.down hinj)

/-- **Combined Non-Degenerate Witness Theorem**: exhibits
1. the nontrivial weak factorization system `(monomorphisms (Type u), epimorphisms (Type u))` on
   `Type u` together with its non-extremal Hovey-recognized model category structure distinct from
   the three extremal model structures;
2. a nontrivial Reedy category whose structure classes form a weak factorization system;
3. genuine separation on `Fin 2 ⥤ Type 0` between levelwise monomorphisms and Reedy cofibrations. -/
theorem exists_nontrivial_wfs_reedy :
    WeakFactorizationSystem (MorphismProperty.monomorphisms (Type u))
      (MorphismProperty.epimorphisms (Type u)) ∧
    (∃ (M M_disc M_left M_right : ModelCategory (Type u)),
      @cofibrations (Type u) _ M.categoryWithCofibrations =
        MorphismProperty.monomorphisms (Type u) ∧
      @fibrations (Type u) _ M.categoryWithFibrations =
        MorphismProperty.epimorphisms (Type u) ∧
      @weakEquivalences (Type u) _ M.categoryWithWeakEquivalences = ⊤ ∧
      @cofibrations (Type u) _ M_disc.categoryWithCofibrations = ⊤ ∧
      @fibrations (Type u) _ M_disc.categoryWithFibrations = ⊤ ∧
      @weakEquivalences (Type u) _ M_disc.categoryWithWeakEquivalences =
        MorphismProperty.isomorphisms (Type u) ∧
      @cofibrations (Type u) _ M_left.categoryWithCofibrations =
        MorphismProperty.isomorphisms (Type u) ∧
      @fibrations (Type u) _ M_left.categoryWithFibrations = ⊤ ∧
      @weakEquivalences (Type u) _ M_left.categoryWithWeakEquivalences = ⊤ ∧
      @cofibrations (Type u) _ M_right.categoryWithCofibrations = ⊤ ∧
      @fibrations (Type u) _ M_right.categoryWithFibrations =
        MorphismProperty.isomorphisms (Type u) ∧
      @weakEquivalences (Type u) _ M_right.categoryWithWeakEquivalences = ⊤ ∧
      M ≠ M_disc ∧ M ≠ M_left ∧ M ≠ M_right ∧
      M_disc ≠ M_left ∧ M_disc ≠ M_right ∧ M_left ≠ M_right) ∧
    (∃ (C : Type) (_ : Category.{0} C) (W₁ W₂ : MorphismProperty C)
      (_ : W₁.IsMultiplicative) (_ : W₂.IsMultiplicative) (_ : ReedyStructure W₁ W₂ ℕ),
      Nontrivial C ∧ WeakFactorizationSystem W₁ W₂) ∧
    (Nontrivial (Fin 2 ⥤ Type 0) ∧
      (∃ (A B : Fin 2 ⥤ Type 0) (i : A ⟶ B),
        reedyLeft (⊤ : MorphismProperty (Fin 2)) (MorphismProperty.monomorphisms (Type 0)) i) ∧
      (∃ (A B : Fin 2 ⥤ Type 0) (i : A ⟶ B),
        (MorphismProperty.monomorphisms (Type 0)).functorCategory (Fin 2) i ∧
        ¬ reedyLeft (⊤ : MorphismProperty (Fin 2))
            (MorphismProperty.monomorphisms (Type 0)) i)) := by
  have hSimp := ReedyStructure.exists_simplexCategory_nontrivial_reedy
  have hFin2 := exists_fin_two_reedyLeft_and_not_reedyLeft
  refine ⟨MorphismProperty.instIsWeakFactorizationSystemMonomorphismsEpimorphismsType,
    exists_nontrivial_hovey_type.{u},
    ⟨SimplexCategory, inferInstance, MorphismProperty.epimorphisms SimplexCategory,
      MorphismProperty.monomorphisms SimplexCategory, inferInstance, inferInstance,
      SimplexCategory.reedyStructure, hSimp.1,
      SimplexCategory.reedyStructure.isWeakFactorizationSystem⟩,
    hFin2⟩

end PaperLib.Logic.SmallObject.HoveyReedy

end
