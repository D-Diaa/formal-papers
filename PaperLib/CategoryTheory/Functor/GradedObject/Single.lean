/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import TauCeti.CategoryTheory.GradedObject

/-!
# Single-Degree and Cosingle-Degree Extensions, Evaluation Adjunctions, and Linear Endomorphisms

This module develops the functorial, universal, pointed, and linear theory of single-degree and
cosingle-degree embeddings into `CategoryTheory.GradedObject J C`:

1. **Cosingle-degree extension functor (`cosingle`)**:
   dual to Mathlib's `GradedObject.single j : C ⥤ GradedObject J C` (which pads degrees `i ≠ j`
   with an initial object `⊥_ C`), we construct
   `PaperLib.CategoryTheory.GradedObject.cosingle j : C ⥤ GradedObject J C` padding degrees `i ≠ j`
   with a terminal object `⊤_ C`, its degree-zero specialization `cosingle₀`, degree-comparison
   isomorphisms `cosingleObjApplyIsoOfEq` and `cosingleObjApplyIso`, terminality outside degree `j`
   (`isTerminalCosingleObjApply`), and the evaluation isomorphism
   `cosingleCompEval : cosingle j ⋙ eval j ≅ 𝟭 C`.
2. **Universal evaluation adjunctions and full faithfulness without zero morphisms**:
   explicit natural Hom-set equivalences `singleHomEquiv : ((single j).obj X ⟶ Y) ≃ (X ⟶ Y j)`
   and `homCosingleEquiv : (X ⟶ (cosingle j).obj Y) ≃ (X j ⟶ Y)` induce the adjunctions
   `singleEvalAdjunction : single j ⊣ eval j` (with invertible unit) and
   `evalCosingleAdjunction : eval j ⊣ cosingle j` (with invertible counit), establishing full
   faithfulness of `single j` and `cosingle j` without assuming zero morphisms.
3. **Zero-object ambidexterity, essential image, orthogonality, and linear Hom/End algebras**:
   when `C` has a zero object, `single j` and `cosingle j` are canonically isomorphic
   (`singleIsoCosingle`), equipping `single j` with the right-adjoint structure
   `evalSingleAdjunction : eval j ⊣ single j` alongside `single j ⊣ eval j`, exhibiting
   `(single j).obj (X j)` as a canonical retract of `X` (`retractSingleEval`), and characterizing
   the essential image `(single j).essImage` by vanishing outside degree `j`
   (`mem_essImage_single_iff`). We prove morphism orthogonality between distinct degrees
   (`hom_single_eq_zero_of_ne`, `isEmpty_single_iso_of_ne`) and upgrade the Hom and endomorphism
   equivalences to additive, `R`-linear, ring, and `R`-algebra equivalences (`singleHomAddEquiv`,
   `singleHomLinearEquiv`, `homSingleAddEquiv`, `homSingleLinearEquiv`, `singleEndRingEquiv`,
   `singleEndAlgEquiv`).

Finite-support biproduct decompositions, Hom-module finiteness, rank additivity, and componentwise
monomorphism/epimorphism/projective/injective characterizations are developed in the companion leaf
modules `PaperLib.CategoryTheory.Linear.GradedObject.SupportHom` and
`PaperLib.CategoryTheory.Abelian.GradedObject.Projective`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedObject.cosingle`,
  `PaperLib.CategoryTheory.GradedObject.cosingle₀`,
  `PaperLib.CategoryTheory.GradedObject.cosingleObjApplyIsoOfEq`,
  `PaperLib.CategoryTheory.GradedObject.cosingleObjApplyIso`,
  `PaperLib.CategoryTheory.GradedObject.isTerminalCosingleObjApply`,
  `PaperLib.CategoryTheory.GradedObject.cosingleCompEval`: cosingle-degree extension functor and
  evaluation natural isomorphism.
* `PaperLib.CategoryTheory.GradedObject.singleHomEquiv`,
  `PaperLib.CategoryTheory.GradedObject.homCosingleEquiv`,
  `PaperLib.CategoryTheory.GradedObject.singleEvalAdjunction`,
  `PaperLib.CategoryTheory.GradedObject.evalCosingleAdjunction`,
  `PaperLib.CategoryTheory.GradedObject.fullyFaithfulSingle`,
  `PaperLib.CategoryTheory.GradedObject.fullyFaithfulCosingle`: universal evaluation adjunctions
  and full faithfulness data for `single j` and `cosingle j`.
* `PaperLib.CategoryTheory.GradedObject.singleObjIsoCosingleObj`,
  `PaperLib.CategoryTheory.GradedObject.singleIsoCosingle`,
  `PaperLib.CategoryTheory.GradedObject.homSingleEquiv`,
  `PaperLib.CategoryTheory.GradedObject.evalSingleAdjunction`,
  `PaperLib.CategoryTheory.GradedObject.retractSingleEval`,
  `PaperLib.CategoryTheory.GradedObject.singleEvalIsoOfIsZeroOutside`: ambidexterity
  isomorphisms, right-adjoint structure on `single j`, and canonical retracts.
* `PaperLib.CategoryTheory.GradedObject.singleHomAddEquiv`,
  `PaperLib.CategoryTheory.GradedObject.singleHomLinearEquiv`,
  `PaperLib.CategoryTheory.GradedObject.homSingleAddEquiv`,
  `PaperLib.CategoryTheory.GradedObject.homSingleLinearEquiv`,
  `PaperLib.CategoryTheory.GradedObject.singleEndRingEquiv`,
  `PaperLib.CategoryTheory.GradedObject.singleEndAlgEquiv`: additive, `R`-linear, ring, and
  `R`-algebra equivalences on morphisms and endomorphisms.

## Main results

* `PaperLib.CategoryTheory.GradedObject.isIso_singleEvalAdjunction_unit`,
  `PaperLib.CategoryTheory.GradedObject.singleFull`,
  `PaperLib.CategoryTheory.GradedObject.singleFaithful`,
  `PaperLib.CategoryTheory.GradedObject.isIso_evalCosingleAdjunction_counit`,
  `PaperLib.CategoryTheory.GradedObject.cosingleFull`,
  `PaperLib.CategoryTheory.GradedObject.cosingleFaithful`: invertibility of the unit and counit
  and full faithfulness of `single j` and `cosingle j`.
* `PaperLib.CategoryTheory.GradedObject.isZero_single_obj_apply_of_ne`,
  `PaperLib.CategoryTheory.GradedObject.isZero_cosingle_obj_apply_of_ne`,
  `PaperLib.CategoryTheory.GradedObject.isIso_evalSingleAdjunction_counit`,
  `PaperLib.CategoryTheory.GradedObject.mem_essImage_single_iff`: vanishing outside degree `j`,
  right-adjoint counit invertibility, and characterization of `(single j).essImage`.
* `PaperLib.CategoryTheory.GradedObject.hom_single_eq_zero_of_ne`,
  `PaperLib.CategoryTheory.GradedObject.subsingleton_single_hom_of_ne`,
  `PaperLib.CategoryTheory.GradedObject.isEmpty_single_iso_of_ne`: morphism vanishing and
  non-isomorphism across distinct degrees.
* `PaperLib.CategoryTheory.GradedObject.evalAdditive`,
  `PaperLib.CategoryTheory.GradedObject.evalLinear`,
  `PaperLib.CategoryTheory.GradedObject.singleAdditive`,
  `PaperLib.CategoryTheory.GradedObject.singleLinear`,
  `PaperLib.CategoryTheory.GradedObject.cosingleAdditive`,
  `PaperLib.CategoryTheory.GradedObject.cosingleLinear`,
  `PaperLib.CategoryTheory.GradedObject.singleEndAlgEquiv_toRingEquiv`: additive and `R`-linear
  functoriality of evaluation, `single j`, and `cosingle j`.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332, Springer, Berlin, 2006, doi:10.1007/3-540-27950-4.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject

namespace PaperLib.CategoryTheory.GradedObject

/-! ### Section 1: Cosingle-Degree Extension Functor -/

section Cosingle

variable {J : Type*} {C : Type*} [Category* C] [HasTerminal C] [DecidableEq J]

/-- The functor sending `X : C` to the `J`-graded object equal to `X` in degree `j` and to the
terminal object `⊤_ C` in all degrees `i ≠ j`. -/
@[expose]
noncomputable def cosingle (j : J) : C ⥤ GradedObject J C where
  obj X i := if i = j then X else ⊤_ C
  map f i :=
    if h : i = j then eqToHom (ite_eq_left h) ≫ f ≫ eqToHom (ite_eq_left h).symm
    else eqToHom (by dsimp; rw [ite_eq_right h, ite_eq_right h])

theorem cosingle_def (j : J) :
    cosingle (C := C) j =
      { obj := fun X i ↦ if i = j then X else ⊤_ C
        map := fun f i ↦
          if h : i = j then eqToHom (ite_eq_left h) ≫ f ≫ eqToHom (ite_eq_left h).symm
          else eqToHom (by dsimp; rw [ite_eq_right h, ite_eq_right h]) } := rfl

variable (J) in
/-- The functor sending `X : C` to the `J`-graded object equal to `X` in degree `0` and to the
terminal object `⊤_ C` in all nonzero degrees. -/
noncomputable abbrev cosingle₀ [Zero J] : C ⥤ GradedObject J C := cosingle 0

/-- The canonical isomorphism `(cosingle j).obj X i ≅ X` when `i = j`. -/
@[expose]
noncomputable def cosingleObjApplyIsoOfEq (j : J) (X : C) (i : J) (h : i = j) :
    (cosingle j).obj X i ≅ X :=
  eqToIso (ite_eq_left h)

theorem cosingleObjApplyIsoOfEq_def (j : J) (X : C) (i : J) (h : i = j) :
    cosingleObjApplyIsoOfEq j X i h = eqToIso (ite_eq_left h) := rfl

/-- The canonical isomorphism `(cosingle j).obj X j ≅ X`. -/
noncomputable abbrev cosingleObjApplyIso (j : J) (X : C) :
    (cosingle j).obj X j ≅ X :=
  cosingleObjApplyIsoOfEq j X j rfl

/-- The object `(cosingle j).obj X i` is terminal when `i ≠ j`. -/
@[expose]
noncomputable def isTerminalCosingleObjApply (j : J) (X : C) (i : J) (h : i ≠ j) :
    IsTerminal ((cosingle j).obj X i) := by
  dsimp [cosingle]
  rw [ite_eq_right h]
  exact terminalIsTerminal

/-- Naturality of `(cosingleObjApplyIsoOfEq j _ i h).inv` with respect to morphisms `f : X ⟶ Y`
when `h : i = j`. -/
lemma cosingleObjApplyIsoOfEq_inv_cosingle_map (j : J) {X Y : C} (f : X ⟶ Y) (i : J) (h : i = j) :
    (cosingleObjApplyIsoOfEq j X i h).inv ≫ (cosingle j).map f i =
      f ≫ (cosingleObjApplyIsoOfEq j Y i h).inv := by
  subst h
  simp [cosingleObjApplyIsoOfEq, cosingle]

/-- Naturality of `(cosingleObjApplyIsoOfEq j _ i h).hom` with respect to morphisms `f : X ⟶ Y`
when `h : i = j`. -/
lemma cosingle_map_cosingleObjApplyIsoOfEq_hom (j : J) {X Y : C} (f : X ⟶ Y) (i : J) (h : i = j) :
    (cosingle j).map f i ≫ (cosingleObjApplyIsoOfEq j Y i h).hom =
      (cosingleObjApplyIsoOfEq j X i h).hom ≫ f := by
  subst h
  simp [cosingleObjApplyIsoOfEq, cosingle]

@[reassoc (attr := simp)]
lemma cosingleObjApplyIso_inv_cosingle_map (j : J) {X Y : C} (f : X ⟶ Y) :
    (cosingleObjApplyIso j X).inv ≫ (cosingle j).map f j =
      f ≫ (cosingleObjApplyIso j Y).inv :=
  cosingleObjApplyIsoOfEq_inv_cosingle_map j f j rfl

@[reassoc (attr := simp)]
lemma cosingle_map_cosingleObjApplyIso_hom (j : J) {X Y : C} (f : X ⟶ Y) :
    (cosingle j).map f j ≫ (cosingleObjApplyIso j Y).hom =
      (cosingleObjApplyIso j X).hom ≫ f :=
  cosingle_map_cosingleObjApplyIsoOfEq_hom j f j rfl

variable (C) in
/-- Evaluating `cosingle j : C ⥤ GradedObject J C` at degree `j` is naturally isomorphic to the
identity functor on `C`. -/
@[expose]
noncomputable def cosingleCompEval (j : J) : cosingle j ⋙ eval j ≅ 𝟭 C :=
  NatIso.ofComponents (cosingleObjApplyIso j) (by simp)

theorem cosingleCompEval_def (j : J) :
    cosingleCompEval C j = NatIso.ofComponents (cosingleObjApplyIso j) (by simp) := rfl

@[simp, grind =]
theorem cosingleCompEval_hom_app (j : J) (X : C) :
    (cosingleCompEval C j).hom.app X = (cosingleObjApplyIso j X).hom := by
  simp [cosingleCompEval]

@[simp, grind =]
theorem cosingleCompEval_inv_app (j : J) (X : C) :
    (cosingleCompEval C j).inv.app X = (cosingleObjApplyIso j X).inv := by
  simp [cosingleCompEval]

end Cosingle

/-! ### Section 2: Universal Evaluation Adjunctions and Full Faithfulness -/

section SingleAdjunction

variable {J : Type*} {C : Type*} [Category* C] [HasInitial C] [DecidableEq J]

/-- Morphisms `(single j).obj X ⟶ Y` in `GradedObject J C` correspond bijectively to morphisms
`X ⟶ Y j` in `C` via evaluation in degree `j`. -/
@[expose]
noncomputable def singleHomEquiv (j : J) (X : C) (Y : GradedObject J C) :
    ((single j).obj X ⟶ Y) ≃ (X ⟶ Y j) where
  toFun f := (singleObjApplyIso j X).inv ≫ f j
  invFun g i :=
    if h : i = j then (singleObjApplyIsoOfEq j X i h).hom ≫ g ≫ eqToHom (congrArg Y h.symm)
    else (isInitialSingleObjApply j X i h).to (Y i)
  left_inv f := by
    ext i
    by_cases h : i = j
    · subst h; simp
    · exact (isInitialSingleObjApply j X i h).hom_ext _ _
  right_inv g := by simp

theorem singleHomEquiv_def (j : J) (X : C) (Y : GradedObject J C) :
    singleHomEquiv j X Y =
      { toFun := fun f ↦ (singleObjApplyIso j X).inv ≫ f j
        invFun := fun g i ↦
          if h : i = j then (singleObjApplyIsoOfEq j X i h).hom ≫ g ≫ eqToHom (congrArg Y h.symm)
          else (isInitialSingleObjApply j X i h).to (Y i)
        left_inv := (singleHomEquiv j X Y).left_inv
        right_inv := (singleHomEquiv j X Y).right_inv } := rfl

@[simp, grind =]
theorem singleHomEquiv_apply (j : J) (X : C) (Y : GradedObject J C) (f : (single j).obj X ⟶ Y) :
    singleHomEquiv j X Y f = (singleObjApplyIso j X).inv ≫ f j := rfl

/-- Evaluation of `(singleHomEquiv j X Y).symm g` at an index `i` equal to `j`. -/
theorem singleHomEquiv_symm_apply_of_eq (j : J) (X : C) (Y : GradedObject J C)
    (g : X ⟶ Y j) {i : J} (h : i = j) :
    (singleHomEquiv j X Y).symm g i =
      (singleObjApplyIsoOfEq j X i h).hom ≫ g ≫ eqToHom (congrArg Y h.symm) :=
  dite_eq_left h

@[simp, grind =]
theorem singleHomEquiv_symm_apply_eq (j : J) (X : C) (Y : GradedObject J C) (g : X ⟶ Y j) :
    (singleHomEquiv j X Y).symm g j = (singleObjApplyIso j X).hom ≫ g := by
  simp [singleHomEquiv]

@[simp, grind =]
theorem singleHomEquiv_symm_apply_ne (j : J) (X : C) (Y : GradedObject J C) (g : X ⟶ Y j)
    {i : J} (h : i ≠ j) :
    (singleHomEquiv j X Y).symm g i = (isInitialSingleObjApply j X i h).to (Y i) :=
  dite_eq_right h

/-- Left naturality of `singleHomEquiv` with respect to morphisms in `C`. -/
theorem singleHomEquiv_naturality_left (j : J) {X' X : C} {Y : GradedObject J C}
    (f : X' ⟶ X) (g : (single j).obj X ⟶ Y) :
    singleHomEquiv j X' Y ((single j).map f ≫ g) = f ≫ singleHomEquiv j X Y g := by simp

/-- Left naturality of `(singleHomEquiv j _ _).symm` with respect to morphisms in `C`. -/
theorem singleHomEquiv_naturality_left_symm (j : J) {X' X : C} {Y : GradedObject J C}
    (f : X' ⟶ X) (g : X ⟶ Y j) :
    (singleHomEquiv j X' Y).symm (f ≫ g) = (single j).map f ≫ (singleHomEquiv j X Y).symm g := by
  apply (singleHomEquiv j X' Y).injective
  simp

/-- Right naturality of `singleHomEquiv` with respect to morphisms in `GradedObject J C`. -/
theorem singleHomEquiv_naturality_right (j : J) {X : C} {Y Y' : GradedObject J C}
    (f : (single j).obj X ⟶ Y) (g : Y ⟶ Y') :
    singleHomEquiv j X Y' (f ≫ g) = singleHomEquiv j X Y f ≫ (eval j).map g := by simp

/-- Right naturality of `(singleHomEquiv j _ _).symm` with respect to morphisms in
`GradedObject J C`. -/
theorem singleHomEquiv_naturality_right_symm (j : J) {X : C} {Y Y' : GradedObject J C}
    (f : X ⟶ Y j) (g : Y ⟶ Y') :
    (singleHomEquiv j X Y').symm (f ≫ (eval j).map g) = (singleHomEquiv j X Y).symm f ≫ g := by
  apply (singleHomEquiv j X Y').injective
  simp

variable (C) in
/-- The single-degree functor `single j` is left adjoint to evaluation `eval j` in any category
with an initial object. -/
@[expose]
noncomputable def singleEvalAdjunction (j : J) : single (C := C) j ⊣ eval j :=
  Adjunction.mkOfHomEquiv
    { homEquiv := singleHomEquiv j
      homEquiv_naturality_left_symm := fun f g ↦ singleHomEquiv_naturality_left_symm j f g
      homEquiv_naturality_right := fun f g ↦ singleHomEquiv_naturality_right j f g }

theorem singleEvalAdjunction_def (j : J) :
    singleEvalAdjunction C j =
      Adjunction.mkOfHomEquiv
        { homEquiv := singleHomEquiv j
          homEquiv_naturality_left_symm := fun f g ↦ singleHomEquiv_naturality_left_symm j f g
          homEquiv_naturality_right := fun f g ↦ singleHomEquiv_naturality_right j f g } := rfl

@[simp, grind =]
theorem singleEvalAdjunction_homEquiv (j : J) (X : C) (Y : GradedObject J C) :
    (singleEvalAdjunction C j).homEquiv X Y = singleHomEquiv j X Y :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

@[simp, grind =]
theorem singleEvalAdjunction_unit_app (j : J) (X : C) :
    (singleEvalAdjunction C j).unit.app X = (singleObjApplyIso j X).inv := by
  simp [singleEvalAdjunction]

@[simp, grind =]
theorem singleEvalAdjunction_counit_app_eq (j : J) (Y : GradedObject J C) :
    ((singleEvalAdjunction C j).counit.app Y) j = (singleObjApplyIso j (Y j)).hom := by
  simp [singleEvalAdjunction]

@[simp, grind =]
theorem singleEvalAdjunction_counit_app_ne (j : J) (Y : GradedObject J C) {i : J} (h : i ≠ j) :
    ((singleEvalAdjunction C j).counit.app Y) i =
      (isInitialSingleObjApply j (Y j) i h).to (Y i) := by
  simp [singleEvalAdjunction, h]

/-- Each component of the unit of `singleEvalAdjunction C j` is an isomorphism. -/
scoped instance isIso_singleEvalAdjunction_unit_app (j : J) (X : C) :
    IsIso ((singleEvalAdjunction C j).unit.app X) := by
  rw [singleEvalAdjunction_unit_app]; infer_instance

/-- The unit of `singleEvalAdjunction C j` is a natural isomorphism. -/
scoped instance isIso_singleEvalAdjunction_unit (j : J) :
    IsIso (singleEvalAdjunction C j).unit :=
  NatIso.isIso_of_isIso_app _

/-- Explicit `FullyFaithful` structure on `single j : C ⥤ GradedObject J C` in any category with
an initial object, without assuming zero morphisms. -/
@[expose]
noncomputable def fullyFaithfulSingle (j : J) : (single (C := C) j).FullyFaithful where
  preimage {X Y} f := (singleObjApplyIso j X).inv ≫ f j ≫ (singleObjApplyIso j Y).hom
  map_preimage {X Y} f := (singleHomEquiv j X ((single j).obj Y)).injective (by simp)
  preimage_map _ := by simp

theorem fullyFaithfulSingle_def (j : J) :
    fullyFaithfulSingle (C := C) j =
      { preimage := fun {X Y} f ↦ (singleObjApplyIso j X).inv ≫ f j ≫ (singleObjApplyIso j Y).hom
        map_preimage := (fullyFaithfulSingle j).map_preimage
        preimage_map := (fullyFaithfulSingle j).preimage_map } := rfl

@[simp, grind =]
theorem fullyFaithfulSingle_preimage (j : J) {X Y : C} (f : (single j).obj X ⟶ (single j).obj Y) :
    (fullyFaithfulSingle j).preimage f =
      (singleObjApplyIso j X).inv ≫ f j ≫ (singleObjApplyIso j Y).hom := rfl

/-- The single-degree functor `single j` is full in any category with an initial object. -/
scoped instance singleFull (j : J) : (single (C := C) j).Full := (fullyFaithfulSingle j).full

/-- The single-degree functor `single j` is faithful in any category with an initial object. -/
scoped instance singleFaithful (j : J) : (single (C := C) j).Faithful :=
  (fullyFaithfulSingle j).faithful

end SingleAdjunction

section CosingleAdjunction

variable {J : Type*} {C : Type*} [Category* C] [HasTerminal C] [DecidableEq J]

/-- Morphisms `X ⟶ (cosingle j).obj Y` in `GradedObject J C` correspond bijectively to morphisms
`X j ⟶ Y` in `C` via evaluation in degree `j`. -/
@[expose]
noncomputable def homCosingleEquiv (j : J) (X : GradedObject J C) (Y : C) :
    (X ⟶ (cosingle j).obj Y) ≃ (X j ⟶ Y) where
  toFun f := f j ≫ (cosingleObjApplyIso j Y).hom
  invFun g i :=
    if h : i = j then eqToHom (congrArg X h) ≫ g ≫ (cosingleObjApplyIsoOfEq j Y i h).inv
    else (isTerminalCosingleObjApply j Y i h).from (X i)
  left_inv f := by
    ext i
    by_cases h : i = j
    · subst h; simp
    · exact (isTerminalCosingleObjApply j Y i h).hom_ext _ _
  right_inv g := by simp

theorem homCosingleEquiv_def (j : J) (X : GradedObject J C) (Y : C) :
    homCosingleEquiv j X Y =
      { toFun := fun f ↦ f j ≫ (cosingleObjApplyIso j Y).hom
        invFun := fun g i ↦
          if h : i = j then eqToHom (congrArg X h) ≫ g ≫ (cosingleObjApplyIsoOfEq j Y i h).inv
          else (isTerminalCosingleObjApply j Y i h).from (X i)
        left_inv := (homCosingleEquiv j X Y).left_inv
        right_inv := (homCosingleEquiv j X Y).right_inv } := rfl

@[simp, grind =]
theorem homCosingleEquiv_apply (j : J) (X : GradedObject J C) (Y : C)
    (f : X ⟶ (cosingle j).obj Y) :
    homCosingleEquiv j X Y f = f j ≫ (cosingleObjApplyIso j Y).hom := rfl

/-- Evaluation of `(homCosingleEquiv j X Y).symm g` at an index `i` equal to `j`. -/
theorem homCosingleEquiv_symm_apply_of_eq (j : J) (X : GradedObject J C) (Y : C)
    (g : X j ⟶ Y) {i : J} (h : i = j) :
    (homCosingleEquiv j X Y).symm g i =
      eqToHom (congrArg X h) ≫ g ≫ (cosingleObjApplyIsoOfEq j Y i h).inv :=
  dite_eq_left h

@[simp, grind =]
theorem homCosingleEquiv_symm_apply_eq (j : J) (X : GradedObject J C) (Y : C) (g : X j ⟶ Y) :
    (homCosingleEquiv j X Y).symm g j = g ≫ (cosingleObjApplyIso j Y).inv := by
  simp [homCosingleEquiv]

@[simp, grind =]
theorem homCosingleEquiv_symm_apply_ne (j : J) (X : GradedObject J C) (Y : C) (g : X j ⟶ Y)
    {i : J} (h : i ≠ j) :
    (homCosingleEquiv j X Y).symm g i = (isTerminalCosingleObjApply j Y i h).from (X i) :=
  dite_eq_right h

/-- Left naturality of `homCosingleEquiv` with respect to morphisms in `GradedObject J C`. -/
theorem homCosingleEquiv_naturality_left (j : J) {X' X : GradedObject J C} {Y : C}
    (f : X' ⟶ X) (g : X ⟶ (cosingle j).obj Y) :
    homCosingleEquiv j X' Y (f ≫ g) = (eval j).map f ≫ homCosingleEquiv j X Y g := by simp

/-- Left naturality of `(homCosingleEquiv j _ _).symm` with respect to morphisms in
`GradedObject J C`. -/
theorem homCosingleEquiv_naturality_left_symm (j : J) {X' X : GradedObject J C} {Y : C}
    (f : X' ⟶ X) (g : X j ⟶ Y) :
    (homCosingleEquiv j X' Y).symm ((eval j).map f ≫ g) = f ≫ (homCosingleEquiv j X Y).symm g := by
  apply (homCosingleEquiv j X' Y).injective
  simp

/-- Right naturality of `homCosingleEquiv` with respect to morphisms in `C`. -/
theorem homCosingleEquiv_naturality_right (j : J) {X : GradedObject J C} {Y Y' : C}
    (f : X ⟶ (cosingle j).obj Y) (g : Y ⟶ Y') :
    homCosingleEquiv j X Y' (f ≫ (cosingle j).map g) = homCosingleEquiv j X Y f ≫ g := by simp

/-- Right naturality of `(homCosingleEquiv j _ _).symm` with respect to morphisms in `C`. -/
theorem homCosingleEquiv_naturality_right_symm (j : J) {X : GradedObject J C} {Y Y' : C}
    (f : X j ⟶ Y) (g : Y ⟶ Y') :
    (homCosingleEquiv j X Y').symm (f ≫ g) =
      (homCosingleEquiv j X Y).symm f ≫ (cosingle j).map g := by
  apply (homCosingleEquiv j X Y').injective
  simp

variable (C) in
/-- Evaluation `eval j` is left adjoint to `cosingle j` in any category with a terminal object. -/
@[expose]
noncomputable def evalCosingleAdjunction (j : J) : eval (C := C) j ⊣ cosingle j :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ (homCosingleEquiv j X Y).symm
      homEquiv_naturality_left_symm := fun f g ↦ by simp
      homEquiv_naturality_right := fun f g ↦ homCosingleEquiv_naturality_right_symm j f g }

theorem evalCosingleAdjunction_def (j : J) :
    evalCosingleAdjunction C j =
      Adjunction.mkOfHomEquiv
        { homEquiv := fun X Y ↦ (homCosingleEquiv j X Y).symm
          homEquiv_naturality_left_symm := fun f g ↦ by simp
          homEquiv_naturality_right := fun f g ↦
            homCosingleEquiv_naturality_right_symm j f g } := rfl

@[simp, grind =]
theorem evalCosingleAdjunction_homEquiv (j : J) (X : GradedObject J C) (Y : C) :
    (evalCosingleAdjunction C j).homEquiv X Y = (homCosingleEquiv j X Y).symm :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

@[simp, grind =]
theorem evalCosingleAdjunction_counit_app (j : J) (Y : C) :
    (evalCosingleAdjunction C j).counit.app Y = (cosingleObjApplyIso j Y).hom := by
  simp [evalCosingleAdjunction]

@[simp, grind =]
theorem evalCosingleAdjunction_unit_app_eq (j : J) (X : GradedObject J C) :
    ((evalCosingleAdjunction C j).unit.app X) j = (cosingleObjApplyIso j (X j)).inv := by
  simp [evalCosingleAdjunction]

@[simp, grind =]
theorem evalCosingleAdjunction_unit_app_ne (j : J) (X : GradedObject J C) {i : J} (h : i ≠ j) :
    ((evalCosingleAdjunction C j).unit.app X) i =
      (isTerminalCosingleObjApply j (X j) i h).from (X i) := by
  simp [evalCosingleAdjunction, h]

/-- Each component of the counit of `evalCosingleAdjunction C j` is an isomorphism. -/
instance isIso_evalCosingleAdjunction_counit_app (j : J) (Y : C) :
    IsIso ((evalCosingleAdjunction C j).counit.app Y) := by
  rw [evalCosingleAdjunction_counit_app]; infer_instance

/-- The counit of `evalCosingleAdjunction C j` is a natural isomorphism. -/
instance isIso_evalCosingleAdjunction_counit (j : J) : IsIso (evalCosingleAdjunction C j).counit :=
  NatIso.isIso_of_isIso_app _

/-- Explicit `FullyFaithful` structure on `cosingle j : C ⥤ GradedObject J C` in any category with
a terminal object, without assuming zero morphisms. -/
@[expose]
noncomputable def fullyFaithfulCosingle (j : J) : (cosingle (C := C) j).FullyFaithful where
  preimage {X Y} f := (cosingleObjApplyIso j X).inv ≫ f j ≫ (cosingleObjApplyIso j Y).hom
  map_preimage {X Y} f := (homCosingleEquiv j ((cosingle j).obj X) Y).injective (by simp)
  preimage_map _ := by simp

theorem fullyFaithfulCosingle_def (j : J) :
    fullyFaithfulCosingle (C := C) j =
      { preimage := fun {X Y} f ↦
          (cosingleObjApplyIso j X).inv ≫ f j ≫ (cosingleObjApplyIso j Y).hom
        map_preimage := (fullyFaithfulCosingle j).map_preimage
        preimage_map := (fullyFaithfulCosingle j).preimage_map } := rfl

@[simp, grind =]
theorem fullyFaithfulCosingle_preimage (j : J) {X Y : C}
    (f : (cosingle j).obj X ⟶ (cosingle j).obj Y) :
    (fullyFaithfulCosingle j).preimage f =
      (cosingleObjApplyIso j X).inv ≫ f j ≫ (cosingleObjApplyIso j Y).hom := rfl

/-- The cosingle-degree functor `cosingle j` is full in any category with a terminal object. -/
instance cosingleFull (j : J) : (cosingle (C := C) j).Full := (fullyFaithfulCosingle j).full

/-- The cosingle-degree functor `cosingle j` is faithful in any category with a terminal object. -/
instance cosingleFaithful (j : J) : (cosingle (C := C) j).Faithful :=
  (fullyFaithfulCosingle j).faithful

end CosingleAdjunction

/-! ### Section 3: Zero-Object Ambidexterity, Essential Image, Orthogonality, and Linear Hom/End -/

section Ambidextrous

variable {J : Type*} {C : Type*} [Category* C] [HasZeroObject C] [DecidableEq J]

/-- In a category with a zero object, `(single j).obj X i` is a zero object for every `i ≠ j`. -/
theorem isZero_single_obj_apply_of_ne (j : J) (X : C) {i : J} (h : i ≠ j) :
    IsZero ((single j).obj X i) := by
  open ZeroObject in
  exact (isZero_zero C).of_iso ((isZero_zero C).isoIsInitial (isInitialSingleObjApply j X i h)).symm

/-- In a category with a zero object, `(cosingle j).obj X i` is a zero object for every `i ≠ j`. -/
theorem isZero_cosingle_obj_apply_of_ne (j : J) (X : C) {i : J} (h : i ≠ j) :
    IsZero ((cosingle j).obj X i) := by
  open ZeroObject in
  exact (isZero_zero C).of_iso
    ((isZero_zero C).isoIsTerminal (isTerminalCosingleObjApply j X i h)).symm

/-- Componentwise isomorphism `(single j).obj X ≅ (cosingle j).obj X` in a category with a zero
object. -/
@[expose]
noncomputable def singleObjIsoCosingleObj (j : J) (X : C) :
    (single j).obj X ≅ (cosingle j).obj X :=
  isoMk _ _ fun i ↦
    if h : i = j then singleObjApplyIsoOfEq j X i h ≪≫ (cosingleObjApplyIsoOfEq j X i h).symm
    else (isZero_single_obj_apply_of_ne j X h).iso (isZero_cosingle_obj_apply_of_ne j X h)

@[simp, grind =]
theorem singleObjIsoCosingleObj_hom_eq (j : J) (X : C) :
    (singleObjIsoCosingleObj j X).hom j =
      (singleObjApplyIso j X).hom ≫ (cosingleObjApplyIso j X).inv := by
  simp [singleObjIsoCosingleObj]

@[simp, grind =]
theorem singleObjIsoCosingleObj_inv_eq (j : J) (X : C) :
    (singleObjIsoCosingleObj j X).inv j =
      (cosingleObjApplyIso j X).hom ≫ (singleObjApplyIso j X).inv := by
  simp [singleObjIsoCosingleObj]

variable (C) in
/-- In a category with a zero object, the single-degree and cosingle-degree functors `single j`
and `cosingle j` are canonically naturally isomorphic. -/
@[expose]
noncomputable def singleIsoCosingle (j : J) : single (C := C) j ≅ cosingle j :=
  NatIso.ofComponents (singleObjIsoCosingleObj j) fun f ↦ by
    ext i
    by_cases h : i = j
    · subst h; simp
    · exact (isZero_single_obj_apply_of_ne j _ h).eq_of_src _ _

theorem singleIsoCosingle_def (j : J) :
    singleIsoCosingle C j =
      NatIso.ofComponents (singleObjIsoCosingleObj j) fun f ↦
        (singleIsoCosingle C j).hom.naturality f := rfl

@[simp, grind =]
theorem singleIsoCosingle_hom_app_eq (j : J) (X : C) :
    ((singleIsoCosingle C j).hom.app X) j =
      (singleObjApplyIso j X).hom ≫ (cosingleObjApplyIso j X).inv := by
  simp [singleIsoCosingle]

@[simp, grind =]
theorem singleIsoCosingle_inv_app_eq (j : J) (X : C) :
    ((singleIsoCosingle C j).inv.app X) j =
      (cosingleObjApplyIso j X).hom ≫ (singleObjApplyIso j X).inv := by
  simp [singleIsoCosingle]

/-- In a category with a zero object, morphisms `X ⟶ (single j).obj Y` in `GradedObject J C`
correspond bijectively to morphisms `X j ⟶ Y` in `C`. -/
@[expose]
noncomputable def homSingleEquiv (j : J) (X : GradedObject J C) (Y : C) :
    (X ⟶ (single j).obj Y) ≃ (X j ⟶ Y) where
  toFun f := f j ≫ (singleObjApplyIso j Y).hom
  invFun g i :=
    if h : i = j then eqToHom (congrArg X h) ≫ g ≫ (singleObjApplyIsoOfEq j Y i h).inv
    else (isZero_single_obj_apply_of_ne j Y h).from_ (X i)
  left_inv f := by
    ext i
    by_cases h : i = j
    · subst h; simp
    · exact (isZero_single_obj_apply_of_ne j Y h).eq_of_tgt _ _
  right_inv g := by simp

theorem homSingleEquiv_def (j : J) (X : GradedObject J C) (Y : C) :
    homSingleEquiv j X Y =
      { toFun := fun f ↦ f j ≫ (singleObjApplyIso j Y).hom
        invFun := fun g i ↦
          if h : i = j then eqToHom (congrArg X h) ≫ g ≫ (singleObjApplyIsoOfEq j Y i h).inv
          else (isZero_single_obj_apply_of_ne j Y h).from_ (X i)
        left_inv := (homSingleEquiv j X Y).left_inv
        right_inv := (homSingleEquiv j X Y).right_inv } := rfl

@[simp, grind =]
theorem homSingleEquiv_apply (j : J) (X : GradedObject J C) (Y : C) (f : X ⟶ (single j).obj Y) :
    homSingleEquiv j X Y f = f j ≫ (singleObjApplyIso j Y).hom := rfl

/-- Evaluation of `(homSingleEquiv j X Y).symm g` at an index `i` equal to `j`. -/
theorem homSingleEquiv_symm_apply_of_eq (j : J) (X : GradedObject J C) (Y : C)
    (g : X j ⟶ Y) {i : J} (h : i = j) :
    (homSingleEquiv j X Y).symm g i =
      eqToHom (congrArg X h) ≫ g ≫ (singleObjApplyIsoOfEq j Y i h).inv :=
  dite_eq_left h

@[simp, grind =]
theorem homSingleEquiv_symm_apply_eq (j : J) (X : GradedObject J C) (Y : C) (g : X j ⟶ Y) :
    (homSingleEquiv j X Y).symm g j = g ≫ (singleObjApplyIso j Y).inv := by
  simp [homSingleEquiv]

@[simp, grind =]
theorem homSingleEquiv_symm_apply_ne (j : J) (X : GradedObject J C) (Y : C) (g : X j ⟶ Y)
    {i : J} (h : i ≠ j) :
    (homSingleEquiv j X Y).symm g i = (isZero_single_obj_apply_of_ne j Y h).from_ (X i) :=
  dite_eq_right h

/-- Left naturality of `homSingleEquiv` with respect to morphisms in `GradedObject J C`. -/
theorem homSingleEquiv_naturality_left (j : J) {X' X : GradedObject J C} {Y : C}
    (f : X' ⟶ X) (g : X ⟶ (single j).obj Y) :
    homSingleEquiv j X' Y (f ≫ g) = (eval j).map f ≫ homSingleEquiv j X Y g := by simp

/-- Left naturality of `(homSingleEquiv j _ _).symm` with respect to morphisms in
`GradedObject J C`. -/
theorem homSingleEquiv_naturality_left_symm (j : J) {X' X : GradedObject J C} {Y : C}
    (f : X' ⟶ X) (g : X j ⟶ Y) :
    (homSingleEquiv j X' Y).symm ((eval j).map f ≫ g) = f ≫ (homSingleEquiv j X Y).symm g := by
  apply (homSingleEquiv j X' Y).injective
  simp

/-- Right naturality of `homSingleEquiv` with respect to morphisms in `C`. -/
theorem homSingleEquiv_naturality_right (j : J) {X : GradedObject J C} {Y Y' : C}
    (f : X ⟶ (single j).obj Y) (g : Y ⟶ Y') :
    homSingleEquiv j X Y' (f ≫ (single j).map g) = homSingleEquiv j X Y f ≫ g := by simp

/-- Right naturality of `(homSingleEquiv j _ _).symm` with respect to morphisms in `C`. -/
theorem homSingleEquiv_naturality_right_symm (j : J) {X : GradedObject J C} {Y Y' : C}
    (f : X j ⟶ Y) (g : Y ⟶ Y') :
    (homSingleEquiv j X Y').symm (f ≫ g) = (homSingleEquiv j X Y).symm f ≫ (single j).map g := by
  apply (homSingleEquiv j X Y').injective
  simp

variable (C) in
/-- In a category with a zero object, `single j` is also right adjoint to `eval j`, completing the
ambidextrous adjoint triple `single j ⊣ eval j ⊣ single j`. -/
@[expose]
noncomputable def evalSingleAdjunction (j : J) : eval (C := C) j ⊣ single j :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ (homSingleEquiv j X Y).symm
      homEquiv_naturality_left_symm := fun f g ↦ by simp
      homEquiv_naturality_right := fun f g ↦ homSingleEquiv_naturality_right_symm j f g }

theorem evalSingleAdjunction_def (j : J) :
    evalSingleAdjunction C j =
      Adjunction.mkOfHomEquiv
        { homEquiv := fun X Y ↦ (homSingleEquiv j X Y).symm
          homEquiv_naturality_left_symm := fun f g ↦ by simp
          homEquiv_naturality_right := fun f g ↦ homSingleEquiv_naturality_right_symm j f g } := rfl

@[simp, grind =]
theorem evalSingleAdjunction_homEquiv (j : J) (X : GradedObject J C) (Y : C) :
    (evalSingleAdjunction C j).homEquiv X Y = (homSingleEquiv j X Y).symm :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

@[simp, grind =]
theorem evalSingleAdjunction_counit_app (j : J) (Y : C) :
    (evalSingleAdjunction C j).counit.app Y = (singleObjApplyIso j Y).hom := by
  simp [evalSingleAdjunction]

@[simp, grind =]
theorem evalSingleAdjunction_unit_app_eq (j : J) (X : GradedObject J C) :
    ((evalSingleAdjunction C j).unit.app X) j = (singleObjApplyIso j (X j)).inv := by
  simp [evalSingleAdjunction]

@[simp, grind =]
theorem evalSingleAdjunction_unit_app_ne (j : J) (X : GradedObject J C) {i : J} (h : i ≠ j) :
    ((evalSingleAdjunction C j).unit.app X) i =
      (isZero_single_obj_apply_of_ne j (X j) h).from_ (X i) := by
  simp [evalSingleAdjunction, h]

/-- Each component of the counit of `evalSingleAdjunction C j` is an isomorphism. -/
instance isIso_evalSingleAdjunction_counit_app (j : J) (Y : C) :
    IsIso ((evalSingleAdjunction C j).counit.app Y) := by
  rw [evalSingleAdjunction_counit_app]; infer_instance

/-- The counit of `evalSingleAdjunction C j` is a natural isomorphism. -/
instance isIso_evalSingleAdjunction_counit (j : J) : IsIso (evalSingleAdjunction C j).counit :=
  NatIso.isIso_of_isIso_app _

/-- In a category with a zero object, the counit of `single j ⊣ eval j` and unit of
`eval j ⊣ single j` exhibit `(single j).obj (X j)` as a canonical retract of `X`. -/
@[expose]
noncomputable def retractSingleEval (j : J) (X : GradedObject J C) :
    Retract ((single j).obj (X j)) X where
  i := (singleEvalAdjunction C j).counit.app X
  r := (evalSingleAdjunction C j).unit.app X
  retract := by
    ext i
    by_cases h : i = j
    · subst h; simp
    · exact (isZero_single_obj_apply_of_ne j (X j) h).eq_of_src _ _

theorem retractSingleEval_def (j : J) (X : GradedObject J C) :
    retractSingleEval j X =
      { i := (singleEvalAdjunction C j).counit.app X
        r := (evalSingleAdjunction C j).unit.app X
        retract := (retractSingleEval j X).retract } := rfl

@[simp, grind =]
theorem retractSingleEval_i (j : J) (X : GradedObject J C) :
    (retractSingleEval j X).i = (singleEvalAdjunction C j).counit.app X := rfl

@[simp, grind =]
theorem retractSingleEval_r (j : J) (X : GradedObject J C) :
    (retractSingleEval j X).r = (evalSingleAdjunction C j).unit.app X := rfl

/-- If `X : GradedObject J C` vanishes in all degrees `i ≠ j`, the counit of `single j ⊣ eval j`
is an isomorphism `(single j).obj (X j) ≅ X` with inverse the unit of `eval j ⊣ single j`. -/
@[expose]
noncomputable def singleEvalIsoOfIsZeroOutside {X : GradedObject J C} (j : J)
    (hX : ∀ i, i ≠ j → IsZero (X i)) : (single j).obj (X j) ≅ X where
  hom := (singleEvalAdjunction C j).counit.app X
  inv := (evalSingleAdjunction C j).unit.app X
  hom_inv_id := (retractSingleEval j X).retract
  inv_hom_id := by
    ext i
    by_cases h : i = j
    · subst h; simp
    · exact (hX i h).eq_of_src _ _

theorem singleEvalIsoOfIsZeroOutside_def {X : GradedObject J C} (j : J)
    (hX : ∀ i, i ≠ j → IsZero (X i)) :
    singleEvalIsoOfIsZeroOutside j hX =
      { hom := (singleEvalAdjunction C j).counit.app X
        inv := (evalSingleAdjunction C j).unit.app X
        hom_inv_id := (retractSingleEval j X).retract
        inv_hom_id := (singleEvalIsoOfIsZeroOutside j hX).inv_hom_id } := rfl

@[simp, grind =]
theorem singleEvalIsoOfIsZeroOutside_hom {X : GradedObject J C} (j : J)
    (hX : ∀ i, i ≠ j → IsZero (X i)) :
    (singleEvalIsoOfIsZeroOutside j hX).hom = (singleEvalAdjunction C j).counit.app X := rfl

@[simp, grind =]
theorem singleEvalIsoOfIsZeroOutside_inv {X : GradedObject J C} (j : J)
    (hX : ∀ i, i ≠ j → IsZero (X i)) :
    (singleEvalIsoOfIsZeroOutside j hX).inv = (evalSingleAdjunction C j).unit.app X := rfl

/-- A graded object `X` over a category with a zero object lies in the essential image of
`single j` if and only if `X i` is a zero object for every degree `i ≠ j`. -/
@[scoped grind =]
theorem mem_essImage_single_iff (j : J) (X : GradedObject J C) :
    (single j).essImage X ↔ ∀ i, i ≠ j → IsZero (X i) where
  mp := by
    rintro ⟨Y, ⟨e⟩⟩ i hij
    exact (isZero_single_obj_apply_of_ne j Y hij).of_iso ((eval i).mapIso e).symm
  mpr hX := ⟨X j, ⟨singleEvalIsoOfIsZeroOutside j hX⟩⟩

end Ambidextrous

section Orthogonality

variable {J : Type*} {C : Type*} [Category* C] [HasInitial C] [HasZeroMorphisms C] [DecidableEq J]

/-- Morphisms between single-degree objects concentrated in distinct degrees `i ≠ j` vanish. -/
theorem hom_single_eq_zero_of_ne {i j : J} (hij : i ≠ j) {X Y : C}
    (f : (single i).obj X ⟶ (single j).obj Y) : f = 0 := by
  apply (singleHomEquiv i X ((single j).obj Y)).injective
  exact (isInitialSingleObjApply j Y i hij).isZero.eq_of_tgt _ _

/-- For distinct degrees `i ≠ j`, the morphism type `(single i).obj X ⟶ (single j).obj Y` is a
subsingleton. -/
theorem subsingleton_single_hom_of_ne {i j : J} (hij : i ≠ j) (X Y : C) :
    Subsingleton ((single i).obj X ⟶ (single j).obj Y) :=
  ⟨fun f g ↦ (hom_single_eq_zero_of_ne hij f).trans (hom_single_eq_zero_of_ne hij g).symm⟩

/-- If `X : C` is not a zero object, `(single i).obj X` and `(single j).obj Y` cannot be
isomorphic for distinct degrees `i ≠ j`. -/
theorem isEmpty_single_iso_of_ne {i j : J} (hij : i ≠ j) {X : C} (hX : ¬ IsZero X) (Y : C) :
    IsEmpty ((single i).obj X ≅ (single j).obj Y) :=
  ⟨fun e ↦ hX (((isInitialSingleObjApply j Y i hij).isZero.of_iso
    ((eval i).mapIso e)).of_iso (singleObjApplyIso i X).symm)⟩

end Orthogonality

section LinearSingle

variable {J : Type*} {C : Type*} [Category* C] [Preadditive C]

/-- Evaluation `eval j : GradedObject J C ⥤ C` in degree `j` is an additive functor. -/
scoped instance evalAdditive (j : J) : (eval (C := C) j).Additive where map_add := rfl

/-- Evaluation `eval j : GradedObject J C ⥤ C` in degree `j` is an `R`-linear functor. -/
scoped instance evalLinear (R : Type*) [Semiring R] [Linear R C] (j : J) :
    (eval (C := C) j).Linear R where map_smul _ _ := rfl

/-- The single-degree functor `single j` is additive whenever `C` is preadditive and has an
initial object. -/
scoped instance singleAdditive [HasInitial C] [DecidableEq J] (j : J) :
    (single (C := C) j).Additive :=
  (singleEvalAdjunction C j).left_adjoint_additive

/-- The single-degree functor `single j` is `R`-linear whenever `C` is `R`-linear and has an
initial object. -/
scoped instance singleLinear [HasInitial C] [DecidableEq J] (R : Type*) [Semiring R] [Linear R C]
    (j : J) : (single (C := C) j).Linear R where
  map_smul {X Y} _ _ := (singleHomEquiv j X ((single j).obj Y)).injective (by simp)

/-- The cosingle-degree functor `cosingle j` is additive whenever `C` is preadditive and has a
terminal object. -/
scoped instance cosingleAdditive [HasTerminal C] [DecidableEq J] (j : J) :
    (cosingle (C := C) j).Additive :=
  (evalCosingleAdjunction C j).right_adjoint_additive

/-- The cosingle-degree functor `cosingle j` is `R`-linear whenever `C` is `R`-linear and has a
terminal object. -/
scoped instance cosingleLinear [HasTerminal C] [DecidableEq J] (R : Type*) [Semiring R]
    [Linear R C] (j : J) : (cosingle (C := C) j).Linear R where
  map_smul {X Y} _ _ := (homCosingleEquiv j ((cosingle j).obj X) Y).injective (by simp)

/-- Additive equivalence `((single j).obj X ⟶ Y) ≃+ (X ⟶ Y j)` in a preadditive category with an
initial object. -/
@[expose]
noncomputable def singleHomAddEquiv [HasInitial C] [DecidableEq J]
    (j : J) (X : C) (Y : GradedObject J C) : ((single j).obj X ⟶ Y) ≃+ (X ⟶ Y j) where
  toEquiv := singleHomEquiv j X Y
  map_add' _ _ := by simp [Preadditive.comp_add]

theorem singleHomAddEquiv_def [HasInitial C] [DecidableEq J]
    (j : J) (X : C) (Y : GradedObject J C) :
    singleHomAddEquiv j X Y =
      { toEquiv := singleHomEquiv j X Y, map_add' := (singleHomAddEquiv j X Y).map_add' } := rfl

@[simp, grind =]
theorem singleHomAddEquiv_apply [HasInitial C] [DecidableEq J]
    (j : J) (X : C) (Y : GradedObject J C) (f : (single j).obj X ⟶ Y) :
    singleHomAddEquiv j X Y f = (singleObjApplyIso j X).inv ≫ f j := rfl

@[simp, grind =]
theorem singleHomAddEquiv_symm_apply [HasInitial C] [DecidableEq J]
    (j : J) (X : C) (Y : GradedObject J C) (g : X ⟶ Y j) :
    (singleHomAddEquiv j X Y).symm g = (singleHomEquiv j X Y).symm g := rfl

/-- `R`-linear equivalence `((single j).obj X ⟶ Y) ≃ₗ[R] (X ⟶ Y j)` in an `R`-linear category
with an initial object. -/
@[expose]
noncomputable def singleHomLinearEquiv [HasInitial C] [DecidableEq J]
    (R : Type*) [Semiring R] [Linear R C] (j : J) (X : C) (Y : GradedObject J C) :
    ((single j).obj X ⟶ Y) ≃ₗ[R] (X ⟶ Y j) where
  toAddEquiv := singleHomAddEquiv j X Y
  map_smul' _ _ := by simp

theorem singleHomLinearEquiv_def [HasInitial C] [DecidableEq J]
    (R : Type*) [Semiring R] [Linear R C] (j : J) (X : C) (Y : GradedObject J C) :
    singleHomLinearEquiv R j X Y =
      { toAddEquiv := singleHomAddEquiv j X Y
        map_smul' := (singleHomLinearEquiv R j X Y).map_smul' } := rfl

@[simp, grind =]
theorem singleHomLinearEquiv_apply [HasInitial C] [DecidableEq J]
    (R : Type*) [Semiring R] [Linear R C] (j : J) (X : C) (Y : GradedObject J C)
    (f : (single j).obj X ⟶ Y) :
    singleHomLinearEquiv R j X Y f = (singleObjApplyIso j X).inv ≫ f j := rfl

@[simp, grind =]
theorem singleHomLinearEquiv_symm_apply [HasInitial C] [DecidableEq J]
    (R : Type*) [Semiring R] [Linear R C] (j : J) (X : C) (Y : GradedObject J C) (g : X ⟶ Y j) :
    (singleHomLinearEquiv R j X Y).symm g = (singleHomEquiv j X Y).symm g := rfl

/-- Additive equivalence `(X ⟶ (single j).obj Y) ≃+ (X j ⟶ Y)` in a preadditive category with a
zero object. -/
@[expose]
noncomputable def homSingleAddEquiv [HasZeroObject C] [DecidableEq J]
    (j : J) (X : GradedObject J C) (Y : C) : (X ⟶ (single j).obj Y) ≃+ (X j ⟶ Y) where
  toEquiv := homSingleEquiv j X Y
  map_add' _ _ := by simp [Preadditive.add_comp]

theorem homSingleAddEquiv_def [HasZeroObject C] [DecidableEq J]
    (j : J) (X : GradedObject J C) (Y : C) :
    homSingleAddEquiv j X Y =
      { toEquiv := homSingleEquiv j X Y, map_add' := (homSingleAddEquiv j X Y).map_add' } := rfl

@[simp, grind =]
theorem homSingleAddEquiv_apply [HasZeroObject C] [DecidableEq J]
    (j : J) (X : GradedObject J C) (Y : C) (f : X ⟶ (single j).obj Y) :
    homSingleAddEquiv j X Y f = f j ≫ (singleObjApplyIso j Y).hom := rfl

@[simp, grind =]
theorem homSingleAddEquiv_symm_apply [HasZeroObject C] [DecidableEq J]
    (j : J) (X : GradedObject J C) (Y : C) (g : X j ⟶ Y) :
    (homSingleAddEquiv j X Y).symm g = (homSingleEquiv j X Y).symm g := rfl

/-- `R`-linear equivalence `(X ⟶ (single j).obj Y) ≃ₗ[R] (X j ⟶ Y)` in an `R`-linear category
with a zero object. -/
@[expose]
noncomputable def homSingleLinearEquiv [HasZeroObject C] [DecidableEq J]
    (R : Type*) [Semiring R] [Linear R C] (j : J) (X : GradedObject J C) (Y : C) :
    (X ⟶ (single j).obj Y) ≃ₗ[R] (X j ⟶ Y) where
  toAddEquiv := homSingleAddEquiv j X Y
  map_smul' _ _ := by simp

theorem homSingleLinearEquiv_def [HasZeroObject C] [DecidableEq J]
    (R : Type*) [Semiring R] [Linear R C] (j : J) (X : GradedObject J C) (Y : C) :
    homSingleLinearEquiv R j X Y =
      { toAddEquiv := homSingleAddEquiv j X Y
        map_smul' := (homSingleLinearEquiv R j X Y).map_smul' } := rfl

@[simp, grind =]
theorem homSingleLinearEquiv_apply [HasZeroObject C] [DecidableEq J]
    (R : Type*) [Semiring R] [Linear R C] (j : J) (X : GradedObject J C) (Y : C)
    (f : X ⟶ (single j).obj Y) :
    homSingleLinearEquiv R j X Y f = f j ≫ (singleObjApplyIso j Y).hom := rfl

@[simp, grind =]
theorem homSingleLinearEquiv_symm_apply [HasZeroObject C] [DecidableEq J]
    (R : Type*) [Semiring R] [Linear R C] (j : J) (X : GradedObject J C) (Y : C) (g : X j ⟶ Y) :
    (homSingleLinearEquiv R j X Y).symm g = (homSingleEquiv j X Y).symm g := rfl

/-- Ring isomorphism `End ((single j).obj X) ≃+* End X` induced by evaluation in degree `j` in a
preadditive category with an initial object. -/
@[expose]
noncomputable def singleEndRingEquiv [HasInitial C] [DecidableEq J] (j : J) (X : C) :
    End ((single j).obj X) ≃+* End X where
  toFun f := End.of ((singleObjApplyIso j X).inv ≫ f.asHom j ≫ (singleObjApplyIso j X).hom)
  invFun g := End.of ((single j).map g.asHom)
  left_inv f := End.ext ((singleHomEquiv j X ((single j).obj X)).injective (by simp))
  right_inv _ := End.ext (by simp)
  map_mul' _ _ := End.ext (by simp)
  map_add' _ _ := End.ext (by simp [Preadditive.add_comp, Preadditive.comp_add])

theorem singleEndRingEquiv_def [HasInitial C] [DecidableEq J] (j : J) (X : C) :
    singleEndRingEquiv j X =
      { toFun := fun f ↦
          End.of ((singleObjApplyIso j X).inv ≫ f.asHom j ≫ (singleObjApplyIso j X).hom)
        invFun := fun g ↦ End.of ((single j).map g.asHom)
        left_inv := (singleEndRingEquiv j X).left_inv
        right_inv := (singleEndRingEquiv j X).right_inv
        map_mul' := (singleEndRingEquiv j X).map_mul'
        map_add' := (singleEndRingEquiv j X).map_add' } := rfl

@[simp, grind =]
theorem singleEndRingEquiv_apply_asHom [HasInitial C] [DecidableEq J] (j : J) (X : C)
    (f : End ((single j).obj X)) :
    (singleEndRingEquiv j X f).asHom =
      (singleObjApplyIso j X).inv ≫ f.asHom j ≫ (singleObjApplyIso j X).hom := rfl

@[simp, grind =]
theorem singleEndRingEquiv_symm_apply_asHom [HasInitial C] [DecidableEq J] (j : J) (X : C)
    (g : End X) :
    ((singleEndRingEquiv j X).symm g).asHom = (single j).map g.asHom := rfl

/-- `R`-algebra isomorphism `End ((single j).obj X) ≃ₐ[R] End X` over a commutative semiring `R`
in an `R`-linear category with an initial object. -/
@[expose]
noncomputable def singleEndAlgEquiv [HasInitial C] [DecidableEq J]
    (R : Type*) [CommSemiring R] [Linear R C] (j : J) (X : C) :
    End ((single j).obj X) ≃ₐ[R] End X where
  __ := singleEndRingEquiv j X
  commutes' r := by
    apply End.ext
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp

theorem singleEndAlgEquiv_def [HasInitial C] [DecidableEq J]
    (R : Type*) [CommSemiring R] [Linear R C] (j : J) (X : C) :
    singleEndAlgEquiv R j X =
      AlgEquiv.ofRingEquiv (f := singleEndRingEquiv j X)
        (singleEndAlgEquiv R j X).commutes' := rfl

@[simp, grind =]
theorem singleEndAlgEquiv_apply_asHom [HasInitial C] [DecidableEq J]
    (R : Type*) [CommSemiring R] [Linear R C] (j : J) (X : C) (f : End ((single j).obj X)) :
    (singleEndAlgEquiv R j X f).asHom =
      (singleObjApplyIso j X).inv ≫ f.asHom j ≫ (singleObjApplyIso j X).hom := rfl

@[simp, grind =]
theorem singleEndAlgEquiv_symm_apply_asHom [HasInitial C] [DecidableEq J]
    (R : Type*) [CommSemiring R] [Linear R C] (j : J) (X : C) (g : End X) :
    ((singleEndAlgEquiv R j X).symm g).asHom = (single j).map g.asHom := rfl

/-- The underlying ring isomorphism of `singleEndAlgEquiv R j X` is `singleEndRingEquiv j X`. -/
theorem singleEndAlgEquiv_toRingEquiv [HasInitial C] [DecidableEq J]
    (R : Type*) [CommSemiring R] [Linear R C] (j : J) (X : C) :
    (singleEndAlgEquiv R j X).toRingEquiv = singleEndRingEquiv j X := rfl

end LinearSingle

end PaperLib.CategoryTheory.GradedObject
