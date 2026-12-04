module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Yoneda
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Pointwise Left Kan Extensions of Presheaves and Finite-Limit Preservation

This module develops reusable infrastructure for the left Kan extension functor
`F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (Dᵒᵖ ⥤ Type w)` along `F.op` for a functor `F : C ⥤ D` between
categories in arbitrary universes, under pointwise smallness and cofilteredness hypotheses on the
coslice categories `StructuredArrow d F`.

## Main declarations

- `PaperLib.CategoryTheory.small_costructuredArrow_op_of_structuredArrow`,
  `PaperLib.CategoryTheory.small_costructuredArrow_op_iff`: transfer of `w`-smallness between
  `StructuredArrow d F` and `CostructuredArrow F.op (op d)` via `structuredArrowOpEquivalence F d`.
- `PaperLib.CategoryTheory.isFiltered_costructuredArrow_op_of_isCofiltered`,
  `PaperLib.CategoryTheory.isFiltered_costructuredArrow_op_iff`: transfer between cofilteredness of
  `StructuredArrow d F` and filteredness of `CostructuredArrow F.op (op d)`.
- `PaperLib.CategoryTheory.hasPointwiseLeftKanExtension_op_of_small`,
  `PaperLib.CategoryTheory.hasLeftKanExtension_op_of_small`,
  `PaperLib.CategoryTheory.isPointwiseLeftKanExtensionLanOp`: existence and pointwiseness of left
  Kan extensions `F.op.lan.obj P` when each `StructuredArrow d F` is `w`-small.
- `PaperLib.CategoryTheory.lanOpCompEvaluationIso`: natural isomorphism identifying evaluation of
  `F.op.lan` at `op d` with `CostructuredArrow.proj F.op (op d)` precomposition followed by
  `Limits.colim`.
- `PaperLib.CategoryTheory.preservesFiniteLimits_lan_op`,
  `PaperLib.CategoryTheory.isTerminalLanOpMapTerminal`,
  `PaperLib.CategoryTheory.isPullback_lan_op_map`: preservation of finite limits, terminal
  presheaves, and pullback squares by `F.op.lan` when each `StructuredArrow d F` is `w`-small and
  cofiltered.
- `PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan`: natural isomorphism
  `F ⋙ yoneda ≅ yoneda ⋙ F.op.lan` for categories with morphisms in `Type v`.

## References

- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, doi:10.1007/978-1-4612-9839-7.
- M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1: Théorie des topos (Exposés I à IV)*, Lecture Notes in Mathematics
  **269**, Springer-Verlag, Berlin, 1972, doi:10.1007/bfb0081551.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer-Verlag, Berlin, 2006, doi:10.1007/3-540-27950-4.
- V. Voevodsky, *A C-system defined by a universe category*, Theory Appl. Categ. **30** (2015),
  1181--1215, doi:10.70930/tac/a8860iyd.
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.
-/

public section

universe w v v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Presheaf Opposite

namespace PaperLib.CategoryTheory

section SmallAndFiltered

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-- If the coslice category `StructuredArrow d F` is `w`-small, then the slice category
`CostructuredArrow F.op (op d)` is `w`-small via `structuredArrowOpEquivalence F d`. -/
theorem small_costructuredArrow_op_of_structuredArrow (d : D)
    [Small.{w} (StructuredArrow d F)] :
    Small.{w} (CostructuredArrow F.op (op d)) :=
  small_of_surjective
    (f := fun X : (StructuredArrow d F)ᵒᵖ ↦
      (structuredArrowOpEquivalence F d).functor.obj X)
    fun Y ↦ ⟨op (StructuredArrow.mk Y.hom.unop), rfl⟩

/-- The slice category `CostructuredArrow F.op (op d)` is `w`-small if and only if the coslice
category `StructuredArrow d F` is `w`-small. -/
theorem small_costructuredArrow_op_iff (d : D) :
    Small.{w} (CostructuredArrow F.op (op d)) ↔ Small.{w} (StructuredArrow d F) :=
  ⟨fun _ ↦ small_of_surjective
    (f := fun Y : (CostructuredArrow F.op (op d))ᵒᵖ ↦
      (CostructuredArrow.toStructuredArrow' F d).obj Y)
    fun X ↦ ⟨op (CostructuredArrow.mk (Y := op X.right) X.hom.op), rfl⟩,
  fun _ ↦ small_costructuredArrow_op_of_structuredArrow F d⟩

/-- If the coslice category `StructuredArrow d F` is cofiltered, then the slice category
`CostructuredArrow F.op (op d)` is filtered via `structuredArrowOpEquivalence F d`. -/
theorem isFiltered_costructuredArrow_op_of_isCofiltered (d : D)
    [IsCofiltered (StructuredArrow d F)] :
    IsFiltered (CostructuredArrow F.op (op d)) :=
  IsFiltered.of_equivalence (structuredArrowOpEquivalence F d)

/-- The slice category `CostructuredArrow F.op (op d)` is filtered if and only if the coslice
category `StructuredArrow d F` is cofiltered. -/
theorem isFiltered_costructuredArrow_op_iff (d : D) :
    IsFiltered (CostructuredArrow F.op (op d)) ↔ IsCofiltered (StructuredArrow d F) :=
  ⟨fun _ ↦
    have : IsFiltered (StructuredArrow d F)ᵒᵖ :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence F d).symm
    isCofiltered_of_isFiltered_op _,
  fun _ ↦ isFiltered_costructuredArrow_op_of_isCofiltered F d⟩

/-- If every coslice category `StructuredArrow d F` is `w`-small, then every presheaf
`P : Cᵒᵖ ⥤ Type w` admits a pointwise left Kan extension along `F.op`. -/
theorem hasPointwiseLeftKanExtension_op_of_small
    [∀ d : D, Small.{w} (StructuredArrow d F)] (P : Cᵒᵖ ⥤ Type w) :
    F.op.HasPointwiseLeftKanExtension P := fun Y ↦ by
  have : Small.{w} (CostructuredArrow F.op Y) :=
    small_costructuredArrow_op_of_structuredArrow F Y.unop
  exact Limits.Types.hasColimit _

/-- If every coslice category `StructuredArrow d F` is `w`-small, then every presheaf
`P : Cᵒᵖ ⥤ Type w` admits a left Kan extension along `F.op`. -/
theorem hasLeftKanExtension_op_of_small
    [∀ d : D, Small.{w} (StructuredArrow d F)] (P : Cᵒᵖ ⥤ Type w) :
    F.op.HasLeftKanExtension P :=
  have : F.op.HasPointwiseLeftKanExtension P :=
    hasPointwiseLeftKanExtension_op_of_small F P
  (F.op.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension P).hasLeftKanExtension

/-- When every coslice category `StructuredArrow d F` is `w`-small, the chosen left Kan extension
`(F.op.lan.obj P, F.op.lanUnit.app P)` is a pointwise left Kan extension. -/
@[expose]
noncomputable def isPointwiseLeftKanExtensionLanOp
    [∀ d : D, Small.{w} (StructuredArrow d F)] (P : Cᵒᵖ ⥤ Type w) :
    (Functor.LeftExtension.mk
      ((@Functor.lan _ _ _ _ F.op (Type w) _ (hasLeftKanExtension_op_of_small F)).obj P)
      ((@Functor.lanUnit _ _ _ _ F.op (Type w) _
        (hasLeftKanExtension_op_of_small F)).app P)).IsPointwiseLeftKanExtension :=
  have : ∀ Q : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension Q :=
    hasLeftKanExtension_op_of_small F
  have : F.op.HasPointwiseLeftKanExtension P :=
    hasPointwiseLeftKanExtension_op_of_small F P
  F.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit P

/-- Evaluation of `F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (Dᵒᵖ ⥤ Type w)` at `op d` is naturally
isomorphic to taking the colimit over `CostructuredArrow F.op (op d)` after precomposition
with `CostructuredArrow.proj F.op (op d)`. -/
@[expose]
noncomputable def lanOpCompEvaluationIso
    [∀ d : D, Small.{w} (StructuredArrow d F)] (d : D) :
    (@Functor.lan _ _ _ _ F.op (Type w) _ (hasLeftKanExtension_op_of_small F)) ⋙
        (evaluation Dᵒᵖ (Type w)).obj (op d) ≅
      (Functor.whiskeringLeft _ _ (Type w)).obj (CostructuredArrow.proj F.op (op d)) ⋙
        (@Limits.colim _ _ (Type w) _
          (@Limits.Types.hasColimitsOfShape _ _
            (small_costructuredArrow_op_of_structuredArrow F d))) :=
  have : ∀ Q : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension Q :=
    hasLeftKanExtension_op_of_small F
  have : Small.{w} (CostructuredArrow F.op (op d)) :=
    small_costructuredArrow_op_of_structuredArrow F d
  NatIso.ofComponents
    (fun P ↦
      have : F.op.HasPointwiseLeftKanExtension P :=
        hasPointwiseLeftKanExtension_op_of_small F P
      F.op.leftKanExtensionObjIsoColimit P (op d))
    (fun {P₁ P₂} φ ↦ by
      have : F.op.HasPointwiseLeftKanExtension P₁ :=
        hasPointwiseLeftKanExtension_op_of_small F P₁
      have : F.op.HasPointwiseLeftKanExtension P₂ :=
        hasPointwiseLeftKanExtension_op_of_small F P₂
      apply (F.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit P₁ (op d)).hom_ext
      intro g
      dsimp only [Functor.LeftExtension.coconeAt_pt, Functor.LeftExtension.coconeAt_ι_app,
        Functor.LeftExtension.mk_right, Functor.LeftExtension.mk_hom, Functor.comp_obj,
        Functor.comp_map, evaluation_obj_obj, evaluation_obj_map,
        Functor.whiskeringLeft_obj_obj, Functor.whiskeringLeft_obj_map]
      simp only [Functor.lan, Category.assoc]
      rw [NatTrans.naturality_assoc, Functor.descOfIsLeftKanExtension_fac_app_assoc,
        NatTrans.comp_app, Category.assoc, F.op.ι_leftKanExtensionObjIsoColimit_hom,
        F.op.ι_leftKanExtensionObjIsoColimit_hom_assoc, Limits.colim_map, Limits.ι_colimMap,
        Functor.whiskerLeft_app]
      rfl)

/-- Evaluating `((lanOpCompEvaluationIso F d).inv.app P)` after a colimit inclusion yields the
corresponding Kan-extension unit leg. -/
@[reassoc (attr := simp)]
lemma ι_lanOpCompEvaluationIso_inv_app
    [∀ d : D, Small.{w} (StructuredArrow d F)] (d : D) (P : Cᵒᵖ ⥤ Type w)
    (g : CostructuredArrow F.op (op d)) :
    (@Limits.colimit.ι _ _ (Type w) _ (CostructuredArrow.proj F.op (op d) ⋙ P)
        ((@Limits.Types.hasColimitsOfShape _ _
          (small_costructuredArrow_op_of_structuredArrow F d)).has_colimit _) g) ≫
      (lanOpCompEvaluationIso F d).inv.app P =
    ((@Functor.lanUnit _ _ _ _ F.op (Type w) _
        (hasLeftKanExtension_op_of_small F)).app P).app g.left ≫
      ((@Functor.lan _ _ _ _ F.op (Type w) _
        (hasLeftKanExtension_op_of_small F)).obj P).map g.hom := by
  have : ∀ Q : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension Q :=
    hasLeftKanExtension_op_of_small F
  have : Small.{w} (CostructuredArrow F.op (op d)) :=
    small_costructuredArrow_op_of_structuredArrow F d
  have : F.op.HasPointwiseLeftKanExtension P :=
    hasPointwiseLeftKanExtension_op_of_small F P
  exact F.op.ι_leftKanExtensionObjIsoColimit_inv P (op d) g

/-- Composing a Kan-extension unit leg with `(lanOpCompEvaluationIso F d).hom.app P` recovers
the corresponding colimit inclusion. -/
@[reassoc (attr := simp)]
lemma lanUnit_map_lanOpCompEvaluationIso_hom_app
    [∀ d : D, Small.{w} (StructuredArrow d F)] (d : D) (P : Cᵒᵖ ⥤ Type w)
    (g : CostructuredArrow F.op (op d)) :
    ((@Functor.lanUnit _ _ _ _ F.op (Type w) _
        (hasLeftKanExtension_op_of_small F)).app P).app g.left ≫
      ((@Functor.lan _ _ _ _ F.op (Type w) _
        (hasLeftKanExtension_op_of_small F)).obj P).map g.hom ≫
      (lanOpCompEvaluationIso F d).hom.app P =
    (@Limits.colimit.ι _ _ (Type w) _ (CostructuredArrow.proj F.op (op d) ⋙ P)
      ((@Limits.Types.hasColimitsOfShape _ _
        (small_costructuredArrow_op_of_structuredArrow F d)).has_colimit _) g) := by
  have : ∀ Q : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension Q :=
    hasLeftKanExtension_op_of_small F
  have : Small.{w} (CostructuredArrow F.op (op d)) :=
    small_costructuredArrow_op_of_structuredArrow F d
  have : F.op.HasPointwiseLeftKanExtension P :=
    hasPointwiseLeftKanExtension_op_of_small F P
  exact F.op.ι_leftKanExtensionObjIsoColimit_hom P (op d) g

/-- If every coslice category `StructuredArrow d F` is `w`-small and cofiltered, then
`F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (Dᵒᵖ ⥤ Type w)` preserves finite limits. -/
theorem preservesFiniteLimits_lan_op
    [∀ d : D, Small.{w} (StructuredArrow d F)]
    [∀ d : D, IsCofiltered (StructuredArrow d F)] :
    Limits.PreservesFiniteLimits
      ((@Functor.lan _ _ _ _ F.op (Type w) _ (hasLeftKanExtension_op_of_small F)) :
        (Cᵒᵖ ⥤ Type w) ⥤ (Dᵒᵖ ⥤ Type w)) :=
  have : ∀ Q : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension Q :=
    hasLeftKanExtension_op_of_small F
  preservesFiniteLimits_of_evaluation _ fun K ↦ by
    cases K with
    | op d =>
      have : Small.{w} (CostructuredArrow F.op (op d)) :=
        small_costructuredArrow_op_of_structuredArrow F d
      have : IsFiltered (CostructuredArrow F.op (op d)) :=
        isFiltered_costructuredArrow_op_of_isCofiltered F d
      have : Limits.PreservesFiniteLimits
          ((Functor.whiskeringLeft _ _ (Type w)).obj (CostructuredArrow.proj F.op (op d)) ⋙
            Limits.colim) :=
        Limits.comp_preservesFiniteLimits _ _
      exact Limits.preservesFiniteLimits_of_natIso (lanOpCompEvaluationIso F d).symm

/-- If every coslice category `StructuredArrow d F` is `w`-small and cofiltered, then
`F.op.lan` maps terminal presheaves to terminal presheaves. -/
@[expose]
noncomputable def isTerminalLanOpMapTerminal
    [∀ d : D, Small.{w} (StructuredArrow d F)]
    [∀ d : D, IsCofiltered (StructuredArrow d F)]
    {T : Cᵒᵖ ⥤ Type w} (hT : Limits.IsTerminal T) :
    Limits.IsTerminal
      ((@Functor.lan _ _ _ _ F.op (Type w) _ (hasLeftKanExtension_op_of_small F)).obj T) :=
  have : ∀ Q : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension Q :=
    hasLeftKanExtension_op_of_small F
  have : Limits.PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (Dᵒᵖ ⥤ Type w)) :=
    preservesFiniteLimits_lan_op F
  hT.isTerminalObj F.op.lan T

/-- If every coslice category `StructuredArrow d F` is `w`-small and cofiltered, then
`F.op.lan` preserves pullback squares in presheaves. -/
theorem isPullback_lan_op_map
    [∀ d : D, Small.{w} (StructuredArrow d F)]
    [∀ d : D, IsCofiltered (StructuredArrow d F)]
    {P X Y Z : Cᵒᵖ ⥤ Type w} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback
      ((@Functor.lan _ _ _ _ F.op (Type w) _ (hasLeftKanExtension_op_of_small F)).map fst)
      ((@Functor.lan _ _ _ _ F.op (Type w) _ (hasLeftKanExtension_op_of_small F)).map snd)
      ((@Functor.lan _ _ _ _ F.op (Type w) _ (hasLeftKanExtension_op_of_small F)).map f)
      ((@Functor.lan _ _ _ _ F.op (Type w) _ (hasLeftKanExtension_op_of_small F)).map g) :=
  have : ∀ Q : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension Q :=
    hasLeftKanExtension_op_of_small F
  have : Limits.PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (Dᵒᵖ ⥤ Type w)) :=
    preservesFiniteLimits_lan_op F
  h.map F.op.lan

end SmallAndFiltered

namespace Presheaf

section Yoneda

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D] (F : C ⥤ D)
  [∀ P : Cᵒᵖ ⥤ Type v, F.op.HasLeftKanExtension P]

/-- `F ⋙ yoneda` is naturally isomorphic to `yoneda ⋙ F.op.lan` whenever `F.op` admits left
Kan extensions of `Type v`-valued presheaves. -/
@[expose]
noncomputable def compYonedaIsoYonedaCompLan :
    F ⋙ yoneda ≅ yoneda ⋙ F.op.lan :=
  Functor.isoWhiskerLeft F shrinkYonedaIsoYoneda.symm ≪≫
    CategoryTheory.Presheaf.compShrinkYonedaIsoShrinkYonedaCompLan.{v} F ≪≫
    Functor.isoWhiskerRight shrinkYonedaIsoYoneda F.op.lan

/-- Whiskering `(compYonedaIsoYonedaCompLan F).inv.app X` on the left by `F.op` and composing
with the Kan-extension unit recovers `yonedaMap F X`. -/
@[reassoc (attr := simp)]
lemma comp_whiskerLeft_compYonedaIsoYonedaCompLan_inv_app (X : C) :
    F.op.lanUnit.app (yoneda.obj X) ≫
      Functor.whiskerLeft F.op ((compYonedaIsoYonedaCompLan F).inv.app X) =
    yonedaMap F X := by
  dsimp [compYonedaIsoYonedaCompLan]
  have hnat : shrinkYonedaIsoYoneda.inv.app X ≫ F.op.lanUnit.app (shrinkYoneda.{v}.obj X) =
      F.op.lanUnit.app (yoneda.obj X) ≫
        Functor.whiskerLeft F.op (F.op.lan.map (shrinkYonedaIsoYoneda.inv.app X)) :=
    F.op.lanUnit.naturality (shrinkYonedaIsoYoneda.{v}.inv.app X)
  rw [← Category.assoc, ← Category.assoc, ← hnat, Category.assoc, Category.assoc,
    comp_whiskerLeft_compShrinkYonedaIsoShrinkYonedaCompLan_inv_app_assoc,
    ← comp_shrinkYonedaMap_comp_eq_yonedaMap]

/-- Whiskering `(compYonedaIsoYonedaCompLan F).hom.app X` on the left by `F.op` and composing
with `yonedaMap F X` recovers the Kan-extension unit at `yoneda.obj X`. -/
@[reassoc (attr := simp)]
lemma comp_whiskerLeft_compYonedaIsoYonedaCompLan_hom_app (X : C) :
    yonedaMap F X ≫
      Functor.whiskerLeft F.op ((compYonedaIsoYonedaCompLan F).hom.app X) =
    F.op.lanUnit.app (yoneda.obj X) := by
  rw [← comp_whiskerLeft_compYonedaIsoYonedaCompLan_inv_app F X, Category.assoc,
    ← Functor.whiskerLeft_comp, Iso.inv_hom_id_app]
  simp

/-- Evaluating the inverse of `compYonedaIsoYonedaCompLan F` on the unit image of `𝟙 X` gives
`𝟙 (F.obj X)`. -/
@[simp]
lemma compYonedaIsoYonedaCompLan_inv_app_app_eq_id (X : C) :
    dsimp% ((compYonedaIsoYonedaCompLan F).inv.app X).app (op (F.obj X))
      ((F.op.lanUnit.app (yoneda.obj X)).app (op X) (𝟙 X)) = 𝟙 (F.obj X) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (comp_whiskerLeft_compYonedaIsoYonedaCompLan_inv_app F X) (op X)) (𝟙 X)
  have h' : ((compYonedaIsoYonedaCompLan F).inv.app X).app (op (F.obj X))
      ((F.op.lanUnit.app (yoneda.obj X)).app (op X) (𝟙 X)) =
      (yonedaMap F X).app (op X) (𝟙 X) := by
    simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply,
      Functor.op_obj, Opposite.unop_op] using h
  exact h'.trans (F.map_id X)

/-- Definitional expansion of `PaperLib.CategoryTheory.Presheaf.compYonedaIsoYonedaCompLan`. -/
theorem compYonedaIsoYonedaCompLan_def :
    compYonedaIsoYonedaCompLan F =
      Functor.isoWhiskerLeft F shrinkYonedaIsoYoneda.symm ≪≫
        CategoryTheory.Presheaf.compShrinkYonedaIsoShrinkYonedaCompLan.{v} F ≪≫
        Functor.isoWhiskerRight shrinkYonedaIsoYoneda F.op.lan :=
  rfl

/-- `F.op.lan` is a left Kan extension of `F ⋙ yoneda` along `yoneda`. -/
@[expose]
instance isLeftKanExtension_lan_compYoneda :
    F.op.lan.IsLeftKanExtension (compYonedaIsoYonedaCompLan F).hom := by
  let α := (CategoryTheory.Presheaf.compShrinkYonedaIsoShrinkYonedaCompLan.{v} F).hom ≫
    Functor.whiskerRight shrinkYonedaIsoYoneda.hom F.op.lan
  have h0 : (Functor.LeftExtension.mk F.op.lan α).IsUniversal :=
    (Limits.IsInitial.isInitialObj
      (Functor.leftExtensionEquivalenceOfIso₁ shrinkYonedaIsoYoneda
        (F ⋙ shrinkYoneda.{v})).functor
      (Functor.LeftExtension.mk F.op.lan
        (CategoryTheory.Presheaf.compShrinkYonedaIsoShrinkYonedaCompLan.{v} F).hom)
      (F.op.lan.isUniversalOfIsLeftKanExtension
        (CategoryTheory.Presheaf.compShrinkYonedaIsoShrinkYonedaCompLan.{v} F).hom))
  have : F.op.lan.IsLeftKanExtension α := ⟨⟨h0⟩⟩
  rw [compYonedaIsoYonedaCompLan_def]
  dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

end Yoneda

end Presheaf

end PaperLib.CategoryTheory
