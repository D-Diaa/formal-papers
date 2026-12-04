/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Triangulated.DerivedCategory.HomComplex
public import Mathlib.CategoryTheory.Localization.Prod

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Product

/-!
# Derived $\mathrm{RHom}$ Bifunctor and Projective–Injective Balancing

This module constructs and compares the projective and injective right derived bifunctors
$\mathrm{RHom}_{\mathcal{A}} : D^-(\mathcal{A})^{\mathrm{op}} \times D^+(\mathcal{A})
\to D^+(\mathbf{Ab})$ in an abelian category $\mathcal{A}$.

Using the Hom-complex and projective derivability infrastructure from
`PaperLib.CategoryTheory.Triangulated.DerivedCategory.HomComplex`, we assemble the total
Hom-complex bifunctor
`(CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A ⥤ CochainComplex.Plus AddCommGrpCat`,
construct right derived models via projective resolutions (`[EnoughProjectives A]`) and via
injective resolutions (`[EnoughInjectives A]`), establish the projective–injective balancing
theorem proving that any projective and any injective model are canonically and uniquely
isomorphic, specialize to Mathlib's `DerivedCategory.Minus`/`DerivedCategory.Plus` and constructed
localizations, and instantiate the results on `ModuleCat.{0} ℤ`.

## Main definitions

- `PaperLib.CategoryTheory.homComplexBifunctor`, `PaperLib.CategoryTheory.homComplexToDPlus`,
  `PaperLib.CategoryTheory.quasiIsoMinusPlus`: the total Hom-complex bifunctor into
  `CochainComplex.Plus AddCommGrpCat.{v}`, its composition with a localization functor `LAb`, and
  the product quasi-isomorphism class on `(CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A`.
- `PaperLib.CategoryTheory.IsProjectiveRHom`, `PaperLib.CategoryTheory.IsInjectiveRHom`:
  characterizations of projective and injective right derived `RHom` models.
- `PaperLib.CategoryTheory.projRHomLocalizerMorphism`, `PaperLib.CategoryTheory.rHomProj`,
  `PaperLib.CategoryTheory.rHomProjUnit`: projective product localizer morphism and projective
  right derived `RHom` model under `[EnoughProjectives A]`.
- `PaperLib.CategoryTheory.injRHomLocalizerMorphism`, `PaperLib.CategoryTheory.rHomInj`,
  `PaperLib.CategoryTheory.rHomInjUnit`: injective product localizer morphism and injective right
  derived `RHom` model under `[EnoughInjectives A]`.

## Main results

- `PaperLib.CategoryTheory.isProjectiveRHom_iff`, `PaperLib.CategoryTheory.isInjectiveRHom_iff`,
  `PaperLib.CategoryTheory.IsProjectiveRHom.isRightDerivedFunctor`,
  `PaperLib.CategoryTheory.IsProjectiveRHom.isIso_app`,
  `PaperLib.CategoryTheory.IsInjectiveRHom.isRightDerivedFunctor`,
  `PaperLib.CategoryTheory.IsInjectiveRHom.isIso_app`,
  `PaperLib.CategoryTheory.IsProjectiveRHom.of_iso`,
  `PaperLib.CategoryTheory.IsInjectiveRHom.of_iso`,
  `PaperLib.CategoryTheory.existsUnique_natIso_of_isRightDerivedFunctor`: unfolding, projection API,
  isomorphism invariance of `RHom` models, and uniqueness up to unique compatible natural
  isomorphism.
- `PaperLib.CategoryTheory.projRHomLocalizerMorphism_derives`,
  `PaperLib.CategoryTheory.hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughProjectives`,
  `PaperLib.CategoryTheory.isRightDerivedFunctor_iff_isIso_of_projective`,
  `PaperLib.CategoryTheory.isProjectiveRHom_iff_isRightDerivedFunctor`,
  `PaperLib.CategoryTheory.isProjectiveRHom_rHomProj`,
  `PaperLib.CategoryTheory.isInjectiveRHom_of_isProjectiveRHom`: construction and characterization
  of `RHom` via projective resolutions.
- `PaperLib.CategoryTheory.injRHomLocalizerMorphism_derives`,
  `PaperLib.CategoryTheory.hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughInjectives`,
  `PaperLib.CategoryTheory.isRightDerivedFunctor_iff_isIso_of_injective`,
  `PaperLib.CategoryTheory.isInjectiveRHom_iff_isRightDerivedFunctor`,
  `PaperLib.CategoryTheory.isInjectiveRHom_rHomInj`,
  `PaperLib.CategoryTheory.isProjectiveRHom_of_isInjectiveRHom`: construction and characterization
  of `RHom` via injective resolutions.
- `PaperLib.CategoryTheory.rHom_projective_injective_canonically_isomorphic`,
  `PaperLib.CategoryTheory.rHom_projective_injective_canonically_isomorphic_derivedCategory`,
  `PaperLib.CategoryTheory.rHom_projective_injective_canonically_isomorphic_localization`: main
  balancing theorem for `RHom` across arbitrary localizations, `DerivedCategory.{Minus,Plus}`, and
  constructed localizations.
- `PaperLib.CategoryTheory.rHom_balancing_moduleCat_int`,
  `PaperLib.CategoryTheory.exists_projective_and_injective_rHom_moduleCat_int`,
  `PaperLib.CategoryTheory.not_isProjectiveRHom_zero_moduleCat_int`,
  `PaperLib.CategoryTheory.not_isInjectiveRHom_zero_moduleCat_int`: concrete instantiations and
  nontriviality results on `ModuleCat.{0} ℤ`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Chapter 10, §10.7.
* Bruno Kahn and Georges Maltsiniotis, *Structures de dérivabilité*, Adv. Math. **218** (2008),
  no. 4, 1286–1318, doi:10.1016/j.aim.2008.03.010, MR2419385.
* Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Springer Berlin Heidelberg,
  2006, Chapters 13–14, doi:10.1007/3-540-27950-4.
* Jean-Louis Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239**,
  1996, MR1453167.
* Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, 2nd ed., Springer
  Monographs in Mathematics, Springer Berlin Heidelberg, 2003, Chapter III.
-/

public section

open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex

universe w w' v₃ u₃ v₂ u₂ v₁ u₁ v u

/-! ### The `HomComplex` Bifunctor and Balancing of $\mathrm{RHom}$ -/

namespace PaperLib.CategoryTheory

open scoped PaperLib.CochainComplex.HomComplex PaperLib.CochainComplex.Minus
  PaperLib.CategoryTheory.ProjectiveObject

section HomComplexBifunctor

variable (A : Type u) [Category.{v} A] [Preadditive A]

/-- The total `Hom`-complex bifunctor `(CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A ⥤
CochainComplex.Plus AddCommGrpCat.{v}` sending `(K, L)` to `HomComplex K L`. -/
@[expose]
def homComplexBifunctor :
    (CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A ⥤
      CochainComplex.Plus AddCommGrpCat.{v} where
  obj X :=
    ⟨HomComplex X.1.unop.obj X.2.obj, by
      obtain ⟨N, hN⟩ := X.1.unop.property
      obtain ⟨M, hM⟩ := X.2.property
      exact ⟨M - N, inferInstance⟩⟩
  map {X Y} φ := ObjectProperty.homMk
    (PaperLib.CochainComplex.HomComplex.map φ.1.unop.hom φ.2.hom)
  map_id X := by
    apply ObjectProperty.hom_ext
    exact PaperLib.CochainComplex.HomComplex.map_id _ _
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact PaperLib.CochainComplex.HomComplex.map_comp _ _ _ _

/-- The underlying cochain complex of `(homComplexBifunctor A).obj X` is
`HomComplex X.1.unop.obj X.2.obj`. -/
@[simp]
lemma homComplexBifunctor_obj_obj (X : (CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A) :
    ((homComplexBifunctor A).obj X).obj = HomComplex X.1.unop.obj X.2.obj := rfl

/-- The underlying cochain map of `(homComplexBifunctor A).map φ` is
`PaperLib.CochainComplex.HomComplex.map φ.1.unop.hom φ.2.hom`. -/
@[simp]
lemma homComplexBifunctor_map_hom {X Y : (CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A}
    (φ : X ⟶ Y) :
    ((homComplexBifunctor A).map φ).hom =
      PaperLib.CochainComplex.HomComplex.map φ.1.unop.hom φ.2.hom := rfl

/-- The Hom-complex bifunctor composed with a localization functor
`LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb`. -/
@[expose]
def homComplexToDPlus {DPlusAb : Type u₃} [Category.{v₃} DPlusAb]
    (LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb) :
    (CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A ⥤ DPlusAb :=
  homComplexBifunctor A ⋙ LAb

/-- Definitional unfolding of `homComplexToDPlus A LAb` as `homComplexBifunctor A ⋙ LAb`. -/
lemma homComplexToDPlus_def {DPlusAb : Type u₃} [Category.{v₃} DPlusAb]
    (LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb) :
    homComplexToDPlus A LAb = homComplexBifunctor A ⋙ LAb := rfl

/-- Object action of `homComplexToDPlus A LAb`. -/
@[simp]
lemma homComplexToDPlus_obj {DPlusAb : Type u₃} [Category.{v₃} DPlusAb]
    (LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb)
    (X : (CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A) :
    (homComplexToDPlus A LAb).obj X = LAb.obj ((homComplexBifunctor A).obj X) := rfl

/-- Morphism action of `homComplexToDPlus A LAb`. -/
@[simp]
lemma homComplexToDPlus_map {DPlusAb : Type u₃} [Category.{v₃} DPlusAb]
    (LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb)
    {X Y : (CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A} (φ : X ⟶ Y) :
    (homComplexToDPlus A LAb).map φ = LAb.map ((homComplexBifunctor A).map φ) := rfl

end HomComplexBifunctor

section RHomModels

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- The product class of quasi-isomorphisms on
`(CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A`. -/
abbrev quasiIsoMinusPlus :
    MorphismProperty ((CochainComplex.Minus A)ᵒᵖ × CochainComplex.Plus A) :=
  (CochainComplex.Minus.quasiIso A).op.prod (CochainComplex.Plus.quasiIso A)

variable {DMinus : Type u₁} [Category.{v₁} DMinus]
  {DPlus : Type u₂} [Category.{v₂} DPlus]
  {DPlusAb : Type u₃} [Category.{v₃} DPlusAb]
  (LMinus : CochainComplex.Minus A ⥤ DMinus)
  (LPlus : CochainComplex.Plus A ⥤ DPlus)
  (LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb)
  [LMinus.IsLocalization (CochainComplex.Minus.quasiIso A)]
  [LPlus.IsLocalization (CochainComplex.Plus.quasiIso A)]

/-- A functor `RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb` equipped with a natural transformation
`α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom` computes `RHom` via projective
resolutions if it is a right derived functor of `homComplexToDPlus A LAb` with respect to
`quasiIsoMinusPlus A` and `α` is an isomorphism whenever the first argument is a bounded-above
complex of projective objects. -/
def IsProjectiveRHom
    (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom) : Prop :=
  RHom.IsRightDerivedFunctor α (quasiIsoMinusPlus A) ∧
    ∀ (P : CochainComplex.Minus A) [∀ n : ℤ, Projective (P.obj.X n)]
      (Y : CochainComplex.Plus A), IsIso (α.app (op P, Y))

/-- A functor `RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb` equipped with a natural transformation
`β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom` computes `RHom` via injective
resolutions if it is a right derived functor of `homComplexToDPlus A LAb` with respect to
`quasiIsoMinusPlus A` and `β` is an isomorphism whenever the second argument is a bounded-below
complex of injective objects. -/
def IsInjectiveRHom
    (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom) : Prop :=
  RHom.IsRightDerivedFunctor β (quasiIsoMinusPlus A) ∧
    ∀ (X : CochainComplex.Minus A) (I : CochainComplex.Plus A)
      [∀ n : ℤ, Injective (I.obj.X n)], IsIso (β.app (op X, I))

/-- Unfolding characterization of `IsProjectiveRHom`. -/
lemma isProjectiveRHom_iff (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom) :
    IsProjectiveRHom A LMinus LPlus LAb RHom α ↔
      RHom.IsRightDerivedFunctor α (quasiIsoMinusPlus A) ∧
        ∀ (P : CochainComplex.Minus A) [∀ n : ℤ, Projective (P.obj.X n)]
          (Y : CochainComplex.Plus A), IsIso (α.app (op P, Y)) :=
  Iff.rfl

/-- Unfolding characterization of `IsInjectiveRHom`. -/
lemma isInjectiveRHom_iff (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom) :
    IsInjectiveRHom A LMinus LPlus LAb RHom β ↔
      RHom.IsRightDerivedFunctor β (quasiIsoMinusPlus A) ∧
        ∀ (X : CochainComplex.Minus A) (I : CochainComplex.Plus A)
          [∀ n : ℤ, Injective (I.obj.X n)], IsIso (β.app (op X, I)) :=
  Iff.rfl

end RHomModels

section RHomModelAPI

variable {A : Type u} [Category.{v} A] [Abelian A]
  {DMinus : Type u₁} [Category.{v₁} DMinus] {DPlus : Type u₂} [Category.{v₂} DPlus]
  {DPlusAb : Type u₃} [Category.{v₃} DPlusAb]
  {LMinus : CochainComplex.Minus A ⥤ DMinus} {LPlus : CochainComplex.Plus A ⥤ DPlus}
  {LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb}
  [LMinus.IsLocalization (CochainComplex.Minus.quasiIso A)]
  [LPlus.IsLocalization (CochainComplex.Plus.quasiIso A)]

/-- `IsProjectiveRHom` implies `RHom.IsRightDerivedFunctor α (quasiIsoMinusPlus A)`. -/
lemma IsProjectiveRHom.isRightDerivedFunctor {RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb}
    {α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom}
    (h : IsProjectiveRHom A LMinus LPlus LAb RHom α) :
    RHom.IsRightDerivedFunctor α (quasiIsoMinusPlus A) :=
  h.1

/-- `IsProjectiveRHom` implies that `α` is an isomorphism on bounded-above projective complexes. -/
lemma IsProjectiveRHom.isIso_app {RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb}
    {α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom}
    (h : IsProjectiveRHom A LMinus LPlus LAb RHom α)
    (P : CochainComplex.Minus A) [∀ n : ℤ, Projective (P.obj.X n)] (Y : CochainComplex.Plus A) :
    IsIso (α.app (op P, Y)) :=
  h.2 P Y

/-- `IsInjectiveRHom` implies `RHom.IsRightDerivedFunctor β (quasiIsoMinusPlus A)`. -/
lemma IsInjectiveRHom.isRightDerivedFunctor {RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb}
    {β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom}
    (h : IsInjectiveRHom A LMinus LPlus LAb RHom β) :
    RHom.IsRightDerivedFunctor β (quasiIsoMinusPlus A) :=
  h.1

/-- `IsInjectiveRHom` implies that `β` is an isomorphism on bounded-below injective complexes. -/
lemma IsInjectiveRHom.isIso_app {RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb}
    {β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom}
    (h : IsInjectiveRHom A LMinus LPlus LAb RHom β)
    (X : CochainComplex.Minus A) (I : CochainComplex.Plus A) [∀ n : ℤ, Injective (I.obj.X n)] :
    IsIso (β.app (op X, I)) :=
  h.2 X I

end RHomModelAPI

section RHomModelUniqueness

variable (A : Type u) [Category.{v} A] [Abelian A]
  {DMinus : Type u₁} [Category.{v₁} DMinus]
  {DPlus : Type u₂} [Category.{v₂} DPlus]
  {DPlusAb : Type u₃} [Category.{v₃} DPlusAb]
  (LMinus : CochainComplex.Minus A ⥤ DMinus)
  (LPlus : CochainComplex.Plus A ⥤ DPlus)
  (LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb)
  [LMinus.IsLocalization (CochainComplex.Minus.quasiIso A)]
  [LPlus.IsLocalization (CochainComplex.Plus.quasiIso A)]

/-- `IsProjectiveRHom` is preserved under compatible natural isomorphisms of derived bifunctors. -/
lemma IsProjectiveRHom.of_iso {RHom RHom' : DMinusᵒᵖ × DPlus ⥤ DPlusAb}
    {α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom}
    {α' : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom'}
    (h : IsProjectiveRHom A LMinus LPlus LAb RHom α)
    (e : RHom ≅ RHom') (comm : α ≫ Functor.whiskerLeft (LMinus.op.prod LPlus) e.hom = α') :
    IsProjectiveRHom A LMinus LPlus LAb RHom' α' := by
  refine ⟨(Functor.isRightDerivedFunctor_iff_of_iso α α' (quasiIsoMinusPlus A) e comm).1
    h.isRightDerivedFunctor, fun P _ Y ↦ ?_⟩
  have : IsIso (α.app (op P, Y)) := h.isIso_app P Y
  rw [← NatTrans.congr_app comm (op P, Y)]
  exact IsIso.comp_isIso

/-- `IsInjectiveRHom` is preserved under compatible natural isomorphisms of derived bifunctors. -/
lemma IsInjectiveRHom.of_iso {RHom RHom' : DMinusᵒᵖ × DPlus ⥤ DPlusAb}
    {β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom}
    {β' : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom'}
    (h : IsInjectiveRHom A LMinus LPlus LAb RHom β)
    (e : RHom ≅ RHom') (comm : β ≫ Functor.whiskerLeft (LMinus.op.prod LPlus) e.hom = β') :
    IsInjectiveRHom A LMinus LPlus LAb RHom' β' := by
  refine ⟨(Functor.isRightDerivedFunctor_iff_of_iso β β' (quasiIsoMinusPlus A) e comm).1
    h.isRightDerivedFunctor, fun X I _ ↦ ?_⟩
  have : IsIso (β.app (op X, I)) := h.isIso_app X I
  rw [← NatTrans.congr_app comm (op X, I)]
  exact IsIso.comp_isIso

/-- Any two right derived bifunctors of `homComplexToDPlus A LAb` admit a unique compatible
natural isomorphism. -/
theorem existsUnique_natIso_of_isRightDerivedFunctor
    (R₁ R₂ : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (α₁ : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ R₁)
    (α₂ : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ R₂)
    [R₁.IsRightDerivedFunctor α₁ (quasiIsoMinusPlus A)]
    [R₂.IsRightDerivedFunctor α₂ (quasiIsoMinusPlus A)] :
    ∃! (Θ : R₁ ≅ R₂), α₁ ≫ Functor.whiskerLeft (LMinus.op.prod LPlus) Θ.hom = α₂ := by
  let Θ₀ : R₁ ≅ R₂ := Functor.rightDerivedUnique R₁ R₂ α₁ α₂ (quasiIsoMinusPlus A)
  refine ⟨Θ₀, ?_, ?_⟩
  · change α₁ ≫ Functor.whiskerLeft (LMinus.op.prod LPlus)
        (Functor.rightDerivedNatTrans R₁ R₂ α₁ α₂ (quasiIsoMinusPlus A) (𝟙 _)) = α₂
    rw [Functor.rightDerivedNatTrans_fac, Category.id_comp]
  · intro Θ hΘ
    ext : 1
    apply Functor.rightDerived_ext R₁ α₁ (quasiIsoMinusPlus A)
    rw [hΘ]
    change α₂ = α₁ ≫ Functor.whiskerLeft (LMinus.op.prod LPlus)
      (Functor.rightDerivedNatTrans R₁ R₂ α₁ α₂ (quasiIsoMinusPlus A) (𝟙 _))
    rw [Functor.rightDerivedNatTrans_fac, Category.id_comp]

end RHomModelUniqueness

section RHomConstructions

variable (A : Type u) [Category.{v} A] [Abelian A]
  {DMinus : Type u₁} [Category.{v₁} DMinus]
  {DPlus : Type u₂} [Category.{v₂} DPlus]
  {DPlusAb : Type u₃} [Category.{v₃} DPlusAb]
  (LMinus : CochainComplex.Minus A ⥤ DMinus)
  (LPlus : CochainComplex.Plus A ⥤ DPlus)
  (LAb : CochainComplex.Plus AddCommGrpCat.{v} ⥤ DPlusAb)
  [LMinus.IsLocalization (CochainComplex.Minus.quasiIso A)]
  [LPlus.IsLocalization (CochainComplex.Plus.quasiIso A)]
  [LAb.IsLocalization (CochainComplex.Plus.quasiIso AddCommGrpCat.{v})]

/-! #### Projective Derivability Construction (`[EnoughProjectives A]`) -/

/-- The product localizer morphism resolving the contravariant first variable by bounded-above
projective complexes and leaving the covariant second variable unchanged. -/
@[expose]
def projRHomLocalizerMorphism :
    LocalizerMorphism
      (((CochainComplex.Minus.quasiIso A).inverseImage
        (PaperLib.CategoryTheory.ProjectiveObject.ι A).mapCochainComplexMinus).op.prod
        (CochainComplex.Plus.quasiIso A))
      (quasiIsoMinusPlus A) :=
  (PaperLib.CochainComplex.Minus.localizerMorphism A).op.prod
    (LocalizerMorphism.id (CochainComplex.Plus.quasiIso A))

/-- Definitional unfolding of `projRHomLocalizerMorphism A` as a product of localizer morphisms. -/
lemma projRHomLocalizerMorphism_def :
    projRHomLocalizerMorphism A =
      (PaperLib.CochainComplex.Minus.localizerMorphism A).op.prod
        (LocalizerMorphism.id (CochainComplex.Plus.quasiIso A)) :=
  rfl

/-- The underlying functor of `projRHomLocalizerMorphism A` acts as
`(PaperLib.CategoryTheory.ProjectiveObject.ι A).mapCochainComplexMinus.op` on the first factor and
the identity on the second factor. -/
@[simp]
lemma projRHomLocalizerMorphism_functor :
    (projRHomLocalizerMorphism A).functor =
      (PaperLib.CategoryTheory.ProjectiveObject.ι A).mapCochainComplexMinus.op.prod
        (𝟭 (CochainComplex.Plus A)) :=
  rfl

/-- Under `[EnoughProjectives A]`, `projRHomLocalizerMorphism A` is a right derivability
structure. -/
instance instIsRightDerivabilityStructureProjRHom [EnoughProjectives A] :
    (projRHomLocalizerMorphism A).IsRightDerivabilityStructure := by
  rw [projRHomLocalizerMorphism_def]
  have : (((CochainComplex.Minus.quasiIso A).inverseImage
      (PaperLib.CategoryTheory.ProjectiveObject.ι
        A).mapCochainComplexMinus).op).ContainsIdentities :=
    inferInstance
  infer_instance

/-- The projective product localizer morphism derives `homComplexToDPlus A LAb`. -/
lemma projRHomLocalizerMorphism_derives :
    (projRHomLocalizerMorphism A).Derives (homComplexToDPlus A LAb) := by
  rintro ⟨⟨P₁⟩, Y₁⟩ ⟨⟨P₂⟩, Y₂⟩ ⟨f, g⟩ ⟨hf, hg⟩
  have hq₁ : QuasiIso
      ((PaperLib.CategoryTheory.ProjectiveObject.ι A).mapCochainComplexMinus.map f.unop).hom := hf
  have hq₂ : QuasiIso g.hom := hg
  have hP₁ : CochainComplex.IsKProjective
      (((PaperLib.CategoryTheory.ProjectiveObject.ι A).mapHomologicalComplex
        (.up ℤ)).obj P₁.obj) := inferInstance
  have hP₂ : CochainComplex.IsKProjective
      (((PaperLib.CategoryTheory.ProjectiveObject.ι A).mapHomologicalComplex
        (.up ℤ)).obj P₂.obj) := inferInstance
  have hq : CochainComplex.Plus.quasiIso AddCommGrpCat.{v}
      ((homComplexBifunctor A).map ((projRHomLocalizerMorphism A).functor.map (f, g))) := by
    rw [CochainComplex.Plus.quasiIso_iff, homComplexBifunctor_map_hom,
      projRHomLocalizerMorphism_functor]
    simp only [Functor.prod_map, Functor.op_map, Functor.id_map, Quiver.Hom.unop_op]
    exact PaperLib.CochainComplex.HomComplex.quasiIso_map _ _ (Or.inl hP₁) (Or.inl hP₂)
  exact Localization.inverts LAb (CochainComplex.Plus.quasiIso AddCommGrpCat.{v}) _ hq

/-- Under `[EnoughProjectives A]`, `homComplexToDPlus A LAb` admits a pointwise right derived
bifunctor with respect to `quasiIsoMinusPlus A`. -/
lemma hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughProjectives
    [EnoughProjectives A] :
    (homComplexToDPlus A LAb).HasPointwiseRightDerivedFunctor (quasiIsoMinusPlus A) :=
  (projRHomLocalizerMorphism_derives A LAb).hasPointwiseRightDerivedFunctor

/-- The right derived bifunctor `RHom` constructed from `[EnoughProjectives A]`. -/
noncomputable def rHomProj [EnoughProjectives A] : DMinusᵒᵖ × DPlus ⥤ DPlusAb :=
  have := hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughProjectives A LAb
  (homComplexToDPlus A LAb).totalRightDerived (LMinus.op.prod LPlus) (quasiIsoMinusPlus A)

/-- The canonical natural transformation `homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙
rHomProj`. -/
noncomputable def rHomProjUnit [EnoughProjectives A] :
    homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ rHomProj A LMinus LPlus LAb :=
  have := hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughProjectives A LAb
  (homComplexToDPlus A LAb).totalRightDerivedUnit (LMinus.op.prod LPlus) (quasiIsoMinusPlus A)

/-- `rHomProj` equipped with `rHomProjUnit` is a right derived bifunctor of
`homComplexToDPlus A LAb` with respect to `quasiIsoMinusPlus A`. -/
instance instIsRightDerivedFunctorRHomProj [EnoughProjectives A] :
    (rHomProj A LMinus LPlus LAb).IsRightDerivedFunctor
      (rHomProjUnit A LMinus LPlus LAb) (quasiIsoMinusPlus A) := by
  have := hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughProjectives A LAb
  dsimp only [rHomProj, rHomProjUnit]
  infer_instance

/-- Under `[EnoughProjectives A]`, a pair `(RHom, α)` is a right derived bifunctor of
`homComplexToDPlus A LAb` if and only if `α` is an isomorphism whenever the first argument is a
bounded-above complex of projective objects. -/
theorem isRightDerivedFunctor_iff_isIso_of_projective [EnoughProjectives A]
    (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom) :
    RHom.IsRightDerivedFunctor α (quasiIsoMinusPlus A) ↔
      ∀ (P : CochainComplex.Minus A) [∀ n : ℤ, Projective (P.obj.X n)]
        (Y : CochainComplex.Plus A), IsIso (α.app (op P, Y)) := by
  rw [(projRHomLocalizerMorphism_derives A LAb).isRightDerivedFunctor_iff_isIso α]
  constructor
  · intro h P hP Y
    let P' : CochainComplex.Minus (PaperLib.CategoryTheory.ProjectiveObject A) :=
      ⟨HomologicalComplex.liftObjectProperty _ P.obj hP, by
        obtain ⟨N, hN⟩ := P.property
        exact ⟨N, (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff _
          (PaperLib.CategoryTheory.ProjectiveObject.ι A) N).1 hN⟩⟩
    exact h (op P', Y)
  · rintro h ⟨⟨P⟩, Y⟩
    have hP : ∀ n : ℤ, Projective
        (((PaperLib.CategoryTheory.ProjectiveObject.ι A).mapCochainComplexMinus.obj P).obj.X n) :=
      fun n ↦ (P.obj.X n).property
    exact h ((PaperLib.CategoryTheory.ProjectiveObject.ι A).mapCochainComplexMinus.obj P) Y

/-- Under `[EnoughProjectives A]`, a pair `(RHom, α)` satisfies `IsProjectiveRHom` if and only if
it is a right derived bifunctor of `homComplexToDPlus A LAb`. -/
theorem isProjectiveRHom_iff_isRightDerivedFunctor [EnoughProjectives A]
    (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom) :
    IsProjectiveRHom A LMinus LPlus LAb RHom α ↔
      RHom.IsRightDerivedFunctor α (quasiIsoMinusPlus A) :=
  ⟨fun h ↦ h.isRightDerivedFunctor, fun h ↦ ⟨h, (isRightDerivedFunctor_iff_isIso_of_projective
    A LMinus LPlus LAb RHom α).1 h⟩⟩

/-- The projective model `(rHomProj, rHomProjUnit)` satisfies `IsProjectiveRHom`. -/
theorem isProjectiveRHom_rHomProj [EnoughProjectives A] :
    IsProjectiveRHom A LMinus LPlus LAb
      (rHomProj A LMinus LPlus LAb) (rHomProjUnit A LMinus LPlus LAb) :=
  (isProjectiveRHom_iff_isRightDerivedFunctor A LMinus LPlus LAb _ _).2 inferInstance

/-- Under `[EnoughProjectives A]`, any projective `RHom` model automatically computes `RHom`
correctly on every bounded-below complex of injective objects as well. -/
theorem isInjectiveRHom_of_isProjectiveRHom [EnoughProjectives A]
    (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom)
    (h : IsProjectiveRHom A LMinus LPlus LAb RHom α) :
    IsInjectiveRHom A LMinus LPlus LAb RHom α := by
  refine ⟨h.isRightDerivedFunctor, fun X I hI ↦ ?_⟩
  obtain ⟨N, hN⟩ := X.property
  obtain ⟨M, hM⟩ := I.property
  have hIK : CochainComplex.IsKInjective I.obj := CochainComplex.isKInjective_of_injective I.obj M
  obtain ⟨P, _, p, hp⟩ := PaperLib.CochainComplex.Minus.exists_quasiIso_projective X N
  let P' : CochainComplex.Minus A :=
    (PaperLib.CategoryTheory.ProjectiveObject.ι A).mapCochainComplexMinus.obj P
  have : ∀ n : ℤ, Projective (P'.obj.X n) := fun n ↦ (P.obj.X n).property
  let φ : (op X, I) ⟶ (op P', I) := Prod.mkHom p.op (𝟙 I)
  have hnat := α.naturality φ
  have : IsIso (α.app (op P', I)) := h.isIso_app P' I
  have : IsIso ((LMinus.op.prod LPlus).map φ) := Localization.inverts (LMinus.op.prod LPlus)
    (quasiIsoMinusPlus A) φ ⟨hp, (CochainComplex.Plus.quasiIso A).id_mem I⟩
  have : IsIso (((LMinus.op.prod LPlus) ⋙ RHom).map φ) := Functor.map_isIso RHom _
  have : IsIso ((homComplexToDPlus A LAb).map φ) := by
    have : QuasiIso p.hom := hp
    exact Localization.inverts LAb (CochainComplex.Plus.quasiIso AddCommGrpCat.{v}) _ (by
      rw [CochainComplex.Plus.quasiIso_iff, homComplexBifunctor_map_hom]
      exact PaperLib.CochainComplex.HomComplex.quasiIso_map p.hom (𝟙 I.obj)
        (Or.inr hIK) (Or.inr hIK))
  exact IsIso.of_isIso_fac_right hnat.symm

/-! #### Injective Derivability Construction (`[EnoughInjectives A]`) -/

/-- The product localizer morphism leaving the contravariant first variable unchanged and
resolving the covariant second variable by bounded-below injective complexes. -/
@[expose]
def injRHomLocalizerMorphism :
    LocalizerMorphism
      ((CochainComplex.Minus.quasiIso A).op.prod
        ((CochainComplex.Plus.quasiIso A).inverseImage
          (InjectiveObject.ι A).mapCochainComplexPlus))
      (quasiIsoMinusPlus A) :=
  (LocalizerMorphism.id (CochainComplex.Minus.quasiIso A).op).prod
    (CochainComplex.Plus.localizerMorphism A)

/-- Definitional unfolding of `injRHomLocalizerMorphism A` as a product of localizer morphisms. -/
lemma injRHomLocalizerMorphism_def :
    injRHomLocalizerMorphism A =
      (LocalizerMorphism.id (CochainComplex.Minus.quasiIso A).op).prod
        (CochainComplex.Plus.localizerMorphism A) :=
  rfl

/-- The underlying functor of `injRHomLocalizerMorphism A` acts as the identity on the first factor
and `(InjectiveObject.ι A).mapCochainComplexPlus` on the second factor. -/
@[simp]
lemma injRHomLocalizerMorphism_functor :
    (injRHomLocalizerMorphism A).functor =
      (𝟭 (CochainComplex.Minus A)ᵒᵖ).prod (InjectiveObject.ι A).mapCochainComplexPlus :=
  rfl

/-- Under `[EnoughInjectives A]`, `injRHomLocalizerMorphism A` is a right derivability
structure. -/
instance instIsRightDerivabilityStructureInjRHom [EnoughInjectives A] :
    (injRHomLocalizerMorphism A).IsRightDerivabilityStructure := by
  rw [injRHomLocalizerMorphism_def]
  infer_instance

/-- The injective product localizer morphism derives `homComplexToDPlus A LAb`. -/
lemma injRHomLocalizerMorphism_derives :
    (injRHomLocalizerMorphism A).Derives (homComplexToDPlus A LAb) := by
  rintro ⟨⟨X₁⟩, I₁⟩ ⟨⟨X₂⟩, I₂⟩ ⟨f, g⟩ ⟨hf, hg⟩
  have hq₁ : QuasiIso f.unop.hom := hf
  have hq₂ : QuasiIso ((InjectiveObject.ι A).mapCochainComplexPlus.map g).hom := hg
  have hI₁ : CochainComplex.IsKInjective
      (((InjectiveObject.ι A).mapHomologicalComplex (.up ℤ)).obj I₁.obj) := inferInstance
  have hI₂ : CochainComplex.IsKInjective
      (((InjectiveObject.ι A).mapHomologicalComplex (.up ℤ)).obj I₂.obj) := inferInstance
  have hq : CochainComplex.Plus.quasiIso AddCommGrpCat.{v}
      ((homComplexBifunctor A).map ((injRHomLocalizerMorphism A).functor.map (f, g))) := by
    rw [CochainComplex.Plus.quasiIso_iff, homComplexBifunctor_map_hom,
      injRHomLocalizerMorphism_functor]
    simp only [Functor.prod_map, Functor.id_map]
    exact PaperLib.CochainComplex.HomComplex.quasiIso_map _ _ (Or.inr hI₁) (Or.inr hI₂)
  exact Localization.inverts LAb (CochainComplex.Plus.quasiIso AddCommGrpCat.{v}) _ hq

/-- Under `[EnoughInjectives A]`, `homComplexToDPlus A LAb` admits a pointwise right derived
bifunctor with respect to `quasiIsoMinusPlus A`. -/
lemma hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughInjectives
    [EnoughInjectives A] :
    (homComplexToDPlus A LAb).HasPointwiseRightDerivedFunctor (quasiIsoMinusPlus A) :=
  (injRHomLocalizerMorphism_derives A LAb).hasPointwiseRightDerivedFunctor

/-- The right derived bifunctor `RHom` constructed from `[EnoughInjectives A]`. -/
noncomputable def rHomInj [EnoughInjectives A] : DMinusᵒᵖ × DPlus ⥤ DPlusAb :=
  have := hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughInjectives A LAb
  (homComplexToDPlus A LAb).totalRightDerived (LMinus.op.prod LPlus) (quasiIsoMinusPlus A)

/-- The canonical natural transformation `homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙
rHomInj`. -/
noncomputable def rHomInjUnit [EnoughInjectives A] :
    homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ rHomInj A LMinus LPlus LAb :=
  have := hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughInjectives A LAb
  (homComplexToDPlus A LAb).totalRightDerivedUnit (LMinus.op.prod LPlus) (quasiIsoMinusPlus A)

/-- `rHomInj` equipped with `rHomInjUnit` is a right derived bifunctor of
`homComplexToDPlus A LAb` with respect to `quasiIsoMinusPlus A`. -/
instance instIsRightDerivedFunctorRHomInj [EnoughInjectives A] :
    (rHomInj A LMinus LPlus LAb).IsRightDerivedFunctor
      (rHomInjUnit A LMinus LPlus LAb) (quasiIsoMinusPlus A) := by
  have := hasPointwiseRightDerivedFunctor_homComplexToDPlus_of_enoughInjectives A LAb
  dsimp only [rHomInj, rHomInjUnit]
  infer_instance

/-- Under `[EnoughInjectives A]`, a pair `(RHom, β)` is a right derived bifunctor of
`homComplexToDPlus A LAb` if and only if `β` is an isomorphism whenever the second argument is a
bounded-below complex of injective objects. -/
theorem isRightDerivedFunctor_iff_isIso_of_injective [EnoughInjectives A]
    (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom) :
    RHom.IsRightDerivedFunctor β (quasiIsoMinusPlus A) ↔
      ∀ (X : CochainComplex.Minus A) (I : CochainComplex.Plus A)
        [∀ n : ℤ, Injective (I.obj.X n)], IsIso (β.app (op X, I)) := by
  rw [(injRHomLocalizerMorphism_derives A LAb).isRightDerivedFunctor_iff_isIso β]
  constructor
  · intro h X I hI
    let I' : CochainComplex.Plus (InjectiveObject A) :=
      ⟨HomologicalComplex.liftObjectProperty _ I.obj hI, by
        obtain ⟨M, hM⟩ := I.property
        exact ⟨M, (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _
          (InjectiveObject.ι A) M).1 hM⟩⟩
    exact h (op X, I')
  · rintro h ⟨⟨X⟩, I⟩
    have hI : ∀ n : ℤ, Injective (((InjectiveObject.ι A).mapCochainComplexPlus.obj I).obj.X n) :=
      fun n ↦ (I.obj.X n).property
    exact h X ((InjectiveObject.ι A).mapCochainComplexPlus.obj I)

/-- Under `[EnoughInjectives A]`, a pair `(RHom, β)` satisfies `IsInjectiveRHom` if and only if
it is a right derived bifunctor of `homComplexToDPlus A LAb`. -/
theorem isInjectiveRHom_iff_isRightDerivedFunctor [EnoughInjectives A]
    (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom) :
    IsInjectiveRHom A LMinus LPlus LAb RHom β ↔
      RHom.IsRightDerivedFunctor β (quasiIsoMinusPlus A) :=
  ⟨fun h ↦ h.isRightDerivedFunctor, fun h ↦ ⟨h, (isRightDerivedFunctor_iff_isIso_of_injective
    A LMinus LPlus LAb RHom β).1 h⟩⟩

/-- The injective model `(rHomInj, rHomInjUnit)` satisfies `IsInjectiveRHom`. -/
theorem isInjectiveRHom_rHomInj [EnoughInjectives A] :
    IsInjectiveRHom A LMinus LPlus LAb
      (rHomInj A LMinus LPlus LAb) (rHomInjUnit A LMinus LPlus LAb) :=
  (isInjectiveRHom_iff_isRightDerivedFunctor A LMinus LPlus LAb _ _).2 inferInstance

/-- Under `[EnoughInjectives A]`, any injective `RHom` model automatically computes `RHom`
correctly on every bounded-above complex of projective objects as well. -/
theorem isProjectiveRHom_of_isInjectiveRHom [EnoughInjectives A]
    (RHom : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
    (β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom)
    (h : IsInjectiveRHom A LMinus LPlus LAb RHom β) :
    IsProjectiveRHom A LMinus LPlus LAb RHom β := by
  refine ⟨h.isRightDerivedFunctor, fun P hP Y ↦ ?_⟩
  obtain ⟨N, hN⟩ := P.property
  obtain ⟨M, hM⟩ := Y.property
  have hPK : CochainComplex.IsKProjective P.obj :=
    CochainComplex.isKProjective_of_projective P.obj N
  obtain ⟨I, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective Y M
  let I' : CochainComplex.Plus A := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
  have : ∀ n : ℤ, Injective (I'.obj.X n) := fun n ↦ (I.obj.X n).property
  let φ : (op P, Y) ⟶ (op P, I') := Prod.mkHom (𝟙 (op P)) i
  have hnat := β.naturality φ
  have : IsIso (β.app (op P, I')) := h.isIso_app P I'
  have : IsIso ((LMinus.op.prod LPlus).map φ) := Localization.inverts (LMinus.op.prod LPlus)
    (quasiIsoMinusPlus A) φ ⟨(CochainComplex.Minus.quasiIso A).op.id_mem (op P), hi⟩
  have : IsIso (((LMinus.op.prod LPlus) ⋙ RHom).map φ) := Functor.map_isIso RHom _
  have : IsIso ((homComplexToDPlus A LAb).map φ) := by
    have : QuasiIso i.hom := hi
    exact Localization.inverts LAb (CochainComplex.Plus.quasiIso AddCommGrpCat.{v}) _ (by
      rw [CochainComplex.Plus.quasiIso_iff, homComplexBifunctor_map_hom]
      exact PaperLib.CochainComplex.HomComplex.quasiIso_map (𝟙 P.obj) i.hom
        (Or.inl hPK) (Or.inl hPK))
  exact IsIso.of_isIso_fac_right hnat.symm

/-! #### Main Theorem: Balancing of $\mathrm{RHom}$ -/

/-- **Balancing of $\mathrm{RHom}$** (Weibel, *An Introduction to Homological Algebra*, §10.7):
in an abelian category `A` with enough projectives and enough injectives, for any localization
models `DMinus`, `DPlus`, and `DPlusAb` of `D⁻(A)`, `D⁺(A)`, and `D⁺(Ab)`, both right derived
bifunctors `RHom` via projective resolutions and via injective resolutions exist, and for any
projective model `(RHom_proj, α)` and any injective model `(RHom_inj, β)`, there exists a unique
natural isomorphism `Θ : RHom_proj ≅ RHom_inj` compatible with `α` and `β`. -/
theorem rHom_projective_injective_canonically_isomorphic
    [EnoughProjectives A] [EnoughInjectives A] :
    (∃ (RHom_proj : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
       (α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom_proj),
       IsProjectiveRHom A LMinus LPlus LAb RHom_proj α) ∧
    (∃ (RHom_inj : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
       (β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom_inj),
       IsInjectiveRHom A LMinus LPlus LAb RHom_inj β) ∧
    (∀ (RHom_proj RHom_inj : DMinusᵒᵖ × DPlus ⥤ DPlusAb)
       (α : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom_proj)
       (β : homComplexToDPlus A LAb ⟶ (LMinus.op.prod LPlus) ⋙ RHom_inj),
       IsProjectiveRHom A LMinus LPlus LAb RHom_proj α →
       IsInjectiveRHom A LMinus LPlus LAb RHom_inj β →
       ∃! (Θ : RHom_proj ≅ RHom_inj),
         α ≫ Functor.whiskerLeft (LMinus.op.prod LPlus) Θ.hom = β) := by
  refine ⟨⟨rHomProj A LMinus LPlus LAb, rHomProjUnit A LMinus LPlus LAb,
      isProjectiveRHom_rHomProj A LMinus LPlus LAb⟩,
    ⟨rHomInj A LMinus LPlus LAb, rHomInjUnit A LMinus LPlus LAb,
      isInjectiveRHom_rHomInj A LMinus LPlus LAb⟩, ?_⟩
  intro RHom_proj RHom_inj α β hproj hinj
  have : RHom_proj.IsRightDerivedFunctor α (quasiIsoMinusPlus A) := hproj.isRightDerivedFunctor
  have : RHom_inj.IsRightDerivedFunctor β (quasiIsoMinusPlus A) := hinj.isRightDerivedFunctor
  exact existsUnique_natIso_of_isRightDerivedFunctor A LMinus LPlus LAb RHom_proj RHom_inj α β

end RHomConstructions

section Specializations

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- Balancing of $\mathrm{RHom}$ specialized to Mathlib's `DerivedCategory.Minus A`,
`DerivedCategory.Plus A`, and `DerivedCategory.Plus AddCommGrpCat.{v}`. -/
theorem rHom_projective_injective_canonically_isomorphic_derivedCategory
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} AddCommGrpCat.{v}]
    [EnoughProjectives A] [EnoughInjectives A] :
    let LM := DerivedCategory.Minus.Q (C := A)
    let LP := DerivedCategory.Plus.Q (C := A)
    let LAb := DerivedCategory.Plus.Q (C := AddCommGrpCat.{v})
    (∃ RHom_proj α, IsProjectiveRHom A LM LP LAb RHom_proj α) ∧
    (∃ RHom_inj β, IsInjectiveRHom A LM LP LAb RHom_inj β) ∧
    (∀ RHom_proj RHom_inj α β,
      IsProjectiveRHom A LM LP LAb RHom_proj α →
      IsInjectiveRHom A LM LP LAb RHom_inj β →
      ∃! (Θ : RHom_proj ≅ RHom_inj), α ≫ Functor.whiskerLeft (LM.op.prod LP) Θ.hom = β) :=
  rHom_projective_injective_canonically_isomorphic A
    DerivedCategory.Minus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q

/-- Balancing of $\mathrm{RHom}$ specialized to the constructed localizations
`(CochainComplex.Minus.quasiIso A).Localization`,
`(CochainComplex.Plus.quasiIso A).Localization`, and
`(CochainComplex.Plus.quasiIso AddCommGrpCat.{v}).Localization`. -/
theorem rHom_projective_injective_canonically_isomorphic_localization
    [EnoughProjectives A] [EnoughInjectives A] :
    let LM := (CochainComplex.Minus.quasiIso A).Q
    let LP := (CochainComplex.Plus.quasiIso A).Q
    let LAb := (CochainComplex.Plus.quasiIso AddCommGrpCat.{v}).Q
    (∃ RHom_proj α, IsProjectiveRHom A LM LP LAb RHom_proj α) ∧
    (∃ RHom_inj β, IsInjectiveRHom A LM LP LAb RHom_inj β) ∧
    (∀ RHom_proj RHom_inj α β,
      IsProjectiveRHom A LM LP LAb RHom_proj α →
      IsInjectiveRHom A LM LP LAb RHom_inj β →
      ∃! (Θ : RHom_proj ≅ RHom_inj), α ≫ Functor.whiskerLeft (LM.op.prod LP) Θ.hom = β) :=
  rHom_projective_injective_canonically_isomorphic A
    (CochainComplex.Minus.quasiIso A).Q (CochainComplex.Plus.quasiIso A).Q
    (CochainComplex.Plus.quasiIso AddCommGrpCat.{v}).Q

end Specializations

/-! ### Concrete Examples on `ModuleCat.{0} ℤ` -/

section Examples

open ZeroObject

/-- Projective and injective `RHom` models exist on `ModuleCat.{0} ℤ`, and any projective model
and any injective model are canonically and uniquely isomorphic. -/
theorem rHom_balancing_moduleCat_int
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] [HasDerivedCategory.{w'} AddCommGrpCat.{0}] :
    let LM := DerivedCategory.Minus.Q (C := ModuleCat.{0} ℤ)
    let LP := DerivedCategory.Plus.Q (C := ModuleCat.{0} ℤ)
    let LAb := DerivedCategory.Plus.Q (C := AddCommGrpCat.{0})
    (∃ RHom_proj α, IsProjectiveRHom (ModuleCat.{0} ℤ) LM LP LAb RHom_proj α) ∧
    (∃ RHom_inj β, IsInjectiveRHom (ModuleCat.{0} ℤ) LM LP LAb RHom_inj β) ∧
    (∀ RHom_proj RHom_inj α β,
      IsProjectiveRHom (ModuleCat.{0} ℤ) LM LP LAb RHom_proj α →
      IsInjectiveRHom (ModuleCat.{0} ℤ) LM LP LAb RHom_inj β →
      ∃! (Θ : RHom_proj ≅ RHom_inj), α ≫ Functor.whiskerLeft (LM.op.prod LP) Θ.hom = β) :=
  rHom_projective_injective_canonically_isomorphic_derivedCategory (ModuleCat.{0} ℤ)

/-- On the non-semisimple abelian category `ModuleCat.{0} ℤ`, there exists a derived bifunctor
satisfying both `IsProjectiveRHom` and `IsInjectiveRHom`. -/
theorem exists_projective_and_injective_rHom_moduleCat_int
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] [HasDerivedCategory.{w'} AddCommGrpCat.{0}] :
    let LM := DerivedCategory.Minus.Q (C := ModuleCat.{0} ℤ)
    let LP := DerivedCategory.Plus.Q (C := ModuleCat.{0} ℤ)
    let LAb := DerivedCategory.Plus.Q (C := AddCommGrpCat.{0})
    ∃ RHom α,
      IsProjectiveRHom (ModuleCat.{0} ℤ) LM LP LAb RHom α ∧
      IsInjectiveRHom (ModuleCat.{0} ℤ) LM LP LAb RHom α :=
  ⟨rHomProj (ModuleCat.{0} ℤ) DerivedCategory.Minus.Q DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q,
    rHomProjUnit (ModuleCat.{0} ℤ) DerivedCategory.Minus.Q DerivedCategory.Plus.Q
      DerivedCategory.Plus.Q,
    isProjectiveRHom_rHomProj _ _ _ _,
    isInjectiveRHom_of_isProjectiveRHom _ _ _ _ _ _
      (isProjectiveRHom_rHomProj _ _ _ _)⟩

private noncomputable def singleIntMinus : CochainComplex.Minus (ModuleCat.{0} ℤ) :=
  ⟨(HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj (ModuleCat.of ℤ ℤ),
    ⟨0, inferInstance⟩⟩

private noncomputable def singleInjIntPlus : CochainComplex.Plus (ModuleCat.{0} ℤ) :=
  ⟨(HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj
    (Injective.under (ModuleCat.of ℤ ℤ)), ⟨0, inferInstance⟩⟩

private lemma not_isZero_homComplex_single_int_inj
    [HasDerivedCategory.{w'} AddCommGrpCat.{0}] :
    ¬ IsZero ((homComplexToDPlus (ModuleCat.{0} ℤ)
      (DerivedCategory.Plus.Q (C := AddCommGrpCat.{0}))).obj
      (op singleIntMinus, singleInjIntPlus)) := by
  intro hZ
  -- Step 1: Extract vanishing of degree-0 homology of `HomComplex singleIntMinus singleInjIntPlus`.
  have hH0 : IsZero ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} 0).obj
      (DerivedCategory.Plus.Q.obj ((homComplexBifunctor (ModuleCat.{0} ℤ)).obj
        (op singleIntMinus, singleInjIntPlus)))) :=
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} 0).map_isZero hZ
  have hIso : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} 0).obj
      (DerivedCategory.Plus.Q.obj ((homComplexBifunctor (ModuleCat.{0} ℤ)).obj
        (op singleIntMinus, singleInjIntPlus))) ≅
      (HomComplex singleIntMinus.obj singleInjIntPlus.obj).homology 0 :=
    (DerivedCategory.homologyFunctor AddCommGrpCat.{0} 0).mapIso
      ((DerivedCategory.Plus.QCompιIso AddCommGrpCat.{0}).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{0} 0).app
      (HomComplex singleIntMinus.obj singleInjIntPlus.obj)
  have hHom0 : IsZero ((HomComplex singleIntMinus.obj singleInjIntPlus.obj).homology 0) :=
    hH0.of_iso hIso.symm
  -- Step 2: Every degree-(-1) cochain between single degree-0 complexes vanishes, so the cocycle
  -- `Cocycle.ofHom f` cannot be a coboundary unless `f = 0`.
  let f : singleIntMinus.obj ⟶ singleInjIntPlus.obj :=
    (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).map (Injective.ι (ModuleCat.of ℤ ℤ))
  let z : Cocycle singleIntMinus.obj singleInjIntPlus.obj 0 := Cocycle.ofHom f
  have hcls : CohomologyClass.mk z = 0 := by
    apply (HomComplex.homologyAddEquiv singleIntMinus.obj singleInjIntPlus.obj 0).symm.injective
    rw [map_zero]
    exact (AddCommGrpCat.isZero_iff_subsingleton.1 hHom0).elim _ _
  rw [CohomologyClass.mk_eq_zero_iff] at hcls
  obtain ⟨c, hc⟩ := (HomComplex.mem_coboundaries_iff z (-1) (by omega)).1 hcls
  have hc0 : c = 0 := by
    apply Cochain.ext; intro p q hpq
    by_cases hp : p = 0
    · subst hp
      have hq : q = -1 := by omega
      subst hq
      exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
        (Injective.under (ModuleCat.of ℤ ℤ)) (-1) (by decide)).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of ℤ ℤ) p hp).eq_of_src
        _ _
  rw [hc0, δ_zero] at hc
  have hf0 : f = 0 := by
    apply HomologicalComplex.Hom.ext; funext p
    have h0 := congrArg (fun u : Cochain singleIntMinus.obj singleInjIntPlus.obj 0 ↦
      u.v p p (add_zero p)) hc.symm
    have hz : (z : Cochain singleIntMinus.obj singleInjIntPlus.obj 0) = Cochain.ofHom f := rfl
    simpa [hz, Cochain.ofHom_v] using h0
  -- Step 3: Vanishing of `f` forces `Injective.ι (ModuleCat.of ℤ ℤ) = 0`, contradicting `1 ≠ 0`.
  have hι0 : Injective.ι (ModuleCat.of ℤ ℤ) = 0 := by
    have h0 := congrArg (fun u : singleIntMinus.obj ⟶ singleInjIntPlus.obj ↦ u.f 0) hf0
    let e0 := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of ℤ ℤ)
    let e1 := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (Injective.under (ModuleCat.of ℤ ℤ))
    have hnat : f.f 0 = e0.hom ≫ Injective.ι (ModuleCat.of ℤ ℤ) ≫ e1.inv :=
      HomologicalComplex.single_map_f_self (.up ℤ) 0 (Injective.ι (ModuleCat.of ℤ ℤ))
    rw [h0] at hnat
    have hcomp : e0.hom ≫ Injective.ι (ModuleCat.of ℤ ℤ) = 0 := by
      rw [← cancel_mono e1.inv, Category.assoc, zero_comp]; exact hnat.symm
    exact (cancel_epi e0.hom).1 (by simpa using hcomp)
  have h1 : (Injective.ι (ModuleCat.of ℤ ℤ)) (1 : ℤ) =
      (Injective.ι (ModuleCat.of ℤ ℤ)) (0 : ℤ) := by rw [hι0]; rfl
  exact one_ne_zero (((ModuleCat.mono_iff_injective _).1 inferInstance) h1)

/-- The constant zero bifunctor with the zero natural transformation does not satisfy
`IsProjectiveRHom` on `ModuleCat.{0} ℤ`. -/
theorem not_isProjectiveRHom_zero_moduleCat_int
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] [HasDerivedCategory.{w'} AddCommGrpCat.{0}] :
    ¬ IsProjectiveRHom (ModuleCat.{0} ℤ) DerivedCategory.Minus.Q DerivedCategory.Plus.Q
        DerivedCategory.Plus.Q
        ((Functor.const _).obj (0 : DerivedCategory.Plus AddCommGrpCat.{0})) 0 := by
  intro h
  have hP0 : Projective (ModuleCat.of ℤ ℤ) :=
    (_root_.IsProjective.iff_projective ℤ).1 inferInstance
  have hP : ∀ n : ℤ, Projective (singleIntMinus.obj.X n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm hP0
    · exact Projective.of_iso
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of ℤ ℤ) n hn).isoZero.symm
        Projective.zero_projective
  let α₀ : homComplexToDPlus (ModuleCat.{0} ℤ) DerivedCategory.Plus.Q ⟶
      (DerivedCategory.Minus.Q.op.prod DerivedCategory.Plus.Q) ⋙
        ((Functor.const _).obj (0 : DerivedCategory.Plus AddCommGrpCat.{0})) := 0
  have : IsIso (α₀.app (op singleIntMinus, singleInjIntPlus)) :=
    h.isIso_app singleIntMinus singleInjIntPlus
  exact not_isZero_homComplex_single_int_inj
    ((Limits.isZero_zero _).of_iso (asIso (α₀.app (op singleIntMinus, singleInjIntPlus))))

/-- The constant zero bifunctor with the zero natural transformation does not satisfy
`IsInjectiveRHom` on `ModuleCat.{0} ℤ`. -/
theorem not_isInjectiveRHom_zero_moduleCat_int
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] [HasDerivedCategory.{w'} AddCommGrpCat.{0}] :
    ¬ IsInjectiveRHom (ModuleCat.{0} ℤ) DerivedCategory.Minus.Q DerivedCategory.Plus.Q
        DerivedCategory.Plus.Q
        ((Functor.const _).obj (0 : DerivedCategory.Plus AddCommGrpCat.{0})) 0 := by
  intro h
  have hI : ∀ n : ℤ, Injective (singleInjIntPlus.obj.X n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact Injective.of_iso
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (Injective.under (ModuleCat.of ℤ ℤ))).symm
        inferInstance
    · exact Injective.of_iso
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
          (Injective.under (ModuleCat.of ℤ ℤ)) n hn).isoZero.symm Injective.zero_injective
  let β₀ : homComplexToDPlus (ModuleCat.{0} ℤ) DerivedCategory.Plus.Q ⟶
      (DerivedCategory.Minus.Q.op.prod DerivedCategory.Plus.Q) ⋙
        ((Functor.const _).obj (0 : DerivedCategory.Plus AddCommGrpCat.{0})) := 0
  have : IsIso (β₀.app (op singleIntMinus, singleInjIntPlus)) :=
    h.isIso_app singleIntMinus singleInjIntPlus
  exact not_isZero_homComplex_single_int_inj
    ((Limits.isZero_zero _).of_iso (asIso (β₀.app (op singleIntMinus, singleInjIntPlus))))

-- Concrete instantiation using `HasDerivedCategory.standard`.
example :
    (let := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
     let := HasDerivedCategory.standard AddCommGrpCat.{0}
     ∃ RHom α,
       IsProjectiveRHom (ModuleCat.{0} ℤ) DerivedCategory.Minus.Q DerivedCategory.Plus.Q
         DerivedCategory.Plus.Q RHom α ∧
       IsInjectiveRHom (ModuleCat.{0} ℤ) DerivedCategory.Minus.Q DerivedCategory.Plus.Q
         DerivedCategory.Plus.Q RHom α) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
  let := HasDerivedCategory.standard AddCommGrpCat.{0}
  exact exists_projective_and_injective_rHom_moduleCat_int

end Examples

end PaperLib.CategoryTheory
