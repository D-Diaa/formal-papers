/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Limits.Filtered.WellCofiltered
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Good Right-Localizations and the Right-Roof Groupoid

This module develops good right-localizations $(\mathcal{C}, \mathcal{D})$, unique functor
extension across a good right-localization, bridges to categorical localization at
`⊤ : MorphismProperty C` and Gabriel–Zisman right calculus of fractions, and the canonical
right-roof localization groupoid $\mathcal{C}^\sharp$ (`CategoryTheory.RightRoofCat`), all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.HasRoofDecomposition`: right-roof decomposition property for a functor
  `I : C ⥤ D`.
* `CategoryTheory.IsGoodRightLocalization`: typeclass packaging a faithful, object-bijective
  functor `I : C ⥤ D` into a groupoid with right-roof decompositions.
* `CategoryTheory.extendHom`, `CategoryTheory.objPreimage`, `CategoryTheory.extendFunctor`:
  unique morphism and functor extension across a good right-localization.
* `CategoryTheory.IsGoodRightLocalization.strictUniversalPropertyFixedTarget`: strict universal
  property of categorical localization at `⊤ : MorphismProperty C`.
* `CategoryTheory.RightRoofCat`, `CategoryTheory.RightRoof`, `CategoryTheory.RightRoof.Rel`,
  `CategoryTheory.RightRoof.comp`, `CategoryTheory.RightRoof.equivRightFraction`,
  `CategoryTheory.RightRoofCat.inclusion`: the canonical right-roof localization groupoid
  $\mathcal{C}^\sharp$, common-refinement equivalence, composition of right roofs, comparison with
  `MorphismProperty.RightFraction`, and inclusion functor
  $\iota : \mathcal{C} \to \mathcal{C}^\sharp$.

## Main results

* `CategoryTheory.IsGoodRightLocalization.isRelativelyThin`,
  `CategoryTheory.IsGoodRightLocalization.hasCommonRoof`,
  `CategoryTheory.IsGoodRightLocalization.isWellCofiltered`,
  `CategoryTheory.IsGoodRightLocalization.isRelativelyCothin`: every source category of a good
  right-localization is well-cofiltered and relatively cothin.
* `CategoryTheory.comp_extendFunctor`, `CategoryTheory.extendFunctor_unique`,
  `CategoryTheory.existsUnique_extendFunctor`, `CategoryTheory.isIso_extendFunctor_map`: existence
  and uniqueness of extensions of morphism-inverting functors across a good right-localization.
* `CategoryTheory.IsGoodRightLocalization.isLocalization_top`,
  `CategoryTheory.instHasRightCalculusOfFractionsTop`: universal localization at
  `⊤ : MorphismProperty C` and Gabriel–Zisman right calculus of fractions for well-cofiltered
  categories.
* `CategoryTheory.RightRoof.rel_iff_rightFractionRel`,
  `CategoryTheory.instIsGroupoidRightRoofCat`, `CategoryTheory.RightRoofCat.isGroupoid`,
  `CategoryTheory.RightRoofCat.isGoodRightLocalization`,
  `CategoryTheory.RightRoofCat.isGoodRightLocalization_of_isRelativelyCothin`,
  `CategoryTheory.RightRoofCat.isLocalization_inclusion`,
  `CategoryTheory.isGoodRightLocalization_nat`: groupoid and universal-localization theorems for
  $\mathcal{C}^\sharp$, together with the concrete non-discrete $\mathbb{N} \to \mathbb{N}^\sharp$
  witness.

## References

* P. Gabriel and M. Zisman, *Calculus of Fractions and Homotopy Theory*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete, Vol. 35, Springer-Verlag, Berlin, 1967,
  `doi:10.1007/978-3-642-85844-4`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der Mathematischen
  Wissenschaften, Vol. 332, Springer-Verlag, Berlin, 2006, `doi:10.1007/3-540-27950-4`.

## Tags

category theory, localization, calculus of fractions, right roofs, groupoid, well-cofiltered
-/

public section

namespace CategoryTheory

open PaperLib.CategoryTheory

universe v₁ u₁ v₂ u₂ v₃ u₃

section GoodRightLocalizationDefs

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor $I : \mathcal{C} \to \mathcal{D}$ has the right-roof decomposition property if every
arrow $u : I(X) \to I(Y)$ in $\mathcal{D}$ satisfies $I(f) \gg u = I(g)$ (equivalently, when
$I(f)$ is invertible, $u = I(f)^{-1} \gg I(g)$, i.e.\ $u = g \circ f^{-1}$) for some object
$Z \in \mathrm{Ob}(\mathcal{C})$ and arrows $f : Z \to X$, $g : Z \to Y$ in $\mathcal{C}$. -/
@[expose]
def HasRoofDecomposition (I : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (u : I.obj X ⟶ I.obj Y),
    ∃ (Z : C) (f : Z ⟶ X) (g : Z ⟶ Y), I.map f ≫ u = I.map g

/-- Definitional unfolding of `CategoryTheory.HasRoofDecomposition`. -/
lemma hasRoofDecomposition_def (I : C ⥤ D) :
    HasRoofDecomposition I =
      ∀ ⦃X Y : C⦄ (u : I.obj X ⟶ I.obj Y),
        ∃ (Z : C) (f : Z ⟶ X) (g : Z ⟶ Y), I.map f ≫ u = I.map g := rfl

/-- Equivalence characterization of `CategoryTheory.HasRoofDecomposition`. -/
@[simp, grind =]
lemma hasRoofDecomposition_iff (I : C ⥤ D) :
    HasRoofDecomposition I ↔
      ∀ ⦃X Y : C⦄ (u : I.obj X ⟶ I.obj Y),
        ∃ (Z : C) (f : Z ⟶ X) (g : Z ⟶ Y), I.map f ≫ u = I.map g := Iff.rfl

/-- A pair of categories $(\mathcal{C}, \mathcal{D})$ linked by a functor
$I : \mathcal{C} \to \mathcal{D}$ is a good right-localization if $I$ is faithful and bijective on
objects, $\mathcal{D}$ is a groupoid (`IsGroupoid D`), and every arrow in $\mathcal{D}$ decomposes
as a right roof (`HasRoofDecomposition I`). -/
class IsGoodRightLocalization (I : C ⥤ D) : Prop where
  /-- The localization functor $I : \mathcal{C} \to \mathcal{D}$ is faithful. -/
  faithful : I.Faithful
  /-- The localization functor $I : \mathcal{C} \to \mathcal{D}$ is bijective on objects. -/
  bijective_obj : Function.Bijective I.obj
  /-- Every morphism in the target category $\mathcal{D}$ is invertible. -/
  isGroupoid : IsGroupoid D
  /-- Every morphism $I(X) \to I(Y)$ in $\mathcal{D}$ admits a right-roof decomposition from
  $\mathcal{C}$. -/
  hasRoofDecomposition : HasRoofDecomposition I

/-- Fieldwise equivalence characterization of `CategoryTheory.IsGoodRightLocalization`. -/
@[simp, grind =]
lemma isGoodRightLocalization_iff (I : C ⥤ D) :
    IsGoodRightLocalization I ↔
      I.Faithful ∧ Function.Bijective I.obj ∧ IsGroupoid D ∧ HasRoofDecomposition I :=
  ⟨fun h ↦ ⟨h.faithful, h.bijective_obj, h.isGroupoid, h.hasRoofDecomposition⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- In a good right-localization $I : \mathcal{C} \to \mathcal{D}$, every morphism $u : X \to Y$ in
$\mathcal{D}$ is an isomorphism. -/
lemma IsGoodRightLocalization.isIso {I : C ⥤ D} (hI : IsGoodRightLocalization I)
    {X Y : D} (u : X ⟶ Y) :
    IsIso u :=
  hI.isGroupoid.all_isIso u

/-- In a good right-localization $I : \mathcal{C} \to \mathcal{D}$, every morphism
$u : I(X) \to I(Y)$ in $\mathcal{D}$ admits an object $Z \in \mathrm{Ob}(\mathcal{C})$ and
morphisms $f : Z \to X$, $g : Z \to Y$ in $\mathcal{C}$ satisfying $I(f) \gg u = I(g)$. -/
lemma IsGoodRightLocalization.exists_roof {I : C ⥤ D} (hI : IsGoodRightLocalization I)
    {X Y : C} (u : I.obj X ⟶ I.obj Y) :
    ∃ (Z : C) (f : Z ⟶ X) (g : Z ⟶ Y), I.map f ≫ u = I.map g :=
  hI.hasRoofDecomposition u

/-- Explicit inverse-roof decomposition: in a good right-localization
$I : \mathcal{C} \to \mathcal{D}$, every morphism $u : I(X) \to I(Y)$ in $\mathcal{D}$ decomposes as
$u = I(f)^{-1} \gg I(g)$ ($g \circ f^{-1}$) for arrows $f : Z \to X$ and $g : Z \to Y$ in
$\mathcal{C}$. -/
theorem IsGoodRightLocalization.exists_eq_inv_comp {I : C ⥤ D} (hI : IsGoodRightLocalization I)
    {X Y : C} (u : I.obj X ⟶ I.obj Y) :
    ∃ (Z : C) (f : Z ⟶ X) (g : Z ⟶ Y),
      have : IsIso (I.map f) := hI.isIso (I.map f)
      u = inv (I.map f) ≫ I.map g := by
  obtain ⟨Z, f, g, hfg⟩ := hI.exists_roof u
  have : IsIso (I.map f) := hI.isIso (I.map f)
  exact ⟨Z, f, g, (IsIso.eq_inv_comp (I.map f)).mpr hfg⟩

/-- Let $(\mathcal{C}, \mathcal{D})$ be a good right-localization via
$I : \mathcal{C} \to \mathcal{D}$. Then $\mathcal{C}$ is relatively thin. -/
theorem IsGoodRightLocalization.isRelativelyThin {I : C ⥤ D} (hI : IsGoodRightLocalization I) :
    IsRelativelyThin C := by
  have : I.Faithful := hI.faithful
  have : IsGroupoid D := hI.isGroupoid
  exact isRelativelyThin_of_faithful_of_isGroupoid I

private lemma IsGoodRightLocalization.comp_eq_of_map_comp_inv {I : C ⥤ D}
    (hI : IsGoodRightLocalization I) {W X Y Z : C} (s : W ⟶ Y) (t : W ⟶ Z)
    (u : Y ⟶ X) (v : Z ⟶ X)
    (hst :
      have : IsIso (I.map v) := hI.isIso (I.map v)
      I.map s ≫ (I.map u ≫ inv (I.map v)) = I.map t) :
    s ≫ u = t ≫ v := by
  have : IsIso (I.map v) := hI.isIso (I.map v)
  apply hI.faithful.map_injective
  calc I.map (s ≫ u)
    _ = (I.map s ≫ (I.map u ≫ inv (I.map v))) ≫ I.map v := by simp
    _ = I.map t ≫ I.map v := by rw [hst]
    _ = I.map (t ≫ v) := (I.map_comp t v).symm

/-- Let $(\mathcal{C}, \mathcal{D})$ be a good right-localization via
$I : \mathcal{C} \to \mathcal{D}$. Then $\mathcal{C}$ satisfies the common roof property
`HasCommonRoof`. -/
theorem IsGoodRightLocalization.hasCommonRoof {I : C ⥤ D} (hI : IsGoodRightLocalization I) :
    HasCommonRoof C := by
  intro X Y Z u v
  have : IsIso (I.map v) := hI.isIso (I.map v)
  obtain ⟨W, s, t, hst⟩ := hI.exists_roof (I.map u ≫ inv (I.map v))
  exact ⟨W, s, t, hI.comp_eq_of_map_comp_inv s t u v hst⟩

/-- Let $(\mathcal{C}, \mathcal{D})$ be a good right-localization. Then $\mathcal{C}$ is
well-cofiltered. -/
theorem IsGoodRightLocalization.isWellCofiltered {I : C ⥤ D} (hI : IsGoodRightLocalization I) :
    IsWellCofiltered C :=
  isWellCofiltered_of_isRelativelyThin_of_hasCommonRoof hI.isRelativelyThin hI.hasCommonRoof

/-- In a good right-localization, every morphism of $\mathcal{C}$ is left-cancellative (an
epimorphism in diagram order: $u \gg f_1 = u \gg f_2 \implies f_1 = f_2$). -/
theorem IsGoodRightLocalization.epi {I : C ⥤ D} (hI : IsGoodRightLocalization I)
    ⦃W X : C⦄ (u : W ⟶ X) :
    Epi u := by
  refine ⟨fun f₁ f₂ h ↦ hI.faithful.map_injective ?_⟩
  have : IsIso (I.map u) := hI.isIso (I.map u)
  refine (cancel_epi (I.map u)).mp ?_
  rw [← I.map_comp, h, I.map_comp]

/-- In a good right-localization, the source category $\mathcal{C}$ is relatively cothin. -/
theorem IsGoodRightLocalization.isRelativelyCothin {I : C ⥤ D} (hI : IsGoodRightLocalization I) :
    IsRelativelyCothin C :=
  isRelativelyCothin_iff_epi.mpr hI.epi

/-- For any category $\mathcal{C}$, the identity functor
$\mathbf{1}_{\mathcal{C}} : \mathcal{C} \to \mathcal{C}$ satisfies `HasRoofDecomposition`. -/
lemma hasRoofDecomposition_id : HasRoofDecomposition (𝟭 C) :=
  fun X _ u ↦ ⟨X, 𝟙 X, u, by simp⟩

/-- For any groupoid $\mathcal{D}$ (`IsGroupoid D`), the identity functor
$\mathbf{1}_{\mathcal{D}}$ is a good right-localization. -/
instance instIsGoodRightLocalizationId [IsGroupoid D] : IsGoodRightLocalization (𝟭 D) where
  faithful := inferInstance
  bijective_obj := Function.bijective_id
  isGroupoid := inferInstance
  hasRoofDecomposition := hasRoofDecomposition_id

variable (D) in
/-- For any groupoid $\mathcal{D}$ (`IsGroupoid D`), the identity functor
$\mathbf{1}_{\mathcal{D}}$ exhibits $(\mathcal{D}, \mathcal{D})$ as a good right-localization. -/
theorem isGoodRightLocalization_of_isGroupoid [IsGroupoid D] :
    IsGoodRightLocalization (𝟭 D) := inferInstance

/-- The identity functor on `Discrete Bool` is a groupoid good right-localization. -/
theorem isGoodRightLocalization_discrete_bool :
    IsGoodRightLocalization (𝟭 (Discrete Bool)) := inferInstance

/-- The identity functor on the nontrivial connected groupoid `TwoObjZModTwoGroupoid` is a good
right-localization on a non-thin carrier. -/
theorem isGoodRightLocalization_twoObjZModTwoGroupoid :
    IsGoodRightLocalization (𝟭 TwoObjZModTwoGroupoid) := inferInstance

/-- The identity functor on `ParallelArrowCat` is not a good right-localization because not all
morphisms in `ParallelArrowCat` are invertible. -/
theorem not_isGoodRightLocalization_parallelArrowCat :
    ¬ IsGoodRightLocalization (𝟭 ParallelArrowCat) :=
  fun h ↦ not_isGroupoid_parallelArrowCat h.isGroupoid

/-- The canonical inclusion functor from the discrete category on `CospanPoset` into
`CospanPoset`. -/
@[expose]
def discreteToCospanFunctor : Discrete CospanPoset ⥤ CospanPoset :=
  Discrete.functor id

/-- Definitional unfolding of `CategoryTheory.discreteToCospanFunctor`. -/
lemma discreteToCospanFunctor_def :
    discreteToCospanFunctor = Discrete.functor id := rfl

/-- Object action of `CategoryTheory.discreteToCospanFunctor` extracts the underlying
`CospanPoset` element. -/
@[simp, grind =]
lemma discreteToCospanFunctor_obj (X : Discrete CospanPoset) :
    discreteToCospanFunctor.obj X = X.as := rfl

/-- The inclusion functor `discreteToCospanFunctor` does not satisfy `HasRoofDecomposition`,
because $\langle 0 \rangle \to \langle 2 \rangle$ cannot be factored through discrete identity
morphisms. -/
theorem not_hasRoofDecomposition_discreteToCospanFunctor :
    ¬ HasRoofDecomposition discreteToCospanFunctor := by
  intro h
  have u : discreteToCospanFunctor.obj ⟨⟨0⟩⟩ ⟶ discreteToCospanFunctor.obj ⟨⟨2⟩⟩ :=
    homOfLE (Or.inr rfl)
  obtain ⟨Z, f, g, _⟩ := h u
  have hf : Z.as = ⟨0⟩ := Discrete.eq_of_hom f
  have hg : Z.as = ⟨2⟩ := Discrete.eq_of_hom g
  have h02 : (⟨0⟩ : CospanPoset) = ⟨2⟩ := hf.symm.trans hg
  revert h02
  decide

end GoodRightLocalizationDefs

section FunctorExtensionAndUniversal

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Well-definedness of the roof extension formula $\beta(f)^{-1} \gg \beta(g)$: if
$(\mathcal{C}, \mathcal{D})$ is a good right-localization via $I : \mathcal{C} \to \mathcal{D}$ and
$\beta : \mathcal{C} \to \mathcal{E}$ maps every arrow of $\mathcal{C}$ to an isomorphism in
$\mathcal{E}$, then for any two roof decompositions $I(f_1) \gg u = I(g_1)$ and
$I(f_2) \gg u = I(g_2)$ of $u : I(X) \to I(Y)$, we have
$\beta(f_1)^{-1} \gg \beta(g_1) = \beta(f_2)^{-1} \gg \beta(g_2)$. -/
theorem roof_inv_map_comp_eq (I : C ⥤ D) [hI : IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    {X Y : C} (u : I.obj X ⟶ I.obj Y)
    {Z₁ : C} (f₁ : Z₁ ⟶ X) (g₁ : Z₁ ⟶ Y) (h₁ : I.map f₁ ≫ u = I.map g₁)
    {Z₂ : C} (f₂ : Z₂ ⟶ X) (g₂ : Z₂ ⟶ Y) (h₂ : I.map f₂ ≫ u = I.map g₂) :
    inv (β.map f₁) ≫ β.map g₁ = inv (β.map f₂) ≫ β.map g₂ := by
  -- Step 1: Compare left legs `f₁`, `f₂` via a common roof over `I.map f₁ ≫ inv (I.map f₂)`.
  have : IsIso (I.map f₁) := hI.isIso (I.map f₁)
  have : IsIso (I.map f₂) := hI.isIso (I.map f₂)
  obtain ⟨W, h₁', h₂', hh⟩ := hI.exists_roof (I.map f₁ ≫ inv (I.map f₂))
  have hf : h₁' ≫ f₁ = h₂' ≫ f₂ :=
    hI.comp_eq_of_map_comp_inv h₁' h₂' f₁ f₂ hh
  -- Step 2: Deduce `h₁' ≫ g₁ = h₂' ≫ g₂` by faithfulness of `I` and transfer along `β`.
  have hg : h₁' ≫ g₁ = h₂' ≫ g₂ := by
    apply hI.faithful.map_injective
    calc I.map (h₁' ≫ g₁)
      _ = I.map h₁' ≫ I.map f₁ ≫ u := by rw [I.map_comp, ← h₁]
      _ = I.map (h₁' ≫ f₁) ≫ u := by rw [I.map_comp, Category.assoc]
      _ = I.map (h₂' ≫ f₂) ≫ u := by rw [hf]
      _ = I.map h₂' ≫ I.map f₂ ≫ u := by rw [I.map_comp, Category.assoc]
      _ = I.map (h₂' ≫ g₂) := by rw [h₂, ← I.map_comp]
  rw [IsIso.inv_comp_eq]
  calc β.map g₁
    _ = inv (β.map h₁') ≫ β.map (h₁' ≫ g₁) := by simp
    _ = inv (β.map h₁') ≫ β.map (h₂' ≫ g₂) := by rw [hg]
    _ = inv (β.map h₁') ≫ (β.map (h₂' ≫ f₂) ≫ inv (β.map f₂)) ≫ β.map g₂ := by simp
    _ = inv (β.map h₁') ≫ (β.map (h₁' ≫ f₁) ≫ inv (β.map f₂)) ≫ β.map g₂ := by rw [← hf]
    _ = β.map f₁ ≫ inv (β.map f₂) ≫ β.map g₂ := by simp

/-- For a morphism $u : I(X) \to I(Y)$ in a good right-localization $(\mathcal{C}, \mathcal{D})$
and a morphism-inverting functor $\beta : \mathcal{C} \to \mathcal{E}$, `extendHom I β u` is the
extended morphism $\beta(f)^{-1} \gg \beta(g) : \beta(X) \to \beta(Y)$ where
$I(f) \gg u = I(g)$. -/
@[expose]
noncomputable def extendHom (I : C ⥤ D) [hI : IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    {X Y : C} (u : I.obj X ⟶ I.obj Y) : β.obj X ⟶ β.obj Y :=
  inv (β.map (hI.exists_roof u).choose_spec.choose) ≫
    β.map (hI.exists_roof u).choose_spec.choose_spec.choose

/-- Definitional unfolding of `CategoryTheory.extendHom` via the chosen right-roof decomposition. -/
lemma extendHom_def (I : C ⥤ D) [hI : IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    {X Y : C} (u : I.obj X ⟶ I.obj Y) :
    extendHom I β u =
      inv (β.map (hI.exists_roof u).choose_spec.choose) ≫
        β.map (hI.exists_roof u).choose_spec.choose_spec.choose := rfl

/-- Characterization of `extendHom I β u` on any roof decomposition $I(f) \gg u = I(g)$:
$\tilde{\beta}(u) = \beta(f)^{-1} \gg \beta(g)$ (i.e.\ $\beta(g) \circ \beta(f)^{-1}$). -/
theorem extendHom_eq_of_roof (I : C ⥤ D) [hI : IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    {X Y Z : C} (u : I.obj X ⟶ I.obj Y) (f : Z ⟶ X) (g : Z ⟶ Y)
    (h : I.map f ≫ u = I.map g) :
    extendHom I β u = inv (β.map f) ≫ β.map g :=
  roof_inv_map_comp_eq I β u _ _ (hI.exists_roof u).choose_spec.choose_spec.choose_spec f g h

/-- On an arrow in the image of $I$, `CategoryTheory.extendHom I β (I.map g)` recovers
`β.map g`. -/
@[simp]
lemma extendHom_map (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    {X Y : C} (g : X ⟶ Y) :
    extendHom I β (I.map g) = β.map g := by
  rw [extendHom_eq_of_roof I β (I.map g) (𝟙 X) g (by simp)]
  simp

/-- `CategoryTheory.extendHom I β` sends identity morphisms `𝟙 (I.obj X)` to `𝟙 (β.obj X)`. -/
@[simp]
lemma extendHom_id (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)] (X : C) :
    extendHom I β (𝟙 (I.obj X)) = 𝟙 (β.obj X) := by
  rw [← I.map_id, extendHom_map, β.map_id]

/-- Functoriality of `extendHom` under composition:
$\tilde{\beta}(u \gg v) = \tilde{\beta}(u) \gg \tilde{\beta}(v)$ (i.e.\
$\tilde{\beta}(v \circ u) = \tilde{\beta}(v) \circ \tilde{\beta}(u)$). -/
theorem extendHom_comp (I : C ⥤ D) [hI : IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    {X Y W : C} (u : I.obj X ⟶ I.obj Y) (v : I.obj Y ⟶ I.obj W) :
    extendHom I β (u ≫ v) = extendHom I β u ≫ extendHom I β v := by
  -- Step 1: Decompose `u` and `v` as right roofs and bridge `g` and `h` via a common roof.
  obtain ⟨Z₁, f, g, hfg⟩ := hI.exists_roof u
  obtain ⟨Z₂, h, j, hhj⟩ := hI.exists_roof v
  have : IsIso (I.map h) := hI.isIso (I.map h)
  obtain ⟨Z₃, s, t, hst⟩ := hI.exists_roof (I.map g ≫ inv (I.map h))
  have hsg : s ≫ g = t ≫ h :=
    hI.comp_eq_of_map_comp_inv s t g h hst
  -- Step 2: Assemble the composite roof for `u ≫ v` and compare images under `β`.
  have hroof : I.map (s ≫ f) ≫ (u ≫ v) = I.map (t ≫ j) := by
    calc I.map (s ≫ f) ≫ (u ≫ v)
      _ = I.map s ≫ (I.map f ≫ u) ≫ v := by simp
      _ = (I.map s ≫ I.map g) ≫ v := by rw [hfg, Category.assoc]
      _ = I.map (s ≫ g) ≫ v := by rw [← I.map_comp]
      _ = I.map (t ≫ h) ≫ v := by rw [hsg]
      _ = I.map t ≫ (I.map h ≫ v) := by simp
      _ = I.map (t ≫ j) := by rw [hhj, ← I.map_comp]
  rw [extendHom_eq_of_roof I β (u ≫ v) (s ≫ f) (t ≫ j) hroof,
    extendHom_eq_of_roof I β u f g hfg,
    extendHom_eq_of_roof I β v h j hhj]
  have hβsg : β.map s ≫ β.map g = β.map t ≫ β.map h := by
    rw [← β.map_comp, hsg, β.map_comp]
  have hβinv : β.map g ≫ inv (β.map h) = inv (β.map s) ≫ β.map t := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, hβsg]
  calc inv (β.map (s ≫ f)) ≫ β.map (t ≫ j)
    _ = inv (β.map f) ≫ (inv (β.map s) ≫ β.map t) ≫ β.map j := by simp
    _ = inv (β.map f) ≫ (β.map g ≫ inv (β.map h)) ≫ β.map j := by rw [← hβinv]
    _ = (inv (β.map f) ≫ β.map g) ≫ inv (β.map h) ≫ β.map j := by simp

/-- The unique preimage object in $\mathcal{C}$ of an object $X \in \mathrm{Ob}(\mathcal{D})$ under
the object bijection of a good right-localization $I : \mathcal{C} \to \mathcal{D}$. -/
@[expose]
noncomputable def objPreimage (I : C ⥤ D) [hI : IsGoodRightLocalization I] (X : D) : C :=
  Function.surjInv hI.bijective_obj.2 X

/-- Definitional unfolding of `CategoryTheory.objPreimage` via `Function.surjInv`. -/
lemma objPreimage_def (I : C ⥤ D) [hI : IsGoodRightLocalization I] (X : D) :
    objPreimage I X = Function.surjInv hI.bijective_obj.2 X := rfl

/-- Applying $I$ to `objPreimage I X` recovers the object $X \in \mathrm{Ob}(\mathcal{D})$. -/
lemma obj_objPreimage (I : C ⥤ D) [hI : IsGoodRightLocalization I] (X : D) :
    I.obj (objPreimage I X) = X :=
  Function.surjInv_eq hI.bijective_obj.2 X

/-- Taking `CategoryTheory.objPreimage I` of `I.obj X` recovers $X$. -/
@[simp]
lemma objPreimage_obj (I : C ⥤ D) [hI : IsGoodRightLocalization I] (X : C) :
    objPreimage I (I.obj X) = X :=
  hI.bijective_obj.1 (obj_objPreimage I (I.obj X))

/-- Conjugating a morphism $u : I(X) \to I(Y)$ by `eqToHom` isomorphisms commutes with
`extendHom I β`. -/
lemma extendHom_eqToHom_conj (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    {X X' Y Y' : C} (hX : X' = X) (hY : Y' = Y) (u : I.obj X ⟶ I.obj Y) :
    extendHom I β
      (eqToHom (congrArg I.obj hX) ≫ u ≫ eqToHom (congrArg I.obj hY.symm)) =
      eqToHom (congrArg β.obj hX) ≫ extendHom I β u ≫ eqToHom (congrArg β.obj hY.symm) := by
  subst hX hY
  simp

/-- The unique extension functor $\tilde{\beta} : \mathcal{D} \to \mathcal{E}$ of a functor
$\beta : \mathcal{C} \to \mathcal{E}$ inverting all morphisms of $\mathcal{C}$ across a good
right-localization $I : \mathcal{C} \to \mathcal{D}$. -/
@[expose]
noncomputable def extendFunctor (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)] : D ⥤ E where
  obj X := β.obj (objPreimage I X)
  map {X Y} u :=
    extendHom I β
      (eqToHom (obj_objPreimage I X) ≫ u ≫ eqToHom (obj_objPreimage I Y).symm)
  map_id X := by simp
  map_comp {X Y W} u v := by
    rw [← extendHom_comp]
    congr 1
    simp

/-- Definitional unfolding of `CategoryTheory.extendFunctor`. -/
lemma extendFunctor_def (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)] :
    extendFunctor I β =
      { obj := fun X ↦ β.obj (objPreimage I X)
        map := fun {X Y} u ↦
          extendHom I β
            (eqToHom (obj_objPreimage I X) ≫ u ≫ eqToHom (obj_objPreimage I Y).symm)
        map_id := fun X ↦ by simp
        map_comp := fun {X Y W} u v ↦ by
          rw [← extendHom_comp]
          congr 1
          simp } := rfl

/-- Object action of `CategoryTheory.extendFunctor I β` evaluates `β` on `objPreimage I X`. -/
@[simp]
lemma extendFunctor_obj (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)] (X : D) :
    (extendFunctor I β).obj X = β.obj (objPreimage I X) := rfl

/-- Morphism action of `CategoryTheory.extendFunctor I β` transports `u` along `obj_objPreimage`
and applies `CategoryTheory.extendHom I β`. -/
@[simp]
lemma extendFunctor_map (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)] {X Y : D} (u : X ⟶ Y) :
    (extendFunctor I β).map u =
      extendHom I β (eqToHom (obj_objPreimage I X) ≫ u ≫
        eqToHom (obj_objPreimage I Y).symm) := rfl

/-- The extended functor $\tilde{\beta} = \mathrm{extendFunctor}(I, \beta) : \mathcal{D} \to
\mathcal{E}$ extends $\beta : \mathcal{C} \to \mathcal{E}$ along $I : \mathcal{C} \to \mathcal{D}$,
i.e.\ $I \gg \tilde{\beta} = \beta$. -/
theorem comp_extendFunctor (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)] :
    I ⋙ extendFunctor I β = β := by
  refine Functor.ext (fun X ↦ congrArg β.obj (objPreimage_obj I X)) ?_
  intro X Y f
  dsimp [extendFunctor]
  simpa using extendHom_eqToHom_conj I β
    (objPreimage_obj I X) (objPreimage_obj I Y) (I.map f)

/-- Any functor $G : \mathcal{D} \to \mathcal{E}$ extending $\beta : \mathcal{C} \to \mathcal{E}$
along a good right-localization $I : \mathcal{C} \to \mathcal{D}$ ($I \gg G = \beta$) is equal to
`extendFunctor I β`. -/
theorem extendFunctor_unique (I : C ⥤ D) [hI : IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    (G : D ⥤ E) (hG : I ⋙ G = β) :
    G = extendFunctor I β := by
  -- Step 1: Align objects via `obj_objPreimage` and pull `u` back along `obj_objPreimage`.
  subst hG
  refine Functor.ext (fun X ↦ (congrArg G.obj (obj_objPreimage I X)).symm) ?_
  intro X Y u
  dsimp [extendFunctor]
  set X₀ := objPreimage I X
  set Y₀ := objPreimage I Y
  set u₀ : I.obj X₀ ⟶ I.obj Y₀ :=
    eqToHom (obj_objPreimage I X) ≫ u ≫ eqToHom (obj_objPreimage I Y).symm
  -- Step 2: Expand `extendHom` along a right roof for `u₀` and cancel the `eqToHom` conjugations.
  obtain ⟨Z, f, g, hfg⟩ := hI.exists_roof u₀
  rw [extendHom_eq_of_roof I (I ⋙ G) u₀ f g hfg]
  have : IsIso (I.map f) := hI.isIso (I.map f)
  have hu₀ : G.map u₀ = inv ((I ⋙ G).map f) ≫ (I ⋙ G).map g := by
    have hmap : G.map (I.map f) ≫ G.map u₀ = G.map (I.map g) := by
      rw [← G.map_comp, hfg]
    have : IsIso (G.map (I.map f)) := inferInstance
    exact (IsIso.eq_inv_comp _).mpr hmap
  rw [← hu₀]
  dsimp [u₀, X₀, Y₀]
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, Category.assoc,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id (G.map u)).symm.trans
    (congrArg (G.map u ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm)

/-- Let $(\mathcal{C}, \mathcal{D})$ be a good right-localization via
$I : \mathcal{C} \to \mathcal{D}$, and let $\beta : \mathcal{C} \to \mathcal{E}$ be a covariant
functor mapping every arrow of $\mathcal{C}$ to an invertible arrow of $\mathcal{E}$. Then $\beta$
has a unique extension to a functor $G : \mathcal{D} \to \mathcal{E}$ satisfying
$I \gg G = \beta$. -/
theorem existsUnique_extendFunctor (I : C ⥤ D) [IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)] :
    ∃! (G : D ⥤ E), I ⋙ G = β :=
  ⟨extendFunctor I β, comp_extendFunctor I β, extendFunctor_unique I β⟩

/-- Every arrow $u : X \to Y$ in $\mathcal{D}$ is mapped by `extendFunctor I β` to an isomorphism
in $\mathcal{E}$. -/
theorem isIso_extendFunctor_map (I : C ⥤ D) [hI : IsGoodRightLocalization I]
    (β : C ⥤ E) [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (β.map f)]
    {X Y : D} (u : X ⟶ Y) :
    IsIso ((extendFunctor I β).map u) := by
  have : IsIso u := hI.isIso u
  exact inferInstance

/-- Every good right-localization functor $I : \mathcal{C} \to \mathcal{D}$ inverts the top
morphism property `⊤ : MorphismProperty C` consisting of all morphisms of $\mathcal{C}$. -/
lemma IsGoodRightLocalization.inverts_top {I : C ⥤ D} (hI : IsGoodRightLocalization I) :
    (⊤ : MorphismProperty C).IsInvertedBy I :=
  fun _ _ f _ ↦ hI.isIso (I.map f)

variable (E) in
/-- Every good right-localization $I : \mathcal{C} \to \mathcal{D}$ satisfies the strict universal
property of categorical localization at `⊤ : MorphismProperty C` for any target category
$\mathcal{E}$. -/
@[expose]
noncomputable def IsGoodRightLocalization.strictUniversalPropertyFixedTarget
    {I : C ⥤ D} (hI : IsGoodRightLocalization I) :
    Localization.StrictUniversalPropertyFixedTarget I ⊤ E where
  inverts := hI.inverts_top
  lift F hF :=
    have : IsGoodRightLocalization I := hI
    have : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f) := fun _ _ f ↦ hF f trivial
    extendFunctor I F
  fac F hF := by
    have : IsGoodRightLocalization I := hI
    have : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f) := fun _ _ f ↦ hF f trivial
    exact comp_extendFunctor I F
  uniq F₁ F₂ h := by
    have : IsGoodRightLocalization I := hI
    have : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso ((I ⋙ F₂).map f) := fun _ _ f ↦ by
      have : IsIso (I.map f) := hI.isIso (I.map f)
      dsimp
      infer_instance
    exact (extendFunctor_unique I (I ⋙ F₂) F₁ h).trans
      (extendFunctor_unique I (I ⋙ F₂) F₂ rfl).symm

/-- Every good right-localization $I : \mathcal{C} \to \mathcal{D}$ exhibits $\mathcal{D}$ as a
categorical localization (`Functor.IsLocalization`) of $\mathcal{C}$ at
`⊤ : MorphismProperty C`. -/
theorem IsGoodRightLocalization.isLocalization_top {I : C ⥤ D} (hI : IsGoodRightLocalization I) :
    I.IsLocalization (⊤ : MorphismProperty C) :=
  Functor.IsLocalization.mk' I ⊤
    (hI.strictUniversalPropertyFixedTarget D)
    (hI.strictUniversalPropertyFixedTarget (⊤ : MorphismProperty C).Localization)

/-- In any well-cofiltered category $\mathcal{C}$, the class `⊤ : MorphismProperty C` of all
morphisms satisfies Gabriel–Zisman right calculus of fractions. -/
instance instHasRightCalculusOfFractionsTop [hC : IsWellCofiltered C] :
    (⊤ : MorphismProperty C).HasRightCalculusOfFractions where
  exists_rightFraction _ _ φ := by
    obtain ⟨W, s', f', hsf⟩ := hC.hasCommonRoof φ.f φ.s
    exact ⟨⟨s', trivial, f'⟩, hsf⟩
  ext := fun ⦃X _ _⦄ f₁ f₂ s _ hs ↦ by
    have eq' : f₁ = f₂ := hC.isRelativelyThin.cancel_right s f₁ f₂ hs
    exact ⟨X, 𝟙 X, trivial, by simp [eq']⟩

end FunctorExtensionAndUniversal

section RightRoofCategory

/-- The canonical right-roof localization category $\mathcal{C}^\sharp$ of a category
$\mathcal{C}$, with the same objects as $\mathcal{C}$ and morphisms given by equivalence classes of
right roofs $X \xleftarrow{f} Z \xrightarrow{g} Y$. -/
@[ext]
structure RightRoofCat (C : Type u₁) where
  /-- The underlying object in $\mathcal{C}$. -/
  as : C

/-- `RightRoofCat C` is nontrivial whenever the underlying category $\mathcal{C}$ has at least two
distinct objects. -/
instance instNontrivialRightRoofCat (C : Type u₁) [Nontrivial C] :
    Nontrivial (RightRoofCat C) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne C
  exact ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg RightRoofCat.as h)⟩⟩

variable {C : Type u₁} [Category.{v₁} C]

/-- A right roof $X \xleftarrow{f} Z \xrightarrow{g} Y$ between objects
$X, Y \in \mathrm{Ob}(\mathcal{C})$, representing a formal fraction $g \circ f^{-1} : X \to Y$. -/
@[ext]
structure RightRoof (X Y : C) where
  /-- The apex object $Z$ of the roof. -/
  apex : C
  /-- The left leg $f : Z \to X$ to be formally inverted. -/
  left : apex ⟶ X
  /-- The right leg $g : Z \to Y$. -/
  right : apex ⟶ Y

/-- Canonical bijection between right roofs `RightRoof X Y` and right fractions
`(⊤ : MorphismProperty C).RightFraction X Y` with respect to the class of all morphisms. -/
@[expose]
def RightRoof.equivRightFraction (X Y : C) :
    RightRoof X Y ≃ (⊤ : MorphismProperty C).RightFraction X Y where
  toFun r := ⟨r.left, trivial, r.right⟩
  invFun z := ⟨z.X', z.s, z.f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `CategoryTheory.RightRoof.equivRightFraction`. -/
lemma RightRoof.equivRightFraction_def (X Y : C) :
    RightRoof.equivRightFraction X Y =
      { toFun := fun r ↦ ⟨r.left, trivial, r.right⟩
        invFun := fun z ↦ ⟨z.X', z.s, z.f⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- The inverted leg `s` of `RightRoof.equivRightFraction X Y r` is `r.left`. -/
@[simp, grind =]
lemma RightRoof.equivRightFraction_apply_s {X Y : C} (r : RightRoof X Y) :
    (RightRoof.equivRightFraction X Y r).s = r.left := rfl

/-- The forward leg `f` of `RightRoof.equivRightFraction X Y r` is `r.right`. -/
@[simp, grind =]
lemma RightRoof.equivRightFraction_apply_f {X Y : C} (r : RightRoof X Y) :
    (RightRoof.equivRightFraction X Y r).f = r.right := rfl

/-- The inverse of `RightRoof.equivRightFraction X Y` packages a right fraction `z` as the right
roof `⟨z.X', z.s, z.f⟩`. -/
@[simp, grind =]
lemma RightRoof.equivRightFraction_symm_apply {X Y : C}
    (z : (⊤ : MorphismProperty C).RightFraction X Y) :
    (RightRoof.equivRightFraction X Y).symm z = ⟨z.X', z.s, z.f⟩ := rfl

/-- Two right roofs $(Z_1, f_1, g_1)$ and $(Z_2, f_2, g_2)$ from $X$ to $Y$ are equivalent if
there exist an object $W$ and morphisms $h_1 : W \to Z_1$, $h_2 : W \to Z_2$ such that
$h_1 \gg f_1 = h_2 \gg f_2$ and $h_1 \gg g_1 = h_2 \gg g_2$. -/
@[expose]
def RightRoof.Rel {X Y : C} (r₁ r₂ : RightRoof X Y) : Prop :=
  ∃ (W : C) (h₁ : W ⟶ r₁.apex) (h₂ : W ⟶ r₂.apex),
    h₁ ≫ r₁.left = h₂ ≫ r₂.left ∧ h₁ ≫ r₁.right = h₂ ≫ r₂.right

/-- Definitional unfolding of `CategoryTheory.RightRoof.Rel`. -/
lemma RightRoof.rel_def {X Y : C} (r₁ r₂ : RightRoof X Y) :
    RightRoof.Rel r₁ r₂ =
      ∃ (W : C) (h₁ : W ⟶ r₁.apex) (h₂ : W ⟶ r₂.apex),
        h₁ ≫ r₁.left = h₂ ≫ r₂.left ∧ h₁ ≫ r₁.right = h₂ ≫ r₂.right := rfl

/-- Equivalence characterization of `CategoryTheory.RightRoof.Rel`. -/
@[simp, grind =]
lemma RightRoof.rel_iff {X Y : C} (r₁ r₂ : RightRoof X Y) :
    RightRoof.Rel r₁ r₂ ↔
      ∃ (W : C) (h₁ : W ⟶ r₁.apex) (h₂ : W ⟶ r₂.apex),
        h₁ ≫ r₁.left = h₂ ≫ r₂.left ∧ h₁ ≫ r₁.right = h₂ ≫ r₂.right := Iff.rfl

/-- Equivalence of right roofs via `RightRoof.Rel` agrees with `MorphismProperty.RightFractionRel`
under `RightRoof.equivRightFraction` for `⊤ : MorphismProperty C`. -/
theorem RightRoof.rel_iff_rightFractionRel {X Y : C} (r₁ r₂ : RightRoof X Y) :
    RightRoof.Rel r₁ r₂ ↔
      MorphismProperty.RightFractionRel
        (RightRoof.equivRightFraction X Y r₁) (RightRoof.equivRightFraction X Y r₂) := by
  constructor
  · rintro ⟨W, h₁, h₂, hl, hr⟩
    exact ⟨W, h₁, h₂, hl, hr, trivial⟩
  · rintro ⟨W, h₁, h₂, hl, hr, -⟩
    exact ⟨W, h₁, h₂, hl, hr⟩

/-- The common-refinement relation `RightRoof.Rel` on right roofs is reflexive. -/
lemma RightRoof.rel_refl {X Y : C} (r : RightRoof X Y) :
    RightRoof.Rel r r :=
  ⟨r.apex, 𝟙 r.apex, 𝟙 r.apex, rfl, rfl⟩

/-- The common-refinement relation `RightRoof.Rel` on right roofs is symmetric. -/
lemma RightRoof.rel_symm {X Y : C} {r₁ r₂ : RightRoof X Y}
    (h : RightRoof.Rel r₁ r₂) :
    RightRoof.Rel r₂ r₁ := by
  obtain ⟨W, h₁, h₂, hf, hg⟩ := h
  exact ⟨W, h₂, h₁, hf.symm, hg.symm⟩

/-- In a well-cofiltered category, equivalence of right roofs is transitive. -/
lemma RightRoof.rel_trans [hC : IsWellCofiltered C]
    {X Y : C} {r₁ r₂ r₃ : RightRoof X Y}
    (h₁₂ : RightRoof.Rel r₁ r₂) (h₂₃ : RightRoof.Rel r₂ r₃) :
    RightRoof.Rel r₁ r₃ := by
  obtain ⟨W₁, a₁, a₂, hf₁₂, hg₁₂⟩ := h₁₂
  obtain ⟨W₂, b₂, b₃, hf₂₃, hg₂₃⟩ := h₂₃
  obtain ⟨W, u₁, u₂, hu⟩ := hC.hasCommonRoof a₂ b₂
  refine ⟨W, u₁ ≫ a₁, u₂ ≫ b₃, ?_, ?_⟩
  · calc (u₁ ≫ a₁) ≫ r₁.left
      _ = u₁ ≫ (a₁ ≫ r₁.left) := Category.assoc _ _ _
      _ = u₁ ≫ (a₂ ≫ r₂.left) := by rw [hf₁₂]
      _ = (u₁ ≫ a₂) ≫ r₂.left := (Category.assoc _ _ _).symm
      _ = (u₂ ≫ b₂) ≫ r₂.left := by rw [hu]
      _ = u₂ ≫ (b₂ ≫ r₂.left) := Category.assoc _ _ _
      _ = u₂ ≫ (b₃ ≫ r₃.left) := by rw [hf₂₃]
      _ = (u₂ ≫ b₃) ≫ r₃.left := (Category.assoc _ _ _).symm
  · calc (u₁ ≫ a₁) ≫ r₁.right
      _ = u₁ ≫ (a₁ ≫ r₁.right) := Category.assoc _ _ _
      _ = u₁ ≫ (a₂ ≫ r₂.right) := by rw [hg₁₂]
      _ = (u₁ ≫ a₂) ≫ r₂.right := (Category.assoc _ _ _).symm
      _ = (u₂ ≫ b₂) ≫ r₂.right := by rw [hu]
      _ = u₂ ≫ (b₂ ≫ r₂.right) := Category.assoc _ _ _
      _ = u₂ ≫ (b₃ ≫ r₃.right) := by rw [hg₂₃]
      _ = (u₂ ≫ b₃) ≫ r₃.right := (Category.assoc _ _ _).symm

/-- Setoid of right roofs from $X$ to $Y$ in a well-cofiltered category. -/
instance rightRoofSetoid [IsWellCofiltered C]
    (X Y : C) : Setoid (RightRoof X Y) where
  r := RightRoof.Rel
  iseqv := ⟨RightRoof.rel_refl, RightRoof.rel_symm, RightRoof.rel_trans⟩

/-- Setoid equivalence `r₁ ≈ r₂` on `RightRoof X Y` is `RightRoof.Rel r₁ r₂`. -/
@[simp, grind =]
lemma RightRoof.equiv_iff_rel [IsWellCofiltered C] {X Y : C}
    (r₁ r₂ : RightRoof X Y) :
    r₁ ≈ r₂ ↔ RightRoof.Rel r₁ r₂ := Iff.rfl

/-- Composition of right roofs $r_1 : X \leftarrow Z_1 \to Y$ and $r_2 : Y \leftarrow Z_2 \to W$ in
a well-cofiltered category via a chosen common roof over $Y$. -/
@[expose]
noncomputable def RightRoof.comp [hC : IsWellCofiltered C] {X Y W : C}
    (r₁ : RightRoof X Y) (r₂ : RightRoof Y W) : RightRoof X W where
  apex := (hC.hasCommonRoof r₁.right r₂.left).choose
  left := (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose ≫ r₁.left
  right := (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose_spec.choose ≫ r₂.right

/-- Definitional unfolding of `CategoryTheory.RightRoof.comp` via the chosen common roof. -/
lemma RightRoof.comp_def [hC : IsWellCofiltered C] {X Y W : C}
    (r₁ : RightRoof X Y) (r₂ : RightRoof Y W) :
    RightRoof.comp r₁ r₂ =
      { apex := (hC.hasCommonRoof r₁.right r₂.left).choose
        left := (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose ≫ r₁.left
        right :=
          (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose_spec.choose ≫ r₂.right } := rfl

/-- Apex of the composite right roof `r₁.comp r₂`. -/
@[simp]
lemma RightRoof.comp_apex [hC : IsWellCofiltered C] {X Y W : C}
    (r₁ : RightRoof X Y) (r₂ : RightRoof Y W) :
    (r₁.comp r₂).apex = (hC.hasCommonRoof r₁.right r₂.left).choose := rfl

/-- Left leg of the composite right roof `r₁.comp r₂`. -/
@[simp]
lemma RightRoof.comp_left [hC : IsWellCofiltered C] {X Y W : C}
    (r₁ : RightRoof X Y) (r₂ : RightRoof Y W) :
    (r₁.comp r₂).left = (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose ≫ r₁.left := rfl

/-- Right leg of the composite right roof `r₁.comp r₂`. -/
@[simp]
lemma RightRoof.comp_right [hC : IsWellCofiltered C] {X Y W : C}
    (r₁ : RightRoof X Y) (r₂ : RightRoof Y W) :
    (r₁.comp r₂).right =
      (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose_spec.choose ≫ r₂.right := rfl

/-- Commutative square satisfied by the chosen common roof used in `RightRoof.comp r₁ r₂`. -/
lemma RightRoof.comp_spec [hC : IsWellCofiltered C] {X Y W : C}
    (r₁ : RightRoof X Y) (r₂ : RightRoof Y W) :
    (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose ≫ r₁.right =
      (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose_spec.choose ≫ r₂.left :=
  (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose_spec.choose_spec

/-- Any common roof $Z_1 \xleftarrow{s} V \xrightarrow{t} Z_2$ satisfying $s \gg g_1 = t \gg f_2$
is equivalent to `RightRoof.comp r₁ r₂`. -/
lemma RightRoof.rel_comp_of_roof [hC : IsWellCofiltered C]
    {X Y W : C} (r₁ : RightRoof X Y) (r₂ : RightRoof Y W)
    {V : C} (s : V ⟶ r₁.apex) (t : V ⟶ r₂.apex) (hst : s ≫ r₁.right = t ≫ r₂.left) :
    RightRoof.Rel ⟨V, s ≫ r₁.left, t ≫ r₂.right⟩ (RightRoof.comp r₁ r₂) := by
  set s₀ := (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose
  set t₀ := (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose_spec.choose
  have hst₀ : s₀ ≫ r₁.right = t₀ ≫ r₂.left := RightRoof.comp_spec r₁ r₂
  obtain ⟨U, p, q, hpq⟩ := hC.hasCommonRoof s s₀
  have ht : p ≫ t = q ≫ t₀ := by
    refine hC.isRelativelyThin.cancel_right r₂.left (p ≫ t) (q ≫ t₀) ?_
    calc (p ≫ t) ≫ r₂.left
      _ = p ≫ (t ≫ r₂.left) := Category.assoc _ _ _
      _ = p ≫ (s ≫ r₁.right) := by rw [← hst]
      _ = (p ≫ s) ≫ r₁.right := (Category.assoc _ _ _).symm
      _ = (q ≫ s₀) ≫ r₁.right := by rw [hpq]
      _ = q ≫ (s₀ ≫ r₁.right) := Category.assoc _ _ _
      _ = q ≫ (t₀ ≫ r₂.left) := by rw [hst₀]
      _ = (q ≫ t₀) ≫ r₂.left := (Category.assoc _ _ _).symm
  refine ⟨U, p, q, ?_, ?_⟩
  · dsimp [RightRoof.comp]
    rw [← Category.assoc, hpq, Category.assoc]
  · dsimp [RightRoof.comp]
    rw [← Category.assoc, ht, Category.assoc]

/-- In a well-cofiltered category $\mathcal{C}$, composition of right roofs `RightRoof.comp`
respects the equivalence relation `RightRoof.Rel` in both arguments. -/
lemma RightRoof.comp_congr [hC : IsWellCofiltered C]
    {X Y W : C} {r₁ r₁' : RightRoof X Y} {r₂ r₂' : RightRoof Y W}
    (h₁ : RightRoof.Rel r₁ r₁') (h₂ : RightRoof.Rel r₂ r₂') :
    RightRoof.Rel (RightRoof.comp r₁ r₂) (RightRoof.comp r₁' r₂') := by
  -- Step 1: Unpack common refinements of `(r₁, r₁')` and `(r₂, r₂')` and build a joint apex `V`.
  obtain ⟨U₁, a₁, a₁', hf₁, hg₁⟩ := h₁
  obtain ⟨U₂, a₂, a₂', hf₂, hg₂⟩ := h₂
  obtain ⟨V, u₁, u₂, hu⟩ := hC.hasCommonRoof (a₁ ≫ r₁.right) (a₂ ≫ r₂.left)
  have hroof : (u₁ ≫ a₁) ≫ r₁.right = (u₂ ≫ a₂) ≫ r₂.left := by
    simpa [Category.assoc] using hu
  have hroof' : (u₁ ≫ a₁') ≫ r₁'.right = (u₂ ≫ a₂') ≫ r₂'.left := by
    calc (u₁ ≫ a₁') ≫ r₁'.right
      _ = u₁ ≫ (a₁' ≫ r₁'.right) := Category.assoc _ _ _
      _ = u₁ ≫ (a₁ ≫ r₁.right) := by rw [← hg₁]
      _ = u₂ ≫ (a₂ ≫ r₂.left) := hu
      _ = u₂ ≫ (a₂' ≫ r₂'.left) := by rw [hf₂]
      _ = (u₂ ≫ a₂') ≫ r₂'.left := (Category.assoc _ _ _).symm
  -- Step 2: Compare both `comp` representatives against the common `V`-roof.
  have hL := RightRoof.rel_comp_of_roof r₁ r₂ (u₁ ≫ a₁) (u₂ ≫ a₂) hroof
  have hR := RightRoof.rel_comp_of_roof r₁' r₂' (u₁ ≫ a₁') (u₂ ≫ a₂') hroof'
  have hmid : (⟨V, (u₁ ≫ a₁) ≫ r₁.left, (u₂ ≫ a₂) ≫ r₂.right⟩ : RightRoof X W) =
      ⟨V, (u₁ ≫ a₁') ≫ r₁'.left, (u₂ ≫ a₂') ≫ r₂'.right⟩ := by
    ext <;> simp [Category.assoc, hf₁, hg₂]
  rw [hmid] at hL
  exact RightRoof.rel_trans (RightRoof.rel_symm hL) hR

/-- Associativity of right-roof composition up to common-refinement equivalence `RightRoof.Rel`. -/
lemma RightRoof.comp_assoc_rel [hC : IsWellCofiltered C]
    {X Y W Q : C} (r₁ : RightRoof X Y) (r₂ : RightRoof Y W) (r₃ : RightRoof W Q) :
    RightRoof.Rel (RightRoof.comp (RightRoof.comp r₁ r₂) r₃)
      (RightRoof.comp r₁ (RightRoof.comp r₂ r₃)) := by
  -- Step 1: Extract the chosen middle roofs and bridge `t₁₂` with `s₂₃`.
  set s₁₂ := (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose
  set t₁₂ := (hC.hasCommonRoof r₁.right r₂.left).choose_spec.choose_spec.choose
  have h₁₂ : s₁₂ ≫ r₁.right = t₁₂ ≫ r₂.left := RightRoof.comp_spec r₁ r₂
  set s₂₃ := (hC.hasCommonRoof r₂.right r₃.left).choose_spec.choose
  set t₂₃ := (hC.hasCommonRoof r₂.right r₃.left).choose_spec.choose_spec.choose
  have h₂₃ : s₂₃ ≫ r₂.right = t₂₃ ≫ r₃.left := RightRoof.comp_spec r₂ r₃
  obtain ⟨U, u, v, huv⟩ := hC.hasCommonRoof t₁₂ s₂₃
  -- Step 2: Show both parenthesizations are `RightRoof.Rel`-equivalent to the `U`-roof.
  have hL : RightRoof.Rel
      ⟨U, (u ≫ s₁₂) ≫ r₁.left, (v ≫ t₂₃) ≫ r₃.right⟩
      (RightRoof.comp (RightRoof.comp r₁ r₂) r₃) := by
    have hroof : u ≫ (RightRoof.comp r₁ r₂).right = (v ≫ t₂₃) ≫ r₃.left := by
      dsimp [RightRoof.comp]
      rw [← Category.assoc, huv, Category.assoc, h₂₃, Category.assoc]
    simpa [RightRoof.comp, Category.assoc] using
      RightRoof.rel_comp_of_roof (RightRoof.comp r₁ r₂) r₃ u (v ≫ t₂₃) hroof
  have hR : RightRoof.Rel
      ⟨U, (u ≫ s₁₂) ≫ r₁.left, (v ≫ t₂₃) ≫ r₃.right⟩
      (RightRoof.comp r₁ (RightRoof.comp r₂ r₃)) := by
    have hroof : (u ≫ s₁₂) ≫ r₁.right = v ≫ (RightRoof.comp r₂ r₃).left := by
      dsimp [RightRoof.comp]
      rw [Category.assoc, h₁₂, ← Category.assoc, huv, Category.assoc]
    simpa [RightRoof.comp, Category.assoc] using
      RightRoof.rel_comp_of_roof r₁ (RightRoof.comp r₂ r₃) (u ≫ s₁₂) v hroof
  exact RightRoof.rel_trans (RightRoof.rel_symm hL) hR

/-- Morphisms in $\mathcal{C}^\sharp$ are equivalence classes of right roofs in $\mathcal{C}$. -/
abbrev RightRoofHom [IsWellCofiltered C]
    (X Y : RightRoofCat C) : Type (max u₁ v₁) :=
  _root_.Quotient (rightRoofSetoid (C := C) X.as Y.as)

/-- Category instance on the canonical right-roof localization $\mathcal{C}^\sharp$ when
$\mathcal{C}$ is well-cofiltered. -/
noncomputable instance instCategoryRightRoofCat [IsWellCofiltered C] :
    Category (RightRoofCat C) where
  Hom X Y := RightRoofHom X Y
  id X := _root_.Quotient.mk _ ⟨X.as, 𝟙 X.as, 𝟙 X.as⟩
  comp := _root_.Quotient.map₂ RightRoof.comp (fun _ _ h₁ _ _ h₂ ↦ RightRoof.comp_congr h₁ h₂)
  id_comp {X _} := by
    rintro ⟨⟨Z, f, g⟩⟩
    apply _root_.Quotient.sound
    simpa using RightRoof.rel_symm
      (RightRoof.rel_comp_of_roof ⟨X.as, 𝟙 X.as, 𝟙 X.as⟩ ⟨Z, f, g⟩ f (𝟙 Z) (by simp))
  comp_id {_ Y} := by
    rintro ⟨⟨Z, f, g⟩⟩
    apply _root_.Quotient.sound
    simpa using RightRoof.rel_symm
      (RightRoof.rel_comp_of_roof ⟨Z, f, g⟩ ⟨Y.as, 𝟙 Y.as, 𝟙 Y.as⟩ (𝟙 Z) g (by simp))
  assoc := by
    rintro _ _ _ _ ⟨r₁⟩ ⟨r₂⟩ ⟨r₃⟩
    exact _root_.Quotient.sound (RightRoof.comp_assoc_rel r₁ r₂ r₃)

/-- The canonical inclusion functor $I : \mathcal{C} \to \mathcal{C}^\sharp$ sending an object
$X$ to $\langle X \rangle$ and a morphism $g : X \to Y$ to the roof
$X \xleftarrow{\mathrm{id}_X} X \xrightarrow{g} Y$. -/
@[expose]
noncomputable def RightRoofCat.inclusion [IsWellCofiltered C] :
    C ⥤ RightRoofCat C where
  obj X := ⟨X⟩
  map {X _} g := _root_.Quotient.mk _ ⟨X, 𝟙 X, g⟩
  map_id _ := rfl
  map_comp {X Y _} f g := by
    apply _root_.Quotient.sound
    simpa using RightRoof.rel_comp_of_roof ⟨X, 𝟙 X, f⟩ ⟨Y, 𝟙 Y, g⟩ (𝟙 X) f (by simp)

/-- Definitional unfolding of `CategoryTheory.RightRoofCat.inclusion`. -/
lemma RightRoofCat.inclusion_def [IsWellCofiltered C] :
    RightRoofCat.inclusion (C := C) =
      { obj := fun X ↦ ⟨X⟩
        map := fun {X _} g ↦ _root_.Quotient.mk _ ⟨X, 𝟙 X, g⟩
        map_id := fun _ ↦ rfl
        map_comp := fun {X Y _} f g ↦
          _root_.Quotient.sound
            (by simpa using
              RightRoof.rel_comp_of_roof ⟨X, 𝟙 X, f⟩ ⟨Y, 𝟙 Y, g⟩ (𝟙 X) f (by simp)) } := rfl

/-- Object action of `CategoryTheory.RightRoofCat.inclusion` wraps `X` as `⟨X⟩`. -/
@[simp]
lemma RightRoofCat.inclusion_obj [IsWellCofiltered C] (X : C) :
    (RightRoofCat.inclusion (C := C)).obj X = ⟨X⟩ := rfl

/-- Morphism action of `CategoryTheory.RightRoofCat.inclusion` sends `g : X ⟶ Y` to the
equivalence class of the right roof `⟨X, 𝟙 X, g⟩`. -/
@[simp]
lemma RightRoofCat.inclusion_map [IsWellCofiltered C] {X Y : C} (g : X ⟶ Y) :
    (RightRoofCat.inclusion (C := C)).map g = _root_.Quotient.mk _ ⟨X, 𝟙 X, g⟩ := rfl

/-- The canonical inclusion functor $I : \mathcal{C} \to \mathcal{C}^\sharp$ is faithful when every
morphism of $\mathcal{C}$ is an epimorphism. -/
instance instFaithfulRightRoofCatInclusion
    [IsWellCofiltered C] [∀ ⦃W Z : C⦄ (u : W ⟶ Z), Epi u] :
    (RightRoofCat.inclusion (C := C)).Faithful where
  map_injective {_ _} _ _ hfg := by
    obtain ⟨_, h₁, h₂, hf, hg⟩ := _root_.Quotient.exact hfg
    simp only [Category.comp_id] at hf
    subst hf
    exact (cancel_epi h₁).mp hg

private lemma RightRoof.rel_comp_swap [IsWellCofiltered C] {X Y Z : C}
    (f : Z ⟶ X) (g : Z ⟶ Y) :
    RightRoof.Rel (RightRoof.comp ⟨Z, f, g⟩ ⟨Z, g, f⟩) ⟨X, 𝟙 X, 𝟙 X⟩ := by
  have h₁ : RightRoof.Rel ⟨Z, f, f⟩ (RightRoof.comp ⟨Z, f, g⟩ ⟨Z, g, f⟩) := by
    simpa using RightRoof.rel_comp_of_roof ⟨Z, f, g⟩ ⟨Z, g, f⟩ (𝟙 Z) (𝟙 Z) rfl
  have h₂ : RightRoof.Rel ⟨Z, f, f⟩ ⟨X, 𝟙 X, 𝟙 X⟩ :=
    ⟨Z, 𝟙 Z, f, by simp, by simp⟩
  exact RightRoof.rel_trans (RightRoof.rel_symm h₁) h₂

/-- For any well-cofiltered category $\mathcal{C}$, the right-roof localization category
$\mathcal{C}^\sharp$ satisfies `IsGroupoid`, with $[X \xleftarrow{f} Z \xrightarrow{g} Y]^{-1} =
[Y \xleftarrow{g} Z \xrightarrow{f} X]$. -/
instance instIsGroupoidRightRoofCat [IsWellCofiltered C] :
    IsGroupoid (RightRoofCat C) where
  all_isIso := by
    rintro _ _ ⟨⟨Z, f, g⟩⟩
    exact ⟨⟨_root_.Quotient.mk _ ⟨Z, g, f⟩,
      _root_.Quotient.sound (RightRoof.rel_comp_swap f g),
      _root_.Quotient.sound (RightRoof.rel_comp_swap g f)⟩⟩

/-- Every morphism $[X \xleftarrow{f} Z \xrightarrow{g} Y]$ in $\mathcal{C}^\sharp$ is invertible
(`IsGroupoid`). -/
theorem RightRoofCat.isGroupoid [IsWellCofiltered C] :
    IsGroupoid (RightRoofCat C) := inferInstance

/-- Every morphism in $\mathcal{C}^\sharp$ decomposes as a right roof from $\mathcal{C}$. -/
theorem RightRoofCat.hasRoofDecomposition [IsWellCofiltered C] :
    HasRoofDecomposition (RightRoofCat.inclusion (C := C)) := by
  rintro X Y ⟨⟨Z, f, g⟩⟩
  dsimp [RightRoofCat.inclusion] at f g ⊢
  refine ⟨Z, f, g, ?_⟩
  apply _root_.Quotient.sound
  rw [RightRoof.equiv_iff_rel]
  simpa [-RightRoof.rel_iff] using RightRoof.rel_symm
    (RightRoof.rel_comp_of_roof ⟨Z, 𝟙 Z, f⟩ ⟨Z, f, g⟩ (𝟙 Z) (𝟙 Z) (by simp))

/-- Typeclass instance: for any well-cofiltered category $\mathcal{C}$ whose morphisms are
epimorphisms, `RightRoofCat.inclusion` is a good right-localization. -/
instance instIsGoodRightLocalizationRightRoofCatInclusion
    [IsWellCofiltered C] [∀ ⦃W Z : C⦄ (u : W ⟶ Z), Epi u] :
    IsGoodRightLocalization (RightRoofCat.inclusion (C := C)) where
  faithful := inferInstance
  bijective_obj := ⟨fun _ _ h ↦ congrArg RightRoofCat.as h, fun ⟨X⟩ ↦ ⟨X, rfl⟩⟩
  isGroupoid := inferInstance
  hasRoofDecomposition := RightRoofCat.hasRoofDecomposition

/-- For any well-cofiltered category $\mathcal{C}$ whose morphisms are left-cancellative (`Epi`),
the canonical inclusion functor $I : \mathcal{C} \to \mathcal{C}^\sharp$ exhibits
$(\mathcal{C}, \mathcal{C}^\sharp)$ as a good right-localization. -/
theorem RightRoofCat.isGoodRightLocalization
    [IsWellCofiltered C] [∀ ⦃W Z : C⦄ (u : W ⟶ Z), Epi u] :
    IsGoodRightLocalization (RightRoofCat.inclusion (C := C)) := inferInstance

/-- Convenience criterion: for any well-cofiltered and relatively cothin category $\mathcal{C}$,
the canonical inclusion functor $I : \mathcal{C} \to \mathcal{C}^\sharp$ exhibits
$(\mathcal{C}, \mathcal{C}^\sharp)$ as a good right-localization. -/
theorem RightRoofCat.isGoodRightLocalization_of_isRelativelyCothin
    [IsWellCofiltered C] (hcothin : IsRelativelyCothin C) :
    IsGoodRightLocalization (RightRoofCat.inclusion (C := C)) := by
  have : ∀ ⦃W Z : C⦄ (u : W ⟶ Z), Epi u := fun _ _ u ↦ hcothin.epi u
  exact inferInstance

/-- For any well-cofiltered category $\mathcal{C}$ whose morphisms are epimorphisms, the canonical
inclusion $\iota : \mathcal{C} \to \mathcal{C}^\sharp$ is a categorical localization of
$\mathcal{C}$ at `⊤ : MorphismProperty C`. -/
theorem RightRoofCat.isLocalization_inclusion
    [IsWellCofiltered C] [∀ ⦃W Z : C⦄ (u : W ⟶ Z), Epi u] :
    (RightRoofCat.inclusion (C := C)).IsLocalization (⊤ : MorphismProperty C) :=
  RightRoofCat.isGoodRightLocalization.isLocalization_top

/-- Every morphism in the linear order category $\mathbb{N}$ is an epimorphism. -/
scoped instance instEpiNat {m n : ℕ} (u : m ⟶ n) : Epi u :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- In the linear order category $\mathbb{N}$, the arrow $0 \to 1$ is not an isomorphism. -/
theorem not_isIso_nat_zero_to_one :
    ¬ IsIso (homOfLE (Nat.zero_le 1) : (0 : ℕ) ⟶ 1) := by
  intro h
  have h10 : 1 ≤ 0 := leOfHom (inv (homOfLE (Nat.zero_le 1) : (0 : ℕ) ⟶ 1))
  omega

/-- Concrete non-discrete `[Nontrivial]` good right-localization witness: the canonical inclusion
$\iota : \mathbb{N} \to \mathbb{N}^\sharp$ from the linear order category $\mathbb{N}$ into its
right-roof localization is a good right-localization inverting non-identity arrows. -/
theorem isGoodRightLocalization_nat :
    IsGoodRightLocalization (RightRoofCat.inclusion (C := ℕ)) := inferInstance

end RightRoofCategory

end CategoryTheory
