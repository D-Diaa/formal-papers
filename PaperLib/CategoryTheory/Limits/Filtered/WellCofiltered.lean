/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Well-Cofiltered and Well-Filtered Categories

This module develops relatively thin and relatively cothin categories, the common roof and common
span properties, and well-cofiltered and well-filtered categories directly on Mathlib's `Category`,
`Quiver.IsThin`, `IsGroupoid`, `Over`, `Under`, `IsCofiltered`, and `IsFiltered` infrastructure:

1. **Thin cofiltered and filtered criteria and slice nonemptiness**:
   In a thin category (`Quiver.IsThin`), parallel morphisms automatically equalize and coequalize,
   reducing `IsCofilteredOrEmpty`, `IsCofiltered`, `IsFilteredOrEmpty`, and `IsFiltered` to binary
   cone and cocone object existence
   (`PaperLib.CategoryTheory.isCofilteredOrEmpty_of_isThin_of_cone_objs`,
   `PaperLib.CategoryTheory.isCofiltered_of_isThin_of_cone_objs`,
   `PaperLib.CategoryTheory.isFilteredOrEmpty_of_isThin_of_cocone_objs`,
   `PaperLib.CategoryTheory.isFiltered_of_isThin_of_cocone_objs`), together with canonical identity
   witnesses `PaperLib.CategoryTheory.nonempty_over` and `PaperLib.CategoryTheory.nonempty_under`.
2. **Relatively thin and relatively cothin categories**:
   `PaperLib.CategoryTheory.IsRelativelyThin` (every slice `Over X` is thin, equivalently every
   morphism is right-cancellative / a monomorphism) and its dual
   `PaperLib.CategoryTheory.IsRelativelyCothin` (every coslice `Under X` is thin, equivalently
   every morphism is left-cancellative / an epimorphism), their permanence under thin categories,
   groupoids, discrete categories, faithful functors, categorical equivalences, slice/coslice
   passage, and opposite categories.
3. **Common roofs, common spans, and well-(co)filtered categories**:
   `PaperLib.CategoryTheory.HasCommonRoof`, `PaperLib.CategoryTheory.HasCommonSpan`,
   `PaperLib.CategoryTheory.IsWellCofiltered`, and `PaperLib.CategoryTheory.IsWellFiltered`,
   together with their (co)filtered, pullback/pushout, and groupoid sufficient conditions,
   common-roof and common-span characterizations, invariance under equivalence, inheritance by
   `Over X` and `Under X`, and opposite-category duality.
4. **Concrete nontrivial models and separation witnesses**:
   The preorder `ℕ` (both well-cofiltered and well-filtered),
   `PaperLib.CategoryTheory.ParallelArrowCat` (nontrivial category failing both relative thinness
   and relative cothinness), `PaperLib.CategoryTheory.CospanPoset` and its opposite (relatively
   thin / cothin posets failing common roofs / common spans), and
   `PaperLib.CategoryTheory.TwoObjZModTwoGroupoid` (a nontrivial connected groupoid with
   $\mathbb{Z}/2\mathbb{Z}$ hom-sets that is both well-cofiltered and well-filtered yet not thin).

## Main declarations

* `PaperLib.CategoryTheory.isCofilteredOrEmpty_of_isThin_of_cone_objs`,
  `PaperLib.CategoryTheory.isCofiltered_of_isThin_of_cone_objs`,
  `PaperLib.CategoryTheory.isFilteredOrEmpty_of_isThin_of_cocone_objs`,
  `PaperLib.CategoryTheory.isFiltered_of_isThin_of_cocone_objs`,
  `PaperLib.CategoryTheory.nonempty_over`, `PaperLib.CategoryTheory.nonempty_under`: thin
  cofiltered/filtered criteria and slice/coslice nonemptiness witnesses.
* `PaperLib.CategoryTheory.IsRelativelyThin`, `PaperLib.CategoryTheory.IsRelativelyCothin`,
  `PaperLib.CategoryTheory.isRelativelyThin_iff_cancel_right`,
  `PaperLib.CategoryTheory.isRelativelyThin_iff_mono`,
  `PaperLib.CategoryTheory.isRelativelyCothin_iff_cancel_left`,
  `PaperLib.CategoryTheory.isRelativelyCothin_iff_epi`,
  `PaperLib.CategoryTheory.isRelativelyThin_op_iff`,
  `PaperLib.CategoryTheory.isRelativelyCothin_op_iff`: relative thinness and cothinness,
  cancellation/monomorphism/epimorphism characterizations, permanence properties, and opposite
  duality.
* `PaperLib.CategoryTheory.HasCommonRoof`, `PaperLib.CategoryTheory.HasCommonSpan`,
  `PaperLib.CategoryTheory.hasCommonRoof_of_isCofilteredOrEmpty`,
  `PaperLib.CategoryTheory.hasCommonRoof_of_hasPullbacks`,
  `PaperLib.CategoryTheory.hasCommonSpan_of_isFilteredOrEmpty`,
  `PaperLib.CategoryTheory.hasCommonSpan_of_hasPushouts`,
  `PaperLib.CategoryTheory.hasCommonRoof_op_iff`, `PaperLib.CategoryTheory.hasCommonSpan_op_iff`:
  common roof and common span properties, sufficient conditions, equivalence invariance, and
  opposite duality.
* `PaperLib.CategoryTheory.IsWellCofiltered`, `PaperLib.CategoryTheory.IsWellFiltered`,
  `PaperLib.CategoryTheory.isWellCofiltered_iff_hasCommonRoof`,
  `PaperLib.CategoryTheory.isWellCofiltered_iff_cancel_right_and_hasCommonRoof`,
  `PaperLib.CategoryTheory.isWellFiltered_iff_hasCommonSpan`,
  `PaperLib.CategoryTheory.isWellFiltered_iff_cancel_left_and_hasCommonSpan`,
  `PaperLib.CategoryTheory.instIsWellCofilteredOver`,
  `PaperLib.CategoryTheory.instIsWellFilteredUnder`,
  `PaperLib.CategoryTheory.instIsWellFilteredOp`,
  `PaperLib.CategoryTheory.instIsWellCofilteredOp`,
  `PaperLib.CategoryTheory.isWellFiltered_op_iff_isWellCofiltered`,
  `PaperLib.CategoryTheory.isWellCofiltered_op_iff_isWellFiltered`: well-cofiltered and
  well-filtered typeclasses, characterizations, slice/coslice closure, and opposite duality.
* `PaperLib.CategoryTheory.instIsWellCofilteredNat`,
  `PaperLib.CategoryTheory.instIsWellFilteredNat`, `PaperLib.CategoryTheory.ParallelArrowCat`,
  `PaperLib.CategoryTheory.CospanPoset`, `PaperLib.CategoryTheory.TwoObjZModTwoGroupoid`:
  `[Nontrivial]` models and separation witnesses.
-/

public section

open CategoryTheory Opposite

namespace PaperLib.CategoryTheory

universe v₁ u₁ v₂ u₂

section ThinFilteredAndSliceHelpers

variable {C : Type u₁} [Category.{v₁} C]

/-- In a thin category, the parallel-arrow equalization condition of cofilteredness holds
automatically, so `IsCofilteredOrEmpty` follows from binary cone-object existence. -/
lemma isCofilteredOrEmpty_of_isThin_of_cone_objs
    [Quiver.IsThin C]
    (hcone : ∀ X₁ X₂ : C, ∃ Y : C, Nonempty (Y ⟶ X₁) ∧ Nonempty (Y ⟶ X₂)) :
    IsCofilteredOrEmpty C where
  cone_objs X₁ X₂ := by
    obtain ⟨Y, ⟨f₁⟩, ⟨f₂⟩⟩ := hcone X₁ X₂
    exact ⟨Y, f₁, f₂, trivial⟩
  cone_maps X _ u₁ u₂ := ⟨X, 𝟙 X, by rw [Subsingleton.elim u₁ u₂]⟩

/-- A nonempty thin category is cofiltered as soon as any pair of objects receives morphisms from a
common object. -/
lemma isCofiltered_of_isThin_of_cone_objs
    [Quiver.IsThin C] [Nonempty C]
    (hcone : ∀ X₁ X₂ : C, ∃ Y : C, Nonempty (Y ⟶ X₁) ∧ Nonempty (Y ⟶ X₂)) :
    IsCofiltered C :=
  have : IsCofilteredOrEmpty C := isCofilteredOrEmpty_of_isThin_of_cone_objs hcone
  IsCofiltered.mk

/-- In a thin category, the parallel-arrow coequalization condition of filteredness holds
automatically, so `IsFilteredOrEmpty` follows from binary cocone-object existence. -/
lemma isFilteredOrEmpty_of_isThin_of_cocone_objs
    [Quiver.IsThin C]
    (hcocone : ∀ X₁ X₂ : C, ∃ Y : C, Nonempty (X₁ ⟶ Y) ∧ Nonempty (X₂ ⟶ Y)) :
    IsFilteredOrEmpty C where
  cocone_objs X₁ X₂ := by
    obtain ⟨Y, ⟨f₁⟩, ⟨f₂⟩⟩ := hcocone X₁ X₂
    exact ⟨Y, f₁, f₂, trivial⟩
  cocone_maps _ Y u₁ u₂ := ⟨Y, 𝟙 Y, by rw [Subsingleton.elim u₁ u₂]⟩

/-- A nonempty thin category is filtered as soon as any pair of objects maps into a common
object. -/
lemma isFiltered_of_isThin_of_cocone_objs
    [Quiver.IsThin C] [Nonempty C]
    (hcocone : ∀ X₁ X₂ : C, ∃ Y : C, Nonempty (X₁ ⟶ Y) ∧ Nonempty (X₂ ⟶ Y)) :
    IsFiltered C :=
  have : IsFilteredOrEmpty C := isFilteredOrEmpty_of_isThin_of_cocone_objs hcocone
  IsFiltered.mk

/-- For every object $X$ of a category $\mathcal{C}$, the slice category $\mathrm{Over}(X)$ is
nonempty, witnessed by the identity morphism $\mathrm{id}_X : X \to X$. -/
lemma nonempty_over (X : C) : Nonempty (Over X) := ⟨Over.mk (𝟙 X)⟩

/-- For every object $X$ of a category $\mathcal{C}$, the coslice category $\mathrm{Under}(X)$ is
nonempty, witnessed by the identity morphism $\mathrm{id}_X : X \to X$. -/
lemma nonempty_under (X : C) : Nonempty (Under X) := ⟨Under.mk (𝟙 X)⟩

end ThinFilteredAndSliceHelpers

section RelativelyThinAndCothin

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

variable (C) in
/-- A category $\mathcal{C}$ is relatively thin if the over category $\mathcal{C}_X =
\mathrm{Over}(X)$ is thin (`Quiver.IsThin`) for every object $X \in \mathrm{Ob}(\mathcal{C})$. -/
@[expose]
def IsRelativelyThin : Prop := ∀ X : C, Quiver.IsThin (Over X)

variable (C) in
/-- Explicit definition of `IsRelativelyThin`. -/
lemma isRelativelyThin_def : IsRelativelyThin C = ∀ X : C, Quiver.IsThin (Over X) := rfl

/-- Unfolding characterization of `IsRelativelyThin`. -/
@[grind =]
lemma isRelativelyThin_iff : IsRelativelyThin C ↔ ∀ X : C, Quiver.IsThin (Over X) := Iff.rfl

/-- In a relatively thin category, every morphism $u : Y \to X$ is right-cancellative with respect
to precomposition ($w_1 \gg u = w_2 \gg u \implies w_1 = w_2$). -/
lemma IsRelativelyThin.cancel_right (hC : IsRelativelyThin C)
    ⦃W Y X : C⦄ (u : Y ⟶ X) (w₁ w₂ : W ⟶ Y) (hw : w₁ ≫ u = w₂ ≫ u) :
    w₁ = w₂ := by
  have : Subsingleton (Over.mk (w₁ ≫ u) ⟶ Over.mk u) := hC X _ _
  have hhom : (Over.homMk w₁ rfl : Over.mk (w₁ ≫ u) ⟶ Over.mk u) =
      Over.homMk w₂ hw.symm := Subsingleton.elim _ _
  exact congrArg CommaMorphism.left hhom

/-- In a relatively thin category $\mathcal{C}$, every morphism $u : Y \to X$ is a monomorphism. -/
lemma IsRelativelyThin.mono (hC : IsRelativelyThin C) ⦃Y X : C⦄ (u : Y ⟶ X) : Mono u :=
  ⟨fun _ _ h ↦ hC.cancel_right u _ _ h⟩

/-- A category in which every morphism $u : Y \to X$ is right-cancellative with respect to
precomposition ($w_1 \gg u = w_2 \gg u \implies w_1 = w_2$) is relatively thin. -/
lemma isRelativelyThin_of_cancel_right
    (h : ∀ ⦃W Y X : C⦄ (u : Y ⟶ X) (w₁ w₂ : W ⟶ Y), w₁ ≫ u = w₂ ≫ u → w₁ = w₂) :
    IsRelativelyThin C := by
  intro X U V
  refine ⟨fun f₁ f₂ ↦ Over.OverMorphism.ext (h V.hom f₁.left f₂.left ?_)⟩
  rw [Over.w f₁, Over.w f₂]

/-- A category $\mathcal{C}$ is relatively thin if and only if every morphism $u : Y \to X$
satisfies $w_1 \gg u = w_2 \gg u \implies w_1 = w_2$. -/
theorem isRelativelyThin_iff_cancel_right :
    IsRelativelyThin C ↔
      ∀ ⦃W Y X : C⦄ (u : Y ⟶ X) (w₁ w₂ : W ⟶ Y), w₁ ≫ u = w₂ ≫ u → w₁ = w₂ :=
  ⟨IsRelativelyThin.cancel_right, isRelativelyThin_of_cancel_right⟩

/-- A category $\mathcal{C}$ is relatively thin if and only if every morphism is a monomorphism. -/
theorem isRelativelyThin_iff_mono : IsRelativelyThin C ↔ ∀ ⦃Y X : C⦄ (u : Y ⟶ X), Mono u :=
  ⟨fun hC _ _ u ↦ hC.mono u,
    fun h ↦ isRelativelyThin_of_cancel_right (fun _ _ _ u _ _ hw ↦ by
      have : Mono u := h u
      exact (cancel_mono u).mp hw)⟩

variable (C) in
/-- Every thin category (`Quiver.IsThin`) is relatively thin. -/
lemma isRelativelyThin_of_isThin [Quiver.IsThin C] : IsRelativelyThin C :=
  isRelativelyThin_of_cancel_right (fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _)

variable (D) in
/-- Any category in which every morphism is invertible (`IsGroupoid`) is relatively thin. -/
theorem isRelativelyThin_of_isGroupoid [IsGroupoid D] : IsRelativelyThin D :=
  isRelativelyThin_of_cancel_right (fun _ _ _ u _ _ hw ↦ (cancel_mono u).mp hw)

/-- Every groupoid is relatively thin. -/
theorem isRelativelyThin_of_groupoid (G : Type u₂) [Groupoid.{v₂} G] : IsRelativelyThin G :=
  isRelativelyThin_of_isGroupoid G

/-- Every discrete category is relatively thin. -/
lemma isRelativelyThin_discrete (α : Type*) : IsRelativelyThin (Discrete α) :=
  isRelativelyThin_of_isGroupoid (Discrete α)

/-- Any category admitting a faithful functor into a relatively thin category is relatively thin. -/
theorem IsRelativelyThin.of_faithful (F : C ⥤ D) [F.Faithful] (hD : IsRelativelyThin D) :
    IsRelativelyThin C := by
  refine isRelativelyThin_of_cancel_right (fun W Y X u w₁ w₂ hw ↦ F.map_injective ?_)
  refine hD.cancel_right (F.map u) (F.map w₁) (F.map w₂) ?_
  rw [← F.map_comp, hw, F.map_comp]

/-- Any category admitting a faithful functor into a category in which all morphisms are invertible
(`IsGroupoid`) is relatively thin. -/
theorem isRelativelyThin_of_faithful_of_isGroupoid
    (F : C ⥤ D) [F.Faithful] [IsGroupoid D] :
    IsRelativelyThin C :=
  (isRelativelyThin_of_isGroupoid D).of_faithful F

/-- Relative thinness transfers across an equivalence of categories. -/
theorem IsRelativelyThin.of_equivalence (e : C ≌ D) (hC : IsRelativelyThin C) :
    IsRelativelyThin D :=
  IsRelativelyThin.of_faithful e.inverse hC

/-- Relative thinness is invariant under equivalence of categories. -/
theorem isRelativelyThin_iff_of_equivalence (e : C ≌ D) :
    IsRelativelyThin C ↔ IsRelativelyThin D :=
  ⟨IsRelativelyThin.of_equivalence e, IsRelativelyThin.of_equivalence e.symm⟩

/-- Every slice category `Over X` of a relatively thin category is relatively thin. -/
theorem IsRelativelyThin.over (hC : IsRelativelyThin C) (X : C) : IsRelativelyThin (Over X) :=
  IsRelativelyThin.of_faithful (Over.forget X) hC

variable (C) in
/-- A category $\mathcal{C}$ is relatively cothin if the under category $\mathrm{Under}(X)$ is thin
(`Quiver.IsThin`) for every object $X \in \mathrm{Ob}(\mathcal{C})$. -/
@[expose]
def IsRelativelyCothin : Prop := ∀ X : C, Quiver.IsThin (Under X)

variable (C) in
/-- Explicit definition of `IsRelativelyCothin`. -/
lemma isRelativelyCothin_def : IsRelativelyCothin C = ∀ X : C, Quiver.IsThin (Under X) := rfl

/-- Unfolding characterization of `IsRelativelyCothin`. -/
@[grind =]
lemma isRelativelyCothin_iff : IsRelativelyCothin C ↔ ∀ X : C, Quiver.IsThin (Under X) :=
  Iff.rfl

/-- In a relatively cothin category, every morphism $u : X \to Y$ is left-cancellative with respect
to postcomposition ($u \gg w_1 = u \gg w_2 \implies w_1 = w_2$). -/
lemma IsRelativelyCothin.cancel_left (hC : IsRelativelyCothin C)
    ⦃X Y Z : C⦄ (u : X ⟶ Y) (w₁ w₂ : Y ⟶ Z) (hw : u ≫ w₁ = u ≫ w₂) :
    w₁ = w₂ := by
  have : Subsingleton (Under.mk u ⟶ Under.mk (u ≫ w₁)) := hC X _ _
  have hhom : (Under.homMk w₁ rfl : Under.mk u ⟶ Under.mk (u ≫ w₁)) =
      Under.homMk w₂ hw.symm := Subsingleton.elim _ _
  exact congrArg CommaMorphism.right hhom

/-- In a relatively cothin category $\mathcal{C}$, every morphism $u : X \to Y$ is an
epimorphism. -/
lemma IsRelativelyCothin.epi (hC : IsRelativelyCothin C) ⦃X Y : C⦄ (u : X ⟶ Y) : Epi u :=
  ⟨fun _ _ h ↦ hC.cancel_left u _ _ h⟩

/-- A category in which every morphism $u : X \to Y$ is left-cancellative with respect to
postcomposition ($u \gg w_1 = u \gg w_2 \implies w_1 = w_2$) is relatively cothin. -/
lemma isRelativelyCothin_of_cancel_left
    (h : ∀ ⦃X Y Z : C⦄ (u : X ⟶ Y) (w₁ w₂ : Y ⟶ Z), u ≫ w₁ = u ≫ w₂ → w₁ = w₂) :
    IsRelativelyCothin C := by
  intro X U V
  refine ⟨fun f₁ f₂ ↦ Under.UnderMorphism.ext (h U.hom f₁.right f₂.right ?_)⟩
  rw [Under.w f₁, Under.w f₂]

/-- A category $\mathcal{C}$ is relatively cothin if and only if every morphism $u : X \to Y$
satisfies $u \gg w_1 = u \gg w_2 \implies w_1 = w_2$. -/
theorem isRelativelyCothin_iff_cancel_left :
    IsRelativelyCothin C ↔
      ∀ ⦃X Y Z : C⦄ (u : X ⟶ Y) (w₁ w₂ : Y ⟶ Z), u ≫ w₁ = u ≫ w₂ → w₁ = w₂ :=
  ⟨IsRelativelyCothin.cancel_left, isRelativelyCothin_of_cancel_left⟩

/-- A category $\mathcal{C}$ is relatively cothin if and only if every morphism is an
epimorphism. -/
theorem isRelativelyCothin_iff_epi : IsRelativelyCothin C ↔ ∀ ⦃X Y : C⦄ (u : X ⟶ Y), Epi u :=
  ⟨fun hC _ _ u ↦ hC.epi u,
    fun h ↦ isRelativelyCothin_of_cancel_left (fun _ _ _ u _ _ hw ↦ by
      have : Epi u := h u
      exact (cancel_epi u).mp hw)⟩

variable (C) in
/-- Every thin category (`Quiver.IsThin`) is relatively cothin. -/
lemma isRelativelyCothin_of_isThin [Quiver.IsThin C] : IsRelativelyCothin C :=
  isRelativelyCothin_of_cancel_left (fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _)

variable (D) in
/-- Any category in which every morphism is invertible (`IsGroupoid`) is relatively cothin. -/
theorem isRelativelyCothin_of_isGroupoid [IsGroupoid D] : IsRelativelyCothin D :=
  isRelativelyCothin_of_cancel_left (fun _ _ _ u _ _ hw ↦ (cancel_epi u).mp hw)

/-- Every groupoid is relatively cothin. -/
theorem isRelativelyCothin_of_groupoid (G : Type u₂) [Groupoid.{v₂} G] : IsRelativelyCothin G :=
  isRelativelyCothin_of_isGroupoid G

/-- Every discrete category is relatively cothin. -/
lemma isRelativelyCothin_discrete (α : Type*) : IsRelativelyCothin (Discrete α) :=
  isRelativelyCothin_of_isGroupoid (Discrete α)

/-- Any category admitting a faithful functor into a relatively cothin category is relatively
cothin. -/
theorem IsRelativelyCothin.of_faithful (F : C ⥤ D) [F.Faithful] (hD : IsRelativelyCothin D) :
    IsRelativelyCothin C := by
  refine isRelativelyCothin_of_cancel_left (fun X Y Z u w₁ w₂ hw ↦ F.map_injective ?_)
  refine hD.cancel_left (F.map u) (F.map w₁) (F.map w₂) ?_
  rw [← F.map_comp, hw, F.map_comp]

/-- Any category admitting a faithful functor into a category in which all morphisms are invertible
(`IsGroupoid`) is relatively cothin. -/
theorem isRelativelyCothin_of_faithful_of_isGroupoid
    (F : C ⥤ D) [F.Faithful] [IsGroupoid D] :
    IsRelativelyCothin C :=
  (isRelativelyCothin_of_isGroupoid D).of_faithful F

/-- Relative cothinness transfers across an equivalence of categories. -/
theorem IsRelativelyCothin.of_equivalence (e : C ≌ D) (hC : IsRelativelyCothin C) :
    IsRelativelyCothin D :=
  IsRelativelyCothin.of_faithful e.inverse hC

/-- Relative cothinness is invariant under equivalence of categories. -/
theorem isRelativelyCothin_iff_of_equivalence (e : C ≌ D) :
    IsRelativelyCothin C ↔ IsRelativelyCothin D :=
  ⟨IsRelativelyCothin.of_equivalence e, IsRelativelyCothin.of_equivalence e.symm⟩

/-- Every coslice category `Under X` of a relatively cothin category is relatively cothin. -/
theorem IsRelativelyCothin.under (hC : IsRelativelyCothin C) (X : C) :
    IsRelativelyCothin (Under X) :=
  IsRelativelyCothin.of_faithful (Under.forget X) hC

/-- The opposite category $\mathcal{C}^{\mathrm{op}}$ is relatively thin if and only if
$\mathcal{C}$ is relatively cothin. -/
@[simp high]
theorem isRelativelyThin_op_iff : IsRelativelyThin Cᵒᵖ ↔ IsRelativelyCothin C where
  mp h := isRelativelyCothin_of_cancel_left fun _ _ _ u w₁ w₂ hw ↦
    Quiver.Hom.op_inj (h.cancel_right u.op w₁.op w₂.op (by rw [← op_comp, hw, op_comp]))
  mpr h := isRelativelyThin_of_cancel_right fun _ _ _ u w₁ w₂ hw ↦
    Quiver.Hom.unop_inj (h.cancel_left u.unop w₁.unop w₂.unop (by rw [← unop_comp, hw, unop_comp]))

/-- The opposite category $\mathcal{C}^{\mathrm{op}}$ is relatively cothin if and only if
$\mathcal{C}$ is relatively thin. -/
@[simp high]
theorem isRelativelyCothin_op_iff : IsRelativelyCothin Cᵒᵖ ↔ IsRelativelyThin C where
  mp h := isRelativelyThin_of_cancel_right fun _ _ _ u w₁ w₂ hw ↦
    Quiver.Hom.op_inj (h.cancel_left u.op w₁.op w₂.op (by rw [← op_comp, hw, op_comp]))
  mpr h := isRelativelyCothin_of_cancel_left fun _ _ _ u w₁ w₂ hw ↦
    Quiver.Hom.unop_inj (h.cancel_right u.unop w₁.unop w₂.unop (by rw [← unop_comp, hw, unop_comp]))

end RelativelyThinAndCothin

section WellCofilteredAndWellFiltered

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

variable (C) in
/-- A category $\mathcal{C}$ has the common roof property if any two morphisms $f_1 : Y_1 \to X$ and
$f_2 : Y_2 \to X$ with a common target can be completed to a commutative square
$g_1 \gg f_1 = g_2 \gg f_2$ for some object $W$ and morphisms $g_1 : W \to Y_1$,
$g_2 : W \to Y_2$. -/
@[expose]
def HasCommonRoof : Prop := ∀ ⦃X Y₁ Y₂ : C⦄ (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X),
    ∃ (W : C) (g₁ : W ⟶ Y₁) (g₂ : W ⟶ Y₂), g₁ ≫ f₁ = g₂ ≫ f₂

variable (C) in
/-- Explicit definition of `HasCommonRoof`. -/
lemma hasCommonRoof_def :
    HasCommonRoof C =
      ∀ ⦃X Y₁ Y₂ : C⦄ (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X),
        ∃ (W : C) (g₁ : W ⟶ Y₁) (g₂ : W ⟶ Y₂), g₁ ≫ f₁ = g₂ ≫ f₂ :=
  rfl

/-- Unfolding characterization of `HasCommonRoof`. -/
@[grind =]
lemma hasCommonRoof_iff :
    HasCommonRoof C ↔
      ∀ ⦃X Y₁ Y₂ : C⦄ (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X),
        ∃ (W : C) (g₁ : W ⟶ Y₁) (g₂ : W ⟶ Y₂), g₁ ≫ f₁ = g₂ ≫ f₂ :=
  Iff.rfl

/-- Every cofiltered or empty category satisfies `HasCommonRoof`. -/
theorem hasCommonRoof_of_isCofilteredOrEmpty [IsCofilteredOrEmpty C] : HasCommonRoof C :=
  fun _ _ _ f₁ f₂ ↦ IsCofiltered.cospan f₁ f₂

/-- Every category with pullbacks satisfies `HasCommonRoof`. -/
theorem hasCommonRoof_of_hasPullbacks [Limits.HasPullbacks C] : HasCommonRoof C :=
  fun _ _ _ f₁ f₂ ↦
    ⟨Limits.pullback f₁ f₂, Limits.pullback.fst f₁ f₂, Limits.pullback.snd f₁ f₂,
      Limits.pullback.condition⟩

variable (C) in
/-- Every category in which all morphisms are invertible (`IsGroupoid`) satisfies
`HasCommonRoof`. -/
theorem hasCommonRoof_of_isGroupoid [IsGroupoid C] : HasCommonRoof C := fun _ Y₁ _ f₁ f₂ ↦
    ⟨Y₁, 𝟙 Y₁, f₁ ≫ inv f₂,
      by rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- The common roof property transfers across an equivalence of categories. -/
theorem HasCommonRoof.of_equivalence (e : C ≌ D) (hC : HasCommonRoof C) : HasCommonRoof D := by
  intro X Y₁ Y₂ f₁ f₂
  obtain ⟨W, g₁, g₂, hg⟩ := hC (e.inverse.map f₁) (e.inverse.map f₂)
  refine ⟨e.functor.obj W, e.functor.map g₁ ≫ e.counit.app Y₁,
    e.functor.map g₂ ≫ e.counit.app Y₂, ?_⟩
  calc
    (e.functor.map g₁ ≫ e.counit.app Y₁) ≫ f₁
      = e.functor.map g₁ ≫ e.counit.app Y₁ ≫ f₁ := Category.assoc _ _ _
    _ = e.functor.map g₁ ≫ e.functor.map (e.inverse.map f₁) ≫ e.counit.app X := by
          rw [← e.counit_naturality f₁]
    _ = e.functor.map (g₁ ≫ e.inverse.map f₁) ≫ e.counit.app X := by
          rw [← Category.assoc, ← e.functor.map_comp]
    _ = e.functor.map (g₂ ≫ e.inverse.map f₂) ≫ e.counit.app X := by rw [hg]
    _ = e.functor.map g₂ ≫ e.functor.map (e.inverse.map f₂) ≫ e.counit.app X := by
          rw [e.functor.map_comp, Category.assoc]
    _ = e.functor.map g₂ ≫ e.counit.app Y₂ ≫ f₂ := by rw [e.counit_naturality f₂]
    _ = (e.functor.map g₂ ≫ e.counit.app Y₂) ≫ f₂ := (Category.assoc _ _ _).symm

/-- The common roof property is invariant under equivalence of categories. -/
theorem hasCommonRoof_iff_of_equivalence (e : C ≌ D) : HasCommonRoof C ↔ HasCommonRoof D :=
  ⟨HasCommonRoof.of_equivalence e, HasCommonRoof.of_equivalence e.symm⟩

variable (C) in
/-- A category $\mathcal{C}$ has the common span property (amalgamation property) if any two
morphisms $f_1 : X \to Y_1$ and $f_2 : X \to Y_2$ with a common source can be completed to a
commutative square $f_1 \gg g_1 = f_2 \gg g_2$ for some object $Z$ and morphisms
$g_1 : Y_1 \to Z$, $g_2 : Y_2 \to Z$. -/
@[expose]
def HasCommonSpan : Prop := ∀ ⦃X Y₁ Y₂ : C⦄ (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂),
    ∃ (Z : C) (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z), f₁ ≫ g₁ = f₂ ≫ g₂

variable (C) in
/-- Explicit definition of `HasCommonSpan`. -/
lemma hasCommonSpan_def :
    HasCommonSpan C =
      ∀ ⦃X Y₁ Y₂ : C⦄ (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂),
        ∃ (Z : C) (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z), f₁ ≫ g₁ = f₂ ≫ g₂ :=
  rfl

/-- Unfolding characterization of `HasCommonSpan`. -/
@[grind =]
lemma hasCommonSpan_iff :
    HasCommonSpan C ↔
      ∀ ⦃X Y₁ Y₂ : C⦄ (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂),
        ∃ (Z : C) (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z), f₁ ≫ g₁ = f₂ ≫ g₂ :=
  Iff.rfl

/-- Every filtered or empty category satisfies `HasCommonSpan`. -/
theorem hasCommonSpan_of_isFilteredOrEmpty [IsFilteredOrEmpty C] : HasCommonSpan C :=
  fun _ _ _ f₁ f₂ ↦ IsFiltered.span f₁ f₂

/-- Every category with pushouts satisfies `HasCommonSpan`. -/
theorem hasCommonSpan_of_hasPushouts [Limits.HasPushouts C] : HasCommonSpan C :=
  fun _ _ _ f₁ f₂ ↦
    ⟨Limits.pushout f₁ f₂, Limits.pushout.inl f₁ f₂, Limits.pushout.inr f₁ f₂,
      Limits.pushout.condition⟩

variable (C) in
/-- Every category in which all morphisms are invertible (`IsGroupoid`) satisfies
`HasCommonSpan`. -/
theorem hasCommonSpan_of_isGroupoid [IsGroupoid C] : HasCommonSpan C := fun _ Y₁ _ f₁ f₂ ↦
    ⟨Y₁, 𝟙 Y₁, inv f₂ ≫ f₁,
      by rw [Category.comp_id, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]⟩

/-- The opposite category $\mathcal{C}^{\mathrm{op}}$ satisfies `HasCommonRoof` if and only if
$\mathcal{C}$ satisfies `HasCommonSpan`. -/
@[simp high]
theorem hasCommonRoof_op_iff : HasCommonRoof Cᵒᵖ ↔ HasCommonSpan C where
  mp h _ _ _ f₁ f₂ := by
    obtain ⟨W, g₁, g₂, hg⟩ := h f₁.op f₂.op
    exact ⟨W.unop, g₁.unop, g₂.unop, congrArg Quiver.Hom.unop hg⟩
  mpr h _ _ _ f₁ f₂ := by
    obtain ⟨Z, g₁, g₂, hg⟩ := h f₁.unop f₂.unop
    exact ⟨Opposite.op Z, g₁.op, g₂.op, congrArg Quiver.Hom.op hg⟩

/-- The opposite category $\mathcal{C}^{\mathrm{op}}$ satisfies `HasCommonSpan` if and only if
$\mathcal{C}$ satisfies `HasCommonRoof`. -/
@[simp high]
theorem hasCommonSpan_op_iff : HasCommonSpan Cᵒᵖ ↔ HasCommonRoof C where
  mp h _ _ _ f₁ f₂ := by
    obtain ⟨Z, g₁, g₂, hg⟩ := h f₁.op f₂.op
    exact ⟨Z.unop, g₁.unop, g₂.unop, congrArg Quiver.Hom.unop hg⟩
  mpr h _ _ _ f₁ f₂ := by
    obtain ⟨W, g₁, g₂, hg⟩ := h f₁.unop f₂.unop
    exact ⟨Opposite.op W, g₁.op, g₂.op, congrArg Quiver.Hom.op hg⟩

/-- The common span property transfers across an equivalence of categories. -/
theorem HasCommonSpan.of_equivalence (e : C ≌ D) (hC : HasCommonSpan C) : HasCommonSpan D :=
  hasCommonRoof_op_iff.mp ((hasCommonRoof_op_iff.mpr hC).of_equivalence e.op)

/-- The common span property is invariant under equivalence of categories. -/
theorem hasCommonSpan_iff_of_equivalence (e : C ≌ D) : HasCommonSpan C ↔ HasCommonSpan D :=
  ⟨HasCommonSpan.of_equivalence e, HasCommonSpan.of_equivalence e.symm⟩

variable (C) in
/-- A category $\mathcal{C}$ is well-cofiltered if it is relatively thin and for every object
$X \in \mathrm{Ob}(\mathcal{C})$, the over category $\mathcal{C}_X = \mathrm{Over}(X)$ is
cofiltered. -/
class IsWellCofiltered : Prop where
  /-- Every over category $\mathcal{C}_X = \mathrm{Over}(X)$ is thin. -/
  isRelativelyThin : IsRelativelyThin C
  /-- Every over category $\mathcal{C}_X = \mathrm{Over}(X)$ is cofiltered. -/
  isCofiltered_over : ∀ X : C, IsCofiltered (Over X)

/-- Every slice category `Over X` of a well-cofiltered category is thin. -/
instance instIsThinOverOfIsWellCofiltered [h : IsWellCofiltered C] (X : C) :
    Quiver.IsThin (Over X) :=
  h.isRelativelyThin X

/-- Every slice category `Over X` of a well-cofiltered category is cofiltered. -/
instance instIsCofilteredOverOfIsWellCofiltered [h : IsWellCofiltered C] (X : C) :
    IsCofiltered (Over X) :=
  h.isCofiltered_over X

/-- Unfolding characterization of `IsWellCofiltered`. -/
@[grind =]
lemma isWellCofiltered_iff :
    IsWellCofiltered C ↔ IsRelativelyThin C ∧ ∀ X : C, IsCofiltered (Over X) :=
  ⟨fun h ↦ ⟨h.isRelativelyThin, h.isCofiltered_over⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every well-cofiltered category $\mathcal{C}$ satisfies `HasCommonRoof`. -/
lemma IsWellCofiltered.hasCommonRoof (hC : IsWellCofiltered C) : HasCommonRoof C := by
  intro X Y₁ Y₂ f₁ f₂
  have : IsCofiltered (Over X) := hC.isCofiltered_over X
  obtain ⟨W, g₁, g₂, -⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk f₁) (Over.mk f₂)
  refine ⟨W.left, g₁.left, g₂.left, ?_⟩
  have h₁ := Over.w g₁
  have h₂ := Over.w g₂
  dsimp at h₁ h₂
  rw [h₁, h₂]

/-- Every morphism in a well-cofiltered category is a monomorphism. -/
lemma IsWellCofiltered.mono (hC : IsWellCofiltered C) ⦃Y X : C⦄ (u : Y ⟶ X) : Mono u :=
  hC.isRelativelyThin.mono u

/-- Any relatively thin category satisfying `HasCommonRoof` is well-cofiltered. -/
lemma isWellCofiltered_of_isRelativelyThin_of_hasCommonRoof
    (hthin : IsRelativelyThin C) (hroof : HasCommonRoof C) :
    IsWellCofiltered C := by
  refine ⟨hthin, fun X ↦ ?_⟩
  have : Quiver.IsThin (Over X) := hthin X
  have : Nonempty (Over X) := nonempty_over X
  refine isCofiltered_of_isThin_of_cone_objs (fun U₁ U₂ ↦ ?_)
  obtain ⟨W, g₁, g₂, hg⟩ := hroof U₁.hom U₂.hom
  exact ⟨Over.mk (g₁ ≫ U₁.hom), ⟨Over.homMk g₁ rfl⟩, ⟨Over.homMk g₂ hg.symm⟩⟩

/-- A category $\mathcal{C}$ is well-cofiltered if and only if it is relatively thin and satisfies
`HasCommonRoof`. -/
theorem isWellCofiltered_iff_hasCommonRoof :
    IsWellCofiltered C ↔ IsRelativelyThin C ∧ HasCommonRoof C :=
  ⟨fun hC ↦ ⟨hC.isRelativelyThin, hC.hasCommonRoof⟩,
    fun ⟨hthin, hroof⟩ ↦ isWellCofiltered_of_isRelativelyThin_of_hasCommonRoof hthin hroof⟩

/-- Right-cancellation and common-roof characterization of `IsWellCofiltered`. -/
theorem isWellCofiltered_iff_cancel_right_and_hasCommonRoof :
    IsWellCofiltered C ↔
      (∀ ⦃W Y X : C⦄ (u : Y ⟶ X) (w₁ w₂ : W ⟶ Y), w₁ ≫ u = w₂ ≫ u → w₁ = w₂) ∧
      HasCommonRoof C := by
  rw [isWellCofiltered_iff_hasCommonRoof, isRelativelyThin_iff_cancel_right]

variable (C) in
/-- Every category in which all morphisms are invertible (`IsGroupoid`) is well-cofiltered. -/
theorem isWellCofiltered_of_isGroupoid [IsGroupoid C] : IsWellCofiltered C :=
  isWellCofiltered_of_isRelativelyThin_of_hasCommonRoof
    (isRelativelyThin_of_isGroupoid C) (hasCommonRoof_of_isGroupoid C)

/-- Well-cofilteredness transfers across an equivalence of categories. -/
theorem IsWellCofiltered.of_equivalence (e : C ≌ D) (hC : IsWellCofiltered C) :
    IsWellCofiltered D :=
  isWellCofiltered_of_isRelativelyThin_of_hasCommonRoof
    (hC.isRelativelyThin.of_equivalence e) (hC.hasCommonRoof.of_equivalence e)

/-- Well-cofilteredness is invariant under equivalence of categories. -/
theorem isWellCofiltered_iff_of_equivalence (e : C ≌ D) :
    IsWellCofiltered C ↔ IsWellCofiltered D :=
  ⟨IsWellCofiltered.of_equivalence e, IsWellCofiltered.of_equivalence e.symm⟩

/-- Every slice category `Over X` of a well-cofiltered category is well-cofiltered. -/
instance instIsWellCofilteredOver [hC : IsWellCofiltered C] (X : C) : IsWellCofiltered (Over X) :=
  isWellCofiltered_of_isRelativelyThin_of_hasCommonRoof
    (hC.isRelativelyThin.over X) hasCommonRoof_of_isCofilteredOrEmpty

variable (C) in
/-- A category $\mathcal{C}$ is well-filtered if it is relatively cothin and for every object
$X \in \mathrm{Ob}(\mathcal{C})$, the coslice category $\mathrm{Under}(X)$ is filtered. -/
class IsWellFiltered : Prop where
  /-- Every coslice category $\mathrm{Under}(X)$ is thin. -/
  isRelativelyCothin : IsRelativelyCothin C
  /-- Every coslice category $\mathrm{Under}(X)$ is filtered. -/
  isFiltered_under : ∀ X : C, IsFiltered (Under X)

/-- Every coslice category `Under X` of a well-filtered category is thin. -/
instance instIsThinUnderOfIsWellFiltered [h : IsWellFiltered C] (X : C) :
    Quiver.IsThin (Under X) :=
  h.isRelativelyCothin X

/-- Every coslice category `Under X` of a well-filtered category is filtered. -/
instance instIsFilteredUnderOfIsWellFiltered [h : IsWellFiltered C] (X : C) :
    IsFiltered (Under X) :=
  h.isFiltered_under X

/-- Unfolding characterization of `IsWellFiltered`. -/
@[grind =]
lemma isWellFiltered_iff :
    IsWellFiltered C ↔ IsRelativelyCothin C ∧ ∀ X : C, IsFiltered (Under X) :=
  ⟨fun h ↦ ⟨h.isRelativelyCothin, h.isFiltered_under⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every well-filtered category $\mathcal{C}$ satisfies `HasCommonSpan`. -/
lemma IsWellFiltered.hasCommonSpan (hC : IsWellFiltered C) : HasCommonSpan C := by
  intro X Y₁ Y₂ f₁ f₂
  have : IsFiltered (Under X) := hC.isFiltered_under X
  obtain ⟨Z, g₁, g₂, -⟩ := IsFilteredOrEmpty.cocone_objs (Under.mk f₁) (Under.mk f₂)
  refine ⟨Z.right, g₁.right, g₂.right, ?_⟩
  have h₁ := Under.w g₁
  have h₂ := Under.w g₂
  dsimp at h₁ h₂
  rw [h₁, h₂]

/-- Every morphism in a well-filtered category is an epimorphism. -/
lemma IsWellFiltered.epi (hC : IsWellFiltered C) ⦃X Y : C⦄ (u : X ⟶ Y) : Epi u :=
  hC.isRelativelyCothin.epi u

/-- Any relatively cothin category satisfying `HasCommonSpan` is well-filtered. -/
lemma isWellFiltered_of_isRelativelyCothin_of_hasCommonSpan
    (hcothin : IsRelativelyCothin C) (hspan : HasCommonSpan C) :
    IsWellFiltered C := by
  refine ⟨hcothin, fun X ↦ ?_⟩
  have : Quiver.IsThin (Under X) := hcothin X
  have : Nonempty (Under X) := nonempty_under X
  refine isFiltered_of_isThin_of_cocone_objs (fun U₁ U₂ ↦ ?_)
  obtain ⟨Z, g₁, g₂, hg⟩ := hspan U₁.hom U₂.hom
  exact ⟨Under.mk (U₁.hom ≫ g₁), ⟨Under.homMk g₁ rfl⟩, ⟨Under.homMk g₂ hg.symm⟩⟩

/-- A category $\mathcal{C}$ is well-filtered if and only if it is relatively cothin and satisfies
`HasCommonSpan`. -/
theorem isWellFiltered_iff_hasCommonSpan :
    IsWellFiltered C ↔ IsRelativelyCothin C ∧ HasCommonSpan C :=
  ⟨fun hC ↦ ⟨hC.isRelativelyCothin, hC.hasCommonSpan⟩,
    fun ⟨hcothin, hspan⟩ ↦ isWellFiltered_of_isRelativelyCothin_of_hasCommonSpan hcothin hspan⟩

/-- Left-cancellation and common-span characterization of `IsWellFiltered`. -/
theorem isWellFiltered_iff_cancel_left_and_hasCommonSpan :
    IsWellFiltered C ↔
      (∀ ⦃X Y Z : C⦄ (u : X ⟶ Y) (w₁ w₂ : Y ⟶ Z), u ≫ w₁ = u ≫ w₂ → w₁ = w₂) ∧
      HasCommonSpan C := by
  rw [isWellFiltered_iff_hasCommonSpan, isRelativelyCothin_iff_cancel_left]

variable (C) in
/-- Every category in which all morphisms are invertible (`IsGroupoid`) is well-filtered. -/
theorem isWellFiltered_of_isGroupoid [IsGroupoid C] : IsWellFiltered C :=
  isWellFiltered_of_isRelativelyCothin_of_hasCommonSpan
    (isRelativelyCothin_of_isGroupoid C) (hasCommonSpan_of_isGroupoid C)

/-- Well-filteredness transfers across an equivalence of categories. -/
theorem IsWellFiltered.of_equivalence (e : C ≌ D) (hC : IsWellFiltered C) : IsWellFiltered D :=
  isWellFiltered_of_isRelativelyCothin_of_hasCommonSpan
    (hC.isRelativelyCothin.of_equivalence e) (hC.hasCommonSpan.of_equivalence e)

/-- Well-filteredness is invariant under equivalence of categories. -/
theorem isWellFiltered_iff_of_equivalence (e : C ≌ D) : IsWellFiltered C ↔ IsWellFiltered D :=
  ⟨IsWellFiltered.of_equivalence e, IsWellFiltered.of_equivalence e.symm⟩

/-- Every coslice category `Under X` of a well-filtered category is well-filtered. -/
instance instIsWellFilteredUnder [hC : IsWellFiltered C] (X : C) : IsWellFiltered (Under X) :=
  isWellFiltered_of_isRelativelyCothin_of_hasCommonSpan
    (hC.isRelativelyCothin.under X) hasCommonSpan_of_isFilteredOrEmpty

/-- The opposite of a well-cofiltered category is well-filtered. -/
instance instIsWellFilteredOp [hC : IsWellCofiltered C] : IsWellFiltered Cᵒᵖ :=
  isWellFiltered_of_isRelativelyCothin_of_hasCommonSpan
    (isRelativelyCothin_op_iff.mpr hC.isRelativelyThin)
    (hasCommonSpan_op_iff.mpr hC.hasCommonRoof)

/-- The opposite of a well-filtered category is well-cofiltered. -/
instance instIsWellCofilteredOp [hC : IsWellFiltered C] : IsWellCofiltered Cᵒᵖ :=
  isWellCofiltered_of_isRelativelyThin_of_hasCommonRoof
    (isRelativelyThin_op_iff.mpr hC.isRelativelyCothin)
    (hasCommonRoof_op_iff.mpr hC.hasCommonSpan)

/-- The opposite category $\mathcal{C}^{\mathrm{op}}$ is well-filtered if and only if
$\mathcal{C}$ is well-cofiltered. -/
theorem isWellFiltered_op_iff_isWellCofiltered : IsWellFiltered Cᵒᵖ ↔ IsWellCofiltered C := by
  rw [isWellFiltered_iff_hasCommonSpan, isWellCofiltered_iff_hasCommonRoof,
    isRelativelyCothin_op_iff, hasCommonSpan_op_iff]

/-- The opposite category $\mathcal{C}^{\mathrm{op}}$ is well-cofiltered if and only if
$\mathcal{C}$ is well-filtered. -/
theorem isWellCofiltered_op_iff_isWellFiltered : IsWellCofiltered Cᵒᵖ ↔ IsWellFiltered C := by
  rw [isWellCofiltered_iff_hasCommonRoof, isWellFiltered_iff_hasCommonSpan,
    isRelativelyThin_op_iff, hasCommonRoof_op_iff]

end WellCofilteredAndWellFiltered

section ConcreteModelsAndWitnesses

/-- The natural numbers $\mathbb{N}$ viewed as a preorder category form a relatively thin
category. -/
lemma isRelativelyThin_nat : IsRelativelyThin ℕ := isRelativelyThin_of_isThin ℕ

/-- Any two morphisms $f_1 : Y_1 \to X$ and $f_2 : Y_2 \to X$ in the preorder category $\mathbb{N}$
admit $\min(Y_1, Y_2)$ as a common roof. -/
lemma hasCommonRoof_nat : HasCommonRoof ℕ := fun _ Y₁ Y₂ _ _ ↦
    ⟨min Y₁ Y₂, homOfLE (min_le_left Y₁ Y₂), homOfLE (min_le_right Y₁ Y₂),
      Subsingleton.elim _ _⟩

/-- The natural numbers $\mathbb{N}$ viewed as a preorder category form a well-cofiltered
category. -/
instance instIsWellCofilteredNat : IsWellCofiltered ℕ :=
  isWellCofiltered_of_isRelativelyThin_of_hasCommonRoof isRelativelyThin_nat hasCommonRoof_nat

/-- Theorem witness that the preorder category $\mathbb{N}$ is well-cofiltered. -/
theorem isWellCofiltered_nat : IsWellCofiltered ℕ := inferInstance

/-- The natural numbers $\mathbb{N}$ viewed as a preorder category form a relatively cothin
category. -/
lemma isRelativelyCothin_nat : IsRelativelyCothin ℕ := isRelativelyCothin_of_isThin ℕ

/-- Any two morphisms $f_1 : X \to Y_1$ and $f_2 : X \to Y_2$ in the preorder category $\mathbb{N}$
admit $\max(Y_1, Y_2)$ as a common span. -/
lemma hasCommonSpan_nat : HasCommonSpan ℕ := fun _ Y₁ Y₂ _ _ ↦
    ⟨max Y₁ Y₂, homOfLE (le_max_left Y₁ Y₂), homOfLE (le_max_right Y₁ Y₂),
      Subsingleton.elim _ _⟩

/-- The natural numbers $\mathbb{N}$ viewed as a preorder category form a well-filtered category. -/
instance instIsWellFilteredNat : IsWellFiltered ℕ :=
  isWellFiltered_of_isRelativelyCothin_of_hasCommonSpan isRelativelyCothin_nat hasCommonSpan_nat

/-- Theorem witness that the preorder category $\mathbb{N}$ is well-filtered. -/
theorem isWellFiltered_nat : IsWellFiltered ℕ := inferInstance

/-- A concrete two-object category on $\mathrm{Bool}$ whose morphisms between any two objects are
all functions $\mathrm{Bool} \to \mathrm{Bool}$ under composition. -/
@[ext]
structure ParallelArrowCat where
  /-- The underlying Boolean object label. -/
  val : Bool

/-- `ParallelArrowCat` has two distinct objects $\langle\mathrm{false}\rangle$ and
$\langle\mathrm{true}\rangle$. -/
scoped instance instNontrivialParallelArrowCat : Nontrivial ParallelArrowCat :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ by injection h with h'; exact Bool.false_ne_true h'⟩⟩

/-- Category structure on `ParallelArrowCat` with $\mathrm{Hom}(X, Y) = (\mathrm{Bool} \to
\mathrm{Bool})$. -/
instance instCategoryParallelArrowCat : Category ParallelArrowCat where
  Hom _ _ := Bool → Bool
  id _ := id
  comp f g := g ∘ f

/-- `ParallelArrowCat` is not a thin category (`Quiver.IsThin`). -/
theorem not_isThin_parallelArrowCat : ¬ Quiver.IsThin ParallelArrowCat := by
  intro h
  have : Subsingleton (ParallelArrowCat.mk false ⟶ ParallelArrowCat.mk true) := h _ _
  have hne : (fun _ : Bool ↦ false) ≠ (fun _ : Bool ↦ true) :=
    fun heq ↦ Bool.false_ne_true (congrFun heq false)
  exact hne (Subsingleton.elim (α := ParallelArrowCat.mk false ⟶ ParallelArrowCat.mk true) _ _)

/-- `ParallelArrowCat` is not relatively thin, because postcomposition with the constant map
$\mathrm{false}$ identifies distinct constant maps. -/
theorem not_isRelativelyThin_parallelArrowCat : ¬ IsRelativelyThin ParallelArrowCat := by
  intro h
  have hcancel := h.cancel_right
    (W := ⟨false⟩) (Y := ⟨false⟩) (X := ⟨true⟩)
    (fun _ : Bool ↦ false) (fun _ : Bool ↦ false) (fun _ : Bool ↦ true) rfl
  exact Bool.false_ne_true (congrFun hcancel false)

/-- `ParallelArrowCat` is not relatively cothin, because precomposition with the constant map
$\mathrm{false}$ identifies the identity map with the constant map $\mathrm{false}$. -/
theorem not_isRelativelyCothin_parallelArrowCat : ¬ IsRelativelyCothin ParallelArrowCat := by
  intro h
  have hcancel := h.cancel_left
    (X := ⟨false⟩) (Y := ⟨true⟩) (Z := ⟨true⟩)
    (fun _ : Bool ↦ false) (id : Bool → Bool) (fun _ : Bool ↦ false) rfl
  exact Bool.false_ne_true (congrFun hcancel true).symm

/-- `ParallelArrowCat` is not a groupoid (`IsGroupoid`). -/
theorem not_isGroupoid_parallelArrowCat : ¬ IsGroupoid ParallelArrowCat := by
  intro
  exact not_isRelativelyThin_parallelArrowCat (isRelativelyThin_of_isGroupoid ParallelArrowCat)

/-- `ParallelArrowCat` is not well-cofiltered. -/
theorem not_isWellCofiltered_parallelArrowCat : ¬ IsWellCofiltered ParallelArrowCat :=
  fun h ↦ not_isRelativelyThin_parallelArrowCat h.isRelativelyThin

/-- `ParallelArrowCat` is not well-filtered. -/
theorem not_isWellFiltered_parallelArrowCat : ¬ IsWellFiltered ParallelArrowCat :=
  fun h ↦ not_isRelativelyCothin_parallelArrowCat h.isRelativelyCothin

/-- A three-element cospan poset $\{0, 1, 2\}$ in which $0 \le 2$ and $1 \le 2$ while $0$ and $1$
have no common lower bound. -/
@[ext]
structure CospanPoset where
  /-- The underlying element of $\mathrm{Fin}\, 3$. -/
  val : Fin 3

/-- Kernel-reducible decidable equality on `CospanPoset`. -/
@[expose, instance_reducible]
def instDecidableEqCospanPoset : DecidableEq CospanPoset :=
  fun a b ↦ decidable_of_iff (a.val = b.val) CospanPoset.ext_iff.symm

attribute [instance] instDecidableEqCospanPoset

/-- `CospanPoset` is nontrivial since $\langle 0 \rangle \ne \langle 1 \rangle$. -/
scoped instance instNontrivialCospanPoset : Nontrivial CospanPoset := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Preorder structure on `CospanPoset` with $a \le b \iff a = b \vee b = \langle 2 \rangle$. -/
instance instPreorderCospanPoset : Preorder CospanPoset where
  le a b := a = b ∨ b.val = 2
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hb
    · exact hbc
    · rcases hbc with rfl | hc
      · exact Or.inr hb
      · exact Or.inr hc

/-- `CospanPoset` is thin and relatively thin. -/
lemma isRelativelyThin_cospanPoset : IsRelativelyThin CospanPoset :=
  isRelativelyThin_of_isThin CospanPoset

/-- `CospanPoset` does not satisfy `HasCommonRoof`, because
$\langle 0 \rangle \to \langle 2 \rangle$ and $\langle 1 \rangle \to \langle 2 \rangle$ have no
common lower bound. -/
theorem not_hasCommonRoof_cospanPoset : ¬ HasCommonRoof CospanPoset := by
  intro h
  have f₁ : (⟨0⟩ : CospanPoset) ⟶ ⟨2⟩ := homOfLE (Or.inr rfl)
  have f₂ : (⟨1⟩ : CospanPoset) ⟶ ⟨2⟩ := homOfLE (Or.inr rfl)
  obtain ⟨W, g₁, g₂, -⟩ := h f₁ f₂
  have h₁ : W = ⟨0⟩ ∨ (⟨0⟩ : CospanPoset).val = 2 := leOfHom g₁
  have h₂ : W = ⟨1⟩ ∨ (⟨1⟩ : CospanPoset).val = 2 := leOfHom g₂
  rcases h₁ with rfl | h₁
  · rcases h₂ with h₂ | h₂ <;> revert h₂ <;> decide
  · revert h₁; decide

/-- `CospanPoset` is relatively thin but not well-cofiltered. -/
theorem not_isWellCofiltered_cospanPoset : ¬ IsWellCofiltered CospanPoset :=
  fun h ↦ not_hasCommonRoof_cospanPoset h.hasCommonRoof

/-- The opposite category `CospanPosetᵒᵖ` is relatively cothin. -/
lemma isRelativelyCothin_cospanPoset_op : IsRelativelyCothin CospanPosetᵒᵖ :=
  isRelativelyCothin_op_iff.mpr isRelativelyThin_cospanPoset

/-- `CospanPosetᵒᵖ` does not satisfy `HasCommonSpan`. -/
theorem not_hasCommonSpan_cospanPoset_op : ¬ HasCommonSpan CospanPosetᵒᵖ :=
  mt hasCommonSpan_op_iff.mp not_hasCommonRoof_cospanPoset

/-- `CospanPosetᵒᵖ` is relatively cothin but not well-filtered. -/
theorem not_isWellFiltered_cospanPoset_op : ¬ IsWellFiltered CospanPosetᵒᵖ :=
  fun h ↦ not_hasCommonSpan_cospanPoset_op h.hasCommonSpan

/-- A concrete two-object connected groupoid on $\mathrm{Bool}$ whose morphisms between any two
objects form the additive group $\mathbb{Z}/2\mathbb{Z}$. -/
@[ext]
structure TwoObjZModTwoGroupoid where
  /-- The underlying Boolean object label. -/
  val : Bool

/-- `TwoObjZModTwoGroupoid` has two distinct objects $\langle\mathrm{false}\rangle$ and
$\langle\mathrm{true}\rangle$. -/
scoped instance instNontrivialTwoObjZModTwoGroupoid : Nontrivial TwoObjZModTwoGroupoid :=
  ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ by injection h with h'; exact Bool.false_ne_true h'⟩⟩

/-- Groupoid structure on `TwoObjZModTwoGroupoid` with $\mathrm{Hom}(X, Y) = \mathbb{Z}/2\mathbb{Z}$
under addition. -/
instance instGroupoidTwoObjZModTwoGroupoid : Groupoid TwoObjZModTwoGroupoid where
  Hom _ _ := ZMod 2
  id _ := 0
  comp f g := f + g
  id_comp := zero_add
  comp_id := add_zero
  assoc := add_assoc
  inv f := -f
  inv_comp := neg_add_cancel
  comp_inv := add_neg_cancel

/-- `TwoObjZModTwoGroupoid` is well-cofiltered. -/
instance instIsWellCofilteredTwoObjZModTwoGroupoid : IsWellCofiltered TwoObjZModTwoGroupoid :=
  isWellCofiltered_of_isGroupoid TwoObjZModTwoGroupoid

/-- `TwoObjZModTwoGroupoid` is well-filtered. -/
instance instIsWellFilteredTwoObjZModTwoGroupoid : IsWellFiltered TwoObjZModTwoGroupoid :=
  isWellFiltered_of_isGroupoid TwoObjZModTwoGroupoid

/-- `TwoObjZModTwoGroupoid` is not a thin category (`Quiver.IsThin`), strictly separating
`IsRelativelyThin` and `IsWellCofiltered` (as well as `IsRelativelyCothin` and `IsWellFiltered`)
from `Quiver.IsThin` on a nontrivial carrier. -/
theorem not_isThin_twoObjZModTwoGroupoid : ¬ Quiver.IsThin TwoObjZModTwoGroupoid := by
  intro h
  have : Subsingleton (TwoObjZModTwoGroupoid.mk false ⟶ TwoObjZModTwoGroupoid.mk true) := h _ _
  have hne : (0 : ZMod 2) ≠ (1 : ZMod 2) := by decide
  exact hne
    (Subsingleton.elim (α := TwoObjZModTwoGroupoid.mk false ⟶ TwoObjZModTwoGroupoid.mk true)
      (0 : ZMod 2) (1 : ZMod 2))

end ConcreteModelsAndWitnesses

end PaperLib.CategoryTheory
