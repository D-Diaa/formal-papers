/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialCategory.Homotopy.Basic

import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Simplicial Tensors, Cotensors, and Cylinder–Path Duality

In a simplicial category `C`, currying enriched composition along `η : K ⟶ sHom X T` or braided
composition along `ε : K ⟶ sHom P Y` defines `tensorComparison` and `cotensorComparison`, whose
invertibility for all `Z : C` characterizes simplicial tensors (`IsSimplicialTensor`,
`HasSimplicialTensors`) and simplicial cotensors (`IsSimplicialCotensor`,
`HasSimplicialCotensors`). Evaluating on `0`-simplices yields ordinary universal bijections,
uniqueness up to canonical isomorphism, unit and associativity coherences, and concrete instances
on `SSet`. Chosen tensors and cotensors assemble into `tensorBifunctor` and `cotensorBifunctor`
with two-variable adjunctions, and specializing `K = Δ[1]` characterizes edges of `sHom X Y` and
elementary simplicial homotopies via cylinder and path objects.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.SimplicialCategory.tensorComparison`,
  `PaperLib.CategoryTheory.SimplicialCategory.cotensorComparison`: enriched tensor and cotensor
  comparison morphisms.
- `PaperLib.CategoryTheory.SimplicialCategory.IsSimplicialTensor`,
  `PaperLib.CategoryTheory.SimplicialCategory.IsSimplicialCotensor`,
  `PaperLib.CategoryTheory.SimplicialCategory.HasSimplicialTensors`,
  `PaperLib.CategoryTheory.SimplicialCategory.HasSimplicialCotensors`: universal predicates and
  existence classes for simplicial tensors and cotensors.
- `PaperLib.CategoryTheory.SimplicialCategory.tensorObj`,
  `PaperLib.CategoryTheory.SimplicialCategory.tensorUnit`,
  `PaperLib.CategoryTheory.SimplicialCategory.cotensorObj`,
  `PaperLib.CategoryTheory.SimplicialCategory.cotensorCounit`: chosen simplicial tensor and
  cotensor objects and structure morphisms.
- `PaperLib.CategoryTheory.SimplicialCategory.tensorBifunctor`,
  `PaperLib.CategoryTheory.SimplicialCategory.tensorLeftAdj`,
  `PaperLib.CategoryTheory.SimplicialCategory.cotensorBifunctor`,
  `PaperLib.CategoryTheory.SimplicialCategory.cotensorRightOpAdj`,
  `PaperLib.CategoryTheory.SimplicialCategory.tensorCotensorSHomIso`,
  `PaperLib.CategoryTheory.SimplicialCategory.tensorCotensorAdj`: tensor and cotensor bifunctors
  and two-variable adjunctions.
- `PaperLib.CategoryTheory.SimplicialCategory.cylinderInl`,
  `PaperLib.CategoryTheory.SimplicialCategory.cylinderInr`,
  `PaperLib.CategoryTheory.SimplicialCategory.cylinderEdgeEquiv`,
  `PaperLib.CategoryTheory.SimplicialCategory.cylinderHomotopyEquiv`,
  `PaperLib.CategoryTheory.SimplicialCategory.pathFst`,
  `PaperLib.CategoryTheory.SimplicialCategory.pathSnd`,
  `PaperLib.CategoryTheory.SimplicialCategory.pathEdgeEquiv`,
  `PaperLib.CategoryTheory.SimplicialCategory.pathHomotopyEquiv`: cylinder and path-object
  characterizations of elementary simplicial homotopies.
- `PaperLib.CategoryTheory.SimplicialCategory.DiscreteBoolCat`,
  `PaperLib.CategoryTheory.SimplicialCategory.DiscreteBoolSimplicial`: discrete two-object
  simplicial category with `Type v`-sized hom-sets.

## Main results

- `PaperLib.CategoryTheory.SimplicialCategory.IsSimplicialTensor.homEquiv`,
  `PaperLib.CategoryTheory.SimplicialCategory.IsSimplicialTensor.uniqueIso`,
  `PaperLib.CategoryTheory.SimplicialCategory.IsSimplicialCotensor.homEquiv`,
  `PaperLib.CategoryTheory.SimplicialCategory.IsSimplicialCotensor.uniqueIso`: ordinary hom-set
  bijections and uniqueness up to canonical isomorphism.
- `PaperLib.CategoryTheory.SimplicialCategory.tensorUnitIso`,
  `PaperLib.CategoryTheory.SimplicialCategory.cotensorUnitIso`,
  `PaperLib.CategoryTheory.SimplicialCategory.tensorAssocIso`,
  `PaperLib.CategoryTheory.SimplicialCategory.cotensorAssocIso`: unit and associativity
  isomorphisms for simplicial tensors and cotensors.
- `PaperLib.CategoryTheory.SimplicialCategory.instHasSimplicialTensorsSSet`,
  `PaperLib.CategoryTheory.SimplicialCategory.instHasSimplicialCotensorsSSet`: Cartesian products
  and internal homs exhibit tensors and cotensors in `SSet`.
- `PaperLib.CategoryTheory.SimplicialCategory.eHomWhiskerLeft_tensorCotensorSHomIso_hom`,
  `PaperLib.CategoryTheory.SimplicialCategory.eHomWhiskerRight_tensorCotensorSHomIso_hom`,
  `PaperLib.CategoryTheory.SimplicialCategory.tensorCotensorSHomIso_hom_naturality_sSet`,
  `PaperLib.CategoryTheory.SimplicialCategory.homEquiv'_tensorCotensorAdj_homEquiv`: enriched
  naturality and two-variable adjunction compatibility.
- `PaperLib.CategoryTheory.SimplicialCategory.not_hasSimplicialTensors_discreteBoolSimplicial`,
  `PaperLib.CategoryTheory.SimplicialCategory.not_hasSimplicialCotensors_discreteBoolSimplicial`:
  counterexamples showing `DiscreteBoolSimplicial` is neither tensored nor cotensored over `SSet`.

## References

* [D. G. Quillen, *Homotopical Algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43, Ch.
  II, §§1–2, MR223432.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009),
  Birkhäuser Verlag, Basel, Ch. II, §§2–3, doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7,
  MR2840650.

## Tags

simplicial category, tensor, cotensor, copower, power, cylinder object, path object
-/

public section

open CategoryTheory Category MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open CategoryTheory.SimplicialCategory
open scoped Simplicial

universe v u

namespace PaperLib.CategoryTheory.SimplicialCategory

/-! ### 1. Enriched Comparison Morphisms and Universal Predicates -/

section ComparisonAndDefs

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Enriched tensor comparison `sHom T Z ⟶ Fun(K, sHom X Z)` currying `(η ⊗ₘ 𝟙 _) ≫ sHomComp`. -/
noncomputable def tensorComparison {K : SSet.{v}} {X T : C} (η : K ⟶ sHom X T) (Z : C) :
    sHom T Z ⟶ (ihom K).obj (sHom X Z) :=
  MonoidalClosed.curry ((η ⊗ₘ 𝟙 _) ≫ sHomComp X T Z)

/-- Definitional curried formula for `tensorComparison η Z`. -/
lemma tensorComparison_def {K : SSet.{v}} {X T : C} (η : K ⟶ sHom X T) (Z : C) :
    tensorComparison η Z = MonoidalClosed.curry ((η ⊗ₘ 𝟙 (sHom T Z)) ≫ sHomComp X T Z) :=
  by rfl

/-- Uncurrying `tensorComparison η Z` recovers `(η ⊗ₘ 𝟙 (sHom T Z)) ≫ sHomComp X T Z`. -/
@[simp, reassoc, grind =]
lemma uncurry_tensorComparison {K : SSet.{v}} {X T : C} (η : K ⟶ sHom X T) (Z : C) :
    MonoidalClosed.uncurry (tensorComparison η Z) = (η ⊗ₘ 𝟙 (sHom T Z)) ≫ sHomComp X T Z :=
  MonoidalClosed.uncurry_curry _

/-- Enriched cotensor comparison `sHom Z P ⟶ Fun(K, sHom Z Y)` currying braided composition. -/
noncomputable def cotensorComparison {K : SSet.{v}} {P Y : C} (ε : K ⟶ sHom P Y) (Z : C) :
    sHom Z P ⟶ (ihom K).obj (sHom Z Y) :=
  MonoidalClosed.curry ((ε ⊗ₘ 𝟙 _) ≫ (β_ _ _).hom ≫ sHomComp Z P Y)

/-- Definitional curried formula for `cotensorComparison ε Z`. -/
lemma cotensorComparison_def {K : SSet.{v}} {P Y : C} (ε : K ⟶ sHom P Y) (Z : C) :
    cotensorComparison ε Z =
      MonoidalClosed.curry ((ε ⊗ₘ 𝟙 (sHom Z P)) ≫ (β_ _ _).hom ≫ sHomComp Z P Y) :=
  by rfl

/-- Uncurrying `cotensorComparison ε Z` recovers braided enriched composition along `ε`. -/
@[simp, reassoc, grind =]
lemma uncurry_cotensorComparison {K : SSet.{v}} {P Y : C} (ε : K ⟶ sHom P Y) (Z : C) :
    MonoidalClosed.uncurry (cotensorComparison ε Z) =
      (ε ⊗ₘ 𝟙 (sHom Z P)) ≫ (β_ _ _).hom ≫ sHomComp Z P Y :=
  MonoidalClosed.uncurry_curry _

private lemma yonedaEquiv_symm_homEquiv' {X Y : C} (f : X ⟶ Y) :
    SSet.yonedaEquiv.symm (homEquiv' X Y f) = toUnit Δ[0] ≫ eHomEquiv SSet.{v} f := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rcases SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{v})) with ⟨⟩
  rfl

private lemma whiskerLeft_toUnit_stdSimplexZero (K : SSet.{v}) :
    K ◁ toUnit (Δ[0] : SSet.{v}) = fst K Δ[0] ≫ (ρ_ K).inv :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (toUnit_unique _ _)

private lemma eHomWhiskerLeft_comp_sHomComp {X T T' Z : C} (u : T ⟶ T') :
    eHomWhiskerLeft SSet.{v} X u ▷ sHom T' Z ≫ sHomComp X T' Z =
      sHom X T ◁ eHomWhiskerRight SSet.{v} u Z ≫ sHomComp X T Z := by
  dsimp [eHomWhiskerLeft, eHomWhiskerRight]
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← e_assoc',
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  ext Δ ⟨x, y⟩
  rfl

/-- Evaluating `tensorComparison η Z` on `0`-simplices yields left whiskering
`η ≫ eHomWhiskerLeft`. -/
@[simp, grind =]
lemma ihomObj₀Equiv_tensorComparison_app_homEquiv' {K : SSet.{v}} {X T Z : C}
    (η : K ⟶ sHom X T) (u : T ⟶ Z) :
    SSet.ihomObj₀Equiv K (sHom X Z) ((tensorComparison η Z).app (op ⦋0⦌) (homEquiv' T Z u)) =
      η ≫ eHomWhiskerLeft SSet.{v} X u := by
  rw [← cancel_epi (fst K Δ[0]), SSet.fst_comp_ihomObj₀Equiv, SSet.ihomObjEquiv_apply,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left, uncurry_tensorComparison,
    yonedaEquiv_symm_homEquiv', MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_toUnit_stdSimplexZero, Category.assoc]
  congr 1

/-- Evaluating `cotensorComparison ε Z` on `0`-simplices yields right whiskering. -/
@[simp, grind =]
lemma ihomObj₀Equiv_cotensorComparison_app_homEquiv' {K : SSet.{v}} {P Y Z : C}
    (ε : K ⟶ sHom P Y) (v : Z ⟶ P) :
    SSet.ihomObj₀Equiv K (sHom Z Y) ((cotensorComparison ε Z).app (op ⦋0⦌) (homEquiv' Z P v)) =
      ε ≫ eHomWhiskerRight SSet.{v} v Y := by
  rw [← cancel_epi (fst K Δ[0]), SSet.fst_comp_ihomObj₀Equiv, SSet.ihomObjEquiv_apply,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left, uncurry_cotensorComparison,
    yonedaEquiv_symm_homEquiv', MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_toUnit_stdSimplexZero, Category.assoc]
  congr 1

/-- Naturality of `tensorComparison η` with respect to postcomposition `g : Z ⟶ Z'`. -/
@[reassoc]
lemma eHomWhiskerLeft_tensorComparison {K : SSet.{v}} {X T Z Z' : C}
    (η : K ⟶ sHom X T) (g : Z ⟶ Z') :
    eHomWhiskerLeft SSet.{v} T g ≫ tensorComparison η Z' =
      tensorComparison η Z ≫ (ihom K).map (eHomWhiskerLeft SSet.{v} X g) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_tensorComparison,
    MonoidalClosed.uncurry_natural_right, uncurry_tensorComparison, tensorHom_id, tensorHom_id,
    whisker_exchange_assoc, ← eComp_eHomWhiskerLeft]
  simp only [Category.assoc]

/-- Naturality of `cotensorComparison ε` with respect to precomposition `f : Z' ⟶ Z`. -/
@[reassoc]
lemma eHomWhiskerRight_cotensorComparison {K : SSet.{v}} {P Y Z Z' : C}
    (ε : K ⟶ sHom P Y) (f : Z' ⟶ Z) :
    eHomWhiskerRight SSet.{v} f P ≫ cotensorComparison ε Z' =
      cotensorComparison ε Z ≫ (ihom K).map (eHomWhiskerRight SSet.{v} f Y) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_cotensorComparison,
    MonoidalClosed.uncurry_natural_right, uncurry_cotensorComparison, tensorHom_id, tensorHom_id,
    whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← eComp_eHomWhiskerRight]
  simp only [Category.assoc]

private lemma tensorComparison_precomp {K' K : SSet.{v}} {X T : C} (φ : K' ⟶ K)
    (η : K ⟶ sHom X T) (Z : C) :
    tensorComparison (φ ≫ η) Z = tensorComparison η Z ≫ (MonoidalClosed.pre φ).app (sHom X Z) :=
  MonoidalClosed.uncurry_injective <| by
    rw [uncurry_tensorComparison, MonoidalClosed.uncurry_pre_app, uncurry_tensorComparison,
      tensorHom_id, tensorHom_id, comp_whiskerRight_assoc]

private lemma cotensorComparison_precomp {K' K : SSet.{v}} {P Y : C} (φ : K' ⟶ K)
    (ε : K ⟶ sHom P Y) (Z : C) :
    cotensorComparison (φ ≫ ε) Z =
      cotensorComparison ε Z ≫ (MonoidalClosed.pre φ).app (sHom Z Y) :=
  MonoidalClosed.uncurry_injective <| by
    rw [uncurry_cotensorComparison, MonoidalClosed.uncurry_pre_app, uncurry_cotensorComparison,
      tensorHom_id, tensorHom_id, comp_whiskerRight_assoc]

private lemma tensorComparison_eHomWhiskerLeft {K : SSet.{v}} {X T T' : C}
    (η : K ⟶ sHom X T) (u : T ⟶ T') (Z : C) :
    tensorComparison (η ≫ eHomWhiskerLeft SSet.{v} X u) Z =
      eHomWhiskerRight SSet.{v} u Z ≫ tensorComparison η Z :=
  MonoidalClosed.uncurry_injective <| by
    rw [uncurry_tensorComparison, MonoidalClosed.uncurry_natural_left, uncurry_tensorComparison,
      tensorHom_id, tensorHom_id, comp_whiskerRight_assoc, eHomWhiskerLeft_comp_sHomComp,
      whisker_exchange_assoc]

private lemma tensorComparison_eHomWhiskerRight {K : SSet.{v}} {X' X T : C}
    (f : X' ⟶ X) (η : K ⟶ sHom X T) (Z : C) :
    tensorComparison (η ≫ eHomWhiskerRight SSet.{v} f T) Z =
      tensorComparison η Z ≫ (ihom K).map (eHomWhiskerRight SSet.{v} f Z) :=
  MonoidalClosed.uncurry_injective <| by
    rw [uncurry_tensorComparison, MonoidalClosed.uncurry_natural_right, uncurry_tensorComparison,
      tensorHom_id, tensorHom_id, comp_whiskerRight_assoc, ← eComp_eHomWhiskerRight]
    simp only [Category.assoc]

private lemma cotensorComparison_eHomWhiskerRight {K : SSet.{v}} {P' P Y : C}
    (v : P' ⟶ P) (ε : K ⟶ sHom P Y) (Z : C) :
    cotensorComparison (ε ≫ eHomWhiskerRight SSet.{v} v Y) Z =
      eHomWhiskerLeft SSet.{v} Z v ≫ cotensorComparison ε Z :=
  MonoidalClosed.uncurry_injective <| by
    rw [uncurry_cotensorComparison, MonoidalClosed.uncurry_natural_left, uncurry_cotensorComparison,
      tensorHom_id, tensorHom_id, comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left_assoc, ← eHomWhiskerLeft_comp_sHomComp,
      ← BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc]

private lemma cotensorComparison_eHomWhiskerLeft {K : SSet.{v}} {P Y Y' : C}
    (ε : K ⟶ sHom P Y) (g : Y ⟶ Y') (Z : C) :
    cotensorComparison (ε ≫ eHomWhiskerLeft SSet.{v} P g) Z =
      cotensorComparison ε Z ≫ (ihom K).map (eHomWhiskerLeft SSet.{v} Z g) :=
  MonoidalClosed.uncurry_injective <| by
    rw [uncurry_cotensorComparison, MonoidalClosed.uncurry_natural_right,
      uncurry_cotensorComparison, tensorHom_id, tensorHom_id, comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left_assoc, ← eComp_eHomWhiskerLeft]
    simp only [Category.assoc]

/-- Enriched universal property exhibiting `(T, η)` as a simplicial tensor (copower) `K ⊗ X`. -/
class IsSimplicialTensor {K : SSet.{v}} {X T : C} (η : K ⟶ sHom X T) : Prop where
  /-- Every enriched tensor comparison morphism is an isomorphism in `SSet`. -/
  isIso_tensorComparison (Z : C) : IsIso (tensorComparison η Z)

attribute [instance] IsSimplicialTensor.isIso_tensorComparison

/-- Characterization of `IsSimplicialTensor η` via invertibility of `tensorComparison η Z`. -/
lemma isSimplicialTensor_iff {K : SSet.{v}} {X T : C} (η : K ⟶ sHom X T) :
    IsSimplicialTensor η ↔ ∀ Z : C, IsIso (tensorComparison η Z) :=
  ⟨fun h ↦ h.isIso_tensorComparison, fun h ↦ ⟨h⟩⟩

/-- Enriched universal property exhibiting `(P, ε)` as a simplicial cotensor (power) `Y^K`. -/
class IsSimplicialCotensor {K : SSet.{v}} {P Y : C} (ε : K ⟶ sHom P Y) : Prop where
  /-- Every enriched cotensor comparison morphism is an isomorphism in `SSet`. -/
  isIso_cotensorComparison (Z : C) : IsIso (cotensorComparison ε Z)

attribute [instance] IsSimplicialCotensor.isIso_cotensorComparison

/-- Characterization of `IsSimplicialCotensor ε` via invertibility of `cotensorComparison ε Z`. -/
lemma isSimplicialCotensor_iff {K : SSet.{v}} {P Y : C} (ε : K ⟶ sHom P Y) :
    IsSimplicialCotensor ε ↔ ∀ Z : C, IsIso (cotensorComparison ε Z) :=
  ⟨fun h ↦ h.isIso_cotensorComparison, fun h ↦ ⟨h⟩⟩

variable (C) in
/-- A simplicial category `C` is tensored over `SSet` if every `(K, X)` admits a tensor. -/
class HasSimplicialTensors : Prop where
  /-- Existence of a simplicial tensor for each `K : SSet` and `X : C`. -/
  exists_simplicialTensor (K : SSet.{v}) (X : C) :
    ∃ (T : C) (η : K ⟶ sHom X T), IsSimplicialTensor η

variable (C) in
/-- Characterization of `HasSimplicialTensors C` as existence of tensors for all `K` and `X`. -/
lemma hasSimplicialTensors_iff : HasSimplicialTensors C ↔
    ∀ (K : SSet.{v}) (X : C), ∃ (T : C) (η : K ⟶ sHom X T), IsSimplicialTensor η :=
  ⟨fun h ↦ h.exists_simplicialTensor, fun h ↦ ⟨h⟩⟩

/-- Chosen simplicial tensor object `K ⊗ X` in a tensored simplicial category `C`. -/
noncomputable def tensorObj [HasSimplicialTensors C] (K : SSet.{v}) (X : C) : C :=
  (HasSimplicialTensors.exists_simplicialTensor K X).choose

/-- Chosen simplicial tensor unit `η_{K,X} : K ⟶ sHom X (tensorObj K X)`. -/
noncomputable def tensorUnit [HasSimplicialTensors C] (K : SSet.{v}) (X : C) :
    K ⟶ sHom X (tensorObj K X) :=
  (HasSimplicialTensors.exists_simplicialTensor K X).choose_spec.choose

/-- `tensorUnit K X` exhibits `tensorObj K X` as a simplicial tensor of `X` by `K`. -/
instance instIsSimplicialTensorTensorUnit [HasSimplicialTensors C] (K : SSet.{v}) (X : C) :
    IsSimplicialTensor (tensorUnit K X) :=
  (HasSimplicialTensors.exists_simplicialTensor K X).choose_spec.choose_spec

variable (C) in
/-- A simplicial category `C` is cotensored over `SSet` if every `(K, Y)` admits a cotensor. -/
class HasSimplicialCotensors : Prop where
  /-- Existence of a simplicial cotensor for each `K : SSet` and `Y : C`. -/
  exists_simplicialCotensor (K : SSet.{v}) (Y : C) :
    ∃ (P : C) (ε : K ⟶ sHom P Y), IsSimplicialCotensor ε

variable (C) in
/-- Characterization of `HasSimplicialCotensors C` as existence of cotensors for all `K` and `Y`. -/
lemma hasSimplicialCotensors_iff : HasSimplicialCotensors C ↔
    ∀ (K : SSet.{v}) (Y : C), ∃ (P : C) (ε : K ⟶ sHom P Y), IsSimplicialCotensor ε :=
  ⟨fun h ↦ h.exists_simplicialCotensor, fun h ↦ ⟨h⟩⟩

/-- Chosen simplicial cotensor object `Y^K` in a cotensored simplicial category `C`. -/
noncomputable def cotensorObj [HasSimplicialCotensors C] (K : SSet.{v}) (Y : C) : C :=
  (HasSimplicialCotensors.exists_simplicialCotensor K Y).choose

/-- Chosen simplicial cotensor counit `ε_{K,Y} : K ⟶ sHom (cotensorObj K Y) Y`. -/
noncomputable def cotensorCounit [HasSimplicialCotensors C] (K : SSet.{v}) (Y : C) :
    K ⟶ sHom (cotensorObj K Y) Y :=
  (HasSimplicialCotensors.exists_simplicialCotensor K Y).choose_spec.choose

/-- `cotensorCounit K Y` exhibits `cotensorObj K Y` as a simplicial cotensor of `Y` by `K`. -/
instance instIsSimplicialCotensorCotensorCounit [HasSimplicialCotensors C]
    (K : SSet.{v}) (Y : C) : IsSimplicialCotensor (cotensorCounit K Y) :=
  (HasSimplicialCotensors.exists_simplicialCotensor K Y).choose_spec.choose_spec

end ComparisonAndDefs

/-! ### 2. Ordinary Universal Property, Uniqueness, Coherences, and `SSet` Instances -/

namespace IsSimplicialTensor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {K : SSet.{v}} {X T : C} (η : K ⟶ sHom X T) [IsSimplicialTensor η]

/-- Enriched mapping-space isomorphism `sHom T Z ≅ Fun(K, sHom X Z)` for a simplicial tensor. -/
noncomputable def sHomIso (Z : C) : sHom T Z ≅ (ihom K).obj (sHom X Z) :=
  asIso (tensorComparison η Z)

/-- Forward morphism of `IsSimplicialTensor.sHomIso η Z`. -/
@[simp, grind =]
lemma sHomIso_hom (Z : C) : (sHomIso η Z).hom = tensorComparison η Z := by rfl

/-- Right cancellation of `(sHomIso η Z).inv` with `tensorComparison η Z`. -/
@[reassoc (attr := simp), grind =]
lemma sHomIso_inv_comp_tensorComparison (Z : C) :
    (sHomIso η Z).inv ≫ tensorComparison η Z = 𝟙 ((ihom K).obj (sHom X Z)) :=
  (sHomIso η Z).inv_hom_id

/-- Ordinary hom-set bijection `(T ⟶ Z) ≃ (K ⟶ sHom X Z)` via `u ↦ η ≫ eHomWhiskerLeft SSet X u`. -/
noncomputable def homEquiv (Z : C) : (T ⟶ Z) ≃ (K ⟶ sHom X Z) where
  toFun u := η ≫ eHomWhiskerLeft SSet.{v} X u
  invFun φ := (homEquiv' T Z).symm
    ((sHomIso η Z).inv.app (op ⦋0⦌) ((SSet.ihomObj₀Equiv K (sHom X Z)).symm φ))
  left_inv u := (homEquiv' T Z).injective <| by
    dsimp only
    rw [Equiv.apply_symm_apply, ← ihomObj₀Equiv_tensorComparison_app_homEquiv',
      Equiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (sHomIso η Z).hom_inv_id (op ⦋0⦌)) _
  right_inv φ := by
    dsimp only
    rw [← ihomObj₀Equiv_tensorComparison_app_homEquiv', Equiv.apply_symm_apply]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sHomIso η Z).inv_hom_id (op ⦋0⦌))
      ((SSet.ihomObj₀Equiv K (sHom X Z)).symm φ)
    exact (congrArg (SSet.ihomObj₀Equiv K (sHom X Z)) h).trans (Equiv.apply_symm_apply _ φ)

/-- Forward evaluation formula for `IsSimplicialTensor.homEquiv η Z`. -/
@[simp, grind =]
lemma homEquiv_apply (Z : C) (u : T ⟶ Z) :
    homEquiv η Z u = η ≫ eHomWhiskerLeft SSet.{v} X u :=
  by rfl

/-- Inverse evaluation formula for `IsSimplicialTensor.homEquiv η Z`. -/
lemma homEquiv_symm_apply (Z : C) (φ : K ⟶ sHom X Z) : (homEquiv η Z).symm φ =
    (homEquiv' T Z).symm ((sHomIso η Z).inv.app (op ⦋0⦌) ((SSet.ihomObj₀Equiv K _).symm φ)) :=
  by rfl

/-- Postcomposing `η` with the left whiskering of `(homEquiv η Z).symm φ` recovers `φ`. -/
@[reassoc (attr := simp), grind =]
lemma unit_comp_eHomWhiskerLeft_homEquiv_symm {Z : C} (φ : K ⟶ sHom X Z) :
    η ≫ eHomWhiskerLeft SSet.{v} X ((homEquiv η Z).symm φ) = φ :=
  (homEquiv η Z).apply_symm_apply φ

/-- Applying `(homEquiv η Z).symm` to `η ≫ eHomWhiskerLeft SSet X u` recovers `u`. -/
@[simp, grind =]
lemma homEquiv_symm_comp_eHomWhiskerLeft {Z : C} (u : T ⟶ Z) :
    (homEquiv η Z).symm (η ≫ eHomWhiskerLeft SSet.{v} X u) = u :=
  (homEquiv η Z).symm_apply_apply u

/-- `homEquiv η T` sends `𝟙 T` to the tensor unit `η`. -/
@[grind =]
lemma homEquiv_id : homEquiv η T (𝟙 T) = η := by simp

/-- Equivalence between `(homEquiv η Z).symm φ = u` and `φ = η ≫ eHomWhiskerLeft SSet X u`. -/
lemma homEquiv_symm_eq_iff {Z : C} (φ : K ⟶ sHom X Z) (u : T ⟶ Z) :
    (homEquiv η Z).symm φ = u ↔ φ = η ≫ eHomWhiskerLeft SSet.{v} X u :=
  (homEquiv η Z).symm_apply_eq

/-- Naturality of `IsSimplicialTensor.homEquiv` with respect to postcomposition in `Z`. -/
@[grind =]
lemma homEquiv_comp {Z Z' : C} (u : T ⟶ Z) (g : Z ⟶ Z') :
    homEquiv η Z' (u ≫ g) = homEquiv η Z u ≫ eHomWhiskerLeft SSet.{v} X g := by
  simp [Category.assoc]

/-- Extensionality for morphisms out of a simplicial tensor `T`. -/
lemma hom_ext {Z : C} {u₁ u₂ : T ⟶ Z}
    (h : η ≫ eHomWhiskerLeft SSet.{v} X u₁ = η ≫ eHomWhiskerLeft SSet.{v} X u₂) : u₁ = u₂ :=
  (homEquiv η Z).injective h

/-- Precomposing a simplicial tensor unit `η` with an isomorphism in `SSet` yields a simplicial
tensor. -/
lemma of_sSetIso {K' : SSet.{v}} (α : K' ≅ K) : IsSimplicialTensor (α.hom ≫ η) :=
  ⟨fun Z ↦ by
    rw [tensorComparison_precomp]
    exact IsIso.comp_isIso' inferInstance
      ((MonoidalClosed.internalHom.mapIso α.op).app _).isIso_hom⟩

/-- Canonical isomorphism `T ≅ T'` between any two simplicial tensors of `X` by `K`. -/
noncomputable def uniqueIso {T' : C} (η' : K ⟶ sHom X T') [IsSimplicialTensor η'] : T ≅ T' where
  hom := (homEquiv η T').symm η'
  inv := (homEquiv η' T).symm η
  hom_inv_id := hom_ext η (by simp)
  inv_hom_id := hom_ext η' (by simp)

/-- Forward morphism of `IsSimplicialTensor.uniqueIso η η'`. -/
@[simp, grind =]
lemma uniqueIso_hom {T' : C} (η' : K ⟶ sHom X T') [IsSimplicialTensor η'] :
    (uniqueIso η η').hom = (homEquiv η T').symm η' :=
  by rfl

/-- Inverse morphism of `IsSimplicialTensor.uniqueIso η η'`. -/
@[simp, grind =]
lemma uniqueIso_inv {T' : C} (η' : K ⟶ sHom X T') [IsSimplicialTensor η'] :
    (uniqueIso η η').inv = (homEquiv η' T).symm η :=
  by rfl

/-- Uniqueness of the structure-compatible morphism between two simplicial tensors of `X` by `K`. -/
theorem uniqueIso_hom_unique {T' : C} (η' : K ⟶ sHom X T') [IsSimplicialTensor η']
    {u : T ⟶ T'} (hu : η ≫ eHomWhiskerLeft SSet.{v} X u = η') : u = (uniqueIso η η').hom :=
  hom_ext η (by simp [hu])

end IsSimplicialTensor

namespace IsSimplicialCotensor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {K : SSet.{v}} {P Y : C} (ε : K ⟶ sHom P Y) [IsSimplicialCotensor ε]

/-- Enriched mapping-space isomorphism `sHom Z P ≅ Fun(K, sHom Z Y)` for a simplicial cotensor. -/
noncomputable def sHomIso (Z : C) : sHom Z P ≅ (ihom K).obj (sHom Z Y) :=
  asIso (cotensorComparison ε Z)

/-- Forward morphism of `IsSimplicialCotensor.sHomIso ε Z`. -/
@[simp, grind =]
lemma sHomIso_hom (Z : C) : (sHomIso ε Z).hom = cotensorComparison ε Z := by rfl

/-- Right cancellation of `(sHomIso ε Z).inv` with `cotensorComparison ε Z`. -/
@[reassoc (attr := simp), grind =]
lemma sHomIso_inv_comp_cotensorComparison (Z : C) :
    (sHomIso ε Z).inv ≫ cotensorComparison ε Z = 𝟙 ((ihom K).obj (sHom Z Y)) :=
  (sHomIso ε Z).inv_hom_id

/-- Ordinary bijection `(Z ⟶ P) ≃ (K ⟶ sHom Z Y)` sending `v ↦ ε ≫ eHomWhiskerRight SSet v Y`. -/
noncomputable def homEquiv (Z : C) : (Z ⟶ P) ≃ (K ⟶ sHom Z Y) where
  toFun v := ε ≫ eHomWhiskerRight SSet.{v} v Y
  invFun φ := (homEquiv' Z P).symm
    ((sHomIso ε Z).inv.app (op ⦋0⦌) ((SSet.ihomObj₀Equiv K (sHom Z Y)).symm φ))
  left_inv v := (homEquiv' Z P).injective <| by
    dsimp only
    rw [Equiv.apply_symm_apply, ← ihomObj₀Equiv_cotensorComparison_app_homEquiv',
      Equiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (sHomIso ε Z).hom_inv_id (op ⦋0⦌)) _
  right_inv φ := by
    dsimp only
    rw [← ihomObj₀Equiv_cotensorComparison_app_homEquiv', Equiv.apply_symm_apply]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sHomIso ε Z).inv_hom_id (op ⦋0⦌))
      ((SSet.ihomObj₀Equiv K (sHom Z Y)).symm φ)
    exact (congrArg (SSet.ihomObj₀Equiv K (sHom Z Y)) h).trans (Equiv.apply_symm_apply _ φ)

/-- Forward evaluation formula for `IsSimplicialCotensor.homEquiv ε Z`. -/
@[simp, grind =]
lemma homEquiv_apply (Z : C) (v : Z ⟶ P) :
    homEquiv ε Z v = ε ≫ eHomWhiskerRight SSet.{v} v Y :=
  by rfl

/-- Inverse evaluation formula for `IsSimplicialCotensor.homEquiv ε Z`. -/
lemma homEquiv_symm_apply (Z : C) (φ : K ⟶ sHom Z Y) : (homEquiv ε Z).symm φ =
    (homEquiv' Z P).symm ((sHomIso ε Z).inv.app (op ⦋0⦌) ((SSet.ihomObj₀Equiv K _).symm φ)) :=
  by rfl

/-- Postcomposing `ε` with the right whiskering of `(homEquiv ε Z).symm φ` recovers `φ`. -/
@[reassoc (attr := simp), grind =]
lemma counit_comp_eHomWhiskerRight_homEquiv_symm {Z : C} (φ : K ⟶ sHom Z Y) :
    ε ≫ eHomWhiskerRight SSet.{v} ((homEquiv ε Z).symm φ) Y = φ :=
  (homEquiv ε Z).apply_symm_apply φ

/-- Applying `(homEquiv ε Z).symm` to `ε ≫ eHomWhiskerRight SSet v Y` recovers `v`. -/
@[simp, grind =]
lemma homEquiv_symm_comp_eHomWhiskerRight {Z : C} (v : Z ⟶ P) :
    (homEquiv ε Z).symm (ε ≫ eHomWhiskerRight SSet.{v} v Y) = v :=
  (homEquiv ε Z).symm_apply_apply v

/-- `homEquiv ε P` sends `𝟙 P` to the cotensor counit `ε`. -/
@[grind =]
lemma homEquiv_id : homEquiv ε P (𝟙 P) = ε := by simp

/-- Equivalence between `(homEquiv ε Z).symm φ = v` and `φ = ε ≫ eHomWhiskerRight SSet v Y`. -/
lemma homEquiv_symm_eq_iff {Z : C} (φ : K ⟶ sHom Z Y) (v : Z ⟶ P) :
    (homEquiv ε Z).symm φ = v ↔ φ = ε ≫ eHomWhiskerRight SSet.{v} v Y :=
  (homEquiv ε Z).symm_apply_eq

/-- Naturality of `IsSimplicialCotensor.homEquiv` with respect to precomposition in `Z`. -/
@[grind =]
lemma homEquiv_comp {Z' Z : C} (f : Z' ⟶ Z) (v : Z ⟶ P) :
    homEquiv ε Z' (f ≫ v) = homEquiv ε Z v ≫ eHomWhiskerRight SSet.{v} f Y := by
  simp [Category.assoc]

/-- Extensionality for morphisms into a simplicial cotensor `P`. -/
lemma hom_ext {Z : C} {v₁ v₂ : Z ⟶ P}
    (h : ε ≫ eHomWhiskerRight SSet.{v} v₁ Y = ε ≫ eHomWhiskerRight SSet.{v} v₂ Y) : v₁ = v₂ :=
  (homEquiv ε Z).injective h

/-- Precomposing a simplicial cotensor counit `ε` with an isomorphism in `SSet` yields a simplicial
cotensor. -/
lemma of_sSetIso {K' : SSet.{v}} (α : K' ≅ K) : IsSimplicialCotensor (α.hom ≫ ε) :=
  ⟨fun Z ↦ by
    rw [cotensorComparison_precomp]
    exact IsIso.comp_isIso' inferInstance
      ((MonoidalClosed.internalHom.mapIso α.op).app _).isIso_hom⟩

/-- Canonical isomorphism `P ≅ P'` between any two simplicial cotensors of `Y` by `K`. -/
noncomputable def uniqueIso {P' : C} (ε' : K ⟶ sHom P' Y) [IsSimplicialCotensor ε'] : P ≅ P' where
  hom := (homEquiv ε' P).symm ε
  inv := (homEquiv ε P').symm ε'
  hom_inv_id := hom_ext ε (by simp)
  inv_hom_id := hom_ext ε' (by simp)

/-- Forward morphism of `IsSimplicialCotensor.uniqueIso ε ε'`. -/
@[simp, grind =]
lemma uniqueIso_hom {P' : C} (ε' : K ⟶ sHom P' Y) [IsSimplicialCotensor ε'] :
    (uniqueIso ε ε').hom = (homEquiv ε' P).symm ε :=
  by rfl

/-- Inverse morphism of `IsSimplicialCotensor.uniqueIso ε ε'`. -/
@[simp, grind =]
lemma uniqueIso_inv {P' : C} (ε' : K ⟶ sHom P' Y) [IsSimplicialCotensor ε'] :
    (uniqueIso ε ε').inv = (homEquiv ε P').symm ε' :=
  by rfl

/-- Uniqueness of the structure-compatible morphism between two cotensors of `Y` by `K`. -/
theorem uniqueIso_hom_unique {P' : C} (ε' : K ⟶ sHom P' Y) [IsSimplicialCotensor ε']
    {v : P ⟶ P'} (hv : ε' ≫ eHomWhiskerRight SSet.{v} v Y = ε) : v = (uniqueIso ε ε').hom :=
  hom_ext ε' (by simp [hv])

end IsSimplicialCotensor

section Coherences

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The enriched identity `eId SSet X` exhibits `X` as `(𝟙_ SSet) ⊗ X`. -/
instance isSimplicialTensor_eId (X : C) : IsSimplicialTensor (eId SSet.{v} X) :=
  ⟨fun Z ↦ by
    suffices h :
        tensorComparison (eId SSet.{v} X) Z = (MonoidalClosed.unitNatIso.app (sHom X Z)).hom by
      rw [h]
      infer_instance
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_tensorComparison, tensorHom_id, ← cancel_epi (λ_ (sHom X Z)).inv, e_id_comp]
    simp [MonoidalClosed.unitNatIso, conjugateIsoEquiv, conjugateEquiv, ← MonoidalClosed.curry_eq]⟩

/-- The enriched identity along `Δ[0] ⟶ 𝟙_ SSet` exhibits `X` as `Δ[0] ⊗ X`. -/
instance isSimplicialTensor_stdSimplexZero (X : C) :
    IsSimplicialTensor (toUnit (Δ[0] : SSet.{v}) ≫ eId SSet.{v} X) := by
  simpa only [toUnit_unique _ (toUnit (Δ[0] : SSet.{v}))] using
    IsSimplicialTensor.of_sSetIso (eId SSet.{v} X)
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit)

/-- The enriched identity `eId SSet Y` exhibits `Y` as `Y^{𝟙_ SSet}`. -/
instance isSimplicialCotensor_eId (Y : C) : IsSimplicialCotensor (eId SSet.{v} Y) :=
  ⟨fun Z ↦ by
    suffices h :
        cotensorComparison (eId SSet.{v} Y) Z = (MonoidalClosed.unitNatIso.app (sHom Z Y)).hom by
      rw [h]
      infer_instance
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_cotensorComparison, tensorHom_id, BraidedCategory.braiding_naturality_left_assoc]
    have hβ : (β_ (𝟙_ SSet.{v}) (sHom Z Y)).hom = (λ_ (sHom Z Y)).hom ≫ (ρ_ (sHom Z Y)).inv :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (toUnit_unique _ _)
    rw [hβ, Category.assoc, e_comp_id, Category.comp_id]
    simp [MonoidalClosed.unitNatIso, conjugateIsoEquiv, conjugateEquiv, ← MonoidalClosed.curry_eq]⟩

/-- The enriched identity along `Δ[0] ⟶ 𝟙_ SSet` exhibits `Y` as `Y^{Δ[0]}`. -/
instance isSimplicialCotensor_stdSimplexZero (Y : C) :
    IsSimplicialCotensor (toUnit (Δ[0] : SSet.{v}) ≫ eId SSet.{v} Y) := by
  simpa only [toUnit_unique _ (toUnit (Δ[0] : SSet.{v}))] using
    IsSimplicialCotensor.of_sSetIso (eId SSet.{v} Y)
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit)

/-- Canonical unit isomorphism `tensorObj (𝟙_ SSet) X ≅ X`. -/
noncomputable def tensorTensorUnitIso [HasSimplicialTensors C] (X : C) :
    tensorObj (𝟙_ SSet.{v}) X ≅ X :=
  IsSimplicialTensor.uniqueIso (tensorUnit _ X) (eId SSet.{v} X)

/-- Canonical unit isomorphism `tensorObj Δ[0] X ≅ X`. -/
noncomputable def tensorUnitIso [HasSimplicialTensors C] (X : C) : tensorObj Δ[0] X ≅ X :=
  IsSimplicialTensor.uniqueIso (tensorUnit Δ[0] X) (toUnit Δ[0] ≫ eId SSet.{v} X)

/-- Canonical unit isomorphism `cotensorObj (𝟙_ SSet) Y ≅ Y`. -/
noncomputable def cotensorTensorUnitIso [HasSimplicialCotensors C] (Y : C) :
    cotensorObj (𝟙_ SSet.{v}) Y ≅ Y :=
  IsSimplicialCotensor.uniqueIso (cotensorCounit _ Y) (eId SSet.{v} Y)

/-- Canonical unit isomorphism `cotensorObj Δ[0] Y ≅ Y`. -/
noncomputable def cotensorUnitIso [HasSimplicialCotensors C] (Y : C) : cotensorObj Δ[0] Y ≅ Y :=
  IsSimplicialCotensor.uniqueIso (cotensorCounit Δ[0] Y) (toUnit Δ[0] ≫ eId SSet.{v} Y)

private lemma uncurry_comp_ihomUncurry_pre {K L W N M : SSet.{v}}
    (f : W ⟶ (ihom K).obj N) (g : N ⟶ (ihom L).obj M) [IsIso f] [IsIso g] :
    IsIso (f ≫ (ihom K).map g ≫ MonoidalClosed.ihomUncurry L K M ≫
        (MonoidalClosed.pre (β_ K L).hom).app M) ∧
      MonoidalClosed.uncurry (f ≫ (ihom K).map g ≫ MonoidalClosed.ihomUncurry L K M ≫
        (MonoidalClosed.pre (β_ K L).hom).app M) =
        (β_ K L).hom ▷ W ≫ (α_ L K W).hom ≫ L ◁ MonoidalClosed.uncurry f ≫
          MonoidalClosed.uncurry g := by
  refine ⟨IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' (MonoidalClosed.ihomCurryIso L K M).isIso_inv
      ((MonoidalClosed.internalHom.mapIso (β_ K L).op).app M).isIso_hom)), ?_⟩
  have hk : K ◁ (f ≫ (ihom K).map g) ≫ (ihom.ev K).app ((ihom L).obj M) =
      MonoidalClosed.uncurry f ≫ g := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality]
    rfl
  rw [← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_ihomUncurry,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hk,
    MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

/-- Associativity of simplicial tensors along `(β_ K L).hom ≫ (ηL ⊗ₘ ηK) ≫ sHomComp X TL TKL`. -/
theorem IsSimplicialTensor.assoc {K L : SSet.{v}} {X TL TKL : C}
    (ηL : L ⟶ sHom X TL) (ηK : K ⟶ sHom TL TKL) [IsSimplicialTensor ηL] [IsSimplicialTensor ηK] :
    IsSimplicialTensor ((β_ K L).hom ≫ (ηL ⊗ₘ ηK) ≫ sHomComp X TL TKL) :=
  ⟨fun Z ↦ by
    obtain ⟨hIso, hUnc⟩ := uncurry_comp_ihomUncurry_pre (tensorComparison ηK Z)
      (tensorComparison ηL Z)
    suffices h : tensorComparison ((β_ K L).hom ≫ (ηL ⊗ₘ ηK) ≫ sHomComp X TL TKL) Z = _ by
      rw [h]
      exact hIso
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_tensorComparison, hUnc, uncurry_tensorComparison, uncurry_tensorComparison]
    ext Δ ⟨⟨k, l⟩, w⟩
    dsimp
    exact (congrArg (fun φ ↦ φ.app Δ ⟨⟨ηL.app Δ l, ηK.app Δ k⟩, w⟩)
      (e_assoc' SSet.{v} X TL TKL Z)).symm⟩

/-- Canonical associativity isomorphism `tensorObj (K ⊗ L) X ≅ tensorObj K (tensorObj L X)`. -/
noncomputable def tensorAssocIso [HasSimplicialTensors C] (K L : SSet.{v}) (X : C) :
    tensorObj (K ⊗ L) X ≅ tensorObj K (tensorObj L X) :=
  have : IsSimplicialTensor ((β_ K L).hom ≫
      (tensorUnit L X ⊗ₘ tensorUnit K (tensorObj L X)) ≫
        sHomComp X (tensorObj L X) (tensorObj K (tensorObj L X))) :=
    IsSimplicialTensor.assoc (tensorUnit L X) (tensorUnit K (tensorObj L X))
  IsSimplicialTensor.uniqueIso (tensorUnit (K ⊗ L) X) ((β_ K L).hom ≫
    (tensorUnit L X ⊗ₘ tensorUnit K (tensorObj L X)) ≫
      sHomComp X (tensorObj L X) (tensorObj K (tensorObj L X)))

/-- Associativity of simplicial cotensors along `(εK ⊗ₘ εL) ≫ sHomComp PKL PL Y`. -/
theorem IsSimplicialCotensor.assoc {K L : SSet.{v}} {PKL PL Y : C}
    (εL : L ⟶ sHom PL Y) (εK : K ⟶ sHom PKL PL)
    [IsSimplicialCotensor εL] [IsSimplicialCotensor εK] :
    IsSimplicialCotensor ((εK ⊗ₘ εL) ≫ sHomComp PKL PL Y) :=
  ⟨fun Z ↦ by
    obtain ⟨hIso, hUnc⟩ := uncurry_comp_ihomUncurry_pre (cotensorComparison εK Z)
      (cotensorComparison εL Z)
    suffices h : cotensorComparison ((εK ⊗ₘ εL) ≫ sHomComp PKL PL Y) Z = _ by
      rw [h]
      exact hIso
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_cotensorComparison, hUnc, uncurry_cotensorComparison, uncurry_cotensorComparison]
    ext Δ ⟨⟨k, l⟩, w⟩
    dsimp
    exact (congrArg (fun φ ↦ φ.app Δ ⟨w, εK.app Δ k, εL.app Δ l⟩)
      (e_assoc SSet.{v} Z PKL PL Y)).symm⟩

/-- Canonical associativity iso `cotensorObj (K ⊗ L) Y ≅ cotensorObj K (cotensorObj L Y)`. -/
noncomputable def cotensorAssocIso [HasSimplicialCotensors C] (K L : SSet.{v}) (Y : C) :
    cotensorObj (K ⊗ L) Y ≅ cotensorObj K (cotensorObj L Y) :=
  have : IsSimplicialCotensor ((cotensorCounit K (cotensorObj L Y) ⊗ₘ cotensorCounit L Y) ≫
      sHomComp (cotensorObj K (cotensorObj L Y)) (cotensorObj L Y) Y) :=
    IsSimplicialCotensor.assoc (cotensorCounit L Y) (cotensorCounit K (cotensorObj L Y))
  IsSimplicialCotensor.uniqueIso (cotensorCounit (K ⊗ L) Y)
    ((cotensorCounit K (cotensorObj L Y) ⊗ₘ cotensorCounit L Y) ≫
      sHomComp (cotensorObj K (cotensorObj L Y)) (cotensorObj L Y) Y)

end Coherences

section SSetInstances

/-- Explicit simplicial tensor unit `K ⟶ sHom X (K ⊗ X)` in `SSet`, transpose to `(β_ X K).hom`. -/
noncomputable def ssetTensorUnit (K X : SSet.{v}) : K ⟶ sHom X (K ⊗ X) :=
  MonoidalClosed.curry (β_ X K).hom

/-- Definitional curried formula for `ssetTensorUnit K X`. -/
lemma ssetTensorUnit_def (K X : SSet.{v}) :
    ssetTensorUnit K X = MonoidalClosed.curry (β_ X K).hom :=
  by rfl

/-- In `SSet`, `K ⊗ X` equipped with `ssetTensorUnit K X` is a simplicial tensor of `X` by `K`. -/
instance isSimplicialTensor_ssetTensorUnit (K X : SSet.{v}) :
    IsSimplicialTensor (ssetTensorUnit K X) :=
  ⟨fun Z ↦ by
    suffices h : tensorComparison (ssetTensorUnit K X) Z =
        (MonoidalClosed.pre (β_ X K).hom).app Z ≫ MonoidalClosed.ihomCurry X K Z by
      rw [h]
      exact IsIso.comp_isIso'
        ((MonoidalClosed.internalHom.mapIso (β_ X K).op).app Z).isIso_hom
        (MonoidalClosed.ihomCurryIso X K Z).isIso_hom
    have hrhs : MonoidalClosed.uncurry
        ((MonoidalClosed.pre (β_ X K).hom).app Z ≫ MonoidalClosed.ihomCurry X K Z) =
      MonoidalClosed.curry ((α_ X K _).inv ≫ (β_ X K).hom ▷ _ ≫ (ihom.ev (K ⊗ X)).app Z) := by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_ihomCurry,
        ← MonoidalClosed.curry_natural_left, associator_inv_naturality_right_assoc,
        MonoidalClosed.id_tensor_pre_app_comp_ev]
    apply MonoidalClosed.uncurry_injective
    refine (uncurry_tensorComparison _ _).trans (Eq.trans ?_ hrhs.symm)
    ext Δ ⟨k, w⟩
    refine Functor.functorHom_ext fun Δ' f ↦ ?_
    ext x
    change (w.app Δ' f) (K.map f k, x) = (w.app Δ' (f ≫ 𝟙 Δ')) (K.map f k, x)
    rw [Category.comp_id]⟩

/-- `SSet` has all simplicial tensors, realized by Cartesian products `K ⊗ X`. -/
instance instHasSimplicialTensorsSSet : HasSimplicialTensors SSet.{v} :=
  ⟨fun K X ↦ ⟨K ⊗ X, ssetTensorUnit K X, inferInstance⟩⟩

/-- Explicit simplicial cotensor counit `K ⟶ sHom ((ihom K).obj Y) Y` in `SSet`. -/
noncomputable def ssetCotensorCounit (K Y : SSet.{v}) : K ⟶ sHom ((ihom K).obj Y) Y :=
  MonoidalClosed.curry ((β_ ((ihom K).obj Y) K).hom ≫ (ihom.ev K).app Y)

/-- Definitional curried formula for `ssetCotensorCounit K Y`. -/
lemma ssetCotensorCounit_def (K Y : SSet.{v}) : ssetCotensorCounit K Y =
    MonoidalClosed.curry ((β_ ((ihom K).obj Y) K).hom ≫ (ihom.ev K).app Y) :=
  by rfl

/-- In `SSet`, `(ihom K).obj Y` with `ssetCotensorCounit K Y` is a simplicial cotensor. -/
instance isSimplicialCotensor_ssetCotensorCounit (K Y : SSet.{v}) :
    IsSimplicialCotensor (ssetCotensorCounit K Y) :=
  ⟨fun Z ↦ by
    suffices h : cotensorComparison (ssetCotensorCounit K Y) Z = MonoidalClosed.ihomUncurry K Z Y ≫
        (MonoidalClosed.pre (β_ Z K).hom).app Y ≫ MonoidalClosed.ihomCurry Z K Y by
      rw [h]
      exact IsIso.comp_isIso' (MonoidalClosed.ihomCurryIso K Z Y).isIso_inv
        (IsIso.comp_isIso' ((MonoidalClosed.internalHom.mapIso (β_ Z K).op).app Y).isIso_hom
          (MonoidalClosed.ihomCurryIso Z K Y).isIso_hom)
    have hrhs : MonoidalClosed.uncurry (MonoidalClosed.ihomUncurry K Z Y ≫
        (MonoidalClosed.pre (β_ Z K).hom).app Y ≫ MonoidalClosed.ihomCurry Z K Y) =
      MonoidalClosed.curry ((α_ Z K _).inv ≫ (β_ Z K).hom ▷ _ ≫
        (α_ K Z _).hom ≫ K ◁ (ihom.ev Z).app ((ihom K).obj Y) ≫ (ihom.ev K).app Y) := by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_ihomCurry, ← MonoidalClosed.curry_natural_left,
        ← MonoidalClosed.curry_natural_left, associator_inv_naturality_right_assoc,
        MonoidalClosed.id_tensor_pre_app_comp_ev, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc, MonoidalClosed.ihomUncurry,
        MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    apply MonoidalClosed.uncurry_injective
    refine (uncurry_cotensorComparison _ _).trans (Eq.trans ?_ hrhs.symm)
    ext Δ ⟨k, w⟩
    refine Functor.functorHom_ext fun Δ' f ↦ ?_
    ext z
    change ((w.app Δ' f z).app Δ' (𝟙 Δ')) (K.map f k) =
      ((w.app Δ' (f ≫ 𝟙 Δ') z).app Δ' (𝟙 Δ')) (K.map f k)
    rw [Category.comp_id]⟩

/-- `SSet` has all simplicial cotensors, realized by internal homs `(ihom K).obj Y`. -/
instance instHasSimplicialCotensorsSSet : HasSimplicialCotensors SSet.{v} :=
  ⟨fun K Y ↦ ⟨(ihom K).obj Y, ssetCotensorCounit K Y, inferInstance⟩⟩

end SSetInstances

/-! ### 3. Weighted Tensor–Hom–Cotensor Adjunctions -/

section TensorFunctorAndAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasSimplicialTensors C]

/-- Induced morphism `tensorObj K X ⟶ tensorObj L X'` on chosen simplicial tensors. -/
noncomputable def tensorMap {K L : SSet.{v}} {X X' : C} (φ : K ⟶ L) (f : X ⟶ X') :
    tensorObj K X ⟶ tensorObj L X' :=
  (IsSimplicialTensor.homEquiv (tensorUnit K X) (tensorObj L X')).symm
    (φ ≫ tensorUnit L X' ≫ eHomWhiskerRight SSet.{v} f (tensorObj L X'))

/-- Definitional formula for `tensorMap φ f` via `IsSimplicialTensor.homEquiv`. -/
lemma tensorMap_def {K L : SSet.{v}} {X X' : C} (φ : K ⟶ L) (f : X ⟶ X') :
    tensorMap φ f = (IsSimplicialTensor.homEquiv (tensorUnit K X) (tensorObj L X')).symm
      (φ ≫ tensorUnit L X' ≫ eHomWhiskerRight SSet.{v} f (tensorObj L X')) :=
  by rfl

/-- Naturality of `tensorUnit` with respect to `tensorMap φ f`. -/
@[reassoc (attr := simp), grind =]
lemma tensorUnit_comp_eHomWhiskerLeft_tensorMap
    {K L : SSet.{v}} {X X' : C} (φ : K ⟶ L) (f : X ⟶ X') :
    tensorUnit K X ≫ eHomWhiskerLeft SSet.{v} X (tensorMap φ f) =
      φ ≫ tensorUnit L X' ≫ eHomWhiskerRight SSet.{v} f (tensorObj L X') :=
  IsSimplicialTensor.unit_comp_eHomWhiskerLeft_homEquiv_symm (tensorUnit K X) _

/-- Universal characterization of equality `tensorMap φ f = u`. -/
lemma tensorMap_eq_iff {K L : SSet.{v}} {X X' : C} (φ : K ⟶ L) (f : X ⟶ X')
    (u : tensorObj K X ⟶ tensorObj L X') :
    tensorMap φ f = u ↔ tensorUnit K X ≫ eHomWhiskerLeft SSet.{v} X u =
      φ ≫ tensorUnit L X' ≫ eHomWhiskerRight SSet.{v} f (tensorObj L X') := by
  rw [tensorMap_def, IsSimplicialTensor.homEquiv_symm_eq_iff, eq_comm]

/-- `tensorMap φ f` is uniquely characterized by its whiskered action on `tensorUnit K X`. -/
theorem existsUnique_tensorMap {K L : SSet.{v}} {X X' : C} (φ : K ⟶ L) (f : X ⟶ X') :
    ∃! u : tensorObj K X ⟶ tensorObj L X', tensorUnit K X ≫ eHomWhiskerLeft SSet.{v} X u =
      φ ≫ tensorUnit L X' ≫ eHomWhiskerRight SSet.{v} f (tensorObj L X') :=
  ⟨tensorMap φ f, tensorUnit_comp_eHomWhiskerLeft_tensorMap φ f,
    fun _ hu ↦ ((tensorMap_eq_iff φ f _).2 hu).symm⟩

/-- `tensorMap` preserves identities in both variables. -/
@[simp, grind =]
theorem tensorMap_id (K : SSet.{v}) (X : C) :
    tensorMap (𝟙 K) (𝟙 X) = 𝟙 (tensorObj K X) := by
  rw [tensorMap_eq_iff]
  simp only [eHomWhiskerLeft_id, Category.comp_id, eHomWhiskerRight_id, Category.id_comp]

/-- `tensorMap` preserves composition covariantly in both variables. -/
@[simp, grind =]
theorem tensorMap_comp {K L M : SSet.{v}} {X X' X'' : C}
    (φ : K ⟶ L) (ψ : L ⟶ M) (f : X ⟶ X') (f' : X' ⟶ X'') :
    tensorMap (φ ≫ ψ) (f ≫ f') = tensorMap φ f ≫ tensorMap ψ f' := by
  rw [tensorMap_eq_iff, eHomWhiskerLeft_comp, tensorUnit_comp_eHomWhiskerLeft_tensorMap_assoc]
  slice_lhs 3 4 => rw [← eHom_whisker_exchange]
  slice_lhs 2 3 => rw [tensorUnit_comp_eHomWhiskerLeft_tensorMap]
  simp only [eHomWhiskerRight_comp, Category.assoc]

/-- The simplicial tensor bifunctor `(-) ⊗ (-) : SSet ⥤ C ⥤ C`. -/
@[expose] noncomputable def tensorBifunctor : SSet.{v} ⥤ C ⥤ C where
  obj K :=
    { obj := tensorObj K
      map := tensorMap (𝟙 K)
      map_id := tensorMap_id K
      map_comp := fun f f' ↦ by rw [← tensorMap_comp, Category.id_comp] }
  map φ :=
    { app := fun X ↦ tensorMap φ (𝟙 X)
      naturality := fun _ _ f ↦ by
        dsimp only [Functor.comp_obj]
        simp only [← tensorMap_comp, Category.id_comp, Category.comp_id] }
  map_id K := by ext X; exact tensorMap_id K X
  map_comp φ ψ := by
    ext X
    dsimp only [Functor.comp_obj, NatTrans.comp_app]
    rw [← tensorMap_comp, Category.id_comp]

/-- Object action of `tensorBifunctor`. -/
lemma tensorBifunctor_obj_obj (K : SSet.{v}) (X : C) :
    (tensorBifunctor.obj K).obj X = tensorObj K X :=
  rfl

/-- Action of `tensorBifunctor.obj K` on morphisms in `C`. -/
@[simp, grind =]
lemma tensorBifunctor_obj_map (K : SSet.{v}) {X X' : C} (f : X ⟶ X') :
    (tensorBifunctor.obj K).map f = tensorMap (𝟙 K) f :=
  rfl

/-- Component of `tensorBifunctor.map φ` at an object `X : C`. -/
@[simp, grind =]
lemma tensorBifunctor_map_app {K L : SSet.{v}} (φ : K ⟶ L) (X : C) :
    (tensorBifunctor.map φ).app X = tensorMap φ (𝟙 X) :=
  rfl

private lemma tensorLeftAdj_left_symm (X : C) {K' K : SSet.{v}} {Z : C}
    (φ : K' ⟶ K) (g : K ⟶ sHom X Z) :
    (IsSimplicialTensor.homEquiv (tensorUnit K' X) Z).symm (φ ≫ g) =
      tensorMap φ (𝟙 X) ≫ (IsSimplicialTensor.homEquiv (tensorUnit K X) Z).symm g := by
  apply IsSimplicialTensor.hom_ext (tensorUnit K' X)
  rw [IsSimplicialTensor.unit_comp_eHomWhiskerLeft_homEquiv_symm, eHomWhiskerLeft_comp,
    tensorUnit_comp_eHomWhiskerLeft_tensorMap_assoc, eHomWhiskerRight_id, Category.id_comp,
    IsSimplicialTensor.unit_comp_eHomWhiskerLeft_homEquiv_symm]

/-- For each `X : C`, tensoring `(-) ⊗ X : SSet ⥤ C` is left adjoint to `sHom X (-) : C ⥤ SSet`. -/
noncomputable def tensorLeftAdj (X : C) :
    tensorBifunctor.flip.obj X ⊣ (sHomFunctor C).obj (op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K Z ↦ IsSimplicialTensor.homEquiv (tensorUnit K X) Z
      homEquiv_naturality_left_symm := fun φ g ↦ tensorLeftAdj_left_symm X φ g
      homEquiv_naturality_right := fun u g ↦ IsSimplicialTensor.homEquiv_comp (tensorUnit _ X) u g }

/-- Forward hom-bijection formula for `tensorLeftAdj X`. -/
@[grind =]
lemma tensorLeftAdj_homEquiv_apply (X : C) {K : SSet.{v}} {Z : C}
    (u : tensorObj K X ⟶ Z) :
    (tensorLeftAdj X).homEquiv K Z u = tensorUnit K X ≫ eHomWhiskerLeft SSet.{v} X u := by
  simp only [tensorLeftAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The unit of `tensorLeftAdj X` at `K` is `tensorUnit K X`. -/
@[simp, grind =]
lemma tensorLeftAdj_unit_app (X : C) (K : SSet.{v}) :
    (tensorLeftAdj X).unit.app K = tensorUnit K X := by
  dsimp [tensorLeftAdj]
  exact IsSimplicialTensor.homEquiv_id (tensorUnit K X)

end TensorFunctorAndAdjunction

section CotensorFunctorAndAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasSimplicialCotensors C]

/-- Induced morphism `cotensorObj L Y ⟶ cotensorObj K Y'` on chosen simplicial cotensors. -/
noncomputable def cotensorMap {K L : SSet.{v}} {Y Y' : C} (φ : K ⟶ L) (g : Y ⟶ Y') :
    cotensorObj L Y ⟶ cotensorObj K Y' :=
  (IsSimplicialCotensor.homEquiv (cotensorCounit K Y') (cotensorObj L Y)).symm
    (φ ≫ cotensorCounit L Y ≫ eHomWhiskerLeft SSet.{v} (cotensorObj L Y) g)

/-- Definitional formula for `cotensorMap φ g` via `IsSimplicialCotensor.homEquiv`. -/
lemma cotensorMap_def {K L : SSet.{v}} {Y Y' : C} (φ : K ⟶ L) (g : Y ⟶ Y') :
    cotensorMap φ g =
      (IsSimplicialCotensor.homEquiv (cotensorCounit K Y') (cotensorObj L Y)).symm
        (φ ≫ cotensorCounit L Y ≫ eHomWhiskerLeft SSet.{v} (cotensorObj L Y) g) :=
  by rfl

/-- Naturality of `cotensorCounit` with respect to `cotensorMap φ g`. -/
@[reassoc (attr := simp), grind =]
lemma cotensorCounit_comp_eHomWhiskerRight_cotensorMap
    {K L : SSet.{v}} {Y Y' : C} (φ : K ⟶ L) (g : Y ⟶ Y') :
    cotensorCounit K Y' ≫ eHomWhiskerRight SSet.{v} (cotensorMap φ g) Y' =
      φ ≫ cotensorCounit L Y ≫ eHomWhiskerLeft SSet.{v} (cotensorObj L Y) g :=
  IsSimplicialCotensor.counit_comp_eHomWhiskerRight_homEquiv_symm (cotensorCounit K Y') _

/-- Universal characterization of equality `cotensorMap φ g = v`. -/
lemma cotensorMap_eq_iff {K L : SSet.{v}} {Y Y' : C} (φ : K ⟶ L) (g : Y ⟶ Y')
    (v : cotensorObj L Y ⟶ cotensorObj K Y') :
    cotensorMap φ g = v ↔ cotensorCounit K Y' ≫ eHomWhiskerRight SSet.{v} v Y' =
      φ ≫ cotensorCounit L Y ≫ eHomWhiskerLeft SSet.{v} (cotensorObj L Y) g := by
  rw [cotensorMap_def, IsSimplicialCotensor.homEquiv_symm_eq_iff, eq_comm]

/-- `cotensorMap φ g` is uniquely characterized by its whiskered action on `cotensorCounit K Y'`. -/
theorem existsUnique_cotensorMap {K L : SSet.{v}} {Y Y' : C} (φ : K ⟶ L) (g : Y ⟶ Y') :
    ∃! v : cotensorObj L Y ⟶ cotensorObj K Y',
      cotensorCounit K Y' ≫ eHomWhiskerRight SSet.{v} v Y' =
        φ ≫ cotensorCounit L Y ≫ eHomWhiskerLeft SSet.{v} (cotensorObj L Y) g :=
  ⟨cotensorMap φ g, cotensorCounit_comp_eHomWhiskerRight_cotensorMap φ g,
    fun _ hv ↦ ((cotensorMap_eq_iff φ g _).2 hv).symm⟩

/-- `cotensorMap` preserves identities in both variables. -/
@[simp, grind =]
theorem cotensorMap_id (K : SSet.{v}) (Y : C) :
    cotensorMap (𝟙 K) (𝟙 Y) = 𝟙 (cotensorObj K Y) := by
  rw [cotensorMap_eq_iff]
  simp only [eHomWhiskerRight_id, Category.comp_id, eHomWhiskerLeft_id, Category.id_comp]

/-- `cotensorMap` is contravariant in `SSet` and covariant in `C`. -/
@[simp, grind =]
theorem cotensorMap_comp {K L M : SSet.{v}} {Y Y' Y'' : C}
    (φ : K ⟶ L) (ψ : L ⟶ M) (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    cotensorMap (φ ≫ ψ) (g ≫ g') = cotensorMap ψ g ≫ cotensorMap φ g' := by
  rw [cotensorMap_eq_iff, eHomWhiskerRight_comp,
    cotensorCounit_comp_eHomWhiskerRight_cotensorMap_assoc]
  slice_lhs 3 4 => rw [eHom_whisker_exchange]
  slice_lhs 2 3 => rw [cotensorCounit_comp_eHomWhiskerRight_cotensorMap]
  simp only [eHomWhiskerLeft_comp, Category.assoc]

/-- The simplicial cotensor bifunctor `(-)^(-) : SSetᵒᵖ ⥤ C ⥤ C`. -/
@[expose] noncomputable def cotensorBifunctor : (SSet.{v})ᵒᵖ ⥤ C ⥤ C where
  obj K :=
    { obj := cotensorObj K.unop
      map := cotensorMap (𝟙 K.unop)
      map_id := cotensorMap_id K.unop
      map_comp := fun g g' ↦ by rw [← cotensorMap_comp, Category.id_comp] }
  map φ :=
    { app := fun Y ↦ cotensorMap φ.unop (𝟙 Y)
      naturality := fun _ _ g ↦ by
        dsimp only [Functor.comp_obj]
        simp only [← cotensorMap_comp, Category.id_comp, Category.comp_id] }
  map_id K := by ext Y; exact cotensorMap_id K.unop Y
  map_comp φ ψ := by
    ext Y
    dsimp only [Functor.comp_obj, NatTrans.comp_app, unop_comp]
    rw [← cotensorMap_comp, Category.id_comp]

/-- Object action of `cotensorBifunctor`. -/
lemma cotensorBifunctor_obj_obj (K : (SSet.{v})ᵒᵖ) (Y : C) :
    (cotensorBifunctor.obj K).obj Y = cotensorObj K.unop Y :=
  rfl

/-- Action of `cotensorBifunctor.obj K` on morphisms in `C`. -/
@[simp, grind =]
lemma cotensorBifunctor_obj_map (K : (SSet.{v})ᵒᵖ) {Y Y' : C} (g : Y ⟶ Y') :
    (cotensorBifunctor.obj K).map g = cotensorMap (𝟙 K.unop) g :=
  rfl

/-- Component of `cotensorBifunctor.map φ.op` at an object `Y : C`. -/
@[simp, grind =]
lemma cotensorBifunctor_map_app {K L : SSet.{v}} (φ : K ⟶ L) (Y : C) :
    (cotensorBifunctor.map φ.op).app Y = cotensorMap φ (𝟙 Y) :=
  rfl

private lemma cotensorRightOpAdj_left_symm (Y : C) {K' K : SSet.{v}} {Z : Cᵒᵖ}
    (φ : K' ⟶ K) (g : K ⟶ sHom Z.unop Y) :
    (Quiver.Hom.opEquiv.symm.trans
        (IsSimplicialCotensor.homEquiv (cotensorCounit K' Y) Z.unop)).symm (φ ≫ g) =
      (cotensorMap φ (𝟙 Y)).op ≫ (Quiver.Hom.opEquiv.symm.trans
        (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) Z.unop)).symm g := by
  apply Quiver.Hom.unop_inj
  apply IsSimplicialCotensor.hom_ext (cotensorCounit K' Y)
  dsimp only [Equiv.symm_trans_apply, Equiv.symm_symm, Quiver.Hom.opEquiv_apply, unop_comp,
    Quiver.Hom.unop_op]
  rw [IsSimplicialCotensor.counit_comp_eHomWhiskerRight_homEquiv_symm, eHomWhiskerRight_comp,
    cotensorCounit_comp_eHomWhiskerRight_cotensorMap_assoc, eHomWhiskerLeft_id, Category.id_comp,
    IsSimplicialCotensor.counit_comp_eHomWhiskerRight_homEquiv_symm]

private lemma cotensorRightOpAdj_right (Y : C) {K : SSet.{v}} {Z Z' : Cᵒᵖ}
    (v : op (cotensorObj K Y) ⟶ Z) (f : Z ⟶ Z') :
    (Quiver.Hom.opEquiv.symm.trans (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) Z'.unop))
        (v ≫ f) =
      (Quiver.Hom.opEquiv.symm.trans (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) Z.unop)) v
        ≫ eHomWhiskerRight SSet.{v} f.unop Y :=
  IsSimplicialCotensor.homEquiv_comp (cotensorCounit K Y) f.unop v.unop

/-- For each `Y : C`, `(cotensorBifunctor.flip.obj Y).rightOp` is left adjoint to `sHom (-) Y`. -/
noncomputable def cotensorRightOpAdj (Y : C) :
    (cotensorBifunctor.flip.obj Y).rightOp ⊣ (sHomFunctor C).flip.obj Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K Z ↦ Quiver.Hom.opEquiv.symm.trans
        (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) Z.unop)
      homEquiv_naturality_left_symm := fun φ g ↦ cotensorRightOpAdj_left_symm Y φ g
      homEquiv_naturality_right := fun v f ↦ cotensorRightOpAdj_right Y v f }

/-- Forward hom-bijection formula for `cotensorRightOpAdj Y`. -/
@[grind =]
lemma cotensorRightOpAdj_homEquiv_apply (Y : C) {K : SSet.{v}} {Z : Cᵒᵖ}
    (v : op (cotensorObj K Y) ⟶ Z) :
    (cotensorRightOpAdj Y).homEquiv K Z v =
      cotensorCounit K Y ≫ eHomWhiskerRight SSet.{v} v.unop Y := by
  simp only [cotensorRightOpAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The unit of `cotensorRightOpAdj Y` at `K` is `cotensorCounit K Y`. -/
@[simp, grind =]
lemma cotensorRightOpAdj_unit_app (Y : C) (K : SSet.{v}) :
    (cotensorRightOpAdj Y).unit.app K = cotensorCounit K Y := by
  dsimp [cotensorRightOpAdj]
  exact IsSimplicialCotensor.homEquiv_id (cotensorCounit K Y)

end CotensorFunctorAndAdjunction

section TwoVariableAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  [HasSimplicialTensors C] [HasSimplicialCotensors C]

/-- Canonical enriched isomorphism `sHom (tensorObj K X) Y ≅ sHom X (cotensorObj K Y)`. -/
noncomputable def tensorCotensorSHomIso (K : SSet.{v}) (X Y : C) :
    sHom (tensorObj K X) Y ≅ sHom X (cotensorObj K Y) :=
  IsSimplicialTensor.sHomIso (tensorUnit K X) Y ≪≫
    (IsSimplicialCotensor.sHomIso (cotensorCounit K Y) X).symm

/-- Postcomposing `(tensorCotensorSHomIso K X Y).hom` with `cotensorComparison` recovers
`tensorComparison`. -/
@[reassoc (attr := simp), grind =]
lemma tensorCotensorSHomIso_hom_comp_cotensorComparison (K : SSet.{v}) (X Y : C) :
    (tensorCotensorSHomIso K X Y).hom ≫ cotensorComparison (cotensorCounit K Y) X =
      tensorComparison (tensorUnit K X) Y := by
  dsimp [tensorCotensorSHomIso]
  rw [Category.assoc, IsSimplicialCotensor.sHomIso_inv_comp_cotensorComparison, Category.comp_id,
    IsSimplicialTensor.sHomIso_hom]

/-- Enriched naturality of `tensorCotensorSHomIso K X Y` in `Y : C`. -/
@[reassoc]
theorem eHomWhiskerLeft_tensorCotensorSHomIso_hom (K : SSet.{v}) (X : C) {Y Y' : C}
    (g : Y ⟶ Y') :
    eHomWhiskerLeft SSet.{v} (tensorObj K X) g ≫ (tensorCotensorSHomIso K X Y').hom =
      (tensorCotensorSHomIso K X Y).hom ≫
        eHomWhiskerLeft SSet.{v} X ((cotensorBifunctor.obj (op K)).map g) := by
  dsimp only [cotensorBifunctor]
  rw [← cancel_mono (cotensorComparison (cotensorCounit K Y') X), Category.assoc, Category.assoc,
    tensorCotensorSHomIso_hom_comp_cotensorComparison, eHomWhiskerLeft_tensorComparison,
    ← cotensorComparison_eHomWhiskerRight, cotensorCounit_comp_eHomWhiskerRight_cotensorMap,
    Category.id_comp, cotensorComparison_eHomWhiskerLeft,
    tensorCotensorSHomIso_hom_comp_cotensorComparison_assoc]

/-- Enriched naturality of `tensorCotensorSHomIso K X Y` in `X : C`. -/
@[reassoc]
theorem eHomWhiskerRight_tensorCotensorSHomIso_hom (K : SSet.{v}) {X' X : C}
    (f : X' ⟶ X) (Y : C) :
    eHomWhiskerRight SSet.{v} ((tensorBifunctor.obj K).map f) Y ≫
        (tensorCotensorSHomIso K X' Y).hom =
      (tensorCotensorSHomIso K X Y).hom ≫ eHomWhiskerRight SSet.{v} f (cotensorObj K Y) := by
  dsimp only [tensorBifunctor]
  rw [← cancel_mono (cotensorComparison (cotensorCounit K Y) X'), Category.assoc, Category.assoc,
    tensorCotensorSHomIso_hom_comp_cotensorComparison, ← tensorComparison_eHomWhiskerLeft,
    tensorUnit_comp_eHomWhiskerLeft_tensorMap, Category.id_comp, tensorComparison_eHomWhiskerRight,
    eHomWhiskerRight_cotensorComparison, tensorCotensorSHomIso_hom_comp_cotensorComparison_assoc]

/-- Enriched extranaturality of `tensorCotensorSHomIso K X Y` in `K : SSet`. -/
@[reassoc]
theorem tensorCotensorSHomIso_hom_naturality_sSet {K L : SSet.{v}} (φ : K ⟶ L) (X Y : C) :
    eHomWhiskerRight SSet.{v} ((tensorBifunctor.map φ).app X) Y ≫
        (tensorCotensorSHomIso K X Y).hom =
      (tensorCotensorSHomIso L X Y).hom ≫
        eHomWhiskerLeft SSet.{v} X ((cotensorBifunctor.map φ.op).app Y) := by
  dsimp only [tensorBifunctor, cotensorBifunctor]
  rw [← cancel_mono (cotensorComparison (cotensorCounit K Y) X), Category.assoc, Category.assoc,
    tensorCotensorSHomIso_hom_comp_cotensorComparison, ← tensorComparison_eHomWhiskerLeft,
    tensorUnit_comp_eHomWhiskerLeft_tensorMap, eHomWhiskerRight_id, Category.comp_id,
    tensorComparison_precomp, ← cotensorComparison_eHomWhiskerRight,
    cotensorCounit_comp_eHomWhiskerRight_cotensorMap, eHomWhiskerLeft_id, Category.comp_id,
    cotensorComparison_precomp, tensorCotensorSHomIso_hom_comp_cotensorComparison_assoc]
  rfl

private lemma tensorCotensorAdj_left_symm (K : SSet.{v}) {X' X Y : C}
    (f : X' ⟶ X) (v : X ⟶ cotensorObj K Y) :
    ((IsSimplicialTensor.homEquiv (tensorUnit K X') Y).trans
        (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) X').symm).symm (f ≫ v) =
      tensorMap (𝟙 K) f ≫ ((IsSimplicialTensor.homEquiv (tensorUnit K X) Y).trans
        (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) X).symm).symm v := by
  apply IsSimplicialTensor.hom_ext (tensorUnit K X')
  dsimp only [Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [IsSimplicialTensor.unit_comp_eHomWhiskerLeft_homEquiv_symm, eHomWhiskerLeft_comp,
    tensorUnit_comp_eHomWhiskerLeft_tensorMap_assoc, Category.id_comp, ← eHom_whisker_exchange,
    ← Category.assoc (tensorUnit K X), IsSimplicialTensor.unit_comp_eHomWhiskerLeft_homEquiv_symm,
    IsSimplicialCotensor.homEquiv_comp, IsSimplicialCotensor.homEquiv_apply, Category.assoc]

private lemma tensorCotensorAdj_right (K : SSet.{v}) {X Y Y' : C}
    (u : tensorObj K X ⟶ Y) (g : Y ⟶ Y') :
    ((IsSimplicialTensor.homEquiv (tensorUnit K X) Y').trans
        (IsSimplicialCotensor.homEquiv (cotensorCounit K Y') X).symm) (u ≫ g) =
      ((IsSimplicialTensor.homEquiv (tensorUnit K X) Y).trans
        (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) X).symm) u ≫ cotensorMap (𝟙 K) g := by
  apply IsSimplicialCotensor.hom_ext (cotensorCounit K Y')
  dsimp only [Equiv.trans_apply]
  rw [IsSimplicialCotensor.counit_comp_eHomWhiskerRight_homEquiv_symm, eHomWhiskerRight_comp,
    cotensorCounit_comp_eHomWhiskerRight_cotensorMap_assoc, Category.id_comp, eHom_whisker_exchange,
    ← Category.assoc (cotensorCounit K Y),
    IsSimplicialCotensor.counit_comp_eHomWhiskerRight_homEquiv_symm,
    IsSimplicialTensor.homEquiv_comp]

/-- Ordinary adjunction `K ⊗ (-) ⊣ (-)^K : C ⥤ C` for each `K : SSet`. -/
noncomputable def tensorCotensorAdj (K : SSet.{v}) :
    (tensorBifunctor (C := C)).obj K ⊣ (cotensorBifunctor (C := C)).obj (op K) :=
  Adjunction.mkOfHomEquiv
    (F := (tensorBifunctor (C := C)).obj K) (G := (cotensorBifunctor (C := C)).obj (op K))
    { homEquiv := fun X Y ↦ (IsSimplicialTensor.homEquiv (tensorUnit K X) Y).trans
        (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) X).symm
      homEquiv_naturality_left_symm := fun f v ↦ tensorCotensorAdj_left_symm K f v
      homEquiv_naturality_right := fun u g ↦ tensorCotensorAdj_right K u g }

/-- `(tensorCotensorAdj K).homEquiv X Y` agrees on `0`-simplices with `tensorCotensorSHomIso`. -/
@[simp, grind =]
theorem homEquiv'_tensorCotensorAdj_homEquiv (K : SSet.{v}) {X Y : C}
    (u : tensorObj K X ⟶ Y) :
    homEquiv' X (cotensorObj K Y) ((tensorCotensorAdj (C := C) K).homEquiv X Y u) =
      (tensorCotensorSHomIso K X Y).hom.app (op ⦋0⦌) (homEquiv' (tensorObj K X) Y u) := by
  have heq : (tensorCotensorAdj (C := C) K).homEquiv X Y u =
      (IsSimplicialCotensor.homEquiv (cotensorCounit K Y) X).symm
        (IsSimplicialTensor.homEquiv (tensorUnit K X) Y u) := by
    simp only [tensorCotensorAdj, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [heq, IsSimplicialCotensor.homEquiv_symm_apply, Equiv.apply_symm_apply,
    IsSimplicialTensor.homEquiv_apply, ← ihomObj₀Equiv_tensorComparison_app_homEquiv',
    Equiv.symm_apply_apply]
  rfl

/-- `(tensorCotensorAdj K).homEquiv` equals the `0`-simplex bijection of `tensorCotensorSHomIso`. -/
theorem tensorCotensorAdj_homEquiv_eq (K : SSet.{v}) (X Y : C) :
    (tensorCotensorAdj (C := C) K).homEquiv X Y = (homEquiv' (tensorObj K X) Y).trans
      (((tensorCotensorSHomIso K X Y).app (op ⦋0⦌)).toEquiv.trans
        (homEquiv' X (cotensorObj K Y)).symm) := by
  ext u
  dsimp only [tensorBifunctor] at u
  apply (homEquiv' X (cotensorObj K Y)).injective
  exact (homEquiv'_tensorCotensorAdj_homEquiv K u).trans (Equiv.apply_symm_apply _ _).symm

end TwoVariableAdjunction

/-! ### 4. Cylinder and Path-Object Characterizations of Simplicial Homotopies -/

section CylinderAndPath

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Initial endpoint inclusion `i₀ : X ⟶ T` of `η : Δ[1] ⟶ sHom X T`, classified by `δ 1 ≫ η`. -/
noncomputable def cylinderInl {X T : C} (η : Δ[1] ⟶ sHom X T) : X ⟶ T :=
  (homEquiv' X T).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ η))

/-- Definitional formula for `cylinderInl η`. -/
lemma cylinderInl_def {X T : C} (η : Δ[1] ⟶ sHom X T) :
    cylinderInl η =
      (homEquiv' X T).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ η)) :=
  by rfl

/-- Under `homEquiv'`, `cylinderInl η` corresponds to `SSet.yonedaEquiv (δ 1 ≫ η)`. -/
@[simp, grind =]
lemma homEquiv'_cylinderInl {X T : C} (η : Δ[1] ⟶ sHom X T) :
    homEquiv' X T (cylinderInl η) = SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ η) :=
  Equiv.apply_symm_apply _ _

/-- Terminal endpoint inclusion `i₁ : X ⟶ T` of `η : Δ[1] ⟶ sHom X T`, classified by `δ 0 ≫ η`. -/
noncomputable def cylinderInr {X T : C} (η : Δ[1] ⟶ sHom X T) : X ⟶ T :=
  (homEquiv' X T).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ η))

/-- Definitional formula for `cylinderInr η`. -/
lemma cylinderInr_def {X T : C} (η : Δ[1] ⟶ sHom X T) :
    cylinderInr η =
      (homEquiv' X T).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ η)) :=
  by rfl

/-- Under `homEquiv'`, `cylinderInr η` corresponds to `SSet.yonedaEquiv (δ 0 ≫ η)`. -/
@[simp, grind =]
lemma homEquiv'_cylinderInr {X T : C} (η : Δ[1] ⟶ sHom X T) :
    homEquiv' X T (cylinderInr η) = SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ η) :=
  Equiv.apply_symm_apply _ _

private lemma sHom_δ_one_tensor {X T Y : C} (η : Δ[1] ⟶ sHom X T) (h : T ⟶ Y) :
    (sHom X Y).δ 1 (SSet.yonedaEquiv (η ≫ eHomWhiskerLeft SSet.{v} X h)) =
      homEquiv' X Y (cylinderInl η ≫ h) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
    ← homEquiv'_cylinderInl, eHomWhiskerLeft_app_zero]

private lemma sHom_δ_zero_tensor {X T Y : C} (η : Δ[1] ⟶ sHom X T) (h : T ⟶ Y) :
    (sHom X Y).δ 0 (SSet.yonedaEquiv (η ≫ eHomWhiskerLeft SSet.{v} X h)) =
      homEquiv' X Y (cylinderInr η ≫ h) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
    ← homEquiv'_cylinderInr, eHomWhiskerLeft_app_zero]

/-- Cylinder characterization: when `(T, η)` exhibits `Δ[1] ⊗ X`, morphisms `T ⟶ Y` with endpoints
`f, g` correspond bijectively to edges in `sHom X Y` from `homEquiv' X Y f` to `homEquiv' X Y g`. -/
noncomputable def cylinderEdgeEquiv {X T Y : C} (η : Δ[1] ⟶ sHom X T) [IsSimplicialTensor η]
    (f g : X ⟶ Y) :
    { h : T ⟶ Y // cylinderInl η ≫ h = f ∧ cylinderInr η ≫ h = g } ≃
      (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g) where
  toFun h := SSet.Edge.mk (SSet.yonedaEquiv (IsSimplicialTensor.homEquiv η Y h.1))
    (by rw [IsSimplicialTensor.homEquiv_apply, sHom_δ_one_tensor, h.2.1])
    (by rw [IsSimplicialTensor.homEquiv_apply, sHom_δ_zero_tensor, h.2.2])
  invFun e := ⟨(IsSimplicialTensor.homEquiv η Y).symm (SSet.yonedaEquiv.symm e.edge),
    ⟨(homEquiv' X Y).injective (by
      rw [← sHom_δ_one_tensor, IsSimplicialTensor.unit_comp_eHomWhiskerLeft_homEquiv_symm,
        Equiv.apply_symm_apply, e.src_eq]),
     (homEquiv' X Y).injective (by
      rw [← sHom_δ_zero_tensor, IsSimplicialTensor.unit_comp_eHomWhiskerLeft_homEquiv_symm,
        Equiv.apply_symm_apply, e.tgt_eq])⟩⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := SSet.Edge.ext (by simp)

/-- Underlying `1`-simplex of `cylinderEdgeEquiv η f g h`. -/
@[simp, grind =]
lemma cylinderEdgeEquiv_apply_edge {X T Y : C} (η : Δ[1] ⟶ sHom X T)
    [IsSimplicialTensor η] (f g : X ⟶ Y)
    (h : { h : T ⟶ Y // cylinderInl η ≫ h = f ∧ cylinderInr η ≫ h = g }) :
    (cylinderEdgeEquiv η f g h).edge = SSet.yonedaEquiv (η ≫ eHomWhiskerLeft SSet.{v} X h.1) :=
  by rfl

/-- Underlying morphism `T ⟶ Y` of `(cylinderEdgeEquiv η f g).symm e`. -/
@[simp, grind =]
lemma cylinderEdgeEquiv_symm_apply_coe {X T Y : C} (η : Δ[1] ⟶ sHom X T)
    [IsSimplicialTensor η] (f g : X ⟶ Y)
    (e : (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g)) :
    ((cylinderEdgeEquiv η f g).symm e).1 =
      (IsSimplicialTensor.homEquiv η Y).symm (SSet.yonedaEquiv.symm e.edge) :=
  by rfl

/-- Initial endpoint projection `p₀ : P ⟶ Y` of `ε : Δ[1] ⟶ sHom P Y`, classified by `δ 1 ≫ ε`. -/
noncomputable def pathFst {P Y : C} (ε : Δ[1] ⟶ sHom P Y) : P ⟶ Y :=
  (homEquiv' P Y).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ ε))

/-- Definitional formula for `pathFst ε`. -/
lemma pathFst_def {P Y : C} (ε : Δ[1] ⟶ sHom P Y) :
    pathFst ε =
      (homEquiv' P Y).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ ε)) :=
  by rfl

/-- Under `homEquiv'`, `pathFst ε` corresponds to `SSet.yonedaEquiv (δ 1 ≫ ε)`. -/
@[simp, grind =]
lemma homEquiv'_pathFst {P Y : C} (ε : Δ[1] ⟶ sHom P Y) :
    homEquiv' P Y (pathFst ε) = SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ ε) :=
  Equiv.apply_symm_apply _ _

/-- Terminal endpoint projection `p₁ : P ⟶ Y` of `ε : Δ[1] ⟶ sHom P Y`, classified by `δ 0 ≫ ε`. -/
noncomputable def pathSnd {P Y : C} (ε : Δ[1] ⟶ sHom P Y) : P ⟶ Y :=
  (homEquiv' P Y).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ ε))

/-- Definitional formula for `pathSnd ε`. -/
lemma pathSnd_def {P Y : C} (ε : Δ[1] ⟶ sHom P Y) :
    pathSnd ε =
      (homEquiv' P Y).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ ε)) :=
  by rfl

/-- Under `homEquiv'`, `pathSnd ε` corresponds to `SSet.yonedaEquiv (δ 0 ≫ ε)`. -/
@[simp, grind =]
lemma homEquiv'_pathSnd {P Y : C} (ε : Δ[1] ⟶ sHom P Y) :
    homEquiv' P Y (pathSnd ε) = SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ ε) :=
  Equiv.apply_symm_apply _ _

private lemma sHom_δ_one_cotensor {X P Y : C} (ε : Δ[1] ⟶ sHom P Y) (h : X ⟶ P) :
    (sHom X Y).δ 1 (SSet.yonedaEquiv (ε ≫ eHomWhiskerRight SSet.{v} h Y)) =
      homEquiv' X Y (h ≫ pathFst ε) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
    ← homEquiv'_pathFst, eHomWhiskerRight_app_zero]

private lemma sHom_δ_zero_cotensor {X P Y : C} (ε : Δ[1] ⟶ sHom P Y) (h : X ⟶ P) :
    (sHom X Y).δ 0 (SSet.yonedaEquiv (ε ≫ eHomWhiskerRight SSet.{v} h Y)) =
      homEquiv' X Y (h ≫ pathSnd ε) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
    ← homEquiv'_pathSnd, eHomWhiskerRight_app_zero]

/-- Path-object characterization: when `(P, ε)` exhibits `Y^{Δ[1]}`, morphisms `X ⟶ P` over `f, g`
correspond bijectively to edges in `sHom X Y` from `homEquiv' X Y f` to `homEquiv' X Y g`. -/
noncomputable def pathEdgeEquiv {X P Y : C} (ε : Δ[1] ⟶ sHom P Y) [IsSimplicialCotensor ε]
    (f g : X ⟶ Y) :
    { h : X ⟶ P // h ≫ pathFst ε = f ∧ h ≫ pathSnd ε = g } ≃
      (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g) where
  toFun h := SSet.Edge.mk (SSet.yonedaEquiv (IsSimplicialCotensor.homEquiv ε X h.1))
    (by rw [IsSimplicialCotensor.homEquiv_apply, sHom_δ_one_cotensor, h.2.1])
    (by rw [IsSimplicialCotensor.homEquiv_apply, sHom_δ_zero_cotensor, h.2.2])
  invFun e := ⟨(IsSimplicialCotensor.homEquiv ε X).symm (SSet.yonedaEquiv.symm e.edge),
    ⟨(homEquiv' X Y).injective (by
      rw [← sHom_δ_one_cotensor, IsSimplicialCotensor.counit_comp_eHomWhiskerRight_homEquiv_symm,
        Equiv.apply_symm_apply, e.src_eq]),
     (homEquiv' X Y).injective (by
      rw [← sHom_δ_zero_cotensor, IsSimplicialCotensor.counit_comp_eHomWhiskerRight_homEquiv_symm,
        Equiv.apply_symm_apply, e.tgt_eq])⟩⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := SSet.Edge.ext (by simp)

/-- Underlying `1`-simplex of `pathEdgeEquiv ε f g h`. -/
@[simp, grind =]
lemma pathEdgeEquiv_apply_edge {X P Y : C} (ε : Δ[1] ⟶ sHom P Y)
    [IsSimplicialCotensor ε] (f g : X ⟶ Y)
    (h : { h : X ⟶ P // h ≫ pathFst ε = f ∧ h ≫ pathSnd ε = g }) :
    (pathEdgeEquiv ε f g h).edge = SSet.yonedaEquiv (ε ≫ eHomWhiskerRight SSet.{v} h.1 Y) :=
  by rfl

/-- Underlying morphism `X ⟶ P` of `(pathEdgeEquiv ε f g).symm e`. -/
@[simp, grind =]
lemma pathEdgeEquiv_symm_apply_coe {X P Y : C} (ε : Δ[1] ⟶ sHom P Y)
    [IsSimplicialCotensor ε] (f g : X ⟶ Y)
    (e : (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g)) :
    ((pathEdgeEquiv ε f g).symm e).1 =
      (IsSimplicialCotensor.homEquiv ε X).symm (SSet.yonedaEquiv.symm e.edge) :=
  by rfl

/-- Cylinder characterization of elementary simplicial homotopies (`Homotopy f g`). -/
noncomputable def cylinderHomotopyEquiv {X T Y : C} (η : Δ[1] ⟶ sHom X T) [IsSimplicialTensor η]
    (f g : X ⟶ Y) :
    { h : T ⟶ Y // cylinderInl η ≫ h = f ∧ cylinderInr η ≫ h = g } ≃ Homotopy f g :=
  (cylinderEdgeEquiv η f g).trans (Homotopy.edgeEquiv f g).symm

/-- Underlying `1`-simplex of `cylinderHomotopyEquiv η f g h`. -/
@[simp, grind =]
lemma cylinderHomotopyEquiv_apply_edge {X T Y : C} (η : Δ[1] ⟶ sHom X T)
    [IsSimplicialTensor η] (f g : X ⟶ Y)
    (h : { h : T ⟶ Y // cylinderInl η ≫ h = f ∧ cylinderInr η ≫ h = g }) :
    (cylinderHomotopyEquiv η f g h).edge = SSet.yonedaEquiv (η ≫ eHomWhiskerLeft SSet.{v} X h.1) :=
  by rfl

/-- Underlying morphism `T ⟶ Y` of `(cylinderHomotopyEquiv η f g).symm H`. -/
@[simp, grind =]
lemma cylinderHomotopyEquiv_symm_apply_coe {X T Y : C} (η : Δ[1] ⟶ sHom X T)
    [IsSimplicialTensor η] (f g : X ⟶ Y) (H : Homotopy f g) :
    ((cylinderHomotopyEquiv η f g).symm H).1 =
      (IsSimplicialTensor.homEquiv η Y).symm (SSet.yonedaEquiv.symm H.edge) :=
  by rfl

/-- Path-object characterization of elementary simplicial homotopies (`Homotopy f g`). -/
noncomputable def pathHomotopyEquiv {X P Y : C} (ε : Δ[1] ⟶ sHom P Y) [IsSimplicialCotensor ε]
    (f g : X ⟶ Y) :
    { h : X ⟶ P // h ≫ pathFst ε = f ∧ h ≫ pathSnd ε = g } ≃ Homotopy f g :=
  (pathEdgeEquiv ε f g).trans (Homotopy.edgeEquiv f g).symm

/-- Underlying `1`-simplex of `pathHomotopyEquiv ε f g h`. -/
@[simp, grind =]
lemma pathHomotopyEquiv_apply_edge {X P Y : C} (ε : Δ[1] ⟶ sHom P Y)
    [IsSimplicialCotensor ε] (f g : X ⟶ Y)
    (h : { h : X ⟶ P // h ≫ pathFst ε = f ∧ h ≫ pathSnd ε = g }) :
    (pathHomotopyEquiv ε f g h).edge = SSet.yonedaEquiv (ε ≫ eHomWhiskerRight SSet.{v} h.1 Y) :=
  by rfl

/-- Underlying morphism `X ⟶ P` of `(pathHomotopyEquiv ε f g).symm H`. -/
@[simp, grind =]
lemma pathHomotopyEquiv_symm_apply_coe {X P Y : C} (ε : Δ[1] ⟶ sHom P Y)
    [IsSimplicialCotensor ε] (f g : X ⟶ Y) (H : Homotopy f g) :
    ((pathHomotopyEquiv ε f g).symm H).1 =
      (IsSimplicialCotensor.homEquiv ε X).symm (SSet.yonedaEquiv.symm H.edge) :=
  by rfl

end CylinderAndPath

/-! ### 5. Examples and Counterexamples -/

section Counterexamples

private abbrev emptySSet : SSet.{v} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{v + 1}

private noncomputable def emptySSetHom (M : SSet.{v}) : emptySSet.{v} ⟶ M where
  app _ := ↾PEmpty.elim
  naturality _ _ _ := by ext ⟨⟩

/-- `SSet.{v}` is nontrivial and admits all simplicial tensors and cotensors. -/
theorem exists_nontrivial_hasSimplicialTensors_and_cotensors :
    Nontrivial SSet.{v} ∧ HasSimplicialTensors SSet.{v} ∧ HasSimplicialCotensors SSet.{v} :=
  ⟨⟨emptySSet.{v}, (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{v + 1}, fun h ↦
      PEmpty.elim (cast (congrArg (fun K : SSet.{v} ↦ K _⦋0⦌) h).symm PUnit.unit)⟩,
    inferInstance, inferInstance⟩

/-- Not every simplicial morphism `K ⟶ sHom X T` in `SSet.{v}` exhibits a simplicial tensor. -/
theorem exists_not_isSimplicialTensor_sSet :
    ∃ (K X T : SSet.{v}) (η : K ⟶ sHom X T), ¬ IsSimplicialTensor η :=
  ⟨emptySSet.{v}, 𝟙_ SSet.{v}, 𝟙_ SSet.{v}, emptySSetHom _, fun h ↦ PEmpty.elim
    (((@IsSimplicialTensor.homEquiv SSet.{v} _ _ emptySSet.{v} (𝟙_ SSet.{v}) (𝟙_ SSet.{v})
      (emptySSetHom _) h emptySSet.{v}).symm (emptySSetHom _)).app (op ⦋0⦌) PUnit.unit)⟩

/-- Not every simplicial morphism `K ⟶ sHom P Y` in `SSet.{v}` exhibits a simplicial cotensor. -/
theorem exists_not_isSimplicialCotensor_sSet :
    ∃ (K P Y : SSet.{v}) (ε : K ⟶ sHom P Y), ¬ IsSimplicialCotensor ε :=
  ⟨emptySSet.{v}, emptySSet.{v}, 𝟙_ SSet.{v}, emptySSetHom _, fun h ↦ PEmpty.elim
    (((@IsSimplicialCotensor.homEquiv SSet.{v} _ _ emptySSet.{v} emptySSet.{v} (𝟙_ SSet.{v})
      (emptySSetHom _) h (𝟙_ SSet.{v})).symm (emptySSetHom _)).app (op ⦋0⦌) PUnit.unit)⟩

/-- Discrete two-object ordinary category (`ULift.{u} Bool`) with `Type v`-sized hom-sets, used as
the base category for `DiscreteBoolSimplicial`. -/
@[ext] structure DiscreteBoolCat : Type u where
  /-- Underlying lifted Boolean object. -/
  as : ULift.{u} Bool

/-- `DiscreteBoolCat` has two distinct objects `false` and `true`. -/
instance instNontrivialDiscreteBoolCat : Nontrivial DiscreteBoolCat.{u} :=
  ⟨⟨⟨.up false⟩, ⟨.up true⟩, fun h ↦ Bool.false_ne_true (ULift.up.inj (congrArg (·.as) h))⟩⟩

/-- Discrete `Category.{v}` structure on `DiscreteBoolCat.{u}`. -/
instance instCategoryDiscreteBoolCat : Category.{v} DiscreteBoolCat.{u} where
  Hom x y := ULift.{v} (PLift (x.as.down = y.as.down))
  id _ := .up (.up rfl)
  comp f g := .up (.up (f.down.down.trans g.down.down))

/-- Discrete two-object `SimplicialCategory` (`DiscreteEnriched DiscreteBoolCat`), inheriting its
`Nontrivial`, `Category`, and `SimplicialCategory` instances from `DiscreteEnriched`. -/
abbrev DiscreteBoolSimplicial : Type u := DiscreteEnriched DiscreteBoolCat.{u}

/-- `DiscreteBoolSimplicial` is not tensored over `SSet`. -/
theorem not_hasSimplicialTensors_discreteBoolSimplicial :
    ¬ HasSimplicialTensors.{v, u} DiscreteBoolSimplicial.{u} := fun h ↦ by
  obtain ⟨T, η, hη⟩ := h.exists_simplicialTensor emptySSet (.of ⟨.up false⟩)
  let u₀ := (@IsSimplicialTensor.homEquiv _ _ _ _ _ _ η hη (.of ⟨.up false⟩)).symm (emptySSetHom _)
  let u₁ := (@IsSimplicialTensor.homEquiv _ _ _ _ _ _ η hη (.of ⟨.up true⟩)).symm (emptySSetHom _)
  exact Bool.false_ne_true (u₀.down.down.symm.trans u₁.down.down)

/-- `DiscreteBoolSimplicial` is not cotensored over `SSet`. -/
theorem not_hasSimplicialCotensors_discreteBoolSimplicial :
    ¬ HasSimplicialCotensors.{v, u} DiscreteBoolSimplicial.{u} := fun h ↦ by
  obtain ⟨P, ε, hε⟩ := h.exists_simplicialCotensor emptySSet (.of ⟨.up false⟩)
  let v₀ := (@IsSimplicialCotensor.homEquiv _ _ _ _ _ _ ε hε (.of ⟨.up false⟩)).symm
    (emptySSetHom _)
  let v₁ := (@IsSimplicialCotensor.homEquiv _ _ _ _ _ _ ε hε (.of ⟨.up true⟩)).symm
    (emptySSetHom _)
  exact Bool.false_ne_true (v₀.down.down.trans v₁.down.down.symm)

end Counterexamples

end PaperLib.CategoryTheory.SimplicialCategory
