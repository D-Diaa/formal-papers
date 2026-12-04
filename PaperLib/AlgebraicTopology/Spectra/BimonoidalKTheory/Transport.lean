/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.BimonoidalKTheory.Defs

/-!
# Faithful Induction and Equivalence Transport for Symmetric Bimonoidal Categories

This module establishes faithful induction
(`PaperLib.CategoryTheory.SymmBimonoidalCategory.ofFaithful`), fully faithful pullback
(`PaperLib.CategoryTheory.SymmBimonoidalCategory.ofFullyFaithful`), and equivalence transport
(`PaperLib.CategoryTheory.SymmBimonoidalCategory.ofEquivalence`) for tight symmetric bimonoidal
categories, upgrading both halves of a categorical equivalence `e : C ≌ D` to strong symmetric
bimonoidal functors connected to the identity functors by symmetric bimonoidal natural
isomorphisms.

## Main definitions

* `PaperLib.CategoryTheory.SymmBimonoidalCategory.ofFaithful`: induces all Laplaza coherence
  axioms on `D` along a faithful functor `F : D ⥤ C` intertwining the additive and multiplicative
  symmetric monoidal structures, zero absorptions, and distributivities.
* `PaperLib.CategoryTheory.SymmBimonoidalCategory.ofFullyFaithful`: pulls back zero absorptions
  and distributivities along a fully faithful functor `F : D ⥤ C` via `Functor.preimageIso`.
* `PaperLib.CategoryTheory.SymmBimonoidalCategory.ofEquivalence`: transports a
  `SymmBimonoidalCategory` structure along a categorical equivalence `e : C ≌ D`.
* `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.ofNatIso`: transfers strong symmetric
  bimonoidal structure across a compatible natural isomorphism.
* `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.ofCompFaithful`: cancels a postcomposed
  faithful strong symmetric bimonoidal functor to upgrade a functor equipped with additive and
  multiplicative strong symmetric monoidal structures.
* `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.ofEquivalenceFunctor`,
  `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.ofEquivalenceInverse`,
  `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.ofEquivalenceUnitNatIso`,
  `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.ofEquivalenceCounitNatIso`: upgrades
  `e.functor`, `e.inverse`, `e.unitIso`, and `e.counitIso` to a strong symmetric bimonoidal
  equivalence.

## Main results

* `PaperLib.CategoryTheory.SymmBimonoidalCategory.ofFullyFaithful_map_leftZeroMul` and
  `PaperLib.CategoryTheory.SymmBimonoidalCategory.ofFullyFaithful_map_leftDistrib`: compatibility
  of the pulled-back zero absorber and left distributor with the ambient fully faithful functor.
* `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.toFunctor_ofNatIso`,
  `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.toFunctor_ofCompFaithful`,
  `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.toFunctor_ofEquivalenceInverse`,
  `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.toFunctor_ofEquivalenceFunctor`,
  `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.iso_ofEquivalenceUnitNatIso`, and
  `PaperLib.CategoryTheory.StrongSymmBimonoidalFunctor.iso_ofEquivalenceCounitNatIso`:
  underlying functor and natural isomorphism identifications for the transported structures.

## References

* Miguel L. Laplaza, *Coherence for distributivity*, in *Coherence in Categories*, Lecture Notes
  in Mathematics, vol. 281, Springer, 1972, pp. 29–65, DOI `10.1007/bfb0059555`.
* A. D. Elmendorf and M. A. Mandell, *Rings, modules, and algebras in infinite loop space
  theory*, Advances in Mathematics 205 (2006), no. 1, 163–228, DOI `10.1016/j.aim.2005.07.007`.
* Niles Johnson and Donald Yau, *Bimonoidal Categories, E_n-Monoidal Categories, and Algebraic
  K-Theory*, Mathematical Surveys and Monographs, vol. 285, American Mathematical Society, 2024,
  DOI `10.1090/surv/285`.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.MonoidalCategory

/-! ### 1. Inducing `SymmBimonoidalCategory` along a faithful functor -/

namespace SymmBimonoidalCategory

section Faithful

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [SymmBimonoidalCategory C]
  (F : D ⥤ C) [F.Faithful]
  (addD mulD : SymmMonoidal D)
  (F_add : StrongSymmMonoidal addD (add (C := C)) F)
  (F_mul : StrongSymmMonoidal mulD (mul (C := C)) F)
  (leftZeroMulD : ∀ X : D, mulD.tensorObj addD.tensorUnit X ≅ addD.tensorUnit)
  (rightZeroMulD : ∀ X : D, mulD.tensorObj X addD.tensorUnit ≅ addD.tensorUnit)
  (leftDistribD : ∀ X Y Z : D,
    mulD.tensorObj X (addD.tensorObj Y Z) ≅
      addD.tensorObj (mulD.tensorObj X Y) (mulD.tensorObj X Z))
  (rightDistribD : ∀ X Y Z : D,
    mulD.tensorObj (addD.tensorObj X Y) Z ≅
      addD.tensorObj (mulD.tensorObj X Z) (mulD.tensorObj Y Z))

/-- Induce a tight symmetric bimonoidal category structure on `D` along a faithful functor
`F : D ⥤ C` into a tight symmetric bimonoidal category `C`, given additive and multiplicative
strong symmetric monoidal structures on `F` intertwining zero absorptions and distributivities. -/
@[expose, instance_reducible]
def ofFaithful
    (h_leftZeroMul : ∀ X : D,
      (mul (C := C)).whiskerRight F_add.εIso.hom (F.obj X) ≫
          (F_mul.μIso addD.tensorUnit X).hom ≫ F.map (leftZeroMulD X).hom =
        (leftZeroMul (F.obj X)).hom ≫ F_add.εIso.hom)
    (h_rightZeroMul : ∀ X : D,
      (mul (C := C)).whiskerLeft (F.obj X) F_add.εIso.hom ≫
          (F_mul.μIso X addD.tensorUnit).hom ≫ F.map (rightZeroMulD X).hom =
        (rightZeroMul (F.obj X)).hom ≫ F_add.εIso.hom)
    (h_leftDistrib : ∀ X Y Z : D,
      (mul (C := C)).whiskerLeft (F.obj X) (F_add.μIso Y Z).hom ≫
          (F_mul.μIso X (addD.tensorObj Y Z)).hom ≫ F.map (leftDistribD X Y Z).hom =
        (leftDistrib (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
          (add (C := C)).tensorHom (F_mul.μIso X Y).hom (F_mul.μIso X Z).hom ≫
          (F_add.μIso (mulD.tensorObj X Y) (mulD.tensorObj X Z)).hom)
    (h_rightDistrib : ∀ X Y Z : D,
      (mul (C := C)).whiskerRight (F_add.μIso X Y).hom (F.obj Z) ≫
          (F_mul.μIso (addD.tensorObj X Y) Z).hom ≫ F.map (rightDistribD X Y Z).hom =
        (rightDistrib (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
          (add (C := C)).tensorHom (F_mul.μIso X Z).hom (F_mul.μIso Y Z).hom ≫
          (F_add.μIso (mulD.tensorObj X Z) (mulD.tensorObj Y Z)).hom) :
    SymmBimonoidalCategory D where
  add := addD
  mul := mulD
  leftZeroMul := leftZeroMulD
  rightZeroMul := rightZeroMulD
  leftDistrib := leftDistribD
  rightDistrib := rightDistribD
  leftZeroMul_naturality {X Y} f := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight F_add.εIso.hom (F.obj X) ≫
      (F_mul.μIso addD.tensorUnit X).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [← F_mul.whiskerLeft_comm_assoc addD.tensorUnit f,
      (mul (C := C)).whisker_exchange_hom_assoc, h_leftZeroMul Y, h_leftZeroMul X,
      reassoc_of% (leftZeroMul_naturality (F.map f))]
  rightZeroMul_naturality {X Y} f := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft (F.obj X) F_add.εIso.hom ≫
      (F_mul.μIso X addD.tensorUnit).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [← F_mul.whiskerRight_comm_assoc f addD.tensorUnit,
      ← (mul (C := C)).whisker_exchange_hom_assoc, h_rightZeroMul Y, h_rightZeroMul X,
      reassoc_of% (rightZeroMul_naturality (F.map f))]
  leftDistrib_naturality {X₁ X₂ Y₁ Y₂ Z₁ Z₂} f g h := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft (F.obj X₁) (F_add.μIso Y₁ Z₁).hom ≫
      (F_mul.μIso X₁ (addD.tensorObj Y₁ Z₁)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [← F_mul.naturality_hom_assoc f (addD.tensorHom g h),
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X₁),
      ← (mul (C := C)).tensorHom_comp_hom_assoc, id_comp, ← F_add.naturality g h,
      ← comp_id (F.map f), (mul (C := C)).tensorHom_comp_hom_assoc,
      ← (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X₂),
      h_leftDistrib X₂ Y₂ Z₂, reassoc_of% (leftDistrib_naturality (F.map f) (F.map g) (F.map h)),
      ← (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X₁),
      reassoc_of% (h_leftDistrib X₁ Y₁ Z₁),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      F_mul.naturality f g, F_mul.naturality f h, (add (C := C)).tensorHom_comp_hom_assoc]
  rightDistrib_naturality {X₁ X₂ Y₁ Y₂ Z₁ Z₂} f g h := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight (F_add.μIso X₁ Y₁).hom (F.obj Z₁) ≫
      (F_mul.μIso (addD.tensorObj X₁ Y₁) Z₁).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [← F_mul.naturality_hom_assoc (addD.tensorHom f g) h,
      (mul (C := C)).whiskerRight_eq_tensorHom _ (F.obj Z₁),
      ← (mul (C := C)).tensorHom_comp_hom_assoc, id_comp, ← F_add.naturality f g,
      ← comp_id (F.map h), (mul (C := C)).tensorHom_comp_hom_assoc,
      ← (mul (C := C)).whiskerRight_eq_tensorHom _ (F.obj Z₂),
      h_rightDistrib X₂ Y₂ Z₂,
      reassoc_of% (rightDistrib_naturality (F.map f) (F.map g) (F.map h)),
      ← (mul (C := C)).whiskerRight_eq_tensorHom _ (F.obj Z₁),
      reassoc_of% (h_rightDistrib X₁ Y₁ Z₁),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      F_mul.naturality f h, F_mul.naturality g h, (add (C := C)).tensorHom_comp_hom_assoc]
  rightDistrib_braiding X Y Z := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight (F_add.μIso X Y).hom (F.obj Z) ≫
      (F_mul.μIso (addD.tensorObj X Y) Z).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_rightDistrib X Y Z),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      F_mul.braiding_comm X Z, F_mul.braiding_comm Y Z,
      (add (C := C)).tensorHom_comp_hom_assoc, reassoc_of% (rightDistrib_braiding _ _ _),
      F_mul.braiding_comm_hom_assoc (addD.tensorObj X Y) Z,
      (mul (C := C)).whiskerRight_eq_tensorHom,
      (mul (C := C)).braiding_naturality_hom_assoc (F_add.μIso X Y).hom (𝟙 (F.obj Z)),
      ← (mul (C := C)).whiskerLeft_eq_tensorHom, h_leftDistrib Z X Y]
  leftDistrib_addBraiding X Y Z := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft (F.obj X) (F_add.μIso Y Z).hom ≫
      (F_mul.μIso X (addD.tensorObj Y Z)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [← F_mul.whiskerLeft_comm_assoc X (addD.braiding Y Z).hom,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc, F_add.braiding_comm Y Z,
      (mul (C := C)).whiskerLeft_comp_hom_assoc, h_leftDistrib X Z Y,
      reassoc_of% (leftDistrib_addBraiding (F.obj X) (F.obj Y) (F.obj Z)),
      reassoc_of% (h_leftDistrib X Y Z), F_add.braiding_comm,
      (add (C := C)).braiding_naturality_hom_assoc
        (F_mul.μIso X Y).hom (F_mul.μIso X Z).hom]
  rightDistrib_addBraiding X Y Z := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight (F_add.μIso X Y).hom (F.obj Z) ≫
      (F_mul.μIso (addD.tensorObj X Y) Z).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [← F_mul.whiskerRight_comm_assoc (addD.braiding X Y).hom Z,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc, F_add.braiding_comm X Y,
      (mul (C := C)).comp_whiskerRight_hom_assoc, h_rightDistrib Y X Z,
      reassoc_of% (rightDistrib_addBraiding (F.obj X) (F.obj Y) (F.obj Z)),
      reassoc_of% (h_rightDistrib X Y Z), F_add.braiding_comm,
      (add (C := C)).braiding_naturality_hom_assoc
        (F_mul.μIso X Z).hom (F_mul.μIso Y Z).hom]
  leftDistrib_addAssoc X Y Z W := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft (F.obj X)
        ((add (C := C)).whiskerRight (F_add.μIso Y Z).hom (F.obj W)) ≫
      (mul (C := C)).whiskerLeft (F.obj X) (F_add.μIso (addD.tensorObj Y Z) W).hom ≫
      (F_mul.μIso X (addD.tensorObj (addD.tensorObj Y Z) W)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_leftDistrib X (addD.tensorObj Y Z) W),
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X)
        ((add (C := C)).whiskerRight (F_add.μIso Y Z).hom (F.obj W)),
      (add (C := C)).whiskerRight_eq_tensorHom _ (F.obj W),
      reassoc_of% (leftDistrib_naturality (𝟙 (F.obj X)) (F_add.μIso Y Z).hom (𝟙 (F.obj W))),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom]
    rw [← F_add.whiskerRight_comm_assoc (leftDistribD X Y Z).hom (mulD.tensorObj X W),
      (add (C := C)).whiskerRight_eq_tensorHom (F.map (leftDistribD X Y Z).hom),
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc, assoc,
      h_leftDistrib X Y Z, id_comp, comp_id,
      (add (C := C)).tensorHom_def_left (_ ≫ _ ≫ _) (F_mul.μIso X W).hom,
      (add (C := C)).comp_whiskerRight_hom, (add (C := C)).comp_whiskerRight_hom]
    simp only [assoc]
    rw [(add (C := C)).whisker_exchange_hom_assoc, F_add.associator_comm,
      (add (C := C)).whiskerRight_eq_tensorHom, (add (C := C)).whiskerRight_eq_tensorHom,
      (add (C := C)).whiskerLeft_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    simp only [id_comp, comp_id]
    rw [← id_comp (F_mul.μIso X W).hom, (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).whiskerRight_eq_tensorHom,
      (add (C := C)).associator_naturality_hom_assoc
        (F_mul.μIso X Y).hom (F_mul.μIso X Z).hom (F_mul.μIso X W).hom,
      reassoc_of% (leftDistrib_addAssoc (F.obj X) (F.obj Y) (F.obj Z) (F.obj W)),
      ← F_mul.whiskerLeft_comm_assoc X (addD.associator Y Z W).hom,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc, assoc,
      ← (add (C := C)).whiskerRight_eq_tensorHom, F_add.associator_comm Y Z W,
      (mul (C := C)).whiskerLeft_comp_hom_assoc, (mul (C := C)).whiskerLeft_comp_hom_assoc,
      reassoc_of% (h_leftDistrib X Y (addD.tensorObj Z W)),
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X)
        ((add (C := C)).whiskerLeft (F.obj Y) (F_add.μIso Z W).hom),
      (add (C := C)).whiskerLeft_eq_tensorHom (F.obj Y) (F_add.μIso Z W).hom,
      reassoc_of% (leftDistrib_naturality (𝟙 (F.obj X)) (𝟙 (F.obj Y)) (F_add.μIso Z W).hom),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom]
    rw [← F_add.whiskerLeft_comm (mulD.tensorObj X Y) (leftDistribD X Z W).hom,
      (add (C := C)).whiskerLeft_eq_tensorHom _ (F.map (leftDistribD X Z W).hom),
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    simp only [id_comp, comp_id, assoc]
    rw [h_leftDistrib X Z W,
      (add (C := C)).tensorHom_def_right (F_mul.μIso X Y).hom (_ ≫ _ ≫ _),
      (add (C := C)).whiskerLeft_comp_hom, (add (C := C)).whiskerLeft_comp_hom]
    simp only [assoc]
    rw [← (add (C := C)).whisker_exchange_hom_assoc, ← (add (C := C)).tensorHom_def_right_assoc]
  rightDistrib_addAssoc X Y Z W := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight
        ((add (C := C)).whiskerRight (F_add.μIso X Y).hom (F.obj Z)) (F.obj W) ≫
      (mul (C := C)).whiskerRight (F_add.μIso (addD.tensorObj X Y) Z).hom (F.obj W) ≫
      (F_mul.μIso (addD.tensorObj (addD.tensorObj X Y) Z) W).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_rightDistrib (addD.tensorObj X Y) Z W),
      (mul (C := C)).whiskerRight_eq_tensorHom
        ((add (C := C)).whiskerRight (F_add.μIso X Y).hom (F.obj Z)) (F.obj W),
      (add (C := C)).whiskerRight_eq_tensorHom _ (F.obj Z),
      reassoc_of% (rightDistrib_naturality (F_add.μIso X Y).hom (𝟙 (F.obj Z)) (𝟙 (F.obj W))),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom]
    rw [← F_add.whiskerRight_comm_assoc (rightDistribD X Y W).hom (mulD.tensorObj Z W),
      (add (C := C)).whiskerRight_eq_tensorHom (F.map (rightDistribD X Y W).hom),
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc, assoc,
      h_rightDistrib X Y W, id_comp, comp_id,
      (add (C := C)).tensorHom_def_left (_ ≫ _ ≫ _) (F_mul.μIso Z W).hom,
      (add (C := C)).comp_whiskerRight_hom, (add (C := C)).comp_whiskerRight_hom]
    simp only [assoc]
    rw [(add (C := C)).whisker_exchange_hom_assoc, F_add.associator_comm,
      (add (C := C)).whiskerRight_eq_tensorHom, (add (C := C)).whiskerRight_eq_tensorHom,
      (add (C := C)).whiskerLeft_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    simp only [id_comp, comp_id]
    rw [← id_comp (F_mul.μIso Z W).hom, (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).whiskerRight_eq_tensorHom,
      (add (C := C)).associator_naturality_hom_assoc
        (F_mul.μIso X W).hom (F_mul.μIso Y W).hom (F_mul.μIso Z W).hom,
      reassoc_of% (rightDistrib_addAssoc (F.obj X) (F.obj Y) (F.obj Z) (F.obj W)),
      ← F_mul.whiskerRight_comm_assoc (addD.associator X Y Z).hom W,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc, assoc,
      ← (add (C := C)).whiskerRight_eq_tensorHom, F_add.associator_comm X Y Z,
      (mul (C := C)).comp_whiskerRight_hom_assoc, (mul (C := C)).comp_whiskerRight_hom_assoc,
      reassoc_of% (h_rightDistrib X (addD.tensorObj Y Z) W),
      (mul (C := C)).whiskerRight_eq_tensorHom
        ((add (C := C)).whiskerLeft (F.obj X) (F_add.μIso Y Z).hom) (F.obj W),
      (add (C := C)).whiskerLeft_eq_tensorHom (F.obj X) (F_add.μIso Y Z).hom,
      reassoc_of% (rightDistrib_naturality (𝟙 (F.obj X)) (F_add.μIso Y Z).hom (𝟙 (F.obj W))),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom]
    rw [← F_add.whiskerLeft_comm (mulD.tensorObj X W) (rightDistribD Y Z W).hom,
      (add (C := C)).whiskerLeft_eq_tensorHom _ (F.map (rightDistribD Y Z W).hom),
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    simp only [id_comp, comp_id, assoc]
    rw [h_rightDistrib Y Z W,
      (add (C := C)).tensorHom_def_right (F_mul.μIso X W).hom (_ ≫ _ ≫ _),
      (add (C := C)).whiskerLeft_comp_hom, (add (C := C)).whiskerLeft_comp_hom]
    simp only [assoc]
    rw [← (add (C := C)).whisker_exchange_hom_assoc, ← (add (C := C)).tensorHom_def_right_assoc]
  leftDistrib_mulAssoc X Y Z W := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight (F_mul.μIso X Y).hom
        ((add (C := C)).tensorObj (F.obj Z) (F.obj W)) ≫
      (mul (C := C)).whiskerLeft (F.obj (mulD.tensorObj X Y)) (F_add.μIso Z W).hom ≫
      (F_mul.μIso (mulD.tensorObj X Y) (addD.tensorObj Z W)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_leftDistrib (mulD.tensorObj X Y) Z W),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      (mul (C := C)).whiskerRight_eq_tensorHom (F_mul.μIso X Y).hom _,
      ← (add (C := C)).tensorHom_id (F.obj Z) (F.obj W),
      reassoc_of% (leftDistrib_naturality (F_mul.μIso X Y).hom (𝟙 (F.obj Z)) (𝟙 (F.obj W)))]
    simp only [SymmMonoidal.tensorHom_id, ← (mul (C := C)).whiskerRight_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    rw [F_mul.associator_comm X Y Z, F_mul.associator_comm X Y W,
      (add (C := C)).tensorHom_comp_hom_assoc, (add (C := C)).tensorHom_comp_hom_assoc,
      reassoc_of% (leftDistrib_mulAssoc (F.obj X) (F.obj Y) (F.obj Z) (F.obj W)),
      (mul (C := C)).whisker_exchange_hom_assoc,
      F_mul.associator_comm_assoc X Y (addD.tensorObj Z W),
      (mul (C := C)).whiskerLeft_eq_tensorHom _ (F_add.μIso Z W).hom,
      ← (mul (C := C)).tensorHom_id (F.obj X) (F.obj Y),
      (mul (C := C)).associator_naturality_hom_assoc (𝟙 (F.obj X)) (𝟙 (F.obj Y))
        (F_add.μIso Z W).hom]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom]
    rw [← F_mul.whiskerLeft_comm_assoc X (leftDistribD Y Z W).hom,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc, assoc,
      h_leftDistrib Y Z W,
      (mul (C := C)).whiskerLeft_comp_hom_assoc, (mul (C := C)).whiskerLeft_comp_hom_assoc,
      h_leftDistrib X (mulD.tensorObj Y Z) (mulD.tensorObj Y W),
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X)
        ((add (C := C)).tensorHom (F_mul.μIso Y Z).hom (F_mul.μIso Y W).hom),
      reassoc_of% (leftDistrib_naturality (𝟙 (F.obj X)) (F_mul.μIso Y Z).hom
        (F_mul.μIso Y W).hom)]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
  rightDistrib_mulAssoc X Y Z W := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight
        ((mul (C := C)).whiskerRight (F_add.μIso X Y).hom (F.obj Z)) (F.obj W) ≫
      (mul (C := C)).whiskerRight (F_mul.μIso (addD.tensorObj X Y) Z).hom (F.obj W) ≫
      (F_mul.μIso (mulD.tensorObj (addD.tensorObj X Y) Z) W).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [← F_mul.whiskerRight_comm_assoc (rightDistribD X Y Z).hom W,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc, assoc,
      h_rightDistrib X Y Z,
      (mul (C := C)).comp_whiskerRight_hom_assoc, (mul (C := C)).comp_whiskerRight_hom_assoc,
      reassoc_of% (h_rightDistrib (mulD.tensorObj X Z) (mulD.tensorObj Y Z) W),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      (mul (C := C)).whiskerRight_eq_tensorHom
        ((add (C := C)).tensorHom (F_mul.μIso X Z).hom (F_mul.μIso Y Z).hom) (F.obj W),
      reassoc_of% (rightDistrib_naturality (F_mul.μIso X Z).hom (F_mul.μIso Y Z).hom
        (𝟙 (F.obj W)))]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    rw [F_mul.associator_comm X Z W, F_mul.associator_comm Y Z W,
      (add (C := C)).tensorHom_comp_hom_assoc, (add (C := C)).tensorHom_comp_hom_assoc,
      reassoc_of% (rightDistrib_mulAssoc (F.obj X) (F.obj Y) (F.obj Z) (F.obj W)),
      F_mul.associator_comm_assoc (addD.tensorObj X Y) Z W,
      (mul (C := C)).whiskerRight_eq_tensorHom (F_add.μIso X Y).hom (F.obj Z),
      (mul (C := C)).whiskerRight_eq_tensorHom _ (F.obj W),
      (mul (C := C)).associator_naturality_hom_assoc (F_add.μIso X Y).hom
        (𝟙 (F.obj Z)) (𝟙 (F.obj W)),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom]
    rw [(mul (C := C)).whisker_exchange_hom_assoc,
      h_rightDistrib X Y (mulD.tensorObj Z W),
      (mul (C := C)).whiskerLeft_eq_tensorHom
        ((add (C := C)).tensorObj (F.obj X) (F.obj Y)) (F_mul.μIso Z W).hom,
      ← (add (C := C)).tensorHom_id (F.obj X) (F.obj Y),
      reassoc_of% (rightDistrib_naturality (𝟙 (F.obj X)) (𝟙 (F.obj Y)) (F_mul.μIso Z W).hom)]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
  middleDistrib_mulAssoc X Y Z W := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight
        ((mul (C := C)).whiskerLeft (F.obj X) (F_add.μIso Y Z).hom) (F.obj W) ≫
      (mul (C := C)).whiskerRight (F_mul.μIso X (addD.tensorObj Y Z)).hom (F.obj W) ≫
      (F_mul.μIso (mulD.tensorObj X (addD.tensorObj Y Z)) W).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [← F_mul.whiskerRight_comm_assoc (leftDistribD X Y Z).hom W,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc, assoc,
      h_leftDistrib X Y Z,
      (mul (C := C)).comp_whiskerRight_hom_assoc, (mul (C := C)).comp_whiskerRight_hom_assoc,
      reassoc_of% (h_rightDistrib (mulD.tensorObj X Y) (mulD.tensorObj X Z) W),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      (mul (C := C)).whiskerRight_eq_tensorHom
        ((add (C := C)).tensorHom (F_mul.μIso X Y).hom (F_mul.μIso X Z).hom) (F.obj W),
      reassoc_of% (rightDistrib_naturality (F_mul.μIso X Y).hom (F_mul.μIso X Z).hom
        (𝟙 (F.obj W)))]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    rw [F_mul.associator_comm X Y W, F_mul.associator_comm X Z W,
      (add (C := C)).tensorHom_comp_hom_assoc, (add (C := C)).tensorHom_comp_hom_assoc,
      reassoc_of% (middleDistrib_mulAssoc (F.obj X) (F.obj Y) (F.obj Z) (F.obj W)),
      F_mul.associator_comm_assoc X (addD.tensorObj Y Z) W,
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X) (F_add.μIso Y Z).hom,
      (mul (C := C)).whiskerRight_eq_tensorHom _ (F.obj W),
      (mul (C := C)).associator_naturality_hom_assoc (𝟙 (F.obj X)) (F_add.μIso Y Z).hom
        (𝟙 (F.obj W))]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom,
      ← (mul (C := C)).whiskerLeft_eq_tensorHom]
    rw [← F_mul.whiskerLeft_comm_assoc X (rightDistribD Y Z W).hom,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc, assoc,
      h_rightDistrib Y Z W,
      (mul (C := C)).whiskerLeft_comp_hom_assoc, (mul (C := C)).whiskerLeft_comp_hom_assoc,
      h_leftDistrib X (mulD.tensorObj Y W) (mulD.tensorObj Z W),
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X)
        ((add (C := C)).tensorHom (F_mul.μIso Y W).hom (F_mul.μIso Z W).hom),
      reassoc_of% (leftDistrib_naturality (𝟙 (F.obj X)) (F_mul.μIso Y W).hom
        (F_mul.μIso Z W).hom)]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
  leftDistrib_mulLeftUnitor X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight F_mul.εIso.hom
        ((add (C := C)).tensorObj (F.obj X) (F.obj Y)) ≫
      (mul (C := C)).whiskerLeft (F.obj mulD.tensorUnit) (F_add.μIso X Y).hom ≫
      (F_mul.μIso mulD.tensorUnit (addD.tensorObj X Y)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_leftDistrib mulD.tensorUnit X Y),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      (mul (C := C)).whiskerRight_eq_tensorHom F_mul.εIso.hom _,
      ← (add (C := C)).tensorHom_id (F.obj X) (F.obj Y),
      reassoc_of% (leftDistrib_naturality F_mul.εIso.hom (𝟙 (F.obj X)) (𝟙 (F.obj Y)))]
    simp only [SymmMonoidal.tensorHom_id, ← (mul (C := C)).whiskerRight_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    rw [F_mul.leftUnitor_comm X, F_mul.leftUnitor_comm Y,
      reassoc_of% (leftDistrib_mulLeftUnitor (F.obj X) (F.obj Y)),
      (mul (C := C)).whisker_exchange_hom_assoc,
      F_mul.leftUnitor_comm (addD.tensorObj X Y),
      (mul (C := C)).leftUnitor_naturality_hom]
  rightDistrib_mulRightUnitor X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft
        ((add (C := C)).tensorObj (F.obj X) (F.obj Y)) F_mul.εIso.hom ≫
      (mul (C := C)).whiskerRight (F_add.μIso X Y).hom (F.obj mulD.tensorUnit) ≫
      (F_mul.μIso (addD.tensorObj X Y) mulD.tensorUnit).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_rightDistrib X Y mulD.tensorUnit),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      (mul (C := C)).whiskerLeft_eq_tensorHom _ F_mul.εIso.hom,
      ← (add (C := C)).tensorHom_id (F.obj X) (F.obj Y),
      reassoc_of% (rightDistrib_naturality (𝟙 (F.obj X)) (𝟙 (F.obj Y)) F_mul.εIso.hom)]
    simp only [SymmMonoidal.tensorHom_id, ← (mul (C := C)).whiskerLeft_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    rw [F_mul.rightUnitor_comm X, F_mul.rightUnitor_comm Y,
      reassoc_of% (rightDistrib_mulRightUnitor (F.obj X) (F.obj Y)),
      ← (mul (C := C)).whisker_exchange_hom_assoc,
      F_mul.rightUnitor_comm (addD.tensorObj X Y),
      (mul (C := C)).rightUnitor_naturality_hom]
  fourDistrib_interchange X Y Z W := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight (F_add.μIso X Y).hom
        ((add (C := C)).tensorObj (F.obj Z) (F.obj W)) ≫
      (mul (C := C)).whiskerLeft (F.obj (addD.tensorObj X Y)) (F_add.μIso Z W).hom ≫
      (F_mul.μIso (addD.tensorObj X Y) (addD.tensorObj Z W)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_leftDistrib (addD.tensorObj X Y) Z W),
      ← F_add.naturality_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      (mul (C := C)).whiskerRight_eq_tensorHom (F_add.μIso X Y).hom _,
      ← (add (C := C)).tensorHom_id (F.obj Z) (F.obj W),
      reassoc_of% (leftDistrib_naturality (F_add.μIso X Y).hom (𝟙 (F.obj Z)) (𝟙 (F.obj W)))]
    simp only [SymmMonoidal.tensorHom_id, ← (mul (C := C)).whiskerRight_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    rw [h_rightDistrib X Y Z, h_rightDistrib X Y W,
      (add (C := C)).tensorHom_comp_hom_assoc, (add (C := C)).tensorHom_comp_hom_assoc,
      F_add.fourInterchange_comm,
      (add (C := C)).fourInterchange_naturality_hom_assoc
        (F_mul.μIso X Z).hom (F_mul.μIso Y Z).hom
        (F_mul.μIso X W).hom (F_mul.μIso Y W).hom,
      reassoc_of% (fourDistrib_interchange (F.obj X) (F.obj Y) (F.obj Z) (F.obj W)),
      (mul (C := C)).whisker_exchange_hom_assoc,
      reassoc_of% (h_rightDistrib X Y (addD.tensorObj Z W)),
      ← F_add.naturality, ← (add (C := C)).tensorHom_comp_hom_assoc,
      (mul (C := C)).whiskerLeft_eq_tensorHom _ (F_add.μIso Z W).hom,
      ← (add (C := C)).tensorHom_id (F.obj X) (F.obj Y),
      reassoc_of% (rightDistrib_naturality (𝟙 (F.obj X)) (𝟙 (F.obj Y)) (F_add.μIso Z W).hom)]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    rw [h_leftDistrib X Z W, h_leftDistrib Y Z W]
    simp only [(add (C := C)).tensorHom_comp_hom_assoc, assoc]
  leftZeroMul_zero := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft (zeroObj C) F_add.εIso.hom ≫
      (mul (C := C)).whiskerRight F_add.εIso.hom (F.obj addD.tensorUnit) ≫
      (F_mul.μIso addD.tensorUnit addD.tensorUnit).hom)).mp ?_
    simp only [assoc]
    rw [h_leftZeroMul addD.tensorUnit,
      reassoc_of% (leftZeroMul_naturality F_add.εIso.hom), leftZeroMul_zero,
      ← (mul (C := C)).whisker_exchange_hom_assoc, h_rightZeroMul addD.tensorUnit,
      reassoc_of% (rightZeroMul_naturality F_add.εIso.hom)]
  zeroMul_braiding X := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight F_add.εIso.hom (F.obj X) ≫
      (F_mul.μIso addD.tensorUnit X).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [F_mul.braiding_comm_hom_assoc addD.tensorUnit X,
      (mul (C := C)).whiskerRight_eq_tensorHom F_add.εIso.hom (F.obj X),
      (mul (C := C)).braiding_naturality_hom_assoc F_add.εIso.hom (𝟙 (F.obj X)),
      ← (mul (C := C)).whiskerLeft_eq_tensorHom,
      ← (mul (C := C)).whiskerRight_eq_tensorHom, h_rightZeroMul X,
      reassoc_of% (zeroMul_braiding (F.obj X)), h_leftZeroMul X]
  leftZeroMul_one := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft (zeroObj C) F_mul.εIso.hom ≫
      (mul (C := C)).whiskerRight F_add.εIso.hom (F.obj mulD.tensorUnit) ≫
      (F_mul.μIso addD.tensorUnit mulD.tensorUnit).hom)).mp ?_
    simp only [assoc]
    rw [h_leftZeroMul mulD.tensorUnit,
      reassoc_of% (leftZeroMul_naturality F_mul.εIso.hom), leftZeroMul_one,
      ← (mul (C := C)).whisker_exchange_hom_assoc,
      F_mul.rightUnitor_comm addD.tensorUnit,
      (mul (C := C)).rightUnitor_naturality_hom]
  rightZeroMul_one := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight F_mul.εIso.hom (zeroObj C) ≫
      (mul (C := C)).whiskerLeft (F.obj mulD.tensorUnit) F_add.εIso.hom ≫
      (F_mul.μIso mulD.tensorUnit addD.tensorUnit).hom)).mp ?_
    simp only [assoc]
    rw [h_rightZeroMul mulD.tensorUnit,
      reassoc_of% (rightZeroMul_naturality F_mul.εIso.hom), rightZeroMul_one,
      (mul (C := C)).whisker_exchange_hom_assoc,
      F_mul.leftUnitor_comm addD.tensorUnit,
      (mul (C := C)).leftUnitor_naturality_hom]
  leftZeroMul_mulAssoc X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight
        ((mul (C := C)).whiskerRight F_add.εIso.hom (F.obj X)) (F.obj Y) ≫
      (mul (C := C)).whiskerRight (F_mul.μIso addD.tensorUnit X).hom (F.obj Y) ≫
      (F_mul.μIso (mulD.tensorObj addD.tensorUnit X) Y).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [F_mul.associator_comm_assoc addD.tensorUnit X Y,
      (mul (C := C)).whiskerRight_eq_tensorHom F_add.εIso.hom (F.obj X),
      (mul (C := C)).whiskerRight_eq_tensorHom _ (F.obj Y),
      (mul (C := C)).associator_naturality_hom_assoc F_add.εIso.hom (𝟙 (F.obj X)) (𝟙 (F.obj Y)),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom]
    rw [(mul (C := C)).whisker_exchange_hom_assoc,
      h_leftZeroMul (mulD.tensorObj X Y),
      reassoc_of% (leftZeroMul_naturality (F_mul.μIso X Y).hom),
      reassoc_of% (leftZeroMul_mulAssoc (F.obj X) (F.obj Y)),
      ← F_mul.whiskerRight_comm_assoc (leftZeroMulD X).hom Y,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc, assoc,
      h_leftZeroMul X, (mul (C := C)).comp_whiskerRight_hom_assoc,
      h_leftZeroMul Y]
  middleZeroMul_mulAssoc X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight
        ((mul (C := C)).whiskerLeft (F.obj X) F_add.εIso.hom) (F.obj Y) ≫
      (mul (C := C)).whiskerRight (F_mul.μIso X addD.tensorUnit).hom (F.obj Y) ≫
      (F_mul.μIso (mulD.tensorObj X addD.tensorUnit) Y).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [F_mul.associator_comm_assoc X addD.tensorUnit Y,
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X) F_add.εIso.hom,
      (mul (C := C)).whiskerRight_eq_tensorHom _ (F.obj Y),
      (mul (C := C)).associator_naturality_hom_assoc (𝟙 (F.obj X)) F_add.εIso.hom (𝟙 (F.obj Y))]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom,
      ← (mul (C := C)).whiskerLeft_eq_tensorHom]
    rw [← F_mul.whiskerLeft_comm_assoc X (leftZeroMulD Y).hom,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc, assoc,
      h_leftZeroMul Y, (mul (C := C)).whiskerLeft_comp_hom_assoc,
      h_rightZeroMul X, reassoc_of% (middleZeroMul_mulAssoc (F.obj X) (F.obj Y)),
      ← F_mul.whiskerRight_comm_assoc (rightZeroMulD X).hom Y,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc, assoc,
      h_rightZeroMul X, (mul (C := C)).comp_whiskerRight_hom_assoc,
      h_leftZeroMul Y]
  rightZeroMul_mulAssoc X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft
        ((mul (C := C)).tensorObj (F.obj X) (F.obj Y)) F_add.εIso.hom ≫
      (mul (C := C)).whiskerRight (F_mul.μIso X Y).hom (F.obj addD.tensorUnit) ≫
      (F_mul.μIso (mulD.tensorObj X Y) addD.tensorUnit).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [F_mul.associator_comm_assoc X Y addD.tensorUnit,
      (mul (C := C)).whiskerLeft_eq_tensorHom _ F_add.εIso.hom,
      ← (mul (C := C)).tensorHom_id (F.obj X) (F.obj Y),
      (mul (C := C)).associator_naturality_hom_assoc (𝟙 (F.obj X)) (𝟙 (F.obj Y)) F_add.εIso.hom,
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom]
    rw [← F_mul.whiskerLeft_comm_assoc X (rightZeroMulD Y).hom,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc, assoc,
      h_rightZeroMul Y, (mul (C := C)).whiskerLeft_comp_hom_assoc,
      h_rightZeroMul X, reassoc_of% (rightZeroMul_mulAssoc (F.obj X) (F.obj Y)),
      ← (mul (C := C)).whisker_exchange_hom_assoc,
      h_rightZeroMul (mulD.tensorObj X Y),
      reassoc_of% (rightZeroMul_naturality (F_mul.μIso X Y).hom)]
  leftDistrib_addLeftUnitor X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft (F.obj X)
        ((add (C := C)).whiskerRight F_add.εIso.hom (F.obj Y)) ≫
      (mul (C := C)).whiskerLeft (F.obj X) (F_add.μIso addD.tensorUnit Y).hom ≫
      (F_mul.μIso X (addD.tensorObj addD.tensorUnit Y)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_leftDistrib X addD.tensorUnit Y),
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X)
        ((add (C := C)).whiskerRight F_add.εIso.hom (F.obj Y)),
      (add (C := C)).whiskerRight_eq_tensorHom F_add.εIso.hom (F.obj Y),
      reassoc_of% (leftDistrib_naturality (𝟙 (F.obj X)) F_add.εIso.hom (𝟙 (F.obj Y))),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom]
    rw [← F_add.whiskerRight_comm_assoc (rightZeroMulD X).hom (mulD.tensorObj X Y),
      (add (C := C)).whiskerRight_eq_tensorHom (F.map (rightZeroMulD X).hom),
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc, assoc,
      h_rightZeroMul X, id_comp, comp_id,
      (add (C := C)).tensorHom_def_left (_ ≫ _) (F_mul.μIso X Y).hom,
      (add (C := C)).comp_whiskerRight_hom]
    simp only [assoc]
    rw [(add (C := C)).whisker_exchange_hom_assoc,
      F_add.leftUnitor_comm (mulD.tensorObj X Y),
      (add (C := C)).leftUnitor_naturality_hom,
      reassoc_of% (leftDistrib_addLeftUnitor (F.obj X) (F.obj Y)),
      ← F_mul.whiskerLeft_comm X (addD.leftUnitor Y).hom,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc, assoc,
      ← (add (C := C)).whiskerRight_eq_tensorHom, F_add.leftUnitor_comm Y]
  leftDistrib_addRightUnitor X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerLeft (F.obj X)
        ((add (C := C)).whiskerLeft (F.obj Y) F_add.εIso.hom) ≫
      (mul (C := C)).whiskerLeft (F.obj X) (F_add.μIso Y addD.tensorUnit).hom ≫
      (F_mul.μIso X (addD.tensorObj Y addD.tensorUnit)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_leftDistrib X Y addD.tensorUnit),
      (mul (C := C)).whiskerLeft_eq_tensorHom (F.obj X)
        ((add (C := C)).whiskerLeft (F.obj Y) F_add.εIso.hom),
      (add (C := C)).whiskerLeft_eq_tensorHom (F.obj Y) F_add.εIso.hom,
      reassoc_of% (leftDistrib_naturality (𝟙 (F.obj X)) (𝟙 (F.obj Y)) F_add.εIso.hom),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerLeft_eq_tensorHom]
    rw [← F_add.whiskerLeft_comm_assoc (mulD.tensorObj X Y) (rightZeroMulD X).hom,
      (add (C := C)).whiskerLeft_eq_tensorHom _ (F.map (rightZeroMulD X).hom),
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    simp only [id_comp, comp_id, assoc]
    rw [h_rightZeroMul X,
      (add (C := C)).tensorHom_def_right (F_mul.μIso X Y).hom (_ ≫ _),
      (add (C := C)).whiskerLeft_comp_hom]
    simp only [assoc]
    rw [← (add (C := C)).whisker_exchange_hom_assoc,
      F_add.rightUnitor_comm (mulD.tensorObj X Y),
      (add (C := C)).rightUnitor_naturality_hom,
      reassoc_of% (leftDistrib_addRightUnitor (F.obj X) (F.obj Y)),
      ← F_mul.whiskerLeft_comm X (addD.rightUnitor Y).hom,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc,
      ← (mul (C := C)).whiskerLeft_comp_hom_assoc, assoc,
      ← (add (C := C)).whiskerLeft_eq_tensorHom, F_add.rightUnitor_comm Y]
  rightDistrib_addLeftUnitor X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight
        ((add (C := C)).whiskerRight F_add.εIso.hom (F.obj X)) (F.obj Y) ≫
      (mul (C := C)).whiskerRight (F_add.μIso addD.tensorUnit X).hom (F.obj Y) ≫
      (F_mul.μIso (addD.tensorObj addD.tensorUnit X) Y).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_rightDistrib addD.tensorUnit X Y),
      (mul (C := C)).whiskerRight_eq_tensorHom
        ((add (C := C)).whiskerRight F_add.εIso.hom (F.obj X)) (F.obj Y),
      (add (C := C)).whiskerRight_eq_tensorHom F_add.εIso.hom (F.obj X),
      reassoc_of% (rightDistrib_naturality F_add.εIso.hom (𝟙 (F.obj X)) (𝟙 (F.obj Y))),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom]
    rw [← F_add.whiskerRight_comm_assoc (leftZeroMulD Y).hom (mulD.tensorObj X Y),
      (add (C := C)).whiskerRight_eq_tensorHom (F.map (leftZeroMulD Y).hom),
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc, assoc,
      h_leftZeroMul Y, id_comp, comp_id,
      (add (C := C)).tensorHom_def_left (_ ≫ _) (F_mul.μIso X Y).hom,
      (add (C := C)).comp_whiskerRight_hom]
    simp only [assoc]
    rw [(add (C := C)).whisker_exchange_hom_assoc,
      F_add.leftUnitor_comm (mulD.tensorObj X Y),
      (add (C := C)).leftUnitor_naturality_hom,
      reassoc_of% (rightDistrib_addLeftUnitor (F.obj X) (F.obj Y)),
      ← F_mul.whiskerRight_comm (addD.leftUnitor X).hom Y,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc, assoc,
      ← (add (C := C)).whiskerRight_eq_tensorHom, F_add.leftUnitor_comm X]
  rightDistrib_addRightUnitor X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight
        ((add (C := C)).whiskerLeft (F.obj X) F_add.εIso.hom) (F.obj Y) ≫
      (mul (C := C)).whiskerRight (F_add.μIso X addD.tensorUnit).hom (F.obj Y) ≫
      (F_mul.μIso (addD.tensorObj X addD.tensorUnit) Y).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_rightDistrib X addD.tensorUnit Y),
      (mul (C := C)).whiskerRight_eq_tensorHom
        ((add (C := C)).whiskerLeft (F.obj X) F_add.εIso.hom) (F.obj Y),
      (add (C := C)).whiskerLeft_eq_tensorHom (F.obj X) F_add.εIso.hom,
      reassoc_of% (rightDistrib_naturality (𝟙 (F.obj X)) F_add.εIso.hom (𝟙 (F.obj Y))),
      (mul (C := C)).tensorHom_id]
    simp only [← (mul (C := C)).whiskerRight_eq_tensorHom]
    rw [← F_add.whiskerLeft_comm_assoc (mulD.tensorObj X Y) (leftZeroMulD Y).hom,
      (add (C := C)).whiskerLeft_eq_tensorHom _ (F.map (leftZeroMulD Y).hom),
      ← (add (C := C)).tensorHom_comp_hom_assoc,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    simp only [id_comp, comp_id, assoc]
    rw [h_leftZeroMul Y,
      (add (C := C)).tensorHom_def_right (F_mul.μIso X Y).hom (_ ≫ _),
      (add (C := C)).whiskerLeft_comp_hom]
    simp only [assoc]
    rw [← (add (C := C)).whisker_exchange_hom_assoc,
      F_add.rightUnitor_comm (mulD.tensorObj X Y),
      (add (C := C)).rightUnitor_naturality_hom,
      reassoc_of% (rightDistrib_addRightUnitor (F.obj X) (F.obj Y)),
      ← F_mul.whiskerRight_comm (addD.rightUnitor X).hom Y,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc,
      ← (mul (C := C)).comp_whiskerRight_hom_assoc, assoc,
      ← (add (C := C)).whiskerLeft_eq_tensorHom, F_add.rightUnitor_comm X]
  leftDistrib_zero_left X Y := F.map_injective <| by
    refine (cancel_epi ((mul (C := C)).whiskerRight F_add.εIso.hom
        ((add (C := C)).tensorObj (F.obj X) (F.obj Y)) ≫
      (mul (C := C)).whiskerLeft (F.obj addD.tensorUnit) (F_add.μIso X Y).hom ≫
      (F_mul.μIso addD.tensorUnit (addD.tensorObj X Y)).hom)).mp ?_
    simp only [F.map_comp, assoc]
    rw [reassoc_of% (h_leftDistrib addD.tensorUnit X Y),
      ← F_add.naturality_hom_assoc, ← (add (C := C)).tensorHom_comp_hom_assoc,
      (mul (C := C)).whiskerRight_eq_tensorHom F_add.εIso.hom _,
      ← (add (C := C)).tensorHom_id (F.obj X) (F.obj Y),
      reassoc_of% (leftDistrib_naturality F_add.εIso.hom (𝟙 (F.obj X)) (𝟙 (F.obj Y)))]
    simp only [SymmMonoidal.tensorHom_id, ← (mul (C := C)).whiskerRight_eq_tensorHom,
      ← (add (C := C)).tensorHom_comp_hom_assoc]
    rw [h_leftZeroMul X, h_leftZeroMul Y, (add (C := C)).tensorHom_comp_hom_assoc,
      (add (C := C)).tensorHom_def_right F_add.εIso.hom F_add.εIso.hom,
      assoc, F_add.leftUnitor_comm addD.tensorUnit,
      (add (C := C)).leftUnitor_naturality_hom,
      reassoc_of% (leftDistrib_zero_left (F.obj X) (F.obj Y)),
      (mul (C := C)).whisker_exchange_hom_assoc,
      h_leftZeroMul (addD.tensorObj X Y),
      reassoc_of% (leftZeroMul_naturality (F_add.μIso X Y).hom)]

end Faithful

/-! ### 2. Pullback along a fully faithful functor and transport along an equivalence -/

section FullyFaithful

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [SymmBimonoidalCategory C]

/-- Pull back a tight symmetric bimonoidal category structure along a fully faithful functor
`F : D ⥤ C` equipped with additive and multiplicative `StrongSymmMonoidal`. -/
@[expose, instance_reducible]
noncomputable def ofFullyFaithful
    (F : D ⥤ C) [F.Full] [F.Faithful]
    (addD mulD : SymmMonoidal D)
    (F_add : StrongSymmMonoidal addD (add (C := C)) F)
    (F_mul : StrongSymmMonoidal mulD (mul (C := C)) F) :
    SymmBimonoidalCategory D :=
  let lZero (X : D) : mulD.tensorObj addD.tensorUnit X ≅ addD.tensorUnit :=
    F.preimageIso ((F_mul.μIso addD.tensorUnit X).symm ≪≫
      (mul (C := C)).tensorIso F_add.εIso.symm (Iso.refl (F.obj X)) ≪≫
      leftZeroMul (F.obj X) ≪≫ F_add.εIso)
  let rZero (X : D) : mulD.tensorObj X addD.tensorUnit ≅ addD.tensorUnit :=
    F.preimageIso ((F_mul.μIso X addD.tensorUnit).symm ≪≫
      (mul (C := C)).tensorIso (Iso.refl (F.obj X)) F_add.εIso.symm ≪≫
      rightZeroMul (F.obj X) ≪≫ F_add.εIso)
  let lDist (X Y Z : D) :
      mulD.tensorObj X (addD.tensorObj Y Z) ≅
        addD.tensorObj (mulD.tensorObj X Y) (mulD.tensorObj X Z) :=
    F.preimageIso ((F_mul.μIso X (addD.tensorObj Y Z)).symm ≪≫
      (mul (C := C)).tensorIso (Iso.refl (F.obj X)) (F_add.μIso Y Z).symm ≪≫
      leftDistrib (F.obj X) (F.obj Y) (F.obj Z) ≪≫
      (add (C := C)).tensorIso (F_mul.μIso X Y) (F_mul.μIso X Z) ≪≫
      F_add.μIso (mulD.tensorObj X Y) (mulD.tensorObj X Z))
  let rDist (X Y Z : D) :
      mulD.tensorObj (addD.tensorObj X Y) Z ≅
        addD.tensorObj (mulD.tensorObj X Z) (mulD.tensorObj Y Z) :=
    F.preimageIso ((F_mul.μIso (addD.tensorObj X Y) Z).symm ≪≫
      (mul (C := C)).tensorIso (F_add.μIso X Y).symm (Iso.refl (F.obj Z)) ≪≫
      rightDistrib (F.obj X) (F.obj Y) (F.obj Z) ≪≫
      (add (C := C)).tensorIso (F_mul.μIso X Z) (F_mul.μIso Y Z) ≪≫
      F_add.μIso (mulD.tensorObj X Z) (mulD.tensorObj Y Z))
  ofFaithful F addD mulD F_add F_mul lZero rZero lDist rDist
    (fun X => by
      simp only [lZero, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
        SymmMonoidal.tensorIso_hom, Iso.refl_hom,
        SymmMonoidal.whiskerRight_eq_tensorHom, Iso.hom_inv_id_assoc,
        ← SymmMonoidal.tensorHom_comp_hom_assoc, Iso.hom_inv_id, comp_id,
        SymmMonoidal.tensorHom_id, id_comp])
    (fun X => by
      simp only [rZero, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
        SymmMonoidal.tensorIso_hom, Iso.refl_hom,
        SymmMonoidal.whiskerLeft_eq_tensorHom, Iso.hom_inv_id_assoc,
        ← SymmMonoidal.tensorHom_comp_hom_assoc, Iso.hom_inv_id, id_comp,
        SymmMonoidal.tensorHom_id])
    (fun X Y Z => by
      simp only [lDist, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
        SymmMonoidal.tensorIso_hom, Iso.refl_hom,
        SymmMonoidal.whiskerLeft_eq_tensorHom, Iso.hom_inv_id_assoc,
        ← SymmMonoidal.tensorHom_comp_hom_assoc, Iso.hom_inv_id, id_comp,
        SymmMonoidal.tensorHom_id])
    (fun X Y Z => by
      simp only [rDist, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
        SymmMonoidal.tensorIso_hom, Iso.refl_hom,
        SymmMonoidal.whiskerRight_eq_tensorHom, Iso.hom_inv_id_assoc,
        ← SymmMonoidal.tensorHom_comp_hom_assoc, Iso.hom_inv_id, comp_id,
        SymmMonoidal.tensorHom_id, id_comp])

theorem ofFullyFaithful_map_leftZeroMul
    (F : D ⥤ C) [F.Full] [F.Faithful]
    (addD mulD : SymmMonoidal D)
    (F_add : StrongSymmMonoidal addD (add (C := C)) F)
    (F_mul : StrongSymmMonoidal mulD (mul (C := C)) F)
    (X : D) :
    (mul (C := C)).whiskerRight F_add.εIso.hom (F.obj X) ≫
        (F_mul.μIso addD.tensorUnit X).hom ≫
        F.map (@leftZeroMul D _ (ofFullyFaithful F addD mulD F_add F_mul) X).hom =
      (leftZeroMul (F.obj X)).hom ≫ F_add.εIso.hom := by
  change (mul (C := C)).whiskerRight F_add.εIso.hom (F.obj X) ≫
      (F_mul.μIso addD.tensorUnit X).hom ≫
      F.map (F.preimageIso ((F_mul.μIso addD.tensorUnit X).symm ≪≫
        (mul (C := C)).tensorIso F_add.εIso.symm (Iso.refl (F.obj X)) ≪≫
        leftZeroMul (F.obj X) ≪≫ F_add.εIso)).hom =
    (leftZeroMul (F.obj X)).hom ≫ F_add.εIso.hom
  simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
    SymmMonoidal.tensorIso_hom, Iso.refl_hom, SymmMonoidal.whiskerRight_eq_tensorHom,
    Iso.hom_inv_id_assoc, ← SymmMonoidal.tensorHom_comp_hom_assoc, Iso.hom_inv_id, comp_id,
    SymmMonoidal.tensorHom_id, id_comp]

theorem ofFullyFaithful_map_leftDistrib
    (F : D ⥤ C) [F.Full] [F.Faithful]
    (addD mulD : SymmMonoidal D)
    (F_add : StrongSymmMonoidal addD (add (C := C)) F)
    (F_mul : StrongSymmMonoidal mulD (mul (C := C)) F)
    (X Y Z : D) :
    (mul (C := C)).whiskerLeft (F.obj X) (F_add.μIso Y Z).hom ≫
        (F_mul.μIso X (addD.tensorObj Y Z)).hom ≫
        F.map (@leftDistrib D _ (ofFullyFaithful F addD mulD F_add F_mul) X Y Z).hom =
      (leftDistrib (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        (add (C := C)).tensorHom (F_mul.μIso X Y).hom (F_mul.μIso X Z).hom ≫
        (F_add.μIso (mulD.tensorObj X Y) (mulD.tensorObj X Z)).hom := by
  change (mul (C := C)).whiskerLeft (F.obj X) (F_add.μIso Y Z).hom ≫
      (F_mul.μIso X (addD.tensorObj Y Z)).hom ≫
      F.map (F.preimageIso ((F_mul.μIso X (addD.tensorObj Y Z)).symm ≪≫
        (mul (C := C)).tensorIso (Iso.refl (F.obj X)) (F_add.μIso Y Z).symm ≪≫
        leftDistrib (F.obj X) (F.obj Y) (F.obj Z) ≪≫
        (add (C := C)).tensorIso (F_mul.μIso X Y) (F_mul.μIso X Z) ≪≫
        F_add.μIso (mulD.tensorObj X Y) (mulD.tensorObj X Z))).hom = _
  simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
    SymmMonoidal.tensorIso_hom, Iso.refl_hom, SymmMonoidal.whiskerLeft_eq_tensorHom,
    Iso.hom_inv_id_assoc, ← SymmMonoidal.tensorHom_comp_hom_assoc, Iso.hom_inv_id, id_comp,
    SymmMonoidal.tensorHom_id]

/-- Transport a `SymmBimonoidalCategory` structure along a categorical equivalence `e : C ≌ D`. -/
@[expose, instance_reducible]
noncomputable def ofEquivalence (e : C ≌ D) : SymmBimonoidalCategory D :=
  ofFullyFaithful e.inverse ((add (C := C)).transport e) ((mul (C := C)).transport e)
    ((add (C := C)).transportInverse e) ((mul (C := C)).transportInverse e)

end FullyFaithful

end SymmBimonoidalCategory

namespace StrongSymmBimonoidalFunctor

section Transport

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]

/-- Upgrade a functor `G : C ⥤ D` equipped with `G_add`, `G_mul` to a `StrongSymmBimonoidalFunctor`
when it is connected to an existing `StrongSymmBimonoidalFunctor` `H : C → D` by a natural
isomorphism `η : H.toFunctor ≅ G` compatible with additive units and additive/multiplicative
tensorators. -/
@[expose]
def ofNatIso [SymmBimonoidalCategory C] [SymmBimonoidalCategory D]
    (H : StrongSymmBimonoidalFunctor C D) (G : C ⥤ D)
    (G_add : StrongSymmMonoidal (SymmBimonoidalCategory.add (C := C))
      (SymmBimonoidalCategory.add (C := D)) G)
    (G_mul : StrongSymmMonoidal (SymmBimonoidalCategory.mul (C := C))
      (SymmBimonoidalCategory.mul (C := D)) G)
    (η : H.toFunctor ≅ G)
    (hadd_unit : H.addMonoidal.εIso.hom ≫ η.hom.app (SymmBimonoidalCategory.zeroObj C) =
      G_add.εIso.hom)
    (hadd_tensor : ∀ X Y : C,
      (SymmBimonoidalCategory.add (C := D)).tensorHom (η.hom.app X) (η.hom.app Y) ≫
          (G_add.μIso X Y).hom =
        (H.addMonoidal.μIso X Y).hom ≫ η.hom.app (SymmBimonoidalCategory.addObj X Y))
    (hmul_tensor : ∀ X Y : C,
      (SymmBimonoidalCategory.mul (C := D)).tensorHom (η.hom.app X) (η.hom.app Y) ≫
          (G_mul.μIso X Y).hom =
        (H.mulMonoidal.μIso X Y).hom ≫ η.hom.app (SymmBimonoidalCategory.mulObj X Y)) :
    StrongSymmBimonoidalFunctor C D where
  toFunctor := G
  addMonoidal := G_add
  mulMonoidal := G_mul
  map_leftZeroMul X := by
    refine (cancel_epi ((SymmBimonoidalCategory.mul (C := D)).whiskerLeft
      (SymmBimonoidalCategory.zeroObj D) (η.hom.app X))).mp ?_
    rw [← hadd_unit,
      (SymmBimonoidalCategory.mul (C := D)).comp_whiskerRight_hom_assoc,
      ← (SymmBimonoidalCategory.mul (C := D)).whisker_exchange_hom_assoc,
      ← (SymmBimonoidalCategory.mul (C := D)).tensorHom_def_right_assoc,
      reassoc_of% (hmul_tensor (SymmBimonoidalCategory.zeroObj C) X),
      ← η.hom.naturality, reassoc_of% (H.map_leftZeroMul X),
      ← assoc, ← SymmBimonoidalCategory.leftZeroMul_naturality (η.hom.app X)]
    simp only [assoc]
  map_leftDistrib X Y Z := by
    refine (cancel_epi ((SymmBimonoidalCategory.mul (C := D)).whiskerRight (η.hom.app X)
        ((SymmBimonoidalCategory.add (C := D)).tensorObj (H.toFunctor.obj Y) (H.toFunctor.obj Z)) ≫
      (SymmBimonoidalCategory.mul (C := D)).whiskerLeft (G.obj X)
        ((SymmBimonoidalCategory.add (C := D)).tensorHom (η.hom.app Y) (η.hom.app Z)))).mp ?_
    simp only [assoc]
    rw [← (SymmBimonoidalCategory.mul (C := D)).whiskerLeft_comp_hom_assoc,
      hadd_tensor Y Z,
      ← (SymmBimonoidalCategory.mul (C := D)).tensorHom_def_left_assoc,
      ← id_comp (η.hom.app X),
      (SymmBimonoidalCategory.mul (C := D)).tensorHom_comp_hom_assoc, id_comp,
      ← (SymmBimonoidalCategory.mul (C := D)).whiskerLeft_eq_tensorHom,
      reassoc_of% (hmul_tensor X (SymmBimonoidalCategory.addObj Y Z)),
      ← η.hom.naturality, reassoc_of% (H.map_leftDistrib X Y Z),
      ← hadd_tensor, ← (SymmBimonoidalCategory.add (C := D)).tensorHom_comp_hom_assoc,
      ← hmul_tensor X Y, ← hmul_tensor X Z,
      (SymmBimonoidalCategory.add (C := D)).tensorHom_comp_hom_assoc,
      ← reassoc_of% (SymmBimonoidalCategory.leftDistrib_naturality
        (η.hom.app X) (η.hom.app Y) (η.hom.app Z)),
      ← (SymmBimonoidalCategory.mul (C := D)).tensorHom_def_left_assoc]

@[simp]
theorem toFunctor_ofNatIso [SymmBimonoidalCategory C] [SymmBimonoidalCategory D]
    (H : StrongSymmBimonoidalFunctor C D) (G : C ⥤ D)
    (G_add : StrongSymmMonoidal (SymmBimonoidalCategory.add (C := C))
      (SymmBimonoidalCategory.add (C := D)) G)
    (G_mul : StrongSymmMonoidal (SymmBimonoidalCategory.mul (C := C))
      (SymmBimonoidalCategory.mul (C := D)) G)
    (η : H.toFunctor ≅ G)
    (hadd_unit : H.addMonoidal.εIso.hom ≫ η.hom.app (SymmBimonoidalCategory.zeroObj C) =
      G_add.εIso.hom)
    (hadd_tensor : ∀ X Y : C,
      (SymmBimonoidalCategory.add (C := D)).tensorHom (η.hom.app X) (η.hom.app Y) ≫
          (G_add.μIso X Y).hom =
        (H.addMonoidal.μIso X Y).hom ≫ η.hom.app (SymmBimonoidalCategory.addObj X Y))
    (hmul_tensor : ∀ X Y : C,
      (SymmBimonoidalCategory.mul (C := D)).tensorHom (η.hom.app X) (η.hom.app Y) ≫
          (G_mul.μIso X Y).hom =
        (H.mulMonoidal.μIso X Y).hom ≫ η.hom.app (SymmBimonoidalCategory.mulObj X Y)) :
    (ofNatIso H G G_add G_mul η hadd_unit hadd_tensor hmul_tensor).toFunctor = G :=
  rfl

/-- Cancel a postcomposed faithful `StrongSymmBimonoidalFunctor` `F : D → E` to upgrade `G : C ⥤ D`
to a `StrongSymmBimonoidalFunctor C D`. -/
@[expose]
def ofCompFaithful [SymmBimonoidalCategory C] [SymmBimonoidalCategory D] [SymmBimonoidalCategory E]
    (G : C ⥤ D)
    (G_add : StrongSymmMonoidal (SymmBimonoidalCategory.add (C := C))
      (SymmBimonoidalCategory.add (C := D)) G)
    (G_mul : StrongSymmMonoidal (SymmBimonoidalCategory.mul (C := C))
      (SymmBimonoidalCategory.mul (C := D)) G)
    (F : StrongSymmBimonoidalFunctor D E) [F.toFunctor.Faithful]
    (h_leftZeroMul : ∀ X : C,
      (SymmBimonoidalCategory.mul (C := E)).whiskerRight
          (G_add.comp F.addMonoidal).εIso.hom (F.toFunctor.obj (G.obj X)) ≫
        ((G_mul.comp F.mulMonoidal).μIso (SymmBimonoidalCategory.zeroObj C) X).hom ≫
        F.toFunctor.map (G.map (SymmBimonoidalCategory.leftZeroMul X).hom) =
      (SymmBimonoidalCategory.leftZeroMul (F.toFunctor.obj (G.obj X))).hom ≫
        (G_add.comp F.addMonoidal).εIso.hom)
    (h_leftDistrib : ∀ X Y Z : C,
      (SymmBimonoidalCategory.mul (C := E)).whiskerLeft (F.toFunctor.obj (G.obj X))
          ((G_add.comp F.addMonoidal).μIso Y Z).hom ≫
        ((G_mul.comp F.mulMonoidal).μIso X (SymmBimonoidalCategory.addObj Y Z)).hom ≫
        F.toFunctor.map (G.map (SymmBimonoidalCategory.leftDistrib X Y Z).hom) =
      (SymmBimonoidalCategory.leftDistrib
          (F.toFunctor.obj (G.obj X)) (F.toFunctor.obj (G.obj Y))
          (F.toFunctor.obj (G.obj Z))).hom ≫
        SymmBimonoidalCategory.addHom
          ((G_mul.comp F.mulMonoidal).μIso X Y).hom ((G_mul.comp F.mulMonoidal).μIso X Z).hom ≫
        ((G_add.comp F.addMonoidal).μIso
          (SymmBimonoidalCategory.mulObj X Y) (SymmBimonoidalCategory.mulObj X Z)).hom) :
    StrongSymmBimonoidalFunctor C D where
  toFunctor := G
  addMonoidal := G_add
  mulMonoidal := G_mul
  map_leftZeroMul X := F.toFunctor.map_injective <| by
    refine (cancel_epi ((SymmBimonoidalCategory.mul (C := E)).whiskerRight F.addMonoidal.εIso.hom
        (F.toFunctor.obj (G.obj X)) ≫
      (F.mulMonoidal.μIso (SymmBimonoidalCategory.zeroObj D) (G.obj X)).hom)).mp ?_
    have hlz := h_leftZeroMul X
    rw [StrongSymmMonoidal.comp_εIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      (SymmBimonoidalCategory.mul (C := E)).comp_whiskerRight_hom_assoc] at hlz
    simp only [assoc] at hlz
    simp only [F.toFunctor.map_comp, assoc]
    rw [← F.mulMonoidal.whiskerRight_comm_assoc G_add.εIso.hom (G.obj X),
      hlz, reassoc_of% (F.map_leftZeroMul (G.obj X))]
  map_leftDistrib X Y Z := F.toFunctor.map_injective <| by
    refine (cancel_epi ((SymmBimonoidalCategory.mul (C := E)).whiskerLeft
        (F.toFunctor.obj (G.obj X)) (F.addMonoidal.μIso (G.obj Y) (G.obj Z)).hom ≫
      (F.mulMonoidal.μIso (G.obj X)
        ((SymmBimonoidalCategory.add (C := D)).tensorObj (G.obj Y) (G.obj Z))).hom)).mp ?_
    have hld := h_leftDistrib X Y Z
    rw [StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      StrongSymmMonoidal.comp_μIso_hom, StrongSymmMonoidal.comp_μIso_hom,
      StrongSymmMonoidal.comp_μIso_hom,
      (SymmBimonoidalCategory.mul (C := E)).whiskerLeft_comp_hom_assoc] at hld
    simp only [assoc] at hld
    simp only [F.toFunctor.map_comp, assoc]
    rw [← F.mulMonoidal.whiskerLeft_comm_assoc (G.obj X) (G_add.μIso Y Z).hom,
      hld, reassoc_of% (F.map_leftDistrib (G.obj X) (G.obj Y) (G.obj Z)),
      (SymmBimonoidalCategory.add (C := E)).tensorHom_comp_hom_assoc,
      F.addMonoidal.naturality_hom_assoc (G_mul.μIso X Y).hom (G_mul.μIso X Z).hom]

@[simp]
theorem toFunctor_ofCompFaithful
    [SymmBimonoidalCategory C] [SymmBimonoidalCategory D] [SymmBimonoidalCategory E]
    (G : C ⥤ D)
    (G_add : StrongSymmMonoidal (SymmBimonoidalCategory.add (C := C))
      (SymmBimonoidalCategory.add (C := D)) G)
    (G_mul : StrongSymmMonoidal (SymmBimonoidalCategory.mul (C := C))
      (SymmBimonoidalCategory.mul (C := D)) G)
    (F : StrongSymmBimonoidalFunctor D E) [F.toFunctor.Faithful]
    (h_leftZeroMul : ∀ X : C,
      (SymmBimonoidalCategory.mul (C := E)).whiskerRight
          (G_add.comp F.addMonoidal).εIso.hom (F.toFunctor.obj (G.obj X)) ≫
        ((G_mul.comp F.mulMonoidal).μIso (SymmBimonoidalCategory.zeroObj C) X).hom ≫
        F.toFunctor.map (G.map (SymmBimonoidalCategory.leftZeroMul X).hom) =
      (SymmBimonoidalCategory.leftZeroMul (F.toFunctor.obj (G.obj X))).hom ≫
        (G_add.comp F.addMonoidal).εIso.hom)
    (h_leftDistrib : ∀ X Y Z : C,
      (SymmBimonoidalCategory.mul (C := E)).whiskerLeft (F.toFunctor.obj (G.obj X))
          ((G_add.comp F.addMonoidal).μIso Y Z).hom ≫
        ((G_mul.comp F.mulMonoidal).μIso X (SymmBimonoidalCategory.addObj Y Z)).hom ≫
        F.toFunctor.map (G.map (SymmBimonoidalCategory.leftDistrib X Y Z).hom) =
      (SymmBimonoidalCategory.leftDistrib
          (F.toFunctor.obj (G.obj X)) (F.toFunctor.obj (G.obj Y))
          (F.toFunctor.obj (G.obj Z))).hom ≫
        SymmBimonoidalCategory.addHom
          ((G_mul.comp F.mulMonoidal).μIso X Y).hom ((G_mul.comp F.mulMonoidal).μIso X Z).hom ≫
        ((G_add.comp F.addMonoidal).μIso
          (SymmBimonoidalCategory.mulObj X Y) (SymmBimonoidalCategory.mulObj X Z)).hom) :
    (ofCompFaithful G G_add G_mul F h_leftZeroMul h_leftDistrib).toFunctor = G :=
  rfl

/-- Inverse functor `e.inverse : D ⥤ C` upgraded to a `StrongSymmBimonoidalFunctor` for the
transported `SymmBimonoidalCategory` structure on `D`. -/
@[expose]
noncomputable def ofEquivalenceInverse [SymmBimonoidalCategory C] (e : C ≌ D) :
    @StrongSymmBimonoidalFunctor D C _ _ (SymmBimonoidalCategory.ofEquivalence e) _ :=
  let _ := SymmBimonoidalCategory.ofEquivalence e
  { toFunctor := e.inverse
    addMonoidal := (SymmBimonoidalCategory.add (C := C)).transportInverse e
    mulMonoidal := (SymmBimonoidalCategory.mul (C := C)).transportInverse e
    map_leftZeroMul := fun X =>
      SymmBimonoidalCategory.ofFullyFaithful_map_leftZeroMul e.inverse
        ((SymmBimonoidalCategory.add (C := C)).transport e)
        ((SymmBimonoidalCategory.mul (C := C)).transport e)
        ((SymmBimonoidalCategory.add (C := C)).transportInverse e)
        ((SymmBimonoidalCategory.mul (C := C)).transportInverse e) X
    map_leftDistrib := fun X Y Z =>
      SymmBimonoidalCategory.ofFullyFaithful_map_leftDistrib e.inverse
        ((SymmBimonoidalCategory.add (C := C)).transport e)
        ((SymmBimonoidalCategory.mul (C := C)).transport e)
        ((SymmBimonoidalCategory.add (C := C)).transportInverse e)
        ((SymmBimonoidalCategory.mul (C := C)).transportInverse e) X Y Z }

@[simp]
theorem toFunctor_ofEquivalenceInverse [SymmBimonoidalCategory C] (e : C ≌ D) :
    @StrongSymmBimonoidalFunctor.toFunctor D C _ _ (SymmBimonoidalCategory.ofEquivalence e) _
      (ofEquivalenceInverse e) = e.inverse :=
  rfl

/-- Forward functor `e.functor : C ⥤ D` upgraded to a `StrongSymmBimonoidalFunctor` for the
transported `SymmBimonoidalCategory` structure on `D`. -/
@[expose]
noncomputable def ofEquivalenceFunctor [SymmBimonoidalCategory C] (e : C ≌ D) :
    @StrongSymmBimonoidalFunctor C D _ _ _ (SymmBimonoidalCategory.ofEquivalence e) :=
  let _ := SymmBimonoidalCategory.ofEquivalence e
  let G_add := (SymmBimonoidalCategory.add (C := C)).transportFunctor e
  let G_mul := (SymmBimonoidalCategory.mul (C := C)).transportFunctor e
  let F_inv := ofEquivalenceInverse e
  let _ : F_inv.toFunctor.Faithful := (inferInstance : e.inverse.Faithful)
  let GF : StrongSymmBimonoidalFunctor C C :=
    ofNatIso (id C) (e.functor ⋙ e.inverse)
      (G_add.comp ((SymmBimonoidalCategory.add (C := C)).transportInverse e))
      (G_mul.comp ((SymmBimonoidalCategory.mul (C := C)).transportInverse e))
      e.unitIso
      ((SymmBimonoidalCategory.add (C := C)).transportUnit_ε e)
      ((SymmBimonoidalCategory.add (C := C)).transportUnit_μ e)
      ((SymmBimonoidalCategory.mul (C := C)).transportUnit_μ e)
  ofCompFaithful e.functor G_add G_mul F_inv
    GF.map_leftZeroMul GF.map_leftDistrib

@[simp]
theorem toFunctor_ofEquivalenceFunctor [SymmBimonoidalCategory C] (e : C ≌ D) :
    @StrongSymmBimonoidalFunctor.toFunctor C D _ _ _ (SymmBimonoidalCategory.ofEquivalence e)
      (ofEquivalenceFunctor e) = e.functor :=
  rfl

/-- Symmetric bimonoidal unit natural isomorphism `𝟭 C ≅ e.functor ⋙ e.inverse`. -/
@[expose]
noncomputable def ofEquivalenceUnitNatIso [SymmBimonoidalCategory C] (e : C ≌ D) :
    @SymmBimonoidalNatIso C C _ _ _ _ (id C)
      (@StrongSymmBimonoidalFunctor.comp C D C _ _ _ _ (SymmBimonoidalCategory.ofEquivalence e) _
        (ofEquivalenceFunctor e) (ofEquivalenceInverse e)) :=
  let _ := SymmBimonoidalCategory.ofEquivalence e
  { iso := e.unitIso
    add_unit := (SymmBimonoidalCategory.add (C := C)).transportUnit_ε e
    add_tensor := (SymmBimonoidalCategory.add (C := C)).transportUnit_μ e
    mul_unit := (SymmBimonoidalCategory.mul (C := C)).transportUnit_ε e
    mul_tensor := (SymmBimonoidalCategory.mul (C := C)).transportUnit_μ e }

@[simp]
theorem iso_ofEquivalenceUnitNatIso [SymmBimonoidalCategory C] (e : C ≌ D) :
    (ofEquivalenceUnitNatIso e).iso = e.unitIso :=
  rfl

/-- Symmetric bimonoidal counit natural isomorphism `e.inverse ⋙ e.functor ≅ 𝟭 D`. -/
@[expose]
noncomputable def ofEquivalenceCounitNatIso [SymmBimonoidalCategory C] (e : C ≌ D) :
    @SymmBimonoidalNatIso D D _ _ (SymmBimonoidalCategory.ofEquivalence e)
      (SymmBimonoidalCategory.ofEquivalence e)
      (@StrongSymmBimonoidalFunctor.comp D C D _ _ _ (SymmBimonoidalCategory.ofEquivalence e) _
        (SymmBimonoidalCategory.ofEquivalence e)
        (ofEquivalenceInverse e) (ofEquivalenceFunctor e))
      (@StrongSymmBimonoidalFunctor.id D _ (SymmBimonoidalCategory.ofEquivalence e)) :=
  let _ := SymmBimonoidalCategory.ofEquivalence e
  { iso := e.counitIso
    add_unit := (SymmBimonoidalCategory.add (C := C)).transportCounit_ε e
    add_tensor := (SymmBimonoidalCategory.add (C := C)).transportCounit_μ e
    mul_unit := (SymmBimonoidalCategory.mul (C := C)).transportCounit_ε e
    mul_tensor := (SymmBimonoidalCategory.mul (C := C)).transportCounit_μ e }

@[simp]
theorem iso_ofEquivalenceCounitNatIso [SymmBimonoidalCategory C] (e : C ≌ D) :
    @SymmBimonoidalNatIso.iso D D _ _ (SymmBimonoidalCategory.ofEquivalence e)
      (SymmBimonoidalCategory.ofEquivalence e) _ _ (ofEquivalenceCounitNatIso e) =
      e.counitIso :=
  rfl

end Transport

end StrongSymmBimonoidalFunctor

end PaperLib.CategoryTheory
