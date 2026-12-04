/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.BimonoidalKTheory.Transport
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.CategoryTheory.GrothendieckGroup.Presentation
public import TauCeti.RingTheory.GrothendieckRing
public import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Isomorphism-Class Semirings and Grothendieck Rings of Tight Symmetric Bimonoidal Categories

For any `w`-essentially small tight symmetric bimonoidal category `C`, this module constructs:
1. Induced tight symmetric bimonoidal structures and essential smallness on groupoid cores
   `CategoryTheory.Core C`.
2. The commutative semiring `PaperLib.CategoryTheory.SymmBimonoidalCategory.IsoSemiring.{w} C` of
   isomorphism classes of objects of `C`, with `[X] + [Y] = [X ⊕ Y]`, `0 = [0_C]`,
   `[X] * [Y] = [X ⊗ Y]`, and `1 = [1_C]`.
3. Its Grothendieck ring completion
   `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.{w} C`, equipped with its
   canonical commutative ring structure, universal property `liftEquiv`, covariant functoriality
   `GrothendieckRing.map` under `StrongSymmBimonoidalFunctor`, and 2-invariance under
   `SymmBimonoidalNatIso`.
4. Base-case evaluations on the terminal category `Discrete PUnit` (`K_0(*) = 0`) and on the
   groupoid core of finite sets `Core FintypeCat.{w}` (`K_0(Fin^≃) ≃+* ℤ`), together with a
   sharpness theorem showing that omitting distributivity obstructs any ring structure on `ℤ`
   extending cardinality under disjoint union.

## Main definitions

* `PaperLib.CategoryTheory.SymmMonoidal.core` and
  `PaperLib.CategoryTheory.SymmMonoidal.coreInclusionStrong`: restriction of symmetric monoidal
  structures to the groupoid core and strong monoidality of `Core.inclusion`.
* `PaperLib.CategoryTheory.Core.instSymmBimonoidalCategory` and
  `PaperLib.CategoryTheory.Core.instEssentiallySmall`: groupoid-core inheritance of tight symmetric
  bimonoidal structure and essential smallness.
* `PaperLib.CategoryTheory.SymmBimonoidalCategory.IsoSemiring`: commutative semiring of isomorphism
  classes of objects of an essentially small tight symmetric bimonoidal category.
* `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing`: Grothendieck ring `K_0(C)` of
  an essentially small tight symmetric bimonoidal category `C`, with `BimonoidalInvariant`,
  `liftEquiv`, `map`, and `equivOfNatIso`.
* `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.fintypeCoreEquivInt`: canonical
  ring isomorphism `K_0(Core FintypeCat.{w}) ≃+* ℤ`.

## Main results

* `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.exists_eq_sub_of`: difference
  presentation of every element of `K_0(C)` as `[X] - [Y]`.
* `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.map_id`,
  `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.map_comp`, and
  `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.map_eq_of_natIso`:
  functoriality and 2-invariance of `K_0`.
* `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.instSubsingletonDiscretePUnit`,
  `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.instNontrivialCoreFintypeCat`,
  and
  `PaperLib.CategoryTheory.SymmBimonoidalCategory.GrothendieckRing.not_exists_ring_mul_card_coprod`:
  base-case evaluations `K_0(*) = 0`, `K_0(Core FintypeCat.{w}) ≃+* ℤ`, and distributivity
  sharpness.

## References

* J. P. May, *Picard Groups, Grothendieck Rings, and Burnside Rings of Categories*, Advances in
  Mathematics 163 (2001), no. 1, 1–16, DOI `10.1006/aima.2001.1996`.
* A. D. Elmendorf and M. A. Mandell, *Rings, modules, and algebras in infinite loop space
  theory*, Advances in Mathematics 205 (2006), no. 1, 163–228, DOI `10.1016/j.aim.2005.07.007`.
* Niles Johnson and Donald Yau, *Bimonoidal Categories, E_n-Monoidal Categories, and Algebraic
  K-Theory*, Mathematical Surveys and Monographs, vol. 285, American Mathematical Society, 2024,
  DOI `10.1090/surv/285`.
* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-Theory, I: Higher K-Theories*,
  Lecture Notes in Mathematics, vol. 341, Springer, 1973, pp. 85–147,
  DOI `10.1007/bfb0067053`.
-/

public section

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.MonoidalCategory

/-! ### 1. Groupoid-core inheritance of symmetric bimonoidal structure and essential smallness -/

namespace SymmMonoidal

/-- Restrict a symmetric monoidal structure `M : SymmMonoidal C` to the groupoid core
`CategoryTheory.Core C`. -/
@[expose]
def core {C : Type u₁} [Category.{v₁} C] (M : SymmMonoidal C) :
    SymmMonoidal (_root_.CategoryTheory.Core C) :=
  let mCore : MonoidalCategory (_root_.CategoryTheory.Core C) :=
    { tensorObj := fun X Y => _root_.CategoryTheory.Core.mk (M.tensorObj X.of Y.of)
      whiskerLeft := fun X _ _ f => CoreHom.mk (M.tensorIso (Iso.refl X.of) f.iso)
      whiskerRight := fun f Y => CoreHom.mk (M.tensorIso f.iso (Iso.refl Y.of))
      tensorHom := fun f g => CoreHom.mk (M.tensorIso f.iso g.iso)
      tensorUnit := _root_.CategoryTheory.Core.mk M.tensorUnit
      associator := fun X Y Z =>
        _root_.CategoryTheory.Core.isoMk (M.associator X.of Y.of Z.of)
      leftUnitor := fun X => _root_.CategoryTheory.Core.isoMk (M.leftUnitor X.of)
      rightUnitor := fun X => _root_.CategoryTheory.Core.isoMk (M.rightUnitor X.of)
      tensorHom_def := fun f g => _root_.CategoryTheory.Core.hom_ext <| by
        change M.tensorHom f.iso.hom g.iso.hom =
          M.tensorHom f.iso.hom (𝟙 _) ≫ M.tensorHom (𝟙 _) g.iso.hom
        rw [← M.whiskerRight_eq_tensorHom, ← M.whiskerLeft_eq_tensorHom, ← M.tensorHom_def_left]
      id_tensorHom_id := fun X Y => _root_.CategoryTheory.Core.hom_ext (M.tensorHom_id X.of Y.of)
      tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
        _root_.CategoryTheory.Core.hom_ext
          (M.tensorHom_comp f₁.iso.hom g₁.iso.hom f₂.iso.hom g₂.iso.hom).symm
      whiskerLeft_id := fun X Y => _root_.CategoryTheory.Core.hom_ext (M.tensorHom_id X.of Y.of)
      id_whiskerRight := fun X Y => _root_.CategoryTheory.Core.hom_ext (M.tensorHom_id X.of Y.of)
      associator_naturality := fun f g h =>
        _root_.CategoryTheory.Core.hom_ext
          (M.associator_naturality_hom f.iso.hom g.iso.hom h.iso.hom)
      leftUnitor_naturality := fun f => _root_.CategoryTheory.Core.hom_ext <| by
        change M.tensorHom (𝟙 _) f.iso.hom ≫ (M.leftUnitor _).hom =
          (M.leftUnitor _).hom ≫ f.iso.hom
        rw [← M.whiskerLeft_eq_tensorHom, M.leftUnitor_naturality_hom]
      rightUnitor_naturality := fun f => _root_.CategoryTheory.Core.hom_ext <| by
        change M.tensorHom f.iso.hom (𝟙 _) ≫ (M.rightUnitor _).hom =
          (M.rightUnitor _).hom ≫ f.iso.hom
        rw [← M.whiskerRight_eq_tensorHom, M.rightUnitor_naturality_hom]
      pentagon := fun W X Y Z => _root_.CategoryTheory.Core.hom_ext <| by
        let _ := M.toMonoidalCategory
        change ((α_ W.of X.of Y.of).hom ⊗ₘ 𝟙 Z.of) ≫ (α_ W.of (X.of ⊗ Y.of) Z.of).hom ≫
            (𝟙 W.of ⊗ₘ (α_ X.of Y.of Z.of).hom) =
          (α_ (W.of ⊗ X.of) Y.of Z.of).hom ≫ (α_ W.of X.of (Y.of ⊗ Z.of)).hom
        rw [id_tensorHom, MonoidalCategory.tensorHom_id, MonoidalCategory.pentagon]
      triangle := fun X Y => _root_.CategoryTheory.Core.hom_ext <| by
        let _ := M.toMonoidalCategory
        change (α_ X.of (𝟙_ C) Y.of).hom ≫ (𝟙 X.of ⊗ₘ (λ_ Y.of).hom) = (ρ_ X.of).hom ⊗ₘ 𝟙 Y.of
        rw [id_tensorHom, MonoidalCategory.tensorHom_id, MonoidalCategory.triangle] }
  let sCore : @SymmetricCategory (_root_.CategoryTheory.Core C) _ mCore :=
    let _ := mCore
    { braiding := fun X Y => _root_.CategoryTheory.Core.isoMk (M.braiding X.of Y.of)
      braiding_naturality_right := fun X _ _ f => _root_.CategoryTheory.Core.hom_ext <| by
        change M.tensorHom (𝟙 X.of) f.iso.hom ≫ (M.braiding _ _).hom =
          (M.braiding _ _).hom ≫ M.tensorHom f.iso.hom (𝟙 X.of)
        exact M.braiding_naturality_hom (𝟙 X.of) f.iso.hom
      braiding_naturality_left := fun f Y => _root_.CategoryTheory.Core.hom_ext <| by
        change M.tensorHom f.iso.hom (𝟙 Y.of) ≫ (M.braiding _ _).hom =
          (M.braiding _ _).hom ≫ M.tensorHom (𝟙 Y.of) f.iso.hom
        exact M.braiding_naturality_hom f.iso.hom (𝟙 Y.of)
      hexagon_forward := fun X Y Z => _root_.CategoryTheory.Core.hom_ext <| by
        let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
        change (α_ X.of Y.of Z.of).hom ≫ (β_ X.of (Y.of ⊗ Z.of)).hom ≫ (α_ Y.of Z.of X.of).hom =
          ((β_ X.of Y.of).hom ⊗ₘ 𝟙 Z.of) ≫ (α_ Y.of X.of Z.of).hom ≫
            (𝟙 Y.of ⊗ₘ (β_ X.of Z.of).hom)
        rw [id_tensorHom, MonoidalCategory.tensorHom_id, BraidedCategory.hexagon_forward]
      hexagon_reverse := fun X Y Z => _root_.CategoryTheory.Core.hom_ext <| by
        let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
        change (α_ X.of Y.of Z.of).inv ≫ (β_ (X.of ⊗ Y.of) Z.of).hom ≫ (α_ Z.of X.of Y.of).inv =
          (𝟙 X.of ⊗ₘ (β_ Y.of Z.of).hom) ≫ (α_ X.of Z.of Y.of).inv ≫
            ((β_ X.of Z.of).hom ⊗ₘ 𝟙 Y.of)
        rw [id_tensorHom, MonoidalCategory.tensorHom_id, BraidedCategory.hexagon_reverse]
      symmetry := fun X Y => _root_.CategoryTheory.Core.hom_ext (M.braiding_braiding X.of Y.of) }
  ⟨mCore, sCore⟩

/-- The inclusion functor `Core.inclusion C : Core C ⥤ C` is strong symmetric monoidal with
identity structural isomorphisms. -/
@[expose]
def coreInclusionStrong (C : Type u₁) [Category.{v₁} C] (M : SymmMonoidal C) :
    StrongSymmMonoidal M.core M (_root_.CategoryTheory.Core.inclusion C) :=
  let _ := M.core.toMonoidalCategory; let _ := M.core.toSymmetricCategory
  let _ := M.toMonoidalCategory; let _ := M.toSymmetricCategory
  StrongSymmMonoidal.ofCoreMonoidal
    { εIso := Iso.refl M.tensorUnit
      μIso := fun X Y => Iso.refl (M.tensorObj X.of Y.of)
      μIso_hom_natural_left := fun f Z => by
        change M.whiskerRight f.iso.hom Z.of ≫ 𝟙 _ = 𝟙 _ ≫ M.tensorHom f.iso.hom (𝟙 Z.of)
        rw [comp_id, id_comp, M.whiskerRight_eq_tensorHom]
      μIso_hom_natural_right := fun X f => by
        change M.whiskerLeft X.of f.iso.hom ≫ 𝟙 _ = 𝟙 _ ≫ M.tensorHom (𝟙 X.of) f.iso.hom
        rw [comp_id, id_comp, M.whiskerLeft_eq_tensorHom]
      associativity := fun X Y Z => by
        change M.whiskerRight (𝟙 _) Z.of ≫ 𝟙 _ ≫ (M.associator X.of Y.of Z.of).hom =
          (M.associator X.of Y.of Z.of).hom ≫ M.whiskerLeft X.of (𝟙 _) ≫ 𝟙 _
        rw [M.whiskerRight_eq_tensorHom, M.whiskerLeft_eq_tensorHom,
          M.tensorHom_id, M.tensorHom_id]
        simp
      left_unitality := fun X => by
        change (M.leftUnitor X.of).hom =
          M.whiskerRight (𝟙 _) X.of ≫ 𝟙 _ ≫ (M.leftUnitor X.of).hom
        rw [M.whiskerRight_eq_tensorHom, M.tensorHom_id]
        simp
      right_unitality := fun X => by
        change (M.rightUnitor X.of).hom =
          M.whiskerLeft X.of (𝟙 _) ≫ 𝟙 _ ≫ (M.rightUnitor X.of).hom
        rw [M.whiskerLeft_eq_tensorHom, M.tensorHom_id]
        simp }
    (fun X Y => by
      change 𝟙 _ ≫ (M.braiding X.of Y.of).hom = (M.braiding X.of Y.of).hom ≫ 𝟙 _
      rw [id_comp, comp_id])

@[simp]
theorem coreInclusionStrong_εIso_hom (C : Type u₁) [Category.{v₁} C] (M : SymmMonoidal C) :
    (coreInclusionStrong C M).εIso.hom = 𝟙 M.tensorUnit := by
  let _ := M.core.toMonoidalCategory; let _ := M.toMonoidalCategory
  rfl

@[simp]
theorem coreInclusionStrong_μIso_hom (C : Type u₁) [Category.{v₁} C] (M : SymmMonoidal C)
    (X Y : _root_.CategoryTheory.Core C) :
    ((coreInclusionStrong C M).μIso X Y).hom = 𝟙 (M.tensorObj X.of Y.of) := by
  let _ := M.core.toMonoidalCategory; let _ := M.toMonoidalCategory
  rfl

end SymmMonoidal

namespace Core

scoped instance instEssentiallySmall
    {C : Type u₁} [Category.{v₁} C] [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} (_root_.CategoryTheory.Core C) :=
  EssentiallySmall.mk' (equivSmallModel.{w} C).core

/-- The groupoid core `Core C` of any tight symmetric bimonoidal category `C` inherits a canonical
tight symmetric bimonoidal structure via faithful inclusion `Core.inclusion C`. -/
instance instSymmBimonoidalCategory {C : Type u₁} [Category.{v₁} C] [SymmBimonoidalCategory C] :
    SymmBimonoidalCategory (_root_.CategoryTheory.Core C) :=
  SymmBimonoidalCategory.ofFaithful (_root_.CategoryTheory.Core.inclusion C)
    (SymmBimonoidalCategory.add (C := C)).core
    (SymmBimonoidalCategory.mul (C := C)).core
    (SymmMonoidal.coreInclusionStrong C (SymmBimonoidalCategory.add (C := C)))
    (SymmMonoidal.coreInclusionStrong C (SymmBimonoidalCategory.mul (C := C)))
    (fun X => _root_.CategoryTheory.Core.isoMk (SymmBimonoidalCategory.leftZeroMul X.of))
    (fun X => _root_.CategoryTheory.Core.isoMk (SymmBimonoidalCategory.rightZeroMul X.of))
    (fun X Y Z =>
      _root_.CategoryTheory.Core.isoMk (SymmBimonoidalCategory.leftDistrib X.of Y.of Z.of))
    (fun X Y Z =>
      _root_.CategoryTheory.Core.isoMk (SymmBimonoidalCategory.rightDistrib X.of Y.of Z.of))
    (fun X => by
      simp only [SymmMonoidal.coreInclusionStrong_εIso_hom,
        SymmMonoidal.coreInclusionStrong_μIso_hom, _root_.CategoryTheory.Core.inclusion_map]
      change (SymmBimonoidalCategory.mul (C := C)).whiskerRight (𝟙 _) X.of ≫ 𝟙 _ ≫
          (SymmBimonoidalCategory.leftZeroMul X.of).hom =
        (SymmBimonoidalCategory.leftZeroMul X.of).hom ≫ 𝟙 _
      rw [SymmMonoidal.whiskerRight_eq_tensorHom, SymmMonoidal.tensorHom_id,
        id_comp, id_comp, comp_id])
    (fun X => by
      simp only [SymmMonoidal.coreInclusionStrong_εIso_hom,
        SymmMonoidal.coreInclusionStrong_μIso_hom, _root_.CategoryTheory.Core.inclusion_map]
      change (SymmBimonoidalCategory.mul (C := C)).whiskerLeft X.of (𝟙 _) ≫ 𝟙 _ ≫
          (SymmBimonoidalCategory.rightZeroMul X.of).hom =
        (SymmBimonoidalCategory.rightZeroMul X.of).hom ≫ 𝟙 _
      rw [SymmMonoidal.whiskerLeft_eq_tensorHom, SymmMonoidal.tensorHom_id,
        id_comp, id_comp, comp_id])
    (fun X Y Z => by
      simp only [SymmMonoidal.coreInclusionStrong_μIso_hom,
        _root_.CategoryTheory.Core.inclusion_map]
      change (SymmBimonoidalCategory.mul (C := C)).whiskerLeft X.of (𝟙 _) ≫ 𝟙 _ ≫
          (SymmBimonoidalCategory.leftDistrib X.of Y.of Z.of).hom =
        (SymmBimonoidalCategory.leftDistrib X.of Y.of Z.of).hom ≫
          (SymmBimonoidalCategory.add (C := C)).tensorHom (𝟙 _) (𝟙 _) ≫ 𝟙 _
      rw [SymmMonoidal.whiskerLeft_eq_tensorHom, SymmMonoidal.tensorHom_id,
        SymmMonoidal.tensorHom_id, id_comp, id_comp, comp_id, comp_id])
    (fun X Y Z => by
      simp only [SymmMonoidal.coreInclusionStrong_μIso_hom,
        _root_.CategoryTheory.Core.inclusion_map]
      change (SymmBimonoidalCategory.mul (C := C)).whiskerRight (𝟙 _) Z.of ≫ 𝟙 _ ≫
          (SymmBimonoidalCategory.rightDistrib X.of Y.of Z.of).hom =
        (SymmBimonoidalCategory.rightDistrib X.of Y.of Z.of).hom ≫
          (SymmBimonoidalCategory.add (C := C)).tensorHom (𝟙 _) (𝟙 _) ≫ 𝟙 _
      rw [SymmMonoidal.whiskerRight_eq_tensorHom, SymmMonoidal.tensorHom_id,
        SymmMonoidal.tensorHom_id, id_comp, id_comp, comp_id, comp_id])

@[simp]
theorem zeroObj_of {C : Type u₁} [Category.{v₁} C] [SymmBimonoidalCategory C] :
    (SymmBimonoidalCategory.zeroObj (_root_.CategoryTheory.Core C)).of =
      SymmBimonoidalCategory.zeroObj C :=
  rfl

@[simp]
theorem oneObj_of {C : Type u₁} [Category.{v₁} C] [SymmBimonoidalCategory C] :
    (SymmBimonoidalCategory.oneObj (_root_.CategoryTheory.Core C)).of =
      SymmBimonoidalCategory.oneObj C :=
  rfl

@[simp]
theorem addObj_of {C : Type u₁} [Category.{v₁} C] [SymmBimonoidalCategory C]
    (X Y : _root_.CategoryTheory.Core C) :
    (SymmBimonoidalCategory.addObj X Y).of = SymmBimonoidalCategory.addObj X.of Y.of :=
  rfl

@[simp]
theorem mulObj_of {C : Type u₁} [Category.{v₁} C] [SymmBimonoidalCategory C]
    (X Y : _root_.CategoryTheory.Core C) :
    (SymmBimonoidalCategory.mulObj X Y).of = SymmBimonoidalCategory.mulObj X.of Y.of :=
  rfl

end Core

/-! ### 2. Isomorphism-class commutative semiring `IsoSemiring` -/

namespace SymmBimonoidalCategory

/-- The `w`-small type of isomorphism classes of objects of an essentially `w`-small category `C`,
carrying the commutative semiring structure induced by a `SymmBimonoidalCategory` structure on
`C`. -/
@[ext]
structure IsoSemiring (C : Type u₁) [Category.{v₁} C] [EssentiallySmall.{w} C] : Type w where
  /-- Underlying `TauCeti.ObjectCode` representative of the isomorphism class. -/
  raw : TauCeti.ObjectCode.{w} C

namespace IsoSemiring

section Basic

variable {C : Type u₁} [Category.{v₁} C] [EssentiallySmall.{w} C]

/-- Isomorphism class `⟨X⟩` of an object `X : C` in `IsoSemiring.{w} C`. -/
@[expose]
noncomputable def of (X : C) : IsoSemiring.{w} C :=
  ⟨TauCeti.objectCode.{w} X⟩

theorem of_eq_of_iff {X Y : C} :
    of.{w} X = of.{w} Y ↔ Nonempty (X ≅ Y) := by
  rw [IsoSemiring.ext_iff]
  exact TauCeti.objectCode_eq_objectCode_iff

theorem of_congr {X Y : C} (e : X ≅ Y) : of.{w} X = of.{w} Y :=
  of_eq_of_iff.mpr ⟨e⟩

theorem of_surjective : Function.Surjective (of.{w} (C := C)) := fun c => by
  obtain ⟨X, hX⟩ := TauCeti.objectCode_surjective c.raw
  exact ⟨X, IsoSemiring.ext hX⟩

/-- Chosen object representative of an isomorphism class `c : IsoSemiring.{w} C`. -/
@[expose]
noncomputable def rep (c : IsoSemiring.{w} C) : C :=
  Function.surjInv of_surjective c

@[simp]
theorem of_rep (c : IsoSemiring.{w} C) : of.{w} (rep c) = c :=
  Function.surjInv_eq of_surjective c

end Basic

section Semiring

variable {C : Type u₁} [Category.{v₁} C] [SymmBimonoidalCategory C] [EssentiallySmall.{w} C]

noncomputable instance instZero : Zero (IsoSemiring.{w} C) :=
  ⟨of.{w} (zeroObj C)⟩

noncomputable instance instOne : One (IsoSemiring.{w} C) :=
  ⟨of.{w} (oneObj C)⟩

noncomputable instance instAdd : Add (IsoSemiring.{w} C) :=
  ⟨fun a b => of.{w} (addObj (rep a) (rep b))⟩

noncomputable instance instMul : Mul (IsoSemiring.{w} C) :=
  ⟨fun a b => of.{w} (mulObj (rep a) (rep b))⟩

@[simp]
theorem of_zeroObj : of.{w} (zeroObj C) = 0 :=
  rfl

@[simp]
theorem of_oneObj : of.{w} (oneObj C) = 1 :=
  rfl

@[simp]
theorem of_addObj (X Y : C) : of.{w} (addObj X Y) = of.{w} X + of.{w} Y := by
  obtain ⟨eX⟩ := of_eq_of_iff.mp (of_rep (of.{w} X)).symm
  obtain ⟨eY⟩ := of_eq_of_iff.mp (of_rep (of.{w} Y)).symm
  exact of_congr (addIso eX eY)

@[simp]
theorem of_mulObj (X Y : C) : of.{w} (mulObj X Y) = of.{w} X * of.{w} Y := by
  obtain ⟨eX⟩ := of_eq_of_iff.mp (of_rep (of.{w} X)).symm
  obtain ⟨eY⟩ := of_eq_of_iff.mp (of_rep (of.{w} Y)).symm
  exact of_congr (mulIso eX eY)

noncomputable instance instCommSemiring : CommSemiring (IsoSemiring.{w} C) where
  add_assoc a b c := by
    obtain ⟨X, rfl⟩ := of_surjective a
    obtain ⟨Y, rfl⟩ := of_surjective b
    obtain ⟨Z, rfl⟩ := of_surjective c
    simp only [← of_addObj]
    exact of_congr ((add (C := C)).associator X Y Z)
  zero_add a := by
    obtain ⟨X, rfl⟩ := of_surjective a
    rw [← of_zeroObj, ← of_addObj]
    exact of_congr ((add (C := C)).leftUnitor X)
  add_zero a := by
    obtain ⟨X, rfl⟩ := of_surjective a
    rw [← of_zeroObj, ← of_addObj]
    exact of_congr ((add (C := C)).rightUnitor X)
  nsmul := nsmulRec
  add_comm a b := by
    obtain ⟨X, rfl⟩ := of_surjective a
    obtain ⟨Y, rfl⟩ := of_surjective b
    simp only [← of_addObj]
    exact of_congr ((add (C := C)).braiding X Y)
  mul_assoc a b c := by
    obtain ⟨X, rfl⟩ := of_surjective a
    obtain ⟨Y, rfl⟩ := of_surjective b
    obtain ⟨Z, rfl⟩ := of_surjective c
    simp only [← of_mulObj]
    exact of_congr ((mul (C := C)).associator X Y Z)
  one_mul a := by
    obtain ⟨X, rfl⟩ := of_surjective a
    rw [← of_oneObj, ← of_mulObj]
    exact of_congr ((mul (C := C)).leftUnitor X)
  mul_one a := by
    obtain ⟨X, rfl⟩ := of_surjective a
    rw [← of_oneObj, ← of_mulObj]
    exact of_congr ((mul (C := C)).rightUnitor X)
  npow := npowRec
  zero_mul a := by
    obtain ⟨X, rfl⟩ := of_surjective a
    rw [← of_zeroObj, ← of_mulObj]
    exact of_congr (leftZeroMul X)
  mul_zero a := by
    obtain ⟨X, rfl⟩ := of_surjective a
    rw [← of_zeroObj, ← of_mulObj]
    exact of_congr (rightZeroMul X)
  left_distrib a b c := by
    obtain ⟨X, rfl⟩ := of_surjective a
    obtain ⟨Y, rfl⟩ := of_surjective b
    obtain ⟨Z, rfl⟩ := of_surjective c
    simp only [← of_addObj, ← of_mulObj]
    exact of_congr (leftDistrib X Y Z)
  right_distrib a b c := by
    obtain ⟨X, rfl⟩ := of_surjective a
    obtain ⟨Y, rfl⟩ := of_surjective b
    obtain ⟨Z, rfl⟩ := of_surjective c
    simp only [← of_addObj, ← of_mulObj]
    exact of_congr (rightDistrib X Y Z)
  mul_comm a b := by
    obtain ⟨X, rfl⟩ := of_surjective a
    obtain ⟨Y, rfl⟩ := of_surjective b
    simp only [← of_mulObj]
    exact of_congr ((mul (C := C)).braiding X Y)

/-- Descend an isomorphism-invariant semiring-preserving object map `φ : C → S` to a semiring
homomorphism `IsoSemiring.{w} C →+* S`. -/
@[expose]
noncomputable def liftRingHom {S : Type*} [NonAssocSemiring S] (φ : C → S)
    (hcongr : ∀ {X Y : C}, Nonempty (X ≅ Y) → φ X = φ Y)
    (hzero : φ (zeroObj C) = 0)
    (hone : φ (oneObj C) = 1)
    (hadd : ∀ X Y : C, φ (addObj X Y) = φ X + φ Y)
    (hmul : ∀ X Y : C, φ (mulObj X Y) = φ X * φ Y) :
    IsoSemiring.{w} C →+* S where
  toFun c := φ (rep c)
  map_zero' := (hcongr (of_eq_of_iff.mp (of_rep (of.{w} (zeroObj C))))).trans hzero
  map_one' := (hcongr (of_eq_of_iff.mp (of_rep (of.{w} (oneObj C))))).trans hone
  map_add' a b := by
    have hab := of_rep (a + b)
    change of.{w} (rep (a + b)) = of.{w} (addObj (rep a) (rep b)) at hab
    exact (hcongr (of_eq_of_iff.mp hab)).trans (hadd (rep a) (rep b))
  map_mul' a b := by
    have hab := of_rep (a * b)
    change of.{w} (rep (a * b)) = of.{w} (mulObj (rep a) (rep b)) at hab
    exact (hcongr (of_eq_of_iff.mp hab)).trans (hmul (rep a) (rep b))

@[simp]
theorem liftRingHom_of {S : Type*} [NonAssocSemiring S] (φ : C → S)
    (hcongr : ∀ {X Y : C}, Nonempty (X ≅ Y) → φ X = φ Y)
    (hzero : φ (zeroObj C) = 0)
    (hone : φ (oneObj C) = 1)
    (hadd : ∀ X Y : C, φ (addObj X Y) = φ X + φ Y)
    (hmul : ∀ X Y : C, φ (mulObj X Y) = φ X * φ Y) (X : C) :
    liftRingHom φ hcongr hzero hone hadd hmul (of.{w} X) = φ X :=
  hcongr (of_eq_of_iff.mp (of_rep (of.{w} X)))

end Semiring

end IsoSemiring

/-! ### 3. The Grothendieck ring `K_0(C)` and its universal property and functoriality -/

/-- The Grothendieck ring `K_0(C)` of a `w`-essentially small tight symmetric bimonoidal category
`C`, defined as the additive Grothendieck group completion of `IsoSemiring.{w} C` equipped with its
induced commutative ring structure. -/
@[expose]
def GrothendieckRing (C : Type u₁) [Category.{v₁} C] [SymmBimonoidalCategory C]
    [EssentiallySmall.{w} C] : Type w :=
  Algebra.GrothendieckAddGroup (IsoSemiring.{w} C)

namespace GrothendieckRing

/-- An isomorphism-invariant object map `C → R` into a (possibly nonassociative) ring `R`
preserving `0`, `1`, `⊕`, and `⊗`. -/
@[ext]
structure BimonoidalInvariant (C : Type u₁) [Category.{v₁} C] [SymmBimonoidalCategory C]
    (R : Type*) [NonAssocRing R] where
  /-- Underlying function on objects. -/
  toFun : C → R
  /-- Isomorphism invariance. -/
  congr' : ∀ {X Y : C}, Nonempty (X ≅ Y) → toFun X = toFun Y
  /-- Preservation of `0_C`. -/
  map_zeroObj' : toFun (zeroObj C) = 0
  /-- Preservation of `1_C`. -/
  map_oneObj' : toFun (oneObj C) = 1
  /-- Additivity on `X ⊕ Y`. -/
  map_addObj' : ∀ X Y : C, toFun (addObj X Y) = toFun X + toFun Y
  /-- Multiplicativity on `X ⊗ Y`. -/
  map_mulObj' : ∀ X Y : C, toFun (mulObj X Y) = toFun X * toFun Y

instance instFunLikeBimonoidalInvariant {C : Type u₁} [Category.{v₁} C] [SymmBimonoidalCategory C]
    {R : Type*} [NonAssocRing R] : FunLike (BimonoidalInvariant C R) C R where
  coe := BimonoidalInvariant.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

section Basic

variable {C : Type u₁} [Category.{v₁} C] [SymmBimonoidalCategory C] [EssentiallySmall.{w} C]

noncomputable instance instCommRing : CommRing (GrothendieckRing.{w} C) :=
  inferInstanceAs (CommRing (Algebra.GrothendieckAddGroup (IsoSemiring.{w} C)))

/-- Canonical semiring homomorphism `IsoSemiring.{w} C →+* GrothendieckRing.{w} C`. -/
@[expose]
noncomputable def ofIsoSemiring : IsoSemiring.{w} C →+* GrothendieckRing.{w} C :=
  Algebra.GrothendieckAddGroup.ofRingHom

/-- Canonical class `[X] ∈ K_0(C)` of an object `X : C`. -/
@[expose]
noncomputable def of (X : C) : GrothendieckRing.{w} C :=
  Algebra.GrothendieckAddGroup.of (IsoSemiring.of.{w} X)

@[simp]
theorem ofIsoSemiring_of (X : C) : ofIsoSemiring (IsoSemiring.of.{w} X) = of.{w} X :=
  Algebra.GrothendieckAddGroup.ofRingHom_apply _

@[simp]
theorem of_zeroObj : of.{w} (zeroObj C) = 0 := by
  rw [← ofIsoSemiring_of, IsoSemiring.of_zeroObj, map_zero]

@[simp]
theorem of_oneObj : of.{w} (oneObj C) = 1 := by
  rw [← ofIsoSemiring_of, IsoSemiring.of_oneObj, map_one]

@[simp]
theorem of_addObj (X Y : C) : of.{w} (addObj X Y) = of.{w} X + of.{w} Y := by
  rw [← ofIsoSemiring_of, IsoSemiring.of_addObj, map_add, ofIsoSemiring_of, ofIsoSemiring_of]

@[simp]
theorem of_mulObj (X Y : C) : of.{w} (mulObj X Y) = of.{w} X * of.{w} Y := by
  rw [← ofIsoSemiring_of, IsoSemiring.of_mulObj, map_mul, ofIsoSemiring_of, ofIsoSemiring_of]

theorem of_congr {X Y : C} (e : X ≅ Y) : of.{w} X = of.{w} Y :=
  congrArg Algebra.GrothendieckAddGroup.of (IsoSemiring.of_congr e)

/-- Every element of `K_0(C)` is a formal difference `[X] - [Y]` of classes of objects of `C`. -/
theorem exists_eq_sub_of (z : GrothendieckRing.{w} C) :
    ∃ X Y : C, z = of.{w} X - of.{w} Y := by
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  obtain ⟨X, rfl⟩ := IsoSemiring.of_surjective a
  obtain ⟨Y, rfl⟩ := IsoSemiring.of_surjective b
  exact ⟨X, Y, rfl⟩

/-- Two ring homomorphisms out of `K_0(C)` are equal iff they agree on all object classes `[X]`. -/
@[ext]
theorem ringHom_ext {R : Type*} [NonAssocRing R] {f g : GrothendieckRing.{w} C →+* R}
    (h : ∀ X : C, f (of.{w} X) = g (of.{w} X)) : f = g :=
  Algebra.GrothendieckAddGroup.ringHom_ext fun a => by
    obtain ⟨X, rfl⟩ := IsoSemiring.of_surjective a
    exact h X

/-- Universal property of `K_0(C)`: ring homomorphisms `GrothendieckRing.{w} C →+* R` correspond
bijectively to `BimonoidalInvariant C R`. -/
@[expose]
noncomputable def liftEquiv {R : Type*} [NonAssocRing R] :
    BimonoidalInvariant C R ≃ (GrothendieckRing.{w} C →+* R) where
  toFun φ := Algebra.GrothendieckAddGroup.liftRingHom
    (IsoSemiring.liftRingHom φ φ.congr' φ.map_zeroObj' φ.map_oneObj' φ.map_addObj' φ.map_mulObj')
  invFun Φ :=
    { toFun := fun X => Φ (of.{w} X)
      congr' := fun ⟨e⟩ => congrArg Φ (of_congr e)
      map_zeroObj' := by rw [of_zeroObj, map_zero]
      map_oneObj' := by rw [of_oneObj, map_one]
      map_addObj' := fun X Y => by rw [of_addObj, map_add]
      map_mulObj' := fun X Y => by rw [of_mulObj, map_mul] }
  left_inv φ := by
    ext X
    change Algebra.GrothendieckAddGroup.liftRingHom _
        (Algebra.GrothendieckAddGroup.of (IsoSemiring.of.{w} X)) = φ X
    exact (Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ (IsoSemiring.of.{w} X)).trans
      (IsoSemiring.liftRingHom_of φ φ.congr' φ.map_zeroObj' φ.map_oneObj'
        φ.map_addObj' φ.map_mulObj' X)
  right_inv Φ := by
    ext X
    change Algebra.GrothendieckAddGroup.liftRingHom _
        (Algebra.GrothendieckAddGroup.of (IsoSemiring.of.{w} X)) = Φ (of.{w} X)
    exact (Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ (IsoSemiring.of.{w} X)).trans
      (IsoSemiring.liftRingHom_of _ _ _ _ _ _ X)

@[simp]
theorem liftEquiv_of {R : Type*} [NonAssocRing R] (φ : BimonoidalInvariant C R) (X : C) :
    liftEquiv.{w} φ (of.{w} X) = φ X :=
  DFunLike.congr_fun (liftEquiv.{w}.left_inv φ) X

@[simp]
theorem liftEquiv_symm_apply {R : Type*} [NonAssocRing R]
    (Φ : GrothendieckRing.{w} C →+* R) (X : C) :
    (liftEquiv.{w}.symm Φ) X = Φ (of.{w} X) :=
  rfl

end Basic

section Functoriality

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [SymmBimonoidalCategory C] [SymmBimonoidalCategory D] [SymmBimonoidalCategory E]
  [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D] [EssentiallySmall.{w₃} E]

/-- Induced ring homomorphism `K_0(F) : K_0(C) →+* K_0(D)` of a strong symmetric bimonoidal
functor `F : C → D`. -/
@[expose]
noncomputable def map (F : StrongSymmBimonoidalFunctor C D) :
    GrothendieckRing.{w₁} C →+* GrothendieckRing.{w₂} D :=
  liftEquiv.{w₁}
    { toFun := fun X => of.{w₂} (F.toFunctor.obj X)
      congr' := fun ⟨e⟩ => of_congr (F.toFunctor.mapIso e)
      map_zeroObj' := (of_congr F.addMonoidal.εIso.symm).trans of_zeroObj
      map_oneObj' := (of_congr F.mulMonoidal.εIso.symm).trans of_oneObj
      map_addObj' := fun X Y =>
        (of_congr (F.addMonoidal.μIso X Y).symm).trans (of_addObj _ _)
      map_mulObj' := fun X Y =>
        (of_congr (F.mulMonoidal.μIso X Y).symm).trans (of_mulObj _ _) }

@[simp]
theorem map_of (F : StrongSymmBimonoidalFunctor C D) (X : C) :
    map.{w₁, w₂} F (of.{w₁} X) = of.{w₂} (F.toFunctor.obj X) :=
  liftEquiv_of _ X

@[simp]
theorem map_id :
    map.{w₁, w₁} (StrongSymmBimonoidalFunctor.id C) = RingHom.id (GrothendieckRing.{w₁} C) := by
  ext X
  simp

theorem map_comp (F : StrongSymmBimonoidalFunctor C D) (G : StrongSymmBimonoidalFunctor D E) :
    map.{w₁, w₃} (F.comp G) = (map.{w₂, w₃} G).comp (map.{w₁, w₂} F) := by
  ext X
  simp

/-- 2-invariance of `K_0`: symmetric bimonoidal naturally isomorphic functors induce identical
ring homomorphisms on `K_0`. -/
theorem map_eq_of_natIso {F G : StrongSymmBimonoidalFunctor C D}
    (η : SymmBimonoidalNatIso F G) :
    map.{w₁, w₂} F = map.{w₁, w₂} G := by
  ext X
  simp only [map_of]
  exact of_congr (η.iso.app X)

/-- A pair of strong symmetric bimonoidal functors `F : C → D` and `G : D → C` inverse up to
symmetric bimonoidal natural isomorphisms induces a ring isomorphism `K_0(C) ≃+* K_0(D)`. -/
@[expose]
noncomputable def equivOfNatIso (F : StrongSymmBimonoidalFunctor C D)
    (G : StrongSymmBimonoidalFunctor D C)
    (η₁ : SymmBimonoidalNatIso (StrongSymmBimonoidalFunctor.id C) (F.comp G))
    (η₂ : SymmBimonoidalNatIso (G.comp F) (StrongSymmBimonoidalFunctor.id D)) :
    GrothendieckRing.{w₁} C ≃+* GrothendieckRing.{w₂} D :=
  RingEquiv.ofRingHom (map.{w₁, w₂} F) (map.{w₂, w₁} G)
    (by rw [← map_comp, map_eq_of_natIso η₂, map_id])
    (by rw [← map_comp, ← map_eq_of_natIso η₁, map_id])

@[simp]
theorem equivOfNatIso_apply (F : StrongSymmBimonoidalFunctor C D)
    (G : StrongSymmBimonoidalFunctor D C)
    (η₁ : SymmBimonoidalNatIso (StrongSymmBimonoidalFunctor.id C) (F.comp G))
    (η₂ : SymmBimonoidalNatIso (G.comp F) (StrongSymmBimonoidalFunctor.id D))
    (z : GrothendieckRing.{w₁} C) :
    equivOfNatIso.{w₁, w₂} F G η₁ η₂ z = map.{w₁, w₂} F z :=
  rfl

@[simp]
theorem equivOfNatIso_symm_apply (F : StrongSymmBimonoidalFunctor C D)
    (G : StrongSymmBimonoidalFunctor D C)
    (η₁ : SymmBimonoidalNatIso (StrongSymmBimonoidalFunctor.id C) (F.comp G))
    (η₂ : SymmBimonoidalNatIso (G.comp F) (StrongSymmBimonoidalFunctor.id D))
    (z : GrothendieckRing.{w₂} D) :
    (equivOfNatIso.{w₁, w₂} F G η₁ η₂).symm z = map.{w₂, w₁} G z :=
  rfl

end Functoriality

end GrothendieckRing

/-! ### 4. Base cases (`*` and `Core FintypeCat`) and distributivity sharpness -/

section BaseCases

open scoped PaperLib.CategoryTheory.Core

/-- Symmetric monoidal structure on the discrete one-object category `Discrete PUnit`. -/
@[expose]
def discretePUnitSymmMonoidal : SymmMonoidal (Discrete PUnit.{w + 1}) :=
  let m : MonoidalCategory (Discrete PUnit.{w + 1}) :=
    { tensorObj := fun _ _ => ⟨PUnit.unit⟩
      whiskerLeft := fun _ _ _ _ => 𝟙 _
      whiskerRight := fun _ _ => 𝟙 _
      tensorHom := fun _ _ => 𝟙 _
      tensorUnit := ⟨PUnit.unit⟩
      associator := fun _ _ _ => Iso.refl _
      leftUnitor := fun _ => Iso.refl _
      rightUnitor := fun _ => Iso.refl _ }
  let s : @SymmetricCategory (Discrete PUnit.{w + 1}) _ m :=
    let _ := m
    { braiding := fun _ _ => Iso.refl _ }
  ⟨m, s⟩

/-- Unique tight symmetric bimonoidal structure on the terminal category `Discrete PUnit`. -/
instance instSymmBimonoidalCategoryDiscretePUnit :
    SymmBimonoidalCategory (Discrete PUnit.{w + 1}) where
  add := discretePUnitSymmMonoidal
  mul := discretePUnitSymmMonoidal
  leftZeroMul _ := Iso.refl _
  rightZeroMul _ := Iso.refl _
  leftDistrib _ _ _ := Iso.refl _
  rightDistrib _ _ _ := Iso.refl _

private theorem subsingleton_symmMonoidal_discretePUnit :
    Subsingleton (SymmMonoidal (Discrete PUnit.{w + 1})) := by
  refine ⟨fun ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ => ?_⟩
  have hm : m₁ = m₂ := by
    have hst : m₁.toMonoidalCategoryStruct = m₂.toMonoidalCategoryStruct := by
      let st₁ := m₁.toMonoidalCategoryStruct
      let st₂ := m₂.toMonoidalCategoryStruct
      change st₁ = st₂
      cases st₁ with
      | mk to₁ wl₁ wr₁ th₁ tu₁ al₁ lu₁ ru₁ =>
        cases st₂ with
        | mk to₂ wl₂ wr₂ th₂ tu₂ al₂ lu₂ ru₂ =>
          have hto : to₁ = to₂ := funext fun _ => funext fun _ => Subsingleton.elim _ _
          have htu : tu₁ = tu₂ := Subsingleton.elim _ _
          subst hto htu
          congr 1
          · funext _ _ _ _; exact Subsingleton.elim _ _
          · funext _ _ _ _; exact Subsingleton.elim _ _
          · funext _ _ _ _ _ _; exact Subsingleton.elim _ _
          · funext _ _ _; exact Iso.ext (Subsingleton.elim _ _)
          · funext _; exact Iso.ext (Subsingleton.elim _ _)
          · funext _; exact Iso.ext (Subsingleton.elim _ _)
    cases m₁
    cases m₂
    dsimp only at hst
    subst hst
    congr 1
  subst hm
  congr 1
  have hb : s₁.toBraidedCategory = s₂.toBraidedCategory := by
    let b₁ := s₁.toBraidedCategory
    let b₂ := s₂.toBraidedCategory
    change b₁ = b₂
    cases b₁ with
    | mk br₁ =>
      cases b₂ with
      | mk br₂ =>
        congr 1
        funext _ _; exact Iso.ext (Subsingleton.elim _ _)
  cases s₁
  cases s₂
  dsimp only at hb
  subst hb
  congr 1

/-- The tight symmetric bimonoidal structure on `Discrete PUnit.{w + 1}` is unique. -/
theorem subsingleton_symmBimonoidalCategory_discretePUnit :
    Subsingleton (SymmBimonoidalCategory (Discrete PUnit.{w + 1})) := by
  let _ := subsingleton_symmMonoidal_discretePUnit.{w}
  refine ⟨fun S₁ S₂ => ?_⟩
  cases S₁ with
  | mk a₁ m₁ lz₁ rz₁ ld₁ rd₁ =>
    cases S₂ with
    | mk a₂ m₂ lz₂ rz₂ ld₂ rd₂ =>
      have ha : a₁ = a₂ := Subsingleton.elim _ _
      have hm : m₁ = m₂ := Subsingleton.elim _ _
      subst ha hm
      congr 1
      · funext _; exact Iso.ext (Subsingleton.elim _ _)
      · funext _; exact Iso.ext (Subsingleton.elim _ _)
      · funext _ _ _; exact Iso.ext (Subsingleton.elim _ _)
      · funext _ _ _; exact Iso.ext (Subsingleton.elim _ _)

scoped instance instEssentiallySmallDiscretePUnit :
    EssentiallySmall.{w} (Discrete PUnit.{w + 1}) :=
  Discrete.essentiallySmallOfSmall

/-- `K_0(*)` of the terminal tight symmetric bimonoidal category is the zero ring (`0 = 1`). -/
instance GrothendieckRing.instSubsingletonDiscretePUnit :
    Subsingleton (GrothendieckRing.{w} (Discrete PUnit.{w + 1})) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← GrothendieckRing.of_zeroObj, ← GrothendieckRing.of_oneObj]
  rfl

/-- `FintypeCat.{w}` is `w`-essentially small via `FintypeCat.Skeleton.equivalence`. -/
scoped instance instEssentiallySmallFintypeCat :
    EssentiallySmall.{w} FintypeCat.{w} :=
  EssentiallySmall.mk' FintypeCat.Skeleton.equivalence.symm

/-- Disjoint-union symmetric monoidal structure `(⊕, PEmpty)` on `FintypeCat.{w}`. -/
@[expose]
def fintypeCatAddSymmMonoidal : SymmMonoidal FintypeCat.{w} :=
  let m : MonoidalCategory FintypeCat.{w} :=
    { tensorObj := fun X Y => FintypeCat.of (X ⊕ Y)
      whiskerLeft := fun X _ _ f => FintypeCat.homMk (Sum.map id f)
      whiskerRight := fun f Y => FintypeCat.homMk (Sum.map f id)
      tensorHom := fun f g => FintypeCat.homMk (Sum.map f g)
      tensorUnit := FintypeCat.of PEmpty.{w + 1}
      associator := fun X Y Z => FintypeCat.equivEquivIso (Equiv.sumAssoc X Y Z)
      leftUnitor := fun X => FintypeCat.equivEquivIso (Equiv.emptySum PEmpty.{w + 1} X)
      rightUnitor := fun X => FintypeCat.equivEquivIso (Equiv.sumEmpty X PEmpty.{w + 1})
      tensorHom_def := fun _ _ => by ext z; cases z <;> rfl
      id_tensorHom_id := fun _ _ => by ext z; cases z <;> rfl
      tensorHom_comp_tensorHom := fun _ _ _ _ => by ext z; cases z <;> rfl
      whiskerLeft_id := fun _ _ => by ext z; cases z <;> rfl
      id_whiskerRight := fun _ _ => by ext z; cases z <;> rfl
      associator_naturality := fun _ _ _ => by ext z; rcases z with (x | y) | z <;> rfl
      leftUnitor_naturality := fun _ => by
        ext z; cases z with | inl e => exact isEmptyElim e | inr _ => rfl
      rightUnitor_naturality := fun _ => by
        ext z; cases z with | inl _ => rfl | inr e => exact isEmptyElim e
      pentagon := fun _ _ _ _ => by ext z; rcases z with ((w | x) | y) | z <;> rfl
      triangle := fun _ Y => by
        ext z; rcases z with (x | e) | y
        · rfl
        · exact isEmptyElim e
        · rfl }
  let s : @SymmetricCategory FintypeCat.{w} _ m :=
    let _ := m
    { braiding := fun X Y => FintypeCat.equivEquivIso (Equiv.sumComm X Y)
      braiding_naturality_right := fun _ _ _ _ => by ext z; cases z <;> rfl
      braiding_naturality_left := fun _ _ => by ext z; cases z <;> rfl
      hexagon_forward := fun _ _ _ => by ext z; rcases z with (x | y) | z <;> rfl
      hexagon_reverse := fun _ _ _ => by ext z; rcases z with x | (y | z) <;> rfl
      symmetry := fun _ _ => by ext z; cases z <;> rfl }
  ⟨m, s⟩

/-- Cartesian-product symmetric monoidal structure `(×, PUnit)` on `FintypeCat.{w}`. -/
@[expose]
def fintypeCatMulSymmMonoidal : SymmMonoidal FintypeCat.{w} :=
  let m : MonoidalCategory FintypeCat.{w} :=
    { tensorObj := fun X Y => FintypeCat.of (X × Y)
      whiskerLeft := fun X _ _ f => FintypeCat.homMk (Prod.map id f)
      whiskerRight := fun f Y => FintypeCat.homMk (Prod.map f id)
      tensorHom := fun f g => FintypeCat.homMk (Prod.map f g)
      tensorUnit := FintypeCat.of PUnit.{w + 1}
      associator := fun X Y Z => FintypeCat.equivEquivIso (Equiv.prodAssoc X Y Z)
      leftUnitor := fun X => FintypeCat.equivEquivIso (Equiv.punitProd X)
      rightUnitor := fun X => FintypeCat.equivEquivIso (Equiv.prodPUnit X) }
  let s : @SymmetricCategory FintypeCat.{w} _ m :=
    let _ := m
    { braiding := fun X Y => FintypeCat.equivEquivIso (Equiv.prodComm X Y) }
  ⟨m, s⟩

/-- Tight symmetric bimonoidal structure on `FintypeCat.{w}` with `(⊕, PEmpty)` and `(×, PUnit)`
(which restricts automatically to `Core FintypeCat.{w}` via `Core.instSymmBimonoidalCategory`). -/
instance instSymmBimonoidalCategoryFintypeCat : SymmBimonoidalCategory FintypeCat.{w} where
  add := fintypeCatAddSymmMonoidal
  mul := fintypeCatMulSymmMonoidal
  leftZeroMul X :=
    FintypeCat.equivEquivIso (Equiv.equivOfIsEmpty (PEmpty.{w + 1} × X) PEmpty.{w + 1})
  rightZeroMul X :=
    FintypeCat.equivEquivIso (Equiv.equivOfIsEmpty (X × PEmpty.{w + 1}) PEmpty.{w + 1})
  leftDistrib X Y Z := FintypeCat.equivEquivIso (Equiv.prodSumDistrib X Y Z)
  rightDistrib X Y Z := FintypeCat.equivEquivIso (Equiv.sumProdDistrib X Y Z)
  leftZeroMul_naturality _ := by ext ⟨e, _⟩; cases e
  rightZeroMul_naturality _ := by ext ⟨_, e⟩; cases e
  leftDistrib_naturality _ _ _ := by ext ⟨_, yz⟩; cases yz <;> rfl
  rightDistrib_naturality _ _ _ := by ext ⟨xy, _⟩; cases xy <;> rfl
  rightDistrib_braiding _ _ _ := by ext ⟨xy, _⟩; cases xy <;> rfl
  leftDistrib_addBraiding _ _ _ := by ext ⟨_, yz⟩; cases yz <;> rfl
  rightDistrib_addBraiding _ _ _ := by ext ⟨xy, _⟩; cases xy <;> rfl
  leftDistrib_addAssoc _ _ _ _ := by ext ⟨_, yzw⟩; rcases yzw with (y | z) | w <;> rfl
  rightDistrib_addAssoc _ _ _ _ := by ext ⟨xyzw, _⟩; rcases xyzw with (x | y) | z <;> rfl
  leftDistrib_mulAssoc _ _ _ _ := by ext ⟨⟨_, _⟩, zw⟩; cases zw <;> rfl
  rightDistrib_mulAssoc _ _ _ _ := by ext ⟨⟨xy, _⟩, _⟩; cases xy <;> rfl
  middleDistrib_mulAssoc _ _ _ _ := by ext ⟨⟨_, yz⟩, _⟩; cases yz <;> rfl
  leftDistrib_mulLeftUnitor _ _ := by ext ⟨_, xy⟩; cases xy <;> rfl
  rightDistrib_mulRightUnitor _ _ := by ext ⟨xy, _⟩; cases xy <;> rfl
  fourDistrib_interchange X Y Z W := by
    rw [fintypeCatAddSymmMonoidal.fourInterchange_hom_eq]
    ext ⟨xy, zw⟩
    cases xy <;> cases zw <;> rfl
  leftZeroMul_zero := by ext ⟨e, _⟩; cases e
  zeroMul_braiding _ := by ext ⟨e, _⟩; cases e
  leftZeroMul_one := by ext ⟨e, _⟩; cases e
  rightZeroMul_one := by ext ⟨_, e⟩; cases e
  leftZeroMul_mulAssoc _ _ := by ext ⟨⟨e, _⟩, _⟩; cases e
  middleZeroMul_mulAssoc _ _ := by ext ⟨⟨_, e⟩, _⟩; cases e
  rightZeroMul_mulAssoc _ _ := by ext ⟨⟨_, _⟩, e⟩; cases e
  leftDistrib_addLeftUnitor _ _ := by
    ext ⟨_, ey⟩; cases ey with | inl e => cases e | inr _ => rfl
  leftDistrib_addRightUnitor _ _ := by
    ext ⟨_, ye⟩; cases ye with | inl _ => rfl | inr e => cases e
  rightDistrib_addLeftUnitor _ _ := by
    ext ⟨ex, _⟩; cases ex with | inl e => cases e | inr _ => rfl
  rightDistrib_addRightUnitor _ _ := by
    ext ⟨xe, _⟩; cases xe with | inl _ => rfl | inr e => cases e
  leftDistrib_zero_left _ _ := by ext ⟨e, _⟩; cases e

@[simp]
theorem fintypeCat_zeroObj : zeroObj FintypeCat.{w} = FintypeCat.of PEmpty.{w + 1} :=
  rfl

@[simp]
theorem fintypeCat_oneObj : oneObj FintypeCat.{w} = FintypeCat.of PUnit.{w + 1} :=
  rfl

@[simp]
theorem fintypeCat_addObj (X Y : FintypeCat.{w}) : addObj X Y = FintypeCat.of (X ⊕ Y) :=
  rfl

@[simp]
theorem fintypeCat_mulObj (X Y : FintypeCat.{w}) : mulObj X Y = FintypeCat.of (X × Y) :=
  rfl

namespace GrothendieckRing

/-- Cardinality invariant `Core FintypeCat.{w} → ℤ` sending `X` to `(Nat.card X.of : ℤ)`. -/
@[expose]
noncomputable def fintypeCoreCardInvariant :
    BimonoidalInvariant (_root_.CategoryTheory.Core FintypeCat.{w}) ℤ where
  toFun X := (Nat.card X.of : ℤ)
  congr' := fun ⟨e⟩ =>
    congrArg (Nat.cast (R := ℤ)) (Nat.card_congr (FintypeCat.equivEquivIso.symm e.hom.iso))
  map_zeroObj' := by simp
  map_oneObj' := by simp
  map_addObj' X Y := by
    let _ : Fintype X.of := X.of.fintype
    let _ : Fintype Y.of := Y.of.fintype
    simp [Nat.card_eq_fintype_card]
  map_mulObj' X Y := by
    let _ : Fintype X.of := X.of.fintype
    let _ : Fintype Y.of := Y.of.fintype
    simp [Nat.card_eq_fintype_card]

@[simp]
theorem fintypeCoreCardInvariant_apply (X : _root_.CategoryTheory.Core FintypeCat.{w}) :
    fintypeCoreCardInvariant.{w} X = (Nat.card X.of : ℤ) :=
  rfl

private theorem of_fin_eq_natCast (n : ℕ) :
    of.{w} (_root_.CategoryTheory.Core.mk (FintypeCat.of (ULift.{w} (Fin n)))) =
      (n : GrothendieckRing.{w} (_root_.CategoryTheory.Core FintypeCat.{w})) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, ← of_zeroObj]
    have e0 : FintypeCat.of (ULift.{w} (Fin 0)) ≅ zeroObj FintypeCat.{w} :=
      FintypeCat.equivEquivIso (Equiv.equivOfIsEmpty (ULift.{w} (Fin 0)) PEmpty.{w + 1})
    exact of_congr (_root_.CategoryTheory.Core.isoMk e0)
  | succ k ih =>
    let fin1EquivPUnit : Fin 1 ≃ PUnit.{w + 1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
    have heq : ULift.{w} (Fin (k + 1)) ≃ (ULift.{w} (Fin k) ⊕ PUnit.{w + 1}) :=
      Equiv.ulift.trans ((finSumFinEquiv (m := k) (n := 1)).symm.trans
        (Equiv.sumCongr Equiv.ulift.symm fin1EquivPUnit))
    have e1 : FintypeCat.of (ULift.{w} (Fin (k + 1))) ≅
        addObj (FintypeCat.of (ULift.{w} (Fin k))) (oneObj FintypeCat.{w}) :=
      FintypeCat.equivEquivIso heq
    have hiso : _root_.CategoryTheory.Core.mk (FintypeCat.of (ULift.{w} (Fin (k + 1)))) ≅
        addObj (_root_.CategoryTheory.Core.mk (FintypeCat.of (ULift.{w} (Fin k))))
          (oneObj (_root_.CategoryTheory.Core FintypeCat.{w})) :=
      _root_.CategoryTheory.Core.isoMk e1
    rw [of_congr hiso, of_addObj, ih, of_oneObj, Nat.cast_succ]

/-- Canonical ring isomorphism `K_0(Core FintypeCat.{w}) ≃+* ℤ` induced by finite-set
cardinality. -/
@[expose]
noncomputable def fintypeCoreEquivInt :
    GrothendieckRing.{w} (_root_.CategoryTheory.Core FintypeCat.{w}) ≃+* ℤ :=
  RingEquiv.ofRingHom
    (liftEquiv.{w} fintypeCoreCardInvariant.{w})
    (Int.castRingHom (GrothendieckRing.{w} (_root_.CategoryTheory.Core FintypeCat.{w})))
    (RingHom.ext fun z => by simp)
    (by
      ext X
      let _ : Fintype X.of := X.of.fintype
      have e : X ≅
          _root_.CategoryTheory.Core.mk
            (FintypeCat.of (ULift.{w} (Fin (Fintype.card X.of)))) :=
        _root_.CategoryTheory.Core.isoMk
          (FintypeCat.equivEquivIso ((Fintype.equivFin X.of).trans Equiv.ulift.symm))
      simp only [RingHom.comp_apply, RingHom.id_apply, liftEquiv_of,
        fintypeCoreCardInvariant_apply, eq_intCast, Nat.card_eq_fintype_card, Int.cast_natCast]
      rw [← of_fin_eq_natCast, of_congr e])

@[simp]
theorem fintypeCoreEquivInt_of (X : _root_.CategoryTheory.Core FintypeCat.{w}) :
    fintypeCoreEquivInt.{w} (of.{w} X) = (Nat.card X.of : ℤ) :=
  liftEquiv_of fintypeCoreCardInvariant.{w} X

instance instNontrivialCoreFintypeCat :
    Nontrivial (GrothendieckRing.{w} (_root_.CategoryTheory.Core FintypeCat.{w})) :=
  fintypeCoreEquivInt.{w}.toEquiv.nontrivial

/-- **Sharpness of distributivity**: if the multiplicative monoidal law on `FintypeCat.{w}` is
replaced by disjoint union `⊕` (dropping Laplaza distributivity), there exists no left-distributive
multiplication `mulZ` on `ℤ` for which `mulZ |X| |Y| = |X ⊕ Y|` for all finite sets `X, Y`. -/
theorem not_exists_ring_mul_card_coprod :
    ¬ ∃ (mulZ : ℤ → ℤ → ℤ),
      (∀ a b c : ℤ, mulZ a (b + c) = mulZ a b + mulZ a c) ∧
      ∀ X Y : FintypeCat.{w},
        mulZ (Nat.card X : ℤ) (Nat.card Y : ℤ) = (Nat.card (X ⊕ Y) : ℤ) := by
  rintro ⟨mulZ, hdist, hcoprod⟩
  let pt : FintypeCat.{w} := FintypeCat.of PUnit.{w + 1}
  let twoPt : FintypeCat.{w} := FintypeCat.of (PUnit.{w + 1} ⊕ PUnit.{w + 1})
  have hcard1 : (Nat.card pt : ℤ) = 1 := by
    change (Nat.card PUnit.{w + 1} : ℤ) = 1; simp
  have hcard2 : (Nat.card twoPt : ℤ) = 2 := by
    change (Nat.card (PUnit.{w + 1} ⊕ PUnit.{w + 1}) : ℤ) = 2; simp
  have hcard3 : (Nat.card (pt ⊕ twoPt) : ℤ) = 3 := by
    change (Nat.card (PUnit.{w + 1} ⊕ (PUnit.{w + 1} ⊕ PUnit.{w + 1})) : ℤ) = 3; simp
  have h11 : mulZ 1 1 = 2 := by
    have h := hcoprod pt pt
    rwa [hcard1, hcard2] at h
  have h12 : mulZ 1 2 = 3 := by
    have h := hcoprod pt twoPt
    rwa [hcard1, hcard2, hcard3] at h
  have hdist1 : mulZ 1 2 = mulZ 1 1 + mulZ 1 1 := hdist 1 1 1
  omega

end GrothendieckRing

end BaseCases

end SymmBimonoidalCategory

end PaperLib.CategoryTheory
