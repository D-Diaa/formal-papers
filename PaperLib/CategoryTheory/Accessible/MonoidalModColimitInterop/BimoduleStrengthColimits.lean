module

public import PaperLib.CategoryTheory.Monoidal.FunctorModule
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.CategoryTheory.Monoidal.Bimod
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.InternalHom

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Type
import TauCeti.CategoryTheory.Monoidal.Mod.Colimits

/-!
# Internal Bimodules, Lax Monoidal Module Strengths, Colimits, and Delooping

This module develops interoperability bridges between internal left modules (`Mod C A`),
internal bimodules (`Bimod A B`), lax monoidal endofunctor modules (`Functor.LaxMonoidalModule`),
colimit creation and preservation (including filtered and sifted colimits), presentability of
free and tensored modules, and the bicategorical delooping of `Bimod R R`. All proofs use only
standard Lean axioms.

## Main definitions and results

1. **Braided bimodule tensoring and compatibility with `Mod.toBimod`**:
   * `bimodTensorLeft`: right tensoring `K ↦ P ⊗ K` on `Bimod A B` in a braided monoidal category,
     equipped with the braided right action.
   * `modToBimod_tensorLeft_compat`: canonical natural isomorphism
     `Mod.tensorLeft M ⋙ Mod.toBimod ≅ bimodTensorLeft (Mod.toBimod.obj M)`.
   * `bimodTensorLeftToLeftModIso`: canonical natural isomorphism
     `bimodTensorLeft P ⋙ Bimod.toLeftMod A B ≅ Mod.tensorLeft ((Bimod.toLeftMod A B).obj P)`.
   * `modToBimod_reflectsIsomorphisms` and `modToBimod_isIso_of_map`: isomorphism reflection
     along `Mod.toBimod` via `Mod.fullyFaithfulToBimod`.

2. **Colimit creation and preservation across `Mod` and `Bimod`**:
   * `bimodIsColimitOfForget`: a cocone in `Bimod A B` is colimiting when its underlying cocone
     in `C` is colimiting and preserved by `tensorLeft A.X` and `tensorRight B.X`.
   * `bimodCreatesColimitsOfShapeForget`: explicit `CreatesColimitsOfShape J (Bimod.forget A)`
     structure, with induced existence, preservation, and reflection of `J`-colimits.
   * `bimodToLeftMod_preserves_colimits`, `bimodToLeftMod_preservesFilteredColimits`,
     `bimodToLeftMod_preservesSiftedColimits`: preservation of colimits (and filtered/sifted
     specializations) by `Bimod.toLeftMod A B`.
   * `modToBimod_preservesColimitsOfShape`: preservation of colimits by `Mod.toBimod`.

3. **Tensorial strengths and `LaxMonoidalModule` bridges**:
   * `tensorLeftMod_laxMonoidalModule`: braided left strength on `Mod.tensorLeft M ⋙ Mod.forget A`
     built via `Functor.LaxMonoidalModule.ofLeftStrength`.
   * `tensorLeftRegularLaxMonoidal` and `tensorLeftModLaxMonoidalModuleOverRegular`: the lax
     monoidal structure on `Mod.tensorLeft (Mod.regular A) ⋙ Mod.forget A` and the left module
     action on `Mod.tensorLeft M ⋙ Mod.forget A` over it.
   * `LaxMonoidalModuleIso` and `ofLeftStrength_comp_assoc_iso`: isomorphisms of lax monoidal
     endofunctor modules and associativity of iterated `compStrength` compositions.

4. **Filtered colimits and presentability in `Mod C A`**:
   * `tensorLeftRegularIsoFreeMod` and `tensorLeftRegularAdjunction`: comparison with
     `TauCeti.freeMod` and `TauCeti.freeModAdjunction`.
   * `modCategory_hasFilteredColimitsOfSize` and `modForget_preservesFilteredColimitsOfSize`.
   * `modCategory_cardinalFiltered_presentable`, `modCategory_filteredColimit_presentable`,
     `modTensorLeft_isCardinalPresentable_of_ihom`, and
     `modTensorLeft_isFinitelyPresentable_of_ihom`.

5. **Bimodule bicategory delooping**:
   * `bimoduleBicategory_delooping_monoidal`: monoidal equivalence
     `EndMonoidal (MonoidalSingleObj.star (Bimod R R)) ≌ Bimod R R`.
   * `bimoduleDeloopingPseudofunctor`: strict embedding pseudofunctor
     `MonoidalSingleObj (Bimod R R) ⥤ᵖ Mon C` into `Bimod.monBicategory`.

6. **Concrete non-vacuity witnesses in `Type u`**:
   * Instantiations over the two-element commutative monoid `(ULift.{u} Bool, true, &&)` in
     `Type u`, witnessing every major bridge in the module.
-/

public section

universe w' w v u

namespace CategoryTheory.BicatMonoidalModInterop

open CategoryTheory MonoidalCategory BraidedCategory MonObj MonoidalLeftAction Limits
open scoped MonoidalLeftAction

/-! ### 1. Braided Bimodule/Module & Tensor-Left Compatibility -/

section BraidedBimodTensorLeft

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Functorial right tensoring `K ↦ P ⊗ K` on `Bimod A B` in a braided monoidal category:
the carrier is `P.X ⊗ K`, `A` acts on the left factor via `(α_ A.X P.X K).inv ≫ P.actLeft ▷ K`,
and `B` acts by braiding past `K` via `(β_ B.X K).inv` before applying `P.actRight`. -/
abbrev bimodTensorLeft {A B : Mon C} (P : Bimod A B) : C ⥤ Bimod A B where
  obj K :=
    { X := P.X ⊗ K
      actLeft := (α_ A.X P.X K).inv ≫ P.actLeft ▷ K
      one_actLeft := by
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.one_actLeft]
        monoidal
      left_assoc := by
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.left_assoc]
        simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp,
          associator_inv_naturality_middle_assoc]
        have h : (α_ (A.X ⊗ A.X) P.X K).inv ≫ (α_ A.X A.X P.X).hom ▷ K =
            (α_ A.X A.X (P.X ⊗ K)).hom ≫ A.X ◁ (α_ A.X P.X K).inv ≫
              (α_ A.X (A.X ⊗ P.X) K).inv := by
          monoidal
        simp [reassoc_of% h]
      actRight :=
        (α_ P.X K B.X).hom ≫ P.X ◁ (β_ B.X K).inv ≫ (α_ P.X B.X K).inv ≫ P.actRight ▷ K
      actRight_one := by
        rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          braiding_inv_naturality_right, whiskerLeft_comp_assoc,
          associator_inv_naturality_middle_assoc, ← comp_whiskerRight, P.actRight_one]
        simp only [braiding_inv_tensorUnit_left, whiskerLeft_comp, Category.assoc]
        monoidal
      right_assoc := by
        rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          braiding_inv_naturality_right, braiding_tensor_left_inv]
        simp only [whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, P.right_assoc]
        simp only [comp_whiskerRight, Category.assoc]
        have ha :
            (α_ P.X K (B.X ⊗ B.X)).hom ≫ P.X ◁ (α_ K B.X B.X).inv =
              (α_ (P.X ⊗ K) B.X B.X).inv ≫ (α_ P.X K B.X).hom ▷ B.X ≫
                (α_ P.X (K ⊗ B.X) B.X).hom := by
          monoidal
        rw [reassoc_of% ha, ← associator_naturality_middle_assoc]
        have hb :
            (α_ P.X (B.X ⊗ K) B.X).hom ≫ P.X ◁ (α_ B.X K B.X).hom =
              (α_ P.X B.X K).inv ▷ B.X ≫ (α_ (P.X ⊗ B.X) K B.X).hom ≫
                (α_ P.X B.X (K ⊗ B.X)).hom := by
          monoidal
        rw [reassoc_of% hb, ← associator_naturality_right_assoc]
        have hc :
            (α_ P.X B.X (B.X ⊗ K)).hom ≫ P.X ◁ (α_ B.X B.X K).inv ≫
              (α_ P.X (B.X ⊗ B.X) K).inv ≫ (α_ P.X B.X B.X).inv ▷ K =
              (α_ (P.X ⊗ B.X) B.X K).inv := by
          monoidal
        rw [reassoc_of% hc]
        congr 4
        symm
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          ← associator_inv_naturality_left_assoc]
      middle_assoc := by
        simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
        rw [associator_naturality_left_assoc]
        have h1 :
            (α_ A.X P.X K).inv ▷ B.X ≫ (α_ (A.X ⊗ P.X) K B.X).hom =
              (α_ A.X (P.X ⊗ K) B.X).hom ≫ A.X ◁ (α_ P.X K B.X).hom ≫
                (α_ A.X P.X (K ⊗ B.X)).inv := by
          monoidal
        rw [reassoc_of% h1, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
        have h3 :
            (α_ A.X P.X (B.X ⊗ K)).inv ≫ P.actLeft ▷ (B.X ⊗ K) ≫
              (α_ P.X B.X K).inv ≫ P.actRight ▷ K =
            A.X ◁ (α_ P.X B.X K).inv ≫ A.X ◁ (P.actRight ▷ K) ≫
              (α_ A.X P.X K).inv ≫ P.actLeft ▷ K := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.middle_assoc]
          simp only [comp_whiskerRight]
          have h4 :
              (α_ A.X P.X (B.X ⊗ K)).inv ≫ (α_ (A.X ⊗ P.X) B.X K).inv ≫
                (α_ A.X P.X B.X).hom ▷ K =
              A.X ◁ (α_ P.X B.X K).inv ≫ (α_ A.X (P.X ⊗ B.X) K).inv := by
            monoidal
          rw [reassoc_of% h4, associator_inv_naturality_middle_assoc]
        simpa only [Category.assoc] using congrArg
          ((α_ A.X (P.X ⊗ K) B.X).hom ≫ A.X ◁ (α_ P.X K B.X).hom ≫
            A.X ◁ P.X ◁ (β_ B.X K).inv ≫ ·) h3 }
  map {K L} f :=
    { hom := P.X ◁ f
      left_act_hom := by
        dsimp
        rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]
      right_act_hom := by
        dsimp
        simp only [Category.assoc]
        rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
          ← whiskerLeft_comp_assoc, ← braiding_inv_naturality_left,
          whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc] }
  map_id K := by ext; simp
  map_comp f g := by ext; simp

@[simp]
theorem bimodTensorLeft_obj_X {A B : Mon C} (P : Bimod A B) (K : C) :
    ((bimodTensorLeft P).obj K).X = P.X ⊗ K := rfl

@[simp]
theorem bimodTensorLeft_obj_actLeft {A B : Mon C} (P : Bimod A B) (K : C) :
    ((bimodTensorLeft P).obj K).actLeft = (α_ A.X P.X K).inv ≫ P.actLeft ▷ K := rfl

@[simp]
theorem bimodTensorLeft_obj_actRight {A B : Mon C} (P : Bimod A B) (K : C) :
    ((bimodTensorLeft P).obj K).actRight =
      (α_ P.X K B.X).hom ≫ P.X ◁ (β_ B.X K).inv ≫ (α_ P.X B.X K).inv ≫ P.actRight ▷ K := rfl

@[simp]
theorem bimodTensorLeft_map_hom {A B : Mon C} (P : Bimod A B) {K L : C} (f : K ⟶ L) :
    ((bimodTensorLeft P).map f).hom = P.X ◁ f := rfl

/-- In a braided monoidal category, viewing `M ⊗ K` as a bimodule over a commutative monoid `A`
is naturally isomorphic to applying `bimodTensorLeft` to `Mod.toBimod.obj M`. -/
@[nolint defsWithUnderscore]
def modToBimod_tensorLeft_compat {A : C} [MonObj A] [IsCommMonObj A] (M : Mod C A) :
    Mod.tensorLeft M ⋙ Mod.toBimod (A := A) ≅ bimodTensorLeft (Mod.toBimod.obj M) :=
  NatIso.ofComponents
    (fun K ↦ Bimod.isoOfIso (Iso.refl (M.X ⊗ K))
      (by simp)
      (by
        dsimp [bimodTensorLeft]
        rw [braiding_tensor_right_inv]
        simp [Category.assoc, comp_whiskerRight]))
    (fun f ↦ by ext; simp)

@[simp]
theorem modToBimod_tensorLeft_compat_hom_app_hom {A : C} [MonObj A] [IsCommMonObj A]
    (M : Mod C A) (K : C) :
    ((modToBimod_tensorLeft_compat M).hom.app K).hom = 𝟙 (M.X ⊗ K) := by rfl

@[simp]
theorem modToBimod_tensorLeft_compat_inv_app_hom {A : C} [MonObj A] [IsCommMonObj A]
    (M : Mod C A) (K : C) :
    ((modToBimod_tensorLeft_compat M).inv.app K).hom = 𝟙 (M.X ⊗ K) := by rfl

/-- Forgetting the right action on `bimodTensorLeft P` recovers `Mod.tensorLeft` on the
underlying left module `(Bimod.toLeftMod A B).obj P`. -/
def bimodTensorLeftToLeftModIso {A B : Mon C} (P : Bimod A B) :
    bimodTensorLeft P ⋙ Bimod.toLeftMod A B ≅
      Mod.tensorLeft ((Bimod.toLeftMod A B).obj P) :=
  NatIso.ofComponents
    (fun K ↦
      { hom := Mod.Hom.mk' (𝟙 (P.X ⊗ K)) (by
          change ((bimodTensorLeft P ⋙ Bimod.toLeftMod A B).obj K).mod.smul ≫ 𝟙 (P.X ⊗ K) =
            A.X ⊴ₗ 𝟙 (P.X ⊗ K) ≫ ((Mod.tensorLeft ((Bimod.toLeftMod A B).obj P)).obj K).mod.smul
          rw [Mod.tensorLeft_smul]
          simp
          rfl)
        inv := Mod.Hom.mk' (𝟙 (P.X ⊗ K)) (by
          change ((Mod.tensorLeft ((Bimod.toLeftMod A B).obj P)).obj K).mod.smul ≫ 𝟙 (P.X ⊗ K) =
            A.X ⊴ₗ 𝟙 (P.X ⊗ K) ≫ ((bimodTensorLeft P ⋙ Bimod.toLeftMod A B).obj K).mod.smul
          rw [Mod.tensorLeft_smul]
          simp
          rfl)
        hom_inv_id := by ext; simp
        inv_hom_id := by ext; simp })
    (fun f ↦ by ext; simp)

@[simp]
theorem bimodTensorLeftToLeftModIso_hom_app_hom {A B : Mon C} (P : Bimod A B) (K : C) :
    ((bimodTensorLeftToLeftModIso P).hom.app K).hom = 𝟙 (P.X ⊗ K) := by rfl

@[simp]
theorem bimodTensorLeftToLeftModIso_inv_app_hom {A B : Mon C} (P : Bimod A B) (K : C) :
    ((bimodTensorLeftToLeftModIso P).inv.app K).hom = 𝟙 (P.X ⊗ K) := by rfl

/-- Since `Mod.toBimod` is fully faithful (`Mod.fullyFaithfulToBimod`), it reflects
isomorphisms. -/
theorem modToBimod_reflectsIsomorphisms {A : C} [MonObj A] [IsCommMonObj A] :
    (Mod.toBimod (A := A)).ReflectsIsomorphisms :=
  Mod.fullyFaithfulToBimod.reflectsIsomorphisms

/-- Explicit isomorphism-reflection principle along `Mod.toBimod`: a morphism in `Mod C A` is an
isomorphism whenever its image in `Bimod (Mon.mk A) (Mon.mk A)` is an isomorphism. -/
theorem modToBimod_isIso_of_map {A : C} [MonObj A] [IsCommMonObj A]
    {M N : Mod C A} (f : M ⟶ N) [IsIso (Mod.toBimod.map f)] : IsIso f :=
  Mod.fullyFaithfulToBimod.isIso_of_isIso_map f

end BraidedBimodTensorLeft

/-! ### 2. Creation & Preservation of Colimits across `Mod A` and `Bimod A B` -/

section BimodColimits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Natural isomorphism identifying `MonoidalLeftAction.actionLeft C X` with
`MonoidalCategory.tensorLeft X` for the canonical self-action of `C` on itself. -/
private def actionLeftIsoTensorLeft (X : C) :
    MonoidalLeftAction.actionLeft C X ≅ MonoidalCategory.tensorLeft X :=
  NatIso.ofComponents (fun Y ↦ Iso.refl (X ⊗ Y)) (fun _ ↦ by
    change X ◁ _ ≫ 𝟙 _ = 𝟙 _ ≫ X ◁ _
    simp)

/-- Preservation of colimits of shape `J` by `tensorLeft X` transfers to `actionLeft C X`. -/
private lemma preservesColimitsOfShape_actionLeft_of_tensorLeft
    {J : Type w} [Category.{w'} J] (X : C)
    [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft X)] :
    PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft C X) :=
  preservesColimitsOfShape_of_natIso (actionLeftIsoTensorLeft X).symm

/-- Natural isomorphism `tensorLeft (X ⊗ Y) ≅ tensorLeft Y ⋙ tensorLeft X`. -/
private def tensorLeftTensorIso (X Y : C) :
    MonoidalCategory.tensorLeft (X ⊗ Y) ≅
      MonoidalCategory.tensorLeft Y ⋙ MonoidalCategory.tensorLeft X :=
  NatIso.ofComponents (fun Z ↦ α_ X Y Z) (fun f ↦ by simp)

/-- Natural isomorphism `tensorRight (X ⊗ Y) ≅ tensorRight X ⋙ tensorRight Y`. -/
private def tensorRightTensorIso (X Y : C) :
    MonoidalCategory.tensorRight (X ⊗ Y) ≅
      MonoidalCategory.tensorRight X ⋙ MonoidalCategory.tensorRight Y :=
  NatIso.ofComponents (fun Z ↦ (α_ Z X Y).symm) (fun f ↦ by simp)

/-- Natural isomorphism `tensorLeft (𝟙_ C) ≅ 𝟭 C`. -/
private def tensorLeftUnitIso :
    MonoidalCategory.tensorLeft (𝟙_ C) ≅ 𝟭 C :=
  NatIso.ofComponents (fun Z ↦ λ_ Z) (fun f ↦ by simp)

/-- Natural isomorphism `tensorRight (𝟙_ C) ≅ 𝟭 C`. -/
private def tensorRightUnitIso :
    MonoidalCategory.tensorRight (𝟙_ C) ≅ 𝟭 C :=
  NatIso.ofComponents (fun Z ↦ ρ_ Z) (fun f ↦ by simp)

variable {A B : Mon C} {J : Type w} [Category.{w'} J]

/-- A cocone `c` on a diagram `F : J ⥤ Bimod A B` is colimiting whenever its image under
`Bimod.forget A` is colimiting and `tensorLeft A.X` and `tensorRight B.X` preserve the colimit
of `F ⋙ Bimod.forget A`. -/
noncomputable def bimodIsColimitOfForget (F : J ⥤ Bimod A B)
    [PreservesColimit (F ⋙ Bimod.forget A (B := B)) (MonoidalCategory.tensorLeft A.X)]
    [PreservesColimit (F ⋙ Bimod.forget A (B := B)) (MonoidalCategory.tensorRight B.X)]
    (c : Cocone F) (hc : IsColimit ((Bimod.forget A (B := B)).mapCocone c)) : IsColimit c where
  desc s :=
    { hom := hc.desc ((Bimod.forget A (B := B)).mapCocone s)
      left_act_hom := by
        let l : c.pt.X ⟶ s.pt.X := hc.desc ((Bimod.forget A (B := B)).mapCocone s)
        have hl (j : J) : (c.ι.app j).hom ≫ l = (s.ι.app j).hom :=
          hc.fac ((Bimod.forget A (B := B)).mapCocone s) j
        apply (isColimitOfPreserves (MonoidalCategory.tensorLeft A.X) hc).hom_ext
        intro j
        have hcj : (F.obj j).actLeft ≫ (c.ι.app j).hom = A.X ◁ (c.ι.app j).hom ≫ c.pt.actLeft :=
          (c.ι.app j).left_act_hom
        change A.X ◁ (c.ι.app j).hom ≫ c.pt.actLeft ≫ l =
          A.X ◁ (c.ι.app j).hom ≫ A.X ◁ l ≫ s.pt.actLeft
        rw [← Category.assoc, ← hcj, Category.assoc, hl, ← whiskerLeft_comp_assoc, hl]
        exact (s.ι.app j).left_act_hom
      right_act_hom := by
        let l : c.pt.X ⟶ s.pt.X := hc.desc ((Bimod.forget A (B := B)).mapCocone s)
        have hl (j : J) : (c.ι.app j).hom ≫ l = (s.ι.app j).hom :=
          hc.fac ((Bimod.forget A (B := B)).mapCocone s) j
        apply (isColimitOfPreserves (MonoidalCategory.tensorRight B.X) hc).hom_ext
        intro j
        have hcj : (F.obj j).actRight ≫ (c.ι.app j).hom = (c.ι.app j).hom ▷ B.X ≫ c.pt.actRight :=
          (c.ι.app j).right_act_hom
        change (c.ι.app j).hom ▷ B.X ≫ c.pt.actRight ≫ l =
          (c.ι.app j).hom ▷ B.X ≫ l ▷ B.X ≫ s.pt.actRight
        rw [← Category.assoc, ← hcj, Category.assoc, hl, ← comp_whiskerRight_assoc, hl]
        exact (s.ι.app j).right_act_hom }
  fac s j := by
    ext
    exact hc.fac ((Bimod.forget A (B := B)).mapCocone s) j
  uniq s m hm := by
    ext
    apply hc.uniq ((Bimod.forget A (B := B)).mapCocone s) m.hom
    intro j
    exact congrArg Bimod.Hom.hom (hm j)

/-- The underlying morphism of the descent from `bimodIsColimitOfForget` is the descent of the
underlying colimiting cocone. -/
@[simp]
theorem bimodIsColimitOfForget_desc_hom (F : J ⥤ Bimod A B)
    [PreservesColimit (F ⋙ Bimod.forget A (B := B)) (MonoidalCategory.tensorLeft A.X)]
    [PreservesColimit (F ⋙ Bimod.forget A (B := B)) (MonoidalCategory.tensorRight B.X)]
    (c : Cocone F) (hc : IsColimit ((Bimod.forget A (B := B)).mapCocone c)) (s : Cocone F) :
    ((bimodIsColimitOfForget F c hc).desc s).hom =
      hc.desc ((Bimod.forget A (B := B)).mapCocone s) := by rfl

section BimodLiftCocone

variable (F : J ⥤ Bimod A B) (c : Cocone (F ⋙ Bimod.forget A (B := B))) (hc : IsColimit c)

private def bimodLeftActionCocone :
    Cocone ((F ⋙ Bimod.forget A (B := B)) ⋙ MonoidalCategory.tensorLeft A.X) where
  pt := c.pt
  ι :=
    { app := fun j ↦ (F.obj j).actLeft ≫ c.ι.app j
      naturality := fun i j f ↦ by
        let p (k : J) : (F.obj k).X ⟶ c.pt := c.ι.app k
        have hw : (F.map f).hom ≫ p j = p i := c.w f
        change A.X ◁ (F.map f).hom ≫ (F.obj j).actLeft ≫ p j =
          ((F.obj i).actLeft ≫ p i) ≫ 𝟙 c.pt
        rw [← Category.assoc, ← (F.map f).left_act_hom, Category.assoc, hw, Category.comp_id] }

private def bimodRightActionCocone :
    Cocone ((F ⋙ Bimod.forget A (B := B)) ⋙ MonoidalCategory.tensorRight B.X) where
  pt := c.pt
  ι :=
    { app := fun j ↦ (F.obj j).actRight ≫ c.ι.app j
      naturality := fun i j f ↦ by
        let p (k : J) : (F.obj k).X ⟶ c.pt := c.ι.app k
        have hw : (F.map f).hom ≫ p j = p i := c.w f
        change (F.map f).hom ▷ B.X ≫ (F.obj j).actRight ≫ p j =
          ((F.obj i).actRight ≫ p i) ≫ 𝟙 c.pt
        rw [← Category.assoc, ← (F.map f).right_act_hom, Category.assoc, hw, Category.comp_id] }

variable [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X)]
  [PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X)]

private noncomputable def bimodColimitActLeft : A.X ⊗ c.pt ⟶ c.pt :=
  (isColimitOfPreserves (MonoidalCategory.tensorLeft A.X) hc).desc
    (bimodLeftActionCocone F c)

private noncomputable def bimodColimitActRight : c.pt ⊗ B.X ⟶ c.pt :=
  (isColimitOfPreserves (MonoidalCategory.tensorRight B.X) hc).desc
    (bimodRightActionCocone F c)

omit [PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X)] in
private lemma bimodColimitActLeft_ι (j : J) :
    A.X ◁ c.ι.app j ≫ bimodColimitActLeft F c hc = (F.obj j).actLeft ≫ c.ι.app j :=
  (isColimitOfPreserves (MonoidalCategory.tensorLeft A.X) hc).fac
    (bimodLeftActionCocone F c) j

omit [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X)] in
private lemma bimodColimitActRight_ι (j : J) :
    c.ι.app j ▷ B.X ≫ bimodColimitActRight F c hc = (F.obj j).actRight ≫ c.ι.app j :=
  (isColimitOfPreserves (MonoidalCategory.tensorRight B.X) hc).fac
    (bimodRightActionCocone F c) j

private noncomputable def bimodColimitObj : Bimod A B where
  X := c.pt
  actLeft := bimodColimitActLeft F c hc
  one_actLeft := by
    have : PreservesColimit (F ⋙ Bimod.forget A (B := B))
        (MonoidalCategory.tensorLeft (𝟙_ C)) :=
      preservesColimit_of_natIso _ (tensorLeftUnitIso (C := C)).symm
    apply (isColimitOfPreserves (MonoidalCategory.tensorLeft (𝟙_ C)) hc).hom_ext
    intro j
    let p : (F.obj j).X ⟶ c.pt := c.ι.app j
    have hp : A.X ◁ p ≫ bimodColimitActLeft F c hc = (F.obj j).actLeft ≫ p :=
      bimodColimitActLeft_ι F c hc j
    change (𝟙_ C) ◁ p ≫ η[A.X] ▷ c.pt ≫ bimodColimitActLeft F c hc =
      (𝟙_ C) ◁ p ≫ (λ_ c.pt).hom
    rw [whisker_exchange_assoc, hp, ← Category.assoc, (F.obj j).one_actLeft,
      leftUnitor_naturality]
  left_assoc := by
    have : PreservesColimit (F ⋙ Bimod.forget A (B := B))
        (MonoidalCategory.tensorLeft (A.X ⊗ A.X)) :=
      preservesColimit_of_natIso _ (tensorLeftTensorIso A.X A.X).symm
    apply (isColimitOfPreserves (MonoidalCategory.tensorLeft (A.X ⊗ A.X)) hc).hom_ext
    intro j
    let p : (F.obj j).X ⟶ c.pt := c.ι.app j
    have hp : A.X ◁ p ≫ bimodColimitActLeft F c hc = (F.obj j).actLeft ≫ p :=
      bimodColimitActLeft_ι F c hc j
    change (A.X ⊗ A.X) ◁ p ≫ μ[A.X] ▷ c.pt ≫ bimodColimitActLeft F c hc =
      (A.X ⊗ A.X) ◁ p ≫ (α_ A.X A.X c.pt).hom ≫
        A.X ◁ bimodColimitActLeft F c hc ≫ bimodColimitActLeft F c hc
    rw [whisker_exchange_assoc, hp, ← Category.assoc, (F.obj j).left_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hp,
      whiskerLeft_comp_assoc, hp]
    simp only [Category.assoc]
  actRight := bimodColimitActRight F c hc
  actRight_one := by
    have : PreservesColimit (F ⋙ Bimod.forget A (B := B))
        (MonoidalCategory.tensorRight (𝟙_ C)) :=
      preservesColimit_of_natIso _ (tensorRightUnitIso (C := C)).symm
    apply (isColimitOfPreserves (MonoidalCategory.tensorRight (𝟙_ C)) hc).hom_ext
    intro j
    let p : (F.obj j).X ⟶ c.pt := c.ι.app j
    have hp : p ▷ B.X ≫ bimodColimitActRight F c hc = (F.obj j).actRight ≫ p :=
      bimodColimitActRight_ι F c hc j
    change p ▷ (𝟙_ C) ≫ c.pt ◁ η[B.X] ≫ bimodColimitActRight F c hc =
      p ▷ (𝟙_ C) ≫ (ρ_ c.pt).hom
    rw [← whisker_exchange_assoc, hp, ← Category.assoc, (F.obj j).actRight_one,
      rightUnitor_naturality]
  right_assoc := by
    have : PreservesColimit (F ⋙ Bimod.forget A (B := B))
        (MonoidalCategory.tensorRight (B.X ⊗ B.X)) :=
      preservesColimit_of_natIso _ (tensorRightTensorIso B.X B.X).symm
    apply (isColimitOfPreserves (MonoidalCategory.tensorRight (B.X ⊗ B.X)) hc).hom_ext
    intro j
    let p : (F.obj j).X ⟶ c.pt := c.ι.app j
    have hp : p ▷ B.X ≫ bimodColimitActRight F c hc = (F.obj j).actRight ≫ p :=
      bimodColimitActRight_ι F c hc j
    change p ▷ (B.X ⊗ B.X) ≫ c.pt ◁ μ[B.X] ≫ bimodColimitActRight F c hc =
      p ▷ (B.X ⊗ B.X) ≫ (α_ c.pt B.X B.X).inv ≫
        bimodColimitActRight F c hc ▷ B.X ≫ bimodColimitActRight F c hc
    rw [← whisker_exchange_assoc, hp, ← Category.assoc, (F.obj j).right_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hp,
      comp_whiskerRight_assoc, hp]
    simp only [Category.assoc]
  middle_assoc := by
    apply (isColimitOfPreserves
      (MonoidalCategory.tensorLeft A.X ⋙ MonoidalCategory.tensorRight B.X) hc).hom_ext
    intro j
    let p : (F.obj j).X ⟶ c.pt := c.ι.app j
    have hpL : A.X ◁ p ≫ bimodColimitActLeft F c hc = (F.obj j).actLeft ≫ p :=
      bimodColimitActLeft_ι F c hc j
    have hpR : p ▷ B.X ≫ bimodColimitActRight F c hc = (F.obj j).actRight ≫ p :=
      bimodColimitActRight_ι F c hc j
    change (A.X ◁ p) ▷ B.X ≫ bimodColimitActLeft F c hc ▷ B.X ≫
        bimodColimitActRight F c hc =
      (A.X ◁ p) ▷ B.X ≫ (α_ A.X c.pt B.X).hom ≫
        A.X ◁ bimodColimitActRight F c hc ≫ bimodColimitActLeft F c hc
    rw [← comp_whiskerRight_assoc, hpL, comp_whiskerRight_assoc,
      hpR, ← Category.assoc, (F.obj j).middle_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hpR,
      whiskerLeft_comp_assoc, hpL]
    simp only [Category.assoc]

private noncomputable def bimodLiftedCocone : Cocone F where
  pt := bimodColimitObj F c hc
  ι :=
    { app := fun j ↦
        { hom := c.ι.app j
          left_act_hom := (bimodColimitActLeft_ι F c hc j).symm
          right_act_hom := (bimodColimitActRight_ι F c hc j).symm }
      naturality := fun i j f ↦ by
        ext
        change (F.map f).hom ≫ c.ι.app j = c.ι.app i ≫ 𝟙 c.pt
        exact (c.w f).trans (Category.comp_id _).symm }

private noncomputable def bimodLiftedCoconeIso :
    (Bimod.forget A (B := B)).mapCocone (bimodLiftedCocone F c hc) ≅ c :=
  Cocone.ext (Iso.refl c.pt) (fun _ ↦ Category.comp_id _)

end BimodLiftCocone

/-- Whenever `tensorLeft A.X` and `tensorRight B.X` preserve colimits of shape `J`, the
forgetful functor `Bimod.forget A : Bimod A B ⥤ C` creates colimits of shape `J`. -/
@[instance_reducible]
noncomputable def bimodCreatesColimitsOfShapeForget
    [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X)]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X)] :
    CreatesColimitsOfShape J (Bimod.forget A (B := B)) where
  CreatesColimit {F} :=
    { lifts := fun c hc ↦
        { liftedCocone := bimodLiftedCocone F c hc
          validLift := bimodLiftedCoconeIso F c hc }
      reflects := fun {c} hc ↦ ⟨bimodIsColimitOfForget F c hc⟩ }

/-- `Bimod A B` has colimits of shape `J` whenever `C` does and `tensorLeft A.X` and
`tensorRight B.X` preserve them. -/
theorem bimod_hasColimitsOfShape [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X)]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X)] :
    HasColimitsOfShape J (Bimod A B) := by
  let _ : CreatesColimitsOfShape J (Bimod.forget A (B := B)) :=
    bimodCreatesColimitsOfShapeForget (A := A) (B := B) (J := J)
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (Bimod.forget A (B := B))

/-- `Bimod.forget A` preserves colimits of shape `J` whenever `C` has them and
`tensorLeft A.X` and `tensorRight B.X` preserve them. -/
theorem bimodForget_preservesColimitsOfShape [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X)]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X)] :
    PreservesColimitsOfShape J (Bimod.forget A (B := B)) := by
  let _ : CreatesColimitsOfShape J (Bimod.forget A (B := B)) :=
    bimodCreatesColimitsOfShapeForget (A := A) (B := B) (J := J)
  infer_instance

/-- `Bimod.forget A` reflects colimits of shape `J` whenever `tensorLeft A.X` and
`tensorRight B.X` preserve them. -/
theorem bimodForget_reflectsColimitsOfShape
    [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X)]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X)] :
    ReflectsColimitsOfShape J (Bimod.forget A (B := B)) := by
  let _ : CreatesColimitsOfShape J (Bimod.forget A (B := B)) :=
    bimodCreatesColimitsOfShapeForget (A := A) (B := B) (J := J)
  infer_instance

/-- Forgetting the right action `Bimod.toLeftMod A B : Bimod A B ⥤ Mod C A.X` preserves colimits
of shape `J` whenever `C` has them and `tensorLeft A.X` and `tensorRight B.X` preserve them. -/
theorem bimodToLeftMod_preserves_colimits [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X)]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X)] :
    PreservesColimitsOfShape J (Bimod.toLeftMod A B) := by
  have _ : PreservesColimitsOfShape J (Bimod.forget A (B := B)) :=
    bimodForget_preservesColimitsOfShape (A := A) (B := B) (J := J)
  have _ : PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft C A.X) :=
    preservesColimitsOfShape_actionLeft_of_tensorLeft (J := J) A.X
  refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hforget : IsColimit ((Bimod.forget A (B := B)).mapCocone c) :=
    isColimitOfPreserves (Bimod.forget A (B := B)) hc
  exact Mod.isColimitOfForget (F ⋙ Bimod.toLeftMod A B)
    ((Bimod.toLeftMod A B).mapCocone c) hforget

/-- Specialization of `bimodToLeftMod_preserves_colimits` to filtered colimits of arbitrary
universe size. -/
theorem bimodToLeftMod_preservesFilteredColimits
    [HasFilteredColimitsOfSize.{w, w'} C]
    [PreservesFilteredColimitsOfSize.{w, w'} (MonoidalCategory.tensorLeft A.X)]
    [PreservesFilteredColimitsOfSize.{w, w'} (MonoidalCategory.tensorRight B.X)] :
    PreservesFilteredColimitsOfSize.{w, w'} (Bimod.toLeftMod A B) where
  preserves_filtered_colimits J _ _ := by
    have _ : HasColimitsOfShape J C := HasFilteredColimitsOfSize.HasColimitsOfShape J
    have _ : PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X) :=
      PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
    have _ : PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X) :=
      PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
    exact bimodToLeftMod_preserves_colimits (A := A) (B := B) (J := J)

/-- Specialization of `bimodToLeftMod_preserves_colimits` to sifted colimits: whenever `C` has
colimits of every sifted shape of size `(w, w')` and both `tensorLeft A.X` and `tensorRight B.X`
preserve them, `Bimod.toLeftMod A B` preserves colimits of every sifted shape `J`. -/
theorem bimodToLeftMod_preservesSiftedColimits
    (hC : ∀ (K : Type w) [Category.{w'} K] [IsSifted K], HasColimitsOfShape K C)
    (hL : ∀ (K : Type w) [Category.{w'} K] [IsSifted K],
      PreservesColimitsOfShape K (MonoidalCategory.tensorLeft A.X))
    (hR : ∀ (K : Type w) [Category.{w'} K] [IsSifted K],
      PreservesColimitsOfShape K (MonoidalCategory.tensorRight B.X))
    [IsSifted J] :
    PreservesColimitsOfShape J (Bimod.toLeftMod A B) := by
  have _ : HasColimitsOfShape J C := hC J
  have _ : PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A.X) := hL J
  have _ : PreservesColimitsOfShape J (MonoidalCategory.tensorRight B.X) := hR J
  exact bimodToLeftMod_preserves_colimits (A := A) (B := B) (J := J)

/-- In a braided monoidal category, `Mod.toBimod` over a commutative monoid `A` preserves
colimits of shape `J` whenever `C` has them and `tensorLeft A` preserves them. -/
theorem modToBimod_preservesColimitsOfShape [BraidedCategory C]
    {A : C} [MonObj A] [IsCommMonObj A] [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A)] :
    PreservesColimitsOfShape J (Mod.toBimod (A := A)) := by
  have _ : PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft C A) :=
    preservesColimitsOfShape_actionLeft_of_tensorLeft (J := J) A
  have _ : PreservesColimitsOfShape J (MonoidalCategory.tensorRight A) :=
    preservesColimitsOfShape_of_natIso (tensorLeftIsoTensorRight A)
  have _ : PreservesColimitsOfShape J (Mod.forget (D := C) A) := inferInstance
  refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hforget : IsColimit ((Mod.forget (D := C) A).mapCocone c) :=
    isColimitOfPreserves (Mod.forget (D := C) A) hc
  exact bimodIsColimitOfForget (A := Mon.mk A) (B := Mon.mk A)
    (F ⋙ Mod.toBimod (A := A)) (Mod.toBimod.mapCocone c) hforget

end BimodColimits

/-! ### 3. Tensorial Strengths & `LaxMonoidalModule` Bridges -/

section StrengthAndLaxMonoidalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section BraidedStrengths

variable [BraidedCategory C]

/-- The braided left tensorial strength on `Mod.tensorLeft M ⋙ Mod.forget A`, viewing it as a
left `(𝟭 C)`-module via `Functor.LaxMonoidalModule.ofLeftStrength`. -/
@[instance_reducible, nolint defsWithUnderscore]
def tensorLeftMod_laxMonoidalModule {A : C} [MonObj A] (M : Mod C A) :
    Functor.LaxMonoidalModule (𝟭 C) (Mod.tensorLeft M ⋙ Mod.forget A) :=
  Functor.LaxMonoidalModule.ofLeftStrength (Mod.tensorLeft M ⋙ Mod.forget A)
    (fun X Y ↦ (α_ X M.X Y).inv ≫ (β_ X M.X).hom ▷ Y ≫ (α_ M.X X Y).hom)
    (fun {_ _} f Y ↦ by
      change f ▷ (M.X ⊗ Y) ≫
          (α_ _ M.X Y).inv ≫ (β_ _ M.X).hom ▷ Y ≫ (α_ M.X _ Y).hom =
        ((α_ _ M.X Y).inv ≫ (β_ _ M.X).hom ▷ Y ≫ (α_ M.X _ Y).hom) ≫ M.X ◁ (f ▷ Y)
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle,
        Category.assoc, Category.assoc])
    (fun X {_ _} g ↦ by
      change X ◁ (M.X ◁ g) ≫
          (α_ X M.X _).inv ≫ (β_ X M.X).hom ▷ _ ≫ (α_ M.X X _).hom =
        ((α_ X M.X _).inv ≫ (β_ X M.X).hom ▷ _ ≫ (α_ M.X X _).hom) ≫ M.X ◁ (X ◁ g)
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right, Category.assoc, Category.assoc])
    (fun X Y Z ↦ by
      change
        ((α_ (X ⊗ Y) M.X Z).inv ≫ (β_ (X ⊗ Y) M.X).hom ▷ Z ≫ (α_ M.X (X ⊗ Y) Z).hom) ≫
          M.X ◁ (α_ X Y Z).hom =
        (α_ X Y (M.X ⊗ Z)).hom ≫
          X ◁ ((α_ Y M.X Z).inv ≫ (β_ Y M.X).hom ▷ Z ≫ (α_ M.X Y Z).hom) ≫
          (α_ X M.X (Y ⊗ Z)).inv ≫ (β_ X M.X).hom ▷ (Y ⊗ Z) ≫ (α_ M.X X (Y ⊗ Z)).hom
      rw [braiding_tensor_left_hom]
      simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp]
      have h1 :
          (α_ (X ⊗ Y) M.X Z).inv ≫ (α_ X Y M.X).hom ▷ Z =
            (α_ X Y (M.X ⊗ Z)).hom ≫ X ◁ (α_ Y M.X Z).inv ≫ (α_ X (Y ⊗ M.X) Z).inv := by
        monoidal
      rw [reassoc_of% h1, ← associator_inv_naturality_middle_assoc]
      have h2 :
          (α_ X (M.X ⊗ Y) Z).inv ≫ (α_ X M.X Y).inv ▷ Z =
            X ◁ (α_ M.X Y Z).hom ≫ (α_ X M.X (Y ⊗ Z)).inv ≫
              (α_ (X ⊗ M.X) Y Z).inv := by
        monoidal
      rw [reassoc_of% h2, ← associator_inv_naturality_left_assoc]
      have h3 :
          (α_ (M.X ⊗ X) Y Z).inv ≫ (α_ M.X X Y).hom ▷ Z ≫ (α_ M.X (X ⊗ Y) Z).hom ≫
            M.X ◁ (α_ X Y Z).hom = (α_ M.X X (Y ⊗ Z)).hom := by
        monoidal
      rw [h3])
    (fun X ↦ by
      change
        ((α_ (𝟙_ C) M.X X).inv ≫ (β_ (𝟙_ C) M.X).hom ▷ X ≫ (α_ M.X (𝟙_ C) X).hom) ≫
          M.X ◁ (λ_ X).hom = (λ_ (M.X ⊗ X)).hom
      simp only [braiding_tensorUnit_left, comp_whiskerRight, Category.assoc]
      monoidal)

@[simp]
theorem tensorLeftMod_laxMonoidalModule_act {A : C} [MonObj A] (M : Mod C A) (X Y : C) :
    (tensorLeftMod_laxMonoidalModule M).act X Y =
      (α_ X M.X Y).inv ≫ (β_ X M.X).hom ▷ Y ≫ (α_ M.X X Y).hom := by rfl

/-- The underlying free-module endofunctor `Mod.tensorLeft (Mod.regular A) ⋙ Mod.forget A`
carries a canonical `Functor.LaxMonoidal` structure induced by `η[A]`, `μ[A]`, and `tensorμ`. -/
@[instance_reducible]
def tensorLeftRegularLaxMonoidal (A : C) [MonObj A] :
    (Mod.tensorLeft (Mod.regular A) ⋙ Mod.forget A).LaxMonoidal where
  ε := (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ 𝟙 (𝟙_ C))
  «μ» X Y := tensorμ A X A Y ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ Y))
  μ_natural_left {X X'} f Y := by
    change
      (A ◁ f) ▷ (A ⊗ Y) ≫ tensorμ A X' A Y ≫ (μ[A] ⊗ₘ 𝟙 (X' ⊗ Y)) =
        (tensorμ A X A Y ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ Y))) ≫ A ◁ (f ▷ Y)
    have hnat := tensorμ_natural (𝟙 A) f (𝟙 A) (𝟙 Y)
    simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at hnat
    rw [reassoc_of% hnat, Category.assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  μ_natural_right {Y Y'} X g := by
    change
      (A ⊗ X) ◁ (A ◁ g) ≫ tensorμ A X A Y' ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ Y')) =
        (tensorμ A X A Y ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ Y))) ≫ A ◁ (X ◁ g)
    have hnat := tensorμ_natural (𝟙 A) (𝟙 X) (𝟙 A) g
    simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at hnat
    rw [reassoc_of% hnat, Category.assoc, ← id_tensorHom (X := A ⊗ A), ← id_tensorHom (X := A),
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  associativity X Y Z := by
    change
      (tensorμ A X A Y ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ Y))) ▷ (A ⊗ Z) ≫
        (tensorμ A (X ⊗ Y) A Z ≫ (μ[A] ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ Z))) ≫ A ◁ (α_ X Y Z).hom =
      (α_ (A ⊗ X) (A ⊗ Y) (A ⊗ Z)).hom ≫
        (A ⊗ X) ◁ (tensorμ A Y A Z ≫ (μ[A] ⊗ₘ 𝟙 (Y ⊗ Z))) ≫
        tensorμ A X A (Y ⊗ Z) ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z)))
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [tensorμ_natural_left_assoc]
    have hnatR :
        (A ⊗ X) ◁ (μ[A] ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ tensorμ A X A (Y ⊗ Z) =
          tensorμ A X (A ⊗ A) (Y ⊗ Z) ≫ (A ◁ μ[A] ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z))) := by
      simpa only [id_tensorHom, tensorHom_id, whiskerLeft_id] using
        tensorμ_natural_right A X μ[A] (𝟙 (Y ⊗ Z))
    rw [reassoc_of% hnatR]
    have hL :
        (μ[A] ▷ A ⊗ₘ 𝟙 (X ⊗ Y) ▷ Z) ≫ (μ[A] ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ Z)) ≫ A ◁ (α_ X Y Z).hom =
          ((α_ A A A).hom ⊗ₘ (α_ X Y Z).hom) ≫ (A ◁ μ[A] ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z))) ≫
            (μ[A] ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
        id_whiskerRight, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id,
        Category.comp_id, MonObj.mul_assoc, Category.assoc]
    rw [hL]
    have hassoc := tensor_associativity A X A Y A Z
    simp only [← Category.assoc]
    congr 2
    rw [Category.assoc, Category.assoc, hassoc]
  left_unitality X := by
    change
      (λ_ (A ⊗ X)).hom =
        ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ 𝟙 (𝟙_ C))) ▷ (A ⊗ X) ≫
          (tensorμ A (𝟙_ C) A X ≫ (μ[A] ⊗ₘ 𝟙 (𝟙_ C ⊗ X))) ≫ A ◁ (λ_ X).hom
    simp only [comp_whiskerRight, Category.assoc]
    rw [tensorμ_natural_left_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, id_whiskerRight, Category.comp_id, Category.comp_id,
      Category.id_comp, MonObj.one_mul, ← tensor_left_unitality A X]
  right_unitality X := by
    change
      (ρ_ (A ⊗ X)).hom =
        (A ⊗ X) ◁ ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ 𝟙 (𝟙_ C))) ≫
          (tensorμ A X A (𝟙_ C) ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ 𝟙_ C))) ≫ A ◁ (ρ_ X).hom
    simp only [whiskerLeft_comp, Category.assoc]
    rw [tensorμ_natural_right_assoc, ← id_tensorHom (X := A) (f := (ρ_ X).hom),
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, whiskerLeft_id,
      Category.comp_id, Category.comp_id, Category.id_comp, MonObj.mul_one,
      ← tensor_right_unitality A X]

@[simp]
theorem tensorLeftRegularLaxMonoidal_ε (A : C) [MonObj A] :
    (tensorLeftRegularLaxMonoidal A).ε = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ 𝟙 (𝟙_ C)) := by rfl

@[simp]
theorem tensorLeftRegularLaxMonoidal_μ (A : C) [MonObj A] (X Y : C) :
    (tensorLeftRegularLaxMonoidal A).μ X Y = tensorμ A X A Y ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ Y)) := by rfl

/-- For any left `A`-module `M`, the endofunctor `Mod.tensorLeft M ⋙ Mod.forget A` is a left
`LaxMonoidalModule` over the lax monoidal endofunctor
`Mod.tensorLeft (Mod.regular A) ⋙ Mod.forget A`
(equipped with `tensorLeftRegularLaxMonoidal A`). -/
@[instance_reducible]
def tensorLeftModLaxMonoidalModuleOverRegular {A : C} [MonObj A] (M : Mod C A) :
    @Functor.LaxMonoidalModule C _ _
      (Mod.tensorLeft (Mod.regular A) ⋙ Mod.forget A)
      (tensorLeftRegularLaxMonoidal A)
      (Mod.tensorLeft M ⋙ Mod.forget A) :=
  let _ := tensorLeftRegularLaxMonoidal A
  { act := fun X Y ↦ tensorμ A X M.X Y ≫ (γ[A, M.X] ⊗ₘ 𝟙 (X ⊗ Y))
    act_natural_left := fun {_ _} f Y ↦ by
      change
        (A ◁ f) ▷ (M.X ⊗ Y) ≫ tensorμ A _ M.X Y ≫ (γ[A, M.X] ⊗ₘ 𝟙 (_ ⊗ Y)) =
          (tensorμ A _ M.X Y ≫ (γ[A, M.X] ⊗ₘ 𝟙 (_ ⊗ Y))) ≫ M.X ◁ (f ▷ Y)
      have hnat := tensorμ_natural (𝟙 A) f (𝟙 M.X) (𝟙 Y)
      simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at hnat
      rw [reassoc_of% hnat, Category.assoc, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    act_natural_right := fun X {_ _} g ↦ by
      change
        (A ⊗ X) ◁ (M.X ◁ g) ≫ tensorμ A X M.X _ ≫ (γ[A, M.X] ⊗ₘ 𝟙 (X ⊗ _)) =
          (tensorμ A X M.X _ ≫ (γ[A, M.X] ⊗ₘ 𝟙 (X ⊗ _))) ≫ M.X ◁ (X ◁ g)
      have hnat := tensorμ_natural (𝟙 A) (𝟙 X) (𝟙 M.X) g
      simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at hnat
      rw [reassoc_of% hnat, Category.assoc, ← id_tensorHom (X := A ⊗ M.X),
        ← id_tensorHom (X := M.X), tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    act_assoc := fun X Y Z ↦ by
      change
        (tensorμ A X A Y ≫ (μ[A] ⊗ₘ 𝟙 (X ⊗ Y))) ▷ (M.X ⊗ Z) ≫
          (tensorμ A (X ⊗ Y) M.X Z ≫ (γ[A, M.X] ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ Z))) ≫ M.X ◁ (α_ X Y Z).hom =
        (α_ (A ⊗ X) (A ⊗ Y) (M.X ⊗ Z)).hom ≫
          (A ⊗ X) ◁ (tensorμ A Y M.X Z ≫ (γ[A, M.X] ⊗ₘ 𝟙 (Y ⊗ Z))) ≫
          tensorμ A X M.X (Y ⊗ Z) ≫ (γ[A, M.X] ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z)))
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [tensorμ_natural_left_assoc]
      have hnatR :
          (A ⊗ X) ◁ (γ[A, M.X] ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ tensorμ A X M.X (Y ⊗ Z) =
            tensorμ A X (A ⊗ M.X) (Y ⊗ Z) ≫ (A ◁ γ[A, M.X] ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z))) := by
        let act : A ⊗ M.X ⟶ M.X := γ[A, M.X]
        have h := tensorμ_natural_right A X act (𝟙 (Y ⊗ Z))
        simpa only [act, id_tensorHom, tensorHom_id, whiskerLeft_id] using h
      rw [reassoc_of% hnatR]
      have hL :
          (μ[A] ▷ M.X ⊗ₘ 𝟙 (X ⊗ Y) ▷ Z) ≫ (γ[A, M.X] ⊗ₘ 𝟙 ((X ⊗ Y) ⊗ Z)) ≫
            M.X ◁ (α_ X Y Z).hom =
          ((α_ A A M.X).hom ⊗ₘ (α_ X Y Z).hom) ≫ (A ◁ γ[A, M.X] ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z))) ≫
            (γ[A, M.X] ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z))) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
          id_whiskerRight, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id,
          Category.comp_id, ModObj.mul_smul_self, Category.assoc]
      rw [hL]
      have hassoc := tensor_associativity A X A Y M.X Z
      simp only [← Category.assoc]
      congr 2
      rw [Category.assoc, Category.assoc, hassoc]
    act_left_unitality := fun X ↦ by
      change
        ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ 𝟙 (𝟙_ C))) ▷ (M.X ⊗ X) ≫
          (tensorμ A (𝟙_ C) M.X X ≫ (γ[A, M.X] ⊗ₘ 𝟙 (𝟙_ C ⊗ X))) ≫ M.X ◁ (λ_ X).hom =
        (λ_ (M.X ⊗ X)).hom
      simp only [comp_whiskerRight, Category.assoc]
      rw [tensorμ_natural_left_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom, id_whiskerRight, Category.comp_id, Category.comp_id,
        Category.id_comp, ModObj.one_smul_self, ← tensor_left_unitality M.X X] }

@[simp]
theorem tensorLeftModLaxMonoidalModuleOverRegular_act {A : C} [MonObj A]
    (M : Mod C A) (X Y : C) :
    (tensorLeftModLaxMonoidalModuleOverRegular M).act X Y =
      tensorμ A X M.X Y ≫ (γ[A, M.X] ⊗ₘ 𝟙 (X ⊗ Y)) := by rfl

end BraidedStrengths

/-- An isomorphism between two left `F`-modules `G₁` and `G₂` over a lax monoidal endofunctor
`F : C ⥤ C` is a natural isomorphism `G₁ ≅ G₂` intertwining the module actions. -/
@[ext]
structure LaxMonoidalModuleIso (F : C ⥤ C) [F.LaxMonoidal]
    (G₁ G₂ : C ⥤ C) [Functor.LaxMonoidalModule F G₁] [Functor.LaxMonoidalModule F G₂] where
  /-- The underlying natural isomorphism `G₁ ≅ G₂`. -/
  toNatIso : G₁ ≅ G₂
  /-- Compatibility of `toNatIso.hom` with the left `F`-module actions. -/
  act_hom : ∀ X Y : C,
    Functor.LaxMonoidalModule.act F G₁ X Y ≫ toNatIso.hom.app (X ⊗ Y) =
      F.obj X ◁ toNatIso.hom.app Y ≫ Functor.LaxMonoidalModule.act F G₂ X Y := by
    cat_disch

namespace LaxMonoidalModuleIso

attribute [reassoc (attr := simp)] act_hom

/-- Compatibility of `toNatIso.inv` with the left `F`-module actions. -/
@[reassoc (attr := simp)]
theorem act_inv {F : C ⥤ C} [F.LaxMonoidal]
    {G₁ G₂ : C ⥤ C} [Functor.LaxMonoidalModule F G₁] [Functor.LaxMonoidalModule F G₂]
    (e : LaxMonoidalModuleIso F G₁ G₂) (X Y : C) :
    Functor.LaxMonoidalModule.act F G₂ X Y ≫ e.toNatIso.inv.app (X ⊗ Y) =
      F.obj X ◁ e.toNatIso.inv.app Y ≫ Functor.LaxMonoidalModule.act F G₁ X Y := by
  rw [← cancel_mono (e.toNatIso.hom.app (X ⊗ Y)), Category.assoc, Category.assoc,
    e.toNatIso.inv_hom_id_app, Category.comp_id, e.act_hom, ← whiskerLeft_comp_assoc,
    e.toNatIso.inv_hom_id_app, whiskerLeft_id, Category.id_comp]

/-- Reflexivity of `LaxMonoidalModuleIso`. -/
def refl (F : C ⥤ C) [F.LaxMonoidal] (G : C ⥤ C) [Functor.LaxMonoidalModule F G] :
    LaxMonoidalModuleIso F G G where
  toNatIso := Iso.refl G
  act_hom X Y := by simp

@[simp]
theorem refl_toNatIso (F : C ⥤ C) [F.LaxMonoidal] (G : C ⥤ C) [Functor.LaxMonoidalModule F G] :
    (refl F G).toNatIso = Iso.refl G := by rfl

/-- Symmetry of `LaxMonoidalModuleIso`. -/
def symm {F : C ⥤ C} [F.LaxMonoidal]
    {G₁ G₂ : C ⥤ C} [Functor.LaxMonoidalModule F G₁] [Functor.LaxMonoidalModule F G₂]
    (e : LaxMonoidalModuleIso F G₁ G₂) : LaxMonoidalModuleIso F G₂ G₁ where
  toNatIso := e.toNatIso.symm
  act_hom X Y := e.act_inv X Y

@[simp]
theorem symm_toNatIso {F : C ⥤ C} [F.LaxMonoidal]
    {G₁ G₂ : C ⥤ C} [Functor.LaxMonoidalModule F G₁] [Functor.LaxMonoidalModule F G₂]
    (e : LaxMonoidalModuleIso F G₁ G₂) : e.symm.toNatIso = e.toNatIso.symm := by rfl

/-- Transitivity of `LaxMonoidalModuleIso`. -/
def trans {F : C ⥤ C} [F.LaxMonoidal]
    {G₁ G₂ G₃ : C ⥤ C} [Functor.LaxMonoidalModule F G₁] [Functor.LaxMonoidalModule F G₂]
    [Functor.LaxMonoidalModule F G₃]
    (e₁ : LaxMonoidalModuleIso F G₁ G₂) (e₂ : LaxMonoidalModuleIso F G₂ G₃) :
    LaxMonoidalModuleIso F G₁ G₃ where
  toNatIso := e₁.toNatIso ≪≫ e₂.toNatIso
  act_hom X Y := by
    simp only [Iso.trans_hom, NatTrans.comp_app, e₁.act_hom_assoc, e₂.act_hom,
      whiskerLeft_comp, Category.assoc]

@[simp]
theorem trans_toNatIso {F : C ⥤ C} [F.LaxMonoidal]
    {G₁ G₂ G₃ : C ⥤ C} [Functor.LaxMonoidalModule F G₁] [Functor.LaxMonoidalModule F G₂]
    [Functor.LaxMonoidalModule F G₃]
    (e₁ : LaxMonoidalModuleIso F G₁ G₂) (e₂ : LaxMonoidalModuleIso F G₂ G₃) :
    (e₁.trans e₂).toNatIso = e₁.toNatIso ≪≫ e₂.toNatIso := by rfl

end LaxMonoidalModuleIso

/-- Explicit iterated-strength associativity identity for three left strong endofunctors
`F, G, H : C ⥤ C` composed via `Functor.LaxMonoidalModule.compStrength`. -/
theorem compStrength_comp_assoc_act (F G H : C ⥤ C)
    [Functor.LaxMonoidalModule (𝟭 C) F]
    [Functor.LaxMonoidalModule (𝟭 C) G]
    [Functor.LaxMonoidalModule (𝟭 C) H] (X Y : C) :
    (@Functor.LaxMonoidalModule.compStrength C _ _ (𝟭 C) (F ⋙ G) H _
        (Functor.LaxMonoidalModule.compStrength (𝟭 C) F G) _).act X Y =
    (@Functor.LaxMonoidalModule.compStrength C _ _ (𝟭 C) F (G ⋙ H) _ _
        (Functor.LaxMonoidalModule.compStrength (𝟭 C) G H)).act X Y := by
  simp only [Functor.LaxMonoidalModule.compStrength_act, Functor.comp_obj, Functor.comp_map,
    Functor.id_obj, Functor.map_comp, Category.assoc]

/-- Associativity isomorphism of `LaxMonoidalModule (𝟭 C)` structures under iterated
`Functor.LaxMonoidalModule.compStrength`, whose underlying natural isomorphism is
`Functor.associator F G H`. -/
@[nolint defsWithUnderscore]
def ofLeftStrength_comp_assoc_iso (F G H : C ⥤ C)
    [Functor.LaxMonoidalModule (𝟭 C) F]
    [Functor.LaxMonoidalModule (𝟭 C) G]
    [Functor.LaxMonoidalModule (𝟭 C) H] :
    @LaxMonoidalModuleIso C _ _ (𝟭 C) _ ((F ⋙ G) ⋙ H) (F ⋙ (G ⋙ H))
      (@Functor.LaxMonoidalModule.compStrength C _ _ (𝟭 C) (F ⋙ G) H _
        (Functor.LaxMonoidalModule.compStrength (𝟭 C) F G) _)
      (@Functor.LaxMonoidalModule.compStrength C _ _ (𝟭 C) F (G ⋙ H) _ _
        (Functor.LaxMonoidalModule.compStrength (𝟭 C) G H)) :=
  let _ := Functor.LaxMonoidalModule.compStrength (𝟭 C) F G
  let _ := Functor.LaxMonoidalModule.compStrength (𝟭 C) (F ⋙ G) H
  let _ := Functor.LaxMonoidalModule.compStrength (𝟭 C) G H
  let _ := Functor.LaxMonoidalModule.compStrength (𝟭 C) F (G ⋙ H)
  { toNatIso := Functor.associator F G H
    act_hom := fun X Y ↦ by
      simp only [Functor.associator_hom_app, Category.comp_id, Functor.id_obj, whiskerLeft_id,
        Category.id_comp]
      exact compStrength_comp_assoc_act F G H X Y }

@[simp]
theorem ofLeftStrength_comp_assoc_iso_toNatIso (F G H : C ⥤ C)
    [Functor.LaxMonoidalModule (𝟭 C) F]
    [Functor.LaxMonoidalModule (𝟭 C) G]
    [Functor.LaxMonoidalModule (𝟭 C) H] :
    @LaxMonoidalModuleIso.toNatIso C _ _ (𝟭 C) _ ((F ⋙ G) ⋙ H) (F ⋙ (G ⋙ H))
      (@Functor.LaxMonoidalModule.compStrength C _ _ (𝟭 C) (F ⋙ G) H _
        (Functor.LaxMonoidalModule.compStrength (𝟭 C) F G) _)
      (@Functor.LaxMonoidalModule.compStrength C _ _ (𝟭 C) F (G ⋙ H) _ _
        (Functor.LaxMonoidalModule.compStrength (𝟭 C) G H))
      (ofLeftStrength_comp_assoc_iso F G H) = Functor.associator F G H := by rfl

end StrengthAndLaxMonoidalModule

/-! ### 4. Filtered Colimits & Presentability in `Mod C A` -/

section PresentabilityAndFilteredColimits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Natural isomorphism identifying `Mod.tensorLeft (Mod.regular A)` with `TauCeti.freeMod A`. -/
def tensorLeftRegularIsoFreeMod (A : C) [MonObj A] :
    Mod.tensorLeft (Mod.regular A) ≅ TauCeti.freeMod A :=
  NatIso.ofComponents
    (fun K ↦
      { hom := Mod.Hom.mk' (𝟙 (A ⊗ K)) (by
          change ((Mod.tensorLeft (Mod.regular A)).obj K).mod.smul ≫ 𝟙 (A ⊗ K) =
            A ⊴ₗ 𝟙 (A ⊗ K) ≫ ((TauCeti.freeMod A).obj K).mod.smul
          rw [Mod.tensorLeft_smul, TauCeti.freeMod_smul]
          dsimp [Mod.regular]
          simp)
        inv := Mod.Hom.mk' (𝟙 (A ⊗ K)) (by
          change ((TauCeti.freeMod A).obj K).mod.smul ≫ 𝟙 (A ⊗ K) =
            A ⊴ₗ 𝟙 (A ⊗ K) ≫ ((Mod.tensorLeft (Mod.regular A)).obj K).mod.smul
          rw [Mod.tensorLeft_smul, TauCeti.freeMod_smul]
          dsimp [Mod.regular]
          simp)
        hom_inv_id := by
          apply Mod.hom_ext
          change (𝟙 (A ⊗ K) : A ⊗ K ⟶ A ⊗ K) ≫ 𝟙 (A ⊗ K) = 𝟙 (A ⊗ K)
          exact Category.comp_id _
        inv_hom_id := by
          apply Mod.hom_ext
          change (𝟙 (A ⊗ K) : A ⊗ K ⟶ A ⊗ K) ≫ 𝟙 (A ⊗ K) = 𝟙 (A ⊗ K)
          exact Category.comp_id _ })
    (fun f ↦ by
      ext
      change A ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ A ◁ f
      simp)

@[simp]
theorem tensorLeftRegularIsoFreeMod_hom_app_hom (A : C) [MonObj A] (K : C) :
    ((tensorLeftRegularIsoFreeMod A).hom.app K).hom = 𝟙 (A ⊗ K) := by rfl

@[simp]
theorem tensorLeftRegularIsoFreeMod_inv_app_hom (A : C) [MonObj A] (K : C) :
    ((tensorLeftRegularIsoFreeMod A).inv.app K).hom = 𝟙 (A ⊗ K) := by rfl

/-- The adjunction `Mod.tensorLeft (Mod.regular A) ⊣ Mod.forget A`, obtained by transporting
`TauCeti.freeModAdjunction A` along `tensorLeftRegularIsoFreeMod A`. -/
def tensorLeftRegularAdjunction (A : C) [MonObj A] :
    Mod.tensorLeft (Mod.regular A) ⊣ Mod.forget (D := C) A :=
  (TauCeti.freeModAdjunction A).ofNatIsoLeft (tensorLeftRegularIsoFreeMod A).symm

/-- `Mod C A` has filtered colimits of size `(w, w')` whenever `C` does and `tensorLeft A`
preserves them. -/
theorem modCategory_hasFilteredColimitsOfSize (A : C) [MonObj A]
    [HasFilteredColimitsOfSize.{w, w'} C]
    [PreservesFilteredColimitsOfSize.{w, w'} (MonoidalCategory.tensorLeft A)] :
    HasFilteredColimitsOfSize.{w, w'} (Mod C A) where
  HasColimitsOfShape J _ _ := by
    have _ : HasColimitsOfShape J C := HasFilteredColimitsOfSize.HasColimitsOfShape J
    have _ : PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A) :=
      PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
    have _ : PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft C A) :=
      preservesColimitsOfShape_actionLeft_of_tensorLeft (J := J) A
    infer_instance

/-- `Mod.forget A` preserves filtered colimits of size `(w, w')` whenever `C` has them and
`tensorLeft A` preserves them. -/
theorem modForget_preservesFilteredColimitsOfSize (A : C) [MonObj A]
    [HasFilteredColimitsOfSize.{w, w'} C]
    [PreservesFilteredColimitsOfSize.{w, w'} (MonoidalCategory.tensorLeft A)] :
    PreservesFilteredColimitsOfSize.{w, w'} (Mod.forget (D := C) A) where
  preserves_filtered_colimits J _ _ := by
    have _ : HasColimitsOfShape J C := HasFilteredColimitsOfSize.HasColimitsOfShape J
    have _ : PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A) :=
      PreservesFilteredColimitsOfSize.preserves_filtered_colimits J
    have _ : PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft C A) :=
      preservesColimitsOfShape_actionLeft_of_tensorLeft (J := J) A
    infer_instance

/-- For any regular cardinal `κ`, `Mod.forget A` is `κ`-accessible whenever `C` has `κ`-filtered
colimits and `tensorLeft A` is `κ`-accessible. -/
theorem modForget_isCardinalAccessible (A : C) [MonObj A] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C κ]
    [(MonoidalCategory.tensorLeft A).IsCardinalAccessible κ] :
    (Mod.forget (D := C) A).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have _ : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have _ : PreservesColimitsOfShape J (MonoidalCategory.tensorLeft A) :=
      Functor.IsCardinalAccessible.preservesColimitOfShape (F := MonoidalCategory.tensorLeft A) κ J
    have _ : PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft C A) :=
      preservesColimitsOfShape_actionLeft_of_tensorLeft (J := J) A
    infer_instance

/-- General regular-cardinal presentability of free modules: if `C` has `κ`-filtered colimits
and `tensorLeft A` is `κ`-accessible, then `(Mod.tensorLeft (Mod.regular A)).obj K` is
`κ`-presentable whenever `K` is `κ`-presentable. -/
theorem modCategory_cardinalFiltered_presentable (A : C) [MonObj A]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} C κ]
    [(MonoidalCategory.tensorLeft A).IsCardinalAccessible κ]
    (K : C) [IsCardinalPresentable K κ] :
    IsCardinalPresentable ((Mod.tensorLeft (Mod.regular A)).obj K) κ := by
  have _ : (Mod.forget (D := C) A).IsCardinalAccessible κ :=
    modForget_isCardinalAccessible A κ
  exact (tensorLeftRegularAdjunction A).isCardinalPresentable_leftAdjoint_obj κ K

/-- Finitely presentable free modules: whenever `C` has filtered colimits of size `w` and
`tensorLeft A` preserves them, `(Mod.tensorLeft (Mod.regular A)).obj K` is finitely presentable
for every finitely presentable `K : C`. -/
theorem modCategory_filteredColimit_presentable (A : C) [MonObj A]
    [HasFilteredColimitsOfSize.{w, w} C]
    [PreservesFilteredColimitsOfSize.{w, w} (MonoidalCategory.tensorLeft A)]
    (K : C) [IsFinitelyPresentable.{w} K] :
    IsFinitelyPresentable.{w} ((Mod.tensorLeft (Mod.regular A)).obj K) := by
  have _ : Fact (Cardinal.aleph0.{w}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have _ : HasCardinalFilteredColimits.{w} C Cardinal.aleph0.{w} :=
    HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mpr inferInstance
  have _ : (MonoidalCategory.tensorLeft A).IsCardinalAccessible Cardinal.aleph0.{w} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr inferInstance
  exact modCategory_cardinalFiltered_presentable A Cardinal.aleph0.{w} K

/-- General regular-cardinal presentability for `Mod.tensorLeft M` via `Mod.ihomAdjunction M`
when `C` is monoidal closed with equalizers and `Mod.ihom M` is `κ`-accessible. -/
theorem modTensorLeft_isCardinalPresentable_of_ihom [MonoidalClosed C] [HasEqualizers C]
    {A : C} [MonObj A] (M : Mod C A) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [(Mod.ihom M).IsCardinalAccessible κ]
    (K : C) [IsCardinalPresentable K κ] :
    IsCardinalPresentable ((Mod.tensorLeft M).obj K) κ :=
  (Mod.ihomAdjunction M).isCardinalPresentable_leftAdjoint_obj κ K

/-- Finite presentability for `Mod.tensorLeft M` via `Mod.ihomAdjunction M` when `C` is monoidal
closed with equalizers and `Mod.ihom M` preserves filtered colimits. -/
theorem modTensorLeft_isFinitelyPresentable_of_ihom [MonoidalClosed C] [HasEqualizers C]
    {A : C} [MonObj A] (M : Mod C A)
    [PreservesFilteredColimitsOfSize.{w, w} (Mod.ihom M)]
    (K : C) [IsFinitelyPresentable.{w} K] :
    IsFinitelyPresentable.{w} ((Mod.tensorLeft M).obj K) := by
  have _ : Fact (Cardinal.aleph0.{w}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have _ : (Mod.ihom M).IsCardinalAccessible Cardinal.aleph0.{w} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr inferInstance
  exact modTensorLeft_isCardinalPresentable_of_ihom M Cardinal.aleph0.{w} K

end PresentabilityAndFilteredColimits

/-! ### 5. Bimodule Bicategory Delooping Monoidal Structure -/

section BimoduleDelooping

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

/-- The canonical monoidal equivalence between the endomorphism category of the unique object in
`MonoidalSingleObj (Bimod R R)` and the monoidal category `Bimod R R`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev bimoduleBicategory_delooping_monoidal (R : Mon C) :
    EndMonoidal (MonoidalSingleObj.star (Bimod R R)) ≌ Bimod R R :=
  MonoidalSingleObj.endMonoidalStarFunctorEquivalence (Bimod R R)

/-- The forward functor of `bimoduleBicategory_delooping_monoidal R` is monoidal. -/
@[instance_reducible]
noncomputable def bimoduleBicategoryDeloopingMonoidalFunctorMonoidal (R : Mon C) :
    (bimoduleBicategory_delooping_monoidal R).functor.Monoidal :=
  inferInstanceAs ((MonoidalSingleObj.endMonoidalStarFunctor (Bimod R R)).Monoidal)

/-- The strict embedding pseudofunctor from the single-object delooping
`MonoidalSingleObj (Bimod R R)` into Mathlib's bicategory `Bimod.monBicategory` on `Mon C`. -/
@[expose]
noncomputable def bimoduleDeloopingPseudofunctor (R : Mon C) :
    @Pseudofunctor (MonoidalSingleObj (Bimod R R)) _ (Mon C) Bimod.monBicategory :=
  let _ : Bicategory (Mon C) := Bimod.monBicategory
  { obj := fun _ ↦ R
    map := fun P ↦ P
    map₂ := fun f ↦ f
    mapId := fun _ ↦ Iso.refl (Bimod.regular R)
    mapComp := fun P Q ↦ Iso.refl (P.tensorBimod Q)
    map₂_whisker_left := fun f _ _ φ ↦ by
      change Bimod.whiskerLeft f φ = 𝟙 _ ≫ Bimod.whiskerLeft f φ ≫ 𝟙 _
      simp
    map₂_whisker_right := fun φ h ↦ by
      change Bimod.whiskerRight φ h = 𝟙 _ ≫ Bimod.whiskerRight φ h ≫ 𝟙 _
      simp
    map₂_associator := fun f g h ↦ by
      change (Bimod.associatorBimod f g h).hom =
        𝟙 _ ≫ Bimod.whiskerRight (𝟙 _) h ≫ (Bimod.associatorBimod f g h).hom ≫
          Bimod.whiskerLeft f (𝟙 _) ≫ 𝟙 _
      simp [Bimod.id_whiskerRight_bimod, Bimod.whiskerLeft_id_bimod]
    map₂_left_unitor := fun f ↦ by
      change (Bimod.leftUnitorBimod f).hom =
        𝟙 _ ≫ Bimod.whiskerRight (𝟙 _) f ≫ (Bimod.leftUnitorBimod f).hom
      simp [Bimod.id_whiskerRight_bimod]
    map₂_right_unitor := fun f ↦ by
      change (Bimod.rightUnitorBimod f).hom =
        𝟙 _ ≫ Bimod.whiskerLeft f (𝟙 _) ≫ (Bimod.rightUnitorBimod f).hom
      simp [Bimod.whiskerLeft_id_bimod] }

@[simp]
theorem bimod_tensorObj_eq (R : Mon C) (P Q : Bimod R R) :
    P ⊗ Q = P.tensorBimod Q := rfl

@[simp]
theorem bimod_tensorUnit_eq (R : Mon C) :
    (𝟙_ (Bimod R R)) = Bimod.regular R := rfl

@[simp]
theorem bimod_associator_eq (R : Mon C) (P Q L : Bimod R R) :
    α_ P Q L = Bimod.associatorBimod P Q L := rfl

@[simp]
theorem bimod_leftUnitor_eq (R : Mon C) (P : Bimod R R) :
    λ_ P = Bimod.leftUnitorBimod P := rfl

@[simp]
theorem bimod_rightUnitor_eq (R : Mon C) (P : Bimod R R) :
    ρ_ P = Bimod.rightUnitorBimod P := rfl

@[simp]
theorem bimoduleDeloopingPseudofunctor_obj (R : Mon C)
    (x : MonoidalSingleObj (Bimod R R)) :
    (@Prefunctor.obj _ _ _ Bimod.monBicategory.toQuiver
      (@PrelaxFunctorStruct.toPrefunctor _ _ _ _ Bimod.monBicategory.toQuiver _
        (@PrelaxFunctor.toPrelaxFunctorStruct _ _ _ Bimod.monBicategory
          (@Pseudofunctor.toPrelaxFunctor _ _ _ Bimod.monBicategory
            (bimoduleDeloopingPseudofunctor R)))) x) = R := rfl

@[simp]
theorem bimoduleDeloopingPseudofunctor_map (R : Mon C)
    {x y : MonoidalSingleObj (Bimod R R)} (P : x ⟶ y) :
    (@Prefunctor.map _ _ _ Bimod.monBicategory.toQuiver
      (@PrelaxFunctorStruct.toPrefunctor _ _ _ _ Bimod.monBicategory.toQuiver _
        (@PrelaxFunctor.toPrelaxFunctorStruct _ _ _ Bimod.monBicategory
          (@Pseudofunctor.toPrelaxFunctor _ _ _ Bimod.monBicategory
            (bimoduleDeloopingPseudofunctor R)))) _ _ P) = P := rfl

@[simp]
theorem bimoduleDeloopingPseudofunctor_map₂ (R : Mon C)
    {x y : MonoidalSingleObj (Bimod R R)} {P Q : x ⟶ y} (f : P ⟶ Q) :
    (@PrelaxFunctorStruct.map₂ _ _ _ _ Bimod.monBicategory.toQuiver _
      (@PrelaxFunctor.toPrelaxFunctorStruct _ _ _ Bimod.monBicategory
        (@Pseudofunctor.toPrelaxFunctor _ _ _ Bimod.monBicategory
          (bimoduleDeloopingPseudofunctor R))) _ _ _ _ f) = f := rfl

@[simp]
theorem bimoduleDeloopingPseudofunctor_mapId (R : Mon C)
    (x : MonoidalSingleObj (Bimod R R)) :
    (@Pseudofunctor.mapId (MonoidalSingleObj (Bimod R R)) _ (Mon C) Bimod.monBicategory
      (bimoduleDeloopingPseudofunctor R) x) = Iso.refl (Bimod.regular R) := rfl

@[simp]
theorem bimoduleDeloopingPseudofunctor_mapComp (R : Mon C)
    {x y z : MonoidalSingleObj (Bimod R R)} (P : x ⟶ y) (Q : y ⟶ z) :
    (@Pseudofunctor.mapComp (MonoidalSingleObj (Bimod R R)) _ (Mon C) Bimod.monBicategory
      (bimoduleDeloopingPseudofunctor R) _ _ _ P Q) = Iso.refl (P.tensorBimod Q) := rfl

end BimoduleDelooping

/-! ### 6. Concrete Non-Vacuity Witnesses in `Type u` -/

section TypeWitnesses

/-- The two-element Boolean conjunction monoid `(ULift.{u} Bool, true, &&)` in `Type u`. -/
@[instance_reducible]
def uliftBoolMonObj : MonObj (ULift.{u} Bool) where
  one := TypeCat.ofHom (fun _ ↦ ULift.up true)
  mul := TypeCat.ofHom (fun p ↦ ULift.up (p.1.down && p.2.down))
  one_mul := by
    ext ⟨⟨⟩, ⟨b⟩⟩
    rfl
  mul_one := by
    ext ⟨⟨b⟩, ⟨⟩⟩
    cases b <;> rfl
  mul_assoc := by
    ext ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨c⟩⟩
    cases a <;> cases b <;> cases c <;> rfl

/-- Boolean conjunction on `ULift.{u} Bool` is a commutative monoid object in `Type u`. -/
theorem uliftBoolIsCommMonObj :
    @IsCommMonObj (Type u) _ _ _ (ULift.{u} Bool) uliftBoolMonObj.{u} :=
  let _ := uliftBoolMonObj.{u}
  { mul_comm := by
      ext ⟨⟨a⟩, ⟨b⟩⟩
      cases a <;> cases b <;> rfl }

/-- Non-vacuity witness for `Mod.toBimod` and `modToBimod_tensorLeft_compat` over the
two-element monoid `(ULift.{u} Bool, true, &&)` in `Type u`. -/
theorem witness_modToBimod_tensorLeft_compat_type :
    let _ := uliftBoolMonObj.{u}
    let _ := uliftBoolIsCommMonObj.{u}
    let M : Mod (Type u) (ULift.{u} Bool) := Mod.regular (ULift.{u} Bool)
    let e := modToBimod_tensorLeft_compat M
    ((e.hom.app (ULift.{u} Bool)).hom (ULift.up false, ULift.up true)) ≠
      ((e.hom.app (ULift.{u} Bool)).hom (ULift.up true, ULift.up true)) := by
  dsimp only
  intro h
  simp only [modToBimod_tensorLeft_compat_hom_app_hom] at h
  have h1 := congrArg (fun p : ULift.{u} Bool × ULift.{u} Bool ↦ p.1.down) h
  exact Bool.false_ne_true h1

/-- Non-vacuity witness for `tensorLeftMod_laxMonoidalModule`, `LaxMonoidalModuleIso`, and
`ofLeftStrength_comp_assoc_iso` in `Type u`. -/
theorem witness_laxMonoidalModule_strength_assoc_type :
    let _ := uliftBoolMonObj.{u}
    let M : Mod (Type u) (ULift.{u} Bool) := Mod.regular (ULift.{u} Bool)
    let F := Mod.tensorLeft M ⋙ Mod.forget (ULift.{u} Bool)
    let _ := tensorLeftMod_laxMonoidalModule M
    let _ := Functor.LaxMonoidalModule.compStrength (𝟭 (Type u)) F F
    let _ := Functor.LaxMonoidalModule.compStrength (𝟭 (Type u)) (F ⋙ F) F
    let _ := Functor.LaxMonoidalModule.compStrength (𝟭 (Type u)) F (F ⋙ F)
    let e := ofLeftStrength_comp_assoc_iso F F F
    ((tensorLeftMod_laxMonoidalModule M).act (ULift.{u} Bool) (ULift.{u} Bool)
      (ULift.up false, (ULift.up true, ULift.up false)) =
      (ULift.up true, (ULift.up false, ULift.up false))) ∧
    (e.toNatIso.hom.app (ULift.{u} Bool) = 𝟙 _) := by
  constructor
  · rfl
  · rfl

/-- Non-vacuity witness for `modCategory_filteredColimit_presentable` in `Type u`:
the free `(ULift.{u} Bool)`-module on `ULift.{u} Bool` is finitely presentable. -/
theorem witness_modCategory_filteredColimit_presentable_type :
    let _ := uliftBoolMonObj.{u}
    IsFinitelyPresentable.{u}
      ((Mod.tensorLeft (Mod.regular (ULift.{u} Bool))).obj (ULift.{u} Bool)) := by
  let _ := uliftBoolMonObj.{u}
  have _ : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have hfin : IsFinitelyPresentable.{u} (ULift.{u} Bool) := by
    rw [IsFinitelyPresentable, Types.isCardinalPresentable_iff]
    exact (hasCardinalLT_aleph0_iff (ULift.{u} Bool)).mpr inferInstance
  exact modCategory_filteredColimit_presentable (ULift.{u} Bool) (ULift.{u} Bool)

/-- Non-vacuity witness for `bimoduleBicategory_delooping_monoidal` and
`bimoduleDeloopingPseudofunctor` on `R = Mon.mk (ULift.{u} Bool)` in `Type u`. -/
theorem witness_bimoduleBicategory_delooping_type :
    let _ := uliftBoolMonObj.{u}
    let _ : ∀ X : Type u, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) :=
      fun X ↦ preservesColimits_of_natIso (tensorLeftIsoTensorRight X)
    let _ : Bicategory (Mon (Type u)) := Bimod.monBicategory
    let R : Mon (Type u) := Mon.mk (ULift.{u} Bool)
    let e := bimoduleBicategory_delooping_monoidal R
    let F := bimoduleDeloopingPseudofunctor R
    (e.functor.obj (𝟙_ (EndMonoidal (MonoidalSingleObj.star (Bimod R R)))) =
      Bimod.regular R) ∧
    (F.obj (MonoidalSingleObj.star (Bimod R R)) = R) := by
  exact ⟨rfl, rfl⟩

end TypeWitnesses

end CategoryTheory.BicatMonoidalModInterop
