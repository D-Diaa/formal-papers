module

public import PaperLib.CategoryTheory.Monoidal.SeparableAlgebra
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Étale Algebra Objects, Dyslectic Modules, and Étale Closure

Let `C` be a braided monoidal category. Building on separable algebra objects
(`PaperLib.CategoryTheory.Monoidal.SeparableAlgebra`), this module defines **étale
algebra objects** (commutative separable internal monoids) and **dyslectic** (**local**) left
modules, introduces the full subcategory `PaperLib.CategoryTheory.LocalMod C A` of dyslectic
modules, and establishes closure properties of étale algebra objects:

- **Étale algebra objects and dyslectic modules (`PaperLib.CategoryTheory.IsEtaleMonObj`,
  `PaperLib.CategoryTheory.IsLocalModObj`, `PaperLib.CategoryTheory.LocalMod`)**:
  characterizations (`PaperLib.CategoryTheory.isEtaleMonObj_iff`,
  `PaperLib.CategoryTheory.isLocalModObj_iff`,
  `PaperLib.CategoryTheory.isLocalModObj_iff_braiding_smul_eq`,
  `PaperLib.CategoryTheory.IsLocalModObj.braiding_smul_eq_inv_braiding_smul`), the
  object property `PaperLib.CategoryTheory.Mod.isLocalObjProp C A`, and the full subcategory
  `PaperLib.CategoryTheory.LocalMod C A` with its fully faithful inclusion
  `PaperLib.CategoryTheory.LocalMod.forget₂Mod C A`.
- **Closure of étale algebra objects**: étale structure on the monoidal unit `𝟙_ C`
  (`PaperLib.CategoryTheory.instIsEtaleMonObjUnit`), invariance of commutativity and étaleness
  under monoid isomorphisms (`PaperLib.CategoryTheory.IsCommMonObj.of_iso`,
  `PaperLib.CategoryTheory.IsEtaleMonObj.of_iso`), functorial pushforward of separable splittings
  and étale algebras along strong/braided monoidal functors
  (`PaperLib.CategoryTheory.SeparableSplitting.map`,
  `PaperLib.CategoryTheory.IsSeparableMonObj.map`, `PaperLib.CategoryTheory.IsEtaleMonObj.map`),
  and tensor products of separable and étale algebras in symmetric monoidal categories
  (`PaperLib.CategoryTheory.SeparableSplitting.tensorObj`,
  `PaperLib.CategoryTheory.IsSeparableMonObj.instTensorObj`,
  `PaperLib.CategoryTheory.instIsEtaleMonObjTensorObj`).

## Main definitions

- `PaperLib.CategoryTheory.IsEtaleMonObj`: commutative separable internal monoid objects.
- `PaperLib.CategoryTheory.IsLocalModObj`: dyslectic (local) left modules over a commutative
  monoid object.
- `PaperLib.CategoryTheory.Mod.isLocalObjProp`, `PaperLib.CategoryTheory.LocalMod`,
  `PaperLib.CategoryTheory.LocalMod.forget₂Mod`, `PaperLib.CategoryTheory.LocalMod.mk`: the full
  subcategory of dyslectic left modules and its inclusion functor.
- `PaperLib.CategoryTheory.SeparableSplitting.map`,
  `PaperLib.CategoryTheory.SeparableSplitting.tensorObj`: functorial pushforward and symmetric
  monoidal tensor product of separable splittings.

## Main results

- `PaperLib.CategoryTheory.isLocalModObj_iff_braiding_smul_eq`,
  `PaperLib.CategoryTheory.IsLocalModObj.braiding_smul_eq_inv_braiding_smul`: coincidence of the
  over-braided and under-braided right actions on dyslectic modules.
- `PaperLib.CategoryTheory.instIsEtaleMonObjUnit`,
  `PaperLib.CategoryTheory.isCommMonObj_iff_of_iso`,
  `PaperLib.CategoryTheory.isEtaleMonObj_iff_of_iso`: unit and isomorphism invariance of étale
  algebra objects.
- `PaperLib.CategoryTheory.IsSeparableMonObj.map`, `PaperLib.CategoryTheory.IsEtaleMonObj.map`:
  preservation of separable and étale algebras by strong and braided monoidal functors.
- `PaperLib.CategoryTheory.IsSeparableMonObj.instTensorObj`,
  `PaperLib.CategoryTheory.instIsEtaleMonObjTensorObj`: closure of separable and étale algebras
  under tensor products in symmetric monoidal categories.

## References

- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, AMS (2015),
  ISBN 978-1-4704-3441-0.
- A. Davydov, M. Müger, D. Nikshych, V. Ostrik, *The Witt group of non-degenerate braided fusion
  categories*, J. Reine Angew. Math. (2012), DOI 10.1515/crelle.2012.014.
- B. Pareigis, *On Braiding and Dyslexia*, J. Algebra (1995), DOI 10.1006/jabr.1995.1019.
- A. Kirillov Jr., V. Ostrik, *On a q-Analogue of the McKay Correspondence and the ADE
  Classification of sl2 Conformal Field Theories*, Adv. Math. (2002),
  DOI 10.1006/aima.2002.2072.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory MonoidalCategory BraidedCategory MonObj
open scoped MonObj ModObj Obj

/-! ### Étale algebra objects and dyslectic modules -/

section Definitions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An internal monoid object `A` in a braided monoidal category `C` is **étale** if it is both
commutative (`IsCommMonObj A`) and separable (`IsSeparableMonObj A`). -/
class IsEtaleMonObj (A : C) [MonObj A] : Prop extends IsSeparableMonObj A where
  /-- Commutativity of the internal monoid object `A`. -/
  toIsCommMonObj : IsCommMonObj A

/-- Scoped projection from `IsEtaleMonObj A` to `IsCommMonObj A`. -/
scoped instance instIsCommMonObjOfIsEtaleMonObj {A : C} [MonObj A] [h : IsEtaleMonObj A] :
    IsCommMonObj A :=
  h.toIsCommMonObj

/-- Equivalence characterizing `IsEtaleMonObj A` as `IsCommMonObj A ∧ IsSeparableMonObj A`. -/
@[grind =]
theorem isEtaleMonObj_iff {A : C} [MonObj A] :
    IsEtaleMonObj A ↔ IsCommMonObj A ∧ IsSeparableMonObj A :=
  ⟨fun h ↦ ⟨h.toIsCommMonObj, h.toIsSeparableMonObj⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsCommMonObj := h₁, toIsSeparableMonObj := h₂ }⟩

/-- Propositional equality characterizing `IsEtaleMonObj A`. -/
theorem isEtaleMonObj_def (A : C) [MonObj A] :
    IsEtaleMonObj A = (IsCommMonObj A ∧ IsSeparableMonObj A) := propext isEtaleMonObj_iff

/-- Over a commutative monoid object `A`, a left `A`-module `M` is **dyslectic** (**local**) if
`(β_ A M).hom ≫ (β_ M A).hom ≫ γ[A, M] = γ[A, M]`. -/
class IsLocalModObj (A : C) [MonObj A] [IsCommMonObj A] (M : C) [ModObj A M] : Prop where
  /-- Triviality of the monodromy `(β_ A M).hom ≫ (β_ M A).hom` composed with `γ[A, M]`. -/
  double_braiding_smul : (β_ A M).hom ≫ (β_ M A).hom ≫ γ[A, M] = γ[A, M]

attribute [reassoc (attr := simp)] IsLocalModObj.double_braiding_smul

/-- Unfolding equivalence characterizing `IsLocalModObj A M`. -/
@[grind =]
theorem isLocalModObj_iff {A : C} [MonObj A] [IsCommMonObj A] {M : C} [ModObj A M] :
    IsLocalModObj A M ↔ (β_ A M).hom ≫ (β_ M A).hom ≫ γ[A, M] = γ[A, M] :=
  ⟨fun h ↦ h.double_braiding_smul, fun h ↦ ⟨h⟩⟩

/-- Propositional equality characterizing `IsLocalModObj A M`. -/
theorem isLocalModObj_def (A : C) [MonObj A] [IsCommMonObj A] (M : C) [ModObj A M] :
    IsLocalModObj A M = ((β_ A M).hom ≫ (β_ M A).hom ≫ γ[A, M] = γ[A, M]) :=
  propext isLocalModObj_iff

/-- For a dyslectic left `A`-module `M`, the over-braided and under-braided right `A`-actions
`(β_ M A).hom ≫ γ[A, M]` and `(β_ A M).inv ≫ γ[A, M]` coincide. -/
@[reassoc]
theorem IsLocalModObj.braiding_smul_eq_inv_braiding_smul (A : C) [MonObj A] [IsCommMonObj A]
    (M : C) [ModObj A M] [h : IsLocalModObj A M] :
    (β_ M A).hom ≫ γ[A, M] = (β_ A M).inv ≫ γ[A, M] := by
  rw [← cancel_epi (β_ A M).hom, Iso.hom_inv_id_assoc, h.double_braiding_smul]

/-- `M` is dyslectic if and only if `(β_ M A).hom ≫ γ[A, M] = (β_ A M).inv ≫ γ[A, M]`. -/
theorem isLocalModObj_iff_braiding_smul_eq {A : C} [MonObj A] [IsCommMonObj A]
    {M : C} [ModObj A M] :
    IsLocalModObj A M ↔ (β_ M A).hom ≫ γ[A, M] = (β_ A M).inv ≫ γ[A, M] := by
  rw [isLocalModObj_iff]
  exact ⟨fun h ↦ by rw [← cancel_epi (β_ A M).hom, Iso.hom_inv_id_assoc, h],
    fun h ↦ by rw [h, Iso.hom_inv_id_assoc]⟩

end Definitions

section LocalModSubcategory

/-- Dyslecticity as an `ObjectProperty` on `Mod C A`. -/
@[expose]
def Mod.isLocalObjProp (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] : ObjectProperty (Mod C A) := fun M ↦ IsLocalModObj A M.X

/-- Membership in `Mod.isLocalObjProp C A` unfolds to `IsLocalModObj A M.X`. -/
@[simp, grind =]
theorem Mod.isLocalObjProp_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A] (M : Mod C A) :
    Mod.isLocalObjProp C A M ↔ IsLocalModObj A M.X := Iff.rfl

/-- Definitional unfolding of `Mod.isLocalObjProp`. -/
theorem Mod.isLocalObjProp_def {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A] :
    Mod.isLocalObjProp C A = fun M : Mod C A ↦ IsLocalModObj A M.X := rfl

/-- The full subcategory `Mod_C^loc(A)` of dyslectic (local) left `A`-modules inside `Mod C A`. -/
abbrev LocalMod (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] : Type (max u v) := (Mod.isLocalObjProp C A).FullSubcategory

/-- The fully faithful forgetful inclusion functor `LocalMod C A ⥤ Mod C A`. -/
abbrev LocalMod.forget₂Mod (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] : LocalMod C A ⥤ Mod C A := (Mod.isLocalObjProp C A).ι

/-- Bundle a dyslectic left `A`-module `M : Mod C A` as an object of `LocalMod C A`. -/
abbrev LocalMod.mk {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A : C} [MonObj A] [IsCommMonObj A] (M : Mod C A) [h : IsLocalModObj A M.X] :
    LocalMod C A := ⟨M, h⟩

namespace LocalMod

/-- The underlying `A`-module of any object in `LocalMod C A` is dyslectic. -/
instance instIsLocalModObj {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A] (M : LocalMod C A) :
    IsLocalModObj A M.obj.X := M.property

end LocalMod

end LocalModSubcategory

/-! ### Closure properties of étale algebra objects -/

section EtaleClosure

section BraidedEtale

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The monoidal unit `𝟙_ C` is an étale algebra object in any braided monoidal category `C`. -/
instance instIsEtaleMonObjUnit : IsEtaleMonObj (𝟙_ C) where
  toIsCommMonObj := inferInstance

/-- Commutativity of internal monoid objects transfers along monoid isomorphisms. -/
theorem IsCommMonObj.of_iso {A B : C} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom]
    [IsCommMonObj A] : IsCommMonObj B where
  mul_comm := by
    rw [← cancel_epi (e.hom ⊗ₘ e.hom), braiding_naturality_assoc, ← IsMonHom.mul_hom,
      IsCommMonObj.mul_comm_assoc, IsMonHom.mul_hom]

/-- Isomorphic internal monoid objects are simultaneously commutative or non-commutative. -/
theorem isCommMonObj_iff_of_iso {A B : C} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom] :
    IsCommMonObj A ↔ IsCommMonObj B :=
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  ⟨fun _ ↦ IsCommMonObj.of_iso e, fun _ ↦ IsCommMonObj.of_iso e.symm⟩

/-- Being an étale algebra object transfers along monoid isomorphisms. -/
theorem IsEtaleMonObj.of_iso {A B : C} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom]
    [IsEtaleMonObj A] : IsEtaleMonObj B where
  toIsCommMonObj := IsCommMonObj.of_iso e
  toIsSeparableMonObj := IsSeparableMonObj.of_iso e

/-- Isomorphic internal monoid objects are simultaneously étale or non-étale. -/
theorem isEtaleMonObj_iff_of_iso {A B : C} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom] :
    IsEtaleMonObj A ↔ IsEtaleMonObj B := by
  rw [isEtaleMonObj_iff, isEtaleMonObj_iff, isCommMonObj_iff_of_iso e,
    isSeparableMonObj_iff_of_iso e]

end BraidedEtale

section FunctorMapEtale

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- A strong monoidal functor `F` maps any separable splitting of `A` to one of `F.obj A`. -/
@[expose, simps]
def SeparableSplitting.map (F : C ⥤ D) [F.Monoidal] {A : C} [MonObj A]
    (s : SeparableSplitting A) : SeparableSplitting (F.obj A) where
  section_ := F.map s.section_ ≫ Functor.OplaxMonoidal.δ F A A
  section_mul := by
    rw [Category.assoc, Functor.obj.μ_def, Functor.Monoidal.δ_μ_assoc, ← F.map_comp,
      s.section_mul, F.map_id]
  mul_section_left := by
    rw [Functor.obj.μ_def, Category.assoc, ← F.map_comp_assoc, s.mul_section_left]
    simp only [F.map_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    rw [← Functor.OplaxMonoidal.δ_natural_left]
    have hassoc : F.map (α_ A A A).inv ≫ Functor.OplaxMonoidal.δ F (A ⊗ A) A =
        Functor.OplaxMonoidal.δ F A (A ⊗ A) ≫ F.obj A ◁ Functor.OplaxMonoidal.δ F A A ≫
          (α_ (F.obj A) (F.obj A) (F.obj A)).inv ≫ Functor.LaxMonoidal.μ F A A ▷ F.obj A := by
      rw [← cancel_epi (F.map (α_ A A A).hom), ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
        Category.id_comp, ← Functor.OplaxMonoidal.associativity_assoc, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight, Functor.Monoidal.δ_μ, id_whiskerRight, Category.comp_id]
    rw [reassoc_of% hassoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
      Functor.Monoidal.μ_δ_assoc]
  mul_section_right := by
    rw [Functor.obj.μ_def, Category.assoc, ← F.map_comp_assoc, s.mul_section_right]
    simp only [F.map_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    rw [← Functor.OplaxMonoidal.δ_natural_right]
    have hassoc : F.map (α_ A A A).hom ≫ Functor.OplaxMonoidal.δ F A (A ⊗ A) =
        Functor.OplaxMonoidal.δ F (A ⊗ A) A ≫ Functor.OplaxMonoidal.δ F A A ▷ F.obj A ≫
          (α_ (F.obj A) (F.obj A) (F.obj A)).hom ≫ F.obj A ◁ Functor.LaxMonoidal.μ F A A := by
      rw [← cancel_mono (F.obj A ◁ Functor.OplaxMonoidal.δ F A A)]
      simpa only [Category.assoc, ← whiskerLeft_comp, Functor.Monoidal.μ_δ, whiskerLeft_id,
        Category.comp_id] using (Functor.OplaxMonoidal.associativity F A A A).symm
    rw [reassoc_of% hassoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
      Functor.Monoidal.μ_δ_assoc]

/-- Strong monoidal functors preserve separability of internal monoid objects. -/
theorem IsSeparableMonObj.map (F : C ⥤ D) [F.Monoidal] (A : C) [MonObj A]
    [h : IsSeparableMonObj A] : IsSeparableMonObj (F.obj A) :=
  ⟨h.nonempty_splitting.map (SeparableSplitting.map F)⟩

/-- Braided strong monoidal functors preserve étale algebra objects. -/
theorem IsEtaleMonObj.map [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]
    (A : C) [MonObj A] [IsEtaleMonObj A] : IsEtaleMonObj (F.obj A) where
  toIsCommMonObj := inferInstance
  toIsSeparableMonObj := IsSeparableMonObj.map F A

end FunctorMapEtale

section SymmetricTensorEtale

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

private lemma tensorμ_swap_id (W X Y Z : C) :
    tensorμ W X Y Z ≫ tensorμ W Y X Z = 𝟙 ((W ⊗ X) ⊗ Y ⊗ Z) := by
  have heq : tensorμ W Y X Z = tensorδ W X Y Z := by
    dsimp only [tensorμ, tensorδ]; rw [SymmetricCategory.braiding_swap_eq_inv_braiding]
  rw [heq, tensorμ_tensorδ]

-- Used by typeclass synthesis to discharge `Epi`/`Mono` goals on `tensorμ` in
-- `SeparableSplitting.tensorObj`.
private instance isIso_tensorμ (W X Y Z : C) : IsIso (tensorμ W X Y Z) :=
  ⟨⟨tensorδ W X Y Z, tensorμ_tensorδ W X Y Z, tensorδ_tensorμ W X Y Z⟩⟩

/-- In a symmetric monoidal category, `(sA.section_ ⊗ₘ sB.section_) ≫ tensorμ A A B B` is a
separable splitting of the tensor monoid `A ⊗ B`. -/
@[expose, simps]
def SeparableSplitting.tensorObj {A B : C} [MonObj A] [MonObj B]
    (sA : SeparableSplitting A) (sB : SeparableSplitting B) : SeparableSplitting (A ⊗ B) where
  section_ := (sA.section_ ⊗ₘ sB.section_) ≫ tensorμ A A B B
  section_mul := by
    rw [Category.assoc, MonObj.tensorObj.mul_def, reassoc_of% (tensorμ_swap_id A A B B),
      tensorHom_comp_tensorHom, sA.section_mul, sB.section_mul, id_tensorHom_id]
  mul_section_left := by
    rw [MonObj.tensorObj.mul_def, Category.assoc]
    have hcomp : (μ[A] ⊗ₘ μ[B]) ≫ (sA.section_ ⊗ₘ sB.section_) ≫ tensorμ A A B B =
        ((A ◁ sA.section_ ⊗ₘ B ◁ sB.section_) ≫ ((α_ A A A).inv ⊗ₘ (α_ B B B).inv) ≫
          (μ[A] ▷ A ⊗ₘ μ[B] ▷ B)) ≫ tensorμ A A B B := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, sA.mul_section_left, sB.mul_section_left]
      simp only [tensorHom_comp_tensorHom]
    have hnatL : (μ[A] ▷ A ⊗ₘ μ[B] ▷ B) ≫ tensorμ A A B B =
        tensorμ (A ⊗ A) A (B ⊗ B) B ≫ (μ[A] ⊗ₘ μ[B]) ▷ (A ⊗ B) := by
      convert tensorμ_natural μ[A] (𝟙 A) μ[B] (𝟙 B) using 1 <;> simp
    have hnatR : tensorμ A B A B ≫ (A ◁ sA.section_ ⊗ₘ B ◁ sB.section_) =
        (A ⊗ B) ◁ (sA.section_ ⊗ₘ sB.section_) ≫ tensorμ A B (A ⊗ A) (B ⊗ B) := by
      rw [← cancel_epi (tensorμ A A B B), reassoc_of% (tensorμ_swap_id A A B B),
        ← cancel_mono (tensorμ A (A ⊗ A) B (B ⊗ B)), Category.assoc, Category.assoc,
        tensorμ_swap_id, Category.comp_id]
      convert tensorμ_natural (𝟙 A) sA.section_ (𝟙 B) sB.section_ using 1 <;> simp
    have hcoh : tensorμ A B (A ⊗ A) (B ⊗ B) ≫ ((α_ A A A).inv ⊗ₘ (α_ B B B).inv) ≫
          tensorμ (A ⊗ A) A (B ⊗ B) B =
        (A ⊗ B) ◁ tensorμ A A B B ≫ (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).inv ≫
          tensorμ A B A B ▷ (A ⊗ B) := by
      rw [← cancel_epi (tensorμ A (A ⊗ A) B (B ⊗ B)),
        reassoc_of% (tensorμ_swap_id A (A ⊗ A) B (B ⊗ B)),
        ← cancel_epi ((α_ A A A).hom ⊗ₘ (α_ B B B).hom), tensorHom_comp_tensorHom_assoc,
        Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp,
        ← cancel_mono (tensorμ A A B B ▷ (A ⊗ B))]
      simp only [Category.assoc, ← comp_whiskerRight, tensorμ_swap_id, id_whiskerRight,
        Category.comp_id]
      rw [← cancel_mono (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom]
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        associator_monoidal A A A B B B
    rw [hcomp]; simp only [Category.assoc]
    rw [hnatL, reassoc_of% hnatR, reassoc_of% hcoh]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  mul_section_right := by
    rw [MonObj.tensorObj.mul_def, Category.assoc]
    have hcomp : (μ[A] ⊗ₘ μ[B]) ≫ (sA.section_ ⊗ₘ sB.section_) ≫ tensorμ A A B B =
        ((sA.section_ ▷ A ⊗ₘ sB.section_ ▷ B) ≫ ((α_ A A A).hom ⊗ₘ (α_ B B B).hom) ≫
          (A ◁ μ[A] ⊗ₘ B ◁ μ[B])) ≫ tensorμ A A B B := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, sA.mul_section_right, sB.mul_section_right]
      simp only [tensorHom_comp_tensorHom]
    have hnatR : (A ◁ μ[A] ⊗ₘ B ◁ μ[B]) ≫ tensorμ A A B B =
        tensorμ A (A ⊗ A) B (B ⊗ B) ≫ (A ⊗ B) ◁ (μ[A] ⊗ₘ μ[B]) := by
      convert tensorμ_natural (𝟙 A) μ[A] (𝟙 B) μ[B] using 1 <;> simp
    have hnatL : tensorμ A B A B ≫ (sA.section_ ▷ A ⊗ₘ sB.section_ ▷ B) =
        (sA.section_ ⊗ₘ sB.section_) ▷ (A ⊗ B) ≫ tensorμ (A ⊗ A) (B ⊗ B) A B := by
      rw [← cancel_epi (tensorμ A A B B), reassoc_of% (tensorμ_swap_id A A B B),
        ← cancel_mono (tensorμ (A ⊗ A) A (B ⊗ B) B), Category.assoc, Category.assoc,
        tensorμ_swap_id, Category.comp_id]
      convert tensorμ_natural sA.section_ (𝟙 A) sB.section_ (𝟙 B) using 1 <;> simp
    have hcoh : tensorμ (A ⊗ A) (B ⊗ B) A B ≫ ((α_ A A A).hom ⊗ₘ (α_ B B B).hom) ≫
          tensorμ A (A ⊗ A) B (B ⊗ B) =
        tensorμ A A B B ▷ (A ⊗ B) ≫ (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫
           (A ⊗ B) ◁ tensorμ A B A B := by
      rw [← cancel_epi (tensorμ (A ⊗ A) A (B ⊗ B) B),
        reassoc_of% (tensorμ_swap_id (A ⊗ A) A (B ⊗ B) B),
        ← cancel_mono ((A ⊗ B) ◁ tensorμ A A B B)]
      simpa only [Category.assoc, ← whiskerLeft_comp, tensorμ_swap_id, whiskerLeft_id,
        Category.comp_id] using (associator_monoidal A A A B B B).symm
    rw [hcomp]; simp only [Category.assoc]
    rw [hnatR, reassoc_of% hnatL, reassoc_of% hcoh]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

namespace IsSeparableMonObj

/-- In a symmetric monoidal category, `A ⊗ B` is separable whenever `A` and `B` are separable. -/
instance instTensorObj {A B : C} [MonObj A] [MonObj B]
    [hA : IsSeparableMonObj A] [hB : IsSeparableMonObj B] : IsSeparableMonObj (A ⊗ B) :=
  ⟨hA.nonempty_splitting.elim fun sA ↦ hB.nonempty_splitting.map (SeparableSplitting.tensorObj sA)⟩

end IsSeparableMonObj

/-- In a symmetric monoidal category, `A ⊗ B` is étale whenever `A` and `B` are étale. -/
instance instIsEtaleMonObjTensorObj {A B : C} [MonObj A] [MonObj B]
    [IsEtaleMonObj A] [IsEtaleMonObj B] : IsEtaleMonObj (A ⊗ B) where
  toIsCommMonObj := inferInstance

end SymmetricTensorEtale

end EtaleClosure

end PaperLib.CategoryTheory
