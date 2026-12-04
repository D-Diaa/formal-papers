module

public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Data.ZMod.Defs

import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Data.ZMod.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# Double Braiding, Braided Centralizers, Transparent Objects, and the Müger Center

In a braided monoidal category `C`, the double-braiding (monodromy) automorphism
`monodromy X Y = β_ X Y ≪≫ β_ Y X` measures the failure of `β_ Y X` to invert `β_ X Y`. This module
develops the monodromy and braided-centralization calculus (four-way `List.TFAE` equivalence,
symmetry, unit/tensor/isomorphism permanence, functorial transport and reflection, and closure under
exact pairings and left/right duals), proves that `braidedCentralizer` spans a replete braided
monoidal full subcategory and forms a self-adjoint antitone Galois connection stabilizing at triple
centralizers, equips the Müger center `MuegerCenter C` with `SymmetricCategory`, constructs the
faithful strong monoidal reverse-braided Drinfeld lift `Center.ofReverseBraided C : C ⥤ Center C`
with `(Center.ofBraided C).obj X = (Center.ofReverseBraided C).obj X ↔ IsTransparent X`, and gives
`[Nontrivial]` separation witnesses in `Center (Action (Type 0) (Multiplicative (ZMod 2)))`.

## Main declarations

* `CategoryTheory.BraidedCategory.monodromy`: the double-braiding automorphism
  `β_ X Y ≪≫ β_ Y X : X ⊗ Y ≅ X ⊗ Y`, with naturality and unit triviality APIs.
* `CategoryTheory.BraidedCategory.BraidedCentralizes`: braided centralization
  `(monodromy X Y).hom = 𝟙 (X ⊗ Y)`, with four-way `List.TFAE` equivalences, symmetry, tensor/iso
  permanence, functorial transport/reflection, and closure under `ExactPairing`, `Xᘁ`, and `ᘁX`.
* `CategoryTheory.BraidedCategory.braidedCentralizer`: the braided centralizer on
  `ObjectProperty C`, with `IsMonoidal`, `IsClosedUnderIsomorphisms`, self-adjoint antitone
  `GaloisConnection`, lattice laws, and triple-centralizer stabilization.
* `CategoryTheory.IsTransparent`, `CategoryTheory.muegerCenterProp`, `CategoryTheory.MuegerCenter`:
  transparent objects, the Müger-center object property (`= braidedCentralizer ⊤`), its symmetric
  monoidal full subcategory, and characterization of `SymmetricCategory C`.
* `CategoryTheory.Center.ofReverseBraidedObj`, `CategoryTheory.Center.ofReverseBraided`,
  `CategoryTheory.isTransparent_iff_ofBraided_eq_ofReverseBraided`: the faithful strong monoidal
  reverse-braided Drinfeld lift and the exact Drinfeld equalizer theorem for transparency.
* `CategoryTheory.Center.twistedUnitCenterObj`, `CategoryTheory.Center.regularSwapCenterObj`,
  `CategoryTheory.Center.boolSwapCenterObj`: concrete separation witnesses in
  `Center (Action (Type 0) (Multiplicative (ZMod 2)))`.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory

open Category MonoidalCategory BraidedCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-! ### Private Snake and Inverse-Braiding Helpers -/

private lemma snake_right_ext {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X X' A B : C} [ExactPairing X X'] {f g : A ⟶ B ⊗ X'}
    (h : f ▷ X ≫ (α_ B X' X).hom ≫ B ◁ ε_ X X' = g ▷ X ≫ (α_ B X' X).hom ≫ B ◁ ε_ X X') :
    f = g := by
  have reconstruct : ∀ u : A ⟶ B ⊗ X',
      u = (ρ_ A).inv ≫ A ◁ η_ X X' ≫ (α_ A X X').inv ≫
        (u ▷ X ≫ (α_ B X' X).hom ≫ B ◁ ε_ X X') ▷ X' ≫
        (α_ B (𝟙_ C) X').hom ≫ B ◁ (λ_ X').hom := fun u ↦ by
    calc
      u = (ρ_ A).inv ≫ u ▷ 𝟙_ C ≫ (ρ_ (B ⊗ X')).hom := by simp
      _ = 𝟙 A ⊗≫ u ▷ 𝟙_ C ⊗≫ B ◁ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 (B ⊗ X') := by
        rw [coevaluation_evaluation'']; monoidal
      _ = 𝟙 A ⊗≫ (u ▷ 𝟙_ C ≫ (B ⊗ X') ◁ η_ X X') ⊗≫ B ◁ ε_ X X' ▷ X' ⊗≫ 𝟙 (B ⊗ X') := by
        monoidal
      _ = 𝟙 A ⊗≫ (A ◁ η_ X X' ≫ u ▷ (X ⊗ X')) ⊗≫ B ◁ ε_ X X' ▷ X' ⊗≫ 𝟙 (B ⊗ X') := by
        rw [← whisker_exchange]
      _ = _ := by monoidal
  rw [reconstruct f, reconstruct g, h]

private lemma braiding_inv_whiskerRight_comp_whiskerLeft
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A A' : C} (Z : C) (f : A ⊗ A' ⟶ 𝟙_ C) :
    (β_ Z A).inv ▷ A' ≫ (α_ Z A A').hom ≫ Z ◁ f =
      (α_ A Z A').hom ≫ A ◁ (β_ Z A').hom ≫ (α_ A A' Z).inv ≫ f ▷ Z ≫ (λ_ Z).hom ≫
        (ρ_ Z).inv := by
  have h := braiding_inv_naturality_left f Z
  rw [braiding_inv_tensorUnit_right, braiding_tensor_right_inv] at h
  simp only [assoc] at h
  calc
    (β_ Z A).inv ▷ A' ≫ (α_ Z A A').hom ≫ Z ◁ f
      = (α_ A Z A').hom ≫ A ◁ (β_ Z A').hom ≫ (α_ A A' Z).inv ≫
          ((α_ A A' Z).hom ≫ A ◁ (β_ Z A').inv ≫ (α_ A Z A').inv ≫
            (β_ Z A).inv ▷ A' ≫ (α_ Z A A').hom ≫ Z ◁ f) := by
        simp only [whiskerLeft_hom_inv_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [← h]


namespace BraidedCategory

/-! ### Double Braiding (Monodromy) and Braided Centralization -/

section Monodromy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The **double braiding** (or **monodromy**) automorphism `β_ X Y ≪≫ β_ Y X : X ⊗ Y ≅ X ⊗ Y`
measuring the failure of `β_ Y X` to invert `β_ X Y`. -/
def monodromy (X Y : C) : X ⊗ Y ≅ X ⊗ Y := β_ X Y ≪≫ β_ Y X

/-- Definitional unfolding of `monodromy X Y` as `β_ X Y ≪≫ β_ Y X`. -/
theorem monodromy_def (X Y : C) : monodromy X Y = β_ X Y ≪≫ β_ Y X := rfl

/-- The forward morphism of `monodromy X Y` is `(β_ X Y).hom ≫ (β_ Y X).hom`. -/
@[simp, grind =]
theorem monodromy_hom (X Y : C) : (monodromy X Y).hom = (β_ X Y).hom ≫ (β_ Y X).hom := rfl

/-- The inverse morphism of `monodromy X Y` is `(β_ Y X).inv ≫ (β_ X Y).inv`. -/
@[simp, grind =]
theorem monodromy_inv (X Y : C) : (monodromy X Y).inv = (β_ Y X).inv ≫ (β_ X Y).inv := rfl

/-- Naturality of the double braiding in the left tensor factor. -/
@[reassoc]
theorem monodromy_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (monodromy X' Y).hom = (monodromy X Y).hom ≫ f ▷ Y := by
  simp only [monodromy_hom, braiding_naturality_left_assoc, braiding_naturality_right, assoc]

/-- Naturality of the double braiding in the right tensor factor. -/
@[reassoc]
theorem monodromy_naturality_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    X ◁ g ≫ (monodromy X Y').hom = (monodromy X Y).hom ≫ X ◁ g := by
  simp only [monodromy_hom, braiding_naturality_right_assoc, braiding_naturality_left, assoc]

/-- Simultaneous naturality of the double braiding in both tensor factors. -/
@[reassoc]
theorem monodromy_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (monodromy X' Y').hom = (monodromy X Y).hom ≫ (f ⊗ₘ g) := by
  simp only [monodromy_hom, braiding_naturality_assoc, braiding_naturality, assoc]

/-- Naturality of the inverse double braiding in both tensor factors. -/
@[reassoc]
theorem monodromy_inv_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (monodromy X' Y').inv = (monodromy X Y).inv ≫ (f ⊗ₘ g) := by
  simp only [monodromy_inv, braiding_inv_naturality_assoc, braiding_inv_naturality, assoc]

/-- Left unit triviality of the double-braiding morphism: `(monodromy (𝟙_ C) Y).hom = 𝟙 _`. -/
@[grind =]
theorem monodromy_hom_tensorUnit_left (Y : C) : (monodromy (𝟙_ C) Y).hom = 𝟙 (𝟙_ C ⊗ Y) := by simp

/-- Left unit triviality of the double-braiding isomorphism: `monodromy (𝟙_ C) Y = Iso.refl _`. -/
@[simp, grind =]
theorem monodromy_tensorUnit_left (Y : C) : monodromy (𝟙_ C) Y = Iso.refl (𝟙_ C ⊗ Y) :=
  Iso.ext (monodromy_hom_tensorUnit_left Y)

/-- Right unit triviality of the double-braiding morphism: `(monodromy X (𝟙_ C)).hom = 𝟙 _`. -/
@[grind =]
theorem monodromy_hom_tensorUnit_right (X : C) : (monodromy X (𝟙_ C)).hom = 𝟙 (X ⊗ 𝟙_ C) := by simp

/-- Right unit triviality of the double-braiding isomorphism: `monodromy X (𝟙_ C) = Iso.refl _`. -/
@[simp, grind =]
theorem monodromy_tensorUnit_right (X : C) : monodromy X (𝟙_ C) = Iso.refl (X ⊗ 𝟙_ C) :=
  Iso.ext (monodromy_hom_tensorUnit_right X)

/-- An object `X` **braided-centralizes** `Y` if their double braiding `monodromy X Y` is the
identity morphism on `X ⊗ Y`. -/
def BraidedCentralizes (X Y : C) : Prop := (monodromy X Y).hom = 𝟙 (X ⊗ Y)

/-- Definitional characterization of `BraidedCentralizes X Y` via `monodromy X Y`. -/
theorem braidedCentralizes_def (X Y : C) :
    BraidedCentralizes X Y ↔ (monodromy X Y).hom = 𝟙 (X ⊗ Y) := Iff.rfl

/-- `X` braided-centralizes `Y` if and only if `(β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)`. -/
@[grind =]
theorem braidedCentralizes_iff_braiding_comp_braiding (X Y : C) :
    BraidedCentralizes X Y ↔ (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := Iff.rfl

/-- `X` braided-centralizes `Y` if and only if `monodromy X Y = Iso.refl (X ⊗ Y)`. -/
theorem braidedCentralizes_iff_monodromy_eq_refl (X Y : C) :
    BraidedCentralizes X Y ↔ monodromy X Y = Iso.refl (X ⊗ Y) :=
  ⟨fun h ↦ Iso.ext h, congrArg Iso.hom⟩

/-- `X` braided-centralizes `Y` if and only if `(β_ X Y).hom = (β_ Y X).inv`. -/
@[grind =]
theorem braidedCentralizes_iff_braiding_eq_inv (X Y : C) :
    BraidedCentralizes X Y ↔ (β_ X Y).hom = (β_ Y X).inv := by
  rw [braidedCentralizes_iff_braiding_comp_braiding]
  exact ⟨fun h ↦ by simpa using congrArg (· ≫ (β_ Y X).inv) h, fun h ↦ by simp [h]⟩

/-- `X` braided-centralizes `Y` if and only if `(β_ Y X).hom = (β_ X Y).inv`. -/
@[grind =]
theorem braidedCentralizes_iff_braiding_swap_eq_inv (X Y : C) :
    BraidedCentralizes X Y ↔ (β_ Y X).hom = (β_ X Y).inv := by
  rw [braidedCentralizes_iff_braiding_comp_braiding]
  exact ⟨Iso.inv_ext', fun h ↦ by simp [h]⟩

/-- Symmetry of braided centralization: `BraidedCentralizes X Y → BraidedCentralizes Y X`. -/
theorem BraidedCentralizes.symm {X Y : C} (h : BraidedCentralizes X Y) : BraidedCentralizes Y X :=
  (braidedCentralizes_iff_braiding_eq_inv Y X).mpr
    ((braidedCentralizes_iff_braiding_swap_eq_inv X Y).mp h)

/-- Symmetry equivalence for `BraidedCategory.BraidedCentralizes`. -/
theorem braidedCentralizes_comm (X Y : C) : BraidedCentralizes X Y ↔ BraidedCentralizes Y X :=
  ⟨BraidedCentralizes.symm, BraidedCentralizes.symm⟩

/-- **Four-way equivalence for braided centralization**: `(monodromy X Y).hom = 𝟙 (X ⊗ Y)`,
`(β_ X Y).hom = (β_ Y X).inv`, `(β_ Y X).hom = (β_ X Y).inv`, and
`(monodromy Y X).hom = 𝟙 (Y ⊗ X)` are pairwise equivalent. -/
theorem braidedCentralizes_tfae (X Y : C) :
    List.TFAE [(monodromy X Y).hom = 𝟙 (X ⊗ Y), (β_ X Y).hom = (β_ Y X).inv,
      (β_ Y X).hom = (β_ X Y).inv, (monodromy Y X).hom = 𝟙 (Y ⊗ X)] := by
  have h12 := braidedCentralizes_iff_braiding_eq_inv X Y
  have h13 := braidedCentralizes_iff_braiding_swap_eq_inv X Y
  have h14 := braidedCentralizes_comm X Y
  simp only [braidedCentralizes_def] at h12 h13 h14
  refine fun p hp q hq ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> tauto

/-- The tensor unit `𝟙_ C` braided-centralizes every object on the left. -/
theorem braidedCentralizes_tensorUnit_left (Y : C) : BraidedCentralizes (𝟙_ C) Y :=
  monodromy_hom_tensorUnit_left Y

/-- Every object `X` braided-centralizes the tensor unit `𝟙_ C` on the right. -/
theorem braidedCentralizes_tensorUnit_right (X : C) : BraidedCentralizes X (𝟙_ C) :=
  monodromy_hom_tensorUnit_right X

/-- If `X₁` and `X₂` braided-centralize `Y`, then `X₁ ⊗ X₂` braided-centralizes `Y`. -/
theorem BraidedCentralizes.tensor_left {X₁ X₂ Y : C}
    (h₁ : BraidedCentralizes X₁ Y) (h₂ : BraidedCentralizes X₂ Y) :
    BraidedCentralizes (X₁ ⊗ X₂) Y := by
  rw [braidedCentralizes_iff_braiding_eq_inv] at h₁ h₂ ⊢
  rw [braiding_tensor_left_hom, braiding_tensor_right_inv, h₁, h₂]

/-- If `X` braided-centralizes `Y₁` and `Y₂`, then `X` braided-centralizes `Y₁ ⊗ Y₂`. -/
theorem BraidedCentralizes.tensor_right {X Y₁ Y₂ : C}
    (h₁ : BraidedCentralizes X Y₁) (h₂ : BraidedCentralizes X Y₂) :
    BraidedCentralizes X (Y₁ ⊗ Y₂) := (h₁.symm.tensor_left h₂.symm).symm

/-- Braided centralization is preserved along isomorphisms in the first variable. -/
theorem BraidedCentralizes.of_iso_left {X X' Y : C} (e : X ≅ X')
    (h : BraidedCentralizes X Y) : BraidedCentralizes X' Y := by
  rw [braidedCentralizes_def] at h ⊢
  rw [← cancel_epi (e.hom ▷ Y), monodromy_naturality_left, h, id_comp, comp_id]

/-- Braided centralization is preserved along isomorphisms in the second variable. -/
theorem BraidedCentralizes.of_iso_right {X Y Y' : C} (e : Y ≅ Y')
    (h : BraidedCentralizes X Y) : BraidedCentralizes X Y' := (h.symm.of_iso_left e).symm

/-- Braided centralization is invariant under isomorphisms in both variables. -/
theorem braidedCentralizes_congr {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') :
    BraidedCentralizes X Y ↔ BraidedCentralizes X' Y' :=
  ⟨fun h ↦ (h.of_iso_left eX).of_iso_right eY,
    fun h ↦ (h.of_iso_left eX.symm).of_iso_right eY.symm⟩

end Monodromy

section FunctorAndDuality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- Any braided strong monoidal functor `F : C ⥤ D` intertwines `monodromy` via `μ` and `δ`. -/
@[reassoc]
theorem map_monodromy_hom (F : C ⥤ D) [F.Braided] (X Y : C) :
    F.map (monodromy X Y).hom = δ F X Y ≫ (monodromy (F.obj X) (F.obj Y)).hom ≫ μ F X Y := by
  simp only [monodromy_hom, Functor.map_comp, Functor.map_braiding, assoc, μ_δ_assoc]

/-- Any braided strong monoidal functor `F : C ⥤ D` preserves braided centralization. -/
theorem BraidedCentralizes.map (F : C ⥤ D) [F.Braided] {X Y : C}
    (h : BraidedCentralizes X Y) : BraidedCentralizes (F.obj X) (F.obj Y) := by
  rw [braidedCentralizes_def] at h ⊢
  have hm := map_monodromy_hom F X Y
  rw [h, Functor.map_id] at hm
  rw [← cancel_epi (δ F X Y), ← cancel_mono (μ F X Y), assoc, ← hm, comp_id, δ_μ]

/-- A faithful braided strong monoidal functor preserves and reflects `BraidedCentralizes`. -/
@[simp, grind =]
theorem braidedCentralizes_map_iff (F : C ⥤ D) [F.Braided] [F.Faithful] (X Y : C) :
    BraidedCentralizes (F.obj X) (F.obj Y) ↔ BraidedCentralizes X Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map F⟩
  rw [braidedCentralizes_def] at h ⊢
  apply F.map_injective
  rw [map_monodromy_hom, h, id_comp, δ_μ, Functor.map_id]

/-- **Right-dual closure under exact pairings**: if `ExactPairing X X'` and `X` braided-centralizes
`Y`, then the right dual `X'` braided-centralizes `Y`. -/
theorem BraidedCentralizes.of_exactPairing_right {X X' Y : C} [ExactPairing X X']
    (h : BraidedCentralizes X Y) : BraidedCentralizes X' Y := by
  rw [braidedCentralizes_iff_braiding_eq_inv] at h ⊢
  apply snake_right_ext (X := X)
  have hinv : (β_ X Y).inv = (β_ Y X).hom := Iso.inv_ext (by rw [h, Iso.inv_hom_id])
  rw [TauCeti.braiding_whiskerRight_comp_whiskerLeft Y (ε_ X X'), hinv,
    braiding_inv_whiskerRight_comp_whiskerLeft Y (ε_ X X')]

/-- **Left-dual closure under exact pairings**: if `ExactPairing X' X` and `X` braided-centralizes
`Y`, then the left dual `X'` braided-centralizes `Y`. -/
theorem BraidedCentralizes.of_exactPairing_left {X' X Y : C} [ExactPairing X' X]
    (h : BraidedCentralizes X Y) : BraidedCentralizes X' Y := by
  let _ : ExactPairing X X' := exactPairing_swap X' X
  exact h.of_exactPairing_right

/-- If `X` has a right dual `Xᘁ` and braided-centralizes `Y`, then `Xᘁ` braided-centralizes `Y`. -/
theorem BraidedCentralizes.rightDual_left {X Y : C} [HasRightDual X]
    (h : BraidedCentralizes X Y) : BraidedCentralizes (Xᘁ) Y := h.of_exactPairing_right

/-- If `Y` has a right dual `Yᘁ` and `X` braided-centralizes `Y`, `X` braided-centralizes `Yᘁ`. -/
theorem BraidedCentralizes.rightDual_right {X Y : C} [HasRightDual Y]
    (h : BraidedCentralizes X Y) : BraidedCentralizes X (Yᘁ) := h.symm.rightDual_left.symm

/-- If `X` has a left dual `ᘁX` and braided-centralizes `Y`, then `ᘁX` braided-centralizes `Y`. -/
theorem BraidedCentralizes.leftDual_left {X Y : C} [HasLeftDual X]
    (h : BraidedCentralizes X Y) : BraidedCentralizes (ᘁX) Y := h.of_exactPairing_left

/-- If `Y` has a left dual `ᘁY` and `X` braided-centralizes `Y`, `X` braided-centralizes `ᘁY`. -/
theorem BraidedCentralizes.leftDual_right {X Y : C} [HasLeftDual Y]
    (h : BraidedCentralizes X Y) : BraidedCentralizes X (ᘁY) := h.symm.leftDual_left.symm

end FunctorAndDuality

/-! ### Braided Centralizers and the Self-Adjoint Galois Connection -/

section Centralizer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The **braided centralizer** $\mathcal{C}_{\mathcal{C}}(\mathcal{S})$ of an object property
`S : ObjectProperty C`, consisting of all objects `X : C` that braided-centralize every object
satisfying `S`. -/
def braidedCentralizer (S : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ Y, S Y → BraidedCentralizes X Y

/-- Definitional unfolding of `braidedCentralizer S`. -/
theorem braidedCentralizer_def (S : ObjectProperty C) :
    braidedCentralizer S = fun X ↦ ∀ Y, S Y → BraidedCentralizes X Y := rfl

/-- An object `X` belongs to `braidedCentralizer S` if and only if it braided-centralizes every
object in `S`. -/
@[simp, grind =]
theorem braidedCentralizer_iff (S : ObjectProperty C) (X : C) :
    braidedCentralizer S X ↔ ∀ Y, S Y → BraidedCentralizes X Y := Iff.rfl

/-- Every braided centralizer `braidedCentralizer S` contains `𝟙_ C` and is closed under tensor
products, equipping `(braidedCentralizer S).FullSubcategory` with its canonical `MonoidalCategory`
and `BraidedCategory` instances. -/
instance instIsMonoidalBraidedCentralizer (S : ObjectProperty C) :
    ObjectProperty.IsMonoidal (braidedCentralizer S) where
  prop_unit _ _ := braidedCentralizes_tensorUnit_left _
  prop_tensor _ _ h₁ h₂ Y hY := (h₁ Y hY).tensor_left (h₂ Y hY)

/-- Every braided centralizer `braidedCentralizer S` is closed under isomorphisms (replete). -/
instance instIsClosedUnderIsomorphismsBraidedCentralizer (S : ObjectProperty C) :
    ObjectProperty.IsClosedUnderIsomorphisms (braidedCentralizer S) where
  of_iso e hX Y hY := (hX Y hY).of_iso_left e

/-- **Self-adjointness of the braided centralizer**: `S₁ ≤ braidedCentralizer S₂` if and only if
`S₂ ≤ braidedCentralizer S₁`. -/
theorem le_braidedCentralizer_iff {S₁ S₂ : ObjectProperty C} :
    S₁ ≤ braidedCentralizer S₂ ↔ S₂ ≤ braidedCentralizer S₁ :=
  ⟨fun h Y hY X hX ↦ (h X hX Y hY).symm, fun h X hX Y hY ↦ (h Y hY X hX).symm⟩

/-- The braided centralizer forms an antitone self-adjoint `GaloisConnection` between
`ObjectProperty C` and `(ObjectProperty C)ᵒᵈ`. -/
theorem braidedCentralizer_gc :
    GaloisConnection (OrderDual.toDual ∘ braidedCentralizer (C := C))
      (braidedCentralizer (C := C) ∘ OrderDual.ofDual) :=
  fun _ _ ↦ le_braidedCentralizer_iff.symm

/-- Every object property `S` is contained in its double braided centralizer. -/
theorem le_braidedCentralizer_braidedCentralizer (S : ObjectProperty C) :
    S ≤ braidedCentralizer (braidedCentralizer S) := le_braidedCentralizer_iff.mp le_rfl

/-- `braidedCentralizer` reverses inclusions of object properties. -/
theorem braidedCentralizer_anti : Antitone (braidedCentralizer (C := C)) :=
  fun _ _ h ↦ braidedCentralizer_gc.monotone_l h

/-- The braided centralizer of a binary supremum `S₁ ⊔ S₂` is the infimum of their centralizers. -/
@[simp, grind =]
theorem braidedCentralizer_sup (S₁ S₂ : ObjectProperty C) :
    braidedCentralizer (S₁ ⊔ S₂) = braidedCentralizer S₁ ⊓ braidedCentralizer S₂ :=
  braidedCentralizer_gc.l_sup

/-- The braided centralizer of an indexed supremum `⨆ i, S i` is `⨅ i, braidedCentralizer (S i)`. -/
@[simp, grind =]
theorem braidedCentralizer_iSup {ι : Sort*} (S : ι → ObjectProperty C) :
    braidedCentralizer (⨆ i, S i) = ⨅ i, braidedCentralizer (S i) := braidedCentralizer_gc.l_iSup

/-- The braided centralizer of the empty object property `⊥` is `⊤`. -/
@[simp, grind =]
theorem braidedCentralizer_bot : braidedCentralizer (⊥ : ObjectProperty C) = ⊤ :=
  braidedCentralizer_gc.l_bot

/-- **Triple-centralizer stabilization**:
`braidedCentralizer (braidedCentralizer (braidedCentralizer S)) = braidedCentralizer S`. -/
@[simp, grind =]
theorem braidedCentralizer_braidedCentralizer_braidedCentralizer (S : ObjectProperty C) :
    braidedCentralizer (braidedCentralizer (braidedCentralizer S)) = braidedCentralizer S :=
  le_antisymm (braidedCentralizer_anti (le_braidedCentralizer_braidedCentralizer S))
    (le_braidedCentralizer_braidedCentralizer (braidedCentralizer S))

end Centralizer

end BraidedCategory

/-! ### Transparent Objects and the Symmetric Müger Center -/

section MuegerCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object `X : C` of a braided monoidal category is **transparent** if it braided-centralizes
every object `Y : C`. -/
class IsTransparent (X : C) : Prop where
  /-- Every object `Y : C` has trivial double braiding with `X`. -/
  centralizes_all : ∀ Y : C, BraidedCategory.BraidedCentralizes X Y

/-- Characterization of `IsTransparent X` by universal braided centralization. -/
theorem isTransparent_iff (X : C) :
    IsTransparent X ↔ ∀ Y : C, BraidedCategory.BraidedCentralizes X Y :=
  ⟨fun h ↦ h.centralizes_all, fun h ↦ ⟨h⟩⟩

/-- If `X` is transparent, `X` braided-centralizes every `Y : C`. -/
@[simp]
theorem IsTransparent.braidedCentralizes (X Y : C) [IsTransparent X] :
    BraidedCategory.BraidedCentralizes X Y := IsTransparent.centralizes_all Y

/-- If `Y` is transparent, every `X : C` braided-centralizes `Y`. -/
@[simp]
theorem IsTransparent.braidedCentralizes_right (X Y : C) [IsTransparent Y] :
    BraidedCategory.BraidedCentralizes X Y := (IsTransparent.centralizes_all X).symm

/-- When `X` is transparent, `(β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)`. -/
@[reassoc (attr := simp), grind =]
theorem IsTransparent.braiding_comp_braiding_left (X Y : C) [IsTransparent X] :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := IsTransparent.centralizes_all Y

/-- When `Y` is transparent, `(β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)`. -/
@[reassoc (attr := simp), grind =]
theorem IsTransparent.braiding_comp_braiding_right (X Y : C) [IsTransparent Y] :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := (IsTransparent.centralizes_all X).symm

/-- The tensor unit `𝟙_ C` is transparent in every braided monoidal category. -/
instance instIsTransparentTensorUnit : IsTransparent (𝟙_ C) where
  centralizes_all := BraidedCategory.braidedCentralizes_tensorUnit_left

/-- Transparency is closed under tensor products. -/
instance instIsTransparentTensorObj (X Y : C) [IsTransparent X] [IsTransparent Y] :
    IsTransparent (X ⊗ Y) where
  centralizes_all Z :=
    (IsTransparent.braidedCentralizes X Z).tensor_left (IsTransparent.braidedCentralizes Y Z)

/-- Transparency is closed under passing to a right dual `Xᘁ`. -/
instance instIsTransparentRightDual (X : C) [HasRightDual X] [IsTransparent X] :
    IsTransparent (Xᘁ) where
  centralizes_all Z := (IsTransparent.braidedCentralizes X Z).rightDual_left

/-- Transparency is closed under passing to a left dual `ᘁX`. -/
instance instIsTransparentLeftDual (X : C) [HasLeftDual X] [IsTransparent X] :
    IsTransparent (ᘁX) where
  centralizes_all Z := (IsTransparent.braidedCentralizes X Z).leftDual_left

/-- Transparency is preserved along isomorphisms. -/
theorem IsTransparent.of_iso {X Y : C} (e : X ≅ Y) [IsTransparent X] : IsTransparent Y where
  centralizes_all Z := (IsTransparent.braidedCentralizes X Z).of_iso_left e

/-- Isomorphic objects are simultaneously transparent. -/
theorem isTransparent_congr {X Y : C} (e : X ≅ Y) : IsTransparent X ↔ IsTransparent Y :=
  ⟨fun _ ↦ IsTransparent.of_iso e, fun _ ↦ IsTransparent.of_iso e.symm⟩

variable (C) in
/-- The object property cutting out the **Müger center** $\mathcal{Z}_2(\mathcal{C})$ of a braided
monoidal category `C`, consisting of all transparent objects of `C`. -/
def muegerCenterProp : ObjectProperty C := fun X ↦ IsTransparent X

/-- Definitional unfolding of `muegerCenterProp C`. -/
theorem muegerCenterProp_def : muegerCenterProp C = fun X ↦ IsTransparent X := rfl

/-- An object `X` satisfies `muegerCenterProp C` if and only if it is transparent. -/
@[simp, grind =]
theorem muegerCenterProp_iff (X : C) : muegerCenterProp C X ↔ IsTransparent X := Iff.rfl

/-- The Müger-center object property coincides with `braidedCentralizer ⊤`. -/
theorem muegerCenterProp_eq_braidedCentralizer_top :
    muegerCenterProp C = BraidedCategory.braidedCentralizer (⊤ : ObjectProperty C) := by
  ext X; simp [isTransparent_iff]

/-- `muegerCenterProp C` is a monoidal object property. -/
instance instIsMonoidalMuegerCenterProp : ObjectProperty.IsMonoidal (muegerCenterProp C) where
  prop_unit := instIsTransparentTensorUnit
  prop_tensor _ _ hX hY := @instIsTransparentTensorObj C _ _ _ _ _ hX hY

/-- `muegerCenterProp C` is closed under isomorphisms (replete). -/
instance instIsClosedUnderIsomorphismsMuegerCenterProp :
    ObjectProperty.IsClosedUnderIsomorphisms (muegerCenterProp C) where
  of_iso e hX := @IsTransparent.of_iso C _ _ _ _ _ e hX

variable (C) in
/-- The **Müger center** $\mathcal{Z}_2(\mathcal{C})$ of a braided monoidal category `C`, realized
as the replete full monoidal subcategory spanned by transparent objects. -/
abbrev MuegerCenter := (muegerCenterProp C).FullSubcategory

/-- **Symmetry of the Müger center**: `MuegerCenter C` is a symmetric monoidal category under the
inherited braiding of `C`. -/
instance instSymmetricCategoryMuegerCenter : SymmetricCategory (MuegerCenter C) where
  symmetry X Y := by
    ext
    have hX : IsTransparent X.obj := X.property
    exact IsTransparent.braidedCentralizes X.obj Y.obj

end MuegerCenter

section SymmetricCharacterization

/-- Every object of a symmetric monoidal category is transparent. -/
instance instIsTransparentOfSymmetricCategory
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (X : C) :
    IsTransparent X where
  centralizes_all Y := SymmetricCategory.symmetry X Y

/-- **Symmetry characterization via transparency**: a braided monoidal category `C` admits a
compatible `SymmetricCategory` structure (with the same underlying braiding) if and only if every
object of `C` is transparent. -/
theorem nonempty_symmetricCategory_iff_forall_isTransparent
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [instB : BraidedCategory C] :
    (∃ instS : SymmetricCategory C, instS.toBraidedCategory = instB) ↔
      ∀ X : C, IsTransparent X := by
  refine ⟨fun ⟨instS, hB⟩ X ↦ ?_, fun h ↦ ⟨{ toBraidedCategory := instB, symmetry X Y := ?_ }, rfl⟩⟩
  · subst hB; exact @instIsTransparentOfSymmetricCategory C _ _ instS X
  · exact (h X).centralizes_all Y

/-- Type-level `Nonempty (SymmetricCategory C)` sufficiency: if every object of a braided monoidal
category `C` is transparent, `SymmetricCategory C` is nonempty. -/
theorem nonempty_symmetricCategory_of_forall_isTransparent
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (h : ∀ X : C, IsTransparent X) : Nonempty (SymmetricCategory C) :=
  ⟨{ symmetry X Y := (h X).centralizes_all Y }⟩

end SymmetricCharacterization

/-! ### Reverse-Braided Drinfeld Lift and the Drinfeld Equalizer Theorem -/

namespace Center

noncomputable section ReverseBraided

/-- Two half-braidings on the same underlying object `X : C` are equal if and only if their
underlying isomorphism morphisms agree at every `U : C`. -/
@[ext]
theorem halfBraiding_ext {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}
    {b₁ b₂ : HalfBraiding X} (h : ∀ U : C, (b₁.β U).hom = (b₂.β U).hom) : b₁ = b₂ := by
  cases b₁ with | mk β₁ _ _ =>
  cases b₂ with | mk β₂ _ _ =>
  congr; funext U; exact Iso.ext (h U)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Object-level **reverse-braided Drinfeld lift** sending `X : C` to `⟨X, fun Y ↦ (β_ Y X).symm⟩`
in the Drinfeld center `Center C`. -/
@[simps]
def ofReverseBraidedObj (X : C) : Center C := ⟨X, { β Y := (β_ Y X).symm }⟩

/-- Definitional unfolding of `Center.ofReverseBraidedObj X`. -/
theorem ofReverseBraidedObj_def (X : C) :
    ofReverseBraidedObj X = ⟨X, { β Y := (β_ Y X).symm }⟩ := rfl

variable (C)

/-- The **reverse-braided Drinfeld lift** functor
$\iota_- : \mathcal{C} \to \mathcal{Z}(\mathcal{C})$ sending each object `X` to
`(X, (β_ Y X)⁻¹)` and each morphism `f : X ⟶ Y` to `f`. -/
@[simps]
def ofReverseBraided : C ⥤ Center C where
  obj := ofReverseBraidedObj
  map f := { f := f, comm U := braiding_inv_naturality_left f U }

/-- Object action of `Center.ofReverseBraided C` is `Center.ofReverseBraidedObj`. -/
theorem ofReverseBraided_obj_def (X : C) : (ofReverseBraided C).obj X = ofReverseBraidedObj X := rfl

/-- `Center.ofReverseBraided C` is a section of `Center.forget C`. -/
theorem ofReverseBraided_comp_forget : ofReverseBraided C ⋙ forget C = 𝟭 C := rfl

/-- `Center.ofReverseBraided C` is faithful. -/
instance instFaithfulOfReverseBraided : (ofReverseBraided C).Faithful where
  map_injective h := congrArg Hom.f h

/-- Strong monoidal structure on `Center.ofReverseBraided C`. -/
instance instMonoidalOfReverseBraided : (ofReverseBraided C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom.f := 𝟙 _
          hom.comm U := by
            change 𝟙 (𝟙_ C) ▷ U ≫ (β_ U (𝟙_ C)).inv = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ 𝟙 (𝟙_ C)
            simp
          inv.f := 𝟙 _
          inv.comm U := by
            change 𝟙 (𝟙_ C) ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) = (β_ U (𝟙_ C)).inv ≫ U ◁ 𝟙 (𝟙_ C)
            simp
          hom_inv_id := by ext; exact comp_id (𝟙 (𝟙_ C))
          inv_hom_id := by ext; exact comp_id (𝟙 (𝟙_ C)) }
      μIso X Y :=
        { hom.f := 𝟙 _
          hom.comm U := by
            change 𝟙 (X ⊗ Y) ▷ U ≫ (β_ U (X ⊗ Y)).inv =
              ((α_ X Y U).hom ≫ X ◁ (β_ U Y).inv ≫ (α_ X U Y).inv ≫
                (β_ U X).inv ▷ Y ≫ (α_ U X Y).hom) ≫ U ◁ 𝟙 (X ⊗ Y)
            simp
          inv.f := 𝟙 _
          inv.comm U := by
            change 𝟙 (X ⊗ Y) ▷ U ≫ ((α_ X Y U).hom ≫ X ◁ (β_ U Y).inv ≫ (α_ X U Y).inv ≫
              (β_ U X).inv ▷ Y ≫ (α_ U X Y).hom) = (β_ U (X ⊗ Y)).inv ≫ U ◁ 𝟙 (X ⊗ Y)
            simp
          hom_inv_id := by ext; exact comp_id (𝟙 (X ⊗ Y))
          inv_hom_id := by ext; exact comp_id (𝟙 (X ⊗ Y)) }
      μIso_hom_natural_left f Z := by ext; exact (comp_id (f ▷ Z)).trans (id_comp (f ▷ Z)).symm
      μIso_hom_natural_right X f := by ext; exact (comp_id (X ◁ f)).trans (id_comp (X ◁ f)).symm
      associativity X Y Z := by
        ext
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z)); simp
      left_unitality X := by
        ext; change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom; simp
      right_unitality X := by
        ext; change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom; simp }

/-- The lax monoidal unit `ε (ofReverseBraided C)` has underlying morphism `𝟙 (𝟙_ C)`. -/
@[simp, grind =] theorem ofReverseBraided_ε_f : (ε (ofReverseBraided C)).f = 𝟙 (𝟙_ C) := rfl

/-- The oplax monoidal counit `η (ofReverseBraided C)` has underlying morphism `𝟙 (𝟙_ C)`. -/
@[simp, grind =] theorem ofReverseBraided_η_f : (η (ofReverseBraided C)).f = 𝟙 (𝟙_ C) := rfl

variable {C}

/-- The lax monoidal multiplication `μ (ofReverseBraided C) X Y` has underlying morphism
`𝟙 (X ⊗ Y)`. -/
@[simp, grind =] theorem ofReverseBraided_μ_f (X Y : C) :
    (μ (ofReverseBraided C) X Y).f = 𝟙 (X ⊗ Y) := rfl

/-- The oplax monoidal comultiplication `δ (ofReverseBraided C) X Y` has underlying morphism
`𝟙 (X ⊗ Y)`. -/
@[simp, grind =] theorem ofReverseBraided_δ_f (X Y : C) :
    (δ (ofReverseBraided C) X Y).f = 𝟙 (X ⊗ Y) := rfl

end ReverseBraided

end Center

/-- **Drinfeld-lift equalizer theorem**: an object `X : C` of a braided monoidal category is
transparent if and only if its forward and reverse Drinfeld-center lifts agree in `Center C`, i.e.,
`(Center.ofBraided C).obj X = (Center.ofReverseBraided C).obj X`. -/
theorem isTransparent_iff_ofBraided_eq_ofReverseBraided
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (X : C) :
    IsTransparent X ↔ (Center.ofBraided C).obj X = (Center.ofReverseBraided C).obj X := by
  rw [isTransparent_iff]
  simp only [BraidedCategory.braidedCentralizes_iff_braiding_eq_inv]
  refine ⟨fun h ↦ Sigma.ext rfl (heq_of_eq (Center.halfBraiding_ext h)), fun h Y ↦ ?_⟩
  have h2 : ((Center.ofBraided C).obj X).2 = ((Center.ofReverseBraided C).obj X).2 :=
    eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (fun b : HalfBraiding X ↦ (b.β Y).hom) h2

/-! ### Separation Witnesses in $\mathcal{Z}(\mathbf{Set}^{\mathbb{Z}/2\mathbb{Z}})$ -/

namespace Center

noncomputable section Separation

private abbrev G2 := Multiplicative (ZMod 2)

private lemma zmodTwo_gen_ρ_comm (Z : Action (Type 0) (Multiplicative (ZMod 2)))
    (g : Multiplicative (ZMod 2)) (z : Z.V) :
    Z.ρ (Multiplicative.ofAdd (1 : ZMod 2)) (Z.ρ g z) =
      Z.ρ g (Z.ρ (Multiplicative.ofAdd (1 : ZMod 2)) z) := by
  have hcomm : g * Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (1 : ZMod 2) * g :=
    mul_comm _ _
  simp only [← ConcreteCategory.comp_apply, ← End.mul_asHom, ← map_mul, hcomm]

private lemma zmodTwo_gen_ρ_involution (Z : Action (Type 0) (Multiplicative (ZMod 2))) (z : Z.V) :
    Z.ρ (Multiplicative.ofAdd (1 : ZMod 2)) (Z.ρ (Multiplicative.ofAdd (1 : ZMod 2)) z) = z := by
  have hgen : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := rfl
  change ((Z.ρ (Multiplicative.ofAdd (1 : ZMod 2)) *
    Z.ρ (Multiplicative.ofAdd (1 : ZMod 2))) : End Z.V) z = z
  rw [← map_mul, hgen, map_one]; rfl

/-- Object of `Center (Action (Type 0) (Multiplicative (ZMod 2)))` with trivial singleton carrier
`PUnit` and non-identity half-braiding `((), z) ↦ (τ • z, ())` where `τ` is the generator of
`Multiplicative (ZMod 2)`. -/
def twistedUnitCenterObj : Center (Action (Type 0) (Multiplicative (ZMod 2))) :=
  ⟨Action.trivial (Multiplicative (ZMod 2)) PUnit,
    { β Z :=
        { hom.hom := ↾fun p : PUnit × Z.V ↦
            (Z.ρ (Multiplicative.ofAdd (1 : ZMod 2)) p.2, PUnit.unit)
          hom.comm g := by ext ⟨_, z⟩; exact Prod.ext (zmodTwo_gen_ρ_comm Z g z) rfl
          inv.hom := ↾fun p : Z.V × PUnit ↦
            (PUnit.unit, Z.ρ (Multiplicative.ofAdd (1 : ZMod 2)) p.1)
          inv.comm g := by ext ⟨z, _⟩; exact Prod.ext rfl (zmodTwo_gen_ρ_comm Z g z)
          hom_inv_id := by ext ⟨_, z⟩; exact Prod.ext (PUnit.ext _ _) (zmodTwo_gen_ρ_involution Z z)
          inv_hom_id := by
            ext ⟨z, _⟩; exact Prod.ext (zmodTwo_gen_ρ_involution Z z) (PUnit.ext _ _) }
      monoidal _ _ := by ext ⟨_, _, _⟩; rfl
      naturality f := by
        ext ⟨_, u⟩
        exact Prod.ext (congr($(f.comm (Multiplicative.ofAdd (1 : ZMod 2))) u)).symm rfl }⟩

/-- The underlying `Action` object of `twistedUnitCenterObj` is the trivial singleton `PUnit`. -/
@[simp] theorem twistedUnitCenterObj_fst :
    twistedUnitCenterObj.1 = Action.trivial (Multiplicative (ZMod 2)) PUnit := rfl

/-- Object of `Center (Action (Type 0) (Multiplicative (ZMod 2)))` obtained by lifting the left
regular `Multiplicative (ZMod 2)`-set via the standard Cartesian swap half-braiding
`Center.ofBraided`. -/
def regularSwapCenterObj : Center (Action (Type 0) (Multiplicative (ZMod 2))) :=
  (ofBraided (Action (Type 0) (Multiplicative (ZMod 2)))).obj
    (Action.leftRegular (Multiplicative (ZMod 2)))

/-- Definitional unfolding of `regularSwapCenterObj`. -/
theorem regularSwapCenterObj_def : regularSwapCenterObj =
    (ofBraided (Action (Type 0) (Multiplicative (ZMod 2)))).obj
      (Action.leftRegular (Multiplicative (ZMod 2))) := rfl

/-- The underlying `Action` object of `regularSwapCenterObj` is `Action.leftRegular`. -/
@[simp] theorem regularSwapCenterObj_fst :
    regularSwapCenterObj.1 = Action.leftRegular (Multiplicative (ZMod 2)) := rfl

/-- Negative centralization witness: `twistedUnitCenterObj` does not braided-centralize
`regularSwapCenterObj` in `Center (Action (Type 0) (Multiplicative (ZMod 2)))`. -/
theorem not_braidedCentralizes_twistedUnitCenterObj_regularSwapCenterObj :
    ¬ BraidedCategory.BraidedCentralizes twistedUnitCenterObj regularSwapCenterObj := by
  intro h
  have hf := congrArg
    (fun m : twistedUnitCenterObj ⊗ regularSwapCenterObj ⟶
        twistedUnitCenterObj ⊗ regularSwapCenterObj ↦
      _root_.Prod.snd ((Action.Hom.hom (Hom.f m)) (PUnit.unit, (1 : G2)))) h
  change Multiplicative.ofAdd (1 : ZMod 2) * (1 : G2) = (1 : G2) at hf
  rw [mul_one] at hf
  exact one_ne_zero (Multiplicative.ofAdd.injective hf)

/-- Negative transparency witness: `twistedUnitCenterObj` is not transparent in
`Center (Action (Type 0) (Multiplicative (ZMod 2)))`. -/
theorem not_isTransparent_twistedUnitCenterObj : ¬ IsTransparent twistedUnitCenterObj :=
  fun h ↦ not_braidedCentralizes_twistedUnitCenterObj_regularSwapCenterObj
    (h.centralizes_all regularSwapCenterObj)

/-- The Drinfeld center `Center (Action (Type 0) (Multiplicative (ZMod 2)))` admits no compatible
`SymmetricCategory` structure extending its Drinfeld braiding. -/
theorem isEmpty_symmetricCategory_center_action_zmodTwo :
    IsEmpty { instS : SymmetricCategory (Center (Action (Type 0) (Multiplicative (ZMod 2)))) //
      instS.toBraidedCategory = Center.braidedCategoryCenter } :=
  ⟨fun ⟨instS, hB⟩ ↦ not_isTransparent_twistedUnitCenterObj
    ((nonempty_symmetricCategory_iff_forall_isTransparent.mp ⟨instS, hB⟩) twistedUnitCenterObj)⟩

/-- Existential negation form of `isEmpty_symmetricCategory_center_action_zmodTwo`. -/
theorem not_exists_symmetricCategory_center_action_zmodTwo :
    ¬ ∃ instS : SymmetricCategory (Center (Action (Type 0) (Multiplicative (ZMod 2)))),
        instS.toBraidedCategory = Center.braidedCategoryCenter :=
  fun ⟨instS, hB⟩ ↦ isEmpty_symmetricCategory_center_action_zmodTwo.false ⟨instS, hB⟩

/-- Object of `Center (Action (Type 0) (Multiplicative (ZMod 2)))` obtained by lifting the
two-element trivial `Multiplicative (ZMod 2)`-set `Bool` via the Cartesian swap half-braiding
`Center.ofBraided`. -/
def boolSwapCenterObj : Center (Action (Type 0) (Multiplicative (ZMod 2))) :=
  (ofBraided (Action (Type 0) (Multiplicative (ZMod 2)))).obj
    (Action.trivial (Multiplicative (ZMod 2)) Bool)

/-- Definitional unfolding of `boolSwapCenterObj`. -/
theorem boolSwapCenterObj_def : boolSwapCenterObj =
    (ofBraided (Action (Type 0) (Multiplicative (ZMod 2)))).obj
      (Action.trivial (Multiplicative (ZMod 2)) Bool) := rfl

/-- The underlying `Action` object of `boolSwapCenterObj` is the trivial two-element `Bool`. -/
@[simp] theorem boolSwapCenterObj_fst :
    boolSwapCenterObj.1 = Action.trivial (Multiplicative (ZMod 2)) Bool := rfl

/-- `[Nontrivial]` witness on the endomorphism monoid of `boolSwapCenterObj`, witnessed by the
identity and boolean negation. -/
scoped instance instNontrivialEndBoolSwapCenterObj : Nontrivial (End boolSwapCenterObj) := by
  refine ⟨1, .of ((ofBraided (Action (Type 0) G2)).map
    { hom := ↾Bool.not, comm := fun _ ↦ rfl }), fun h ↦ ?_⟩
  have hb : (true : Bool) = false :=
    congrArg (fun e : End boolSwapCenterObj ↦ (Action.Hom.hom (Hom.f e.asHom)) true) h
  exact Bool.noConfusion hb

/-- Positive non-unit transparency witness: `boolSwapCenterObj` is transparent in
`Center (Action (Type 0) (Multiplicative (ZMod 2)))`. -/
theorem isTransparent_boolSwapCenterObj : IsTransparent boolSwapCenterObj where
  centralizes_all Y := by
    ext ⟨b, y⟩
    have hunit :
        (Y.2.β (𝟙_ (Action (Type 0) G2))).hom.hom (y, PUnit.unit) = (PUnit.unit, y) := by
      rw [HalfBraiding.β_tensorUnit_hom]; rfl
    let cb : 𝟙_ (Action (Type 0) G2) ⟶ Action.trivial G2 Bool :=
      { hom := ↾fun _ : PUnit ↦ b, comm _ := rfl }
    have h := congr($(Y.2.naturality cb).hom (y, PUnit.unit))
    change (Y.2.β (Action.trivial G2 Bool)).hom.hom (y, b) =
      (cb ▷ Y.1).hom ((Y.2.β (𝟙_ (Action (Type 0) G2))).hom.hom (y, PUnit.unit)) at h
    rw [hunit] at h
    exact h

/-- `IsTransparent` typeclass instance on `Center.boolSwapCenterObj`. -/
scoped instance instIsTransparentBoolSwapCenterObj : IsTransparent boolSwapCenterObj :=
  isTransparent_boolSwapCenterObj

/-- `boolSwapCenterObj` is not isomorphic to the tensor unit of
`Center (Action (Type 0) (Multiplicative (ZMod 2)))`. -/
theorem isEmpty_boolSwapCenterObj_iso_tensorUnit :
    IsEmpty (boolSwapCenterObj ≅ 𝟙_ (Center (Action (Type 0) (Multiplicative (ZMod 2))))) := by
  refine ⟨fun e ↦ ?_⟩
  have hbij : Function.LeftInverse (Action.Hom.hom (Hom.f e.inv))
      (Action.Hom.hom (Hom.f e.hom)) := fun x ↦
    congr($(Action.hom_inv_hom ((Center.forget _).mapIso e)) x)
  have heq : (Action.Hom.hom (Hom.f e.hom) true : PUnit) =
      (Action.Hom.hom (Hom.f e.hom) false : PUnit) := PUnit.ext _ _
  have htf : true = false := by rw [← hbij true, heq, hbij false]
  exact Bool.noConfusion htf

end Separation

end Center

end CategoryTheory
