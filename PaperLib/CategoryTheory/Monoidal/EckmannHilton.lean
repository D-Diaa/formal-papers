/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

/-!
# The Eckmann–Hilton Theorem for Braided Monoidal Categories

In a braided monoidal category `C`, two internal monoid structures `m₁, m₂ : MonObj X` on the same
object `X : C` satisfying the middle-four interchange law
`(m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul = tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul`
must coincide (`m₁.one = m₂.one`, `m₁.mul = m₂.mul`, `m₁ = m₂`) and are braided-commutative
(`IsCommMonObj X`). Consequently, internal monoid objects in `Mon C` collapse to commutative
monoid objects in `C`, yielding an explicit categorical equivalence `Mon (Mon C) ≌ CommMon C`
(and, when `C` is symmetric, `CommMon (Mon C) ≌ CommMon C`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `CategoryTheory.Mon.monMonEquivCommMon`: the categorical equivalence
  `Mon (Mon C) ≌ CommMon C` in a braided monoidal category `C`.
* `CategoryTheory.CommMon.commMonMonEquivCommMon`: the categorical equivalence
  `CommMon (Mon C) ≌ CommMon C` in a symmetric monoidal category `C`.
* `CategoryTheory.Mon.intMonMonObj`: a nontrivial object of `Mon (Mon (Type u₁))` built on
  `ULift.{u₁} (Multiplicative ℤ)`.
* `CategoryTheory.MonObj.freeBoolMul`, `CategoryTheory.MonObj.freeBoolOppMul`: standard and
  opposite monoid object structures on `FreeMonoid Bool` in `Type 0`.

## Main results

* `CategoryTheory.MonObj.eckmannHilton_one_eq`, `CategoryTheory.MonObj.eckmannHilton_mul_eq`,
  `CategoryTheory.MonObj.eckmannHilton_eq`, `CategoryTheory.MonObj.eckmannHilton_mul_comm`,
  `CategoryTheory.MonObj.eckmannHilton_isCommMonObj`: the categorical Eckmann–Hilton theorem in
  a braided monoidal category.
* `CategoryTheory.Mon.isCommMonObj_of_monObj`, `CategoryTheory.Mon.monObj_eq_underlying`,
  `CategoryTheory.Mon.isCommMonObj_in_mon`: collapse of internal monoid structures in `Mon C`
  to commutative monoid objects in `C`.
* `CategoryTheory.Mon.nontrivial_intMonMonObj`,
  `CategoryTheory.Mon.exists_ne_id_end_intMonMonObj`,
  `CategoryTheory.Mon.intMonMonObj_collapse`: positive witness properties for `intMonMonObj`.
* `CategoryTheory.MonObj.freeBoolMul_ne_freeBoolOppMul`,
  `CategoryTheory.MonObj.not_isCommMonObj_freeBoolMul`,
  `CategoryTheory.MonObj.not_isCommMonObj_freeBoolOppMul`,
  `CategoryTheory.MonObj.not_interchange_freeBoolMul`,
  `CategoryTheory.Mon.isEmpty_monObj_freeBool`: non-commutative separation witnesses on
  `FreeMonoid Bool`.

## References

* B. Eckmann and P. J. Hilton, *Group-like structures in general categories. I. Multiplications and
  comultiplications*, Mathematische Annalen 145 (1962), 227–255, doi:10.1007/BF01451367.
* A. Joyal and R. Street, *Braided tensor categories*, Advances in Mathematics 102 (1993), 20–78,
  doi:10.1006/aima.1993.1055.
* S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  doi:10.1007/978-1-4612-9839-7.
* M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, AMS, 2010,
  doi:10.1090/crmm/029.

## Tags

eckmann-hilton, braided monoidal category, monoid object, commutative monoid
-/

public section

universe v₁ u₁

namespace CategoryTheory

open MonoidalCategory BraidedCategory
open scoped MonObj

section EckmannHilton

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory.{v₁} C]

namespace MonObj

private lemma tensorμ_unit_unit_unit_unit :
    tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) = 𝟙 _ := by
  dsimp only [tensorμ]
  simp only [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, whiskerLeft_id,
    id_whiskerRight]
  monoidal

private lemma tensorμ_unit_inner_comp_unitor (X : C) :
    tensorμ X (𝟙_ C) (𝟙_ C) X ≫ ((ρ_ X).hom ⊗ₘ (λ_ X).hom) = (ρ_ X).hom ⊗ₘ (λ_ X).hom := by
  dsimp only [tensorμ]
  simp only [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, whiskerLeft_id,
    id_whiskerRight]
  rw [tensorHom_def]
  monoidal

private lemma tensorμ_unit_outer_comp_unitor (X : C) :
    tensorμ (𝟙_ C) X X (𝟙_ C) ≫ ((λ_ X).hom ⊗ₘ (ρ_ X).hom) =
      ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X X).hom := by
  dsimp only [tensorμ]
  simp only [Category.assoc]
  rw [tensorHom_def, Category.assoc]
  slice_lhs 5 6 => rw [← leftUnitor_tensor_hom]
  slice_lhs 4 5 => rw [leftUnitor_naturality]
  slice_lhs 5 6 => rw [← rightUnitor_tensor_hom]
  slice_lhs 3 5 => rw [leftUnitor_naturality_assoc, rightUnitor_naturality]
  have h4 : (α_ (𝟙_ C) X (X ⊗ 𝟙_ C)).hom ≫ (𝟙_ C ◁ (α_ X X (𝟙_ C)).inv) ≫
      (λ_ ((X ⊗ X) ⊗ 𝟙_ C)).hom ≫ (ρ_ (X ⊗ X)).hom =
      (λ_ X).hom ▷ (X ⊗ 𝟙_ C) ≫ X ◁ (ρ_ X).hom := by monoidal
  simp only [← Category.assoc] at h4 ⊢
  rw [h4]

omit [BraidedCategory.{v₁} C] in
private lemma one_mul_hom_of (X : C) (m : MonObj X) {Z : C} (f : Z ⟶ X) :
    (m.one ⊗ₘ f) ≫ m.mul = (λ_ Z).hom ≫ f :=
  @MonObj.one_mul_hom C _ _ X m Z f

omit [BraidedCategory.{v₁} C] in
private lemma mul_one_hom_of (X : C) (m : MonObj X) {Z : C} (f : Z ⟶ X) :
    (f ⊗ₘ m.one) ≫ m.mul = (ρ_ Z).hom ≫ f :=
  @MonObj.mul_one_hom C _ _ X m Z f

omit [BraidedCategory.{v₁} C] in
private lemma one_tensor_id_mul_of (X : C) (m : MonObj X) :
    (m.one ⊗ₘ 𝟙 X) ≫ m.mul = (λ_ X).hom := by
  simpa only [Category.comp_id] using one_mul_hom_of X m (𝟙 X)

omit [BraidedCategory.{v₁} C] in
private lemma id_tensor_one_mul_of (X : C) (m : MonObj X) :
    (𝟙 X ⊗ₘ m.one) ≫ m.mul = (ρ_ X).hom := by
  simpa only [Category.comp_id] using mul_one_hom_of X m (𝟙 X)

/-- **Eckmann–Hilton unit coincidence**: if two monoid structures `m₁, m₂` on `X : C` satisfy
the middle-four interchange law in a braided monoidal category, then their unit morphisms
coincide (`m₁.one = m₂.one`). -/
theorem eckmannHilton_one_eq {X : C} {m₁ m₂ : MonObj X}
    (h_inter : (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul =
      tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul) :
    m₁.one = m₂.one := by
  have h := congrArg (((m₁.one ⊗ₘ m₂.one) ⊗ₘ (m₂.one ⊗ₘ m₁.one)) ≫ ·) h_inter
  have hl : ((m₁.one ⊗ₘ m₂.one) ⊗ₘ (m₂.one ⊗ₘ m₁.one)) ≫ (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul =
      (((ρ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom) ≫ m₁.one := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, mul_one_hom_of X m₂ m₁.one,
      one_mul_hom_of X m₂ m₁.one, ← tensorHom_comp_tensorHom_assoc,
      one_mul_hom_of X m₁ m₁.one, unitors_equal, Category.assoc]
  have hr : ((m₁.one ⊗ₘ m₂.one) ⊗ₘ (m₂.one ⊗ₘ m₁.one)) ≫
      tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul =
      (((ρ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom) ≫ m₂.one := by
    rw [tensorμ_natural_assoc, tensorμ_unit_unit_unit_unit, Category.id_comp,
      ← Category.assoc ((m₁.one ⊗ₘ m₂.one) ⊗ₘ (m₂.one ⊗ₘ m₁.one)), tensorHom_comp_tensorHom,
      one_mul_hom_of X m₁ m₂.one, mul_one_hom_of X m₁ m₂.one, ← tensorHom_comp_tensorHom_assoc,
      one_mul_hom_of X m₂ m₂.one, unitors_equal, Category.assoc]
  rw [hl, hr] at h
  exact (cancel_epi (((ρ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom)).1 h

/-- **Eckmann–Hilton multiplication coincidence**: if two monoid structures `m₁, m₂` on `X : C`
satisfy the middle-four interchange law in a braided monoidal category, then their multiplication
morphisms coincide (`m₁.mul = m₂.mul`). -/
theorem eckmannHilton_mul_eq {X : C} {m₁ m₂ : MonObj X}
    (h_inter : (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul =
      tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul) :
    m₁.mul = m₂.mul := by
  have h_one : m₁.one = m₂.one := eckmannHilton_one_eq h_inter
  have h := congrArg (((𝟙 X ⊗ₘ m₂.one) ⊗ₘ (m₂.one ⊗ₘ 𝟙 X)) ≫ ·) h_inter
  have hl : ((𝟙 X ⊗ₘ m₂.one) ⊗ₘ (m₂.one ⊗ₘ 𝟙 X)) ≫ (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul =
      ((ρ_ X).hom ⊗ₘ (λ_ X).hom) ≫ m₁.mul := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, id_tensor_one_mul_of X m₂,
      one_tensor_id_mul_of X m₂]
  have hr : ((𝟙 X ⊗ₘ m₂.one) ⊗ₘ (m₂.one ⊗ₘ 𝟙 X)) ≫
      tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul =
      ((ρ_ X).hom ⊗ₘ (λ_ X).hom) ≫ m₂.mul := by
    rw [tensorμ_natural_assoc, ← Category.assoc ((𝟙 X ⊗ₘ m₂.one) ⊗ₘ (m₂.one ⊗ₘ 𝟙 X)),
      tensorHom_comp_tensorHom, ← h_one, id_tensor_one_mul_of X m₁, one_tensor_id_mul_of X m₁,
      ← Category.assoc, tensorμ_unit_inner_comp_unitor]
  rw [hl, hr] at h
  exact (cancel_epi ((ρ_ X).hom ⊗ₘ (λ_ X).hom)).1 h

/-- **Eckmann–Hilton structure equality**: if two monoid structures `m₁, m₂` on `X : C` satisfy
the middle-four interchange law in a braided monoidal category, then `m₁ = m₂`. -/
theorem eckmannHilton_eq {X : C} {m₁ m₂ : MonObj X}
    (h_inter : (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul =
      tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul) :
    m₁ = m₂ :=
  MonObj.ext m₁ m₂ (eckmannHilton_mul_eq h_inter)

/-- **Eckmann–Hilton commutativity**: if two monoid structures `m₁, m₂` on `X : C` satisfy the
middle-four interchange law in a braided monoidal category, then `m₁.mul` is braided-commutative:
`(β_ X X).hom ≫ m₁.mul = m₁.mul`. -/
theorem eckmannHilton_mul_comm {X : C} {m₁ m₂ : MonObj X}
    (h_inter : (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul =
      tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul) :
    (β_ X X).hom ≫ m₁.mul = m₁.mul := by
  have h_one : m₁.one = m₂.one := eckmannHilton_one_eq h_inter
  have h_mul : m₁.mul = m₂.mul := eckmannHilton_mul_eq h_inter
  have h := congrArg (((m₂.one ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ m₂.one)) ≫ ·) h_inter
  have hl : ((m₂.one ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ m₂.one)) ≫ (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul =
      ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ m₁.mul := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, one_tensor_id_mul_of X m₂,
      id_tensor_one_mul_of X m₂]
  have hr : ((m₂.one ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ m₂.one)) ≫
      tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul =
      ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X X).hom ≫ m₁.mul := by
    rw [tensorμ_natural_assoc, ← Category.assoc ((m₂.one ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ m₂.one)),
      tensorHom_comp_tensorHom, ← h_one, one_tensor_id_mul_of X m₁, id_tensor_one_mul_of X m₁,
      ← Category.assoc, tensorμ_unit_outer_comp_unitor, Category.assoc, h_mul]
  rw [hl, hr] at h
  exact (cancel_epi ((λ_ X).hom ⊗ₘ (ρ_ X).hom)).1 h.symm

/-- **Eckmann–Hilton `IsCommMonObj` instance theorem**: if two monoid structures `m₁, m₂` on
`X : C` satisfy the middle-four interchange law in a braided monoidal category, then `m₁` equips
`X` with `IsCommMonObj`. -/
theorem eckmannHilton_isCommMonObj {X : C} {m₁ m₂ : MonObj X}
    (h_inter : (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul =
      tensorμ X X X X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul) :
    @IsCommMonObj C _ _ _ X m₁ :=
  @IsCommMonObj.mk C _ _ _ X m₁ (eckmannHilton_mul_comm h_inter)

end MonObj

namespace Mon

@[instance_reducible]
private def monObjToUnderlying (M : Mon C) (h : MonObj M) : MonObj M.X where
  one := h.one.hom
  mul := h.mul.hom
  one_mul := by
    have hm := congrArg Mon.Hom.hom h.one_mul
    rwa [Mon.comp_hom', Mon.whiskerLeft_hom, Mon.leftUnitor_hom_hom] at hm
  mul_one := by
    have hm := congrArg Mon.Hom.hom h.mul_one
    rwa [Mon.comp_hom', Mon.whiskerRight_hom, Mon.rightUnitor_hom_hom] at hm
  mul_assoc := by
    have hm := congrArg Mon.Hom.hom h.mul_assoc
    simpa only [Mon.comp_hom', Mon.whiskerLeft_hom, Mon.whiskerRight_hom,
      Mon.associator_hom_hom] using hm

private lemma monObj_interchange (M : Mon C) (h : MonObj M) :
    let m₁ := M.mon
    let m₂ := monObjToUnderlying M h
    (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul = tensorμ M.X M.X M.X M.X ≫ (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul := by
  have hm := IsMonHom.mul_hom h.mul.hom
  rw [Mon.tensorObj_mul, Category.assoc] at hm
  exact hm.symm

/-- Any internal monoid object `M` in `Mon C` has a commutative underlying monoid `M.X` in `C`. -/
theorem isCommMonObj_of_monObj (M : Mon C) [h : MonObj M] : IsCommMonObj M.X :=
  MonObj.eckmannHilton_isCommMonObj (monObj_interchange M h)

/-- Any internal monoid structure `h : MonObj M` on `M : Mon C` agrees on unit and multiplication
with the underlying monoid structure `M.mon`. -/
theorem monObj_eq_underlying (M : Mon C) [h : MonObj M] :
    h.one.hom = η[M.X] ∧ h.mul.hom = μ[M.X] := by
  have hinter := monObj_interchange M h
  exact ⟨(MonObj.eckmannHilton_one_eq hinter).symm, (MonObj.eckmannHilton_mul_eq hinter).symm⟩

@[instance_reducible]
private def commMonToMonObj (A : CommMon C) : MonObj A.toMon where
  one := Mon.Hom.mk' η[A.X] (Category.id_comp _)
    (by change (λ_ (𝟙_ C)).hom ≫ η[A.X] = (η[A.X] ⊗ₘ η[A.X]) ≫ μ[A.X]; rw [MonObj.one_mul_hom])
  mul := Mon.Hom.mk' μ[A.X]
    (by change ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])) ≫ μ[A.X] = η[A.X]
        rw [Category.assoc, MonObj.one_mul_hom, Iso.inv_hom_id_assoc])
    (by change (tensorμ A.X A.X A.X A.X ≫ (μ[A.X] ⊗ₘ μ[A.X])) ≫ μ[A.X] =
          (μ[A.X] ⊗ₘ μ[A.X]) ≫ μ[A.X]
        rw [Category.assoc, MonObj.mul_mul_mul_comm])
  one_mul := by ext; exact MonObj.one_mul A.X
  mul_one := by ext; exact MonObj.mul_one A.X
  mul_assoc := by ext; exact MonObj.mul_assoc A.X

private def monMonToCommMonFunctor : Mon (Mon C) ⥤ CommMon C where
  obj A := { X := A.X.X, mon := A.X.mon, comm := isCommMonObj_of_monObj A.X }
  map f := CommMon.homMk f.hom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def commMonToMonMonFunctor : CommMon C ⥤ Mon (Mon C) where
  obj A := { X := A.toMon, mon := commMonToMonObj A }
  map {A B} f :=
    { hom := f.hom
      isMonHom_hom :=
        @IsMonHom.mk (Mon C) _ _ _ _ (commMonToMonObj A) (commMonToMonObj B) f.hom
          (by ext; exact IsMonHom.one_hom f.hom.hom)
          (by ext; exact IsMonHom.mul_hom f.hom.hom) }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def monMonUnitIso :
    𝟭 (Mon (Mon C)) ≅ monMonToCommMonFunctor ⋙ commMonToMonMonFunctor :=
  NatIso.ofComponents
    (fun A ↦
      let h := monObj_eq_underlying A.X
      @Mon.mkIso (Mon C) _ _ A
        (commMonToMonMonFunctor.obj (monMonToCommMonFunctor.obj A)) (Iso.refl A.X)
        (by ext; change A.mon.one.hom ≫ 𝟙 A.X.X = η[A.X.X]; simp [h.1])
        (by ext; change A.mon.mul.hom ≫ 𝟙 A.X.X = (𝟙 A.X.X ⊗ₘ 𝟙 A.X.X) ≫ μ[A.X.X]; simp [h.2]))
    (fun {X Y} f ↦ by ext; change f.hom.hom ≫ 𝟙 Y.X.X = 𝟙 X.X.X ≫ f.hom.hom; simp)

private def monMonCounitIso :
    commMonToMonMonFunctor ⋙ monMonToCommMonFunctor ≅ 𝟭 (CommMon C) :=
  NatIso.ofComponents
    (fun A ↦
      { hom := CommMon.homMk (𝟙 A.toMon)
        inv := CommMon.homMk (𝟙 A.toMon)
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun {X Y} f ↦ by
      ext; exact (Category.comp_id f.hom.hom).trans (Category.id_comp f.hom.hom).symm)

variable (C) in
/-- **Eckmann–Hilton categorical collapse**: in any braided monoidal category `C`, the category
`Mon (Mon C)` of internal monoids in `Mon C` is equivalent to `CommMon C`. -/
def monMonEquivCommMon : Mon (Mon C) ≌ CommMon C where
  functor := monMonToCommMonFunctor
  inverse := commMonToMonMonFunctor
  unitIso := monMonUnitIso
  counitIso := monMonCounitIso
  functor_unitIso_comp A := by ext; exact Category.id_comp _

/-- The underlying object in `C` of `(monMonEquivCommMon C).functor.obj A` is `A.X.X`. -/
@[simp]
theorem monMonEquivCommMon_functor_obj_X (A : Mon (Mon C)) :
    ((monMonEquivCommMon C).functor.obj A).X = A.X.X := by rfl

/-- The underlying monoid object in `C` of `(monMonEquivCommMon C).functor.obj A` is `A.X`. -/
@[simp]
theorem monMonEquivCommMon_functor_obj_toMon (A : Mon (Mon C)) :
    ((monMonEquivCommMon C).functor.obj A).toMon = A.X := by rfl

/-- On morphisms, `(monMonEquivCommMon C).functor.map f` has underlying `Mon C` morphism
conjugating `f.hom` by `eqToHom`. -/
@[simp]
theorem monMonEquivCommMon_functor_map_hom {A B : Mon (Mon C)} (f : A ⟶ B) :
    ((monMonEquivCommMon C).functor.map f).hom =
      eqToHom (monMonEquivCommMon_functor_obj_toMon A) ≫ f.hom ≫
        eqToHom (monMonEquivCommMon_functor_obj_toMon B).symm := by
  change f.hom = 𝟙 A.X ≫ f.hom ≫ 𝟙 B.X
  simp

/-- On morphisms, `(monMonEquivCommMon C).functor.map f` has underlying `C` morphism conjugating
`f.hom.hom` by `eqToHom`. -/
theorem monMonEquivCommMon_functor_map_hom_hom {A B : Mon (Mon C)} (f : A ⟶ B) :
    ((monMonEquivCommMon C).functor.map f).hom.hom =
      eqToHom (monMonEquivCommMon_functor_obj_X A) ≫ f.hom.hom ≫
        eqToHom (monMonEquivCommMon_functor_obj_X B).symm := by
  change f.hom.hom = 𝟙 A.X.X ≫ f.hom.hom ≫ 𝟙 B.X.X
  simp

/-- The underlying `Mon C` object of `(monMonEquivCommMon C).inverse.obj A` is `A.toMon`. -/
@[simp]
theorem monMonEquivCommMon_inverse_obj_X (A : CommMon C) :
    ((monMonEquivCommMon C).inverse.obj A).X = A.toMon := by rfl

/-- The underlying `C` object of `(monMonEquivCommMon C).inverse.obj A` is `A.X`. -/
theorem monMonEquivCommMon_inverse_obj_X_X (A : CommMon C) :
    ((monMonEquivCommMon C).inverse.obj A).X.X = A.X := by rfl

/-- On morphisms, `(monMonEquivCommMon C).inverse.map f` has underlying `Mon C` morphism
conjugating `f.hom` by `eqToHom`. -/
@[simp]
theorem monMonEquivCommMon_inverse_map_hom {A B : CommMon C} (f : A ⟶ B) :
    ((monMonEquivCommMon C).inverse.map f).hom =
      eqToHom (monMonEquivCommMon_inverse_obj_X A) ≫ f.hom ≫
        eqToHom (monMonEquivCommMon_inverse_obj_X B).symm := by
  change f.hom = 𝟙 A.toMon ≫ f.hom ≫ 𝟙 B.toMon
  simp

/-- On morphisms, `(monMonEquivCommMon C).inverse.map f` has underlying `C` morphism conjugating
`f.hom.hom` by `eqToHom`. -/
theorem monMonEquivCommMon_inverse_map_hom_hom {A B : CommMon C} (f : A ⟶ B) :
    ((monMonEquivCommMon C).inverse.map f).hom.hom =
      eqToHom (monMonEquivCommMon_inverse_obj_X_X A) ≫ f.hom.hom ≫
        eqToHom (monMonEquivCommMon_inverse_obj_X_X B).symm := by
  change f.hom.hom = 𝟙 A.toMon.X ≫ f.hom.hom ≫ 𝟙 B.toMon.X
  simp

/-- The unit isomorphism `(monMonEquivCommMon C).unitIso.hom.app A` has underlying `Mon C`
morphism `eqToHom`. -/
@[simp]
theorem monMonEquivCommMon_unitIso_hom_app_hom (A : Mon (Mon C)) :
    ((monMonEquivCommMon C).unitIso.hom.app A).hom =
      eqToHom ((monMonEquivCommMon_inverse_obj_X ((monMonEquivCommMon C).functor.obj A)).trans
        (monMonEquivCommMon_functor_obj_toMon A)).symm := by
  exact (eqToHom_refl A.X rfl).symm

/-- The inverse unit isomorphism `(monMonEquivCommMon C).unitIso.inv.app A` has underlying `Mon C`
morphism `eqToHom`. -/
@[simp]
theorem monMonEquivCommMon_unitIso_inv_app_hom (A : Mon (Mon C)) :
    ((monMonEquivCommMon C).unitIso.inv.app A).hom =
      eqToHom ((monMonEquivCommMon_inverse_obj_X ((monMonEquivCommMon C).functor.obj A)).trans
        (monMonEquivCommMon_functor_obj_toMon A)) := by
  exact (eqToHom_refl A.X rfl).symm

/-- The counit isomorphism `(monMonEquivCommMon C).counitIso.hom.app A` has underlying `Mon C`
morphism `eqToHom`. -/
@[simp]
theorem monMonEquivCommMon_counitIso_hom_app_hom (A : CommMon C) :
    ((monMonEquivCommMon C).counitIso.hom.app A).hom =
      eqToHom ((monMonEquivCommMon_functor_obj_toMon ((monMonEquivCommMon C).inverse.obj A)).trans
        (monMonEquivCommMon_inverse_obj_X A)) := by
  exact (eqToHom_refl A.toMon rfl).symm

/-- The inverse counit isomorphism `(monMonEquivCommMon C).counitIso.inv.app A` has underlying
`Mon C` morphism `eqToHom`. -/
@[simp]
theorem monMonEquivCommMon_counitIso_inv_app_hom (A : CommMon C) :
    ((monMonEquivCommMon C).counitIso.inv.app A).hom =
      eqToHom ((monMonEquivCommMon_functor_obj_toMon ((monMonEquivCommMon C).inverse.obj A)).trans
        (monMonEquivCommMon_inverse_obj_X A)).symm := by
  exact (eqToHom_refl A.toMon rfl).symm

end Mon

end EckmannHilton

section SymmetricCollapse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory.{v₁} C]

namespace Mon

/-- In a symmetric monoidal category `C`, every internal monoid object `A : Mon (Mon C)` is
automatically commutative in `Mon C`. -/
theorem isCommMonObj_in_mon (A : Mon (Mon C)) : IsCommMonObj A.X where
  mul_comm := by
    ext
    change (β_ A.X A.X).hom.hom ≫ A.mon.mul.hom = A.mon.mul.hom
    rw [Mon.braiding_hom_hom, (monObj_eq_underlying A.X).2]
    exact @IsCommMonObj.mul_comm _ _ _ _ A.X.X A.X.mon (isCommMonObj_of_monObj A.X)

end Mon

namespace CommMon

private def commMonMonToCommMonFunctor : CommMon (Mon C) ⥤ CommMon C where
  obj A := { X := A.X.X, mon := A.X.mon, comm := Mon.isCommMonObj_of_monObj A.X }
  map f := CommMon.homMk f.hom.hom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def commMonToCommMonMonFunctor : CommMon C ⥤ CommMon (Mon C) where
  obj A :=
    { X := A.toMon
      mon := Mon.commMonToMonObj A
      comm := @IsCommMonObj.mk (Mon C) _ _ _ A.toMon (Mon.commMonToMonObj A) (by
        ext
        change (β_ A.toMon A.toMon).hom.hom ≫ μ[A.X] = μ[A.X]
        rw [Mon.braiding_hom_hom]
        exact IsCommMonObj.mul_comm A.X) }
  map f := CommMon.homMk ((Mon.monMonEquivCommMon C).inverse.map f)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def commMonMonUnitIso :
    𝟭 (CommMon (Mon C)) ≅ commMonMonToCommMonFunctor ⋙ commMonToCommMonMonFunctor :=
  NatIso.ofComponents
    (fun A ↦
      let h := Mon.monObj_eq_underlying A.X
      let e : A.toMon ≅
          (commMonToCommMonMonFunctor.obj (commMonMonToCommMonFunctor.obj A)).toMon :=
        @Mon.mkIso (Mon C) _ _ A.toMon
          (commMonToCommMonMonFunctor.obj (commMonMonToCommMonFunctor.obj A)).toMon (Iso.refl A.X)
          (by ext; change A.mon.one.hom ≫ 𝟙 A.X.X = η[A.X.X]; simp [h.1])
          (by ext; change A.mon.mul.hom ≫ 𝟙 A.X.X = (𝟙 A.X.X ⊗ₘ 𝟙 A.X.X) ≫ μ[A.X.X]; simp [h.2])
      { hom := CommMon.homMk e.hom
        inv := CommMon.homMk e.inv
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun {X Y} f ↦ by
      ext; exact (Category.comp_id f.hom.hom.hom).trans (Category.id_comp f.hom.hom.hom).symm)

private def commMonMonCounitIso :
    commMonToCommMonMonFunctor ⋙ commMonMonToCommMonFunctor ≅ 𝟭 (CommMon C) :=
  NatIso.ofComponents
    (fun A ↦
      { hom := CommMon.homMk (𝟙 A.toMon)
        inv := CommMon.homMk (𝟙 A.toMon)
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun {X Y} f ↦ by
      ext; exact (Category.comp_id f.hom.hom).trans (Category.id_comp f.hom.hom).symm)

variable (C) in
/-- **Symmetric Eckmann–Hilton collapse**: when `C` is a symmetric monoidal category,
`CommMon (Mon C)` is equivalent to `CommMon C`. -/
def commMonMonEquivCommMon : CommMon (Mon C) ≌ CommMon C where
  functor := commMonMonToCommMonFunctor
  inverse := commMonToCommMonMonFunctor
  unitIso := commMonMonUnitIso
  counitIso := commMonMonCounitIso
  functor_unitIso_comp A := by ext; exact Category.id_comp _

/-- The underlying object in `C` of `(commMonMonEquivCommMon C).functor.obj A` is `A.X.X`. -/
@[simp]
theorem commMonMonEquivCommMon_functor_obj_X (A : CommMon (Mon C)) :
    ((commMonMonEquivCommMon C).functor.obj A).X = A.X.X := by rfl

/-- The underlying monoid object in `C` of `(commMonMonEquivCommMon C).functor.obj A` is
`A.X`. -/
@[simp]
theorem commMonMonEquivCommMon_functor_obj_toMon (A : CommMon (Mon C)) :
    ((commMonMonEquivCommMon C).functor.obj A).toMon = A.X := by rfl

/-- On morphisms, `(commMonMonEquivCommMon C).functor.map f` has underlying `Mon C` morphism
conjugating `f.hom.hom` by `eqToHom`. -/
@[simp]
theorem commMonMonEquivCommMon_functor_map_hom {A B : CommMon (Mon C)} (f : A ⟶ B) :
    ((commMonMonEquivCommMon C).functor.map f).hom =
      eqToHom (commMonMonEquivCommMon_functor_obj_toMon A) ≫ f.hom.hom ≫
        eqToHom (commMonMonEquivCommMon_functor_obj_toMon B).symm := by
  change f.hom.hom = 𝟙 A.toMon.X ≫ f.hom.hom ≫ 𝟙 B.toMon.X
  simp

/-- On morphisms, `(commMonMonEquivCommMon C).functor.map f` has underlying `C` morphism
conjugating `f.hom.hom.hom` by `eqToHom`. -/
theorem commMonMonEquivCommMon_functor_map_hom_hom {A B : CommMon (Mon C)} (f : A ⟶ B) :
    ((commMonMonEquivCommMon C).functor.map f).hom.hom =
      eqToHom (commMonMonEquivCommMon_functor_obj_X A) ≫ f.hom.hom.hom ≫
        eqToHom (commMonMonEquivCommMon_functor_obj_X B).symm := by
  change f.hom.hom.hom = 𝟙 A.toMon.X.X ≫ f.hom.hom.hom ≫ 𝟙 B.toMon.X.X
  simp

/-- The underlying `Mon C` object of `(commMonMonEquivCommMon C).inverse.obj A` is `A.toMon`. -/
@[simp]
theorem commMonMonEquivCommMon_inverse_obj_X (A : CommMon C) :
    ((commMonMonEquivCommMon C).inverse.obj A).X = A.toMon := by rfl

/-- The underlying `C` object of `(commMonMonEquivCommMon C).inverse.obj A` is `A.X`. -/
theorem commMonMonEquivCommMon_inverse_obj_X_X (A : CommMon C) :
    ((commMonMonEquivCommMon C).inverse.obj A).X.X = A.X := by rfl

/-- On morphisms, `(commMonMonEquivCommMon C).inverse.map f` has underlying `Mon C` morphism
conjugating `f.hom` by `eqToHom`. -/
@[simp]
theorem commMonMonEquivCommMon_inverse_map_hom_hom {A B : CommMon C} (f : A ⟶ B) :
    ((commMonMonEquivCommMon C).inverse.map f).hom.hom =
      eqToHom (commMonMonEquivCommMon_inverse_obj_X A) ≫ f.hom ≫
        eqToHom (commMonMonEquivCommMon_inverse_obj_X B).symm := by
  change f.hom = 𝟙 A.toMon ≫ f.hom ≫ 𝟙 B.toMon
  simp

/-- On morphisms, `(commMonMonEquivCommMon C).inverse.map f` has underlying `C` morphism
conjugating `f.hom.hom` by `eqToHom`. -/
theorem commMonMonEquivCommMon_inverse_map_hom_hom_hom {A B : CommMon C} (f : A ⟶ B) :
    ((commMonMonEquivCommMon C).inverse.map f).hom.hom.hom =
      eqToHom (commMonMonEquivCommMon_inverse_obj_X_X A) ≫ f.hom.hom ≫
        eqToHom (commMonMonEquivCommMon_inverse_obj_X_X B).symm := by
  change f.hom.hom = 𝟙 A.toMon.X ≫ f.hom.hom ≫ 𝟙 B.toMon.X
  simp

/-- The unit isomorphism `(commMonMonEquivCommMon C).unitIso.hom.app A` has underlying `Mon C`
morphism `eqToHom`. -/
@[simp]
theorem commMonMonEquivCommMon_unitIso_hom_app_hom_hom (A : CommMon (Mon C)) :
    ((commMonMonEquivCommMon C).unitIso.hom.app A).hom.hom =
      eqToHom ((commMonMonEquivCommMon_inverse_obj_X
        ((commMonMonEquivCommMon C).functor.obj A)).trans
        (commMonMonEquivCommMon_functor_obj_toMon A)).symm := by
  exact (eqToHom_refl A.X rfl).symm

/-- The inverse unit isomorphism `(commMonMonEquivCommMon C).unitIso.inv.app A` has underlying
`Mon C` morphism `eqToHom`. -/
@[simp]
theorem commMonMonEquivCommMon_unitIso_inv_app_hom_hom (A : CommMon (Mon C)) :
    ((commMonMonEquivCommMon C).unitIso.inv.app A).hom.hom =
      eqToHom ((commMonMonEquivCommMon_inverse_obj_X
        ((commMonMonEquivCommMon C).functor.obj A)).trans
        (commMonMonEquivCommMon_functor_obj_toMon A)) := by
  exact (eqToHom_refl A.X rfl).symm

/-- The counit isomorphism `(commMonMonEquivCommMon C).counitIso.hom.app A` has underlying
`Mon C` morphism `eqToHom`. -/
@[simp]
theorem commMonMonEquivCommMon_counitIso_hom_app_hom (A : CommMon C) :
    ((commMonMonEquivCommMon C).counitIso.hom.app A).hom =
      eqToHom ((commMonMonEquivCommMon_functor_obj_toMon
        ((commMonMonEquivCommMon C).inverse.obj A)).trans
        (commMonMonEquivCommMon_inverse_obj_X A)) := by
  exact (eqToHom_refl A.toMon rfl).symm

/-- The inverse counit isomorphism `(commMonMonEquivCommMon C).counitIso.inv.app A` has underlying
`Mon C` morphism `eqToHom`. -/
@[simp]
theorem commMonMonEquivCommMon_counitIso_inv_app_hom (A : CommMon C) :
    ((commMonMonEquivCommMon C).counitIso.inv.app A).hom =
      eqToHom ((commMonMonEquivCommMon_functor_obj_toMon
        ((commMonMonEquivCommMon C).inverse.obj A)).trans
        (commMonMonEquivCommMon_inverse_obj_X A)).symm := by
  exact (eqToHom_refl A.toMon rfl).symm

end CommMon

end SymmetricCollapse

section ConcreteWitnesses

open ConcreteCategory

namespace Mon

/-- Positive witness of the Eckmann–Hilton collapse in `Mon (Mon (Type u₁))` built on
`ULift.{u₁} (Multiplicative ℤ)`. -/
noncomputable def intMonMonObj : Mon (Mon (Type u₁)) :=
  (monMonEquivCommMon (Type u₁)).inverse.obj
    (CommMonTypeEquivalenceCommMon.inverse.obj
      (CommMonCat.of (ULift.{u₁} (Multiplicative ℤ))))

/-- The underlying carrier of `intMonMonObj.{u₁}` is `ULift.{u₁} (Multiplicative ℤ)`. -/
@[simp]
theorem intMonMonObj_X_X : intMonMonObj.{u₁}.X.X = ULift.{u₁} (Multiplicative ℤ) := by rfl

/-- `intMonMonObj.{u₁}` has a nontrivial carrier. -/
theorem nontrivial_intMonMonObj : Nontrivial intMonMonObj.{u₁}.X.X := by
  rw [intMonMonObj_X_X]
  refine ⟨⟨ULift.up (Multiplicative.ofAdd 0), ULift.up (Multiplicative.ofAdd 1), fun h ↦ ?_⟩⟩
  exact zero_ne_one (congrArg (fun x : ULift (Multiplicative ℤ) ↦ Multiplicative.toAdd x.down) h)

/-- `intMonMonObj.{u₁}` admits a non-identity endomorphism (negation on `ℤ`). -/
theorem exists_ne_id_end_intMonMonObj :
    ∃ f : intMonMonObj.{u₁} ⟶ intMonMonObj.{u₁}, f ≠ 𝟙 _ := by
  let g : CommMonCat.of (ULift.{u₁} (Multiplicative ℤ)) ⟶
      CommMonCat.of (ULift.{u₁} (Multiplicative ℤ)) :=
    CommMonCat.ofHom
      { toFun := fun x ↦ ULift.up (Multiplicative.ofAdd (-Multiplicative.toAdd x.down))
        map_one' := ULift.ext (by simp)
        map_mul' := fun x y ↦ ULift.ext (by simp [add_comm]) }
  refine ⟨(monMonEquivCommMon (Type u₁)).inverse.map
    (CommMonTypeEquivalenceCommMon.inverse.map g), fun hf ↦ ?_⟩
  have hval := congrArg (fun k : intMonMonObj.{u₁} ⟶ intMonMonObj.{u₁} ↦
    Multiplicative.toAdd ((k.hom.hom : ULift.{u₁} (Multiplicative ℤ) →
      ULift.{u₁} (Multiplicative ℤ)) (ULift.up (Multiplicative.ofAdd 1))).down) hf
  change (-1 : ℤ) = 1 at hval
  omega

/-- Every internal monoid structure on `intMonMonObj.{u₁}.X` in `Mon (Type u₁)` collapses to its
underlying unit and multiplication. -/
theorem intMonMonObj_collapse (h : MonObj intMonMonObj.{u₁}.X) :
    h.one.hom = η[intMonMonObj.{u₁}.X.X] ∧ h.mul.hom = μ[intMonMonObj.{u₁}.X.X] :=
  monObj_eq_underlying intMonMonObj.{u₁}.X

end Mon

namespace MonObj

/-- Standard monoid object structure on `FreeMonoid Bool` in `Type 0`. -/
@[instance_reducible]
def freeBoolMul : MonObj (FreeMonoid Bool) where
  one := ↾fun _ ↦ (1 : FreeMonoid Bool)
  mul := ↾fun p ↦ p.1 * p.2
  one_mul := ConcreteCategory.hom_ext _ _ (fun ⟨_, x⟩ ↦ _root_.one_mul x)
  mul_one := ConcreteCategory.hom_ext _ _ (fun ⟨x, _⟩ ↦ _root_.mul_one x)
  mul_assoc := ConcreteCategory.hom_ext _ _ (fun ⟨⟨x, y⟩, z⟩ ↦ _root_.mul_assoc x y z)

/-- Opposite monoid object structure on `FreeMonoid Bool` in `Type 0`. -/
@[instance_reducible]
def freeBoolOppMul : MonObj (FreeMonoid Bool) where
  one := ↾fun _ ↦ (1 : FreeMonoid Bool)
  mul := ↾fun p ↦ p.2 * p.1
  one_mul := ConcreteCategory.hom_ext _ _ (fun ⟨_, x⟩ ↦ _root_.mul_one x)
  mul_one := ConcreteCategory.hom_ext _ _ (fun ⟨x, _⟩ ↦ _root_.one_mul x)
  mul_assoc := ConcreteCategory.hom_ext _ _ (fun ⟨⟨x, y⟩, z⟩ ↦ (_root_.mul_assoc z y x).symm)

private lemma freeBool_true_false_ne :
    FreeMonoid.of true * FreeMonoid.of false ≠ FreeMonoid.of false * FreeMonoid.of true := by
  intro h
  have hlist := congrArg FreeMonoid.toList h
  simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hlist

/-- `freeBoolMul` and `freeBoolOppMul` are distinct monoid object structures on
`FreeMonoid Bool`. -/
theorem freeBoolMul_ne_freeBoolOppMul : freeBoolMul ≠ freeBoolOppMul := fun h ↦
  freeBool_true_false_ne <| congrArg
    (fun m : MonObj (FreeMonoid Bool) ↦ m.mul (FreeMonoid.of true, FreeMonoid.of false)) h

/-- The standard monoid object structure `freeBoolMul` on `FreeMonoid Bool` is not commutative
(`¬ IsCommMonObj`). -/
theorem not_isCommMonObj_freeBoolMul :
    ¬ @IsCommMonObj (Type 0) _ _ _ (FreeMonoid Bool) freeBoolMul := fun hc ↦
  freeBool_true_false_ne <| (congrArg
    (fun f : FreeMonoid Bool ⊗ FreeMonoid Bool ⟶ FreeMonoid Bool ↦
      f (FreeMonoid.of true, FreeMonoid.of false)) hc.mul_comm).symm

/-- The opposite monoid object structure `freeBoolOppMul` on `FreeMonoid Bool` is not commutative
(`¬ IsCommMonObj`). -/
theorem not_isCommMonObj_freeBoolOppMul :
    ¬ @IsCommMonObj (Type 0) _ _ _ (FreeMonoid Bool) freeBoolOppMul := fun hc ↦
  freeBool_true_false_ne <| congrArg
    (fun f : FreeMonoid Bool ⊗ FreeMonoid Bool ⟶ FreeMonoid Bool ↦
      f (FreeMonoid.of true, FreeMonoid.of false)) hc.mul_comm

/-- No second monoid structure `m₂` on `FreeMonoid Bool` can satisfy the Eckmann–Hilton
interchange law with `freeBoolMul`. -/
theorem not_interchange_freeBoolMul (m₂ : MonObj (FreeMonoid Bool)) :
    ¬ ((m₂.mul ⊗ₘ m₂.mul) ≫ freeBoolMul.mul =
      tensorμ (FreeMonoid Bool) (FreeMonoid Bool) (FreeMonoid Bool) (FreeMonoid Bool) ≫
        (freeBoolMul.mul ⊗ₘ freeBoolMul.mul) ≫ m₂.mul) :=
  fun hinter ↦ not_isCommMonObj_freeBoolMul (eckmannHilton_isCommMonObj hinter)

end MonObj

namespace Mon

/-- `FreeMonoid Bool` (equipped with `MonObj.freeBoolMul`) admits no internal monoid structure in
`Mon (Type 0)`, separating `Mon (Mon C)` from `Mon C`. -/
theorem isEmpty_monObj_freeBool :
    IsEmpty (MonObj (@Mon.mk (Type 0) _ _ (FreeMonoid Bool) MonObj.freeBoolMul)) :=
  ⟨fun h ↦ MonObj.not_isCommMonObj_freeBoolMul
    (@isCommMonObj_of_monObj _ _ _ _ (@Mon.mk (Type 0) _ _ (FreeMonoid Bool) MonObj.freeBoolMul)
      h)⟩

end Mon

end ConcreteWitnesses

end CategoryTheory
