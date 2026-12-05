module

public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.EckmannHilton
public import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# 2-Fold Monoidal Categories and Unit Endomorphism Commutativity

This module formalizes Balteanu--Fiedorowicz--Schwänzl--Vogt $2$-fold monoidal categories, Kelly's
unit unitor identity, Joyal--Street braided, Cartesian, discrete, and delooping instantiations,
nontrivial coherence counterexamples, and Eckmann--Hilton commutativity and unit interchange
invertibility on `CategoryTheory.Category` and `CategoryTheory.MonoidalCategory`.

## Main declarations
* `CategoryTheory.InternalMonoidal`, `CategoryTheory.InternalMonoidal.equivalence`,
  `CategoryTheory.TwoFoldMonoidalCategoryStruct`, `CategoryTheory.IsInternalMonoidal`,
  `CategoryTheory.circBifunctor`, `CategoryTheory.IsTwoFoldMonoidal`: internal monoidal wrapper
  category, shared-unit $2$-fold monoidal operations, internal monoidal bifunctor, and
  Balteanu--Fiedorowicz--Schwänzl--Vogt coherence mixin.
* `CategoryTheory.MonoidalCategory.leftUnitor_tensorUnit_eq_rightUnitor`,
  `CategoryTheory.circLeftUnitor_tensorUnit_eq_circRightUnitor`: Kelly's unit unitor isomorphism
  identities for external and internal monoidal structures.
* `CategoryTheory.BraidedCategory.twoFoldMonoidalCategoryStruct`,
  `CategoryTheory.BraidedCategory.isTwoFoldMonoidal`,
  `CategoryTheory.Discrete.twoFoldMonoidalCategoryStruct`,
  `CategoryTheory.Discrete.isTwoFoldMonoidal`, `CategoryTheory.SingleObj.monoidalCategory`:
  Joyal--Street braided, discrete commutative-monoid, and delooping instantiations.
* `CategoryTheory.MonoidalCategory.tensorUnitEndMul`, `TauCeti.scalar_comm`,
  `CategoryTheory.instCommMonoidEndTensorUnit`, `CategoryTheory.instCommGroupAutTensorUnit`,
  `CategoryTheory.tensorUnitEndMul_eq_circUnitEndMul`, `CategoryTheory.interchangeTensorUnitIso`:
  Eckmann--Hilton commutativity on $\mathrm{End}_{\mathbf{C}}(\mathbb{1}_{\mathbf{C}})$ and
  invertibility of the unit interchange.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory

universe v u

section InternalMonoidalCategory

/-- Type tag around $\mathbf{C}$ carrying the internal monoidal structure of a $2$-fold monoidal
category without colliding with `CategoryTheory.MonoidalCategory` on $\mathbf{C}$. -/
@[ext] structure InternalMonoidal (C : Type u) : Type u where
  /-- Constructor wrapping an object of $\mathbf{C}$ in `CategoryTheory.InternalMonoidal`. -/
  of ::
  /-- The underlying object of $\mathbf{C}$. -/
  as : C

/-- Unwrapping and re-wrapping an element of `CategoryTheory.InternalMonoidal` yields the same
object. -/
@[simp, grind =] lemma InternalMonoidal.of_as {C : Type u} (X : InternalMonoidal C) :
    InternalMonoidal.of X.as = X := rfl

variable {C : Type u} [Category.{v} C]

namespace InternalMonoidal

/-- Category structure on `CategoryTheory.InternalMonoidal` inherited directly from $\mathbf{C}$. -/
instance instCategory : Category.{v} (InternalMonoidal C) where
  Hom X Y := X.as ⟶ Y.as
  id X := 𝟙 X.as
  comp f g := f ≫ g

end InternalMonoidal

/-- Identity morphisms in `CategoryTheory.InternalMonoidal` agree with those in $\mathbf{C}$. -/
@[simp, grind =] lemma InternalMonoidal.id_def (X : InternalMonoidal C) :
    CategoryStruct.id X = CategoryStruct.id X.as := rfl

/-- Composition in `CategoryTheory.InternalMonoidal` agrees with composition in $\mathbf{C}$. -/
@[simp, grind =] lemma InternalMonoidal.comp_def {X Y Z : InternalMonoidal C} (f : X ⟶ Y)
    (g : Y ⟶ Z) : CategoryStruct.comp (X := X) (Y := Y) (Z := Z) f g =
      CategoryStruct.comp (X := X.as) (Y := Y.as) (Z := Z.as) f g := rfl

variable (C) in
/-- Canonical forgetful functor from `CategoryTheory.InternalMonoidal` to $\mathbf{C}$. -/
@[simps] def InternalMonoidal.toCat : InternalMonoidal C ⥤ C :=
  { obj := fun X ↦ X.as, map := fun f ↦ f }

variable (C) in
/-- Definitional unfolding of `CategoryTheory.InternalMonoidal.toCat`. -/
lemma InternalMonoidal.toCat_def :
    InternalMonoidal.toCat C = { obj := fun X ↦ X.as, map := fun f ↦ f } :=
  rfl

variable (C) in
/-- Canonical wrapping functor from $\mathbf{C}$ to `CategoryTheory.InternalMonoidal`. -/
@[simps] def InternalMonoidal.ofCat : C ⥤ InternalMonoidal C :=
  { obj := fun X ↦ ⟨X⟩, map := fun f ↦ f }

variable (C) in
/-- Definitional unfolding of `CategoryTheory.InternalMonoidal.ofCat`. -/
lemma InternalMonoidal.ofCat_def :
    InternalMonoidal.ofCat C = { obj := fun X ↦ ⟨X⟩, map := fun f ↦ f } :=
  rfl

variable (C) in
/-- Canonical categorical equivalence between `CategoryTheory.InternalMonoidal` and $\mathbf{C}$. -/
@[simps] def InternalMonoidal.equivalence : InternalMonoidal C ≌ C where
  functor := InternalMonoidal.toCat C
  inverse := InternalMonoidal.ofCat C
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X)
    (fun f ↦ (Category.comp_id f).trans (Category.id_comp f).symm)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X)
    (fun f ↦ (Category.comp_id f).trans (Category.id_comp f).symm)
  functor_unitIso_comp X := Category.id_comp (𝟙 X.as)

end InternalMonoidalCategory

/-- Structural operations of a Balteanu--Fiedorowicz--Schwänzl--Vogt $2$-fold monoidal category on
$\mathbf{C}$: an internal product $\odot$ sharing the unit $\mathbb{1}_{\mathbf{C}}$, internal
associator and unitor isomorphisms, and a middle-four interchange $\eta_{A,B,D,E}$. -/
class TwoFoldMonoidalCategoryStruct (C : Type u) [Category.{v} C]
    [MonoidalCategoryStruct.{v} C] where
  /-- The internal binary monoidal product $A \odot B$ on objects. -/
  circObj : C → C → C
  /-- The internal binary monoidal product $f \odot_{\mathrm{m}} g$ on morphisms. -/
  circHom : ∀ {A₁ B₁ A₂ B₂ : C}, (A₁ ⟶ B₁) → (A₂ ⟶ B₂) → (circObj A₁ A₂ ⟶ circObj B₁ B₂)
  /-- The internal associator isomorphism $(A \odot B) \odot D \cong A \odot (B \odot D)$. -/
  circAssociator : ∀ A B D : C, circObj (circObj A B) D ≅ circObj A (circObj B D)
  /-- The internal left unitor isomorphism $\mathbb{1}_{\mathbf{C}} \odot A \cong A$. -/
  circLeftUnitor : ∀ A : C, circObj (𝟙_ C) A ≅ A
  /-- The internal right unitor isomorphism $A \odot \mathbb{1}_{\mathbf{C}} \cong A$. -/
  circRightUnitor : ∀ A : C, circObj A (𝟙_ C) ≅ A
  /-- The middle-four interchange
  $\eta_{A,B,D,E} : (A \odot B) \otimes (D \odot E) \to (A \otimes D) \odot (B \otimes E)$. -/
  interchange : ∀ A B D E : C, circObj A B ⊗ circObj D E ⟶ circObj (A ⊗ D) (B ⊗ E)

export TwoFoldMonoidalCategoryStruct
  (circObj circHom circAssociator circLeftUnitor circRightUnitor interchange)

/-- Scoped notation for the internal monoidal product of objects. -/
scoped infixr:70 " ⊙ " => TwoFoldMonoidalCategoryStruct.circObj
/-- Scoped notation for the internal monoidal product of morphisms. -/
scoped infixr:70 " ⊙ₘ " => TwoFoldMonoidalCategoryStruct.circHom
/-- Scoped notation for the internal associator isomorphism. -/
scoped notation "α⊙_" => TwoFoldMonoidalCategoryStruct.circAssociator
/-- Scoped notation for the internal left unitor isomorphism. -/
scoped notation "λ⊙_" => TwoFoldMonoidalCategoryStruct.circLeftUnitor
/-- Scoped notation for the internal right unitor isomorphism. -/
scoped notation "ρ⊙_" => TwoFoldMonoidalCategoryStruct.circRightUnitor
/-- Scoped notation for the middle-four interchange morphism. -/
scoped notation "η_" => TwoFoldMonoidalCategoryStruct.interchange

section InternalStruct

variable {C : Type u} [Category.{v} C] [MonoidalCategoryStruct.{v} C]
  [TwoFoldMonoidalCategoryStruct.{v} C]

namespace InternalMonoidal

/-- `CategoryTheory.MonoidalCategoryStruct` on `CategoryTheory.InternalMonoidal` induced by
`CategoryTheory.TwoFoldMonoidalCategoryStruct` with unit $\mathbb{1}_{\mathbf{C}}$. -/
instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct.{v} (InternalMonoidal C) where
  tensorObj X Y := ⟨X.as ⊙ Y.as⟩
  whiskerLeft X {Y₁ Y₂} f := circHom (A₂ := Y₁.as) (B₂ := Y₂.as) (𝟙 X.as) f
  whiskerRight f Y := f ⊙ₘ 𝟙 Y.as
  tensorHom f g := f ⊙ₘ g
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := ⟨(α⊙_ X.as Y.as Z.as).hom, (α⊙_ X.as Y.as Z.as).inv,
    (α⊙_ X.as Y.as Z.as).hom_inv_id, (α⊙_ X.as Y.as Z.as).inv_hom_id⟩
  leftUnitor X := ⟨(λ⊙_ X.as).hom, (λ⊙_ X.as).inv, (λ⊙_ X.as).hom_inv_id, (λ⊙_ X.as).inv_hom_id⟩
  rightUnitor X := ⟨(ρ⊙_ X.as).hom, (ρ⊙_ X.as).inv, (ρ⊙_ X.as).hom_inv_id, (ρ⊙_ X.as).inv_hom_id⟩

end InternalMonoidal

/-- Underlying object of the tensor product in `CategoryTheory.InternalMonoidal`. -/
@[simp, grind =] lemma InternalMonoidal.tensorObj_as (X Y : InternalMonoidal C) :
    (X ⊗ Y).as = X.as ⊙ Y.as := rfl

variable (C) in
/-- Underlying object of the monoidal unit in `CategoryTheory.InternalMonoidal`. -/
@[simp, grind =] lemma InternalMonoidal.tensorUnit_as : (𝟙_ (InternalMonoidal C)).as = 𝟙_ C := rfl

/-- Tensor product of morphisms in `CategoryTheory.InternalMonoidal` is `circHom`. -/
@[simp, grind =] lemma InternalMonoidal.tensorHom_def {X₁ Y₁ X₂ Y₂ : InternalMonoidal C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f ⊗ₘ g) = circHom (C := C) f g := rfl

/-- Left whiskering in `CategoryTheory.InternalMonoidal` is `circHom` with an identity. -/
@[simp, grind =] lemma InternalMonoidal.whiskerLeft_def (X : InternalMonoidal C)
    {Y₁ Y₂ : InternalMonoidal C} (f : Y₁ ⟶ Y₂) : (X ◁ f) = circHom (C := C) (𝟙 X.as) f := rfl

/-- Right whiskering in `CategoryTheory.InternalMonoidal` is `circHom` with an identity. -/
@[simp, grind =] lemma InternalMonoidal.whiskerRight_def {X₁ X₂ : InternalMonoidal C}
    (f : X₁ ⟶ X₂) (Y : InternalMonoidal C) : (f ▷ Y) = circHom (C := C) f (𝟙 Y.as) := rfl

/-- Forward component of the associator in `CategoryTheory.InternalMonoidal`. -/
@[simp, grind =] lemma InternalMonoidal.associator_hom (X Y Z : InternalMonoidal C) :
    (α_ X Y Z).hom = (α⊙_ X.as Y.as Z.as).hom := rfl

/-- Inverse component of the associator in `CategoryTheory.InternalMonoidal`. -/
@[simp, grind =] lemma InternalMonoidal.associator_inv (X Y Z : InternalMonoidal C) :
    (α_ X Y Z).inv = (α⊙_ X.as Y.as Z.as).inv := rfl

/-- Forward component of the left unitor in `CategoryTheory.InternalMonoidal`. -/
@[simp, grind =] lemma InternalMonoidal.leftUnitor_hom (X : InternalMonoidal C) :
    (λ_ X).hom = (λ⊙_ X.as).hom := rfl

/-- Inverse component of the left unitor in `CategoryTheory.InternalMonoidal`. -/
@[simp, grind =] lemma InternalMonoidal.leftUnitor_inv (X : InternalMonoidal C) :
    (λ_ X).inv = (λ⊙_ X.as).inv := rfl

/-- Forward component of the right unitor in `CategoryTheory.InternalMonoidal`. -/
@[simp, grind =] lemma InternalMonoidal.rightUnitor_hom (X : InternalMonoidal C) :
    (ρ_ X).hom = (ρ⊙_ X.as).hom := rfl

/-- Inverse component of the right unitor in `CategoryTheory.InternalMonoidal`. -/
@[simp, grind =] lemma InternalMonoidal.rightUnitor_inv (X : InternalMonoidal C) :
    (ρ_ X).inv = (ρ⊙_ X.as).inv := rfl

end InternalStruct

/-- Propositional mixin class asserting that the internal monoidal operations
$(\odot, \mathbb{1}_{\mathbf{C}}, \alpha^\odot, \lambda^\odot, \rho^\odot)$ on $\mathbf{C}$ satisfy
Mac Lane's monoidal coherence axioms. -/
class IsInternalMonoidal (C : Type u) [Category.{v} C] [MonoidalCategoryStruct.{v} C]
    [TwoFoldMonoidalCategoryStruct.{v} C] : Prop where
  /-- Preservation of identity morphisms by the internal tensor product. -/
  id_circHom_id : ∀ A B : C, (𝟙 A ⊙ₘ 𝟙 B) = 𝟙 (A ⊙ B)
  /-- Functoriality of the internal tensor product with respect to composition. -/
  circHom_comp_circHom :
    ∀ {A₁ B₁ D₁ A₂ B₂ D₂ : C} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (g₁ : B₁ ⟶ D₁) (g₂ : B₂ ⟶ D₂),
      (f₁ ⊙ₘ f₂) ≫ (g₁ ⊙ₘ g₂) = (f₁ ≫ g₁) ⊙ₘ (f₂ ≫ g₂)
  /-- Three-variable naturality of the internal associator isomorphism. -/
  circAssociator_naturality :
    ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : C} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃),
      ((f₁ ⊙ₘ f₂) ⊙ₘ f₃) ≫ (α⊙_ B₁ B₂ B₃).hom = (α⊙_ A₁ A₂ A₃).hom ≫ (f₁ ⊙ₘ (f₂ ⊙ₘ f₃))
  /-- Naturality of the internal left unitor isomorphism. -/
  circLeftUnitor_naturality :
    ∀ {A B : C} (f : A ⟶ B), (𝟙 (𝟙_ C) ⊙ₘ f) ≫ (λ⊙_ B).hom = (λ⊙_ A).hom ≫ f
  /-- Naturality of the internal right unitor isomorphism. -/
  circRightUnitor_naturality :
    ∀ {A B : C} (f : A ⟶ B), (f ⊙ₘ 𝟙 (𝟙_ C)) ≫ (ρ⊙_ B).hom = (ρ⊙_ A).hom ≫ f
  /-- Mac Lane's pentagon identity for the internal associator. -/
  circ_pentagon : ∀ W X Y Z : C,
    ((α⊙_ W X Y).hom ⊙ₘ 𝟙 Z) ≫ (α⊙_ W (X ⊙ Y) Z).hom ≫ (𝟙 W ⊙ₘ (α⊙_ X Y Z).hom) =
      (α⊙_ (W ⊙ X) Y Z).hom ≫ (α⊙_ W X (Y ⊙ Z)).hom
  /-- Mac Lane's triangle identity for the internal associator and unitors. -/
  circ_triangle : ∀ X Y : C, (α⊙_ X (𝟙_ C) Y).hom ≫ (𝟙 X ⊙ₘ (λ⊙_ Y).hom) = (ρ⊙_ X).hom ⊙ₘ 𝟙 Y

/-- Explicit conjunction characterization of `CategoryTheory.IsInternalMonoidal`. -/
theorem isInternalMonoidal_iff (C : Type u) [Category.{v} C] [MonoidalCategoryStruct.{v} C]
    [TwoFoldMonoidalCategoryStruct.{v} C] :
    IsInternalMonoidal C ↔
      (∀ A B : C, (𝟙 A ⊙ₘ 𝟙 B) = 𝟙 (A ⊙ B)) ∧
      (∀ {A₁ B₁ D₁ A₂ B₂ D₂ : C} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (g₁ : B₁ ⟶ D₁) (g₂ : B₂ ⟶ D₂),
        (f₁ ⊙ₘ f₂) ≫ (g₁ ⊙ₘ g₂) = (f₁ ≫ g₁) ⊙ₘ (f₂ ≫ g₂)) ∧
      (∀ {A₁ A₂ A₃ B₁ B₂ B₃ : C} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃),
        ((f₁ ⊙ₘ f₂) ⊙ₘ f₃) ≫ (α⊙_ B₁ B₂ B₃).hom = (α⊙_ A₁ A₂ A₃).hom ≫ (f₁ ⊙ₘ (f₂ ⊙ₘ f₃))) ∧
      (∀ {A B : C} (f : A ⟶ B), (𝟙 (𝟙_ C) ⊙ₘ f) ≫ (λ⊙_ B).hom = (λ⊙_ A).hom ≫ f) ∧
      (∀ {A B : C} (f : A ⟶ B), (f ⊙ₘ 𝟙 (𝟙_ C)) ≫ (ρ⊙_ B).hom = (ρ⊙_ A).hom ≫ f) ∧
      (∀ W X Y Z : C, ((α⊙_ W X Y).hom ⊙ₘ 𝟙 Z) ≫ (α⊙_ W (X ⊙ Y) Z).hom ≫ (𝟙 W ⊙ₘ (α⊙_ X Y Z).hom) =
        (α⊙_ (W ⊙ X) Y Z).hom ≫ (α⊙_ W X (Y ⊙ Z)).hom) ∧
      (∀ X Y : C, (α⊙_ X (𝟙_ C) Y).hom ≫ (𝟙 X ⊙ₘ (λ⊙_ Y).hom) = (ρ⊙_ X).hom ⊙ₘ 𝟙 Y) :=
  ⟨fun h ↦ ⟨h.id_circHom_id, h.circHom_comp_circHom, h.circAssociator_naturality,
      h.circLeftUnitor_naturality, h.circRightUnitor_naturality, h.circ_pentagon, h.circ_triangle⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

/-- Kelly's unit identity on isomorphisms: in any monoidal category $\mathbf{C}$, the left and
right unitor isomorphisms coincide on $\mathbb{1}_{\mathbf{C}}$. -/
theorem MonoidalCategory.leftUnitor_tensorUnit_eq_rightUnitor (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] : λ_ (𝟙_ C) = ρ_ (𝟙_ C) :=
  Iso.ext MonoidalCategory.unitors_equal

section InternalMonoidalCoherence

variable (C : Type u) [Category.{v} C] [MonoidalCategoryStruct.{v} C]
  [TwoFoldMonoidalCategoryStruct.{v} C] [IsInternalMonoidal C]

namespace InternalMonoidal

/-- Any category $\mathbf{C}$ satisfying `CategoryTheory.IsInternalMonoidal` equips
`CategoryTheory.InternalMonoidal` with a `CategoryTheory.MonoidalCategory` structure. -/
instance instMonoidalCategory : MonoidalCategory.{v} (InternalMonoidal C) :=
  MonoidalCategory.ofTensorHom
    (fun X₁ X₂ ↦ IsInternalMonoidal.id_circHom_id X₁.as X₂.as)
    (fun X {Y₁ Y₂} f ↦ InternalMonoidal.whiskerLeft_def X (Y₁ := Y₁) (Y₂ := Y₂) f)
    (fun {X₁ X₂} f Y ↦ InternalMonoidal.whiskerRight_def (X₁ := X₁) (X₂ := X₂) f Y)
    (fun f₁ f₂ g₁ g₂ ↦ IsInternalMonoidal.circHom_comp_circHom (C := C) f₁ f₂ g₁ g₂)
    (fun f₁ f₂ f₃ ↦ IsInternalMonoidal.circAssociator_naturality (C := C) f₁ f₂ f₃)
    (fun f ↦ IsInternalMonoidal.circLeftUnitor_naturality (C := C) f)
    (fun f ↦ IsInternalMonoidal.circRightUnitor_naturality (C := C) f)
    (fun W X Y Z ↦ IsInternalMonoidal.circ_pentagon W.as X.as Y.as Z.as)
    (fun X Y ↦ IsInternalMonoidal.circ_triangle X.as Y.as)

end InternalMonoidal

/-- Internal monoidal product bifunctor $(-\odot -) : \mathbf{C} \times \mathbf{C} \⥤ \mathbf{C}$
of any category satisfying `CategoryTheory.IsInternalMonoidal`. -/
@[simps] def circBifunctor : C × C ⥤ C :=
  { obj := fun X ↦ X.1 ⊙ X.2, map := fun f ↦ f.1 ⊙ₘ f.2
    map_id := fun X ↦ IsInternalMonoidal.id_circHom_id X.1 X.2
    map_comp := fun f g ↦ (IsInternalMonoidal.circHom_comp_circHom f.1 f.2 g.1 g.2).symm }

/-- Definitional unfolding of the internal monoidal product bifunctor `circBifunctor`. -/
lemma circBifunctor_def : circBifunctor C =
    { obj := fun X ↦ X.1 ⊙ X.2, map := fun f ↦ f.1 ⊙ₘ f.2
      map_id := fun X ↦ IsInternalMonoidal.id_circHom_id X.1 X.2
      map_comp := fun f g ↦ (IsInternalMonoidal.circHom_comp_circHom f.1 f.2 g.1 g.2).symm } := rfl

/-- Kelly's internal unit identity on forward morphisms on $\mathbb{1}_{\mathbf{C}}$. -/
theorem circLeftUnitor_tensorUnit_hom_eq_circRightUnitor : (λ⊙_ (𝟙_ C)).hom = (ρ⊙_ (𝟙_ C)).hom :=
  MonoidalCategory.unitors_equal (C := InternalMonoidal C)

/-- Kelly's internal unit identity on inverse morphisms on $\mathbb{1}_{\mathbf{C}}$. -/
theorem circLeftUnitor_tensorUnit_inv_eq_circRightUnitor : (λ⊙_ (𝟙_ C)).inv = (ρ⊙_ (𝟙_ C)).inv :=
  MonoidalCategory.unitors_inv_equal (C := InternalMonoidal C)

/-- Kelly's internal unit identity on isomorphisms on $\mathbb{1}_{\mathbf{C}}$. -/
theorem circLeftUnitor_tensorUnit_eq_circRightUnitor : λ⊙_ (𝟙_ C) = ρ⊙_ (𝟙_ C) :=
  Iso.ext (circLeftUnitor_tensorUnit_hom_eq_circRightUnitor C)

end InternalMonoidalCoherence

/-- Propositional mixin class asserting that $(\mathbf{C}, \otimes, \mathbb{1}_{\mathbf{C}})$
equipped with `CategoryTheory.TwoFoldMonoidalCategoryStruct` forms a
Balteanu--Fiedorowicz--Schwänzl--Vogt $2$-fold monoidal category. -/
class IsTwoFoldMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [TwoFoldMonoidalCategoryStruct.{v} C] : Prop extends IsInternalMonoidal C where
  /-- Four-variable naturality of the middle-four interchange morphism $\eta_{A,B,D,E}$. -/
  interchange_naturality :
    ∀ {A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ : C} (fA : A₁ ⟶ A₂) (fB : B₁ ⟶ B₂) (fD : D₁ ⟶ D₂) (fE : E₁ ⟶ E₂),
      ((fA ⊙ₘ fB) ⊗ₘ (fD ⊙ₘ fE)) ≫ η_ A₂ B₂ D₂ E₂ = η_ A₁ B₁ D₁ E₁ ≫ ((fA ⊗ₘ fD) ⊙ₘ (fB ⊗ₘ fE))
  /-- External ($\otimes$) associativity hexagon for the middle-four interchange. -/
  box_assoc_hexagon : ∀ A₁ B₁ A₂ B₂ A₃ B₃ : C,
    (η_ A₁ B₁ A₂ B₂ ⊗ₘ 𝟙 (A₃ ⊙ B₃)) ≫ η_ (A₁ ⊗ A₂) (B₁ ⊗ B₂) A₃ B₃ ≫
        ((α_ A₁ A₂ A₃).hom ⊙ₘ (α_ B₁ B₂ B₃).hom) =
      (α_ (A₁ ⊙ B₁) (A₂ ⊙ B₂) (A₃ ⊙ B₃)).hom ≫ (𝟙 (A₁ ⊙ B₁) ⊗ₘ η_ A₂ B₂ A₃ B₃) ≫
        η_ A₁ B₁ (A₂ ⊗ A₃) (B₂ ⊗ B₃)
  /-- Internal ($\odot$) associativity hexagon for the middle-four interchange. -/
  circ_assoc_hexagon : ∀ A₁ A₂ A₃ B₁ B₂ B₃ : C,
    ((α⊙_ A₁ A₂ A₃).hom ⊗ₘ (α⊙_ B₁ B₂ B₃).hom) ≫ η_ A₁ (A₂ ⊙ A₃) B₁ (B₂ ⊙ B₃) ≫
        (𝟙 (A₁ ⊗ B₁) ⊙ₘ η_ A₂ A₃ B₂ B₃) =
      η_ (A₁ ⊙ A₂) A₃ (B₁ ⊙ B₂) B₃ ≫ (η_ A₁ A₂ B₁ B₂ ⊙ₘ 𝟙 (A₃ ⊗ B₃)) ≫
        (α⊙_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) (A₃ ⊗ B₃)).hom
  /-- External left unitality coherence diagram. -/
  box_left_unit : ∀ A B : C, ((λ⊙_ (𝟙_ C)).hom ⊗ₘ 𝟙 (A ⊙ B)) ≫ (λ_ (A ⊙ B)).hom =
    η_ (𝟙_ C) (𝟙_ C) A B ≫ ((λ_ A).hom ⊙ₘ (λ_ B).hom)
  /-- External right unitality coherence diagram. -/
  box_right_unit : ∀ A B : C, (𝟙 (A ⊙ B) ⊗ₘ (ρ⊙_ (𝟙_ C)).hom) ≫ (ρ_ (A ⊙ B)).hom =
    η_ A B (𝟙_ C) (𝟙_ C) ≫ ((ρ_ A).hom ⊙ₘ (ρ_ B).hom)
  /-- Internal left unitality coherence diagram. -/
  circ_left_unit : ∀ A B : C, (λ⊙_ A).hom ⊗ₘ (λ⊙_ B).hom =
    η_ (𝟙_ C) A (𝟙_ C) B ≫ ((λ_ (𝟙_ C)).hom ⊙ₘ 𝟙 (A ⊗ B)) ≫ (λ⊙_ (A ⊗ B)).hom
  /-- Internal right unitality coherence diagram. -/
  circ_right_unit : ∀ A B : C, (ρ⊙_ A).hom ⊗ₘ (ρ⊙_ B).hom =
    η_ A (𝟙_ C) B (𝟙_ C) ≫ (𝟙 (A ⊗ B) ⊙ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ⊙_ (A ⊗ B)).hom

/-- Explicit conjunction characterization of `CategoryTheory.IsTwoFoldMonoidal`. -/
theorem isTwoFoldMonoidal_iff (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [TwoFoldMonoidalCategoryStruct.{v} C] :
    IsTwoFoldMonoidal C ↔
      IsInternalMonoidal C ∧
      (∀ {A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ : C} (fA : A₁ ⟶ A₂) (fB : B₁ ⟶ B₂) (fD : D₁ ⟶ D₂) (fE : E₁ ⟶ E₂),
        ((fA ⊙ₘ fB) ⊗ₘ (fD ⊙ₘ fE)) ≫ η_ A₂ B₂ D₂ E₂ = η_ A₁ B₁ D₁ E₁ ≫ ((fA ⊗ₘ fD) ⊙ₘ (fB ⊗ₘ fE))) ∧
      (∀ A₁ B₁ A₂ B₂ A₃ B₃ : C,
        (η_ A₁ B₁ A₂ B₂ ⊗ₘ 𝟙 (A₃ ⊙ B₃)) ≫ η_ (A₁ ⊗ A₂) (B₁ ⊗ B₂) A₃ B₃ ≫
            ((α_ A₁ A₂ A₃).hom ⊙ₘ (α_ B₁ B₂ B₃).hom) =
          (α_ (A₁ ⊙ B₁) (A₂ ⊙ B₂) (A₃ ⊙ B₃)).hom ≫ (𝟙 (A₁ ⊙ B₁) ⊗ₘ η_ A₂ B₂ A₃ B₃) ≫
            η_ A₁ B₁ (A₂ ⊗ A₃) (B₂ ⊗ B₃)) ∧
      (∀ A₁ A₂ A₃ B₁ B₂ B₃ : C,
        ((α⊙_ A₁ A₂ A₃).hom ⊗ₘ (α⊙_ B₁ B₂ B₃).hom) ≫ η_ A₁ (A₂ ⊙ A₃) B₁ (B₂ ⊙ B₃) ≫
            (𝟙 (A₁ ⊗ B₁) ⊙ₘ η_ A₂ A₃ B₂ B₃) =
          η_ (A₁ ⊙ A₂) A₃ (B₁ ⊙ B₂) B₃ ≫ (η_ A₁ A₂ B₁ B₂ ⊙ₘ 𝟙 (A₃ ⊗ B₃)) ≫
            (α⊙_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) (A₃ ⊗ B₃)).hom) ∧
      (∀ A B : C, ((λ⊙_ (𝟙_ C)).hom ⊗ₘ 𝟙 (A ⊙ B)) ≫ (λ_ (A ⊙ B)).hom =
        η_ (𝟙_ C) (𝟙_ C) A B ≫ ((λ_ A).hom ⊙ₘ (λ_ B).hom)) ∧
      (∀ A B : C, (𝟙 (A ⊙ B) ⊗ₘ (ρ⊙_ (𝟙_ C)).hom) ≫ (ρ_ (A ⊙ B)).hom =
        η_ A B (𝟙_ C) (𝟙_ C) ≫ ((ρ_ A).hom ⊙ₘ (ρ_ B).hom)) ∧
      (∀ A B : C, (λ⊙_ A).hom ⊗ₘ (λ⊙_ B).hom =
        η_ (𝟙_ C) A (𝟙_ C) B ≫ ((λ_ (𝟙_ C)).hom ⊙ₘ 𝟙 (A ⊗ B)) ≫ (λ⊙_ (A ⊗ B)).hom) ∧
      (∀ A B : C, (ρ⊙_ A).hom ⊗ₘ (ρ⊙_ B).hom =
        η_ A (𝟙_ C) B (𝟙_ C) ≫ (𝟙 (A ⊗ B) ⊙ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ⊙_ (A ⊗ B)).hom) :=
  ⟨fun h ↦ ⟨h.toIsInternalMonoidal, h.interchange_naturality, h.box_assoc_hexagon,
      h.circ_assoc_hexagon, h.box_left_unit, h.box_right_unit, h.circ_left_unit, h.circ_right_unit⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦
      { toIsInternalMonoidal := h₁, interchange_naturality := h₂, box_assoc_hexagon := h₃
        circ_assoc_hexagon := h₄, box_left_unit := h₅, box_right_unit := h₆
        circ_left_unit := h₇, circ_right_unit := h₈ }⟩

/-- Any monoidal category $\mathbf{C}$ satisfies `CategoryTheory.IsInternalMonoidal` when its
internal operations coincide with $\otimes$ and an arbitrary interchange family is supplied. -/
theorem MonoidalCategory.isInternalMonoidal_of_self (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C]
    (interchange : ∀ A B D E : C, (A ⊗ B) ⊗ (D ⊗ E) ⟶ (A ⊗ D) ⊗ (B ⊗ E)) :
    @IsInternalMonoidal C _ _
      { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ f ⊗ₘ g
        circAssociator := MonoidalCategoryStruct.associator
        circLeftUnitor := MonoidalCategoryStruct.leftUnitor
        circRightUnitor := MonoidalCategoryStruct.rightUnitor, interchange := interchange } := by
  let : TwoFoldMonoidalCategoryStruct C :=
    { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ f ⊗ₘ g
      circAssociator := MonoidalCategoryStruct.associator
      circLeftUnitor := MonoidalCategoryStruct.leftUnitor
      circRightUnitor := MonoidalCategoryStruct.rightUnitor, interchange := interchange }
  refine
    { id_circHom_id := MonoidalCategory.id_tensorHom_id
      circHom_comp_circHom := MonoidalCategory.tensorHom_comp_tensorHom
      circAssociator_naturality := MonoidalCategory.associator_naturality
      circLeftUnitor_naturality := fun f ↦ ?_, circRightUnitor_naturality := fun f ↦ ?_
      circ_pentagon := fun W X Y Z ↦ ?_, circ_triangle := fun X Y ↦ ?_ }
  · dsimp only; rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality]
  · dsimp only; rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality]
  · dsimp only
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, MonoidalCategory.pentagon]
  · dsimp only
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, MonoidalCategory.triangle]

section Braided

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

/-- Joyal--Street $2$-fold monoidal structure on a braided monoidal category $\mathbf{C}$ with
internal product $\otimes$ and middle-four interchange $\mu_{A,B,D,E}$. -/
@[instance_reducible]
def BraidedCategory.twoFoldMonoidalCategoryStruct : TwoFoldMonoidalCategoryStruct.{v} C :=
  { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ f ⊗ₘ g
    circAssociator := MonoidalCategoryStruct.associator
    circLeftUnitor := MonoidalCategoryStruct.leftUnitor
    circRightUnitor := MonoidalCategoryStruct.rightUnitor
    interchange := fun A B D E ↦ tensorμ A B D E }

/-- Internal object product of `BraidedCategory.twoFoldMonoidalCategoryStruct` is `⊗`. -/
@[simp, grind =] lemma BraidedCategory.twoFoldMonoidalCategoryStruct_circObj (A B : C) :
    (BraidedCategory.twoFoldMonoidalCategoryStruct C).circObj A B = (A ⊗ B) := rfl

/-- Internal morphism product of `BraidedCategory.twoFoldMonoidalCategoryStruct` is `⊗ₘ`. -/
@[simp, grind =] lemma BraidedCategory.twoFoldMonoidalCategoryStruct_circHom {A₁ B₁ A₂ B₂ : C}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (BraidedCategory.twoFoldMonoidalCategoryStruct C).circHom f g = (f ⊗ₘ g) := rfl

/-- Internal associator of `BraidedCategory.twoFoldMonoidalCategoryStruct` is `α_`. -/
@[simp, grind =] lemma BraidedCategory.twoFoldMonoidalCategoryStruct_circAssociator (A B D : C) :
    (BraidedCategory.twoFoldMonoidalCategoryStruct C).circAssociator A B D = α_ A B D := rfl

/-- Internal left unitor of `BraidedCategory.twoFoldMonoidalCategoryStruct` is `λ_`. -/
@[simp, grind =] lemma BraidedCategory.twoFoldMonoidalCategoryStruct_circLeftUnitor (A : C) :
    (BraidedCategory.twoFoldMonoidalCategoryStruct C).circLeftUnitor A = λ_ A := rfl

/-- Internal right unitor of `BraidedCategory.twoFoldMonoidalCategoryStruct` is `ρ_`. -/
@[simp, grind =] lemma BraidedCategory.twoFoldMonoidalCategoryStruct_circRightUnitor (A : C) :
    (BraidedCategory.twoFoldMonoidalCategoryStruct C).circRightUnitor A = ρ_ A := rfl

/-- Interchange morphism of `BraidedCategory.twoFoldMonoidalCategoryStruct` is `tensorμ`. -/
@[simp, grind =] lemma BraidedCategory.twoFoldMonoidalCategoryStruct_interchange (A B D E : C) :
    (BraidedCategory.twoFoldMonoidalCategoryStruct C).interchange A B D E = tensorμ A B D E := rfl

/-- Definitional unfolding of `BraidedCategory.twoFoldMonoidalCategoryStruct`. -/
lemma BraidedCategory.twoFoldMonoidalCategoryStruct_def :
    BraidedCategory.twoFoldMonoidalCategoryStruct C =
      { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ f ⊗ₘ g
        circAssociator := MonoidalCategoryStruct.associator
        circLeftUnitor := MonoidalCategoryStruct.leftUnitor
        circRightUnitor := MonoidalCategoryStruct.rightUnitor
        interchange := fun A B D E ↦ tensorμ A B D E } := rfl

/-- Internal monoidal coherence of the Joyal--Street braided $2$-fold monoidal structure on any
braided monoidal category $\mathbf{C}$. -/
theorem BraidedCategory.isInternalMonoidal :
    @IsInternalMonoidal C _ _ (BraidedCategory.twoFoldMonoidalCategoryStruct C) :=
  MonoidalCategory.isInternalMonoidal_of_self C fun A B D E ↦ tensorμ A B D E

/-- Joyal--Street theorem: every braided monoidal category $\mathbf{C}$ canonically forms a
Balteanu--Fiedorowicz--Schwänzl--Vogt $2$-fold monoidal category via $\mu_{A,B,D,E}$. -/
theorem BraidedCategory.isTwoFoldMonoidal :
    @IsTwoFoldMonoidal C _ _ (BraidedCategory.twoFoldMonoidalCategoryStruct C) := by
  let : TwoFoldMonoidalCategoryStruct C := BraidedCategory.twoFoldMonoidalCategoryStruct C
  refine
    { toIsInternalMonoidal := BraidedCategory.isInternalMonoidal C
      interchange_naturality := fun fA fB fD fE ↦ tensorμ_natural fA fB fD fE
      box_assoc_hexagon := fun A₁ B₁ A₂ B₂ A₃ B₃ ↦ ?_
      circ_assoc_hexagon := fun A₁ A₂ A₃ B₁ B₂ B₃ ↦ ?_
      box_left_unit := fun A B ↦ ?_, box_right_unit := fun A B ↦ ?_
      circ_left_unit := fun A B ↦ ?_, circ_right_unit := fun A B ↦ ?_ }
  · dsimp [BraidedCategory.twoFoldMonoidalCategoryStruct]
    rw [tensorHom_id, id_tensorHom]; exact tensor_associativity A₁ B₁ A₂ B₂ A₃ B₃
  · dsimp [BraidedCategory.twoFoldMonoidalCategoryStruct]
    rw [id_tensorHom, tensorHom_id]; exact (associator_monoidal A₁ A₂ A₃ B₁ B₂ B₃).symm
  · dsimp [BraidedCategory.twoFoldMonoidalCategoryStruct]
    rw [tensorHom_id, tensor_left_unitality A B, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  · dsimp [BraidedCategory.twoFoldMonoidalCategoryStruct]
    rw [id_tensorHom, tensor_right_unitality A B, ← MonoidalCategory.unitors_equal,
      ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  · dsimp [BraidedCategory.twoFoldMonoidalCategoryStruct]
    rw [tensorHom_id]; exact leftUnitor_monoidal A B
  · dsimp [BraidedCategory.twoFoldMonoidalCategoryStruct]
    rw [id_tensorHom, ← MonoidalCategory.unitors_equal]; exact rightUnitor_monoidal A B

end Braided

/-- Cartesian $2$-fold monoidal structure on `Type u` induced by its symmetric braiding. -/
@[instance_reducible] def typesTwoFoldMonoidalCategoryStruct :
    TwoFoldMonoidalCategoryStruct (Type u) :=
  BraidedCategory.twoFoldMonoidalCategoryStruct (Type u)

/-- Definitional unfolding of `CategoryTheory.typesTwoFoldMonoidalCategoryStruct`. -/
lemma typesTwoFoldMonoidalCategoryStruct_def :
    typesTwoFoldMonoidalCategoryStruct.{u} =
      BraidedCategory.twoFoldMonoidalCategoryStruct (Type u) := rfl

/-- Internal object product of `CategoryTheory.typesTwoFoldMonoidalCategoryStruct`. -/
@[simp, grind =] lemma typesTwoFoldMonoidalCategoryStruct_circObj (A B : Type u) :
    typesTwoFoldMonoidalCategoryStruct.{u}.circObj A B = (A ⊗ B) := rfl

/-- Internal morphism product of `CategoryTheory.typesTwoFoldMonoidalCategoryStruct`. -/
@[simp, grind =] lemma typesTwoFoldMonoidalCategoryStruct_circHom {A₁ B₁ A₂ B₂ : Type u}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) : typesTwoFoldMonoidalCategoryStruct.{u}.circHom f g = (f ⊗ₘ g) :=
  rfl

/-- Interchange morphism of `CategoryTheory.typesTwoFoldMonoidalCategoryStruct`. -/
@[simp, grind =] lemma typesTwoFoldMonoidalCategoryStruct_interchange (A B D E : Type u) :
    typesTwoFoldMonoidalCategoryStruct.{u}.interchange A B D E = tensorμ A B D E := rfl

/-- The Cartesian structure on `Type u` satisfies internal monoidal coherence. -/
theorem isInternalMonoidal_types :
    @IsInternalMonoidal (Type u) _ _ typesTwoFoldMonoidalCategoryStruct.{u} :=
  BraidedCategory.isInternalMonoidal (Type u)

/-- The Cartesian $2$-fold monoidal structure on `Type u` forms a $2$-fold monoidal category. -/
theorem isTwoFoldMonoidal_types :
    @IsTwoFoldMonoidal (Type u) _ _ typesTwoFoldMonoidalCategoryStruct.{u} :=
  BraidedCategory.isTwoFoldMonoidal (Type u)

private lemma ulift_fin_two_ne_ulift_fin_three : ULift.{u} (Fin 2) ≠ ULift.{u} (Fin 3) := by
  intro h
  let e : Fin 3 ≃ Fin 2 := Equiv.ulift.symm.trans ((Equiv.cast h.symm).trans Equiv.ulift)
  have h01 : (e 0).val ≠ (e 1).val := fun hv ↦
    absurd (congrArg Fin.val (e.injective (Fin.ext hv))) (by decide)
  have h02 : (e 0).val ≠ (e 2).val := fun hv ↦
    absurd (congrArg Fin.val (e.injective (Fin.ext hv))) (by decide)
  have h12 : (e 1).val ≠ (e 2).val := fun hv ↦
    absurd (congrArg Fin.val (e.injective (Fin.ext hv))) (by decide)
  have b0 := (e 0).isLt; have b1 := (e 1).isLt; have b2 := (e 2).isLt; omega

/-- Non-vacuity witness: there exists a nontrivial monoidal category admitting a coherent internal
monoidal structure. -/
theorem exists_isInternalMonoidal :
    ∃ (C : Type (u + 1)) (cat : LargeCategory C) (mon : @MonoidalCategory C cat)
      (str : @TwoFoldMonoidalCategoryStruct C cat mon.toMonoidalCategoryStruct),
      Nontrivial C ∧ @IsInternalMonoidal C cat mon.toMonoidalCategoryStruct str :=
  ⟨Type u, inferInstance, inferInstance, typesTwoFoldMonoidalCategoryStruct.{u},
    ⟨⟨ULift.{u} (Fin 2), ULift.{u} (Fin 3), ulift_fin_two_ne_ulift_fin_three.{u}⟩⟩,
    isInternalMonoidal_types.{u}⟩

/-- Non-vacuity witness: there exists a nontrivial monoidal category admitting a coherent $2$-fold
monoidal structure. -/
theorem exists_isTwoFoldMonoidal :
    ∃ (C : Type (u + 1)) (cat : LargeCategory C) (mon : @MonoidalCategory C cat)
      (str : @TwoFoldMonoidalCategoryStruct C cat mon.toMonoidalCategoryStruct),
      Nontrivial C ∧ @IsTwoFoldMonoidal C cat mon str :=
  ⟨Type u, inferInstance, inferInstance, typesTwoFoldMonoidalCategoryStruct.{u},
    ⟨⟨ULift.{u} (Fin 2), ULift.{u} (Fin 3), ulift_fin_two_ne_ulift_fin_three.{u}⟩⟩,
    isTwoFoldMonoidal_types.{u}⟩

section DiscreteAndSingleObj

variable (M : Type u) [CommMonoid M]

/-- Canonical $2$-fold monoidal structure on `CategoryTheory.Discrete` over any commutative monoid
$M$, with middle-four interchange $(a b)(d e) = (a d)(b e)$. -/
@[instance_reducible]
def Discrete.twoFoldMonoidalCategoryStruct : TwoFoldMonoidalCategoryStruct (Discrete M) :=
  { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ f ⊗ₘ g
    circAssociator := MonoidalCategoryStruct.associator
    circLeftUnitor := MonoidalCategoryStruct.leftUnitor
    circRightUnitor := MonoidalCategoryStruct.rightUnitor
    interchange := fun A B D E ↦ Discrete.eqToHom (mul_mul_mul_comm A.as B.as D.as E.as) }

/-- Internal object product in `Discrete.twoFoldMonoidalCategoryStruct` multiplies in $M$. -/
@[simp, grind =] lemma Discrete.twoFoldMonoidalCategoryStruct_circObj (A B : Discrete M) :
    (Discrete.twoFoldMonoidalCategoryStruct M).circObj A B = Discrete.mk (A.as * B.as) := rfl

/-- Interchange map in `Discrete.twoFoldMonoidalCategoryStruct` is induced by `mul_mul_mul_comm`. -/
@[simp, grind =] lemma Discrete.twoFoldMonoidalCategoryStruct_interchange (A B D E : Discrete M) :
    (Discrete.twoFoldMonoidalCategoryStruct M).interchange A B D E =
      Discrete.eqToHom (mul_mul_mul_comm A.as B.as D.as E.as) := rfl

/-- Definitional unfolding of `Discrete.twoFoldMonoidalCategoryStruct`. -/
lemma Discrete.twoFoldMonoidalCategoryStruct_def :
    Discrete.twoFoldMonoidalCategoryStruct M =
      { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ f ⊗ₘ g
        circAssociator := MonoidalCategoryStruct.associator
        circLeftUnitor := MonoidalCategoryStruct.leftUnitor
        circRightUnitor := MonoidalCategoryStruct.rightUnitor
        interchange := fun A B D E ↦ Discrete.eqToHom (mul_mul_mul_comm A.as B.as D.as E.as) } :=
  rfl

/-- On `CategoryTheory.Discrete` of a commutative monoid $M$, the explicit
$(a b)(d e) = (a d)(b e)$ structure coincides with the Joyal--Street braided structure. -/
theorem Discrete.twoFoldMonoidalCategoryStruct_eq_braided :
    Discrete.twoFoldMonoidalCategoryStruct M =
      BraidedCategory.twoFoldMonoidalCategoryStruct (Discrete M) := by
  rw [Discrete.twoFoldMonoidalCategoryStruct_def, BraidedCategory.twoFoldMonoidalCategoryStruct_def]
  congr; funext A B D E; exact Subsingleton.elim _ _

/-- For any commutative monoid $M$, `CategoryTheory.Discrete` of $M$ forms a coherent $2$-fold
monoidal category. -/
theorem Discrete.isTwoFoldMonoidal :
    @IsTwoFoldMonoidal (Discrete M) _ _ (Discrete.twoFoldMonoidalCategoryStruct M) := by
  rw [Discrete.twoFoldMonoidalCategoryStruct_eq_braided M]
  exact BraidedCategory.isTwoFoldMonoidal (Discrete M)

/-- Strict monoidal category structure on the delooping single-object category
`CategoryTheory.SingleObj` of any commutative monoid $M$. -/
@[instance_reducible] def SingleObj.monoidalCategory : MonoidalCategory (SingleObj M) where
  tensorObj _ _ := SingleObj.star M
  whiskerLeft _ {_ _} f := f
  whiskerRight {_ _} f _ := f
  tensorHom f g := f ≫ g
  tensorUnit := SingleObj.star M
  associator _ _ _ := Iso.refl (SingleObj.star M)
  leftUnitor _ := Iso.refl (SingleObj.star M)
  rightUnitor _ := Iso.refl (SingleObj.star M)
  tensorHom_def f g := Eq.refl (f ≫ g)
  id_tensorHom_id _ _ := Category.id_comp _
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [SingleObj.comp_as_mul]; exact (mul_mul_mul_comm g₂ f₂ g₁ f₁).symm
  whiskerLeft_id _ _ := Eq.refl _
  id_whiskerRight _ _ := Eq.refl _
  associator_naturality _ _ _ := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, Category.assoc]
  leftUnitor_naturality _ := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  rightUnitor_naturality _ := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  pentagon _ _ _ _ := by simp only [Iso.refl_hom, Category.id_comp]
  triangle _ _ := by simp only [Iso.refl_hom, Category.id_comp]

/-- The tensor unit of `SingleObj.monoidalCategory M` is the unique object `SingleObj.star M`. -/
lemma SingleObj.monoidalCategory_tensorUnit :
    @MonoidalCategoryStruct.tensorUnit (SingleObj M) _
      (SingleObj.monoidalCategory M).toMonoidalCategoryStruct = SingleObj.star M := rfl

/-- The tensor product of objects in `SingleObj.monoidalCategory M` is `SingleObj.star M`. -/
lemma SingleObj.monoidalCategory_tensorObj (X Y : SingleObj M) :
    @MonoidalCategoryStruct.tensorObj (SingleObj M) _
      (SingleObj.monoidalCategory M).toMonoidalCategoryStruct X Y = SingleObj.star M := rfl

/-- The tensor product of morphisms in `SingleObj.monoidalCategory M` is composition. -/
lemma SingleObj.monoidalCategory_tensorHom {X₁ Y₁ X₂ Y₂ : SingleObj M}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    @MonoidalCategoryStruct.tensorHom (SingleObj M) _
      (SingleObj.monoidalCategory M).toMonoidalCategoryStruct X₁ Y₁ X₂ Y₂ f g = f ≫ g := rfl

end DiscreteAndSingleObj

/-- Product category $\mathbf{Set} \times B(\{0, 1\}, \cdot)$ providing both distinct objects and
distinct parallel unit endomorphisms in universe $u$. -/
def ModTwoMulCat : Type (u + 1) := Type u × SingleObj (ULift.{u} (Fin 2))

/-- Definitional unfolding of `CategoryTheory.ModTwoMulCat`. -/
lemma modTwoMulCat_def : ModTwoMulCat.{u} = (Type u × SingleObj (ULift.{u} (Fin 2))) := rfl

namespace ModTwoMulCat

/-- Product `CategoryTheory.LargeCategory` structure on `CategoryTheory.ModTwoMulCat`. -/
instance instLargeCategory : LargeCategory ModTwoMulCat.{u} :=
  inferInstanceAs (LargeCategory (Type u × SingleObj (ULift.{u} (Fin 2))))

/-- Nontriviality of the product category `CategoryTheory.ModTwoMulCat`. -/
theorem nontrivial : Nontrivial ModTwoMulCat.{u} :=
  ⟨⟨(ULift.{u} (Fin 2), SingleObj.star (ULift.{u} (Fin 2))),
    (ULift.{u} (Fin 3), SingleObj.star (ULift.{u} (Fin 2))),
    fun h ↦ ulift_fin_two_ne_ulift_fin_three.{u} (congrArg _root_.Prod.fst h)⟩⟩

/-- Product `CategoryTheory.MonoidalCategory` structure on `CategoryTheory.ModTwoMulCat` combining
Cartesian product on `Type u` with `CategoryTheory.SingleObj.monoidalCategory`. -/
instance instMonoidalCategory : MonoidalCategory ModTwoMulCat.{u} :=
  @prodMonoidal (Type u) _ _ (SingleObj (ULift.{u} (Fin 2))) _
    (SingleObj.monoidalCategory (ULift.{u} (Fin 2)))

/-- Tensor unit of `CategoryTheory.ModTwoMulCat`. -/
@[simp, grind =] lemma tensorUnit_eq :
    (𝟙_ ModTwoMulCat.{u}) = (𝟙_ (Type u), SingleObj.star (ULift.{u} (Fin 2))) := rfl

/-- Tensor product of objects in `CategoryTheory.ModTwoMulCat`. -/
@[simp, grind =] lemma tensorObj_eq (X Y : ModTwoMulCat.{u}) :
    (X ⊗ Y) = (X.1 ⊗ Y.1, SingleObj.star (ULift.{u} (Fin 2))) := rfl

/-- Tensor product of morphisms in `CategoryTheory.ModTwoMulCat`. -/
@[simp, grind =] lemma tensorHom_eq {X₁ Y₁ X₂ Y₂ : ModTwoMulCat.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f ⊗ₘ g) = (f.1 ⊗ₘ g.1, f.2 ≫ g.2) := Prod.ext rfl rfl

end ModTwoMulCat

/-- Degenerate internal structure on `CategoryTheory.ModTwoMulCat` whose internal morphism product
collapses the second coordinate to $0 \in \{0, 1\}$, violating preservation of identities. -/
@[instance_reducible]
def modTwoMulDegenerateInternalStruct : TwoFoldMonoidalCategoryStruct ModTwoMulCat.{u} :=
  { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ (f.1 ⊗ₘ g.1, ULift.up 0)
    circAssociator := MonoidalCategoryStruct.associator
    circLeftUnitor := MonoidalCategoryStruct.leftUnitor
    circRightUnitor := MonoidalCategoryStruct.rightUnitor
    interchange := fun A B D E ↦ (tensorμ A.1 B.1 D.1 E.1, ULift.up 1) }

/-- Internal morphism product in `modTwoMulDegenerateInternalStruct` collapses the second
coordinate to `0`. -/
@[simp, grind =] lemma modTwoMulDegenerateInternalStruct_circHom {X₁ Y₁ X₂ Y₂ : ModTwoMulCat.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    modTwoMulDegenerateInternalStruct.{u}.circHom f g = (f.1 ⊗ₘ g.1, ULift.up 0) := rfl

/-- Definitional unfolding of `CategoryTheory.modTwoMulDegenerateInternalStruct`. -/
lemma modTwoMulDegenerateInternalStruct_def :
    modTwoMulDegenerateInternalStruct.{u} =
      { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ (f.1 ⊗ₘ g.1, ULift.up 0)
        circAssociator := MonoidalCategoryStruct.associator
        circLeftUnitor := MonoidalCategoryStruct.leftUnitor
        circRightUnitor := MonoidalCategoryStruct.rightUnitor
        interchange := fun A B D E ↦ (tensorμ A.1 B.1 D.1 E.1, ULift.up 1) } := rfl

/-- `CategoryTheory.modTwoMulDegenerateInternalStruct` violates internal identity preservation. -/
theorem not_isInternalMonoidal_modTwoMulDegenerate :
    ¬ @IsInternalMonoidal ModTwoMulCat.{u} _ _ modTwoMulDegenerateInternalStruct.{u} := by
  let : TwoFoldMonoidalCategoryStruct ModTwoMulCat.{u} := modTwoMulDegenerateInternalStruct.{u}
  intro h
  have hid := h.id_circHom_id (𝟙_ ModTwoMulCat.{u}) (𝟙_ ModTwoMulCat.{u})
  exact Fin.zero_ne_one (congrArg (fun k ↦ ULift.down k.2) hid)

/-- Non-tautology witness: there exists a nontrivial monoidal category with a candidate $2$-fold
structure violating internal monoidal coherence. -/
theorem exists_not_isInternalMonoidal :
    ∃ (C : Type (u + 1)) (cat : LargeCategory C) (mon : @MonoidalCategory C cat)
      (str : @TwoFoldMonoidalCategoryStruct C cat mon.toMonoidalCategoryStruct),
      Nontrivial C ∧ ¬ @IsInternalMonoidal C cat mon.toMonoidalCategoryStruct str :=
  ⟨ModTwoMulCat.{u}, inferInstance, inferInstance, modTwoMulDegenerateInternalStruct.{u},
    ModTwoMulCat.nontrivial.{u}, not_isInternalMonoidal_modTwoMulDegenerate.{u}⟩

/-- Candidate $2$-fold monoidal structure on `CategoryTheory.ModTwoMulCat` with coherent external
and internal monoidal operations and twisted interchange having second coordinate $0$. -/
@[instance_reducible]
def modTwoMulTwistedInterchangeStruct : TwoFoldMonoidalCategoryStruct ModTwoMulCat.{u} :=
  { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ f ⊗ₘ g
    circAssociator := MonoidalCategoryStruct.associator
    circLeftUnitor := MonoidalCategoryStruct.leftUnitor
    circRightUnitor := MonoidalCategoryStruct.rightUnitor
    interchange := fun A B D E ↦ (tensorμ A.1 B.1 D.1 E.1, ULift.up 0) }

/-- Interchange morphism of `modTwoMulTwistedInterchangeStruct` has second coordinate `0`. -/
@[simp, grind =] lemma modTwoMulTwistedInterchangeStruct_interchange (A B D E : ModTwoMulCat.{u}) :
    modTwoMulTwistedInterchangeStruct.{u}.interchange A B D E =
      (tensorμ A.1 B.1 D.1 E.1, ULift.up 0) := rfl

/-- Definitional unfolding of `CategoryTheory.modTwoMulTwistedInterchangeStruct`. -/
lemma modTwoMulTwistedInterchangeStruct_def :
    modTwoMulTwistedInterchangeStruct.{u} =
      { circObj := MonoidalCategoryStruct.tensorObj, circHom := fun f g ↦ f ⊗ₘ g
        circAssociator := MonoidalCategoryStruct.associator
        circLeftUnitor := MonoidalCategoryStruct.leftUnitor
        circRightUnitor := MonoidalCategoryStruct.rightUnitor
        interchange := fun A B D E ↦ (tensorμ A.1 B.1 D.1 E.1, ULift.up 0) } := rfl

/-- The internal operations of `CategoryTheory.modTwoMulTwistedInterchangeStruct` form a coherent
monoidal category. -/
theorem isInternalMonoidal_modTwoMulTwistedInterchange :
    @IsInternalMonoidal ModTwoMulCat.{u} _ _ modTwoMulTwistedInterchangeStruct.{u} :=
  MonoidalCategory.isInternalMonoidal_of_self ModTwoMulCat.{u}
    fun A B D E ↦ (tensorμ A.1 B.1 D.1 E.1, ULift.up 0)

/-- `CategoryTheory.modTwoMulTwistedInterchangeStruct` violates external left unitality on the
shared unit object. -/
theorem not_isTwoFoldMonoidal_modTwoMulTwistedInterchange :
    ¬ @IsTwoFoldMonoidal ModTwoMulCat.{u} _ _ modTwoMulTwistedInterchangeStruct.{u} := by
  let : TwoFoldMonoidalCategoryStruct ModTwoMulCat.{u} := modTwoMulTwistedInterchangeStruct.{u}
  intro h
  have hunit := congrArg (fun k ↦ ULift.down k.2)
    (h.box_left_unit (𝟙_ ModTwoMulCat.{u}) (𝟙_ ModTwoMulCat.{u}))
  have hL : (((λ⊙_ (𝟙_ ModTwoMulCat.{u})).hom ⊗ₘ
      𝟙 (𝟙_ ModTwoMulCat.{u} ⊙ 𝟙_ ModTwoMulCat.{u})) ≫
      (λ_ (𝟙_ ModTwoMulCat.{u} ⊙ 𝟙_ ModTwoMulCat.{u})).hom).2.down = 1 := by
    change (1 * (1 * 1) : Fin 2) = 1; decide
  have hR : (η_ (𝟙_ ModTwoMulCat.{u}) (𝟙_ ModTwoMulCat.{u})
      (𝟙_ ModTwoMulCat.{u}) (𝟙_ ModTwoMulCat.{u}) ≫
      ((λ_ (𝟙_ ModTwoMulCat.{u})).hom ⊙ₘ (λ_ (𝟙_ ModTwoMulCat.{u})).hom)).2.down = 0 := by
    change ((1 * 1) * 0 : Fin 2) = 0; decide
  rw [hL, hR] at hunit; exact Fin.zero_ne_one hunit.symm

/-- Non-tautology witness: there exists a nontrivial category with coherent external and internal
monoidal structures failing $2$-fold monoidal interchange coherence. -/
theorem exists_not_isTwoFoldMonoidal :
    ∃ (C : Type (u + 1)) (cat : LargeCategory C) (mon : @MonoidalCategory C cat)
      (str : @TwoFoldMonoidalCategoryStruct C cat mon.toMonoidalCategoryStruct),
      Nontrivial C ∧ @IsInternalMonoidal C cat mon.toMonoidalCategoryStruct str ∧
        ¬ @IsTwoFoldMonoidal C cat mon str :=
  ⟨ModTwoMulCat.{u}, inferInstance, inferInstance, modTwoMulTwistedInterchangeStruct.{u},
    ModTwoMulCat.nontrivial.{u}, isInternalMonoidal_modTwoMulTwistedInterchange.{u},
    not_isTwoFoldMonoidal_modTwoMulTwistedInterchange.{u}⟩

/-- Tensor-induced multiplication $f \star_\otimes g = \lambda_{\mathbb{1}_{\mathbf{C}}}^{-1} \gg
(f \otimes_{\mathrm{m}} g) \gg \lambda_{\mathbb{1}_{\mathbf{C}}}$ on endomorphisms of
$\mathbb{1}_{\mathbf{C}}$. -/
def MonoidalCategory.tensorUnitEndMul {C : Type u} [Category.{v} C] [MonoidalCategoryStruct.{v} C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom

/-- Definitional unfolding of `MonoidalCategory.tensorUnitEndMul`. -/
lemma MonoidalCategory.tensorUnitEndMul_def {C : Type u} [Category.{v} C]
    [MonoidalCategoryStruct.{v} C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    MonoidalCategory.tensorUnitEndMul f g = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom := rfl

section ExternalUnitEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- In any monoidal category, functoriality of $\otimes$, naturality of the unitors, and Kelly's
identity identify $f \star_\otimes g$ with categorical composition $f \gg g$. -/
@[simp, grind =] theorem MonoidalCategory.tensorUnitEndMul_eq_comp (f g : 𝟙_ C ⟶ 𝟙_ C) :
    MonoidalCategory.tensorUnitEndMul f g = f ≫ g := by
  rw [MonoidalCategory.tensorUnitEndMul_def]
  have hcomp : f ⊗ₘ g = (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (𝟙 (𝟙_ C) ⊗ₘ g) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [hcomp, Category.assoc, MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality,
    ← Category.assoc (f ⊗ₘ 𝟙 (𝟙_ C)), MonoidalCategory.tensorHom_id, MonoidalCategory.unitors_equal,
    MonoidalCategory.rightUnitor_naturality, ← MonoidalCategory.unitors_equal, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- Dual factorization of $f \otimes_{\mathrm{m}} g$ identifying $f \star_\otimes g$ with the
reversed composition $g \gg f$. -/
theorem MonoidalCategory.tensorUnitEndMul_eq_comp_flip (f g : 𝟙_ C ⟶ 𝟙_ C) :
    MonoidalCategory.tensorUnitEndMul f g = g ≫ f := by
  rw [MonoidalCategory.tensorUnitEndMul_def]
  have hcomp : f ⊗ₘ g = (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [hcomp, Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.unitors_equal,
    MonoidalCategory.rightUnitor_naturality, ← MonoidalCategory.unitors_equal,
    ← Category.assoc (𝟙 (𝟙_ C) ⊗ₘ g), MonoidalCategory.id_tensorHom,
    MonoidalCategory.leftUnitor_naturality, Category.assoc, Iso.inv_hom_id_assoc]

/-- Left unitality $\mathrm{id}_{\mathbb{1}_{\mathbf{C}}} \star_\otimes f = f$ on unit
endomorphisms. -/
theorem MonoidalCategory.tensorUnitEndMul_id_left (f : 𝟙_ C ⟶ 𝟙_ C) :
    MonoidalCategory.tensorUnitEndMul (𝟙 (𝟙_ C)) f = f :=
  (MonoidalCategory.tensorUnitEndMul_eq_comp (𝟙 (𝟙_ C)) f).trans (Category.id_comp f)

/-- Right unitality $f \star_\otimes \mathrm{id}_{\mathbb{1}_{\mathbf{C}}} = f$ on unit
endomorphisms. -/
theorem MonoidalCategory.tensorUnitEndMul_id_right (f : 𝟙_ C ⟶ 𝟙_ C) :
    MonoidalCategory.tensorUnitEndMul f (𝟙 (𝟙_ C)) = f :=
  (MonoidalCategory.tensorUnitEndMul_eq_comp f (𝟙 (𝟙_ C))).trans (Category.comp_id f)

/-- Associativity $(f \star_\otimes g) \star_\otimes k = f \star_\otimes (g \star_\otimes k)$ on
unit endomorphisms. -/
theorem MonoidalCategory.tensorUnitEndMul_assoc (f g k : 𝟙_ C ⟶ 𝟙_ C) :
    MonoidalCategory.tensorUnitEndMul (MonoidalCategory.tensorUnitEndMul f g) k =
      MonoidalCategory.tensorUnitEndMul f (MonoidalCategory.tensorUnitEndMul g k) := by
  simp only [MonoidalCategory.tensorUnitEndMul_eq_comp, Category.assoc]

variable (C) in
/-- Two-sided `EckmannHilton.IsUnital` witness for `MonoidalCategory.tensorUnitEndMul` with
identity $\mathrm{id}_{\mathbb{1}_{\mathbf{C}}}$. -/
theorem MonoidalCategory.isUnital_tensorUnitEndMul :
    EckmannHilton.IsUnital (MonoidalCategory.tensorUnitEndMul (C := C)) (𝟙 (𝟙_ C)) where
  left_id := MonoidalCategory.tensorUnitEndMul_id_left
  right_id := MonoidalCategory.tensorUnitEndMul_id_right

variable (C) in
/-- Canonical commutative monoid structure on $\mathrm{Hom}_{\mathbf{C}}(\mathbb{1}_{\mathbf{C}},
\mathbb{1}_{\mathbf{C}})$ with multiplication $f \star_\otimes g$. -/
@[instance_reducible] def MonoidalCategory.tensorUnitHomCommMonoid : CommMonoid (𝟙_ C ⟶ 𝟙_ C) where
  mul := MonoidalCategory.tensorUnitEndMul
  one := 𝟙 (𝟙_ C)
  mul_assoc := MonoidalCategory.tensorUnitEndMul_assoc
  one_mul := MonoidalCategory.tensorUnitEndMul_id_left
  mul_one := MonoidalCategory.tensorUnitEndMul_id_right
  mul_comm f g := (MonoidalCategory.tensorUnitEndMul_eq_comp_flip f g).trans
    (MonoidalCategory.tensorUnitEndMul_eq_comp g f).symm

variable (C) in
/-- Identity element of `MonoidalCategory.tensorUnitHomCommMonoid C` is `𝟙 (𝟙_ C)`. -/
lemma MonoidalCategory.tensorUnitHomCommMonoid_one :
    (MonoidalCategory.tensorUnitHomCommMonoid C).one = 𝟙 (𝟙_ C) := rfl

variable (C) in
/-- Multiplication in `MonoidalCategory.tensorUnitHomCommMonoid C` agrees with composition. -/
lemma MonoidalCategory.tensorUnitHomCommMonoid_mul (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (MonoidalCategory.tensorUnitHomCommMonoid C).mul f g = f ≫ g :=
  MonoidalCategory.tensorUnitEndMul_eq_comp f g

/-- Commutative monoid structure upgrading `CategoryTheory.End` of $\mathbb{1}_{\mathbf{C}}$ in any
monoidal category $\mathbf{C}$. -/
scoped instance instCommMonoidEndTensorUnit : CommMonoid (End (𝟙_ C)) :=
  { End.monoid with mul_comm := fun f g ↦ End.ext (TauCeti.scalar_comm g.asHom f.asHom) }

/-- Commutative group structure upgrading `CategoryTheory.Aut` of $\mathbb{1}_{\mathbf{C}}$ in any
monoidal category $\mathbf{C}$. -/
scoped instance instCommGroupAutTensorUnit : CommGroup (Aut (𝟙_ C)) :=
  { (inferInstance : Group (Aut (𝟙_ C))) with
    mul_comm := fun f g ↦ Aut.ext (Iso.ext (TauCeti.scalar_comm g.asIso.hom f.asIso.hom)) }

variable (C) in
/-- Canonical multiplicative isomorphism between
$(\mathrm{Hom}_{\mathbf{C}}(\mathbb{1}_{\mathbf{C}}, \mathbb{1}_{\mathbf{C}}), \star_\otimes)$ and
`CategoryTheory.End` of $\mathbb{1}_{\mathbf{C}}$. -/
@[simps] def MonoidalCategory.tensorUnitEndMulEquiv :
    @MulEquiv (𝟙_ C ⟶ 𝟙_ C) (End (𝟙_ C))
      (MonoidalCategory.tensorUnitHomCommMonoid C).toMul inferInstance :=
  let cm : CommMonoid (𝟙_ C ⟶ 𝟙_ C) := MonoidalCategory.tensorUnitHomCommMonoid C
  @MulEquiv.mk (𝟙_ C ⟶ 𝟙_ C) (End (𝟙_ C)) cm.toMul _
    { toFun := End.of, invFun := End.asHom
      left_inv := (End.homEquiv (X := 𝟙_ C)).right_inv
      right_inv := (End.homEquiv (X := 𝟙_ C)).left_inv }
    (fun f g ↦ End.ext (MonoidalCategory.tensorUnitEndMul_eq_comp_flip f g))

end ExternalUnitEnd

section GroupoidUnitEnd

variable (C : Type u) [Groupoid.{v} C] [MonoidalCategory.{v} C]

/-- Canonical commutative group structure on $\mathrm{Hom}_{\mathbf{C}}(\mathbb{1}_{\mathbf{C}},
\mathbb{1}_{\mathbf{C}})$ for any monoidal groupoid $\mathbf{C}$. -/
@[instance_reducible] def MonoidalCategory.tensorUnitHomCommGroup : CommGroup (𝟙_ C ⟶ 𝟙_ C) :=
  { MonoidalCategory.tensorUnitHomCommMonoid C with
    inv := Groupoid.inv
    inv_mul_cancel := fun f ↦
      (MonoidalCategory.tensorUnitEndMul_eq_comp (Groupoid.inv f) f).trans (Groupoid.inv_comp f) }

/-- Inversion in `MonoidalCategory.tensorUnitHomCommGroup C` is `Groupoid.inv`. -/
lemma MonoidalCategory.tensorUnitHomCommGroup_inv (f : 𝟙_ C ⟶ 𝟙_ C) :
    (MonoidalCategory.tensorUnitHomCommGroup C).inv f = Groupoid.inv f := rfl

/-- Commutative group structure upgrading `CategoryTheory.End` of $\mathbb{1}_{\mathbf{C}}$ in any
monoidal groupoid $\mathbf{C}$. -/
@[instance_reducible] def MonoidalCategory.endTensorUnitCommGroup : CommGroup (End (𝟙_ C)) :=
  { End.group (𝟙_ C) with mul_comm := fun f g ↦ End.ext (TauCeti.scalar_comm g.asHom f.asHom) }

/-- Inversion in `MonoidalCategory.endTensorUnitCommGroup C` is `Groupoid.inv` wrapped in
`End.of`. -/
lemma MonoidalCategory.endTensorUnitCommGroup_inv (f : End (𝟙_ C)) :
    (MonoidalCategory.endTensorUnitCommGroup C).inv f = End.of (Groupoid.inv f.asHom) := rfl

end GroupoidUnitEnd

section InternalUnitEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategoryStruct.{v} C]
  [TwoFoldMonoidalCategoryStruct.{v} C]

/-- Internal ($\odot$) tensor-induced multiplication $f \star_\odot g =
(\lambda^\odot_{\mathbb{1}_{\mathbf{C}}})^{-1} \gg (f \odot_{\mathrm{m}} g) \gg
\lambda^\odot_{\mathbb{1}_{\mathbf{C}}}$ on endomorphisms of $\mathbb{1}_{\mathbf{C}}$. -/
def circUnitEndMul (f g : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C :=
  (λ⊙_ (𝟙_ C)).inv ≫ (f ⊙ₘ g) ≫ (λ⊙_ (𝟙_ C)).hom

/-- Definitional unfolding of `CategoryTheory.circUnitEndMul`. -/
lemma circUnitEndMul_def (f g : 𝟙_ C ⟶ 𝟙_ C) :
    circUnitEndMul f g = (λ⊙_ (𝟙_ C)).inv ≫ (f ⊙ₘ g) ≫ (λ⊙_ (𝟙_ C)).hom := rfl

/-- Internal unit endomorphism multiplication $f \star_\odot g$ coincides with $f \gg g$. -/
@[simp, grind =] theorem circUnitEndMul_eq_comp [IsInternalMonoidal C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    circUnitEndMul f g = f ≫ g :=
  MonoidalCategory.tensorUnitEndMul_eq_comp (C := InternalMonoidal C) f g

/-- Internal unit endomorphism multiplication $f \star_\odot g$ coincides with $g \gg f$. -/
theorem circUnitEndMul_eq_comp_flip [IsInternalMonoidal C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    circUnitEndMul f g = g ≫ f :=
  MonoidalCategory.tensorUnitEndMul_eq_comp_flip (C := InternalMonoidal C) f g

variable (C) in
/-- Two-sided `EckmannHilton.IsUnital` witness for `CategoryTheory.circUnitEndMul` with respect to
$\mathrm{id}_{\mathbb{1}_{\mathbf{C}}}$. -/
theorem isUnital_circUnitEndMul [IsInternalMonoidal C] :
    EckmannHilton.IsUnital (circUnitEndMul (C := C)) (𝟙 (𝟙_ C)) :=
  MonoidalCategory.isUnital_tensorUnitEndMul (InternalMonoidal C)

end InternalUnitEnd

section SharedUnitEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
  [TwoFoldMonoidalCategoryStruct.{v} C]

variable (C) in
/-- External ($\star_\otimes$) and internal ($\star_\odot$) multiplications on endomorphisms of the
shared unit $\mathbb{1}_{\mathbf{C}}$ coincide. -/
theorem tensorUnitEndMul_eq_circUnitEndMul [IsInternalMonoidal C] :
    MonoidalCategory.tensorUnitEndMul (C := C) = circUnitEndMul (C := C) := by
  funext f g
  exact (MonoidalCategory.tensorUnitEndMul_eq_comp f g).trans (circUnitEndMul_eq_comp f g).symm

/-- Four-fold middle-four interchange $(a \star_\odot b) \star_\otimes (c \star_\odot d) =
(a \star_\otimes c) \star_\odot (b \star_\otimes d)$ on unit endomorphisms. -/
theorem unitEnd_interchange [IsInternalMonoidal C] (a b c d : 𝟙_ C ⟶ 𝟙_ C) :
    MonoidalCategory.tensorUnitEndMul (circUnitEndMul a b) (circUnitEndMul c d) =
      circUnitEndMul (MonoidalCategory.tensorUnitEndMul a c)
        (MonoidalCategory.tensorUnitEndMul b d) := by
  simp only [MonoidalCategory.tensorUnitEndMul_eq_comp, circUnitEndMul_eq_comp, Category.assoc]
  rw [← Category.assoc b c d, TauCeti.scalar_comm b c, Category.assoc]

variable (C) in
/-- Evaluation of the middle-four interchange $\eta_{\mathbb{1},\mathbb{1},\mathbb{1},\mathbb{1}}$
on the shared unit object via external left unitality. -/
theorem interchange_tensorUnit_comp_circHom_leftUnitor [IsTwoFoldMonoidal C] :
    η_ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ≫ ((λ_ (𝟙_ C)).hom ⊙ₘ (λ_ (𝟙_ C)).hom) =
      ((λ⊙_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C ⊙ 𝟙_ C)) ≫ (λ_ (𝟙_ C ⊙ 𝟙_ C)).hom :=
  (IsTwoFoldMonoidal.box_left_unit (𝟙_ C) (𝟙_ C)).symm

variable (C) in
/-- Canonical isomorphism $(\mathbb{1}_{\mathbf{C}} \odot \mathbb{1}_{\mathbf{C}}) \otimes
(\mathbb{1}_{\mathbf{C}} \odot \mathbb{1}_{\mathbf{C}}) \cong (\mathbb{1}_{\mathbf{C}} \otimes
\mathbb{1}_{\mathbf{C}}) \odot (\mathbb{1}_{\mathbf{C}} \otimes \mathbb{1}_{\mathbf{C}})$ witnessing
invertibility of $\eta_{\mathbb{1},\mathbb{1},\mathbb{1},\mathbb{1}}$. -/
@[simps] def interchangeTensorUnitIso [IsTwoFoldMonoidal C] :
    (𝟙_ C ⊙ 𝟙_ C) ⊗ (𝟙_ C ⊙ 𝟙_ C) ≅ (𝟙_ C ⊗ 𝟙_ C) ⊙ (𝟙_ C ⊗ 𝟙_ C) :=
  let eL : (𝟙_ C ⊙ 𝟙_ C) ⊗ (𝟙_ C ⊙ 𝟙_ C) ≅ 𝟙_ C ⊙ 𝟙_ C :=
    (tensor C).mapIso (Iso.prod (λ⊙_ (𝟙_ C)) (Iso.refl (𝟙_ C ⊙ 𝟙_ C))) ≪≫ λ_ (𝟙_ C ⊙ 𝟙_ C)
  let eR : (𝟙_ C ⊗ 𝟙_ C) ⊙ (𝟙_ C ⊗ 𝟙_ C) ≅ 𝟙_ C ⊙ 𝟙_ C :=
    (circBifunctor C).mapIso (Iso.prod (λ_ (𝟙_ C)) (λ_ (𝟙_ C)))
  have heq : η_ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) = (eL ≪≫ eR.symm).hom :=
    (Iso.eq_comp_inv eR).mpr (interchange_tensorUnit_comp_circHom_leftUnitor C)
  { hom := η_ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C), inv := (eL ≪≫ eR.symm).inv
    hom_inv_id := by rw [heq, Iso.hom_inv_id]
    inv_hom_id := by rw [heq, Iso.inv_hom_id] }

variable (C) in
/-- Forward morphism of `CategoryTheory.interchangeTensorUnitIso C` is the unit interchange. -/
lemma interchangeTensorUnitIso_def [IsTwoFoldMonoidal C] :
    (interchangeTensorUnitIso C).hom = η_ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) := rfl

end SharedUnitEnd

end CategoryTheory
