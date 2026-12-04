/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Category.PartOrd

/-!
# Locally Ordered Categories and Lax, Oplax, and Strict Functors

This module develops locally ordered categories (poset-enriched categories, also called ordered
categories or $\frac{3}{2}$-categories in the categorical literature), their discrete, horizontal,
vertical, and double duals, lax, oplax, and strict functors between them, and the canonical
pointwise order enrichment on `PartOrd`, all under standard Lean axioms.

## Main definitions

* `CategoryTheory.LocallyOrderedCategory`: typeclass equipping a category `C` with partial orders
  on all hom-sets compatible with composition.
* `CategoryTheory.DiscreteLocallyOrdered`: wrapper equipping any ordinary category with discrete
  partial orders (`f ≤ g ↔ f = g`) on hom-sets.
* `CategoryTheory.VertDual`, `CategoryTheory.DoubleDual`: the vertical dual (reversing hom-set
  orders) and double dual `(VertDual C)ᵒᵖ` (reversing both arrow direction and hom-set orders).
* `CategoryTheory.LaxLocallyOrderedFunctor`, `CategoryTheory.OplaxLocallyOrderedFunctor`,
  `CategoryTheory.StrictLocallyOrderedFunctor`: lax, oplax, and strict functors between locally
  ordered categories, with identity and composition operations.

## Main results

* `CategoryTheory.comp_mono`, `CategoryTheory.comp_mono_left`, `CategoryTheory.comp_mono_right`:
  two-sided monotonicity and left/right whiskering in a locally ordered category.
* `CategoryTheory.DiscreteLocallyOrdered.instLocallyOrderedCategory`: every ordinary category
  becomes a locally ordered category under discrete hom-orders.
* `CategoryTheory.instLocallyOrderedCategoryOp`,
  `CategoryTheory.VertDual.instLocallyOrderedCategoryVertDual`: horizontal and vertical duality
  for locally ordered categories.
* `CategoryTheory.StrictLocallyOrderedFunctor.ofLaxOplax`,
  `CategoryTheory.LaxLocallyOrderedFunctor.toStrictOfOplax`,
  `CategoryTheory.OplaxLocallyOrderedFunctor.toStrictOfLax`: antisymmetry characterization of
  strict locally ordered functors as simultaneously lax and oplax.
* `CategoryTheory.instLocallyOrderedCategoryPartOrd`,
  `CategoryTheory.exists_lt_hom_partOrd_bool`: the canonical locally ordered category structure on
  `PartOrd` with pointwise order on monotone maps, together with a non-degeneracy witness on
  `Bool`.

## References

* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications, vol. 50, Cambridge University Press, 1994,
  doi:10.1017/CBO9780511525858, ISBN 0-521-44178-1.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Mathematical Society Lecture
  Note Series, vol. 64, Cambridge University Press, 1982, ISBN 0-521-28702-2.
* M. Wand, *Fixed-point constructions in order-enriched categories*, Theoretical Computer Science
  8 (1979), no. 1, 13–30, doi:10.1016/0304-3975(79)90053-7.
* S. Lack, *A 2-Categories Companion*, in *Towards Higher Categories*, IMA Volumes in Mathematics
  and its Applications, vol. 152, Springer, 2010, pp. 105–191, doi:10.1007/978-1-4419-1524-5_4.

## Tags

locally ordered category, poset-enriched category, order-enriched category, lax functor,
oplax functor, strict functor
-/

namespace CategoryTheory

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

section LocallyOrderedCategory

/-- A locally ordered category (poset-enriched category) is a category whose hom-sets carry
partial orders preserved by composition in both arguments. -/
class LocallyOrderedCategory (C : Type u) [Category.{v} C] where
  /-- The partial order on each hom-set `X ⟶ Y`. -/
  homOrder (X Y : C) : PartialOrder (X ⟶ Y)
  /-- Composition is monotone in both arguments. -/
  comp_mono : ∀ {X Y Z : C} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z},
    (homOrder X Y).le f₁ f₂ → (homOrder Y Z).le g₁ g₂ →
      (homOrder X Z).le (f₁ ≫ g₁) (f₂ ≫ g₂)

/-- Scoped `PartialOrder` instance on hom-sets of a locally ordered category (active whenever
`CategoryTheory` is open). -/
scoped instance instPartialOrderHom (C : Type u) [Category.{v} C] [LocallyOrderedCategory C]
    (X Y : C) : PartialOrder (X ⟶ Y) :=
  LocallyOrderedCategory.homOrder X Y

section Lemmas

variable {C : Type u} [Category.{v} C] [LocallyOrderedCategory C]

/-- Composition in a locally ordered category is monotone in both arguments. -/
@[gcongr]
theorem comp_mono {X Y Z : C} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ ≫ g₁ ≤ f₂ ≫ g₂ :=
  LocallyOrderedCategory.comp_mono hf hg

/-- Left whiskering is monotone in a locally ordered category. -/
@[gcongr]
theorem comp_mono_left {X Y Z : C} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z} (hg : g₁ ≤ g₂) :
    f ≫ g₁ ≤ f ≫ g₂ :=
  comp_mono le_rfl hg

/-- Right whiskering is monotone in a locally ordered category. -/
@[gcongr]
theorem comp_mono_right {X Y Z : C} {f₁ f₂ : X ⟶ Y} (hf : f₁ ≤ f₂) (g : Y ⟶ Z) :
    f₁ ≫ g ≤ f₂ ≫ g :=
  comp_mono hf le_rfl

end Lemmas

section Discrete

/-- Wrapper equipping any category `C` with the discrete locally ordered category structure,
where `f ≤ g ↔ f = g`. -/
structure DiscreteLocallyOrdered (C : Type u) where
  /-- Wrap an object of `C` as an object of `DiscreteLocallyOrdered C`. -/
  of ::
  /-- The underlying object in `C`. -/
  unop : C

namespace DiscreteLocallyOrdered

/-- Morphisms in `DiscreteLocallyOrdered C` are morphisms in `C`. -/
structure Hom {C : Type u} [Quiver.{v} C] (X Y : DiscreteLocallyOrdered C) where
  /-- The underlying morphism in `C`. -/
  toHom : X.unop ⟶ Y.unop

/-- The category structure on `DiscreteLocallyOrdered C`, inherited from `C`. -/
instance instCategory {C : Type u} [Category.{v} C] :
    Category.{v} (DiscreteLocallyOrdered C) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.unop⟩
  comp f g := ⟨f.toHom ≫ g.toHom⟩
  id_comp f := by cases f; exact congrArg Hom.mk (Category.id_comp _)
  comp_id f := by cases f; exact congrArg Hom.mk (Category.comp_id _)
  assoc f g h := by cases f; cases g; cases h; exact congrArg Hom.mk (Category.assoc _ _ _)

@[ext]
lemma hom_ext {C : Type u} [Category.{v} C] {X Y : DiscreteLocallyOrdered C}
    {f g : X ⟶ Y} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; exact congrArg Hom.mk h

@[simp]
lemma id_toHom {C : Type u} [Category.{v} C] (X : DiscreteLocallyOrdered C) :
    (𝟙 X : X ⟶ X).toHom = 𝟙 X.unop := rfl

@[simp]
lemma comp_toHom {C : Type u} [Category.{v} C] {X Y Z : DiscreteLocallyOrdered C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- The discrete locally ordered category structure on `DiscreteLocallyOrdered C`. -/
instance instLocallyOrderedCategory {C : Type u} [Category.{v} C] :
    LocallyOrderedCategory (DiscreteLocallyOrdered C) where
  homOrder _ _ :=
    { le := (· = ·)
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
      le_antisymm := fun _ _ h _ ↦ h }
  comp_mono hf hg := congrArg₂ (· ≫ ·) hf hg

@[simp]
lemma le_iff {C : Type u} [Category.{v} C] {X Y : DiscreteLocallyOrdered C} (f g : X ⟶ Y) :
    f ≤ g ↔ f = g := Iff.rfl

end DiscreteLocallyOrdered

end Discrete

section Duals

/-- The horizontal dual `Cᵒᵖ` of a locally ordered category inherits the same hom-set orderings
on reversed arrows. -/
instance instLocallyOrderedCategoryOp (C : Type u) [Category.{v} C]
    [LocallyOrderedCategory C] : LocallyOrderedCategory Cᵒᵖ where
  homOrder X Y := PartialOrder.lift (Quiver.Hom.unop : (X ⟶ Y) → (Y.unop ⟶ X.unop))
    Quiver.Hom.unop_inj
  comp_mono hf hg := comp_mono hg hf

@[simp]
lemma op_le_iff {C : Type u} [Category.{v} C] [LocallyOrderedCategory C]
    {X Y : Cᵒᵖ} (f g : X ⟶ Y) :
    f ≤ g ↔ f.unop ≤ g.unop := Iff.rfl

/-- Equivalence of hom-set inequality under `.op`. -/
theorem hom_op_le_iff {C : Type u} [Category.{v} C] [LocallyOrderedCategory C]
    {X Y : C} (f g : X ⟶ Y) :
    f.op ≤ g.op ↔ f ≤ g := Iff.rfl

/-- The vertical dual of a locally ordered category `C`, obtained by reversing the partial order
on each hom-set while keeping objects and morphism direction unchanged. -/
structure VertDual (C : Type u) where
  /-- Wrap an object of `C` as an object of `VertDual C`. -/
  of ::
  /-- Unwrap an object of `VertDual C` to `C`. -/
  unVert : C

namespace VertDual

/-- Morphisms in `VertDual C` are morphisms in `C`. -/
structure Hom {C : Type u} [Quiver.{v} C] (X Y : VertDual C) where
  /-- The underlying morphism in `C`. -/
  toHom : X.unVert ⟶ Y.unVert

/-- The category structure on `VertDual C`, inherited from `C` with the same arrow direction. -/
instance instCategory {C : Type u} [Category.{v} C] : Category.{v} (VertDual C) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.unVert⟩
  comp f g := ⟨f.toHom ≫ g.toHom⟩
  id_comp f := by cases f; exact congrArg Hom.mk (Category.id_comp _)
  comp_id f := by cases f; exact congrArg Hom.mk (Category.comp_id _)
  assoc f g h := by cases f; cases g; cases h; exact congrArg Hom.mk (Category.assoc _ _ _)

/-- Wrap a morphism of `C` as a morphism in `VertDual C`. -/
@[expose]
def ofHom {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : of X ⟶ of Y :=
  ⟨f⟩

@[ext]
lemma hom_ext {C : Type u} [Category.{v} C] {X Y : VertDual C} {f g : X ⟶ Y}
    (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; exact congrArg Hom.mk h

@[simp]
lemma toHom_ofHom {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (ofHom f).toHom = f := rfl

@[simp]
lemma ofHom_toHom {C : Type u} [Category.{v} C] {X Y : VertDual C} (f : X ⟶ Y) :
    (⟨f.toHom⟩ : X ⟶ Y) = f := rfl

@[simp]
lemma id_toHom {C : Type u} [Category.{v} C] (X : VertDual C) :
    (𝟙 X : X ⟶ X).toHom = 𝟙 X.unVert := rfl

@[simp]
lemma comp_toHom {C : Type u} [Category.{v} C] {X Y Z : VertDual C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- The locally ordered category structure on `VertDual C`, reversing the hom-set ordering. -/
instance instLocallyOrderedCategoryVertDual (C : Type u) [Category.{v} C]
    [LocallyOrderedCategory C] : LocallyOrderedCategory (VertDual C) where
  homOrder X Y := PartialOrder.lift
    (fun (f : X ⟶ Y) ↦ OrderDual.toDual f.toHom)
    (fun _ _ h ↦ hom_ext (OrderDual.toDual.injective h))
  comp_mono hf hg := comp_mono (C := C) hf hg

@[simp]
lemma le_iff {C : Type u} [Category.{v} C] [LocallyOrderedCategory C]
    {X Y : VertDual C} (f g : X ⟶ Y) :
    f ≤ g ↔ g.toHom ≤ f.toHom := Iff.rfl

/-- Characterization of order between wrapped morphisms in `VertDual C`. -/
theorem ofHom_le_iff {C : Type u} [Category.{v} C] [LocallyOrderedCategory C]
    {X Y : C} (f g : X ⟶ Y) :
    ofHom f ≤ ofHom g ↔ g ≤ f := Iff.rfl

end VertDual

/-- The double dual of a locally ordered category, reversing both arrow direction and hom-set
orderings. -/
abbrev DoubleDual (C : Type u) := (VertDual C)ᵒᵖ

namespace DoubleDual

/-- Characterization of hom-set inequality in `DoubleDual C`. -/
theorem le_iff {C : Type u} [Category.{v} C] [LocallyOrderedCategory C]
    {X Y : DoubleDual C} (f g : X ⟶ Y) :
    f ≤ g ↔ g.unop.toHom ≤ f.unop.toHom := Iff.rfl

end DoubleDual

end Duals

end LocallyOrderedCategory

section Functors

/-- A lax functor between locally ordered categories preserves the hom-order and relaxes the
identity and composition laws to `𝟙 (obj X) ≤ map (𝟙 X)` and `map f ≫ map g ≤ map (f ≫ g)`. -/
structure LaxLocallyOrderedFunctor
    (C : Type u₁) [Category.{v₁} C] [LocallyOrderedCategory C]
    (D : Type u₂) [Category.{v₂} D] [LocallyOrderedCategory D] where
  /-- Action on objects. -/
  obj : C → D
  /-- Action on morphisms. -/
  map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y)
  /-- Monotonicity on hom-sets. -/
  map_mono : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → map f ≤ map g
  /-- Lax identity law. -/
  id_le_map_id : ∀ X : C, 𝟙 (obj X) ≤ map (𝟙 X)
  /-- Lax composition law. -/
  comp_le_map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map f ≫ map g ≤ map (f ≫ g)

namespace LaxLocallyOrderedFunctor

section

variable {C : Type u₁} [Category.{v₁} C] [LocallyOrderedCategory C]
  {D : Type u₂} [Category.{v₂} D] [LocallyOrderedCategory D]

@[ext (iff := false)]
lemma ext {F G : LaxLocallyOrderedFunctor C D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y} (f : X ⟶ Y),
      F.map f = eqToHom (hobj X) ≫ G.map f ≫ eqToHom (hobj Y).symm) :
    F = G := by
  obtain ⟨o₁, m₁, _, _, _⟩ := F
  obtain ⟨o₂, m₂, _, _, _⟩ := G
  obtain rfl : o₁ = o₂ := funext hobj
  have hm : @m₁ = @m₂ := by
    funext X Y f
    simpa using hmap f
  subst hm
  rfl

end

variable (C : Type u₁) [Category.{v₁} C] [LocallyOrderedCategory C]

/-- The identity lax functor on `C`. -/
@[expose]
def id : LaxLocallyOrderedFunctor C C where
  obj X := X
  map f := f
  map_mono h := h
  id_le_map_id _ := le_rfl
  comp_le_map_comp _ _ := le_rfl

variable {C}

@[simp]
lemma id_obj (X : C) : (LaxLocallyOrderedFunctor.id C).obj X = X := rfl

@[simp]
lemma id_map {X Y : C} (f : X ⟶ Y) : (LaxLocallyOrderedFunctor.id C).map f = f := rfl

section Comp

variable {D : Type u₂} [Category.{v₂} D] [LocallyOrderedCategory D]
  {E : Type u₃} [Category.{v₃} E] [LocallyOrderedCategory E]
  {K : Type u₄} [Category.{v₄} K] [LocallyOrderedCategory K]

/-- Composition of lax functors between locally ordered categories. -/
@[expose]
def comp (F : LaxLocallyOrderedFunctor C D) (G : LaxLocallyOrderedFunctor D E) :
    LaxLocallyOrderedFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_mono h := G.map_mono (F.map_mono h)
  id_le_map_id X := (G.id_le_map_id (F.obj X)).trans (G.map_mono (F.id_le_map_id X))
  comp_le_map_comp f g :=
    (G.comp_le_map_comp (F.map f) (F.map g)).trans (G.map_mono (F.comp_le_map_comp f g))

@[simp]
lemma comp_obj (F : LaxLocallyOrderedFunctor C D) (G : LaxLocallyOrderedFunctor D E) (X : C) :
    (F.comp G).obj X = G.obj (F.obj X) := rfl

@[simp]
lemma comp_map (F : LaxLocallyOrderedFunctor C D) (G : LaxLocallyOrderedFunctor D E)
    {X Y : C} (f : X ⟶ Y) :
    (F.comp G).map f = G.map (F.map f) := rfl

/-- Left unit law for composition of lax functors. -/
theorem id_comp (F : LaxLocallyOrderedFunctor C D) :
    (LaxLocallyOrderedFunctor.id C).comp F = F := rfl

/-- Right unit law for composition of lax functors. -/
theorem comp_id (F : LaxLocallyOrderedFunctor C D) :
    F.comp (LaxLocallyOrderedFunctor.id D) = F := rfl

/-- Associativity of composition of lax functors. -/
theorem comp_assoc (F : LaxLocallyOrderedFunctor C D) (G : LaxLocallyOrderedFunctor D E)
    (H : LaxLocallyOrderedFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end Comp

end LaxLocallyOrderedFunctor

/-- An oplax functor between locally ordered categories preserves the hom-order and relaxes the
identity and composition laws to `map (𝟙 X) ≤ 𝟙 (obj X)` and `map (f ≫ g) ≤ map f ≫ map g`. -/
structure OplaxLocallyOrderedFunctor
    (C : Type u₁) [Category.{v₁} C] [LocallyOrderedCategory C]
    (D : Type u₂) [Category.{v₂} D] [LocallyOrderedCategory D] where
  /-- Action on objects. -/
  obj : C → D
  /-- Action on morphisms. -/
  map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y)
  /-- Monotonicity on hom-sets. -/
  map_mono : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → map f ≤ map g
  /-- Oplax identity law. -/
  map_id_le_id : ∀ X : C, map (𝟙 X) ≤ 𝟙 (obj X)
  /-- Oplax composition law. -/
  map_comp_le_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map (f ≫ g) ≤ map f ≫ map g

namespace OplaxLocallyOrderedFunctor

section

variable {C : Type u₁} [Category.{v₁} C] [LocallyOrderedCategory C]
  {D : Type u₂} [Category.{v₂} D] [LocallyOrderedCategory D]

@[ext (iff := false)]
lemma ext {F G : OplaxLocallyOrderedFunctor C D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y} (f : X ⟶ Y),
      F.map f = eqToHom (hobj X) ≫ G.map f ≫ eqToHom (hobj Y).symm) :
    F = G := by
  obtain ⟨o₁, m₁, _, _, _⟩ := F
  obtain ⟨o₂, m₂, _, _, _⟩ := G
  obtain rfl : o₁ = o₂ := funext hobj
  have hm : @m₁ = @m₂ := by
    funext X Y f
    simpa using hmap f
  subst hm
  rfl

end

variable (C : Type u₁) [Category.{v₁} C] [LocallyOrderedCategory C]

/-- The identity oplax functor on `C`. -/
@[expose]
def id : OplaxLocallyOrderedFunctor C C where
  obj X := X
  map f := f
  map_mono h := h
  map_id_le_id _ := le_rfl
  map_comp_le_comp _ _ := le_rfl

variable {C}

@[simp]
lemma id_obj (X : C) : (OplaxLocallyOrderedFunctor.id C).obj X = X := rfl

@[simp]
lemma id_map {X Y : C} (f : X ⟶ Y) : (OplaxLocallyOrderedFunctor.id C).map f = f := rfl

section Comp

variable {D : Type u₂} [Category.{v₂} D] [LocallyOrderedCategory D]
  {E : Type u₃} [Category.{v₃} E] [LocallyOrderedCategory E]
  {K : Type u₄} [Category.{v₄} K] [LocallyOrderedCategory K]

/-- Composition of oplax functors between locally ordered categories. -/
@[expose]
def comp (F : OplaxLocallyOrderedFunctor C D) (G : OplaxLocallyOrderedFunctor D E) :
    OplaxLocallyOrderedFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_mono h := G.map_mono (F.map_mono h)
  map_id_le_id X := (G.map_mono (F.map_id_le_id X)).trans (G.map_id_le_id (F.obj X))
  map_comp_le_comp f g :=
    (G.map_mono (F.map_comp_le_comp f g)).trans (G.map_comp_le_comp (F.map f) (F.map g))

@[simp]
lemma comp_obj (F : OplaxLocallyOrderedFunctor C D) (G : OplaxLocallyOrderedFunctor D E)
    (X : C) :
    (F.comp G).obj X = G.obj (F.obj X) := rfl

@[simp]
lemma comp_map (F : OplaxLocallyOrderedFunctor C D) (G : OplaxLocallyOrderedFunctor D E)
    {X Y : C} (f : X ⟶ Y) :
    (F.comp G).map f = G.map (F.map f) := rfl

/-- Left unit law for composition of oplax functors. -/
theorem id_comp (F : OplaxLocallyOrderedFunctor C D) :
    (OplaxLocallyOrderedFunctor.id C).comp F = F := rfl

/-- Right unit law for composition of oplax functors. -/
theorem comp_id (F : OplaxLocallyOrderedFunctor C D) :
    F.comp (OplaxLocallyOrderedFunctor.id D) = F := rfl

/-- Associativity of composition of oplax functors. -/
theorem comp_assoc (F : OplaxLocallyOrderedFunctor C D) (G : OplaxLocallyOrderedFunctor D E)
    (H : OplaxLocallyOrderedFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end Comp

end OplaxLocallyOrderedFunctor

/-- A strict functor between locally ordered categories is an ordinary functor that preserves the
partial orders on hom-sets. -/
structure StrictLocallyOrderedFunctor
    (C : Type u₁) [Category.{v₁} C] [LocallyOrderedCategory C]
    (D : Type u₂) [Category.{v₂} D] [LocallyOrderedCategory D] where
  /-- The underlying ordinary functor. -/
  toFunctor : C ⥤ D
  /-- Preservation of hom-set ordering. -/
  map_mono : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → toFunctor.map f ≤ toFunctor.map g

namespace StrictLocallyOrderedFunctor

section

variable {C : Type u₁} [Category.{v₁} C] [LocallyOrderedCategory C]
  {D : Type u₂} [Category.{v₂} D] [LocallyOrderedCategory D]

@[ext]
lemma ext {F G : StrictLocallyOrderedFunctor C D} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G; cases h; rfl

/-- View a strict locally ordered functor as a lax functor. -/
@[expose]
def toLax (F : StrictLocallyOrderedFunctor C D) : LaxLocallyOrderedFunctor C D where
  obj := F.toFunctor.obj
  map := F.toFunctor.map
  map_mono := F.map_mono
  id_le_map_id X := (F.toFunctor.map_id X).ge
  comp_le_map_comp f g := (F.toFunctor.map_comp f g).ge

/-- View a strict locally ordered functor as an oplax functor. -/
@[expose]
def toOplax (F : StrictLocallyOrderedFunctor C D) : OplaxLocallyOrderedFunctor C D where
  obj := F.toFunctor.obj
  map := F.toFunctor.map
  map_mono := F.map_mono
  map_id_le_id X := (F.toFunctor.map_id X).le
  map_comp_le_comp f g := (F.toFunctor.map_comp f g).le

@[simp]
lemma toLax_obj (F : StrictLocallyOrderedFunctor C D) (X : C) :
    F.toLax.obj X = F.toFunctor.obj X := rfl

@[simp]
lemma toLax_map (F : StrictLocallyOrderedFunctor C D) {X Y : C} (f : X ⟶ Y) :
    F.toLax.map f = F.toFunctor.map f := rfl

@[simp]
lemma toOplax_obj (F : StrictLocallyOrderedFunctor C D) (X : C) :
    F.toOplax.obj X = F.toFunctor.obj X := rfl

@[simp]
lemma toOplax_map (F : StrictLocallyOrderedFunctor C D) {X Y : C} (f : X ⟶ Y) :
    F.toOplax.map f = F.toFunctor.map f := rfl

/-- A monotone mapping on objects and morphisms that satisfies both the lax and oplax identity
and composition inequalities is a strict locally ordered functor. -/
@[expose]
def ofLaxOplax
    (obj : C → D) (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (hmono : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → map f ≤ map g)
    (hid_lax : ∀ X : C, 𝟙 (obj X) ≤ map (𝟙 X))
    (hid_oplax : ∀ X : C, map (𝟙 X) ≤ 𝟙 (obj X))
    (hcomp_lax : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map f ≫ map g ≤ map (f ≫ g))
    (hcomp_oplax : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) ≤ map f ≫ map g) :
    StrictLocallyOrderedFunctor C D where
  toFunctor :=
    { obj := obj
      map := map
      map_id := fun X ↦ le_antisymm (hid_oplax X) (hid_lax X)
      map_comp := fun f g ↦ le_antisymm (hcomp_oplax f g) (hcomp_lax f g) }
  map_mono := hmono

end

variable (C : Type u₁) [Category.{v₁} C] [LocallyOrderedCategory C]

/-- The identity strict locally ordered functor on `C`. -/
@[expose]
def id : StrictLocallyOrderedFunctor C C where
  toFunctor := 𝟭 C
  map_mono h := h

variable {C}

@[simp]
lemma id_toFunctor : (StrictLocallyOrderedFunctor.id C).toFunctor = 𝟭 C := rfl

section Comp

variable {D : Type u₂} [Category.{v₂} D] [LocallyOrderedCategory D]
  {E : Type u₃} [Category.{v₃} E] [LocallyOrderedCategory E]
  {K : Type u₄} [Category.{v₄} K] [LocallyOrderedCategory K]

/-- Composition of strict locally ordered functors. -/
@[expose]
def comp (F : StrictLocallyOrderedFunctor C D) (G : StrictLocallyOrderedFunctor D E) :
    StrictLocallyOrderedFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_mono h := G.map_mono (F.map_mono h)

@[simp]
lemma comp_toFunctor (F : StrictLocallyOrderedFunctor C D)
    (G : StrictLocallyOrderedFunctor D E) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

/-- Left unit law for composition of strict locally ordered functors. -/
theorem id_comp (F : StrictLocallyOrderedFunctor C D) :
    (StrictLocallyOrderedFunctor.id C).comp F = F := rfl

/-- Right unit law for composition of strict locally ordered functors. -/
theorem comp_id (F : StrictLocallyOrderedFunctor C D) :
    F.comp (StrictLocallyOrderedFunctor.id D) = F := rfl

/-- Associativity of composition of strict locally ordered functors. -/
theorem comp_assoc (F : StrictLocallyOrderedFunctor C D)
    (G : StrictLocallyOrderedFunctor D E) (H : StrictLocallyOrderedFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end Comp

end StrictLocallyOrderedFunctor

section LaxOplaxStrict

variable {C : Type u₁} [Category.{v₁} C] [LocallyOrderedCategory C]
  {D : Type u₂} [Category.{v₂} D] [LocallyOrderedCategory D]

/-- Upgrade a lax functor to a strict functor when it also satisfies the oplax laws. -/
@[expose]
def LaxLocallyOrderedFunctor.toStrictOfOplax (F : LaxLocallyOrderedFunctor C D)
    (hid : ∀ X : C, F.map (𝟙 X) ≤ 𝟙 (F.obj X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) ≤ F.map f ≫ F.map g) :
    StrictLocallyOrderedFunctor C D :=
  StrictLocallyOrderedFunctor.ofLaxOplax F.obj F.map F.map_mono
    F.id_le_map_id hid F.comp_le_map_comp hcomp

/-- Upgrade an oplax functor to a strict functor when it also satisfies the lax laws. -/
@[expose]
def OplaxLocallyOrderedFunctor.toStrictOfLax (F : OplaxLocallyOrderedFunctor C D)
    (hid : ∀ X : C, 𝟙 (F.obj X) ≤ F.map (𝟙 X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map f ≫ F.map g ≤ F.map (f ≫ g)) :
    StrictLocallyOrderedFunctor C D :=
  StrictLocallyOrderedFunctor.ofLaxOplax F.obj F.map F.map_mono
    hid F.map_id_le_id hcomp F.map_comp_le_comp

@[simp]
lemma LaxLocallyOrderedFunctor.toStrictOfOplax_obj (F : LaxLocallyOrderedFunctor C D)
    (hid : ∀ X : C, F.map (𝟙 X) ≤ 𝟙 (F.obj X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) ≤ F.map f ≫ F.map g)
    (X : C) :
    (F.toStrictOfOplax hid hcomp).toFunctor.obj X = F.obj X := rfl

@[simp]
lemma LaxLocallyOrderedFunctor.toStrictOfOplax_map (F : LaxLocallyOrderedFunctor C D)
    (hid : ∀ X : C, F.map (𝟙 X) ≤ 𝟙 (F.obj X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) ≤ F.map f ≫ F.map g)
    {X Y : C} (f : X ⟶ Y) :
    (F.toStrictOfOplax hid hcomp).toFunctor.map f = F.map f := rfl

@[simp]
lemma OplaxLocallyOrderedFunctor.toStrictOfLax_obj (F : OplaxLocallyOrderedFunctor C D)
    (hid : ∀ X : C, 𝟙 (F.obj X) ≤ F.map (𝟙 X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map f ≫ F.map g ≤ F.map (f ≫ g))
    (X : C) :
    (F.toStrictOfLax hid hcomp).toFunctor.obj X = F.obj X := rfl

@[simp]
lemma OplaxLocallyOrderedFunctor.toStrictOfLax_map (F : OplaxLocallyOrderedFunctor C D)
    (hid : ∀ X : C, 𝟙 (F.obj X) ≤ F.map (𝟙 X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map f ≫ F.map g ≤ F.map (f ≫ g))
    {X Y : C} (f : X ⟶ Y) :
    (F.toStrictOfLax hid hcomp).toFunctor.map f = F.map f := rfl

end LaxOplaxStrict

end Functors

section PartOrdInstance

/-- `PartOrd` forms a locally ordered category under the pointwise partial order on monotone maps
(`f ≤ g ↔ ∀ x, f x ≤ g x`). -/
instance instLocallyOrderedCategoryPartOrd : LocallyOrderedCategory PartOrd.{u} where
  homOrder X Y := PartialOrder.lift (fun f : X ⟶ Y ↦ f.hom) (fun _ _ h ↦ PartOrd.hom_ext h)
  comp_mono {_ _ _ f₁ _ _ g₂} hf hg x :=
    (hg (f₁ x)).trans (g₂.hom.monotone (hf x))

@[simp]
lemma partOrd_le_iff {X Y : PartOrd.{u}} (f g : X ⟶ Y) :
    f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl

/-- Non-degeneracy witness: on the two-element partially ordered set `PartOrd.of Bool`, the
constant-`false`, identity, and constant-`true` monotone endomorphisms satisfy strict inequalities
`const false < 𝟙 < const true`. -/
theorem exists_lt_hom_partOrd_bool :
    let B : PartOrd.{0} := PartOrd.of Bool
    ∃ (f g : B ⟶ B), f < 𝟙 B ∧ 𝟙 B < g := by
  intro B
  let f : B ⟶ B := PartOrd.ofHom ⟨fun _ ↦ false, fun _ _ _ ↦ Bool.false_le _⟩
  let g : B ⟶ B := PartOrd.ofHom ⟨fun _ ↦ true, fun _ _ _ ↦ Bool.le_true _⟩
  refine ⟨f, g, lt_of_le_of_ne (fun _ ↦ Bool.false_le _) fun h ↦ ?_,
    lt_of_le_of_ne (fun _ ↦ Bool.le_true _) fun h ↦ ?_⟩
  · exact Bool.false_ne_true (congrArg (fun k : B ⟶ B ↦ k true) h)
  · exact Bool.false_ne_true (congrArg (fun k : B ⟶ B ↦ k false) h)

end PartOrdInstance

end

end CategoryTheory
