/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# General Subcategories

This module formalizes general (not necessarily full or wide) subcategories `K'` of a category
`K` specified by compatible object and morphism predicates, together with:

1. **General subcategories and induced category structure**: `PaperLib.CategoryTheory.Subcategory`,
   the subtype category `K'.Obj` (`PaperLib.CategoryTheory.Subcategory.instCategory`), and the
   faithful inclusion functor `K'.inclusion : K'.Obj ⥤ K`
   (`PaperLib.CategoryTheory.Subcategory.instFaithfulInclusion`).
2. **Order structure and extremal bounds**: the partial order, top, bottom, and binary meet on
   `PaperLib.CategoryTheory.Subcategory K` (`instPartialOrder`, `instOrderTop`, `instOrderBot`,
   `instSemilatticeInf`).
3. **Full and wide subcategory embeddings**: canonical embeddings
   `PaperLib.CategoryTheory.Subcategory.ofObjectProperty` and
   `PaperLib.CategoryTheory.Subcategory.ofMorphismProperty` from `ObjectProperty K` and
   multiplicative `MorphismProperty K` into `PaperLib.CategoryTheory.Subcategory K`, equivalence
   with `P.FullSubcategory`, strict monotonicity, object surjectivity, and fullness
   characterizations.

## Main declarations

- `PaperLib.CategoryTheory.Subcategory`, `PaperLib.CategoryTheory.Subcategory.Obj`,
  `PaperLib.CategoryTheory.Subcategory.Hom`,
  `PaperLib.CategoryTheory.Subcategory.instCategory`,
  `PaperLib.CategoryTheory.Subcategory.inclusion`,
  `PaperLib.CategoryTheory.Subcategory.instFaithfulInclusion`
- `PaperLib.CategoryTheory.Subcategory.instPartialOrder`,
  `PaperLib.CategoryTheory.Subcategory.instOrderTop`,
  `PaperLib.CategoryTheory.Subcategory.instOrderBot`,
  `PaperLib.CategoryTheory.Subcategory.instSemilatticeInf`
- `PaperLib.CategoryTheory.Subcategory.ofObjectProperty`,
  `PaperLib.CategoryTheory.Subcategory.instFullInclusionOfObjectProperty`,
  `PaperLib.CategoryTheory.Subcategory.fullSubcategoryEquivOfObjectProperty`,
  `PaperLib.CategoryTheory.Subcategory.ofObjectProperty_strictMono`,
  `PaperLib.CategoryTheory.Subcategory.ofMorphismProperty`,
  `PaperLib.CategoryTheory.Subcategory.inclusion_ofMorphismProperty_obj_surjective`,
  `PaperLib.CategoryTheory.Subcategory.inclusion_ofMorphismProperty_full_iff`

## References

* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer-Verlag, New York, 1971, DOI `10.1007/978-1-4612-9839-7`.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications 50, Cambridge University Press, 1994, ISBN 0-521-44178-1,
  DOI `10.1017/cbo9780511525858`.
* J. Adámek, H. Herrlich, and G. E. Strecker, *Abstract and Concrete Categories: The Joy of Cats*,
  John Wiley & Sons, New York, 1990.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- A general (not necessarily full or wide) subcategory of a category `C`, specified by an
object predicate `obj` and a morphism predicate `hom` compatible with endpoints, identities, and
composition. -/
@[ext]
structure Subcategory where
  /-- Set selecting the objects of the subcategory. -/
  obj : Set C
  /-- Set selecting the morphisms of the subcategory. -/
  hom : ∀ {X Y : C}, Set (X ⟶ Y)
  /-- Domain of every selected morphism is a selected object. -/
  obj_of_hom_left : ∀ {X Y : C} {f : X ⟶ Y}, f ∈ hom → X ∈ obj
  /-- Codomain of every selected morphism is a selected object. -/
  obj_of_hom_right : ∀ {X Y : C} {f : X ⟶ Y}, f ∈ hom → Y ∈ obj
  /-- Every selected object has its identity morphism selected. -/
  id_mem : ∀ {X : C}, X ∈ obj → 𝟙 X ∈ hom
  /-- Selected morphisms are closed under composition. -/
  comp_mem : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, f ∈ hom → g ∈ hom → f ≫ g ∈ hom

namespace Subcategory

variable {C}

section InducedCategory

variable (K' : Subcategory C)

/-- The subtype of objects belonging to a subcategory `K'`. -/
abbrev Obj : Type u :=
  { X : C // X ∈ K'.obj }

/-- The subtype of morphisms in `K'` between two objects `X, Y : K'.Obj`. -/
abbrev Hom (X Y : K'.Obj) : Type v :=
  { f : X.1 ⟶ Y.1 // f ∈ K'.hom }

/-- Every subcategory `K'` inherits a canonical category structure from the ambient category. -/
instance instCategory : Category.{v} K'.Obj where
  Hom X Y := K'.Hom X Y
  id X := ⟨𝟙 X.1, K'.id_mem X.2⟩
  comp f g := ⟨f.1 ≫ g.1, K'.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Two morphisms in a subcategory `K'.Obj` are equal if their underlying morphisms in `C` are
equal. -/
@[ext]
lemma hom_ext {X Y : K'.Obj} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

@[simp]
lemma id_val (X : K'.Obj) : (𝟙 X : K'.Hom X X).1 = 𝟙 X.1 := rfl

@[simp]
lemma comp_val {X Y Z : K'.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- The canonical inclusion functor from a subcategory `K'.Obj` into the ambient category `C`. -/
@[expose]
def inclusion : K'.Obj ⥤ C where
  obj X := X.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma inclusion_obj (X : K'.Obj) : K'.inclusion.obj X = X.1 := rfl

@[simp]
lemma inclusion_map {X Y : K'.Obj} (f : X ⟶ Y) : K'.inclusion.map f = f.1 := rfl

/-- The canonical inclusion functor `K'.inclusion : K'.Obj ⥤ C` is faithful. -/
instance instFaithfulInclusion : K'.inclusion.Faithful where
  map_injective h := Subtype.ext h

end InducedCategory

section OrderStructure

/-- Inclusion order on subcategories of `C`: `K₁ ≤ K₂` holds when every object and morphism in `K₁`
also belongs to `K₂`. -/
instance instPartialOrder : PartialOrder (Subcategory C) where
  le K₁ K₂ := K₁.obj ⊆ K₂.obj ∧ ∀ {X Y : C}, K₁.hom (X := X) (Y := Y) ⊆ K₂.hom
  le_refl K := ⟨Set.Subset.rfl, fun {_ _} ↦ Set.Subset.rfl⟩
  le_trans K₁ K₂ K₃ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun {_ _} ↦ h₁₂.2.trans h₂₃.2⟩
  le_antisymm K₁ K₂ h₁₂ h₂₁ := by
    ext X Y f
    · exact ⟨fun h ↦ h₁₂.1 h, fun h ↦ h₂₁.1 h⟩
    · exact ⟨fun h ↦ h₁₂.2 h, fun h ↦ h₂₁.2 h⟩

lemma le_iff {K₁ K₂ : Subcategory C} :
    K₁ ≤ K₂ ↔ K₁.obj ⊆ K₂.obj ∧ ∀ {X Y : C}, K₁.hom (X := X) (Y := Y) ⊆ K₂.hom :=
  Iff.rfl

/-- The ambient category `C` viewed as the greatest subcategory of itself. -/
instance instOrderTop : OrderTop (Subcategory C) where
  top :=
    { obj := Set.univ
      hom := Set.univ
      obj_of_hom_left := fun _ ↦ trivial
      obj_of_hom_right := fun _ ↦ trivial
      id_mem := fun _ ↦ trivial
      comp_mem := fun _ _ ↦ trivial }
  le_top _ := ⟨Set.subset_univ _, fun {_ _} ↦ Set.subset_univ _⟩

@[simp]
lemma top_obj (X : C) : X ∈ (⊤ : Subcategory C).obj := trivial

@[simp]
lemma top_hom {X Y : C} (f : X ⟶ Y) : f ∈ (⊤ : Subcategory C).hom := trivial

/-- The empty subcategory of `C` with no objects and no morphisms. -/
instance instOrderBot : OrderBot (Subcategory C) where
  bot :=
    { obj := ∅
      hom := ∅
      obj_of_hom_left := fun h ↦ False.elim h
      obj_of_hom_right := fun h ↦ False.elim h
      id_mem := fun h ↦ False.elim h
      comp_mem := fun h _ ↦ False.elim h }
  bot_le _ := ⟨Set.empty_subset _, fun {_ _} ↦ Set.empty_subset _⟩

@[simp]
lemma bot_obj (X : C) : X ∉ (⊥ : Subcategory C).obj := id

@[simp]
lemma bot_hom {X Y : C} (f : X ⟶ Y) : f ∉ (⊥ : Subcategory C).hom := id

/-- Intersection (greatest lower bound) of two subcategories of `C`. -/
instance instSemilatticeInf : SemilatticeInf (Subcategory C) where
  inf K₁ K₂ :=
    { obj := K₁.obj ∩ K₂.obj
      hom := fun {X Y} ↦ K₁.hom (X := X) (Y := Y) ∩ K₂.hom
      obj_of_hom_left := fun hf ↦ ⟨K₁.obj_of_hom_left hf.1, K₂.obj_of_hom_left hf.2⟩
      obj_of_hom_right := fun hf ↦ ⟨K₁.obj_of_hom_right hf.1, K₂.obj_of_hom_right hf.2⟩
      id_mem := fun hX ↦ ⟨K₁.id_mem hX.1, K₂.id_mem hX.2⟩
      comp_mem := fun hf hg ↦ ⟨K₁.comp_mem hf.1 hg.1, K₂.comp_mem hf.2 hg.2⟩ }
  inf_le_left _ _ := ⟨Set.inter_subset_left, fun {_ _} ↦ Set.inter_subset_left⟩
  inf_le_right _ _ := ⟨Set.inter_subset_right, fun {_ _} ↦ Set.inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ :=
    ⟨Set.subset_inter h₁.1 h₂.1, fun {_ _} ↦ Set.subset_inter h₁.2 h₂.2⟩

@[simp]
lemma inf_obj (K₁ K₂ : Subcategory C) (X : C) :
    X ∈ (K₁ ⊓ K₂).obj ↔ X ∈ K₁.obj ∧ X ∈ K₂.obj := Iff.rfl

@[simp]
lemma inf_hom (K₁ K₂ : Subcategory C) {X Y : C} (f : X ⟶ Y) :
    f ∈ (K₁ ⊓ K₂).hom ↔ f ∈ K₁.hom ∧ f ∈ K₂.hom := Iff.rfl

end OrderStructure

section FullAndWide

/-- The full subcategory of `C` associated to an `ObjectProperty C`. -/
@[expose]
def ofObjectProperty (P : ObjectProperty C) : Subcategory C where
  obj := { X | P X }
  hom {X Y} := { _f | P X ∧ P Y }
  obj_of_hom_left h := h.1
  obj_of_hom_right h := h.2
  id_mem h := ⟨h, h⟩
  comp_mem hf hg := ⟨hf.1, hg.2⟩

@[simp]
lemma ofObjectProperty_obj (P : ObjectProperty C) (X : C) :
    X ∈ (ofObjectProperty P).obj ↔ P X := Iff.rfl

@[simp]
lemma ofObjectProperty_hom (P : ObjectProperty C) {X Y : C} (f : X ⟶ Y) :
    f ∈ (ofObjectProperty P).hom ↔ P X ∧ P Y := Iff.rfl

/-- The inclusion functor of `Subcategory.ofObjectProperty P` is full. -/
instance instFullInclusionOfObjectProperty (P : ObjectProperty C) :
    (ofObjectProperty P).inclusion.Full where
  map_surjective {X Y} f := ⟨⟨f, ⟨X.2, Y.2⟩⟩, rfl⟩

/-- Canonical equivalence between `(Subcategory.ofObjectProperty P).Obj` and Mathlib's
`P.FullSubcategory`. -/
@[expose]
def fullSubcategoryEquivOfObjectProperty (P : ObjectProperty C) :
    (ofObjectProperty P).Obj ≌ P.FullSubcategory where
  functor :=
    { obj := fun X ↦ ⟨X.1, X.2⟩
      map := fun f ↦ ObjectProperty.homMk f.1 }
  inverse :=
    { obj := fun X ↦ ⟨X.1, X.2⟩
      map := @fun X Y f ↦ ⟨f.hom, ⟨X.2, Y.2⟩⟩ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)

/-- The assignment `P ↦ Subcategory.ofObjectProperty P` is strictly monotone on object
properties. -/
theorem ofObjectProperty_strictMono :
    StrictMono (ofObjectProperty (C := C)) := by
  intro P Q hPQ
  refine ⟨⟨fun _ hX ↦ hPQ.1 _ hX, fun {_ _} _ hf ↦ ⟨hPQ.1 _ hf.1, hPQ.1 _ hf.2⟩⟩, ?_⟩
  intro hQP
  exact hPQ.2 fun _ hX ↦ hQP.1 hX

/-- The wide subcategory of `C` associated to a multiplicative `MorphismProperty C`. -/
@[expose]
def ofMorphismProperty (Q : MorphismProperty C) [Q.IsMultiplicative] : Subcategory C where
  obj := Set.univ
  hom := { f | Q f }
  obj_of_hom_left _ := trivial
  obj_of_hom_right _ := trivial
  id_mem {X} _ := Q.id_mem X
  comp_mem hf hg := Q.comp_mem _ _ hf hg

@[simp]
lemma ofMorphismProperty_obj (Q : MorphismProperty C) [Q.IsMultiplicative] (X : C) :
    X ∈ (ofMorphismProperty Q).obj := trivial

@[simp]
lemma ofMorphismProperty_hom (Q : MorphismProperty C) [Q.IsMultiplicative]
    {X Y : C} (f : X ⟶ Y) :
    f ∈ (ofMorphismProperty Q).hom ↔ Q f := Iff.rfl

/-- The inclusion functor of a wide subcategory `Subcategory.ofMorphismProperty Q` is surjective
on objects. -/
theorem inclusion_ofMorphismProperty_obj_surjective
    (Q : MorphismProperty C) [Q.IsMultiplicative] :
    Function.Surjective (ofMorphismProperty Q).inclusion.obj :=
  fun X ↦ ⟨⟨X, trivial⟩, rfl⟩

/-- The inclusion functor of a wide subcategory `Subcategory.ofMorphismProperty Q` is full if and
only if `Q` holds on every morphism in `C`. -/
theorem inclusion_ofMorphismProperty_full_iff
    (Q : MorphismProperty C) [Q.IsMultiplicative] :
    (ofMorphismProperty Q).inclusion.Full ↔ ∀ {X Y : C} (f : X ⟶ Y), Q f := by
  refine ⟨fun hfull X Y f ↦ ?_, fun hQ ↦ ⟨fun {X Y} f ↦ ⟨⟨f, hQ f⟩, rfl⟩⟩⟩
  obtain ⟨⟨g, hg⟩, hgf⟩ := hfull.map_surjective (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) f
  exact hgf ▸ hg

end FullAndWide

end Subcategory

end PaperLib.CategoryTheory
