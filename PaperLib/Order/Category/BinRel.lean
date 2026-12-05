module

public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.RelIso.Basic

import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.Image

/-!
# The Category of Binary Relations, Preorder Factorizations, and Complete Preorders

Develops the bundled concrete category `CategoryTheory.BinRelCat` of sets equipped with binary
relations and relation homomorphisms, bound and order-axiom predicates on `Rel` and `BinRelCat`,
full and faithful embeddings of `Preord` and `PartOrd` into `BinRelCat` with strict and
up-to-isomorphism functor factorization theorems, complete preorders (`Order.IsCompletePreorder`),
the concrete category `CategoryTheory.CompletePreordCat`, the contravariant functor
`Set.completePreordFunctor`, and separating witnesses on `Set Bool` and `Fin 3`.

## Main declarations

- `CategoryTheory.BinRelCat`, `CategoryTheory.BinRelCat.of`, `CategoryTheory.BinRelCat.coe_of`,
  `CategoryTheory.BinRelCat.Hom`, `CategoryTheory.BinRelCat.ofHom`, `CategoryTheory.BinRelCat.ext`,
  `CategoryTheory.BinRelCat.Iso.mk`, `CategoryTheory.BinRelCat.RelIsoOfIso`: concrete category of
  sets with a binary relation and relation homomorphisms.
- `Rel.HasMaximum`, `Rel.HasMinimum`, `Rel.HasRightBounds`, `Rel.HasLeftBounds`,
  `CategoryTheory.BinRelCat.IsReflexive`, `CategoryTheory.BinRelCat.IsTransitive`,
  `CategoryTheory.BinRelCat.IsSymmetric`, `CategoryTheory.BinRelCat.IsAntisymmetric`,
  `CategoryTheory.BinRelCat.HasMaximum`, `CategoryTheory.BinRelCat.HasMinimum`,
  `CategoryTheory.BinRelCat.HasRightBounds`, `CategoryTheory.BinRelCat.HasLeftBounds`.
- `Preord.toBinRelCat`, `PartOrd.toBinRelCat`, `CategoryTheory.BinRelCat.factorPreord`,
  `CategoryTheory.BinRelCat.exists_comp_preordToBinRelCat_eq_iff`,
  `CategoryTheory.BinRelCat.exists_comp_preordToBinRelCat_iso_iff`,
  `CategoryTheory.BinRelCat.factorPartOrd`,
  `CategoryTheory.BinRelCat.exists_comp_partOrdToBinRelCat_eq_iff`,
  `CategoryTheory.BinRelCat.exists_comp_partOrdToBinRelCat_iso_iff`.
- `Order.IsCompletePreorder`, `Order.isCompletePreorder_def`, `Order.isCompletePreorder_iff`,
  `Order.isCompletePreorder_iff_forall_exists_isLUB_range`,
  `Order.isCompletePreorder_iff_forall_exists_isGLB`,
  `Order.isCompletePreorder_iff_forall_exists_isGLB_range`.
- `Order.CompletePreordHom`, `CategoryTheory.CompletePreordCat`,
  `CategoryTheory.CompletePreordCat.toPreord`, `CategoryTheory.CompletePreordCat.toBinRelCat`,
  `CategoryTheory.CompletePreordCat.instFaithfulToPreord`,
  `CategoryTheory.CompletePreordCat.not_full_toPreord`, `Set.completePreordFunctor`.
- `CategoryTheory.BinRelCat.finThreePath`, `CategoryTheory.BinRelCat.finThreeStrictPath`,
  `CategoryTheory.BinRelCat.not_factors_finThreePath`, `CategoryTheory.CompletePreordCat.setBool`,
  `CategoryTheory.CompletePreordCat.indiscreteBool`,
  `CategoryTheory.CompletePreordCat.not_factors_partOrd_indiscreteBool`.
-/

@[expose] public section

universe u v w

/-! ### Relational bound predicates in `Rel` -/

namespace Rel

section Bounds

variable {α : Sort*} (r : α → α → Prop)

/-- A binary relation `r` has a maximum if some `a` satisfies `r b a` for every `b`. -/
def HasMaximum : Prop := ∃ a : α, ∀ b : α, r b a

/-- A binary relation `r` has a minimum if some `a` satisfies `r a b` for every `b`. -/
def HasMinimum : Prop := ∃ a : α, ∀ b : α, r a b

/-- A binary relation `r` has right bounds if every `b` admits some `a` with `r b a`. -/
def HasRightBounds : Prop := ∀ b : α, ∃ a : α, r b a

/-- A binary relation `r` has left bounds if every `b` admits some `a` with `r a b`. -/
def HasLeftBounds : Prop := ∀ b : α, ∃ a : α, r a b

lemma hasMaximum_def : HasMaximum r = (∃ a : α, ∀ b : α, r b a) := rfl

@[simp, grind =] lemma hasMaximum_iff : HasMaximum r ↔ ∃ a : α, ∀ b : α, r b a := Iff.rfl

lemma hasMinimum_def : HasMinimum r = (∃ a : α, ∀ b : α, r a b) := rfl

@[simp, grind =] lemma hasMinimum_iff : HasMinimum r ↔ ∃ a : α, ∀ b : α, r a b := Iff.rfl

lemma hasRightBounds_def : HasRightBounds r = (∀ b : α, ∃ a : α, r b a) := rfl

@[simp, grind =] lemma hasRightBounds_iff : HasRightBounds r ↔ ∀ b : α, ∃ a : α, r b a := Iff.rfl

lemma hasLeftBounds_def : HasLeftBounds r = (∀ b : α, ∃ a : α, r a b) := rfl

@[simp, grind =] lemma hasLeftBounds_iff : HasLeftBounds r ↔ ∀ b : α, ∃ a : α, r a b := Iff.rfl

lemma HasMaximum.hasRightBounds {r : α → α → Prop} (h : HasMaximum r) : HasRightBounds r :=
  let ⟨a, ha⟩ := h; fun b ↦ ⟨a, ha b⟩

lemma HasMinimum.hasLeftBounds {r : α → α → Prop} (h : HasMinimum r) : HasLeftBounds r :=
  let ⟨a, ha⟩ := h; fun b ↦ ⟨a, ha b⟩

lemma hasMaximum_swap_iff : HasMaximum (Function.swap r) ↔ HasMinimum r := Iff.rfl

lemma hasRightBounds_swap_iff : HasRightBounds (Function.swap r) ↔ HasLeftBounds r :=
  Iff.rfl

end Bounds

section IsoInvariance

variable {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}

lemma HasMaximum.of_relIso (e : r ≃r s) (h : HasMaximum r) : HasMaximum s := by
  obtain ⟨a, ha⟩ := h
  exact ⟨e a, fun b ↦ by rw [← e.apply_symm_apply b, e.map_rel_iff]; exact ha (e.symm b)⟩

lemma hasMaximum_congr (e : r ≃r s) : HasMaximum r ↔ HasMaximum s :=
  ⟨fun h ↦ h.of_relIso e, fun h ↦ h.of_relIso e.symm⟩

lemma HasMinimum.of_relIso (e : r ≃r s) (h : HasMinimum r) : HasMinimum s := by
  obtain ⟨a, ha⟩ := h
  exact ⟨e a, fun b ↦ by rw [← e.apply_symm_apply b, e.map_rel_iff]; exact ha (e.symm b)⟩

lemma hasMinimum_congr (e : r ≃r s) : HasMinimum r ↔ HasMinimum s :=
  ⟨fun h ↦ h.of_relIso e, fun h ↦ h.of_relIso e.symm⟩

lemma HasRightBounds.of_relIso (e : r ≃r s) (h : HasRightBounds r) : HasRightBounds s := fun b ↦ by
  obtain ⟨a, ha⟩ := h (e.symm b)
  exact ⟨e a, by rw [← e.apply_symm_apply b, e.map_rel_iff]; exact ha⟩

lemma hasRightBounds_congr (e : r ≃r s) : HasRightBounds r ↔ HasRightBounds s :=
  ⟨fun h ↦ h.of_relIso e, fun h ↦ h.of_relIso e.symm⟩

lemma HasLeftBounds.of_relIso (e : r ≃r s) (h : HasLeftBounds r) : HasLeftBounds s := fun b ↦ by
  obtain ⟨a, ha⟩ := h (e.symm b)
  exact ⟨e a, by rw [← e.apply_symm_apply b, e.map_rel_iff]; exact ha⟩

lemma hasLeftBounds_congr (e : r ≃r s) : HasLeftBounds r ↔ HasLeftBounds s :=
  ⟨fun h ↦ h.of_relIso e, fun h ↦ h.of_relIso e.symm⟩

end IsoInvariance

end Rel

/-! ### Category `CategoryTheory.BinRelCat` of sets with binary relations -/

namespace CategoryTheory

/-- The concrete category of types equipped with a binary relation and relation homomorphisms. -/
structure BinRelCat : Type (u + 1) where
  /-- Construct a bundled `BinRelCat` object from a carrier type and a binary relation. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The binary relation on the carrier. -/
  rel : carrier → carrier → Prop

namespace BinRelCat

/-- Coerce a `BinRelCat` object to its underlying carrier type. -/
instance instCoeSort : CoeSort BinRelCat.{u} (Type u) := ⟨BinRelCat.carrier⟩
attribute [coe] BinRelCat.carrier

/-- The carrier coercion of `BinRelCat.of α r` is `α`. -/
lemma coe_of (α : Type u) (r : α → α → Prop) : (of α r : Type u) = α := rfl

@[simp] lemma rel_of (α : Type u) (r : α → α → Prop) : (of α r).rel = r := rfl

/-- Morphisms in `BinRelCat` wrap relation homomorphisms `X.rel →r Y.rel`. -/
@[ext]
structure Hom (X Y : BinRelCat.{u}) : Type u where
  /-- The underlying relation homomorphism. -/
  hom' : X.rel →r Y.rel

/-- Category structure on `BinRelCat` with relation homomorphisms. -/
instance instCategory : Category BinRelCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨RelHom.id X.rel⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `BinRelCat` over `RelHom`. -/
instance instConcreteCategory : ConcreteCategory BinRelCat.{u} (fun X Y ↦ X.rel →r Y.rel) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- View a morphism in `BinRelCat` as a `RelHom`. -/
abbrev Hom.hom {X Y : BinRelCat.{u}} (f : X ⟶ Y) : X.rel →r Y.rel :=
  ConcreteCategory.hom (C := BinRelCat) f

/-- Wrap a `RelHom` as a morphism in `BinRelCat`. -/
abbrev ofHom {X Y : Type u} {r : X → X → Prop} {s : Y → Y → Prop} (f : r →r s) :
    of X r ⟶ of Y s :=
  ConcreteCategory.ofHom (C := BinRelCat) f

lemma coe_ofHom {X Y : Type u} {r : X → X → Prop} {s : Y → Y → Prop} (f : r →r s) :
    ((ofHom f : of X r ⟶ of Y s) : X → Y) = f := rfl

@[simp, grind =] lemma ofHom_apply {X Y : Type u} {r : X → X → Prop} {s : Y → Y → Prop}
    (f : r →r s) (x : X) : ofHom f x = f x := rfl

/-- Two morphisms in `BinRelCat` are equal if they agree pointwise on the carrier. -/
@[ext] lemma ext {X Y : BinRelCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Two morphisms in `BinRelCat` are equal if their underlying `RelHom`s are equal. -/
@[ext] lemma hom_ext {X Y : BinRelCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] lemma hom_id {X : BinRelCat.{u}} : (𝟙 X : X ⟶ X).hom = RelHom.id X.rel := rfl

lemma id_apply (X : BinRelCat.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp] lemma hom_comp {X Y Z : BinRelCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma comp_apply {X Y Z : BinRelCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

@[simp] lemma ofHom_id {X : Type u} {r : X → X → Prop} : ofHom (RelHom.id r) = 𝟙 (of X r) := rfl

@[simp] lemma ofHom_comp {X Y Z : Type u} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
    (f : r →r s) (g : s →r t) : ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

lemma inv_hom_apply {X Y : BinRelCat.{u}} (e : X ≅ Y) (x : X) : e.inv (e.hom x) = x := by simp

lemma hom_inv_apply {X Y : BinRelCat.{u}} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by simp

/-- Default inhabitant of `BinRelCat`, given by `PUnit` with the everywhere-true relation. -/
instance instInhabited : Inhabited BinRelCat.{u} := ⟨of PUnit (fun _ _ ↦ True)⟩

/-- Construct an isomorphism `X ≅ Y` in `BinRelCat` from a relation isomorphism `X.rel ≃r Y.rel`. -/
@[simps]
def Iso.mk {X Y : BinRelCat.{u}} (e : X.rel ≃r Y.rel) : X ≅ Y where
  hom := ofHom e.toRelEmbedding.toRelHom
  inv := ofHom e.symm.toRelEmbedding.toRelHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

@[simp, grind =] lemma Iso.mk_hom_apply {X Y : BinRelCat.{u}} (e : X.rel ≃r Y.rel) (x : X) :
    (Iso.mk e).hom x = e x := rfl

@[simp, grind =] lemma Iso.mk_inv_apply {X Y : BinRelCat.{u}} (e : X.rel ≃r Y.rel) (y : Y) :
    (Iso.mk e).inv y = e.symm y := rfl

/-- Extract a relation isomorphism `X.rel ≃r Y.rel` from an isomorphism `X ≅ Y` in `BinRelCat`. -/
@[simps apply symm_apply]
def RelIsoOfIso {X Y : BinRelCat.{u}} (e : X ≅ Y) : X.rel ≃r Y.rel where
  toFun := e.hom
  invFun := e.inv
  left_inv x := inv_hom_apply e x
  right_inv y := hom_inv_apply e y
  map_rel_iff' :=
    ⟨fun h ↦ by have h' := (ConcreteCategory.hom e.inv).map_rel h; simpa using h',
     fun h ↦ (ConcreteCategory.hom e.hom).map_rel h⟩

@[simp] lemma RelIsoOfIso_isoMk {X Y : BinRelCat.{u}} (e : X.rel ≃r Y.rel) :
    RelIsoOfIso (Iso.mk e) = e := RelIso.ext fun _ ↦ rfl

@[simp] lemma isoMk_relIsoOfIso {X Y : BinRelCat.{u}} (e : X ≅ Y) :
    Iso.mk (RelIsoOfIso e) = e := CategoryTheory.Iso.ext (ext fun _ ↦ rfl)

/-- Isomorphisms in `BinRelCat` correspond equivalently to `RelIso`s between relations. -/
def isoEquivRelIso (X Y : BinRelCat.{u}) : (X ≅ Y) ≃ (X.rel ≃r Y.rel) where
  toFun := RelIsoOfIso
  invFun := Iso.mk
  left_inv := isoMk_relIsoOfIso
  right_inv := RelIsoOfIso_isoMk

section Properties

variable (X : BinRelCat.{u})

/-- A `BinRelCat` object is reflexive if its relation satisfies `Std.Refl`. -/
def IsReflexive : Prop := Std.Refl X.rel

/-- A `BinRelCat` object is transitive if its relation satisfies `IsTrans`. -/
def IsTransitive : Prop := IsTrans X X.rel

/-- A `BinRelCat` object is symmetric if its relation satisfies `Std.Symm`. -/
def IsSymmetric : Prop := Std.Symm X.rel

/-- A `BinRelCat` object is antisymmetric if its relation satisfies `Std.Antisymm`. -/
def IsAntisymmetric : Prop := Std.Antisymm X.rel

/-- A `BinRelCat` object has a maximum if its relation satisfies `Rel.HasMaximum`. -/
def HasMaximum : Prop := Rel.HasMaximum X.rel

/-- A `BinRelCat` object has a minimum if its relation satisfies `Rel.HasMinimum`. -/
def HasMinimum : Prop := Rel.HasMinimum X.rel

/-- A `BinRelCat` object has right bounds if its relation satisfies `Rel.HasRightBounds`. -/
def HasRightBounds : Prop := Rel.HasRightBounds X.rel

/-- A `BinRelCat` object has left bounds if its relation satisfies `Rel.HasLeftBounds`. -/
def HasLeftBounds : Prop := Rel.HasLeftBounds X.rel

lemma isReflexive_def : X.IsReflexive = Std.Refl X.rel := rfl

@[simp, grind =] lemma isReflexive_iff : X.IsReflexive ↔ ∀ x : X, X.rel x x :=
  ⟨fun h x ↦ h.refl x, fun h ↦ ⟨h⟩⟩

lemma isReflexive_iff_refl : X.IsReflexive ↔ Std.Refl X.rel := Iff.rfl

lemma isTransitive_def : X.IsTransitive = IsTrans X X.rel := rfl

@[simp, grind =] lemma isTransitive_iff :
    X.IsTransitive ↔ ∀ x y z : X, X.rel x y → X.rel y z → X.rel x z :=
  ⟨fun h ↦ h.trans, fun h ↦ ⟨h⟩⟩

lemma isTransitive_iff_isTrans : X.IsTransitive ↔ IsTrans X X.rel := Iff.rfl

lemma isSymmetric_def : X.IsSymmetric = Std.Symm X.rel := rfl

@[simp, grind =] lemma isSymmetric_iff :
    X.IsSymmetric ↔ ∀ x y : X, X.rel x y → X.rel y x := ⟨fun h ↦ h.symm, fun h ↦ ⟨h⟩⟩

lemma isSymmetric_iff_symm : X.IsSymmetric ↔ Std.Symm X.rel := Iff.rfl

lemma isAntisymmetric_def : X.IsAntisymmetric = Std.Antisymm X.rel := rfl

@[simp, grind =] lemma isAntisymmetric_iff :
    X.IsAntisymmetric ↔ ∀ x y : X, X.rel x y → X.rel y x → x = y :=
  ⟨fun h ↦ h.antisymm, fun h ↦ ⟨h⟩⟩

lemma isAntisymmetric_iff_antisymm : X.IsAntisymmetric ↔ Std.Antisymm X.rel := Iff.rfl

lemma hasMaximum_def : X.HasMaximum = Rel.HasMaximum X.rel := rfl

@[simp, grind =] lemma hasMaximum_iff : X.HasMaximum ↔ ∃ a : X, ∀ b : X, X.rel b a := Iff.rfl

lemma hasMinimum_def : X.HasMinimum = Rel.HasMinimum X.rel := rfl

@[simp, grind =] lemma hasMinimum_iff : X.HasMinimum ↔ ∃ a : X, ∀ b : X, X.rel a b := Iff.rfl

lemma hasRightBounds_def : X.HasRightBounds = Rel.HasRightBounds X.rel := rfl

@[simp, grind =] lemma hasRightBounds_iff : X.HasRightBounds ↔ ∀ b : X, ∃ a : X, X.rel b a :=
  Iff.rfl

lemma hasLeftBounds_def : X.HasLeftBounds = Rel.HasLeftBounds X.rel := rfl

@[simp, grind =] lemma hasLeftBounds_iff : X.HasLeftBounds ↔ ∀ b : X, ∃ a : X, X.rel a b :=
  Iff.rfl

variable {X} {Y : BinRelCat.{u}}

private lemma isReflexive_of_relIso {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (h : Std.Refl r) : Std.Refl s :=
  ⟨fun y ↦ by rw [← e.apply_symm_apply y, e.map_rel_iff]; exact h.refl (e.symm y)⟩

private lemma isTransitive_of_relIso {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (h : IsTrans α r) : IsTrans β s :=
  ⟨fun y₁ y₂ y₃ h₁₂ h₂₃ ↦ by
    rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂] at h₁₂
    rw [← e.apply_symm_apply y₂, ← e.apply_symm_apply y₃] at h₂₃
    rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₃, e.map_rel_iff]
    exact h.trans _ _ _ (e.map_rel_iff.mp h₁₂) (e.map_rel_iff.mp h₂₃)⟩

private lemma isSymmetric_of_relIso {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (h : Std.Symm r) : Std.Symm s :=
  ⟨fun y₁ y₂ h₁₂ ↦ by
    rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂] at h₁₂
    rw [← e.apply_symm_apply y₂, ← e.apply_symm_apply y₁, e.map_rel_iff]
    exact h.symm _ _ (e.map_rel_iff.mp h₁₂)⟩

private lemma isAntisymmetric_of_relIso {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (h : Std.Antisymm r) : Std.Antisymm s :=
  ⟨fun y₁ y₂ h₁₂ h₂₁ ↦ by
    rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂] at h₁₂ h₂₁
    exact e.symm.injective (h.antisymm _ _ (e.map_rel_iff.mp h₁₂) (e.map_rel_iff.mp h₂₁))⟩

lemma isReflexive_congr (e : X ≅ Y) : X.IsReflexive ↔ Y.IsReflexive :=
  ⟨isReflexive_of_relIso (RelIsoOfIso e), isReflexive_of_relIso (RelIsoOfIso e).symm⟩

lemma isTransitive_congr (e : X ≅ Y) : X.IsTransitive ↔ Y.IsTransitive :=
  ⟨isTransitive_of_relIso (RelIsoOfIso e), isTransitive_of_relIso (RelIsoOfIso e).symm⟩

lemma isSymmetric_congr (e : X ≅ Y) : X.IsSymmetric ↔ Y.IsSymmetric :=
  ⟨isSymmetric_of_relIso (RelIsoOfIso e), isSymmetric_of_relIso (RelIsoOfIso e).symm⟩

lemma isAntisymmetric_congr (e : X ≅ Y) : X.IsAntisymmetric ↔ Y.IsAntisymmetric :=
  ⟨isAntisymmetric_of_relIso (RelIsoOfIso e), isAntisymmetric_of_relIso (RelIsoOfIso e).symm⟩

lemma hasMaximum_congr (e : X ≅ Y) : X.HasMaximum ↔ Y.HasMaximum :=
  Rel.hasMaximum_congr (RelIsoOfIso e)

lemma hasMinimum_congr (e : X ≅ Y) : X.HasMinimum ↔ Y.HasMinimum :=
  Rel.hasMinimum_congr (RelIsoOfIso e)

lemma hasRightBounds_congr (e : X ≅ Y) : X.HasRightBounds ↔ Y.HasRightBounds :=
  Rel.hasRightBounds_congr (RelIsoOfIso e)

lemma hasLeftBounds_congr (e : X ≅ Y) : X.HasLeftBounds ↔ Y.HasLeftBounds :=
  Rel.hasLeftBounds_congr (RelIsoOfIso e)

end Properties

end BinRelCat

end CategoryTheory

/-! ### Full and faithful embeddings of `Preord` and `PartOrd` into `BinRelCat` -/

open CategoryTheory

namespace Preord

/-- Canonical embedding of `Preord.{u}` into `CategoryTheory.BinRelCat.{u}`. -/
@[simps]
def toBinRelCat : Preord.{u} ⥤ BinRelCat.{u} where
  obj X := BinRelCat.of X (· ≤ ·)
  map f := BinRelCat.ofHom ⟨f, fun h ↦ f.hom.monotone h⟩

/-- `Preord.toBinRelCat` is full: every relation homomorphism between preorders is monotone. -/
instance instFullToBinRelCat : toBinRelCat.{u}.Full where
  map_surjective f := ⟨Preord.ofHom ⟨f.hom, fun _ _ h ↦ f.hom.map_rel h⟩, rfl⟩

/-- `Preord.toBinRelCat` is faithful. -/
instance instFaithfulToBinRelCat : toBinRelCat.{u}.Faithful where
  map_injective h := Preord.ext fun x ↦ ConcreteCategory.congr_hom h x

/-- Forgetful functor instance from `Preord` to `BinRelCat`. -/
instance hasForgetToBinRelCat : HasForget₂ Preord.{u} BinRelCat.{u} where
  forget₂ := toBinRelCat

lemma toBinRelCat_obj_isReflexive (X : Preord.{u}) : (toBinRelCat.obj X).IsReflexive :=
  ⟨fun (a : X) ↦ le_refl a⟩

lemma toBinRelCat_obj_isTransitive (X : Preord.{u}) : (toBinRelCat.obj X).IsTransitive :=
  ⟨fun _ _ _ hab hbc ↦ le_trans (α := X) hab hbc⟩

end Preord

namespace PartOrd

/-- Canonical embedding of `PartOrd.{u}` into `CategoryTheory.BinRelCat.{u}`. -/
@[simps]
def toBinRelCat : PartOrd.{u} ⥤ BinRelCat.{u} where
  obj X := BinRelCat.of X (· ≤ ·)
  map f := BinRelCat.ofHom ⟨f, fun h ↦ f.hom.monotone h⟩

lemma toBinRelCat_eq_forget₂_comp :
    toBinRelCat.{u} = forget₂ PartOrd.{u} Preord.{u} ⋙ Preord.toBinRelCat.{u} := rfl

/-- `PartOrd.toBinRelCat` is full. -/
instance instFullToBinRelCat : toBinRelCat.{u}.Full where
  map_surjective f := ⟨PartOrd.ofHom ⟨f.hom, fun _ _ h ↦ f.hom.map_rel h⟩, rfl⟩

/-- `PartOrd.toBinRelCat` is faithful. -/
instance instFaithfulToBinRelCat : toBinRelCat.{u}.Faithful where
  map_injective h := PartOrd.ext fun x ↦ ConcreteCategory.congr_hom h x

/-- Forgetful functor instance from `PartOrd` to `BinRelCat`. -/
instance hasForgetToBinRelCat : HasForget₂ PartOrd.{u} BinRelCat.{u} where
  forget₂ := toBinRelCat

lemma toBinRelCat_obj_isReflexive (X : PartOrd.{u}) : (toBinRelCat.obj X).IsReflexive :=
  ⟨fun (a : X) ↦ le_refl a⟩

lemma toBinRelCat_obj_isTransitive (X : PartOrd.{u}) : (toBinRelCat.obj X).IsTransitive :=
  ⟨fun _ _ _ hab hbc ↦ le_trans (α := X) hab hbc⟩

lemma toBinRelCat_obj_isAntisymmetric (X : PartOrd.{u}) : (toBinRelCat.obj X).IsAntisymmetric :=
  ⟨fun _ _ hab hba ↦ le_antisymm (α := X) hab hba⟩

end PartOrd

/-! ### Factorization criteria through `Preord` and `PartOrd` -/

namespace CategoryTheory.BinRelCat

section Factorization

variable {C : Type v} [Category.{w} C]

/-- Equip the carrier of a reflexive, transitive `BinRelCat` object with a `Preorder`. -/
@[instance_reducible]
def preorderOf (X : BinRelCat.{u}) (hr : X.IsReflexive) (ht : X.IsTransitive) :
    Preorder X where
  le := X.rel
  le_refl := fun a ↦ hr.refl a
  le_trans := fun _ _ _ hab hbc ↦ ht.trans _ _ _ hab hbc

/-- Equip the carrier of a reflexive, transitive, antisymmetric `BinRelCat` object with a
`PartialOrder`. -/
@[instance_reducible]
def partialOrderOf (X : BinRelCat.{u}) (hr : X.IsReflexive) (ht : X.IsTransitive)
    (ha : X.IsAntisymmetric) : PartialOrder X where
  __ := preorderOf X hr ht
  le_antisymm := fun _ _ hab hba ↦ ha.antisymm _ _ hab hba

/-- Lift a functor `F : C ⥤ BinRelCat.{u}` taking reflexive, transitive values to `Preord.{u}`. -/
def factorPreord (F : C ⥤ BinRelCat.{u})
    (h : ∀ X : C, (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive) : C ⥤ Preord.{u} where
  obj X := @Preord.of (F.obj X) (preorderOf (F.obj X) (h X).1 (h X).2)
  map {X Y} f :=
    let pX := preorderOf (F.obj X) (h X).1 (h X).2
    let pY := preorderOf (F.obj Y) (h Y).1 (h Y).2
    @Preord.ofHom _ _ pX pY
      (@OrderHom.mk _ _ pX pY (F.map f) fun _ _ hab ↦ (F.map f).hom.map_rel hab)
  map_id X := Preord.ext fun x ↦ ConcreteCategory.congr_hom (F.map_id X) x
  map_comp f g := Preord.ext fun x ↦ ConcreteCategory.congr_hom (F.map_comp f g) x

/-- `factorPreord F h` composes strictly with `Preord.toBinRelCat` to equal `F`. -/
lemma factorPreord_comp (F : C ⥤ BinRelCat.{u})
    (h : ∀ X : C, (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive) :
    factorPreord F h ⋙ Preord.toBinRelCat = F := rfl

/-- Natural isomorphism `factorPreord F h ⋙ Preord.toBinRelCat ≅ F`. -/
def factorPreordCompIso (F : C ⥤ BinRelCat.{u})
    (h : ∀ X : C, (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive) :
    factorPreord F h ⋙ Preord.toBinRelCat ≅ F := Iso.refl F

/-- A functor `F : C ⥤ BinRelCat.{u}` factors strictly through `Preord.toBinRelCat` if and only if
every object `F.obj X` is reflexive and transitive. -/
theorem exists_comp_preordToBinRelCat_eq_iff (F : C ⥤ BinRelCat.{u}) :
    (∃ G : C ⥤ Preord.{u}, G ⋙ Preord.toBinRelCat = F) ↔
      ∀ X : C, (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive := by
  refine ⟨fun ⟨G, hG⟩ X ↦ ?_, fun h ↦ ⟨factorPreord F h, factorPreord_comp F h⟩⟩
  rw [← hG]
  exact ⟨Preord.toBinRelCat_obj_isReflexive (G.obj X),
    Preord.toBinRelCat_obj_isTransitive (G.obj X)⟩

/-- A functor `F : C ⥤ BinRelCat.{u}` factors up to natural isomorphism through
`Preord.toBinRelCat` if and only if every object `F.obj X` is reflexive and transitive. -/
theorem exists_comp_preordToBinRelCat_iso_iff (F : C ⥤ BinRelCat.{u}) :
    (∃ G : C ⥤ Preord.{u}, Nonempty (G ⋙ Preord.toBinRelCat ≅ F)) ↔
      ∀ X : C, (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive := by
  refine ⟨fun ⟨G, ⟨e⟩⟩ X ↦ ?_, fun h ↦ ⟨factorPreord F h, ⟨factorPreordCompIso F h⟩⟩⟩
  have he : Preord.toBinRelCat.obj (G.obj X) ≅ F.obj X := e.app X
  exact ⟨(isReflexive_congr he).mp (Preord.toBinRelCat_obj_isReflexive (G.obj X)),
    (isTransitive_congr he).mp (Preord.toBinRelCat_obj_isTransitive (G.obj X))⟩

/-- Lift a functor `F : C ⥤ BinRelCat.{u}` taking reflexive, transitive, antisymmetric values to
`PartOrd.{u}`. -/
def factorPartOrd (F : C ⥤ BinRelCat.{u})
    (h : ∀ X : C,
      (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive ∧ (F.obj X).IsAntisymmetric) :
    C ⥤ PartOrd.{u} where
  obj X := @PartOrd.of (F.obj X) (partialOrderOf (F.obj X) (h X).1 (h X).2.1 (h X).2.2)
  map {X Y} f :=
    let pX := partialOrderOf (F.obj X) (h X).1 (h X).2.1 (h X).2.2
    let pY := partialOrderOf (F.obj Y) (h Y).1 (h Y).2.1 (h Y).2.2
    @PartOrd.ofHom _ _ pX pY
      (@OrderHom.mk _ _ pX.toPreorder pY.toPreorder (F.map f)
        fun _ _ hab ↦ (F.map f).hom.map_rel hab)
  map_id X := PartOrd.ext fun x ↦ ConcreteCategory.congr_hom (F.map_id X) x
  map_comp f g := PartOrd.ext fun x ↦ ConcreteCategory.congr_hom (F.map_comp f g) x

/-- `factorPartOrd F h` composes strictly with `PartOrd.toBinRelCat` to equal `F`. -/
lemma factorPartOrd_comp (F : C ⥤ BinRelCat.{u})
    (h : ∀ X : C,
      (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive ∧ (F.obj X).IsAntisymmetric) :
    factorPartOrd F h ⋙ PartOrd.toBinRelCat = F := rfl

/-- Natural isomorphism `factorPartOrd F h ⋙ PartOrd.toBinRelCat ≅ F`. -/
def factorPartOrdCompIso (F : C ⥤ BinRelCat.{u})
    (h : ∀ X : C,
      (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive ∧ (F.obj X).IsAntisymmetric) :
    factorPartOrd F h ⋙ PartOrd.toBinRelCat ≅ F := Iso.refl F

/-- A functor `F : C ⥤ BinRelCat.{u}` factors strictly through `PartOrd.toBinRelCat` if and only
if every object `F.obj X` is reflexive, transitive, and antisymmetric. -/
theorem exists_comp_partOrdToBinRelCat_eq_iff (F : C ⥤ BinRelCat.{u}) :
    (∃ G : C ⥤ PartOrd.{u}, G ⋙ PartOrd.toBinRelCat = F) ↔
      ∀ X : C, (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive ∧ (F.obj X).IsAntisymmetric := by
  refine ⟨fun ⟨G, hG⟩ X ↦ ?_, fun h ↦ ⟨factorPartOrd F h, factorPartOrd_comp F h⟩⟩
  rw [← hG]
  exact ⟨PartOrd.toBinRelCat_obj_isReflexive (G.obj X),
    PartOrd.toBinRelCat_obj_isTransitive (G.obj X),
    PartOrd.toBinRelCat_obj_isAntisymmetric (G.obj X)⟩

/-- A functor `F : C ⥤ BinRelCat.{u}` factors up to natural isomorphism through
`PartOrd.toBinRelCat` if and only if every object `F.obj X` is reflexive, transitive, and
antisymmetric. -/
theorem exists_comp_partOrdToBinRelCat_iso_iff (F : C ⥤ BinRelCat.{u}) :
    (∃ G : C ⥤ PartOrd.{u}, Nonempty (G ⋙ PartOrd.toBinRelCat ≅ F)) ↔
      ∀ X : C, (F.obj X).IsReflexive ∧ (F.obj X).IsTransitive ∧ (F.obj X).IsAntisymmetric := by
  refine ⟨fun ⟨G, ⟨e⟩⟩ X ↦ ?_, fun h ↦ ⟨factorPartOrd F h, ⟨factorPartOrdCompIso F h⟩⟩⟩
  have he : PartOrd.toBinRelCat.obj (G.obj X) ≅ F.obj X := e.app X
  exact ⟨(isReflexive_congr he).mp (PartOrd.toBinRelCat_obj_isReflexive (G.obj X)),
    (isTransitive_congr he).mp (PartOrd.toBinRelCat_obj_isTransitive (G.obj X)),
    (isAntisymmetric_congr he).mp (PartOrd.toBinRelCat_obj_isAntisymmetric (G.obj X))⟩

end Factorization

end CategoryTheory.BinRelCat

/-! ### Complete preorders (`Order.IsCompletePreorder`) -/

namespace Order

/-- A preorder `(α, ≤)` is a *complete preorder* if every subset `s : Set α` admits a least
upper bound `b : α`. -/
def IsCompletePreorder (α : Type u) [Preorder α] : Prop :=
  ∀ s : Set α, ∃ b : α, IsLUB s b

private lemma range_ulift_subtype {α : Type u} (s : Set α) :
    Set.range (fun x : ULift.{w} s ↦ x.down.1) = s := by
  ext x
  simp only [Set.mem_range, ULift.exists]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

section IsCompletePreorder

variable {α : Type u} [Preorder α]

lemma isCompletePreorder_def : IsCompletePreorder α = ∀ s : Set α, ∃ b : α, IsLUB s b := rfl

@[simp, grind =] lemma isCompletePreorder_iff :
    IsCompletePreorder α ↔ ∀ s : Set α, ∃ b : α, IsLUB s b := Iff.rfl

lemma IsCompletePreorder.exists_isLUB_range (h : IsCompletePreorder α) {ι : Type w} (a : ι → α) :
    ∃ b : α, IsLUB (Set.range a) b := h (Set.range a)

/-- Characterization of complete preorders via `IsLUB (Set.range a)` for families indexed by
types in `Type (max u w)` (for any universe `w`, covering `w = 0`, i.e., `Type u`). -/
theorem isCompletePreorder_iff_forall_exists_isLUB_range :
    IsCompletePreorder α ↔ ∀ {ι : Type (max u w)} (a : ι → α), ∃ b : α, IsLUB (Set.range a) b := by
  refine ⟨fun h ι a ↦ h (Set.range a), fun h s ↦ ?_⟩
  obtain ⟨b, hb⟩ := h (fun x : ULift.{w} s ↦ x.down.1)
  exact ⟨b, (range_ulift_subtype.{u, w} s) ▸ hb⟩

/-- Universe-independent indexed-supremum characterization when `α` is `w`-small. -/
theorem isCompletePreorder_iff_forall_exists_isLUB_range_of_small [Small.{w} α] :
    IsCompletePreorder α ↔ ∀ {ι : Type w} (a : ι → α), ∃ b : α, IsLUB (Set.range a) b := by
  refine ⟨fun h ι a ↦ h (Set.range a), fun h s ↦ ?_⟩
  let e := equivShrink.{w} α
  let ι : Type w := { y : Shrink.{w} α // e.symm y ∈ s }
  obtain ⟨b, hb⟩ := h (fun y : ι ↦ e.symm y.1)
  have hrange : Set.range (fun y : ι ↦ e.symm y.1) = s := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨e x, by simpa [e] using hx⟩, by simp [e]⟩⟩
    rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
  exact ⟨b, hrange ▸ hb⟩

/-- A preorder is complete if and only if every subset `t : Set α` admits a greatest lower
bound, constructed via the least upper bound of `s := {c | ∀ x ∈ t, c ≤ x}`. -/
theorem isCompletePreorder_iff_forall_exists_isGLB :
    IsCompletePreorder α ↔ ∀ t : Set α, ∃ d : α, IsGLB t d := by
  constructor
  · intro h t
    let s : Set α := { c : α | ∀ x ∈ t, c ≤ x }
    obtain ⟨d, hd⟩ := h s
    have hs : s = lowerBounds t := rfl
    rw [hs, isLUB_lowerBounds] at hd; exact ⟨d, hd⟩
  · intro h s
    let t : Set α := { c : α | ∀ x ∈ s, x ≤ c }
    obtain ⟨b, hb⟩ := h t
    have ht : t = upperBounds s := rfl
    rw [ht, isGLB_upperBounds] at hb; exact ⟨b, hb⟩

lemma IsCompletePreorder.exists_isGLB_range (h : IsCompletePreorder α) {ι : Type w} (a : ι → α) :
    ∃ d : α, IsGLB (Set.range a) d :=
  isCompletePreorder_iff_forall_exists_isGLB.mp h (Set.range a)

/-- Indexed-infimum characterization of complete preorders over `Type (max u w)` for any `w`. -/
theorem isCompletePreorder_iff_forall_exists_isGLB_range :
    IsCompletePreorder α ↔
      ∀ {ι : Type (max u w)} (a : ι → α), ∃ d : α, IsGLB (Set.range a) d := by
  rw [isCompletePreorder_iff_forall_exists_isGLB]
  refine ⟨fun h ι a ↦ h (Set.range a), fun h t ↦ ?_⟩
  obtain ⟨d, hd⟩ := h (fun x : ULift.{w} t ↦ x.down.1)
  exact ⟨d, (range_ulift_subtype.{u, w} t) ▸ hd⟩

lemma IsCompletePreorder.hasMaximum (h : IsCompletePreorder α) :
    Rel.HasMaximum ((· ≤ ·) : α → α → Prop) := by
  obtain ⟨b, hb⟩ := h Set.univ; exact ⟨b, fun x ↦ hb.1 (Set.mem_univ x)⟩

lemma IsCompletePreorder.hasMinimum (h : IsCompletePreorder α) :
    Rel.HasMinimum ((· ≤ ·) : α → α → Prop) := by
  obtain ⟨a, ha⟩ := h ∅; exact ⟨a, fun x ↦ ha.2 (fun _ hmem ↦ False.elim hmem)⟩

lemma isCompletePreorder_of_completeLattice (β : Type u) [CompleteLattice β] :
    IsCompletePreorder β := fun s ↦ ⟨sSup s, isLUB_sSup s⟩

end IsCompletePreorder

/-! ### Category `CategoryTheory.CompletePreordCat` of complete preorders -/

/-- A morphism of preorders preserving all least upper bounds and greatest lower bounds. -/
structure CompletePreordHom (α : Type*) (β : Type*) [Preorder α] [Preorder β]
    extends OrderHom α β where
  /-- Preservation of least upper bounds. -/
  map_isLUB' : ∀ {s : Set α} {b : α}, IsLUB s b → IsLUB (toFun '' s) (toFun b)
  /-- Preservation of greatest lower bounds. -/
  map_isGLB' : ∀ {s : Set α} {d : α}, IsGLB s d → IsGLB (toFun '' s) (toFun d)

namespace CompletePreordHom

/-- Identity morphism of preorders preserving `IsLUB` and `IsGLB`. -/
@[simps!]
protected def id (α : Type*) [Preorder α] : CompletePreordHom α α where
  toOrderHom := OrderHom.id
  map_isLUB' h := by change IsLUB (id '' _) (id _); rw [Set.image_id]; exact h
  map_isGLB' h := by change IsGLB (id '' _) (id _); rw [Set.image_id]; exact h

section Basic

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- `FunLike` instance viewing `CompletePreordHom α β` as a function `α → β`. -/
instance instFunLike : FunLike (CompletePreordHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f₀ _ _ => cases g with | mk g₀ _ _ => cases f₀; cases g₀; congr

/-- `OrderHomClass` instance for `CompletePreordHom α β`. -/
instance instOrderHomClass : OrderHomClass (CompletePreordHom α β) α β where
  map_rel f _ _ h := f.monotone' h

@[simp] lemma toFun_eq_coe (f : CompletePreordHom α β) : f.toFun = f := rfl

@[simp] lemma coe_toOrderHom (f : CompletePreordHom α β) : (f.toOrderHom : α → β) = f := rfl

@[ext] lemma ext {f g : CompletePreordHom α β} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

lemma map_isLUB (f : CompletePreordHom α β) {s : Set α} {b : α} (h : IsLUB s b) :
    IsLUB (f '' s) (f b) := f.map_isLUB' h

lemma map_isGLB (f : CompletePreordHom α β) {s : Set α} {d : α} (h : IsGLB s d) :
    IsGLB (f '' s) (f d) := f.map_isGLB' h

/-- Composition of `CompletePreordHom` morphisms. -/
@[simps!]
protected def comp (g : CompletePreordHom β γ) (f : CompletePreordHom α β) :
    CompletePreordHom α γ where
  toOrderHom := g.toOrderHom.comp f.toOrderHom
  map_isLUB' {s b} h := by
    change IsLUB ((g ∘ f) '' s) (g (f b)); rw [Set.image_comp]; exact g.map_isLUB (f.map_isLUB h)
  map_isGLB' {s d} h := by
    change IsGLB ((g ∘ f) '' s) (g (f d)); rw [Set.image_comp]; exact g.map_isGLB (f.map_isGLB h)

@[simp] lemma comp_id (f : CompletePreordHom α β) : f.comp (CompletePreordHom.id α) = f :=
  ext fun _ ↦ rfl

@[simp] lemma id_comp (f : CompletePreordHom α β) : (CompletePreordHom.id β).comp f = f :=
  ext fun _ ↦ rfl

lemma comp_assoc {δ : Type*} [Preorder δ] (f : CompletePreordHom α β)
    (g : CompletePreordHom β γ) (h : CompletePreordHom γ δ) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Promote an order isomorphism `α ≃o β` to a `CompletePreordHom`. -/
def ofOrderIso (e : α ≃o β) : CompletePreordHom α β where
  toOrderHom := e.toOrderEmbedding.toOrderHom
  map_isLUB' {s b} hb := by
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact e.monotone (hb.1 hx)
    · exact e.le_symm_apply.mp (hb.2 fun x hx ↦ e.le_symm_apply.mpr (hu ⟨x, hx, rfl⟩))
  map_isGLB' {s d} hd := by
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact e.monotone (hd.1 hx)
    · exact e.symm_apply_le.mp (hd.2 fun x hx ↦ e.symm_apply_le.mpr (hl ⟨x, hx, rfl⟩))

@[simp, grind =] lemma ofOrderIso_apply (e : α ≃o β) (x : α) : ofOrderIso e x = e x := rfl

end Basic

section CompleteLattice

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

@[simp] lemma map_sSup (f : CompletePreordHom α β) (s : Set α) : f (sSup s) = sSup (f '' s) :=
  (f.map_isLUB (isLUB_sSup s)).sSup_eq.symm

@[simp] lemma map_sInf (f : CompletePreordHom α β) (s : Set α) : f (sInf s) = sInf (f '' s) :=
  (f.map_isGLB (isGLB_sInf s)).sInf_eq.symm

@[simp] lemma map_iSup (f : CompletePreordHom α β) {ι : Sort*} (g : ι → α) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by rw [iSup, map_sSup, ← Set.range_comp, iSup]; rfl

@[simp] lemma map_iInf (f : CompletePreordHom α β) {ι : Sort*} (g : ι → α) :
    f (⨅ i, g i) = ⨅ i, f (g i) := by rw [iInf, map_sInf, ← Set.range_comp, iInf]; rfl

end CompleteLattice

end CompletePreordHom

end Order

namespace CategoryTheory

open Order

/-- The concrete category of complete preorders and `IsLUB`/`IsGLB`-preserving monotone maps. -/
structure CompletePreordCat : Type (u + 1) where
  /-- Bundle a complete preorder into `CompletePreordCat`. -/
  of ::
  /-- The underlying preordered carrier type. -/
  carrier : Type u
  [str : Preorder carrier]
  /-- Completeness proof: every subset has a least upper bound. -/
  isComplete : Order.IsCompletePreorder carrier

attribute [instance] CompletePreordCat.str

namespace CompletePreordCat

/-- Coerce a `CompletePreordCat` object to its underlying carrier type. -/
instance instCoeSort : CoeSort CompletePreordCat.{u} (Type u) := ⟨CompletePreordCat.carrier⟩
attribute [coe] CompletePreordCat.carrier

lemma coe_of (α : Type u) [Preorder α] (h : Order.IsCompletePreorder α) :
    (of α h : Type u) = α := rfl

/-- Bundle any `CompleteLattice` as an object of `CompletePreordCat`. -/
abbrev ofCompleteLattice (α : Type u) [CompleteLattice α] : CompletePreordCat.{u} :=
  of α (Order.isCompletePreorder_of_completeLattice α)

/-- Morphisms in `CompletePreordCat` wrap `CompletePreordHom X Y`. -/
@[ext]
structure Hom (X Y : CompletePreordCat.{u}) : Type u where
  /-- The underlying `CompletePreordHom`. -/
  hom' : CompletePreordHom X Y

/-- Category structure on `CompletePreordCat` with bound-preserving monotone maps. -/
instance instCategory : Category CompletePreordCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨CompletePreordHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `CompletePreordCat` over `CompletePreordHom`. -/
instance instConcreteCategory :
    ConcreteCategory CompletePreordCat.{u} (fun X Y ↦ CompletePreordHom X Y) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- View a morphism in `CompletePreordCat` as a `CompletePreordHom`. -/
abbrev Hom.hom {X Y : CompletePreordCat.{u}} (f : X ⟶ Y) : CompletePreordHom X Y :=
  ConcreteCategory.hom (C := CompletePreordCat) f

/-- Wrap a `CompletePreordHom` as a morphism in `CompletePreordCat`. -/
abbrev ofHom {X Y : CompletePreordCat.{u}} (f : CompletePreordHom X Y) : X ⟶ Y :=
  ConcreteCategory.ofHom (C := CompletePreordCat) f

@[ext] lemma ext {X Y : CompletePreordCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {X Y : CompletePreordCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] lemma hom_id {X : CompletePreordCat.{u}} :
    (𝟙 X : X ⟶ X).hom = CompletePreordHom.id X := rfl

lemma id_apply (X : CompletePreordCat.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp] lemma hom_comp {X Y Z : CompletePreordCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma comp_apply {X Y Z : CompletePreordCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

@[simp, grind =] lemma ofHom_apply {X Y : CompletePreordCat.{u}} (f : CompletePreordHom X Y)
    (x : X) : ofHom f x = f x := rfl

/-- Default inhabitant of `CompletePreordCat`, given by `PUnit`. -/
instance instInhabited : Inhabited CompletePreordCat.{u} := ⟨ofCompleteLattice PUnit⟩

/-- Construct an isomorphism `X ≅ Y` in `CompletePreordCat` from an order isomorphism `X ≃o Y`. -/
@[simps]
def Iso.mk {X Y : CompletePreordCat.{u}} (e : X ≃o Y) : X ≅ Y where
  hom := ofHom (CompletePreordHom.ofOrderIso e)
  inv := ofHom (CompletePreordHom.ofOrderIso e.symm)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Forgetful functor from `CompletePreordCat.{u}` to `Preord.{u}`. -/
@[simps]
def toPreord : CompletePreordCat.{u} ⥤ Preord.{u} where
  obj X := Preord.of X
  map f := Preord.ofHom f.hom.toOrderHom

/-- `CompletePreordCat.toPreord` is faithful. -/
instance instFaithfulToPreord : toPreord.{u}.Faithful where
  map_injective h := ext fun x ↦ ConcreteCategory.congr_hom h x

/-- Forgetful functor instance from `CompletePreordCat` to `Preord`. -/
instance hasForgetToPreord : HasForget₂ CompletePreordCat.{u} Preord.{u} where
  forget₂ := toPreord

/-- Forgetful functor from `CompletePreordCat.{u}` to `BinRelCat.{u}`. -/
@[simps]
def toBinRelCat : CompletePreordCat.{u} ⥤ BinRelCat.{u} where
  obj X := BinRelCat.of X (· ≤ ·)
  map f := BinRelCat.ofHom ⟨f, fun h ↦ f.hom.monotone h⟩

lemma toBinRelCat_eq_toPreord_comp :
    toBinRelCat.{u} = toPreord.{u} ⋙ Preord.toBinRelCat.{u} := rfl

/-- `CompletePreordCat.toBinRelCat` is faithful. -/
instance instFaithfulToBinRelCat : toBinRelCat.{u}.Faithful where
  map_injective h := ext fun x ↦ ConcreteCategory.congr_hom h x

/-- Forgetful functor instance from `CompletePreordCat` to `BinRelCat`. -/
instance hasForgetToBinRelCat : HasForget₂ CompletePreordCat.{u} BinRelCat.{u} where
  forget₂ := toBinRelCat

/-- `CompletePreordCat.toPreord` is not full, because monotone maps need not preserve `IsLUB`. -/
theorem not_full_toPreord : ¬ toPreord.{u}.Full := by
  intro hFull
  let α := Set (ULift.{u} PUnit)
  let X := ofCompleteLattice α
  let constTop : toPreord.obj X ⟶ toPreord.obj X :=
    Preord.ofHom ⟨fun _ ↦ Set.univ, fun _ _ _ ↦ le_rfl⟩
  obtain ⟨g, hg⟩ := hFull.map_surjective constTop
  have hLUB := g.hom.map_isLUB (s := (∅ : Set α)) (b := (⊥ : α)) isLUB_empty
  have hgEmpty : g (⊥ : α) = (Set.univ : α) := ConcreteCategory.congr_hom hg (⊥ : α)
  rw [Set.image_empty, hgEmpty] at hLUB
  have hmem : ULift.up PUnit.unit ∈ (∅ : α) :=
    (hLUB.2 fun _ hmem ↦ False.elim hmem) (Set.mem_univ _)
  exact Set.notMem_empty _ hmem

/-- `CompletePreordCat.toBinRelCat` is not full. -/
theorem not_full_toBinRelCat : ¬ toBinRelCat.{u}.Full := by
  intro hFull
  have hComp : (toPreord.{u} ⋙ Preord.toBinRelCat.{u}).Full := hFull
  exact not_full_toPreord (Functor.Full.of_comp_faithful toPreord Preord.toBinRelCat)

end CompletePreordCat

end CategoryTheory

/-! ### The contravariant power-set function-space functor `Set.completePreordFunctor` -/

namespace Set

open CategoryTheory Opposite

private lemma image_eval_precomp {R : Type u} {I J : Type v} (f : J → I) (j : J)
    (s : Set (I → Set R)) :
    Function.eval j '' ((fun g : I → Set R ↦ g ∘ f) '' s) = Function.eval (f j) '' s := by
  ext y
  simp only [Set.mem_image, Function.eval, Function.comp_apply, exists_exists_and_eq_and]

/-- Contravariant functor `(Type v)ᵒᵖ ⥤ CompletePreordCat.{max u v}` sending `I` to `I → Set R`
ordered pointwise by `⊆`, and `f : J → I` to precomposition `(· ∘ f)`. -/
@[reducible]
def completePreordFunctor (R : Type u) : (Type v)ᵒᵖ ⥤ CompletePreordCat.{max u v} where
  obj I := CompletePreordCat.ofCompleteLattice (I.unop → Set R)
  map {I J} f := CompletePreordCat.ofHom
    (X := CompletePreordCat.ofCompleteLattice (I.unop → Set R))
    (Y := CompletePreordCat.ofCompleteLattice (J.unop → Set R))
    { toFun := fun g ↦ g ∘ f.unop
      monotone' := fun _ _ h j ↦ h (f.unop j)
      map_isLUB' := fun {s b} hb ↦ by
        rw [isLUB_pi] at hb ⊢; intro j; rw [image_eval_precomp]; exact hb (f.unop j)
      map_isGLB' := fun {s d} hd ↦ by
        rw [isGLB_pi] at hd ⊢; intro j; rw [image_eval_precomp]; exact hd (f.unop j) }
  map_id _ := CompletePreordCat.ext fun _ ↦ rfl
  map_comp _ _ := CompletePreordCat.ext fun _ ↦ rfl

@[simp] lemma completePreordFunctor_obj_carrier (R : Type u) (I : (Type v)ᵒᵖ) :
    ((completePreordFunctor R).obj I : Type (max u v)) = (I.unop → Set R) := rfl

@[simp] lemma completePreordFunctor_map_apply (R : Type u) {I J : (Type v)ᵒᵖ} (f : I ⟶ J)
    (g : I.unop → Set R) : (completePreordFunctor R).map f g = g ∘ f.unop := rfl

lemma completePreordFunctor_map_sSup (R : Type u) {I J : (Type v)ᵒᵖ} (f : I ⟶ J)
    (s : Set (I.unop → Set R)) :
    (completePreordFunctor R).map f (sSup s) = sSup ((completePreordFunctor R).map f '' s) :=
  ((completePreordFunctor R).map f).hom.map_sSup s

lemma completePreordFunctor_map_sInf (R : Type u) {I J : (Type v)ᵒᵖ} (f : I ⟶ J)
    (s : Set (I.unop → Set R)) :
    (completePreordFunctor R).map f (sInf s) = sInf ((completePreordFunctor R).map f '' s) :=
  ((completePreordFunctor R).map f).hom.map_sInf s

lemma completePreordFunctor_map_iSup (R : Type u) {I J : (Type v)ᵒᵖ} (f : I ⟶ J)
    {ι : Sort*} (g : ι → (I.unop → Set R)) :
    (completePreordFunctor R).map f (⨆ k, g k) = ⨆ k, (completePreordFunctor R).map f (g k) :=
  ((completePreordFunctor R).map f).hom.map_iSup g

lemma completePreordFunctor_map_iInf (R : Type u) {I J : (Type v)ᵒᵖ} (f : I ⟶ J)
    {ι : Sort*} (g : ι → (I.unop → Set R)) :
    (completePreordFunctor R).map f (⨅ k, g k) = ⨅ k, (completePreordFunctor R).map f (g k) :=
  ((completePreordFunctor R).map f).hom.map_iInf g

end Set

/-! ### Nontrivial separation witnesses on `Set Bool` and `Fin 3` -/

namespace CategoryTheory.BinRelCat

/-- Non-transitive reflexive relation on `Fin 3`: equality together with `0 ↦ 1 ↦ 2`. -/
def finThreePathRel (a b : Fin 3) : Prop := a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- Strict non-reflexive, non-transitive step relation on `Fin 3`: `0 ↦ 1 ↦ 2`. -/
def finThreeStrictPathRel (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- Reflexive non-transitive object on `Fin 3` in `BinRelCat.{0}`. -/
def finThreePath : BinRelCat.{0} := BinRelCat.of (Fin 3) finThreePathRel

/-- Non-reflexive, non-transitive object on `Fin 3` in `BinRelCat.{0}`. -/
def finThreeStrictPath : BinRelCat.{0} := BinRelCat.of (Fin 3) finThreeStrictPathRel

lemma finThreePath_isReflexive : finThreePath.IsReflexive := ⟨fun _ ↦ Or.inl rfl⟩

lemma finThreePath_not_isTransitive : ¬ finThreePath.IsTransitive := fun h ↦ by
  have h01 : finThreePathRel 0 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : finThreePathRel 1 2 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have h02 : finThreePathRel 0 2 := h.trans (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) h01 h12
  simp [finThreePathRel] at h02

lemma finThreeStrictPath_not_isReflexive : ¬ finThreeStrictPath.IsReflexive := fun h ↦ by
  have h00 : finThreeStrictPathRel 0 0 := h.refl (0 : Fin 3)
  simp [finThreeStrictPathRel] at h00

lemma finThreeStrictPath_not_hasRightBounds : ¬ finThreeStrictPath.HasRightBounds := fun h ↦ by
  obtain ⟨_, ⟨h20, _⟩ | ⟨h21, _⟩⟩ := h (2 : Fin 3)
  · exact absurd h20 (by decide)
  · exact absurd h21 (by decide)

/-- The point functor selecting `finThreePath` does not factor through `Preord.toBinRelCat`. -/
theorem not_factors_finThreePath :
    ¬ ∃ G : Discrete PUnit.{1} ⥤ Preord.{0},
      Nonempty (G ⋙ Preord.toBinRelCat ≅
        (Functor.const (Discrete PUnit.{1})).obj finThreePath) := by
  rw [exists_comp_preordToBinRelCat_iso_iff]
  intro h; exact finThreePath_not_isTransitive (h ⟨PUnit.unit⟩).2

end CategoryTheory.BinRelCat

namespace CategoryTheory.CompletePreordCat

/-- Nontrivial complete preorder on `Set Bool` (`∅ ≠ Set.univ`). -/
abbrev setBool : CompletePreordCat.{0} := ofCompleteLattice (Set Bool)

lemma setBool_nontrivial : Nontrivial setBool :=
  ⟨⟨(∅ : Set Bool), Set.univ, fun h ↦ Set.notMem_empty true (h.symm ▸ Set.mem_univ true)⟩⟩

lemma setBool_isCompletePreorder : Order.IsCompletePreorder (Set Bool) := setBool.isComplete

/-- The point functor selecting `toBinRelCat.obj setBool` factors through `PartOrd.toBinRelCat`. -/
theorem factors_partOrd_setBool :
    ∃ G : Discrete PUnit.{1} ⥤ PartOrd.{0},
      G ⋙ PartOrd.toBinRelCat =
        (Functor.const (Discrete PUnit.{1})).obj (toBinRelCat.obj setBool) := by
  rw [BinRelCat.exists_comp_partOrdToBinRelCat_eq_iff]
  intro _
  exact ⟨PartOrd.toBinRelCat_obj_isReflexive (PartOrd.of (Set Bool)),
    PartOrd.toBinRelCat_obj_isTransitive (PartOrd.of (Set Bool)),
    PartOrd.toBinRelCat_obj_isAntisymmetric (PartOrd.of (Set Bool))⟩

/-- `setBool` is not isomorphic in `BinRelCat` to `finThreePath`. -/
theorem not_iso_setBool_finThreePath :
    IsEmpty (toBinRelCat.obj setBool ≅ BinRelCat.finThreePath) := by
  refine ⟨fun e ↦ BinRelCat.finThreePath_not_isTransitive ?_⟩
  exact (BinRelCat.isTransitive_congr e).mp
    (Preord.toBinRelCat_obj_isTransitive (toPreord.obj setBool))

/-- Indiscrete preorder on `Bool` where every pair is related (`fun _ _ ↦ True`). -/
def indiscreteBool : CompletePreordCat.{0} :=
  let str : Preorder Bool :=
    { le := fun _ _ ↦ True
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ trivial
      le_trans := fun _ _ _ _ _ ↦ trivial
      lt_iff_le_not_ge := fun _ _ ↦ by simp }
  @CompletePreordCat.of Bool str fun _ ↦ ⟨true, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

lemma indiscreteBool_not_isAntisymmetric :
    ¬ (toBinRelCat.obj indiscreteBool).IsAntisymmetric := fun h ↦
  Bool.false_ne_true (h.antisymm false true trivial trivial)

/-- `indiscreteBool` is a complete preorder whose underlying relation does not factor through
`PartOrd.toBinRelCat` (while factoring through `Preord.toBinRelCat`). -/
theorem not_factors_partOrd_indiscreteBool :
    ¬ ∃ G : Discrete PUnit.{1} ⥤ PartOrd.{0},
      Nonempty (G ⋙ PartOrd.toBinRelCat ≅
        (Functor.const (Discrete PUnit.{1})).obj (toBinRelCat.obj indiscreteBool)) := by
  rw [BinRelCat.exists_comp_partOrdToBinRelCat_iso_iff]
  intro h; exact indiscreteBool_not_isAntisymmetric (h ⟨PUnit.unit⟩).2.2

end CategoryTheory.CompletePreordCat
