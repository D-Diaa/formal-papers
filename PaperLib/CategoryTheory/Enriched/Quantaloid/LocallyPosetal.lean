module

public import PaperLib.CategoryTheory.Dagger.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.Lax
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Locally Posetal 2-Categories, Poset-Lax Functors, and 2-Meet-Semilattices

This module formalizes locally posetal (strict) 2-categories via `Prop`-valued monotonicity
mixins on poset-enriched hom-sets, together with poset-lax functors, monoidal and dagger
compatibility, `2`-meet-semilattices, a strict `Bicategory` bridge, relational instances on
`RelCat`, and a non-discrete ordered-monoid witness, all under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.LocallyPosetal`: monotonicity of composition on partially ordered
  hom-sets.
- `PaperLib.CategoryTheory.LocallyPosetalMonoidal`,
  `PaperLib.CategoryTheory.LocallyPosetalDagger`: monotonicity of monoidal tensor products and
  daggers.
- `PaperLib.CategoryTheory.LocallyPosetal.Wrap`,
  `PaperLib.CategoryTheory.LocallyPosetal.LocallyDiscretePoset`: strict bicategory and discrete
  local-poset wrappers.
- `PaperLib.CategoryTheory.LocallyPosetal.LaxFunctor`: lax `2`-functors between locally posetal
  `2`-categories (`id_le_mapId`, `mapComp_le`, `map_mono`, `PreservesInf`, `preservesInf_iff`),
  with identity, composition, and conversion to/from Mathlib's `Bicategory.LaxFunctor` on wrapped
  strict bicategories.

## Main results

- `PaperLib.CategoryTheory.LocallyPosetal.Wrap.instBicategory`,
  `PaperLib.CategoryTheory.LocallyPosetal.Wrap.instStrict`,
  `PaperLib.CategoryTheory.LocallyPosetal.LaxFunctor.ofBicategory_toBicategory`: strict
  bicategory realization and round-trip identity for poset-lax functors.
- `PaperLib.CategoryTheory.LocallyPosetal.instSemilatticeInfRelCatHom`,
  `PaperLib.CategoryTheory.LocallyPosetal.instLocallyPosetalRelCat`,
  `PaperLib.CategoryTheory.LocallyPosetal.instLocallyPosetalDaggerRelCat`: scoped `LocallyPosetal`,
  `SemilatticeInf`, and `LocallyPosetalDagger` structures on `RelCat` under
  `PaperLib.CategoryTheory.LocallyPosetal`.
- `PaperLib.CategoryTheory.LocallyPosetal.boolOrderedMonoid_exists_lt`: concrete non-discrete
  locally posetal `2`-category on a single-object ordered monoid over `Bool`.

## References

- P. J. Freyd and A. Scedrov, *Categories, Allegories*, North-Holland Mathematical Library,
  vol. 39, North-Holland, Amsterdam, 1990. DOI: `10.1016/s0924-6509(08)x7003-5`.
- K. I. Rosenthal, *The Theory of Quantaloids*, Pitman Research Notes in Mathematics Series,
  vol. 348, Chapman & Hall/CRC, Boca Raton, 1996. DOI: `10.1201/9781498710404`.
- I. Stubbe, *Categorical structures enriched in a quantaloid: categories, distributors and
  functors*, Theory and Applications of Categories 14 (2005), no. 1, 1–45.
  DOI: `10.70930/tac/3d34lf7w`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002. DOI: `10.1017/cbo9780511809088`, ISBN `0-521-78451-4`.
-/

public section

open CategoryTheory MonoidalCategory DaggerCategory

namespace PaperLib.CategoryTheory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-- A category with partially ordered hom-sets is locally posetal (`2`-poset) when composition
is monotone in both arguments. -/
class LocallyPosetal (C : Type u) [Category.{v} C] [∀ X Y : C, PartialOrder (X ⟶ Y)] : Prop where
  /-- Composition preserves the local partial order on morphisms. -/
  comp_mono {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
      f ≫ g ≤ f' ≫ g'

namespace LocallyPosetal

section Basic

variable {C : Type u} [Category.{v} C] [∀ X Y : C, PartialOrder (X ⟶ Y)] [LocallyPosetal C]

lemma whiskerLeft_comp_mono {X Y Z : C} (f : X ⟶ Y) {g g' : Y ⟶ Z} (hg : g ≤ g') :
    f ≫ g ≤ f ≫ g' :=
  comp_mono le_rfl hg

lemma comp_whiskerRight_mono {X Y Z : C} {f f' : X ⟶ Y} (hf : f ≤ f') (g : Y ⟶ Z) :
    f ≫ g ≤ f' ≫ g :=
  comp_mono hf le_rfl

end Basic

section Wrap

/-- Strict `2`-category wrapper around a `LocallyPosetal` category, realizing inequalities `f ≤ g`
as thin `2`-morphisms `ULift (PLift (f ≤ g))` in Mathlib's `Bicategory` interface. -/
@[ext]
structure Wrap (C : Type u) : Type u where
  /-- Unwrap an object of the locally posetal `2`-category. -/
  as : C

namespace Wrap

@[simp]
lemma mk_as {C : Type u} (X : Wrap C) : mk X.as = X := rfl

variable {C : Type u} [Category.{v} C]

instance instCategoryStruct : CategoryStruct (Wrap C) where
  Hom X Y := X.as ⟶ Y.as
  id X := 𝟙 X.as
  comp f g := f ≫ g

instance instCategoryHom [∀ X Y : C, PartialOrder (X ⟶ Y)] (X Y : Wrap C) :
    SmallCategory (X ⟶ Y) :=
  Preorder.smallCategory (X.as ⟶ Y.as)

instance instBicategory [∀ X Y : C, PartialOrder (X ⟶ Y)] [LocallyPosetal C] :
    Bicategory (Wrap C) where
  whiskerLeft _ _ _ η := homOfLE (whiskerLeft_comp_mono _ (leOfHom η))
  whiskerRight η _ := homOfLE (comp_whiskerRight_mono (leOfHom η) _)
  associator f g h := eqToIso (Category.assoc f g h)
  leftUnitor f := eqToIso (Category.id_comp f)
  rightUnitor f := eqToIso (Category.comp_id f)

instance instStrict [∀ X Y : C, PartialOrder (X ⟶ Y)] [LocallyPosetal C] :
    Bicategory.Strict (Wrap C) where
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

end Wrap

end Wrap

section DiscreteOrder

/-- Type wrapper equipping any category `C` with the discrete (`f ≤ g ↔ f = g`) partial order on
each hom-set, making `C` a locally posetal `2`-category. -/
@[ext]
structure LocallyDiscretePoset (C : Type u) : Type u where
  /-- Unwrap an object from the discrete local-poset wrapper. -/
  as : C

namespace LocallyDiscretePoset

@[simp]
lemma mk_as {C : Type u} (X : LocallyDiscretePoset C) : mk X.as = X := rfl

variable {C : Type u} [Category.{v} C]

instance instCategory : Category (LocallyDiscretePoset C) where
  Hom X Y := X.as ⟶ Y.as
  id X := 𝟙 X.as
  comp f g := f ≫ g

instance instPartialOrderHom (X Y : LocallyDiscretePoset C) : PartialOrder (X ⟶ Y) where
  le := (· = ·)
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 _ := h1

@[simp]
lemma le_iff_eq {X Y : LocallyDiscretePoset C} {f g : X ⟶ Y} : f ≤ g ↔ f = g := Iff.rfl

instance instLocallyPosetal : LocallyPosetal (LocallyDiscretePoset C) where
  comp_mono := by
    intro X Y Z f f' g g' hf hg
    rw [le_iff_eq] at hf hg ⊢
    subst hf; subst hg; rfl

end LocallyDiscretePoset

end DiscreteOrder

section LaxFunctor

open scoped CategoryTheory.Bicategory

/-- A lax functor between locally posetal `2`-categories (`2`-posets): an object map and a
monotone map on hom-posets satisfying lax unitality `𝟙 (obj X) ≤ map (𝟙 X)` and lax functoriality
`map f ≫ map g ≤ map (f ≫ g)`. -/
structure LaxFunctor (B : Type u₁) [Category.{v₁} B] [∀ X Y : B, PartialOrder (X ⟶ Y)]
    (C : Type u₂) [Category.{v₂} C] [∀ X Y : C, PartialOrder (X ⟶ Y)] where
  /-- Action on objects. -/
  obj : B → C
  /-- Action on `1`-morphisms. -/
  map {X Y : B} : (X ⟶ Y) → (obj X ⟶ obj Y)
  /-- Monotonicity on `2`-morphisms (`f ≤ g → map f ≤ map g`). -/
  map_mono {X Y : B} {f g : X ⟶ Y} (h : f ≤ g) : map f ≤ map g
  /-- Lax unity constraint `𝟙 (obj X) ≤ map (𝟙 X)`. -/
  id_le_mapId (X : B) : 𝟙 (obj X) ≤ map (𝟙 X)
  /-- Lax composition constraint `map f ≫ map g ≤ map (f ≫ g)`. -/
  mapComp_le {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) : map f ≫ map g ≤ map (f ≫ g)

attribute [simp] LaxFunctor.id_le_mapId LaxFunctor.mapComp_le

namespace LaxFunctor

variable {B : Type u₁} [Category.{v₁} B] [∀ X Y : B, PartialOrder (X ⟶ Y)]
  {C : Type u₂} [Category.{v₂} C] [∀ X Y : C, PartialOrder (X ⟶ Y)]
  {D : Type u₃} [Category.{v₃} D] [∀ X Y : D, PartialOrder (X ⟶ Y)]

@[ext (iff := false)]
lemma ext {F G : LaxFunctor B C} (hobj : F.obj = G.obj)
    (hmap : ∀ (X Y : B) (f : X ⟶ Y),
      F.map f ≫ eqToHom (congrFun hobj Y) = eqToHom (congrFun hobj X) ≫ G.map f) :
    F = G := by
  cases F
  cases G
  dsimp at hobj hmap
  subst hobj
  congr 1
  funext X Y f
  simpa using hmap X Y f

/-- The identity lax functor on a locally posetal `2`-category. -/
@[expose, simps]
def id (B : Type u₁) [Category.{v₁} B] [∀ X Y : B, PartialOrder (X ⟶ Y)] :
    LaxFunctor B B where
  obj X := X
  map f := f
  map_mono h := h
  id_le_mapId _ := le_rfl
  mapComp_le _ _ := le_rfl

/-- Composition of lax functors between locally posetal `2`-categories. -/
@[expose, simps]
def comp (F : LaxFunctor B C) (G : LaxFunctor C D) :
    LaxFunctor B D where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_mono h := G.map_mono (F.map_mono h)
  id_le_mapId X := (G.id_le_mapId (F.obj X)).trans (G.map_mono (F.id_le_mapId X))
  mapComp_le f g := (G.mapComp_le (F.map f) (F.map g)).trans (G.map_mono (F.mapComp_le f g))

@[simp]
lemma id_comp (F : LaxFunctor B C) : comp (id B) F = F := rfl

@[simp]
lemma comp_id (F : LaxFunctor B C) : comp F (id C) = F := rfl

lemma comp_assoc {E : Type*} [Category* E] [∀ X Y : E, PartialOrder (X ⟶ Y)]
    (F : LaxFunctor B C) (G : LaxFunctor C D) (H : LaxFunctor D E) :
    comp (comp F G) H = comp F (comp G H) := rfl

/-- Convert a `LocallyPosetal.LaxFunctor B C` into a Mathlib `Bicategory.LaxFunctor` between the
wrapped strict bicategories `Wrap B ⥤ᴸ Wrap C`. -/
@[expose, simps]
def toBicategory [LocallyPosetal B] [LocallyPosetal C] (F : LaxFunctor B C) :
    Wrap B ⥤ᴸ Wrap C where
  obj X := ⟨F.obj X.as⟩
  map f := F.map f
  map₂ η := homOfLE (F.map_mono (leOfHom η))
  mapId X := homOfLE (F.id_le_mapId X.as)
  mapComp f g := homOfLE (F.mapComp_le f g)

/-- Convert a Mathlib `Bicategory.LaxFunctor` from `Wrap B` to `Wrap C` back into a
`LocallyPosetal.LaxFunctor B C`. -/
@[expose, simps]
def ofBicategory [LocallyPosetal B] [LocallyPosetal C] (F : Wrap B ⥤ᴸ Wrap C) :
    LaxFunctor B C where
  obj X := (F.obj ⟨X⟩).as
  map {X Y} f := F.map (X := Wrap.mk X) (Y := Wrap.mk Y) f
  map_mono h := leOfHom (F.map₂ (homOfLE h))
  id_le_mapId X := leOfHom (F.mapId (Wrap.mk X))
  mapComp_le f g := leOfHom (F.mapComp f g)

@[simp]
lemma ofBicategory_toBicategory [LocallyPosetal B] [LocallyPosetal C] (F : LaxFunctor B C) :
    ofBicategory (toBicategory F) = F := rfl

/-- A lax functor between `2`-meet-semilattices (locally posetal `2`-categories whose hom-sets
are `SemilatticeInf`s) preserves binary meets when `map (f ⊓ g) = map f ⊓ map g`. -/
class PreservesInf {B : Type u₁} [Category.{v₁} B] [∀ X Y : B, SemilatticeInf (X ⟶ Y)]
    {C : Type u₂} [Category.{v₂} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)]
    (F : LaxFunctor B C) : Prop where
  /-- Binary meets are preserved on each hom-semilattice. -/
  map_inf {X Y : B} (f g : X ⟶ Y) : F.map (f ⊓ g) = F.map f ⊓ F.map g

attribute [simp] PreservesInf.map_inf

/-- Equational characterization of `PreservesInf`. -/
lemma preservesInf_iff {B : Type u₁} [Category.{v₁} B] [∀ X Y : B, SemilatticeInf (X ⟶ Y)]
    {C : Type u₂} [Category.{v₂} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)]
    (F : LaxFunctor B C) :
    F.PreservesInf ↔ ∀ {X Y : B} (f g : X ⟶ Y), F.map (f ⊓ g) = F.map f ⊓ F.map g :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

lemma map_inf_le {B : Type u₁} [Category.{v₁} B] [∀ X Y : B, SemilatticeInf (X ⟶ Y)]
    {C : Type u₂} [Category.{v₂} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)]
    (F : LaxFunctor B C) {X Y : B} (f g : X ⟶ Y) :
    F.map (f ⊓ g) ≤ F.map f ⊓ F.map g :=
  le_inf (F.map_mono inf_le_left) (F.map_mono inf_le_right)

end LaxFunctor

end LaxFunctor

end LocallyPosetal

/-- A monoidal locally posetal `2`-category has monotone tensor product of morphisms. -/
class LocallyPosetalMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [∀ X Y : C, PartialOrder (X ⟶ Y)] : Prop extends LocallyPosetal C where
  /-- Tensor product of morphisms preserves the local partial order. -/
  tensorHom_mono {W X Y Z : C} {f f' : W ⟶ X} {g g' : Y ⟶ Z} (hf : f ≤ f') (hg : g ≤ g') :
      f ⊗ₘ g ≤ f' ⊗ₘ g'

lemma LocallyPosetalMonoidal.whiskerLeft_mono {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [∀ X Y : C, PartialOrder (X ⟶ Y)] [LocallyPosetalMonoidal C]
    (X : C) {Y Z : C} {f f' : Y ⟶ Z} (hf : f ≤ f') :
    X ◁ f ≤ X ◁ f' := by
  simpa only [← MonoidalCategory.id_tensorHom] using
    LocallyPosetalMonoidal.tensorHom_mono (le_refl (𝟙 X)) hf

lemma LocallyPosetalMonoidal.whiskerRight_mono {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [∀ X Y : C, PartialOrder (X ⟶ Y)] [LocallyPosetalMonoidal C]
    {X Y : C} {f f' : X ⟶ Y} (hf : f ≤ f') (Z : C) :
    f ▷ Z ≤ f' ▷ Z := by
  simpa only [← MonoidalCategory.tensorHom_id] using
    LocallyPosetalMonoidal.tensorHom_mono hf (le_refl (𝟙 Z))

/-- A dagger locally posetal `2`-category has monotone dagger operation. -/
class LocallyPosetalDagger (C : Type u) [DaggerCategory.{v} C]
    [∀ X Y : C, PartialOrder (X ⟶ Y)] : Prop extends LocallyPosetal C where
  /-- Dagger preserves the local partial order on morphisms. -/
  dagger_mono {X Y : C} {f g : X ⟶ Y} (h : f ≤ g) : f† ≤ g†

namespace LocallyPosetal

section RelCatInstance

/-- Hom-sets in `RelCat` carry a canonical `SemilatticeInf` (and `PartialOrder`) under inclusion
of binary relations. -/
scoped instance instSemilatticeInfRelCatHom (X Y : RelCat.{u}) : SemilatticeInf (X ⟶ Y) where
  le r s := r.rel ≤ s.rel
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  le_antisymm r s h1 h2 := RelCat.Hom.ext r s (le_antisymm h1 h2)
  inf r s := .ofRel (r.rel ⊓ s.rel)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2

@[scoped simp]
lemma relCat_le_iff {X Y : RelCat.{u}} (r s : X ⟶ Y) : r ≤ s ↔ r.rel ≤ s.rel := Iff.rfl

@[scoped simp]
lemma relCat_inf_rel {X Y : RelCat.{u}} (r s : X ⟶ Y) : (r ⊓ s).rel = r.rel ⊓ s.rel := rfl

/-- `RelCat` is locally posetal under inclusion of binary relations. -/
scoped instance instLocallyPosetalRelCat : LocallyPosetal RelCat.{u} where
  comp_mono {X Y Z r r' s s'} hr hs p hp := by
    obtain ⟨y, hxy, hyz⟩ := hp
    exact ⟨y, hr hxy, hs hyz⟩

/-- Relational converse on `RelCat` is monotone under relation inclusion. -/
scoped instance instLocallyPosetalDaggerRelCat : LocallyPosetalDagger RelCat.{u} where
  dagger_mono {_ _ _ _} h _ hp := h hp

end RelCatInstance

section SeparationWitness

/-- Single-object ordered monoid `(Bool, (· && ·), true, ≤)` viewed as a locally posetal
`2`-category that is not locally discrete (`false < true`). -/
inductive BoolMonObj : Type
  | star : BoolMonObj
  deriving DecidableEq

instance instCategoryBoolMonObj : Category BoolMonObj where
  Hom _ _ := Bool
  id _ := true
  comp a b := a && b
  id_comp a := Bool.true_and a
  comp_id a := Bool.and_true a
  assoc a b c := Bool.and_assoc a b c

instance instPartialOrderBoolMonObjHom (X Y : BoolMonObj) : PartialOrder (X ⟶ Y) :=
  inferInstanceAs (PartialOrder Bool)

instance instLocallyPosetalBoolMonObj : LocallyPosetal BoolMonObj where
  comp_mono {X Y Z f f' g g'} hf hg := by
    change f ≤ f' at hf
    change g ≤ g' at hg
    change (f && g) ≤ (f' && g')
    cases f <;> cases f' <;> cases g <;> cases g' <;> simp_all

/-- `BoolMonObj` is a genuine locally posetal `2`-category with a strict `2`-morphism
`false < true`. -/
theorem boolOrderedMonoid_exists_lt :
    ∃ (f g : BoolMonObj.star ⟶ BoolMonObj.star), f < g :=
  ⟨false, true, Bool.false_lt_true⟩

end SeparationWitness

end LocallyPosetal

end PaperLib.CategoryTheory
