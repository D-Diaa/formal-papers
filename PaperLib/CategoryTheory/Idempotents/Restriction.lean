module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.CategoryTheory.Category.PartialFun
public import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# Cockett–Lack Restriction Categories, Meet-Semilattices, and Partial Functions

This module formalizes Cockett and Lack's axioms (R.1)–(R.4) for a restriction category
(`CategoryTheory.RestrictionCategory`), total morphisms
(`CategoryTheory.RestrictionCategory.IsTotal`), restriction idempotents
(`CategoryTheory.RestrictionCategory.IsRestrictionIdempotent`) and their associated objects in the
Karoubi envelope (`CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.toKaroubiObj`), the
bundled commutative idempotent monoid and bounded meet-semilattice $\mathcal{O}(X)$ of restriction
idempotents (`CategoryTheory.RestrictionCategory.RestrictionIdempotent`), restriction functors
(`CategoryTheory.Functor.IsRestriction`) and their induced semilattice/monoid homomorphisms
(`CategoryTheory.Functor.mapRestrictionIdempotent`), product restriction categories, and the
canonical concrete restriction structure on Mathlib's category `PartialFun` of types and partial
functions together with explicit positive and negative non-tautology witnesses on
`PartialFun.of Bool`.

## Main declarations

- `CategoryTheory.RestrictionCategory`: Cockett–Lack restriction category typeclass
- `CategoryTheory.RestrictionCategory.IsTotal`: total morphisms satisfying `res f = 𝟙 X`
- `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent`: predicate `res e = e`
- `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.toKaroubiObj`: object in
  `Idempotents.Karoubi C` attached to a restriction idempotent
- `CategoryTheory.RestrictionCategory.RestrictionIdempotent`: bundled carrier $\mathcal{O}(X)$
  equipped with `CommMonoid`, `SemilatticeInf`, and `OrderTop` structures
- `CategoryTheory.RestrictionCategory.resIdempotent`: bundled restriction operator sending
  `f : X ⟶ Y` to its domain element in `RestrictionIdempotent X`
- `CategoryTheory.Functor.IsRestriction`: `Prop`-valued mixin class for restriction functors
- `CategoryTheory.Functor.mapRestrictionIdempotent`: induced monoid and meet-semilattice map
  `RestrictionIdempotent X →* RestrictionIdempotent (F.obj X)`
- `CategoryTheory.RestrictionCategory.prod`: product restriction category instance on `C × D`
- `CategoryTheory.RestrictionCategory.partialFun`: restriction category instance on `PartialFun`
- `CategoryTheory.RestrictionCategory.onlyTrue`: nontrivial restriction idempotent on
  `PartialFun.of Bool` that is not total
- `CategoryTheory.RestrictionCategory.swapBool`: total automorphism on `PartialFun.of Bool` that
  is not a restriction idempotent

## Source correspondence

- `\label{sec:restriction_category}`: module overview and scope.
- `\label{def:restriction_category_and_idempotents}`:
  `CategoryTheory.RestrictionCategory`, `CategoryTheory.RestrictionCategory.IsTotal`,
  `CategoryTheory.RestrictionCategory.isTotal_iff`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent`,
  `CategoryTheory.RestrictionCategory.isRestrictionIdempotent_iff`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.hom`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.hom_def`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.mk_hom`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.isRestrictionIdempotent`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.res_hom`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.hom_idem`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.ext`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.hom_inj`,
  `CategoryTheory.RestrictionCategory.resIdempotent`,
  `CategoryTheory.RestrictionCategory.resIdempotent_def`,
  `CategoryTheory.RestrictionCategory.resIdempotent_hom`,
  `CategoryTheory.RestrictionCategory.resIdempotent_hom_self`,
  `CategoryTheory.Functor.IsRestriction`.
- `\label{thm:restriction_category_identities_and_idempotent_algebra}`:
  `CategoryTheory.RestrictionCategory.res_idem`,
  `CategoryTheory.RestrictionCategory.res_id`,
  `CategoryTheory.RestrictionCategory.res_res`,
  `CategoryTheory.RestrictionCategory.res_comp_res_right`,
  `CategoryTheory.RestrictionCategory.res_comp_res_self`,
  `CategoryTheory.RestrictionCategory.res_self_comp_res`,
  `CategoryTheory.RestrictionCategory.res_eq_id_of_mono`,
  `CategoryTheory.RestrictionCategory.res_eq_id_of_isIso`,
  `CategoryTheory.RestrictionCategory.IsTotal.id`,
  `CategoryTheory.RestrictionCategory.IsTotal.res_comp_of_right`,
  `CategoryTheory.RestrictionCategory.IsTotal.comp`,
  `CategoryTheory.RestrictionCategory.IsTotal.of_mono`,
  `CategoryTheory.RestrictionCategory.IsTotal.of_isIso`,
  `CategoryTheory.RestrictionCategory.isRestrictionIdempotent_res`,
  `CategoryTheory.RestrictionCategory.isRestrictionIdempotent_iff_exists_res`,
  `CategoryTheory.RestrictionCategory.isRestrictionIdempotent_iff_exists_endo_res`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.id`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.res_eq`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.idem`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.isIdempotentElem_end`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.toKaroubiObj`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.toKaroubiObj_def`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.toKaroubiObj_X`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.toKaroubiObj_p`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.comm`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.comp`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.res_comp`,
  `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent.comp_eq_res_comp`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.instMul`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.mul_hom`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.instOne`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.one_hom`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.instCommMonoid`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.mul_self`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.isIdempotentElem_self`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.instSemilatticeInf`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.le_iff_hom_comp`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.le_iff_mul_eq_left`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.inf_eq_mul`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.inf_hom`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.instOrderTop`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.top_eq_one`,
  `CategoryTheory.RestrictionCategory.RestrictionIdempotent.top_hom`,
  `CategoryTheory.RestrictionCategory.resIdempotent_id`,
  `CategoryTheory.RestrictionCategory.resIdempotent_eq_one_iff`,
  `CategoryTheory.RestrictionCategory.resIdempotent_res`,
  `CategoryTheory.RestrictionCategory.resIdempotent_res_comp`,
  `CategoryTheory.RestrictionCategory.resIdempotent_comp_res_right`,
  `CategoryTheory.RestrictionCategory.resIdempotent_comp_le`.
- `\label{prop:restriction_functor_properties}`:
  `CategoryTheory.Functor.IsRestriction.map_res`,
  `CategoryTheory.Functor.IsRestriction.id`,
  `CategoryTheory.Functor.IsRestriction.comp`,
  `CategoryTheory.Functor.IsRestriction.map_isTotal`,
  `CategoryTheory.Functor.IsRestriction.map_isRestrictionIdempotent`,
  `CategoryTheory.Functor.mapRestrictionIdempotent`,
  `CategoryTheory.Functor.mapRestrictionIdempotent_def`,
  `CategoryTheory.Functor.mapRestrictionIdempotent_hom`,
  `CategoryTheory.Functor.mapRestrictionIdempotent_resIdempotent`,
  `CategoryTheory.Functor.monotone_mapRestrictionIdempotent`,
  `CategoryTheory.Functor.mapRestrictionIdempotent_inf`,
  `CategoryTheory.Functor.mapRestrictionIdempotent_top`.
- `\label{prop:partial_fun_and_product_restriction_categories}`:
  `CategoryTheory.RestrictionCategory.prod`,
  `CategoryTheory.RestrictionCategory.prod_res_fst`,
  `CategoryTheory.RestrictionCategory.prod_res_snd`,
  `CategoryTheory.RestrictionCategory.instIsRestrictionProdFst`,
  `CategoryTheory.RestrictionCategory.instIsRestrictionProdSnd`,
  `CategoryTheory.RestrictionCategory.pfunDomId`,
  `CategoryTheory.RestrictionCategory.pfunDomId_def`,
  `CategoryTheory.RestrictionCategory.pfunDomId_apply`,
  `CategoryTheory.RestrictionCategory.dom_pfunDomId`,
  `CategoryTheory.RestrictionCategory.pfunDomId_id`,
  `CategoryTheory.RestrictionCategory.pfunDomId_pfunDomId`,
  `CategoryTheory.RestrictionCategory.pfunDomId_comp_self`,
  `CategoryTheory.RestrictionCategory.pfunDomId_comm`,
  `CategoryTheory.RestrictionCategory.pfunDomId_res_comp`,
  `CategoryTheory.RestrictionCategory.pfun_comp_domId`,
  `CategoryTheory.RestrictionCategory.partialFun`,
  `CategoryTheory.RestrictionCategory.res_partialFun`,
  `CategoryTheory.RestrictionCategory.id_partialFun`,
  `CategoryTheory.RestrictionCategory.isTotal_partialFun_iff`,
  `CategoryTheory.RestrictionCategory.isTotal_typeToPartialFun_map`,
  `CategoryTheory.RestrictionCategory.onlyTrue`,
  `CategoryTheory.RestrictionCategory.onlyTrue_def`,
  `CategoryTheory.RestrictionCategory.onlyTrue_apply`,
  `CategoryTheory.RestrictionCategory.isRestrictionIdempotent_onlyTrue`,
  `CategoryTheory.RestrictionCategory.onlyTrue_ne_id`,
  `CategoryTheory.RestrictionCategory.not_isTotal_onlyTrue`,
  `CategoryTheory.RestrictionCategory.swapBoolIso`,
  `CategoryTheory.RestrictionCategory.swapBool`,
  `CategoryTheory.RestrictionCategory.swapBool_def`,
  `CategoryTheory.RestrictionCategory.swapBoolIso_hom`,
  `CategoryTheory.RestrictionCategory.swapBoolIso_inv`,
  `CategoryTheory.RestrictionCategory.swapBool_comp_swapBool`,
  `CategoryTheory.RestrictionCategory.swapBool_apply`,
  `CategoryTheory.RestrictionCategory.isTotal_swapBool`,
  `CategoryTheory.RestrictionCategory.swapBool_ne_id`,
  `CategoryTheory.RestrictionCategory.not_isRestrictionIdempotent_swapBool`.
-/

public section

namespace CategoryTheory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-- A restriction category is a category `C` equipped with a restriction operator assigning to
each morphism `f : X ⟶ Y` an endomorphism `res f : X ⟶ X` satisfying the four Cockett–Lack axioms
(R.1)–(R.4). -/
class RestrictionCategory (C : Type u) [Category.{v} C] : Type (max u v) where
  /-- The restriction idempotent $\bar{f} : X \to X$ of a morphism `f : X ⟶ Y`. -/
  res : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ X)
  /-- (R.1): Precomposing a morphism with its restriction leaves it unchanged
  (`res f ≫ f = f`). -/
  res_comp_self : ∀ {X Y : C} (f : X ⟶ Y), res f ≫ f = f
  /-- (R.2): Restriction idempotents on the same domain commute
  (`res g ≫ res f = res f ≫ res g`). -/
  res_comp_res : ∀ {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z), res g ≫ res f = res f ≫ res g
  /-- (R.3): The restriction of `res g ≫ f` is `res g ≫ res f`. -/
  res_res_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z), res (res g ≫ f) = res g ≫ res f
  /-- (R.4): Postcomposing `f` with `res h` equals precomposing `f` with `res (f ≫ h)`. -/
  comp_res : ∀ {X Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z), f ≫ res h = res (f ≫ h) ≫ f

namespace RestrictionCategory

section Basic

variable {C : Type u} [Category.{v} C] [RestrictionCategory C]

attribute [simp, reassoc (attr := simp)] res_comp_self
attribute [reassoc] res_comp_res
attribute [simp] res_res_comp
attribute [reassoc] comp_res

/-- The restriction of any morphism is idempotent (`res f ≫ res f = res f`). -/
@[reassoc (attr := simp)]
lemma res_idem {X Y : C} (f : X ⟶ Y) : res f ≫ res f = res f := by
  rw [← res_res_comp, res_comp_self]

/-- The restriction of an identity morphism is the identity morphism (`res (𝟙 X) = 𝟙 X`). -/
@[simp]
lemma res_id (X : C) : res (𝟙 X) = 𝟙 X := by
  simpa using res_comp_self (𝟙 X)

/-- Repeated restriction is equal to a single restriction (`res (res f) = res f`). -/
@[simp]
lemma res_res {X Y : C} (f : X ⟶ Y) : res (res f) = res f := by
  simpa using res_res_comp (𝟙 X) f

/-- Restricting the codomain of `f` by `res g` has the same restriction as `f ≫ g`
(`res (f ≫ res g) = res (f ≫ g)`). -/
@[simp]
lemma res_comp_res_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res (f ≫ res g) = res (f ≫ g) := by
  rw [comp_res, res_res_comp, res_comp_res, ← res_res_comp, res_comp_self_assoc]

/-- The restriction of a composite `f ≫ g` absorbed on the left by `res f` is `res (f ≫ g)`. -/
@[reassoc (attr := simp)]
lemma res_comp_res_self {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res f ≫ res (f ≫ g) = res (f ≫ g) := by
  rw [← res_res_comp, res_comp_self_assoc]

/-- The restriction of a composite `f ≫ g` absorbed on the right by `res f` is `res (f ≫ g)`. -/
@[reassoc (attr := simp)]
lemma res_self_comp_res {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res (f ≫ g) ≫ res f = res (f ≫ g) := by
  rw [res_comp_res, res_comp_res_self]

/-- Every monomorphism in a restriction category has identity restriction (`res f = 𝟙 X`). -/
lemma res_eq_id_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : res f = 𝟙 X := by
  rw [← cancel_mono f, res_comp_self, Category.id_comp]

/-- Every isomorphism in a restriction category has identity restriction (`res f = 𝟙 X`). -/
lemma res_eq_id_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : res f = 𝟙 X :=
  res_eq_id_of_mono f

/-- A morphism `f : X ⟶ Y` in a restriction category is total if its restriction idempotent is
the identity `𝟙 X`. -/
def IsTotal {X Y : C} (f : X ⟶ Y) : Prop := res f = 𝟙 X

/-- Characterization of `CategoryTheory.RestrictionCategory.IsTotal`. -/
@[simp, grind =]
lemma isTotal_iff {X Y : C} (f : X ⟶ Y) : IsTotal f ↔ res f = 𝟙 X := Iff.rfl

namespace IsTotal

/-- Every identity morphism `𝟙 X` is total. -/
lemma id (X : C) : IsTotal (𝟙 X) := res_id X

/-- Postcomposing any morphism `f` with a total morphism `g` preserves the restriction of `f`. -/
lemma res_comp_of_right {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z} (hg : IsTotal g) :
    res (f ≫ g) = res f := by
  rw [← res_comp_res_right, (isTotal_iff g).mp hg, Category.comp_id]

/-- Total morphisms are closed under composition. -/
lemma comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsTotal f) (hg : IsTotal g) :
    IsTotal (f ≫ g) := by
  rw [isTotal_iff, hg.res_comp_of_right f, (isTotal_iff f).mp hf]

/-- Every monomorphism in a restriction category is total. -/
lemma of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : IsTotal f :=
  res_eq_id_of_mono f

/-- Every isomorphism in a restriction category is total. -/
lemma of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : IsTotal f :=
  res_eq_id_of_isIso f

end IsTotal

/-- An endomorphism `e : X ⟶ X` in a restriction category is a restriction idempotent if
`res e = e`. -/
def IsRestrictionIdempotent {X : C} (e : X ⟶ X) : Prop := res e = e

/-- Characterization of `CategoryTheory.RestrictionCategory.IsRestrictionIdempotent`. -/
@[simp, grind =]
lemma isRestrictionIdempotent_iff {X : C} (e : X ⟶ X) :
    IsRestrictionIdempotent e ↔ res e = e := Iff.rfl

/-- Every morphism of the form `res f` is a restriction idempotent. -/
lemma isRestrictionIdempotent_res {X Y : C} (f : X ⟶ Y) :
    IsRestrictionIdempotent (res f) := res_res f

/-- An endomorphism is a restriction idempotent if and only if it is of the form `res f` for some
morphism `f : X ⟶ Y` out of `X`. -/
lemma isRestrictionIdempotent_iff_exists_res {X : C} (e : X ⟶ X) :
    IsRestrictionIdempotent e ↔ ∃ (Y : C) (f : X ⟶ Y), e = res f where
  mp he := ⟨X, e, he.symm⟩
  mpr := fun ⟨_, f, hf⟩ ↦ hf ▸ isRestrictionIdempotent_res f

/-- An endomorphism `e : X ⟶ X` is a restriction idempotent if and only if it is of the form
`res f` for some endomorphism `f : X ⟶ X`. -/
lemma isRestrictionIdempotent_iff_exists_endo_res {X : C} (e : X ⟶ X) :
    IsRestrictionIdempotent e ↔ ∃ f : X ⟶ X, e = res f where
  mp he := ⟨e, he.symm⟩
  mpr := fun ⟨f, hf⟩ ↦ hf ▸ isRestrictionIdempotent_res f

namespace IsRestrictionIdempotent

/-- The identity morphism on `X` is a restriction idempotent. -/
lemma id (X : C) : IsRestrictionIdempotent (𝟙 X) := res_id X

/-- If `e` is a restriction idempotent, then `res e = e`. -/
lemma res_eq {X : C} {e : X ⟶ X} (he : IsRestrictionIdempotent e) : res e = e := he

/-- Any restriction idempotent is idempotent under composition (`e ≫ e = e`). -/
@[reassoc]
lemma idem {X : C} {e : X ⟶ X} (he : IsRestrictionIdempotent e) : e ≫ e = e := by
  rw [← he.res_eq, res_idem]

/-- Any restriction idempotent on `X` defines an idempotent element of the endomorphism monoid
`CategoryTheory.End X`. -/
lemma isIdempotentElem_end {X : C} {e : X ⟶ X} (he : IsRestrictionIdempotent e) :
    _root_.IsIdempotentElem (End.of e : End X) :=
  congrArg End.of he.idem

/-- Canonical object in the Karoubi envelope `Idempotents.Karoubi C` associated to a restriction
idempotent `e : X ⟶ X`. -/
@[expose] def toKaroubiObj {X : C} {e : X ⟶ X} (he : IsRestrictionIdempotent e) :
    Idempotents.Karoubi C where
  X := X
  p := e
  idem := he.idem

/-- Definitional unfolding of `IsRestrictionIdempotent.toKaroubiObj`. -/
lemma toKaroubiObj_def {X : C} {e : X ⟶ X} (he : IsRestrictionIdempotent e) :
    he.toKaroubiObj = { X := X, p := e, idem := he.idem } := rfl

/-- Underlying object of `he.toKaroubiObj`. -/
@[simp]
lemma toKaroubiObj_X {X : C} {e : X ⟶ X} (he : IsRestrictionIdempotent e) :
    he.toKaroubiObj.X = X := rfl

/-- Underlying idempotent endomorphism of `he.toKaroubiObj`. -/
@[simp]
lemma toKaroubiObj_p {X : C} {e : X ⟶ X} (he : IsRestrictionIdempotent e) :
    he.toKaroubiObj.p = e := rfl

/-- Any two restriction idempotents on the same object commute. -/
@[reassoc]
lemma comm {X : C} {e₁ e₂ : X ⟶ X}
    (h₁ : IsRestrictionIdempotent e₁) (h₂ : IsRestrictionIdempotent e₂) :
    e₁ ≫ e₂ = e₂ ≫ e₁ := by
  rw [← h₁.res_eq, ← h₂.res_eq, res_comp_res]

/-- The composition of two restriction idempotents on the same object is a restriction
idempotent. -/
lemma comp {X : C} {e₁ e₂ : X ⟶ X}
    (h₁ : IsRestrictionIdempotent e₁) (h₂ : IsRestrictionIdempotent e₂) :
    IsRestrictionIdempotent (e₁ ≫ e₂) := by
  rw [isRestrictionIdempotent_iff, ← h₁.res_eq, res_res_comp, h₂.res_eq]

/-- Precomposing `f` with a restriction idempotent `e` has restriction `e ≫ res f`. -/
lemma res_comp {X Y : C} {e : X ⟶ X} (he : IsRestrictionIdempotent e) (f : X ⟶ Y) :
    res (e ≫ f) = e ≫ res f := by
  rw [← he.res_eq, res_res_comp]

/-- Postcomposing `f` with a restriction idempotent `e` equals `res (f ≫ e) ≫ f`. -/
@[reassoc]
lemma comp_eq_res_comp {X Y : C} (f : X ⟶ Y) {e : Y ⟶ Y} (he : IsRestrictionIdempotent e) :
    f ≫ e = res (f ≫ e) ≫ f := by
  simpa [he.res_eq] using comp_res f e

end IsRestrictionIdempotent

/-- Bundled carrier $\mathcal{O}(X)$ of restriction idempotents on an object `X` in a restriction
category, equipped with commutative monoid and bounded meet-semilattice structures. -/
@[expose] def RestrictionIdempotent (X : C) : Type v :=
  { e : X ⟶ X // IsRestrictionIdempotent e }

namespace RestrictionIdempotent

variable {X : C}

/-- The underlying endomorphism `e : X ⟶ X` of a bundled restriction idempotent. -/
@[expose] def hom (e : RestrictionIdempotent X) : X ⟶ X := e.1

/-- Definitional unfolding of `RestrictionIdempotent.hom`. -/
lemma hom_def (e : RestrictionIdempotent X) : e.hom = e.1 := rfl

/-- Constructing a bundled restriction idempotent and projecting via `hom` recovers the
underlying endomorphism. -/
@[simp, grind =]
lemma mk_hom (e : X ⟶ X) (he : IsRestrictionIdempotent e) :
    hom ⟨e, he⟩ = e := rfl

/-- Every bundled restriction idempotent satisfies `IsRestrictionIdempotent e.hom`. -/
lemma isRestrictionIdempotent (e : RestrictionIdempotent X) :
    IsRestrictionIdempotent e.hom := e.2

/-- Restricting the underlying morphism `e.hom` of a bundled restriction idempotent recovers
`e.hom`. -/
@[simp]
lemma res_hom (e : RestrictionIdempotent X) : res e.hom = e.hom := e.2

/-- The underlying morphism `e.hom` of a bundled restriction idempotent is idempotent under
composition (`e.hom ≫ e.hom = e.hom`). -/
@[reassoc (attr := simp)]
lemma hom_idem (e : RestrictionIdempotent X) : e.hom ≫ e.hom = e.hom :=
  e.isRestrictionIdempotent.idem

/-- Extensionality for bundled restriction idempotents via their underlying endomorphisms. -/
@[ext]
lemma ext {e₁ e₂ : RestrictionIdempotent X} (h : e₁.hom = e₂.hom) : e₁ = e₂ :=
  Subtype.ext h

/-- Injectivity characterization of `RestrictionIdempotent.hom`. -/
@[simp]
lemma hom_inj {e₁ e₂ : RestrictionIdempotent X} : e₁.hom = e₂.hom ↔ e₁ = e₂ :=
  ⟨ext, congrArg hom⟩

/-- Multiplication of bundled restriction idempotents on `X` is composition `e₁.hom ≫ e₂.hom`. -/
instance instMul : Mul (RestrictionIdempotent X) where
  mul e₁ e₂ := ⟨e₁.hom ≫ e₂.hom, e₁.isRestrictionIdempotent.comp e₂.isRestrictionIdempotent⟩

/-- The underlying morphism of `e₁ * e₂` is `e₁.hom ≫ e₂.hom`. -/
@[simp]
lemma mul_hom (e₁ e₂ : RestrictionIdempotent X) : (e₁ * e₂).hom = e₁.hom ≫ e₂.hom := rfl

/-- The multiplicative identity of `RestrictionIdempotent X` is the identity morphism `𝟙 X`. -/
instance instOne : One (RestrictionIdempotent X) where
  one := ⟨𝟙 X, IsRestrictionIdempotent.id X⟩

/-- The underlying morphism of `1 : RestrictionIdempotent X` is `𝟙 X`. -/
@[simp]
lemma one_hom : (1 : RestrictionIdempotent X).hom = 𝟙 X := rfl

/-- Restriction idempotents on `X` form a commutative monoid under composition with unit `𝟙 X`. -/
instance instCommMonoid : CommMonoid (RestrictionIdempotent X) where
  mul_assoc a b c := RestrictionIdempotent.ext (Category.assoc a.hom b.hom c.hom)
  one_mul a := RestrictionIdempotent.ext (Category.id_comp a.hom)
  mul_one a := RestrictionIdempotent.ext (Category.comp_id a.hom)
  mul_comm a b :=
    RestrictionIdempotent.ext (a.isRestrictionIdempotent.comm b.isRestrictionIdempotent)

/-- Every bundled restriction idempotent is idempotent under multiplication (`e * e = e`). -/
@[simp]
lemma mul_self (e : RestrictionIdempotent X) : e * e = e :=
  RestrictionIdempotent.ext e.hom_idem

/-- Every bundled restriction idempotent satisfies `IsIdempotentElem` in the monoid
`RestrictionIdempotent X`. -/
lemma isIdempotentElem_self (e : RestrictionIdempotent X) : _root_.IsIdempotentElem e :=
  mul_self e

/-- Restriction idempotents $\mathcal{O}(X)$ form a meet-semilattice ordered by
`e₁ ≤ e₂ ↔ e₁.hom ≫ e₂.hom = e₁.hom` with meet `e₁ ⊓ e₂ = e₁ * e₂`. -/
instance instSemilatticeInf : SemilatticeInf (RestrictionIdempotent X) where
  le e₁ e₂ := e₁.hom ≫ e₂.hom = e₁.hom
  inf e₁ e₂ := e₁ * e₂
  le_refl e := e.hom_idem
  le_trans a b c hab hbc := by
    rw [← hab, Category.assoc, hbc]
  le_antisymm a b hab hba := RestrictionIdempotent.ext <| by
    rw [← hab, a.isRestrictionIdempotent.comm b.isRestrictionIdempotent, hba]
  inf_le_left a b := by
    rw [mul_comm, mul_hom, Category.assoc, a.hom_idem]
  inf_le_right a b := by
    rw [mul_hom, Category.assoc, b.hom_idem]
  le_inf a b c hab hac := by
    rw [mul_hom, ← Category.assoc, hab, hac]

/-- Order characterization on `RestrictionIdempotent X`: `e₁ ≤ e₂` if and only if
`e₁.hom ≫ e₂.hom = e₁.hom`. -/
lemma le_iff_hom_comp (e₁ e₂ : RestrictionIdempotent X) :
    e₁ ≤ e₂ ↔ e₁.hom ≫ e₂.hom = e₁.hom := Iff.rfl

/-- Algebraic characterization of the order on `RestrictionIdempotent X`: `e₁ ≤ e₂` if and only if
`e₁ * e₂ = e₁`. -/
lemma le_iff_mul_eq_left (e₁ e₂ : RestrictionIdempotent X) :
    e₁ ≤ e₂ ↔ e₁ * e₂ = e₁ := by
  rw [le_iff_hom_comp, ← hom_inj, mul_hom]

/-- The meet `e₁ ⊓ e₂` on `RestrictionIdempotent X` agrees with multiplication `e₁ * e₂`. -/
lemma inf_eq_mul (e₁ e₂ : RestrictionIdempotent X) : e₁ ⊓ e₂ = e₁ * e₂ := rfl

/-- The underlying morphism of `e₁ ⊓ e₂` is `e₁.hom ≫ e₂.hom`. -/
@[simp, grind =]
lemma inf_hom (e₁ e₂ : RestrictionIdempotent X) : (e₁ ⊓ e₂).hom = e₁.hom ≫ e₂.hom := rfl

/-- The identity restriction idempotent `1 = ⟨𝟙 X, _⟩` is the top element of
`RestrictionIdempotent X`. -/
instance instOrderTop : OrderTop (RestrictionIdempotent X) where
  top := 1
  le_top e := Category.comp_id e.hom

/-- The top element of `RestrictionIdempotent X` equals `1`. -/
lemma top_eq_one : (⊤ : RestrictionIdempotent X) = 1 := rfl

/-- The underlying morphism of `⊤ : RestrictionIdempotent X` is `𝟙 X`. -/
@[simp, grind =]
lemma top_hom : (⊤ : RestrictionIdempotent X).hom = 𝟙 X := rfl

end RestrictionIdempotent

/-- Bundled restriction operator sending any morphism `f : X ⟶ Y` to its domain restriction
idempotent in `RestrictionIdempotent X`. -/
def resIdempotent {X Y : C} (f : X ⟶ Y) : RestrictionIdempotent X :=
  ⟨res f, isRestrictionIdempotent_res f⟩

/-- Definitional unfolding of `resIdempotent`. -/
lemma resIdempotent_def {X Y : C} (f : X ⟶ Y) :
    resIdempotent f = ⟨res f, isRestrictionIdempotent_res f⟩ := by rfl

/-- The underlying endomorphism of `resIdempotent f` is `res f`. -/
@[simp, grind =]
lemma resIdempotent_hom {X Y : C} (f : X ⟶ Y) : (resIdempotent f).hom = res f := by rfl

/-- Applying `resIdempotent` to the underlying morphism `e.hom` of a bundled restriction
idempotent recovers `e`. -/
@[simp]
lemma resIdempotent_hom_self {X : C} (e : RestrictionIdempotent X) :
    resIdempotent e.hom = e :=
  RestrictionIdempotent.ext e.res_hom

/-- The bundled restriction idempotent of `𝟙 X` is `1`. -/
@[simp]
lemma resIdempotent_id (X : C) : resIdempotent (𝟙 X) = 1 :=
  RestrictionIdempotent.ext (res_id X)

/-- A morphism `f` has bundled restriction idempotent `1` if and only if `f` is total. -/
lemma resIdempotent_eq_one_iff {X Y : C} (f : X ⟶ Y) :
    resIdempotent f = 1 ↔ IsTotal f := by
  rw [← RestrictionIdempotent.hom_inj, resIdempotent_hom, RestrictionIdempotent.one_hom,
    isTotal_iff]

/-- The bundled restriction idempotent of `res f` equals `resIdempotent f`. -/
@[simp]
lemma resIdempotent_res {X Y : C} (f : X ⟶ Y) :
    resIdempotent (res f) = resIdempotent f :=
  RestrictionIdempotent.ext (res_res f)

/-- The bundled restriction idempotent of `res g ≫ f` is `resIdempotent g * resIdempotent f`. -/
@[simp]
lemma resIdempotent_res_comp {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    resIdempotent (res g ≫ f) = resIdempotent g * resIdempotent f :=
  RestrictionIdempotent.ext (res_res_comp f g)

/-- Postcomposing `f` with `res g` has the same bundled restriction idempotent as `f ≫ g`. -/
@[simp]
lemma resIdempotent_comp_res_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    resIdempotent (f ≫ res g) = resIdempotent (f ≫ g) :=
  RestrictionIdempotent.ext (res_comp_res_right f g)

/-- Domain monotonicity of composition: the bundled restriction of `f ≫ g` is bounded above by
the bundled restriction of `f` (`resIdempotent (f ≫ g) ≤ resIdempotent f`). -/
lemma resIdempotent_comp_le {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    resIdempotent (f ≫ g) ≤ resIdempotent f :=
  res_self_comp_res f g

end Basic

end RestrictionCategory

/-- A functor `F : C ⥤ D` between restriction categories is a *restriction functor* if it
commutes with the restriction operator `RestrictionCategory.res`. -/
class Functor.IsRestriction {C : Type u₁} [Category.{v₁} C] [RestrictionCategory C]
    {D : Type u₂} [Category.{v₂} D] [RestrictionCategory D] (F : C ⥤ D) : Prop where
  /-- A restriction functor preserves restriction idempotents of all morphisms. -/
  map_res : ∀ {X Y : C} (f : X ⟶ Y),
    F.map (RestrictionCategory.res f) = RestrictionCategory.res (F.map f)

namespace Functor

attribute [simp, grind =] IsRestriction.map_res

namespace IsRestriction

/-- The identity functor `𝟭 C` on any restriction category is a restriction functor. -/
instance id (C : Type u₁) [Category.{v₁} C] [RestrictionCategory C] :
    (𝟭 C).IsRestriction where
  map_res _ := rfl

/-- Restriction functors are closed under functor composition `F ⋙ G`. -/
instance comp {C : Type u₁} [Category.{v₁} C] [RestrictionCategory C]
    {D : Type u₂} [Category.{v₂} D] [RestrictionCategory D]
    {E : Type u₃} [Category.{v₃} E] [RestrictionCategory E]
    (F : C ⥤ D) [F.IsRestriction] (G : D ⥤ E) [G.IsRestriction] :
    (F ⋙ G).IsRestriction where
  map_res f := by
    rw [Functor.comp_map, map_res, map_res, ← Functor.comp_map]

section Preservation

variable {C : Type u₁} [Category.{v₁} C] [RestrictionCategory C]
  {D : Type u₂} [Category.{v₂} D] [RestrictionCategory D]

/-- Every restriction functor preserves total morphisms. -/
lemma map_isTotal (F : C ⥤ D) [F.IsRestriction] {X Y : C} {f : X ⟶ Y}
    (hf : RestrictionCategory.IsTotal f) :
    RestrictionCategory.IsTotal (F.map f) := by
  rw [RestrictionCategory.isTotal_iff, ← map_res, (RestrictionCategory.isTotal_iff f).mp hf,
    Functor.map_id]

/-- Every restriction functor preserves restriction idempotents. -/
lemma map_isRestrictionIdempotent (F : C ⥤ D) [F.IsRestriction] {X : C} {e : X ⟶ X}
    (he : RestrictionCategory.IsRestrictionIdempotent e) :
    RestrictionCategory.IsRestrictionIdempotent (F.map e) := by
  rw [RestrictionCategory.isRestrictionIdempotent_iff, ← map_res, he.res_eq]

end Preservation

end IsRestriction

section MapRestrictionIdempotent

variable {C : Type u₁} [Category.{v₁} C] [RestrictionCategory C]
  {D : Type u₂} [Category.{v₂} D] [RestrictionCategory D]

/-- A restriction functor `F : C ⥤ D` induces a monoid homomorphism
`RestrictionIdempotent X →* RestrictionIdempotent (F.obj X)` on bundled restriction
idempotents. -/
def mapRestrictionIdempotent (F : C ⥤ D) [F.IsRestriction] (X : C) :
    RestrictionCategory.RestrictionIdempotent X →*
      RestrictionCategory.RestrictionIdempotent (F.obj X) where
  toFun e := ⟨F.map e.hom, IsRestriction.map_isRestrictionIdempotent F e.isRestrictionIdempotent⟩
  map_one' := RestrictionCategory.RestrictionIdempotent.ext (F.map_id X)
  map_mul' e₁ e₂ := RestrictionCategory.RestrictionIdempotent.ext (F.map_comp e₁.hom e₂.hom)

/-- Definitional evaluation of `Functor.mapRestrictionIdempotent` on `e`. -/
lemma mapRestrictionIdempotent_def (F : C ⥤ D) [F.IsRestriction] (X : C)
    (e : RestrictionCategory.RestrictionIdempotent X) :
    F.mapRestrictionIdempotent X e =
      ⟨F.map e.hom, IsRestriction.map_isRestrictionIdempotent F e.isRestrictionIdempotent⟩ := by
  rfl

/-- Underlying morphism of `F.mapRestrictionIdempotent X e`. -/
@[simp, grind =]
lemma mapRestrictionIdempotent_hom (F : C ⥤ D) [F.IsRestriction] (X : C)
    (e : RestrictionCategory.RestrictionIdempotent X) :
    (F.mapRestrictionIdempotent X e).hom = F.map e.hom := by rfl

/-- `Functor.mapRestrictionIdempotent` commutes with `RestrictionCategory.resIdempotent`. -/
@[simp]
lemma mapRestrictionIdempotent_resIdempotent (F : C ⥤ D) [F.IsRestriction] {X Y : C}
    (f : X ⟶ Y) :
    F.mapRestrictionIdempotent X (RestrictionCategory.resIdempotent f) =
      RestrictionCategory.resIdempotent (F.map f) :=
  RestrictionCategory.RestrictionIdempotent.ext (IsRestriction.map_res f)

/-- `Functor.mapRestrictionIdempotent` is monotone with respect to the domain-inclusion order on
restriction idempotents. -/
lemma monotone_mapRestrictionIdempotent (F : C ⥤ D) [F.IsRestriction] (X : C) :
    Monotone (F.mapRestrictionIdempotent X) := by
  intro e₁ e₂ h
  rw [RestrictionCategory.RestrictionIdempotent.le_iff_mul_eq_left] at h ⊢
  rw [← map_mul, h]

/-- `Functor.mapRestrictionIdempotent` preserves binary meets `⊓`. -/
@[simp]
lemma mapRestrictionIdempotent_inf (F : C ⥤ D) [F.IsRestriction] (X : C)
    (e₁ e₂ : RestrictionCategory.RestrictionIdempotent X) :
    F.mapRestrictionIdempotent X (e₁ ⊓ e₂) =
      F.mapRestrictionIdempotent X e₁ ⊓ F.mapRestrictionIdempotent X e₂ :=
  map_mul (F.mapRestrictionIdempotent X) e₁ e₂

/-- `Functor.mapRestrictionIdempotent` preserves the top element `⊤`. -/
@[simp]
lemma mapRestrictionIdempotent_top (F : C ⥤ D) [F.IsRestriction] (X : C) :
    F.mapRestrictionIdempotent X ⊤ = ⊤ :=
  map_one (F.mapRestrictionIdempotent X)

end MapRestrictionIdempotent

end Functor

namespace RestrictionCategory

section Prod

variable {C : Type u₁} [Category.{v₁} C] [RestrictionCategory C]
  {D : Type u₂} [Category.{v₂} D] [RestrictionCategory D]

/-- Componentwise restriction equips the product `C × D` of two restriction categories with a
`RestrictionCategory` structure. -/
instance prod : RestrictionCategory (C × D) where
  res f := (res f.1, res f.2)
  res_comp_self f := Prod.ext (res_comp_self f.1) (res_comp_self f.2)
  res_comp_res f g := Prod.ext (res_comp_res f.1 g.1) (res_comp_res f.2 g.2)
  res_res_comp f g := Prod.ext (res_res_comp f.1 g.1) (res_res_comp f.2 g.2)
  comp_res f h := Prod.ext (comp_res f.1 h.1) (comp_res f.2 h.2)

/-- First projection of `res f` in a product restriction category `C × D`. -/
@[simp, grind =]
lemma prod_res_fst {X Y : C × D} (f : X ⟶ Y) : (res f).1 = res f.1 := rfl

/-- Second projection of `res f` in a product restriction category `C × D`. -/
@[simp, grind =]
lemma prod_res_snd {X Y : C × D} (f : X ⟶ Y) : (res f).2 = res f.2 := rfl

end Prod

/-- The first projection functor `CategoryTheory.Prod.fst C D` is a restriction functor. -/
instance instIsRestrictionProdFst (C : Type u₁) [Category.{v₁} C] [RestrictionCategory C]
    (D : Type u₂) [Category.{v₂} D] [RestrictionCategory D] :
    (CategoryTheory.Prod.fst C D).IsRestriction where
  map_res _ := rfl

/-- The second projection functor `CategoryTheory.Prod.snd C D` is a restriction functor. -/
instance instIsRestrictionProdSnd (C : Type u₁) [Category.{v₁} C] [RestrictionCategory C]
    (D : Type u₂) [Category.{v₂} D] [RestrictionCategory D] :
    (CategoryTheory.Prod.snd C D).IsRestriction where
  map_res _ := rfl

section PartialFun

/-- Domain-of-definition partial identity `pfunDomId f : α →. α` of a partial function
`f : α →. β`, defined at `x` with value `x` if and only if `(f x).Dom`. -/
def pfunDomId {α : Type u} {β : Type v} (f : PFun α β) : PFun α α :=
  fun x ↦ ⟨(f x).Dom, fun _ ↦ x⟩

/-- Definitional unfolding of `pfunDomId`. -/
lemma pfunDomId_def {α : Type u} {β : Type v} (f : PFun α β) :
    pfunDomId f = fun x ↦ ⟨(f x).Dom, fun _ ↦ x⟩ := by rfl

/-- Evaluation of `pfunDomId f` at `x`. -/
@[simp, grind =]
lemma pfunDomId_apply {α : Type u} {β : Type v} (f : PFun α β) (x : α) :
    pfunDomId f x = ⟨(f x).Dom, fun _ ↦ x⟩ := by rfl

/-- The domain set `(pfunDomId f).Dom` equals `f.Dom`. -/
@[simp, grind =]
lemma dom_pfunDomId {α : Type u} {β : Type v} (f : PFun α β) :
    (pfunDomId f).Dom = f.Dom := by rfl

/-- The domain partial identity of `PFun.id α` is `PFun.id α`. -/
@[simp, grind =]
lemma pfunDomId_id (α : Type u) :
    pfunDomId (PFun.id α) = PFun.id α :=
  PFun.ext fun _ _ ↦ .rfl

/-- Applying `pfunDomId` twice equals applying `pfunDomId` once. -/
@[simp, grind =]
lemma pfunDomId_pfunDomId {α : Type u} {β : Type v} (f : PFun α β) :
    pfunDomId (pfunDomId f) = pfunDomId f :=
  PFun.ext fun _ _ ↦ .rfl

/-- Precomposing a partial function `f` with `pfunDomId f` recovers `f`. -/
lemma pfunDomId_comp_self {α : Type u} {β : Type v} (f : PFun α β) :
    f.comp (pfunDomId f) = f :=
  PFun.ext fun _ _ ↦
    ⟨fun ⟨⟨_, hfx⟩, hy⟩ ↦ ⟨hfx, hy⟩, fun ⟨hf, hy⟩ ↦ ⟨⟨hf, hf⟩, hy⟩⟩

/-- Domain partial identities on a common type `α` commute under `PFun.comp`. -/
lemma pfunDomId_comm {α : Type u} {β : Type v} {γ : Type u₁} (f : PFun α β) (g : PFun α γ) :
    (pfunDomId f).comp (pfunDomId g) = (pfunDomId g).comp (pfunDomId f) :=
  PFun.ext fun _ _ ↦
    ⟨fun ⟨⟨hg, hf⟩, hy⟩ ↦ ⟨⟨hf, hg⟩, hy⟩, fun ⟨⟨hf, hg⟩, hy⟩ ↦ ⟨⟨hg, hf⟩, hy⟩⟩

/-- The domain partial identity of `f.comp (pfunDomId g)` is `(pfunDomId f).comp (pfunDomId g)`. -/
lemma pfunDomId_res_comp {α : Type u} {β : Type v} {γ : Type u₁} (f : PFun α β) (g : PFun α γ) :
    pfunDomId (f.comp (pfunDomId g)) = (pfunDomId f).comp (pfunDomId g) :=
  PFun.ext fun _ _ ↦ .rfl

/-- Postcomposing `f` with `pfunDomId h` in `PartialFun` agrees with precomposing `f` with
`pfunDomId (h.comp f)`. -/
lemma pfun_comp_domId {α : Type u} {β : Type v} {γ : Type u₁} (f : PFun α β) (h : PFun β γ) :
    (pfunDomId h).comp f = f.comp (pfunDomId (h.comp f)) :=
  PFun.ext fun _ _ ↦
    ⟨fun ⟨⟨hf, hh⟩, hy⟩ ↦ ⟨⟨⟨hf, hh⟩, hf⟩, hy⟩,
      fun ⟨⟨⟨hf, hh⟩, _⟩, hy⟩ ↦ ⟨⟨hf, hh⟩, hy⟩⟩

/-- Mathlib's category `PartialFun` of types and partial functions is a Cockett–Lack restriction
category with `res f := pfunDomId f`. -/
instance partialFun : RestrictionCategory PartialFun.{u} where
  res f := pfunDomId f
  res_comp_self := pfunDomId_comp_self
  res_comp_res := pfunDomId_comm
  res_res_comp := pfunDomId_res_comp
  comp_res := pfun_comp_domId

/-- In `PartialFun`, the restriction `res f` of `f : X ⟶ Y` is `pfunDomId f`. -/
lemma res_partialFun {X Y : PartialFun.{u}} (f : X ⟶ Y) :
    res f = pfunDomId f := rfl

/-- The identity morphism on `X : PartialFun` is `PFun.id X`. -/
lemma id_partialFun (X : PartialFun.{u}) :
    (𝟙 X : X ⟶ X) = PFun.id X := rfl

/-- A morphism `f : X ⟶ Y` in `PartialFun` is total if and only if `(f x).Dom` holds for every
`x`. -/
lemma isTotal_partialFun_iff {X Y : PartialFun.{u}} (f : X ⟶ Y) :
    IsTotal f ↔ ∀ x, (f x).Dom := by
  rw [isTotal_iff, res_partialFun, id_partialFun]
  exact ⟨fun h x ↦ (congrArg Part.Dom (congrFun h x)).mpr trivial,
    fun h ↦ PFun.ext fun x _ ↦ ⟨fun ⟨_, hy⟩ ↦ ⟨trivial, hy⟩, fun ⟨_, hy⟩ ↦ ⟨h x, hy⟩⟩⟩

/-- Every total function embedded from `Type u` into `PartialFun` via `typeToPartialFun` is a
total morphism in the restriction category `PartialFun`. -/
lemma isTotal_typeToPartialFun_map {X Y : Type u} (f : X ⟶ Y) :
    IsTotal (typeToPartialFun.map f) :=
  (isTotal_partialFun_iff (typeToPartialFun.map f)).mpr fun _ ↦ trivial

/-- Concrete partial endomorphism on `PartialFun.of Bool` defined only at `true` (sending `true`
to `true` and undefined at `false`). -/
def onlyTrue : PartialFun.of Bool ⟶ PartialFun.of Bool :=
  (fun b ↦ ⟨b = true, fun _ ↦ b⟩ : PFun Bool Bool)

/-- Definitional unfolding of `onlyTrue`. -/
lemma onlyTrue_def :
    onlyTrue = (fun b ↦ ⟨b = true, fun _ ↦ b⟩ : PFun Bool Bool) := by rfl

/-- Evaluation of `onlyTrue` at `b : Bool`. -/
@[simp]
lemma onlyTrue_apply (b : Bool) :
    (onlyTrue : PFun Bool Bool) b = ⟨b = true, fun _ ↦ b⟩ := by rfl

/-- The partial endomorphism `onlyTrue` is a restriction idempotent in `PartialFun`. -/
lemma isRestrictionIdempotent_onlyTrue : IsRestrictionIdempotent onlyTrue := by
  rw [isRestrictionIdempotent_iff, res_partialFun]
  exact PFun.ext fun _ _ ↦ .rfl

/-- The restriction idempotent `onlyTrue` is strictly distinct from the identity on
`PartialFun.of Bool`. -/
lemma onlyTrue_ne_id : onlyTrue ≠ 𝟙 (PartialFun.of Bool) := fun h ↦
  Bool.noConfusion
    (Eq.mpr (congrArg (fun g : PFun Bool Bool ↦ (g false).Dom) h) trivial)

/-- The partial endomorphism `onlyTrue` is not total, witnessing that `IsTotal` is nontrivial in
`PartialFun`. -/
lemma not_isTotal_onlyTrue : ¬ IsTotal onlyTrue := by
  rw [isTotal_iff, isRestrictionIdempotent_onlyTrue.res_eq]
  exact onlyTrue_ne_id

/-- Concrete self-inverse automorphism on `PartialFun.of Bool` induced by boolean negation
`Bool.not`. -/
def swapBoolIso : PartialFun.of Bool ≅ PartialFun.of Bool :=
  PartialFun.Iso.mk
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }

/-- Total negation endomorphism on `PartialFun.of Bool`. -/
def swapBool : PartialFun.of Bool ⟶ PartialFun.of Bool :=
  swapBoolIso.hom

/-- Definitional unfolding of `swapBool`. -/
lemma swapBool_def : swapBool = swapBoolIso.hom := by rfl

/-- The forward morphism of `swapBoolIso` is `swapBool`. -/
@[simp]
lemma swapBoolIso_hom : swapBoolIso.hom = swapBool := by rfl

/-- The inverse morphism of the involution `swapBoolIso` is `swapBool`. -/
@[simp]
lemma swapBoolIso_inv : swapBoolIso.inv = swapBool := by rfl

/-- `swapBool` is involutive under composition in `PartialFun`. -/
@[reassoc (attr := simp)]
lemma swapBool_comp_swapBool : swapBool ≫ swapBool = 𝟙 (PartialFun.of Bool) :=
  swapBoolIso.hom_inv_id

/-- Evaluation of `swapBool` at `b : Bool`. -/
@[simp]
lemma swapBool_apply (b : Bool) :
    (swapBool : PFun Bool Bool) b = Part.some (!b) := by rfl

/-- The boolean negation morphism `swapBool` is total in `PartialFun`. -/
lemma isTotal_swapBool : IsTotal swapBool :=
  IsTotal.of_isIso swapBoolIso.hom

/-- The boolean negation morphism `swapBool` is distinct from `𝟙 (PartialFun.of Bool)`. -/
lemma swapBool_ne_id : swapBool ≠ 𝟙 (PartialFun.of Bool) := fun h ↦
  Bool.noConfusion <| Part.some_injective
    (congrArg (fun g : PFun Bool Bool ↦ g false) h : Part.some true = Part.some false)

/-- The total automorphism `swapBool` is not a restriction idempotent, witnessing that
`IsRestrictionIdempotent` is not tautologically satisfied by endomorphisms or isomorphisms. -/
lemma not_isRestrictionIdempotent_swapBool : ¬ IsRestrictionIdempotent swapBool := by
  rw [isRestrictionIdempotent_iff, (isTotal_iff swapBool).mp isTotal_swapBool]
  exact swapBool_ne_id.symm

end PartialFun

end RestrictionCategory

end CategoryTheory
