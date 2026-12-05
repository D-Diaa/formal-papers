module

public import PaperLib.CategoryTheory.Idempotents.Restriction
public import PaperLib.Data.PFun.KleeneScottDomain.PartialFunctionDomain
public import PaperLib.GroupTheory.InverseSemigroup.WagnerPreston.SymmetricInverseOrder
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Widesubcategory

import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Basic.PEquiv
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PFun
import Mathlib.Data.Part
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.Hom.Order

/-!
# Cockett–Lack Restriction Categories: Split Idempotents, Joins, Partial Isos, and Total Maps

This module develops Cockett–Lack restriction categories on top of
`CategoryTheory.RestrictionCategory`, `PaperLib.Data.StreamSeqPFunDomain.PFunLe`,
`InverseSemigroup`, `SymmetricInverseMonoid`, `CategoryTheory.WideSubcategory`, and
`CategoryTheory.CartesianMonoidalCategory`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Data.PointedRestrictionStore.IsRestrictionOperator`: `Prop`-valued Cockett–Lack
  axioms (R.1)–(R.4) characterizing `RestrictionCategory` structures.
* `PaperLib.Data.PointedRestrictionStore.RestrictionLe`,
  `PaperLib.Data.PointedRestrictionStore.RestrictionCompatible`,
  `PaperLib.Data.PointedRestrictionStore.IsRestrictionCompatibleSet`: natural restriction partial
  order and pairwise compatibility on hom-sets.
* `PaperLib.Data.PointedRestrictionStore.IsSplitRestrictionCategory`,
  `PaperLib.Data.PointedRestrictionStore.HasJoinRestriction`,
  `PaperLib.Data.PointedRestrictionStore.IsJoinRestrictionCategory`: split and join-restriction
  categories, with `restrictionIdempotentCompleteLattice` and
  `pfunRestrictionIdempotentOrderIsoSet`.
* `PaperLib.Data.PointedRestrictionStore.IsPartialInverse`,
  `PaperLib.Data.PointedRestrictionStore.IsPartialIso`,
  `PaperLib.Data.PointedRestrictionStore.PartialIsoEnd`: partial isomorphisms and their inverse
  semigroup of endomorphisms.
* `PaperLib.Data.PointedRestrictionStore.totalMorphismProperty`,
  `PaperLib.Data.PointedRestrictionStore.TotalSubcat`,
  `PaperLib.Data.PointedRestrictionStore.CartesianRestrictionCategory`: total-map wide subcategory
  and cartesian restriction category structure.

## Main results

* `PaperLib.Data.PointedRestrictionStore.restrictionCategory_iff_exists_isRestrictionOperator`,
  `PaperLib.Data.PointedRestrictionStore.isRestrictionOperator_pfunDomId`, and negative sharpness
  witnesses (`not_isRestrictionOperator_pfunEmpty`,
  `not_isRestrictionOperator_of_res_id_eq_swapBool`).
* `PaperLib.Data.PointedRestrictionStore.pfun_restrictionIdempotent_domainLattice`: `PartialFun.{u}`
  is a split join-restriction category with `RestrictionIdempotent (PartialFun.of α) ≃o Set α`
  preserving complete-lattice operations.
* `PaperLib.Data.PointedRestrictionStore.restrictionPartialIso_inverseSemigroup`: idempotents of
  `PartialIsoEnd X` are restriction idempotents, faithful Wagner–Preston representation,
  `PartialIsoEnd (PartialFun.of α) ≃* SymmetricInverseMonoid α`, and a non-commutative `Fin 2`
  witness.
* `PaperLib.Data.PointedRestrictionStore.totalMaps_restrictionFixed_subcategory`:
  `CartesianMonoidalCategory (TotalSubcat C)` for cartesian restriction categories and
  product-preserving equivalence `TotalSubcat PartialFun.{u} ≌ Type u`.

## References

* J. R. B. Cockett and Stephen Lack, *Restriction categories I: categories of partial maps*,
  Theoretical Computer Science (2002), `doi:10.1016/s0304-3975(00)00382-0`.
* J. R. B. Cockett and Stephen Lack, *Restriction categories II: partial map classification*,
  Theoretical Computer Science (2003), `doi:10.1016/s0304-3975(01)00245-6`.
* Robin Cockett and Stephen Lack, *Restriction categories III: colimits, partial limits and
  extensivity*, Mathematical Structures in Computer Science (2007),
  `doi:10.1017/s0960129507006056`.
* Mark V. Lawson, *Inverse Semigroups*, World Scientific (1998), ISBN `981-02-3316-7`,
  `doi:10.1142/3645`.
-/

public section

namespace PaperLib.Data.PointedRestrictionStore

open CategoryTheory
open CategoryTheory.RestrictionCategory
open PaperLib.Data.StreamSeqPFunDomain

universe u v w

/-! ### Helper bridges between `PartialFun` and `PFun` -/

/-- Underlying `Type u` of an object in `PartialFun.{u}` (ensuring `Type u` elaboration). -/
@[expose] def partialFunCarrier (X : PartialFun.{u}) : Type u := X

/-- View a morphism in `PartialFun.{u}` as a `PFun` between underlying types. -/
@[expose] def partialFunToPFun {X Y : PartialFun.{u}} (f : X ⟶ Y) :
    PFun (partialFunCarrier X) (partialFunCarrier Y) := f

/-- View a `PFun` between underlying types as a morphism in `PartialFun.{u}`. -/
@[expose] def pfunToPartialFun {X Y : PartialFun.{u}}
    (f : PFun (partialFunCarrier X) (partialFunCarrier Y)) : X ⟶ Y := f

/-- View a morphism `PartialFun.of α ⟶ PartialFun.of β` as `PFun α β`. -/
@[expose] def pfunOfHom {α β : Type u} (f : PartialFun.of α ⟶ PartialFun.of β) : PFun α β := f

/-- View `f : PFun α β` as a morphism `PartialFun.of α ⟶ PartialFun.of β`. -/
@[expose] def homOfPFun {α β : Type u} (f : PFun α β) : PartialFun.of α ⟶ PartialFun.of β := f

private theorem mem_pfun_comp_iff {α β γ : Type u} (f : PFun α β) (g : PFun β γ) (x : α) (z : γ) :
    z ∈ g.comp f x ↔ ∃ y, y ∈ f x ∧ z ∈ g y :=
  Part.mem_bind_iff

private theorem mem_res_comp_pfun_iff {α β γ : Type u} (f : PFun α β) (g : PFun α γ)
    (x : α) (y : γ) : y ∈ g.comp (pfunDomId f) x ↔ x ∈ f.Dom ∧ y ∈ g x := by
  rw [mem_pfun_comp_iff, pfunDomId_apply]
  exact ⟨fun ⟨_, hx', hy⟩ ↦ let ⟨hdom, heq⟩ := Part.mem_mk_iff.mp hx'; ⟨hdom, heq ▸ hy⟩,
    fun ⟨hdom, hy⟩ ↦ ⟨x, Part.mem_mk_iff.mpr ⟨hdom, rfl⟩, hy⟩⟩

/-! ### Section 1: Cockett–Lack Restriction Operator Predicate -/

section RestrictionOperator

variable {C : Type u} [Category.{v} C]

/-- A family of endomorphisms `res : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ X)` satisfies the Cockett–Lack
restriction axioms (R.1)–(R.4). -/
def IsRestrictionOperator (res : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ X)) : Prop :=
  (∀ {X Y : C} (f : X ⟶ Y), res f ≫ f = f) ∧
  (∀ {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z), res g ≫ res f = res f ≫ res g) ∧
  (∀ {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z), res (res g ≫ f) = res g ≫ res f) ∧
  (∀ {X Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z), f ≫ res h = res (f ≫ h) ≫ f)

theorem isRestrictionOperator_iff (res : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ X)) :
    IsRestrictionOperator res ↔
      (∀ {X Y : C} (f : X ⟶ Y), res f ≫ f = f) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z), res g ≫ res f = res f ≫ res g) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z), res (res g ≫ f) = res g ≫ res f) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z), f ≫ res h = res (f ≫ h) ≫ f) := by rfl

/-- Construct a `RestrictionCategory C` structure from a verified restriction operator. -/
@[instance_reducible]
def IsRestrictionOperator.toRestrictionCategory
    {res : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ X)} (h : IsRestrictionOperator res) :
    RestrictionCategory C where
  res := res
  res_comp_self := h.1
  res_comp_res := h.2.1
  res_res_comp := h.2.2.1
  comp_res := h.2.2.2

@[simp]
theorem IsRestrictionOperator.toRestrictionCategory_res
    {res : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ X)} (h : IsRestrictionOperator res)
    {X Y : C} (f : X ⟶ Y) :
    @RestrictionCategory.res C _ h.toRestrictionCategory X Y f = res f := by rfl

/-- The canonical restriction operator of any `RestrictionCategory` satisfies
`IsRestrictionOperator`. -/
theorem isRestrictionOperator_res (C : Type u) [Category.{v} C] [RestrictionCategory C] :
    IsRestrictionOperator (fun {X Y : C} (f : X ⟶ Y) ↦ RestrictionCategory.res f) :=
  ⟨fun f ↦ res_comp_self f, fun f g ↦ res_comp_res f g,
   fun f g ↦ res_res_comp f g, fun f h ↦ comp_res f h⟩

/-- A category admits a restriction structure iff there exists an `IsRestrictionOperator`. -/
theorem restrictionCategory_iff_exists_isRestrictionOperator (C : Type u) [Category.{v} C] :
    Nonempty (RestrictionCategory C) ↔
      ∃ res : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ X), IsRestrictionOperator res :=
  ⟨fun ⟨inst⟩ ↦ ⟨@RestrictionCategory.res C _ inst, @isRestrictionOperator_res C _ inst⟩,
   fun ⟨_, h⟩ ↦ ⟨h.toRestrictionCategory⟩⟩

/-- Any restriction operator fixes identity morphisms. -/
theorem IsRestrictionOperator.res_id {res : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ X)}
    (h : IsRestrictionOperator res) (X : C) : res (𝟙 X) = 𝟙 X := by
  simpa using h.1 (𝟙 X)

/-- `pfunDomId` is a restriction operator on `PartialFun`. -/
theorem isRestrictionOperator_pfunDomId :
    IsRestrictionOperator (C := PartialFun.{u})
      (fun {X Y : PartialFun.{u}} (f : X ⟶ Y) ↦ pfunDomId f) :=
  ⟨fun f ↦ pfunDomId_comp_self f, fun f g ↦ pfunDomId_comm f g,
   fun f g ↦ pfunDomId_res_comp f g, fun f h ↦ pfun_comp_domId f h⟩

/-- Negative sharpness witness: the constant `pfunEmpty` operator violates (R.1). -/
theorem not_isRestrictionOperator_pfunEmpty :
    ¬ IsRestrictionOperator (C := PartialFun.{u})
      (fun {X _ : PartialFun.{u}} _ ↦
        pfunToPartialFun (pfunEmpty (partialFunCarrier X) (partialFunCarrier X))) := by
  intro h
  have hid : pfunEmpty PUnit.{u + 1} PUnit.{u + 1} =
      pfunOfHom (𝟙 (PartialFun.of PUnit.{u + 1})) :=
    congrArg pfunOfHom (h.res_id (PartialFun.of PUnit.{u + 1}))
  have hmem : PUnit.unit ∈ pfunOfHom (𝟙 (PartialFun.of PUnit.{u + 1})) PUnit.unit := by
    change PUnit.unit ∈ PFun.id PUnit.{u + 1} PUnit.unit
    rw [PFun.id_apply]; exact Part.mem_some PUnit.unit
  exact not_mem_pfunEmpty PUnit.unit PUnit.unit (hid.symm ▸ hmem)

/-- Negative sharpness witness via `swapBool`: no restriction operator on `PartialFun.{0}` maps
`𝟙 (PartialFun.of Bool)` to `swapBool`. -/
theorem not_isRestrictionOperator_of_res_id_eq_swapBool
    (op : ∀ {X Y : PartialFun.{0}}, (X ⟶ Y) → (X ⟶ X))
    (hswap : op (𝟙 (PartialFun.of Bool)) = swapBool) :
    ¬ IsRestrictionOperator op := fun h ↦
  swapBool_ne_id (hswap.symm.trans (h.res_id (PartialFun.of Bool)))

end RestrictionOperator

/-! ### Section 2: Restriction Order, Compatibility, Split Idempotents, and Joins -/

section OrderAndCompatibility

variable {C : Type u} [Category.{v} C] [RestrictionCategory C]

/-- Natural restriction partial order on hom-sets: `f ≤ g` means `res f ≫ g = f`. -/
def RestrictionLe {X Y : C} (f g : X ⟶ Y) : Prop := RestrictionCategory.res f ≫ g = f

@[grind =]
theorem restrictionLe_iff {X Y : C} (f g : X ⟶ Y) :
    RestrictionLe f g ↔ RestrictionCategory.res f ≫ g = f := by rfl

/-- Compatibility relation in a restriction category: `res f ≫ g = res g ≫ f`. -/
def RestrictionCompatible {X Y : C} (f g : X ⟶ Y) : Prop :=
  RestrictionCategory.res f ≫ g = RestrictionCategory.res g ≫ f

@[grind =]
theorem restrictionCompatible_iff {X Y : C} (f g : X ⟶ Y) :
    RestrictionCompatible f g ↔ RestrictionCategory.res f ≫ g = RestrictionCategory.res g ≫ f := by
  rfl

/-- Pairwise restriction-compatibility of a set of parallel morphisms. -/
def IsRestrictionCompatibleSet {X Y : C} (S : Set (X ⟶ Y)) : Prop :=
  ∀ ⦃f : X ⟶ Y⦄, f ∈ S → ∀ ⦃g : X ⟶ Y⦄, g ∈ S → RestrictionCompatible f g

theorem isRestrictionCompatibleSet_iff {X Y : C} (S : Set (X ⟶ Y)) :
    IsRestrictionCompatibleSet S ↔
      ∀ ⦃f : X ⟶ Y⦄, f ∈ S → ∀ ⦃g : X ⟶ Y⦄, g ∈ S → RestrictionCompatible f g := by rfl

/-- Reflexivity of the restriction partial order. -/
theorem restrictionLe_refl {X Y : C} (f : X ⟶ Y) : RestrictionLe f f := res_comp_self f

theorem RestrictionLe.res_comp_res_eq {X Y : C} {f g : X ⟶ Y} (h : RestrictionLe f g) :
    res f ≫ res g = res f := by
  rw [← res_res_comp g f, (restrictionLe_iff f g).mp h]

theorem RestrictionLe.resIdempotent_le {X Y : C} {f g : X ⟶ Y} (h : RestrictionLe f g) :
    resIdempotent f ≤ resIdempotent g := by
  rw [RestrictionIdempotent.le_iff_hom_comp]; simpa [resIdempotent_hom] using h.res_comp_res_eq

theorem restrictionLe_antisymm {X Y : C} {f g : X ⟶ Y}
    (hfg : RestrictionLe f g) (hgf : RestrictionLe g f) : f = g := by
  have hr : res f = res g := by rw [← hfg.res_comp_res_eq, res_comp_res, hgf.res_comp_res_eq]
  rw [← (restrictionLe_iff f g).mp hfg, hr, res_comp_self]

theorem restrictionLe_trans {X Y : C} {f g h : X ⟶ Y}
    (hfg : RestrictionLe f g) (hgh : RestrictionLe g h) : RestrictionLe f h := by
  rw [restrictionLe_iff] at hfg hgh ⊢
  rw [← RestrictionLe.res_comp_res_eq hfg, Category.assoc, hgh, hfg]

/-- Explicit `PartialOrder` structure on `X ⟶ Y` induced by `RestrictionLe`. -/
@[instance_reducible]
def restrictionHomPartialOrder (X Y : C) : PartialOrder (X ⟶ Y) where
  le := RestrictionLe
  le_refl := restrictionLe_refl
  le_trans _ _ _ := restrictionLe_trans
  le_antisymm _ _ := restrictionLe_antisymm

theorem RestrictionLe.comp_left {X Y Z : C} (k : Z ⟶ X) {f g : X ⟶ Y}
    (h : RestrictionLe f g) : RestrictionLe (k ≫ f) (k ≫ g) := by
  rw [restrictionLe_iff] at h ⊢; rw [← Category.assoc, ← comp_res, Category.assoc, h]

theorem RestrictionLe.comp_right {X Y W : C} {f g : X ⟶ Y}
    (h : RestrictionLe f g) (k : Y ⟶ W) : RestrictionLe (f ≫ k) (g ≫ k) := by
  rw [restrictionLe_iff] at h ⊢
  rw [← res_self_comp_res f k, Category.assoc, ← Category.assoc (res f) g k, h, res_comp_self]

theorem RestrictionLe.compatible {X Y : C} {f g : X ⟶ Y}
    (h : RestrictionLe f g) : RestrictionCompatible f g := by
  rw [restrictionCompatible_iff, (restrictionLe_iff f g).mp h]
  conv_lhs => rw [← res_comp_self f, ← h.res_comp_res_eq, res_comp_res, Category.assoc,
    res_comp_self]

theorem RestrictionCompatible.comp_left {X Y Z : C} (k : Z ⟶ X) {f g : X ⟶ Y}
    (h : RestrictionCompatible f g) : RestrictionCompatible (k ≫ f) (k ≫ g) := by
  rw [restrictionCompatible_iff] at h ⊢
  rw [← Category.assoc, ← comp_res, Category.assoc, h, ← Category.assoc, comp_res, Category.assoc]

theorem RestrictionCompatible.comp_right {X Y W : C} {f g : X ⟶ Y}
    (h : RestrictionCompatible f g) (k : Y ⟶ W) : RestrictionCompatible (f ≫ k) (g ≫ k) := by
  have aux : ∀ {a b : X ⟶ Y}, res a ≫ b = res b ≫ a → res (a ≫ k) ≫ (b ≫ k) = res b ≫ (a ≫ k) :=
    fun hab ↦ by
      rw [← res_self_comp_res _ k, Category.assoc, ← Category.assoc (res _) _ k, hab,
        Category.assoc, ← Category.assoc (res _) (res _), res_comp_res, Category.assoc,
        res_comp_self]
  rw [restrictionCompatible_iff] at h ⊢
  rw [aux h, aux h.symm, ← Category.assoc, ← Category.assoc, h]

theorem isRestrictionCompatibleSet_image_res {X Y : C} (S : Set (X ⟶ Y)) :
    IsRestrictionCompatibleSet ((fun f : X ⟶ Y ↦ res f) '' S) := by
  rintro _ ⟨f, _, rfl⟩ _ ⟨g, _, rfl⟩
  rw [restrictionCompatible_iff, RestrictionCategory.res_res, RestrictionCategory.res_res,
    res_comp_res]

theorem IsRestrictionCompatibleSet.image_comp_left {X Y Z : C} {S : Set (X ⟶ Y)}
    (hS : IsRestrictionCompatibleSet S) (k : Z ⟶ X) :
    IsRestrictionCompatibleSet ((fun f : X ⟶ Y ↦ k ≫ f) '' S) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩; exact (hS hf hg).comp_left k

theorem IsRestrictionCompatibleSet.image_comp_right {X Y W : C} {S : Set (X ⟶ Y)}
    (hS : IsRestrictionCompatibleSet S) (k : Y ⟶ W) :
    IsRestrictionCompatibleSet ((fun f : X ⟶ Y ↦ f ≫ k) '' S) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩; exact (hS hf hg).comp_right k

theorem isRestrictionCompatibleSet_restrictionIdempotent {X : C}
    (U : Set (RestrictionIdempotent X)) :
    IsRestrictionCompatibleSet (RestrictionIdempotent.hom '' U) := by
  rintro _ ⟨e₁, _, rfl⟩ _ ⟨e₂, _, rfl⟩
  rw [restrictionCompatible_iff, e₁.res_hom, e₂.res_hom,
    e₁.isRestrictionIdempotent.comm e₂.isRestrictionIdempotent]

theorem restrictionLe_restrictionIdempotent_iff {X : C} (e₁ e₂ : RestrictionIdempotent X) :
    RestrictionLe e₁.hom e₂.hom ↔ e₁ ≤ e₂ := by
  rw [restrictionLe_iff, e₁.res_hom, RestrictionIdempotent.le_iff_hom_comp]

end OrderAndCompatibility

section PartialFunOrderAndSplit

/-- In `PartialFun`, `RestrictionLe` coincides with the graph-inclusion order `PFunLe`. -/
theorem restrictionLe_partialFun_iff {X Y : PartialFun.{u}} (f g : X ⟶ Y) :
    RestrictionLe f g ↔ PFunLe (partialFunToPFun f) (partialFunToPFun g) := by
  rw [restrictionLe_iff, pfunLe_def]
  set pf : PFun (partialFunCarrier X) (partialFunCarrier Y) := partialFunToPFun f
  set pg : PFun (partialFunCarrier X) (partialFunCarrier Y) := partialFunToPFun g
  change pg.comp (pfunDomId pf) = pf ↔ _
  refine ⟨fun h x y hy ↦ ((mem_res_comp_pfun_iff pf pg x y).mp (h.symm ▸ hy)).2, fun h ↦ ?_⟩
  apply PFun.ext; intro x y; rw [mem_res_comp_pfun_iff]
  exact ⟨fun ⟨hdom, hyg⟩ ↦ let ⟨y', hy'⟩ := (PFun.mem_dom pf x).mp hdom;
      (Part.mem_unique hyg (h x y' hy')) ▸ hy',
    fun hyf ↦ ⟨(PFun.mem_dom pf x).mpr ⟨y, hyf⟩, h x y hyf⟩⟩

/-- In `PartialFun`, `RestrictionCompatible f g` coincides with `PFunConsistent {f, g}`. -/
theorem restrictionCompatible_partialFun_iff {X Y : PartialFun.{u}} (f g : X ⟶ Y) :
    RestrictionCompatible f g ↔
      PFunConsistent
        ({partialFunToPFun f, partialFunToPFun g} :
          Set (PFun (partialFunCarrier X) (partialFunCarrier Y))) := by
  rw [restrictionCompatible_iff, pfunConsistent_def]
  set pf : PFun (partialFunCarrier X) (partialFunCarrier Y) := partialFunToPFun f
  set pg : PFun (partialFunCarrier X) (partialFunCarrier Y) := partialFunToPFun g
  change pg.comp (pfunDomId pf) = pf.comp (pfunDomId pg) ↔ _
  constructor
  · intro h h₁ hh₁ h₂ hh₂ a b₁ b₂ hb₁ hb₂
    have aux : ∀ {u v : PFun (partialFunCarrier X) (partialFunCarrier Y)},
        v.comp (pfunDomId u) = u.comp (pfunDomId v) →
        ∀ {x y}, x ∈ u a → y ∈ v a → x = y := fun {_ _} huv {_ _} hx hy ↦
      Part.mem_unique hx ((mem_res_comp_pfun_iff _ _ a _).mp
        (huv ▸ (mem_res_comp_pfun_iff _ _ a _).mpr ⟨(PFun.mem_dom _ a).mpr ⟨_, hx⟩, hy⟩)).2
    rcases Set.mem_insert_iff.mp hh₁ with rfl | h1 <;>
      rcases Set.mem_insert_iff.mp hh₂ with rfl | h2
    · exact Part.mem_unique hb₁ hb₂
    · rw [Set.mem_singleton_iff] at h2; subst h2; exact aux h hb₁ hb₂
    · rw [Set.mem_singleton_iff] at h1; subst h1; exact aux h.symm hb₁ hb₂
    · rw [Set.mem_singleton_iff] at h1 h2; subst h1; subst h2; exact Part.mem_unique hb₁ hb₂
  · intro h
    apply PFun.ext; intro x y; rw [mem_res_comp_pfun_iff, mem_res_comp_pfun_iff]
    refine ⟨fun ⟨hdom, hyg⟩ ↦ ?_, fun ⟨hdom, hyf⟩ ↦ ?_⟩
    · rcases (PFun.mem_dom pf x).mp hdom with ⟨y', hy'⟩
      have heq := h pf (Set.mem_insert pf {pg}) pg (Set.mem_insert_of_mem pf rfl) x y' y hy' hyg
      exact ⟨(PFun.mem_dom pg x).mpr ⟨y, hyg⟩, heq ▸ hy'⟩
    · rcases (PFun.mem_dom pg x).mp hdom with ⟨y', hy'⟩
      have heq := h pf (Set.mem_insert pf {pg}) pg (Set.mem_insert_of_mem pf rfl) x y y' hyf hy'
      exact ⟨(PFun.mem_dom pf x).mpr ⟨y, hyf⟩, heq ▸ hy'⟩

theorem isRestrictionCompatibleSet_partialFun_iff {X Y : PartialFun.{u}} (S : Set (X ⟶ Y)) :
    IsRestrictionCompatibleSet S ↔ PFunConsistent (partialFunToPFun '' S) := by
  rw [isRestrictionCompatibleSet_iff, pfunConsistent_def]
  constructor
  · intro h f' hf' g' hg' a b₁ b₂ hb₁ hb₂
    rcases hf' with ⟨f, hf, rfl⟩; rcases hg' with ⟨g, hg, rfl⟩
    exact (pfunConsistent_def _).mp ((restrictionCompatible_partialFun_iff f g).mp (h hf hg))
      (partialFunToPFun f) (Set.mem_insert _ _) (partialFunToPFun g)
      (Set.mem_insert_of_mem _ rfl) a b₁ b₂ hb₁ hb₂
  · intro h f hf g hg
    rw [restrictionCompatible_partialFun_iff, pfunConsistent_def]
    intro h₁ hh₁ h₂ hh₂ a b₁ b₂ hb₁ hb₂
    have memS : ∀ {k : PFun (partialFunCarrier X) (partialFunCarrier Y)},
        k ∈ ({partialFunToPFun f, partialFunToPFun g} :
          Set (PFun (partialFunCarrier X) (partialFunCarrier Y))) →
        k ∈ partialFunToPFun '' S := fun hk ↦ by
      rcases Set.mem_insert_iff.mp hk with hk' | hk'
      · exact ⟨f, hf, hk'.symm⟩
      · rw [Set.mem_singleton_iff] at hk'; exact ⟨g, hg, hk'.symm⟩
    exact h h₁ (memS hh₁) h₂ (memS hh₂) a b₁ b₂ hb₁ hb₂

/-- A restriction category is split if every restriction idempotent `e : X ⟶ X` splits via
`s : Y ⟶ X` and `r : X ⟶ Y` with `s ≫ r = 𝟙 Y` and `r ≫ s = e`. -/
class IsSplitRestrictionCategory (C : Type u) [Category.{v} C]
    [RestrictionCategory C] : Prop where
  split_restrictionIdempotent :
    ∀ {X : C} {e : X ⟶ X}, IsRestrictionIdempotent e →
      ∃ (Y : C) (s : Y ⟶ X) (r : X ⟶ Y), s ≫ r = 𝟙 Y ∧ r ≫ s = e

/-- Whenever `s ≫ r = 𝟙 Y` and `r ≫ s = e` splits a restriction idempotent `e`, the section `s`
is automatically total and `res r = e`. -/
theorem split_restrictionIdempotent_props {C : Type u} [Category.{v} C] [RestrictionCategory C]
    {X Y : C} {e : X ⟶ X} {s : Y ⟶ X} {r : X ⟶ Y}
    (he : IsRestrictionIdempotent e) (hsr : s ≫ r = 𝟙 Y) (hrs : r ≫ s = e) :
    IsTotal s ∧ RestrictionCategory.res r = e := by
  have hs : IsTotal s := by
    rw [isTotal_iff, ← Category.comp_id (res s), ← hsr, ← Category.assoc, res_comp_self, hsr]
  exact ⟨hs, by rw [← IsTotal.res_comp_of_right r hs, hrs, he.res_eq]⟩

/-- `PartialFun.{u}` is a split restriction category via `Subtype.val` and `PFun.toSubtype`. -/
instance isSplitRestrictionCategory_partialFun :
    IsSplitRestrictionCategory PartialFun.{u} where
  split_restrictionIdempotent {X e} he := by
    let pe : PFun (partialFunCarrier X) (partialFunCarrier X) := partialFunToPFun e
    let s : PFun (Subtype (· ∈ pe.Dom)) (partialFunCarrier X) := PFun.lift Subtype.val
    let r : PFun (partialFunCarrier X) (Subtype (· ∈ pe.Dom)) := PFun.toSubtype (· ∈ pe.Dom) id
    refine ⟨PartialFun.of (Subtype (· ∈ pe.Dom)), pfunToPartialFun s, pfunToPartialFun r, ?_, ?_⟩
    · change homOfPFun (r.comp s) = homOfPFun (PFun.id (Subtype (· ∈ pe.Dom)))
      apply congrArg homOfPFun; apply PFun.ext; intro ⟨x, hx⟩ y
      rw [mem_pfun_comp_iff, PFun.id_apply, Part.mem_some_iff]
      refine ⟨fun ⟨z, hz, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · change z ∈ PFun.lift Subtype.val ⟨x, hx⟩ at hz
        rw [PFun.coe_val, Part.mem_some_iff] at hz; subst hz
        exact Subtype.ext ((PFun.mem_toSubtype_iff).mp hy)
      · subst hy
        refine ⟨x, ?_, (PFun.mem_toSubtype_iff).mpr rfl⟩
        change x ∈ PFun.lift Subtype.val ⟨x, hx⟩; rw [PFun.coe_val]; exact Part.mem_some x
    · have he_res : pfunDomId pe = pe := congrArg partialFunToPFun he.res_eq
      change pfunToPartialFun (s.comp r) = pfunToPartialFun pe
      apply congrArg pfunToPartialFun; apply Eq.trans _ he_res; apply PFun.ext; intro x y
      rw [mem_pfun_comp_iff, pfunDomId_apply, Part.mem_mk_iff]
      refine ⟨fun ⟨⟨z, hz⟩, hz', hy⟩ ↦ ?_, fun ⟨hdom, heq⟩ ↦ ?_⟩
      · have hzx : z = x := (PFun.mem_toSubtype_iff).mp hz'; subst hzx
        change y ∈ PFun.lift Subtype.val ⟨z, hz⟩ at hy
        rw [PFun.coe_val, Part.mem_some_iff] at hy; subst hy; exact ⟨hz, rfl⟩
      · subst heq; have hdom' : x ∈ pe.Dom := hdom
        exact ⟨⟨x, hdom'⟩, (PFun.mem_toSubtype_iff).mpr rfl, by
          change x ∈ PFun.lift Subtype.val ⟨x, hdom'⟩; rw [PFun.coe_val]; exact Part.mem_some x⟩

end PartialFunOrderAndSplit

/-- Join-restriction structure providing joins of arbitrary pairwise-compatible families,
preserving `res` and distributing over both left and right composition. -/
class HasJoinRestriction (C : Type u) [Category.{v} C] [RestrictionCategory C] :
    Type (max u v) where
  /-- Join (least upper bound) of a pairwise-compatible family of morphisms. -/
  rjoin : ∀ {X Y : C} (S : Set (X ⟶ Y)), IsRestrictionCompatibleSet S → (X ⟶ Y)
  le_rjoin : ∀ {X Y : C} {S : Set (X ⟶ Y)} (hS : IsRestrictionCompatibleSet S) {f : X ⟶ Y},
    f ∈ S → RestrictionLe f (rjoin S hS)
  rjoin_le : ∀ {X Y : C} {S : Set (X ⟶ Y)} (hS : IsRestrictionCompatibleSet S) {u : X ⟶ Y},
    (∀ f ∈ S, RestrictionLe f u) → RestrictionLe (rjoin S hS) u
  res_rjoin : ∀ {X Y : C} (S : Set (X ⟶ Y)) (hS : IsRestrictionCompatibleSet S),
    RestrictionCategory.res (rjoin S hS) =
      rjoin ((fun f : X ⟶ Y ↦ RestrictionCategory.res f) '' S)
        (isRestrictionCompatibleSet_image_res S)
  comp_rjoin : ∀ {Z X Y : C} (k : Z ⟶ X) (S : Set (X ⟶ Y)) (hS : IsRestrictionCompatibleSet S),
    k ≫ rjoin S hS = rjoin ((fun f : X ⟶ Y ↦ k ≫ f) '' S) (hS.image_comp_left k)
  rjoin_comp : ∀ {X Y W : C} (S : Set (X ⟶ Y)) (hS : IsRestrictionCompatibleSet S) (k : Y ⟶ W),
    rjoin S hS ≫ k = rjoin ((fun f : X ⟶ Y ↦ f ≫ k) '' S) (hS.image_comp_right k)

/-- `Prop`-valued predicate asserting that a restriction category is a join-restriction category. -/
class IsJoinRestrictionCategory (C : Type u) [Category.{v} C]
    [RestrictionCategory C] : Prop where
  nonempty_hasJoinRestriction : Nonempty (HasJoinRestriction C)

section JoinRestriction

variable {C : Type u} [Category.{v} C] [RestrictionCategory C]

theorem isJoinRestrictionCategory_of_hasJoinRestriction [h : HasJoinRestriction C] :
    IsJoinRestrictionCategory C := ⟨⟨h⟩⟩

/-- Classical extraction of a `HasJoinRestriction` structure from `IsJoinRestrictionCategory`. -/
@[instance_reducible]
noncomputable def IsJoinRestrictionCategory.toHasJoinRestriction
    [h : IsJoinRestrictionCategory C] : HasJoinRestriction C :=
  Classical.choice h.nonempty_hasJoinRestriction

theorem rjoin_unique [HasJoinRestriction C] {X Y : C} {S : Set (X ⟶ Y)}
    (hS : IsRestrictionCompatibleSet S) {j : X ⟶ Y}
    (h1 : ∀ f ∈ S, RestrictionLe f j)
    (h2 : ∀ u : X ⟶ Y, (∀ f ∈ S, RestrictionLe f u) → RestrictionLe j u) :
    j = HasJoinRestriction.rjoin S hS :=
  restrictionLe_antisymm
    (h2 _ (fun _ hf ↦ HasJoinRestriction.le_rjoin hS hf))
    (HasJoinRestriction.rjoin_le hS h1)

/-- `PartialFun.{u}` is a join-restriction category via `pfunConsistentSup`. -/
noncomputable instance hasJoinRestrictionPartialFun :
    HasJoinRestriction PartialFun.{u} where
  rjoin {X Y} S hS :=
    pfunToPartialFun (pfunConsistentSup (partialFunToPFun '' S)
      ((isRestrictionCompatibleSet_partialFun_iff S).mp hS))
  le_rjoin {X Y S} hS f hf :=
    (restrictionLe_partialFun_iff _ _).mpr
      (le_pfunConsistentSup ((isRestrictionCompatibleSet_partialFun_iff S).mp hS) ⟨f, hf, rfl⟩)
  rjoin_le {X Y S} hS u hu :=
    (restrictionLe_partialFun_iff _ _).mpr
      (pfunConsistentSup_le ((isRestrictionCompatibleSet_partialFun_iff S).mp hS)
        (by rintro _ ⟨f, hf, rfl⟩; exact (restrictionLe_partialFun_iff f u).mp (hu f hf)))
  res_rjoin {X Y} S hS := by
    change pfunToPartialFun (pfunDomId (pfunConsistentSup (partialFunToPFun '' S) _)) =
      pfunToPartialFun (pfunConsistentSup (partialFunToPFun '' ((fun f : X ⟶ Y ↦ res f) '' S)) _)
    apply congrArg pfunToPartialFun; apply PFun.ext; intro x y
    rw [pfunDomId_apply, mem_pfunConsistentSup_iff, Part.mem_mk_iff]
    refine ⟨fun ⟨hdom, heq⟩ ↦ ?_, fun ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hy⟩ ↦ ?_⟩
    · subst heq; change x ∈ (pfunConsistentSup (partialFunToPFun '' S) _).Dom at hdom
      rw [dom_pfunConsistentSup, Set.mem_iUnion₂] at hdom
      rcases hdom with ⟨_, ⟨f, hf, rfl⟩, hxf⟩
      refine ⟨partialFunToPFun (res f), ⟨res f, ⟨f, hf, rfl⟩, rfl⟩, ?_⟩
      change x ∈ pfunDomId (partialFunToPFun f) x
      rw [pfunDomId_apply]; exact Part.mem_mk_iff.mpr ⟨hxf, rfl⟩
    · change y ∈ pfunDomId (partialFunToPFun f) x at hy
      rw [pfunDomId_apply, Part.mem_mk_iff] at hy; rcases hy with ⟨hxf, rfl⟩
      refine ⟨?_, rfl⟩
      change x ∈ (pfunConsistentSup (partialFunToPFun '' S) _).Dom
      rw [dom_pfunConsistentSup, Set.mem_iUnion₂]
      exact ⟨partialFunToPFun f, ⟨f, hf, rfl⟩, hxf⟩
  comp_rjoin {Z X Y} k S hS := by
    change pfunToPartialFun ((pfunConsistentSup (partialFunToPFun '' S) _).comp
        (partialFunToPFun k)) =
      pfunToPartialFun (pfunConsistentSup (partialFunToPFun '' ((fun f : X ⟶ Y ↦ k ≫ f) '' S)) _)
    apply congrArg pfunToPartialFun; apply PFun.ext; intro z y
    rw [mem_pfun_comp_iff, mem_pfunConsistentSup_iff]
    refine ⟨fun ⟨x, hkx, hy⟩ ↦ ?_, fun ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hy⟩ ↦ ?_⟩
    · rcases (mem_pfunConsistentSup_iff _ _ x y).mp hy with ⟨_, ⟨f, hf, rfl⟩, hfy⟩
      exact ⟨partialFunToPFun (k ≫ f), ⟨k ≫ f, ⟨f, hf, rfl⟩, rfl⟩,
        (mem_pfun_comp_iff _ _ z y).mpr ⟨x, hkx, hfy⟩⟩
    · rcases (mem_pfun_comp_iff _ _ z y).mp hy with ⟨x, hkx, hfy⟩
      exact ⟨x, hkx,
        (mem_pfunConsistentSup_iff _ _ x y).mpr ⟨partialFunToPFun f, ⟨f, hf, rfl⟩, hfy⟩⟩
  rjoin_comp {X Y W} S hS k := by
    change pfunToPartialFun ((partialFunToPFun k).comp
        (pfunConsistentSup (partialFunToPFun '' S) _)) =
      pfunToPartialFun (pfunConsistentSup (partialFunToPFun '' ((fun f : X ⟶ Y ↦ f ≫ k) '' S)) _)
    apply congrArg pfunToPartialFun; apply PFun.ext; intro x w
    rw [mem_pfun_comp_iff, mem_pfunConsistentSup_iff]
    refine ⟨fun ⟨y, hy, hkw⟩ ↦ ?_, fun ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hw⟩ ↦ ?_⟩
    · rcases (mem_pfunConsistentSup_iff _ _ x y).mp hy with ⟨_, ⟨f, hf, rfl⟩, hfy⟩
      exact ⟨partialFunToPFun (f ≫ k), ⟨f ≫ k, ⟨f, hf, rfl⟩, rfl⟩,
        (mem_pfun_comp_iff _ _ x w).mpr ⟨y, hfy, hkw⟩⟩
    · rcases (mem_pfun_comp_iff _ _ x w).mp hw with ⟨y, hfy, hkw⟩
      exact ⟨y,
        (mem_pfunConsistentSup_iff _ _ x y).mpr ⟨partialFunToPFun f, ⟨f, hf, rfl⟩, hfy⟩, hkw⟩

instance isJoinRestrictionCategory_partialFun : IsJoinRestrictionCategory PartialFun.{u} :=
  isJoinRestrictionCategory_of_hasJoinRestriction

/-- In a join-restriction category, the join of restriction idempotents is a restriction
idempotent. -/
theorem isRestrictionIdempotent_rjoin_hom [HasJoinRestriction C] {X : C}
    (U : Set (RestrictionIdempotent X)) :
    IsRestrictionIdempotent
      (HasJoinRestriction.rjoin (RestrictionIdempotent.hom '' U)
        (isRestrictionCompatibleSet_restrictionIdempotent U)) := by
  rw [isRestrictionIdempotent_iff, HasJoinRestriction.res_rjoin]
  apply rjoin_unique
  · rintro _ ⟨e, he, rfl⟩; exact HasJoinRestriction.le_rjoin _ ⟨e.hom, ⟨e, he, rfl⟩, e.res_hom⟩
  · intro u hu; apply HasJoinRestriction.rjoin_le
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩; dsimp only; rw [e.res_hom]; exact hu e.hom ⟨e, he, rfl⟩

/-- Supremum of a set of restriction idempotents in a join-restriction category. -/
def restrictionIdempotentSup [HasJoinRestriction C] {X : C}
    (U : Set (RestrictionIdempotent X)) : RestrictionIdempotent X :=
  ⟨HasJoinRestriction.rjoin (RestrictionIdempotent.hom '' U)
      (isRestrictionCompatibleSet_restrictionIdempotent U),
   isRestrictionIdempotent_rjoin_hom U⟩

theorem isLUB_restrictionIdempotentSup [HasJoinRestriction C] {X : C}
    (U : Set (RestrictionIdempotent X)) : IsLUB U (restrictionIdempotentSup U) := by
  refine ⟨fun e he ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← restrictionLe_restrictionIdempotent_iff]
    exact HasJoinRestriction.le_rjoin _ ⟨e, he, rfl⟩
  · rw [← restrictionLe_restrictionIdempotent_iff]
    apply HasJoinRestriction.rjoin_le
    rintro _ ⟨e, he, rfl⟩; exact (restrictionLe_restrictionIdempotent_iff e u).mpr (hu he)

/-- Explicit `CompleteLattice` on `RestrictionIdempotent X` in any join-restriction category
(explicit definition, avoiding an orphan global instance on `RestrictionIdempotent`). -/
@[instance_reducible]
noncomputable def restrictionIdempotentCompleteLattice [HasJoinRestriction C] (X : C) :
    CompleteLattice (RestrictionIdempotent X) :=
  @completeLatticeOfSup (RestrictionIdempotent X)
    RestrictionIdempotent.instSemilatticeInf.toPartialOrder
    ⟨restrictionIdempotentSup⟩ isLUB_restrictionIdempotentSup

/-- Construct the restriction idempotent on `PartialFun.of α` with domain `A : Set α`. -/
def pfunDomainIdempotent (α : Type u) (A : Set α) :
    RestrictionIdempotent (PartialFun.of α) :=
  ⟨homOfPFun (fun x : α ↦ ⟨x ∈ A, fun _ ↦ x⟩), by
    rw [isRestrictionIdempotent_iff, res_partialFun]
    let pA : PFun α α := fun z ↦ ⟨z ∈ A, fun _ ↦ z⟩
    change homOfPFun (pfunDomId pA) = homOfPFun pA
    apply congrArg homOfPFun; apply PFun.ext; intro x y; rw [pfunDomId_apply]⟩

theorem pfunDomainIdempotent_hom_apply (α : Type u) (A : Set α) (x : α) :
    pfunOfHom (pfunDomainIdempotent α A).hom x = ⟨x ∈ A, fun _ ↦ x⟩ := by rfl

@[simp, grind =]
theorem dom_pfunDomainIdempotent (α : Type u) (A : Set α) :
    (pfunOfHom (pfunDomainIdempotent α A).hom).Dom = A := by ext x; exact Iff.rfl

/-- Order isomorphism identifying `RestrictionIdempotent (PartialFun.of α)` with `Set α`. -/
def pfunRestrictionIdempotentOrderIsoSet (α : Type u) :
    RestrictionIdempotent (PartialFun.of α) ≃o Set α where
  toFun e := (pfunOfHom e.hom).Dom
  invFun A := pfunDomainIdempotent α A
  left_inv e := by
    apply RestrictionIdempotent.ext
    have he : pfunDomId (pfunOfHom e.hom) = pfunOfHom e.hom := congrArg pfunOfHom e.res_hom
    change homOfPFun (pfunOfHom (pfunDomainIdempotent α (pfunOfHom e.hom).Dom).hom) =
      homOfPFun (pfunOfHom e.hom)
    rw [← he]; apply congrArg homOfPFun; apply PFun.ext; intro x y
    rw [pfunDomainIdempotent_hom_apply, pfunDomId_apply, dom_pfunDomId]; rfl
  right_inv A := dom_pfunDomainIdempotent α A
  map_rel_iff' {e₁ e₂} := by
    rw [← restrictionLe_restrictionIdempotent_iff, restrictionLe_partialFun_iff]
    change (pfunOfHom e₁.hom).Dom ⊆ (pfunOfHom e₂.hom).Dom ↔
      PFunLe (pfunOfHom e₁.hom) (pfunOfHom e₂.hom)
    refine ⟨fun hsub ↦ (pfunLe_def _ _).mpr fun x y hy ↦ ?_, pfunLe_dom_subset⟩
    have he₁ : pfunDomId (pfunOfHom e₁.hom) = pfunOfHom e₁.hom := congrArg pfunOfHom e₁.res_hom
    have he₂ : pfunDomId (pfunOfHom e₂.hom) = pfunOfHom e₂.hom := congrArg pfunOfHom e₂.res_hom
    rw [← he₁, pfunDomId_apply, Part.mem_mk_iff] at hy
    rw [← he₂, pfunDomId_apply, Part.mem_mk_iff]; exact ⟨hsub hy.1, hy.2⟩

@[simp, grind =]
theorem pfunRestrictionIdempotentOrderIsoSet_apply (α : Type u)
    (e : RestrictionIdempotent (PartialFun.of α)) :
    pfunRestrictionIdempotentOrderIsoSet α e = (pfunOfHom e.hom).Dom := by rfl

@[simp, grind =]
theorem pfunRestrictionIdempotentOrderIsoSet_symm_apply (α : Type u) (A : Set α) :
    (pfunRestrictionIdempotentOrderIsoSet α).symm A = pfunDomainIdempotent α A := by rfl

@[grind =]
theorem pfunRestrictionIdempotentOrderIsoSet_resIdempotent {α β : Type u}
    (f : PartialFun.of α ⟶ PartialFun.of β) :
    pfunRestrictionIdempotentOrderIsoSet α (resIdempotent f) = (pfunOfHom f).Dom := by
  rw [pfunRestrictionIdempotentOrderIsoSet_apply, resIdempotent_hom, res_partialFun]
  exact dom_pfunDomId (pfunOfHom f)

/-- Packaged domain-lattice theorem for `PartialFun`: `PartialFun.{u}` is a split join-restriction
category and `pfunRestrictionIdempotentOrderIsoSet α : RestrictionIdempotent (PartialFun.of α) ≃o
Set α` preserves `⊓`, `⊔`, `⊤`, `⊥`, `sSup`, `sInf` and sends `resIdempotent f` to `f.Dom`. -/
theorem pfun_restrictionIdempotent_domainLattice (α : Type u) :
    let _ : CompleteLattice (RestrictionIdempotent (PartialFun.of α)) :=
      restrictionIdempotentCompleteLattice (PartialFun.of α)
    IsSplitRestrictionCategory PartialFun.{u} ∧
    IsJoinRestrictionCategory PartialFun.{u} ∧
    (∀ e₁ e₂, pfunRestrictionIdempotentOrderIsoSet α (e₁ ⊓ e₂) =
      pfunRestrictionIdempotentOrderIsoSet α e₁ ∩ pfunRestrictionIdempotentOrderIsoSet α e₂) ∧
    (∀ e₁ e₂, pfunRestrictionIdempotentOrderIsoSet α (e₁ ⊔ e₂) =
      pfunRestrictionIdempotentOrderIsoSet α e₁ ∪ pfunRestrictionIdempotentOrderIsoSet α e₂) ∧
    pfunRestrictionIdempotentOrderIsoSet α ⊤ = Set.univ ∧
    pfunRestrictionIdempotentOrderIsoSet α ⊥ = ∅ ∧
    (∀ U, pfunRestrictionIdempotentOrderIsoSet α (sSup U) =
      sSup (pfunRestrictionIdempotentOrderIsoSet α '' U)) ∧
    (∀ U, pfunRestrictionIdempotentOrderIsoSet α (sInf U) =
      sInf (pfunRestrictionIdempotentOrderIsoSet α '' U)) ∧
    (∀ {β : Type u} (f : PartialFun.of α ⟶ PartialFun.of β),
      pfunRestrictionIdempotentOrderIsoSet α (resIdempotent f) = (pfunOfHom f).Dom) := by
  let instCL : CompleteLattice (RestrictionIdempotent (PartialFun.of α)) :=
    restrictionIdempotentCompleteLattice (PartialFun.of α)
  let hcl : @CompleteLatticeHom (RestrictionIdempotent (PartialFun.of α)) (Set α) instCL _ :=
    @CompleteLatticeHom.OrderIso.toCompleteLatticeHom
      (RestrictionIdempotent (PartialFun.of α)) (Set α) instCL _
      (pfunRestrictionIdempotentOrderIsoSet α)
  exact ⟨inferInstance, inferInstance,
    fun e₁ e₂ ↦ OrderIso.map_inf (pfunRestrictionIdempotentOrderIsoSet α) e₁ e₂,
    fun e₁ e₂ ↦ @OrderIso.map_sup _ _ instCL.toSemilatticeSup _
      (pfunRestrictionIdempotentOrderIsoSet α) e₁ e₂,
    OrderIso.map_top (pfunRestrictionIdempotentOrderIsoSet α),
    @OrderIso.map_bot _ _ _ _ instCL.toOrderBot _ (pfunRestrictionIdempotentOrderIsoSet α),
    fun U ↦ hcl.map_sSup' U,
    fun U ↦ hcl.map_sInf' U,
    fun f ↦ pfunRestrictionIdempotentOrderIsoSet_resIdempotent f⟩

end JoinRestriction

/-! ### Section 3: Partial Isomorphisms and Inverse Semigroup of Partial Endomorphisms -/

section PartialIso

variable {C : Type u} [Category.{v} C] [RestrictionCategory C]

/-- `g : Y ⟶ X` is a partial inverse of `f : X ⟶ Y` when `f ≫ g = res f` and `g ≫ f = res g`. -/
def IsPartialInverse {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : Prop :=
  f ≫ g = RestrictionCategory.res f ∧ g ≫ f = RestrictionCategory.res g

@[grind =]
theorem isPartialInverse_iff {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    IsPartialInverse f g ↔
      f ≫ g = RestrictionCategory.res f ∧ g ≫ f = RestrictionCategory.res g := by rfl

/-- A morphism `f : X ⟶ Y` is a partial isomorphism if it admits a partial inverse. -/
def IsPartialIso {X Y : C} (f : X ⟶ Y) : Prop := ∃ g : Y ⟶ X, IsPartialInverse f g

theorem isPartialIso_iff {X Y : C} (f : X ⟶ Y) :
    IsPartialIso f ↔
      ∃ g : Y ⟶ X, f ≫ g = RestrictionCategory.res f ∧ g ≫ f = RestrictionCategory.res g := by rfl

theorem IsPartialInverse.symm {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : IsPartialInverse f g) : IsPartialInverse g f := ⟨h.2, h.1⟩

theorem IsPartialInverse.unique {X Y : C} {f : X ⟶ Y} {g₁ g₂ : Y ⟶ X}
    (h₁ : IsPartialInverse f g₁) (h₂ : IsPartialInverse f g₂) : g₁ = g₂ := by
  have hle : ∀ {a b : Y ⟶ X}, IsPartialInverse f a → IsPartialInverse f b →
      RestrictionLe a b := fun {a b} ha hb ↦ by
    rw [restrictionLe_iff]
    calc
      res a ≫ b = (a ≫ f) ≫ b := by rw [ha.2]
      _ = a ≫ res f := by rw [Category.assoc, hb.1]
      _ = res (a ≫ f) ≫ a := comp_res a f
      _ = a := by rw [ha.2, RestrictionCategory.res_res, res_comp_self]
  exact restrictionLe_antisymm (hle h₁ h₂) (hle h₂ h₁)

theorem isPartialIso_id (X : C) : IsPartialIso (𝟙 X) :=
  ⟨𝟙 X, by simp [res_id], by simp [res_id]⟩

theorem IsRestrictionIdempotent.isPartialIso {X : C} {e : X ⟶ X}
    (he : IsRestrictionIdempotent e) : IsPartialIso e :=
  ⟨e, he.idem.trans he.res_eq.symm, he.idem.trans he.res_eq.symm⟩

theorem IsPartialInverse.comp {X Y Z : C} {f₁ : X ⟶ Y} {g₁ : Y ⟶ X}
    {f₂ : Y ⟶ Z} {g₂ : Z ⟶ Y}
    (h₁ : IsPartialInverse f₁ g₁) (h₂ : IsPartialInverse f₂ g₂) :
    IsPartialInverse (f₁ ≫ f₂) (g₂ ≫ g₁) := by
  have aux : ∀ {A B D : C} {u₁ : A ⟶ B} {v₁ : B ⟶ A} {u₂ : B ⟶ D} {v₂ : D ⟶ B},
      u₁ ≫ v₁ = res u₁ → u₂ ≫ v₂ = res u₂ → (u₁ ≫ u₂) ≫ (v₂ ≫ v₁) = res (u₁ ≫ u₂) :=
    fun {_ _ _ u₁ v₁ u₂ v₂} hu₁ hu₂ ↦ by
      calc
        (u₁ ≫ u₂) ≫ (v₂ ≫ v₁) = (u₁ ≫ res u₂) ≫ v₁ := by
          rw [Category.assoc, ← Category.assoc u₂ v₂ v₁, hu₂, Category.assoc]
        _ = res (u₁ ≫ u₂) ≫ (u₁ ≫ v₁) := by rw [comp_res, Category.assoc]
        _ = res (u₁ ≫ u₂) := by rw [hu₁, res_self_comp_res]
  exact ⟨aux h₁.1 h₂.1, aux h₂.2 h₁.2⟩

theorem IsPartialIso.comp {X Y Z : C} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z}
    (h₁ : IsPartialIso f₁) (h₂ : IsPartialIso f₂) : IsPartialIso (f₁ ≫ f₂) :=
  let ⟨g₁, hg₁⟩ := h₁; let ⟨g₂, hg₂⟩ := h₂; ⟨g₂ ≫ g₁, hg₁.comp hg₂⟩

/-- The unique partial inverse of a partial isomorphism `f : X ⟶ Y`. -/
noncomputable def partialInv {X Y : C} (f : X ⟶ Y) (hf : IsPartialIso f) : Y ⟶ X :=
  Classical.choose hf

theorem isPartialInverse_partialInv {X Y : C} (f : X ⟶ Y) (hf : IsPartialIso f) :
    IsPartialInverse f (partialInv f hf) := Classical.choose_spec hf

theorem partialInv_eq_of_isPartialInverse {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : IsPartialIso f) (hg : IsPartialInverse f g) : partialInv f hf = g :=
  (isPartialInverse_partialInv f hf).unique hg

theorem isPartialIso_partialInv {X Y : C} (f : X ⟶ Y) (hf : IsPartialIso f) :
    IsPartialIso (partialInv f hf) := ⟨f, (isPartialInverse_partialInv f hf).symm⟩

theorem partialInv_partialInv {X Y : C} (f : X ⟶ Y) (hf : IsPartialIso f) :
    partialInv (partialInv f hf) (isPartialIso_partialInv f hf) = f :=
  partialInv_eq_of_isPartialInverse _ (isPartialInverse_partialInv f hf).symm

/-- Every idempotent partial isomorphism is a restriction idempotent. -/
theorem isRestrictionIdempotent_of_idem_of_isPartialIso {X : C} {e : X ⟶ X}
    (hidem : e ≫ e = e) (hiso : IsPartialIso e) : IsRestrictionIdempotent e := by
  rcases hiso with ⟨g, hg1, _⟩; rw [isRestrictionIdempotent_iff]
  have h1 : e ≫ res e = res e := by rw [← hg1, ← Category.assoc, hidem]
  have h2 : e ≫ res e = e := by rw [comp_res, hidem, res_comp_self]
  exact h1.symm.trans h2

end PartialIso

/-- The type of partial endomorphism isomorphisms on an object `X` in a restriction category. -/
@[ext]
structure PartialIsoEnd {C : Type u} [Category.{v} C] [RestrictionCategory C] (X : C) :
    Type v where
  /-- Underlying partial isomorphism endomorphism in `X ⟶ X`. -/
  hom : X ⟶ X
  isPartialIso : IsPartialIso hom

namespace PartialIsoEnd

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] {X : C}

instance instMul : Mul (PartialIsoEnd X) where
  mul f g := ⟨f.hom ≫ g.hom, f.isPartialIso.comp g.isPartialIso⟩

@[simp, grind =] theorem mul_hom (f g : PartialIsoEnd X) : (f * g).hom = f.hom ≫ g.hom := by rfl

instance instOne : One (PartialIsoEnd X) where one := ⟨𝟙 X, isPartialIso_id X⟩

@[simp, grind =] theorem one_hom : (1 : PartialIsoEnd X).hom = 𝟙 X := by rfl

instance instMonoid : Monoid (PartialIsoEnd X) where
  mul_assoc f g h := PartialIsoEnd.ext (Category.assoc f.hom g.hom h.hom)
  one_mul f := PartialIsoEnd.ext (Category.id_comp f.hom)
  mul_one f := PartialIsoEnd.ext (Category.comp_id f.hom)

noncomputable instance instStar : Star (PartialIsoEnd X) where
  star f := ⟨partialInv f.hom f.isPartialIso, isPartialIso_partialInv f.hom f.isPartialIso⟩

theorem isPartialInverse_star (f : PartialIsoEnd X) : IsPartialInverse f.hom (star f).hom :=
  isPartialInverse_partialInv f.hom f.isPartialIso

theorem mul_star_hom (f : PartialIsoEnd X) : (f * star f).hom = res f.hom :=
  (isPartialInverse_star f).1

theorem star_mul_hom (f : PartialIsoEnd X) : (star f * f).hom = res (star f).hom :=
  (isPartialInverse_star f).2

noncomputable instance instInvolutiveStar : InvolutiveStar (PartialIsoEnd X) where
  star_involutive f := PartialIsoEnd.ext (partialInv_partialInv f.hom f.isPartialIso)

noncomputable instance instStarMul : StarMul (PartialIsoEnd X) where
  star_mul f g := PartialIsoEnd.ext
    (partialInv_eq_of_isPartialInverse _
      ((isPartialInverse_star f).comp (isPartialInverse_star g)))

/-- Idempotents in `PartialIsoEnd X` are precisely the restriction idempotents on `X`. -/
theorem mem_idempotents_iff_isRestrictionIdempotent (e : PartialIsoEnd X) :
    e ∈ InverseSemigroup.idempotents (PartialIsoEnd X) ↔ IsRestrictionIdempotent e.hom := by
  rw [InverseSemigroup.mem_idempotents_iff]
  exact ⟨fun he ↦ isRestrictionIdempotent_of_idem_of_isPartialIso
      (congrArg PartialIsoEnd.hom he) e.isPartialIso,
    fun he ↦ PartialIsoEnd.ext he.idem⟩

/-- `PartialIsoEnd X` is an inverse semigroup under composition and partial inversion. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (PartialIsoEnd X) where
  mul_star_mul_self f := PartialIsoEnd.ext <| by
    change (f.hom ≫ (star f).hom) ≫ f.hom = f.hom; rw [(isPartialInverse_star f).1, res_comp_self]
  comm_of_idempotent {e f} he hf :=
    PartialIsoEnd.ext (((mem_idempotents_iff_isRestrictionIdempotent e).mp he).comm
      ((mem_idempotents_iff_isRestrictionIdempotent f).mp hf))

/-- Semigroup inverses in `PartialIsoEnd X` coincide with categorical partial inverses. -/
theorem isSemigroupInverse_iff_isPartialInverse (f g : PartialIsoEnd X) :
    IsSemigroupInverse f g ↔ IsPartialInverse f.hom g.hom := by
  rw [InverseSemigroup.isSemigroupInverse_iff_eq_star]
  exact ⟨fun h ↦ h ▸ isPartialInverse_star f,
    fun h ↦ PartialIsoEnd.ext (partialInv_eq_of_isPartialInverse f.isPartialIso h).symm⟩

end PartialIsoEnd

section PartialFunInverseSemigroup

private theorem pfun_ofOption_comp_symm {α : Type u} (q : α ≃. α) :
    PFun.comp (α := α) (β := α) (γ := α)
      (fun y : α ↦ Part.ofOption (q.symm y)) (fun x : α ↦ Part.ofOption (q x)) =
      pfunDomId (α := α) (β := α) (fun x : α ↦ Part.ofOption (q x)) := by
  let pf : PFun α α := fun x ↦ Part.ofOption (q x)
  let pg : PFun α α := fun y ↦ Part.ofOption (q.symm y)
  change pg.comp pf = pfunDomId pf
  apply PFun.ext; intro x x'
  rw [mem_pfun_comp_iff, pfunDomId_apply, Part.mem_mk_iff]
  refine ⟨fun ⟨y, hy, hx'⟩ ↦ ?_, fun ⟨hdom, heq⟩ ↦ ?_⟩
  · rw [Part.mem_ofOption] at hy hx'
    have hxx' : x = x' := q.inj hy ((PEquiv.eq_some_iff q).mp hx')
    subst hxx'; exact ⟨Part.dom_iff_mem.mpr ⟨y, Part.mem_ofOption.mpr hy⟩, rfl⟩
  · subst heq; rcases Part.dom_iff_mem.mp hdom with ⟨y, hy⟩
    rw [Part.mem_ofOption] at hy
    exact ⟨y, Part.mem_ofOption.mpr hy, Part.mem_ofOption.mpr ((PEquiv.eq_some_iff q).mpr hy)⟩

/-- Convert an element of `SymmetricInverseMonoid α` into a `PartialIsoEnd (PartialFun.of α)`. -/
def partialPermToPartialIsoEnd {α : Type u}
    (p : PaperLib.GroupTheory.InverseWreathCohom.SymmetricInverseMonoid α) :
    PartialIsoEnd (PartialFun.of α) where
  hom := homOfPFun (fun x : α ↦ Part.ofOption (p.toPEquiv x))
  isPartialIso :=
    ⟨homOfPFun (fun y : α ↦ Part.ofOption (p.toPEquiv.symm y)),
      congrArg homOfPFun (pfun_ofOption_comp_symm p.toPEquiv),
      by
        have h : PFun.comp (α := α) (β := α) (γ := α)
            (fun y : α ↦ Part.ofOption (p.toPEquiv y))
            (fun x : α ↦ Part.ofOption (p.toPEquiv.symm x)) =
            pfunDomId (α := α) (β := α) (fun x : α ↦ Part.ofOption (p.toPEquiv.symm x)) := by
          simpa [PEquiv.symm_symm] using pfun_ofOption_comp_symm p.toPEquiv.symm
        exact congrArg homOfPFun h⟩

theorem mem_partialPermToPartialIsoEnd_iff {α : Type u}
    (p : PaperLib.GroupTheory.InverseWreathCohom.SymmetricInverseMonoid α) (x y : α) :
    y ∈ pfunOfHom (partialPermToPartialIsoEnd p).hom x ↔ y ∈ p.toPEquiv x :=
  Part.mem_ofOption

private theorem mem_partialInv_partialFun_iff {α : Type u}
    (f : PartialIsoEnd (PartialFun.of α)) (x y : α) :
    x ∈ pfunOfHom (star f).hom y ↔ y ∈ pfunOfHom f.hom x := by
  have aux : ∀ (u v : PFun α α), v.comp u = pfunDomId u → ∀ a b, b ∈ u a → a ∈ v b :=
    fun u v huv a b hab ↦ by
      have ha : a ∈ pfunDomId u a := by
        rw [pfunDomId_apply]; exact Part.mem_mk_iff.mpr ⟨(PFun.mem_dom u a).mpr ⟨b, hab⟩, rfl⟩
      rcases (mem_pfun_comp_iff u v a a).mp (huv.symm ▸ ha) with ⟨b', hb', ha'⟩
      exact (Part.mem_unique hb' hab) ▸ ha'
  exact ⟨aux _ _ (congrArg pfunOfHom (PartialIsoEnd.isPartialInverse_star f).2) y x,
    aux _ _ (congrArg pfunOfHom (PartialIsoEnd.isPartialInverse_star f).1) x y⟩

/-- Convert a `PartialIsoEnd (PartialFun.of α)` into an element of `SymmetricInverseMonoid α`. -/
noncomputable def partialIsoEndToPartialPerm {α : Type u}
    (f : PartialIsoEnd (PartialFun.of α)) :
    PaperLib.GroupTheory.InverseWreathCohom.SymmetricInverseMonoid α := by
  classical
  let pf : PFun α α := pfunOfHom f.hom
  let pg : PFun α α := pfunOfHom (star f).hom
  have aux : ∀ {u v : PFun α α}, (∀ a b, b ∈ u a ↔ a ∈ v b) →
      ∀ a b, (if h : (u a).Dom then some ((u a).get h) else none) = some b →
        (if h : (v b).Dom then some ((v b).get h) else none) = some a := by
    intro u v huv a b h
    split_ifs at h with hu
    have hav : a ∈ v b := (huv a b).mp (Option.some.inj h ▸ Part.get_mem hu)
    split_ifs with hv
    · exact congrArg some (Part.mem_unique (Part.get_mem hv) hav)
    · exact False.elim (hv ((PFun.mem_dom v b).mpr ⟨a, hav⟩))
  exact ⟨⟨fun x ↦ if h : (pf x).Dom then some ((pf x).get h) else none,
    fun y ↦ if h : (pg y).Dom then some ((pg y).get h) else none,
    fun x y ↦ ⟨aux (fun b a ↦ mem_partialInv_partialFun_iff f a b) y x,
      aux (fun a b ↦ (mem_partialInv_partialFun_iff f a b).symm) x y⟩⟩⟩

theorem mem_partialIsoEndToPartialPerm_iff {α : Type u}
    (f : PartialIsoEnd (PartialFun.of α)) (x y : α) :
    y ∈ (partialIsoEndToPartialPerm f).toPEquiv x ↔ y ∈ pfunOfHom f.hom x := by
  classical
  change (if h : (pfunOfHom f.hom x).Dom then some ((pfunOfHom f.hom x).get h) else none) =
      some y ↔ _
  split_ifs with hdom
  · exact ⟨fun h ↦ Option.some.inj h ▸ Part.get_mem hdom,
      fun hy ↦ congrArg some (Part.mem_unique (Part.get_mem hdom) hy)⟩
  · exact ⟨fun h ↦ h.elim,
      fun hy ↦ False.elim (hdom ((PFun.mem_dom (pfunOfHom f.hom) x).mpr ⟨y, hy⟩))⟩

/-- Multiplicative isomorphism `PartialIsoEnd (PartialFun.of α) ≃* SymmetricInverseMonoid α`. -/
noncomputable def partialIsoEndPartialFunMulEquiv (α : Type u) :
    PartialIsoEnd (PartialFun.of α) ≃*
      PaperLib.GroupTheory.InverseWreathCohom.SymmetricInverseMonoid α where
  toFun := partialIsoEndToPartialPerm
  invFun := partialPermToPartialIsoEnd
  left_inv f := by
    apply PartialIsoEnd.ext
    change homOfPFun (pfunOfHom (partialPermToPartialIsoEnd (partialIsoEndToPartialPerm f)).hom) =
      homOfPFun (pfunOfHom f.hom)
    apply congrArg homOfPFun; apply PFun.ext; intro x y
    rw [mem_partialPermToPartialIsoEnd_iff, mem_partialIsoEndToPartialPerm_iff]
  right_inv p := InverseSemigroup.PartialPerm.ext_mem_iff fun x y ↦ by
    rw [mem_partialIsoEndToPartialPerm_iff, mem_partialPermToPartialIsoEnd_iff]
  map_mul' f g := InverseSemigroup.PartialPerm.ext_mem_iff fun x z ↦ by
    rw [mem_partialIsoEndToPartialPerm_iff, InverseSemigroup.PartialPerm.toPEquiv_mul,
      PEquiv.mem_trans]
    change z ∈ (pfunOfHom g.hom).comp (pfunOfHom f.hom) x ↔ _
    rw [mem_pfun_comp_iff]
    exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, (mem_partialIsoEndToPartialPerm_iff f x y).mpr hy,
        (mem_partialIsoEndToPartialPerm_iff g y z).mpr hz⟩,
      fun ⟨y, hy, hz⟩ ↦ ⟨y, (mem_partialIsoEndToPartialPerm_iff f x y).mp hy,
        (mem_partialIsoEndToPartialPerm_iff g y z).mp hz⟩⟩

theorem partialIsoEndPartialFunMulEquiv_star {α : Type u}
    (f : PartialIsoEnd (PartialFun.of α)) :
    partialIsoEndPartialFunMulEquiv α (star f) =
      star (partialIsoEndPartialFunMulEquiv α f) :=
  InverseSemigroup.PartialPerm.ext_mem_iff fun y x ↦ by
    change x ∈ (partialIsoEndToPartialPerm (star f)).toPEquiv y ↔
      x ∈ (star (partialIsoEndToPartialPerm f)).toPEquiv y
    rw [InverseSemigroup.PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem,
      mem_partialIsoEndToPartialPerm_iff, mem_partialIsoEndToPartialPerm_iff]
    exact mem_partialInv_partialFun_iff f x y

/-- Concrete partial isomorphism witness on `Fin 2`: sends `0 ↦ 1` and is undefined at `1`. -/
def partialShift01Fin2 : PartialIsoEnd (PartialFun.of (Fin 2)) :=
  partialPermToPartialIsoEnd ⟨PEquiv.single (0 : Fin 2) (1 : Fin 2)⟩

theorem mem_partialShift01Fin2_iff (x y : Fin 2) :
    y ∈ pfunOfHom partialShift01Fin2.hom x ↔ x = 0 ∧ y = 1 := by
  change y ∈ pfunOfHom (partialPermToPartialIsoEnd ⟨PEquiv.single (0 : Fin 2) (1 : Fin 2)⟩).hom x
    ↔ _
  rw [mem_partialPermToPartialIsoEnd_iff, PEquiv.mem_single_iff]

theorem partialShift01Fin2_not_idempotent :
    partialShift01Fin2 ∉ InverseSemigroup.idempotents (PartialIsoEnd (PartialFun.of (Fin 2))) := by
  rw [InverseSemigroup.mem_idempotents_iff]; intro h
  have hsq : (1 : Fin 2) ∈ (pfunOfHom partialShift01Fin2.hom).comp
      (pfunOfHom partialShift01Fin2.hom) 0 := by
    change (1 : Fin 2) ∈ pfunOfHom (partialShift01Fin2 * partialShift01Fin2).hom 0
    rw [h]; exact (mem_partialShift01Fin2_iff 0 1).mpr ⟨rfl, rfl⟩
  rcases (mem_pfun_comp_iff _ _ 0 1).mp hsq with ⟨y, hy, h1⟩
  exact Fin.zero_ne_one (((mem_partialShift01Fin2_iff 0 y).mp hy).2.symm.trans
    ((mem_partialShift01Fin2_iff y 1).mp h1).1).symm

theorem partialShift01Fin2_mul_star_ne_star_mul :
    partialShift01Fin2 * star partialShift01Fin2 ≠
      star partialShift01Fin2 * partialShift01Fin2 := by
  intro h
  have h0 : (0 : Fin 2) ∈ pfunOfHom (partialShift01Fin2 * star partialShift01Fin2).hom 0 := by
    rw [PartialIsoEnd.mul_star_hom]
    change (0 : Fin 2) ∈ pfunDomId (pfunOfHom partialShift01Fin2.hom) 0
    rw [pfunDomId_apply]
    exact Part.mem_mk_iff.mpr ⟨(PFun.mem_dom (pfunOfHom partialShift01Fin2.hom) 0).mpr
      ⟨1, (mem_partialShift01Fin2_iff 0 1).mpr ⟨rfl, rfl⟩⟩, rfl⟩
  rw [h, PartialIsoEnd.star_mul_hom] at h0
  change (0 : Fin 2) ∈ pfunDomId (pfunOfHom (star partialShift01Fin2).hom) 0 at h0
  rw [pfunDomId_apply] at h0
  rcases (PFun.mem_dom (pfunOfHom (star partialShift01Fin2).hom) 0).mp
    (Part.mem_mk_iff.mp h0).1 with ⟨y, hy⟩
  exact Fin.zero_ne_one ((mem_partialShift01Fin2_iff y 0).mp
    ((mem_partialInv_partialFun_iff partialShift01Fin2 y 0).mp hy)).2

/-- Packaged inverse-semigroup theorem for partial isomorphisms in a restriction category:
1. Idempotents of `PartialIsoEnd X` are precisely restriction idempotents on `X`.
2. `PartialIsoEnd X` embeds faithfully into `SymmetricInverseMonoid (PartialIsoEnd X)` via the
   Wagner–Preston homomorphism.
3. `PartialIsoEnd (PartialFun.of α) ≃* SymmetricInverseMonoid α` preserving `star`, and on
   `Fin 2` the inverse semigroup is non-commutative. -/
theorem restrictionPartialIso_inverseSemigroup {C : Type u} [Category.{v} C]
    [RestrictionCategory C] (X : C) (α : Type w) :
    (∀ e : PartialIsoEnd X,
      e ∈ InverseSemigroup.idempotents (PartialIsoEnd X) ↔ IsRestrictionIdempotent e.hom) ∧
    Function.Injective
      (InverseSemigroup.wagnerPrestonHom :
        PartialIsoEnd X →ₙ*
          PaperLib.GroupTheory.InverseWreathCohom.SymmetricInverseMonoid (PartialIsoEnd X)) ∧
    (∃ e : PartialIsoEnd (PartialFun.of α) ≃*
        PaperLib.GroupTheory.InverseWreathCohom.SymmetricInverseMonoid α,
      ∀ f : PartialIsoEnd (PartialFun.of α), e (star f) = star (e f)) ∧
    (∃ f g : PartialIsoEnd (PartialFun.of (Fin 2)), f * g ≠ g * f) :=
  ⟨PartialIsoEnd.mem_idempotents_iff_isRestrictionIdempotent,
   (PaperLib.GroupTheory.InverseWreathCohom.wagnerPreston_injective_hom (PartialIsoEnd X)).1,
   ⟨partialIsoEndPartialFunMulEquiv α, partialIsoEndPartialFunMulEquiv_star⟩,
   ⟨partialShift01Fin2, star partialShift01Fin2, partialShift01Fin2_mul_star_ne_star_mul⟩⟩

end PartialFunInverseSemigroup

/-! ### Section 4: Total Subcategory and Cartesian Restriction Categories -/

section TotalAndCartesian

/-- The morphism property of total morphisms (`res f = 𝟙 X`) in a restriction category. -/
@[expose]
def totalMorphismProperty (C : Type u) [Category.{v} C] [RestrictionCategory C] :
    MorphismProperty C :=
  fun _ _ f ↦ IsTotal f

@[simp, grind =]
theorem totalMorphismProperty_iff {C : Type u} [Category.{v} C] [RestrictionCategory C]
    {X Y : C} (f : X ⟶ Y) : totalMorphismProperty C f ↔ IsTotal f := Iff.rfl

instance instIsMultiplicativeTotalMorphismProperty (C : Type u) [Category.{v} C]
    [RestrictionCategory C] : (totalMorphismProperty C).IsMultiplicative where
  id_mem X := IsTotal.id X
  comp_mem _ _ hf hg := IsTotal.comp hf hg

/-- Wrapper around `WideSubcategory (totalMorphismProperty C)` representing `Total(C)`. -/
@[ext]
structure TotalSubcat (C : Type u) [Category.{v} C] [RestrictionCategory C] : Type u where
  /-- Underlying object in `WideSubcategory (totalMorphismProperty C)`. -/
  toWide : WideSubcategory (totalMorphismProperty C)

namespace TotalSubcat

section Basic

variable {C : Type u} [Category.{v} C] [RestrictionCategory C]

/-- Construct an object of `TotalSubcat C` from an object of `C`. -/
@[expose] def of (X : C) : TotalSubcat C := ⟨⟨X⟩⟩

/-- Underlying object in `C`. -/
@[expose] def obj (X : TotalSubcat C) : C := X.toWide.obj

@[simp, grind =] theorem of_obj (X : C) : (of X).obj = X := rfl

@[simp, grind =] theorem of_obj_eq (X : TotalSubcat C) : of X.obj = X := rfl

/-- Morphism in `TotalSubcat C`: a total morphism between underlying objects. -/
@[ext]
structure Hom (X Y : TotalSubcat C) : Type v where
  /-- Underlying total morphism in `C`. -/
  hom : X.obj ⟶ Y.obj
  isTotal : IsTotal hom

instance instCategory : Category.{v} (TotalSubcat C) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, IsTotal.id X.obj⟩
  comp f g := ⟨f.hom ≫ g.hom, IsTotal.comp f.isTotal g.isTotal⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

@[simp, grind =] theorem id_hom (X : TotalSubcat C) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := by rfl

@[simp, grind =] theorem comp_hom {X Y Z : TotalSubcat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl

end Basic

/-- Canonical faithful inclusion functor `TotalSubcat C ⥤ C`. -/
@[expose]
def inclusion (C : Type u) [Category.{v} C] [RestrictionCategory C] : TotalSubcat C ⥤ C where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =]
theorem inclusion_obj {C : Type u} [Category.{v} C] [RestrictionCategory C]
    (X : TotalSubcat C) : (inclusion C).obj X = X.obj := rfl

@[simp, grind =]
theorem inclusion_map {C : Type u} [Category.{v} C] [RestrictionCategory C]
    {X Y : TotalSubcat C} (f : X ⟶ Y) : (inclusion C).map f = f.hom := rfl

instance instFaithfulInclusion {C : Type u} [Category.{v} C] [RestrictionCategory C] :
    (inclusion C).Faithful where
  map_injective h := Hom.ext h

/-- Equivalence identifying `TotalSubcat C` with `WideSubcategory (totalMorphismProperty C)`. -/
def equivWideSubcategory (C : Type u) [Category.{v} C] [RestrictionCategory C] :
    TotalSubcat C ≌ WideSubcategory (totalMorphismProperty C) where
  functor :=
    { obj := TotalSubcat.toWide, map := fun f ↦ ⟨f.hom, f.isTotal⟩,
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := TotalSubcat.mk, map := fun f ↦ ⟨f.hom, f.property⟩,
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by apply Hom.ext; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by apply WideSubcategory.hom_ext; simp)

end TotalSubcat

/-- A cartesian restriction category (Cockett–Lack) has a restriction terminal object and
restriction binary products with total projections and partial pairing `⟨f, g⟩` satisfying
`⟨f, g⟩ ≫ fst = res g ≫ f` and `⟨f, g⟩ ≫ snd = res f ≫ g`. -/
class CartesianRestrictionCategory (C : Type u) [Category.{v} C]
    [RestrictionCategory C] : Type (max u v) where
  /-- Restriction terminal object. -/
  rOne : C
  /-- Canonical total morphism into the restriction terminal object `rOne`. -/
  rToOne : ∀ X : C, X ⟶ rOne
  isTotal_rToOne : ∀ X : C, IsTotal (rToOne X)
  rToOne_unique : ∀ {X : C} (f : X ⟶ rOne), f = RestrictionCategory.res f ≫ rToOne X
  /-- Restriction binary product of two objects. -/
  rProd : C → C → C
  /-- First projection out of the restriction binary product. -/
  rFst : ∀ X Y : C, rProd X Y ⟶ X
  /-- Second projection out of the restriction binary product. -/
  rSnd : ∀ X Y : C, rProd X Y ⟶ Y
  isTotal_rFst : ∀ X Y : C, IsTotal (rFst X Y)
  isTotal_rSnd : ∀ X Y : C, IsTotal (rSnd X Y)
  /-- Partial pairing morphism `⟨f, g⟩ : Z ⟶ rProd X Y`. -/
  rPair : ∀ {Z X Y : C}, (Z ⟶ X) → (Z ⟶ Y) → (Z ⟶ rProd X Y)
  rPair_fst : ∀ {Z X Y : C} (f : Z ⟶ X) (g : Z ⟶ Y),
    rPair f g ≫ rFst X Y = RestrictionCategory.res g ≫ f
  rPair_snd : ∀ {Z X Y : C} (f : Z ⟶ X) (g : Z ⟶ Y),
    rPair f g ≫ rSnd X Y = RestrictionCategory.res f ≫ g
  rPair_unique : ∀ {Z X Y : C} {f : Z ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ rProd X Y},
    h ≫ rFst X Y = RestrictionCategory.res g ≫ f →
    h ≫ rSnd X Y = RestrictionCategory.res f ≫ g →
    h = rPair f g

/-- The restriction of a pairing `⟨f, g⟩` equals `res f ≫ res g`. -/
@[simp, grind =]
theorem res_rPair {C : Type u} [Category.{v} C] [RestrictionCategory C]
    [CartesianRestrictionCategory C] {Z X Y : C} (f : Z ⟶ X) (g : Z ⟶ Y) :
    RestrictionCategory.res (CartesianRestrictionCategory.rPair f g) =
      RestrictionCategory.res f ≫ RestrictionCategory.res g := by
  rw [← IsTotal.res_comp_of_right _ (CartesianRestrictionCategory.isTotal_rFst X Y),
    CartesianRestrictionCategory.rPair_fst, res_res_comp, res_comp_res]

theorem isTotal_rPair {C : Type u} [Category.{v} C] [RestrictionCategory C]
    [CartesianRestrictionCategory C] {Z X Y : C} {f : Z ⟶ X} {g : Z ⟶ Y}
    (hf : IsTotal f) (hg : IsTotal g) :
    IsTotal (CartesianRestrictionCategory.rPair f g) := by
  rw [isTotal_iff, res_rPair, (isTotal_iff f).mp hf, (isTotal_iff g).mp hg, Category.id_comp]

/-- Chosen terminal limit cone in `TotalSubcat C` for any cartesian restriction category `C`. -/
def totalSubcatTerminalCone (C : Type u) [Category.{v} C] [RestrictionCategory C]
    [CartesianRestrictionCategory C] : Limits.LimitCone (Functor.empty.{0} (TotalSubcat C)) where
  cone := Limits.asEmptyCone (TotalSubcat.of CartesianRestrictionCategory.rOne)
  isLimit := Limits.IsTerminal.ofUniqueHom
    (fun X ↦ ⟨CartesianRestrictionCategory.rToOne X.obj,
      CartesianRestrictionCategory.isTotal_rToOne X.obj⟩)
    (fun X m ↦ TotalSubcat.Hom.ext <| by
      let m' : X.obj ⟶ CartesianRestrictionCategory.rOne := m.hom
      change m' = CartesianRestrictionCategory.rToOne X.obj
      rw [CartesianRestrictionCategory.rToOne_unique m', (isTotal_iff m').mp m.isTotal,
        Category.id_comp])

/-- Chosen binary product limit cone in `TotalSubcat C` for any cartesian restriction category. -/
def totalSubcatBinaryProductCone (C : Type u) [Category.{v} C] [RestrictionCategory C]
    [CartesianRestrictionCategory C] (X Y : TotalSubcat C) :
    Limits.LimitCone (Limits.pair X Y) where
  cone := Limits.BinaryFan.mk
    (P := TotalSubcat.of (CartesianRestrictionCategory.rProd X.obj Y.obj))
    ⟨CartesianRestrictionCategory.rFst X.obj Y.obj,
      CartesianRestrictionCategory.isTotal_rFst X.obj Y.obj⟩
    ⟨CartesianRestrictionCategory.rSnd X.obj Y.obj,
      CartesianRestrictionCategory.isTotal_rSnd X.obj Y.obj⟩
  isLimit := Limits.BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ ⟨CartesianRestrictionCategory.rPair f.hom g.hom,
      isTotal_rPair f.isTotal g.isTotal⟩)
    (fun {T} f g ↦ TotalSubcat.Hom.ext <| by
      change CartesianRestrictionCategory.rPair f.hom g.hom ≫
          CartesianRestrictionCategory.rFst X.obj Y.obj = f.hom
      rw [CartesianRestrictionCategory.rPair_fst, (isTotal_iff g.hom).mp g.isTotal,
        Category.id_comp])
    (fun {T} f g ↦ TotalSubcat.Hom.ext <| by
      change CartesianRestrictionCategory.rPair f.hom g.hom ≫
          CartesianRestrictionCategory.rSnd X.obj Y.obj = g.hom
      rw [CartesianRestrictionCategory.rPair_snd, (isTotal_iff f.hom).mp f.isTotal,
        Category.id_comp])
    (fun {T} f g m hm1 hm2 ↦ TotalSubcat.Hom.ext <|
      CartesianRestrictionCategory.rPair_unique
        (by rw [(isTotal_iff g.hom).mp g.isTotal, Category.id_comp]
            exact congrArg TotalSubcat.Hom.hom hm1)
        (by rw [(isTotal_iff f.hom).mp f.isTotal, Category.id_comp]
            exact congrArg TotalSubcat.Hom.hom hm2))

/-- For any cartesian restriction category `C`, `TotalSubcat C` is a cartesian monoidal category. -/
instance instCartesianMonoidalCategoryTotalSubcat {C : Type u} [Category.{v} C]
    [RestrictionCategory C] [CartesianRestrictionCategory C] :
    CartesianMonoidalCategory (TotalSubcat C) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    (totalSubcatTerminalCone C) (totalSubcatBinaryProductCone C)

/-- `PartialFun.{u}` is a cartesian restriction category via `PUnit` and `PFun.prodLift`. -/
instance cartesianRestrictionCategoryPartialFun :
    CartesianRestrictionCategory PartialFun.{u} where
  rOne := PartialFun.of PUnit.{u + 1}
  rToOne X := pfunToPartialFun (PFun.lift (fun _ : partialFunCarrier X ↦ PUnit.unit))
  isTotal_rToOne X := (isTotal_partialFun_iff _).mpr fun _ ↦ trivial
  rToOne_unique {X} f := by
    let pf : PFun (partialFunCarrier X) PUnit.{u + 1} := partialFunToPFun f
    change pfunToPartialFun pf =
      pfunToPartialFun ((PFun.lift (fun _ : partialFunCarrier X ↦ PUnit.unit)).comp (pfunDomId pf))
    apply congrArg pfunToPartialFun; apply PFun.ext; intro x u; cases u
    rw [mem_res_comp_pfun_iff]
    exact ⟨fun hf ↦ ⟨(PFun.mem_dom pf x).mpr ⟨PUnit.unit, hf⟩, Part.mem_some PUnit.unit⟩,
      fun ⟨hdom, _⟩ ↦ by rcases (PFun.mem_dom pf x).mp hdom with ⟨u', hu'⟩; cases u'; exact hu'⟩
  rProd X Y := PartialFun.of (Prod (partialFunCarrier X) (partialFunCarrier Y))
  rFst X Y :=
    pfunToPartialFun (PFun.lift (Prod.fst : Prod (partialFunCarrier X) (partialFunCarrier Y) → _))
  rSnd X Y :=
    pfunToPartialFun (PFun.lift (Prod.snd : Prod (partialFunCarrier X) (partialFunCarrier Y) → _))
  isTotal_rFst X Y := (isTotal_partialFun_iff _).mpr fun _ ↦ trivial
  isTotal_rSnd X Y := (isTotal_partialFun_iff _).mpr fun _ ↦ trivial
  rPair {Z X Y} f g :=
    pfunToPartialFun (PFun.prodLift (partialFunToPFun f) (partialFunToPFun g))
  rPair_fst {Z X Y} f g := by
    let pf : PFun (partialFunCarrier Z) (partialFunCarrier X) := partialFunToPFun f
    let pg : PFun (partialFunCarrier Z) (partialFunCarrier Y) := partialFunToPFun g
    change pfunToPartialFun ((PFun.lift Prod.fst).comp (PFun.prodLift pf pg)) =
      pfunToPartialFun (pf.comp (pfunDomId pg))
    apply congrArg pfunToPartialFun; apply PFun.ext; intro z x
    rw [mem_res_comp_pfun_iff, mem_pfun_comp_iff]
    refine ⟨fun ⟨⟨x', y'⟩, hmem, hfst⟩ ↦ ?_, fun ⟨hdomg, hxf⟩ ↦ ?_⟩
    · rw [PFun.mem_prodLift] at hmem
      rw [PFun.coe_val, Part.mem_some_iff] at hfst; dsimp at hfst; subst hfst
      exact ⟨(PFun.mem_dom pg z).mpr ⟨y', hmem.2⟩, hmem.1⟩
    · rcases (PFun.mem_dom pg z).mp hdomg with ⟨y, hyg⟩
      exact ⟨(x, y), PFun.mem_prodLift.mpr ⟨hxf, hyg⟩, by rw [PFun.coe_val]; exact Part.mem_some x⟩
  rPair_snd {Z X Y} f g := by
    let pf : PFun (partialFunCarrier Z) (partialFunCarrier X) := partialFunToPFun f
    let pg : PFun (partialFunCarrier Z) (partialFunCarrier Y) := partialFunToPFun g
    change pfunToPartialFun ((PFun.lift Prod.snd).comp (PFun.prodLift pf pg)) =
      pfunToPartialFun (pg.comp (pfunDomId pf))
    apply congrArg pfunToPartialFun; apply PFun.ext; intro z y
    rw [mem_res_comp_pfun_iff, mem_pfun_comp_iff]
    refine ⟨fun ⟨⟨x', y'⟩, hmem, hsnd⟩ ↦ ?_, fun ⟨hdomf, hyg⟩ ↦ ?_⟩
    · rw [PFun.mem_prodLift] at hmem
      rw [PFun.coe_val, Part.mem_some_iff] at hsnd; dsimp at hsnd; subst hsnd
      exact ⟨(PFun.mem_dom pf z).mpr ⟨x', hmem.1⟩, hmem.2⟩
    · rcases (PFun.mem_dom pf z).mp hdomf with ⟨x, hxf⟩
      exact ⟨(x, y), PFun.mem_prodLift.mpr ⟨hxf, hyg⟩, by rw [PFun.coe_val]; exact Part.mem_some y⟩
  rPair_unique {Z X Y f g h} h1 h2 := by
    let pf : PFun (partialFunCarrier Z) (partialFunCarrier X) := partialFunToPFun f
    let pg : PFun (partialFunCarrier Z) (partialFunCarrier Y) := partialFunToPFun g
    let ph : PFun (partialFunCarrier Z) (Prod (partialFunCarrier X) (partialFunCarrier Y)) :=
      partialFunToPFun h
    have h1' : (PFun.lift Prod.fst).comp ph = pf.comp (pfunDomId pg) :=
      congrArg partialFunToPFun h1
    have h2' : (PFun.lift Prod.snd).comp ph = pg.comp (pfunDomId pf) :=
      congrArg partialFunToPFun h2
    change pfunToPartialFun ph = pfunToPartialFun (PFun.prodLift pf pg)
    apply congrArg pfunToPartialFun; apply PFun.ext; intro z ⟨x, y⟩; rw [PFun.mem_prodLift]
    refine ⟨fun hxy ↦ ⟨?_, ?_⟩, fun ⟨hxf, hyg⟩ ↦ ?_⟩
    · exact ((mem_res_comp_pfun_iff pg pf z x).mp
        (h1' ▸ (mem_pfun_comp_iff _ _ z x).mpr
          ⟨(x, y), hxy, by rw [PFun.coe_val]; exact Part.mem_some x⟩)).2
    · exact ((mem_res_comp_pfun_iff pf pg z y).mp
        (h2' ▸ (mem_pfun_comp_iff _ _ z y).mpr
          ⟨(x, y), hxy, by rw [PFun.coe_val]; exact Part.mem_some y⟩)).2
    · rcases (mem_pfun_comp_iff _ _ z x).mp
        (h1'.symm ▸ (mem_res_comp_pfun_iff pg pf z x).mpr ⟨(PFun.mem_dom pg z).mpr ⟨y, hyg⟩, hxf⟩)
        with ⟨p, hp, hpx⟩
      rcases (mem_pfun_comp_iff _ _ z y).mp
        (h2'.symm ▸ (mem_res_comp_pfun_iff pf pg z y).mpr ⟨(PFun.mem_dom pf z).mpr ⟨x, hxf⟩, hyg⟩)
        with ⟨q, hq, hqy⟩
      rw [PFun.coe_val, Part.mem_some_iff] at hpx hqy
      have hpq : p = q := Part.mem_unique hp hq; subst hpq
      have hp_eq : p = (x, y) := Prod.ext hpx.symm hqy.symm
      exact hp_eq ▸ hp

/-- Functor extracting the underlying total function from a morphism in `TotalSubcat PartialFun`. -/
def totalPartialFunToType : TotalSubcat PartialFun.{u} ⥤ Type u where
  obj X := partialFunCarrier X.obj
  map {X Y} f := TypeCat.ofHom fun x : partialFunCarrier X.obj ↦
    (partialFunToPFun f.hom x).get ((isTotal_partialFun_iff f.hom).mp f.isTotal x)
  map_id X := by ext x; rfl
  map_comp {X Y Z} f g := by
    ext x
    let pf : PFun (partialFunCarrier X.obj) (partialFunCarrier Y.obj) := partialFunToPFun f.hom
    let pg : PFun (partialFunCarrier Y.obj) (partialFunCarrier Z.obj) := partialFunToPFun g.hom
    have hfx : (pf x).get ((isTotal_partialFun_iff f.hom).mp f.isTotal x) ∈ pf x := Part.get_mem _
    have hgx : (pg ((pf x).get ((isTotal_partialFun_iff f.hom).mp f.isTotal x))).get
        ((isTotal_partialFun_iff g.hom).mp g.isTotal _) ∈ pg ((pf x).get _) := Part.get_mem _
    have hfg : (pg.comp pf x).get ((isTotal_partialFun_iff (f ≫ g).hom).mp (f ≫ g).isTotal x) ∈
        pg.comp pf x := Part.get_mem _
    exact Part.mem_unique hfg ((mem_pfun_comp_iff pf pg x _).mpr ⟨_, hfx, hgx⟩)

/-- Functor embedding `Type u` into `TotalSubcat PartialFun.{u}` via `typeToPartialFun`. -/
def typeToTotalPartialFun : Type u ⥤ TotalSubcat PartialFun.{u} where
  obj α := TotalSubcat.of (PartialFun.of α)
  map f := ⟨typeToPartialFun.map f, isTotal_typeToPartialFun_map f⟩
  map_id α := TotalSubcat.Hom.ext (typeToPartialFun.map_id α)
  map_comp f g := TotalSubcat.Hom.ext (typeToPartialFun.map_comp f g)

/-- Equivalence of categories `TotalSubcat PartialFun.{u} ≌ Type u`. -/
def totalPartialFunEquivType : TotalSubcat PartialFun.{u} ≌ Type u where
  functor := totalPartialFunToType
  inverse := typeToTotalPartialFun
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun {X Y} f ↦ by
    apply TotalSubcat.Hom.ext
    let pf : PFun (partialFunCarrier X.obj) (partialFunCarrier Y.obj) := partialFunToPFun f.hom
    change pfunToPartialFun ((PFun.id _).comp pf) = pfunToPartialFun
      ((PFun.lift fun a : partialFunCarrier X.obj ↦
        (pf a).get ((isTotal_partialFun_iff f.hom).mp f.isTotal a)).comp (PFun.id _))
    rw [PFun.id_comp, PFun.comp_id]
    apply congrArg pfunToPartialFun; apply PFun.ext; intro x y
    rw [PFun.coe_val, Part.mem_some_iff]
    exact ⟨fun hy ↦ (Part.mem_unique (Part.get_mem _) hy).symm, fun hy ↦ hy ▸ Part.get_mem _⟩)
  counitIso := NatIso.ofComponents (fun α ↦ Iso.refl α) (fun _ ↦ by ext x; rfl)
  functor_unitIso_comp _ := by ext x; rfl

/-- Both directions of `TotalSubcat PartialFun.{u} ≌ Type u` preserve finite products. -/
theorem totalPartialFunEquivType_preservesFiniteProducts :
    Limits.PreservesFiniteProducts totalPartialFunEquivType.{u}.functor ∧
    Limits.PreservesFiniteProducts totalPartialFunEquivType.{u}.inverse := by
  have : totalPartialFunEquivType.{u}.functor.IsEquivalence :=
    totalPartialFunEquivType.{u}.isEquivalence_functor
  have : totalPartialFunEquivType.{u}.inverse.IsEquivalence :=
    totalPartialFunEquivType.{u}.isEquivalence_inverse
  exact ⟨inferInstance, inferInstance⟩

/-- Packaged theorem for the total subcategory of a restriction category:
1. `totalMorphismProperty C` is multiplicative.
2. For any `CartesianRestrictionCategory C`, `TotalSubcat C` is a `CartesianMonoidalCategory`.
3. `TotalSubcat PartialFun.{w} ≌ Type w` with both functors preserving finite products. -/
theorem totalMaps_restrictionFixed_subcategory {C : Type u} [Category.{v} C]
    [RestrictionCategory C] [CartesianRestrictionCategory C] :
    (totalMorphismProperty C).IsMultiplicative ∧
    Nonempty (CartesianMonoidalCategory (TotalSubcat C)) ∧
    (∃ e : TotalSubcat PartialFun.{w} ≌ Type w,
      Limits.PreservesFiniteProducts e.functor ∧ Limits.PreservesFiniteProducts e.inverse) :=
  ⟨inferInstance, ⟨inferInstance⟩,
   ⟨totalPartialFunEquivType.{w}, totalPartialFunEquivType_preservesFiniteProducts.{w}⟩⟩

end TotalAndCartesian

end PaperLib.Data.PointedRestrictionStore
