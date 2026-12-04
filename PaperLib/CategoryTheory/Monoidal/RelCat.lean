/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Symmetric Monoidal, Power-Set Kleisli, and Compact Self-Dual Structure of `RelCat`

The category `CategoryTheory.RelCat.{u}` of types in `Type u` and binary relations `SetRel X Y`
carries a canonical symmetric monoidal structure given on objects by the Cartesian product `X × Y`
with unit `PUnit.{u + 1}` and on morphisms by coordinatewise conjunction of relations. Unlike the
Cartesian monoidal structure on `Type u`, this symmetric monoidal product on `RelCat.{u}` is *not*
categorical finite products: the tensor unit `𝟙_ RelCat.{u}` has two distinct endomorphisms
(corresponding to `Bool` under `&&`), and the graph of the set-theoretic diagonal `x ↦ (x, x)` is
not natural with respect to general relations. Instead, `RelCat.{u}` is canonically equivalent on
hom-sets to the Kleisli category of the covariant power-set monad
(`(X ⟶ Y) ≃ (asType X → Set (asType Y))`) and is compact self-dual (`RigidCategory RelCat.{u}`
with `Xᘁ = X = ᘁX`), with relational converse serving as both left and right adjoint mate.

All results are proved under standard Lean axioms.

## Main definitions

* `RelCat.asType`, `RelCat.ofType`: explicit bridges between `RelCat.{u}` and `Type u` avoiding
  transparency overrides.
* `RelCat.emptyHom`, `RelCat.topHom`, `RelCat.converseHom`, `RelCat.prodHom`: empty, total,
  converse, and coordinatewise product relation morphisms in `RelCat.{u}`.
* `RelCat.instMonoidalCategoryStruct`, `RelCat.instMonoidalCategory`, `RelCat.instBraidedCategory`,
  `RelCat.instSymmetricCategory`: scoped Cartesian-product symmetric monoidal structure on
  `RelCat.{u}` (activated via `open scoped CategoryTheory.RelCat`).
* `RelCat.graphFunctorUnitIso`, `RelCat.graphFunctorTensorIso`, `RelCat.graphFunctorCoreMonoidal`,
  `RelCat.instLaxMonoidalGraphFunctor`, `RelCat.instOplaxMonoidalGraphFunctor`,
  `RelCat.instMonoidalGraphFunctor`, `RelCat.instLaxBraidedGraphFunctor`,
  `RelCat.instBraidedGraphFunctor`: scoped strong braided monoidal structure on
  `RelCat.graphFunctor : Type u ⥤ RelCat.{u}`.
* `RelCat.homEquivSetMap`: power-set Kleisli bijection `(X ⟶ Y) ≃ (asType X → Set (asType Y))`.
* `RelCat.unitEndEquivBool`: canonical equivalence `End (𝟙_ RelCat.{u}) ≃ Bool`.
* `RelCat.selfCoevaluation`, `RelCat.selfEvaluation`, `RelCat.selfExactPairing`,
  `RelCat.instRightRigidCategory`, `RelCat.instLeftRigidCategory`, `RelCat.instRigidCategory`:
  canonical diagonal self-duality on `RelCat.{u}`.

## Main results

* `RelCat.hom_ext`, `RelCat.mem_tensorHom_rel`, `RelCat.mem_whiskerLeft_rel`,
  `RelCat.mem_whiskerRight_rel`, `RelCat.mem_associator_hom_rel`, `RelCat.mem_associator_inv_rel`,
  `RelCat.mem_leftUnitor_hom_rel`, `RelCat.mem_leftUnitor_inv_rel`,
  `RelCat.mem_rightUnitor_hom_rel`, `RelCat.mem_rightUnitor_inv_rel`,
  `RelCat.mem_braiding_hom_rel`, `RelCat.mem_braiding_inv_rel`: relational extensionality and
  `@ [scoped simp, scoped grind =]` membership characterizations of monoidal structure maps.
* `RelCat.homEquivSetMap_id`, `RelCat.homEquivSetMap_comp`, `RelCat.homEquivSetMap_tensorHom`:
  Kleisli calculus identifying identity with singletons, composition with indexed union, and
  tensor product with `×ˢ`.
* `RelCat.unitEndEquivBool_one`, `RelCat.unitEndEquivBool_id`, `RelCat.unitEndEquivBool_emptyHom`,
  `RelCat.unitEndEquivBool_mul`, `RelCat.unitEndEquivBool_comp`: monoid isomorphism intertwining
  `1` / `𝟙` with `true`, `emptyHom` with `false`, and `*` / `≫` with `&&`.
* `RelCat.rightAdjointMate_eq_converseHom`, `RelCat.leftAdjointMate_eq_converseHom`: identification
  of left and right adjoint mates with `converseHom`.
* `RelCat.natCard_end_tensorUnit`, `RelCat.natCard_end_tensorUnit_type`,
  `RelCat.natCard_end_tensorUnit_ne_type`, `RelCat.isEmpty_isTerminal_tensorUnit`,
  `RelCat.topHom_comp_diag_bool_ne`, `RelCat.not_forall_comp_diag_bool`: separation witnesses
  contrasting `RelCat` with `Type`.

## References

* Peter J. Freyd and Andre Scedrov, *Categories, Allegories*, North-Holland (1990),
  doi:10.1016/s0924-6509(08)x7003-5.
* Saunders Mac Lane, *Categories for the Working Mathematician*, Springer (1971),
  doi:10.1007/978-1-4612-9839-7.
* André Joyal, Ross Street, and Dominic Verity, *Traced monoidal categories*, Mathematical
  Proceedings of the Cambridge Philosophical Society (1996), doi:10.1017/s0305004100074338.
* Peter Selinger, *A Survey of Graphical Languages for Monoidal Categories*, New Structures for
  Physics, Springer (2010), doi:10.1007/978-3-642-12821-9_4.
-/

public section

universe u v

namespace CategoryTheory

open MonoidalCategory

namespace RelCat

/-! ### 1. Type-conversion helpers and basic relational morphisms -/

/-- Interpret an object of `RelCat.{u}` as its underlying type in `Type u`. Defined as an exposed
semireducible `def` so `Set (asType X)` and equalities in `asType X` satisfy `Type u` sort checks
at reducible/implicit transparency while remaining definitionally equal to `X` in the kernel. -/
@[expose] def asType (X : RelCat.{u}) : Type u := X

/-- Interpret a type in `Type u` as an object of `RelCat.{u}`. -/
@[expose] def ofType (α : Type u) : RelCat.{u} := α

/-- Extensionality of morphisms in `RelCat.{u}` directly in terms of pair membership on underlying
types. -/
theorem hom_ext {X Y : RelCat.{u}} {f g : X ⟶ Y}
    (h : ∀ (x : asType X) (y : asType Y), (x, y) ∈ f.rel ↔ (x, y) ∈ g.rel) : f = g :=
  Hom.ext _ _ (Set.ext fun pq ↦ h pq.1 pq.2)

@[scoped simp, scoped grind =] theorem mem_rel_id {X : RelCat.{u}} (x y : asType X) :
    (x, y) ∈ (SetRel.id : SetRel X X) ↔ x = y := SetRel.mem_id

@[scoped simp, scoped grind =] theorem mem_rel_comp {X Y Z : RelCat.{u}}
    (r : SetRel X Y) (s : SetRel Y Z) (x : asType X) (z : asType Z) :
    (x, z) ∈ r.comp s ↔ ∃ y : asType Y, (x, y) ∈ r ∧ (y, z) ∈ s := SetRel.mem_comp

@[scoped simp, scoped grind =] theorem mem_rel_empty {X Y : RelCat.{u}} (x : asType X)
    (y : asType Y) : (x, y) ∈ (∅ : SetRel X Y) ↔ False := Iff.rfl

@[scoped simp, scoped grind =] theorem mem_rel_univ {X Y : RelCat.{u}} (x : asType X)
    (y : asType Y) : (x, y) ∈ (Set.univ : SetRel X Y) ↔ True := Iff.rfl

/-- The empty binary relation as a morphism `X ⟶ Y` in `RelCat.{u}`. -/
@[expose] def emptyHom (X Y : RelCat.{u}) : X ⟶ Y := .ofRel ∅

/-- Explicit constructor formula for `emptyHom`. -/
theorem emptyHom_def (X Y : RelCat.{u}) : emptyHom X Y = .ofRel ∅ := rfl

@[simp, grind =] theorem emptyHom_rel (X Y : RelCat.{u}) : (emptyHom X Y).rel = ∅ := rfl

@[simp] theorem emptyHom_comp {X Y Z : RelCat.{u}} (f : Y ⟶ Z) :
    emptyHom X Y ≫ f = emptyHom X Z :=
  Hom.ext _ _ (SetRel.empty_comp f.rel)

@[simp] theorem comp_emptyHom {X Y Z : RelCat.{u}} (f : X ⟶ Y) :
    f ≫ emptyHom Y Z = emptyHom X Z :=
  Hom.ext _ _ (SetRel.comp_empty f.rel)

/-- The total (universal) binary relation as a morphism `X ⟶ Y` in `RelCat.{u}`. -/
@[expose] def topHom (X Y : RelCat.{u}) : X ⟶ Y := .ofRel Set.univ

/-- Explicit constructor formula for `topHom`. -/
theorem topHom_def (X Y : RelCat.{u}) : topHom X Y = .ofRel Set.univ := rfl

@[simp, grind =] theorem topHom_rel (X Y : RelCat.{u}) : (topHom X Y).rel = Set.univ := rfl

/-- The converse (transpose) of a morphism `f : X ⟶ Y` in `RelCat.{u}`, obtained by swapping the
components of pairs in `f.rel`. -/
@[expose] def converseHom {X Y : RelCat.{u}} (f : X ⟶ Y) : Y ⟶ X := .ofRel f.rel.inv

/-- Explicit constructor formula for `converseHom`. -/
theorem converseHom_def {X Y : RelCat.{u}} (f : X ⟶ Y) :
    converseHom f = .ofRel f.rel.inv := rfl

@[simp, grind =] theorem mem_converseHom_rel {X Y : RelCat.{u}} (f : X ⟶ Y)
    (y : asType Y) (x : asType X) :
    (y, x) ∈ (converseHom f).rel ↔ (x, y) ∈ f.rel := Iff.rfl

@[simp] theorem converseHom_converseHom {X Y : RelCat.{u}} (f : X ⟶ Y) :
    converseHom (converseHom f) = f :=
  Hom.ext _ _ f.rel.inv_inv

@[simp] theorem converseHom_id (X : RelCat.{u}) : converseHom (𝟙 X) = 𝟙 X :=
  hom_ext fun _ _ ↦ eq_comm

@[simp] theorem converseHom_comp {X Y Z : RelCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    converseHom (f ≫ g) = converseHom g ≫ converseHom f :=
  Hom.ext _ _ (SetRel.inv_comp f.rel g.rel)

@[simp] theorem converseHom_emptyHom (X Y : RelCat.{u}) :
    converseHom (emptyHom X Y) = emptyHom Y X := rfl

/-! ### 2. Symmetric monoidal category structure on `RelCat.{u}` -/

/-- Coordinatewise conjunction of morphisms `f : X₁ ⟶ Y₁` and `g : X₂ ⟶ Y₂` in `RelCat.{u}`. -/
@[expose] def prodHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    ofType (asType X₁ × asType X₂) ⟶ ofType (asType Y₁ × asType Y₂) :=
  .ofRel {pq | (pq.1.1, pq.2.1) ∈ f.rel ∧ (pq.1.2, pq.2.2) ∈ g.rel}

/-- Monoidal structural data on `RelCat.{u}`: tensor product is `X × Y` on objects, `PUnit.{u + 1}`
is the tensor unit, `tensorHom f g` relates pairs coordinatewise, and the associator and unitors
are the images under `RelCat.graphFunctor` of `Equiv.prodAssoc`, `Equiv.punitProd`, and
`Equiv.prodPUnit`. -/
scoped instance instMonoidalCategoryStruct : MonoidalCategoryStruct RelCat.{u} where
  tensorObj X Y := ofType (asType X × asType Y)
  whiskerLeft X {_ _} f := prodHom (𝟙 X) f
  whiskerRight {_ _} f Y := prodHom f (𝟙 Y)
  tensorHom f g := prodHom f g
  tensorUnit := ofType PUnit.{u + 1}
  associator X Y Z := graphFunctor.mapIso (Equiv.prodAssoc (asType X) (asType Y) (asType Z)).toIso
  leftUnitor X := graphFunctor.mapIso (Equiv.punitProd (asType X)).toIso
  rightUnitor X := graphFunctor.mapIso (Equiv.prodPUnit (asType X)).toIso

/-- The underlying type of `X ⊗ Y` in `RelCat.{u}` is `X × Y`. -/
theorem tensorObj_def (X Y : RelCat.{u}) : asType (X ⊗ Y) = (asType X × asType Y) := rfl

/-- The underlying type of `𝟙_ RelCat.{u}` is `PUnit.{u + 1}`. -/
theorem tensorUnit_def : asType (𝟙_ RelCat.{u}) = PUnit.{u + 1} := rfl

/-- Explicit formula for the underlying relation of `f ⊗ₘ g` in `RelCat.{u}`. -/
theorem tensorHom_rel {X₁ Y₁ X₂ Y₂ : RelCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).rel = {pq | (pq.1.1, pq.2.1) ∈ f.rel ∧ (pq.1.2, pq.2.2) ∈ g.rel} := rfl

/-- Explicit formula for the underlying relation of `X ◁ f` in `RelCat.{u}`. -/
theorem whiskerLeft_rel (X : RelCat.{u}) {Y₁ Y₂ : RelCat.{u}} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).rel = {pq | pq.1.1 = pq.2.1 ∧ (pq.1.2, pq.2.2) ∈ f.rel} := rfl

/-- Explicit formula for the underlying relation of `f ▷ Y` in `RelCat.{u}`. -/
theorem whiskerRight_rel {X₁ X₂ : RelCat.{u}} (f : X₁ ⟶ X₂) (Y : RelCat.{u}) :
    (f ▷ Y).rel = {pq | (pq.1.1, pq.2.1) ∈ f.rel ∧ pq.1.2 = pq.2.2} := rfl

/-- Explicit formula for the associator isomorphism in `RelCat.{u}` via `graphFunctor`. -/
theorem associator_def (X Y Z : RelCat.{u}) :
    α_ X Y Z = graphFunctor.mapIso (Equiv.prodAssoc (asType X) (asType Y) (asType Z)).toIso := rfl

/-- Explicit formula for the left unitor isomorphism in `RelCat.{u}` via `graphFunctor`. -/
theorem leftUnitor_def (X : RelCat.{u}) :
    λ_ X = graphFunctor.mapIso (Equiv.punitProd (asType X)).toIso := rfl

/-- Explicit formula for the right unitor isomorphism in `RelCat.{u}` via `graphFunctor`. -/
theorem rightUnitor_def (X : RelCat.{u}) :
    ρ_ X = graphFunctor.mapIso (Equiv.prodPUnit (asType X)).toIso := rfl

@[scoped simp, scoped grind =] theorem mem_tensorHom_rel {X₁ Y₁ X₂ Y₂ : RelCat.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (p : asType (X₁ ⊗ X₂)) (q : asType (Y₁ ⊗ Y₂)) :
    (p, q) ∈ (f ⊗ₘ g).rel ↔ (p.1, q.1) ∈ f.rel ∧ (p.2, q.2) ∈ g.rel := Iff.rfl

@[scoped simp, scoped grind =] theorem mem_whiskerLeft_rel (X : RelCat.{u})
    {Y₁ Y₂ : RelCat.{u}} (f : Y₁ ⟶ Y₂) (p : asType (X ⊗ Y₁)) (q : asType (X ⊗ Y₂)) :
    (p, q) ∈ (X ◁ f).rel ↔ p.1 = q.1 ∧ (p.2, q.2) ∈ f.rel := Iff.rfl

@[scoped simp, scoped grind =] theorem mem_whiskerRight_rel {X₁ X₂ : RelCat.{u}}
    (f : X₁ ⟶ X₂) (Y : RelCat.{u}) (p : asType (X₁ ⊗ Y)) (q : asType (X₂ ⊗ Y)) :
    (p, q) ∈ (f ▷ Y).rel ↔ (p.1, q.1) ∈ f.rel ∧ p.2 = q.2 := Iff.rfl

@[scoped simp, scoped grind =] theorem mem_associator_hom_rel (X Y Z : RelCat.{u})
    (p : asType ((X ⊗ Y) ⊗ Z)) (q : asType (X ⊗ (Y ⊗ Z))) :
    (p, q) ∈ (α_ X Y Z).hom.rel ↔ p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2 := by
  change (p.1.1, (p.1.2, p.2)) = q ↔ _
  exact Prod.ext_iff.trans (and_congr_right' Prod.ext_iff)

@[scoped simp, scoped grind =] theorem mem_associator_inv_rel (X Y Z : RelCat.{u})
    (p : asType (X ⊗ (Y ⊗ Z))) (q : asType ((X ⊗ Y) ⊗ Z)) :
    (p, q) ∈ (α_ X Y Z).inv.rel ↔ p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 := by
  change ((p.1, p.2.1), p.2.2) = q ↔ _
  exact (Prod.ext_iff.trans (and_congr_left' Prod.ext_iff)).trans and_assoc

@[scoped simp, scoped grind =] theorem mem_leftUnitor_hom_rel (X : RelCat.{u})
    (p : asType (𝟙_ RelCat.{u} ⊗ X)) (q : asType X) :
    (p, q) ∈ (λ_ X).hom.rel ↔ p.2 = q := Iff.rfl

@[scoped simp, scoped grind =] theorem mem_leftUnitor_inv_rel (X : RelCat.{u})
    (p : asType X) (q : asType (𝟙_ RelCat.{u} ⊗ X)) :
    (p, q) ∈ (λ_ X).inv.rel ↔ p = q.2 := by
  change (PUnit.unit, p) = q ↔ p = q.2
  exact Prod.ext_iff.trans (and_iff_right (Subsingleton.elim _ _))

@[scoped simp, scoped grind =] theorem mem_rightUnitor_hom_rel (X : RelCat.{u})
    (p : asType (X ⊗ 𝟙_ RelCat.{u})) (q : asType X) :
    (p, q) ∈ (ρ_ X).hom.rel ↔ p.1 = q := Iff.rfl

@[scoped simp, scoped grind =] theorem mem_rightUnitor_inv_rel (X : RelCat.{u})
    (p : asType X) (q : asType (X ⊗ 𝟙_ RelCat.{u})) :
    (p, q) ∈ (ρ_ X).inv.rel ↔ p = q.1 := by
  change (p, PUnit.unit) = q ↔ p = q.1
  exact Prod.ext_iff.trans (and_iff_left (Subsingleton.elim _ _))

/-- Cartesian-product monoidal category instance on `RelCat.{u}`. -/
scoped instance instMonoidalCategory : MonoidalCategory RelCat.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ hom_ext fun _ _ ↦ Prod.ext_iff.symm)
    (id_tensorHom := fun X {_ _} f ↦ rfl)
    (tensorHom_id := fun {_ _} f Y ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ hom_ext fun _ _ ↦
      ⟨fun ⟨r, ⟨hf₁, hf₂⟩, ⟨hg₁, hg₂⟩⟩ ↦ ⟨⟨r.1, hf₁, hg₁⟩, ⟨r.2, hf₂, hg₂⟩⟩,
        fun ⟨⟨y₁, hf₁, hg₁⟩, ⟨y₂, hf₂, hg₂⟩⟩ ↦ ⟨(y₁, y₂), ⟨hf₁, hf₂⟩, ⟨hg₁, hg₂⟩⟩⟩)
    (associator_naturality := fun f₁ f₂ f₃ ↦ hom_ext fun p q ↦ by
      simp only [Hom.rel_comp, mem_rel_comp, mem_tensorHom_rel, mem_associator_hom_rel]
      exact ⟨fun ⟨r, ⟨⟨h₁, h₂⟩, h₃⟩, hr₁, hr₂, hr₃⟩ ↦
          ⟨(p.1.1, (p.1.2, p.2)), ⟨rfl, rfl, rfl⟩, hr₁ ▸ h₁, hr₂ ▸ h₂, hr₃ ▸ h₃⟩,
        fun ⟨r, ⟨hr₁, hr₂, hr₃⟩, h₁, h₂, h₃⟩ ↦
          ⟨((q.1, q.2.1), q.2.2), ⟨⟨hr₁.symm ▸ h₁, hr₂.symm ▸ h₂⟩, hr₃.symm ▸ h₃⟩,
            rfl, rfl, rfl⟩⟩)
    (leftUnitor_naturality := fun f ↦ hom_ext fun p q ↦ by
      simp only [Hom.rel_comp, mem_rel_comp, mem_tensorHom_rel, Hom.rel_id, mem_rel_id,
        mem_leftUnitor_hom_rel]
      exact ⟨fun ⟨r, ⟨_, hf⟩, hr⟩ ↦ ⟨p.2, rfl, hr ▸ hf⟩,
        fun ⟨x, hx, hf⟩ ↦ ⟨(p.1, q), ⟨rfl, hx ▸ hf⟩, rfl⟩⟩)
    (rightUnitor_naturality := fun f ↦ hom_ext fun p q ↦ by
      simp only [Hom.rel_comp, mem_rel_comp, mem_tensorHom_rel, Hom.rel_id, mem_rel_id,
        mem_rightUnitor_hom_rel]
      exact ⟨fun ⟨r, ⟨hf, _⟩, hr⟩ ↦ ⟨p.1, rfl, hr ▸ hf⟩,
        fun ⟨x, hx, hf⟩ ↦ ⟨(q, p.2), ⟨hx ▸ hf, rfl⟩, rfl⟩⟩)
    (pentagon := fun W X Y Z ↦ hom_ext fun p q ↦ by
      simp only [Hom.rel_comp, mem_rel_comp, mem_tensorHom_rel, Hom.rel_id, mem_rel_id,
        mem_associator_hom_rel]
      constructor
      · rintro ⟨r, ⟨⟨hr₁, hr₂, hr₃⟩, hr₄⟩, s, ⟨hs₁, hs₂, hs₃⟩, hq₁, hq₂, hq₃, hq₄⟩
        exact ⟨(p.1.1, (p.1.2, p.2)), ⟨rfl, rfl, rfl⟩,
          hr₁.trans (hs₁.trans hq₁),
          hr₂.trans ((congrArg (·.1) hs₂).trans hq₂),
          Prod.ext (hr₃.trans ((congrArg (·.2) hs₂).trans hq₃)) (hr₄.trans (hs₃.trans hq₄))⟩
      · rintro ⟨r, ⟨hr₁, hr₂, hr₃⟩, hq₁, hq₂, hq₃⟩
        refine ⟨((p.1.1.1, (p.1.1.2, p.1.2)), p.2), ⟨⟨rfl, rfl, rfl⟩, rfl⟩,
          (p.1.1.1, ((p.1.1.2, p.1.2), p.2)), ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
        · exact (congrArg (·.1) hr₁).trans hq₁
        · exact (congrArg (·.2) hr₁).trans hq₂
        · exact hr₂.trans (congrArg (·.1) hq₃)
        · exact hr₃.trans (congrArg (·.2) hq₃))
    (triangle := fun X Y ↦ hom_ext fun p q ↦ by
      simp only [Hom.rel_comp, mem_rel_comp, mem_tensorHom_rel, Hom.rel_id, mem_rel_id,
        mem_associator_hom_rel, mem_leftUnitor_hom_rel, mem_rightUnitor_hom_rel]
      exact ⟨fun ⟨r, ⟨h₁, _, h₃⟩, h₄, h₅⟩ ↦ ⟨h₁.trans h₄, h₃.trans h₅⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨(p.1.1, (p.1.2, p.2)), ⟨rfl, rfl, rfl⟩, h₁, h₂⟩⟩)

/-- Braided monoidal category instance on `RelCat.{u}`, with braiding given by the graph of
`Equiv.prodComm`. -/
scoped instance instBraidedCategory : BraidedCategory RelCat.{u} where
  braiding X Y := graphFunctor.mapIso (Equiv.prodComm (asType X) (asType Y)).toIso
  braiding_naturality_right X {_ _} f := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerLeft_rel, mem_whiskerRight_rel]
    exact ⟨fun ⟨r, ⟨h₁, hf⟩, hr⟩ ↦ ⟨(p.2, p.1), rfl, by cases hr; exact ⟨hf, h₁⟩⟩,
      fun ⟨r, hr, hf, h₂⟩ ↦ ⟨(q.2, q.1), by cases hr; exact ⟨h₂, hf⟩, rfl⟩⟩
  braiding_naturality_left {_ _} f Z := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerLeft_rel, mem_whiskerRight_rel]
    exact ⟨fun ⟨r, ⟨hf, h₂⟩, hr⟩ ↦ ⟨(p.2, p.1), rfl, by cases hr; exact ⟨h₂, hf⟩⟩,
      fun ⟨r, hr, h₁, hf⟩ ↦ ⟨(q.2, q.1), by cases hr; exact ⟨hf, h₁⟩, rfl⟩⟩
  hexagon_forward X Y Z := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_associator_hom_rel, mem_whiskerLeft_rel,
      mem_whiskerRight_rel]
    constructor
    · rintro ⟨r, ⟨hr₁, hr₂, hr₃⟩, s, hs, hq₁, hq₂, hq₃⟩
      have hs' := Prod.mk.inj (hs : (r.2, r.1) = s)
      refine ⟨((p.1.2, p.1.1), p.2), ⟨rfl, rfl⟩, (p.1.2, (p.1.1, p.2)), ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
      · exact hr₂.trans ((congrArg (·.1) hs'.1).trans hq₁)
      · exact Prod.ext (hr₃.trans ((congrArg (·.2) hs'.1).trans hq₂))
          (hr₁.trans (hs'.2.trans hq₃))
    · rintro ⟨r, ⟨hr₁, hr₂⟩, s, ⟨hs₁, hs₂, hs₃⟩, hq₁, hq₂⟩
      have hr' := Prod.mk.inj (hr₁ : (p.1.2, p.1.1) = r.1)
      have hq' := Prod.mk.inj (hq₂ : (s.2.2, s.2.1) = q.2)
      refine ⟨(p.1.1, (p.1.2, p.2)), ⟨rfl, rfl, rfl⟩, ((p.1.2, p.2), p.1.1), rfl, ?_, ?_, ?_⟩
      · exact hr'.1.trans (hs₁.trans hq₁)
      · exact hr₂.trans (hs₃.trans hq'.1)
      · exact hr'.2.trans (hs₂.trans hq'.2)
  hexagon_reverse X Y Z := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_associator_inv_rel, mem_whiskerLeft_rel,
      mem_whiskerRight_rel]
    constructor
    · rintro ⟨r, ⟨hr₁, hr₂, hr₃⟩, s, hs, hq₁, hq₂, hq₃⟩
      have hs' := Prod.mk.inj (hs : (r.2, r.1) = s)
      refine ⟨(p.1, (p.2.2, p.2.1)), ⟨rfl, rfl⟩, ((p.1, p.2.2), p.2.1), ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
      · exact Prod.ext (hr₃.trans (hs'.1.trans hq₁))
          (hr₁.trans ((congrArg (·.1) hs'.2).trans hq₂))
      · exact hr₂.trans ((congrArg (·.2) hs'.2).trans hq₃)
    · rintro ⟨r, ⟨hr₁, hr₂⟩, s, ⟨hs₁, hs₂, hs₃⟩, hq₁, hq₂⟩
      have hr' := Prod.mk.inj (hr₂ : (p.2.2, p.2.1) = r.2)
      have hq' := Prod.mk.inj (hq₁ : (s.1.2, s.1.1) = q.1)
      refine ⟨((p.1, p.2.1), p.2.2), ⟨rfl, rfl, rfl⟩, (p.2.2, (p.1, p.2.1)), rfl, ?_, ?_, ?_⟩
      · exact hr'.1.trans (hs₂.trans hq'.1)
      · exact hr₁.trans (hs₁.trans hq'.2)
      · exact hr'.2.trans (hs₃.trans hq₂)

/-- Explicit formula for the braiding isomorphism in `RelCat.{u}` via `graphFunctor`. -/
theorem braiding_def (X Y : RelCat.{u}) :
    β_ X Y = graphFunctor.mapIso (Equiv.prodComm (asType X) (asType Y)).toIso := rfl

/-- Explicit formula for `(α_ X Y Z).hom.rel`. -/
theorem associator_hom_rel (X Y Z : RelCat.{u}) :
    (α_ X Y Z).hom.rel = Function.graph (Equiv.prodAssoc (asType X) (asType Y) (asType Z)) := rfl

/-- Explicit formula for `(α_ X Y Z).inv.rel`. -/
theorem associator_inv_rel (X Y Z : RelCat.{u}) :
    (α_ X Y Z).inv.rel =
      Function.graph (Equiv.prodAssoc (asType X) (asType Y) (asType Z)).symm := rfl

/-- Explicit formula for `(λ_ X).hom.rel`. -/
theorem leftUnitor_hom_rel (X : RelCat.{u}) :
    (λ_ X).hom.rel = Function.graph (Equiv.punitProd (asType X)) := rfl

/-- Explicit formula for `(λ_ X).inv.rel`. -/
theorem leftUnitor_inv_rel (X : RelCat.{u}) :
    (λ_ X).inv.rel = Function.graph (Equiv.punitProd (asType X)).symm := rfl

/-- Explicit formula for `(ρ_ X).hom.rel`. -/
theorem rightUnitor_hom_rel (X : RelCat.{u}) :
    (ρ_ X).hom.rel = Function.graph (Equiv.prodPUnit (asType X)) := rfl

/-- Explicit formula for `(ρ_ X).inv.rel`. -/
theorem rightUnitor_inv_rel (X : RelCat.{u}) :
    (ρ_ X).inv.rel = Function.graph (Equiv.prodPUnit (asType X)).symm := rfl

/-- Explicit formula for `(β_ X Y).hom.rel`. -/
theorem braiding_hom_rel (X Y : RelCat.{u}) :
    (β_ X Y).hom.rel = Function.graph (Equiv.prodComm (asType X) (asType Y)) := rfl

/-- Explicit formula for `(β_ X Y).inv.rel`. -/
theorem braiding_inv_rel (X Y : RelCat.{u}) :
    (β_ X Y).inv.rel = Function.graph (Equiv.prodComm (asType X) (asType Y)).symm := rfl

@[scoped simp, scoped grind =] theorem mem_braiding_hom_rel (X Y : RelCat.{u})
    (p : asType (X ⊗ Y)) (q : asType (Y ⊗ X)) :
    (p, q) ∈ (β_ X Y).hom.rel ↔ p.2 = q.1 ∧ p.1 = q.2 :=
  Prod.ext_iff

@[scoped simp, scoped grind =] theorem mem_braiding_inv_rel (X Y : RelCat.{u})
    (p : asType (Y ⊗ X)) (q : asType (X ⊗ Y)) :
    (p, q) ∈ (β_ X Y).inv.rel ↔ p.2 = q.1 ∧ p.1 = q.2 :=
  Prod.ext_iff

/-- Symmetric monoidal category instance on `RelCat.{u}`. -/
scoped instance instSymmetricCategory : SymmetricCategory RelCat.{u} where
  symmetry X Y := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_braiding_hom_rel, Hom.rel_id, mem_rel_id]
    exact ⟨fun ⟨r, ⟨hr₁, hr₂⟩, hq₁, hq₂⟩ ↦ Prod.ext (hr₂.trans hq₁) (hr₁.trans hq₂),
      fun h ↦ ⟨(p.2, p.1), ⟨rfl, rfl⟩, congrArg (·.1) h, congrArg (·.2) h⟩⟩

@[simp] theorem tensorHom_emptyHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}} (f : X₁ ⟶ Y₁) :
    f ⊗ₘ emptyHom X₂ Y₂ = emptyHom (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) :=
  hom_ext fun _ _ ↦ ⟨fun ⟨_, h⟩ ↦ h.elim, False.elim⟩

@[simp] theorem emptyHom_tensorHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}} (g : X₂ ⟶ Y₂) :
    emptyHom X₁ Y₁ ⊗ₘ g = emptyHom (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) :=
  hom_ext fun _ _ ↦ ⟨fun ⟨h, _⟩ ↦ h.elim, False.elim⟩

@[simp] theorem whiskerLeft_emptyHom (X Y₁ Y₂ : RelCat.{u}) :
    X ◁ emptyHom Y₁ Y₂ = emptyHom (X ⊗ Y₁) (X ⊗ Y₂) :=
  hom_ext fun _ _ ↦ ⟨fun ⟨_, h⟩ ↦ h.elim, False.elim⟩

@[simp] theorem emptyHom_whiskerRight (X₁ X₂ Y : RelCat.{u}) :
    emptyHom X₁ X₂ ▷ Y = emptyHom (X₁ ⊗ Y) (X₂ ⊗ Y) :=
  hom_ext fun _ _ ↦ ⟨fun ⟨h, _⟩ ↦ h.elim, False.elim⟩

@[simp] theorem converseHom_tensorHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    converseHom (f ⊗ₘ g) = converseHom f ⊗ₘ converseHom g := rfl

/-! ### 3. Strong braided monoidal structure on `RelCat.graphFunctor` -/

section GraphFunctorMonoidal

open CartesianMonoidalCategory

/-- Unit isomorphism `𝟙_ RelCat.{u} ≅ graphFunctor.obj (𝟙_ (Type u))` for `graphFunctor`. -/
@[expose] def graphFunctorUnitIso : 𝟙_ RelCat.{u} ≅ graphFunctor.obj (𝟙_ (Type u)) where
  hom := .ofRel Set.univ
  inv := .ofRel Set.univ
  hom_inv_id := hom_ext fun u v ↦
    ⟨fun _ ↦ by cases u; cases v; rfl,
      fun _ ↦ ⟨toUnit PUnit.{u + 1} PUnit.unit, trivial, trivial⟩⟩
  inv_hom_id := hom_ext fun u v ↦
    ⟨fun _ ↦ (homOfElement_eq_iff u v).mp (toUnit_unique _ _),
      fun _ ↦ ⟨PUnit.unit, trivial, trivial⟩⟩

/-- Tensorator isomorphism `graphFunctor.obj X ⊗ graphFunctor.obj Y ≅ graphFunctor.obj (X ⊗ Y)`
for `graphFunctor`, relating `(x, y)` to `z : X ⊗ Y` iff `fst z = x` and `snd z = y`. -/
@[expose] def graphFunctorTensorIso (X Y : Type u) :
    graphFunctor.obj X ⊗ graphFunctor.obj Y ≅ graphFunctor.obj (X ⊗ Y) where
  hom := .ofRel {pq | pq.1.1 = fst X Y pq.2 ∧ pq.1.2 = snd X Y pq.2}
  inv := .ofRel {pq | fst X Y pq.1 = pq.2.1 ∧ snd X Y pq.1 = pq.2.2}
  hom_inv_id := hom_ext fun p q ↦
    ⟨fun ⟨_, ⟨hp₁, hp₂⟩, ⟨hq₁, hq₂⟩⟩ ↦ Prod.ext (hp₁.trans hq₁) (hp₂.trans hq₂),
     fun hpq ↦ by
       let z := lift (homOfElement p.1) (homOfElement p.2) PUnit.unit
       have hz₁ : fst X Y z = p.1 :=
         ConcreteCategory.congr_hom (lift_fst (homOfElement p.1) (homOfElement p.2)) PUnit.unit
       have hz₂ : snd X Y z = p.2 :=
         ConcreteCategory.congr_hom (lift_snd (homOfElement p.1) (homOfElement p.2)) PUnit.unit
       exact ⟨z, ⟨hz₁.symm, hz₂.symm⟩,
         ⟨hz₁.trans (congrArg (·.1) hpq), hz₂.trans (congrArg (·.2) hpq)⟩⟩⟩
  inv_hom_id := hom_ext fun z₁ z₂ ↦
    ⟨fun ⟨_, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ ↦
       (homOfElement_eq_iff z₁ z₂).mp <| CartesianMonoidalCategory.hom_ext _ _
         (by ext ⟨⟩; exact h₁.trans h₃) (by ext ⟨⟩; exact h₂.trans h₄),
     fun hz ↦
       let p : asType (graphFunctor.obj X ⊗ graphFunctor.obj Y) := (fst X Y z₁, snd X Y z₁)
       ⟨p, ⟨rfl, rfl⟩, ⟨congrArg (fst X Y) hz, congrArg (snd X Y) hz⟩⟩⟩

@[simp, grind =]
theorem mem_graphFunctorTensorIso_hom_rel (X Y : Type u)
    (p : asType (graphFunctor.obj X ⊗ graphFunctor.obj Y)) (z : asType (graphFunctor.obj (X ⊗ Y))) :
    (p, z) ∈ (graphFunctorTensorIso X Y).hom.rel ↔ p.1 = fst X Y z ∧ p.2 = snd X Y z := Iff.rfl

@[simp, grind =]
theorem mem_graphFunctorTensorIso_inv_rel (X Y : Type u)
    (z : asType (graphFunctor.obj (X ⊗ Y))) (p : asType (graphFunctor.obj X ⊗ graphFunctor.obj Y)) :
    (z, p) ∈ (graphFunctorTensorIso X Y).inv.rel ↔ fst X Y z = p.1 ∧ snd X Y z = p.2 := Iff.rfl

/-- `CoreMonoidal` data for `RelCat.graphFunctor : Type u ⥤ RelCat.{u}`, transporting the
Cartesian monoidal structure on `Type u` to the symmetric monoidal structure on `RelCat.{u}`. -/
@[expose] def graphFunctorCoreMonoidal : graphFunctor.{u}.CoreMonoidal where
  εIso := graphFunctorUnitIso
  μIso := graphFunctorTensorIso
  μIso_hom_natural_left {X Y} f X' := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerRight_rel, mem_graphFunctorTensorIso_hom_rel]
    refine ⟨?_, fun ⟨z, ⟨hz₁, hz₂⟩, hq⟩ ↦
      have hq' : (f ▷ X') z = q := hq
      ⟨(f p.1, p.2), ⟨rfl, rfl⟩,
        (congrArg f hz₁).trans ((ConcreteCategory.congr_hom (whiskerRight_fst f X') z).symm.trans
          (congrArg (fst Y X') hq')),
        hz₂.trans ((ConcreteCategory.congr_hom (whiskerRight_snd f X') z).symm.trans
          (congrArg (snd Y X') hq'))⟩⟩
    rintro ⟨r, ⟨hf, hr⟩, hq₁, hq₂⟩
    let z := lift (homOfElement p.1) (homOfElement p.2) PUnit.unit
    have hz₁ : fst X X' z = p.1 :=
      ConcreteCategory.congr_hom (lift_fst (homOfElement p.1) (homOfElement p.2)) PUnit.unit
    have hz₂ : snd X X' z = p.2 :=
      ConcreteCategory.congr_hom (lift_snd (homOfElement p.1) (homOfElement p.2)) PUnit.unit
    refine ⟨z, ⟨hz₁.symm, hz₂.symm⟩,
      (homOfElement_eq_iff _ _).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)⟩
    · ext ⟨⟩
      exact (ConcreteCategory.congr_hom (whiskerRight_fst f X') z).trans
        ((congrArg f hz₁).trans (hf.trans hq₁))
    · ext ⟨⟩
      exact (ConcreteCategory.congr_hom (whiskerRight_snd f X') z).trans
        (hz₂.trans (hr.trans hq₂))
  μIso_hom_natural_right {X Y} X' f := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerLeft_rel, mem_graphFunctorTensorIso_hom_rel]
    refine ⟨?_, fun ⟨z, ⟨hz₁, hz₂⟩, hq⟩ ↦
      have hq' : (X' ◁ f) z = q := hq
      ⟨(p.1, f p.2), ⟨rfl, rfl⟩,
        hz₁.trans ((ConcreteCategory.congr_hom (whiskerLeft_fst X' f) z).symm.trans
          (congrArg (fst X' Y) hq')),
        (congrArg f hz₂).trans ((ConcreteCategory.congr_hom (whiskerLeft_snd X' f) z).symm.trans
          (congrArg (snd X' Y) hq'))⟩⟩
    rintro ⟨r, ⟨hr, hf⟩, hq₁, hq₂⟩
    let z := lift (homOfElement p.1) (homOfElement p.2) PUnit.unit
    have hz₁ : fst X' X z = p.1 :=
      ConcreteCategory.congr_hom (lift_fst (homOfElement p.1) (homOfElement p.2)) PUnit.unit
    have hz₂ : snd X' X z = p.2 :=
      ConcreteCategory.congr_hom (lift_snd (homOfElement p.1) (homOfElement p.2)) PUnit.unit
    refine ⟨z, ⟨hz₁.symm, hz₂.symm⟩,
      (homOfElement_eq_iff _ _).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)⟩
    · ext ⟨⟩
      exact (ConcreteCategory.congr_hom (whiskerLeft_fst X' f) z).trans
        (hz₁.trans (hr.trans hq₁))
    · ext ⟨⟩
      exact (ConcreteCategory.congr_hom (whiskerLeft_snd X' f) z).trans
        ((congrArg f hz₂).trans (hf.trans hq₂))
  associativity X Y Z := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerRight_rel, mem_whiskerLeft_rel,
      mem_associator_hom_rel, mem_graphFunctorTensorIso_hom_rel]
    constructor
    · rintro ⟨r, ⟨⟨hr₁, hr₂⟩, hr₃⟩, s, ⟨hs₁, hs₂⟩, hq⟩
      have hq' : (α_ X Y Z).hom s = q := hq
      let zYZ := lift (homOfElement p.1.2) (homOfElement p.2) PUnit.unit
      have hzY : fst Y Z zYZ = p.1.2 :=
        ConcreteCategory.congr_hom (lift_fst (homOfElement p.1.2) (homOfElement p.2)) PUnit.unit
      have hzZ : snd Y Z zYZ = p.2 :=
        ConcreteCategory.congr_hom (lift_snd (homOfElement p.1.2) (homOfElement p.2)) PUnit.unit
      refine ⟨(p.1.1, (p.1.2, p.2)), ⟨rfl, rfl, rfl⟩, (p.1.1, zYZ), ⟨rfl, hzY.symm, hzZ.symm⟩,
        (hr₁.trans (congrArg (fst X Y) hs₁)).trans
          ((ConcreteCategory.congr_hom (associator_hom_fst X Y Z) s).symm.trans
            (congrArg (fst X (Y ⊗ Z)) hq')),
        (homOfElement_eq_iff _ _).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)⟩
      · ext ⟨⟩
        exact hzY.trans ((hr₂.trans (congrArg (snd X Y) hs₁)).trans
          ((ConcreteCategory.congr_hom (associator_hom_snd_fst X Y Z) s).symm.trans
            (congrArg (fun t ↦ fst Y Z (snd X (Y ⊗ Z) t)) hq')))
      · ext ⟨⟩
        exact hzZ.trans ((hr₃.trans hs₂).trans
          ((ConcreteCategory.congr_hom (associator_hom_snd_snd X Y Z) s).symm.trans
            (congrArg (fun t ↦ snd Y Z (snd X (Y ⊗ Z) t)) hq')))
    · rintro ⟨r, ⟨hr₁, hr₂, hr₃⟩, s, ⟨hs₁, hs₂, hs₃⟩, hq₁, hq₂⟩
      let zXY := lift (homOfElement p.1.1) (homOfElement p.1.2) PUnit.unit
      have hzX : fst X Y zXY = p.1.1 :=
        ConcreteCategory.congr_hom (lift_fst (homOfElement p.1.1) (homOfElement p.1.2)) PUnit.unit
      have hzY : snd X Y zXY = p.1.2 :=
        ConcreteCategory.congr_hom (lift_snd (homOfElement p.1.1) (homOfElement p.1.2)) PUnit.unit
      let w := lift (homOfElement zXY) (homOfElement p.2) PUnit.unit
      have hw₁ : fst (X ⊗ Y) Z w = zXY :=
        ConcreteCategory.congr_hom (lift_fst (homOfElement zXY) (homOfElement p.2)) PUnit.unit
      have hw₂ : snd (X ⊗ Y) Z w = p.2 :=
        ConcreteCategory.congr_hom (lift_snd (homOfElement zXY) (homOfElement p.2)) PUnit.unit
      refine ⟨(zXY, p.2), ⟨⟨hzX.symm, hzY.symm⟩, rfl⟩, w, ⟨hw₁.symm, hw₂.symm⟩,
        (homOfElement_eq_iff _ _).mp (CartesianMonoidalCategory.hom_ext _ _ ?_
          (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))⟩
      · ext ⟨⟩
        exact (ConcreteCategory.congr_hom (associator_hom_fst X Y Z) w).trans
          ((congrArg (fst X Y) hw₁).trans (hzX.trans (hr₁.trans (hs₁.trans hq₁))))
      · ext ⟨⟩
        exact (ConcreteCategory.congr_hom (associator_hom_snd_fst X Y Z) w).trans
          ((congrArg (snd X Y) hw₁).trans
            (hzY.trans (hr₂.trans (hs₂.trans (congrArg (fst Y Z) hq₂)))))
      · ext ⟨⟩
        exact (ConcreteCategory.congr_hom (associator_hom_snd_snd X Y Z) w).trans
          (hw₂.trans (hr₃.trans (hs₃.trans (congrArg (snd Y Z) hq₂))))
  left_unitality X := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerRight_rel, mem_leftUnitor_hom_rel,
      mem_graphFunctorTensorIso_hom_rel]
    refine ⟨fun hpq ↦ ?_, fun ⟨_, ⟨_, hr⟩, w, ⟨_, hw₂⟩, hq⟩ ↦
      hr.trans (hw₂.trans ((ConcreteCategory.congr_hom (leftUnitor_hom X) w).symm.trans hq))⟩
    let u0 : 𝟙_ (Type u) := toUnit PUnit.{u + 1} PUnit.unit
    let x : X := p.2
    let w := lift (homOfElement u0) (homOfElement x) PUnit.unit
    have hw₁ : fst (𝟙_ (Type u)) X w = u0 :=
      ConcreteCategory.congr_hom (lift_fst (homOfElement u0) (homOfElement x)) PUnit.unit
    have hw₂ : snd (𝟙_ (Type u)) X w = x :=
      ConcreteCategory.congr_hom (lift_snd (homOfElement u0) (homOfElement x)) PUnit.unit
    refine ⟨(u0, x), ⟨trivial, rfl⟩, w, ⟨hw₁.symm, hw₂.symm⟩, ?_⟩
    exact (ConcreteCategory.congr_hom (leftUnitor_hom X) w).trans (hw₂.trans hpq)
  right_unitality X := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerLeft_rel, mem_rightUnitor_hom_rel,
      mem_graphFunctorTensorIso_hom_rel]
    refine ⟨fun hpq ↦ ?_, fun ⟨_, ⟨hr, _⟩, w, ⟨hw₁, _⟩, hq⟩ ↦
      hr.trans (hw₁.trans ((ConcreteCategory.congr_hom (rightUnitor_hom X) w).symm.trans hq))⟩
    let u0 : 𝟙_ (Type u) := toUnit PUnit.{u + 1} PUnit.unit
    let x : X := p.1
    let w := lift (homOfElement x) (homOfElement u0) PUnit.unit
    have hw₁ : fst X (𝟙_ (Type u)) w = x :=
      ConcreteCategory.congr_hom (lift_fst (homOfElement x) (homOfElement u0)) PUnit.unit
    have hw₂ : snd X (𝟙_ (Type u)) w = u0 :=
      ConcreteCategory.congr_hom (lift_snd (homOfElement x) (homOfElement u0)) PUnit.unit
    refine ⟨(x, u0), ⟨rfl, trivial⟩, w, ⟨hw₁.symm, hw₂.symm⟩, ?_⟩
    exact (ConcreteCategory.congr_hom (rightUnitor_hom X) w).trans (hw₁.trans hpq)

/-- Lax monoidal structure on `RelCat.graphFunctor : Type u ⥤ RelCat.{u}`. -/
scoped instance instLaxMonoidalGraphFunctor : graphFunctor.{u}.LaxMonoidal :=
  graphFunctorCoreMonoidal.toLaxMonoidal

/-- Oplax monoidal structure on `RelCat.graphFunctor : Type u ⥤ RelCat.{u}`. -/
scoped instance instOplaxMonoidalGraphFunctor : graphFunctor.{u}.OplaxMonoidal :=
  graphFunctorCoreMonoidal.toOplaxMonoidal

/-- Strong monoidal structure on `RelCat.graphFunctor : Type u ⥤ RelCat.{u}`. -/
scoped instance instMonoidalGraphFunctor : graphFunctor.{u}.Monoidal :=
  graphFunctorCoreMonoidal.toMonoidal

/-- Lax braided structure on `RelCat.graphFunctor : Type u ⥤ RelCat.{u}`. -/
scoped instance instLaxBraidedGraphFunctor : graphFunctor.{u}.LaxBraided where
  braided X Y := hom_ext fun p q ↦ by
    change (p, q) ∈ (graphFunctorTensorIso X Y).hom.rel.comp (graphFunctor.map (β_ X Y).hom).rel ↔
      (p, q) ∈ (β_ (graphFunctor.obj X) (graphFunctor.obj Y)).hom.rel.comp
        (graphFunctorTensorIso Y X).hom.rel
    simp only [mem_rel_comp, mem_graphFunctorTensorIso_hom_rel, mem_braiding_hom_rel]
    refine ⟨fun ⟨z, ⟨hz₁, hz₂⟩, hq⟩ ↦
      have hq' : (β_ X Y).hom z = q := hq
      ⟨(p.2, p.1), ⟨rfl, rfl⟩,
        hz₂.trans ((ConcreteCategory.congr_hom (braiding_hom_fst X Y) z).symm.trans
          (congrArg (fst Y X) hq')),
        hz₁.trans ((ConcreteCategory.congr_hom (braiding_hom_snd X Y) z).symm.trans
          (congrArg (snd Y X) hq'))⟩, ?_⟩
    rintro ⟨r, ⟨hr₁, hr₂⟩, hq₁, hq₂⟩
    let z := lift (homOfElement p.1) (homOfElement p.2) PUnit.unit
    have hz₁ : fst X Y z = p.1 :=
      ConcreteCategory.congr_hom (lift_fst (homOfElement p.1) (homOfElement p.2)) PUnit.unit
    have hz₂ : snd X Y z = p.2 :=
      ConcreteCategory.congr_hom (lift_snd (homOfElement p.1) (homOfElement p.2)) PUnit.unit
    refine ⟨z, ⟨hz₁.symm, hz₂.symm⟩,
      (homOfElement_eq_iff _ _).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)⟩
    · ext ⟨⟩
      exact (ConcreteCategory.congr_hom (braiding_hom_fst X Y) z).trans (hz₂.trans (hr₁.trans hq₁))
    · ext ⟨⟩
      exact (ConcreteCategory.congr_hom (braiding_hom_snd X Y) z).trans (hz₁.trans (hr₂.trans hq₂))

/-- Strong braided monoidal structure on `RelCat.graphFunctor : Type u ⥤ RelCat.{u}`. -/
scoped instance instBraidedGraphFunctor : graphFunctor.{u}.Braided where
  braided := instLaxBraidedGraphFunctor.braided

end GraphFunctorMonoidal

/-! ### 4. Power-set Kleisli equivalence -/

/-- Canonical equivalence between morphisms `X ⟶ Y` in `RelCat.{u}` and set-valued maps
`asType X → Set (asType Y)` (Kleisli morphisms for the covariant power-set monad), sending `r` to
`fun x ↦ {y | (x, y) ∈ r.rel}`. -/
@[expose] def homEquivSetMap {X Y : RelCat.{u}} : (X ⟶ Y) ≃ (asType X → Set (asType Y)) where
  toFun r x := {y | (x, y) ∈ r.rel}
  invFun f := .ofRel {p | p.2 ∈ f p.1}
  left_inv r := hom_ext fun _ _ ↦ Iff.rfl
  right_inv f := by
    ext x y
    rfl

/-- Explicit formula for `homEquivSetMap`. -/
theorem homEquivSetMap_def {X Y : RelCat.{u}} (r : X ⟶ Y) :
    homEquivSetMap r = fun x ↦ {y | (x, y) ∈ r.rel} := rfl

@[simp, grind =] theorem mem_homEquivSetMap_iff {X Y : RelCat.{u}} (r : X ⟶ Y)
    (x : asType X) (y : asType Y) :
    y ∈ homEquivSetMap r x ↔ (x, y) ∈ r.rel := Iff.rfl

@[simp, grind =] theorem homEquivSetMap_symm_rel {X Y : RelCat.{u}}
    (f : asType X → Set (asType Y)) :
    (homEquivSetMap.symm f).rel = {p | p.2 ∈ f p.1} := rfl

@[simp, grind =] theorem homEquivSetMap_id (X : RelCat.{u}) (x : asType X) :
    homEquivSetMap (𝟙 X) x = {x} := by
  ext y; simp [eq_comm]

@[simp, grind =] theorem homEquivSetMap_comp {X Y Z : RelCat.{u}} (r : X ⟶ Y) (s : Y ⟶ Z)
    (x : asType X) :
    homEquivSetMap (r ≫ s) x = ⋃ y ∈ homEquivSetMap r x, homEquivSetMap s y := by
  ext z; simp

/-- Under `homEquivSetMap`, the monoidal product `r ⊗ₘ s` acts on pairs by taking the Cartesian
product of image sets `×ˢ`. -/
@[simp, grind =] theorem homEquivSetMap_tensorHom {X₁ Y₁ X₂ Y₂ : RelCat.{u}}
    (r : X₁ ⟶ Y₁) (s : X₂ ⟶ Y₂) (p : asType (X₁ ⊗ X₂)) :
    homEquivSetMap (r ⊗ₘ s) p = homEquivSetMap r p.1 ×ˢ homEquivSetMap s p.2 :=
  Set.ext fun ⟨_, _⟩ ↦ Iff.rfl

@[simp, grind =] theorem homEquivSetMap_emptyHom (X Y : RelCat.{u}) (x : asType X) :
    homEquivSetMap (emptyHom X Y) x = ∅ := rfl

@[simp, grind =] theorem homEquivSetMap_topHom (X Y : RelCat.{u}) (x : asType X) :
    homEquivSetMap (topHom X Y) x = Set.univ := rfl

@[simp, grind =] theorem homEquivSetMap_graphFunctor_map {X Y : Type u} (f : X ⟶ Y) (x : X) :
    homEquivSetMap (graphFunctor.map f) x = {f x} :=
  Set.ext fun _ ↦ eq_comm

/-! ### 5. Unit-endomorphism Boolean correspondence -/

/-- Canonical equivalence between endomorphisms `End (𝟙_ RelCat.{u})` of the monoidal unit and
`Bool`, sending `r` to `true` iff `(PUnit.unit, PUnit.unit) ∈ r.asHom.rel`. -/
@[expose] noncomputable def unitEndEquivBool : End (𝟙_ RelCat.{u}) ≃ Bool where
  toFun r := @decide ((PUnit.unit, PUnit.unit) ∈ r.asHom.rel) (Classical.dec _)
  invFun b := if b then 1 else .of (emptyHom (𝟙_ RelCat.{u}) (𝟙_ RelCat.{u}))
  left_inv r := by
    ext : 1
    refine hom_ext fun u v ↦ ?_
    cases u
    cases v
    change (PUnit.unit, PUnit.unit) ∈
      (if @decide ((PUnit.unit, PUnit.unit) ∈ r.asHom.rel) (Classical.dec _) = true then
        (1 : End (𝟙_ RelCat.{u})) else .of (emptyHom _ _)).asHom.rel ↔ _
    cases hd : @decide ((PUnit.unit, PUnit.unit) ∈ r.asHom.rel) (Classical.dec _)
    · exact ⟨False.elim, fun hr ↦ ((@decide_eq_false_iff_not _ (Classical.dec _)).mp hd hr).elim⟩
    · exact ⟨fun _ ↦ (@decide_eq_true_iff _ (Classical.dec _)).mp hd, fun _ ↦ rfl⟩
  right_inv b := by
    cases b
    · exact @decide_eq_false _ (Classical.dec _) id
    · exact @decide_eq_true _ (Classical.dec _) rfl

/-- Explicit formula for `unitEndEquivBool`. -/
theorem unitEndEquivBool_def (r : End (𝟙_ RelCat.{u})) :
    unitEndEquivBool r = @decide ((PUnit.unit, PUnit.unit) ∈ r.asHom.rel) (Classical.dec _) := rfl

/-- `unitEndEquivBool r` is `true` if and only if `(PUnit.unit, PUnit.unit)` belongs to
`r.asHom.rel`. -/
theorem unitEndEquivBool_eq_true_iff (r : End (𝟙_ RelCat.{u})) :
    unitEndEquivBool r = true ↔ (PUnit.unit, PUnit.unit) ∈ r.asHom.rel :=
  @decide_eq_true_iff _ (Classical.dec _)

/-- `unitEndEquivBool r` is `false` if and only if `(PUnit.unit, PUnit.unit)` does not belong to
`r.asHom.rel`. -/
theorem unitEndEquivBool_eq_false_iff (r : End (𝟙_ RelCat.{u})) :
    unitEndEquivBool r = false ↔ (PUnit.unit, PUnit.unit) ∉ r.asHom.rel :=
  @decide_eq_false_iff_not _ (Classical.dec _)

@[simp, grind =] theorem unitEndEquivBool_one : unitEndEquivBool (1 : End (𝟙_ RelCat.{u})) = true :=
  (unitEndEquivBool_eq_true_iff 1).mpr rfl

/-- `unitEndEquivBool` sends the identity morphism on `𝟙_ RelCat.{u}` to `true`. -/
@[grind =] theorem unitEndEquivBool_id :
    unitEndEquivBool (.of (𝟙 (𝟙_ RelCat.{u}))) = true :=
  (unitEndEquivBool_eq_true_iff (.of (𝟙 (𝟙_ RelCat.{u})))).mpr rfl

@[simp, grind =] theorem unitEndEquivBool_emptyHom :
    unitEndEquivBool (.of (emptyHom (𝟙_ RelCat.{u}) (𝟙_ RelCat.{u}))) = false :=
  (unitEndEquivBool_eq_false_iff (.of (emptyHom (𝟙_ RelCat.{u}) (𝟙_ RelCat.{u})))).mpr id

/-- `unitEndEquivBool` sends categorical composition on `𝟙_ RelCat.{u}` to Boolean conjunction. -/
@[grind =] theorem unitEndEquivBool_comp (r s : 𝟙_ RelCat.{u} ⟶ 𝟙_ RelCat.{u}) :
    unitEndEquivBool (.of (r ≫ s)) = (unitEndEquivBool (.of r) && unitEndEquivBool (.of s)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, unitEndEquivBool_eq_true_iff]
  exact ⟨fun ⟨⟨⟩, hr, hs⟩ ↦ ⟨hr, hs⟩, fun ⟨hr, hs⟩ ↦ ⟨PUnit.unit, hr, hs⟩⟩

@[simp, grind =] theorem unitEndEquivBool_mul (r s : End (𝟙_ RelCat.{u})) :
    unitEndEquivBool (r * s) = (unitEndEquivBool r && unitEndEquivBool s) := by
  rw [show r * s = .of (s.asHom ≫ r.asHom) from rfl, unitEndEquivBool_comp, Bool.and_comm]

@[simp] theorem unitEndEquivBool_symm_true : unitEndEquivBool.{u}.symm true = 1 := rfl

@[simp] theorem unitEndEquivBool_symm_false :
    unitEndEquivBool.{u}.symm false = .of (emptyHom (𝟙_ RelCat.{u}) (𝟙_ RelCat.{u})) := rfl

/-! ### 6. Canonical compact self-duality and separation witnesses -/

/-- Diagonal coevaluation morphism `𝟙_ RelCat.{u} ⟶ X ⊗ X` relating `⋆` to `(x, x)` for every
`x : X`. -/
@[expose] def selfCoevaluation (X : RelCat.{u}) : 𝟙_ RelCat.{u} ⟶ X ⊗ X :=
  .ofRel {p | p.2.1 = p.2.2}

/-- Diagonal evaluation morphism `X ⊗ X ⟶ 𝟙_ RelCat.{u}` relating `(x, x)` to `⋆` for every
`x : X`. -/
@[expose] def selfEvaluation (X : RelCat.{u}) : X ⊗ X ⟶ 𝟙_ RelCat.{u} :=
  .ofRel {p | p.1.1 = p.1.2}

@[simp, grind =] theorem mem_selfCoevaluation_rel (X : RelCat.{u})
    (u : asType (𝟙_ RelCat.{u})) (p : asType (X ⊗ X)) :
    (u, p) ∈ (selfCoevaluation X).rel ↔ p.1 = p.2 := Iff.rfl

@[simp, grind =] theorem mem_selfEvaluation_rel (X : RelCat.{u})
    (p : asType (X ⊗ X)) (u : asType (𝟙_ RelCat.{u})) :
    (p, u) ∈ (selfEvaluation X).rel ↔ p.1 = p.2 := Iff.rfl

/-- Explicit set-builder characterization of `(selfCoevaluation X).rel` as `{(⋆, (x, x)) | x : X}`.
-/
theorem selfCoevaluation_rel_eq (X : RelCat.{u}) :
    (selfCoevaluation X).rel = {(PUnit.unit, (x, x)) | x : asType X} := by
  refine Set.ext fun ⟨⟨⟩, x₁, x₂⟩ ↦ ?_
  change x₁ = x₂ ↔ ∃ x : asType X, (PUnit.unit, (x, x)) = (PUnit.unit, (x₁, x₂))
  exact ⟨fun h ↦ ⟨x₁, congrArg (fun z ↦ (PUnit.unit, (x₁, z))) h⟩,
    fun ⟨_, h⟩ ↦ (Prod.mk.inj (Prod.mk.inj h).2).1.symm.trans (Prod.mk.inj (Prod.mk.inj h).2).2⟩

/-- Explicit set-builder characterization of `(selfEvaluation X).rel` as `{((x, x), ⋆) | x : X}`.
-/
theorem selfEvaluation_rel_eq (X : RelCat.{u}) :
    (selfEvaluation X).rel = {((x, x), PUnit.unit) | x : asType X} := by
  refine Set.ext fun ⟨⟨x₁, x₂⟩, ⟨⟩⟩ ↦ ?_
  change x₁ = x₂ ↔ ∃ x : asType X, ((x, x), PUnit.unit) = ((x₁, x₂), PUnit.unit)
  exact ⟨fun h ↦ ⟨x₁, congrArg (fun z ↦ ((x₁, z), PUnit.unit)) h⟩,
    fun ⟨_, h⟩ ↦ (Prod.mk.inj (Prod.mk.inj h).1).1.symm.trans (Prod.mk.inj (Prod.mk.inj h).1).2⟩

/-- Every object `X` in `RelCat.{u}` forms a canonical exact pairing with itself via diagonal
coevaluation and diagonal evaluation. -/
@[expose, instance_reducible]
def selfExactPairing (X : RelCat.{u}) : ExactPairing X X where
  coevaluation' := selfCoevaluation X
  evaluation' := selfEvaluation X
  coevaluation_evaluation' := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerLeft_rel, mem_selfCoevaluation_rel,
      mem_associator_inv_rel, mem_whiskerRight_rel, mem_selfEvaluation_rel,
      mem_rightUnitor_hom_rel, mem_leftUnitor_inv_rel]
    exact ⟨fun ⟨r, ⟨hr₁, hr₂⟩, s, ⟨hs₁, hs₂, hs₃⟩, hq₁, hq₂⟩ ↦
        ⟨p.1, rfl, hr₁.trans (hs₁.trans (hq₁.trans (hs₂.symm.trans (hr₂.trans (hs₃.trans hq₂)))))⟩,
      fun ⟨x, hx, hq⟩ ↦
        ⟨(p.1, (p.1, p.1)), ⟨rfl, rfl⟩, ((p.1, p.1), p.1), ⟨rfl, rfl, rfl⟩, rfl, hx.trans hq⟩⟩
  evaluation_coevaluation' := hom_ext fun p q ↦ by
    simp only [Hom.rel_comp, mem_rel_comp, mem_whiskerRight_rel, mem_selfCoevaluation_rel,
      mem_associator_hom_rel, mem_whiskerLeft_rel, mem_selfEvaluation_rel,
      mem_leftUnitor_hom_rel, mem_rightUnitor_inv_rel]
    exact ⟨fun ⟨r, ⟨hr₁, hr₂⟩, s, ⟨hs₁, hs₂, hs₃⟩, hq₁, hq₂⟩ ↦
        ⟨p.2, rfl, hr₂.trans (hs₃.trans (hq₂.symm.trans
          (hs₂.symm.trans (hr₁.symm.trans (hs₁.trans hq₁)))))⟩,
      fun ⟨x, hx, hq⟩ ↦
        ⟨((p.2, p.2), p.2), ⟨rfl, rfl⟩, (p.2, (p.2, p.2)), ⟨rfl, rfl, rfl⟩, hx.trans hq, rfl⟩⟩

/-- Explicit formula for the coevaluation of `selfExactPairing X`. -/
theorem selfExactPairing_coevaluation (X : RelCat.{u}) :
    @ExactPairing.coevaluation RelCat.{u} _ _ X X (selfExactPairing X) =
      selfCoevaluation X := rfl

/-- Explicit formula for the evaluation of `selfExactPairing X`. -/
theorem selfExactPairing_evaluation (X : RelCat.{u}) :
    @ExactPairing.evaluation RelCat.{u} _ _ X X (selfExactPairing X) =
      selfEvaluation X := rfl

/-- `RelCat.{u}` is right rigid, with every object `X` having right dual `X` via
`selfExactPairing X`. -/
noncomputable scoped instance instRightRigidCategory : RightRigidCategory RelCat.{u} where
  rightDual X := { rightDual := X, exact := selfExactPairing X }

/-- `RelCat.{u}` is left rigid, with every object `X` having left dual `X` via
`selfExactPairing X`. -/
noncomputable scoped instance instLeftRigidCategory : LeftRigidCategory RelCat.{u} where
  leftDual X := { leftDual := X, exact := selfExactPairing X }

/-- `RelCat.{u}` is a rigid (compact self-dual) symmetric monoidal category. -/
noncomputable scoped instance instRigidCategory : RigidCategory RelCat.{u} where

/-- Under the canonical self-duality on `RelCat.{u}`, the right adjoint mate of `f : X ⟶ Y`
coincides with its relational converse `converseHom f : Y ⟶ X`. -/
theorem rightAdjointMate_eq_converseHom {X Y : RelCat.{u}} (f : X ⟶ Y) :
    rightAdjointMate f = converseHom f := by
  refine hom_ext fun y x ↦ ?_
  let y' : asType Y := y
  let x' : asType X := x
  change (y', x') ∈
      ((ρ_ Y).inv ≫ Y ◁ selfCoevaluation X ≫ Y ◁ f ▷ X ≫ (α_ Y Y X).inv ≫
        selfEvaluation Y ▷ X ≫ (λ_ X).hom).rel ↔ (x', y') ∈ f.rel
  simp only [Hom.rel_comp, mem_rel_comp, mem_rightUnitor_inv_rel, mem_whiskerLeft_rel,
    mem_selfCoevaluation_rel, mem_whiskerRight_rel, mem_associator_inv_rel,
    mem_selfEvaluation_rel, mem_leftUnitor_hom_rel]
  constructor
  · rintro ⟨p₁, hp₁, p₂, ⟨hp₂, hx⟩, p₃, ⟨hp₃, hf, hp₃'⟩, p₄, ⟨hs₁, hs₂, hs₃⟩, p₅, ⟨hy, hp₅⟩, hx'⟩
    have h₁ : p₂.2.1 = x' := hx.trans (hp₃'.trans (hs₃.trans (hp₅.trans hx')))
    have h₂ : p₃.2.1 = y' :=
      (hp₁.trans (hp₂.trans (hp₃.trans (hs₁.trans (hy.trans hs₂.symm))))).symm
    rwa [← h₁, ← h₂]
  · intro hxy
    exact ⟨(y', PUnit.unit), rfl, (y', (x', x')), ⟨rfl, rfl⟩, (y', (y', x')), ⟨rfl, hxy, rfl⟩,
      ((y', y'), x'), ⟨rfl, rfl, rfl⟩, (PUnit.unit, x'), ⟨rfl, rfl⟩, rfl⟩

/-- Under the canonical self-duality on `RelCat.{u}`, the left adjoint mate of `f : X ⟶ Y`
coincides with its relational converse `converseHom f : Y ⟶ X`. -/
theorem leftAdjointMate_eq_converseHom {X Y : RelCat.{u}} (f : X ⟶ Y) :
    leftAdjointMate f = converseHom f := by
  refine hom_ext fun y x ↦ ?_
  change (y, x) ∈
      ((λ_ Y).inv ≫ selfCoevaluation X ▷ Y ≫ (X ◁ f) ▷ Y ≫ (α_ X Y Y).hom ≫
        X ◁ selfEvaluation Y ≫ (ρ_ X).hom).rel ↔ (x, y) ∈ f.rel
  simp only [Hom.rel_comp, mem_rel_comp, mem_leftUnitor_inv_rel, mem_whiskerRight_rel,
    mem_selfCoevaluation_rel, mem_whiskerLeft_rel, mem_associator_hom_rel,
    mem_selfEvaluation_rel, mem_rightUnitor_hom_rel]
  constructor
  · rintro ⟨p₁, hp₁, p₂, ⟨hx, hp₂⟩, p₃, ⟨⟨hp₃, hf⟩, hp₃'⟩, p₄, ⟨hs₁, hs₂, hs₃⟩, p₅, ⟨hp₅, hy⟩, hx'⟩
    have h₃ : p₂.1.2 = x := hx.symm.trans (hp₃.trans (hs₁.trans (hp₅.trans hx')))
    have h₄ : p₃.1.2 = y :=
      hs₂.trans (hy.trans (hs₃.symm.trans (hp₃'.symm.trans (hp₂.symm.trans hp₁.symm))))
    rwa [← h₃, ← h₄]
  · intro hxy
    exact ⟨(PUnit.unit, y), rfl, ((x, x), y), ⟨rfl, rfl⟩, ((x, y), y), ⟨⟨rfl, hxy⟩, rfl⟩,
      (x, (y, y)), ⟨rfl, rfl, rfl⟩, (x, PUnit.unit), ⟨rfl, rfl⟩, rfl⟩

/-- The empty endomorphism and identity endomorphism of `𝟙_ RelCat.{u}` are distinct. -/
theorem emptyHom_tensorUnit_ne_id :
    emptyHom (𝟙_ RelCat.{u}) (𝟙_ RelCat.{u}) ≠ 𝟙 (𝟙_ RelCat.{u}) := by
  intro h
  have hval := congrArg (fun r ↦ unitEndEquivBool (.of r)) h
  rw [unitEndEquivBool_emptyHom, unitEndEquivBool_id] at hval
  exact Bool.false_ne_true hval

/-- `End (𝟙_ RelCat.{u})` is nontrivial, inhabited by distinct scalars `1` and
`End.of (emptyHom _ _)`. -/
scoped instance instNontrivialEndTensorUnit : Nontrivial (End (𝟙_ RelCat.{u})) where
  exists_pair_ne := ⟨.of (emptyHom _ _), 1, fun h ↦ emptyHom_tensorUnit_ne_id congr(($h).asHom)⟩

/-- The monoid of scalars `End (𝟙_ RelCat.{u})` has cardinality `2` in every universe `u` (in
particular `Nat.card (End (𝟙_ RelCat.{0})) = 2`). -/
theorem natCard_end_tensorUnit : Nat.card (End (𝟙_ RelCat.{u})) = 2 := by
  rw [Nat.card_congr unitEndEquivBool]
  simp

/-- In contrast with `RelCat.{u}`, the endomorphism monoid of the Cartesian unit `𝟙_ (Type u)` has
cardinality `1`. -/
theorem natCard_end_tensorUnit_type : Nat.card (End (𝟙_ (Type u))) = 1 := by
  have : Subsingleton (End (𝟙_ (Type u))) :=
    ⟨fun f g ↦ End.ext (CartesianMonoidalCategory.toUnit_unique f.asHom g.asHom)⟩
  exact Nat.card_unique

/-- Separation of unit scalar cardinalities between `RelCat.{u}` and `Type v`. -/
theorem natCard_end_tensorUnit_ne_type :
    Nat.card (End (𝟙_ RelCat.{u})) ≠ Nat.card (End (𝟙_ (Type v))) := by
  rw [natCard_end_tensorUnit, natCard_end_tensorUnit_type]
  decide

/-- The monoidal unit `𝟙_ RelCat.{u}` is not a terminal object in `RelCat.{u}`, witnessing that
the symmetric monoidal structure on `RelCat.{u}` is not Cartesian. -/
theorem isEmpty_isTerminal_tensorUnit : IsEmpty (Limits.IsTerminal (𝟙_ RelCat.{u})) :=
  ⟨fun h ↦ emptyHom_tensorUnit_ne_id (h.hom_ext _ _)⟩

/-- The graph of the Cartesian diagonal `fun b : ULift.{u} Bool ↦ (b, b)` in `RelCat.{u}` fails
to commute with the total relation on `graphFunctor.obj (ULift.{u} Bool)`: composing `topHom` with
the diagonal relates inputs only to diagonal pairs `(c, c)`, whereas post-composing the diagonal
with `topHom ⊗ₘ topHom` relates `ULift.up true` to `(ULift.up true, ULift.up false)`. -/
theorem topHom_comp_diag_bool_ne :
    topHom (graphFunctor.obj (ULift.{u} Bool)) (graphFunctor.obj (ULift.{u} Bool)) ≫
        graphFunctor.map (TypeCat.ofHom fun b : ULift.{u} Bool ↦ (b, b)) ≠
      graphFunctor.map (TypeCat.ofHom fun b : ULift.{u} Bool ↦ (b, b)) ≫
        (topHom (graphFunctor.obj (ULift.{u} Bool)) (graphFunctor.obj (ULift.{u} Bool)) ⊗ₘ
          topHom (graphFunctor.obj (ULift.{u} Bool)) (graphFunctor.obj (ULift.{u} Bool))) := by
  intro h
  have hmem : ((ULift.up true : ULift.{u} Bool),
      ((ULift.up true, ULift.up false) : ULift.{u} Bool × ULift.{u} Bool)) ∈
      (topHom (graphFunctor.obj (ULift.{u} Bool)) (graphFunctor.obj (ULift.{u} Bool)) ≫
        graphFunctor.map (TypeCat.ofHom fun b : ULift.{u} Bool ↦ (b, b))).rel := by
    rw [h]
    exact ⟨(ULift.up true, ULift.up true), rfl, trivial, trivial⟩
  rcases hmem with ⟨b, _, hb⟩
  have htf : (b, b) = (ULift.up true, ULift.up false) := hb
  have hup : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    (Prod.mk.inj htf).1.symm.trans (Prod.mk.inj htf).2
  exact Bool.false_ne_true (congrArg ULift.down hup).symm

/-- The Cartesian diagonal `graphFunctor.map (TypeCat.ofHom fun b : ULift.{u} Bool ↦ (b, b))`
is not natural with respect to arbitrary endorelations on `ULift.{u} Bool` in `RelCat.{u}`,
demonstrating that `(⊗, 𝟙_)` on `RelCat.{u}` is not the categorical Cartesian product. -/
theorem not_forall_comp_diag_bool :
    ¬ ∀ r : graphFunctor.obj (ULift.{u} Bool) ⟶ graphFunctor.obj (ULift.{u} Bool),
      r ≫ graphFunctor.map (TypeCat.ofHom fun b : ULift.{u} Bool ↦ (b, b)) =
        graphFunctor.map (TypeCat.ofHom fun b : ULift.{u} Bool ↦ (b, b)) ≫ (r ⊗ₘ r) :=
  fun H ↦ topHom_comp_diag_bool_ne.{u}
    (H (topHom (graphFunctor.obj (ULift.{u} Bool)) (graphFunctor.obj (ULift.{u} Bool))))

end RelCat

end CategoryTheory
