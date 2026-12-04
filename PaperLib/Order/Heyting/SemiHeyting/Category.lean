/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Heyting.SemiHeyting.Basic
public import Mathlib.Order.Category.BddLat
public import Mathlib.Order.Category.HeytAlg

/-!
# Categories of Semi-Heyting Algebras and Dually Hemimorphic Semi-Heyting Algebras

This module defines the bundled concrete categories `PaperLib.SemiHeytAlg` of semi-Heyting
algebras and `PaperLib.DuallyHemimorphicSemiHeytAlg` of dually hemimorphic semi-Heyting algebras,
their morphism and isomorphism APIs, forgetful functors to `BddLat` and `PaperLib.SemiHeytAlg`,
the full and faithful inclusion functor
`PaperLib.SemiHeytAlg.heytingFunctor : HeytAlg ⥤ SemiHeytAlg`, concrete non-Heyting
instantiations on `PaperLib.NonHeytingTwo`, and isomorphism invariance of
`PaperLib.SemiHeytingAlgebra.IsHeyting`.

## Main declarations

- `PaperLib.SemiHeytAlg`, `PaperLib.SemiHeytAlg.of`, `PaperLib.SemiHeytAlg.Hom`,
  `PaperLib.SemiHeytAlg.ofHom`, `PaperLib.SemiHeytAlg.Iso.mk`,
  `PaperLib.SemiHeytAlg.Iso.toSemiHeytingEquiv`, `PaperLib.SemiHeytAlg.hasForgetToBddLat`,
  `PaperLib.HeytingHom.toSemiHeytingHom`, `PaperLib.SemiHeytAlg.heytingFunctor`: bundled
  concrete category of semi-Heyting algebras, forgetful functor to bounded lattices, and full
  faithful inclusion of Heyting algebras.
- `PaperLib.DuallyHemimorphicSemiHeytAlg`, `PaperLib.DuallyHemimorphicSemiHeytAlg.of`,
  `PaperLib.DuallyHemimorphicSemiHeytAlg.Hom`, `PaperLib.DuallyHemimorphicSemiHeytAlg.ofHom`,
  `PaperLib.DuallyHemimorphicSemiHeytAlg.Iso.mk`,
  `PaperLib.DuallyHemimorphicSemiHeytAlg.Iso.toDuallyHemimorphicSemiHeytingEquiv`,
  `PaperLib.DuallyHemimorphicSemiHeytAlg.hasForgetToSemiHeytAlg`: bundled concrete category of
  dually hemimorphic semi-Heyting algebras and forgetful functor to `PaperLib.SemiHeytAlg`.
- `PaperLib.SemiHeytAlg.not_isHeyting_nonHeytingTwo`,
  `PaperLib.DuallyHemimorphicSemiHeytAlg.not_isHeyting_nonHeytingTwo`,
  `PaperLib.SemiHeytAlg.isHeyting_of_iso`, `PaperLib.SemiHeytAlg.isHeyting_iff_of_iso`,
  `PaperLib.SemiHeytAlg.isEmpty_iso_heytingFunctor_nonHeytingTwo`: isomorphism invariance of `(H)`
  and concrete non-Heyting witness separating `PaperLib.SemiHeytAlg` from `HeytAlg`.

## References

- Emily Riehl, *Category theory in context*, Dover Publications, 2017, ISBN 048680903X.
- Hanamantagouda P. Sankappanavar, *Semi-Heyting algebras: an abstraction from Heyting algebras*,
  Actas del IX Congreso Dr. Antonio A. R. Monteiro, 2008, pp. 33–66, Zbl 1175.06003.
- Juan Manuel Cornejo and Hanamantagouda P. Sankappanavar, *A Logic for Dually Hemimorphic
  Semi-Heyting Algebras and its Axiomatic Extensions*, Bulletin of the Section of Logic, 51
  (2022), 555–645, `doi:10.18778/0138-0680.2022.23`.
-/

public section

namespace PaperLib

universe u

open CategoryTheory

/-! ### The category of semi-Heyting algebras -/

/-- The bundled category of semi-Heyting algebras and `SemiHeytingHom` morphisms. -/
structure SemiHeytAlg where
  /-- The underlying semi-Heyting algebra carrier type. -/
  carrier : Type*
  /-- The semi-Heyting algebra structure on the carrier. -/
  [str : SemiHeytingAlgebra carrier]

attribute [instance] SemiHeytAlg.str

initialize_simps_projections SemiHeytAlg (carrier → coe, -str)

namespace SemiHeytAlg

/-- Coercion from a bundled `SemiHeytAlg` to its underlying carrier type. -/
instance : CoeSort SemiHeytAlg (Type _) :=
  ⟨SemiHeytAlg.carrier⟩

attribute [coe] SemiHeytAlg.carrier

/-- Construct a bundled `SemiHeytAlg` from a type equipped with `SemiHeytingAlgebra`. -/
abbrev of (X : Type*) [SemiHeytingAlgebra X] : SemiHeytAlg := ⟨X⟩

/-- The type of morphisms in `SemiHeytAlg`. -/
@[ext]
structure Hom (X Y : SemiHeytAlg.{u}) where
  /-- Internal morphism wrapper; prefer `SemiHeytAlg.ofHom`. -/
  _mkInternal ::
  /-- The underlying `SemiHeytingHom`. -/
  hom' : SemiHeytingHom X Y

/-- Category structure on `SemiHeytAlg.{u}`. -/
instance : Category SemiHeytAlg.{u} where
  Hom X Y := Hom X Y
  id X := ⟨SemiHeytingHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `SemiHeytAlg` over `SemiHeytingHom`. -/
instance : ConcreteCategory SemiHeytAlg (SemiHeytingHom · ·) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Turn a morphism in `SemiHeytAlg` back into a `SemiHeytingHom`. -/
abbrev Hom.hom {X Y : SemiHeytAlg.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := SemiHeytAlg) f

/-- Typecheck a `SemiHeytingHom` as a morphism in `SemiHeytAlg`. -/
abbrev ofHom {X Y : Type u} [SemiHeytingAlgebra X] [SemiHeytingAlgebra Y]
    (f : SemiHeytingHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := SemiHeytAlg) f

/-- Use the `ConcreteCategory.hom` projection for `@[simps]` lemmas. -/
@[expose]
def Hom.Simps.hom (X Y : SemiHeytAlg.{u}) (f : Hom X Y) :=
  f.hom

initialize_simps_projections Hom (hom' → hom)

@[simp]
lemma coe_id {X : SemiHeytAlg} : (𝟙 X : X → X) = id := rfl

@[simp]
lemma coe_comp {X Y Z : SemiHeytAlg} {f : X ⟶ Y} {g : Y ⟶ Z} : (f ≫ g : X → Z) = g ∘ f := rfl

@[simp]
lemma forget_map {X Y : SemiHeytAlg} (f : X ⟶ Y) :
    (forget SemiHeytAlg).map f = (f : _ → _) := rfl

/-- Pointwise extensionality for morphisms in `SemiHeytAlg`. -/
@[ext]
lemma ext {X Y : SemiHeytAlg} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Underlying type of `SemiHeytAlg.of X`. -/
theorem coe_of (X : Type u) [SemiHeytingAlgebra X] : (SemiHeytAlg.of X : Type u) = X := rfl

@[simp]
lemma hom_id {X : SemiHeytAlg} : (𝟙 X : X ⟶ X).hom = SemiHeytingHom.id _ := rfl

/-- Action of the identity morphism in `SemiHeytAlg`. -/
lemma id_apply (X : SemiHeytAlg) (x : X) : (𝟙 X : X ⟶ X) x = x := by simp

@[simp]
lemma hom_comp {X Y Z : SemiHeytAlg} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Action of a composite morphism in `SemiHeytAlg`. -/
lemma comp_apply {X Y Z : SemiHeytAlg} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := by simp

/-- Extensionality via underlying `SemiHeytingHom`s in `SemiHeytAlg`. -/
@[ext]
lemma hom_ext {X Y : SemiHeytAlg} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp]
lemma hom_ofHom {X Y : Type u} [SemiHeytingAlgebra X] [SemiHeytingAlgebra Y]
    (f : SemiHeytingHom X Y) : (ofHom f).hom = f :=
  rfl

@[simp]
lemma ofHom_hom {X Y : SemiHeytAlg} (f : X ⟶ Y) :
    ofHom (Hom.hom f) = f := rfl

@[simp]
lemma ofHom_id {X : Type u} [SemiHeytingAlgebra X] :
    ofHom (SemiHeytingHom.id _) = 𝟙 (of X) := rfl

@[simp]
lemma ofHom_comp {X Y Z : Type u} [SemiHeytingAlgebra X] [SemiHeytingAlgebra Y]
    [SemiHeytingAlgebra Z] (f : SemiHeytingHom X Y) (g : SemiHeytingHom Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

/-- Action of `ofHom f` on an element. -/
lemma ofHom_apply {X Y : Type u} [SemiHeytingAlgebra X] [SemiHeytingAlgebra Y]
    (f : SemiHeytingHom X Y) (x : X) : (ofHom f) x = f x := rfl

/-- Left cancellation for an isomorphism in `SemiHeytAlg`. -/
lemma inv_hom_apply {X Y : SemiHeytAlg} (e : X ≅ Y) (x : X) : e.inv (e.hom x) = x := by
  simp

/-- Right cancellation for an isomorphism in `SemiHeytAlg`. -/
lemma hom_inv_apply {X Y : SemiHeytAlg} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  simp

/-- `SemiHeytAlg` is inhabited by the terminal Boolean algebra on `PUnit`. -/
instance : Inhabited SemiHeytAlg :=
  ⟨@of PUnit (BooleanAlgebra.toSemiHeytingAlgebra PUnit)⟩

/-- Forgetful functor from `SemiHeytAlg` to `BddLat`. -/
instance hasForgetToBddLat : HasForget₂ SemiHeytAlg BddLat where
  forget₂.obj X := BddLat.of X
  forget₂.map f := BddLat.ofHom f.hom.toBoundedLatticeHom

/-- Underlying carrier type of `(forget₂ SemiHeytAlg BddLat).obj X`. -/
@[simp]
lemma coe_forget₂_bddLat (X : SemiHeytAlg) :
    ↥((forget₂ SemiHeytAlg BddLat).obj X) = ↥X :=
  rfl

/-- Underlying bounded lattice homomorphism of `(forget₂ SemiHeytAlg BddLat).map f`. -/
lemma forget₂_bddLat_map_hom {X Y : SemiHeytAlg} (f : X ⟶ Y) :
    ((forget₂ SemiHeytAlg BddLat).map f).hom = f.hom.toBoundedLatticeHom :=
  rfl

/-- Construct an isomorphism in `SemiHeytAlg` from a `SemiHeytingEquiv`. -/
@[expose, simps]
def Iso.mk {α β : SemiHeytAlg.{u}} (e : SemiHeytingEquiv α β) : α ≅ β where
  hom := ofHom e.toSemiHeytingHom
  inv := ofHom e.symm.toSemiHeytingHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Extract a `SemiHeytingEquiv` from an isomorphism in `SemiHeytAlg`. -/
@[expose]
def Iso.toSemiHeytingEquiv {α β : SemiHeytAlg.{u}} (e : α ≅ β) : SemiHeytingEquiv α β where
  toFun := e.hom
  invFun := e.inv
  left_inv := inv_hom_apply e
  right_inv := hom_inv_apply e
  map_rel_iff' {a b} :=
    ⟨fun h ↦ by
      have h' := OrderHomClass.mono e.inv.hom h
      simpa [inv_hom_apply] using h',
      fun h ↦ OrderHomClass.mono e.hom.hom h⟩
  map_himp' a b := SemiHeytingHomClass.map_himp e.hom.hom a b

@[simp]
lemma Iso.toSemiHeytingEquiv_apply {α β : SemiHeytAlg.{u}} (e : α ≅ β) (x : α) :
    Iso.toSemiHeytingEquiv e x = e.hom x :=
  rfl

@[simp]
lemma Iso.toSemiHeytingEquiv_symm_apply {α β : SemiHeytAlg.{u}} (e : α ≅ β) (y : β) :
    (Iso.toSemiHeytingEquiv e).symm y = e.inv y :=
  rfl

/-- Equivalence between categorical isomorphisms in `SemiHeytAlg` and `SemiHeytingEquiv`s. -/
@[expose]
def Iso.equivSemiHeytingEquiv {α β : SemiHeytAlg.{u}} :
    (α ≅ β) ≃ SemiHeytingEquiv α β where
  toFun := Iso.toSemiHeytingEquiv
  invFun := Iso.mk
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

end SemiHeytAlg

/-! ### Inclusion of Heyting algebras into semi-Heyting algebras -/

namespace HeytingHom

/-- View a `HeytingHom` as a `SemiHeytingHom` with respect to
`HeytingAlgebra.toSemiHeytingAlgebra`. -/
@[expose]
def toSemiHeytingHom {X Y : Type*} [HeytingAlgebra X] [HeytingAlgebra Y]
    (f : HeytingHom X Y) :
    @SemiHeytingHom X Y (HeytingAlgebra.toSemiHeytingAlgebra X)
      (HeytingAlgebra.toSemiHeytingAlgebra Y) :=
  let _ := HeytingAlgebra.toSemiHeytingAlgebra X
  let _ := HeytingAlgebra.toSemiHeytingAlgebra Y
  { toFun := f
    map_sup' := map_sup f
    map_inf' := map_inf f
    map_top' := map_top f
    map_bot' := map_bot f
    map_himp' := fun a b ↦ by
      rw [HeytingAlgebra.himp_toSemiHeytingAlgebra, HeytingAlgebra.himp_toSemiHeytingAlgebra,
        map_himp] }

@[simp]
lemma coe_toSemiHeytingHom {X Y : Type*} [HeytingAlgebra X] [HeytingAlgebra Y]
    (f : HeytingHom X Y) :
    (toSemiHeytingHom f : X → Y) = f :=
  rfl

end HeytingHom

namespace SemiHeytAlg

/-- Canonical inclusion functor from `HeytAlg` to `SemiHeytAlg` via
`HeytingAlgebra.toSemiHeytingAlgebra`. -/
@[expose]
def heytingFunctor : HeytAlg.{u} ⥤ SemiHeytAlg.{u} where
  obj X := @of X (HeytingAlgebra.toSemiHeytingAlgebra X)
  map f := @ofHom _ _ (HeytingAlgebra.toSemiHeytingAlgebra _)
    (HeytingAlgebra.toSemiHeytingAlgebra _) (HeytingHom.toSemiHeytingHom f.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Underlying carrier type of `heytingFunctor.obj X`. -/
theorem coe_heytingFunctor_obj (X : HeytAlg.{u}) :
    (heytingFunctor.obj X : Type u) = X :=
  rfl

/-- Object action of `heytingFunctor`. -/
theorem heytingFunctor_obj (X : HeytAlg.{u}) :
    heytingFunctor.obj X = @of X (HeytingAlgebra.toSemiHeytingAlgebra X) :=
  rfl

/-- Morphism action of `heytingFunctor`. -/
@[simp]
lemma heytingFunctor_map {X Y : HeytAlg.{u}} (f : X ⟶ Y) :
    heytingFunctor.map f = @ofHom _ _ (HeytingAlgebra.toSemiHeytingAlgebra _)
      (HeytingAlgebra.toSemiHeytingAlgebra _) (HeytingHom.toSemiHeytingHom f.hom) :=
  rfl

/-- Pointwise evaluation of `heytingFunctor.map f`. -/
lemma heytingFunctor_map_apply {X Y : HeytAlg.{u}} (f : X ⟶ Y) (x : X) :
    (heytingFunctor.map f) x = f x :=
  rfl

/-- `heytingFunctor` is faithful. -/
instance instFaithfulHeytingFunctor : heytingFunctor.{u}.Faithful where
  map_injective {X Y f₁ f₂} h := by
    ext x
    exact ConcreteCategory.congr_hom h x

/-- `heytingFunctor` is full. -/
instance instFullHeytingFunctor : heytingFunctor.{u}.Full where
  map_surjective {X Y} g := by
    let _ := HeytingAlgebra.toSemiHeytingAlgebra X
    let _ := HeytingAlgebra.toSemiHeytingAlgebra Y
    let g' : SemiHeytingHom X Y := g.hom
    let f : HeytingHom X Y :=
      { toFun := g'
        map_sup' := map_sup g'
        map_inf' := map_inf g'
        map_bot' := map_bot g'
        map_himp' := fun a b ↦ by
          have hm :
              g' (SemiHeytingAlgebra.himp a b) = SemiHeytingAlgebra.himp (g' a) (g' b) :=
            SemiHeytingHomClass.map_himp g' a b
          rwa [HeytingAlgebra.himp_toSemiHeytingAlgebra,
            HeytingAlgebra.himp_toSemiHeytingAlgebra] at hm }
    refine ⟨HeytAlg.ofHom f, ?_⟩
    ext x
    rfl

/-- Every Heyting algebra viewed in `SemiHeytAlg` satisfies the Heyting axiom `(H)`. -/
theorem isHeyting_heytingFunctor_obj (H : HeytAlg.{u}) :
    SemiHeytingAlgebra.IsHeyting (heytingFunctor.obj H) :=
  HeytingAlgebra.isHeyting_toSemiHeytingAlgebra H

/-- Compatibility of `heytingFunctor` with the forgetful functors to `BddLat`. -/
theorem heytingFunctor_comp_forget₂_bddLat :
    heytingFunctor.{u} ⋙ forget₂ SemiHeytAlg BddLat =
      forget₂ HeytAlg BddDistLat ⋙ forget₂ BddDistLat BddLat :=
  rfl

end SemiHeytAlg

/-! ### The category of dually hemimorphic semi-Heyting algebras -/

/-- The bundled category of dually hemimorphic semi-Heyting algebras and
`DuallyHemimorphicSemiHeytingHom` morphisms. -/
structure DuallyHemimorphicSemiHeytAlg where
  /-- The underlying dually hemimorphic semi-Heyting algebra carrier type. -/
  carrier : Type*
  /-- The dually hemimorphic semi-Heyting algebra structure on the carrier. -/
  [str : DuallyHemimorphicSemiHeyting carrier]

attribute [instance] DuallyHemimorphicSemiHeytAlg.str

initialize_simps_projections DuallyHemimorphicSemiHeytAlg (carrier → coe, -str)

namespace DuallyHemimorphicSemiHeytAlg

/-- Coercion from a bundled `DuallyHemimorphicSemiHeytAlg` to its underlying carrier type. -/
instance : CoeSort DuallyHemimorphicSemiHeytAlg (Type _) :=
  ⟨DuallyHemimorphicSemiHeytAlg.carrier⟩

attribute [coe] DuallyHemimorphicSemiHeytAlg.carrier

/-- Construct a bundled `DuallyHemimorphicSemiHeytAlg` from a type equipped with
`DuallyHemimorphicSemiHeyting`. -/
abbrev of (X : Type*) [DuallyHemimorphicSemiHeyting X] : DuallyHemimorphicSemiHeytAlg := ⟨X⟩

/-- The type of morphisms in `DuallyHemimorphicSemiHeytAlg`. -/
@[ext]
structure Hom (X Y : DuallyHemimorphicSemiHeytAlg.{u}) where
  /-- Internal morphism wrapper; prefer `DuallyHemimorphicSemiHeytAlg.ofHom`. -/
  _mkInternal ::
  /-- The underlying `DuallyHemimorphicSemiHeytingHom`. -/
  hom' : DuallyHemimorphicSemiHeytingHom X Y

/-- Category structure on `DuallyHemimorphicSemiHeytAlg.{u}`. -/
instance : Category DuallyHemimorphicSemiHeytAlg.{u} where
  Hom X Y := Hom X Y
  id X := ⟨DuallyHemimorphicSemiHeytingHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Concrete category structure on `DuallyHemimorphicSemiHeytAlg` over
`DuallyHemimorphicSemiHeytingHom`. -/
instance : ConcreteCategory DuallyHemimorphicSemiHeytAlg
    (DuallyHemimorphicSemiHeytingHom · ·) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Turn a morphism in `DuallyHemimorphicSemiHeytAlg` back into a
`DuallyHemimorphicSemiHeytingHom`. -/
abbrev Hom.hom {X Y : DuallyHemimorphicSemiHeytAlg.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := DuallyHemimorphicSemiHeytAlg) f

/-- Typecheck a `DuallyHemimorphicSemiHeytingHom` as a morphism in
`DuallyHemimorphicSemiHeytAlg`. -/
abbrev ofHom {X Y : Type u} [DuallyHemimorphicSemiHeyting X] [DuallyHemimorphicSemiHeyting Y]
    (f : DuallyHemimorphicSemiHeytingHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := DuallyHemimorphicSemiHeytAlg) f

/-- Use the `ConcreteCategory.hom` projection for `@[simps]` lemmas. -/
@[expose]
def Hom.Simps.hom (X Y : DuallyHemimorphicSemiHeytAlg.{u}) (f : Hom X Y) :=
  f.hom

initialize_simps_projections Hom (hom' → hom)

@[simp]
lemma coe_id {X : DuallyHemimorphicSemiHeytAlg} : (𝟙 X : X → X) = id := rfl

@[simp]
lemma coe_comp {X Y Z : DuallyHemimorphicSemiHeytAlg} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f := rfl

@[simp]
lemma forget_map {X Y : DuallyHemimorphicSemiHeytAlg} (f : X ⟶ Y) :
    (forget DuallyHemimorphicSemiHeytAlg).map f = (f : _ → _) := rfl

/-- Pointwise extensionality for morphisms in `DuallyHemimorphicSemiHeytAlg`. -/
@[ext]
lemma ext {X Y : DuallyHemimorphicSemiHeytAlg} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Underlying type of `DuallyHemimorphicSemiHeytAlg.of X`. -/
theorem coe_of (X : Type u) [DuallyHemimorphicSemiHeyting X] :
    (DuallyHemimorphicSemiHeytAlg.of X : Type u) = X := rfl

@[simp]
lemma hom_id {X : DuallyHemimorphicSemiHeytAlg} :
    (𝟙 X : X ⟶ X).hom = DuallyHemimorphicSemiHeytingHom.id _ := rfl

/-- Action of the identity morphism in `DuallyHemimorphicSemiHeytAlg`. -/
lemma id_apply (X : DuallyHemimorphicSemiHeytAlg) (x : X) : (𝟙 X : X ⟶ X) x = x := by simp

@[simp]
lemma hom_comp {X Y Z : DuallyHemimorphicSemiHeytAlg} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Action of a composite morphism in `DuallyHemimorphicSemiHeytAlg`. -/
lemma comp_apply {X Y Z : DuallyHemimorphicSemiHeytAlg} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := by simp

/-- Extensionality via underlying `DuallyHemimorphicSemiHeytingHom`s. -/
@[ext]
lemma hom_ext {X Y : DuallyHemimorphicSemiHeytAlg} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp]
lemma hom_ofHom {X Y : Type u} [DuallyHemimorphicSemiHeyting X] [DuallyHemimorphicSemiHeyting Y]
    (f : DuallyHemimorphicSemiHeytingHom X Y) : (ofHom f).hom = f :=
  rfl

@[simp]
lemma ofHom_hom {X Y : DuallyHemimorphicSemiHeytAlg} (f : X ⟶ Y) :
    ofHom (Hom.hom f) = f := rfl

@[simp]
lemma ofHom_id {X : Type u} [DuallyHemimorphicSemiHeyting X] :
    ofHom (DuallyHemimorphicSemiHeytingHom.id _) = 𝟙 (of X) := rfl

@[simp]
lemma ofHom_comp {X Y Z : Type u} [DuallyHemimorphicSemiHeyting X]
    [DuallyHemimorphicSemiHeyting Y] [DuallyHemimorphicSemiHeyting Z]
    (f : DuallyHemimorphicSemiHeytingHom X Y) (g : DuallyHemimorphicSemiHeytingHom Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  rfl

/-- Action of `ofHom f` on an element. -/
lemma ofHom_apply {X Y : Type u} [DuallyHemimorphicSemiHeyting X] [DuallyHemimorphicSemiHeyting Y]
    (f : DuallyHemimorphicSemiHeytingHom X Y) (x : X) : (ofHom f) x = f x := rfl

/-- Left cancellation for an isomorphism in `DuallyHemimorphicSemiHeytAlg`. -/
lemma inv_hom_apply {X Y : DuallyHemimorphicSemiHeytAlg} (e : X ≅ Y) (x : X) :
    e.inv (e.hom x) = x := by
  simp

/-- Right cancellation for an isomorphism in `DuallyHemimorphicSemiHeytAlg`. -/
lemma hom_inv_apply {X Y : DuallyHemimorphicSemiHeytAlg} (e : X ≅ Y) (y : Y) :
    e.hom (e.inv y) = y := by
  simp

/-- `DuallyHemimorphicSemiHeytAlg` is inhabited by the terminal Boolean algebra on `PUnit`. -/
instance : Inhabited DuallyHemimorphicSemiHeytAlg :=
  ⟨@of PUnit (BooleanAlgebra.toDuallyHemimorphicSemiHeyting PUnit)⟩

/-- Forgetful functor from `DuallyHemimorphicSemiHeytAlg` to `SemiHeytAlg`. -/
instance hasForgetToSemiHeytAlg :
    HasForget₂ DuallyHemimorphicSemiHeytAlg SemiHeytAlg where
  forget₂.obj X := SemiHeytAlg.of X
  forget₂.map f := SemiHeytAlg.ofHom f.hom.toSemiHeytingHom

/-- Underlying carrier type of `(forget₂ DuallyHemimorphicSemiHeytAlg SemiHeytAlg).obj X`. -/
@[simp]
lemma coe_forget₂_semiHeytAlg (X : DuallyHemimorphicSemiHeytAlg) :
    ↥((forget₂ DuallyHemimorphicSemiHeytAlg SemiHeytAlg).obj X) = ↥X :=
  rfl

/-- Underlying semi-Heyting homomorphism of
`(forget₂ DuallyHemimorphicSemiHeytAlg SemiHeytAlg).map f`. -/
lemma forget₂_semiHeytAlg_map_hom {X Y : DuallyHemimorphicSemiHeytAlg} (f : X ⟶ Y) :
    ((forget₂ DuallyHemimorphicSemiHeytAlg SemiHeytAlg).map f).hom =
      f.hom.toSemiHeytingHom :=
  rfl

/-- Construct an isomorphism in `DuallyHemimorphicSemiHeytAlg` from a
`DuallyHemimorphicSemiHeytingEquiv`. -/
@[expose, simps]
def Iso.mk {α β : DuallyHemimorphicSemiHeytAlg.{u}}
    (e : DuallyHemimorphicSemiHeytingEquiv α β) : α ≅ β where
  hom := ofHom e.toDuallyHemimorphicSemiHeytingHom
  inv := ofHom e.symm.toDuallyHemimorphicSemiHeytingHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Extract a `DuallyHemimorphicSemiHeytingEquiv` from an isomorphism in
`DuallyHemimorphicSemiHeytAlg`. -/
@[expose]
def Iso.toDuallyHemimorphicSemiHeytingEquiv {α β : DuallyHemimorphicSemiHeytAlg.{u}}
    (e : α ≅ β) : DuallyHemimorphicSemiHeytingEquiv α β where
  toFun := e.hom
  invFun := e.inv
  left_inv := inv_hom_apply e
  right_inv := hom_inv_apply e
  map_rel_iff' {a b} :=
    ⟨fun h ↦ by
      have h' := OrderHomClass.mono e.inv.hom h
      simpa [inv_hom_apply] using h',
      fun h ↦ OrderHomClass.mono e.hom.hom h⟩
  map_himp' a b := SemiHeytingHomClass.map_himp e.hom.hom a b
  map_dhNeg' a := map_dhNeg e.hom.hom a

@[simp]
lemma Iso.toDuallyHemimorphicSemiHeytingEquiv_apply {α β : DuallyHemimorphicSemiHeytAlg.{u}}
    (e : α ≅ β) (x : α) :
    Iso.toDuallyHemimorphicSemiHeytingEquiv e x = e.hom x :=
  rfl

@[simp]
lemma Iso.toDuallyHemimorphicSemiHeytingEquiv_symm_apply {α β : DuallyHemimorphicSemiHeytAlg.{u}}
    (e : α ≅ β) (y : β) :
    (Iso.toDuallyHemimorphicSemiHeytingEquiv e).symm y = e.inv y :=
  rfl

/-- Equivalence between categorical isomorphisms in `DuallyHemimorphicSemiHeytAlg` and
`DuallyHemimorphicSemiHeytingEquiv`s. -/
@[expose]
def Iso.equivDuallyHemimorphicSemiHeytingEquiv
    {α β : DuallyHemimorphicSemiHeytAlg.{u}} :
    (α ≅ β) ≃ DuallyHemimorphicSemiHeytingEquiv α β where
  toFun := Iso.toDuallyHemimorphicSemiHeytingEquiv
  invFun := Iso.mk
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

end DuallyHemimorphicSemiHeytAlg

/-! ### Isomorphism invariance of `(H)` and concrete non-Heyting witnesses -/

namespace SemiHeytAlg

/-- The Heyting property `SemiHeytingAlgebra.IsHeyting` is preserved along isomorphisms in
`SemiHeytAlg`. -/
theorem isHeyting_of_iso {X Y : SemiHeytAlg.{u}} (e : X ≅ Y)
    (hX : SemiHeytingAlgebra.IsHeyting X) : SemiHeytingAlgebra.IsHeyting Y := by
  rw [SemiHeytingAlgebra.isHeyting_iff]
  intro y₁ y₂
  have hx : SemiHeytingAlgebra.himp (e.inv y₁ ⊓ e.inv y₂) (e.inv y₁) = ⊤ :=
    (SemiHeytingAlgebra.isHeyting_iff X).mp hX (e.inv y₁) (e.inv y₂)
  have hmap := congrArg (e.hom : X → Y) hx
  rw [SemiHeytingHomClass.map_himp e.hom.hom, map_inf e.hom.hom, map_top e.hom.hom] at hmap
  simpa [hom_inv_apply] using hmap

/-- Isomorphic semi-Heyting algebras satisfy `(H)` simultaneously. -/
theorem isHeyting_iff_of_iso {X Y : SemiHeytAlg.{u}} (e : X ≅ Y) :
    SemiHeytingAlgebra.IsHeyting X ↔ SemiHeytingAlgebra.IsHeyting Y :=
  ⟨isHeyting_of_iso e, isHeyting_of_iso e.symm⟩

/-- The bundled two-element non-Heyting semi-Heyting algebra `SemiHeytAlg.of NonHeytingTwo` does
not satisfy the Heyting axiom `(H)`. -/
theorem not_isHeyting_nonHeytingTwo :
    ¬ SemiHeytingAlgebra.IsHeyting (of NonHeytingTwo) :=
  NonHeytingTwo.not_isHeyting

/-- No Heyting algebra is isomorphic in `SemiHeytAlg` to `SemiHeytAlg.of NonHeytingTwo`. -/
theorem isEmpty_iso_heytingFunctor_nonHeytingTwo (H : HeytAlg.{0}) :
    IsEmpty (heytingFunctor.obj H ≅ of NonHeytingTwo) :=
  ⟨fun e ↦ not_isHeyting_nonHeytingTwo (isHeyting_of_iso e (isHeyting_heytingFunctor_obj H))⟩

end SemiHeytAlg

namespace DuallyHemimorphicSemiHeytAlg

/-- Forgetting the dual hemimorphism on `DuallyHemimorphicSemiHeytAlg.of NonHeytingTwo` recovers
`SemiHeytAlg.of NonHeytingTwo`. -/
theorem forget₂_nonHeytingTwo :
    (forget₂ DuallyHemimorphicSemiHeytAlg SemiHeytAlg).obj (of NonHeytingTwo) =
      SemiHeytAlg.of NonHeytingTwo :=
  rfl

/-- `DuallyHemimorphicSemiHeytAlg.of NonHeytingTwo` does not satisfy the Heyting axiom `(H)`. -/
theorem not_isHeyting_nonHeytingTwo :
    ¬ SemiHeytingAlgebra.IsHeyting (of NonHeytingTwo) :=
  NonHeytingTwo.not_isHeyting

end DuallyHemimorphicSemiHeytAlg

end PaperLib
