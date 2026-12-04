module

public import PaperLib.CategoryTheory.Functor.PolynomialDirichlet
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Polynomial Coalgebras, the Store Comonad, and the Monoidal Core Groupoid

This module develops three closely linked constructions for polynomial functors:

1. **The monoidal core groupoid `MonoidalCore C` and `SetIso`**: a thin wrapper around a category
   `C` whose morphisms are isomorphisms in `C`, avoiding orphan global instances on Mathlib's
   `CategoryTheory.Core C`. When `C` is monoidal (resp. braided, symmetric), `MonoidalCore C`
   inherits a canonical monoidal (resp. braided, symmetric) groupoid structure with a strong
   symmetric monoidal faithful inclusion `MonoidalCore.inclusion : MonoidalCore C ⥤ C`, and is
   canonically equivalent to `Core C`. Specializing to `Type u` gives the symmetric monoidal
   groupoid `SetIso.{u} := MonoidalCore (Type u)` of types and bijections.
2. **The store comonad and store functor**: for a type `S : Type u`, the polynomial functor
   `store S = ⟨S, fun _ ↦ S⟩` represents $S y^S$, carries the canonical `storeComonad S` on
   `Type u` isomorphic to the comonad of the product-exponential adjunction
   `Types.tensorProductAdjunction S`, and assembles into a strong symmetric monoidal functor
   `storeFunctor : SetIso.{u} ⥤ PolynomialFunctor.{u, u}` with respect to the Cartesian product
   on `SetIso` and the Dirichlet tensor product on `PolynomialFunctor`.
3. **Polynomial coalgebras (`PolyCoalg`)**: coalgebras of the polynomial endofunctor `P.eval` on
   `Type u`. We establish the natural bijection `coalgEquivStoreHom` between `P`-coalgebra
   structures on `S` and polynomial morphisms `store S ⟶ P` (natural in both `P` and `S : SetIso`),
   identify `yon`-coalgebras with endomaps and their discrete trajectories `yonTrajectory`, build
   the functorial change-of-interface `PolyCoalg.map` and `coalgCatFunctor`, and construct the
   monoidal product `PolyCoalg.tensor` with unit `PolyCoalg.unit` and associativity, unitality,
   and braiding isomorphisms.

## Main declarations

* `PaperLib.CategoryTheory.MonoidalCore`, `PaperLib.CategoryTheory.MonoidalCoreHom`,
  `PaperLib.CategoryTheory.MonoidalCore.instGroupoid`,
  `PaperLib.CategoryTheory.MonoidalCore.equivCore`,
  `PaperLib.CategoryTheory.MonoidalCore.instMonoidalCategory`,
  `PaperLib.CategoryTheory.MonoidalCore.instBraidedCategory`,
  `PaperLib.CategoryTheory.MonoidalCore.instSymmetricCategory`,
  `PaperLib.CategoryTheory.MonoidalCore.inclusion`, `PaperLib.CategoryTheory.SetIso`:
  the monoidal core groupoid and its specialization to `Type u`.
* `PaperLib.CategoryTheory.PolynomialFunctor.store`,
  `PaperLib.CategoryTheory.PolynomialFunctor.storeComonad`,
  `PaperLib.CategoryTheory.PolynomialFunctor.storeComonadIsoAdjunction`,
  `PaperLib.CategoryTheory.PolynomialFunctor.storeFunctor`,
  `PaperLib.CategoryTheory.PolynomialFunctor.instMonoidalStoreFunctor`,
  `PaperLib.CategoryTheory.PolynomialFunctor.instBraidedStoreFunctor`:
  the store polynomial functor, store comonad, and strong symmetric monoidal store functor.
* `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg`,
  `PaperLib.CategoryTheory.PolynomialFunctor.coalgEquivStoreHom`,
  `PaperLib.CategoryTheory.PolynomialFunctor.coalgEquivStoreHom_natural_poly`,
  `PaperLib.CategoryTheory.PolynomialFunctor.coalgEquivStoreHom_natural_iso`:
  polynomial coalgebras and their doubly natural representation via morphisms out of `store`.
* `PaperLib.CategoryTheory.PolynomialFunctor.yonCoalgOfEndo`,
  `PaperLib.CategoryTheory.PolynomialFunctor.yonCoalgEquivEndo`,
  `PaperLib.CategoryTheory.PolynomialFunctor.yonTrajectory`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.yonHom_trajectory`:
  `yon`-coalgebras as discrete dynamical systems and trajectory equivariance.
* `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.map`,
  `PaperLib.CategoryTheory.PolynomialFunctor.coalgCatFunctor`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.unit`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.tensor`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.tensorHom`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.associatorIso`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.leftUnitorIso`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.rightUnitorIso`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.braidingIso`:
  functoriality into `Cat` and the symmetric monoidal product of polynomial coalgebras.
* `PaperLib.CategoryTheory.PolynomialFunctor.boolToggleCoalg`,
  `PaperLib.CategoryTheory.PolynomialFunctor.natSuccYonCoalg`,
  `PaperLib.CategoryTheory.PolynomialFunctor.yonTrajectory_natSucc`:
  non-degenerate witnesses on `Bool` and `ℕ`.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

open _root_.CategoryTheory
open MonoidalCategory BraidedCategory

public section

universe v u w

namespace PaperLib.CategoryTheory

/-! ### Section 1: The Monoidal Core Groupoid and `SetIso` -/

/-- A thin wrapper around a category `C` carrying the core groupoid structure together with
monoidal, braided, and symmetric monoidal instances inherited from `C`, avoiding orphan global
instances on `CategoryTheory.Core C`. -/
structure MonoidalCore (C : Type u) where
  /-- The underlying object in `C`. -/
  of : C

/-- Morphisms in `MonoidalCore C` are isomorphisms between the underlying objects in `C`. -/
@[ext]
structure MonoidalCoreHom {C : Type u} [Category.{v} C] (X Y : MonoidalCore C) where
  /-- The underlying isomorphism in `C`. -/
  iso : X.of ≅ Y.of

namespace MonoidalCore

/-- Equivalence on types of objects between `MonoidalCore C` and `C`. -/
@[expose] def objEquiv (C : Type u) : MonoidalCore C ≃ C where
  toFun := MonoidalCore.of
  invFun := MonoidalCore.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma objEquiv_apply {C : Type u} (X : MonoidalCore C) :
    objEquiv C X = X.of := rfl

@[simp, grind =] lemma objEquiv_symm_apply {C : Type u} (X : C) :
    (objEquiv C).symm X = ⟨X⟩ := rfl

/-- Equivalence on types of objects between `MonoidalCore C` and `Core C`. -/
@[expose] def objEquivCore (C : Type u) : MonoidalCore C ≃ Core C where
  toFun X := ⟨X.of⟩
  invFun X := ⟨X.of⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma objEquivCore_apply {C : Type u} (X : MonoidalCore C) :
    (objEquivCore C X).of = X.of := rfl

@[simp, grind =] lemma objEquivCore_symm_apply {C : Type u} (X : Core C) :
    ((objEquivCore C).symm X).of = X.of := rfl

section Groupoid

variable {C : Type u} [Category.{v} C]

/-- The groupoid structure on `MonoidalCore C` whose morphisms are isomorphisms in `C`. -/
instance instGroupoid : Groupoid.{v} (MonoidalCore C) where
  Hom X Y := MonoidalCoreHom X Y
  id X := ⟨Iso.refl X.of⟩
  comp f g := ⟨f.iso ≪≫ g.iso⟩
  inv f := ⟨f.iso.symm⟩
  id_comp f := by apply MonoidalCoreHom.ext; exact Iso.refl_trans f.iso
  comp_id f := by apply MonoidalCoreHom.ext; exact Iso.trans_refl f.iso
  assoc f g h := by apply MonoidalCoreHom.ext; exact Iso.trans_assoc f.iso g.iso h.iso
  inv_comp f := by apply MonoidalCoreHom.ext; exact Iso.symm_self_id f.iso
  comp_inv f := by apply MonoidalCoreHom.ext; exact Iso.self_symm_id f.iso

/-- Extensionality for morphisms in `MonoidalCore C` via underlying forward morphisms in `C`. -/
@[ext]
lemma hom_ext {X Y : MonoidalCore C} {f g : X ⟶ Y} (h : f.iso.hom = g.iso.hom) : f = g :=
  MonoidalCoreHom.ext (Iso.ext h)

@[simp, grind =] lemma id_iso (X : MonoidalCore C) : (𝟙 X : X ⟶ X).iso = Iso.refl X.of := rfl

@[simp, grind =] lemma comp_iso {X Y Z : MonoidalCore C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).iso = f.iso ≪≫ g.iso := rfl

@[simp, grind =] lemma inv_iso {X Y : MonoidalCore C} (f : X ⟶ Y) :
    (Groupoid.inv f).iso = f.iso.symm := rfl

/-- Construct an isomorphism in `MonoidalCore C` from an isomorphism of underlying objects in `C`.
-/
@[expose] def isoMk {X Y : MonoidalCore C} (e : X.of ≅ Y.of) : X ≅ Y where
  hom := ⟨e⟩
  inv := ⟨e.symm⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp, grind =] lemma isoMk_hom_iso {X Y : MonoidalCore C} (e : X.of ≅ Y.of) :
    (isoMk e).hom.iso = e := rfl

@[simp, grind =] lemma isoMk_inv_iso {X Y : MonoidalCore C} (e : X.of ≅ Y.of) :
    (isoMk e).inv.iso = e.symm := rfl

variable (C)

/-- Canonical functor from `MonoidalCore C` to Mathlib's `Core C`. -/
@[expose] def toCore : MonoidalCore C ⥤ Core C where
  obj X := ⟨X.of⟩
  map f := ⟨f.iso⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =] lemma toCore_obj (X : MonoidalCore C) : (toCore C).obj X = ⟨X.of⟩ := rfl

@[simp, grind =] lemma toCore_map_iso {X Y : MonoidalCore C} (f : X ⟶ Y) :
    ((toCore C).map f).iso = f.iso := rfl

/-- Canonical functor from Mathlib's `Core C` to `MonoidalCore C`. -/
@[expose] def ofCore : Core C ⥤ MonoidalCore C where
  obj X := ⟨X.of⟩
  map f := ⟨f.iso⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =] lemma ofCore_obj (X : Core C) : (ofCore C).obj X = ⟨X.of⟩ := rfl

@[simp, grind =] lemma ofCore_map_iso {X Y : Core C} (f : X ⟶ Y) :
    ((ofCore C).map f).iso = f.iso := rfl

/-- `MonoidalCore C` is canonically equivalent to Mathlib's `Core C`. -/
@[expose] def equivCore : MonoidalCore C ≌ Core C where
  functor := toCore C
  inverse := ofCore C
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun f ↦ MonoidalCore.hom_ext
      ((Category.comp_id f.iso.hom).trans (Category.id_comp f.iso.hom).symm))
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun f ↦ Core.hom_ext
      ((Category.comp_id f.iso.hom).trans (Category.id_comp f.iso.hom).symm))
  functor_unitIso_comp X := Core.hom_ext (Category.id_comp (𝟙 X.of))

/-- Faithful inclusion functor `MonoidalCore C ⥤ C` forgetting invertibility of morphisms. -/
@[expose] def inclusion : MonoidalCore C ⥤ C where
  obj X := X.of
  map f := f.iso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =] lemma inclusion_obj (X : MonoidalCore C) : (inclusion C).obj X = X.of := rfl

@[simp, grind =] lemma inclusion_map {X Y : MonoidalCore C} (f : X ⟶ Y) :
    (inclusion C).map f = f.iso.hom := rfl

instance instFaithfulInclusion : (inclusion C).Faithful where
  map_injective h := hom_ext h

end Groupoid

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- Tensor product of objects in `MonoidalCore C`. -/
@[expose] def tensorObj (X Y : MonoidalCore C) : MonoidalCore C := ⟨X.of ⊗ Y.of⟩

/-- Definitional unfolding of `MonoidalCore.tensorObj`. -/
lemma tensorObj_def (X Y : MonoidalCore C) : tensorObj X Y = ⟨X.of ⊗ Y.of⟩ := rfl

/-- Left whiskering in `MonoidalCore C`. -/
@[expose] def whiskerLeft (X : MonoidalCore C) {Y₁ Y₂ : MonoidalCore C} (g : Y₁ ⟶ Y₂) :
    tensorObj X Y₁ ⟶ tensorObj X Y₂ :=
  ⟨MonoidalCategory.whiskerLeftIso X.of g.iso⟩

/-- Right whiskering in `MonoidalCore C`. -/
@[expose] def whiskerRight {X₁ X₂ : MonoidalCore C} (f : X₁ ⟶ X₂) (Y : MonoidalCore C) :
    tensorObj X₁ Y ⟶ tensorObj X₂ Y :=
  ⟨MonoidalCategory.whiskerRightIso f.iso Y.of⟩

/-- Tensor product of morphisms in `MonoidalCore C`. -/
@[expose] def tensorHom {X₁ Y₁ X₂ Y₂ : MonoidalCore C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
  ⟨MonoidalCategory.tensorIso f.iso g.iso⟩

/-- Monoidal category structure on `MonoidalCore C` inherited from `[MonoidalCategory C]`. -/
instance instMonoidalCategory : MonoidalCategory.{v} (MonoidalCore C) where
  tensorObj := tensorObj
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorHom := tensorHom
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := isoMk (α_ X.of Y.of Z.of)
  leftUnitor X := isoMk (λ_ X.of)
  rightUnitor X := isoMk (ρ_ X.of)
  tensorHom_def f g := hom_ext (MonoidalCategory.tensorHom_def f.iso.hom g.iso.hom)
  id_tensorHom_id X Y := hom_ext (MonoidalCategory.id_tensorHom_id X.of Y.of)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.iso.hom f₂.iso.hom g₁.iso.hom g₂.iso.hom)
  whiskerLeft_id X Y := hom_ext (MonoidalCategory.whiskerLeft_id X.of Y.of)
  id_whiskerRight X Y := hom_ext (MonoidalCategory.id_whiskerRight X.of Y.of)
  associator_naturality f g h :=
    hom_ext (MonoidalCategory.associator_naturality f.iso.hom g.iso.hom h.iso.hom)
  leftUnitor_naturality f := hom_ext (MonoidalCategory.leftUnitor_naturality f.iso.hom)
  rightUnitor_naturality f := hom_ext (MonoidalCategory.rightUnitor_naturality f.iso.hom)
  pentagon W X Y Z := hom_ext (MonoidalCategory.pentagon W.of X.of Y.of Z.of)
  triangle X Y := hom_ext (MonoidalCategory.triangle X.of Y.of)

@[simp, grind =] lemma tensorObj_of (X Y : MonoidalCore C) : (X ⊗ Y).of = X.of ⊗ Y.of := rfl

@[simp, grind =] lemma tensorUnit_of : (𝟙_ (MonoidalCore C)).of = 𝟙_ C := rfl

@[simp, grind =] lemma tensorHom_iso {X₁ Y₁ X₂ Y₂ : MonoidalCore C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).iso = MonoidalCategory.tensorIso f.iso g.iso := rfl

@[simp, grind =] lemma whiskerLeft_iso (X : MonoidalCore C) {Y₁ Y₂ : MonoidalCore C}
    (g : Y₁ ⟶ Y₂) : (X ◁ g).iso = MonoidalCategory.whiskerLeftIso X.of g.iso := rfl

@[simp, grind =] lemma whiskerRight_iso {X₁ X₂ : MonoidalCore C} (f : X₁ ⟶ X₂)
    (Y : MonoidalCore C) : (f ▷ Y).iso = MonoidalCategory.whiskerRightIso f.iso Y.of := rfl

@[simp, grind =] lemma associator_hom_iso (X Y Z : MonoidalCore C) :
    (α_ X Y Z).hom.iso = α_ X.of Y.of Z.of := rfl

@[simp, grind =] lemma associator_inv_iso (X Y Z : MonoidalCore C) :
    (α_ X Y Z).inv.iso = (α_ X.of Y.of Z.of).symm := rfl

@[simp, grind =] lemma leftUnitor_hom_iso (X : MonoidalCore C) :
    (λ_ X).hom.iso = λ_ X.of := rfl

@[simp, grind =] lemma leftUnitor_inv_iso (X : MonoidalCore C) :
    (λ_ X).inv.iso = (λ_ X.of).symm := rfl

@[simp, grind =] lemma rightUnitor_hom_iso (X : MonoidalCore C) :
    (ρ_ X).hom.iso = ρ_ X.of := rfl

@[simp, grind =] lemma rightUnitor_inv_iso (X : MonoidalCore C) :
    (ρ_ X).inv.iso = (ρ_ X.of).symm := rfl

variable (C)

/-- `MonoidalCore.inclusion C` is a strict (hence strong) monoidal functor. -/
instance instMonoidalInclusion : (inclusion C).Monoidal where
  ε := 𝟙 (𝟙_ C)
  μ _ _ := 𝟙 _
  η := 𝟙 (𝟙_ C)
  δ _ _ := 𝟙 _
  μ_natural_left _ _ := by simp
  μ_natural_right _ _ := by simp
  associativity _ _ _ := by simp
  left_unitality _ := by simp
  right_unitality _ := by simp
  δ_natural_left _ _ := by simp
  δ_natural_right _ _ := by simp
  oplax_associativity _ _ _ := by simp
  oplax_left_unitality _ := by simp
  oplax_right_unitality _ := by simp
  ε_η := by simp
  η_ε := by simp
  μ_δ _ _ := by simp
  δ_μ _ _ := by simp

@[simp] lemma inclusion_ε : Functor.LaxMonoidal.ε (inclusion C) = 𝟙 (𝟙_ C) := rfl

@[simp] lemma inclusion_η : Functor.OplaxMonoidal.η (inclusion C) = 𝟙 (𝟙_ C) := rfl

@[simp] lemma inclusion_μ (X Y : MonoidalCore C) :
    Functor.LaxMonoidal.μ (inclusion C) X Y = 𝟙 (X.of ⊗ Y.of) := rfl

@[simp] lemma inclusion_δ (X Y : MonoidalCore C) :
    Functor.OplaxMonoidal.δ (inclusion C) X Y = 𝟙 (X.of ⊗ Y.of) := rfl

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

/-- Braided monoidal category structure on `MonoidalCore C` inherited from `[BraidedCategory C]`.
-/
instance instBraidedCategory : BraidedCategory.{v} (MonoidalCore C) where
  braiding X Y := isoMk (β_ X.of Y.of)
  braiding_naturality_right X _ _ f :=
    hom_ext (BraidedCategory.braiding_naturality_right X.of f.iso.hom)
  braiding_naturality_left f Y :=
    hom_ext (BraidedCategory.braiding_naturality_left f.iso.hom Y.of)
  hexagon_forward X Y Z := hom_ext (BraidedCategory.hexagon_forward X.of Y.of Z.of)
  hexagon_reverse X Y Z := hom_ext (BraidedCategory.hexagon_reverse X.of Y.of Z.of)

@[simp, grind =] lemma braiding_hom_iso (X Y : MonoidalCore C) :
    (β_ X Y).hom.iso = β_ X.of Y.of := rfl

@[simp, grind =] lemma braiding_inv_iso (X Y : MonoidalCore C) :
    (β_ X Y).inv.iso = (β_ X.of Y.of).symm := rfl

variable (C)

/-- `MonoidalCore.inclusion C` is a braided (hence symmetric) strong monoidal functor. -/
instance instBraidedInclusion : (inclusion C).Braided where
  braided X Y := by simp

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory.{v} C]

/-- Symmetric monoidal category structure on `MonoidalCore C` inherited from
`[SymmetricCategory C]`. -/
instance instSymmetricCategory : SymmetricCategory.{v} (MonoidalCore C) where
  symmetry X Y := hom_ext (SymmetricCategory.symmetry X.of Y.of)

end Symmetric

end MonoidalCore

/-- The symmetric monoidal groupoid of types in universe `u` and bijections, defined as the
monoidal core of `Type u`. -/
abbrev SetIso := MonoidalCore (Type u)

namespace SetIso

/-- Promote a type `S : Type u` to an object of `SetIso.{u}`. -/
@[expose] def ofType (S : Type u) : SetIso.{u} := ⟨S⟩

@[simp, grind =] lemma ofType_of (S : Type u) : (ofType S).of = S := rfl

/-- Promote an equivalence `e : S.of ≃ T.of` to a morphism `S ⟶ T` in `SetIso.{u}`. -/
@[expose] def ofEquiv {S T : SetIso.{u}} (e : S.of ≃ T.of) : S ⟶ T := ⟨e.toIso⟩

@[simp, grind =] lemma ofEquiv_iso {S T : SetIso.{u}} (e : S.of ≃ T.of) :
    (ofEquiv e).iso = e.toIso := rfl

/-- Applying the forward map of `ofEquiv e` evaluates `e`. -/
lemma ofEquiv_hom_apply {S T : SetIso.{u}} (e : S.of ≃ T.of) (s : S.of) :
    (ofEquiv e).iso.hom s = e s := rfl

/-- Applying the inverse map of `ofEquiv e` evaluates `e.symm`. -/
lemma ofEquiv_inv_apply {S T : SetIso.{u}} (e : S.of ≃ T.of) (t : T.of) :
    (ofEquiv e).iso.inv t = e.symm t := rfl

@[simp] lemma ofEquiv_refl (S : SetIso.{u}) : ofEquiv (Equiv.refl S.of) = 𝟙 S := by
  ext s; rfl

@[simp] lemma ofEquiv_trans {R S T : SetIso.{u}} (e₁ : R.of ≃ S.of) (e₂ : S.of ≃ T.of) :
    ofEquiv (e₁.trans e₂) = ofEquiv e₁ ≫ ofEquiv e₂ := by
  ext r; rfl

@[simp] lemma ofEquiv_symm {S T : SetIso.{u}} (e : S.of ≃ T.of) :
    ofEquiv e.symm = Groupoid.inv (ofEquiv e) := by
  ext t; rfl

/-- Canonical equivalence between morphisms `S ⟶ T` in `SetIso.{u}` and type equivalences
`S.of ≃ T.of`. -/
@[expose] def homEquiv {S T : SetIso.{u}} : (S ⟶ T) ≃ (S.of ≃ T.of) where
  toFun f := f.iso.toEquiv
  invFun e := ofEquiv e
  left_inv f := MonoidalCore.hom_ext (by ext s; rfl)
  right_inv e := by ext s; rfl

@[simp, grind =] lemma homEquiv_apply {S T : SetIso.{u}} (f : S ⟶ T) (s : S.of) :
    homEquiv f s = f.iso.hom s := rfl

@[simp, grind =] lemma homEquiv_symm_apply_iso {S T : SetIso.{u}} (e : S.of ≃ T.of) :
    (homEquiv.symm e).iso = e.toIso := rfl

/-- The underlying type of the tensor product `S ⊗ T` in `SetIso.{u}` is `S.of × T.of`. -/
lemma tensorObj_of_eq_prod (S T : SetIso.{u}) : (S ⊗ T).of = (S.of × T.of) := rfl

/-- The underlying type of the monoidal unit `𝟙_ SetIso.{u}` is `PUnit.{u + 1}`. -/
lemma tensorUnit_of_eq_punit : (𝟙_ SetIso.{u}).of = PUnit.{u + 1} := rfl

end SetIso

/-! ### Section 2: The Store Comonad and Store Functor -/

namespace PolynomialFunctor

/-- The store polynomial functor $S y^S$ for a state type `S : Type u`, with positions `S` and
constant direction fiber `S`. -/
@[expose] def store (S : Type u) : PolynomialFunctor.{u, u} := ⟨S, fun _ ↦ S⟩

/-- Definitional unfolding of `store`. -/
lemma store_def (S : Type u) : store S = ⟨S, fun _ ↦ S⟩ := rfl

@[simp, grind =] lemma store_pos (S : Type u) : (store S).pos = S := rfl

@[simp, grind =] lemma store_dir (S : Type u) (s : (store S).pos) : (store S).dir s = S := rfl

/-- Equivalence identifying `(store S).evalObj X` with the product `S × (S → X)`. -/
@[expose] def evalObjStoreEquiv (S : Type u) (X : Type w) :
    (store S).evalObj X ≃ S × (S → X) where
  toFun p := (p.1, p.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma evalObjStoreEquiv_apply (S : Type u) (X : Type w)
    (p : (store S).evalObj X) : evalObjStoreEquiv S X p = (p.1, p.2) := rfl

@[simp, grind =] lemma evalObjStoreEquiv_symm_apply (S : Type u) (X : Type w) (p : S × (S → X)) :
    (evalObjStoreEquiv S X).symm p = ⟨p.1, p.2⟩ := rfl

/-- The store comonad on `Type u` associated to a state type `S : Type u`, with underlying
endofunctor `(store S).eval`, counit `(s, f) ↦ f s`, and comultiplication
`(s, f) ↦ (s, fun s' ↦ (s', f))`. -/
@[expose] def storeComonad (S : Type u) : Comonad (Type u) where
  toFunctor := (store S).eval.{u, u, u}
  ε :=
    { app := fun _ ↦ ↾fun p ↦ p.2 p.1
      naturality := fun _ _ _ ↦ by ext ⟨_, _⟩; rfl }
  δ :=
    { app := fun _ ↦ ↾fun p ↦ ⟨p.1, fun s' ↦ ⟨s', p.2⟩⟩
      naturality := fun _ _ _ ↦ by ext ⟨_, _⟩; rfl }
  coassoc _ := by ext ⟨_, _⟩; rfl
  left_counit _ := by ext ⟨_, _⟩; rfl
  right_counit _ := by ext ⟨_, _⟩; rfl

/-- The underlying endofunctor of `storeComonad S` is `(store S).eval`. -/
@[simp] lemma storeComonad_toFunctor (S : Type u) :
    ((storeComonad S : Comonad (Type u)) : Type u ⥤ Type u) = (store S).eval.{u, u, u} := rfl

@[simp] lemma storeComonad_ε_app_apply (S X : Type u) (p : (store S).evalObj X) :
    dsimp% (storeComonad S).ε.app X p = p.2 p.1 := rfl

@[simp] lemma storeComonad_δ_app_apply (S X : Type u) (p : (store S).evalObj X) :
    dsimp% (storeComonad S).δ.app X p = ⟨p.1, fun s' ↦ ⟨s', p.2⟩⟩ := rfl

/-- Natural isomorphism between the underlying endofunctor of `storeComonad S` and the endofunctor
of the comonad generated by the product-exponential adjunction `(S × -) ⊣ (S → -)`. -/
@[expose] noncomputable def storeComonadFunctorIsoAdjunction (S : Type u) :
    ((storeComonad S : Comonad (Type u)) : Type u ⥤ Type u) ≅
      ((Types.tensorProductAdjunction S).toComonad : Type u ⥤ Type u) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ↾fun p ↦ (p.1, ↾p.2)
        inv := ↾fun q ↦ ⟨q.1, fun s' ↦ q.2.hom s'⟩
        hom_inv_id := by ext ⟨_, _⟩; rfl
        inv_hom_id := by ext ⟨_, _⟩; rfl })
    (fun _ ↦ by ext ⟨_, _⟩; rfl)

/-- The store comonad `storeComonad S` is canonically isomorphic as a comonad to the comonad
induced by the product-exponential adjunction `Types.tensorProductAdjunction S`. -/
@[expose] noncomputable def storeComonadIsoAdjunction (S : Type u) :
    storeComonad S ≅ (Types.tensorProductAdjunction S).toComonad :=
  ComonadIso.mk (storeComonadFunctorIsoAdjunction S)
    (fun _ ↦ by ext ⟨_, _⟩; rfl)
    (fun _ ↦ by ext ⟨_, _⟩; rfl)

/-- The store functor `SetIso.{u} ⥤ PolynomialFunctor.{u, u}` sending a type `S` to `store S.of`
and a bijection `f : S ⟶ T` to the polynomial morphism $f y^{f^{-1}}$ (`onPos = f.iso.hom`,
`onDir _ = f.iso.inv`). -/
@[expose] def storeFunctor : SetIso.{u} ⥤ PolynomialFunctor.{u, u} where
  obj S := store S.of
  map f := ⟨f.iso.hom, fun _ ↦ f.iso.inv⟩
  map_id _ := hom_ext rfl HEq.rfl
  map_comp _ _ := hom_ext rfl HEq.rfl

@[simp, grind =] lemma storeFunctor_obj (S : SetIso.{u}) :
    storeFunctor.obj S = store S.of := rfl

@[simp, grind =] lemma storeFunctor_map_onPos {S T : SetIso.{u}} (f : S ⟶ T) (s : S.of) :
    (storeFunctor.map f).onPos s = f.iso.hom s := rfl

@[simp, grind =] lemma storeFunctor_map_onDir {S T : SetIso.{u}} (f : S ⟶ T)
    (s : S.of) (t : T.of) : (storeFunctor.map f).onDir s t = f.iso.inv t := rfl

/-- Strong monoidal structure on `storeFunctor : SetIso.{u} ⥤ PolynomialFunctor.{u, u}` sending
the Cartesian product on `SetIso` strictly to the Dirichlet tensor product on `PolynomialFunctor`.
-/
instance instMonoidalStoreFunctor : storeFunctor.{u}.Monoidal where
  ε := ⟨_root_.id, fun _ ↦ _root_.id⟩
  μ _ _ := ⟨_root_.id, fun _ ↦ _root_.id⟩
  η := ⟨_root_.id, fun _ ↦ _root_.id⟩
  δ _ _ := ⟨_root_.id, fun _ ↦ _root_.id⟩
  μ_natural_left _ _ := hom_ext rfl HEq.rfl
  μ_natural_right _ _ := hom_ext rfl HEq.rfl
  associativity _ _ _ := hom_ext rfl HEq.rfl
  left_unitality _ := hom_ext' (fun _ ↦ rfl) fun _ _ ↦ rfl
  right_unitality _ := hom_ext' (fun _ ↦ rfl) fun _ _ ↦ rfl
  δ_natural_left _ _ := hom_ext rfl HEq.rfl
  δ_natural_right _ _ := hom_ext rfl HEq.rfl
  oplax_associativity _ _ _ := hom_ext rfl HEq.rfl
  oplax_left_unitality _ := hom_ext' (fun _ ↦ rfl) fun _ _ ↦ rfl
  oplax_right_unitality _ := hom_ext' (fun _ ↦ rfl) fun _ _ ↦ rfl
  ε_η := hom_ext rfl HEq.rfl
  η_ε := hom_ext rfl HEq.rfl
  μ_δ _ _ := hom_ext rfl HEq.rfl
  δ_μ _ _ := hom_ext rfl HEq.rfl

/-- `storeFunctor` is a strong braided (hence symmetric) monoidal functor. -/
instance instBraidedStoreFunctor : storeFunctor.{u}.Braided where
  braided _ _ := hom_ext rfl HEq.rfl

@[simp, grind =] lemma storeFunctor_ε_onPos (c : (𝟙_ PolynomialFunctor.{u, u}).pos) :
    (Functor.LaxMonoidal.ε storeFunctor.{u}).onPos c = c := rfl

@[simp, grind =] lemma storeFunctor_ε_onDir (c : (𝟙_ PolynomialFunctor.{u, u}).pos)
    (d : (storeFunctor.{u}.obj (𝟙_ SetIso.{u})).dir
      ((Functor.LaxMonoidal.ε storeFunctor.{u}).onPos c)) :
    (Functor.LaxMonoidal.ε storeFunctor.{u}).onDir c d = d := rfl

@[simp, grind =] lemma storeFunctor_η_onPos (c : (storeFunctor.{u}.obj (𝟙_ SetIso.{u})).pos) :
    (Functor.OplaxMonoidal.η storeFunctor.{u}).onPos c = c := rfl

@[simp, grind =] lemma storeFunctor_η_onDir (c : (storeFunctor.{u}.obj (𝟙_ SetIso.{u})).pos)
    (d : (𝟙_ PolynomialFunctor.{u, u}).dir
      ((Functor.OplaxMonoidal.η storeFunctor.{u}).onPos c)) :
    (Functor.OplaxMonoidal.η storeFunctor.{u}).onDir c d = d := rfl

@[simp, grind =] lemma storeFunctor_μ_onPos (S T : SetIso.{u})
    (c : (storeFunctor.obj S ⊗ storeFunctor.obj T).pos) :
    (Functor.LaxMonoidal.μ storeFunctor.{u} S T).onPos c = c := rfl

@[simp, grind =] lemma storeFunctor_μ_onDir (S T : SetIso.{u})
    (c : (storeFunctor.obj S ⊗ storeFunctor.obj T).pos)
    (d : (storeFunctor.obj (S ⊗ T)).dir
      ((Functor.LaxMonoidal.μ storeFunctor.{u} S T).onPos c)) :
    (Functor.LaxMonoidal.μ storeFunctor.{u} S T).onDir c d = d := rfl

@[simp, grind =] lemma storeFunctor_δ_onPos (S T : SetIso.{u})
    (c : (storeFunctor.obj (S ⊗ T)).pos) :
    (Functor.OplaxMonoidal.δ storeFunctor.{u} S T).onPos c = c := rfl

@[simp, grind =] lemma storeFunctor_δ_onDir (S T : SetIso.{u})
    (c : (storeFunctor.obj (S ⊗ T)).pos)
    (d : (storeFunctor.obj S ⊗ storeFunctor.obj T).dir
      ((Functor.OplaxMonoidal.δ storeFunctor.{u} S T).onPos c)) :
    (Functor.OplaxMonoidal.δ storeFunctor.{u} S T).onDir c d = d := rfl

/-! ### Section 3: Polynomial Coalgebras and Store-Hom Natural Bijection -/

/-- The category of coalgebras of a polynomial functor `P : PolynomialFunctor.{u, u}`, defined as
`Endofunctor.Coalgebra (P.eval.{u, u, u})`. -/
abbrev PolyCoalg (P : PolynomialFunctor.{u, u}) :=
  Endofunctor.Coalgebra (P.eval.{u, u, u})

namespace PolyCoalg

/-- Construct a `P`-coalgebra from a state space `S`, a readout map `S → P.pos`, and an update map
`∀ s : S, P.dir (readout s) → S`. -/
@[expose] def mk' {P : PolynomialFunctor.{u, u}} (S : Type u) (readout : S → P.pos)
    (update : ∀ s : S, P.dir (readout s) → S) : PolyCoalg P where
  V := S
  str := ↾fun s ↦ ⟨readout s, update s⟩

/-- The readout map `c.V → P.pos` of a `P`-coalgebra `c`. -/
@[expose] def readout {P : PolynomialFunctor.{u, u}} (c : PolyCoalg P) (s : c.V) : P.pos :=
  (c.str s).1

/-- The update map `P.dir (c.readout s) → c.V` of a `P`-coalgebra `c` at state `s`. -/
@[expose] def update {P : PolynomialFunctor.{u, u}} (c : PolyCoalg P) (s : c.V)
    (d : P.dir (c.readout s)) : c.V :=
  (c.str s).2 d

/-- Definitional unfolding of `PolyCoalg.readout`. -/
lemma readout_def {P : PolynomialFunctor.{u, u}} (c : PolyCoalg P) (s : c.V) :
    c.readout s = (c.str s).1 := rfl

/-- Definitional unfolding of `PolyCoalg.update`. -/
lemma update_def {P : PolynomialFunctor.{u, u}} (c : PolyCoalg P) (s : c.V)
    (d : P.dir (c.readout s)) : c.update s d = (c.str s).2 d := rfl

@[simp, grind =] lemma mk'_V {P : PolynomialFunctor.{u, u}} (S : Type u) (r : S → P.pos)
    (u : ∀ s : S, P.dir (r s) → S) : (mk' S r u).V = S := rfl

@[simp] lemma mk'_str_apply {P : PolynomialFunctor.{u, u}} (S : Type u) (r : S → P.pos)
    (u : ∀ s : S, P.dir (r s) → S) (s : S) : dsimp% (mk' S r u).str s = ⟨r s, u s⟩ := rfl

@[simp, grind =] lemma mk'_readout {P : PolynomialFunctor.{u, u}} (S : Type u) (r : S → P.pos)
    (u : ∀ s : S, P.dir (r s) → S) (s : S) : (mk' S r u).readout s = r s := rfl

@[simp, grind =] lemma mk'_update {P : PolynomialFunctor.{u, u}} (S : Type u) (r : S → P.pos)
    (u : ∀ s : S, P.dir (r s) → S) (s : S) (d : P.dir (r s)) :
    (mk' S r u).update s d = u s d := rfl

/-- Any coalgebra structure map `c.str s` splits as `⟨c.readout s, c.update s⟩`. -/
lemma str_apply_eq {P : PolynomialFunctor.{u, u}} (c : PolyCoalg P) (s : c.V) :
    c.str s = ⟨c.readout s, c.update s⟩ := rfl

/-- Pointwise extensionality for morphisms of polynomial coalgebras. -/
@[ext]
lemma hom_ext {P : PolynomialFunctor.{u, u}} {c d : PolyCoalg P} {f g : c ⟶ d}
    (h : ∀ s : c.V, f.f s = g.f s) : f = g := by
  apply Endofunctor.Coalgebra.ext
  ext s
  exact h s

/-- A coalgebra morphism preserves readout positions. -/
lemma hom_readout {P : PolynomialFunctor.{u, u}} {c d : PolyCoalg P} (f : c ⟶ d) (s : c.V) :
    c.readout s = d.readout (f.f s) :=
  congrArg Sigma.fst (congrArg (fun k ↦ k s) f.h)

/-- A coalgebra morphism intertwines update maps along `hom_readout`. -/
lemma hom_update {P : PolynomialFunctor.{u, u}} {c d : PolyCoalg P} (f : c ⟶ d) (s : c.V)
    (dir : P.dir (d.readout (f.f s))) :
    f.f (c.update s (cast (congrArg P.dir (hom_readout f s).symm) dir)) =
      d.update (f.f s) dir := by
  have hEq : (⟨c.readout s, fun x ↦ f.f (c.update s x)⟩ : P.evalObj d.V) =
      ⟨d.readout (f.f s), d.update (f.f s)⟩ :=
    congrArg (fun k ↦ k s) f.h
  have h1 : c.readout s = d.readout (f.f s) := hom_readout f s
  have h2 : HEq (fun x : P.dir (c.readout s) ↦ f.f (c.update s x)) (d.update (f.f s)) :=
    (Sigma.ext_iff.mp hEq).2
  have haux : ∀ {p q : P.pos} (hpq : p = q) (g₁ : P.dir p → d.V) (g₂ : P.dir q → d.V),
      HEq g₁ g₂ → ∀ x : P.dir q, g₁ (cast (congrArg P.dir hpq.symm) x) = g₂ x := by
    intro p q hpq g₁ g₂ hheq x
    subst hpq
    exact congrFun (eq_of_heq hheq) x
  exact haux h1 _ _ h2 dir

/-- Construct a `P`-coalgebra morphism from a state map preserving readout and update. -/
@[expose] def homMk {P : PolynomialFunctor.{u, u}} {c d : PolyCoalg P} (fn : c.V → d.V)
    (hRead : ∀ s : c.V, c.readout s = d.readout (fn s))
    (hUpd : ∀ (s : c.V) (dir : P.dir (d.readout (fn s))),
      fn (c.update s (cast (congrArg P.dir (hRead s).symm) dir)) = d.update (fn s) dir) :
    c ⟶ d where
  f := ↾fn
  h := by
    ext s
    refine Sigma.ext (hRead s) ?_
    have haux : ∀ {p q : P.pos} (hpq : p = q) (g₁ : P.dir p → d.V) (g₂ : P.dir q → d.V),
        (∀ x : P.dir q, g₁ (cast (congrArg P.dir hpq.symm) x) = g₂ x) → HEq g₁ g₂ := by
      intro p q hpq g₁ g₂ hx
      subst hpq
      exact heq_of_eq (funext hx)
    exact haux (hRead s) _ _ (hUpd s)

@[simp, grind =] lemma homMk_f_apply {P : PolynomialFunctor.{u, u}} {c d : PolyCoalg P}
    (fn : c.V → d.V) (hRead : ∀ s : c.V, c.readout s = d.readout (fn s))
    (hUpd : ∀ (s : c.V) (dir : P.dir (d.readout (fn s))),
      fn (c.update s (cast (congrArg P.dir (hRead s).symm) dir)) = d.update (fn s) dir)
    (s : c.V) : (homMk fn hRead hUpd).f s = fn s := rfl

end PolyCoalg

/-- Canonical bijection between `P`-coalgebra structures `S → P.evalObj S` on a state space `S`
and polynomial morphisms `store S ⟶ P`. -/
@[expose] def coalgEquivStoreHom (P : PolynomialFunctor.{u, u}) (S : Type u) :
    (S → P.evalObj.{u, u, u} S) ≃ (store S ⟶ P) where
  toFun σ := ⟨fun s ↦ (σ s).1, fun s d ↦ (σ s).2 d⟩
  invFun φ := fun s ↦ ⟨φ.onPos s, φ.onDir s⟩
  left_inv _ := rfl
  right_inv _ := hom_ext rfl HEq.rfl

@[simp, grind =] lemma coalgEquivStoreHom_apply_onPos (P : PolynomialFunctor.{u, u}) (S : Type u)
    (σ : S → P.evalObj.{u, u, u} S) (s : S) :
    (coalgEquivStoreHom P S σ).onPos s = (σ s).1 := rfl

@[simp, grind =] lemma coalgEquivStoreHom_apply_onDir (P : PolynomialFunctor.{u, u}) (S : Type u)
    (σ : S → P.evalObj.{u, u, u} S) (s : S) (d : P.dir (σ s).1) :
    (coalgEquivStoreHom P S σ).onDir s d = (σ s).2 d := rfl

@[simp, grind =] lemma coalgEquivStoreHom_symm_apply (P : PolynomialFunctor.{u, u}) (S : Type u)
    (φ : store S ⟶ P) (s : S) :
    (coalgEquivStoreHom P S).symm φ s = ⟨φ.onPos s, φ.onDir s⟩ := rfl

/-- Naturality of `coalgEquivStoreHom` in the polynomial functor `P`: postcomposing a coalgebra
structure with `evalFunctor.map φ` corresponds to postcomposing the store morphism with `φ`. -/
theorem coalgEquivStoreHom_natural_poly {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q) (S : Type u)
    (σ : S → P.evalObj.{u, u, u} S) :
    coalgEquivStoreHom Q S (fun s ↦ (evalFunctor.{u, u, u}.map φ).app S (σ s)) =
      coalgEquivStoreHom P S σ ≫ φ :=
  hom_ext rfl HEq.rfl

/-- Naturality of `coalgEquivStoreHom` in `S : SetIso.{u}`: conjugating a coalgebra structure on
`T.of` along a bijection `g : S ⟶ T` corresponds to precomposing the store morphism with
`storeFunctor.map g`. -/
theorem coalgEquivStoreHom_natural_iso (P : PolynomialFunctor.{u, u})
    {S T : SetIso.{u}} (g : S ⟶ T) (σ : T.of → P.evalObj.{u, u, u} T.of) :
    coalgEquivStoreHom P S.of (fun s ↦ P.eval.{u, u, u}.map g.iso.inv (σ (g.iso.hom s))) =
      storeFunctor.map g ≫ coalgEquivStoreHom P T.of σ :=
  hom_ext rfl HEq.rfl

/-- Naturality of `coalgEquivStoreHom` stated directly for a type equivalence `e : S ≃ T`. -/
theorem coalgEquivStoreHom_natural_equiv (P : PolynomialFunctor.{u, u})
    {S T : Type u} (e : S ≃ T) (σ : T → P.evalObj.{u, u, u} T) :
    coalgEquivStoreHom P S (fun s ↦ P.eval.{u, u, u}.map e.toIso.inv (σ (e s))) =
      storeFunctor.map (SetIso.ofEquiv (S := SetIso.ofType S) (T := SetIso.ofType T) e) ≫
        coalgEquivStoreHom P T σ :=
  coalgEquivStoreHom_natural_iso P
    (SetIso.ofEquiv (S := SetIso.ofType S) (T := SetIso.ofType T) e) σ

/-- View a `P`-coalgebra `c` as a polynomial morphism `store c.V ⟶ P`. -/
@[expose] def PolyCoalg.toStoreHom {P : PolynomialFunctor.{u, u}} (c : PolyCoalg P) :
    store c.V ⟶ P :=
  coalgEquivStoreHom P c.V c.str

/-- Construct a `P`-coalgebra from a polynomial morphism `store S ⟶ P`. -/
@[expose] def PolyCoalg.ofStoreHom {P : PolynomialFunctor.{u, u}} {S : Type u} (φ : store S ⟶ P) :
    PolyCoalg P where
  V := S
  str := ↾((coalgEquivStoreHom P S).symm φ)

@[simp, grind =] lemma PolyCoalg.toStoreHom_onPos {P : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (s : c.V) : c.toStoreHom.onPos s = c.readout s := rfl

@[simp, grind =] lemma PolyCoalg.toStoreHom_onDir {P : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (s : c.V) (d : P.dir (c.readout s)) :
    c.toStoreHom.onDir s d = c.update s d := rfl

@[simp, grind =] lemma PolyCoalg.ofStoreHom_V {P : PolynomialFunctor.{u, u}} {S : Type u}
    (φ : store S ⟶ P) : (PolyCoalg.ofStoreHom φ).V = S := rfl

@[simp, grind =] lemma PolyCoalg.ofStoreHom_readout {P : PolynomialFunctor.{u, u}} {S : Type u}
    (φ : store S ⟶ P) (s : S) : (PolyCoalg.ofStoreHom φ).readout s = φ.onPos s := rfl

@[simp, grind =] lemma PolyCoalg.ofStoreHom_update {P : PolynomialFunctor.{u, u}} {S : Type u}
    (φ : store S ⟶ P) (s : S) (d : P.dir (φ.onPos s)) :
    (PolyCoalg.ofStoreHom φ).update s d = φ.onDir s d := rfl

@[simp] lemma PolyCoalg.toStoreHom_ofStoreHom {P : PolynomialFunctor.{u, u}} {S : Type u}
    (φ : store S ⟶ P) : (PolyCoalg.ofStoreHom φ).toStoreHom = φ :=
  PolynomialFunctor.hom_ext rfl HEq.rfl

/-! ### Section 4: `yon`-Coalgebras and Discrete Trajectories -/

/-- The `yon`-coalgebra associated to an endomap `f : S → S`. -/
@[expose] def yonCoalgOfEndo {S : Type u} (f : S → S) : PolyCoalg yon.{u, u} :=
  PolyCoalg.mk' S (fun _ ↦ PUnit.unit) (fun s _ ↦ f s)

@[simp, grind =] lemma yonCoalgOfEndo_V {S : Type u} (f : S → S) :
    (yonCoalgOfEndo f).V = S := rfl

@[simp, grind =] lemma yonCoalgOfEndo_readout {S : Type u} (f : S → S) (s : S) :
    (yonCoalgOfEndo f).readout s = PUnit.unit := rfl

@[simp, grind =] lemma yonCoalgOfEndo_update {S : Type u} (f : S → S) (s : S)
    (d : PUnit.{u + 1}) : (yonCoalgOfEndo f).update s d = f s := rfl

/-- Canonical equivalence identifying `yon`-coalgebra structures on `S` with endomaps `S → S`. -/
@[expose] def yonCoalgEquivEndo (S : Type u) : (S → yon.{u, u}.evalObj.{u, u, u} S) ≃ (S → S) where
  toFun σ s := (σ s).2 PUnit.unit
  invFun f s := ⟨PUnit.unit, fun _ ↦ f s⟩
  left_inv σ := funext fun s ↦ by
    rcases h : σ s with ⟨⟨⟩, g⟩
    exact Sigma.ext rfl
      (heq_of_eq (funext fun ⟨⟩ ↦ congrArg (fun x : yon.{u, u}.evalObj S ↦ x.2 PUnit.unit) h))
  right_inv _ := rfl

@[simp, grind =] lemma yonCoalgEquivEndo_apply (S : Type u)
    (σ : S → yon.{u, u}.evalObj.{u, u, u} S) (s : S) :
    yonCoalgEquivEndo S σ s = (σ s).2 PUnit.unit := rfl

@[simp, grind =] lemma yonCoalgEquivEndo_symm_apply (S : Type u) (f : S → S) (s : S) :
    (yonCoalgEquivEndo S).symm f s = ⟨PUnit.unit, fun _ ↦ f s⟩ := rfl

/-- Extract the underlying transition endomap `c.V → c.V` of any `yon`-coalgebra `c`. -/
@[expose] def PolyCoalg.yonNext (c : PolyCoalg yon.{u, u}) (s : c.V) : c.V :=
  (c.str s).2 PUnit.unit

@[simp, grind =] lemma PolyCoalg.yonNext_yonCoalgOfEndo {S : Type u} (f : S → S) (s : S) :
    (yonCoalgOfEndo f).yonNext s = f s := rfl

/-- The discrete-time trajectory of an endomap `f : S → S` starting at `s₀ : S`. -/
@[expose] def yonTrajectory {S : Type u} (f : S → S) (s₀ : S) (t : ℕ) : S :=
  f^[t] s₀

/-- Definitional unfolding of `yonTrajectory`. -/
lemma yonTrajectory_def {S : Type u} (f : S → S) (s₀ : S) (t : ℕ) :
    yonTrajectory f s₀ t = f^[t] s₀ := rfl

@[simp, grind =] lemma yonTrajectory_zero {S : Type u} (f : S → S) (s₀ : S) :
    yonTrajectory f s₀ 0 = s₀ := rfl

@[simp, grind =] lemma yonTrajectory_succ {S : Type u} (f : S → S) (s₀ : S) (t : ℕ) :
    yonTrajectory f s₀ (t + 1) = f (yonTrajectory f s₀ t) :=
  Function.iterate_succ_apply' f t s₀

/-- Semigroup property of `yonTrajectory`. -/
lemma yonTrajectory_add {S : Type u} (f : S → S) (s₀ : S) (m n : ℕ) :
    yonTrajectory f s₀ (m + n) = yonTrajectory f (yonTrajectory f s₀ n) m :=
  Function.iterate_add_apply f m n s₀

/-- Any morphism of `yon`-coalgebras intertwines their discrete trajectories. -/
theorem PolyCoalg.yonHom_trajectory {c d : PolyCoalg yon.{u, u}} (φ : c ⟶ d)
    (s₀ : c.V) (t : ℕ) :
    φ.f (yonTrajectory c.yonNext s₀ t) = yonTrajectory d.yonNext (φ.f s₀) t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [yonTrajectory_succ, ← ih]
    have hstep := congrArg (fun k ↦ k (yonTrajectory c.yonNext s₀ n)) φ.h
    exact congrArg (fun x : yon.{u, u}.evalObj d.V ↦ x.2 PUnit.unit) hstep

/-! ### Section 5: Functoriality and Monoidal Product of Polynomial Coalgebras -/

namespace PolyCoalg

/-- Pushforward functor `PolyCoalg P ⥤ PolyCoalg Q` induced by a polynomial morphism `φ : P ⟶ Q`
via postcomposition with `evalFunctor.map φ`. -/
@[expose] def map {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q) : PolyCoalg P ⥤ PolyCoalg Q :=
  Endofunctor.Coalgebra.functorOfNatTrans (evalFunctor.{u, u, u}.map φ)

@[simp, grind =] lemma map_obj_V {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q) (c : PolyCoalg P) :
    ((map φ).obj c).V = c.V := rfl

@[simp, grind =] lemma map_obj_readout {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q)
    (c : PolyCoalg P) (s : c.V) : ((map φ).obj c).readout s = φ.onPos (c.readout s) := rfl

@[simp, grind =] lemma map_obj_update {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q)
    (c : PolyCoalg P) (s : c.V) (d : Q.dir (φ.onPos (c.readout s))) :
    ((map φ).obj c).update s d = c.update s (φ.onDir (c.readout s) d) := rfl

@[simp, grind =] lemma map_map_f {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q)
    {c d : PolyCoalg P} (f : c ⟶ d) : ((map φ).map f).f = f.f := rfl

/-- `PolyCoalg.map` sends the identity polynomial morphism strictly to the identity functor. -/
theorem map_id (P : PolynomialFunctor.{u, u}) : map (𝟙 P) = 𝟭 (PolyCoalg P) := by
  have hobj : ∀ x : PolyCoalg P, (map (𝟙 P)).obj x = x := by
    intro ⟨V, str⟩
    congr 1
  have eqToHom_f : ∀ {a b : PolyCoalg P} (h : a = b) (hV : a.V = b.V),
      (eqToHom h).f = eqToHom hV := by
    intro a b h _; subst h; rfl
  refine _root_.CategoryTheory.Functor.ext hobj ?_
  intro c d f
  apply Endofunctor.Coalgebra.ext
  change ((map (𝟙 P)).map f).f = (eqToHom (hobj c) ≫ f ≫ eqToHom (hobj d).symm).f
  rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.comp_f,
    eqToHom_f (hobj c) rfl, eqToHom_f (hobj d).symm rfl]
  change f.f = eqToHom (rfl : c.V = c.V) ≫ f.f ≫ eqToHom (rfl : d.V = d.V)
  simp

/-- `PolyCoalg.map` preserves composition of polynomial morphisms strictly on the nose. -/
theorem map_comp {P Q R : PolynomialFunctor.{u, u}} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    map (φ ≫ ψ) = map φ ⋙ map ψ := by
  have hobj : ∀ x : PolyCoalg P, (map (φ ≫ ψ)).obj x = (map φ ⋙ map ψ).obj x := by
    intro ⟨V, str⟩
    congr 1
  have eqToHom_f : ∀ {a b : PolyCoalg R} (h : a = b) (hV : a.V = b.V),
      (eqToHom h).f = eqToHom hV := by
    intro a b h _; subst h; rfl
  refine _root_.CategoryTheory.Functor.ext hobj ?_
  intro c d f
  apply Endofunctor.Coalgebra.ext
  change ((map (φ ≫ ψ)).map f).f =
    (eqToHom (hobj c) ≫ (map φ ⋙ map ψ).map f ≫ eqToHom (hobj d).symm).f
  rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.comp_f,
    eqToHom_f (hobj c) rfl, eqToHom_f (hobj d).symm rfl]
  change f.f = eqToHom (rfl : c.V = c.V) ≫ f.f ≫ eqToHom (rfl : d.V = d.V)
  simp

/-- Compatibility of `PolyCoalg.map` with `toStoreHom`: pushing forward a coalgebra along `φ`
postcomposes its store morphism with `φ`. -/
theorem toStoreHom_map_obj {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q) (c : PolyCoalg P) :
    ((map φ).obj c).toStoreHom = c.toStoreHom ≫ φ :=
  PolynomialFunctor.hom_ext rfl HEq.rfl

/-- The category of `P`-coalgebras viewed as an object of `Cat.{u, u + 1}`. -/
@[expose] def coalgCatObj (P : PolynomialFunctor.{u, u}) : Cat.{u, u + 1} :=
  Cat.of (PolyCoalg P)

/-- Definitional unfolding of `PolyCoalg.coalgCatObj`. -/
lemma coalgCatObj_def (P : PolynomialFunctor.{u, u}) :
    coalgCatObj P = Cat.of (PolyCoalg P) := rfl

end PolyCoalg

/-- The functor `PolynomialFunctor.{u, u} ⥤ Cat.{u, u + 1}` sending each polynomial functor `P` to
its category of coalgebras `Cat.of (PolyCoalg P)` and each polynomial morphism `φ : P ⟶ Q` to the
pushforward functor `PolyCoalg.map φ`. -/
@[expose] def coalgCatFunctor : PolynomialFunctor.{u, u} ⥤ Cat.{u, u + 1} where
  obj P := PolyCoalg.coalgCatObj P
  map φ := (PolyCoalg.map φ).toCatHom
  map_id P := Cat.ext (PolyCoalg.map_id P)
  map_comp φ ψ := Cat.ext (PolyCoalg.map_comp φ ψ)

@[simp] lemma coalgCatFunctor_obj (P : PolynomialFunctor.{u, u}) :
    coalgCatFunctor.obj P = Cat.of (PolyCoalg P) := rfl

@[simp] lemma coalgCatFunctor_map_toFunctor {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q) :
    (coalgCatFunctor.map φ).toFunctor = PolyCoalg.map φ := rfl

namespace PolyCoalg

/-- The unit `yon`-coalgebra with a single state `PUnit.{u + 1}`. -/
@[expose] def unit : PolyCoalg yon.{u, u} :=
  mk' PUnit.{u + 1} (fun _ ↦ PUnit.unit) (fun _ _ ↦ PUnit.unit)

@[simp, grind =] lemma unit_V : unit.{u}.V = PUnit.{u + 1} := rfl

@[simp, grind =] lemma unit_readout (s : PUnit.{u + 1}) : unit.{u}.readout s = PUnit.unit := rfl

@[simp, grind =] lemma unit_update (s : PUnit.{u + 1}) (d : PUnit.{u + 1}) :
    unit.{u}.update s d = PUnit.unit := rfl

/-- Parallel (Dirichlet tensor) product of a `P`-coalgebra `c` and a `Q`-coalgebra `d` on the
product state space `c.V × d.V`. -/
@[expose] def tensor {P Q : PolynomialFunctor.{u, u}} (c : PolyCoalg P) (d : PolyCoalg Q) :
    PolyCoalg (P ⊗ Q) :=
  mk' (c.V × d.V)
    (fun st ↦ (c.readout st.1, d.readout st.2))
    (fun st dir ↦ (c.update st.1 dir.1, d.update st.2 dir.2))

@[simp, grind =] lemma tensor_V {P Q : PolynomialFunctor.{u, u}} (c : PolyCoalg P)
    (d : PolyCoalg Q) : (tensor c d).V = (c.V × d.V) := rfl

@[simp, grind =] lemma tensor_readout {P Q : PolynomialFunctor.{u, u}} (c : PolyCoalg P)
    (d : PolyCoalg Q) (st : c.V × d.V) :
    (tensor c d).readout st = (c.readout st.1, d.readout st.2) := rfl

@[simp, grind =] lemma tensor_update {P Q : PolynomialFunctor.{u, u}} (c : PolyCoalg P)
    (d : PolyCoalg Q) (st : c.V × d.V) (dir : P.dir (c.readout st.1) × Q.dir (d.readout st.2)) :
    (tensor c d).update st dir = (c.update st.1 dir.1, d.update st.2 dir.2) := rfl

/-- Tensor product of morphisms of polynomial coalgebras. -/
@[expose] def tensorHom {P Q : PolynomialFunctor.{u, u}} {c₁ c₂ : PolyCoalg P}
    {d₁ d₂ : PolyCoalg Q} (f : c₁ ⟶ c₂) (g : d₁ ⟶ d₂) : tensor c₁ d₁ ⟶ tensor c₂ d₂ where
  f := ↾fun st ↦ (f.f st.1, g.f st.2)
  h := by
    ext ⟨s, t⟩
    have hf := congrArg (fun k ↦ k s) f.h
    have hg := congrArg (fun k ↦ k t) g.h
    have hfst : (c₁.readout s, d₁.readout t) = (c₂.readout (f.f s), d₂.readout (g.f t)) :=
      Prod.ext (congrArg Sigma.fst hf) (congrArg Sigma.fst hg)
    refine Sigma.ext hfst ?_
    have haux : ∀ {p₁ p₂ : P.pos} {q₁ q₂ : Q.pos} (_hp : p₁ = p₂) (_hq : q₁ = q₂)
        (u₁ : P.dir p₁ → c₂.V) (u₂ : P.dir p₂ → c₂.V)
        (v₁ : Q.dir q₁ → d₂.V) (v₂ : Q.dir q₂ → d₂.V),
        HEq u₁ u₂ → HEq v₁ v₂ →
        HEq (fun x : P.dir p₁ × Q.dir q₁ ↦ (u₁ x.1, v₁ x.2))
            (fun x : P.dir p₂ × Q.dir q₂ ↦ (u₂ x.1, v₂ x.2)) := by
      intro p₁ p₂ q₁ q₂ _hp _hq u₁ u₂ v₁ v₂ hu hv
      subst _hp; subst _hq
      rw [eq_of_heq hu, eq_of_heq hv]
    exact haux (congrArg Sigma.fst hf) (congrArg Sigma.fst hg) _ _ _ _
      (Sigma.ext_iff.mp hf).2 (Sigma.ext_iff.mp hg).2

@[simp] lemma tensorHom_f_apply {P Q : PolynomialFunctor.{u, u}}
    {c₁ c₂ : PolyCoalg P} {d₁ d₂ : PolyCoalg Q} (f : c₁ ⟶ c₂) (g : d₁ ⟶ d₂) (st : c₁.V × d₁.V) :
    dsimp% (tensorHom f g).f st = (f.f st.1, g.f st.2) := rfl

@[simp] lemma tensorHom_id {P Q : PolynomialFunctor.{u, u}} (c : PolyCoalg P) (d : PolyCoalg Q) :
    tensorHom (𝟙 c) (𝟙 d) = 𝟙 (tensor c d) := by
  ext ⟨s, t⟩; rfl

@[simp] lemma tensorHom_comp {P Q : PolynomialFunctor.{u, u}}
    {c₁ c₂ c₃ : PolyCoalg P} {d₁ d₂ d₃ : PolyCoalg Q}
    (f₁ : c₁ ⟶ c₂) (f₂ : c₂ ⟶ c₃) (g₁ : d₁ ⟶ d₂) (g₂ : d₂ ⟶ d₃) :
    tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) = tensorHom f₁ g₁ ≫ tensorHom f₂ g₂ := by
  ext ⟨s, t⟩; rfl

/-- The tensor product of polynomial coalgebras as a functor
`PolyCoalg P × PolyCoalg Q ⥤ PolyCoalg (P ⊗ Q)`. -/
@[expose] def tensorFunctor (P Q : PolynomialFunctor.{u, u}) :
    PolyCoalg P × PolyCoalg Q ⥤ PolyCoalg (P ⊗ Q) where
  obj cd := tensor cd.1 cd.2
  map fg := tensorHom fg.1 fg.2
  map_id cd := tensorHom_id cd.1 cd.2
  map_comp f₁ f₂ := tensorHom_comp f₁.1 f₂.1 f₁.2 f₂.2

@[simp] lemma tensorFunctor_obj (P Q : PolynomialFunctor.{u, u})
    (cd : PolyCoalg P × PolyCoalg Q) : (tensorFunctor P Q).obj cd = tensor cd.1 cd.2 := rfl

@[simp] lemma tensorFunctor_map (P Q : PolynomialFunctor.{u, u})
    {cd₁ cd₂ : PolyCoalg P × PolyCoalg Q} (fg : cd₁ ⟶ cd₂) :
    (tensorFunctor P Q).map fg = tensorHom fg.1 fg.2 := rfl

/-- Pushforward along a Dirichlet tensor product of polynomial morphisms commutes strictly with
`PolyCoalg.tensor`. -/
theorem map_tensor {P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}} (φ : P₁ ⟶ Q₁) (ψ : P₂ ⟶ Q₂)
    (c : PolyCoalg P₁) (d : PolyCoalg P₂) :
    (map (φ ⊗ₘ ψ)).obj (tensor c d) = tensor ((map φ).obj c) ((map ψ).obj d) := by
  cases c; cases d; rfl

/-- Associativity isomorphism for `PolyCoalg.tensor` over the Dirichlet associator
`(α_ P Q R).hom`. -/
@[expose] def associatorIso {P Q R : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (d : PolyCoalg Q) (e : PolyCoalg R) :
    (map (α_ P Q R).hom).obj (tensor (tensor c d) e) ≅ tensor c (tensor d e) where
  hom := homMk (fun x ↦ (x.1.1, (x.1.2, x.2))) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  inv := homMk (fun x ↦ ((x.1, x.2.1), x.2.2)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := by ext ⟨⟨_, _⟩, _⟩; rfl
  inv_hom_id := by ext ⟨_, ⟨_, _⟩⟩; rfl

@[simp] lemma associatorIso_hom_f_apply {P Q R : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (d : PolyCoalg Q) (e : PolyCoalg R) (x : (c.V × d.V) × e.V) :
    dsimp% (associatorIso c d e).hom.f x = (x.1.1, (x.1.2, x.2)) := rfl

@[simp] lemma associatorIso_inv_f_apply {P Q R : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (d : PolyCoalg Q) (e : PolyCoalg R) (x : c.V × (d.V × e.V)) :
    dsimp% (associatorIso c d e).inv.f x = ((x.1, x.2.1), x.2.2) := rfl

/-- Naturality of `associatorIso` in all three coalgebra arguments. -/
theorem associatorIso_naturality {P Q R : PolynomialFunctor.{u, u}}
    {c₁ c₂ : PolyCoalg P} {d₁ d₂ : PolyCoalg Q} {e₁ e₂ : PolyCoalg R}
    (f : c₁ ⟶ c₂) (g : d₁ ⟶ d₂) (h : e₁ ⟶ e₂) :
    (map (α_ P Q R).hom).map (tensorHom (tensorHom f g) h) ≫ (associatorIso c₂ d₂ e₂).hom =
      (associatorIso c₁ d₁ e₁).hom ≫ tensorHom f (tensorHom g h) := by
  ext ⟨⟨s, t⟩, r⟩; rfl

/-- Left unitor isomorphism for `PolyCoalg.tensor` with `PolyCoalg.unit` over `(λ_ P).hom`. -/
@[expose] def leftUnitorIso {P : PolynomialFunctor.{u, u}} (c : PolyCoalg P) :
    (map (λ_ P).hom).obj (tensor unit c) ≅ c where
  hom := homMk (fun x ↦ x.2) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  inv := homMk (fun s ↦ (PUnit.unit, s)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := by ext ⟨⟨⟩, _⟩; rfl
  inv_hom_id := by ext _; rfl

@[simp] lemma leftUnitorIso_hom_f_apply {P : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (x : PUnit.{u + 1} × c.V) : dsimp% (leftUnitorIso c).hom.f x = x.2 := rfl

@[simp] lemma leftUnitorIso_inv_f_apply {P : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (s : c.V) : dsimp% (leftUnitorIso c).inv.f s = (PUnit.unit, s) := rfl

/-- Naturality of `leftUnitorIso`. -/
theorem leftUnitorIso_naturality {P : PolynomialFunctor.{u, u}} {c₁ c₂ : PolyCoalg P}
    (f : c₁ ⟶ c₂) :
    (map (λ_ P).hom).map (tensorHom (𝟙 unit) f) ≫ (leftUnitorIso c₂).hom =
      (leftUnitorIso c₁).hom ≫ f := by
  ext ⟨⟨⟩, s⟩; rfl

/-- Right unitor isomorphism for `PolyCoalg.tensor` with `PolyCoalg.unit` over `(ρ_ P).hom`. -/
@[expose] def rightUnitorIso {P : PolynomialFunctor.{u, u}} (c : PolyCoalg P) :
    (map (ρ_ P).hom).obj (tensor c unit) ≅ c where
  hom := homMk (fun x ↦ x.1) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  inv := homMk (fun s ↦ (s, PUnit.unit)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := by ext ⟨_, ⟨⟩⟩; rfl
  inv_hom_id := by ext _; rfl

@[simp] lemma rightUnitorIso_hom_f_apply {P : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (x : c.V × PUnit.{u + 1}) : dsimp% (rightUnitorIso c).hom.f x = x.1 := rfl

@[simp] lemma rightUnitorIso_inv_f_apply {P : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (s : c.V) : dsimp% (rightUnitorIso c).inv.f s = (s, PUnit.unit) := rfl

/-- Naturality of `rightUnitorIso`. -/
theorem rightUnitorIso_naturality {P : PolynomialFunctor.{u, u}} {c₁ c₂ : PolyCoalg P}
    (f : c₁ ⟶ c₂) :
    (map (ρ_ P).hom).map (tensorHom f (𝟙 unit)) ≫ (rightUnitorIso c₂).hom =
      (rightUnitorIso c₁).hom ≫ f := by
  ext ⟨s, ⟨⟩⟩; rfl

/-- Symmetric braiding isomorphism for `PolyCoalg.tensor` over the Dirichlet braiding
`(β_ P Q).hom`. -/
@[expose] def braidingIso {P Q : PolynomialFunctor.{u, u}} (c : PolyCoalg P) (d : PolyCoalg Q) :
    (map (β_ P Q).hom).obj (tensor c d) ≅ tensor d c where
  hom := homMk (fun x ↦ (x.2, x.1)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  inv := homMk (fun x ↦ (x.2, x.1)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := by ext ⟨_, _⟩; rfl
  inv_hom_id := by ext ⟨_, _⟩; rfl

@[simp] lemma braidingIso_hom_f_apply {P Q : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (d : PolyCoalg Q) (x : c.V × d.V) :
    dsimp% (braidingIso c d).hom.f x = (x.2, x.1) := rfl

@[simp] lemma braidingIso_inv_f_apply {P Q : PolynomialFunctor.{u, u}}
    (c : PolyCoalg P) (d : PolyCoalg Q) (x : d.V × c.V) :
    dsimp% (braidingIso c d).inv.f x = (x.2, x.1) := rfl

/-- Naturality of `braidingIso` in both coalgebra arguments. -/
theorem braidingIso_naturality {P Q : PolynomialFunctor.{u, u}}
    {c₁ c₂ : PolyCoalg P} {d₁ d₂ : PolyCoalg Q} (f : c₁ ⟶ c₂) (g : d₁ ⟶ d₂) :
    (map (β_ P Q).hom).map (tensorHom f g) ≫ (braidingIso c₂ d₂).hom =
      (braidingIso c₁ d₁).hom ≫ tensorHom g f := by
  ext ⟨s, t⟩; rfl

end PolyCoalg

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

/-- A concrete two-state `linear Bool`-coalgebra on `Bool` outputting the current state and
toggling it at each transition. -/
@[expose] def boolToggleCoalg : PolyCoalg (linear.{0, 0} Bool) :=
  PolyCoalg.mk' Bool (fun b ↦ b) (fun b _ ↦ !b)

@[simp] lemma boolToggleCoalg_readout (b : Bool) : boolToggleCoalg.readout b = b := rfl

@[simp] lemma boolToggleCoalg_update (b : Bool) (d : PUnit.{1}) :
    boolToggleCoalg.update b d = !b := rfl

/-- The two-state toggle coalgebra has a nontrivial carrier and distinct readouts/updates on
`false` and `true`. -/
theorem boolToggleCoalg_nontrivial :
    boolToggleCoalg.readout false ≠ boolToggleCoalg.readout true ∧
      boolToggleCoalg.update false PUnit.unit = true ∧
      boolToggleCoalg.update true PUnit.unit = false :=
  ⟨Bool.false_ne_true, rfl, rfl⟩

/-- `SetIso.{0}` has nontrivial endomorphisms on `SetIso.ofType Bool` (the identity and negation).
-/
instance instNontrivialSetIsoBoolEnd : Nontrivial (SetIso.ofType Bool ⟶ SetIso.ofType Bool) where
  exists_pair_ne :=
    ⟨𝟙 (SetIso.ofType Bool),
      SetIso.ofEquiv (S := SetIso.ofType Bool) (T := SetIso.ofType Bool)
        ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩,
      fun h ↦ by
        have hfalse := congrFun (congrArg (fun f : SetIso.ofType Bool ⟶ SetIso.ofType Bool ↦
          (f.iso.hom : Bool → Bool)) h) false
        exact Bool.false_ne_true hfalse⟩

/-- A concrete `yon`-coalgebra on `ℕ` given by the successor endomap. -/
@[expose] def natSuccYonCoalg : PolyCoalg yon.{0, 0} :=
  yonCoalgOfEndo Nat.succ

/-- The discrete trajectory of `Nat.succ` starting at `n` reaches `n + t` after `t` steps. -/
theorem yonTrajectory_natSucc (n t : ℕ) : yonTrajectory Nat.succ n t = n + t := by
  induction t with
  | zero => simp
  | succ k ih => simp [ih, Nat.add_assoc]

/-- The `Nat.succ` trajectory visits strictly distinct states at steps `0` and `1`, and the
`store Bool ⟶ linear Bool` morphism of `boolToggleCoalg` has nontrivial positions. -/
private theorem witness_trajectory_and_storeHom_nontrivial :
    yonTrajectory natSuccYonCoalg.yonNext (0 : ℕ) 0 ≠
        yonTrajectory natSuccYonCoalg.yonNext (0 : ℕ) 1 ∧
      boolToggleCoalg.toStoreHom.onPos false ≠ boolToggleCoalg.toStoreHom.onPos true :=
  ⟨Nat.zero_ne_one, Bool.false_ne_true⟩

end PolynomialFunctor

end PaperLib.CategoryTheory
