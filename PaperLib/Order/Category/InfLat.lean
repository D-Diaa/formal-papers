/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import PaperLib.Order.FormalTopology.BasicCover

/-!
# The Category of Inflattices, Galois-Adjoint Duality, and Biproducts

Develops the category `Order.InfLat` of complete lattices and arbitrary-meet-preserving maps
(`sInfHom`), establishes the Galois-adjoint duality
`Order.InfLat.{u} ≌ (FormalTopology.SupLat.{u})ᵒᵖ` with the category of suplattices
`FormalTopology.SupLat`, constructs arbitrary indexed biproducts (simultaneous categorical
products and coproducts) in `Order.InfLat` via the coordinatewise complete lattice `∀ i, L i`,
provides the corresponding indexed product and coproduct constructions for `FormalTopology.SupLat`,
and includes concrete examples on `Set Bool`.

## Main definitions

- `Order.InfLat`, `Order.InfLat.Hom`, `Order.InfLat.instCategory`, `Order.InfLat.ofHom`,
  `Order.InfLat.Iso.mk`, `Order.InfLat.orderIsoOfIso`: the category of complete lattices and
  arbitrary-meet-preserving maps (`sInfHom`).
- `Order.galoisLeftAdjoint`, `Order.galoisRightAdjoint`: canonical left and right Galois adjoints
  between `sInfHom` and `sSupHom`.
- `Order.InfLat.toSupLatOp`, `Order.InfLat.fromSupLatOp`, `Order.InfLat.equivSupLatOp`:
  contravariant Galois-adjoint duality `Order.InfLat.{u} ≌ (FormalTopology.SupLat.{u})ᵒᵖ`.
- `Order.InfLat.piObj`, `Order.InfLat.piProj`, `Order.InfLat.piLift`, `Order.InfLat.piFan`,
  `Order.InfLat.piInl`, `Order.InfLat.piDesc`, `Order.InfLat.piCofan`, `Order.InfLat.piBicone`,
  `Order.InfLat.piMap`: explicit coordinatewise products, coproducts, and biproducts in
  `Order.InfLat`.
- `Order.InfLat.supLatPiObj`, `Order.InfLat.supLatPiProj`, `Order.InfLat.supLatPiLift`,
  `Order.InfLat.supLatPiInl`, `Order.InfLat.supLatPiDesc`, `Order.InfLat.supLatPiMap`: explicit
  coordinatewise products and coproducts in `FormalTopology.SupLat`.
- `Order.InfLat.setBoolObj`, `Order.InfLat.notPreimageHom`, `Order.InfLat.notImageSupHom`,
  `Order.InfLat.constTruePreimageHom`: concrete examples on `Set Bool`.

## Main results

- `Order.galoisConnection_galoisLeftAdjoint`, `Order.galoisLeftAdjoint_unique`,
  `Order.galoisLeftAdjoint_id`, `Order.galoisLeftAdjoint_comp`,
  `Order.galoisConnection_galoisRightAdjoint`, `Order.galoisRightAdjoint_unique`,
  `Order.galoisRightAdjoint_id`, `Order.galoisRightAdjoint_comp`,
  `Order.galoisRightAdjoint_galoisLeftAdjoint`, `Order.galoisLeftAdjoint_galoisRightAdjoint`:
  existence, uniqueness, contravariant functoriality, and mutual invertibility of Galois adjoints.
- `Order.InfLat.isZero_of_pUnit`, `Order.InfLat.instHasZeroObject`,
  `Order.InfLat.instHasZeroMorphisms`: zero object `PUnit` and zero morphisms in `Order.InfLat`.
- `Order.InfLat.isLimitPiFan`, `Order.InfLat.instHasProducts`,
  `Order.InfLat.isColimitPiCofan`, `Order.InfLat.instHasCoproducts`,
  `Order.InfLat.isBilimitPiBicone`, `Order.InfLat.instHasBiproductsOfShape`: arbitrary small
  biproducts in `Order.InfLat`.
- `Order.InfLat.isLimitSupLatPiFan`, `Order.InfLat.isColimitSupLatPiCofan`: limit fan and colimit
  cofan characterizations in `FormalTopology.SupLat`.
- `Order.InfLat.toSupLatOp_map_notPreimageHom`, `Order.InfLat.toSupLatOp_map_constTruePreimageHom`,
  `Order.InfLat.exists_nontrivial_duality_and_biproduct`: concrete examples of Galois duality and
  biproducts on `Set Bool`.

## References

- A. Joyal and M. Tierney, *An extension of the Galois theory of Grothendieck*, Mem. Amer. Math.
  Soc. **51** (1984), no. 309, `doi:10.1090/memo/0309`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin, 1980, `ISBN 3-540-10111-X`,
  `doi:10.1007/978-3-642-67678-9`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Birkhäuser, Basel, 2011,
  `doi:10.1007/978-3-0348-0154-6`.
- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1978, `doi:10.1007/978-1-4757-4721-8`.

## Tags

inflattice, suplattice, complete lattice, Galois connection, biproduct, duality
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite FormalTopology

namespace Order

/-! ### Part 1: The category `Order.InfLat` of inflattices -/

/-- The category `InfLat` of complete lattices (inflattices) and arbitrary-meet-preserving maps. -/
structure InfLat : Type (u + 1) where
  /-- Construct a bundled `InfLat` from a type equipped with a `CompleteLattice` instance. -/
  of ::
  /-- The underlying carrier type of the inflattice. -/
  carrier : Type u
  /-- The complete lattice structure on `carrier`. -/
  [str : CompleteLattice carrier]

attribute [instance] InfLat.str

namespace InfLat

/-- Coerce a bundled `InfLat` to its underlying carrier type. -/
instance instCoeSort : CoeSort InfLat.{u} (Type u) := ⟨InfLat.carrier⟩

attribute [coe] InfLat.carrier

/-- Unfolding equation for the carrier of `InfLat.of L`. -/
theorem coe_of (L : Type u) [CompleteLattice L] : (InfLat.of L : Type u) = L := rfl

/-- Default inhabitant of `InfLat`, given by the one-element complete lattice `PUnit`. -/
instance instInhabited : Inhabited InfLat.{u} := ⟨InfLat.of PUnit⟩

/-- Morphisms in `InfLat`, wrapping arbitrary-meet-preserving maps `sInfHom X Y`. -/
@[ext]
structure Hom (X Y : InfLat.{u}) : Type u where
  /-- The underlying `sInf`-preserving homomorphism. -/
  hom : sInfHom X Y

/-- Large category structure on `InfLat`. -/
instance instCategory : LargeCategory.{u} InfLat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨sInfHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

section BasicAPI

variable {X Y Z : InfLat.{u}}

/-- Package an `sInfHom` between complete lattices as a morphism in `InfLat`. -/
@[expose]
def ofHom {A B : Type u} [CompleteLattice A] [CompleteLattice B] (φ : sInfHom A B) :
    InfLat.of A ⟶ InfLat.of B := ⟨φ⟩

/-- Unfolding equation for `InfLat.ofHom`. -/
theorem ofHom_def {A B : Type u} [CompleteLattice A] [CompleteLattice B] (φ : sInfHom A B) :
    ofHom φ = ⟨φ⟩ := rfl

/-- Extensionality for morphisms in `InfLat`. -/
@[ext]
theorem ext {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) : f = g :=
  Hom.ext (sInfHom.ext h)

/-- The underlying `sInfHom` of an identity morphism in `InfLat`. -/
@[simp, grind =]
theorem hom_id (X : InfLat.{u}) : (𝟙 X : X ⟶ X).hom = sInfHom.id X := rfl

/-- The underlying `sInfHom` of a composite morphism in `InfLat`. -/
@[simp, grind =]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- The underlying `sInfHom` of `InfLat.ofHom φ` is `φ`. -/
@[simp, grind =]
theorem hom_ofHom {A B : Type u} [CompleteLattice A] [CompleteLattice B] (φ : sInfHom A B) :
    (ofHom φ).hom = φ := rfl

/-- Construct an isomorphism in `InfLat` from an order isomorphism between complete lattices. -/
@[expose]
def Iso.mk (e : X ≃o Y) : X ≅ Y where
  hom := ⟨⟨e, map_sInf e⟩⟩
  inv := ⟨⟨e.symm, map_sInf e.symm⟩⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Pointwise evaluation of the forward direction of `InfLat.Iso.mk`. -/
@[simp, grind =]
theorem iso_mk_hom_apply (e : X ≃o Y) (x : X) : (Iso.mk e).hom.hom x = e x := rfl

/-- Pointwise evaluation of the inverse direction of `InfLat.Iso.mk`. -/
@[simp, grind =]
theorem iso_mk_inv_apply (e : X ≃o Y) (y : Y) : (Iso.mk e).inv.hom y = e.symm y := rfl

/-- Extract an order isomorphism on underlying complete lattices from an isomorphism in `InfLat`. -/
@[expose]
def orderIsoOfIso (i : X ≅ Y) : X ≃o Y where
  toFun := i.hom.hom
  invFun := i.inv.hom
  left_inv x := by
    have h := congrArg (fun f : X ⟶ X ↦ f.hom x) i.hom_inv_id
    rw [hom_comp, hom_id] at h
    exact h
  right_inv y := by
    have h := congrArg (fun f : Y ⟶ Y ↦ f.hom y) i.inv_hom_id
    rw [hom_comp, hom_id] at h
    exact h
  map_rel_iff' {x₁ x₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono i.hom.hom h⟩
    have h' : i.inv.hom (i.hom.hom x₁) ≤ i.inv.hom (i.hom.hom x₂) := OrderHomClass.mono _ h
    have h₁ : i.inv.hom (i.hom.hom x₁) = x₁ := by
      have hx := congrArg (fun f : X ⟶ X ↦ f.hom x₁) i.hom_inv_id
      rw [hom_comp, hom_id] at hx
      exact hx
    have h₂ : i.inv.hom (i.hom.hom x₂) = x₂ := by
      have hx := congrArg (fun f : X ⟶ X ↦ f.hom x₂) i.hom_inv_id
      rw [hom_comp, hom_id] at hx
      exact hx
    rwa [h₁, h₂] at h'

end BasicAPI

end InfLat

/-! ### Part 2: Galois-adjoint duality between `InfLat` and `SupLatᵒᵖ` -/

section GaloisAdjoints

variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]

private lemma gc_leftAdjointFun (g : sInfHom M L) :
    GaloisConnection (fun a : L ↦ sInf {b : M | a ≤ g b}) g := fun a b ↦
  ⟨fun h ↦ by
    have h1 : a ≤ g (sInf {c : M | a ≤ g c}) := by
      rw [map_sInf g, le_sInf_iff]
      rintro y ⟨c, hc, rfl⟩
      exact hc
    exact h1.trans (OrderHomClass.mono g h),
   fun h ↦ sInf_le h⟩

/-- The unique `sSup`-preserving left adjoint of an `sInf`-preserving map `g : sInfHom M L`
between complete lattices, defined by `a ↦ sInf {b : M | a ≤ g b}`. -/
@[expose]
def galoisLeftAdjoint (g : sInfHom M L) : sSupHom L M where
  toFun a := sInf {b : M | a ≤ g b}
  map_sSup' S := by
    rw [sSup_image]
    exact (gc_leftAdjointFun g).l_sSup

/-- Unfolding equation for `Order.galoisLeftAdjoint` as a function. -/
theorem galoisLeftAdjoint_def (g : sInfHom M L) :
    ⇑(galoisLeftAdjoint g) = fun a : L ↦ sInf {b : M | a ≤ g b} := rfl

/-- Pointwise evaluation formula for `Order.galoisLeftAdjoint`. -/
@[simp, grind =]
theorem galoisLeftAdjoint_apply (g : sInfHom M L) (a : L) :
    galoisLeftAdjoint g a = sInf {b : M | a ≤ g b} := rfl

/-- `Order.galoisLeftAdjoint g` is left Galois adjoint to `g`. -/
theorem galoisConnection_galoisLeftAdjoint (g : sInfHom M L) :
    GaloisConnection (galoisLeftAdjoint g) g :=
  gc_leftAdjointFun g

/-- Adjunction equivalence `galoisLeftAdjoint g a ≤ b ↔ a ≤ g b`. -/
theorem galoisLeftAdjoint_le_iff (g : sInfHom M L) {a : L} {b : M} :
    galoisLeftAdjoint g a ≤ b ↔ a ≤ g b :=
  galoisConnection_galoisLeftAdjoint g a b

/-- Uniqueness of the left adjoint of `g : sInfHom M L`. -/
theorem galoisLeftAdjoint_unique {g : sInfHom M L} {f : sSupHom L M}
    (hgc : GaloisConnection f g) : f = galoisLeftAdjoint g :=
  DFunLike.ext _ _ fun _ ↦ hgc.l_unique (galoisConnection_galoisLeftAdjoint g) fun _ ↦ rfl

/-- The left adjoint of the identity `sInfHom.id L` is `sSupHom.id L`. -/
@[simp, grind =]
theorem galoisLeftAdjoint_id : galoisLeftAdjoint (sInfHom.id L) = sSupHom.id L :=
  (galoisLeftAdjoint_unique (g := sInfHom.id L) (f := sSupHom.id L) GaloisConnection.id).symm

/-- Contravariant functoriality of `Order.galoisLeftAdjoint` under composition. -/
@[simp, grind =]
theorem galoisLeftAdjoint_comp (h : sInfHom N M) (g : sInfHom M L) :
    galoisLeftAdjoint (g.comp h) = (galoisLeftAdjoint h).comp (galoisLeftAdjoint g) :=
  (galoisLeftAdjoint_unique (g := g.comp h)
    (f := (galoisLeftAdjoint h).comp (galoisLeftAdjoint g))
    ((galoisConnection_galoisLeftAdjoint g).compose (galoisConnection_galoisLeftAdjoint h))).symm

private lemma gc_rightAdjointFun (f : sSupHom L M) :
    GaloisConnection f (fun b : M ↦ sSup {a : L | f a ≤ b}) := fun a b ↦
  ⟨fun h ↦ le_sSup h, fun h ↦
    (OrderHomClass.mono f h).trans <| (map_sSup f {c : L | f c ≤ b}).le.trans <|
      sSup_le <| by rintro _ ⟨c, hc, rfl⟩; exact hc⟩

/-- The unique `sInf`-preserving right adjoint of an `sSup`-preserving map `f : sSupHom L M`
between complete lattices, defined by `b ↦ sSup {a : L | f a ≤ b}`. -/
@[expose]
def galoisRightAdjoint (f : sSupHom L M) : sInfHom M L where
  toFun b := sSup {a : L | f a ≤ b}
  map_sInf' T := by
    rw [sInf_image]
    exact (gc_rightAdjointFun f).u_sInf

/-- Unfolding equation for `Order.galoisRightAdjoint` as a function. -/
theorem galoisRightAdjoint_def (f : sSupHom L M) :
    ⇑(galoisRightAdjoint f) = fun b : M ↦ sSup {a : L | f a ≤ b} := rfl

/-- Pointwise evaluation formula for `Order.galoisRightAdjoint`. -/
@[simp, grind =]
theorem galoisRightAdjoint_apply (f : sSupHom L M) (b : M) :
    galoisRightAdjoint f b = sSup {a : L | f a ≤ b} := rfl

/-- `Order.galoisRightAdjoint f` is right Galois adjoint to `f`. -/
theorem galoisConnection_galoisRightAdjoint (f : sSupHom L M) :
    GaloisConnection f (galoisRightAdjoint f) :=
  gc_rightAdjointFun f

/-- Adjunction equivalence `a ≤ galoisRightAdjoint f b ↔ f a ≤ b`. -/
theorem le_galoisRightAdjoint_iff (f : sSupHom L M) {a : L} {b : M} :
    a ≤ galoisRightAdjoint f b ↔ f a ≤ b :=
  (galoisConnection_galoisRightAdjoint f a b).symm

/-- Uniqueness of the right adjoint of `f : sSupHom L M`. -/
theorem galoisRightAdjoint_unique {f : sSupHom L M} {g : sInfHom M L}
    (hgc : GaloisConnection f g) : g = galoisRightAdjoint f :=
  DFunLike.ext _ _ fun _ ↦ hgc.u_unique (galoisConnection_galoisRightAdjoint f) fun _ ↦ rfl

/-- The right adjoint of the identity `sSupHom.id L` is `sInfHom.id L`. -/
@[simp, grind =]
theorem galoisRightAdjoint_id : galoisRightAdjoint (sSupHom.id L) = sInfHom.id L :=
  (galoisRightAdjoint_unique (f := sSupHom.id L) (g := sInfHom.id L) GaloisConnection.id).symm

/-- Contravariant functoriality of `Order.galoisRightAdjoint` under composition. -/
@[simp, grind =]
theorem galoisRightAdjoint_comp (f : sSupHom M N) (e : sSupHom L M) :
    galoisRightAdjoint (f.comp e) = (galoisRightAdjoint e).comp (galoisRightAdjoint f) :=
  (galoisRightAdjoint_unique (f := f.comp e)
    (g := (galoisRightAdjoint e).comp (galoisRightAdjoint f))
    ((galoisConnection_galoisRightAdjoint e).compose
      (galoisConnection_galoisRightAdjoint f))).symm

/-- Taking the right adjoint of `Order.galoisLeftAdjoint g` recovers `g`. -/
@[simp, grind =]
theorem galoisRightAdjoint_galoisLeftAdjoint (g : sInfHom M L) :
    galoisRightAdjoint (galoisLeftAdjoint g) = g :=
  (galoisRightAdjoint_unique (galoisConnection_galoisLeftAdjoint g)).symm

/-- Taking the left adjoint of `Order.galoisRightAdjoint f` recovers `f`. -/
@[simp, grind =]
theorem galoisLeftAdjoint_galoisRightAdjoint (f : sSupHom L M) :
    galoisLeftAdjoint (galoisRightAdjoint f) = f :=
  (galoisLeftAdjoint_unique (galoisConnection_galoisRightAdjoint f)).symm

end GaloisAdjoints

namespace InfLat

section Duality

/-- Contravariant functor `InfLat.{u} ⥤ (SupLat.{u})ᵒᵖ` sending an inflattice `X` to `op X`
and an `sInf`-preserving map to its left Galois adjoint. -/
@[expose]
def toSupLatOp : InfLat.{u} ⥤ (SupLat.{u})ᵒᵖ where
  obj X := op (SupLat.of X)
  map f := (SupLat.ofHom (galoisLeftAdjoint f.hom)).op
  map_id X := Quiver.Hom.unop_inj (SupLat.Hom.ext (galoisLeftAdjoint_id (L := X)))
  map_comp f g := Quiver.Hom.unop_inj (SupLat.Hom.ext (galoisLeftAdjoint_comp f.hom g.hom))

/-- Object action of `InfLat.toSupLatOp`. -/
@[simp, grind =]
theorem toSupLatOp_obj (X : InfLat.{u}) : toSupLatOp.obj X = op (SupLat.of X) := rfl

/-- Morphism action of `InfLat.toSupLatOp`. -/
@[simp, grind =]
theorem toSupLatOp_map {X Y : InfLat.{u}} (f : X ⟶ Y) :
    toSupLatOp.map f = (SupLat.ofHom (galoisLeftAdjoint f.hom)).op := rfl

/-- Quasi-inverse functor `(SupLat.{u})ᵒᵖ ⥤ InfLat.{u}` sending `op X` to `InfLat.of X`
and an `sSup`-preserving map to its right Galois adjoint. -/
@[expose]
def fromSupLatOp : (SupLat.{u})ᵒᵖ ⥤ InfLat.{u} where
  obj X := InfLat.of X.unop
  map f := InfLat.ofHom (galoisRightAdjoint f.unop.hom)
  map_id X := InfLat.Hom.ext (galoisRightAdjoint_id (L := X.unop))
  map_comp f g := InfLat.Hom.ext (galoisRightAdjoint_comp f.unop.hom g.unop.hom)

/-- Object action of `InfLat.fromSupLatOp`. -/
@[simp, grind =]
theorem fromSupLatOp_obj (X : (SupLat.{u})ᵒᵖ) : fromSupLatOp.obj X = InfLat.of X.unop := rfl

/-- Morphism action of `InfLat.fromSupLatOp`. -/
@[simp, grind =]
theorem fromSupLatOp_map {X Y : (SupLat.{u})ᵒᵖ} (f : X ⟶ Y) :
    fromSupLatOp.map f = InfLat.ofHom (galoisRightAdjoint f.unop.hom) := rfl

/-- The Galois-adjoint duality `InfLat.{u} ≌ (FormalTopology.SupLat.{u})ᵒᵖ`. -/
@[expose]
def equivSupLatOp : InfLat.{u} ≌ (SupLat.{u})ᵒᵖ where
  functor := toSupLatOp
  inverse := fromSupLatOp
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun {X Y} f ↦ by
    ext x
    simp [galoisRightAdjoint_galoisLeftAdjoint])
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun {X Y} f ↦ by
    apply Quiver.Hom.unop_inj
    ext x
    simp [galoisLeftAdjoint_galoisRightAdjoint])
  functor_unitIso_comp X := by
    apply Quiver.Hom.unop_inj
    ext x
    dsimp [NatIso.ofComponents]
    simp

/-- Underlying functor of `InfLat.equivSupLatOp`. -/
@[simp, grind =]
theorem equivSupLatOp_functor : equivSupLatOp.{u}.functor = toSupLatOp.{u} := rfl

/-- Underlying inverse functor of `InfLat.equivSupLatOp`. -/
@[simp, grind =]
theorem equivSupLatOp_inverse : equivSupLatOp.{u}.inverse = fromSupLatOp.{u} := rfl

end Duality

/-! ### Part 3: Zero object, indexed products, coproducts, and biproducts -/

section ZeroAndBiproducts

/-- The one-element inflattice `InfLat.of PUnit` is a zero object in `InfLat`. -/
theorem isZero_of_pUnit : IsZero (InfLat.of PUnit.{u + 1}) where
  unique_to Y := ⟨{
    default := ⟨({
      toFun := fun _ ↦ (⊤ : Y)
      map_sInf' := fun _ ↦ le_antisymm
        (le_sInf fun _ h ↦ by rcases h with ⟨_, _, rfl⟩; exact le_rfl) le_top
    } : sInfHom PUnit.{u + 1} Y)⟩
    uniq := fun f ↦ by
      ext ⟨⟩
      exact map_top f.hom
  }⟩
  unique_from X := ⟨{
    default := ⟨({
      toFun := fun _ ↦ (⊤ : PUnit.{u + 1})
      map_sInf' := fun _ ↦ rfl
    } : sInfHom X PUnit.{u + 1})⟩
    uniq := fun _ ↦ by ext _
  }⟩

/-- `InfLat` has a zero object, namely `InfLat.of PUnit`. -/
instance instHasZeroObject : HasZeroObject InfLat.{u} :=
  ⟨⟨InfLat.of PUnit.{u + 1}, isZero_of_pUnit⟩⟩

/-- `InfLat` has zero morphisms, with `0 : X ⟶ Y` given by the constant-`⊤` map. -/
instance instHasZeroMorphisms : HasZeroMorphisms InfLat.{u} where
  zero X Y := ⟨⟨({
    toFun := fun _ ↦ (⊤ : Y)
    map_sInf' := fun _ ↦ le_antisymm
      (le_sInf fun _ h ↦ by rcases h with ⟨_, _, rfl⟩; exact le_rfl) le_top
  } : sInfHom X Y)⟩⟩
  comp_zero := by intro _ _ _ _; ext _; rfl
  zero_comp := by intro _ _ _ g; ext _; exact map_top g.hom

/-- Pointwise evaluation of the zero morphism in `InfLat`. -/
@[simp, grind =]
theorem zero_hom_apply {X Y : InfLat.{u}} (x : X) : ((0 : X ⟶ Y).hom x) = ⊤ := rfl

variable {I : Type v}

/-- The coordinatewise complete lattice product `∀ i : I, L i` in `InfLat.{max u v}`. -/
abbrev piObj (L : I → InfLat.{max u v}) : InfLat.{max u v} :=
  InfLat.of (∀ i : I, L i)

/-- Unfolding equation for `InfLat.piObj`. -/
theorem piObj_def (L : I → InfLat.{max u v}) : piObj L = InfLat.of (∀ i : I, L i) := rfl

/-- Projection `piObj L ⟶ L i` evaluating a tuple at coordinate `i`. -/
@[expose]
noncomputable def piProj (L : I → InfLat.{max u v}) (i : I) : piObj L ⟶ L i :=
  ⟨({
    toFun := fun x ↦ x i
    map_sInf' := fun S ↦ by rw [sInf_image, sInf_apply, iInf_subtype]
  } : sInfHom (∀ j, L j) (L i))⟩

/-- Unfolding equation for `InfLat.piProj`. -/
theorem piProj_def (L : I → InfLat.{max u v}) (i : I) :
    ⇑(piProj L i).hom = fun x : ∀ j, L j ↦ x i := rfl

/-- Pointwise evaluation of `InfLat.piProj`. -/
@[simp, grind =]
theorem piProj_apply (L : I → InfLat.{max u v}) (i : I) (x : piObj L) :
    (piProj L i).hom x = x i := rfl

/-- Universal tuple morphism `A ⟶ piObj L` induced by a family `f : ∀ i, A ⟶ L i`. -/
@[expose]
noncomputable def piLift {L : I → InfLat.{max u v}} {A : InfLat.{max u v}} (f : ∀ i, A ⟶ L i) :
    A ⟶ piObj L :=
  ⟨({
    toFun := fun a i ↦ (f i).hom a
    map_sInf' := fun S ↦ by
      funext i
      rw [map_sInf (f i).hom S, sInf_image, sInf_apply, iInf_subtype, iInf_image]
  } : sInfHom A (∀ i, L i))⟩

/-- Unfolding equation for `InfLat.piLift`. -/
theorem piLift_def {L : I → InfLat.{max u v}} {A : InfLat.{max u v}} (f : ∀ i, A ⟶ L i) :
    ⇑(piLift f).hom = fun a i ↦ (f i).hom a := rfl

/-- Pointwise coordinate evaluation of `InfLat.piLift`. -/
@[simp, grind =]
theorem piLift_apply {L : I → InfLat.{max u v}} {A : InfLat.{max u v}}
    (f : ∀ i, A ⟶ L i) (a : A) (i : I) :
    (piLift f).hom a i = (f i).hom a := rfl

/-- Composition of `InfLat.piLift` with a coordinate projection recovers the corresponding
factor. -/
@[simp, grind =]
theorem piLift_comp_piProj {L : I → InfLat.{max u v}} {A : InfLat.{max u v}}
    (f : ∀ i, A ⟶ L i) (i : I) :
    piLift f ≫ piProj L i = f i := by
  ext a; rfl

/-- The explicit limit fan for an indexed family `L : I → InfLat.{max u v}`. -/
@[expose]
noncomputable def piFan (L : I → InfLat.{max u v}) : Fan L :=
  Fan.mk (piObj L) (piProj L)

/-- Point of `InfLat.piFan`. -/
@[simp, grind =]
theorem piFan_pt (L : I → InfLat.{max u v}) : (piFan L).pt = piObj L := rfl

/-- Projections of `InfLat.piFan`. -/
@[simp, grind =]
theorem piFan_proj (L : I → InfLat.{max u v}) (i : I) : (piFan L).proj i = piProj L i := rfl

/-- `InfLat.piFan L` is a limit cone (categorical product) in `InfLat`. -/
@[expose]
noncomputable def isLimitPiFan (L : I → InfLat.{max u v}) : IsLimit (piFan L) :=
  Fan.IsLimit.mk (piFan L) (fun s ↦ piLift s.proj) (fun s i ↦ piLift_comp_piProj s.proj i)
    (fun s m hm ↦ by
      apply InfLat.ext
      intro a
      funext i
      have hi := congrArg (fun g : s.pt ⟶ L i ↦ g.hom a) (hm i)
      change m.hom a i = (s.proj i).hom a at hi
      exact hi)

/-- Every indexed family `L : I → InfLat.{max u v}` has a categorical product in `InfLat`. -/
instance instHasProduct (L : I → InfLat.{max u v}) : HasProduct L :=
  ⟨⟨⟨piFan L, isLimitPiFan L⟩⟩⟩

/-- `InfLat.{max u v}` has products of shape `I` for every `I : Type v`. -/
instance instHasProductsOfShape : HasProductsOfShape I InfLat.{max u v} :=
  ⟨fun F ↦ hasLimit_of_iso (Discrete.natIsoFunctor (F := F)).symm⟩

/-- `InfLat.{u}` has all `u`-small products. -/
instance instHasProducts : HasProducts.{u} InfLat.{u} :=
  fun _ ↦ instHasProductsOfShape

/-- Coproduct injection `L i ⟶ piObj L` placing `x` at coordinate `i` and `⊤` elsewhere. -/
@[expose]
noncomputable def piInl (L : I → InfLat.{max u v}) (i : I) : L i ⟶ piObj L := by
  classical
  exact ⟨({
    toFun := fun x ↦ Function.update (⊤ : ∀ j, L j) i x
    map_sInf' := fun S ↦ by
      funext k
      rw [sInf_apply, iInf_subtype, iInf_image]
      by_cases hki : k = i
      · subst hki
        simp [Function.update_self, sInf_eq_iInf]
      · simp [Function.update_of_ne hki]
  } : sInfHom (L i) (∀ j, L j))⟩

/-- Pointwise evaluation of `InfLat.piInl` at coordinate `i`. -/
@[simp, grind =]
theorem piInl_apply_self (L : I → InfLat.{max u v}) (i : I) (x : L i) :
    (piInl L i).hom x i = x := by
  classical
  change Function.update (⊤ : ∀ j, L j) i x i = x
  simp

/-- Pointwise evaluation of `InfLat.piInl` at a coordinate `j ≠ i`. -/
@[simp, grind =]
theorem piInl_apply_ne (L : I → InfLat.{max u v}) {i j : I} (hji : j ≠ i) (x : L i) :
    (piInl L i).hom x j = ⊤ := by
  classical
  change Function.update (⊤ : ∀ k, L k) i x j = ⊤
  simp [hji]

/-- Composing `piInl L i` with `piProj L i` yields the identity on `L i`. -/
@[simp, grind =]
theorem piInl_comp_piProj_self (L : I → InfLat.{max u v}) (i : I) :
    piInl L i ≫ piProj L i = 𝟙 (L i) := by
  ext x
  rw [hom_comp, sInfHom.comp_apply, piProj_apply, piInl_apply_self, hom_id, sInfHom.id_apply]

/-- Composing `piInl L i` with `piProj L j` for `i ≠ j` yields the zero morphism. -/
@[simp, grind =]
theorem piInl_comp_piProj_ne (L : I → InfLat.{max u v}) {i j : I} (hij : i ≠ j) :
    piInl L i ≫ piProj L j = 0 := by
  ext x
  rw [hom_comp, sInfHom.comp_apply, piProj_apply, piInl_apply_ne L hij.symm, zero_hom_apply]

/-- Universal cotuple morphism `piObj L ⟶ B` induced by a family `g : ∀ i, L i ⟶ B`,
defined by `x ↦ ⨅ i, (g i).hom (x i)`. -/
@[expose]
noncomputable def piDesc {L : I → InfLat.{max u v}} {B : InfLat.{max u v}} (g : ∀ i, L i ⟶ B) :
    piObj L ⟶ B :=
  ⟨({
    toFun := fun x ↦ ⨅ i, (g i).hom (x i)
    map_sInf' := fun S ↦ by
      have hpt : ∀ i, (g i).hom ((sInf S) i) = ⨅ x ∈ S, (g i).hom (x i) := fun i ↦ by
        have hi : (sInf S) i = sInf ((fun x : ∀ j, L j ↦ x i) '' S) := by
          rw [sInf_image, sInf_apply, iInf_subtype]
        rw [hi, map_sInf (g i).hom, sInf_image, iInf_image]
      simp_rw [hpt]
      rw [iInf_comm, sInf_image]
      exact iInf_congr fun _ ↦ iInf_comm
  } : sInfHom (∀ i, L i) B)⟩

/-- Unfolding equation for `InfLat.piDesc`. -/
theorem piDesc_def {L : I → InfLat.{max u v}} {B : InfLat.{max u v}} (g : ∀ i, L i ⟶ B) :
    ⇑(piDesc g).hom = fun x ↦ ⨅ i, (g i).hom (x i) := rfl

/-- Pointwise evaluation of `InfLat.piDesc`. -/
@[simp, grind =]
theorem piDesc_apply {L : I → InfLat.{max u v}} {B : InfLat.{max u v}}
    (g : ∀ i, L i ⟶ B) (x : piObj L) :
    (piDesc g).hom x = ⨅ i, (g i).hom (x i) := rfl

/-- Composing `piInl L i` with `piDesc g` recovers `g i`. -/
@[simp, grind =]
theorem piInl_comp_piDesc {L : I → InfLat.{max u v}} {B : InfLat.{max u v}}
    (g : ∀ i, L i ⟶ B) (i : I) :
    piInl L i ≫ piDesc g = g i := by
  ext x
  change (⨅ j, (g j).hom ((piInl L i).hom x j)) = (g i).hom x
  refine le_antisymm (iInf_le_of_le i ?_) (le_iInf fun j ↦ ?_)
  · rw [piInl_apply_self]
  · by_cases hji : j = i
    · subst hji; rw [piInl_apply_self]
    · rw [piInl_apply_ne L hji x, map_top (g j).hom]
      exact le_top

/-- Every element `x` of `piObj L` is the infimum of its coordinate injections
`piInl L i (x i)`. -/
theorem sInf_piInl_eq (L : I → InfLat.{max u v}) (x : piObj L) :
    (⨅ i : I, (piInl L i).hom (x i)) = x := by
  funext j
  rw [iInf_apply]
  refine le_antisymm (iInf_le_of_le j ?_) (le_iInf fun i ↦ ?_)
  · rw [piInl_apply_self]
  · by_cases hji : j = i
    · subst hji; rw [piInl_apply_self]
    · rw [piInl_apply_ne L hji]; exact le_top

/-- The explicit colimit cofan for an indexed family `L : I → InfLat.{max u v}`. -/
@[expose]
noncomputable def piCofan (L : I → InfLat.{max u v}) : Cofan L :=
  Cofan.mk (piObj L) (piInl L)

/-- Point of `InfLat.piCofan`. -/
@[simp, grind =]
theorem piCofan_pt (L : I → InfLat.{max u v}) : (piCofan L).pt = piObj L := rfl

/-- Injections of `InfLat.piCofan`. -/
@[simp, grind =]
theorem piCofan_inj (L : I → InfLat.{max u v}) (i : I) : (piCofan L).inj i = piInl L i := rfl

/-- `InfLat.piCofan L` is a colimit cocone (categorical coproduct) in `InfLat`. -/
@[expose]
noncomputable def isColimitPiCofan (L : I → InfLat.{max u v}) : IsColimit (piCofan L) :=
  Cofan.IsColimit.mk (piCofan L) (fun s ↦ piDesc s.inj) (fun s i ↦ piInl_comp_piDesc s.inj i)
    (fun s m hm ↦ by
      let m' : piObj L ⟶ s.pt := m
      change ∀ j, piInl L j ≫ m' = s.inj j at hm
      change m' = piDesc s.inj
      apply InfLat.ext
      intro x
      have hx : (x : ∀ i, L i) = ⨅ i : I, (piInl L i).hom (x i) := (sInf_piInl_eq L x).symm
      have hmap : m'.hom x = ⨅ i : I, m'.hom ((piInl L i).hom (x i)) := by
        conv_lhs => rw [hx]
        exact map_iInf m'.hom (fun i ↦ (piInl L i).hom (x i))
      rw [hmap, piDesc_apply]
      refine iInf_congr fun i ↦ ?_
      have hi := congrArg (fun g : L i ⟶ s.pt ↦ g.hom (x i)) (hm i)
      change m'.hom ((piInl L i).hom (x i)) = (s.inj i).hom (x i) at hi
      exact hi)

/-- Every indexed family `L : I → InfLat.{max u v}` has a categorical coproduct in `InfLat`. -/
instance instHasCoproduct (L : I → InfLat.{max u v}) : HasCoproduct L :=
  ⟨⟨⟨piCofan L, isColimitPiCofan L⟩⟩⟩

/-- `InfLat.{max u v}` has coproducts of shape `I` for every `I : Type v`. -/
instance instHasCoproductsOfShape : HasCoproductsOfShape I InfLat.{max u v} :=
  ⟨fun F ↦ hasColimit_of_iso (Discrete.natIsoFunctor (F := F))⟩

/-- `InfLat.{u}` has all `u`-small coproducts. -/
instance instHasCoproducts : HasCoproducts.{u} InfLat.{u} :=
  fun _ ↦ instHasCoproductsOfShape

/-- The canonical bicone on `piObj L` witnessing that `piObj L` is simultaneously a product and a
coproduct (biproduct) in `InfLat`. -/
@[expose]
noncomputable def piBicone (L : I → InfLat.{max u v}) : Bicone L where
  pt := piObj L
  π := piProj L
  ι := piInl L
  ι_π i j := by
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

/-- `InfLat.piBicone L` is a bilimit bicone in `InfLat`. -/
@[expose]
noncomputable def isBilimitPiBicone (L : I → InfLat.{max u v}) : (piBicone L).IsBilimit where
  isLimit := isLimitPiFan L
  isColimit := isColimitPiCofan L

/-- Every indexed family `L : I → InfLat.{max u v}` has a categorical biproduct in `InfLat`. -/
instance instHasBiproduct (L : I → InfLat.{max u v}) : HasBiproduct L :=
  ⟨⟨⟨piBicone L, isBilimitPiBicone L⟩⟩⟩

/-- `InfLat.{max u v}` has biproducts of shape `I` for every `I : Type v`. -/
instance instHasBiproductsOfShape : HasBiproductsOfShape I InfLat.{max u v} :=
  ⟨fun L ↦ instHasBiproduct L⟩

/-- Coordinatewise functorial action on morphisms `piObj L ⟶ piObj M`. -/
@[expose]
noncomputable def piMap {L M : I → InfLat.{max u v}} (f : ∀ i, L i ⟶ M i) : piObj L ⟶ piObj M :=
  piLift fun i ↦ piProj L i ≫ f i

/-- Unfolding equation for `InfLat.piMap`. -/
theorem piMap_def {L M : I → InfLat.{max u v}} (f : ∀ i, L i ⟶ M i) :
    piMap f = piLift fun i ↦ piProj L i ≫ f i := rfl

/-- Pointwise coordinate evaluation of `InfLat.piMap`. -/
@[simp, grind =]
theorem piMap_apply {L M : I → InfLat.{max u v}} (f : ∀ i, L i ⟶ M i) (x : piObj L) (i : I) :
    (piMap f).hom x i = (f i).hom (x i) := rfl

/-- `InfLat.piMap` preserves identities. -/
@[simp, grind =]
theorem piMap_id (L : I → InfLat.{max u v}) : piMap (fun i ↦ 𝟙 (L i)) = 𝟙 (piObj L) := by
  ext x; rfl

/-- `InfLat.piMap` preserves composition. -/
@[simp, grind =]
theorem piMap_comp {L M N : I → InfLat.{max u v}}
    (f : ∀ i, L i ⟶ M i) (g : ∀ i, M i ⟶ N i) :
    piMap f ≫ piMap g = piMap (fun i ↦ f i ≫ g i) := by
  ext x; rfl

/-! #### Indexed products and coproducts in `FormalTopology.SupLat` -/

/-- The coordinatewise complete lattice product `∀ i : I, L i` in `SupLat.{max u v}`. -/
abbrev supLatPiObj (L : I → SupLat.{max u v}) : SupLat.{max u v} :=
  SupLat.of (∀ i : I, L i)

/-- Unfolding equation for `InfLat.supLatPiObj`. -/
theorem supLatPiObj_def (L : I → SupLat.{max u v}) :
    supLatPiObj L = SupLat.of (∀ i : I, L i) := rfl

/-- Projection `supLatPiObj L ⟶ L i` evaluating a tuple at coordinate `i`. -/
@[expose]
noncomputable def supLatPiProj (L : I → SupLat.{max u v}) (i : I) : supLatPiObj L ⟶ L i :=
  ⟨({
    toFun := fun x ↦ x i
    map_sSup' := fun S ↦ by rw [sSup_image, sSup_apply, iSup_subtype]
  } : sSupHom (∀ j, L j) (L i))⟩

/-- Pointwise evaluation of `InfLat.supLatPiProj`. -/
@[simp, grind =]
theorem supLatPiProj_apply (L : I → SupLat.{max u v}) (i : I) (x : supLatPiObj L) :
    (supLatPiProj L i).hom x = x i := rfl

/-- Universal tuple morphism `A ⟶ supLatPiObj L` in `SupLat`. -/
@[expose]
noncomputable def supLatPiLift {L : I → SupLat.{max u v}} {A : SupLat.{max u v}}
    (f : ∀ i, A ⟶ L i) : A ⟶ supLatPiObj L :=
  ⟨({
    toFun := fun a i ↦ (f i).hom a
    map_sSup' := fun S ↦ by
      funext i
      rw [map_sSup (f i).hom S, sSup_image, sSup_apply, iSup_subtype, iSup_image]
  } : sSupHom A (∀ i, L i))⟩

/-- Pointwise coordinate evaluation of `InfLat.supLatPiLift`. -/
@[simp, grind =]
theorem supLatPiLift_apply {L : I → SupLat.{max u v}} {A : SupLat.{max u v}}
    (f : ∀ i, A ⟶ L i) (a : A) (i : I) :
    (supLatPiLift f).hom a i = (f i).hom a := rfl

/-- Composing `supLatPiLift f` with `supLatPiProj L i` recovers `f i`. -/
@[simp, grind =]
theorem supLatPiLift_comp_supLatPiProj {L : I → SupLat.{max u v}} {A : SupLat.{max u v}}
    (f : ∀ i, A ⟶ L i) (i : I) :
    supLatPiLift f ≫ supLatPiProj L i = f i := by
  ext a; rfl

/-- `Fan.mk (supLatPiObj L) (supLatPiProj L)` is a limit fan in `SupLat`. -/
@[expose]
noncomputable def isLimitSupLatPiFan (L : I → SupLat.{max u v}) :
    IsLimit (Fan.mk (supLatPiObj L) (supLatPiProj L)) :=
  Fan.IsLimit.mk (Fan.mk (supLatPiObj L) (supLatPiProj L))
    (fun s ↦ supLatPiLift s.proj)
    (fun s i ↦ supLatPiLift_comp_supLatPiProj s.proj i)
    (fun s m hm ↦ by
      apply SupLat.ext
      intro a
      funext i
      have hi := congrArg (fun g : s.pt ⟶ L i ↦ g.hom a) (hm i)
      change m.hom a i = (s.proj i).hom a at hi
      exact hi)

/-- Coproduct injection `L i ⟶ supLatPiObj L` placing `x` at coordinate `i` and `⊥` elsewhere. -/
@[expose]
noncomputable def supLatPiInl (L : I → SupLat.{max u v}) (i : I) : L i ⟶ supLatPiObj L := by
  classical
  exact ⟨({
    toFun := fun x ↦ Function.update (⊥ : ∀ j, L j) i x
    map_sSup' := fun S ↦ by
      funext k
      rw [sSup_apply, iSup_subtype, iSup_image]
      by_cases hki : k = i
      · subst hki
        simp [Function.update_self, sSup_eq_iSup]
      · simp [Function.update_of_ne hki]
  } : sSupHom (L i) (∀ j, L j))⟩

/-- Pointwise evaluation of `InfLat.supLatPiInl` at coordinate `i`. -/
@[simp, grind =]
theorem supLatPiInl_apply_self (L : I → SupLat.{max u v}) (i : I) (x : L i) :
    (supLatPiInl L i).hom x i = x := by
  classical
  change Function.update (⊥ : ∀ j, L j) i x i = x
  simp

/-- Pointwise evaluation of `InfLat.supLatPiInl` at a coordinate `j ≠ i`. -/
@[simp, grind =]
theorem supLatPiInl_apply_ne (L : I → SupLat.{max u v}) {i j : I} (hji : j ≠ i) (x : L i) :
    (supLatPiInl L i).hom x j = ⊥ := by
  classical
  change Function.update (⊥ : ∀ k, L k) i x j = ⊥
  simp [hji]

/-- Universal cotuple morphism `supLatPiObj L ⟶ B` in `SupLat`, defined by
`x ↦ ⨆ i, (g i).hom (x i)`. -/
@[expose]
noncomputable def supLatPiDesc {L : I → SupLat.{max u v}} {B : SupLat.{max u v}}
    (g : ∀ i, L i ⟶ B) : supLatPiObj L ⟶ B :=
  ⟨({
    toFun := fun x ↦ ⨆ i, (g i).hom (x i)
    map_sSup' := fun S ↦ by
      have hpt : ∀ i, (g i).hom ((sSup S) i) = ⨆ x ∈ S, (g i).hom (x i) := fun i ↦ by
        have hi : (sSup S) i = sSup ((fun x : ∀ j, L j ↦ x i) '' S) := by
          rw [sSup_image, sSup_apply, iSup_subtype]
        rw [hi, map_sSup (g i).hom, sSup_image, iSup_image]
      simp_rw [hpt]
      rw [iSup_comm, sSup_image]
      exact iSup_congr fun _ ↦ iSup_comm
  } : sSupHom (∀ i, L i) B)⟩

/-- Pointwise evaluation of `InfLat.supLatPiDesc`. -/
@[simp, grind =]
theorem supLatPiDesc_apply {L : I → SupLat.{max u v}} {B : SupLat.{max u v}}
    (g : ∀ i, L i ⟶ B) (x : supLatPiObj L) :
    (supLatPiDesc g).hom x = ⨆ i, (g i).hom (x i) := rfl

/-- Composing `supLatPiInl L i` with `supLatPiDesc g` recovers `g i`. -/
@[simp, grind =]
theorem supLatPiInl_comp_supLatPiDesc {L : I → SupLat.{max u v}} {B : SupLat.{max u v}}
    (g : ∀ i, L i ⟶ B) (i : I) :
    supLatPiInl L i ≫ supLatPiDesc g = g i := by
  ext x
  change (⨆ j, (g j).hom ((supLatPiInl L i).hom x j)) = (g i).hom x
  refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le i ?_)
  · by_cases hji : j = i
    · subst hji; rw [supLatPiInl_apply_self]
    · rw [supLatPiInl_apply_ne L hji x, map_bot (g j).hom]
      exact bot_le
  · rw [supLatPiInl_apply_self]

/-- `Cofan.mk (supLatPiObj L) (supLatPiInl L)` is a colimit cofan in `SupLat`. -/
@[expose]
noncomputable def isColimitSupLatPiCofan (L : I → SupLat.{max u v}) :
    IsColimit (Cofan.mk (supLatPiObj L) (supLatPiInl L)) :=
  Cofan.IsColimit.mk (Cofan.mk (supLatPiObj L) (supLatPiInl L))
    (fun s ↦ supLatPiDesc s.inj)
    (fun s i ↦ supLatPiInl_comp_supLatPiDesc s.inj i)
    (fun s m hm ↦ by
      let m' : supLatPiObj L ⟶ s.pt := m
      change ∀ j, supLatPiInl L j ≫ m' = s.inj j at hm
      change m' = supLatPiDesc s.inj
      apply SupLat.ext
      intro x
      have hx : (x : ∀ i, L i) = ⨆ i : I, (supLatPiInl L i).hom (x i) := by
        funext j
        rw [iSup_apply]
        refine le_antisymm (le_iSup_of_le j ?_) (iSup_le fun i ↦ ?_)
        · rw [supLatPiInl_apply_self]
        · by_cases hji : j = i
          · subst hji; rw [supLatPiInl_apply_self]
          · rw [supLatPiInl_apply_ne L hji]; exact bot_le
      have hmap : m'.hom x = ⨆ i : I, m'.hom ((supLatPiInl L i).hom (x i)) := by
        conv_lhs => rw [hx]
        exact map_iSup m'.hom (fun i ↦ (supLatPiInl L i).hom (x i))
      rw [hmap, supLatPiDesc_apply]
      refine iSup_congr fun i ↦ ?_
      have hi := congrArg (fun g : L i ⟶ s.pt ↦ g.hom (x i)) (hm i)
      change m'.hom ((supLatPiInl L i).hom (x i)) = (s.inj i).hom (x i) at hi
      exact hi)

/-- Coordinatewise functorial action on morphisms `supLatPiObj L ⟶ supLatPiObj M` in
`SupLat`. -/
@[expose]
noncomputable def supLatPiMap {L M : I → SupLat.{max u v}} (f : ∀ i, L i ⟶ M i) :
    supLatPiObj L ⟶ supLatPiObj M :=
  supLatPiLift fun i ↦ supLatPiProj L i ≫ f i

/-- Pointwise coordinate evaluation of `InfLat.supLatPiMap`. -/
@[simp, grind =]
theorem supLatPiMap_apply {L M : I → SupLat.{max u v}} (f : ∀ i, L i ⟶ M i)
    (x : supLatPiObj L) (i : I) :
    (supLatPiMap f).hom x i = (f i).hom (x i) := rfl

/-- `InfLat.supLatPiMap` preserves identities. -/
@[simp, grind =]
theorem supLatPiMap_id (L : I → SupLat.{max u v}) :
    supLatPiMap (fun i ↦ 𝟙 (L i)) = 𝟙 (supLatPiObj L) := by
  ext x; rfl

/-- `InfLat.supLatPiMap` preserves composition. -/
@[simp, grind =]
theorem supLatPiMap_comp {L M N : I → SupLat.{max u v}}
    (f : ∀ i, L i ⟶ M i) (g : ∀ i, M i ⟶ N i) :
    supLatPiMap f ≫ supLatPiMap g = supLatPiMap (fun i ↦ f i ≫ g i) := by
  ext x; rfl

end ZeroAndBiproducts

/-! ### Part 4: Concrete examples on `Set Bool` -/

section Examples

/-- The four-element inflattice `Set Bool`. -/
abbrev setBoolObj : InfLat.{0} := InfLat.of (Set Bool)

/-- The `sInf`-preserving preimage map under Boolean negation `(!·)` on `Set Bool`. -/
@[expose]
def notPreimageHom : setBoolObj ⟶ setBoolObj :=
  InfLat.ofHom ⟨fun s ↦ (!·) ⁻¹' s, fun S ↦ by ext b; simp⟩

/-- The `sSup`-preserving image map under Boolean negation `(!·)` on `Set Bool`. -/
@[expose]
def notImageSupHom : SupLat.of (Set Bool) ⟶ SupLat.of (Set Bool) :=
  SupLat.ofHom (sSupHom.setImage (!·))

/-- Under `InfLat.toSupLatOp`, preimage along Boolean negation corresponds to image along
Boolean negation (which is distinct from the identity). -/
theorem toSupLatOp_map_notPreimageHom :
    (toSupLatOp.map notPreimageHom).unop = notImageSupHom := by
  ext s
  have hgc : GaloisConnection (sSupHom.setImage (!·)) notPreimageHom.hom := fun a b ↦
    Set.image_subset_iff
  have h := galoisLeftAdjoint_unique hgc
  exact DFunLike.congr_fun h.symm s

/-- The `sInf`-preserving preimage map under the constant function `fun _ : Bool ↦ true`. -/
@[expose]
def constTruePreimageHom : setBoolObj ⟶ setBoolObj :=
  InfLat.ofHom ⟨fun s ↦ (fun _ : Bool ↦ true) ⁻¹' s, fun S ↦ by ext b; simp⟩

/-- Under `InfLat.toSupLatOp`, preimage along `fun _ : Bool ↦ true` corresponds to its image
suplattice map (a non-invertible morphism). -/
theorem toSupLatOp_map_constTruePreimageHom :
    (toSupLatOp.map constTruePreimageHom).unop =
      SupLat.ofHom (sSupHom.setImage (fun _ : Bool ↦ true)) := by
  ext s
  have hgc : GaloisConnection (sSupHom.setImage (fun _ : Bool ↦ true)) constTruePreimageHom.hom :=
    fun a b ↦ Set.image_subset_iff
  have h := galoisLeftAdjoint_unique hgc
  exact DFunLike.congr_fun h.symm s

/-- Concrete example showing that `Order.InfLat`, its Galois-adjoint duality with
`FormalTopology.SupLatᵒᵖ`, and its indexed biproducts act nontrivially on `Set Bool`. -/
theorem exists_nontrivial_duality_and_biproduct :
    (toSupLatOp.map notPreimageHom ≠ 𝟙 (toSupLatOp.obj setBoolObj)) ∧
      (piInl (fun _ : Bool ↦ setBoolObj) true ≫ piProj (fun _ : Bool ↦ setBoolObj) false = 0) ∧
      (piInl (fun _ : Bool ↦ setBoolObj) true ≫ piProj (fun _ : Bool ↦ setBoolObj) true =
        𝟙 setBoolObj) ∧
      (piProj (fun _ : Bool ↦ setBoolObj) true ≠ piProj (fun _ : Bool ↦ setBoolObj) false) := by
  refine ⟨?_, piInl_comp_piProj_ne _ (by decide), piInl_comp_piProj_self _ true, ?_⟩
  · intro h
    have hu := congrArg Quiver.Hom.unop h
    rw [toSupLatOp_map_notPreimageHom] at hu
    have heval : notImageSupHom.hom ({true} : Set Bool) =
        (𝟙 (toSupLatOp.obj setBoolObj)).unop.hom ({true} : Set Bool) :=
      congrArg (fun f : SupLat.of (Set Bool) ⟶ SupLat.of (Set Bool) ↦
        f.hom ({true} : Set Bool)) hu
    have hmem : (false : Bool) ∈ ({true} : Set Bool) := by
      have hfalse : (false : Bool) ∈ notImageSupHom.hom ({true} : Set Bool) := ⟨true, rfl, rfl⟩
      rw [heval] at hfalse
      change (false : Bool) ∈ sSupHom.id (Set Bool) ({true} : Set Bool) at hfalse
      exact hfalse
    exact Bool.false_ne_true hmem
  · intro h
    let v : piObj (fun _ : Bool ↦ setBoolObj) :=
      fun b ↦ if b then ({true} : Set Bool) else (∅ : Set Bool)
    have heval := congrArg (fun f : piObj (fun _ : Bool ↦ setBoolObj) ⟶ setBoolObj ↦
      f.hom v) h
    have htrue : (true : Bool) ∈ (piProj (fun _ : Bool ↦ setBoolObj) true).hom v :=
      Set.mem_singleton true
    rw [heval, piProj_apply] at htrue
    exact htrue

end Examples

end InfLat

end Order
