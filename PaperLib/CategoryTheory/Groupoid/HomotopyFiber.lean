/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Groupoid.VertexGroup

/-!
# Pointed Groupoids, Homotopy Fibres, and Fibre Sequences

This module develops the category-theoretic theory of pointed groupoids, pointed functors,
homotopy fibres of functors into groupoids, comparison functors into homotopy fibres, fibre
sequences of pointed groupoids, and the induced six-term exact sequence
`1 → π₁(F) → π₁(E) → π₁(B) → π₀(F) → π₀(E) → π₀(B)` of fundamental groups and pointed sets of
connected components. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.PointedGroupoid` and `CategoryTheory.PointedFunctor`: groupoids equipped with a
  distinguished basepoint object and functors equipped with a basepoint-preserving isomorphism.
* `CategoryTheory.HomotopyFiber` and `CategoryTheory.HomotopyFiberHom`: the homotopy fibre of a
  functor `p : E ⥤ B` over `b₀ : B`, together with its `Groupoid` instance
  `CategoryTheory.instGroupoidHomotopyFiber` and pointed structure
  `CategoryTheory.HomotopyFiber.pointed`.
* `CategoryTheory.cxfib` and `CategoryTheory.IsFibreSequence`: the comparison functor from `F` to
  `HomotopyFiber p.toFunctor B.pt` induced by a natural isomorphism `η : i ⋙ p ≅ const B.pt`, and
  the fibre-sequence property asserting that `cxfib i p η` is an equivalence for a pointed
  trivialization `η`.
* `CategoryTheory.PointedGroupoid.pi1` and `CategoryTheory.PointedGroupoid.pi0`: the vertex group
  at the basepoint and the pointed set of connected components, with induced maps
  `CategoryTheory.PointedGroupoid.pi1Map`, `CategoryTheory.PointedGroupoid.pi0Map`, and connecting
  map `CategoryTheory.connectingPi1Pi0`.

## Main results

* `CategoryTheory.IsFibreSequence.pi1Map_injective`: exactness at `π₁(F)` (`pi1Map i` is
  injective).
* `CategoryTheory.IsFibreSequence.pi1Map_eq_one_iff_exists` and
  `CategoryTheory.IsFibreSequence.range_pi1Map_eq_ker_pi1Map`: exactness at `π₁(E)`
  (`(pi1Map i).range = (pi1Map p).ker`).
* `CategoryTheory.IsFibreSequence.connectingPi1Pi0_eq_pt_iff`: exactness at `π₁(B)`.
* `CategoryTheory.IsFibreSequence.pi0Map_eq_pt_iff_mem_range_connecting`: exactness at `π₀(F)`.
* `CategoryTheory.IsFibreSequence.pi0Map_eq_pt_iff_mem_range_pi0Map`: exactness at `π₀(E)`.

## References

* [D. G. Quillen, *Homotopical Algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43,
  Chapter I, MR223432.
* [K. S. Brown, *Abstract homotopy theory and generalized sheaf cohomology*][brown-1973] (1973),
  Trans. Amer. Math. Soc. 186, 419--458, §§1--2, doi:10.2307/1996573, MR341469.
* [A. Hatcher, *Algebraic Topology*][hatcher02] (2002), Cambridge University Press, Cambridge, Ch.
  4, §4.3, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

groupoid, pointed groupoid, homotopy fibre, fibre sequence, fundamental group, exact sequence
-/

public section

namespace CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### Pointed Groupoids and Pointed Functors -/

/-- A groupoid equipped with a distinguished basepoint object. -/
structure PointedGroupoid : Type (max u (v + 1) + 1) where
  /-- The underlying type of objects of the groupoid. -/
  carrier : Type u
  /-- The groupoid structure on the carrier. -/
  [groupoid : Groupoid.{v} carrier]
  /-- The distinguished basepoint object. -/
  pt : carrier

/-- Coercion from a `PointedGroupoid` to its underlying carrier type. -/
instance instCoeSortPointedGroupoidType : CoeSort PointedGroupoid (Type u) :=
  ⟨PointedGroupoid.carrier⟩

/-- The `Groupoid` instance on the carrier of a `PointedGroupoid`. -/
instance instGroupoidPointedGroupoid (P : PointedGroupoid.{u, v}) : Groupoid.{v} P :=
  P.groupoid

/-- Construct a `PointedGroupoid` from a type equipped with a `Groupoid` instance and a
basepoint. -/
@[expose] def PointedGroupoid.of (C : Type u) [Groupoid.{v} C] (pt : C) : PointedGroupoid.{u, v} :=
  ⟨C, pt⟩

/-- The carrier of `PointedGroupoid.of C pt` is `C`. -/
@[simp]
theorem PointedGroupoid.of_carrier (C : Type u) [Groupoid.{v} C] (pt : C) :
    (PointedGroupoid.of C pt).carrier = C :=
  rfl

/-- The basepoint of `PointedGroupoid.of C pt` is `pt`. -/
@[simp]
theorem PointedGroupoid.of_pt (C : Type u) [Groupoid.{v} C] (pt : C) :
    (PointedGroupoid.of C pt).pt = pt :=
  rfl

/-- A functor between pointed groupoids together with an isomorphism preserving the basepoint. -/
@[ext]
structure PointedFunctor (F : PointedGroupoid.{u₁, v₁}) (E : PointedGroupoid.{u₂, v₂}) where
  /-- The underlying functor between groupoids. -/
  toFunctor : F.carrier ⥤ E.carrier
  /-- An isomorphism witnessing that the functor sends `F.pt` to `E.pt`. -/
  mapPt : toFunctor.obj F.pt ≅ E.pt

/-- The identity pointed functor on a pointed groupoid. -/
@[expose, simps]
def PointedFunctor.id (X : PointedGroupoid.{u, v}) : PointedFunctor X X where
  toFunctor := 𝟭 X.carrier
  mapPt := Iso.refl X.pt

/-- Composition of pointed functors. -/
@[expose, simps]
def PointedFunctor.comp {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    {Z : PointedGroupoid.{u₃, v₃}} (f : PointedFunctor X Y) (g : PointedFunctor Y Z) :
    PointedFunctor X Z where
  toFunctor := f.toFunctor ⋙ g.toFunctor
  mapPt := g.toFunctor.mapIso f.mapPt ≪≫ g.mapPt

/-! ### Homotopy Fibres of Groupoid Functors -/

/-- The homotopy fibre of a functor `p : E ⥤ B` over an object `b₀ : B`, whose objects are pairs
`(obj, iso)` with `obj : E` and `iso : p.obj obj ≅ b₀`. -/
@[ext]
structure HomotopyFiber {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]
    (p : E ⥤ B) (b₀ : B) where
  /-- The underlying object in `E`. -/
  obj : E
  /-- The witness isomorphism `p.obj obj ≅ b₀`. -/
  iso : p.obj obj ≅ b₀

/-- A morphism between two objects `x` and `y` in the homotopy fibre `HomotopyFiber p b₀`
is a morphism `hom : x.obj ⟶ y.obj` in `E` commuting with the witness isomorphisms into `b₀`. -/
@[ext]
structure HomotopyFiberHom {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]
    {p : E ⥤ B} {b₀ : B} (x y : HomotopyFiber p b₀) where
  /-- The underlying morphism in `E`. -/
  hom : x.obj ⟶ y.obj
  /-- Compatibility of `hom` with the witness isomorphisms into `b₀`. -/
  comm : p.map hom ≫ y.iso.hom = x.iso.hom := by cat_disch

attribute [reassoc (attr := simp)] HomotopyFiberHom.comm

section HomotopyFiberGroupoid

variable {E : Type u₁} {B : Type u₂} [Groupoid.{v₁} E] [Groupoid.{v₂} B]
  {p : E ⥤ B} {b₀ : B}

/-- The identity morphism on an object of `HomotopyFiber p b₀`. -/
@[expose, simps]
def HomotopyFiberHom.id (x : HomotopyFiber p b₀) : HomotopyFiberHom x x where
  hom := 𝟙 x.obj
  comm := by rw [p.map_id, Category.id_comp]

/-- Composition of morphisms in `HomotopyFiber p b₀`. -/
@[expose, simps]
def HomotopyFiberHom.comp {x y z : HomotopyFiber p b₀}
    (f : HomotopyFiberHom x y) (g : HomotopyFiberHom y z) : HomotopyFiberHom x z where
  hom := f.hom ≫ g.hom
  comm := by rw [p.map_comp, Category.assoc, g.comm, f.comm]

/-- Inverse morphism in `HomotopyFiber p b₀`. -/
@[expose, simps]
def HomotopyFiberHom.inv {x y : HomotopyFiber p b₀}
    (f : HomotopyFiberHom x y) : HomotopyFiberHom y x where
  hom := Groupoid.inv f.hom
  comm := by
    rw [← f.comm, ← Category.assoc, ← p.map_comp, Groupoid.inv_comp, p.map_id, Category.id_comp]

/-- The groupoid structure on `HomotopyFiber p b₀`. -/
instance instGroupoidHomotopyFiber : Groupoid.{v₁} (HomotopyFiber p b₀) where
  Hom := HomotopyFiberHom
  id := HomotopyFiberHom.id
  comp := HomotopyFiberHom.comp
  id_comp f := by ext; exact Category.id_comp f.hom
  comp_id f := by ext; exact Category.comp_id f.hom
  assoc f g h := by ext; exact Category.assoc f.hom g.hom h.hom
  inv := HomotopyFiberHom.inv
  inv_comp f := by ext; exact Groupoid.inv_comp f.hom
  comp_inv f := by ext; exact Groupoid.comp_inv f.hom

/-- Extensionality for morphisms in `HomotopyFiber p b₀`. -/
@[ext]
theorem HomotopyFiber.hom_ext {x y : HomotopyFiber p b₀} {f g : x ⟶ y}
    (h : f.hom = g.hom) : f = g :=
  HomotopyFiberHom.ext h

/-- The underlying morphism of the identity in `HomotopyFiber p b₀` is `𝟙 x.obj`. -/
@[simp]
theorem HomotopyFiber.id_hom (x : HomotopyFiber p b₀) :
    HomotopyFiberHom.hom (𝟙 x) = 𝟙 x.obj :=
  rfl

/-- The underlying morphism of a composition in `HomotopyFiber p b₀` is the composition in `E`. -/
@[simp]
theorem HomotopyFiber.comp_hom {x y z : HomotopyFiber p b₀}
    (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The underlying morphism of the groupoid inverse in `HomotopyFiber p b₀` is `Groupoid.inv`. -/
@[simp]
theorem HomotopyFiber.inv_hom {x y : HomotopyFiber p b₀} (f : x ⟶ y) :
    (Groupoid.inv f).hom = Groupoid.inv f.hom :=
  rfl

/-- Construct an isomorphism in `HomotopyFiber p b₀` from an isomorphism in `E` commuting with
the witness isomorphisms into `b₀`. -/
@[expose, simps]
def HomotopyFiber.isoMk {x y : HomotopyFiber p b₀} (e : x.obj ≅ y.obj)
    (he : p.map e.hom ≫ y.iso.hom = x.iso.hom := by cat_disch) : x ≅ y where
  hom := { hom := e.hom, comm := he }
  inv :=
    { hom := e.inv
      comm := by
        rw [← he, ← Category.assoc, ← p.map_comp, e.inv_hom_id, p.map_id, Category.id_comp] }
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

end HomotopyFiberGroupoid

namespace HomotopyFiber

variable {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}

/-- The canonical basepoint of `HomotopyFiber p.toFunctor B.pt` induced by a pointed functor
`p : PointedFunctor E B`. -/
@[expose] def pt (p : PointedFunctor E B) : HomotopyFiber p.toFunctor B.pt :=
  ⟨E.pt, p.mapPt⟩

/-- The underlying object of `HomotopyFiber.pt p` is `E.pt`. -/
@[simp]
theorem pt_obj (p : PointedFunctor E B) : (pt p).obj = E.pt :=
  rfl

/-- The witness isomorphism of `HomotopyFiber.pt p` is `p.mapPt`. -/
@[simp]
theorem pt_iso (p : PointedFunctor E B) : (pt p).iso = p.mapPt :=
  rfl

/-- The pointed groupoid structure on the homotopy fibre of a pointed functor. -/
@[expose] def pointed (p : PointedFunctor E B) : PointedGroupoid where
  carrier := HomotopyFiber p.toFunctor B.pt
  pt := pt p

/-- The carrier of `HomotopyFiber.pointed p` is `HomotopyFiber p.toFunctor B.pt`. -/
@[simp]
theorem pointed_carrier (p : PointedFunctor E B) :
    (pointed p).carrier = HomotopyFiber p.toFunctor B.pt :=
  rfl

/-- The basepoint of `HomotopyFiber.pointed p` is `HomotopyFiber.pt p`. -/
@[simp]
theorem pointed_pt (p : PointedFunctor E B) : (pointed p).pt = pt p :=
  rfl

end HomotopyFiber

/-! ### Comparison Functors and Fibre Sequences -/

section FibreSequenceDefs

variable {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}}
  {B : PointedGroupoid.{u₃, v₃}}

/-- The canonical comparison functor `F.carrier ⥤ HomotopyFiber p.toFunctor B.pt` induced by a
natural isomorphism `η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt`. -/
@[expose] def cxfib (i : PointedFunctor F E) (p : PointedFunctor E B)
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt) :
    F.carrier ⥤ HomotopyFiber p.toFunctor B.pt where
  obj x := ⟨i.toFunctor.obj x, η.app x⟩
  map f :=
    { hom := i.toFunctor.map f
      comm := by
        simpa only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
          Functor.const_obj_map, Category.comp_id, Iso.app_hom] using η.hom.naturality f }
  map_id x := by
    apply HomotopyFiber.hom_ext
    exact i.toFunctor.map_id x
  map_comp f g := by
    apply HomotopyFiber.hom_ext
    exact i.toFunctor.map_comp f g

/-- Action of `cxfib i p η` on objects. -/
@[simp]
theorem cxfib_obj (i : PointedFunctor F E) (p : PointedFunctor E B)
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt) (x : F.carrier) :
    (cxfib i p η).obj x = ⟨i.toFunctor.obj x, η.app x⟩ :=
  rfl

/-- Underlying morphism of `(cxfib i p η).map f`. -/
@[simp]
theorem cxfib_map_hom (i : PointedFunctor F E) (p : PointedFunctor E B)
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    {x y : F.carrier} (f : x ⟶ y) :
    ((cxfib i p η).map f).hom = i.toFunctor.map f :=
  rfl

/-- A composable pair of pointed functors `i : F ⥤ E` and `p : E ⥤ B` forms a fibre sequence if
there exists a pointed natural isomorphism `η : i ⋙ p ≅ const B.pt` whose comparison functor
`cxfib i p η : F ⥤ HomotopyFiber p.toFunctor B.pt` is an equivalence of categories. -/
structure IsFibreSequence (i : PointedFunctor F E) (p : PointedFunctor E B) : Prop where
  /-- Existence of a pointed natural trivialization whose comparison functor is an equivalence. -/
  exists_trivialization :
    ∃ η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt,
      η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom ∧
        (cxfib i p η).IsEquivalence

/-- Construct `IsFibreSequence i p` from an explicit pointed natural isomorphism `η` and a proof
that `cxfib i p η` is an equivalence. -/
theorem IsFibreSequence.ofEquivalence {i : PointedFunctor F E} {p : PointedFunctor E B}
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom)
    (heq : (cxfib i p η).IsEquivalence) : IsFibreSequence i p :=
  ⟨⟨η, hpt, heq⟩⟩

/-- When `η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom`, the basepoint of
`HomotopyFiber p.toFunctor B.pt` is isomorphic to `(cxfib i p η).obj F.pt`. -/
@[expose] def cxfibObjPtIso (i : PointedFunctor F E) (p : PointedFunctor E B)
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom) :
    (cxfib i p η).obj F.pt ≅ HomotopyFiber.pt p where
  hom :=
    { hom := i.mapPt.hom
      comm := by
        change p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom = (η.app F.pt).hom
        rw [Iso.app_hom, hpt] }
  inv :=
    { hom := i.mapPt.inv
      comm := by
        change p.toFunctor.map i.mapPt.inv ≫ (η.app F.pt).hom = p.mapPt.hom
        rw [Iso.app_hom, hpt, ← Category.assoc, ← p.toFunctor.map_comp,
          i.mapPt.inv_hom_id, p.toFunctor.map_id, Category.id_comp] }
  hom_inv_id := by
    apply HomotopyFiber.hom_ext
    exact i.mapPt.hom_inv_id
  inv_hom_id := by
    apply HomotopyFiber.hom_ext
    exact i.mapPt.inv_hom_id

/-- Promote `cxfib i p η` to a pointed functor when `η` respects the basepoints. -/
@[expose] def cxfibPointed (i : PointedFunctor F E) (p : PointedFunctor E B)
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom) :
    PointedFunctor F (HomotopyFiber.pointed p) where
  toFunctor := cxfib i p η
  mapPt := cxfibObjPtIso i p η hpt

end FibreSequenceDefs

/-! ### Fundamental Groups, Connected Components, and Induced Maps -/

namespace PointedGroupoid

/-- The fundamental group `π₁(X)` of a pointed groupoid `X`, given by the vertex group
`X.pt ⟶ X.pt`. -/
@[expose] def pi1 (X : PointedGroupoid.{u, v}) : Type v :=
  X.pt ⟶ X.pt

/-- The group structure on `pi1 X`, inherited from `Groupoid.vertexGroup X.pt`. -/
instance instGroupPi1 (X : PointedGroupoid.{u, v}) : Group (pi1 X) :=
  Groupoid.vertexGroup X.pt

/-- View an element of `pi1 X` as an endomorphism `X.pt ⟶ X.pt`. -/
@[expose] def pi1.toHom {X : PointedGroupoid.{u, v}} (γ : pi1 X) : X.pt ⟶ X.pt :=
  γ

/-- View an endomorphism `X.pt ⟶ X.pt` as an element of `pi1 X`. -/
@[expose] def pi1.ofHom {X : PointedGroupoid.{u, v}} (γ : X.pt ⟶ X.pt) : pi1 X :=
  γ

/-- Extensionality for elements of `pi1 X`. -/
@[ext]
theorem pi1.ext {X : PointedGroupoid.{u, v}} {α β : pi1 X} (h : α.toHom = β.toHom) : α = β :=
  h

/-- `pi1.toHom` cancels `pi1.ofHom`. -/
@[simp]
theorem pi1.toHom_ofHom {X : PointedGroupoid.{u, v}} (γ : X.pt ⟶ X.pt) :
    pi1.toHom (pi1.ofHom γ) = γ :=
  rfl

/-- `pi1.ofHom` cancels `pi1.toHom`. -/
@[simp]
theorem pi1.ofHom_toHom {X : PointedGroupoid.{u, v}} (γ : pi1 X) :
    pi1.ofHom (pi1.toHom γ) = γ :=
  rfl

/-- The identity element of `pi1 X` viewed as a morphism is `𝟙 X.pt`. -/
@[simp]
theorem pi1.toHom_one (X : PointedGroupoid.{u, v}) :
    pi1.toHom (1 : pi1 X) = 𝟙 X.pt :=
  rfl

/-- The identity element of `pi1 X` is the identity morphism `𝟙 X.pt`. -/
theorem pi1_one (X : PointedGroupoid.{u, v}) : (1 : pi1 X) = 𝟙 X.pt :=
  rfl

/-- Multiplication in `pi1 X` is categorical composition at `X.pt`. -/
theorem pi1_mul {X : PointedGroupoid.{u, v}} (α β : pi1 X) : α * β = α ≫ β :=
  rfl

/-- Inversion in `pi1 X` is the groupoid inverse. -/
theorem pi1_inv {X : PointedGroupoid.{u, v}} (α : pi1 X) : α⁻¹ = Groupoid.inv α :=
  rfl

/-- Promote a loop `β : pi1 X` to an automorphism `X.pt ≅ X.pt` in `X`. -/
@[expose] def pi1.toIso {X : PointedGroupoid.{u, v}} (β : pi1 X) : X.pt ≅ X.pt where
  hom := pi1.toHom β
  inv := pi1.toHom β⁻¹
  hom_inv_id := Groupoid.comp_inv (pi1.toHom β)
  inv_hom_id := Groupoid.inv_comp (pi1.toHom β)

/-- Forward morphism of the automorphism `β.toIso`. -/
@[simp]
theorem pi1.toIso_hom {X : PointedGroupoid.{u, v}} (β : pi1 X) :
    β.toIso.hom = pi1.toHom β :=
  rfl

/-- Inverse morphism of the automorphism `β.toIso`. -/
@[simp]
theorem pi1.toIso_inv {X : PointedGroupoid.{u, v}} (β : pi1 X) :
    β.toIso.inv = pi1.toHom β⁻¹ :=
  rfl

/-- Equivalence relation of belonging to the same connected component in a pointed groupoid `X`. -/
@[expose] def pi0Setoid (X : PointedGroupoid.{u, v}) : Setoid X.carrier where
  r x y := Nonempty (x ⟶ y)
  iseqv :=
    { refl := fun x ↦ ⟨𝟙 x⟩
      symm := fun ⟨f⟩ ↦ ⟨Groupoid.inv f⟩
      trans := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩ }

/-- The set of connected components `π₀(X)` of a pointed groupoid `X`. -/
@[expose] def pi0 (X : PointedGroupoid.{u, v}) : Type u :=
  _root_.Quotient (pi0Setoid X)

/-- The basepoint of `π₀(X)`, given by the connected component of `X.pt`. -/
@[expose] def pi0Pt (X : PointedGroupoid.{u, v}) : pi0 X :=
  _root_.Quotient.mk (pi0Setoid X) X.pt

/-- The canonical basepoint gives an `Inhabited` instance on `pi0 X`. -/
instance instInhabitedPi0 (X : PointedGroupoid.{u, v}) : Inhabited (pi0 X) :=
  ⟨pi0Pt X⟩

/-- Two objects of `X` represent the same connected component in `π₀(X)` if and only if there is
a morphism between them. -/
theorem pi0_mk_eq_mk_iff {X : PointedGroupoid.{u, v}} {x y : X.carrier} :
    _root_.Quotient.mk (pi0Setoid X) x = _root_.Quotient.mk (pi0Setoid X) y ↔ Nonempty (x ⟶ y) :=
  _root_.Quotient.eq (r := pi0Setoid X)

/-- The group homomorphism `π₁(X) →* π₁(Y)` induced by a pointed functor `f : PointedFunctor X Y`,
defined by conjugating `f.toFunctor.map γ` along `f.mapPt`. -/
@[expose] def pi1Map {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) : pi1 X →* pi1 Y where
  toFun γ := pi1.ofHom (f.mapPt.inv ≫ f.toFunctor.map (pi1.toHom γ) ≫ f.mapPt.hom)
  map_one' := by
    ext
    simp only [pi1.toHom_ofHom, pi1.toHom_one, Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_mul' γ₁ γ₂ := by
    ext
    change f.mapPt.inv ≫ f.toFunctor.map (pi1.toHom γ₁ ≫ pi1.toHom γ₂) ≫ f.mapPt.hom =
      (f.mapPt.inv ≫ f.toFunctor.map (pi1.toHom γ₁) ≫ f.mapPt.hom) ≫
        (f.mapPt.inv ≫ f.toFunctor.map (pi1.toHom γ₂) ≫ f.mapPt.hom)
    rw [f.toFunctor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Action of `pi1Map f` on a loop `γ : pi1 X`. -/
theorem pi1Map_apply {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) (γ : pi1 X) :
    pi1Map f γ = f.mapPt.inv ≫ f.toFunctor.map γ ≫ f.mapPt.hom :=
  rfl

/-- Action of `pi1Map f` viewed as an endomorphism via `pi1.toHom`. -/
@[simp]
theorem pi1Map_toHom {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) (γ : pi1 X) :
    pi1.toHom (pi1Map f γ) = f.mapPt.inv ≫ f.toFunctor.map (pi1.toHom γ) ≫ f.mapPt.hom :=
  rfl

/-- The identity pointed functor induces the identity homomorphism on `π₁`. -/
@[simp]
theorem pi1Map_id (X : PointedGroupoid.{u, v}) :
    pi1Map (PointedFunctor.id X) = MonoidHom.id (pi1 X) := by
  ext γ
  change (Iso.refl X.pt).inv ≫ (𝟭 X.carrier).map γ.toHom ≫ (Iso.refl X.pt).hom = γ.toHom
  rw [Functor.id_map, Iso.refl_inv, Iso.refl_hom, Category.id_comp]
  exact Category.comp_id γ.toHom

/-- `pi1Map` preserves composition of pointed functors. -/
@[simp]
theorem pi1Map_comp {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    {Z : PointedGroupoid.{u₃, v₃}} (f : PointedFunctor X Y) (g : PointedFunctor Y Z) :
    pi1Map (f.comp g) = (pi1Map g).comp (pi1Map f) := by
  ext γ
  simp only [pi1Map_toHom, PointedFunctor.comp, Iso.trans_inv, Functor.mapIso_inv,
    Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, MonoidHom.coe_comp,
    Function.comp_apply, g.toFunctor.map_comp]

/-- The pointed map `π₀(X) → π₀(Y)` induced by a pointed functor `f : PointedFunctor X Y`. -/
@[expose] def pi0Map {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) : pi0 X → pi0 Y :=
  _root_.Quotient.lift (fun x ↦ _root_.Quotient.mk (pi0Setoid Y) (f.toFunctor.obj x))
    fun _ _ ⟨α⟩ ↦ _root_.Quotient.sound ⟨f.toFunctor.map α⟩

/-- Action of `pi0Map f` on the quotient class of an object `x`. -/
@[simp]
theorem pi0Map_mk {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) (x : X.carrier) :
    pi0Map f (_root_.Quotient.mk (pi0Setoid X) x) =
      _root_.Quotient.mk (pi0Setoid Y) (f.toFunctor.obj x) :=
  rfl

/-- `pi0Map f` preserves the basepoint of `π₀`. -/
@[simp]
theorem pi0Map_pt {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    (f : PointedFunctor X Y) : pi0Map f (pi0Pt X) = pi0Pt Y :=
  _root_.Quotient.sound ⟨f.mapPt.hom⟩

/-- The identity pointed functor induces the identity map on `π₀`. -/
@[simp]
theorem pi0Map_id (X : PointedGroupoid.{u, v}) :
    pi0Map (PointedFunctor.id X) = id := by
  ext x
  obtain ⟨x₀, rfl⟩ := _root_.Quotient.exists_rep x
  rfl

/-- `pi0Map` preserves composition of pointed functors. -/
@[simp]
theorem pi0Map_comp {X : PointedGroupoid.{u₁, v₁}} {Y : PointedGroupoid.{u₂, v₂}}
    {Z : PointedGroupoid.{u₃, v₃}} (f : PointedFunctor X Y) (g : PointedFunctor Y Z) :
    pi0Map (f.comp g) = pi0Map g ∘ pi0Map f := by
  ext x
  obtain ⟨x₀, rfl⟩ := _root_.Quotient.exists_rep x
  rfl

end PointedGroupoid

open PointedGroupoid

/-- Convert a loop `β : pi1 B` to an object of `HomotopyFiber p.toFunctor B.pt` over `E.pt` with
twisting isomorphism `p.mapPt ≪≫ β.toIso`. -/
@[expose] def fiberTwist {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    (p : PointedFunctor E B) (β : pi1 B) : HomotopyFiber p.toFunctor B.pt :=
  ⟨E.pt, p.mapPt ≪≫ β.toIso⟩

/-- The underlying object of `fiberTwist p β` is `E.pt`. -/
@[simp]
theorem fiberTwist_obj {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    (p : PointedFunctor E B) (β : pi1 B) : (fiberTwist p β).obj = E.pt :=
  rfl

/-- The witness isomorphism of `fiberTwist p β` is `p.mapPt.hom ≫ pi1.toHom β`. -/
@[simp]
theorem fiberTwist_iso_hom {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}}
    (p : PointedFunctor E B) (β : pi1 B) :
    (fiberTwist p β).iso.hom = p.mapPt.hom ≫ pi1.toHom β :=
  rfl

/-! ### Six-Term Exact Sequence for Fibre Sequences -/

section ExactSequence

variable {F : PointedGroupoid.{u₁, v₁}} {E : PointedGroupoid.{u₂, v₂}}
  {B : PointedGroupoid.{u₃, v₃}} {i : PointedFunctor F E} {p : PointedFunctor E B}

/-- The connecting map `π₁(B) → π₀(F)` induced by a natural trivialization `η` whose comparison
functor `cxfib i p η` is an equivalence. -/
@[expose] noncomputable def connectingPi1Pi0Of
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (heq : (cxfib i p η).IsEquivalence) (β : pi1 B) : pi0 F :=
  have := heq
  _root_.Quotient.mk (pi0Setoid F) ((cxfib i p η).objPreimage ⟨E.pt, p.mapPt ≪≫ β.toIso⟩)

/-- The connecting map `π₁(B) → π₀(F)` associated to a fibre sequence `IsFibreSequence i p`. -/
@[expose] noncomputable def connectingPi1Pi0 (hfib : IsFibreSequence i p) : pi1 B → pi0 F :=
  connectingPi1Pi0Of hfib.exists_trivialization.choose
    hfib.exists_trivialization.choose_spec.2

/-- Exactness helper: if `cxfib i p η` is an equivalence, then `pi1Map i : π₁(F) →* π₁(E)` is
injective. -/
theorem pi1Map_injective_of_equivalence
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (heq : (cxfib i p η).IsEquivalence) : Function.Injective (pi1Map i) := by
  have := heq
  intro γ₁ γ₂ h
  have hmap : i.toFunctor.map (pi1.toHom γ₁) = i.toFunctor.map (pi1.toHom γ₂) := by
    have h' := congrArg (fun u ↦ i.mapPt.hom ≫ pi1.toHom u ≫ i.mapPt.inv) h
    simpa only [pi1Map_toHom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc] using h'
  have hfib : (cxfib i p η).map (pi1.toHom γ₁) = (cxfib i p η).map (pi1.toHom γ₂) := by
    apply HomotopyFiber.hom_ext
    exact hmap
  ext
  exact (cxfib i p η).map_injective hfib

/-- Exactness at `π₁(F)`: for any fibre sequence `F → E → B`, the induced map
`pi1Map i : π₁(F) →* π₁(E)` is injective. -/
theorem IsFibreSequence.pi1Map_injective (hfib : IsFibreSequence i p) :
    Function.Injective (pi1Map i) :=
  pi1Map_injective_of_equivalence hfib.exists_trivialization.choose
    hfib.exists_trivialization.choose_spec.2

/-- Null-composition at `π₁(E)`: given any trivialization `η : i ⋙ p ≅ const B.pt`, the
composite `pi1Map p ∘ pi1Map i` is trivial. -/
theorem pi1Map_comp_eq_one_of
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (γ : pi1 F) : pi1Map p (pi1Map i γ) = 1 := by
  have hcomm : p.toFunctor.map (i.toFunctor.map (pi1.toHom γ)) ≫ (η.app F.pt).hom =
      (η.app F.pt).hom := by
    simpa only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj, Functor.const_obj_map,
      Category.comp_id, Iso.app_hom] using η.hom.naturality (pi1.toHom γ)
  have hloop : p.toFunctor.map (i.toFunctor.map (pi1.toHom γ)) =
      𝟙 (p.toFunctor.obj (i.toFunctor.obj F.pt)) := by
    calc
      p.toFunctor.map (i.toFunctor.map (pi1.toHom γ))
          = (p.toFunctor.map (i.toFunctor.map (pi1.toHom γ)) ≫ (η.app F.pt).hom) ≫
              (η.app F.pt).inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (η.app F.pt).hom ≫ (η.app F.pt).inv := by
        rw [hcomm]
      _ = 𝟙 (p.toFunctor.obj (i.toFunctor.obj F.pt)) :=
        (η.app F.pt).hom_inv_id
  ext
  rw [pi1Map_toHom, pi1Map_toHom, p.toFunctor.map_comp, p.toFunctor.map_comp, hloop,
    Category.id_comp, ← p.toFunctor.map_comp, i.mapPt.inv_hom_id, p.toFunctor.map_id,
    Category.id_comp, Iso.inv_hom_id, pi1.toHom_one]

/-- Exactness at `π₁(E)` in element form: an element `δ : π₁(E)` lies in the kernel of `pi1Map p`
if and only if it lies in the image of `pi1Map i`. -/
theorem mem_range_pi1Map_iff
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom)
    (heq : (cxfib i p η).IsEquivalence) (δ : pi1 E) :
    pi1Map p δ = 1 ↔ ∃ γ : pi1 F, pi1Map i γ = δ := by
  have := heq
  constructor
  · intro hδ
    have hloop : p.toFunctor.map (i.mapPt.hom ≫ pi1.toHom δ ≫ i.mapPt.inv) ≫ (η.app F.pt).hom =
        (η.app F.pt).hom := by
      have hpδ : p.toFunctor.map (pi1.toHom δ) ≫ p.mapPt.hom = p.mapPt.hom := by
        have h' := congrArg (fun u ↦ p.mapPt.hom ≫ pi1.toHom u) hδ
        simpa only [pi1Map_toHom, Iso.hom_inv_id_assoc, pi1.toHom_one, Category.comp_id] using h'
      calc
        p.toFunctor.map (i.mapPt.hom ≫ pi1.toHom δ ≫ i.mapPt.inv) ≫ (η.app F.pt).hom
            = (p.toFunctor.map i.mapPt.hom ≫ p.toFunctor.map (pi1.toHom δ) ≫
                p.toFunctor.map i.mapPt.inv) ≫ (p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom) := by
              rw [p.toFunctor.map_comp, p.toFunctor.map_comp, Iso.app_hom, hpt]
        _ = p.toFunctor.map i.mapPt.hom ≫ p.toFunctor.map (pi1.toHom δ) ≫
              (p.toFunctor.map i.mapPt.inv ≫ p.toFunctor.map i.mapPt.hom) ≫ p.mapPt.hom := by
            simp only [Category.assoc]
        _ = p.toFunctor.map i.mapPt.hom ≫ p.toFunctor.map (pi1.toHom δ) ≫ p.mapPt.hom := by
          rw [← p.toFunctor.map_comp, i.mapPt.inv_hom_id, p.toFunctor.map_id, Category.id_comp]
        _ = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom := by
          rw [hpδ]
        _ = (η.app F.pt).hom := by
          rw [Iso.app_hom, hpt]
    let fibHom : (cxfib i p η).obj F.pt ⟶ (cxfib i p η).obj F.pt :=
      { hom := i.mapPt.hom ≫ pi1.toHom δ ≫ i.mapPt.inv
        comm := hloop }
    refine ⟨pi1.ofHom ((cxfib i p η).preimage fibHom), ?_⟩
    have himg := congrArg HomotopyFiberHom.hom ((cxfib i p η).map_preimage fibHom)
    have hconj : i.toFunctor.map ((cxfib i p η).preimage fibHom) =
        i.mapPt.hom ≫ pi1.toHom δ ≫ i.mapPt.inv := by
      simpa only [cxfib_map_hom, cxfib_obj, fibHom] using himg
    ext
    rw [pi1Map_toHom, pi1.toHom_ofHom, hconj]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  · rintro ⟨γ, rfl⟩
    exact pi1Map_comp_eq_one_of η γ

/-- Exactness at `π₁(E)` in element form for a fibre sequence `IsFibreSequence i p`. -/
theorem IsFibreSequence.pi1Map_eq_one_iff_exists (hfib : IsFibreSequence i p) (δ : pi1 E) :
    pi1Map p δ = 1 ↔ ∃ γ : pi1 F, pi1Map i γ = δ := by
  obtain ⟨η, hpt, heq⟩ := hfib.exists_trivialization
  exact mem_range_pi1Map_iff η hpt heq δ

/-- Subgroup form of exactness at `π₁(E)` from a concrete trivialization:
`(pi1Map i).range = (pi1Map p).ker`. -/
theorem range_pi1Map_eq_ker_pi1Map_of
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom)
    (heq : (cxfib i p η).IsEquivalence) :
    (pi1Map i).range = (pi1Map p).ker := by
  ext δ
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, mem_range_pi1Map_iff η hpt heq δ, iff_comm]

/-- Exactness at `π₁(E)`: for any fibre sequence `F → E → B`, the image of `pi1Map i` equals the
kernel of `pi1Map p`. -/
theorem IsFibreSequence.range_pi1Map_eq_ker_pi1Map (hfib : IsFibreSequence i p) :
    (pi1Map i).range = (pi1Map p).ker := by
  obtain ⟨η, hpt, heq⟩ := hfib.exists_trivialization
  exact range_pi1Map_eq_ker_pi1Map_of η hpt heq

/-- Exactness at `π₁(B)`: `connectingPi1Pi0Of η heq β = pi0Pt F` if and only if `β` lies in
the image of `pi1Map p : π₁(E) →* π₁(B)`. -/
theorem connectingPi1Pi0_eq_pt_iff
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (hpt : η.hom.app F.pt = p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom)
    (heq : (cxfib i p η).IsEquivalence) (β : pi1 B) :
    connectingPi1Pi0Of η heq β = pi0Pt F ↔ ∃ δ : pi1 E, pi1Map p δ = β := by
  have := heq
  let pre := (cxfib i p η).objPreimage ⟨E.pt, p.mapPt ≪≫ β.toIso⟩
  let epre := (cxfib i p η).objObjPreimageIso ⟨E.pt, p.mapPt ≪≫ β.toIso⟩
  let ept := cxfibObjPtIso i p η hpt
  change _root_.Quotient.mk (pi0Setoid F) pre = _root_.Quotient.mk (pi0Setoid F) F.pt ↔
    ∃ δ : pi1 E, pi1Map p δ = β
  rw [pi0_mk_eq_mk_iff]
  constructor
  · rintro ⟨α⟩
    let φ : (⟨E.pt, p.mapPt ≪≫ β.toIso⟩ : HomotopyFiber p.toFunctor B.pt) ⟶
        HomotopyFiber.pt p :=
      epre.inv ≫ (cxfib i p η).map α ≫ ept.hom
    refine ⟨pi1.ofHom φ.hom, ?_⟩
    have hφ : p.toFunctor.map φ.hom ≫ p.mapPt.hom = p.mapPt.hom ≫ pi1.toHom β := by
      simpa only [HomotopyFiber.pt_obj, HomotopyFiber.pt_iso, Iso.trans_hom, pi1.toIso_hom]
        using φ.comm
    have hcalc := congrArg (fun u ↦ p.mapPt.inv ≫ u) hφ
    ext
    rw [Iso.inv_hom_id_assoc] at hcalc
    exact hcalc
  · rintro ⟨δ, rfl⟩
    let φ : (⟨E.pt, p.mapPt ≪≫ (pi1Map p δ).toIso⟩ : HomotopyFiber p.toFunctor B.pt) ⟶
        HomotopyFiber.pt p :=
      { hom := pi1.toHom δ
        comm := by
          simp only [HomotopyFiber.pt_obj, HomotopyFiber.pt_iso, Iso.trans_hom, pi1.toIso_hom,
            pi1Map_toHom, Iso.hom_inv_id_assoc] }
    let ψ : (cxfib i p η).obj pre ⟶ (cxfib i p η).obj F.pt :=
      epre.hom ≫ φ ≫ ept.inv
    exact ⟨(cxfib i p η).preimage ψ⟩

/-- Exactness at `π₁(B)` for a fibre sequence `IsFibreSequence i p`. -/
theorem IsFibreSequence.connectingPi1Pi0_eq_pt_iff (hfib : IsFibreSequence i p) (β : pi1 B) :
    connectingPi1Pi0 hfib β = pi0Pt F ↔ ∃ δ : pi1 E, pi1Map p δ = β :=
  CategoryTheory.connectingPi1Pi0_eq_pt_iff hfib.exists_trivialization.choose
    hfib.exists_trivialization.choose_spec.1 hfib.exists_trivialization.choose_spec.2 β

/-- Exactness at `π₀(F)`: `pi0Map i x = pi0Pt E` if and only if `x` lies in the image of the
connecting map `connectingPi1Pi0Of η heq : π₁(B) → π₀(F)`. -/
theorem pi0Map_eq_pt_iff_mem_range_connecting
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (heq : (cxfib i p η).IsEquivalence) (x : pi0 F) :
    pi0Map i x = pi0Pt E ↔ ∃ β : pi1 B, connectingPi1Pi0Of η heq β = x := by
  have := heq
  obtain ⟨x₀, rfl⟩ := _root_.Quotient.exists_rep x
  constructor
  · intro hx
    rw [pi0Map_mk] at hx
    obtain ⟨f⟩ := pi0_mk_eq_mk_iff.mp hx
    let β : pi1 B :=
      pi1.ofHom (p.mapPt.inv ≫ p.toFunctor.map (Groupoid.inv f) ≫ (η.app x₀).hom)
    refine ⟨β, ?_⟩
    let twistHom : (cxfib i p η).obj x₀ ⟶
        (⟨E.pt, p.mapPt ≪≫ β.toIso⟩ : HomotopyFiber p.toFunctor B.pt) :=
      { hom := f
        comm := by
          change p.toFunctor.map f ≫ (p.mapPt.hom ≫
            (p.mapPt.inv ≫ p.toFunctor.map (Groupoid.inv f) ≫ (η.app x₀).hom)) = (η.app x₀).hom
          rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← p.toFunctor.map_comp, Groupoid.comp_inv,
            p.toFunctor.map_id, Category.id_comp] }
    let pre := (cxfib i p η).objPreimage ⟨E.pt, p.mapPt ≪≫ β.toIso⟩
    let epre := (cxfib i p η).objObjPreimageIso ⟨E.pt, p.mapPt ≪≫ β.toIso⟩
    let ψ : (cxfib i p η).obj pre ⟶ (cxfib i p η).obj x₀ :=
      epre.hom ≫ Groupoid.inv twistHom
    change _root_.Quotient.mk (pi0Setoid F) pre = _root_.Quotient.mk (pi0Setoid F) x₀
    exact pi0_mk_eq_mk_iff.mpr ⟨(cxfib i p η).preimage ψ⟩
  · rintro ⟨β, hβ⟩
    let pre := (cxfib i p η).objPreimage ⟨E.pt, p.mapPt ≪≫ β.toIso⟩
    let epre := (cxfib i p η).objObjPreimageIso ⟨E.pt, p.mapPt ≪≫ β.toIso⟩
    have hpre : _root_.Quotient.mk (pi0Setoid F) pre = _root_.Quotient.mk (pi0Setoid F) x₀ := hβ
    obtain ⟨α⟩ := pi0_mk_eq_mk_iff.mp hpre
    have hconn : i.toFunctor.obj x₀ ⟶ E.pt :=
      i.toFunctor.map (Groupoid.inv α) ≫ epre.hom.hom
    rw [pi0Map_mk]
    exact pi0_mk_eq_mk_iff.mpr ⟨hconn⟩

/-- Exactness at `π₀(F)` for a fibre sequence `IsFibreSequence i p`. -/
theorem IsFibreSequence.pi0Map_eq_pt_iff_mem_range_connecting (hfib : IsFibreSequence i p)
    (x : pi0 F) :
    pi0Map i x = pi0Pt E ↔ ∃ β : pi1 B, connectingPi1Pi0 hfib β = x :=
  CategoryTheory.pi0Map_eq_pt_iff_mem_range_connecting hfib.exists_trivialization.choose
    hfib.exists_trivialization.choose_spec.2 x

/-- Exactness at `π₀(E)` from a concrete trivialization: `pi0Map p y = pi0Pt B` if and only if
`y` lies in the image of `pi0Map i : π₀(F) → π₀(E)`. -/
theorem pi0Map_eq_pt_iff_mem_range_pi0Map_of
    (η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const F.carrier).obj B.pt)
    (heq : (cxfib i p η).IsEquivalence) (y : pi0 E) :
    pi0Map p y = pi0Pt B ↔ ∃ x : pi0 F, pi0Map i x = y := by
  have := heq
  obtain ⟨y₀, rfl⟩ := _root_.Quotient.exists_rep y
  constructor
  · intro hy
    rw [pi0Map_mk] at hy
    obtain ⟨g⟩ := pi0_mk_eq_mk_iff.mp hy
    let fibObj : HomotopyFiber p.toFunctor B.pt :=
      ⟨y₀, (Groupoid.isoEquivHom (p.toFunctor.obj y₀) B.pt).symm g⟩
    let pre := (cxfib i p η).objPreimage fibObj
    let epre := (cxfib i p η).objObjPreimageIso fibObj
    refine ⟨_root_.Quotient.mk (pi0Setoid F) pre, ?_⟩
    rw [pi0Map_mk]
    exact pi0_mk_eq_mk_iff.mpr ⟨epre.hom.hom⟩
  · rintro ⟨x, hx⟩
    have hcomp : pi0Map p (pi0Map i x) = pi0Pt B := by
      obtain ⟨x₀, rfl⟩ := _root_.Quotient.exists_rep x
      rw [pi0Map_mk, pi0Map_mk]
      exact pi0_mk_eq_mk_iff.mpr ⟨(η.app x₀).hom⟩
    rw [hx] at hcomp
    exact hcomp

/-- Exactness at `π₀(E)`: for any fibre sequence `F → E → B`, `pi0Map p y = pi0Pt B` if and only
if `y` lies in the image of `pi0Map i : π₀(F) → π₀(E)`. -/
theorem IsFibreSequence.pi0Map_eq_pt_iff_mem_range_pi0Map (hfib : IsFibreSequence i p)
    (y : pi0 E) :
    pi0Map p y = pi0Pt B ↔ ∃ x : pi0 F, pi0Map i x = y := by
  obtain ⟨η, _, heq⟩ := hfib.exists_trivialization
  exact pi0Map_eq_pt_iff_mem_range_pi0Map_of η heq y

/-- Composite identity `pi1Map p (pi1Map i γ) = 1` for a fibre sequence `IsFibreSequence i p`. -/
@[simp]
theorem IsFibreSequence.pi1Map_comp_eq_one (hfib : IsFibreSequence i p) (γ : pi1 F) :
    pi1Map p (pi1Map i γ) = 1 :=
  (hfib.pi1Map_eq_one_iff_exists (pi1Map i γ)).mpr ⟨γ, rfl⟩

/-- Composite identity `connectingPi1Pi0 hfib (pi1Map p δ) = pi0Pt F` for a fibre sequence. -/
@[simp]
theorem IsFibreSequence.connectingPi1Pi0_comp_pi1Map (hfib : IsFibreSequence i p) (δ : pi1 E) :
    connectingPi1Pi0 hfib (pi1Map p δ) = pi0Pt F :=
  (hfib.connectingPi1Pi0_eq_pt_iff (pi1Map p δ)).mpr ⟨δ, rfl⟩

/-- Composite identity `pi0Map i (connectingPi1Pi0 hfib β) = pi0Pt E` for a fibre sequence. -/
@[simp]
theorem IsFibreSequence.pi0Map_comp_connectingPi1Pi0 (hfib : IsFibreSequence i p) (β : pi1 B) :
    pi0Map i (connectingPi1Pi0 hfib β) = pi0Pt E :=
  (hfib.pi0Map_eq_pt_iff_mem_range_connecting (connectingPi1Pi0 hfib β)).mpr ⟨β, rfl⟩

/-- Composite identity `pi0Map p (pi0Map i x) = pi0Pt B` for a fibre sequence. -/
@[simp]
theorem IsFibreSequence.pi0Map_comp_pi0Map (hfib : IsFibreSequence i p) (x : pi0 F) :
    pi0Map p (pi0Map i x) = pi0Pt B :=
  (hfib.pi0Map_eq_pt_iff_mem_range_pi0Map (pi0Map i x)).mpr ⟨x, rfl⟩

end ExactSequence

-- Non-vacuity sanity check: any pointed functor `p : PointedFunctor E B` gives a canonical fibre
-- sequence `HomotopyFiber.pointed p → E → B` satisfying the six-term exact sequence.
example {E : PointedGroupoid.{u₂, v₂}} {B : PointedGroupoid.{u₃, v₃}} (p : PointedFunctor E B) :
    let i : PointedFunctor (HomotopyFiber.pointed p) E :=
      { toFunctor := { obj := HomotopyFiber.obj, map := fun f ↦ f.hom }
        mapPt := Iso.refl E.pt }
    IsFibreSequence i p ∧ Function.Injective (pi1Map i) := by
  intro i
  let η : i.toFunctor ⋙ p.toFunctor ≅ (Functor.const (HomotopyFiber.pointed p).carrier).obj B.pt :=
    NatIso.ofComponents (fun x ↦ x.iso) (fun f ↦ by
      simpa only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
        Functor.const_obj_map, Category.comp_id] using f.comm)
  have hpt : η.hom.app (HomotopyFiber.pointed p).pt =
      p.toFunctor.map i.mapPt.hom ≫ p.mapPt.hom := by
    change (HomotopyFiber.pt p).iso.hom = p.toFunctor.map (Iso.refl E.pt).hom ≫ p.mapPt.hom
    rw [HomotopyFiber.pt_iso, Iso.refl_hom, p.toFunctor.map_id, Category.id_comp]
  have heq : (cxfib i p η).IsEquivalence :=
    @Functor.IsEquivalence.mk _ _ _ _ (cxfib i p η)
      ⟨fun h ↦ HomotopyFiber.hom_ext (congrArg HomotopyFiberHom.hom h)⟩
      ⟨fun f ↦ ⟨f, HomotopyFiber.hom_ext rfl⟩⟩
      ⟨fun y ↦ ⟨y, ⟨HomotopyFiber.isoMk (Iso.refl y.obj) (by
        change p.toFunctor.map (𝟙 y.obj) ≫ y.iso.hom = y.iso.hom
        rw [p.toFunctor.map_id, Category.id_comp])⟩⟩⟩
  have hfib : IsFibreSequence i p := IsFibreSequence.ofEquivalence η hpt heq
  exact ⟨hfib, hfib.pi1Map_injective⟩

end CategoryTheory
