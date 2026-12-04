module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra

/-!
# Endofunctor Coalgebras: Opposite Duality and Pointed Coalgebras

This module develops the opposite duality between endofunctor algebras and coalgebras, together
with the category of pointed endofunctor coalgebras, its structured-arrow and coslice
equivalences, and explicit deterministic Moore automaton examples on `Type`.

## Main definitions

- `PaperLib.CategoryTheory.Endofunctor.Algebra.toCoalgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.opToAlgebra`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.equivCoalgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.toAlgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.opToCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.equivAlgebraOp`: opposite duality functors and
  category equivalences `Algebra F ≌ (Coalgebra F.op)ᵒᵖ` and `Coalgebra F ≌ (Algebra F.op)ᵒᵖ`.
- `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.Hom`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.instCategory`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.isoMk`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.forget`: the category of `I`-pointed
  `F`-coalgebras and its forgetful functor to `Coalgebra F`.
- `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.toStructuredArrow`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.fromStructuredArrow`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.equivStructuredArrow`: canonical
  equivalence `PointedCoalgebra F I ≌ StructuredArrow I (Coalgebra.forget F)`.
- `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.underForgetToUnder`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.underEquivUnderForget`: coslice equivalence
  `Under V ≌ Under ((PointedCoalgebra.forget F I).obj V)`.
- `PaperLib.CategoryTheory.Endofunctor.mooreAutomatonFunctor`,
  `PaperLib.CategoryTheory.Endofunctor.twoStateTogglePointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.twoStateDualPointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.twoStateToggleIsoDual`,
  `PaperLib.CategoryTheory.Endofunctor.fourStateProductPointedCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.fourStateFstHom`: concrete deterministic Moore automaton
  examples on `Type` for `X ↦ Bool × (Bool → X)`.

## Main results

- `PaperLib.CategoryTheory.Endofunctor.Algebra.equivCoalgebraOpForget`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.equivCoalgebraOpInverseForget`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.equivCoalgebraOpForgetOp`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.equivAlgebraOpForget`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.equivAlgebraOpInverseForget`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.equivAlgebraOpForgetOp`: compatibility of
  opposite duality with the forgetful functors.
- `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.iso_of_iso`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.forget_reflects_iso`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.forget_faithful`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.epi_of_epi`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.mono_of_mono`: faithfulness and reflection
  of isomorphisms, epimorphisms, and monomorphisms by `PointedCoalgebra.forget`.
- `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.equivStructuredArrowProj`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.underEquivUnderForgetForget`: compatibility
  of the structured-arrow and coslice equivalences with projections to `Coalgebra F`.
- `PaperLib.CategoryTheory.Endofunctor.twoStateToggleIsoDual_hom_ne_id`,
  `PaperLib.CategoryTheory.Endofunctor.not_isIso_fourStateFstHom`: non-triviality properties of
  the deterministic Moore automaton examples.

## References

- Jiří Adámek, *Introduction to coalgebra*, Theory and Applications of Categories **14** (2005),
  157–199, DOI: 10.70930/tac/oj2bs96h.
- Jiří Adámek and Hans-E. Porst, *From varieties of algebras to covarieties of coalgebras*,
  Electronic Notes in Theoretical Computer Science **44** (2001), 27–46,
  DOI: 10.1016/S1571-0661(04)80901-0.
- Jiří Adámek and Jiří Rosický, *Locally Presentable and Accessible Categories*, London
  Mathematical Society Lecture Note Series **189**, Cambridge University Press, 1994,
  ISBN: 0-521-42261-2, DOI: 10.1017/CBO9780511600579.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*,
  Encyclopedia of Mathematics and its Applications **51**, Cambridge University Press, 1994,
  ISBN: 0-521-44179-X, DOI: 10.1017/CBO9780511525865.
- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York, 1971, DOI: 10.1007/978-1-4612-9839-7.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

namespace Endofunctor

open _root_.CategoryTheory
open _root_.CategoryTheory.Endofunctor (Algebra Coalgebra)
open Opposite

variable {C : Type u} [Category.{v} C]

section OppositeDuality

namespace Algebra

/-- Send an `F`-algebra `(A, α)` to the opposite of the `F.op`-coalgebra `(op A, α.op)`. -/
@[expose, simps]
def toCoalgebraOp (F : C ⥤ C) : Algebra F ⥤ (Coalgebra F.op)ᵒᵖ where
  obj A := op { V := op A.a, str := A.str.op }
  map φ :=
    Quiver.Hom.op
      { f := φ.f.op
        h := by simp [← op_comp, φ.h] }
  map_id _ := Quiver.Hom.unop_inj (by ext; simp)
  map_comp _ _ := Quiver.Hom.unop_inj (by ext; simp)

end Algebra

namespace Coalgebra

/-- Send the opposite of an `F.op`-coalgebra `(V, γ)` to the `F`-algebra `(unop V, γ.unop)`. -/
@[expose, simps!]
def opToAlgebra (F : C ⥤ C) : (Coalgebra F.op)ᵒᵖ ⥤ Algebra F where
  obj V := { a := V.unop.V.unop, str := V.unop.str.unop }
  map φ :=
    { f := φ.unop.f.unop
      h := by
        have h := congrArg Quiver.Hom.unop φ.unop.h
        rw [unop_comp, unop_comp, Functor.op_map] at h
        simpa using h }

end Coalgebra

namespace Algebra

/-- Equivalence between `F`-algebras and the opposite category of `F.op`-coalgebras. -/
@[expose, simps!]
def equivCoalgebraOp (F : C ⥤ C) : Algebra F ≌ (Coalgebra F.op)ᵒᵖ where
  functor := toCoalgebraOp F
  inverse := Coalgebra.opToAlgebra F
  unitIso :=
    NatIso.ofComponents
      (fun A ↦ _root_.CategoryTheory.Endofunctor.Algebra.isoMk (Iso.refl A.a)
        (by change F.map (𝟙 A.a) ≫ A.str = A.str ≫ 𝟙 A.a; simp))
      (fun φ ↦ by ext; change φ.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.f; simp)
  counitIso :=
    NatIso.ofComponents
      (fun V ↦ (_root_.CategoryTheory.Endofunctor.Coalgebra.isoMk (Iso.refl V.unop.V)
        (by change V.unop.str ≫ F.op.map (𝟙 V.unop.V) = 𝟙 V.unop.V ≫ V.unop.str; simp)).op)
      (fun φ ↦ Quiver.Hom.unop_inj
        (by ext; change φ.unop.f.unop ≫ 𝟙 _ = 𝟙 _ ≫ φ.unop.f.unop; simp))
  functor_unitIso_comp A :=
    Quiver.Hom.unop_inj (by ext; change 𝟙 A.a ≫ 𝟙 A.a = 𝟙 A.a; simp)

/-- Compatibility of `Algebra.equivCoalgebraOp` with the forgetful functors to `C`. -/
@[expose, simps!]
def equivCoalgebraOpForget (F : C ⥤ C) :
    (equivCoalgebraOp F).functor ⋙
      (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op).leftOp ≅
      _root_.CategoryTheory.Endofunctor.Algebra.forget F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun φ ↦ by change φ.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.f; simp)

/-- Compatibility of `(Algebra.equivCoalgebraOp F).inverse` with the forgetful functors to `C`. -/
@[expose, simps!]
def equivCoalgebraOpInverseForget (F : C ⥤ C) :
    (equivCoalgebraOp F).inverse ⋙ _root_.CategoryTheory.Endofunctor.Algebra.forget F ≅
      (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op).leftOp :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun φ ↦ by change φ.unop.f.unop ≫ 𝟙 _ = 𝟙 _ ≫ φ.unop.f.unop; simp)

/-- Compatibility of `Algebra.equivCoalgebraOp` with the opposite forgetful functor into `Cᵒᵖᵒᵖ`.
-/
@[expose, simps!]
def equivCoalgebraOpForgetOp (F : C ⥤ C) :
    (equivCoalgebraOp F).functor ⋙
      (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op).op ≅
      _root_.CategoryTheory.Endofunctor.Algebra.forget F ⋙ opOp C :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun φ ↦ by change φ.f.op.op ≫ 𝟙 _ = 𝟙 _ ≫ φ.f.op.op; simp)

end Algebra

namespace Coalgebra

/-- Send an `F`-coalgebra `(V, γ)` to the opposite of the `F.op`-algebra `(op V, γ.op)`. -/
@[expose, simps]
def toAlgebraOp (F : C ⥤ C) : Coalgebra F ⥤ (Algebra F.op)ᵒᵖ where
  obj V := op { a := op V.V, str := V.str.op }
  map φ :=
    Quiver.Hom.op
      { f := φ.f.op
        h := by simp [← op_comp, φ.h] }
  map_id _ := Quiver.Hom.unop_inj (by ext; simp)
  map_comp _ _ := Quiver.Hom.unop_inj (by ext; simp)

end Coalgebra

namespace Algebra

/-- Send the opposite of an `F.op`-algebra `(A, α)` to the `F`-coalgebra `(unop A, α.unop)`. -/
@[expose, simps!]
def opToCoalgebra (F : C ⥤ C) : (Algebra F.op)ᵒᵖ ⥤ Coalgebra F where
  obj A := { V := A.unop.a.unop, str := A.unop.str.unop }
  map φ :=
    { f := φ.unop.f.unop
      h := by
        have h := (congrArg Quiver.Hom.unop φ.unop.h).symm
        rw [unop_comp, unop_comp, Functor.op_map] at h
        simpa using h.symm }

end Algebra

namespace Coalgebra

/-- Equivalence between `F`-coalgebras and the opposite category of `F.op`-algebras. -/
@[expose, simps!]
def equivAlgebraOp (F : C ⥤ C) : Coalgebra F ≌ (Algebra F.op)ᵒᵖ where
  functor := toAlgebraOp F
  inverse := Algebra.opToCoalgebra F
  unitIso :=
    NatIso.ofComponents
      (fun V ↦ _root_.CategoryTheory.Endofunctor.Coalgebra.isoMk (Iso.refl V.V)
        (by change V.str ≫ F.map (𝟙 V.V) = 𝟙 V.V ≫ V.str; simp))
      (fun φ ↦ by ext; change φ.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.f; simp)
  counitIso :=
    NatIso.ofComponents
      (fun A ↦ (_root_.CategoryTheory.Endofunctor.Algebra.isoMk (Iso.refl A.unop.a)
        (by change F.op.map (𝟙 A.unop.a) ≫ A.unop.str = A.unop.str ≫ 𝟙 A.unop.a; simp)).op)
      (fun φ ↦ Quiver.Hom.unop_inj
        (by ext; change φ.unop.f.unop ≫ 𝟙 _ = 𝟙 _ ≫ φ.unop.f.unop; simp))
  functor_unitIso_comp V :=
    Quiver.Hom.unop_inj (by ext; change 𝟙 V.V ≫ 𝟙 V.V = 𝟙 V.V; simp)

/-- Compatibility of `Coalgebra.equivAlgebraOp` with the forgetful functors to `C`. -/
@[expose, simps!]
def equivAlgebraOpForget (F : C ⥤ C) :
    (equivAlgebraOp F).functor ⋙
      (_root_.CategoryTheory.Endofunctor.Algebra.forget F.op).leftOp ≅
      _root_.CategoryTheory.Endofunctor.Coalgebra.forget F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun φ ↦ by change φ.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.f; simp)

/-- Compatibility of `(Coalgebra.equivAlgebraOp F).inverse` with the forgetful functors to `C`. -/
@[expose, simps!]
def equivAlgebraOpInverseForget (F : C ⥤ C) :
    (equivAlgebraOp F).inverse ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F ≅
      (_root_.CategoryTheory.Endofunctor.Algebra.forget F.op).leftOp :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun φ ↦ by change φ.unop.f.unop ≫ 𝟙 _ = 𝟙 _ ≫ φ.unop.f.unop; simp)

/-- Compatibility of `Coalgebra.equivAlgebraOp` with the opposite forgetful functor into `Cᵒᵖᵒᵖ`.
-/
@[expose, simps!]
def equivAlgebraOpForgetOp (F : C ⥤ C) :
    (equivAlgebraOp F).functor ⋙
      (_root_.CategoryTheory.Endofunctor.Algebra.forget F.op).op ≅
      _root_.CategoryTheory.Endofunctor.Coalgebra.forget F ⋙ opOp C :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun φ ↦ by change φ.f.op.op ≫ 𝟙 _ = 𝟙 _ ≫ φ.f.op.op; simp)

end Coalgebra

end OppositeDuality

section PointedCoalgebra

/-- A pointed coalgebra of an endofunctor `F` with basepoint object `I`, consisting of an
`F`-coalgebra together with a basepoint morphism `I ⟶ V`. -/
@[ext]
structure PointedCoalgebra (F : C ⥤ C) (I : C) extends Coalgebra F where
  /-- basepoint morphism into the carrier -/
  point : I ⟶ V

instance [Inhabited C] : Inhabited (PointedCoalgebra (𝟭 C) default) :=
  ⟨⟨⟨default, 𝟙 _⟩, 𝟙 _⟩⟩

namespace PointedCoalgebra

variable {F : C ⥤ C} {I : C} (V : PointedCoalgebra F I) {V₀ V₁ V₂ : PointedCoalgebra F I}

/-- A morphism of `I`-pointed `F`-coalgebras is a coalgebra homomorphism commuting with the
basepoint morphisms. -/
@[ext]
structure Hom (V₀ V₁ : PointedCoalgebra F I) extends
    _root_.CategoryTheory.Endofunctor.Coalgebra.Hom V₀.toCoalgebra V₁.toCoalgebra where
  /-- compatibility with basepoint morphisms -/
  point_comp : V₀.point ≫ f = V₁.point := by cat_disch

attribute [reassoc (attr := simp)] Hom.point_comp

namespace Hom

/-- The identity morphism of a pointed coalgebra of endofunctor `F`. -/
@[expose]
def id : Hom V V where f := 𝟙 _

instance : Inhabited (Hom V V) :=
  ⟨{ f := 𝟙 _ }⟩

/-- The composition of morphisms between pointed coalgebras of endofunctor `F`. -/
@[expose]
def comp (f : Hom V₀ V₁) (g : Hom V₁ V₂) : Hom V₀ V₂ where f := f.f ≫ g.f

end Hom

instance (F : C ⥤ C) (I : C) : CategoryStruct (PointedCoalgebra F I) where
  Hom := Hom
  id := Hom.id
  comp := @Hom.comp _ _ _ _

/-- Two morphisms of pointed coalgebras are equal if their underlying morphisms in `C` are equal. -/
@[ext]
lemma hom_ext {V₀ V₁ : PointedCoalgebra F I} {f g : V₀ ⟶ V₁}
    (w : f.f = g.f := by cat_disch) : f = g :=
  Hom.ext w

@[simp]
theorem id_eq_id : PointedCoalgebra.Hom.id V = 𝟙 V :=
  rfl

@[simp]
theorem id_f : (𝟙 _ : V ⟶ V).f = 𝟙 V.V :=
  rfl

variable (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)

@[simp]
theorem comp_eq_comp : PointedCoalgebra.Hom.comp f g = f ≫ g :=
  rfl

@[simp]
theorem comp_f : (f ≫ g).f = f.f ≫ g.f :=
  rfl

/-- Pointed coalgebras of an endofunctor `F` form a category. -/
instance (F : C ⥤ C) (I : C) : Category (PointedCoalgebra F I) := { }

/-- To construct an isomorphism of pointed coalgebras, it suffices to give an isomorphism of
the underlying carriers that commutes with the structure and basepoint morphisms. -/
@[expose, simps]
def isoMk (h : V₀.V ≅ V₁.V)
    (w : V₀.str ≫ F.map h.hom = h.hom ≫ V₁.str := by cat_disch)
    (wp : V₀.point ≫ h.hom = V₁.point := by cat_disch) :
    V₀ ≅ V₁ where
  hom := { f := h.hom }
  inv :=
    { f := h.inv
      h := by
        rw [h.eq_inv_comp, ← Category.assoc, ← w, Category.assoc, ← F.map_comp]
        simp
      point_comp := by
        rw [h.comp_inv_eq, wp] }

/-- The forgetful functor from the category of `I`-pointed `F`-coalgebras to `F`-coalgebras,
forgetting the basepoint morphism. -/
@[expose, simps]
def forget (F : C ⥤ C) (I : C) : PointedCoalgebra F I ⥤ Coalgebra F where
  obj V := V.toCoalgebra
  map f := f.toHom

/-- A pointed coalgebra morphism with an underlying isomorphism in `C` is a pointed coalgebra
isomorphism. -/
theorem iso_of_iso (f : V₀ ⟶ V₁) [IsIso f.f] : IsIso f :=
  ⟨⟨{ f := inv f.f
      h := by
        rw [IsIso.eq_inv_comp f.f, ← Category.assoc, ← f.h, Category.assoc]
        simp
      point_comp := by
        rw [IsIso.comp_inv_eq, f.point_comp] }, by cat_disch, by cat_disch⟩⟩

instance forget_reflects_iso : (forget F I).ReflectsIsomorphisms where
  reflects f _ := by
    have : IsIso f.f :=
      (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F).map_isIso ((forget F I).map f)
    exact iso_of_iso f

instance forget_faithful : (forget F I).Faithful := { }

/-- A pointed coalgebra morphism with an underlying epimorphism in `C` is a pointed coalgebra
epimorphism. -/
theorem epi_of_epi {X Y : PointedCoalgebra F I} (f : X ⟶ Y) [Epi f.f] : Epi f :=
  have : Epi ((forget F I).map f) := _root_.CategoryTheory.Endofunctor.Coalgebra.epi_of_epi f.toHom
  (forget F I).epi_of_epi_map this

/-- A pointed coalgebra morphism with an underlying monomorphism in `C` is a pointed coalgebra
monomorphism. -/
theorem mono_of_mono {X Y : PointedCoalgebra F I} (f : X ⟶ Y) [Mono f.f] : Mono f :=
  have : Mono ((forget F I).map f) :=
    _root_.CategoryTheory.Endofunctor.Coalgebra.mono_of_mono f.toHom
  (forget F I).mono_of_mono_map this

section StructuredArrowEquivalence

/-- Forward functor from `I`-pointed `F`-coalgebras to `Coalgebra.forget F`-structured arrows
out of `I`. -/
@[expose, simps]
def toStructuredArrow (F : C ⥤ C) (I : C) :
    PointedCoalgebra F I ⥤
      StructuredArrow I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) where
  obj V := StructuredArrow.mk V.point
  map φ := StructuredArrow.homMk φ.toHom φ.point_comp

/-- Inverse functor from `Coalgebra.forget F`-structured arrows out of `I` to `I`-pointed
`F`-coalgebras. -/
@[expose]
def fromStructuredArrow (F : C ⥤ C) (I : C) :
    StructuredArrow I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) ⥤
      PointedCoalgebra F I where
  obj X := { toCoalgebra := X.right, point := X.hom }
  map φ := { toHom := φ.right, point_comp := φ.w }

@[simp]
lemma fromStructuredArrow_obj_toCoalgebra (F : C ⥤ C) (I : C)
    (X : StructuredArrow I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) :
    ((fromStructuredArrow F I).obj X).toCoalgebra = X.right :=
  rfl

@[simp]
lemma fromStructuredArrow_obj_point (F : C ⥤ C) (I : C)
    (X : StructuredArrow I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) :
    ((fromStructuredArrow F I).obj X).point = X.hom :=
  rfl

@[simp]
lemma fromStructuredArrow_map_toHom (F : C ⥤ C) (I : C)
    {X Y : StructuredArrow I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)} (φ : X ⟶ Y) :
    ((fromStructuredArrow F I).map φ).toHom = φ.right :=
  rfl

/-- Canonical equivalence between the category of `I`-pointed `F`-coalgebras and the structured
arrow category `StructuredArrow I (Coalgebra.forget F)`. -/
@[expose]
def equivStructuredArrow (F : C ⥤ C) (I : C) :
    PointedCoalgebra F I ≌
      StructuredArrow I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) where
  functor := toStructuredArrow F I
  inverse := fromStructuredArrow F I
  unitIso :=
    NatIso.ofComponents
      (fun V ↦ isoMk (Iso.refl V.V)
        (by change V.str ≫ F.map (𝟙 V.V) = 𝟙 V.V ≫ V.str; simp)
        (by change V.point ≫ 𝟙 V.V = V.point; simp))
      (fun φ ↦ by ext; change φ.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.f; simp)
  counitIso :=
    NatIso.ofComponents
      (fun X ↦ (StructuredArrow.eta X).symm)
      (fun φ ↦ by ext; change φ.right.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.right.f; simp)
  functor_unitIso_comp V := by ext; change 𝟙 V.V ≫ 𝟙 V.V = 𝟙 V.V; simp

@[simp]
lemma equivStructuredArrow_functor (F : C ⥤ C) (I : C) :
    (equivStructuredArrow F I).functor = toStructuredArrow F I :=
  rfl

@[simp]
lemma equivStructuredArrow_inverse (F : C ⥤ C) (I : C) :
    (equivStructuredArrow F I).inverse = fromStructuredArrow F I :=
  rfl

@[simp]
lemma equivStructuredArrow_unitIso_hom_app_f (F : C ⥤ C) (I : C)
    (V : PointedCoalgebra F I) :
    ((equivStructuredArrow F I).unitIso.hom.app V).f = 𝟙 V.V :=
  rfl

@[simp]
lemma equivStructuredArrow_unitIso_inv_app_f (F : C ⥤ C) (I : C)
    (V : PointedCoalgebra F I) :
    ((equivStructuredArrow F I).unitIso.inv.app V).f = 𝟙 V.V :=
  rfl

@[simp]
lemma equivStructuredArrow_counitIso_hom_app_right (F : C ⥤ C) (I : C)
    (X : StructuredArrow I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) :
    ((equivStructuredArrow F I).counitIso.hom.app X).right = 𝟙 X.right :=
  rfl

@[simp]
lemma equivStructuredArrow_counitIso_inv_app_right (F : C ⥤ C) (I : C)
    (X : StructuredArrow I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) :
    ((equivStructuredArrow F I).counitIso.inv.app X).right = 𝟙 X.right :=
  rfl

/-- `equivStructuredArrow` commutes with the projections to `Coalgebra F`. -/
@[expose, simps!]
def equivStructuredArrowProj (F : C ⥤ C) (I : C) :
    (equivStructuredArrow F I).functor ⋙
      StructuredArrow.proj I (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) ≅
      forget F I :=
  NatIso.ofComponents
    (fun _ ↦ Iso.refl _)
    (fun φ ↦ by ext; change φ.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.f; simp)

end StructuredArrowEquivalence

section CosliceEquivalence

/-- Inverse functor sending a coalgebra morphism `β : V.toCoalgebra ⟶ W` in
`Under ((forget F I).obj V)` to the pointed coalgebra morphism `V ⟶ (W, V.point ≫ β.f)` in
`Under V`. -/
@[expose]
def underForgetToUnder {F : C ⥤ C} {I : C} (V : PointedCoalgebra F I) :
    Under ((forget F I).obj V) ⥤ Under V where
  obj β :=
    Under.mk
      (X := V)
      (Y := { toCoalgebra := β.right, point := V.point ≫ β.hom.f })
      { toHom := β.hom
        point_comp := rfl }
  map {β₀ β₁} ψ :=
    Under.homMk
      { toHom := ψ.right
        point_comp := by
          have hw : (β₀.hom.f : V.V ⟶ β₀.right.V) ≫ ψ.right.f = β₁.hom.f :=
            congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f (Under.w ψ)
          exact (Category.assoc V.point _ ψ.right.f).trans (congrArg (V.point ≫ ·) hw) }
      (by ext; exact congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f ψ.w)

@[simp]
lemma underForgetToUnder_obj_right_toCoalgebra {F : C ⥤ C} {I : C}
    (V : PointedCoalgebra F I) (β : Under ((forget F I).obj V)) :
    ((underForgetToUnder V).obj β).right.toCoalgebra = β.right :=
  rfl

@[simp]
lemma underForgetToUnder_obj_right_point {F : C ⥤ C} {I : C}
    (V : PointedCoalgebra F I) (β : Under ((forget F I).obj V)) :
    ((underForgetToUnder V).obj β).right.point = V.point ≫ β.hom.f :=
  rfl

@[simp]
lemma underForgetToUnder_obj_hom_toHom {F : C ⥤ C} {I : C}
    (V : PointedCoalgebra F I) (β : Under ((forget F I).obj V)) :
    ((underForgetToUnder V).obj β).hom.toHom = β.hom :=
  rfl

@[simp]
lemma underForgetToUnder_map_right_toHom {F : C ⥤ C} {I : C}
    (V : PointedCoalgebra F I) {β₀ β₁ : Under ((forget F I).obj V)} (ψ : β₀ ⟶ β₁) :
    ((underForgetToUnder V).map ψ).right.toHom = ψ.right :=
  rfl

/-- Canonical coslice equivalence `Under V ≌ Under ((forget F I).obj V)`, showing that morphisms
out of a pointed coalgebra `(C, c, i_C)` depend only on the underlying coalgebra `(C, c)`. -/
@[expose]
def underEquivUnderForget {F : C ⥤ C} {I : C} (V : PointedCoalgebra F I) :
    Under V ≌ Under ((forget F I).obj V) where
  functor := Under.post (forget F I)
  inverse := underForgetToUnder V
  unitIso :=
    NatIso.ofComponents
      (fun Y ↦ Under.isoMk
        (isoMk (Iso.refl Y.right.V)
          (by change Y.right.str ≫ F.map (𝟙 Y.right.V) = 𝟙 Y.right.V ≫ Y.right.str; simp)
          (by
            change Y.right.point ≫ 𝟙 Y.right.V = V.point ≫ Y.hom.f
            simp [Y.hom.point_comp]))
        (by ext; change Y.hom.f ≫ 𝟙 _ = Y.hom.f; simp))
      (fun φ ↦ by ext; change φ.right.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.right.f; simp)
  counitIso :=
    NatIso.ofComponents
      (fun β ↦ Under.isoMk (Iso.refl β.right) (by change β.hom ≫ 𝟙 β.right = β.hom; simp))
      (fun ψ ↦ by ext; change ψ.right.f ≫ 𝟙 _ = 𝟙 _ ≫ ψ.right.f; simp)
  functor_unitIso_comp Y := by ext; change 𝟙 Y.right.V ≫ 𝟙 Y.right.V = 𝟙 Y.right.V; simp

@[simp]
lemma underEquivUnderForget_functor {F : C ⥤ C} {I : C} (V : PointedCoalgebra F I) :
    (underEquivUnderForget V).functor = Under.post (forget F I) :=
  rfl

@[simp]
lemma underEquivUnderForget_inverse {F : C ⥤ C} {I : C} (V : PointedCoalgebra F I) :
    (underEquivUnderForget V).inverse = underForgetToUnder V :=
  rfl

@[simp]
lemma underEquivUnderForget_unitIso_hom_app_right_f {F : C ⥤ C} {I : C}
    (V : PointedCoalgebra F I) (Y : Under V) :
    ((underEquivUnderForget V).unitIso.hom.app Y).right.f = 𝟙 Y.right.V :=
  rfl

@[simp]
lemma underEquivUnderForget_unitIso_inv_app_right_f {F : C ⥤ C} {I : C}
    (V : PointedCoalgebra F I) (Y : Under V) :
    ((underEquivUnderForget V).unitIso.inv.app Y).right.f = 𝟙 Y.right.V :=
  rfl

@[simp]
lemma underEquivUnderForget_counitIso_hom_app_right {F : C ⥤ C} {I : C}
    (V : PointedCoalgebra F I) (β : Under ((forget F I).obj V)) :
    ((underEquivUnderForget V).counitIso.hom.app β).right = 𝟙 β.right :=
  rfl

@[simp]
lemma underEquivUnderForget_counitIso_inv_app_right {F : C ⥤ C} {I : C}
    (V : PointedCoalgebra F I) (β : Under ((forget F I).obj V)) :
    ((underEquivUnderForget V).counitIso.inv.app β).right = 𝟙 β.right :=
  rfl

/-- `underEquivUnderForget` commutes with the forgetful functors to `Coalgebra F`. -/
@[expose, simps!]
def underEquivUnderForgetForget {F : C ⥤ C} {I : C} (V : PointedCoalgebra F I) :
    (underEquivUnderForget V).functor ⋙ Under.forget ((forget F I).obj V) ≅
      Under.forget V ⋙ forget F I :=
  NatIso.ofComponents
    (fun _ ↦ Iso.refl _)
    (fun φ ↦ by ext; change φ.right.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.right.f; simp)

end CosliceEquivalence

end PointedCoalgebra

end PointedCoalgebra

section ConcreteWitness

/-- Deterministic Moore automaton endofunctor `X ↦ Bool × (Bool → X)` on `Type`, pairing a
Boolean output observation with a Boolean-indexed next-state transition function. -/
@[expose, simps!]
def mooreAutomatonFunctor : Type ⥤ Type where
  obj X := Bool × (Bool → X)
  map f := TypeCat.ofHom fun x ↦ (x.1, fun b ↦ f (x.2 b))

/-- A two-state deterministic toggle automaton pointed at `false`, outputting its current state
and toggling on input `true`. -/
@[expose]
def twoStateTogglePointedCoalgebra :
    PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Bool
  str := TypeCat.ofHom fun s ↦ (s, fun b ↦ if b then !s else s)
  point := TypeCat.ofHom fun _ ↦ false

/-- Dual two-state deterministic toggle automaton pointed at `true`, outputting the negation of its
current state and toggling on input `true`. -/
@[expose]
def twoStateDualPointedCoalgebra :
    PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Bool
  str := TypeCat.ofHom fun s ↦ (!s, fun b ↦ if b then !s else s)
  point := TypeCat.ofHom fun _ ↦ true

/-- Pointed coalgebra isomorphism witnessing `twoStateTogglePointedCoalgebra ≅
twoStateDualPointedCoalgebra` via Boolean negation, whose underlying function is non-identity. -/
@[expose]
def twoStateToggleIsoDual :
    twoStateTogglePointedCoalgebra ≅ twoStateDualPointedCoalgebra :=
  PointedCoalgebra.isoMk
    { hom := TypeCat.ofHom Bool.not
      inv := TypeCat.ofHom Bool.not
      hom_inv_id := by ext s; exact Bool.not_not s
      inv_hom_id := by ext s; exact Bool.not_not s }
    (by
      ext s
      cases s <;> refine _root_.Prod.ext rfl (funext fun b ↦ by cases b <;> rfl))
    rfl

theorem twoStateToggleIsoDual_hom_ne_id :
    twoStateToggleIsoDual.hom.f ≠ 𝟙 Bool := by
  intro h
  have h0 : twoStateToggleIsoDual.hom.f false = (𝟙 Bool) false :=
    congrArg (fun φ : Bool ⟶ Bool ↦ φ false) h
  dsimp [twoStateToggleIsoDual] at h0
  cases h0

/-- A four-state deterministic Moore automaton pointed at `(false, false)` projecting onto
`twoStateTogglePointedCoalgebra`. -/
@[expose]
def fourStateProductPointedCoalgebra :
    PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Bool × Bool
  str := TypeCat.ofHom fun s ↦ (s.1, fun b ↦ (if b then !s.1 else s.1, !s.2))
  point := TypeCat.ofHom fun _ ↦ (false, false)

/-- Non-isomorphism pointed coalgebra homomorphism projecting `fourStateProductPointedCoalgebra`
onto `twoStateTogglePointedCoalgebra` via `_root_.Prod.fst`. -/
@[expose]
def fourStateFstHom :
    fourStateProductPointedCoalgebra ⟶ twoStateTogglePointedCoalgebra where
  f := TypeCat.ofHom _root_.Prod.fst
  h := by ext s; cases s; rfl
  point_comp := rfl

theorem not_isIso_fourStateFstHom : ¬ IsIso fourStateFstHom := by
  intro h
  have hinj : Function.Injective (_root_.Prod.fst : Bool × Bool → Bool) := by
    have htype : IsIso ((PointedCoalgebra.forget mooreAutomatonFunctor Unit ⋙
        _root_.CategoryTheory.Endofunctor.Coalgebra.forget mooreAutomatonFunctor).map
          fourStateFstHom) :=
      Functor.map_isIso _ fourStateFstHom
    obtain ⟨g, hfg, -⟩ := htype.out
    intro x y hxy
    have hx : g (_root_.Prod.fst x) = x :=
      congrArg (fun φ : Bool × Bool ⟶ Bool × Bool ↦ φ x) hfg
    have hy : g (_root_.Prod.fst y) = y :=
      congrArg (fun φ : Bool × Bool ⟶ Bool × Bool ↦ φ y) hfg
    rw [← hx, ← hy, hxy]
  have hneq : (false, false) ≠ (false, true) := by decide
  exact hneq (hinj rfl)

theorem twoStateToggle_equivAlgebraOp_unitIso_hom_app_f :
    ((Coalgebra.equivAlgebraOp mooreAutomatonFunctor).unitIso.hom.app
      twoStateTogglePointedCoalgebra.toCoalgebra).f = (Iso.refl Bool : Bool ≅ _).hom :=
  rfl

end ConcreteWitness

end Endofunctor

end PaperLib.CategoryTheory
