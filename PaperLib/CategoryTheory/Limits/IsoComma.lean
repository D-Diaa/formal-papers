module

public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.Combinatorics.Quiver.Subquiver

import TauCeti.CategoryTheory.Comma.Groupoid

/-!
# Iso-Comma Categories, Groupoid Total Arrows, and Limit Closure

For functors `L : A ⥤ T` and `R : B ⥤ T` with common target `T`, this module develops four closely
related aspects of comma and iso-comma categories on top of `TauCeti.CategoryTheory.Comma.Groupoid`,
`Mathlib.CategoryTheory.MorphismProperty.Comma`, and
`Mathlib.CategoryTheory.Limits.MorphismProperty` under standard Lean axioms:

1. **Componentwise isomorphisms and right-groupoid total arrows in `Comma L R`**: a morphism in
   `Comma L R` is an isomorphism if and only if both of its left and right projections are
   isomorphisms (`PaperLib.CategoryTheory.Comma.isIso_iff_isIso_left_and_isIso_right`,
   `PaperLib.CategoryTheory.Comma.jointlyReflectIsomorphisms_fst_snd`). Dually to `TauCeti`'s
   `Comma.totalEquiv` (in `TauCeti.CategoryTheory.Comma.Groupoid`, which assumes `[IsGroupoid A]`),
   when `[IsGroupoid B]` with `A` and `T` arbitrary categories, an arrow of `Comma L R` into a
   prescribed target `Y` is uniquely determined by component arrows `α` in `A` into `Y.left` and
   `β` in `B` into `Y.right`, forcing the source structure morphism
   `L.map α ≫ Y.hom ≫ R.map (inv β)` (`PaperLib.CategoryTheory.Comma.totalEquivRight`).
2. **The iso-comma category `IsoComma L R`** (weak 2-fiber product of `L` and `R`): defined as the
   full subcategory `(MorphismProperty.isomorphisms T).Comma L R ⊤ ⊤` of `Comma L R` spanned by
   objects whose structural morphism `L.obj a ⟶ R.obj b` is an isomorphism in `T`, equipped with
   projections `PaperLib.CategoryTheory.IsoComma.fst`, `PaperLib.CategoryTheory.IsoComma.snd`,
   forgetful inclusion `PaperLib.CategoryTheory.IsoComma.forget`, objectwise isomorphism
   `PaperLib.CategoryTheory.IsoComma.homIso`, constructors `PaperLib.CategoryTheory.IsoComma.mk`,
   `PaperLib.CategoryTheory.IsoComma.homMk`, `PaperLib.CategoryTheory.IsoComma.isoMk`, and the
   canonical natural isomorphism `PaperLib.CategoryTheory.IsoComma.natIso :
   IsoComma.fst L R ⋙ L ≅ IsoComma.snd L R ⋙ R`.
3. **Groupoid inheritance, symmetry, and target-groupoid comparison**: `IsoComma L R` inherits
   componentwise isomorphism detection and groupoid structure from `A` and `B` without requiring `T`
   to be a groupoid (`PaperLib.CategoryTheory.IsoComma.isGroupoid`), admits the involutive symmetry
   equivalence `PaperLib.CategoryTheory.IsoComma.flipEquivalence : IsoComma L R ≌ IsoComma R L`
   inverting structural isomorphisms, and satisfies
   `PaperLib.CategoryTheory.IsoComma.forgetEquivalenceOfIsGroupoid : IsoComma L R ≌ Comma L R` when
   `[IsGroupoid T]`. On the non-groupoid preorder category `Fin 2` (`0 ≤ 1`),
   `IsoComma (𝟭 (Fin 2)) (𝟭 (Fin 2))` is nontrivial while the arrow `(0, 1, 0 ≤ 1)` in
   `Comma (𝟭 (Fin 2)) (𝟭 (Fin 2))` lies outside the essential image of `IsoComma.forget`.
4. **Preservation and creation of limits and colimits**: dualizing Mathlib's colimit preservation
   for `Comma.fst` and `Comma.snd`, we establish
   `PaperLib.CategoryTheory.Comma.preservesLimitsOfShape_fst` and
   `PaperLib.CategoryTheory.Comma.preservesLimitsOfShape_snd`, prove limit and colimit closure of
   `(MorphismProperty.isomorphisms T).commaObj L R` when both `L` and `R` preserve `(co)limits` of
   shape `J`, and deduce `HasLimitsOfShape J (IsoComma L R)`,
   `CreatesLimitsOfShape J (IsoComma.forget L R)`, `HasColimitsOfShape J (IsoComma L R)`, and
   `CreatesColimitsOfShape J (IsoComma.forget L R)`.

## Main definitions

- `PaperLib.CategoryTheory.Comma.totalEquivRight`: equivalence between `Quiver.Total (Comma L R)`
  and target triples `(Y, α, β)` with `α.right = Y.left` and `β.right = Y.right` when
  `[IsGroupoid B]`.
- `PaperLib.CategoryTheory.IsoComma`, `PaperLib.CategoryTheory.IsoComma.fst`,
  `PaperLib.CategoryTheory.IsoComma.snd`, `PaperLib.CategoryTheory.IsoComma.forget`,
  `PaperLib.CategoryTheory.IsoComma.homIso`, `PaperLib.CategoryTheory.IsoComma.mk`,
  `PaperLib.CategoryTheory.IsoComma.homMk`, `PaperLib.CategoryTheory.IsoComma.isoMk`,
  `PaperLib.CategoryTheory.IsoComma.natIso`: the iso-comma category and its structural API.
- `PaperLib.CategoryTheory.IsoComma.flipFunctor`,
  `PaperLib.CategoryTheory.IsoComma.flipEquivalence`,
  `PaperLib.CategoryTheory.IsoComma.fromCommaOfIsGroupoid`,
  `PaperLib.CategoryTheory.IsoComma.forgetEquivalenceOfIsGroupoid`: symmetry equivalence
  `IsoComma L R ≌ IsoComma R L` and target-groupoid equivalence `IsoComma L R ≌ Comma L R`.

## Main results

- `PaperLib.CategoryTheory.Comma.isIso_iff_isIso_left_and_isIso_right`,
  `PaperLib.CategoryTheory.Comma.jointlyReflectIsomorphisms_fst_snd`: componentwise isomorphism
  characterization and joint isomorphism reflection in `Comma L R`.
- `PaperLib.CategoryTheory.IsoComma.isIso_iff_isIso_left_and_isIso_right`,
  `PaperLib.CategoryTheory.IsoComma.isGroupoid`,
  `PaperLib.CategoryTheory.IsoComma.isEquivalence_forget_of_isGroupoid`,
  `PaperLib.CategoryTheory.IsoComma.not_isEquivalence_forget_fin_two`: groupoid inheritance,
  groupoid-target equivalence, and non-groupoid witnesses on `Fin 2`.
- `PaperLib.CategoryTheory.Comma.preservesLimitsOfShape_fst`,
  `PaperLib.CategoryTheory.Comma.preservesLimitsOfShape_snd`,
  `PaperLib.CategoryTheory.Comma.isClosedUnderLimitsOfShape_isomorphisms_commaObj`,
  `PaperLib.CategoryTheory.Comma.isClosedUnderColimitsOfShape_isomorphisms_commaObj`,
  `PaperLib.CategoryTheory.IsoComma.hasLimitsOfShape`,
  `PaperLib.CategoryTheory.IsoComma.createsLimitsOfShapeForget`,
  `PaperLib.CategoryTheory.IsoComma.hasColimitsOfShape`,
  `PaperLib.CategoryTheory.IsoComma.createsColimitsOfShapeForget`: limit and colimit preservation
  and creation for `Comma` and `IsoComma`.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer-Verlag, 1971, DOI `10.1007/978-1-4612-9839-7`.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications 50, Cambridge University Press, 1994,
  ISBN `0-521-44178-1`, DOI `10.1017/cbo9780511525858`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits

universe w' w v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Isomorphisms and right-groupoid total arrows in `Comma L R` -/

namespace Comma

section GroupoidRight

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T] {L : A ⥤ T} {R : B ⥤ T}

/-- A morphism in `Comma L R` is an isomorphism if and only if both its left and right component
morphisms are isomorphisms. -/
theorem isIso_iff_isIso_left_and_isIso_right {X Y : Comma L R} (f : X ⟶ Y) :
    IsIso f ↔ IsIso f.left ∧ IsIso f.right :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun h ↦ by
    have := h.1
    have := h.2
    exact _root_.CategoryTheory.Comma.isIso_of_isIso_left_of_isIso_right f⟩

/-- The projection functors `Comma.fst L R` and `Comma.snd L R` jointly reflect isomorphisms: any
morphism `f` in `Comma L R` whose images under both projections are isomorphisms is an isomorphism.
-/
theorem jointlyReflectIsomorphisms_fst_snd {X Y : Comma L R} (f : X ⟶ Y)
    [h₁ : IsIso ((_root_.CategoryTheory.Comma.fst L R).map f)]
    [h₂ : IsIso ((_root_.CategoryTheory.Comma.snd L R).map f)] : IsIso f := by
  rw [_root_.CategoryTheory.Comma.fst_map] at h₁
  rw [_root_.CategoryTheory.Comma.snd_map] at h₂
  exact _root_.CategoryTheory.Comma.isIso_of_isIso_left_of_isIso_right f

/-- Arrows of a comma category with equal sources and the same target are heterogeneously equal as
soon as their left and right components are. -/
theorem hom_heq_ext_left {X X' Y : Comma L R} (h : X = X') {f : X ⟶ Y} {g : X' ⟶ Y}
    (hl : f.left ≍ g.left) (hr : f.right ≍ g.right) : f ≍ g := by
  subst h
  exact heq_of_eq (_root_.CategoryTheory.Comma.hom_ext _ _ (eq_of_heq hl) (eq_of_heq hr))

/-- Dual to `TauCeti`'s `Comma.totalEquiv` (in `TauCeti.CategoryTheory.Comma.Groupoid`): when `B`
is a groupoid (with `A` and `T` arbitrary categories), an arrow `α` of `A` into `Y.left` and an
arrow `β` of `B` into `Y.right` are the components of a unique arrow of `Comma L R` with target
`Y`, whose source structure arrow is `L.map α ≫ Y.hom ≫ R.map (inv β)`. -/
@[expose] noncomputable def totalEquivRight [IsGroupoid B] :
    Quiver.Total (Comma L R) ≃
      {p : Comma L R × Quiver.Total A × Quiver.Total B //
        p.2.1.right = p.1.left ∧ p.2.2.right = p.1.right} where
  toFun f := ⟨(f.right, ⟨_, _, f.hom.left⟩, ⟨_, _, f.hom.right⟩), rfl, rfl⟩
  invFun p :=
    ⟨⟨p.1.2.1.left, p.1.2.2.left,
      L.map (p.1.2.1.hom ≫ eqToHom p.2.1) ≫ p.1.1.hom ≫
        R.map (inv (p.1.2.2.hom ≫ eqToHom p.2.2))⟩,
      p.1.1,
      { left := p.1.2.1.hom ≫ eqToHom p.2.1
        right := p.1.2.2.hom ≫ eqToHom p.2.2
        w := by simp [← Functor.map_comp] }⟩
  left_inv := by
    rintro ⟨⟨l, r, h⟩, Y, ⟨α, β, w⟩⟩
    dsimp only at α β w
    obtain rfl : h = L.map α ≫ Y.hom ≫ R.map (inv β) := by
      rw [← Category.assoc, w, Category.assoc, ← R.map_comp, IsIso.hom_inv_id,
        R.map_id, Category.comp_id]
    refine Quiver.Total.ext (by simp) rfl (hom_heq_ext_left ?_ (by simp) (by simp))
    simp
  right_inv := by
    rintro ⟨⟨Y, ⟨a, a', α⟩, ⟨b, b', β⟩⟩, ha, hb⟩
    dsimp only at ha hb
    subst ha hb
    simp

/-- `PaperLib.CategoryTheory.Comma.totalEquivRight` sends a total arrow to its target bundled with
its left and right component total arrows. -/
theorem totalEquivRight_apply [IsGroupoid B] (f : Quiver.Total (Comma L R)) :
    totalEquivRight f = ⟨(f.right, ⟨_, _, f.hom.left⟩, ⟨_, _, f.hom.right⟩), rfl, rfl⟩ :=
  rfl

/-- `PaperLib.CategoryTheory.Comma.totalEquivRight` records the target and the two components of an
arrow. -/
@[simp, grind =]
theorem totalEquivRight_apply_coe [IsGroupoid B] (f : Quiver.Total (Comma L R)) :
    (totalEquivRight f : Comma L R × Quiver.Total A × Quiver.Total B) =
      (f.right, ⟨_, _, f.hom.left⟩, ⟨_, _, f.hom.right⟩) :=
  rfl

/-- The arrow with prescribed target and components has that target. -/
@[simp, grind =]
theorem totalEquivRight_symm_apply_right [IsGroupoid B]
    (p : {p : Comma L R × Quiver.Total A × Quiver.Total B //
      p.2.1.right = p.1.left ∧ p.2.2.right = p.1.right}) :
    (totalEquivRight.symm p).right = p.1.1 :=
  rfl

/-- The source of the arrow with prescribed target and components; its structure arrow is the
composite `L.map α ≫ Y.hom ≫ R.map (inv β)` forced by commutativity of the square. -/
@[simp, grind =]
theorem totalEquivRight_symm_apply_left [IsGroupoid B]
    (p : {p : Comma L R × Quiver.Total A × Quiver.Total B //
      p.2.1.right = p.1.left ∧ p.2.2.right = p.1.right}) :
    (totalEquivRight.symm p).left = ⟨p.1.2.1.left, p.1.2.2.left,
      L.map (p.1.2.1.hom ≫ eqToHom p.2.1) ≫ p.1.1.hom ≫
        R.map (inv (p.1.2.2.hom ≫ eqToHom p.2.2))⟩ :=
  rfl

/-- The arrow with prescribed target and components has that left component. -/
theorem totalEquivRight_symm_apply_hom_left [IsGroupoid B]
    (p : {p : Comma L R × Quiver.Total A × Quiver.Total B //
      p.2.1.right = p.1.left ∧ p.2.2.right = p.1.right}) :
    (⟨_, _, (totalEquivRight.symm p).hom.left⟩ : Quiver.Total A) = p.1.2.1 := by
  obtain ⟨⟨Y, ⟨a, a', α⟩, ⟨b, b', β⟩⟩, ha, hb⟩ := p
  dsimp only at ha hb
  subst ha hb
  simp [totalEquivRight]

/-- The arrow with prescribed target and components has that right component. -/
theorem totalEquivRight_symm_apply_hom_right [IsGroupoid B]
    (p : {p : Comma L R × Quiver.Total A × Quiver.Total B //
      p.2.1.right = p.1.left ∧ p.2.2.right = p.1.right}) :
    (⟨_, _, (totalEquivRight.symm p).hom.right⟩ : Quiver.Total B) = p.1.2.2 := by
  obtain ⟨⟨Y, ⟨a, a', α⟩, ⟨b, b', β⟩⟩, ha, hb⟩ := p
  dsimp only at ha hb
  subst ha hb
  simp [totalEquivRight]

end GroupoidRight

end Comma

/-! ### The iso-comma category `IsoComma L R` -/

section IsoCommaDef

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T]

/-- The iso-comma category (weak 2-fiber product) of functors `L : A ⥤ T` and `R : B ⥤ T`,
defined as the full subcategory `(MorphismProperty.isomorphisms T).Comma L R ⊤ ⊤` of `Comma L R`
spanned by triples `(a, b, hom)` whose structural morphism `hom : L.obj a ⟶ R.obj b` is an
isomorphism in `T`. -/
abbrev IsoComma (L : A ⥤ T) (R : B ⥤ T) : Type max u₁ u₂ v₃ :=
  (MorphismProperty.isomorphisms T).Comma L R ⊤ ⊤

end IsoCommaDef

namespace IsoComma

section Basic

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T] {L : A ⥤ T} {R : B ⥤ T}

/-- The structural morphism `X.hom : L.obj X.left ⟶ R.obj X.right` of an object in `IsoComma L R`
is an isomorphism in `T`. -/
scoped instance isIso_hom (X : IsoComma L R) : IsIso X.hom :=
  X.prop

variable (L R) in
/-- The fully faithful forgetful functor from `IsoComma L R` to `Comma L R`. -/
abbrev forget : IsoComma L R ⥤ Comma L R :=
  MorphismProperty.Comma.forget L R (MorphismProperty.isomorphisms T) ⊤ ⊤

variable (L R) in
/-- The left projection functor `IsoComma L R ⥤ A` sending `X` to `X.left`. -/
@[expose, simps (attr := grind =)]
def fst : IsoComma L R ⥤ A where
  obj X := X.left
  map f := f.left

variable (L R) in
/-- The right projection functor `IsoComma L R ⥤ B` sending `X` to `X.right`. -/
@[expose, simps (attr := grind =)]
def snd : IsoComma L R ⥤ B where
  obj X := X.right
  map f := f.right

/-- Composing `IsoComma.forget L R` with `Comma.fst L R` equals `IsoComma.fst L R`. -/
theorem forget_comp_fst (L : A ⥤ T) (R : B ⥤ T) :
    forget L R ⋙ Comma.fst L R = fst L R :=
  rfl

/-- Composing `IsoComma.forget L R` with `Comma.snd L R` equals `IsoComma.snd L R`. -/
theorem forget_comp_snd (L : A ⥤ T) (R : B ⥤ T) :
    forget L R ⋙ Comma.snd L R = snd L R :=
  rfl

/-- The structural isomorphism `L.obj X.left ≅ R.obj X.right` carried by an object `X` of
`IsoComma L R`. -/
@[expose] noncomputable def homIso (X : IsoComma L R) : L.obj X.left ≅ R.obj X.right :=
  asIso X.hom

/-- Definitional unfolding of `IsoComma.homIso X` as `asIso X.hom`. -/
theorem homIso_def (X : IsoComma L R) : homIso X = asIso X.hom :=
  rfl

/-- The forward morphism of `IsoComma.homIso X` is `X.hom`. -/
@[simp, grind =]
theorem homIso_hom (X : IsoComma L R) : (homIso X).hom = X.hom :=
  rfl

/-- The inverse morphism of `IsoComma.homIso X` is `inv X.hom`. -/
@[simp, grind =]
theorem homIso_inv (X : IsoComma L R) : (homIso X).inv = inv X.hom :=
  rfl

/-- Construct an object of `IsoComma L R` from objects `a : A`, `b : B`, and an isomorphism
`e : L.obj a ≅ R.obj b` in `T`. -/
@[expose, simps (attr := grind =)]
def mk (a : A) (b : B) (e : L.obj a ≅ R.obj b) : IsoComma L R where
  left := a
  right := b
  hom := e.hom
  prop := e.isIso_hom

/-- The structural isomorphism of `IsoComma.mk a b e` is `e`. -/
@[simp, grind =]
theorem homIso_mk (a : A) (b : B) (e : L.obj a ≅ R.obj b) :
    homIso (mk (L := L) (R := R) a b e) = e := by
  ext
  rfl

/-- Two morphisms in `IsoComma L R` are equal as soon as their left and right component morphisms
are equal. -/
theorem hom_ext {X Y : IsoComma L R} {f g : X ⟶ Y}
    (hl : f.left = g.left) (hr : f.right = g.right) : f = g :=
  MorphismProperty.Comma.Hom.ext hl hr

/-- The left component of the identity morphism on `X : IsoComma L R` is `𝟙 X.left`. -/
theorem id_left (X : IsoComma L R) : (𝟙 X : X ⟶ X).left = 𝟙 X.left :=
  rfl

/-- The right component of the identity morphism on `X : IsoComma L R` is `𝟙 X.right`. -/
theorem id_right (X : IsoComma L R) : (𝟙 X : X ⟶ X).right = 𝟙 X.right :=
  rfl

/-- The left component of a composite `f ≫ g` in `IsoComma L R` is `f.left ≫ g.left`. -/
theorem comp_left {X Y Z : IsoComma L R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).left = f.left ≫ g.left :=
  rfl

/-- The right component of a composite `f ≫ g` in `IsoComma L R` is `f.right ≫ g.right`. -/
theorem comp_right {X Y Z : IsoComma L R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).right = f.right ≫ g.right :=
  rfl

/-- Naturality of the structural morphisms along an arrow of `IsoComma L R`. -/
@[reassoc]
theorem w {X Y : IsoComma L R} (f : X ⟶ Y) :
    L.map f.left ≫ Y.hom = X.hom ≫ R.map f.right :=
  f.w

/-- Naturality of the inverted structural morphisms along an arrow of `IsoComma L R`. -/
@[reassoc]
theorem w_inv {X Y : IsoComma L R} (f : X ⟶ Y) :
    R.map f.right ≫ inv Y.hom = inv X.hom ≫ L.map f.left := by
  rw [← cancel_epi X.hom, ← Category.assoc, ← f.w, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id, IsIso.hom_inv_id_assoc]

/-- Construct a morphism in `IsoComma L R` from component morphisms in `A` and `B` making the
comma square commute. -/
@[expose, simps (attr := grind =) hom]
def homMk {X Y : IsoComma L R} (l : X.left ⟶ Y.left) (r : X.right ⟶ Y.right)
    (w : L.map l ≫ Y.hom = X.hom ≫ R.map r := by cat_disch) : X ⟶ Y where
  left := l
  right := r
  w := w
  prop_hom_left := trivial
  prop_hom_right := trivial

/-- The left component of `IsoComma.homMk l r w` is `l`. -/
@[simp, grind =]
theorem homMk_left {X Y : IsoComma L R} (l : X.left ⟶ Y.left) (r : X.right ⟶ Y.right)
    (w : L.map l ≫ Y.hom = X.hom ≫ R.map r) : (homMk l r w).left = l :=
  rfl

/-- The right component of `IsoComma.homMk l r w` is `r`. -/
@[simp, grind =]
theorem homMk_right {X Y : IsoComma L R} (l : X.left ⟶ Y.left) (r : X.right ⟶ Y.right)
    (w : L.map l ≫ Y.hom = X.hom ≫ R.map r) : (homMk l r w).right = r :=
  rfl

/-- Construct an isomorphism in `IsoComma L R` from component isomorphisms in `A` and `B` whose
forward morphisms commute with the structural isomorphisms. -/
@[expose] def isoMk {X Y : IsoComma L R} (l : X.left ≅ Y.left) (r : X.right ≅ Y.right)
    (w : L.map l.hom ≫ Y.hom = X.hom ≫ R.map r.hom := by cat_disch) : X ≅ Y :=
  MorphismProperty.Comma.isoMk l r w

/-- Definitional unfolding of `IsoComma.isoMk` in terms of `MorphismProperty.Comma.isoMk`. -/
theorem isoMk_def {X Y : IsoComma L R} (l : X.left ≅ Y.left) (r : X.right ≅ Y.right)
    (w : L.map l.hom ≫ Y.hom = X.hom ≫ R.map r.hom) :
    isoMk l r w = MorphismProperty.Comma.isoMk l r w :=
  rfl

/-- The left component of `(IsoComma.isoMk l r w).hom` is `l.hom`. -/
@[simp, grind =]
theorem isoMk_hom_left {X Y : IsoComma L R} (l : X.left ≅ Y.left) (r : X.right ≅ Y.right)
    (w : L.map l.hom ≫ Y.hom = X.hom ≫ R.map r.hom) : (isoMk l r w).hom.left = l.hom :=
  rfl

/-- The right component of `(IsoComma.isoMk l r w).hom` is `r.hom`. -/
@[simp, grind =]
theorem isoMk_hom_right {X Y : IsoComma L R} (l : X.left ≅ Y.left) (r : X.right ≅ Y.right)
    (w : L.map l.hom ≫ Y.hom = X.hom ≫ R.map r.hom) : (isoMk l r w).hom.right = r.hom :=
  rfl

/-- The left component of `(IsoComma.isoMk l r w).inv` is `l.inv`. -/
@[simp, grind =]
theorem isoMk_inv_left {X Y : IsoComma L R} (l : X.left ≅ Y.left) (r : X.right ≅ Y.right)
    (w : L.map l.hom ≫ Y.hom = X.hom ≫ R.map r.hom) : (isoMk l r w).inv.left = l.inv :=
  rfl

/-- The right component of `(IsoComma.isoMk l r w).inv` is `r.inv`. -/
@[simp, grind =]
theorem isoMk_inv_right {X Y : IsoComma L R} (l : X.left ≅ Y.left) (r : X.right ≅ Y.right)
    (w : L.map l.hom ≫ Y.hom = X.hom ≫ R.map r.hom) : (isoMk l r w).inv.right = r.inv :=
  rfl

variable (L R) in
/-- The canonical natural isomorphism `fst L R ⋙ L ≅ snd L R ⋙ R` whose component at `X` is the
structural isomorphism `X.homIso`. -/
@[expose, simps! (attr := grind =) hom_app inv_app]
noncomputable def natIso : fst L R ⋙ L ≅ snd L R ⋙ R :=
  NatIso.ofComponents homIso fun f ↦ f.w

/-- Definitional unfolding of `IsoComma.natIso L R` via `NatIso.ofComponents`. -/
theorem natIso_def (L : A ⥤ T) (R : B ⥤ T) :
    natIso L R =
      NatIso.ofComponents (F := fst L R ⋙ L) (G := snd L R ⋙ R) homIso fun f ↦ f.w :=
  rfl

/-- The component isomorphism of `IsoComma.natIso L R` at `X` is `IsoComma.homIso X`. -/
@[simp, grind =]
theorem natIso_app (L : A ⥤ T) (R : B ⥤ T) (X : IsoComma L R) :
    (natIso L R).app X = homIso X := by
  ext
  rfl

/-! ### Groupoid inheritance, symmetry equivalence, and comparison with `Comma L R` -/

/-- The left component of an isomorphism in `IsoComma L R` is an isomorphism in `A`. -/
scoped instance isIso_left {X Y : IsoComma L R} (f : X ⟶ Y) [IsIso f] : IsIso f.left :=
  (fst L R).map_isIso f

/-- The right component of an isomorphism in `IsoComma L R` is an isomorphism in `B`. -/
scoped instance isIso_right {X Y : IsoComma L R} (f : X ⟶ Y) [IsIso f] : IsIso f.right :=
  (snd L R).map_isIso f

/-- A morphism in `IsoComma L R` whose left and right components are isomorphisms is an
isomorphism. -/
theorem isIso_of_isIso_left_of_isIso_right {X Y : IsoComma L R} (f : X ⟶ Y)
    [IsIso f.left] [IsIso f.right] : IsIso f :=
  (isoMk (asIso f.left) (asIso f.right) f.w).isIso_hom

/-- A morphism in `IsoComma L R` is an isomorphism if and only if both its left and right
components are isomorphisms. -/
theorem isIso_iff_isIso_left_and_isIso_right {X Y : IsoComma L R} (f : X ⟶ Y) :
    IsIso f ↔ IsIso f.left ∧ IsIso f.right :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun h ↦ by
    have := h.1
    have := h.2
    exact isIso_of_isIso_left_of_isIso_right f⟩

/-- The iso-comma category of functors out of groupoids `A` and `B` into an arbitrary category `T`
is a groupoid. -/
scoped instance isGroupoid [IsGroupoid A] [IsGroupoid B] : IsGroupoid (IsoComma L R) :=
  isGroupoid_of_reflects_iso (forget L R)

variable (L R) in
/-- The symmetry functor `IsoComma L R ⥤ IsoComma R L` swapping the left and right objects and
inverting the structural isomorphism `L.obj X.left ≅ R.obj X.right` to
`R.obj X.right ≅ L.obj X.left`. -/
@[expose] noncomputable def flipFunctor : IsoComma L R ⥤ IsoComma R L where
  obj X := mk X.right X.left (homIso X).symm
  map f := homMk f.right f.left (w_inv f)

/-- The left object of `(IsoComma.flipFunctor L R).obj X` is `X.right`. -/
@[simp, grind =]
theorem flipFunctor_obj_left (L : A ⥤ T) (R : B ⥤ T) (X : IsoComma L R) :
    ((flipFunctor L R).obj X).left = X.right :=
  rfl

/-- The right object of `(IsoComma.flipFunctor L R).obj X` is `X.left`. -/
@[simp, grind =]
theorem flipFunctor_obj_right (L : A ⥤ T) (R : B ⥤ T) (X : IsoComma L R) :
    ((flipFunctor L R).obj X).right = X.left :=
  rfl

/-- The structural morphism of `(IsoComma.flipFunctor L R).obj X` is `inv X.hom`. -/
@[simp, grind =]
theorem flipFunctor_obj_hom (L : A ⥤ T) (R : B ⥤ T) (X : IsoComma L R) :
    ((flipFunctor L R).obj X).hom = inv X.hom :=
  rfl

/-- The left component of `(IsoComma.flipFunctor L R).map f` is `f.right`. -/
@[simp, grind =]
theorem flipFunctor_map_left (L : A ⥤ T) (R : B ⥤ T) {X Y : IsoComma L R} (f : X ⟶ Y) :
    ((flipFunctor L R).map f).left = f.right :=
  rfl

/-- The right component of `(IsoComma.flipFunctor L R).map f` is `f.left`. -/
@[simp, grind =]
theorem flipFunctor_map_right (L : A ⥤ T) (R : B ⥤ T) {X Y : IsoComma L R} (f : X ⟶ Y) :
    ((flipFunctor L R).map f).right = f.left :=
  rfl

/-- Postcomposing `IsoComma.flipFunctor L R` with `IsoComma.fst R L` yields `IsoComma.snd L R`. -/
@[simp, grind =]
theorem flipFunctor_comp_fst (L : A ⥤ T) (R : B ⥤ T) :
    flipFunctor L R ⋙ fst R L = snd L R :=
  rfl

/-- Postcomposing `IsoComma.flipFunctor L R` with `IsoComma.snd R L` yields `IsoComma.fst L R`. -/
@[simp, grind =]
theorem flipFunctor_comp_snd (L : A ⥤ T) (R : B ⥤ T) :
    flipFunctor L R ⋙ snd R L = fst L R :=
  rfl

variable (L R) in
/-- The canonical symmetry equivalence `IsoComma L R ≌ IsoComma R L` inverting structural
isomorphisms. -/
@[expose, simps! (attr := grind =) functor inverse]
noncomputable def flipEquivalence : IsoComma L R ≌ IsoComma R L where
  functor := flipFunctor L R
  inverse := flipFunctor R L
  unitIso := NatIso.ofComponents
    (fun X ↦ isoMk (X := X) (Y := (flipFunctor R L).obj ((flipFunctor L R).obj X))
      (Iso.refl X.left) (Iso.refl X.right)
      (by simp [IsIso.inv_inv (f := X.hom)]))
    (fun f ↦ hom_ext ((Category.comp_id f.left).trans (Category.id_comp f.left).symm)
      ((Category.comp_id f.right).trans (Category.id_comp f.right).symm))
  counitIso := NatIso.ofComponents
    (fun Y ↦ isoMk (X := (flipFunctor L R).obj ((flipFunctor R L).obj Y)) (Y := Y)
      (Iso.refl Y.left) (Iso.refl Y.right)
      (by simp [IsIso.inv_inv (f := Y.hom)]))
    (fun g ↦ hom_ext ((Category.comp_id g.left).trans (Category.id_comp g.left).symm)
      ((Category.comp_id g.right).trans (Category.id_comp g.right).symm))
  functor_unitIso_comp X := hom_ext (Category.comp_id (𝟙 X.right)) (Category.comp_id (𝟙 X.left))

/-- The left component of `(IsoComma.flipEquivalence L R).unitIso.hom.app X` is `𝟙 X.left`. -/
@[simp, grind =]
theorem flipEquivalence_unitIso_hom_app_left (L : A ⥤ T) (R : B ⥤ T) (X : IsoComma L R) :
    ((flipEquivalence L R).unitIso.hom.app X).left = 𝟙 X.left :=
  rfl

/-- The right component of `(IsoComma.flipEquivalence L R).unitIso.hom.app X` is `𝟙 X.right`. -/
@[simp, grind =]
theorem flipEquivalence_unitIso_hom_app_right (L : A ⥤ T) (R : B ⥤ T) (X : IsoComma L R) :
    ((flipEquivalence L R).unitIso.hom.app X).right = 𝟙 X.right :=
  rfl

/-- The left component of `(IsoComma.flipEquivalence L R).unitIso.inv.app X` is `𝟙 X.left`. -/
@[simp, grind =]
theorem flipEquivalence_unitIso_inv_app_left (L : A ⥤ T) (R : B ⥤ T) (X : IsoComma L R) :
    ((flipEquivalence L R).unitIso.inv.app X).left = 𝟙 X.left :=
  rfl

/-- The right component of `(IsoComma.flipEquivalence L R).unitIso.inv.app X` is `𝟙 X.right`. -/
@[simp, grind =]
theorem flipEquivalence_unitIso_inv_app_right (L : A ⥤ T) (R : B ⥤ T) (X : IsoComma L R) :
    ((flipEquivalence L R).unitIso.inv.app X).right = 𝟙 X.right :=
  rfl

/-- The left component of `(IsoComma.flipEquivalence L R).counitIso.hom.app Y` is `𝟙 Y.left`. -/
@[simp, grind =]
theorem flipEquivalence_counitIso_hom_app_left (L : A ⥤ T) (R : B ⥤ T) (Y : IsoComma R L) :
    ((flipEquivalence L R).counitIso.hom.app Y).left = 𝟙 Y.left :=
  rfl

/-- The right component of `(IsoComma.flipEquivalence L R).counitIso.hom.app Y` is `𝟙 Y.right`. -/
@[simp, grind =]
theorem flipEquivalence_counitIso_hom_app_right (L : A ⥤ T) (R : B ⥤ T) (Y : IsoComma R L) :
    ((flipEquivalence L R).counitIso.hom.app Y).right = 𝟙 Y.right :=
  rfl

/-- The left component of `(IsoComma.flipEquivalence L R).counitIso.inv.app Y` is `𝟙 Y.left`. -/
@[simp, grind =]
theorem flipEquivalence_counitIso_inv_app_left (L : A ⥤ T) (R : B ⥤ T) (Y : IsoComma R L) :
    ((flipEquivalence L R).counitIso.inv.app Y).left = 𝟙 Y.left :=
  rfl

/-- The right component of `(IsoComma.flipEquivalence L R).counitIso.inv.app Y` is `𝟙 Y.right`. -/
@[simp, grind =]
theorem flipEquivalence_counitIso_inv_app_right (L : A ⥤ T) (R : B ⥤ T) (Y : IsoComma R L) :
    ((flipEquivalence L R).counitIso.inv.app Y).right = 𝟙 Y.right :=
  rfl

/-- The symmetry functor `IsoComma.flipFunctor L R` is an equivalence of categories. -/
instance isEquivalence_flipFunctor (L : A ⥤ T) (R : B ⥤ T) :
    (flipFunctor L R).IsEquivalence :=
  (flipEquivalence L R).isEquivalence_functor

variable (L R) in
/-- When the common target `T` is a groupoid, every object of `Comma L R` has an invertible
structure morphism and therefore lifts canonically to `IsoComma L R`. -/
@[expose, simps (attr := grind =) obj_toComma map_hom]
def fromCommaOfIsGroupoid [IsGroupoid T] : Comma L R ⥤ IsoComma L R where
  obj Y := ⟨Y, inferInstance⟩
  map f := ⟨f, trivial, trivial⟩

/-- The left object of `(IsoComma.fromCommaOfIsGroupoid L R).obj Y` is `Y.left`. -/
@[simp, grind =]
theorem fromCommaOfIsGroupoid_obj_left [IsGroupoid T] (L : A ⥤ T) (R : B ⥤ T) (Y : Comma L R) :
    ((fromCommaOfIsGroupoid L R).obj Y).left = Y.left :=
  rfl

/-- The right object of `(IsoComma.fromCommaOfIsGroupoid L R).obj Y` is `Y.right`. -/
@[simp, grind =]
theorem fromCommaOfIsGroupoid_obj_right [IsGroupoid T] (L : A ⥤ T) (R : B ⥤ T) (Y : Comma L R) :
    ((fromCommaOfIsGroupoid L R).obj Y).right = Y.right :=
  rfl

/-- The structural morphism of `(IsoComma.fromCommaOfIsGroupoid L R).obj Y` is `Y.hom`. -/
@[simp, grind =]
theorem fromCommaOfIsGroupoid_obj_hom [IsGroupoid T] (L : A ⥤ T) (R : B ⥤ T) (Y : Comma L R) :
    ((fromCommaOfIsGroupoid L R).obj Y).hom = Y.hom :=
  rfl

/-- The left component of `(IsoComma.fromCommaOfIsGroupoid L R).map f` is `f.left`. -/
@[simp, grind =]
theorem fromCommaOfIsGroupoid_map_left [IsGroupoid T] (L : A ⥤ T) (R : B ⥤ T)
    {X Y : Comma L R} (f : X ⟶ Y) :
    ((fromCommaOfIsGroupoid L R).map f).left = f.left :=
  rfl

/-- The right component of `(IsoComma.fromCommaOfIsGroupoid L R).map f` is `f.right`. -/
@[simp, grind =]
theorem fromCommaOfIsGroupoid_map_right [IsGroupoid T] (L : A ⥤ T) (R : B ⥤ T)
    {X Y : Comma L R} (f : X ⟶ Y) :
    ((fromCommaOfIsGroupoid L R).map f).right = f.right :=
  rfl

variable (L R) in
/-- When the common target `T` is a groupoid, the forgetful functor `IsoComma.forget L R` is part
of an explicit equivalence of categories `IsoComma L R ≌ Comma L R`. -/
@[expose, simps! (attr := grind =) functor inverse]
def forgetEquivalenceOfIsGroupoid [IsGroupoid T] : IsoComma L R ≌ Comma L R where
  functor := forget L R
  inverse := fromCommaOfIsGroupoid L R
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := (Category.comp_id _).trans ((forget L R).map_id X)

/-- When `T` is a groupoid, `IsoComma.forget L R : IsoComma L R ⥤ Comma L R` is an equivalence of
categories. -/
scoped instance isEquivalence_forget_of_isGroupoid [IsGroupoid T] (L : A ⥤ T) (R : B ⥤ T) :
    (forget L R).IsEquivalence :=
  (forgetEquivalenceOfIsGroupoid L R).isEquivalence_functor

end Basic

end IsoComma

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section FinTwoWitness

namespace IsoComma

/-- On `Fin 2` as a preorder category, `(0, 0, id)` and `(1, 1, id)` are distinct objects of
`IsoComma (𝟭 (Fin 2)) (𝟭 (Fin 2))`. -/
theorem mk_zero_ne_mk_one_fin_two :
    (mk (L := 𝟭 (Fin 2)) (R := 𝟭 (Fin 2)) 0 0 (Iso.refl _) :
      IsoComma (𝟭 (Fin 2)) (𝟭 (Fin 2))) ≠
      mk (L := 𝟭 (Fin 2)) (R := 𝟭 (Fin 2)) 1 1 (Iso.refl _) := by
  intro h
  have h01 : (0 : Fin 2) = 1 := congrArg (fun X ↦ X.left) h
  omega

/-- The iso-comma category `IsoComma (𝟭 (Fin 2)) (𝟭 (Fin 2))` is nontrivial. -/
scoped instance instNontrivialFinTwo : Nontrivial (IsoComma (𝟭 (Fin 2)) (𝟭 (Fin 2))) :=
  ⟨⟨mk 0 0 (Iso.refl _), mk 1 1 (Iso.refl _), mk_zero_ne_mk_one_fin_two⟩⟩

/-- In the preorder category `Fin 2`, the non-invertible arrow object
`(0, 1, homOfLE (Nat.zero_le 1))` of `Comma (𝟭 (Fin 2)) (𝟭 (Fin 2))` is not in the essential image
of `IsoComma.forget (𝟭 (Fin 2)) (𝟭 (Fin 2))`. -/
theorem not_essImage_forget_homOfLE_zero_one_fin_two :
    ¬ (forget (𝟭 (Fin 2)) (𝟭 (Fin 2))).essImage
        ⟨(0 : Fin 2), (1 : Fin 2), homOfLE (Nat.zero_le 1)⟩ := by
  rintro ⟨Y, ⟨e⟩⟩
  have h1 : (1 : Fin 2) ≤ Y.right := leOfHom e.inv.right
  have h2 : Y.right ≤ Y.left := leOfHom (inv Y.hom)
  have h3 : Y.left ≤ (0 : Fin 2) := leOfHom e.hom.left
  exact absurd ((h1.trans h2).trans h3) (by decide)

/-- Without `[IsGroupoid T]`, `IsoComma.forget (𝟭 (Fin 2)) (𝟭 (Fin 2))` is not essentially
surjective. -/
theorem not_essSurj_forget_fin_two :
    ¬ (forget (𝟭 (Fin 2)) (𝟭 (Fin 2))).EssSurj := fun h ↦
  not_essImage_forget_homOfLE_zero_one_fin_two
    (h.mem_essImage ⟨(0 : Fin 2), (1 : Fin 2), homOfLE (Nat.zero_le 1)⟩)

/-- Without `[IsGroupoid T]`, `IsoComma.forget (𝟭 (Fin 2)) (𝟭 (Fin 2))` is not an equivalence of
categories. -/
theorem not_isEquivalence_forget_fin_two :
    ¬ (forget (𝟭 (Fin 2)) (𝟭 (Fin 2))).IsEquivalence := fun _ ↦
  not_essSurj_forget_fin_two inferInstance

end IsoComma

end FinTwoWitness

/-! ### Preservation and creation of limits and colimits in `Comma` and `IsoComma` -/

namespace Comma

section Limits

variable {J : Type w} [Category.{w'} J]
  {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T] {L : A ⥤ T} {R : B ⥤ T}

/-- If `F ⋙ fst L R` and `F ⋙ snd L R` have limits and `R` preserves the limit of `F ⋙ snd L R`,
then `Comma.fst L R` preserves the limit of `F`. -/
scoped instance preservesLimit_fst (F : J ⥤ Comma L R)
    [HasLimit (F ⋙ _root_.CategoryTheory.Comma.fst L R)]
    [HasLimit (F ⋙ _root_.CategoryTheory.Comma.snd L R)]
    [PreservesLimit (F ⋙ _root_.CategoryTheory.Comma.snd L R) R] :
    PreservesLimit F (_root_.CategoryTheory.Comma.fst L R) :=
  preservesLimit_of_preserves_limit_cone
    (_root_.CategoryTheory.Comma.coneOfPreservesIsLimit F (limit.isLimit _) (limit.isLimit _))
    (limit.isLimit _)

/-- If `F ⋙ fst L R` and `F ⋙ snd L R` have limits and `R` preserves the limit of `F ⋙ snd L R`,
then `Comma.snd L R` preserves the limit of `F`. -/
scoped instance preservesLimit_snd (F : J ⥤ Comma L R)
    [HasLimit (F ⋙ _root_.CategoryTheory.Comma.fst L R)]
    [HasLimit (F ⋙ _root_.CategoryTheory.Comma.snd L R)]
    [PreservesLimit (F ⋙ _root_.CategoryTheory.Comma.snd L R) R] :
    PreservesLimit F (_root_.CategoryTheory.Comma.snd L R) :=
  preservesLimit_of_preserves_limit_cone
    (_root_.CategoryTheory.Comma.coneOfPreservesIsLimit F (limit.isLimit _) (limit.isLimit _))
    (limit.isLimit _)

/-- Dual to `Comma.preservesColimitsOfShape_fst`: if `A` and `B` have limits of shape `J` and `R`
preserves them, then `Comma.fst L R` preserves limits of shape `J`. -/
scoped instance preservesLimitsOfShape_fst [HasLimitsOfShape J A] [HasLimitsOfShape J B]
    [PreservesLimitsOfShape J R] :
    PreservesLimitsOfShape J (_root_.CategoryTheory.Comma.fst L R) where

/-- Dual to `Comma.preservesColimitsOfShape_snd`: if `A` and `B` have limits of shape `J` and `R`
preserves them, then `Comma.snd L R` preserves limits of shape `J`. -/
scoped instance preservesLimitsOfShape_snd [HasLimitsOfShape J A] [HasLimitsOfShape J B]
    [PreservesLimitsOfShape J R] :
    PreservesLimitsOfShape J (_root_.CategoryTheory.Comma.snd L R) where

/-- When `A` and `B` have limits of shape `J` and both `L` and `R` preserve limits of shape `J`,
the object property `(MorphismProperty.isomorphisms T).commaObj L R` of objects in `Comma L R`
with invertible structural morphism is closed under limits of shape `J`. -/
scoped instance isClosedUnderLimitsOfShape_isomorphisms_commaObj
    [HasLimitsOfShape J A] [HasLimitsOfShape J B]
    [PreservesLimitsOfShape J L] [PreservesLimitsOfShape J R] :
    ((MorphismProperty.isomorphisms T).commaObj L R).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le Y := by
    rintro ⟨d⟩
    let c₁ : Cone (d.diag ⋙ (_root_.CategoryTheory.Comma.fst L R ⋙ L)) :=
      (_root_.CategoryTheory.Comma.fst L R ⋙ L).mapCone d.cone
    let c₂ : Cone (d.diag ⋙ (_root_.CategoryTheory.Comma.snd L R ⋙ R)) :=
      (_root_.CategoryTheory.Comma.snd L R ⋙ R).mapCone d.cone
    let hc₁ : IsLimit c₁ := isLimitOfPreserves (_root_.CategoryTheory.Comma.fst L R ⋙ L) d.isLimit
    let hc₂ : IsLimit c₂ := isLimitOfPreserves (_root_.CategoryTheory.Comma.snd L R ⋙ R) d.isLimit
    let α :
        d.diag ⋙ (_root_.CategoryTheory.Comma.fst L R ⋙ L) ⟶
          d.diag ⋙ (_root_.CategoryTheory.Comma.snd L R ⋙ R) :=
      Functor.whiskerLeft d.diag (_root_.CategoryTheory.Comma.natTrans L R)
    have hα : ∀ j, IsIso (α.app j) := fun j ↦ d.prop_diag_obj j
    have : IsIso α := NatIso.isIso_of_isIso_app α
    let hc₁' : IsLimit ((Cone.postcompose (asIso α).hom).obj c₁) :=
      (IsLimit.postcomposeHomEquiv (asIso α) c₁).symm hc₁
    have heq : Y.hom = (hc₁'.conePointUniqueUpToIso hc₂).hom :=
      hc₂.hom_ext fun j ↦ by
        rw [hc₁'.conePointUniqueUpToIso_hom_comp hc₂ j]
        simp [c₁, c₂, α]
    rw [MorphismProperty.commaObj_iff, MorphismProperty.isomorphisms.iff, heq]
    infer_instance

/-- When `A` and `B` have colimits of shape `J` and both `L` and `R` preserve colimits of shape
`J`, the object property `(MorphismProperty.isomorphisms T).commaObj L R` of objects in `Comma L R`
with invertible structural morphism is closed under colimits of shape `J`. -/
scoped instance isClosedUnderColimitsOfShape_isomorphisms_commaObj
    [HasColimitsOfShape J A] [HasColimitsOfShape J B]
    [PreservesColimitsOfShape J L] [PreservesColimitsOfShape J R] :
    ((MorphismProperty.isomorphisms T).commaObj L R).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le Y := by
    rintro ⟨d⟩
    let c₁ : Cocone (d.diag ⋙ (_root_.CategoryTheory.Comma.fst L R ⋙ L)) :=
      (_root_.CategoryTheory.Comma.fst L R ⋙ L).mapCocone d.cocone
    let c₂ : Cocone (d.diag ⋙ (_root_.CategoryTheory.Comma.snd L R ⋙ R)) :=
      (_root_.CategoryTheory.Comma.snd L R ⋙ R).mapCocone d.cocone
    let hc₁ : IsColimit c₁ :=
      isColimitOfPreserves (_root_.CategoryTheory.Comma.fst L R ⋙ L) d.isColimit
    let hc₂ : IsColimit c₂ :=
      isColimitOfPreserves (_root_.CategoryTheory.Comma.snd L R ⋙ R) d.isColimit
    let α :
        d.diag ⋙ (_root_.CategoryTheory.Comma.fst L R ⋙ L) ⟶
          d.diag ⋙ (_root_.CategoryTheory.Comma.snd L R ⋙ R) :=
      Functor.whiskerLeft d.diag (_root_.CategoryTheory.Comma.natTrans L R)
    have hα : ∀ j, IsIso (α.app j) := fun j ↦ d.prop_diag_obj j
    have : IsIso α := NatIso.isIso_of_isIso_app α
    let hc₂' : IsColimit ((Cocone.precompose (asIso α).hom).obj c₂) :=
      (IsColimit.precomposeHomEquiv (asIso α) c₂).symm hc₂
    have heq : Y.hom = (hc₁.coconePointUniqueUpToIso hc₂').hom :=
      hc₁.hom_ext fun j ↦ by
        rw [hc₁.comp_coconePointUniqueUpToIso_hom hc₂' j]
        simp [c₁, c₂, α]
    rw [MorphismProperty.commaObj_iff, MorphismProperty.isomorphisms.iff, heq]
    infer_instance

end Limits

end Comma

namespace IsoComma

section Limits

open scoped Comma

variable {J : Type w} [Category.{w'} J]
  {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T] {L : A ⥤ T} {R : B ⥤ T}

/-- When `A` and `B` have limits of shape `J` and both `L` and `R` preserve limits of shape `J`,
the iso-comma category `IsoComma L R` has limits of shape `J`. -/
scoped instance hasLimitsOfShape [HasLimitsOfShape J A] [HasLimitsOfShape J B]
    [PreservesLimitsOfShape J L] [PreservesLimitsOfShape J R] :
    HasLimitsOfShape J (IsoComma L R) :=
  MorphismProperty.Comma.hasLimitsOfShape_of_closedUnderLimitsOfShape
    (MorphismProperty.isomorphisms T)

/-- When `A` and `B` have limits of shape `J` and both `L` and `R` preserve limits of shape `J`,
the forgetful functor `IsoComma.forget L R : IsoComma L R ⥤ Comma L R` creates limits of shape
`J`. -/
noncomputable scoped instance createsLimitsOfShapeForget
    [HasLimitsOfShape J A] [HasLimitsOfShape J B]
    [PreservesLimitsOfShape J L] [PreservesLimitsOfShape J R] :
    CreatesLimitsOfShape J (forget L R) :=
  MorphismProperty.Comma.forgetCreatesLimitsOfShapeOfClosed (MorphismProperty.isomorphisms T)

/-- When `A` and `B` have limits of shape `J` and both `L` and `R` preserve limits of shape `J`,
`IsoComma.fst L R` preserves limits of shape `J`. -/
instance preservesLimitsOfShape_fst [HasLimitsOfShape J A] [HasLimitsOfShape J B]
    [PreservesLimitsOfShape J L] [PreservesLimitsOfShape J R] :
    PreservesLimitsOfShape J (fst L R) := by
  rw [← forget_comp_fst L R]
  infer_instance

/-- When `A` and `B` have limits of shape `J` and both `L` and `R` preserve limits of shape `J`,
`IsoComma.snd L R` preserves limits of shape `J`. -/
instance preservesLimitsOfShape_snd [HasLimitsOfShape J A] [HasLimitsOfShape J B]
    [PreservesLimitsOfShape J L] [PreservesLimitsOfShape J R] :
    PreservesLimitsOfShape J (snd L R) := by
  rw [← forget_comp_snd L R]
  infer_instance

/-- When `A` and `B` have colimits of shape `J` and both `L` and `R` preserve colimits of shape
`J`, the iso-comma category `IsoComma L R` has colimits of shape `J`. -/
scoped instance hasColimitsOfShape [HasColimitsOfShape J A] [HasColimitsOfShape J B]
    [PreservesColimitsOfShape J L] [PreservesColimitsOfShape J R] :
    HasColimitsOfShape J (IsoComma L R) :=
  MorphismProperty.Comma.hasColimitsOfShape_of_closedUnderColimitsOfShape
    (MorphismProperty.isomorphisms T)

/-- When `A` and `B` have colimits of shape `J` and both `L` and `R` preserve colimits of shape
`J`, the forgetful functor `IsoComma.forget L R : IsoComma L R ⥤ Comma L R` creates colimits of
shape `J`. -/
noncomputable scoped instance createsColimitsOfShapeForget
    [HasColimitsOfShape J A] [HasColimitsOfShape J B]
    [PreservesColimitsOfShape J L] [PreservesColimitsOfShape J R] :
    CreatesColimitsOfShape J (forget L R) :=
  MorphismProperty.Comma.forgetCreatesColimitsOfShapeOfClosed (MorphismProperty.isomorphisms T) J

/-- When `A` and `B` have colimits of shape `J` and both `L` and `R` preserve colimits of shape
`J`, `IsoComma.fst L R` preserves colimits of shape `J`. -/
instance preservesColimitsOfShape_fst [HasColimitsOfShape J A] [HasColimitsOfShape J B]
    [PreservesColimitsOfShape J L] [PreservesColimitsOfShape J R] :
    PreservesColimitsOfShape J (fst L R) := by
  rw [← forget_comp_fst L R]
  infer_instance

/-- When `A` and `B` have colimits of shape `J` and both `L` and `R` preserve colimits of shape
`J`, `IsoComma.snd L R` preserves colimits of shape `J`. -/
instance preservesColimitsOfShape_snd [HasColimitsOfShape J A] [HasColimitsOfShape J B]
    [PreservesColimitsOfShape J L] [PreservesColimitsOfShape J R] :
    PreservesColimitsOfShape J (snd L R) := by
  rw [← forget_comp_snd L R]
  infer_instance

end Limits

end IsoComma

end PaperLib.CategoryTheory
