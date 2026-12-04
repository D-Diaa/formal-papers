module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Cancellative Categories, Principal Morphism Ideals, Atoms, and Equidivisibility

This module develops the foundational categorical algebra underlying higher-rank graphs
($k$-graphs) and Kumjian–Pask / Spielberg / Lawson category factorizations:

1. **Left, right, and two-sided cancellative categories**: `IsLeftCancellativeCategory`,
   `IsRightCancellativeCategory`, and `IsCancellativeCategory`, their characterizations via
   monomorphisms and epimorphisms, opposite-category duality, and permanence under groupoids,
   binary Cartesian products, faithful functors, wide subcategories, and single-object monoid
   categories.
2. **Principal morphism ideals, isomorphism orbits, and Green's relations**: principal right,
   left, and two-sided ideals (`principalRightIdeal`, `principalLeftIdeal`,
   `principalTwoSidedIdeal`) and right, left, and two-sided isomorphism orbits (`rightIsoOrbit`,
   `leftIsoOrbit`, `twoSidedIsoOrbit`) as `MorphismProperty C` classes, together with membership,
   inclusion, and orbit-equality characterizations and Green's equivalence relations `GreenR`,
   `GreenL`, and `GreenJ` (with setoids on `Arrow C`).
3. **Maximal principal right ideals, atoms, typed morphism chains, transversals, and
   equidivisibility**: maximal principal right ideals (`IsMaximalPrincipalRightIdeal`),
   categorical atoms (`IsAtom`, `atoms`), typed morphism chains in `Quiver.Path` with edge
   predicates (`MorphismProperty.AllEdges`), prefix-suffix length splittings, multiplicative
   closure via paths, existence of maximal right ideal transversals
   (`IsMaximalRightIdealTransversal`, `exists_isMaximalRightIdealTransversal`), equidivisible
   categories (`IsEquidivisibleCategory`), and nontrivial benchmarks on
   `SingleObj (Multiplicative ℕ)` and its Cartesian square.

## Composition convention

Following standard algebraic and higher-rank-graph literature (Lallement, Lawson, Kumjian–Pask),
functional composition $a \circ b$ of morphisms $a : Y \longrightarrow Z$ and
$b : X \longrightarrow Y$ corresponds to Mathlib's diagrammatical composition `b ≫ a : X ⟶ Z`
with domain `X` and range/codomain `Z` (matching `CategoryTheory.SingleObj`, where
`b ≫ a = a * b`). Accordingly:
- left cancellation ($a \circ x = a \circ y \implies x = y$) is `x ≫ a = y ≫ a → x = y`
  (`Mono a`);
- right cancellation ($x \circ b = y \circ b \implies x = y$) is `b ≫ x = b ≫ y → x = y`
  (`Epi b`);
- the principal right ideal $a\mathcal{C} = \{a \circ x \mid \mathbf{r}(x) = \mathbf{d}(a)\}$ is
  `{x ≫ a | x}` (`principalRightIdeal a`), and the principal left ideal
  $\mathcal{C}a = \{x \circ a \mid \mathbf{d}(x) = \mathbf{r}(a)\}$ is `{a ≫ x | x}`
  (`principalLeftIdeal a`).

## Main declarations

- `PaperLib.CategoryTheory.IsLeftCancellativeCategory`,
  `PaperLib.CategoryTheory.IsRightCancellativeCategory`,
  `PaperLib.CategoryTheory.IsCancellativeCategory`,
  `PaperLib.CategoryTheory.isLeftCancellativeCategory_iff_forall_mono`,
  `PaperLib.CategoryTheory.isRightCancellativeCategory_iff_forall_epi`,
  `PaperLib.CategoryTheory.isLeftCancellativeCategory_prod_iff`,
  `PaperLib.CategoryTheory.isRightCancellativeCategory_prod_iff`,
  `PaperLib.CategoryTheory.isCancellativeCategory_prod_iff`: left, right, and two-sided
  cancellative categories and their `Mono`/`Epi`, opposite, groupoid, product, and
  `WideSubcategory` permanence.
- `PaperLib.CategoryTheory.principalRightIdeal`, `PaperLib.CategoryTheory.principalLeftIdeal`,
  `PaperLib.CategoryTheory.principalTwoSidedIdeal`, `PaperLib.CategoryTheory.rightIsoOrbit`,
  `PaperLib.CategoryTheory.leftIsoOrbit`, `PaperLib.CategoryTheory.twoSidedIsoOrbit`,
  `PaperLib.CategoryTheory.GreenR`, `PaperLib.CategoryTheory.GreenL`,
  `PaperLib.CategoryTheory.GreenJ`,
  `PaperLib.CategoryTheory.IsLeftCancellativeCategory.greenR_iff_rightIsoOrbit_eq`,
  `PaperLib.CategoryTheory.IsRightCancellativeCategory.greenL_iff_leftIsoOrbit_eq`,
  `PaperLib.CategoryTheory.greenRSetoid`, `PaperLib.CategoryTheory.greenLSetoid`,
  `PaperLib.CategoryTheory.greenJSetoid`: principal ideals, isomorphism orbits, Green's
  equivalence relations, and cancellative orbit characterizations.
- `PaperLib.CategoryTheory.IsMaximalPrincipalRightIdeal`, `PaperLib.CategoryTheory.IsAtom`,
  `PaperLib.CategoryTheory.atoms`, `PaperLib.CategoryTheory.MorphismProperty.AllEdges`,
  `PaperLib.CategoryTheory.MorphismProperty.AllEdges.exists_split_of_length_eq_add`,
  `PaperLib.CategoryTheory.MorphismProperty.multiplicativeClosure_iff_exists_path`: maximal
  principal right ideals, atoms, and typed morphism-chain splittings.
- `PaperLib.CategoryTheory.IsMaximalRightIdealTransversal`,
  `PaperLib.CategoryTheory.isMaximalRightIdealTransversal_iff`,
  `PaperLib.CategoryTheory.exists_isMaximalRightIdealTransversal`,
  `PaperLib.CategoryTheory.IsEquidivisibleCategory`: maximal principal right ideal transversals and
  equidivisible categories.
- `PaperLib.CategoryTheory.nontrivial_end_singleObj_multiplicative_nat`,
  `PaperLib.CategoryTheory.instIsEquidivisibleCategorySingleObjMultiplicativeNat`,
  `PaperLib.CategoryTheory.singleObj_multiplicative_nat_isAtom_iff`,
  `PaperLib.CategoryTheory.not_isEquidivisibleCategory_prod_singleObj_multiplicative_nat`: concrete
  nontrivial positive and negative benchmarks on `SingleObj (Multiplicative ℕ)`.

## References

* M. V. Lawson, *Inverse Semigroups*, World Scientific, 1998,
  DOI 10.1142/3645, ISBN 9789810233167.
* J. Spielberg, *Groupoids and C*-algebras for categories of paths*,
  Trans. Amer. Math. Soc. 366 (2014), 5771–5819,
  DOI 10.1090/s0002-9947-2014-06008-x.
* A. Kumjian and D. Pask, *Higher rank graph C*-algebras*,
  New York J. Math. 6 (2000), 1–20.
-/

public section

universe v v' u u'

open _root_.CategoryTheory Opposite
open Quiver (Path)

namespace PaperLib.CategoryTheory

/-! ### 1. Left, right, and two-sided cancellative categories -/

section Cancellation

/-- A category `C` is *left cancellative* (in functional composition order $a \circ x = a \circ y
\implies x = y$) if post-composition in diagrammatical order cancels: `x ≫ a = y ≫ a → x = y`,
equivalently every morphism in `C` is a monomorphism. -/
class IsLeftCancellativeCategory (C : Type u) [Category.{v} C] : Prop where
  /-- Post-composition in diagrammatical order (`a ∘ -` in functional order) is injective. -/
  left_cancel : ∀ ⦃X Y Z : C⦄ (a : Y ⟶ Z) (x y : X ⟶ Y), x ≫ a = y ≫ a → x = y
/-- A category `C` is *right cancellative* (in functional composition order $x \circ b = y \circ b
\implies x = y$) if pre-composition in diagrammatical order cancels: `b ≫ x = b ≫ y → x = y`,
equivalently every morphism in `C` is an epimorphism. -/
class IsRightCancellativeCategory (C : Type u) [Category.{v} C] : Prop where
  /-- Pre-composition in diagrammatical order (`- ∘ b` in functional order) is injective. -/
  right_cancel : ∀ ⦃X Y Z : C⦄ (x y : Y ⟶ Z) (b : X ⟶ Y), b ≫ x = b ≫ y → x = y
/-- A category `C` is *cancellative* if it is both left cancellative and right cancellative. -/
class IsCancellativeCategory (C : Type u) [Category.{v} C] : Prop
    extends IsLeftCancellativeCategory C, IsRightCancellativeCategory C
/-- Combining left and right cancellation yields a cancellative category. -/
@[expose] instance instIsCancellativeCategoryOfLeftOfRight (C : Type u) [Category.{v} C]
    [IsLeftCancellativeCategory C] [IsRightCancellativeCategory C] :
    IsCancellativeCategory C where

section BasicAPI

variable {C : Type u} [Category.{v} C]
/-- Every morphism in a left-cancellative category is a monomorphism. -/
@[expose] scoped instance (priority := 100) instMonoOfIsLeftCancellativeCategory
    [IsLeftCancellativeCategory C] {X Y : C} (f : X ⟶ Y) : Mono f where
  right_cancellation _ _ h := IsLeftCancellativeCategory.left_cancel f _ _ h
/-- Every morphism in a right-cancellative category is an epimorphism. -/
@[expose] scoped instance (priority := 100) instEpiOfIsRightCancellativeCategory
    [IsRightCancellativeCategory C] {X Y : C} (f : X ⟶ Y) : Epi f where
  left_cancellation _ _ h := IsRightCancellativeCategory.right_cancel _ _ f h
/-- A category is left cancellative if and only if every morphism is a monomorphism. -/
theorem isLeftCancellativeCategory_iff_forall_mono :
    IsLeftCancellativeCategory C ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f :=
  ⟨fun _ _ _ f ↦ inferInstanceAs (Mono f),
    fun h ↦ ⟨fun _ _ _ a _ _ hxy ↦ (h a).right_cancellation _ _ hxy⟩⟩
/-- A category is right cancellative if and only if every morphism is an epimorphism. -/
theorem isRightCancellativeCategory_iff_forall_epi :
    IsRightCancellativeCategory C ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Epi f :=
  ⟨fun _ _ _ f ↦ inferInstanceAs (Epi f),
    fun h ↦ ⟨fun _ _ _ _ _ b hxy ↦ (h b).left_cancellation _ _ hxy⟩⟩
/-- A category is cancellative if and only if it is both left and right cancellative. -/
theorem isCancellativeCategory_iff :
    IsCancellativeCategory C ↔ IsLeftCancellativeCategory C ∧ IsRightCancellativeCategory C :=
  ⟨fun h ↦ ⟨h.toIsLeftCancellativeCategory, h.toIsRightCancellativeCategory⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
/-- The opposite of a left-cancellative category is right cancellative. -/
@[expose] instance instIsRightCancellativeCategoryOp [IsLeftCancellativeCategory C] :
    IsRightCancellativeCategory Cᵒᵖ where
  right_cancel _ _ _ x y b h := Quiver.Hom.unop_inj
    (IsLeftCancellativeCategory.left_cancel b.unop x.unop y.unop (congrArg Quiver.Hom.unop h))
/-- The opposite of a right-cancellative category is left cancellative. -/
@[expose] instance instIsLeftCancellativeCategoryOp [IsRightCancellativeCategory C] :
    IsLeftCancellativeCategory Cᵒᵖ where
  left_cancel _ _ _ a x y h := Quiver.Hom.unop_inj
    (IsRightCancellativeCategory.right_cancel x.unop y.unop a.unop (congrArg Quiver.Hom.unop h))
/-- The opposite of a cancellative category is cancellative. -/
@[expose] instance instIsCancellativeCategoryOp [IsCancellativeCategory C] :
    IsCancellativeCategory Cᵒᵖ where
/-- `Cᵒᵖ` is right cancellative if and only if `C` is left cancellative. -/
theorem isRightCancellativeCategory_op_iff :
    IsRightCancellativeCategory Cᵒᵖ ↔ IsLeftCancellativeCategory C :=
  ⟨fun _ ↦ ⟨fun _ _ _ a x y h ↦ Quiver.Hom.op_inj
    (IsRightCancellativeCategory.right_cancel x.op y.op a.op (congrArg Quiver.Hom.op h))⟩,
    fun _ ↦ inferInstance⟩
/-- `Cᵒᵖ` is left cancellative if and only if `C` is right cancellative. -/
theorem isLeftCancellativeCategory_op_iff :
    IsLeftCancellativeCategory Cᵒᵖ ↔ IsRightCancellativeCategory C :=
  ⟨fun _ ↦ ⟨fun _ _ _ x y b h ↦ Quiver.Hom.op_inj
    (IsLeftCancellativeCategory.left_cancel b.op x.op y.op (congrArg Quiver.Hom.op h))⟩,
    fun _ ↦ inferInstance⟩
/-- `Cᵒᵖ` is cancellative if and only if `C` is cancellative. -/
theorem isCancellativeCategory_op_iff :
    IsCancellativeCategory Cᵒᵖ ↔ IsCancellativeCategory C := by
  rw [isCancellativeCategory_iff, isCancellativeCategory_iff,
    isLeftCancellativeCategory_op_iff, isRightCancellativeCategory_op_iff, and_comm]

end BasicAPI

/-- Every groupoid is a cancellative category. -/
@[expose] instance (priority := 100) instIsCancellativeCategoryOfGroupoid (G : Type u)
    [Groupoid.{v} G] : IsCancellativeCategory G where
  left_cancel _ _ _ a _ _ h := (cancel_mono a).mp h
  right_cancel _ _ _ _ _ b h := (cancel_epi b).mp h

section Constructions

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
/-- Left cancellation is reflected along any faithful functor. -/
theorem IsLeftCancellativeCategory.of_faithful (F : C ⥤ D) [F.Faithful]
    [IsLeftCancellativeCategory D] : IsLeftCancellativeCategory C where
  left_cancel _ _ _ a x y h := F.map_injective <|
    IsLeftCancellativeCategory.left_cancel (F.map a) (F.map x) (F.map y)
      (by simpa using F.congr_map h)
/-- Right cancellation is reflected along any faithful functor. -/
theorem IsRightCancellativeCategory.of_faithful (F : C ⥤ D) [F.Faithful]
    [IsRightCancellativeCategory D] : IsRightCancellativeCategory C where
  right_cancel _ _ _ x y b h := F.map_injective <|
    IsRightCancellativeCategory.right_cancel (F.map x) (F.map y) (F.map b)
      (by simpa using F.congr_map h)
/-- Two-sided cancellation is reflected along any faithful functor. -/
theorem IsCancellativeCategory.of_faithful (F : C ⥤ D) [F.Faithful]
    [IsCancellativeCategory D] : IsCancellativeCategory C :=
  have := IsLeftCancellativeCategory.of_faithful F
  have := IsRightCancellativeCategory.of_faithful F
  inferInstance
/-- Binary products of left-cancellative categories are left cancellative. -/
@[expose] instance instIsLeftCancellativeCategoryProd [IsLeftCancellativeCategory C]
    [IsLeftCancellativeCategory D] : IsLeftCancellativeCategory (C × D) where
  left_cancel _ _ _ a x y h := Prod.ext
    (IsLeftCancellativeCategory.left_cancel a.1 x.1 y.1
      (by simpa using congrArg _root_.Prod.fst h))
    (IsLeftCancellativeCategory.left_cancel a.2 x.2 y.2
      (by simpa using congrArg _root_.Prod.snd h))
/-- Binary products of right-cancellative categories are right cancellative. -/
@[expose] instance instIsRightCancellativeCategoryProd [IsRightCancellativeCategory C]
    [IsRightCancellativeCategory D] : IsRightCancellativeCategory (C × D) where
  right_cancel _ _ _ x y b h := Prod.ext
    (IsRightCancellativeCategory.right_cancel x.1 y.1 b.1
      (by simpa using congrArg _root_.Prod.fst h))
    (IsRightCancellativeCategory.right_cancel x.2 y.2 b.2
      (by simpa using congrArg _root_.Prod.snd h))
/-- Binary products of cancellative categories are cancellative. -/
@[expose] instance instIsCancellativeCategoryProd [IsCancellativeCategory C]
    [IsCancellativeCategory D] : IsCancellativeCategory (C × D) where
/-- If `C × D` is left cancellative and `D` is nonempty, then `C` is left cancellative. -/
theorem IsLeftCancellativeCategory.of_prod_left (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty D] [IsLeftCancellativeCategory (C × D)] :
    IsLeftCancellativeCategory C where
  left_cancel X Y Z a x y h := by
    obtain ⟨W⟩ := ‹Nonempty D›
    let xW : ((X, W) : C × D) ⟶ (Y, W) := (x, 𝟙 W)
    let yW : ((X, W) : C × D) ⟶ (Y, W) := (y, 𝟙 W)
    let aW : ((Y, W) : C × D) ⟶ (Z, W) := (a, 𝟙 W)
    exact congrArg _root_.Prod.fst
      (IsLeftCancellativeCategory.left_cancel aW xW yW (_root_.Prod.ext h rfl))
/-- If `C × D` is left cancellative and `C` is nonempty, then `D` is left cancellative. -/
theorem IsLeftCancellativeCategory.of_prod_right (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty C] [IsLeftCancellativeCategory (C × D)] :
    IsLeftCancellativeCategory D where
  left_cancel X Y Z a x y h := by
    obtain ⟨W⟩ := ‹Nonempty C›
    let xW : ((W, X) : C × D) ⟶ (W, Y) := (𝟙 W, x)
    let yW : ((W, X) : C × D) ⟶ (W, Y) := (𝟙 W, y)
    let aW : ((W, Y) : C × D) ⟶ (W, Z) := (𝟙 W, a)
    exact congrArg _root_.Prod.snd
      (IsLeftCancellativeCategory.left_cancel aW xW yW (_root_.Prod.ext rfl h))
/-- If `C × D` is right cancellative and `D` is nonempty, then `C` is right cancellative. -/
theorem IsRightCancellativeCategory.of_prod_left (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty D] [IsRightCancellativeCategory (C × D)] :
    IsRightCancellativeCategory C where
  right_cancel X Y Z x y b h := by
    obtain ⟨W⟩ := ‹Nonempty D›
    let bW : ((X, W) : C × D) ⟶ (Y, W) := (b, 𝟙 W)
    let xW : ((Y, W) : C × D) ⟶ (Z, W) := (x, 𝟙 W)
    let yW : ((Y, W) : C × D) ⟶ (Z, W) := (y, 𝟙 W)
    exact congrArg _root_.Prod.fst
      (IsRightCancellativeCategory.right_cancel xW yW bW (_root_.Prod.ext h rfl))
/-- If `C × D` is right cancellative and `C` is nonempty, then `D` is right cancellative. -/
theorem IsRightCancellativeCategory.of_prod_right (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty C] [IsRightCancellativeCategory (C × D)] :
    IsRightCancellativeCategory D where
  right_cancel X Y Z x y b h := by
    obtain ⟨W⟩ := ‹Nonempty C›
    let bW : ((W, X) : C × D) ⟶ (W, Y) := (𝟙 W, b)
    let xW : ((W, Y) : C × D) ⟶ (W, Z) := (𝟙 W, x)
    let yW : ((W, Y) : C × D) ⟶ (W, Z) := (𝟙 W, y)
    exact congrArg _root_.Prod.snd
      (IsRightCancellativeCategory.right_cancel xW yW bW (_root_.Prod.ext rfl h))
/-- If `C × D` is cancellative and `D` is nonempty, then `C` is cancellative. -/
theorem IsCancellativeCategory.of_prod_left (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty D] [IsCancellativeCategory (C × D)] :
    IsCancellativeCategory C :=
  have := IsLeftCancellativeCategory.of_prod_left C D
  have := IsRightCancellativeCategory.of_prod_left C D
  inferInstance
/-- If `C × D` is cancellative and `C` is nonempty, then `D` is cancellative. -/
theorem IsCancellativeCategory.of_prod_right (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty C] [IsCancellativeCategory (C × D)] :
    IsCancellativeCategory D :=
  have := IsLeftCancellativeCategory.of_prod_right C D
  have := IsRightCancellativeCategory.of_prod_right C D
  inferInstance
/-- For nonempty categories `C` and `D`, `C × D` is left cancellative if and only if both `C` and
`D` are left cancellative. -/
theorem isLeftCancellativeCategory_prod_iff (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty C] [Nonempty D] :
    IsLeftCancellativeCategory (C × D) ↔
      IsLeftCancellativeCategory C ∧ IsLeftCancellativeCategory D :=
  ⟨fun _ ↦ ⟨.of_prod_left C D, .of_prod_right C D⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
/-- For nonempty categories `C` and `D`, `C × D` is right cancellative if and only if both `C` and
`D` are right cancellative. -/
theorem isRightCancellativeCategory_prod_iff (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty C] [Nonempty D] :
    IsRightCancellativeCategory (C × D) ↔
      IsRightCancellativeCategory C ∧ IsRightCancellativeCategory D :=
  ⟨fun _ ↦ ⟨.of_prod_left C D, .of_prod_right C D⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
/-- For nonempty categories `C` and `D`, `C × D` is cancellative if and only if both `C` and `D`
are cancellative. -/
theorem isCancellativeCategory_prod_iff (C : Type u) [Category.{v} C]
    (D : Type u') [Category.{v'} D] [Nonempty C] [Nonempty D] :
    IsCancellativeCategory (C × D) ↔
      IsCancellativeCategory C ∧ IsCancellativeCategory D :=
  ⟨fun _ ↦ ⟨.of_prod_left C D, .of_prod_right C D⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
/-- Any wide subcategory of a left-cancellative category is left cancellative. -/
@[expose] instance instIsLeftCancellativeCategoryWideSubcategory (P : MorphismProperty C)
    [P.IsMultiplicative] [IsLeftCancellativeCategory C] :
    IsLeftCancellativeCategory (WideSubcategory P) :=
  .of_faithful (wideSubcategoryInclusion P)
/-- Any wide subcategory of a right-cancellative category is right cancellative. -/
@[expose] instance instIsRightCancellativeCategoryWideSubcategory (P : MorphismProperty C)
    [P.IsMultiplicative] [IsRightCancellativeCategory C] :
    IsRightCancellativeCategory (WideSubcategory P) :=
  .of_faithful (wideSubcategoryInclusion P)
/-- Any wide subcategory of a cancellative category is cancellative. -/
@[expose] instance instIsCancellativeCategoryWideSubcategory (P : MorphismProperty C)
    [P.IsMultiplicative] [IsCancellativeCategory C] :
    IsCancellativeCategory (WideSubcategory P) where
/-- The single-object category of a left-cancellative monoid is left cancellative. -/
@[expose] instance instIsLeftCancellativeCategorySingleObj (M : Type u) [LeftCancelMonoid M] :
    IsLeftCancellativeCategory (SingleObj M) where
  left_cancel _ _ _ _ _ _ h := mul_left_cancel h
/-- The single-object category of a right-cancellative monoid is right cancellative. -/
@[expose] instance instIsRightCancellativeCategorySingleObj (M : Type u) [RightCancelMonoid M] :
    IsRightCancellativeCategory (SingleObj M) where
  right_cancel _ _ _ _ _ _ h := mul_right_cancel h
/-- The single-object category of a cancellative monoid is cancellative. -/
@[expose] instance instIsCancellativeCategorySingleObj (M : Type u) [CancelMonoid M] :
    IsCancellativeCategory (SingleObj M) where

end Constructions

end Cancellation

/-! ### 2. Principal morphism ideals, isomorphism orbits, and Green's relations -/

section PrincipalIdealsAndGreens

variable {C : Type u} [Category.{v} C]
/-- The principal right ideal $a\mathcal{C} = \{a \circ x \mid \mathbf{r}(x) = \mathbf{d}(a)\}$
generated by `a : X ⟶ Y`, represented in diagrammatical order as `{x ≫ a | x}`. -/
@[expose] def principalRightIdeal {X Y : C} (a : X ⟶ Y) : MorphismProperty C :=
  (⊤ : MorphismProperty C).comp (MorphismProperty.single a)
/-- Definitional formula for `PaperLib.CategoryTheory.principalRightIdeal`. -/
theorem principalRightIdeal_def {X Y : C} (a : X ⟶ Y) :
    principalRightIdeal a = (⊤ : MorphismProperty C).comp (MorphismProperty.single a) := rfl
/-- The principal left ideal $\mathcal{C}a = \{x \circ a \mid \mathbf{d}(x) = \mathbf{r}(a)\}$
generated by `a : X ⟶ Y`, represented in diagrammatical order as `{a ≫ x | x}`. -/
@[expose] def principalLeftIdeal {X Y : C} (a : X ⟶ Y) : MorphismProperty C :=
  (MorphismProperty.single a).comp (⊤ : MorphismProperty C)
/-- Definitional formula for `PaperLib.CategoryTheory.principalLeftIdeal`. -/
theorem principalLeftIdeal_def {X Y : C} (a : X ⟶ Y) :
    principalLeftIdeal a = (MorphismProperty.single a).comp (⊤ : MorphismProperty C) := rfl
/-- The principal two-sided ideal $\mathcal{C}a\mathcal{C}$ generated by `a : X ⟶ Y`. -/
@[expose] def principalTwoSidedIdeal {X Y : C} (a : X ⟶ Y) : MorphismProperty C :=
  ((⊤ : MorphismProperty C).comp (MorphismProperty.single a)).comp (⊤ : MorphismProperty C)
/-- Definitional formula for `PaperLib.CategoryTheory.principalTwoSidedIdeal`. -/
theorem principalTwoSidedIdeal_def {X Y : C} (a : X ⟶ Y) :
    principalTwoSidedIdeal a =
      ((⊤ : MorphismProperty C).comp (MorphismProperty.single a)).comp
        (⊤ : MorphismProperty C) := rfl
/-- The right isomorphism orbit $a\mathcal{G} = \{a \circ g \mid g \in \mathcal{G}\}$ of
`a : X ⟶ Y`, represented in diagrammatical order as `{g ≫ a | IsIso g}`. -/
@[expose] def rightIsoOrbit {X Y : C} (a : X ⟶ Y) : MorphismProperty C :=
  (MorphismProperty.isomorphisms C).comp (MorphismProperty.single a)
/-- Definitional formula for `PaperLib.CategoryTheory.rightIsoOrbit`. -/
theorem rightIsoOrbit_def {X Y : C} (a : X ⟶ Y) :
    rightIsoOrbit a = (MorphismProperty.isomorphisms C).comp (MorphismProperty.single a) := rfl
/-- The left isomorphism orbit $\mathcal{G}a = \{g \circ a \mid g \in \mathcal{G}\}$ of
`a : X ⟶ Y`, represented in diagrammatical order as `{a ≫ g | IsIso g}`. -/
@[expose] def leftIsoOrbit {X Y : C} (a : X ⟶ Y) : MorphismProperty C :=
  (MorphismProperty.single a).comp (MorphismProperty.isomorphisms C)
/-- Definitional formula for `PaperLib.CategoryTheory.leftIsoOrbit`. -/
theorem leftIsoOrbit_def {X Y : C} (a : X ⟶ Y) :
    leftIsoOrbit a = (MorphismProperty.single a).comp (MorphismProperty.isomorphisms C) := rfl
/-- The two-sided isomorphism orbit $\mathcal{G}a\mathcal{G}$ of `a : X ⟶ Y`, represented in
diagrammatical order as `{g₁ ≫ a ≫ g₂ | IsIso g₁ ∧ IsIso g₂}`. -/
@[expose] def twoSidedIsoOrbit {X Y : C} (a : X ⟶ Y) : MorphismProperty C :=
  ((MorphismProperty.isomorphisms C).comp (MorphismProperty.single a)).comp
    (MorphismProperty.isomorphisms C)
/-- Definitional formula for `PaperLib.CategoryTheory.twoSidedIsoOrbit`. -/
theorem twoSidedIsoOrbit_def {X Y : C} (a : X ⟶ Y) :
    twoSidedIsoOrbit a =
      ((MorphismProperty.isomorphisms C).comp (MorphismProperty.single a)).comp
        (MorphismProperty.isomorphisms C) := rfl
private lemma mem_single_iff {X Y Z W : C} (a : X ⟶ Y) (f : Z ⟶ W) :
    MorphismProperty.single a f ↔
      ∃ (hZ : Z = X) (hW : W = Y), f = eqToHom hZ ≫ a ≫ eqToHom hW.symm :=
  (MorphismProperty.ofHoms_iff (fun _ : Unit ↦ a) f).trans
    ((exists_const Unit).trans (Arrow.mk_eq_mk_iff f a))
/-- Characterization of membership in `principalRightIdeal a` across arbitrary endpoints. -/
theorem principalRightIdeal_iff {X Y Z W : C} (a : X ⟶ Y) (f : Z ⟶ W) :
    principalRightIdeal a f ↔ ∃ (hW : W = Y) (x : Z ⟶ X), f = x ≫ a ≫ eqToHom hW.symm := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨M, i, p, rfl, -, hp⟩⟩
    obtain ⟨hM, hW, rfl⟩ := (mem_single_iff a p).mp hp
    exact ⟨hW, i ≫ eqToHom hM, by simp [Category.assoc]⟩
  · rintro ⟨hW, x, rfl⟩
    exact ⟨⟨X, x, a ≫ eqToHom hW.symm, rfl, trivial,
      (mem_single_iff a _).mpr ⟨rfl, hW, by simp⟩⟩⟩
/-- Characterization of membership in `principalRightIdeal a` for morphisms sharing codomain `Y`. -/
@[grind =] theorem principalRightIdeal_iff_same {X Y Z : C} (a : X ⟶ Y) (f : Z ⟶ Y) :
    principalRightIdeal a f ↔ ∃ x : Z ⟶ X, f = x ≫ a :=
  (principalRightIdeal_iff a f).trans
    ⟨fun ⟨_, x, hx⟩ ↦ ⟨x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨rfl, x, by simpa using hx⟩⟩
/-- Characterization of membership in `principalLeftIdeal a` across arbitrary endpoints. -/
theorem principalLeftIdeal_iff {X Y Z W : C} (a : X ⟶ Y) (f : Z ⟶ W) :
    principalLeftIdeal a f ↔ ∃ (hZ : Z = X) (x : Y ⟶ W), f = eqToHom hZ ≫ a ≫ x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨M, i, p, rfl, hi, -⟩⟩
    obtain ⟨hZ, hM, rfl⟩ := (mem_single_iff a i).mp hi
    exact ⟨hZ, eqToHom hM.symm ≫ p, by simp [Category.assoc]⟩
  · rintro ⟨hZ, x, rfl⟩
    exact ⟨⟨Y, eqToHom hZ ≫ a, x, by simp [Category.assoc],
      (mem_single_iff a _).mpr ⟨hZ, rfl, by simp⟩, trivial⟩⟩
/-- Characterization of membership in `principalLeftIdeal a` for morphisms sharing domain `X`. -/
@[grind =] theorem principalLeftIdeal_iff_same {X Y W : C} (a : X ⟶ Y) (f : X ⟶ W) :
    principalLeftIdeal a f ↔ ∃ x : Y ⟶ W, f = a ≫ x :=
  (principalLeftIdeal_iff a f).trans
    ⟨fun ⟨_, x, hx⟩ ↦ ⟨x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨rfl, x, by simpa using hx⟩⟩
/-- Characterization of membership in `principalTwoSidedIdeal a`. -/
@[grind =] theorem principalTwoSidedIdeal_iff {X Y Z W : C} (a : X ⟶ Y) (f : Z ⟶ W) :
    principalTwoSidedIdeal a f ↔ ∃ (x : Z ⟶ X) (y : Y ⟶ W), f = x ≫ a ≫ y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨M, i, p, rfl, hi, -⟩⟩
    obtain ⟨hM, x, rfl⟩ := (principalRightIdeal_iff a i).mp hi
    exact ⟨x, eqToHom hM.symm ≫ p, by simp [Category.assoc]⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨⟨Y, x ≫ a, y, by simp [Category.assoc],
      (principalRightIdeal_iff_same a (x ≫ a)).mpr ⟨x, rfl⟩, trivial⟩⟩
/-- Characterization of membership in `rightIsoOrbit a` across arbitrary endpoints. -/
theorem rightIsoOrbit_iff {X Y Z W : C} (a : X ⟶ Y) (f : Z ⟶ W) :
    rightIsoOrbit a f ↔
      ∃ (hW : W = Y) (g : Z ⟶ X), IsIso g ∧ f = g ≫ a ≫ eqToHom hW.symm := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨M, i, p, rfl, hi, hp⟩⟩
    have : IsIso i := hi
    obtain ⟨hM, hW, rfl⟩ := (mem_single_iff a p).mp hp
    exact ⟨hW, i ≫ eqToHom hM, inferInstance, by simp [Category.assoc]⟩
  · rintro ⟨hW, g, hg, rfl⟩
    exact ⟨⟨X, g, a ≫ eqToHom hW.symm, rfl, hg,
      (mem_single_iff a _).mpr ⟨rfl, hW, by simp⟩⟩⟩
/-- Characterization of membership in `rightIsoOrbit a` for morphisms sharing codomain `Y`. -/
@[grind =] theorem rightIsoOrbit_iff_same {X Y Z : C} (a : X ⟶ Y) (f : Z ⟶ Y) :
    rightIsoOrbit a f ↔ ∃ g : Z ⟶ X, IsIso g ∧ f = g ≫ a :=
  (rightIsoOrbit_iff a f).trans
    ⟨fun ⟨_, g, hg, hf⟩ ↦ ⟨g, hg, by simpa using hf⟩,
      fun ⟨g, hg, hf⟩ ↦ ⟨rfl, g, hg, by simpa using hf⟩⟩
/-- Characterization of membership in `leftIsoOrbit a` across arbitrary endpoints. -/
theorem leftIsoOrbit_iff {X Y Z W : C} (a : X ⟶ Y) (f : Z ⟶ W) :
    leftIsoOrbit a f ↔
      ∃ (hZ : Z = X) (g : Y ⟶ W), IsIso g ∧ f = eqToHom hZ ≫ a ≫ g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨M, i, p, rfl, hi, hp⟩⟩
    have : IsIso p := hp
    obtain ⟨hZ, hM, rfl⟩ := (mem_single_iff a i).mp hi
    exact ⟨hZ, eqToHom hM.symm ≫ p, inferInstance, by simp [Category.assoc]⟩
  · rintro ⟨hZ, g, hg, rfl⟩
    exact ⟨⟨Y, eqToHom hZ ≫ a, g, by simp [Category.assoc],
      (mem_single_iff a _).mpr ⟨hZ, rfl, by simp⟩, hg⟩⟩
/-- Characterization of membership in `leftIsoOrbit a` for morphisms sharing domain `X`. -/
@[grind =] theorem leftIsoOrbit_iff_same {X Y W : C} (a : X ⟶ Y) (f : X ⟶ W) :
    leftIsoOrbit a f ↔ ∃ g : Y ⟶ W, IsIso g ∧ f = a ≫ g :=
  (leftIsoOrbit_iff a f).trans
    ⟨fun ⟨_, g, hg, hf⟩ ↦ ⟨g, hg, by simpa using hf⟩,
      fun ⟨g, hg, hf⟩ ↦ ⟨rfl, g, hg, by simpa using hf⟩⟩
/-- Characterization of membership in `twoSidedIsoOrbit a`. -/
@[grind =] theorem twoSidedIsoOrbit_iff {X Y Z W : C} (a : X ⟶ Y) (f : Z ⟶ W) :
    twoSidedIsoOrbit a f ↔
      ∃ (g₁ : Z ⟶ X) (g₂ : Y ⟶ W), IsIso g₁ ∧ IsIso g₂ ∧ f = g₁ ≫ a ≫ g₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨M, i, p, rfl, hi, hp⟩⟩
    have : IsIso p := hp
    obtain ⟨hM, g₁, hg₁, rfl⟩ := (rightIsoOrbit_iff a i).mp hi
    exact ⟨g₁, eqToHom hM.symm ≫ p, hg₁, inferInstance, by simp [Category.assoc]⟩
  · rintro ⟨g₁, g₂, hg₁, hg₂, rfl⟩
    exact ⟨⟨Y, g₁ ≫ a, g₂, by simp [Category.assoc],
      (rightIsoOrbit_iff_same a (g₁ ≫ a)).mpr ⟨g₁, hg₁, rfl⟩, hg₂⟩⟩
/-- Every morphism belongs to its own right isomorphism orbit. -/
@[simp] theorem self_mem_rightIsoOrbit {X Y : C} (a : X ⟶ Y) : rightIsoOrbit a a :=
  (rightIsoOrbit_iff_same a a).mpr ⟨𝟙 X, inferInstance, by simp⟩
/-- Every morphism belongs to its own left isomorphism orbit. -/
@[simp] theorem self_mem_leftIsoOrbit {X Y : C} (a : X ⟶ Y) : leftIsoOrbit a a :=
  (leftIsoOrbit_iff_same a a).mpr ⟨𝟙 Y, inferInstance, by simp⟩
/-- Every morphism belongs to its own two-sided isomorphism orbit. -/
@[simp] theorem self_mem_twoSidedIsoOrbit {X Y : C} (a : X ⟶ Y) : twoSidedIsoOrbit a a :=
  (twoSidedIsoOrbit_iff a a).mpr ⟨𝟙 X, 𝟙 Y, inferInstance, inferInstance, by simp⟩
/-- The right isomorphism orbit `rightIsoOrbit a` is contained in `principalRightIdeal a`. -/
theorem rightIsoOrbit_le_principalRightIdeal {X Y : C} (a : X ⟶ Y) :
    rightIsoOrbit a ≤ principalRightIdeal a := fun _ _ f hf ↦
  let ⟨hW, g, _, hf'⟩ := (rightIsoOrbit_iff a f).mp hf
  (principalRightIdeal_iff a f).mpr ⟨hW, g, hf'⟩
/-- The left isomorphism orbit `leftIsoOrbit a` is contained in `principalLeftIdeal a`. -/
theorem leftIsoOrbit_le_principalLeftIdeal {X Y : C} (a : X ⟶ Y) :
    leftIsoOrbit a ≤ principalLeftIdeal a := fun _ _ f hf ↦
  let ⟨hZ, g, _, hf'⟩ := (leftIsoOrbit_iff a f).mp hf
  (principalLeftIdeal_iff a f).mpr ⟨hZ, g, hf'⟩
/-- The two-sided isomorphism orbit `twoSidedIsoOrbit a` is contained in
`principalTwoSidedIdeal a`. -/
theorem twoSidedIsoOrbit_le_principalTwoSidedIdeal {X Y : C} (a : X ⟶ Y) :
    twoSidedIsoOrbit a ≤ principalTwoSidedIdeal a := fun _ _ f hf ↦
  let ⟨g₁, g₂, _, _, hf'⟩ := (twoSidedIsoOrbit_iff a f).mp hf
  (principalTwoSidedIdeal_iff a f).mpr ⟨g₁, g₂, hf'⟩
/-- Every principal right ideal is contained in the corresponding principal two-sided ideal. -/
theorem principalRightIdeal_le_principalTwoSidedIdeal {X Y : C} (a : X ⟶ Y) :
    principalRightIdeal a ≤ principalTwoSidedIdeal a := fun _ _ f hf ↦
  let ⟨hW, x, hf'⟩ := (principalRightIdeal_iff a f).mp hf
  (principalTwoSidedIdeal_iff a f).mpr ⟨x, eqToHom hW.symm, hf'⟩
/-- Every principal left ideal is contained in the corresponding principal two-sided ideal. -/
theorem principalLeftIdeal_le_principalTwoSidedIdeal {X Y : C} (a : X ⟶ Y) :
    principalLeftIdeal a ≤ principalTwoSidedIdeal a := fun _ _ f hf ↦
  let ⟨hZ, y, hf'⟩ := (principalLeftIdeal_iff a f).mp hf
  (principalTwoSidedIdeal_iff a f).mpr ⟨eqToHom hZ, y, hf'⟩
/-- Every morphism belongs to its own principal right ideal. -/
@[simp] theorem self_mem_principalRightIdeal {X Y : C} (a : X ⟶ Y) : principalRightIdeal a a :=
  rightIsoOrbit_le_principalRightIdeal a a (self_mem_rightIsoOrbit a)
/-- Every morphism belongs to its own principal left ideal. -/
@[simp] theorem self_mem_principalLeftIdeal {X Y : C} (a : X ⟶ Y) : principalLeftIdeal a a :=
  leftIsoOrbit_le_principalLeftIdeal a a (self_mem_leftIsoOrbit a)
/-- Every morphism belongs to its own principal two-sided ideal. -/
@[simp]
theorem self_mem_principalTwoSidedIdeal {X Y : C} (a : X ⟶ Y) : principalTwoSidedIdeal a a :=
  twoSidedIsoOrbit_le_principalTwoSidedIdeal a a (self_mem_twoSidedIsoOrbit a)
/-- Any pre-composite `x ≫ a` ($a \circ x$ in functional order) belongs to
`principalRightIdeal a`. -/
@[simp] theorem comp_mem_principalRightIdeal {X Y Z : C} (a : Y ⟶ Z) (x : X ⟶ Y) :
    principalRightIdeal a (x ≫ a) :=
  (principalRightIdeal_iff_same a (x ≫ a)).mpr ⟨x, rfl⟩
/-- Any post-composite `a ≫ x` ($x \circ a$ in functional order) belongs to
`principalLeftIdeal a`. -/
@[simp] theorem comp_mem_principalLeftIdeal {X Y Z : C} (a : X ⟶ Y) (x : Y ⟶ Z) :
    principalLeftIdeal a (a ≫ x) :=
  (principalLeftIdeal_iff_same a (a ≫ x)).mpr ⟨x, rfl⟩
/-- Containment of principal right ideals across arbitrary endpoints. -/
theorem principalRightIdeal_le_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    principalRightIdeal a ≤ principalRightIdeal b ↔
      ∃ (hY : Y₁ = Y₂) (x : X₁ ⟶ X₂), a = x ≫ b ≫ eqToHom hY.symm := by
  refine ⟨fun h ↦ (principalRightIdeal_iff b a).mp (h a (self_mem_principalRightIdeal a)), ?_⟩
  rintro ⟨hY, x, ha⟩ Z W f hf
  obtain ⟨hW, z, rfl⟩ := (principalRightIdeal_iff a f).mp hf
  refine (principalRightIdeal_iff b _).mpr ⟨hW.trans hY, z ≫ x, ?_⟩
  subst hY hW; simpa [Category.assoc] using z ≫= ha
/-- Containment of principal right ideals for morphisms with the same codomain `Y`. -/
@[grind =] theorem principalRightIdeal_le_iff_same {X₁ X₂ Y : C} {a : X₁ ⟶ Y} {b : X₂ ⟶ Y} :
    principalRightIdeal a ≤ principalRightIdeal b ↔ ∃ x : X₁ ⟶ X₂, a = x ≫ b :=
  principalRightIdeal_le_iff.trans
    ⟨fun ⟨_, x, hx⟩ ↦ ⟨x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨rfl, x, by simpa using hx⟩⟩
/-- Containment of principal left ideals across arbitrary endpoints. -/
theorem principalLeftIdeal_le_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    principalLeftIdeal a ≤ principalLeftIdeal b ↔
      ∃ (hX : X₁ = X₂) (x : Y₂ ⟶ Y₁), a = eqToHom hX ≫ b ≫ x := by
  refine ⟨fun h ↦ (principalLeftIdeal_iff b a).mp (h a (self_mem_principalLeftIdeal a)), ?_⟩
  rintro ⟨hX, x, ha⟩ Z W f hf
  obtain ⟨hZ, z, rfl⟩ := (principalLeftIdeal_iff a f).mp hf
  refine (principalLeftIdeal_iff b _).mpr ⟨hZ.trans hX, x ≫ z, ?_⟩
  subst hX hZ; simpa [Category.assoc] using ha =≫ z
/-- Containment of principal left ideals for morphisms with the same domain `X`. -/
@[grind =] theorem principalLeftIdeal_le_iff_same {X Y₁ Y₂ : C} {a : X ⟶ Y₁} {b : X ⟶ Y₂} :
    principalLeftIdeal a ≤ principalLeftIdeal b ↔ ∃ x : Y₂ ⟶ Y₁, a = b ≫ x :=
  principalLeftIdeal_le_iff.trans
    ⟨fun ⟨_, x, hx⟩ ↦ ⟨x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨rfl, x, by simpa using hx⟩⟩
/-- Containment of principal two-sided ideals. -/
@[grind =] theorem principalTwoSidedIdeal_le_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    principalTwoSidedIdeal a ≤ principalTwoSidedIdeal b ↔
      ∃ (x : X₁ ⟶ X₂) (y : Y₂ ⟶ Y₁), a = x ≫ b ≫ y := by
  refine ⟨fun h ↦ (principalTwoSidedIdeal_iff b a).mp (h a (self_mem_principalTwoSidedIdeal a)),
    fun ⟨x, y, ha⟩ Z W f hf ↦ ?_⟩
  obtain ⟨u, v, rfl⟩ := (principalTwoSidedIdeal_iff a f).mp hf
  exact (principalTwoSidedIdeal_iff b _).mpr ⟨u ≫ x, y ≫ v, by rw [ha]; simp [Category.assoc]⟩
/-- Containment $b\mathcal{C} \subseteq a\mathcal{C}$ is equivalent to $b \in a\mathcal{C}$. -/
@[simp] theorem principalRightIdeal_le_principalRightIdeal_iff
    {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    principalRightIdeal b ≤ principalRightIdeal a ↔ principalRightIdeal a b :=
  principalRightIdeal_le_iff.trans (principalRightIdeal_iff a b).symm
/-- Containment $\mathcal{C}b \subseteq \mathcal{C}a$ is equivalent to $b \in \mathcal{C}a$. -/
@[simp] theorem principalLeftIdeal_le_principalLeftIdeal_iff
    {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    principalLeftIdeal b ≤ principalLeftIdeal a ↔ principalLeftIdeal a b :=
  principalLeftIdeal_le_iff.trans (principalLeftIdeal_iff a b).symm
/-- Containment $\mathcal{C}b\mathcal{C} \subseteq \mathcal{C}a\mathcal{C}$ is equivalent to
$b \in \mathcal{C}a\mathcal{C}$. -/
@[simp] theorem principalTwoSidedIdeal_le_principalTwoSidedIdeal_iff
    {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    principalTwoSidedIdeal b ≤ principalTwoSidedIdeal a ↔ principalTwoSidedIdeal a b :=
  principalTwoSidedIdeal_le_iff.trans (principalTwoSidedIdeal_iff a b).symm
/-- Equality of right isomorphism orbits across arbitrary endpoints. -/
theorem rightIsoOrbit_eq_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    rightIsoOrbit a = rightIsoOrbit b ↔
      ∃ (hY : Y₁ = Y₂) (g : X₁ ⟶ X₂), IsIso g ∧ a = g ≫ b ≫ eqToHom hY.symm := by
  refine ⟨fun h ↦ (rightIsoOrbit_iff b a).mp (h ▸ self_mem_rightIsoOrbit a), ?_⟩
  rintro ⟨rfl, g, hg, ha⟩
  simp only [eqToHom_refl, Category.comp_id] at ha; subst ha
  ext Z W f
  exact (rightIsoOrbit_iff (g ≫ b) f).trans ((Iff.intro
    (fun ⟨hW, h, hh, hf⟩ ↦ ⟨hW, h ≫ g,
      have := hh; inferInstance, by simpa [Category.assoc] using hf⟩)
    (fun ⟨hW, h, hh, hf⟩ ↦ ⟨hW, h ≫ inv g,
      have := hh; inferInstance, by simpa [Category.assoc] using hf⟩)).trans
    (rightIsoOrbit_iff b f).symm)
/-- Equality of right isomorphism orbits for morphisms sharing codomain `Y`. -/
@[grind =] theorem rightIsoOrbit_eq_iff_same {X₁ X₂ Y : C} {a : X₁ ⟶ Y} {b : X₂ ⟶ Y} :
    rightIsoOrbit a = rightIsoOrbit b ↔ ∃ g : X₁ ⟶ X₂, IsIso g ∧ a = g ≫ b :=
  rightIsoOrbit_eq_iff.trans
    ⟨fun ⟨_, g, hg, ha⟩ ↦ ⟨g, hg, by simpa using ha⟩,
      fun ⟨g, hg, ha⟩ ↦ ⟨rfl, g, hg, by simpa using ha⟩⟩
/-- Equality of left isomorphism orbits across arbitrary endpoints. -/
theorem leftIsoOrbit_eq_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    leftIsoOrbit a = leftIsoOrbit b ↔
      ∃ (hX : X₁ = X₂) (g : Y₂ ⟶ Y₁), IsIso g ∧ a = eqToHom hX ≫ b ≫ g := by
  refine ⟨fun h ↦ (leftIsoOrbit_iff b a).mp (h ▸ self_mem_leftIsoOrbit a), ?_⟩
  rintro ⟨rfl, g, hg, ha⟩
  simp only [eqToHom_refl, Category.id_comp] at ha; subst ha
  ext Z W f
  exact (leftIsoOrbit_iff (b ≫ g) f).trans ((Iff.intro
    (fun ⟨hZ, h, hh, hf⟩ ↦ ⟨hZ, g ≫ h,
      have := hh; inferInstance, by simpa [Category.assoc] using hf⟩)
    (fun ⟨hZ, h, hh, hf⟩ ↦ ⟨hZ, inv g ≫ h,
      have := hh; inferInstance, by simpa [Category.assoc] using hf⟩)).trans
    (leftIsoOrbit_iff b f).symm)
/-- Equality of left isomorphism orbits for morphisms sharing domain `X`. -/
@[grind =] theorem leftIsoOrbit_eq_iff_same {X Y₁ Y₂ : C} {a : X ⟶ Y₁} {b : X ⟶ Y₂} :
    leftIsoOrbit a = leftIsoOrbit b ↔ ∃ g : Y₂ ⟶ Y₁, IsIso g ∧ a = b ≫ g :=
  leftIsoOrbit_eq_iff.trans
    ⟨fun ⟨_, g, hg, ha⟩ ↦ ⟨g, hg, by simpa using ha⟩,
      fun ⟨g, hg, ha⟩ ↦ ⟨rfl, g, hg, by simpa using ha⟩⟩
/-- Equality of two-sided isomorphism orbits. -/
@[grind =] theorem twoSidedIsoOrbit_eq_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    twoSidedIsoOrbit a = twoSidedIsoOrbit b ↔
      ∃ (g₁ : X₁ ⟶ X₂) (g₂ : Y₂ ⟶ Y₁), IsIso g₁ ∧ IsIso g₂ ∧ a = g₁ ≫ b ≫ g₂ := by
  refine ⟨fun h ↦ (twoSidedIsoOrbit_iff b a).mp (h ▸ self_mem_twoSidedIsoOrbit a), ?_⟩
  rintro ⟨g₁, g₂, hg₁, hg₂, rfl⟩
  ext Z W f
  exact (twoSidedIsoOrbit_iff (g₁ ≫ b ≫ g₂) f).trans ((Iff.intro
    (fun ⟨h₁, h₂, hh₁, hh₂, hf⟩ ↦ ⟨h₁ ≫ g₁, g₂ ≫ h₂,
      have := hh₁; inferInstance, have := hh₂; inferInstance,
      by simpa [Category.assoc] using hf⟩)
    (fun ⟨h₁, h₂, hh₁, hh₂, hf⟩ ↦ ⟨h₁ ≫ inv g₁, inv g₂ ≫ h₂,
      have := hh₁; inferInstance, have := hh₂; inferInstance,
      by simpa [Category.assoc] using hf⟩)).trans
    (twoSidedIsoOrbit_iff b f).symm)
/-- Every morphism belongs to `principalRightIdeal (𝟙 Z)` if and only if its codomain is `Z`. -/
@[simp, grind =] theorem principalRightIdeal_id_iff {X W Z : C} (f : X ⟶ W) :
    principalRightIdeal (𝟙 Z) f ↔ W = Z :=
  (principalRightIdeal_iff (𝟙 Z) f).trans
    ⟨fun ⟨hW, _, _⟩ ↦ hW, fun hW ↦ ⟨hW, f ≫ eqToHom hW, by subst hW; simp⟩⟩
/-- Every morphism with codomain `Z` belongs to `principalRightIdeal (𝟙 Z)`. -/
theorem mem_principalRightIdeal_id {X Z : C} (f : X ⟶ Z) :
    principalRightIdeal (𝟙 Z) f :=
  (principalRightIdeal_id_iff f).mpr rfl
/-- Every morphism belongs to `principalLeftIdeal (𝟙 Z)` if and only if its domain is `Z`. -/
@[simp, grind =] theorem principalLeftIdeal_id_iff {X W Z : C} (f : X ⟶ W) :
    principalLeftIdeal (𝟙 Z) f ↔ X = Z :=
  (principalLeftIdeal_iff (𝟙 Z) f).trans
    ⟨fun ⟨hX, _, _⟩ ↦ hX, fun hX ↦ ⟨hX, eqToHom hX.symm ≫ f, by subst hX; simp⟩⟩
/-- Every morphism with domain `Z` belongs to `principalLeftIdeal (𝟙 Z)`. -/
theorem mem_principalLeftIdeal_id {Z W : C} (f : Z ⟶ W) :
    principalLeftIdeal (𝟙 Z) f :=
  (principalLeftIdeal_id_iff f).mpr rfl
/-- Every principal right ideal $a\mathcal{C}$ is contained in $\mathbf{r}(a)\mathcal{C}$. -/
theorem principalRightIdeal_le_id {X Y : C} (a : X ⟶ Y) :
    principalRightIdeal a ≤ principalRightIdeal (𝟙 Y) :=
  principalRightIdeal_le_iff_same.mpr ⟨a, by simp⟩
/-- Every principal left ideal $\mathcal{C}a$ is contained in $\mathcal{C}\mathbf{d}(a)$. -/
theorem principalLeftIdeal_le_id {X Y : C} (a : X ⟶ Y) :
    principalLeftIdeal a ≤ principalLeftIdeal (𝟙 X) :=
  principalLeftIdeal_le_iff_same.mpr ⟨a, by simp⟩
/-- Pre-composing `a` in diagrammatical order with an isomorphism `g` ($a \circ g$ in functional
order) leaves `principalRightIdeal` unchanged: $(ag)\mathcal{C} = a\mathcal{C}$. -/
@[simp] theorem principalRightIdeal_comp_isIso {X Y Z : C} (a : Y ⟶ Z) (g : X ⟶ Y) [IsIso g] :
    principalRightIdeal (g ≫ a) = principalRightIdeal a :=
  le_antisymm (principalRightIdeal_le_iff_same.mpr ⟨g, rfl⟩)
    (principalRightIdeal_le_iff_same.mpr ⟨inv g, by simp⟩)
/-- For any isomorphism `g : X ⟶ Y`, `principalRightIdeal g = principalRightIdeal (𝟙 Y)`. -/
@[simp] theorem principalRightIdeal_isIso {X Y : C} (g : X ⟶ Y) [IsIso g] :
    principalRightIdeal g = principalRightIdeal (𝟙 Y) := by
  simpa using principalRightIdeal_comp_isIso (𝟙 Y) g
/-- Post-composing `a` in diagrammatical order with an isomorphism `g` ($g \circ a$ in functional
order) leaves `principalLeftIdeal` unchanged: $\mathcal{C}(ga) = \mathcal{C}a$. -/
@[simp] theorem principalLeftIdeal_comp_isIso {X Y Z : C} (a : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    principalLeftIdeal (a ≫ g) = principalLeftIdeal a :=
  le_antisymm (principalLeftIdeal_le_iff_same.mpr ⟨g, rfl⟩)
    (principalLeftIdeal_le_iff_same.mpr ⟨inv g, by simp⟩)
/-- For any isomorphism `g : X ⟶ Y`, `principalLeftIdeal g = principalLeftIdeal (𝟙 X)`. -/
@[simp] theorem principalLeftIdeal_isIso {X Y : C} (g : X ⟶ Y) [IsIso g] :
    principalLeftIdeal g = principalLeftIdeal (𝟙 X) := by
  simpa using principalLeftIdeal_comp_isIso (𝟙 X) g
/-- Pre-composing `a` with an isomorphism `g` leaves `principalTwoSidedIdeal` unchanged. -/
@[simp] theorem principalTwoSidedIdeal_isIso_comp {X Y Z : C} (g : X ⟶ Y) [IsIso g]
    (a : Y ⟶ Z) : principalTwoSidedIdeal (g ≫ a) = principalTwoSidedIdeal a :=
  le_antisymm (principalTwoSidedIdeal_le_iff.mpr ⟨g, 𝟙 Z, by simp⟩)
    (principalTwoSidedIdeal_le_iff.mpr ⟨inv g, 𝟙 Z, by simp⟩)
/-- Post-composing `a` with an isomorphism `h` leaves `principalTwoSidedIdeal` unchanged. -/
@[simp] theorem principalTwoSidedIdeal_comp_isIso {X Y Z : C} (a : X ⟶ Y)
    (h : Y ⟶ Z) [IsIso h] : principalTwoSidedIdeal (a ≫ h) = principalTwoSidedIdeal a :=
  le_antisymm (principalTwoSidedIdeal_le_iff.mpr ⟨𝟙 X, h, by simp⟩)
    (principalTwoSidedIdeal_le_iff.mpr ⟨𝟙 X, inv h, by simp⟩)
/-- Two-sided isomorphism invariance $\mathcal{C}(h \circ a \circ g)\mathcal{C} =
\mathcal{C}a\mathcal{C}$ of `principalTwoSidedIdeal`. -/
theorem principalTwoSidedIdeal_isIso_comp_comp_isIso {W X Y Z : C} (g : W ⟶ X) [IsIso g]
    (a : X ⟶ Y) (h : Y ⟶ Z) [IsIso h] :
    principalTwoSidedIdeal (g ≫ a ≫ h) = principalTwoSidedIdeal a := by
  rw [principalTwoSidedIdeal_isIso_comp, principalTwoSidedIdeal_comp_isIso]
/-- Pre-composing `a` with an isomorphism `g` leaves `rightIsoOrbit` unchanged. -/
@[simp] theorem rightIsoOrbit_comp_isIso {X Y Z : C} (a : Y ⟶ Z) (g : X ⟶ Y) [IsIso g] :
    rightIsoOrbit (g ≫ a) = rightIsoOrbit a :=
  rightIsoOrbit_eq_iff_same.mpr ⟨g, inferInstance, rfl⟩
/-- Post-composing `a` with an isomorphism `g` leaves `leftIsoOrbit` unchanged. -/
@[simp] theorem leftIsoOrbit_comp_isIso {X Y Z : C} (a : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    leftIsoOrbit (a ≫ g) = leftIsoOrbit a :=
  leftIsoOrbit_eq_iff_same.mpr ⟨g, inferInstance, rfl⟩
/-- Green's $\mathcal{R}$-relation on morphisms of `C`: `principalRightIdeal a =
principalRightIdeal b`. -/
@[expose] def GreenR {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) : Prop :=
  principalRightIdeal a = principalRightIdeal b
/-- Definitional formula for `PaperLib.CategoryTheory.GreenR`. -/
theorem greenR_def {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) :
    GreenR a b = (principalRightIdeal a = principalRightIdeal b) := rfl
/-- Simp characterization of `PaperLib.CategoryTheory.GreenR`. -/
@[simp, grind =] theorem greenR_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    GreenR a b ↔ principalRightIdeal a = principalRightIdeal b := Iff.rfl
/-- Reflexivity of `PaperLib.CategoryTheory.GreenR`. -/
@[refl] theorem GreenR.refl {X Y : C} (a : X ⟶ Y) : GreenR a a := rfl
/-- Symmetry of `PaperLib.CategoryTheory.GreenR`. -/
@[symm]
theorem GreenR.symm {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} (h : GreenR a b) : GreenR b a :=
  Eq.symm h
/-- Transitivity of `PaperLib.CategoryTheory.GreenR`. -/
@[trans] theorem GreenR.trans {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} {c : X₃ ⟶ Y₃}
    (hab : GreenR a b) (hbc : GreenR b c) : GreenR a c :=
  Eq.trans hab hbc
/-- Green's $\mathcal{L}$-relation on morphisms of `C`: `principalLeftIdeal a =
principalLeftIdeal b`. -/
@[expose] def GreenL {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) : Prop :=
  principalLeftIdeal a = principalLeftIdeal b
/-- Definitional formula for `PaperLib.CategoryTheory.GreenL`. -/
theorem greenL_def {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) :
    GreenL a b = (principalLeftIdeal a = principalLeftIdeal b) := rfl
/-- Simp characterization of `PaperLib.CategoryTheory.GreenL`. -/
@[simp, grind =] theorem greenL_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    GreenL a b ↔ principalLeftIdeal a = principalLeftIdeal b := Iff.rfl
/-- Reflexivity of `PaperLib.CategoryTheory.GreenL`. -/
@[refl] theorem GreenL.refl {X Y : C} (a : X ⟶ Y) : GreenL a a := rfl
/-- Symmetry of `PaperLib.CategoryTheory.GreenL`. -/
@[symm]
theorem GreenL.symm {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} (h : GreenL a b) : GreenL b a :=
  Eq.symm h
/-- Transitivity of `PaperLib.CategoryTheory.GreenL`. -/
@[trans] theorem GreenL.trans {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} {c : X₃ ⟶ Y₃}
    (hab : GreenL a b) (hbc : GreenL b c) : GreenL a c :=
  Eq.trans hab hbc
/-- Green's $\mathcal{J}$-relation on morphisms of `C`: `principalTwoSidedIdeal a =
principalTwoSidedIdeal b`. -/
@[expose] def GreenJ {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) : Prop :=
  principalTwoSidedIdeal a = principalTwoSidedIdeal b
/-- Definitional formula for `PaperLib.CategoryTheory.GreenJ`. -/
theorem greenJ_def {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) :
    GreenJ a b = (principalTwoSidedIdeal a = principalTwoSidedIdeal b) := rfl
/-- Simp characterization of `PaperLib.CategoryTheory.GreenJ`. -/
@[simp, grind =] theorem greenJ_iff {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    GreenJ a b ↔ principalTwoSidedIdeal a = principalTwoSidedIdeal b := Iff.rfl
/-- Reflexivity of `PaperLib.CategoryTheory.GreenJ`. -/
@[refl] theorem GreenJ.refl {X Y : C} (a : X ⟶ Y) : GreenJ a a := rfl
/-- Symmetry of `PaperLib.CategoryTheory.GreenJ`. -/
@[symm]
theorem GreenJ.symm {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} (h : GreenJ a b) : GreenJ b a :=
  Eq.symm h
/-- Transitivity of `PaperLib.CategoryTheory.GreenJ`. -/
@[trans] theorem GreenJ.trans {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} {c : X₃ ⟶ Y₃}
    (hab : GreenJ a b) (hbc : GreenJ b c) : GreenJ a c :=
  Eq.trans hab hbc
/-- Green's $\mathcal{R}$-relation is contained in Green's $\mathcal{J}$-relation
($\mathcal{R} \subseteq \mathcal{J}$). -/
theorem GreenR.greenJ {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} (h : GreenR a b) :
    GreenJ a b := by
  obtain ⟨rfl, u, rfl⟩ := principalRightIdeal_le_iff.mp h.le
  obtain ⟨_, v, hv⟩ := principalRightIdeal_le_iff.mp h.ge
  exact le_antisymm (principalTwoSidedIdeal_le_iff.mpr ⟨u, 𝟙 Y₁, by simp⟩)
    (principalTwoSidedIdeal_le_iff.mpr ⟨v, 𝟙 Y₁, by simpa [Category.assoc] using hv⟩)
/-- Green's $\mathcal{L}$-relation is contained in Green's $\mathcal{J}$-relation
($\mathcal{L} \subseteq \mathcal{J}$). -/
theorem GreenL.greenJ {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} (h : GreenL a b) :
    GreenJ a b := by
  obtain ⟨rfl, u, rfl⟩ := principalLeftIdeal_le_iff.mp h.le
  obtain ⟨_, v, hv⟩ := principalLeftIdeal_le_iff.mp h.ge
  exact le_antisymm (principalTwoSidedIdeal_le_iff.mpr ⟨𝟙 X₁, u, by simp⟩)
    (principalTwoSidedIdeal_le_iff.mpr ⟨𝟙 X₁, v, by simpa [Category.assoc] using hv⟩)
/-- Equality of right isomorphism orbits implies Green's $\mathcal{R}$-equivalence
($a\mathcal{G} = b\mathcal{G} \implies a \mathrel{\mathcal{R}} b$). -/
theorem GreenR.of_rightIsoOrbit_eq {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    (h : rightIsoOrbit a = rightIsoOrbit b) : GreenR a b := by
  obtain ⟨rfl, g, hg, ha⟩ := rightIsoOrbit_eq_iff.mp h
  have : IsIso g := hg
  simp only [eqToHom_refl, Category.comp_id] at ha
  simp [GreenR, ha]
/-- Equality of left isomorphism orbits implies Green's $\mathcal{L}$-equivalence
($\mathcal{G}a = \mathcal{G}b \implies a \mathrel{\mathcal{L}} b$). -/
theorem GreenL.of_leftIsoOrbit_eq {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    (h : leftIsoOrbit a = leftIsoOrbit b) : GreenL a b := by
  obtain ⟨rfl, g, hg, ha⟩ := leftIsoOrbit_eq_iff.mp h
  have : IsIso g := hg
  simp only [eqToHom_refl, Category.id_comp] at ha
  simp [GreenL, ha]
/-- Equality of two-sided isomorphism orbits implies Green's $\mathcal{J}$-equivalence
($\mathcal{G}a\mathcal{G} = \mathcal{G}b\mathcal{G} \implies a \mathrel{\mathcal{J}} b$). -/
theorem GreenJ.of_twoSidedIsoOrbit_eq {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    (h : twoSidedIsoOrbit a = twoSidedIsoOrbit b) : GreenJ a b := by
  obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := twoSidedIsoOrbit_eq_iff.mp h
  have : IsIso g₁ := hg₁
  have : IsIso g₂ := hg₂
  exact principalTwoSidedIdeal_isIso_comp_comp_isIso g₁ b g₂
/-- In a left-cancellative category, $a \mathrel{\mathcal{R}} b$ if and only if
$a\mathcal{G} = b\mathcal{G}$. -/
theorem IsLeftCancellativeCategory.greenR_iff_rightIsoOrbit_eq [IsLeftCancellativeCategory C]
    {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    GreenR a b ↔ rightIsoOrbit a = rightIsoOrbit b := by
  refine ⟨fun h ↦ ?_, GreenR.of_rightIsoOrbit_eq⟩
  obtain ⟨hY, u, ha⟩ := principalRightIdeal_le_iff.mp h.le
  subst hY
  simp only [eqToHom_refl, Category.comp_id] at ha
  obtain ⟨v, hb⟩ := principalRightIdeal_le_iff_same.mp h.ge
  have huv : u ≫ v = 𝟙 X₁ :=
    IsLeftCancellativeCategory.left_cancel a (u ≫ v) (𝟙 X₁)
      (by rw [Category.assoc, ← hb, ← ha, Category.id_comp])
  have hvu : v ≫ u = 𝟙 X₂ :=
    IsLeftCancellativeCategory.left_cancel b (v ≫ u) (𝟙 X₂)
      (by rw [Category.assoc, ← ha, ← hb, Category.id_comp])
  have : IsIso u := ⟨v, huv, hvu⟩
  exact rightIsoOrbit_eq_iff_same.mpr ⟨u, inferInstance, ha⟩
/-- In a left-cancellative category, `principalRightIdeal a = principalRightIdeal b` if and only if
`rightIsoOrbit a = rightIsoOrbit b`. -/
theorem IsLeftCancellativeCategory.principalRightIdeal_eq_iff_rightIsoOrbit_eq
    [IsLeftCancellativeCategory C] {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) :
    principalRightIdeal a = principalRightIdeal b ↔ rightIsoOrbit a = rightIsoOrbit b :=
  IsLeftCancellativeCategory.greenR_iff_rightIsoOrbit_eq
/-- In a right-cancellative category, $a \mathrel{\mathcal{L}} b$ if and only if
$\mathcal{G}a = \mathcal{G}b$. -/
theorem IsRightCancellativeCategory.greenL_iff_leftIsoOrbit_eq [IsRightCancellativeCategory C]
    {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} :
    GreenL a b ↔ leftIsoOrbit a = leftIsoOrbit b := by
  refine ⟨fun h ↦ ?_, GreenL.of_leftIsoOrbit_eq⟩
  obtain ⟨hX, u, ha⟩ := principalLeftIdeal_le_iff.mp h.le
  subst hX
  simp only [eqToHom_refl, Category.id_comp] at ha
  obtain ⟨v, hb⟩ := principalLeftIdeal_le_iff_same.mp h.ge
  have hvu : v ≫ u = 𝟙 Y₁ :=
    IsRightCancellativeCategory.right_cancel (v ≫ u) (𝟙 Y₁) a
      (by rw [← Category.assoc, ← hb, ← ha, Category.comp_id])
  have huv : u ≫ v = 𝟙 Y₂ :=
    IsRightCancellativeCategory.right_cancel (u ≫ v) (𝟙 Y₂) b
      (by rw [← Category.assoc, ← ha, ← hb, Category.comp_id])
  have : IsIso u := ⟨v, huv, hvu⟩
  exact leftIsoOrbit_eq_iff_same.mpr ⟨u, inferInstance, ha⟩
/-- In a right-cancellative category, `principalLeftIdeal a = principalLeftIdeal b` if and only if
`leftIsoOrbit a = leftIsoOrbit b`. -/
theorem IsRightCancellativeCategory.principalLeftIdeal_eq_iff_leftIsoOrbit_eq
    [IsRightCancellativeCategory C] {X₁ Y₁ X₂ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) :
    principalLeftIdeal a = principalLeftIdeal b ↔ leftIsoOrbit a = leftIsoOrbit b :=
  IsRightCancellativeCategory.greenL_iff_leftIsoOrbit_eq
variable (C) in
/-- The `Setoid` on `Arrow C` induced by Green's $\mathcal{R}$-relation. -/
@[expose] def greenRSetoid : Setoid (Arrow C) where
  r f g := GreenR f.hom g.hom
  iseqv := ⟨fun f ↦ GreenR.refl f.hom, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Relation characterization for `PaperLib.CategoryTheory.greenRSetoid`. -/
@[simp, grind =] theorem greenRSetoid_rel_iff {f g : Arrow C} :
    (greenRSetoid C).r f g ↔ principalRightIdeal f.hom = principalRightIdeal g.hom := Iff.rfl
variable (C) in
/-- The `Setoid` on `Arrow C` induced by Green's $\mathcal{L}$-relation. -/
@[expose] def greenLSetoid : Setoid (Arrow C) where
  r f g := GreenL f.hom g.hom
  iseqv := ⟨fun f ↦ GreenL.refl f.hom, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Relation characterization for `PaperLib.CategoryTheory.greenLSetoid`. -/
@[simp, grind =] theorem greenLSetoid_rel_iff {f g : Arrow C} :
    (greenLSetoid C).r f g ↔ principalLeftIdeal f.hom = principalLeftIdeal g.hom := Iff.rfl
variable (C) in
/-- The `Setoid` on `Arrow C` induced by Green's $\mathcal{J}$-relation. -/
@[expose] def greenJSetoid : Setoid (Arrow C) where
  r f g := GreenJ f.hom g.hom
  iseqv := ⟨fun f ↦ GreenJ.refl f.hom, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Relation characterization for `PaperLib.CategoryTheory.greenJSetoid`. -/
@[simp, grind =] theorem greenJSetoid_rel_iff {f g : Arrow C} :
    (greenJSetoid C).r f g ↔ principalTwoSidedIdeal f.hom = principalTwoSidedIdeal g.hom := Iff.rfl

end PrincipalIdealsAndGreens

/-! ### 3. Maximal principal right ideals, atoms, chains, transversals, and equidivisibility -/

section AtomsTransversalsAndEquidivisibility

variable {C : Type u} [Category.{v} C]
/-- A morphism `a : X ⟶ Y` generates a *maximal principal right ideal* if
$a\mathcal{C} \subsetneq \mathbf{r}(a)\mathcal{C}$ and there is no principal right ideal strictly
between $a\mathcal{C}$ and $\mathbf{r}(a)\mathcal{C}$. -/
@[expose] def IsMaximalPrincipalRightIdeal {X Y : C} (a : X ⟶ Y) : Prop :=
  principalRightIdeal a < principalRightIdeal (𝟙 Y) ∧
    ∀ ⦃Z W : C⦄ (b : Z ⟶ W), principalRightIdeal a ≤ principalRightIdeal b →
      principalRightIdeal a = principalRightIdeal b ∨
        principalRightIdeal b = principalRightIdeal (𝟙 Y)
/-- Definitional formula for `PaperLib.CategoryTheory.IsMaximalPrincipalRightIdeal`. -/
theorem isMaximalPrincipalRightIdeal_def {X Y : C} (a : X ⟶ Y) :
    IsMaximalPrincipalRightIdeal a =
      (principalRightIdeal a < principalRightIdeal (𝟙 Y) ∧
        ∀ ⦃Z W : C⦄ (b : Z ⟶ W), principalRightIdeal a ≤ principalRightIdeal b →
          principalRightIdeal a = principalRightIdeal b ∨
            principalRightIdeal b = principalRightIdeal (𝟙 Y)) := rfl
/-- Unfolded characterization of `PaperLib.CategoryTheory.IsMaximalPrincipalRightIdeal`. -/
@[grind =] theorem isMaximalPrincipalRightIdeal_iff {X Y : C} {a : X ⟶ Y} :
    IsMaximalPrincipalRightIdeal a ↔
      principalRightIdeal a < principalRightIdeal (𝟙 Y) ∧
        ∀ ⦃Z W : C⦄ (b : Z ⟶ W), principalRightIdeal a ≤ principalRightIdeal b →
          principalRightIdeal a = principalRightIdeal b ∨
            principalRightIdeal b = principalRightIdeal (𝟙 Y) := Iff.rfl
/-- No isomorphism generates a maximal principal right ideal. -/
theorem IsMaximalPrincipalRightIdeal.not_isIso {X Y : C} {a : X ⟶ Y}
    (ha : IsMaximalPrincipalRightIdeal a) : ¬ IsIso a := fun _ ↦
  ha.1.ne (principalRightIdeal_isIso a)
/-- Green's $\mathcal{R}$-equivalence preserves `IsMaximalPrincipalRightIdeal`. -/
theorem GreenR.isMaximalPrincipalRightIdeal {X₁ Y₁ X₂ Y₂ : C} {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂}
    (h : GreenR a b) (ha : IsMaximalPrincipalRightIdeal a) :
    IsMaximalPrincipalRightIdeal b := by
  have hEq : principalRightIdeal a = principalRightIdeal b := h
  obtain ⟨hY, -, -⟩ := principalRightIdeal_le_iff.mp hEq.le
  subst hY
  exact ⟨hEq ▸ ha.1, fun _ _ c hc ↦ hEq ▸ ha.2 c (hEq.trans_le hc)⟩
/-- Pre-composing `a` with an isomorphism `g` preserves `IsMaximalPrincipalRightIdeal`. -/
@[simp] theorem isMaximalPrincipalRightIdeal_comp_isIso_iff {X Y Z : C} (a : Y ⟶ Z) (g : X ⟶ Y)
    [IsIso g] : IsMaximalPrincipalRightIdeal (g ≫ a) ↔ IsMaximalPrincipalRightIdeal a :=
  ⟨fun h ↦ GreenR.isMaximalPrincipalRightIdeal (principalRightIdeal_comp_isIso a g) h,
    fun h ↦ GreenR.isMaximalPrincipalRightIdeal (principalRightIdeal_comp_isIso a g).symm h⟩
/-- A morphism `a : X ⟶ Y` is an *atom* (irreducible morphism) if it is not an isomorphism and
every factorization `a = c ≫ b` ($a = b \circ c$ in functional order) forces `b` or `c` to be an
isomorphism. -/
@[expose] def IsAtom {X Y : C} (a : X ⟶ Y) : Prop :=
  ¬ IsIso a ∧ ∀ ⦃Z : C⦄ (b : Z ⟶ Y) (c : X ⟶ Z), a = c ≫ b → IsIso b ∨ IsIso c
/-- Definitional formula for `PaperLib.CategoryTheory.IsAtom`. -/
theorem isAtom_def {X Y : C} (a : X ⟶ Y) :
    IsAtom a = (¬ IsIso a ∧ ∀ ⦃Z : C⦄ (b : Z ⟶ Y) (c : X ⟶ Z), a = c ≫ b → IsIso b ∨ IsIso c) :=
  rfl
/-- Unfolded characterization of `PaperLib.CategoryTheory.IsAtom`. -/
@[grind =] theorem isAtom_iff {X Y : C} {a : X ⟶ Y} :
    IsAtom a ↔ ¬ IsIso a ∧ ∀ ⦃Z : C⦄ (b : Z ⟶ Y) (c : X ⟶ Z), a = c ≫ b → IsIso b ∨ IsIso c :=
  Iff.rfl
variable (C) in
/-- The `MorphismProperty C` consisting of all atoms of `C`. -/
@[expose] def atoms : MorphismProperty C := fun _ _ a ↦ IsAtom a
/-- Definitional formula for `PaperLib.CategoryTheory.atoms`. -/
theorem atoms_def : atoms C = fun _ _ a ↦ IsAtom a := rfl
/-- Membership in `atoms C` is equivalent to `IsAtom`. -/
@[simp, grind =] theorem atoms_iff {X Y : C} {a : X ⟶ Y} : atoms C a ↔ IsAtom a := Iff.rfl
/-- Post-composing an atom `a` with an isomorphism `g` ($g \circ a$ in functional order) yields
an atom. -/
theorem IsAtom.comp_isIso {X Y W : C} {a : X ⟶ Y} (ha : IsAtom a) (g : Y ⟶ W) [IsIso g] :
    IsAtom (a ≫ g) := by
  refine ⟨fun hIso ↦ ha.1 ?_, fun Z b c hfac ↦ ?_⟩
  · have : IsIso ((a ≫ g) ≫ inv g) := inferInstance
    simpa using this
  · rcases ha.2 (b ≫ inv g) c (by simpa [Category.assoc] using hfac =≫ inv g) with hb | hc
    · have : IsIso ((b ≫ inv g) ≫ g) := inferInstance
      exact Or.inl (by simpa using this)
    · exact Or.inr hc
/-- Pre-composing an atom `a` with an isomorphism `g` ($a \circ g$ in functional order) yields
an atom. -/
theorem IsAtom.isIso_comp {W X Y : C} {a : X ⟶ Y} (ha : IsAtom a) (g : W ⟶ X) [IsIso g] :
    IsAtom (g ≫ a) := by
  refine ⟨fun hIso ↦ ha.1 ?_, fun Z b c hfac ↦ ?_⟩
  · have : IsIso (inv g ≫ (g ≫ a)) := inferInstance
    simpa using this
  · rcases ha.2 b (inv g ≫ c) (by simpa [Category.assoc] using inv g ≫= hfac) with hb | hc
    · exact Or.inl hb
    · have : IsIso (g ≫ (inv g ≫ c)) := inferInstance
      exact Or.inr (by simpa using this)
/-- Post-composing with an isomorphism preserves `IsAtom`. -/
@[simp] theorem isAtom_comp_isIso_iff {X Y W : C} (a : X ⟶ Y) (g : Y ⟶ W) [IsIso g] :
    IsAtom (a ≫ g) ↔ IsAtom a :=
  ⟨fun h ↦ by simpa using h.comp_isIso (inv g), fun h ↦ h.comp_isIso g⟩
/-- Pre-composing with an isomorphism preserves `IsAtom`. -/
@[simp] theorem isAtom_isIso_comp_iff {W X Y : C} (g : W ⟶ X) [IsIso g] (a : X ⟶ Y) :
    IsAtom (g ≫ a) ↔ IsAtom a :=
  ⟨fun h ↦ by simpa using h.isIso_comp (inv g), fun h ↦ h.isIso_comp g⟩
/-- The morphism property `atoms C` respects isomorphisms on both sides. -/
@[expose] instance instRespectsIsoAtoms : (atoms C).RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf ↦ hf.isIso_comp e.hom)
    (fun e _ hf ↦ hf.comp_isIso e.hom)
/-- A morphism in `Cᵒᵖ` is an atom if and only if its underlying morphism in `C` is an atom. -/
@[simp] theorem isAtom_op_iff {X Y : Cᵒᵖ} {a : X ⟶ Y} : IsAtom a ↔ IsAtom a.unop := by
  refine ⟨fun ⟨hni, hfac⟩ ↦ ⟨fun _h ↦ hni (inferInstanceAs (IsIso a.unop.op)), fun Z b c h ↦ ?_⟩,
    fun ⟨hni, hfac⟩ ↦ ⟨fun _h ↦ hni (inferInstanceAs (IsIso a.unop)), fun Z b c h ↦ ?_⟩⟩
  · rcases hfac c.op b.op (Quiver.Hom.unop_inj h) with hc | hb
    · exact Or.inr (inferInstanceAs (IsIso c.op.unop))
    · exact Or.inl (inferInstanceAs (IsIso b.op.unop))
  · rcases hfac c.unop b.unop (congrArg Quiver.Hom.unop h) with hc | hb
    · exact Or.inr (inferInstanceAs (IsIso c.unop.op))
    · exact Or.inl (inferInstanceAs (IsIso b.unop.op))
/-- The opposite of `atoms C` is `atoms Cᵒᵖ`. -/
@[simp] theorem atoms_op : (atoms C).op = atoms Cᵒᵖ := by
  ext X Y a
  exact isAtom_op_iff.symm

/-! #### Typed morphism chains in `Quiver.Path` -/
/-- Predicate asserting that every edge along a typed morphism chain `p : Quiver.Path X Y`
belongs to `P : MorphismProperty C`. -/
@[expose] def MorphismProperty.AllEdges (P : MorphismProperty C) {X : C} :
    ∀ {Y : C}, Path X Y → Prop
  | _, .nil => True
  | _, .cons p e => MorphismProperty.AllEdges P p ∧ P e
/-- The empty path vacuously satisfies `MorphismProperty.AllEdges`. -/
@[simp] theorem MorphismProperty.allEdges_nil (P : MorphismProperty C) (X : C) :
    MorphismProperty.AllEdges P (.nil : Path X X) := trivial
/-- Extending a path by an edge satisfies `AllEdges` iff both the prefix and the edge satisfy
the property. -/
@[simp, grind =]
theorem MorphismProperty.allEdges_cons (P : MorphismProperty C) {X Y Z : C} (p : Path X Y)
    (e : Y ⟶ Z) :
    MorphismProperty.AllEdges P (p.cons e) ↔ MorphismProperty.AllEdges P p ∧ P e := Iff.rfl
/-- A singleton path `e.toPath` satisfies `AllEdges P` if and only if `P e` holds. -/
@[simp, grind =]
theorem MorphismProperty.allEdges_toPath (P : MorphismProperty C) {X Y : C} (e : X ⟶ Y) :
    MorphismProperty.AllEdges P e.toPath ↔ P e := by
  simp [Quiver.Hom.toPath]
/-- Path concatenation satisfies `AllEdges P` if and only if both factors satisfy `AllEdges P`. -/
@[simp, grind =]
theorem MorphismProperty.allEdges_comp (P : MorphismProperty C) {X Y Z : C} (p : Path X Y)
    (q : Path Y Z) :
    MorphismProperty.AllEdges P (p.comp q) ↔
      MorphismProperty.AllEdges P p ∧ MorphismProperty.AllEdges P q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Path.comp_cons, allEdges_cons, ih, allEdges_cons, and_assoc]
/-- Monotonicity of `MorphismProperty.AllEdges` in the morphism property. -/
theorem MorphismProperty.AllEdges.mono {P Q : MorphismProperty C} (hPQ : P ≤ Q) {X Y : C}
    {p : Path X Y} (hp : MorphismProperty.AllEdges P p) : MorphismProperty.AllEdges Q p := by
  induction p with
  | nil => trivial
  | cons p e ih => exact ⟨ih hp.1, hPQ e hp.2⟩
/-- A path of length `0` evaluates under `composePath` to `eqToHom` of its endpoint equality. -/
theorem composePath_eq_eqToHom_of_length_eq_zero {X Y : C} {p : Path X Y} (hp : p.length = 0) :
    composePath p = eqToHom (Path.eq_of_length_zero p hp) := by
  cases p with
  | nil => simp
  | cons _ _ => simp at hp
/-- A path of length `1` with `MorphismProperty.AllEdges P p` evaluates under `composePath` to a
morphism in `P`. -/
theorem MorphismProperty.AllEdges.prop_composePath_of_length_eq_one {P : MorphismProperty C}
    {X Y : C} {p : Path X Y} (hp : MorphismProperty.AllEdges P p) (hlen : p.length = 1) :
    P (composePath p) := by
  cases p with
  | nil => simp at hlen
  | cons p' e =>
    have hp0 : p'.length = 0 := Nat.succ.inj hlen
    have hX := Path.eq_of_length_zero p' hp0
    subst hX
    rw [Path.eq_nil_of_length_zero p' hp0]
    simpa using hp.2
private lemma exists_path_comp_of_length_eq_add {X Y : C} (p : Path X Y) {n m : ℕ}
    (hlen : p.length = n + m) :
    ∃ (Z : C) (p₁ : Path X Z) (p₂ : Path Z Y),
      p = p₁.comp p₂ ∧ p₁.length = n ∧ p₂.length = m := by
  induction m generalizing Y with
  | zero => exact ⟨Y, p, .nil, rfl, by simpa using hlen, rfl⟩
  | succ m ih =>
    cases p with
    | nil => simp at hlen
    | cons p' e =>
      have hlen' : p'.length = n + m := by simp only [Path.length_cons] at hlen; omega
      obtain ⟨Z, p₁, p₂, rfl, hp₁, hp₂⟩ := ih p' hlen'
      exact ⟨Z, p₁, p₂.cons e, rfl, hp₁, by simp [hp₂]⟩
/-- Any typed morphism chain `p : Path X Y` of length `n + m` with all edges in `P` splits into a
prefix `p₁ : Path X Z` of length `n` and a suffix `p₂ : Path Z Y` of length `m`, both having all
edges in `P` and composing under `composePath` to `composePath p`. -/
theorem MorphismProperty.AllEdges.exists_split_of_length_eq_add {P : MorphismProperty C}
    {X Y : C} {p : Path X Y} (hp : MorphismProperty.AllEdges P p) {n m : ℕ}
    (hlen : p.length = n + m) :
    ∃ (Z : C) (p₁ : Path X Z) (p₂ : Path Z Y),
      p = p₁.comp p₂ ∧ p₁.length = n ∧ p₂.length = m ∧
        MorphismProperty.AllEdges P p₁ ∧ MorphismProperty.AllEdges P p₂ ∧
          composePath p = composePath p₁ ≫ composePath p₂ := by
  obtain ⟨Z, p₁, p₂, rfl, hp₁, hp₂⟩ := exists_path_comp_of_length_eq_add p hlen
  obtain ⟨ha₁, ha₂⟩ := (MorphismProperty.allEdges_comp P p₁ p₂).mp hp
  exact ⟨Z, p₁, p₂, rfl, hp₁, hp₂, ha₁, ha₂, composePath_comp p₁ p₂⟩
/-- If every edge of `p : Path X Y` belongs to `P`, then `composePath p` belongs to
`P.multiplicativeClosure`. -/
theorem MorphismProperty.AllEdges.composePath_mem_multiplicativeClosure {P : MorphismProperty C}
    {X Y : C} {p : Path X Y} (hp : MorphismProperty.AllEdges P p) :
    P.multiplicativeClosure (composePath p) := by
  induction p with
  | nil => exact .id X
  | cons p e ih => exact .comp_of (composePath p) e (ih hp.1) hp.2
/-- A morphism `f : X ⟶ Y` belongs to `P.multiplicativeClosure` if and only if it is the
evaluation `composePath p` of a typed morphism chain `p : Path X Y` whose edges all lie in `P`. -/
theorem MorphismProperty.multiplicativeClosure_iff_exists_path (P : MorphismProperty C)
    {X Y : C} (f : X ⟶ Y) :
    P.multiplicativeClosure f ↔
      ∃ p : Path X Y, MorphismProperty.AllEdges P p ∧ composePath p = f := by
  refine ⟨fun hf ↦ ?_,
    fun ⟨p, hp, hEq⟩ ↦ hEq ▸ MorphismProperty.AllEdges.composePath_mem_multiplicativeClosure hp⟩
  induction hf with
  | of g hg =>
    exact ⟨g.toPath, (MorphismProperty.allEdges_toPath P g).mpr hg, composePath_toPath g⟩
  | id Z => exact ⟨.nil, trivial, rfl⟩
  | comp_of g h _ hh ih =>
    obtain ⟨p, hp, rfl⟩ := ih
    exact ⟨p.cons h, ⟨hp, hh⟩, rfl⟩

/-! #### Maximal principal right ideal transversals -/
/-- A morphism property `X : MorphismProperty C` is a *transversal of maximal principal right
ideals* if every morphism in `X` generates a maximal principal right ideal and every maximal
principal right ideal is generated by a unique arrow in `X`. -/
@[expose] def IsMaximalRightIdealTransversal (X : MorphismProperty C) : Prop :=
  (∀ ⦃A B : C⦄ (x : A ⟶ B), X x → IsMaximalPrincipalRightIdeal x) ∧
    (∀ ⦃A B : C⦄ (a : A ⟶ B), IsMaximalPrincipalRightIdeal a →
      ∃! e : Arrow C, X e.hom ∧ principalRightIdeal a = principalRightIdeal e.hom)
/-- Definitional formula for `PaperLib.CategoryTheory.IsMaximalRightIdealTransversal`. -/
theorem isMaximalRightIdealTransversal_def (X : MorphismProperty C) :
    IsMaximalRightIdealTransversal X =
      ((∀ ⦃A B : C⦄ (x : A ⟶ B), X x → IsMaximalPrincipalRightIdeal x) ∧
        (∀ ⦃A B : C⦄ (a : A ⟶ B), IsMaximalPrincipalRightIdeal a →
          ∃! e : Arrow C, X e.hom ∧ principalRightIdeal a = principalRightIdeal e.hom)) := rfl
private lemma principalRightIdeal_eq_of_arrow_mk_eq {A₁ B₁ A₂ B₂ : C}
    {x₁ : A₁ ⟶ B₁} {x₂ : A₂ ⟶ B₂} (h : Arrow.mk x₁ = Arrow.mk x₂) :
    principalRightIdeal x₁ = principalRightIdeal x₂ := by
  obtain ⟨rfl, rfl, hx⟩ := (Arrow.mk_eq_mk_iff x₁ x₂).mp h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hx
  rw [hx]
/-- Explicit three-part characterization of `IsMaximalRightIdealTransversal`:
(1) every element of `X` generates a maximal principal right ideal;
(2) every maximal principal right ideal $a\mathcal{C}$ (with `a : A ⟶ B`) is generated by some
`x : A' ⟶ B` in `X` sharing codomain `B`;
(3) distinct arrows in `X` generate distinct principal right ideals. -/
theorem isMaximalRightIdealTransversal_iff (X : MorphismProperty C) :
    IsMaximalRightIdealTransversal X ↔
      (∀ ⦃A B : C⦄ (x : A ⟶ B), X x → IsMaximalPrincipalRightIdeal x) ∧
      (∀ ⦃A B : C⦄ (a : A ⟶ B), IsMaximalPrincipalRightIdeal a →
        ∃ (A' : C) (x : A' ⟶ B), X x ∧ principalRightIdeal a = principalRightIdeal x) ∧
      (∀ ⦃A₁ B₁ A₂ B₂ : C⦄ (x₁ : A₁ ⟶ B₁) (x₂ : A₂ ⟶ B₂),
        X x₁ → X x₂ → principalRightIdeal x₁ = principalRightIdeal x₂ →
          Arrow.mk x₁ = Arrow.mk x₂) := by
  refine ⟨fun ⟨hmax, hex⟩ ↦ ⟨hmax, ?_, ?_⟩, fun ⟨hmax, hex, huniq⟩ ↦ ⟨hmax, ?_⟩⟩
  · intro A B a ha
    obtain ⟨e, ⟨hXe, hEq⟩, -⟩ := hex a ha
    rcases e with ⟨A', B', x⟩
    obtain ⟨hB, -, -⟩ := principalRightIdeal_le_iff.mp hEq.le
    subst hB; exact ⟨A', x, hXe, hEq⟩
  · intro A₁ B₁ A₂ B₂ x₁ x₂ hx₁ hx₂ hEq
    obtain ⟨e, -, he⟩ := hex x₁ (hmax x₁ hx₁)
    exact (he (Arrow.mk x₁) ⟨hx₁, rfl⟩).trans (he (Arrow.mk x₂) ⟨hx₂, hEq⟩).symm
  · intro A B a ha
    obtain ⟨A', x, hx, hEq⟩ := hex a ha
    refine ⟨Arrow.mk x, ⟨hx, hEq⟩, fun e ⟨hXe, hEq'⟩ ↦ ?_⟩
    rw [← Arrow.mk_eq e]
    exact huniq e.hom x hXe hx (hEq'.symm.trans hEq)
/-- Every category `C` admits a transversal of maximal principal right ideals. -/
theorem exists_isMaximalRightIdealTransversal (C : Type u) [Category.{v} C] :
    ∃ X : MorphismProperty C, IsMaximalRightIdealTransversal X := by
  let M := {e : Arrow C // IsMaximalPrincipalRightIdeal e.hom}
  let s : Setoid M :=
    { r := fun u v ↦ principalRightIdeal u.1.hom = principalRightIdeal v.1.hom
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  let X : MorphismProperty C :=
    fun _ _ x ↦ ∃ q : _root_.Quotient s, Arrow.mk x = (_root_.Quotient.out q).1
  refine ⟨X, (isMaximalRightIdealTransversal_iff X).mpr ⟨?_, ?_, ?_⟩⟩
  · rintro A B x ⟨q, hq⟩
    have hmk : Arrow.mk x = Arrow.mk (_root_.Quotient.out q).1.hom := by simpa using hq
    exact GreenR.isMaximalPrincipalRightIdeal
      (principalRightIdeal_eq_of_arrow_mk_eq hmk).symm (_root_.Quotient.out q).2
  · intro A B a ha
    let q : _root_.Quotient s := _root_.Quotient.mk s ⟨Arrow.mk a, ha⟩
    let u : M := _root_.Quotient.out q
    have hrel : principalRightIdeal u.1.hom = principalRightIdeal a :=
      _root_.Quotient.exact (_root_.Quotient.out_eq q)
    rcases h_eq : u.1 with ⟨A', B', x⟩
    have hmk_u : Arrow.mk x = u.1 := h_eq.symm
    have hEq_x : principalRightIdeal a = principalRightIdeal x := by
      rw [← hrel, principalRightIdeal_eq_of_arrow_mk_eq (by simpa using hmk_u.symm)]
    obtain ⟨hB, -, -⟩ := principalRightIdeal_le_iff.mp hEq_x.le
    subst hB; exact ⟨A', x, ⟨q, hmk_u⟩, hEq_x⟩
  · rintro A₁ B₁ A₂ B₂ x₁ x₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hEq
    have h₁ : principalRightIdeal (_root_.Quotient.out q₁).1.hom = principalRightIdeal x₁ :=
      principalRightIdeal_eq_of_arrow_mk_eq (by simpa using hq₁.symm)
    have h₂ : principalRightIdeal (_root_.Quotient.out q₂).1.hom = principalRightIdeal x₂ :=
      principalRightIdeal_eq_of_arrow_mk_eq (by simpa using hq₂.symm)
    have hq_eq : q₁ = q₂ := by
      rw [← _root_.Quotient.out_eq q₁, ← _root_.Quotient.out_eq q₂]
      exact _root_.Quotient.sound (s := s) (h₁.trans (hEq.trans h₂.symm))
    exact hq₁.trans (hq_eq ▸ hq₂.symm)

/-! #### Equidivisibility -/
/-- A category `C` is *equidivisible* if every commuting square $a \circ b = c \circ d$
(`b ≫ a = d ≫ c` in diagrammatical order) admits a diagonal filler in one of the two directions:
either `a = u ≫ c` and `d = b ≫ u` ($a = c u$, $d = u b$) or `c = v ≫ a` and `b = d ≫ v`
($c = a v$, $b = v d$). -/
class IsEquidivisibleCategory (C : Type u) [Category.{v} C] : Prop where
  /-- Every equality `b ≫ a = d ≫ c` admits a mediating morphism `u : X₁ ⟶ X₂` or `v : X₂ ⟶ X₁`. -/
  equidivisible : ∀ ⦃W X₁ X₂ Y : C⦄ (a : X₁ ⟶ Y) (b : W ⟶ X₁) (c : X₂ ⟶ Y) (d : W ⟶ X₂),
    b ≫ a = d ≫ c →
      (∃ u : X₁ ⟶ X₂, a = u ≫ c ∧ d = b ≫ u) ∨ (∃ v : X₂ ⟶ X₁, c = v ≫ a ∧ b = d ≫ v)
/-- Unfolded characterization of `PaperLib.CategoryTheory.IsEquidivisibleCategory`. -/
theorem isEquidivisibleCategory_iff :
    IsEquidivisibleCategory C ↔
      ∀ ⦃W X₁ X₂ Y : C⦄ (a : X₁ ⟶ Y) (b : W ⟶ X₁) (c : X₂ ⟶ Y) (d : W ⟶ X₂),
        b ≫ a = d ≫ c →
          (∃ u : X₁ ⟶ X₂, a = u ≫ c ∧ d = b ≫ u) ∨ (∃ v : X₂ ⟶ X₁, c = v ≫ a ∧ b = d ≫ v) :=
  ⟨fun h ↦ h.equidivisible, fun h ↦ ⟨h⟩⟩
/-- Every groupoid is an equidivisible category. -/
@[expose] instance (priority := 100) instIsEquidivisibleCategoryOfGroupoid (G : Type u)
    [Groupoid.{v} G] : IsEquidivisibleCategory G where
  equidivisible _ _ _ _ a _ c _ h :=
    Or.inl ⟨a ≫ inv c, by simp, by simp [← Category.assoc, h]⟩
/-- Equidivisibility is preserved on passing to the opposite category `Cᵒᵖ`. -/
@[expose] instance instIsEquidivisibleCategoryOp [IsEquidivisibleCategory C] :
    IsEquidivisibleCategory Cᵒᵖ where
  equidivisible _ _ _ _ a b c d h := by
    rcases IsEquidivisibleCategory.equidivisible b.unop a.unop d.unop c.unop
        (congrArg Quiver.Hom.unop h) with ⟨u, hb, hc⟩ | ⟨v, hd, ha⟩
    · exact Or.inr ⟨u.op, Quiver.Hom.unop_inj hc, Quiver.Hom.unop_inj hb⟩
    · exact Or.inl ⟨v.op, Quiver.Hom.unop_inj ha, Quiver.Hom.unop_inj hd⟩
/-- `Cᵒᵖ` is equidivisible if and only if `C` is equidivisible. -/
theorem isEquidivisibleCategory_op_iff :
    IsEquidivisibleCategory Cᵒᵖ ↔ IsEquidivisibleCategory C := by
  refine ⟨fun _ ↦ ⟨fun _ _ _ _ a b c d h ↦ ?_⟩, fun _ ↦ inferInstance⟩
  rcases IsEquidivisibleCategory.equidivisible b.op a.op d.op c.op
      (congrArg Quiver.Hom.op h) with ⟨u, hb, hc⟩ | ⟨v, hd, ha⟩
  · exact Or.inr ⟨u.unop, Quiver.Hom.op_inj hc, Quiver.Hom.op_inj hb⟩
  · exact Or.inl ⟨v.unop, Quiver.Hom.op_inj ha, Quiver.Hom.op_inj hd⟩

end AtomsTransversalsAndEquidivisibility

/-! ### 4. Concrete nontrivial benchmarks on `SingleObj (Multiplicative ℕ)` -/

section SingleObjBenchmarks

/-- The endomorphism monoid of the unique object of `SingleObj (Multiplicative ℕ)` is nontrivial. -/
theorem nontrivial_end_singleObj_multiplicative_nat :
    Nontrivial (End (SingleObj.star (Multiplicative ℕ))) :=
  ⟨SingleObj.toEnd (Multiplicative ℕ) (Multiplicative.ofAdd 0),
    SingleObj.toEnd (Multiplicative ℕ) (Multiplicative.ofAdd 1),
    fun h ↦ by
      have h' : (0 : ℕ) = 1 :=
        Multiplicative.ofAdd.injective ((SingleObj.toEnd (Multiplicative ℕ)).injective h)
      omega⟩
private def homToNat {X Y : SingleObj (Multiplicative ℕ)} (f : X ⟶ Y) : ℕ :=
  Multiplicative.toAdd (show Multiplicative ℕ from f)
private def natToHom {X Y : SingleObj (Multiplicative ℕ)} (n : ℕ) : X ⟶ Y :=
  (Multiplicative.ofAdd n : Multiplicative ℕ)
private lemma homToNat_injective {X Y : SingleObj (Multiplicative ℕ)} :
    Function.Injective (homToNat (X := X) (Y := Y)) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective h
private lemma homToNat_natToHom {X Y : SingleObj (Multiplicative ℕ)} (n : ℕ) :
    homToNat (natToHom (X := X) (Y := Y) n) = n := rfl
private lemma homToNat_id (X : SingleObj (Multiplicative ℕ)) : homToNat (𝟙 X) = 0 := rfl
private lemma homToNat_comp {X Y Z : SingleObj (Multiplicative ℕ)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homToNat (f ≫ g) = homToNat g + homToNat f :=
  toAdd_mul (show Multiplicative ℕ from g) (show Multiplicative ℕ from f)
/-- The rank-1 free monoid category `SingleObj (Multiplicative ℕ)` is equidivisible. -/
@[expose] instance instIsEquidivisibleCategorySingleObjMultiplicativeNat :
    IsEquidivisibleCategory (SingleObj (Multiplicative ℕ)) where
  equidivisible _ _ _ _ a b c d h := by
    have hadd : homToNat a + homToNat b = homToNat c + homToNat d := by
      simpa only [homToNat_comp] using congrArg homToNat h
    rcases le_total (homToNat c) (homToNat a) with hca | hac
    · refine Or.inl ⟨natToHom (homToNat a - homToNat c),
        homToNat_injective ?_, homToNat_injective ?_⟩
      · rw [homToNat_comp, homToNat_natToHom]; omega
      · rw [homToNat_comp, homToNat_natToHom]; omega
    · refine Or.inr ⟨natToHom (homToNat c - homToNat a),
        homToNat_injective ?_, homToNat_injective ?_⟩
      · rw [homToNat_comp, homToNat_natToHom]; omega
      · rw [homToNat_comp, homToNat_natToHom]; omega
private lemma singleObj_multiplicative_nat_isIso_iff
    (a : SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) :
    IsIso a ↔ a = Multiplicative.ofAdd 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hab, -⟩
    have h0 : homToNat b + homToNat a = 0 := by
      simpa only [homToNat_comp, homToNat_id] using congrArg homToNat hab
    exact homToNat_injective (by change homToNat a = 0; omega)
  · rintro rfl
    change IsIso (𝟙 (SingleObj.star (Multiplicative ℕ)))
    infer_instance
/-- In `SingleObj (Multiplicative ℕ)`, the unique atom is `Multiplicative.ofAdd 1`. -/
theorem singleObj_multiplicative_nat_isAtom_iff
    (a : SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) :
    IsAtom a ↔ a = Multiplicative.ofAdd 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hni, hfac⟩
    rw [singleObj_multiplicative_nat_isIso_iff] at hni
    have hne0 : homToNat a ≠ 0 := fun h0 ↦ hni (homToNat_injective h0)
    by_contra hne1
    have hne1' : homToNat a ≠ 1 := fun h1 ↦ hne1 (homToNat_injective h1)
    let b := natToHom (X := SingleObj.star (Multiplicative ℕ))
      (Y := SingleObj.star (Multiplicative ℕ)) 1
    let c := natToHom (X := SingleObj.star (Multiplicative ℕ))
      (Y := SingleObj.star (Multiplicative ℕ)) (homToNat a - 1)
    have ha_eq : a = c ≫ b := homToNat_injective (by
      rw [homToNat_comp, homToNat_natToHom, homToNat_natToHom]; omega)
    rcases hfac b c ha_eq with hb | hc
    · have : (1 : ℕ) = 0 := congrArg homToNat ((singleObj_multiplicative_nat_isIso_iff b).mp hb)
      omega
    · have : homToNat a - 1 = 0 :=
        congrArg homToNat ((singleObj_multiplicative_nat_isIso_iff c).mp hc)
      omega
  · rintro rfl
    refine ⟨fun h ↦ ?_, fun _ b c h ↦ ?_⟩
    · have : (1 : ℕ) = 0 := congrArg homToNat ((singleObj_multiplicative_nat_isIso_iff _).mp h)
      omega
    · have hadd : 1 = homToNat b + homToNat c := by
        have h' := congrArg homToNat h
        rw [homToNat_comp] at h'
        exact h'
      rcases Nat.eq_zero_or_pos (homToNat b) with hb0 | hbpos
      · exact Or.inl ((singleObj_multiplicative_nat_isIso_iff b).mpr (homToNat_injective hb0))
      · exact Or.inr ((singleObj_multiplicative_nat_isIso_iff c).mpr
          (homToNat_injective (by change homToNat c = 0; omega)))
/-- Although `SingleObj (Multiplicative ℕ) × SingleObj (Multiplicative ℕ)` is cancellative,
it is not equidivisible: the commuting coordinate generators `(1, 0)` and `(0, 1)` admit no
mediating morphism in either direction. -/
theorem not_isEquidivisibleCategory_prod_singleObj_multiplicative_nat :
    ¬ IsEquidivisibleCategory
        (SingleObj (Multiplicative ℕ) × SingleObj (Multiplicative ℕ)) := by
  intro hEq
  let S := SingleObj.star (Multiplicative ℕ)
  let X₀ : SingleObj (Multiplicative ℕ) × SingleObj (Multiplicative ℕ) := (S, S)
  let e₁ : X₀ ⟶ X₀ := (natToHom 1, natToHom 0)
  let e₂ : X₀ ⟶ X₀ := (natToHom 0, natToHom 1)
  have hcomm : e₂ ≫ e₁ = e₁ ≫ e₂ := Prod.ext
    (homToNat_injective (by rw [prod_comp_fst, prod_comp_fst, homToNat_comp, homToNat_comp]; rfl))
    (homToNat_injective (by rw [prod_comp_snd, prod_comp_snd, homToNat_comp, homToNat_comp]; omega))
  rcases hEq.equidivisible e₁ e₂ e₂ e₁ hcomm with ⟨u, hu, -⟩ | ⟨v, hv, -⟩
  · have hsnd : 0 = 1 + homToNat u.2 := by
      have h' := congrArg (fun f : X₀ ⟶ X₀ ↦ homToNat f.2) hu
      dsimp only [e₁, e₂] at h'
      rw [prod_comp_snd, homToNat_comp, homToNat_natToHom, homToNat_natToHom] at h'
      exact h'
    omega
  · have hfst : 0 = 1 + homToNat v.1 := by
      have h' := congrArg (fun f : X₀ ⟶ X₀ ↦ homToNat f.1) hv
      dsimp only [e₁, e₂] at h'
      rw [prod_comp_fst, homToNat_comp, homToNat_natToHom, homToNat_natToHom] at h'
      exact h'
    omega

end SingleObjBenchmarks

end PaperLib.CategoryTheory
