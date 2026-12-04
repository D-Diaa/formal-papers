module

public import PaperLib.CategoryTheory.FiberedCategory.BeckChevalley
public import TauCeti.Algebra.Category.GradedVectorSpace.LaurentK0
public import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Resolving.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Triangulated

import PaperLib.CategoryTheory.Adjunction.OverAdjunction
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import TauCeti.Algebra.Category.GradedVectorSpace.Basic
import TauCeti.Algebra.Polynomial.Laurent.AEval
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Specialization
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Exact.Graded.Basic
import TauCeti.CategoryTheory.Exact.Graded.FullSubcategory
import TauCeti.CategoryTheory.GrothendieckGroup.Exact
import TauCeti.CategoryTheory.GrothendieckGroup.Graded
import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.Basic
import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.FullSubcategory
import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated

/-!
# Slice Beck–Chevalley Squares, Monic Adjunctions, and Laurent-Graded `K₀` Interoperability

This module bridges slice Beck–Chevalley base-change transformations and monic slice adjunctions
(`PaperLib.CategoryTheory.Over.mapTwoSquare`, `PaperLib.CategoryTheory.Over.beckChevalley`,
`PaperLib.CategoryTheory.Over.beckChevalleyNatIso`,
`PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono`,
`PaperLib.CategoryTheory.Over.full_map_iff_mono`, and
`PaperLib.CategoryTheory.Over.isIso_mapPullbackAdj_unit_iff_mono`) with Laurent-graded
triangulated Grothendieck groups `TauCeti.LaurentTriangulatedK0`, Laurent-graded exact
Grothendieck groups `TauCeti.LaurentK0`, and shift-stable resolving subcategories via
`TauCeti.GradedExactStructure.IsResolving.laurentResolutionEquiv`.

Because a slice category `Over S` is not preadditive in general (for a non-terminal base `S`,
initial and terminal slice objects need not coincide), the bridge operates through two complementary
categorical channels without assuming `[Preadditive (Over S)]`:

1. **Slice realization functors** `Φ : Over S ⥤ D` into pretriangulated categories `(D, e)` or
   graded exact categories `(D, E)`, where slice natural isomorphisms from
   `PaperLib.CategoryTheory.Over.beckChevalleyNatIso h` (for pullback squares
   `h : IsPullback t l r b`) and from the adjunction unit `(Over.mapPullbackAdj f).unit` (for
   monomorphisms `f : X ⟶ Y`) induce exact equalities of classes in `LaurentTriangulatedK0` and
   `LaurentK0`, intertwine the `ℤ[T, T⁻¹]`-action and specializations at `ε : ℤˣ`, and transport
   resolving-subcategory Euler classes.
2. **Categorical pushforward/pullback functors** between pretriangulated or graded exact categories
   satisfying a Beck–Chevalley natural isomorphism `t^* ⋙ l_* ≅ r_* ⋙ b^*` or a monic unit
   isomorphism `𝟭 D_X ≅ f_* ⋙ f^*`, inducing `ℤ[T, T⁻¹]`-linear commutative base-change squares,
   vertical and horizontal pasting coherence, split monomorphisms and retractions on
   `LaurentTriangulatedK0` and `LaurentK0`, and `ℤ[T, T⁻¹]`-bilinear projection-formula identities
   via Laurent lifts of `TauCeti.TriangulatedK0.map₂` and `TauCeti.ExactK0.map₂`.

All results are proved completely under standard Lean axioms.

## Main definitions

- `CategoryTheory.LaurentK0BeckChevInterop.overMapPullbackUnitIsoOfMono`: canonical unit natural
  isomorphism `𝟭 (Over X) ≅ Over.map f ⋙ Over.pullback f` for a monomorphism `f : X ⟶ Y`.
- `CategoryTheory.LaurentK0BeckChevInterop.overMapPullbackUnitIsoOfFullMap`: equivalent unit natural
  isomorphism constructed from `[(Over.map f).Full]` via
  `PaperLib.CategoryTheory.Over.full_map_iff_mono`.
- `CategoryTheory.LaurentK0BeckChevInterop.laurentTriangulatedK0Map2`: `ℤ[T, T⁻¹]`-bilinear lift of
  `TauCeti.TriangulatedK0.map₂` to `TauCeti.LaurentTriangulatedK0`.
- `CategoryTheory.LaurentK0BeckChevInterop.laurentK0Map2`: `ℤ[T, T⁻¹]`-bilinear lift of
  `TauCeti.ExactK0.map₂` to `TauCeti.LaurentK0`.

## Main results

- `CategoryTheory.LaurentK0BeckChevInterop.overBeckChevalley_pastingComposition_simp`: vertical and
  horizontal pasting coherence for `PaperLib.CategoryTheory.Over.beckChevalley` and
  `PaperLib.CategoryTheory.Over.mapTwoSquare`, paired with `IsPullback` pasting invertibility and
  base-change pasting on `LaurentTriangulatedK0.map` and `LaurentK0.map`.
- `CategoryTheory.LaurentK0BeckChevInterop.overFullyFaithfulMapOfMono_sliceK0_pullback`: slice `K₀`
  pullback retraction `[Φ(f^* f_! A)] = [Φ(A)]` on `LaurentTriangulatedK0` (with graded exact,
  specialization, resolving Euler-class, and categorical retraction companions).
- `CategoryTheory.LaurentK0BeckChevInterop.overBeckChevalley_iso_projectionFormula_compat`:
  compatibility of an invertible slice Beck–Chevalley square
  `PaperLib.CategoryTheory.Over.beckChevalleyNatIso h` with `ℤ[T, T⁻¹]`-bilinear pairings on
  `LaurentK0` (accompanied by triangulated, categorical projection formula, and resolving
  Euler-class transport theorems).
- `CategoryTheory.LaurentK0BeckChevInterop.identityPullback_beckChevalleyK0_witness`: concrete
  non-degenerate positive witness on `Bool` and `TauCeti.GradedVectorSpace.finiteExactStructure ℚ`
  with non-vanishing class of `unitFinite ℚ`, accompanied by monic positive (`n ↦ 2 * n`) and
  negative sharpness witnesses (`const_false`, `const 0`).
-/

public section

namespace CategoryTheory.LaurentK0BeckChevInterop

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti
open LaurentPolynomial hiding C

universe w w' w'' w''' v v' v'' v''' u u' u'' u'''

/-! ## Section 1: Beck–Chevalley Pasting Coherence on Slices and Laurent `K₀` Base Change -/

section BeckChevalleyPasting

attribute [local instance] hasPullback_of_right_iso

variable {C : Type u} [Category.{v} C]

/-- For vertically pasted commutative squares `h₁` and `h₂`, the underlying morphism in `C` of
`(PaperLib.CategoryTheory.Over.mapTwoSquare (h₁.vert_comp h₂)).app A` is `𝟙 A.left`. -/
theorem overMapTwoSquare_vert_comp_app_left {W X Y₁ Z₁ Y₂ Z₂ : C}
    {t : W ⟶ X} {l₁ : W ⟶ Y₁} {r₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₁}
    {l₂ : Y₁ ⟶ Y₂} {r₂ : Z₁ ⟶ Z₂} {b : Y₂ ⟶ Z₂}
    (h₁ : CommSq t l₁ r₁ m) (h₂ : CommSq m l₂ r₂ b) (A : Over W) :
    ((PaperLib.CategoryTheory.Over.mapTwoSquare (h₁.vert_comp h₂)).app A).left = 𝟙 A.left :=
  PaperLib.CategoryTheory.Over.mapTwoSquare_app_left (h₁.vert_comp h₂) A

/-- For horizontally pasted commutative squares `h₁` and `h₂`, the underlying morphism in `C` of
`(PaperLib.CategoryTheory.Over.mapTwoSquare (h₁.horiz_comp h₂)).app A` is `𝟙 A.left`. -/
theorem overMapTwoSquare_horiz_comp_app_left {W₁ W₂ X Y₁ Y₂ Z : C}
    {t₁ : W₁ ⟶ W₂} {t₂ : W₂ ⟶ X} {l : W₁ ⟶ Y₁} {m : W₂ ⟶ Y₂} {r : X ⟶ Z}
    {b₁ : Y₁ ⟶ Y₂} {b₂ : Y₂ ⟶ Z}
    (h₁ : CommSq t₁ l m b₁) (h₂ : CommSq t₂ m r b₂) (A : Over W₁) :
    ((PaperLib.CategoryTheory.Over.mapTwoSquare (h₁.horiz_comp h₂)).app A).left = 𝟙 A.left :=
  PaperLib.CategoryTheory.Over.mapTwoSquare_app_left (h₁.horiz_comp h₂) A

/-- Vertical pasting of pullback squares preserves invertibility of
`PaperLib.CategoryTheory.Over.beckChevalley`. -/
theorem isIso_overBeckChevalley_vert_comp {W X Y₁ Z₁ Y₂ Z₂ : C}
    {t : W ⟶ X} {l₁ : W ⟶ Y₁} {r₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₁}
    {l₂ : Y₁ ⟶ Y₂} {r₂ : Z₁ ⟶ Z₂} {b : Y₂ ⟶ Z₂}
    [HasPullbacksAlong t] [HasPullbacksAlong b]
    (h₁ : IsPullback t l₁ r₁ m) (h₂ : IsPullback m l₂ r₂ b) :
    IsIso (PaperLib.CategoryTheory.Over.beckChevalley (h₁.toCommSq.vert_comp h₂.toCommSq)) :=
  (PaperLib.CategoryTheory.Over.isIso_beckChevalley_iff_isPullback
    (h₁.toCommSq.vert_comp h₂.toCommSq)).mpr (h₁.paste_vert h₂)

/-- Horizontal pasting of pullback squares preserves invertibility of
`PaperLib.CategoryTheory.Over.beckChevalley`. -/
theorem isIso_overBeckChevalley_horiz_comp {W₁ W₂ X Y₁ Y₂ Z : C}
    {t₁ : W₁ ⟶ W₂} {t₂ : W₂ ⟶ X} {l : W₁ ⟶ Y₁} {m : W₂ ⟶ Y₂} {r : X ⟶ Z}
    {b₁ : Y₁ ⟶ Y₂} {b₂ : Y₂ ⟶ Z}
    [HasPullbacksAlong t₁] [HasPullbacksAlong t₂] [HasPullbacksAlong b₁] [HasPullbacksAlong b₂]
    (h₁ : IsPullback t₁ l m b₁) (h₂ : IsPullback t₂ m r b₂) :
    IsIso (PaperLib.CategoryTheory.Over.beckChevalley (h₁.toCommSq.horiz_comp h₂.toCommSq)) :=
  (PaperLib.CategoryTheory.Over.isIso_beckChevalley_iff_isPullback
    (h₁.toCommSq.horiz_comp h₂.toCommSq)).mpr (h₁.paste_horiz h₂)

/-- Componentwise vertical pasting decomposition for
`PaperLib.CategoryTheory.Over.beckChevalleyNatIso (h₁.paste_vert h₂)`. -/
@[reassoc]
theorem overBeckChevalleyNatIso_vert_comp_app_comp {W X Y₁ Z₁ Y₂ Z₂ : C}
    {t : W ⟶ X} {l₁ : W ⟶ Y₁} {r₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₁}
    {l₂ : Y₁ ⟶ Y₂} {r₂ : Z₁ ⟶ Z₂} {b : Y₂ ⟶ Z₂}
    [HasPullbacksAlong t] [HasPullbacksAlong m] [HasPullbacksAlong b]
    (h₁ : IsPullback t l₁ r₁ m) (h₂ : IsPullback m l₂ r₂ b) (A : Over X) :
    (PaperLib.CategoryTheory.Over.beckChevalleyNatIso (h₁.paste_vert h₂)).hom.app A ≫
        (Over.pullback b).map ((Over.mapComp r₁ r₂).hom.app A) =
      (Over.mapComp l₁ l₂).hom.app ((Over.pullback t).obj A) ≫
        (Over.map l₂).map
          ((PaperLib.CategoryTheory.Over.beckChevalleyNatIso h₁).hom.app A) ≫
          (PaperLib.CategoryTheory.Over.beckChevalleyNatIso h₂).hom.app ((Over.map r₁).obj A) :=
  PaperLib.CategoryTheory.Over.beckChevalley_vert_comp_app_comp h₁.toCommSq h₂.toCommSq A

/-- Componentwise horizontal pasting decomposition for
`PaperLib.CategoryTheory.Over.beckChevalleyNatIso (h₁.paste_horiz h₂)`. -/
@[reassoc]
theorem overBeckChevalleyNatIso_horiz_comp_app_comp {W₁ W₂ X Y₁ Y₂ Z : C}
    {t₁ : W₁ ⟶ W₂} {t₂ : W₂ ⟶ X} {l : W₁ ⟶ Y₁} {m : W₂ ⟶ Y₂} {r : X ⟶ Z}
    {b₁ : Y₁ ⟶ Y₂} {b₂ : Y₂ ⟶ Z}
    [HasPullbacksAlong t₁] [HasPullbacksAlong t₂] [HasPullbacksAlong b₁] [HasPullbacksAlong b₂]
    (h₁ : IsPullback t₁ l m b₁) (h₂ : IsPullback t₂ m r b₂) (A : Over X) :
    (PaperLib.CategoryTheory.Over.beckChevalleyNatIso (h₁.paste_horiz h₂)).hom.app A ≫
        (Over.pullbackComp b₁ b₂).hom.app ((Over.map r).obj A) =
      (Over.map l).map ((Over.pullbackComp t₁ t₂).hom.app A) ≫
        (PaperLib.CategoryTheory.Over.beckChevalleyNatIso h₁).hom.app ((Over.pullback t₂).obj A) ≫
          (Over.pullback b₁).map
            ((PaperLib.CategoryTheory.Over.beckChevalleyNatIso h₂).hom.app A) :=
  PaperLib.CategoryTheory.Over.beckChevalley_horiz_comp_app_comp h₁.toCommSq h₂.toCommSq A

/-- Vertical and horizontal Beck–Chevalley pasting coherence for
`PaperLib.CategoryTheory.Over.beckChevalley` and `PaperLib.CategoryTheory.Over.mapTwoSquare`:
both pasted `PaperLib.CategoryTheory.Over.beckChevalley` transformations decompose canonically
through the component squares via `Over.mapComp` and `Over.pullbackComp`, while both pasted
`PaperLib.CategoryTheory.Over.mapTwoSquare` transformations have identity underlying morphisms. -/
theorem overBeckChevalley_pastingComposition_simp
    {W X Y₁ Z₁ Y₂ Z₂ : C}
    {t : W ⟶ X} {l₁ : W ⟶ Y₁} {r₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₁}
    {l₂ : Y₁ ⟶ Y₂} {r₂ : Z₁ ⟶ Z₂} {b : Y₂ ⟶ Z₂}
    [HasPullbacksAlong t] [HasPullbacksAlong m] [HasPullbacksAlong b]
    (hv₁ : CommSq t l₁ r₁ m) (hv₂ : CommSq m l₂ r₂ b)
    {W₁ W₂ X' Y₁' Y₂' Z' : C}
    {t₁ : W₁ ⟶ W₂} {t₂ : W₂ ⟶ X'} {l' : W₁ ⟶ Y₁'} {m' : W₂ ⟶ Y₂'} {r' : X' ⟶ Z'}
    {b₁ : Y₁' ⟶ Y₂'} {b₂ : Y₂' ⟶ Z'}
    [HasPullbacksAlong t₁] [HasPullbacksAlong t₂] [HasPullbacksAlong b₁] [HasPullbacksAlong b₂]
    (hh₁ : CommSq t₁ l' m' b₁) (hh₂ : CommSq t₂ m' r' b₂)
    (A : Over X) (B : Over X') (U : Over W) (V : Over W₁) :
    ((PaperLib.CategoryTheory.Over.beckChevalley (hv₁.vert_comp hv₂)).app A ≫
        (Over.pullback b).map ((Over.mapComp r₁ r₂).hom.app A) =
      (Over.mapComp l₁ l₂).hom.app ((Over.pullback t).obj A) ≫
        (Over.map l₂).map ((PaperLib.CategoryTheory.Over.beckChevalley hv₁).app A) ≫
          (PaperLib.CategoryTheory.Over.beckChevalley hv₂).app ((Over.map r₁).obj A)) ∧
    ((PaperLib.CategoryTheory.Over.beckChevalley (hh₁.horiz_comp hh₂)).app B ≫
        (Over.pullbackComp b₁ b₂).hom.app ((Over.map r').obj B) =
      (Over.map l').map ((Over.pullbackComp t₁ t₂).hom.app B) ≫
        (PaperLib.CategoryTheory.Over.beckChevalley hh₁).app ((Over.pullback t₂).obj B) ≫
          (Over.pullback b₁).map ((PaperLib.CategoryTheory.Over.beckChevalley hh₂).app B)) ∧
    ((PaperLib.CategoryTheory.Over.mapTwoSquare (hv₁.vert_comp hv₂)).app U).left = 𝟙 U.left ∧
    ((PaperLib.CategoryTheory.Over.mapTwoSquare (hh₁.horiz_comp hh₂)).app V).left = 𝟙 V.left :=
  ⟨PaperLib.CategoryTheory.Over.beckChevalley_vert_comp_app_comp hv₁ hv₂ A,
    PaperLib.CategoryTheory.Over.beckChevalley_horiz_comp_app_comp hh₁ hh₂ B,
    PaperLib.CategoryTheory.Over.mapTwoSquare_app_left (hv₁.vert_comp hv₂) U,
    PaperLib.CategoryTheory.Over.mapTwoSquare_app_left (hh₁.horiz_comp hh₂) V⟩

section TriangulatedSlicePasting

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w} D]
  (e : D ≌ D) [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]

/-- Horizontal-identity slice Beck–Chevalley class equality on `LaurentTriangulatedK0`. -/
theorem overBeckChevalley_id_horiz_laurentTriangulatedK0_of
    {X Y : C} (f : X ⟶ Y) (Φ : Over Y ⥤ D) (A : Over X) :
    LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback (𝟙 X) ⋙ Over.map f).obj A)) =
      LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.map f ⋙ Over.pullback (𝟙 Y)).obj A)) := by
  have hsq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
  have : IsIso (PaperLib.CategoryTheory.Over.beckChevalley hsq) :=
    PaperLib.CategoryTheory.Over.isIso_beckChevalley_id_horiz hsq
  exact LaurentTriangulatedK0.of_congr e
    (Φ.mapIso ((asIso (PaperLib.CategoryTheory.Over.beckChevalley hsq)).app A))

/-- Vertical-identity slice Beck–Chevalley class equality on `LaurentTriangulatedK0`. -/
theorem overBeckChevalley_id_vert_laurentTriangulatedK0_of
    {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] (Φ : Over X ⥤ D) (A : Over Y) :
    LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback f ⋙ Over.map (𝟙 X)).obj A)) =
      LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.map (𝟙 Y) ⋙ Over.pullback f).obj A)) := by
  have hsq : CommSq f (𝟙 X) (𝟙 Y) f := ⟨by simp⟩
  have : IsIso (PaperLib.CategoryTheory.Over.beckChevalley hsq) :=
    PaperLib.CategoryTheory.Over.isIso_beckChevalley_id_vert hsq
  exact LaurentTriangulatedK0.of_congr e
    (Φ.mapIso ((asIso (PaperLib.CategoryTheory.Over.beckChevalley hsq)).app A))

/-- Vertical pasting of pullback squares induces exact equality of `LaurentTriangulatedK0` classes
under any slice realization functor `Φ : Over Y₂ ⥤ D`. -/
theorem overBeckChevalley_vert_comp_laurentTriangulatedK0_of
    {W X Y₁ Z₁ Y₂ Z₂ : C} {t : W ⟶ X} {l₁ : W ⟶ Y₁} {r₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₁}
    {l₂ : Y₁ ⟶ Y₂} {r₂ : Z₁ ⟶ Z₂} {b : Y₂ ⟶ Z₂}
    [HasPullbacksAlong t] [HasPullbacksAlong b]
    (h₁ : IsPullback t l₁ r₁ m) (h₂ : IsPullback m l₂ r₂ b)
    (Φ : Over Y₂ ⥤ D) (A : Over X) :
    LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback t ⋙ Over.map (l₁ ≫ l₂)).obj A)) =
      LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.map (r₁ ≫ r₂) ⋙ Over.pullback b).obj A)) :=
  LaurentTriangulatedK0.of_congr e
    (Φ.mapIso ((PaperLib.CategoryTheory.Over.beckChevalleyNatIso (h₁.paste_vert h₂)).app A))

/-- Horizontal pasting of pullback squares induces exact equality of `LaurentTriangulatedK0`
classes under any slice realization functor `Φ : Over Y₁ ⥤ D`. -/
theorem overBeckChevalley_horiz_comp_laurentTriangulatedK0_of
    {W₁ W₂ X Y₁ Y₂ Z : C} {t₁ : W₁ ⟶ W₂} {t₂ : W₂ ⟶ X} {l : W₁ ⟶ Y₁} {m : W₂ ⟶ Y₂} {r : X ⟶ Z}
    {b₁ : Y₁ ⟶ Y₂} {b₂ : Y₂ ⟶ Z}
    [HasPullbacksAlong t₁] [HasPullbacksAlong t₂] [HasPullbacksAlong b₁] [HasPullbacksAlong b₂]
    (h₁ : IsPullback t₁ l m b₁) (h₂ : IsPullback t₂ m r b₂)
    (Φ : Over Y₁ ⥤ D) (A : Over X) :
    LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback (t₁ ≫ t₂) ⋙ Over.map l).obj A)) =
      LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.map r ⋙ Over.pullback (b₁ ≫ b₂)).obj A)) :=
  LaurentTriangulatedK0.of_congr e
    (Φ.mapIso ((PaperLib.CategoryTheory.Over.beckChevalleyNatIso (h₁.paste_horiz h₂)).app A))

end TriangulatedSlicePasting

section GradedExactSlicePasting

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  [EssentiallySmall.{w} D] (E : GradedExactStructure D)

/-- Vertical pasting of pullback squares induces exact equality of graded exact `LaurentK0`
classes under any slice realization functor `Φ : Over Y₂ ⥤ D`. -/
theorem overBeckChevalley_vert_comp_laurentK0_of
    {W X Y₁ Z₁ Y₂ Z₂ : C} {t : W ⟶ X} {l₁ : W ⟶ Y₁} {r₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₁}
    {l₂ : Y₁ ⟶ Y₂} {r₂ : Z₁ ⟶ Z₂} {b : Y₂ ⟶ Z₂}
    [HasPullbacksAlong t] [HasPullbacksAlong b]
    (h₁ : IsPullback t l₁ r₁ m) (h₂ : IsPullback m l₂ r₂ b)
    (Φ : Over Y₂ ⥤ D) (A : Over X) :
    LaurentK0.of.{w} E (Φ.obj ((Over.pullback t ⋙ Over.map (l₁ ≫ l₂)).obj A)) =
      LaurentK0.of.{w} E (Φ.obj ((Over.map (r₁ ≫ r₂) ⋙ Over.pullback b).obj A)) :=
  LaurentK0.of_congr E
    (Φ.mapIso ((PaperLib.CategoryTheory.Over.beckChevalleyNatIso (h₁.paste_vert h₂)).app A))

/-- Horizontal pasting of pullback squares induces exact equality of graded exact `LaurentK0`
classes under any slice realization functor `Φ : Over Y₁ ⥤ D`. -/
theorem overBeckChevalley_horiz_comp_laurentK0_of
    {W₁ W₂ X Y₁ Y₂ Z : C} {t₁ : W₁ ⟶ W₂} {t₂ : W₂ ⟶ X} {l : W₁ ⟶ Y₁} {m : W₂ ⟶ Y₂} {r : X ⟶ Z}
    {b₁ : Y₁ ⟶ Y₂} {b₂ : Y₂ ⟶ Z}
    [HasPullbacksAlong t₁] [HasPullbacksAlong t₂] [HasPullbacksAlong b₁] [HasPullbacksAlong b₂]
    (h₁ : IsPullback t₁ l m b₁) (h₂ : IsPullback t₂ m r b₂)
    (Φ : Over Y₁ ⥤ D) (A : Over X) :
    LaurentK0.of.{w} E (Φ.obj ((Over.pullback (t₁ ≫ t₂) ⋙ Over.map l).obj A)) =
      LaurentK0.of.{w} E (Φ.obj ((Over.map r ⋙ Over.pullback (b₁ ≫ b₂)).obj A)) :=
  LaurentK0.of_congr E
    (Φ.mapIso ((PaperLib.CategoryTheory.Over.beckChevalleyNatIso (h₁.paste_horiz h₂)).app A))

end GradedExactSlicePasting

end BeckChevalleyPasting

section CategoricalBaseChange

/-- **Categorical Beck–Chevalley base-change square on `LaurentTriangulatedK0`**: a natural
isomorphism `β : tStar ⋙ lShriek ≅ rShriek ⋙ bStar` between shift-commuting triangulated functors
induces a commutative square of `ℤ[T, T⁻¹]`-linear maps on `LaurentTriangulatedK0`. -/
theorem laurentTriangulatedK0_beckChevalley_square
    {D_W : Type u} [Category.{v} D_W] [Preadditive D_W] [HasZeroObject D_W] [HasShift D_W ℤ]
    [∀ n : ℤ, (shiftFunctor D_W n).Additive] [Pretriangulated D_W] [EssentiallySmall.{w} D_W]
    {D_X : Type u'} [Category.{v'} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [EssentiallySmall.{w'} D_X]
    {D_Y : Type u''} [Category.{v''} D_Y] [Preadditive D_Y] [HasZeroObject D_Y] [HasShift D_Y ℤ]
    [∀ n : ℤ, (shiftFunctor D_Y n).Additive] [Pretriangulated D_Y] [EssentiallySmall.{w''} D_Y]
    {D_Z : Type u'''} [Category.{v'''} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z] [EssentiallySmall.{w'''} D_Z]
    {e_W : D_W ≌ D_W} [Functor.CommShift e_W.functor ℤ] [e_W.functor.IsTriangulated]
    {e_X : D_X ≌ D_X} [Functor.CommShift e_X.functor ℤ] [e_X.functor.IsTriangulated]
    {e_Y : D_Y ≌ D_Y} [Functor.CommShift e_Y.functor ℤ] [e_Y.functor.IsTriangulated]
    {e_Z : D_Z ≌ D_Z} [Functor.CommShift e_Z.functor ℤ] [e_Z.functor.IsTriangulated]
    {tStar : D_X ⥤ D_W} [Functor.CommShift tStar ℤ] [tStar.IsTriangulated]
    {lShriek : D_W ⥤ D_Y} [Functor.CommShift lShriek ℤ] [lShriek.IsTriangulated]
    {rShriek : D_X ⥤ D_Z} [Functor.CommShift rShriek ℤ] [rShriek.IsTriangulated]
    {bStar : D_Z ⥤ D_Y} [Functor.CommShift bStar ℤ] [bStar.IsTriangulated]
    (comm_t : e_X.functor ⋙ tStar ≅ tStar ⋙ e_W.functor)
    (comm_l : e_W.functor ⋙ lShriek ≅ lShriek ⋙ e_Y.functor)
    (comm_r : e_X.functor ⋙ rShriek ≅ rShriek ⋙ e_Z.functor)
    (comm_b : e_Z.functor ⋙ bStar ≅ bStar ⋙ e_Y.functor)
    (β : tStar ⋙ lShriek ≅ rShriek ⋙ bStar) :
    (LaurentTriangulatedK0.map comm_l).comp (LaurentTriangulatedK0.map comm_t) =
      (LaurentTriangulatedK0.map comm_b).comp (LaurentTriangulatedK0.map comm_r) := by
  apply LaurentTriangulatedK0.hom_ext
  intro X
  simp only [LinearMap.comp_apply, LaurentTriangulatedK0.map_of]
  exact LaurentTriangulatedK0.of_congr e_Y (β.app X)

/-- Vertical pasting coherence of categorical Beck–Chevalley squares on `LaurentTriangulatedK0`. -/
theorem laurentTriangulatedK0_beckChevalley_pasting_vert
    {D_W D_X D_Y₁ D_Z₁ D_Y₂ D_Z₂ : Type u}
    [Category.{v} D_W] [Preadditive D_W] [HasZeroObject D_W] [HasShift D_W ℤ]
    [∀ n : ℤ, (shiftFunctor D_W n).Additive] [Pretriangulated D_W] [EssentiallySmall.{w} D_W]
    [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [EssentiallySmall.{w} D_X]
    [Category.{v} D_Y₁] [Preadditive D_Y₁] [HasZeroObject D_Y₁] [HasShift D_Y₁ ℤ]
    [∀ n : ℤ, (shiftFunctor D_Y₁ n).Additive] [Pretriangulated D_Y₁] [EssentiallySmall.{w} D_Y₁]
    [Category.{v} D_Z₁] [Preadditive D_Z₁] [HasZeroObject D_Z₁] [HasShift D_Z₁ ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z₁ n).Additive] [Pretriangulated D_Z₁] [EssentiallySmall.{w} D_Z₁]
    [Category.{v} D_Y₂] [Preadditive D_Y₂] [HasZeroObject D_Y₂] [HasShift D_Y₂ ℤ]
    [∀ n : ℤ, (shiftFunctor D_Y₂ n).Additive] [Pretriangulated D_Y₂] [EssentiallySmall.{w} D_Y₂]
    [Category.{v} D_Z₂] [Preadditive D_Z₂] [HasZeroObject D_Z₂] [HasShift D_Z₂ ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z₂ n).Additive] [Pretriangulated D_Z₂] [EssentiallySmall.{w} D_Z₂]
    {e_W : D_W ≌ D_W} [Functor.CommShift e_W.functor ℤ] [e_W.functor.IsTriangulated]
    {e_X : D_X ≌ D_X} [Functor.CommShift e_X.functor ℤ] [e_X.functor.IsTriangulated]
    {e_Y₁ : D_Y₁ ≌ D_Y₁} [Functor.CommShift e_Y₁.functor ℤ] [e_Y₁.functor.IsTriangulated]
    {e_Z₁ : D_Z₁ ≌ D_Z₁} [Functor.CommShift e_Z₁.functor ℤ] [e_Z₁.functor.IsTriangulated]
    {e_Y₂ : D_Y₂ ≌ D_Y₂} [Functor.CommShift e_Y₂.functor ℤ] [e_Y₂.functor.IsTriangulated]
    {e_Z₂ : D_Z₂ ≌ D_Z₂} [Functor.CommShift e_Z₂.functor ℤ] [e_Z₂.functor.IsTriangulated]
    {tStar : D_X ⥤ D_W} [Functor.CommShift tStar ℤ] [tStar.IsTriangulated]
    {l₁ : D_W ⥤ D_Y₁} [Functor.CommShift l₁ ℤ] [l₁.IsTriangulated]
    {r₁ : D_X ⥤ D_Z₁} [Functor.CommShift r₁ ℤ] [r₁.IsTriangulated]
    {mStar : D_Z₁ ⥤ D_Y₁} [Functor.CommShift mStar ℤ] [mStar.IsTriangulated]
    {l₂ : D_Y₁ ⥤ D_Y₂} [Functor.CommShift l₂ ℤ] [l₂.IsTriangulated]
    {r₂ : D_Z₁ ⥤ D_Z₂} [Functor.CommShift r₂ ℤ] [r₂.IsTriangulated]
    {bStar : D_Z₂ ⥤ D_Y₂} [Functor.CommShift bStar ℤ] [bStar.IsTriangulated]
    (comm_t : e_X.functor ⋙ tStar ≅ tStar ⋙ e_W.functor)
    (comm_l₁ : e_W.functor ⋙ l₁ ≅ l₁ ⋙ e_Y₁.functor)
    (comm_r₁ : e_X.functor ⋙ r₁ ≅ r₁ ⋙ e_Z₁.functor)
    (comm_m : e_Z₁.functor ⋙ mStar ≅ mStar ⋙ e_Y₁.functor)
    (comm_l₂ : e_Y₁.functor ⋙ l₂ ≅ l₂ ⋙ e_Y₂.functor)
    (comm_r₂ : e_Z₁.functor ⋙ r₂ ≅ r₂ ⋙ e_Z₂.functor)
    (comm_b : e_Z₂.functor ⋙ bStar ≅ bStar ⋙ e_Y₂.functor)
    (β₁ : tStar ⋙ l₁ ≅ r₁ ⋙ mStar) (β₂ : mStar ⋙ l₂ ≅ r₂ ⋙ bStar) :
    ((LaurentTriangulatedK0.map comm_l₂).comp (LaurentTriangulatedK0.map comm_l₁)).comp
        (LaurentTriangulatedK0.map comm_t) =
      (LaurentTriangulatedK0.map comm_b).comp
        ((LaurentTriangulatedK0.map comm_r₂).comp (LaurentTriangulatedK0.map comm_r₁)) := by
  have h₁ := laurentTriangulatedK0_beckChevalley_square comm_t comm_l₁ comm_r₁ comm_m β₁
  have h₂ := laurentTriangulatedK0_beckChevalley_square comm_m comm_l₂ comm_r₂ comm_b β₂
  rw [LinearMap.comp_assoc, h₁, ← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]

/-- Horizontal pasting coherence of categorical Beck–Chevalley squares on `LaurentTriangulatedK0`.
-/
theorem laurentTriangulatedK0_beckChevalley_pasting_horiz
    {D_W₁ D_W₂ D_X D_Y₁ D_Y₂ D_Z : Type u}
    [Category.{v} D_W₁] [Preadditive D_W₁] [HasZeroObject D_W₁] [HasShift D_W₁ ℤ]
    [∀ n : ℤ, (shiftFunctor D_W₁ n).Additive] [Pretriangulated D_W₁] [EssentiallySmall.{w} D_W₁]
    [Category.{v} D_W₂] [Preadditive D_W₂] [HasZeroObject D_W₂] [HasShift D_W₂ ℤ]
    [∀ n : ℤ, (shiftFunctor D_W₂ n).Additive] [Pretriangulated D_W₂] [EssentiallySmall.{w} D_W₂]
    [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [EssentiallySmall.{w} D_X]
    [Category.{v} D_Y₁] [Preadditive D_Y₁] [HasZeroObject D_Y₁] [HasShift D_Y₁ ℤ]
    [∀ n : ℤ, (shiftFunctor D_Y₁ n).Additive] [Pretriangulated D_Y₁] [EssentiallySmall.{w} D_Y₁]
    [Category.{v} D_Y₂] [Preadditive D_Y₂] [HasZeroObject D_Y₂] [HasShift D_Y₂ ℤ]
    [∀ n : ℤ, (shiftFunctor D_Y₂ n).Additive] [Pretriangulated D_Y₂] [EssentiallySmall.{w} D_Y₂]
    [Category.{v} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
    [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z] [EssentiallySmall.{w} D_Z]
    {e_W₁ : D_W₁ ≌ D_W₁} [Functor.CommShift e_W₁.functor ℤ] [e_W₁.functor.IsTriangulated]
    {e_W₂ : D_W₂ ≌ D_W₂} [Functor.CommShift e_W₂.functor ℤ] [e_W₂.functor.IsTriangulated]
    {e_X : D_X ≌ D_X} [Functor.CommShift e_X.functor ℤ] [e_X.functor.IsTriangulated]
    {e_Y₁ : D_Y₁ ≌ D_Y₁} [Functor.CommShift e_Y₁.functor ℤ] [e_Y₁.functor.IsTriangulated]
    {e_Y₂ : D_Y₂ ≌ D_Y₂} [Functor.CommShift e_Y₂.functor ℤ] [e_Y₂.functor.IsTriangulated]
    {e_Z : D_Z ≌ D_Z} [Functor.CommShift e_Z.functor ℤ] [e_Z.functor.IsTriangulated]
    {t₁Star : D_W₂ ⥤ D_W₁} [Functor.CommShift t₁Star ℤ] [t₁Star.IsTriangulated]
    {t₂Star : D_X ⥤ D_W₂} [Functor.CommShift t₂Star ℤ] [t₂Star.IsTriangulated]
    {lShriek : D_W₁ ⥤ D_Y₁} [Functor.CommShift lShriek ℤ] [lShriek.IsTriangulated]
    {mShriek : D_W₂ ⥤ D_Y₂} [Functor.CommShift mShriek ℤ] [mShriek.IsTriangulated]
    {rShriek : D_X ⥤ D_Z} [Functor.CommShift rShriek ℤ] [rShriek.IsTriangulated]
    {b₁Star : D_Y₂ ⥤ D_Y₁} [Functor.CommShift b₁Star ℤ] [b₁Star.IsTriangulated]
    {b₂Star : D_Z ⥤ D_Y₂} [Functor.CommShift b₂Star ℤ] [b₂Star.IsTriangulated]
    (comm_t₁ : e_W₂.functor ⋙ t₁Star ≅ t₁Star ⋙ e_W₁.functor)
    (comm_t₂ : e_X.functor ⋙ t₂Star ≅ t₂Star ⋙ e_W₂.functor)
    (comm_l : e_W₁.functor ⋙ lShriek ≅ lShriek ⋙ e_Y₁.functor)
    (comm_m : e_W₂.functor ⋙ mShriek ≅ mShriek ⋙ e_Y₂.functor)
    (comm_r : e_X.functor ⋙ rShriek ≅ rShriek ⋙ e_Z.functor)
    (comm_b₁ : e_Y₂.functor ⋙ b₁Star ≅ b₁Star ⋙ e_Y₁.functor)
    (comm_b₂ : e_Z.functor ⋙ b₂Star ≅ b₂Star ⋙ e_Y₂.functor)
    (β₁ : t₁Star ⋙ lShriek ≅ mShriek ⋙ b₁Star) (β₂ : t₂Star ⋙ mShriek ≅ rShriek ⋙ b₂Star) :
    (LaurentTriangulatedK0.map comm_l).comp
        ((LaurentTriangulatedK0.map comm_t₁).comp (LaurentTriangulatedK0.map comm_t₂)) =
      ((LaurentTriangulatedK0.map comm_b₁).comp (LaurentTriangulatedK0.map comm_b₂)).comp
        (LaurentTriangulatedK0.map comm_r) := by
  have h₁ := laurentTriangulatedK0_beckChevalley_square comm_t₁ comm_l comm_m comm_b₁ β₁
  have h₂ := laurentTriangulatedK0_beckChevalley_square comm_t₂ comm_m comm_r comm_b₂ β₂
  rw [← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc]

section GradedExactFourCat

variable {D_W : Type u} [Category.{v} D_W] [Preadditive D_W] [HasZeroObject D_W]
  [HasBinaryBiproducts D_W] [EssentiallySmall.{w} D_W]
  {D_X : Type u'} [Category.{v'} D_X] [Preadditive D_X] [HasZeroObject D_X]
  [HasBinaryBiproducts D_X] [EssentiallySmall.{w'} D_X]
  {D_Y : Type u''} [Category.{v''} D_Y] [Preadditive D_Y] [HasZeroObject D_Y]
  [HasBinaryBiproducts D_Y] [EssentiallySmall.{w''} D_Y]
  {D_Z : Type u'''} [Category.{v'''} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
  [HasBinaryBiproducts D_Z] [EssentiallySmall.{w'''} D_Z]
  {E_W : GradedExactStructure D_W} {E_X : GradedExactStructure D_X}
  {E_Y : GradedExactStructure D_Y} {E_Z : GradedExactStructure D_Z}
  {tStar : D_X ⥤ D_W} [tStar.Additive] {lShriek : D_W ⥤ D_Y} [lShriek.Additive]
  {rShriek : D_X ⥤ D_Z} [rShriek.Additive] {bStar : D_Z ⥤ D_Y} [bStar.Additive]

/-- **Categorical Beck–Chevalley base-change square on graded exact `LaurentK0`**: a natural
isomorphism `β : tStar ⋙ lShriek ≅ rShriek ⋙ bStar` between graded conflation-exact functors
induces a commutative square of `ℤ[T, T⁻¹]`-linear maps on `LaurentK0`. -/
theorem laurentK0_beckChevalley_square
    (ht : GradedConflationExact E_X E_W tStar) (hl : GradedConflationExact E_W E_Y lShriek)
    (hr : GradedConflationExact E_X E_Z rShriek) (hb : GradedConflationExact E_Z E_Y bStar)
    (β : tStar ⋙ lShriek ≅ rShriek ⋙ bStar) :
    (LaurentK0.map hl).comp (LaurentK0.map ht) = (LaurentK0.map hb).comp (LaurentK0.map hr) := by
  apply LaurentK0.hom_ext
  intro X
  simp only [LinearMap.comp_apply, LaurentK0.map_of]
  exact LaurentK0.of_congr E_Y (β.app X)

/-- Specialization of a categorical Beck–Chevalley square on `LaurentK0` at any unit `ε : ℤˣ`. -/
theorem laurentK0_beckChevalley_square_specialization
    (ht : GradedConflationExact E_X E_W tStar) (hl : GradedConflationExact E_W E_Y lShriek)
    (hr : GradedConflationExact E_X E_Z rShriek) (hb : GradedConflationExact E_Z E_Y bStar)
    (β : tStar ⋙ lShriek ≅ rShriek ⋙ bStar) (ε : ℤˣ) :
    (LaurentSpecialization.map ε (LaurentK0.map hl)).comp
        (LaurentSpecialization.map ε (LaurentK0.map ht)) =
      (LaurentSpecialization.map ε (LaurentK0.map hb)).comp
        (LaurentSpecialization.map ε (LaurentK0.map hr)) := by
  rw [← LaurentSpecialization.map_comp, ← LaurentSpecialization.map_comp,
    laurentK0_beckChevalley_square ht hl hr hb β]

end GradedExactFourCat

/-- Vertical pasting coherence of categorical Beck–Chevalley squares on graded exact `LaurentK0`. -/
theorem laurentK0_beckChevalley_pasting_vert
    {D_W D_X D_Y₁ D_Z₁ D_Y₂ D_Z₂ : Type u}
    [Category.{v} D_W] [Preadditive D_W] [HasZeroObject D_W]
    [HasBinaryBiproducts D_W] [EssentiallySmall.{w} D_W]
    [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X]
    [HasBinaryBiproducts D_X] [EssentiallySmall.{w} D_X]
    [Category.{v} D_Y₁] [Preadditive D_Y₁] [HasZeroObject D_Y₁]
    [HasBinaryBiproducts D_Y₁] [EssentiallySmall.{w} D_Y₁]
    [Category.{v} D_Z₁] [Preadditive D_Z₁] [HasZeroObject D_Z₁]
    [HasBinaryBiproducts D_Z₁] [EssentiallySmall.{w} D_Z₁]
    [Category.{v} D_Y₂] [Preadditive D_Y₂] [HasZeroObject D_Y₂]
    [HasBinaryBiproducts D_Y₂] [EssentiallySmall.{w} D_Y₂]
    [Category.{v} D_Z₂] [Preadditive D_Z₂] [HasZeroObject D_Z₂]
    [HasBinaryBiproducts D_Z₂] [EssentiallySmall.{w} D_Z₂]
    {E_W : GradedExactStructure D_W} {E_X : GradedExactStructure D_X}
    {E_Y₁ : GradedExactStructure D_Y₁} {E_Z₁ : GradedExactStructure D_Z₁}
    {E_Y₂ : GradedExactStructure D_Y₂} {E_Z₂ : GradedExactStructure D_Z₂}
    {tStar : D_X ⥤ D_W} [tStar.Additive] {l₁ : D_W ⥤ D_Y₁} [l₁.Additive]
    {r₁ : D_X ⥤ D_Z₁} [r₁.Additive] {mStar : D_Z₁ ⥤ D_Y₁} [mStar.Additive]
    {l₂ : D_Y₁ ⥤ D_Y₂} [l₂.Additive] {r₂ : D_Z₁ ⥤ D_Z₂} [r₂.Additive]
    {bStar : D_Z₂ ⥤ D_Y₂} [bStar.Additive]
    (ht : GradedConflationExact E_X E_W tStar)
    (hl₁ : GradedConflationExact E_W E_Y₁ l₁) (hr₁ : GradedConflationExact E_X E_Z₁ r₁)
    (hm : GradedConflationExact E_Z₁ E_Y₁ mStar)
    (hl₂ : GradedConflationExact E_Y₁ E_Y₂ l₂) (hr₂ : GradedConflationExact E_Z₁ E_Z₂ r₂)
    (hb : GradedConflationExact E_Z₂ E_Y₂ bStar)
    (β₁ : tStar ⋙ l₁ ≅ r₁ ⋙ mStar) (β₂ : mStar ⋙ l₂ ≅ r₂ ⋙ bStar) :
    (LaurentK0.map (hl₁.comp hl₂)).comp (LaurentK0.map ht) =
      (LaurentK0.map hb).comp (LaurentK0.map (hr₁.comp hr₂)) := by
  rw [LaurentK0.map_comp, LaurentK0.map_comp]
  have h₁ := laurentK0_beckChevalley_square ht hl₁ hr₁ hm β₁
  have h₂ := laurentK0_beckChevalley_square hm hl₂ hr₂ hb β₂
  rw [LinearMap.comp_assoc, h₁, ← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]

/-- Horizontal pasting coherence of categorical Beck–Chevalley squares on graded exact `LaurentK0`.
-/
theorem laurentK0_beckChevalley_pasting_horiz
    {D_W₁ D_W₂ D_X D_Y₁ D_Y₂ D_Z : Type u}
    [Category.{v} D_W₁] [Preadditive D_W₁] [HasZeroObject D_W₁]
    [HasBinaryBiproducts D_W₁] [EssentiallySmall.{w} D_W₁]
    [Category.{v} D_W₂] [Preadditive D_W₂] [HasZeroObject D_W₂]
    [HasBinaryBiproducts D_W₂] [EssentiallySmall.{w} D_W₂]
    [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X]
    [HasBinaryBiproducts D_X] [EssentiallySmall.{w} D_X]
    [Category.{v} D_Y₁] [Preadditive D_Y₁] [HasZeroObject D_Y₁]
    [HasBinaryBiproducts D_Y₁] [EssentiallySmall.{w} D_Y₁]
    [Category.{v} D_Y₂] [Preadditive D_Y₂] [HasZeroObject D_Y₂]
    [HasBinaryBiproducts D_Y₂] [EssentiallySmall.{w} D_Y₂]
    [Category.{v} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
    [HasBinaryBiproducts D_Z] [EssentiallySmall.{w} D_Z]
    {E_W₁ : GradedExactStructure D_W₁} {E_W₂ : GradedExactStructure D_W₂}
    {E_X : GradedExactStructure D_X} {E_Y₁ : GradedExactStructure D_Y₁}
    {E_Y₂ : GradedExactStructure D_Y₂} {E_Z : GradedExactStructure D_Z}
    {t₁Star : D_W₂ ⥤ D_W₁} [t₁Star.Additive] {t₂Star : D_X ⥤ D_W₂} [t₂Star.Additive]
    {lShriek : D_W₁ ⥤ D_Y₁} [lShriek.Additive] {mShriek : D_W₂ ⥤ D_Y₂} [mShriek.Additive]
    {rShriek : D_X ⥤ D_Z} [rShriek.Additive] {b₁Star : D_Y₂ ⥤ D_Y₁} [b₁Star.Additive]
    {b₂Star : D_Z ⥤ D_Y₂} [b₂Star.Additive]
    (ht₁ : GradedConflationExact E_W₂ E_W₁ t₁Star) (ht₂ : GradedConflationExact E_X E_W₂ t₂Star)
    (hl : GradedConflationExact E_W₁ E_Y₁ lShriek) (hm : GradedConflationExact E_W₂ E_Y₂ mShriek)
    (hr : GradedConflationExact E_X E_Z rShriek)
    (hb₁ : GradedConflationExact E_Y₂ E_Y₁ b₁Star) (hb₂ : GradedConflationExact E_Z E_Y₂ b₂Star)
    (β₁ : t₁Star ⋙ lShriek ≅ mShriek ⋙ b₁Star) (β₂ : t₂Star ⋙ mShriek ≅ rShriek ⋙ b₂Star) :
    (LaurentK0.map hl).comp (LaurentK0.map (ht₂.comp ht₁)) =
      (LaurentK0.map (hb₂.comp hb₁)).comp (LaurentK0.map hr) := by
  rw [LaurentK0.map_comp, LaurentK0.map_comp]
  have h₁ := laurentK0_beckChevalley_square ht₁ hl hm hb₁ β₁
  have h₂ := laurentK0_beckChevalley_square ht₂ hm hr hb₂ β₂
  rw [← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc]

end CategoricalBaseChange

/-! ## Section 2: Monic Slice Adjunctions, Full Faithfulness, and `LaurentK0` Retractions -/

section MonicSliceRetraction

variable {C : Type u} [Category.{v} C]

/-- Canonical unit natural isomorphism `𝟭 (Over X) ≅ Over.map f ⋙ Over.pullback f` for a
monomorphism `f : X ⟶ Y` admitting pullbacks. -/
noncomputable def overMapPullbackUnitIsoOfMono {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    [Mono f] : 𝟭 (Over X) ≅ Over.map f ⋙ Over.pullback f :=
  have : IsIso (Over.mapPullbackAdj f).unit :=
    (PaperLib.CategoryTheory.Over.isIso_mapPullbackAdj_unit_iff_mono f).mpr inferInstance
  asIso (Over.mapPullbackAdj f).unit

/-- The forward natural transformation of `overMapPullbackUnitIsoOfMono f` is
`(Over.mapPullbackAdj f).unit`. -/
@[simp]
theorem overMapPullbackUnitIsoOfMono_hom {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] [Mono f] :
    (overMapPullbackUnitIsoOfMono f).hom = (Over.mapPullbackAdj f).unit := by
  rfl

/-- Canonical unit natural isomorphism `𝟭 (Over X) ≅ Over.map f ⋙ Over.pullback f` constructed
from fullness of `Over.map f` via `PaperLib.CategoryTheory.Over.full_map_iff_mono`. -/
noncomputable def overMapPullbackUnitIsoOfFullMap {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    [(Over.map f).Full] : 𝟭 (Over X) ≅ Over.map f ⋙ Over.pullback f :=
  have : Mono f := (PaperLib.CategoryTheory.Over.full_map_iff_mono f).mp inferInstance
  overMapPullbackUnitIsoOfMono f

/-- The forward natural transformation of `overMapPullbackUnitIsoOfFullMap f` is
`(Over.mapPullbackAdj f).unit`. -/
@[simp]
theorem overMapPullbackUnitIsoOfFullMap_hom {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    [(Over.map f).Full] :
    (overMapPullbackUnitIsoOfFullMap f).hom = (Over.mapPullbackAdj f).unit := by
  rfl

/-- Combined five-way equivalence linking `Mono f`, fullness and full faithfulness of `Over.map f`,
and invertibility of `(Over.mapPullbackAdj f).unit` (globally or at `Over.mk (𝟙 X)`). -/
theorem over_tfae_mono_full_map_unit {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] :
    List.TFAE
      [Mono f, (Over.map f).Full, Nonempty (Over.map f).FullyFaithful,
        IsIso (Over.mapPullbackAdj f).unit,
        IsIso ((Over.mapPullbackAdj f).unit.app (Over.mk (𝟙 X)))] := by
  have h₁ : Mono f ↔ (Over.map f).Full :=
    (PaperLib.CategoryTheory.Over.tfae_mono_full_map f).out 1 2
  have h₂ : Mono f ↔ Nonempty (Over.map f).FullyFaithful :=
    (PaperLib.CategoryTheory.Over.tfae_mono_full_map f).out 1 3
  have h₃ : Mono f ↔ IsIso (Over.mapPullbackAdj f).unit :=
    (PaperLib.CategoryTheory.Over.tfae_mono_mapPullbackAdj_unit f).out 1 2
  have h₄ : Mono f ↔ IsIso ((Over.mapPullbackAdj f).unit.app (Over.mk (𝟙 X))) :=
    (PaperLib.CategoryTheory.Over.tfae_mono_mapPullbackAdj_unit f).out 1 3
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← h₁, ← h₂, ← h₃, ← h₄, iff_self, and_self]

section TriangulatedSliceRetraction

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w} D]
  (e : D ≌ D) [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]

/-- Full faithfulness of `Over.map f` for `[Mono f]` lifts any slice isomorphism
`(Over.map f).obj A ≅ (Over.map f).obj B` to equality of `LaurentTriangulatedK0` classes. -/
theorem overFullyFaithfulMapOfMono_iso_laurentTriangulatedK0_eq
    {X Y : C} (f : X ⟶ Y) [Mono f] (Φ : Over X ⥤ D) {A B : Over X}
    (i : (Over.map f).obj A ≅ (Over.map f).obj B) :
    LaurentTriangulatedK0.of.{w} e (Φ.obj A) = LaurentTriangulatedK0.of.{w} e (Φ.obj B) :=
  LaurentTriangulatedK0.of_congr e
    (Φ.mapIso ((PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono f).preimageIso i))

/-- **Monic slice `K₀` pullback retraction (`LaurentTriangulatedK0`)**: for a monomorphism
`f : X ⟶ Y` admitting pullbacks, the unit natural isomorphism of `Over.mapPullbackAdj f`
(equivalently full faithfulness of `Over.map f` via
`PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono f`) induces `[Φ(f^* f_! A)] = [Φ(A)]` in
`TauCeti.LaurentTriangulatedK0 D e` for every slice realization functor `Φ : Over X ⥤ D` and
every `A : Over X`. -/
theorem overFullyFaithfulMapOfMono_sliceK0_pullback
    {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] [Mono f]
    (Φ : Over X ⥤ D) (A : Over X) :
    LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback f).obj ((Over.map f).obj A))) =
      LaurentTriangulatedK0.of.{w} e (Φ.obj A) :=
  LaurentTriangulatedK0.of_congr e (Φ.mapIso ((overMapPullbackUnitIsoOfMono f).symm.app A))

/-- Fullness form of `overFullyFaithfulMapOfMono_sliceK0_pullback` via
`PaperLib.CategoryTheory.Over.full_map_iff_mono`. -/
theorem overFullMap_sliceK0_pullback
    {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] [(Over.map f).Full]
    (Φ : Over X ⥤ D) (A : Over X) :
    LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback f).obj ((Over.map f).obj A))) =
      LaurentTriangulatedK0.of.{w} e (Φ.obj A) := by
  have : Mono f := (PaperLib.CategoryTheory.Over.full_map_iff_mono f).mp inferInstance
  exact overFullyFaithfulMapOfMono_sliceK0_pullback e f Φ A

/-- `ℤ[T, T⁻¹]`-scalar action and `LaurentSpecialization` compatibility of the monic slice pullback
retraction on `LaurentTriangulatedK0`. -/
theorem overFullyFaithfulMapOfMono_sliceK0_pullback_smul_specialization
    {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] [Mono f]
    (Φ : Over X ⥤ D) (A : Over X) (p : LaurentPolynomial ℤ) (ε : ℤˣ) :
    LaurentSpecialization.mk ε
        (p • LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback f).obj ((Over.map f).obj A)))) =
      LaurentSpecialization.mk ε (p • LaurentTriangulatedK0.of.{w} e (Φ.obj A)) := by
  rw [overFullyFaithfulMapOfMono_sliceK0_pullback e f Φ A]

end TriangulatedSliceRetraction

section GradedExactSliceRetraction

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  [EssentiallySmall.{w} D] (E : GradedExactStructure D)

/-- **Monic slice `K₀` pullback retraction (graded exact `LaurentK0`)**: for `[Mono f]` admitting
pullbacks and any slice realization `Φ : Over X ⥤ D` into a graded exact category `(D, E)`,
`[Φ(f^* f_! A)] = [Φ(A)]` in `TauCeti.LaurentK0 E`. -/
theorem overFullyFaithfulMapOfMono_sliceLaurentK0_pullback
    {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] [Mono f]
    (Φ : Over X ⥤ D) (A : Over X) :
    LaurentK0.of.{w} E (Φ.obj ((Over.pullback f).obj ((Over.map f).obj A))) =
      LaurentK0.of.{w} E (Φ.obj A) :=
  LaurentK0.of_congr E (Φ.mapIso ((overMapPullbackUnitIsoOfMono f).symm.app A))

local instance instEssentiallySmallResolvingSlice (P : ObjectProperty D) :
    ObjectProperty.EssentiallySmall.{w} P :=
  ObjectProperty.EssentiallySmall.of_le (Q := ⊤) le_top

/-- **Resolving-subcategory Euler-class pullback retraction**: for `[Mono f]` admitting pullbacks,
a shift-stable resolving subcategory `P` of `(D, E)`, and finite `P`-resolutions `r_pb` of
`Φ(f^* f_! A)` and `r_A` of `Φ(A)`, the alternating Euler classes in
`LaurentK0 (E.fullSubcategory P _ hshift)` agree via
`GradedExactStructure.IsResolving.laurentResolutionEquiv`. -/
theorem overFullyFaithfulMapOfMono_resolvingEulerClass_pullback
    (P : ObjectProperty D) [E.toExactStructure.IsResolving P]
    (hshift : P.inverseImage E.shift.functor = P)
    {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] [Mono f]
    (Φ : Over X ⥤ D) (A : Over X)
    (r_pb : E.toExactStructure.FiniteResolution P
      (Φ.obj ((Over.pullback f).obj ((Over.map f).obj A))))
    (r_A : E.toExactStructure.FiniteResolution P (Φ.obj A)) :
    r_pb.foldAlternating (fun Z hZ ↦
        LaurentK0.of.{w} (E.fullSubcategory P
          (ExactStructure.IsResolving.isExtensionClosed (E := E.toExactStructure) (P := P))
          hshift) ⟨Z, hZ⟩) =
      r_A.foldAlternating (fun Z hZ ↦
        LaurentK0.of.{w} (E.fullSubcategory P
          (ExactStructure.IsResolving.isExtensionClosed (E := E.toExactStructure) (P := P))
          hshift) ⟨Z, hZ⟩) := by
  rw [← GradedExactStructure.IsResolving.laurentResolutionEquiv_symm_of E P hshift r_pb,
    ← GradedExactStructure.IsResolving.laurentResolutionEquiv_symm_of E P hshift r_A,
    overFullyFaithfulMapOfMono_sliceLaurentK0_pullback E f Φ A]

end GradedExactSliceRetraction

end MonicSliceRetraction

section CategoricalUnitRetraction

section TriangulatedRetraction

variable {D_X : Type u} [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [EssentiallySmall.{w} D_X]
  {D_Y : Type u'} [Category.{v'} D_Y] [Preadditive D_Y] [HasZeroObject D_Y] [HasShift D_Y ℤ]
  [∀ n : ℤ, (shiftFunctor D_Y n).Additive] [Pretriangulated D_Y] [EssentiallySmall.{w'} D_Y]
  {e_X : D_X ≌ D_X} [Functor.CommShift e_X.functor ℤ] [e_X.functor.IsTriangulated]
  {e_Y : D_Y ≌ D_Y} [Functor.CommShift e_Y.functor ℤ] [e_Y.functor.IsTriangulated]
  {pf : D_X ⥤ D_Y} [Functor.CommShift pf ℤ] [pf.IsTriangulated]
  {pb : D_Y ⥤ D_X} [Functor.CommShift pb ℤ] [pb.IsTriangulated]

/-- **Categorical pushforward-pullback retraction on `LaurentTriangulatedK0`**: a unit natural
isomorphism `η : 𝟭 D_X ≅ pf ⋙ pb` induces `map comm_pb ∘ map comm_pf = id`. -/
theorem laurentTriangulatedK0_map_pullback_comp_pushforward_eq_id
    (comm_pf : e_X.functor ⋙ pf ≅ pf ⋙ e_Y.functor)
    (comm_pb : e_Y.functor ⋙ pb ≅ pb ⋙ e_X.functor)
    (η : 𝟭 D_X ≅ pf ⋙ pb) :
    (LaurentTriangulatedK0.map comm_pb).comp (LaurentTriangulatedK0.map comm_pf) =
      LinearMap.id := by
  apply LaurentTriangulatedK0.hom_ext
  intro X
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LaurentTriangulatedK0.map_of]
  exact LaurentTriangulatedK0.of_congr e_X (η.symm.app X)

/-- Under `η : 𝟭 D_X ≅ pf ⋙ pb`, pushforward is injective and pullback is surjective on
`LaurentTriangulatedK0`. -/
theorem laurentTriangulatedK0_pushforward_injective_and_pullback_surjective
    (comm_pf : e_X.functor ⋙ pf ≅ pf ⋙ e_Y.functor)
    (comm_pb : e_Y.functor ⋙ pb ≅ pb ⋙ e_X.functor)
    (η : 𝟭 D_X ≅ pf ⋙ pb) :
    Function.Injective (LaurentTriangulatedK0.map comm_pf) ∧
      Function.Surjective (LaurentTriangulatedK0.map comm_pb) := by
  have hcomp := laurentTriangulatedK0_map_pullback_comp_pushforward_eq_id comm_pf comm_pb η
  have hli : Function.LeftInverse (LaurentTriangulatedK0.map comm_pb)
      (LaurentTriangulatedK0.map comm_pf) := fun x ↦ by
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun hcomp x
  exact ⟨hli.injective, hli.surjective⟩

end TriangulatedRetraction

section GradedExactRetraction

variable {D_X : Type u} [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X]
  [HasBinaryBiproducts D_X] [EssentiallySmall.{w} D_X]
  {D_Y : Type u'} [Category.{v'} D_Y] [Preadditive D_Y] [HasZeroObject D_Y]
  [HasBinaryBiproducts D_Y] [EssentiallySmall.{w'} D_Y]
  {E_X : GradedExactStructure D_X} {E_Y : GradedExactStructure D_Y}
  {pf : D_X ⥤ D_Y} [pf.Additive] {pb : D_Y ⥤ D_X} [pb.Additive]

/-- **Categorical pushforward-pullback retraction on graded exact `LaurentK0`**: a unit natural
isomorphism `η : 𝟭 D_X ≅ pf ⋙ pb` induces `map hpb ∘ map hpf = id`. -/
theorem laurentK0_map_pullback_comp_pushforward_eq_id
    (hpf : GradedConflationExact E_X E_Y pf) (hpb : GradedConflationExact E_Y E_X pb)
    (η : 𝟭 D_X ≅ pf ⋙ pb) :
    (LaurentK0.map hpb).comp (LaurentK0.map hpf) = LinearMap.id := by
  apply LaurentK0.hom_ext
  intro X
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LaurentK0.map_of]
  exact LaurentK0.of_congr E_X (η.symm.app X)

/-- Under `η : 𝟭 D_X ≅ pf ⋙ pb`, pushforward is injective, pullback is surjective, and their
specializations at every `ε : ℤˣ` compose to the identity on `LaurentK0`. -/
theorem laurentK0_pushforward_pullback_retraction_props
    (hpf : GradedConflationExact E_X E_Y pf) (hpb : GradedConflationExact E_Y E_X pb)
    (η : 𝟭 D_X ≅ pf ⋙ pb) (ε : ℤˣ) :
    Function.Injective (LaurentK0.map hpf) ∧
      Function.Surjective (LaurentK0.map hpb) ∧
      (LaurentSpecialization.map ε (LaurentK0.map hpb)).comp
        (LaurentSpecialization.map ε (LaurentK0.map hpf)) = LinearMap.id := by
  have hcomp := laurentK0_map_pullback_comp_pushforward_eq_id hpf hpb η
  have hli : Function.LeftInverse (LaurentK0.map hpb) (LaurentK0.map hpf) := fun x ↦ by
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun hcomp x
  refine ⟨hli.injective, hli.surjective, ?_⟩
  rw [← LaurentSpecialization.map_comp, hcomp, LaurentSpecialization.map_id]

end GradedExactRetraction

end CategoricalUnitRetraction

/-! ## Section 3: `ℤ[T, T⁻¹]`-Bilinear Pairings, Projection Formula, and Beck–Chevalley -/

section LaurentBilinearPairings

section TriangulatedPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w'} D]
  {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [EssentiallySmall.{w''} K]
  (e_C : C ≌ C) [Functor.CommShift e_C.functor ℤ] [e_C.functor.IsTriangulated]
  (e_D : D ≌ D) [Functor.CommShift e_D.functor ℤ] [e_D.functor.IsTriangulated]
  (e_K : K ≌ K) [Functor.CommShift e_K.functor ℤ] [e_K.functor.IsTriangulated]
  (F : C ⥤ D ⥤ K)
  [∀ X : C, Functor.CommShift (F.obj X) ℤ] [∀ X : C, (F.obj X).IsTriangulated]
  [∀ Y : D, Functor.CommShift (F.flip.obj Y) ℤ] [∀ Y : D, (F.flip.obj Y).IsTriangulated]
  (comm₁ : ∀ Y : D, e_C.functor ⋙ F.flip.obj Y ≅ F.flip.obj Y ⋙ e_K.functor)
  (comm₂ : ∀ X : C, e_D.functor ⋙ F.obj X ≅ F.obj X ⋙ e_K.functor)

/-- Shift-compatible `TriangulatedK0.ShiftInvariant` underlying `laurentTriangulatedK0Map2`. -/
private noncomputable def laurentTriangulatedK0Map2Invariant :
    TriangulatedK0.ShiftInvariant C e_C
      (laurentTAut ℤ
        (LaurentTriangulatedK0 D e_D →ₗ[LaurentPolynomial ℤ] LaurentTriangulatedK0 K e_K)) where
  obj X := LaurentTriangulatedK0.map (comm₂ X)
  map_distTriang T hT := by
    apply LaurentTriangulatedK0.hom_ext
    intro Y
    simp only [LinearMap.add_apply, LaurentTriangulatedK0.map_of]
    exact LaurentTriangulatedK0.of_distTriang e_K ((F.flip.obj Y).map_distinguished T hT)
  map_shift X := by
    apply LaurentTriangulatedK0.hom_ext
    intro Y
    simp only [laurentTAut_apply, LinearMap.smul_apply, LaurentTriangulatedK0.map_of]
    rw [LaurentTriangulatedK0.T_one_smul_of]
    exact LaurentTriangulatedK0.of_congr e_K ((comm₁ Y).app X)

/-- **`ℤ[T, T⁻¹]`-bilinear pairing on `LaurentTriangulatedK0`**: lifts a bi-triangulated,
shift-equivariant bifunctor `F : C ⥤ D ⥤ K` (compatible with `TriangulatedK0.map₂ F`) to a
`ℤ[T, T⁻¹]`-bilinear map on `LaurentTriangulatedK0`. -/
noncomputable def laurentTriangulatedK0Map2 :
    LaurentTriangulatedK0 C e_C →ₗ[LaurentPolynomial ℤ]
      LaurentTriangulatedK0 D e_D →ₗ[LaurentPolynomial ℤ] LaurentTriangulatedK0 K e_K :=
  LaurentTriangulatedK0.lift e_C
    (laurentTriangulatedK0Map2Invariant e_C e_D e_K F comm₁ comm₂)

/-- Evaluation of `laurentTriangulatedK0Map2` on object classes `([X], [Y])`. -/
@[simp]
theorem laurentTriangulatedK0Map2_of_of (X : C) (Y : D) :
    laurentTriangulatedK0Map2 e_C e_D e_K F comm₁ comm₂
        (LaurentTriangulatedK0.of e_C X) (LaurentTriangulatedK0.of e_D Y) =
      LaurentTriangulatedK0.of e_K ((F.obj X).obj Y) := by
  change (LaurentTriangulatedK0.lift e_C
    (laurentTriangulatedK0Map2Invariant e_C e_D e_K F comm₁ comm₂)
      (LaurentTriangulatedK0.of e_C X)) (LaurentTriangulatedK0.of e_D Y) = _
  rw [LaurentTriangulatedK0.lift_of]
  exact LaurentTriangulatedK0.map_of (comm₂ X) Y

/-- Compatibility of `laurentTriangulatedK0Map2` with `TauCeti.TriangulatedK0.map₂`. -/
theorem laurentTriangulatedK0Map2_ofTriangulatedK0
    (x : TriangulatedK0 C) (y : TriangulatedK0 D) :
    laurentTriangulatedK0Map2 e_C e_D e_K F comm₁ comm₂
        (LaurentTriangulatedK0.ofTriangulatedK0 e_C x)
        (LaurentTriangulatedK0.ofTriangulatedK0 e_D y) =
      LaurentTriangulatedK0.ofTriangulatedK0 e_K (TriangulatedK0.map₂ F x y) := by
  let lhs : TriangulatedK0 C →+ TriangulatedK0 D →+ LaurentTriangulatedK0 K e_K :=
    { toFun := fun a ↦
        (laurentTriangulatedK0Map2 e_C e_D e_K F comm₁ comm₂
          (LaurentTriangulatedK0.ofTriangulatedK0 e_C a)).toAddMonoidHom.comp
          (LaurentTriangulatedK0.ofTriangulatedK0 e_D).toAddMonoidHom
      map_zero' := by ext b; simp
      map_add' := fun _ _ ↦ by ext b; simp }
  let rhs : TriangulatedK0 C →+ TriangulatedK0 D →+ LaurentTriangulatedK0 K e_K :=
    { toFun := fun a ↦
        (LaurentTriangulatedK0.ofTriangulatedK0 e_K).toAddMonoidHom.comp
          (TriangulatedK0.map₂ F a)
      map_zero' := by ext b; simp
      map_add' := fun _ _ ↦ by ext b; simp }
  have h : lhs = rhs := by
    apply TriangulatedK0.hom_ext; intro X; apply TriangulatedK0.hom_ext; intro Y
    simp [lhs, rhs]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

end TriangulatedPairing

section GradedExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] [EssentiallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] [EssentiallySmall.{w'} D]
  {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K]
  [HasBinaryBiproducts K] [EssentiallySmall.{w''} K]
  (E_C : GradedExactStructure C) (E_D : GradedExactStructure D) (E_K : GradedExactStructure K)
  (F : C ⥤ D ⥤ K)
  [∀ X : C, (F.obj X).Additive] [∀ Y : D, (F.flip.obj Y).Additive]
  (h₁ : ∀ Y : D, GradedConflationExact E_C E_K (F.flip.obj Y))
  (h₂ : ∀ X : C, GradedConflationExact E_D E_K (F.obj X))

/-- Shift-compatible `GradedExactStructure.ShiftInvariant` underlying `laurentK0Map2`. -/
private noncomputable def laurentK0Map2Invariant :
    GradedExactStructure.ShiftInvariant E_C
      (laurentTAut ℤ (LaurentK0 E_D →ₗ[LaurentPolynomial ℤ] LaurentK0 E_K)) where
  obj X := LaurentK0.map (h₂ X)
  map_conflation S hS := by
    apply LaurentK0.hom_ext
    intro Y
    simp only [LinearMap.add_apply, LaurentK0.map_of]
    exact LaurentK0.of_conflation E_K ((h₁ Y).isConflationExact.map_conflation hS)
  map_shift X := by
    apply LaurentK0.hom_ext
    intro Y
    simp only [laurentTAut_apply, LinearMap.smul_apply, LaurentK0.map_of]
    rw [LaurentK0.T_one_smul_of]
    exact LaurentK0.of_congr E_K ((h₁ Y).commShift.app X)

/-- **`ℤ[T, T⁻¹]`-bilinear pairing on graded exact `LaurentK0`**: lifts a graded bi-conflation-exact
bifunctor `F : C ⥤ D ⥤ K` (compatible with `ExactK0.map₂ F`) to a `ℤ[T, T⁻¹]`-bilinear map on
`LaurentK0`. -/
noncomputable def laurentK0Map2 :
    LaurentK0 E_C →ₗ[LaurentPolynomial ℤ]
      LaurentK0 E_D →ₗ[LaurentPolynomial ℤ] LaurentK0 E_K :=
  LaurentK0.lift E_C (laurentK0Map2Invariant E_C E_D E_K F h₁ h₂)

/-- Evaluation of `laurentK0Map2` on object classes `([X], [Y])`. -/
@[simp]
theorem laurentK0Map2_of_of (X : C) (Y : D) :
    laurentK0Map2 E_C E_D E_K F h₁ h₂ (LaurentK0.of E_C X) (LaurentK0.of E_D Y) =
      LaurentK0.of E_K ((F.obj X).obj Y) := by
  change (LaurentK0.lift E_C (laurentK0Map2Invariant E_C E_D E_K F h₁ h₂)
    (LaurentK0.of E_C X)) (LaurentK0.of E_D Y) = _
  rw [LaurentK0.lift_of]
  exact LaurentK0.map_of (h₂ X) Y

/-- Compatibility of `laurentK0Map2` with `TauCeti.ExactK0.map₂` via `LaurentK0.ofExactK0`. -/
theorem laurentK0Map2_ofExactK0
    (x : ExactK0 E_C.toExactStructure) (y : ExactK0 E_D.toExactStructure) :
    laurentK0Map2 E_C E_D E_K F h₁ h₂ (LaurentK0.ofExactK0 E_C x) (LaurentK0.ofExactK0 E_D y) =
      LaurentK0.ofExactK0 E_K
        (ExactK0.map₂ F (fun Y ↦ (h₁ Y).isConflationExact) (fun X ↦ (h₂ X).isConflationExact)
          x y) := by
  let lhs : ExactK0 E_C.toExactStructure →+ ExactK0 E_D.toExactStructure →+ LaurentK0 E_K :=
    { toFun := fun a ↦
        (laurentK0Map2 E_C E_D E_K F h₁ h₂ (LaurentK0.ofExactK0 E_C a)).toAddMonoidHom.comp
          (LaurentK0.ofExactK0 E_D).toAddMonoidHom
      map_zero' := by ext b; simp
      map_add' := fun _ _ ↦ by ext b; simp }
  let rhs : ExactK0 E_C.toExactStructure →+ ExactK0 E_D.toExactStructure →+ LaurentK0 E_K :=
    { toFun := fun a ↦
        (LaurentK0.ofExactK0 E_K).toAddMonoidHom.comp
          (ExactK0.map₂ F (fun Y ↦ (h₁ Y).isConflationExact) (fun X ↦ (h₂ X).isConflationExact) a)
      map_zero' := by ext b; simp
      map_add' := fun _ _ ↦ by ext b; simp }
  have h : lhs = rhs := by
    apply ExactK0.hom_ext; intro X; apply ExactK0.hom_ext; intro Y
    simp [lhs, rhs]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

end GradedExactPairing

end LaurentBilinearPairings

section ProjectionFormulaAndBeckChevalley

/-- **Categorical projection formula on `LaurentTriangulatedK0`**: if `pf : D_X ⥤ D_Y` and
`pb : D_Y ⥤ D_X` satisfy `pf(A ⊗_X pb(B)) ≅ pf(A) ⊗_Y B`, then
`pf_*(x ⊗_X pb^*(y)) = pf_*(x) ⊗_Y y` on `LaurentTriangulatedK0`. -/
theorem laurentTriangulatedK0_projectionFormula
    {D_X : Type u} [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
    [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [EssentiallySmall.{w} D_X]
    {D_Y : Type u'} [Category.{v'} D_Y] [Preadditive D_Y] [HasZeroObject D_Y] [HasShift D_Y ℤ]
    [∀ n : ℤ, (shiftFunctor D_Y n).Additive] [Pretriangulated D_Y] [EssentiallySmall.{w'} D_Y]
    {e_X : D_X ≌ D_X} [Functor.CommShift e_X.functor ℤ] [e_X.functor.IsTriangulated]
    {e_Y : D_Y ≌ D_Y} [Functor.CommShift e_Y.functor ℤ] [e_Y.functor.IsTriangulated]
    {pf : D_X ⥤ D_Y} [Functor.CommShift pf ℤ] [pf.IsTriangulated]
    {pb : D_Y ⥤ D_X} [Functor.CommShift pb ℤ] [pb.IsTriangulated]
    (comm_pf : e_X.functor ⋙ pf ≅ pf ⋙ e_Y.functor)
    (comm_pb : e_Y.functor ⋙ pb ≅ pb ⋙ e_X.functor)
    (tensor_X : D_X ⥤ D_X ⥤ D_X)
    [∀ A : D_X, Functor.CommShift (tensor_X.obj A) ℤ] [∀ A : D_X, (tensor_X.obj A).IsTriangulated]
    [∀ B : D_X, Functor.CommShift (tensor_X.flip.obj B) ℤ]
    [∀ B : D_X, (tensor_X.flip.obj B).IsTriangulated]
    (commX₁ : ∀ B : D_X, e_X.functor ⋙ tensor_X.flip.obj B ≅ tensor_X.flip.obj B ⋙ e_X.functor)
    (commX₂ : ∀ A : D_X, e_X.functor ⋙ tensor_X.obj A ≅ tensor_X.obj A ⋙ e_X.functor)
    (tensor_Y : D_Y ⥤ D_Y ⥤ D_Y)
    [∀ A : D_Y, Functor.CommShift (tensor_Y.obj A) ℤ] [∀ A : D_Y, (tensor_Y.obj A).IsTriangulated]
    [∀ B : D_Y, Functor.CommShift (tensor_Y.flip.obj B) ℤ]
    [∀ B : D_Y, (tensor_Y.flip.obj B).IsTriangulated]
    (commY₁ : ∀ B : D_Y, e_Y.functor ⋙ tensor_Y.flip.obj B ≅ tensor_Y.flip.obj B ⋙ e_Y.functor)
    (commY₂ : ∀ A : D_Y, e_Y.functor ⋙ tensor_Y.obj A ≅ tensor_Y.obj A ⋙ e_Y.functor)
    (pfIso : ∀ (A : D_X) (B : D_Y),
      pf.obj ((tensor_X.obj A).obj (pb.obj B)) ≅ (tensor_Y.obj (pf.obj A)).obj B)
    (x : LaurentTriangulatedK0 D_X e_X) (y : LaurentTriangulatedK0 D_Y e_Y) :
    LaurentTriangulatedK0.map comm_pf
        (laurentTriangulatedK0Map2 e_X e_X e_X tensor_X commX₁ commX₂ x
          (LaurentTriangulatedK0.map comm_pb y)) =
      laurentTriangulatedK0Map2 e_Y e_Y e_Y tensor_Y commY₁ commY₂
        (LaurentTriangulatedK0.map comm_pf x) y := by
  let lhs : LaurentTriangulatedK0 D_X e_X →ₗ[LaurentPolynomial ℤ]
      LaurentTriangulatedK0 D_Y e_Y →ₗ[LaurentPolynomial ℤ] LaurentTriangulatedK0 D_Y e_Y :=
    { toFun := fun a ↦
        (LaurentTriangulatedK0.map comm_pf).comp
          ((laurentTriangulatedK0Map2 e_X e_X e_X tensor_X commX₁ commX₂ a).comp
            (LaurentTriangulatedK0.map comm_pb))
      map_add' := fun _ _ ↦ by ext b; simp
      map_smul' := fun _ _ ↦ by ext b; simp }
  let rhs := (laurentTriangulatedK0Map2 e_Y e_Y e_Y tensor_Y commY₁ commY₂).comp
    (LaurentTriangulatedK0.map comm_pf)
  have h : lhs = rhs := by
    apply LaurentTriangulatedK0.hom_ext; intro A
    apply LaurentTriangulatedK0.hom_ext; intro B
    simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LaurentTriangulatedK0.map_of, laurentTriangulatedK0Map2_of_of]
    exact LaurentTriangulatedK0.of_congr e_Y (pfIso A B)
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- **Categorical projection formula on graded exact `LaurentK0`**: if `pf : D_X ⥤ D_Y` and
`pb : D_Y ⥤ D_X` satisfy `pf(A ⊗_X pb(B)) ≅ pf(A) ⊗_Y B`, then
`pf_*(x ⊗_X pb^*(y)) = pf_*(x) ⊗_Y y` in `LaurentK0 E_Y`. -/
theorem laurentK0_projectionFormula
    {D_X : Type u} [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X]
    [HasBinaryBiproducts D_X] [EssentiallySmall.{w} D_X]
    {D_Y : Type u'} [Category.{v'} D_Y] [Preadditive D_Y] [HasZeroObject D_Y]
    [HasBinaryBiproducts D_Y] [EssentiallySmall.{w'} D_Y]
    {E_X : GradedExactStructure D_X} {E_Y : GradedExactStructure D_Y}
    {pf : D_X ⥤ D_Y} [pf.Additive] {pb : D_Y ⥤ D_X} [pb.Additive]
    (hpf : GradedConflationExact E_X E_Y pf) (hpb : GradedConflationExact E_Y E_X pb)
    (tensor_X : D_X ⥤ D_X ⥤ D_X)
    [∀ A : D_X, (tensor_X.obj A).Additive] [∀ B : D_X, (tensor_X.flip.obj B).Additive]
    (hX₁ : ∀ B : D_X, GradedConflationExact E_X E_X (tensor_X.flip.obj B))
    (hX₂ : ∀ A : D_X, GradedConflationExact E_X E_X (tensor_X.obj A))
    (tensor_Y : D_Y ⥤ D_Y ⥤ D_Y)
    [∀ A : D_Y, (tensor_Y.obj A).Additive] [∀ B : D_Y, (tensor_Y.flip.obj B).Additive]
    (hY₁ : ∀ B : D_Y, GradedConflationExact E_Y E_Y (tensor_Y.flip.obj B))
    (hY₂ : ∀ A : D_Y, GradedConflationExact E_Y E_Y (tensor_Y.obj A))
    (pfIso : ∀ (A : D_X) (B : D_Y),
      pf.obj ((tensor_X.obj A).obj (pb.obj B)) ≅ (tensor_Y.obj (pf.obj A)).obj B)
    (x : LaurentK0 E_X) (y : LaurentK0 E_Y) :
    LaurentK0.map hpf
        (laurentK0Map2 E_X E_X E_X tensor_X hX₁ hX₂ x (LaurentK0.map hpb y)) =
      laurentK0Map2 E_Y E_Y E_Y tensor_Y hY₁ hY₂ (LaurentK0.map hpf x) y := by
  let lhs : LaurentK0 E_X →ₗ[LaurentPolynomial ℤ]
      LaurentK0 E_Y →ₗ[LaurentPolynomial ℤ] LaurentK0 E_Y :=
    { toFun := fun a ↦
        (LaurentK0.map hpf).comp
          ((laurentK0Map2 E_X E_X E_X tensor_X hX₁ hX₂ a).comp (LaurentK0.map hpb))
      map_add' := fun _ _ ↦ by ext b; simp
      map_smul' := fun _ _ ↦ by ext b; simp }
  let rhs := (laurentK0Map2 E_Y E_Y E_Y tensor_Y hY₁ hY₂).comp (LaurentK0.map hpf)
  have h : lhs = rhs := by
    apply LaurentK0.hom_ext; intro A; apply LaurentK0.hom_ext; intro B
    simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LaurentK0.map_of, laurentK0Map2_of_of]
    exact LaurentK0.of_congr E_Y (pfIso A B)
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- **Combined categorical Beck–Chevalley + projection formula on `LaurentK0`**: given a
Beck–Chevalley isomorphism `β : tStar ⋙ lShriek ≅ rShriek ⋙ bStar`, a projection formula for
`(rShriek, rStar)`, and strong monoidality `bStar(U ⊗_Z V) ≅ bStar(U) ⊗_Y bStar(V)`,
pulling back `r_*(x ⊗_X r^*(z))` along `b^*` equals `l_*(t^*(x)) ⊗_Y b^*(z)`. -/
theorem laurentK0_beckChevalley_projectionFormula
    {D_W : Type u} [Category.{v} D_W] [Preadditive D_W] [HasZeroObject D_W]
    [HasBinaryBiproducts D_W] [EssentiallySmall.{w} D_W]
    {D_X : Type u'} [Category.{v'} D_X] [Preadditive D_X] [HasZeroObject D_X]
    [HasBinaryBiproducts D_X] [EssentiallySmall.{w'} D_X]
    {D_Y : Type u''} [Category.{v''} D_Y] [Preadditive D_Y] [HasZeroObject D_Y]
    [HasBinaryBiproducts D_Y] [EssentiallySmall.{w''} D_Y]
    {D_Z : Type u'''} [Category.{v'''} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
    [HasBinaryBiproducts D_Z] [EssentiallySmall.{w'''} D_Z]
    {E_W : GradedExactStructure D_W} {E_X : GradedExactStructure D_X}
    {E_Y : GradedExactStructure D_Y} {E_Z : GradedExactStructure D_Z}
    {tStar : D_X ⥤ D_W} [tStar.Additive] {lShriek : D_W ⥤ D_Y} [lShriek.Additive]
    {rShriek : D_X ⥤ D_Z} [rShriek.Additive] {rStar : D_Z ⥤ D_X} [rStar.Additive]
    {bStar : D_Z ⥤ D_Y} [bStar.Additive]
    (ht : GradedConflationExact E_X E_W tStar) (hl : GradedConflationExact E_W E_Y lShriek)
    (hr : GradedConflationExact E_X E_Z rShriek) (hrStar : GradedConflationExact E_Z E_X rStar)
    (hb : GradedConflationExact E_Z E_Y bStar)
    (β : tStar ⋙ lShriek ≅ rShriek ⋙ bStar)
    (tensor_X : D_X ⥤ D_X ⥤ D_X)
    [∀ A : D_X, (tensor_X.obj A).Additive] [∀ B : D_X, (tensor_X.flip.obj B).Additive]
    (hX₁ : ∀ B : D_X, GradedConflationExact E_X E_X (tensor_X.flip.obj B))
    (hX₂ : ∀ A : D_X, GradedConflationExact E_X E_X (tensor_X.obj A))
    (tensor_Y : D_Y ⥤ D_Y ⥤ D_Y)
    [∀ A : D_Y, (tensor_Y.obj A).Additive] [∀ B : D_Y, (tensor_Y.flip.obj B).Additive]
    (hY₁ : ∀ B : D_Y, GradedConflationExact E_Y E_Y (tensor_Y.flip.obj B))
    (hY₂ : ∀ A : D_Y, GradedConflationExact E_Y E_Y (tensor_Y.obj A))
    (tensor_Z : D_Z ⥤ D_Z ⥤ D_Z)
    [∀ A : D_Z, (tensor_Z.obj A).Additive] [∀ B : D_Z, (tensor_Z.flip.obj B).Additive]
    (hZ₁ : ∀ B : D_Z, GradedConflationExact E_Z E_Z (tensor_Z.flip.obj B))
    (hZ₂ : ∀ A : D_Z, GradedConflationExact E_Z E_Z (tensor_Z.obj A))
    (pfIso : ∀ (A : D_X) (B : D_Z),
      rShriek.obj ((tensor_X.obj A).obj (rStar.obj B)) ≅ (tensor_Z.obj (rShriek.obj A)).obj B)
    (bMon : ∀ (U V : D_Z),
      bStar.obj ((tensor_Z.obj U).obj V) ≅ (tensor_Y.obj (bStar.obj U)).obj (bStar.obj V))
    (x : LaurentK0 E_X) (z : LaurentK0 E_Z) :
    LaurentK0.map hb
        (LaurentK0.map hr
          (laurentK0Map2 E_X E_X E_X tensor_X hX₁ hX₂ x (LaurentK0.map hrStar z))) =
      laurentK0Map2 E_Y E_Y E_Y tensor_Y hY₁ hY₂
        (LaurentK0.map hl (LaurentK0.map ht x)) (LaurentK0.map hb z) := by
  rw [laurentK0_projectionFormula hr hrStar tensor_X hX₁ hX₂ tensor_Z hZ₁ hZ₂ pfIso x z]
  let lhs : LaurentK0 E_Z →ₗ[LaurentPolynomial ℤ]
      LaurentK0 E_Z →ₗ[LaurentPolynomial ℤ] LaurentK0 E_Y :=
    { toFun := fun a ↦ (LaurentK0.map hb).comp (laurentK0Map2 E_Z E_Z E_Z tensor_Z hZ₁ hZ₂ a)
      map_add' := fun _ _ ↦ by ext b; simp
      map_smul' := fun _ _ ↦ by ext b; simp }
  let rhs : LaurentK0 E_Z →ₗ[LaurentPolynomial ℤ]
      LaurentK0 E_Z →ₗ[LaurentPolynomial ℤ] LaurentK0 E_Y :=
    { toFun := fun a ↦
        (laurentK0Map2 E_Y E_Y E_Y tensor_Y hY₁ hY₂ (LaurentK0.map hb a)).comp (LaurentK0.map hb)
      map_add' := fun _ _ ↦ by ext b; simp
      map_smul' := fun _ _ ↦ by ext b; simp }
  have hm : lhs = rhs := by
    apply LaurentK0.hom_ext; intro U; apply LaurentK0.hom_ext; intro V
    simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LaurentK0.map_of, laurentK0Map2_of_of]
    exact LaurentK0.of_congr E_Y (bMon U V)
  have hmon := DFunLike.congr_fun (DFunLike.congr_fun hm (LaurentK0.map hr x)) z
  simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at hmon
  rw [hmon]
  have hbc := DFunLike.congr_fun (laurentK0_beckChevalley_square ht hl hr hb β) x
  simp only [LinearMap.comp_apply] at hbc
  rw [hbc]

section SliceBeckChevalleyCompat

variable {C : Type u} [Category.{v} C]
  {W X Y Z : C} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
  [HasPullbacksAlong t] [HasPullbacksAlong b]

/-- Slice Beck–Chevalley class equality on `LaurentTriangulatedK0` for `h : IsPullback t l r b`. -/
theorem overBeckChevalley_iso_laurentTriangulatedK0_of
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w} D]
    (e : D ≌ D) [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]
    (h : IsPullback t l r b) (Φ : Over Y ⥤ D) (A : Over X) :
    LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback t ⋙ Over.map l).obj A)) =
      LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.map r ⋙ Over.pullback b).obj A)) :=
  LaurentTriangulatedK0.of_congr e
    (Φ.mapIso ((PaperLib.CategoryTheory.Over.beckChevalleyNatIso h).app A))

/-- Slice Beck–Chevalley class equality on graded exact `LaurentK0` for `h : IsPullback t l r b`.
-/
theorem overBeckChevalley_iso_laurentK0_of
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    [EssentiallySmall.{w} D] (E : GradedExactStructure D)
    (h : IsPullback t l r b) (Φ : Over Y ⥤ D) (A : Over X) :
    LaurentK0.of.{w} E (Φ.obj ((Over.pullback t ⋙ Over.map l).obj A)) =
      LaurentK0.of.{w} E (Φ.obj ((Over.map r ⋙ Over.pullback b).obj A)) :=
  LaurentK0.of_congr E (Φ.mapIso ((PaperLib.CategoryTheory.Over.beckChevalleyNatIso h).app A))

/-- **Slice Beck–Chevalley and `ℤ[T, T⁻¹]`-bilinear projection-formula compatibility**: for a
pullback square `h : IsPullback t l r b` with invertible slice base change
`PaperLib.CategoryTheory.Over.beckChevalleyNatIso h`, a slice realization `Φ : Over Y ⥤ D` into
`(D, E)`, and any graded bi-conflation-exact pairing `F : D ⥤ D' ⥤ K`, pairing the base-changed
slice classes with any `y ∈ LaurentK0 E'` yields equal classes in `LaurentK0 E_K` and equal
specializations at `ε : ℤˣ`. -/
theorem overBeckChevalley_iso_projectionFormula_compat
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    [EssentiallySmall.{w} D]
    {D' : Type u''} [Category.{v''} D'] [Preadditive D'] [HasZeroObject D']
    [HasBinaryBiproducts D'] [EssentiallySmall.{w'} D']
    {K : Type u'''} [Category.{v'''} K] [Preadditive K] [HasZeroObject K]
    [HasBinaryBiproducts K] [EssentiallySmall.{w''} K]
    (E : GradedExactStructure D) (E' : GradedExactStructure D') (E_K : GradedExactStructure K)
    (F : D ⥤ D' ⥤ K)
    [∀ X : D, (F.obj X).Additive] [∀ Y : D', (F.flip.obj Y).Additive]
    (h₁ : ∀ Y : D', GradedConflationExact E E_K (F.flip.obj Y))
    (h₂ : ∀ X : D, GradedConflationExact E' E_K (F.obj X))
    (h : IsPullback t l r b) (Φ : Over Y ⥤ D) (A : Over X)
    (y : LaurentK0 E') (p : LaurentPolynomial ℤ) (ε : ℤˣ) :
    laurentK0Map2 E E' E_K F h₁ h₂
        (p • LaurentK0.of.{w} E (Φ.obj ((Over.pullback t ⋙ Over.map l).obj A))) y =
      laurentK0Map2 E E' E_K F h₁ h₂
        (p • LaurentK0.of.{w} E (Φ.obj ((Over.map r ⋙ Over.pullback b).obj A))) y ∧
    LaurentSpecialization.mk ε
        (laurentK0Map2 E E' E_K F h₁ h₂
          (LaurentK0.of.{w} E (Φ.obj ((Over.pullback t ⋙ Over.map l).obj A))) y) =
      LaurentSpecialization.mk ε
        (laurentK0Map2 E E' E_K F h₁ h₂
          (LaurentK0.of.{w} E (Φ.obj ((Over.map r ⋙ Over.pullback b).obj A))) y) := by
  have heq := overBeckChevalley_iso_laurentK0_of E h Φ A
  exact ⟨by rw [heq], by rw [heq]⟩

/-- Triangulated companion of `overBeckChevalley_iso_projectionFormula_compat` for
`laurentTriangulatedK0Map2` and `LaurentSpecialization.mk ε`. -/
theorem overBeckChevalley_iso_projectionFormula_triangulated_compat
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w} D]
    {D' : Type u''} [Category.{v''} D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
    [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [EssentiallySmall.{w'} D']
    {K : Type u'''} [Category.{v'''} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
    [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [EssentiallySmall.{w''} K]
    (e : D ≌ D) [Functor.CommShift e.functor ℤ] [e.functor.IsTriangulated]
    (e' : D' ≌ D') [Functor.CommShift e'.functor ℤ] [e'.functor.IsTriangulated]
    (e_K : K ≌ K) [Functor.CommShift e_K.functor ℤ] [e_K.functor.IsTriangulated]
    (F : D ⥤ D' ⥤ K)
    [∀ X : D, Functor.CommShift (F.obj X) ℤ] [∀ X : D, (F.obj X).IsTriangulated]
    [∀ Y : D', Functor.CommShift (F.flip.obj Y) ℤ] [∀ Y : D', (F.flip.obj Y).IsTriangulated]
    (comm₁ : ∀ Y : D', e.functor ⋙ F.flip.obj Y ≅ F.flip.obj Y ⋙ e_K.functor)
    (comm₂ : ∀ X : D, e'.functor ⋙ F.obj X ≅ F.obj X ⋙ e_K.functor)
    (h : IsPullback t l r b) (Φ : Over Y ⥤ D) (A : Over X)
    (y : LaurentTriangulatedK0 D' e') (p : LaurentPolynomial ℤ) (ε : ℤˣ) :
    laurentTriangulatedK0Map2 e e' e_K F comm₁ comm₂
        (p • LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback t ⋙ Over.map l).obj A))) y =
      laurentTriangulatedK0Map2 e e' e_K F comm₁ comm₂
        (p • LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.map r ⋙ Over.pullback b).obj A))) y ∧
    LaurentSpecialization.mk ε
        (laurentTriangulatedK0Map2 e e' e_K F comm₁ comm₂
          (LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.pullback t ⋙ Over.map l).obj A))) y) =
      LaurentSpecialization.mk ε
        (laurentTriangulatedK0Map2 e e' e_K F comm₁ comm₂
          (LaurentTriangulatedK0.of.{w} e (Φ.obj ((Over.map r ⋙ Over.pullback b).obj A))) y) := by
  have heq := overBeckChevalley_iso_laurentTriangulatedK0_of e h Φ A
  exact ⟨by rw [heq], by rw [heq]⟩

local instance instEssentiallySmallResolvingBC {D : Type u'} [Category.{v'} D]
    [EssentiallySmall.{w} D] (P : ObjectProperty D) : ObjectProperty.EssentiallySmall.{w} P :=
  ObjectProperty.EssentiallySmall.of_le (Q := ⊤) le_top

/-- **Resolving-subcategory Euler-class transport across
`PaperLib.CategoryTheory.Over.beckChevalleyNatIso`**: for a pullback square
`h : IsPullback t l r b`, a shift-stable resolving subcategory `P` of `(D, E)`, and finite
`P`-resolutions `r_lhs` of `Φ(l_! t^* A)` and `r_rhs` of `Φ(b^* r_! A)`, the alternating Euler
classes in `LaurentK0 (E.fullSubcategory P _ hshift)` agree. -/
theorem overBeckChevalley_iso_resolvingEulerClass_eq
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    [EssentiallySmall.{w} D] (E : GradedExactStructure D) (P : ObjectProperty D)
    [E.toExactStructure.IsResolving P] (hshift : P.inverseImage E.shift.functor = P)
    (h : IsPullback t l r b) (Φ : Over Y ⥤ D) (A : Over X)
    (r_lhs : E.toExactStructure.FiniteResolution P
      (Φ.obj ((Over.pullback t ⋙ Over.map l).obj A)))
    (r_rhs : E.toExactStructure.FiniteResolution P
      (Φ.obj ((Over.map r ⋙ Over.pullback b).obj A))) :
    r_lhs.foldAlternating (fun Z hZ ↦
        LaurentK0.of.{w} (E.fullSubcategory P
          (ExactStructure.IsResolving.isExtensionClosed (E := E.toExactStructure) (P := P))
          hshift) ⟨Z, hZ⟩) =
      r_rhs.foldAlternating (fun Z hZ ↦
        LaurentK0.of.{w} (E.fullSubcategory P
          (ExactStructure.IsResolving.isExtensionClosed (E := E.toExactStructure) (P := P))
          hshift) ⟨Z, hZ⟩) := by
  rw [← GradedExactStructure.IsResolving.laurentResolutionEquiv_symm_of E P hshift r_lhs,
    ← GradedExactStructure.IsResolving.laurentResolutionEquiv_symm_of E P hshift r_rhs,
    overBeckChevalley_iso_laurentK0_of E h Φ A]

end SliceBeckChevalleyCompat

end ProjectionFormulaAndBeckChevalley

/-! ## Section 4: Concrete Positive and Negative Sharpness Witnesses -/

section ConcreteWitnesses

/-- Over any field `k`, the class of `unitFinite k` in `LaurentK0 (finiteExactStructure k)` is
nonzero, witnessed by `GradedVectorSpace.laurentK0Equiv k`. -/
theorem laurentK0_unitFinite_ne_zero (k : Type u) [Field k] :
    LaurentK0.of.{u} (GradedVectorSpace.finiteExactStructure k)
      (GradedVectorSpace.unitFinite k) ≠ 0 := by
  intro hzero
  have h1 : GradedVectorSpace.laurentK0Equiv k
      (LaurentK0.of.{u} (GradedVectorSpace.finiteExactStructure k)
        (GradedVectorSpace.unitFinite k)) = 0 := by
    rw [hzero, map_zero]
  rw [GradedVectorSpace.laurentK0Equiv_of, GradedVectorSpace.gradedDimension_unit] at h1
  exact one_ne_zero h1

/-- **Concrete positive Beck–Chevalley `LaurentK0` witness**: on the identity pullback square
`PaperLib.CategoryTheory.Over.isPullback_bool_id` on `Bool` in `Type 0` and finite `ℤ`-graded
`ℚ`-vector spaces `GradedVectorSpace.finiteExactStructure ℚ`:
1. `PaperLib.CategoryTheory.Over.beckChevalley
   PaperLib.CategoryTheory.Over.isPullback_bool_id.toCommSq` is a natural isomorphism;
2. every slice realization `Φ : Over Bool ⥤ (GradedVectorSpace.finite ℚ).FullSubcategory`
   satisfies the exact Beck–Chevalley `LaurentK0` base-change identity at every `A : Over Bool`;
3. the concrete unit realization `(Functor.const (Over Bool)).obj (unitFinite ℚ)` exhibits a
   genuinely nonzero common class at `Over.mk (𝟙 Bool)` with graded dimension `1`. -/
theorem identityPullback_beckChevalleyK0_witness :
    IsIso (PaperLib.CategoryTheory.Over.beckChevalley
        PaperLib.CategoryTheory.Over.isPullback_bool_id.toCommSq) ∧
      (∀ (Φ : Over Bool ⥤ (GradedVectorSpace.finite ℚ).FullSubcategory) (A : Over Bool),
        LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj ((Over.pullback (𝟙 Bool) ⋙ Over.map (𝟙 Bool)).obj A)) =
          LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj ((Over.map (𝟙 Bool) ⋙ Over.pullback (𝟙 Bool)).obj A))) ∧
      (∃ (Φ : Over Bool ⥤ (GradedVectorSpace.finite ℚ).FullSubcategory),
        LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj ((Over.pullback (𝟙 Bool) ⋙ Over.map (𝟙 Bool)).obj (Over.mk (𝟙 Bool)))) =
          LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj ((Over.map (𝟙 Bool) ⋙ Over.pullback (𝟙 Bool)).obj (Over.mk (𝟙 Bool)))) ∧
        LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj ((Over.pullback (𝟙 Bool) ⋙ Over.map (𝟙 Bool)).obj (Over.mk (𝟙 Bool)))) ≠ 0 ∧
        GradedVectorSpace.laurentK0Equiv ℚ
            (LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
              (Φ.obj ((Over.pullback (𝟙 Bool) ⋙ Over.map (𝟙 Bool)).obj (Over.mk (𝟙 Bool))))) =
          1) := by
  refine ⟨PaperLib.CategoryTheory.Over.isIso_beckChevalley_bool_id,
    fun Φ A ↦ overBeckChevalley_iso_laurentK0_of.{0}
      (GradedVectorSpace.finiteExactStructure ℚ)
      PaperLib.CategoryTheory.Over.isPullback_bool_id Φ A, ?_⟩
  refine ⟨(Functor.const (Over Bool)).obj (GradedVectorSpace.unitFinite ℚ), ?_, ?_, ?_⟩
  · exact overBeckChevalley_iso_laurentK0_of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
      PaperLib.CategoryTheory.Over.isPullback_bool_id
      ((Functor.const (Over Bool)).obj (GradedVectorSpace.unitFinite ℚ))
      (Over.mk (𝟙 Bool))
  · exact laurentK0_unitFinite_ne_zero ℚ
  · simp [GradedVectorSpace.laurentK0Equiv_of, GradedVectorSpace.gradedDimension_unit]

/-- Concrete positive monic slice retraction witness on integer doubling `n ↦ 2 * n` in `Type 0`
and finite `ℤ`-graded `ℚ`-vector spaces: `PaperLib.CategoryTheory.Over.mono_ofHom_int_mul_two`
induces exact `LaurentK0` pullback retraction for all realizations
`Φ : Over ℤ ⥤ (GradedVectorSpace.finite ℚ).FullSubcategory` and exhibits a nonzero retracted class
at `Over.mk (𝟙 ℤ)`. -/
theorem intMulTwo_mono_sliceK0_pullback_witness :
    let f : (ℤ : Type 0) ⟶ (ℤ : Type 0) := TypeCat.ofHom (fun n : ℤ ↦ 2 * n)
    Mono f ∧
      (∀ (Φ : Over (ℤ : Type 0) ⥤ (GradedVectorSpace.finite ℚ).FullSubcategory)
        (A : Over (ℤ : Type 0)),
        LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj ((Over.pullback f).obj ((Over.map f).obj A))) =
          LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ) (Φ.obj A)) ∧
      (∃ (Φ : Over (ℤ : Type 0) ⥤ (GradedVectorSpace.finite ℚ).FullSubcategory),
        LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj ((Over.pullback f).obj ((Over.map f).obj (Over.mk (𝟙 (ℤ : Type 0)))))) =
          LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj (Over.mk (𝟙 (ℤ : Type 0)))) ∧
        LaurentK0.of.{0} (GradedVectorSpace.finiteExactStructure ℚ)
            (Φ.obj (Over.mk (𝟙 (ℤ : Type 0)))) ≠ 0) := by
  intro f
  have : Mono f := PaperLib.CategoryTheory.Over.mono_ofHom_int_mul_two
  refine ⟨inferInstance,
    fun Φ A ↦ overFullyFaithfulMapOfMono_sliceLaurentK0_pullback.{0}
      (GradedVectorSpace.finiteExactStructure ℚ) f Φ A, ?_⟩
  refine ⟨(Functor.const (Over (ℤ : Type 0))).obj (GradedVectorSpace.unitFinite ℚ), ?_, ?_⟩
  · exact overFullyFaithfulMapOfMono_sliceLaurentK0_pullback.{0}
      (GradedVectorSpace.finiteExactStructure ℚ) f
      ((Functor.const (Over (ℤ : Type 0))).obj (GradedVectorSpace.unitFinite ℚ))
      (Over.mk (𝟙 (ℤ : Type 0)))
  · exact laurentK0_unitFinite_ne_zero ℚ

/-- Concrete negative sharpness witness for Beck–Chevalley base change: on `Bool` in `Type 0`, the
degenerate constant-`false` commutative square
`PaperLib.CategoryTheory.Over.commSq_bool_const_false` fails to be a pullback square, and its
slice Beck–Chevalley transformation fails to be an isomorphism. -/
theorem boolConstFalse_beckChevalley_negative_sharpness_witness :
    ¬ IsPullback (𝟙 Bool) (𝟙 Bool) (TypeCat.ofHom (Function.const Bool false))
        (TypeCat.ofHom (Function.const Bool false)) ∧
      ¬ IsIso (PaperLib.CategoryTheory.Over.beckChevalley
        PaperLib.CategoryTheory.Over.commSq_bool_const_false) :=
  ⟨PaperLib.CategoryTheory.Over.not_isPullback_bool_const_false,
    PaperLib.CategoryTheory.Over.not_isIso_beckChevalley_bool_const_false⟩

/-- Concrete negative sharpness witness for monic slice retractions: for the constant-zero map on
`ℤ` in `Type 0`, monomorphicity, fullness of `Over.map`, and invertibility of
`(Over.mapPullbackAdj _).unit` all fail simultaneously. -/
theorem intZero_mono_adjunction_negative_sharpness_witness :
    let z : (ℤ : Type 0) ⟶ (ℤ : Type 0) := TypeCat.ofHom (Function.const ℤ (0 : ℤ))
    ¬ Mono z ∧ ¬ (Over.map z).Full ∧ ¬ IsIso (Over.mapPullbackAdj z).unit :=
  ⟨PaperLib.CategoryTheory.Over.not_mono_ofHom_int_zero,
    PaperLib.CategoryTheory.Over.not_full_map_ofHom_int_zero,
    PaperLib.CategoryTheory.Over.not_isIso_mapPullbackAdj_unit_ofHom_int_zero⟩

end ConcreteWitnesses

end CategoryTheory.LaurentK0BeckChevInterop
