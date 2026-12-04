module

public import PaperLib.CategoryTheory.Monad.Coalgebra.Basic
public import PaperLib.CategoryTheory.RegularCategory.ProperFactorization
public import Mathlib.CategoryTheory.Monad.Algebra

import PaperLib.CategoryTheory.MorphismProperty.Functorial

/-!
# Lifting Orthogonal and Proper Factorization Systems to Coalgebras and Algebras

This module lifts orthogonal factorization systems `(W₁, W₂)` and proper factorization systems from
a base category `C` to:

1. Endofunctor coalgebras `Endofunctor.Coalgebra F` whenever `F : C ⥤ C` preserves `W₂`.
2. Endofunctor algebras `Endofunctor.Algebra F` whenever `F : C ⥤ C` preserves `W₁`, via
   opposite-category duality `Endofunctor.Algebra.equivCoalgebraOp F` together with explicit
   carrier-preserving `MapFactorizationData`.
3. Eilenberg–Moore algebras `Monad.Algebra T` whenever the underlying functor of `T : Monad C`
   preserves `W₁`, verifying the monad unit and associativity laws by unique diagonal lifting.
4. Pointed endofunctor coalgebras `Endofunctor.PointedCoalgebra F I` along the composite forgetful
   functor `PointedCoalgebra.forgetToBase F I : PointedCoalgebra F I ⥤ C` whenever `F` preserves
   `W₂`.
5. Concrete `(epimorphisms (Type u), monomorphisms (Type u))` proper factorization instances and
   non-vacuity witnesses on `Type u`, including the `Option` monad and the deterministic Moore
   automaton homomorphism `fourStateFstHom` on `mooreAutomatonFunctor`.

## Main definitions

- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.mapFactorizationData`: lifting of base
  `(W₁, W₂)`-factorization data to `Endofunctor.Coalgebra F` when `F` preserves `W₂`.
- `PaperLib.CategoryTheory.Endofunctor.Algebra.mapFactorizationData`: dual lifting of
  `(W₁, W₂)`-factorization data to `Endofunctor.Algebra F` when `F` preserves `W₁`.
- `PaperLib.CategoryTheory.Monad.Algebra.mapFactorizationData`: lifting of factorization data to
  Eilenberg–Moore algebras `Monad.Algebra T` when `T` preserves `W₁`.
- `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.forgetToBase`,
  `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra.mapFactorizationData`: composite forgetful
  functor `PointedCoalgebra F I ⥤ C` and lifted factorization data on
  `Endofunctor.PointedCoalgebra F I`.
- In `PaperLib.CategoryTheory.Endofunctor`: `fourStateFstBaseFactorization`,
  `fourStateFstFactorization`, `threeStateSteadyPointedCoalgebra`,
  `twoStateSteadyPointedCoalgebra`, `threeToTwoSteadyHom`, `twoToThreeSteadyHom`, `optionMonad`,
  `twoElemOptionAlgebra`, `threeElemOptionAlgebra`, `threeToTwoOptionHom`, `twoToThreeOptionHom`:
  explicit `Type u` Moore automaton and `Option` monad witnesses.

## Main results

- In `PaperLib.CategoryTheory.Endofunctor.Coalgebra`: `mapFactorizationData_Z_str_uniq`,
  `hasUniqueLiftingProperty_of_mem_inverseImage_forget`, `hasFactorization_inverseImage_forget`,
  `isOrthogonalFactorization_inverseImage_forget`, `isProperFactorization_inverseImage_forget`,
  `isProperFactorization_epimorphisms_monomorphisms_type`: lifting of orthogonal and proper
  factorization systems to `Endofunctor.Coalgebra F`.
- In `PaperLib.CategoryTheory.Endofunctor.Algebra`: `mapFactorizationData_Z_str_uniq`,
  `hasFactorization_inverseImage_forget`, `isOrthogonalFactorization_inverseImage_forget`,
  `isProperFactorization_inverseImage_forget`: dual lifting to `Endofunctor.Algebra F` via
  `Algebra.equivCoalgebraOp F`.
- In `PaperLib.CategoryTheory.Monad.Algebra`: `mapFactorizationData_Z_a_uniq`,
  `hasFactorization_inverseImage_forget`, `isOrthogonalFactorization_inverseImage_forget`,
  `isProperFactorization_inverseImage_forget`,
  `isProperFactorization_epimorphisms_monomorphisms_type`: lifting of orthogonal and proper
  factorization systems to Eilenberg–Moore algebras `Monad.Algebra T`.
- In `PaperLib.CategoryTheory.Endofunctor.PointedCoalgebra`: `hasFactorization_inverseImage`,
  `isOrthogonalFactorization_inverseImage`, `isProperFactorization_inverseImage`,
  `isProperFactorization_epimorphisms_monomorphisms_type`: lifting of orthogonal and proper
  factorization systems to `Endofunctor.PointedCoalgebra F I`.
- In `PaperLib.CategoryTheory.Endofunctor`: `mooreAutomatonFunctor_preserves_monomorphisms`,
  `isProperFactorization_pointedCoalgebra_mooreAutomaton`, `fourStateFstFactorization_Z`,
  `not_isIso_fourStateFstFactorization_i`,
  `exists_strict_factorization_pointedCoalgebra_mooreAutomaton`,
  `optionMonad_preserves_epimorphisms`, `isProperFactorization_monadAlgebra_optionMonad`,
  `exists_strict_factorization_monadAlgebra_optionMonad`: proper factorization instances and strict
  non-degeneracy witnesses on `Type u`.

## References

- Peter J. Freyd and G. M. Kelly, *Categories of continuous functors, I*, Journal of Pure and
  Applied Algebra **2** (1972), 169–191, DOI: 10.1016/0022-4049(72)90001-1.
- Jiří Adámek and Hans-E. Porst, *From varieties of algebras to covarieties of coalgebras*,
  Electronic Notes in Theoretical Computer Science **44** (2001), 27–46,
  DOI: 10.1016/S1571-0661(04)80901-0.
- Jiří Adámek, *Introduction to coalgebra*, Theory and Applications of Categories **14** (2005),
  157–199, DOI: 10.70930/tac/oj2bs96h.
- Jiří Adámek, Horst Herrlich, and George E. Strecker, *Abstract and Concrete Categories: The Joy
  of Cats*, John Wiley & Sons, New York, 1990, ISBN: 0-471-60922-6.
- Jiří Adámek and Jiří Rosický, *Locally Presentable and Accessible Categories*, London
  Mathematical Society Lecture Note Series **189**, Cambridge University Press, 1994,
  ISBN: 0-521-42261-2, DOI: 10.1017/CBO9780511600579.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications **50**, Cambridge University Press, 1994,
  ISBN: 0-521-44178-1, DOI: 10.1017/CBO9780511525858.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Category Opposite
open _root_.CategoryTheory.MorphismProperty
open _root_.CategoryTheory.Endofunctor (Algebra Coalgebra)
open PaperLib.CategoryTheory.MorphismProperty (IsProperFactorization)

namespace Endofunctor

/-! ### 1. Lifting Orthogonal Factorization Systems to Endofunctor Coalgebras -/

namespace Coalgebra

variable {C : Type u} [Category.{v} C]

/-- Given an orthogonal factorization system `(W₁, W₂)` on `C` and an endofunctor `F : C ⥤ C`
preserving `W₂`, any `(W₁, W₂)`-factorization `d` of `f.f` in `C` lifts to a factorization of `f`
in `Coalgebra F` with the exact same intermediate carrier `d.Z` and underlying morphisms `d.i`,
`d.p`. -/
@[expose]
noncomputable def mapFactorizationData {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : Coalgebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    MapFactorizationData
      (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
      (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) f :=
  have : HasUniqueLiftingProperty d.i (F.map d.p) :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d.i (F.map d.p) d.hi (hFW₂ d.hp)
  have sq : CommSq (X.str ≫ F.map d.i) d.i (F.map d.p) (d.p ≫ Y.str) :=
    ⟨by rw [assoc, ← F.map_comp, d.fac, f.h, ← d.fac_assoc]⟩
  { Z := { V := d.Z, str := sq.lift }
    i := { f := d.i, h := sq.fac_left.symm }
    p := { f := d.p, h := sq.fac_right }
    fac := _root_.CategoryTheory.Endofunctor.Coalgebra.ext d.fac
    hi := d.hi
    hp := d.hp }

/-- The intermediate carrier of `Coalgebra.mapFactorizationData hFW₂ f d` is `d.Z`. -/
@[simp]
theorem mapFactorizationData_Z_V {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : Coalgebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₂ f d).Z.V = d.Z :=
  rfl

/-- The underlying left factor of `Coalgebra.mapFactorizationData hFW₂ f d` is `d.i`. -/
@[simp]
theorem mapFactorizationData_i_f {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : Coalgebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₂ f d).i.f = d.i :=
  rfl

/-- The underlying right factor of `Coalgebra.mapFactorizationData hFW₂ f d` is `d.p`. -/
@[simp]
theorem mapFactorizationData_p_f {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : Coalgebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₂ f d).p.f = d.p :=
  rfl

/-- Uniqueness of the lifted coalgebra structure on `d.Z`: any coalgebra structure `μ` making `d.i`
and `d.p` coalgebra homomorphisms coincides with `(mapFactorizationData hFW₂ f d).Z.str`. -/
theorem mapFactorizationData_Z_str_uniq {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : Coalgebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f)
    (μ : d.Z ⟶ F.obj d.Z)
    (hμ₁ : X.str ≫ F.map d.i = d.i ≫ μ)
    (hμ₂ : μ ≫ F.map d.p = d.p ≫ Y.str) :
    μ = (mapFactorizationData hFW₂ f d).Z.str := by
  have : HasUniqueLiftingProperty d.i (F.map d.p) :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d.i (F.map d.p) d.hi (hFW₂ d.hp)
  have sq : CommSq (X.str ≫ F.map d.i) d.i (F.map d.p) (d.p ≫ Y.str) :=
    ⟨by rw [assoc, ← F.map_comp, d.fac, f.h, ← d.fac_assoc]⟩
  exact HasUniqueLiftingProperty.lift_eq_of_fac sq μ (mapFactorizationData hFW₂ f d).Z.str
    hμ₁.symm hμ₂ (mapFactorizationData hFW₂ f d).i.h.symm (mapFactorizationData hFW₂ f d).p.h

/-- Unique diagonal lifting in `Coalgebra F` between morphisms whose underlying arrows lie in `W₁`
and `W₂`, whenever `F` preserves `W₂`. -/
theorem hasUniqueLiftingProperty_of_mem_inverseImage_forget
    {F : C ⥤ C} {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {A B X Y : Coalgebra F} (e : A ⟶ B) (m : X ⟶ Y)
    (he : W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) e)
    (hm : W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F) m) :
    HasUniqueLiftingProperty e m := by
  have : HasUniqueLiftingProperty e.f m.f :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem e.f m.f he hm
  have : HasUniqueLiftingProperty e.f (F.map m.f) :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem e.f (F.map m.f) he (hFW₂ hm)
  refine
    { toHasLiftingProperty := ⟨fun {f g} sq ↦ ?_⟩
      subsingleton_liftStruct := fun {f g} sq ↦ ⟨fun l₁ l₂ ↦ ?_⟩ }
  · let sqC : CommSq f.f e.f m.f g.f :=
      ⟨congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f sq.w⟩
    let l : B.V ⟶ X.V := sqC.lift
    have hl_left : e.f ≫ l = f.f := sqC.fac_left
    have hl_right : l ≫ m.f = g.f := sqC.fac_right
    have sqF : CommSq (f.f ≫ X.str) e.f (F.map m.f) (B.str ≫ F.map g.f) :=
      ⟨by rw [assoc, m.h, ← assoc, sqC.w, assoc, ← g.h]⟩
    have hl_str : B.str ≫ F.map l = l ≫ X.str := by
      refine HasUniqueLiftingProperty.lift_eq_of_fac sqF (B.str ≫ F.map l) (l ≫ X.str)
        ?_ ?_ ?_ ?_
      · rw [← assoc, ← e.h, assoc, ← F.map_comp, hl_left, f.h]
      · rw [assoc, ← F.map_comp, hl_right]
      · rw [← assoc, hl_left]
      · rw [assoc, m.h, ← assoc, hl_right, ← g.h]
    exact ⟨⟨{
      l := { f := l, h := hl_str }
      fac_left := _root_.CategoryTheory.Endofunctor.Coalgebra.ext hl_left
      fac_right := _root_.CategoryTheory.Endofunctor.Coalgebra.ext hl_right
    }⟩⟩
  · let sqC : CommSq f.f e.f m.f g.f :=
      ⟨congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f sq.w⟩
    refine CommSq.LiftStruct.ext (_root_.CategoryTheory.Endofunctor.Coalgebra.ext ?_)
    exact HasUniqueLiftingProperty.lift_eq_of_fac sqC l₁.l.f l₂.l.f
      (congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f l₁.fac_left)
      (congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f l₁.fac_right)
      (congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f l₂.fac_left)
      (congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f l₂.fac_right)

/-- Existence of factorizations in `Coalgebra F` along the lifted classes whenever `F` preserves
`W₂`. -/
theorem hasFactorization_inverseImage_forget
    {F : C ⥤ C} {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m)) :
    HasFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
      (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) where
  nonempty_mapFactorizationData f :=
    ⟨mapFactorizationData hFW₂ f (factorizationData W₁ W₂ f.f)⟩

/-- Lifting theorem for orthogonal factorization systems to `Endofunctor.Coalgebra F`: when `F`
preserves `W₂`, preimages along `Coalgebra.forget F` form an orthogonal factorization system on
`Coalgebra F`. -/
theorem isOrthogonalFactorization_inverseImage_forget
    {F : C ⥤ C} {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m)) :
    IsOrthogonalFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
      (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) := by
  have := IsOrthogonalFactorization.isStableUnderRetracts_left W₁ W₂
  have := IsOrthogonalFactorization.isStableUnderRetracts_right W₁ W₂
  have := hasFactorization_inverseImage_forget (W₁ := W₁) hFW₂
  exact IsOrthogonalFactorization.mk'
    (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
    (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
    fun e m he hm ↦ hasUniqueLiftingProperty_of_mem_inverseImage_forget hFW₂ e m he hm

/-- Lifting theorem for proper factorization systems to `Endofunctor.Coalgebra F`: when `(W₁, W₂)`
is a proper factorization system on `C` and `F` preserves `W₂`, the lifted system on `Coalgebra F`
is also proper. -/
theorem isProperFactorization_inverseImage_forget
    {F : C ⥤ C} {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m)) :
    IsProperFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
      (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) where
  toIsOrthogonalFactorization := isOrthogonalFactorization_inverseImage_forget hFW₂
  le_epimorphisms := fun _ _ f hf ↦ by
    have : Epi f.f := IsProperFactorization.epi_of_mem_left (W₂ := W₂) hf
    exact _root_.CategoryTheory.Endofunctor.Coalgebra.epi_of_epi f
  le_monomorphisms := fun _ _ f hf ↦ by
    have : Mono f.f := IsProperFactorization.mono_of_mem_right (W₁ := W₁) hf
    exact _root_.CategoryTheory.Endofunctor.Coalgebra.mono_of_mono f

end Coalgebra

/-! ### 2. Dual Lifting to Endofunctor Algebras -/

namespace Algebra

variable {C : Type u} [Category.{v} C]

/-- Dual lifting of factorization data to `Endofunctor.Algebra F`: given an orthogonal
factorization system `(W₁, W₂)` on `C` and `F : C ⥤ C` preserving `W₁`, lifts any
`MapFactorizationData W₁ W₂ f.f` to `MapFactorizationData` in `Algebra F` via opposite coalgebra
duality on `F.op`, preserving the intermediate object `d.Z` and underlying morphisms `d.i`,
`d.p`. -/
@[expose]
noncomputable def mapFactorizationData {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (F.map e))
    {X Y : Algebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    MapFactorizationData
      (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget F))
      (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget F)) f :=
  let Xop : Coalgebra F.op := { V := op X.a, str := X.str.op }
  let Yop : Coalgebra F.op := { V := op Y.a, str := Y.str.op }
  let fOp : Yop ⟶ Xop :=
    { f := f.f.op
      h := Quiver.Hom.unop_inj (by
        rw [unop_comp, unop_comp]
        change F.map f.f ≫ Y.str = X.str ≫ f.f
        exact f.h) }
  let dOp : MapFactorizationData W₂.op W₁.op fOp.f :=
    { Z := op d.Z
      i := d.p.op
      p := d.i.op
      fac := Quiver.Hom.unop_inj (by rw [unop_comp]; exact d.fac)
      hi := d.hp
      hp := d.hi }
  let dc := Coalgebra.mapFactorizationData (F := F.op) (W₁ := W₂.op) (W₂ := W₁.op)
    (fun _ _ _ hm ↦ hFW₁ hm) fOp dOp
  { Z := { a := d.Z, str := dc.Z.str.unop }
    i :=
      { f := d.i
        h := by
          have h := congrArg Quiver.Hom.unop dc.p.h
          rw [unop_comp, unop_comp] at h
          change F.map d.i ≫ dc.Z.str.unop = X.str ≫ d.i at h
          exact h }
    p :=
      { f := d.p
        h := by
          have h := congrArg Quiver.Hom.unop dc.i.h
          rw [unop_comp, unop_comp] at h
          change F.map d.p ≫ Y.str = dc.Z.str.unop ≫ d.p at h
          exact h }
    fac := _root_.CategoryTheory.Endofunctor.Algebra.ext d.fac
    hi := d.hi
    hp := d.hp }

/-- The intermediate carrier of `Algebra.mapFactorizationData hFW₁ f d` is `d.Z`. -/
@[simp]
theorem mapFactorizationData_Z_a {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (F.map e))
    {X Y : Algebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₁ f d).Z.a = d.Z :=
  rfl

/-- The underlying left factor of `Algebra.mapFactorizationData hFW₁ f d` is `d.i`. -/
@[simp]
theorem mapFactorizationData_i_f {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (F.map e))
    {X Y : Algebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₁ f d).i.f = d.i :=
  rfl

/-- The underlying right factor of `Algebra.mapFactorizationData hFW₁ f d` is `d.p`. -/
@[simp]
theorem mapFactorizationData_p_f {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (F.map e))
    {X Y : Algebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₁ f d).p.f = d.p :=
  rfl

/-- Uniqueness of the lifted algebra structure on `d.Z`: any algebra structure `α` making `d.i`
and `d.p` algebra homomorphisms coincides with `(mapFactorizationData hFW₁ f d).Z.str`. -/
theorem mapFactorizationData_Z_str_uniq {F : C ⥤ C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (F.map e))
    {X Y : Algebra F} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f)
    (α : F.obj d.Z ⟶ d.Z)
    (hα₁ : F.map d.i ≫ α = X.str ≫ d.i)
    (hα₂ : F.map d.p ≫ Y.str = α ≫ d.p) :
    α = (mapFactorizationData hFW₁ f d).Z.str := by
  let Xop : Coalgebra F.op := { V := op X.a, str := X.str.op }
  let Yop : Coalgebra F.op := { V := op Y.a, str := Y.str.op }
  let fOp : Yop ⟶ Xop :=
    { f := f.f.op
      h := Quiver.Hom.unop_inj (by
        rw [unop_comp, unop_comp]
        change F.map f.f ≫ Y.str = X.str ≫ f.f
        exact f.h) }
  let dOp : MapFactorizationData W₂.op W₁.op fOp.f :=
    { Z := op d.Z
      i := d.p.op
      p := d.i.op
      fac := Quiver.Hom.unop_inj (by rw [unop_comp]; exact d.fac)
      hi := d.hp
      hp := d.hi }
  have hop := Coalgebra.mapFactorizationData_Z_str_uniq
    (F := F.op) (W₁ := W₂.op) (W₂ := W₁.op)
    (fun _ _ _ hm ↦ hFW₁ hm) fOp dOp α.op
    (Quiver.Hom.unop_inj (by
      rw [unop_comp, unop_comp]
      change F.map d.p ≫ Y.str = α ≫ d.p
      exact hα₂))
    (Quiver.Hom.unop_inj (by
      rw [unop_comp, unop_comp]
      change F.map d.i ≫ α = X.str ≫ d.i
      exact hα₁))
  exact Quiver.Hom.op_inj hop

/-- Existence of factorizations in `Algebra F` along the lifted classes whenever `F` preserves
`W₁`. -/
theorem hasFactorization_inverseImage_forget
    {F : C ⥤ C} {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hFW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (F.map e)) :
    HasFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget F))
      (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget F)) where
  nonempty_mapFactorizationData f :=
    ⟨mapFactorizationData hFW₁ f (factorizationData W₁ W₂ f.f)⟩

/-- Dual lifting theorem for orthogonal factorization systems to `Endofunctor.Algebra F`: proved
via opposite duality `Algebra.equivCoalgebraOp F` from `Coalgebra` on `F.op`. -/
theorem isOrthogonalFactorization_inverseImage_forget
    {F : C ⥤ C} {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hFW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (F.map e)) :
    IsOrthogonalFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget F))
      (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget F)) := by
  have : IsOrthogonalFactorization
      (W₂.op.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op))
      (W₁.op.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op)) :=
    Coalgebra.isOrthogonalFactorization_inverseImage_forget
      (F := F.op) (W₁ := W₂.op) (W₂ := W₁.op) fun _ _ _ hm ↦ hFW₁ hm
  have : IsOrthogonalFactorization
      (W₁.op.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op)).op
      (W₂.op.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op)).op :=
    IsOrthogonalFactorization.op
  exact IsOrthogonalFactorization.inverseImage
    (W₁.op.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op)).op
    (W₂.op.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F.op)).op
    (Algebra.equivCoalgebraOp F).functor

/-- Dual lifting theorem for proper factorization systems to `Endofunctor.Algebra F`: when
`(W₁, W₂)` is proper on `C` and `F` preserves `W₁`, the lifted system on `Algebra F` is proper. -/
theorem isProperFactorization_inverseImage_forget
    {F : C ⥤ C} {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    (hFW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (F.map e)) :
    IsProperFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget F))
      (W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget F)) where
  toIsOrthogonalFactorization := isOrthogonalFactorization_inverseImage_forget hFW₁
  le_epimorphisms := fun _ _ f hf ↦ by
    have : Epi f.f := IsProperFactorization.epi_of_mem_left (W₂ := W₂) hf
    exact _root_.CategoryTheory.Endofunctor.Algebra.epi_of_epi f
  le_monomorphisms := fun _ _ f hf ↦ by
    have : Mono f.f := IsProperFactorization.mono_of_mem_right (W₁ := W₁) hf
    exact _root_.CategoryTheory.Endofunctor.Algebra.mono_of_mono f

end Algebra

end Endofunctor

/-! ### 3. Lifting to Eilenberg–Moore Algebras of a Monad -/

namespace Monad.Algebra

variable {C : Type u} [Category.{v} C]

private def toEndofunctorAlgebra (T : _root_.CategoryTheory.Monad C) :
    _root_.CategoryTheory.Monad.Algebra T ⥤ _root_.CategoryTheory.Endofunctor.Algebra (T : C ⥤ C)
    where
  obj A := ⟨A.A, A.a⟩
  map f := ⟨f.f, f.h⟩

private instance instFaithfulToEndofunctorAlgebra (T : _root_.CategoryTheory.Monad C) :
    (toEndofunctorAlgebra T).Faithful where
  map_injective h :=
    _root_.CategoryTheory.Monad.Algebra.Hom.ext
      (congrArg _root_.CategoryTheory.Endofunctor.Algebra.Hom.f h)

/-- Lifting of factorization data to Eilenberg–Moore algebras `Monad.Algebra T`: given an
orthogonal factorization system `(W₁, W₂)` on `C` and a monad `T` whose underlying endofunctor
preserves `W₁`, lifts any `MapFactorizationData W₁ W₂ f.f` to a `Monad.Algebra T` factorization
with the exact same intermediate object `d.Z` and underlying morphisms `d.i`, `d.p`, verifying
`unit` and `assoc` via diagonal fill-in against `W₁ d.i` and `W₁ (T.map (T.map d.i))`. -/
@[expose]
noncomputable def mapFactorizationData {T : _root_.CategoryTheory.Monad C}
    {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hTW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (T.map e))
    {X Y : _root_.CategoryTheory.Monad.Algebra T} (f : X ⟶ Y)
    (d : MapFactorizationData W₁ W₂ f.f) :
    MapFactorizationData
      (W₁.inverseImage (_root_.CategoryTheory.Monad.forget T))
      (W₂.inverseImage (_root_.CategoryTheory.Monad.forget T)) f :=
  let dAlg := Endofunctor.Algebra.mapFactorizationData (F := (T : C ⥤ C)) hTW₁
    (⟨f.f, f.h⟩ :
      (⟨X.A, X.a⟩ : _root_.CategoryTheory.Endofunctor.Algebra (T : C ⥤ C)) ⟶ ⟨Y.A, Y.a⟩) d
  let α : (T : C ⥤ C).obj d.Z ⟶ d.Z := dAlg.Z.str
  have hα_i : (T : C ⥤ C).map d.i ≫ α = X.a ≫ d.i := dAlg.i.h
  have hα_p : (T : C ⥤ C).map d.p ≫ Y.a = α ≫ d.p := dAlg.p.h
  have hunit : T.η.app d.Z ≫ α = 𝟙 d.Z := by
    have : HasUniqueLiftingProperty d.i d.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d.i d.p d.hi d.hp
    refine HasUniqueLiftingProperty.lift_eq_of_fac
      (⟨rfl⟩ : CommSq d.i d.i d.p d.p) (T.η.app d.Z ≫ α) (𝟙 d.Z)
      ?_ ?_ (Category.comp_id d.i) (Category.id_comp d.p)
    · calc d.i ≫ T.η.app d.Z ≫ α
          = (d.i ≫ T.η.app d.Z) ≫ α := (Category.assoc _ _ _).symm
        _ = (T.η.app X.A ≫ T.map d.i) ≫ α := by rw [T.unit_naturality (f := d.i)]
        _ = T.η.app X.A ≫ T.map d.i ≫ α := Category.assoc _ _ _
        _ = T.η.app X.A ≫ X.a ≫ d.i := by rw [hα_i]
        _ = (T.η.app X.A ≫ X.a) ≫ d.i := (Category.assoc _ _ _).symm
        _ = d.i := by rw [X.unit, Category.id_comp d.i]
    · calc (T.η.app d.Z ≫ α) ≫ d.p
          = T.η.app d.Z ≫ α ≫ d.p := Category.assoc _ _ _
        _ = T.η.app d.Z ≫ T.map d.p ≫ Y.a := by rw [← hα_p]
        _ = (T.η.app d.Z ≫ T.map d.p) ≫ Y.a := (Category.assoc _ _ _).symm
        _ = (d.p ≫ T.η.app Y.A) ≫ Y.a := by rw [← T.unit_naturality (f := d.p)]
        _ = d.p ≫ T.η.app Y.A ≫ Y.a := Category.assoc _ _ _
        _ = d.p := by rw [Y.unit, Category.comp_id d.p]
  have hassoc : T.μ.app d.Z ≫ α = (T : C ⥤ C).map α ≫ α := by
    have : HasUniqueLiftingProperty (T.map (T.map d.i)) d.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
        (T.map (T.map d.i)) d.p (hTW₁ (hTW₁ d.hi)) d.hp
    have sqAssoc : CommSq
        (T.map X.a ≫ X.a ≫ d.i)
        (T.map (T.map d.i))
        d.p
        (T.map (T.map d.p) ≫ T.map Y.a ≫ Y.a) :=
      ⟨calc (T.map X.a ≫ X.a ≫ d.i) ≫ d.p
            = T.map X.a ≫ X.a ≫ d.i ≫ d.p := by rw [Category.assoc, Category.assoc]
          _ = T.map X.a ≫ X.a ≫ f.f := by rw [d.fac]
          _ = (T.map X.a ≫ T.map f.f) ≫ Y.a := by rw [← f.h, Category.assoc]
          _ = T.map (X.a ≫ f.f) ≫ Y.a := by rw [← T.map_comp]
          _ = T.map (T.map f.f ≫ Y.a) ≫ Y.a := by rw [f.h]
          _ = (T.map (T.map f.f) ≫ T.map Y.a) ≫ Y.a := by rw [T.map_comp]
          _ = T.map (T.map (d.i ≫ d.p)) ≫ T.map Y.a ≫ Y.a := by rw [d.fac, Category.assoc]
          _ = T.map (T.map d.i ≫ T.map d.p) ≫ T.map Y.a ≫ Y.a := by rw [T.map_comp]
          _ = T.map (T.map d.i) ≫ T.map (T.map d.p) ≫ T.map Y.a ≫ Y.a := by
                rw [T.map_comp, Category.assoc]⟩
    refine HasUniqueLiftingProperty.lift_eq_of_fac sqAssoc
      (T.μ.app d.Z ≫ α) (T.map α ≫ α) ?_ ?_ ?_ ?_
    · calc T.map (T.map d.i) ≫ T.μ.app d.Z ≫ α
          = (T.map (T.map d.i) ≫ T.μ.app d.Z) ≫ α := (Category.assoc _ _ _).symm
        _ = (T.μ.app X.A ≫ T.map d.i) ≫ α := by rw [T.mu_naturality (f := d.i)]
        _ = T.μ.app X.A ≫ T.map d.i ≫ α := Category.assoc _ _ _
        _ = (T.μ.app X.A ≫ X.a) ≫ d.i := by rw [hα_i, Category.assoc]
        _ = T.map X.a ≫ X.a ≫ d.i := by rw [X.assoc, Category.assoc]
    · calc (T.μ.app d.Z ≫ α) ≫ d.p
          = T.μ.app d.Z ≫ α ≫ d.p := Category.assoc _ _ _
        _ = (T.μ.app d.Z ≫ T.map d.p) ≫ Y.a := by rw [← hα_p, Category.assoc]
        _ = (T.map (T.map d.p) ≫ T.μ.app Y.A) ≫ Y.a := by rw [← T.mu_naturality (f := d.p)]
        _ = T.map (T.map d.p) ≫ T.μ.app Y.A ≫ Y.a := Category.assoc _ _ _
        _ = T.map (T.map d.p) ≫ T.map Y.a ≫ Y.a := by rw [Y.assoc]
    · calc T.map (T.map d.i) ≫ T.map α ≫ α
          = (T.map (T.map d.i) ≫ T.map α) ≫ α := (Category.assoc _ _ _).symm
        _ = T.map (T.map d.i ≫ α) ≫ α := by rw [← T.map_comp]
        _ = T.map (X.a ≫ d.i) ≫ α := by rw [hα_i]
        _ = T.map X.a ≫ T.map d.i ≫ α := by rw [T.map_comp, Category.assoc]
        _ = T.map X.a ≫ X.a ≫ d.i := by rw [hα_i]
    · calc (T.map α ≫ α) ≫ d.p
          = T.map α ≫ α ≫ d.p := Category.assoc _ _ _
        _ = (T.map α ≫ T.map d.p) ≫ Y.a := by rw [← hα_p, Category.assoc]
        _ = T.map (α ≫ d.p) ≫ Y.a := by rw [← T.map_comp]
        _ = T.map (T.map d.p ≫ Y.a) ≫ Y.a := by rw [← hα_p]
        _ = T.map (T.map d.p) ≫ T.map Y.a ≫ Y.a := by rw [T.map_comp, Category.assoc]
  { Z := { A := d.Z, a := α, unit := hunit, assoc := hassoc }
    i := { f := d.i, h := hα_i }
    p := { f := d.p, h := hα_p }
    fac := _root_.CategoryTheory.Monad.Algebra.Hom.ext d.fac
    hi := d.hi
    hp := d.hp }

/-- The intermediate carrier of `Monad.Algebra.mapFactorizationData hTW₁ f d` is `d.Z`. -/
@[simp]
theorem mapFactorizationData_Z_A {T : _root_.CategoryTheory.Monad C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hTW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (T.map e))
    {X Y : _root_.CategoryTheory.Monad.Algebra T} (f : X ⟶ Y)
    (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hTW₁ f d).Z.A = d.Z :=
  rfl

/-- The underlying left factor of `Monad.Algebra.mapFactorizationData hTW₁ f d` is `d.i`. -/
@[simp]
theorem mapFactorizationData_i_f {T : _root_.CategoryTheory.Monad C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hTW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (T.map e))
    {X Y : _root_.CategoryTheory.Monad.Algebra T} (f : X ⟶ Y)
    (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hTW₁ f d).i.f = d.i :=
  rfl

/-- The underlying right factor of `Monad.Algebra.mapFactorizationData hTW₁ f d` is `d.p`. -/
@[simp]
theorem mapFactorizationData_p_f {T : _root_.CategoryTheory.Monad C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hTW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (T.map e))
    {X Y : _root_.CategoryTheory.Monad.Algebra T} (f : X ⟶ Y)
    (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hTW₁ f d).p.f = d.p :=
  rfl

/-- Uniqueness of the lifted `T`-algebra structure on `d.Z`: any `T`-algebra structure `α` making
`d.i` and `d.p` `T`-algebra homomorphisms coincides with
`(mapFactorizationData hTW₁ f d).Z.a`. -/
theorem mapFactorizationData_Z_a_uniq {T : _root_.CategoryTheory.Monad C}
    {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hTW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (T.map e))
    {X Y : _root_.CategoryTheory.Monad.Algebra T} (f : X ⟶ Y)
    (d : MapFactorizationData W₁ W₂ f.f)
    (α : (T : C ⥤ C).obj d.Z ⟶ d.Z)
    (hα₁ : (T : C ⥤ C).map d.i ≫ α = X.a ≫ d.i)
    (hα₂ : (T : C ⥤ C).map d.p ≫ Y.a = α ≫ d.p) :
    α = (mapFactorizationData hTW₁ f d).Z.a :=
  Endofunctor.Algebra.mapFactorizationData_Z_str_uniq (F := (T : C ⥤ C)) hTW₁
    (⟨f.f, f.h⟩ :
      (⟨X.A, X.a⟩ : _root_.CategoryTheory.Endofunctor.Algebra (T : C ⥤ C)) ⟶ ⟨Y.A, Y.a⟩)
    d α hα₁ hα₂

/-- Existence of factorizations in `Monad.Algebra T` along the lifted classes whenever `T`
preserves `W₁`. -/
theorem hasFactorization_inverseImage_forget
    {T : _root_.CategoryTheory.Monad C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hTW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (T.map e)) :
    HasFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Monad.forget T))
      (W₂.inverseImage (_root_.CategoryTheory.Monad.forget T)) where
  nonempty_mapFactorizationData f :=
    ⟨mapFactorizationData hTW₁ f (factorizationData W₁ W₂ f.f)⟩

/-- Lifting theorem for orthogonal factorization systems to Eilenberg–Moore algebras
`Monad.Algebra T`: when `(W₁, W₂)` is an orthogonal factorization system on `C` and `T` preserves
`W₁`, preimages along `Monad.forget T` form an orthogonal factorization system on
`Monad.Algebra T`. -/
theorem isOrthogonalFactorization_inverseImage_forget
    {T : _root_.CategoryTheory.Monad C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hTW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (T.map e)) :
    IsOrthogonalFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Monad.forget T))
      (W₂.inverseImage (_root_.CategoryTheory.Monad.forget T)) := by
  have := IsOrthogonalFactorization.isStableUnderRetracts_left W₁ W₂
  have := IsOrthogonalFactorization.isStableUnderRetracts_right W₁ W₂
  have := hasFactorization_inverseImage_forget (W₂ := W₂) hTW₁
  have := Endofunctor.Algebra.isOrthogonalFactorization_inverseImage_forget
    (F := (T : C ⥤ C)) (W₁ := W₁) (W₂ := W₂) hTW₁
  refine IsOrthogonalFactorization.mk'
    (W₁.inverseImage (_root_.CategoryTheory.Monad.forget T))
    (W₂.inverseImage (_root_.CategoryTheory.Monad.forget T))
    fun e m he hm ↦ ?_
  have : HasUniqueLiftingProperty
      ((toEndofunctorAlgebra T).map e) ((toEndofunctorAlgebra T).map m) :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
      (W₁ := W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget (T : C ⥤ C)))
      (W₂ := W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Algebra.forget (T : C ⥤ C)))
      ((toEndofunctorAlgebra T).map e) ((toEndofunctorAlgebra T).map m) he hm
  refine
    { toHasLiftingProperty := ⟨fun {f g} sq ↦ ?_⟩
      subsingleton_liftStruct := fun {f g} sq ↦ ⟨fun l₁ l₂ ↦ ?_⟩ }
  · let sqAlg := sq.map (toEndofunctorAlgebra T)
    let lAlg := sqAlg.lift
    exact ⟨⟨{
      l := { f := lAlg.f, h := lAlg.h }
      fac_left := _root_.CategoryTheory.Monad.Algebra.Hom.ext
        (congrArg _root_.CategoryTheory.Endofunctor.Algebra.Hom.f sqAlg.fac_left)
      fac_right := _root_.CategoryTheory.Monad.Algebra.Hom.ext
        (congrArg _root_.CategoryTheory.Endofunctor.Algebra.Hom.f sqAlg.fac_right)
    }⟩⟩
  · let sqAlg := sq.map (toEndofunctorAlgebra T)
    refine CommSq.LiftStruct.ext ((toEndofunctorAlgebra T).map_injective ?_)
    exact HasUniqueLiftingProperty.lift_eq_of_fac sqAlg
      ((toEndofunctorAlgebra T).map l₁.l) ((toEndofunctorAlgebra T).map l₂.l)
      (congrArg (_root_.CategoryTheory.Functor.map (toEndofunctorAlgebra T)) l₁.fac_left)
      (congrArg (_root_.CategoryTheory.Functor.map (toEndofunctorAlgebra T)) l₁.fac_right)
      (congrArg (_root_.CategoryTheory.Functor.map (toEndofunctorAlgebra T)) l₂.fac_left)
      (congrArg (_root_.CategoryTheory.Functor.map (toEndofunctorAlgebra T)) l₂.fac_right)

/-- Lifting theorem for proper factorization systems to Eilenberg–Moore algebras
`Monad.Algebra T`: when `(W₁, W₂)` is proper on `C` and `T` preserves `W₁`, the lifted system on
`Monad.Algebra T` is proper. -/
theorem isProperFactorization_inverseImage_forget
    {T : _root_.CategoryTheory.Monad C} {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    (hTW₁ : ∀ ⦃X Y : C⦄ {e : X ⟶ Y}, W₁ e → W₁ (T.map e)) :
    IsProperFactorization
      (W₁.inverseImage (_root_.CategoryTheory.Monad.forget T))
      (W₂.inverseImage (_root_.CategoryTheory.Monad.forget T)) where
  toIsOrthogonalFactorization := isOrthogonalFactorization_inverseImage_forget hTW₁
  le_epimorphisms := fun _ _ f hf ↦ by
    have : Epi f.f := IsProperFactorization.epi_of_mem_left (W₂ := W₂) hf
    exact _root_.CategoryTheory.Monad.algebra_epi_of_epi T f
  le_monomorphisms := fun _ _ f hf ↦ by
    have : Mono f.f := IsProperFactorization.mono_of_mem_right (W₁ := W₁) hf
    exact _root_.CategoryTheory.Monad.algebra_mono_of_mono T f

end Monad.Algebra

/-! ### 4. Lifting to Pointed Endofunctor Coalgebras -/

namespace Endofunctor.PointedCoalgebra

variable {C : Type u} [Category.{v} C]

/-- Composite forgetful functor `PointedCoalgebra F I ⥤ C` sending `(V, str, point)` to its
carrier `V` in `C`. -/
@[expose, simps!]
def forgetToBase (F : C ⥤ C) (I : C) : PointedCoalgebra F I ⥤ C :=
  PointedCoalgebra.forget F I ⋙ _root_.CategoryTheory.Endofunctor.Coalgebra.forget F

/-- Given an orthogonal factorization system `(W₁, W₂)` on `C` and an endofunctor `F : C ⥤ C`
preserving `W₂`, lifts any `(W₁, W₂)`-factorization `d` of `f.f` in `C` to a factorization of `f`
in `PointedCoalgebra F I` with intermediate carrier `d.Z`, pointing `X.point ≫ d.i`, and
underlying morphisms `d.i`, `d.p`. -/
@[expose]
noncomputable def mapFactorizationData {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : PointedCoalgebra F I} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    MapFactorizationData
      (W₁.inverseImage (forgetToBase F I))
      (W₂.inverseImage (forgetToBase F I)) f where
  Z :=
    { V := d.Z
      str := (Coalgebra.mapFactorizationData (W₁ := W₁) (W₂ := W₂) hFW₂ f.toHom d).Z.str
      point := X.point ≫ d.i }
  i :=
    { f := d.i
      h := (Coalgebra.mapFactorizationData (W₁ := W₁) (W₂ := W₂) hFW₂ f.toHom d).i.h
      point_comp := rfl }
  p :=
    { f := d.p
      h := (Coalgebra.mapFactorizationData (W₁ := W₁) (W₂ := W₂) hFW₂ f.toHom d).p.h
      point_comp := by
        change (X.point ≫ d.i) ≫ d.p = Y.point
        rw [assoc, d.fac, f.point_comp] }
  fac := PointedCoalgebra.hom_ext d.fac
  hi := d.hi
  hp := d.hp

/-- The underlying coalgebra of `PointedCoalgebra.mapFactorizationData hFW₂ f d` coincides with
`Coalgebra.mapFactorizationData hFW₂ f.toHom d`. -/
@[simp]
theorem mapFactorizationData_Z_toCoalgebra {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : PointedCoalgebra F I} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₂ f d).Z.toCoalgebra =
      (Coalgebra.mapFactorizationData (W₁ := W₁) (W₂ := W₂) hFW₂ f.toHom d).Z :=
  rfl

/-- The intermediate carrier of `PointedCoalgebra.mapFactorizationData hFW₂ f d` is `d.Z`. -/
@[simp]
theorem mapFactorizationData_Z_V {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : PointedCoalgebra F I} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₂ f d).Z.V = d.Z :=
  rfl

/-- The intermediate pointing morphism of `PointedCoalgebra.mapFactorizationData hFW₂ f d` is
`X.point ≫ d.i`. -/
@[simp]
theorem mapFactorizationData_Z_point {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : PointedCoalgebra F I} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₂ f d).Z.point = X.point ≫ d.i :=
  rfl

/-- The underlying left factor of `PointedCoalgebra.mapFactorizationData hFW₂ f d` is `d.i`. -/
@[simp]
theorem mapFactorizationData_i_f {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : PointedCoalgebra F I} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₂ f d).i.f = d.i :=
  rfl

/-- The underlying right factor of `PointedCoalgebra.mapFactorizationData hFW₂ f d` is `d.p`. -/
@[simp]
theorem mapFactorizationData_p_f {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m))
    {X Y : PointedCoalgebra F I} (f : X ⟶ Y) (d : MapFactorizationData W₁ W₂ f.f) :
    (mapFactorizationData hFW₂ f d).p.f = d.p :=
  rfl

/-- Existence of factorizations in `PointedCoalgebra F I` along the lifted classes whenever `F`
preserves `W₂`. -/
theorem hasFactorization_inverseImage
    {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m)) :
    HasFactorization
      (W₁.inverseImage (forgetToBase F I))
      (W₂.inverseImage (forgetToBase F I)) where
  nonempty_mapFactorizationData f :=
    ⟨mapFactorizationData hFW₂ f (factorizationData W₁ W₂ f.f)⟩

/-- Lifting theorem for orthogonal factorization systems to `Endofunctor.PointedCoalgebra F I`:
when `F` preserves `W₂`, preimages along `PointedCoalgebra.forgetToBase F I` form an orthogonal
factorization system on `PointedCoalgebra F I`. -/
theorem isOrthogonalFactorization_inverseImage
    {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m)) :
    IsOrthogonalFactorization
      (W₁.inverseImage (forgetToBase F I))
      (W₂.inverseImage (forgetToBase F I)) := by
  have := IsOrthogonalFactorization.isStableUnderRetracts_left W₁ W₂
  have := IsOrthogonalFactorization.isStableUnderRetracts_right W₁ W₂
  have := hasFactorization_inverseImage (I := I) (W₁ := W₁) hFW₂
  have := Coalgebra.isOrthogonalFactorization_inverseImage_forget (W₁ := W₁) hFW₂
  refine IsOrthogonalFactorization.mk'
    (W₁.inverseImage (forgetToBase F I))
    (W₂.inverseImage (forgetToBase F I))
    fun {A B X Y} e m he hm ↦ ?_
  have : HasUniqueLiftingProperty
      ((PointedCoalgebra.forget F I).map e) ((PointedCoalgebra.forget F I).map m) :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
      (W₁ := W₁.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
      (W₂ := W₂.inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
      ((PointedCoalgebra.forget F I).map e) ((PointedCoalgebra.forget F I).map m) he hm
  refine
    { toHasLiftingProperty := ⟨fun {f g} sq ↦ ?_⟩
      subsingleton_liftStruct := fun {f g} sq ↦ ⟨fun l₁ l₂ ↦ ?_⟩ }
  · let sqCoalg := sq.map (PointedCoalgebra.forget F I)
    let lCoalg : B.toCoalgebra ⟶ X.toCoalgebra := sqCoalg.lift
    have hl_point : B.point ≫ lCoalg.f = X.point := by
      have hleft : e.f ≫ lCoalg.f = f.f :=
        congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f sqCoalg.fac_left
      rw [← e.point_comp, assoc, hleft, f.point_comp]
    exact ⟨⟨{
      l := { toHom := lCoalg, point_comp := hl_point }
      fac_left := PointedCoalgebra.hom_ext
        (congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f sqCoalg.fac_left)
      fac_right := PointedCoalgebra.hom_ext
        (congrArg _root_.CategoryTheory.Endofunctor.Coalgebra.Hom.f sqCoalg.fac_right)
    }⟩⟩
  · let sqCoalg := sq.map (PointedCoalgebra.forget F I)
    refine CommSq.LiftStruct.ext ((PointedCoalgebra.forget F I).map_injective ?_)
    exact HasUniqueLiftingProperty.lift_eq_of_fac sqCoalg
      ((PointedCoalgebra.forget F I).map l₁.l) ((PointedCoalgebra.forget F I).map l₂.l)
      (congrArg (_root_.CategoryTheory.Functor.map (PointedCoalgebra.forget F I)) l₁.fac_left)
      (congrArg (_root_.CategoryTheory.Functor.map (PointedCoalgebra.forget F I)) l₁.fac_right)
      (congrArg (_root_.CategoryTheory.Functor.map (PointedCoalgebra.forget F I)) l₂.fac_left)
      (congrArg (_root_.CategoryTheory.Functor.map (PointedCoalgebra.forget F I)) l₂.fac_right)

/-- Lifting theorem for proper factorization systems to `Endofunctor.PointedCoalgebra F I`: when
`(W₁, W₂)` is proper on `C` and `F` preserves `W₂`, the lifted system on `PointedCoalgebra F I` is
proper. -/
theorem isProperFactorization_inverseImage
    {F : C ⥤ C} {I : C} {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    (hFW₂ : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, W₂ m → W₂ (F.map m)) :
    IsProperFactorization
      (W₁.inverseImage (forgetToBase F I))
      (W₂.inverseImage (forgetToBase F I)) where
  toIsOrthogonalFactorization := isOrthogonalFactorization_inverseImage hFW₂
  le_epimorphisms := fun _ _ f hf ↦ by
    have : Epi f.f := IsProperFactorization.epi_of_mem_left (W₂ := W₂) hf
    exact PointedCoalgebra.epi_of_epi f
  le_monomorphisms := fun _ _ f hf ↦ by
    have : Mono f.f := IsProperFactorization.mono_of_mem_right (W₁ := W₁) hf
    exact PointedCoalgebra.mono_of_mono f

end Endofunctor.PointedCoalgebra

/-! ### 5. Concrete `Type u` Proper Factorization Instances and Non-Vacuity Witnesses -/

namespace Endofunctor.Coalgebra

/-- On `Type u`, any endofunctor `F` preserving `monomorphisms (Type u)` lifts the canonical
`(epimorphisms (Type u), monomorphisms (Type u))` proper factorization system to
`Endofunctor.Coalgebra F`. -/
theorem isProperFactorization_epimorphisms_monomorphisms_type
    {F : Type u ⥤ Type u}
    (hF : ∀ ⦃X Y : Type u⦄ {m : X ⟶ Y},
      monomorphisms (Type u) m → monomorphisms (Type u) (F.map m)) :
    IsProperFactorization
      ((epimorphisms (Type u)).inverseImage (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F))
      ((monomorphisms (Type u)).inverseImage
        (_root_.CategoryTheory.Endofunctor.Coalgebra.forget F)) :=
  isProperFactorization_inverseImage_forget hF

end Endofunctor.Coalgebra

namespace Endofunctor.PointedCoalgebra

/-- On `Type u`, any endofunctor `F` preserving `monomorphisms (Type u)` and basepoint object
`I : Type u` lift `(epimorphisms (Type u), monomorphisms (Type u))` to a proper factorization
system on `Endofunctor.PointedCoalgebra F I`. -/
theorem isProperFactorization_epimorphisms_monomorphisms_type
    {F : Type u ⥤ Type u} {I : Type u}
    (hF : ∀ ⦃X Y : Type u⦄ {m : X ⟶ Y},
      monomorphisms (Type u) m → monomorphisms (Type u) (F.map m)) :
    IsProperFactorization
      ((epimorphisms (Type u)).inverseImage (PointedCoalgebra.forgetToBase F I))
      ((monomorphisms (Type u)).inverseImage (PointedCoalgebra.forgetToBase F I)) :=
  isProperFactorization_inverseImage hF

end Endofunctor.PointedCoalgebra

namespace Monad.Algebra

/-- On `Type u`, any monad `T` preserving `epimorphisms (Type u)` lifts
`(epimorphisms (Type u), monomorphisms (Type u))` to a proper factorization system on
`Monad.Algebra T`. -/
theorem isProperFactorization_epimorphisms_monomorphisms_type
    {T : _root_.CategoryTheory.Monad (Type u)}
    (hT : ∀ ⦃X Y : Type u⦄ {e : X ⟶ Y},
      epimorphisms (Type u) e → epimorphisms (Type u) (T.map e)) :
    IsProperFactorization
      ((epimorphisms (Type u)).inverseImage (_root_.CategoryTheory.Monad.forget T))
      ((monomorphisms (Type u)).inverseImage (_root_.CategoryTheory.Monad.forget T)) :=
  isProperFactorization_inverseImage_forget hT

end Monad.Algebra

section ConcreteWitnesses

namespace Endofunctor

/-- The deterministic Moore automaton endofunctor `X ↦ Bool × (Bool → X)` preserves
monomorphisms (injections) in `Type`. -/
theorem mooreAutomatonFunctor_preserves_monomorphisms :
    ∀ ⦃X Y : Type⦄ {m : X ⟶ Y},
      monomorphisms Type m → monomorphisms Type (mooreAutomatonFunctor.map m) := by
  intro X Y m hm
  rw [monomorphisms.iff, mono_iff_injective] at hm ⊢
  intro ⟨b₁, g₁⟩ ⟨b₂, g₂⟩ h
  have hb : b₁ = b₂ := congrArg _root_.Prod.fst h
  have hg : (fun b ↦ m (g₁ b)) = fun b ↦ m (g₂ b) := congrArg _root_.Prod.snd h
  exact _root_.Prod.ext hb (funext fun b ↦ hm (congrFun hg b))

/-- `PointedCoalgebra mooreAutomatonFunctor Unit` carries a lifted proper factorization system of
surjective-carried and injective-carried pointed coalgebra homomorphisms. -/
theorem isProperFactorization_pointedCoalgebra_mooreAutomaton :
    IsProperFactorization
      ((epimorphisms Type).inverseImage (PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit))
      ((monomorphisms Type).inverseImage
        (PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit)) :=
  PointedCoalgebra.isProperFactorization_epimorphisms_monomorphisms_type
    mooreAutomatonFunctor_preserves_monomorphisms

/-- Base `(epimorphisms Type, monomorphisms Type)` factorization of the underlying projection
`fourStateFstHom.f : Bool × Bool ⟶ Bool`. -/
@[expose]
def fourStateFstBaseFactorization :
    MapFactorizationData (epimorphisms Type) (monomorphisms Type) fourStateFstHom.f where
  Z := Bool
  i := TypeCat.ofHom _root_.Prod.fst
  p := 𝟙 Bool
  fac := rfl
  hi := (epi_iff_surjective _).mpr fun b ↦ ⟨(b, false), rfl⟩
  hp := monomorphisms.infer_property (𝟙 Bool)

/-- Explicit lifted factorization of `fourStateFstHom` in
`PointedCoalgebra mooreAutomatonFunctor Unit` into a surjective-carried pointed coalgebra
homomorphism followed by an injective-carried pointed coalgebra homomorphism. -/
@[expose]
noncomputable def fourStateFstFactorization :
    MapFactorizationData
      ((epimorphisms Type).inverseImage (PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit))
      ((monomorphisms Type).inverseImage (PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit))
      fourStateFstHom :=
  PointedCoalgebra.mapFactorizationData
    mooreAutomatonFunctor_preserves_monomorphisms fourStateFstHom fourStateFstBaseFactorization

private lemma pointedCoalgebra_eq_of_str {C : Type u} [Category.{v} C] {F : C ⥤ C} {I : C}
    {V₁ V₂ : PointedCoalgebra F I} (hV : V₁.V = V₂.V)
    (hstr : V₁.str ≫ F.map (eqToHom hV) = eqToHom hV ≫ V₂.str)
    (hpt : V₁.point ≫ eqToHom hV = V₂.point) : V₁ = V₂ := by
  rcases V₁ with ⟨⟨V₁, s₁⟩, p₁⟩
  rcases V₂ with ⟨⟨V₂, s₂⟩, p₂⟩
  cases hV
  simp only [eqToHom_refl, _root_.CategoryTheory.Functor.map_id, comp_id, id_comp] at hstr hpt
  subst hstr hpt
  rfl

/-- The intermediate pointed coalgebra of `fourStateFstFactorization` coincides with
`twoStateTogglePointedCoalgebra`. -/
theorem fourStateFstFactorization_Z :
    fourStateFstFactorization.Z = twoStateTogglePointedCoalgebra :=
  pointedCoalgebra_eq_of_str rfl fourStateFstFactorization.p.h rfl

/-- The left factor `fourStateFstFactorization.i` lies in the lifted left class and is not an
isomorphism in `PointedCoalgebra mooreAutomatonFunctor Unit`. -/
theorem not_isIso_fourStateFstFactorization_i : ¬ IsIso fourStateFstFactorization.i := by
  intro h
  have htype : IsIso (TypeCat.ofHom _root_.Prod.fst : Bool × Bool ⟶ Bool) :=
    Functor.map_isIso (PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit)
      fourStateFstFactorization.i
  have hinj : Function.Injective (_root_.Prod.fst : Bool × Bool → Bool) :=
    ((isIso_iff_bijective _).mp htype).1
  have hneq : (false, false) ≠ (false, true) := by decide
  exact hneq (hinj rfl)

/-- Three-state deterministic Moore automaton on `Fin 3` pointed at `0` with steady transitions,
exhibiting non-isomorphism homomorphisms in both lifted classes. -/
@[expose]
def threeStateSteadyPointedCoalgebra :
    PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Fin 3
  str := TypeCat.ofHom fun s ↦ (s.val != 0, fun _ ↦ s)
  point := TypeCat.ofHom fun _ ↦ (0 : Fin 3)

/-- Two-state steady Moore automaton on `Bool` pointed at `false`. -/
@[expose]
def twoStateSteadyPointedCoalgebra :
    PointedCoalgebra mooreAutomatonFunctor Unit where
  V := Bool
  str := TypeCat.ofHom fun s ↦ (s, fun _ ↦ s)
  point := TypeCat.ofHom fun _ ↦ false

/-- Surjective-carried non-isomorphism from `threeStateSteadyPointedCoalgebra` onto
`twoStateSteadyPointedCoalgebra` collapsing `1` and `2` to `true`. -/
@[expose]
def threeToTwoSteadyHom :
    threeStateSteadyPointedCoalgebra ⟶ twoStateSteadyPointedCoalgebra where
  f := TypeCat.ofHom fun s : Fin 3 ↦ s.val != 0
  h := by
    ext s
    rcases s with ⟨s, hs⟩
    match s, hs with
    | 0, _ | 1, _ | 2, _ => rfl
  point_comp := rfl

/-- Injective-carried non-isomorphism from `twoStateSteadyPointedCoalgebra` into
`threeStateSteadyPointedCoalgebra` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose]
def twoToThreeSteadyHom :
    twoStateSteadyPointedCoalgebra ⟶ threeStateSteadyPointedCoalgebra where
  f := TypeCat.ofHom fun b : Bool ↦ if b then (1 : Fin 3) else (0 : Fin 3)
  h := by
    ext b
    cases b <;> rfl
  point_comp := rfl

/-- Witness that on `PointedCoalgebra mooreAutomatonFunctor Unit`, the lifted proper factorization
system admits a composite morphism `f = i ≫ p` where `i` lies in the lifted left class, `p` lies
in the lifted right class, and neither `i` nor `p` is an isomorphism. -/
theorem exists_strict_factorization_pointedCoalgebra_mooreAutomaton :
    ∃ (X Y Z : PointedCoalgebra mooreAutomatonFunctor Unit) (i : X ⟶ Z) (p : Z ⟶ Y),
      ((epimorphisms Type).inverseImage
        (PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit)) i ∧
      ((monomorphisms Type).inverseImage
        (PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit)) p ∧
      ¬ IsIso i ∧ ¬ IsIso p := by
  refine ⟨threeStateSteadyPointedCoalgebra, threeStateSteadyPointedCoalgebra,
    twoStateSteadyPointedCoalgebra, threeToTwoSteadyHom, twoToThreeSteadyHom, ?_, ?_, ?_, ?_⟩
  · rw [inverseImage_iff, epimorphisms.iff, epi_iff_surjective]
    rintro (_ | _)
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩
  · rw [inverseImage_iff, monomorphisms.iff, mono_iff_injective]
    rintro (_ | _) (_ | _) hab
    · rfl
    · exact absurd (congrArg Fin.val hab) (by decide)
    · exact absurd (congrArg Fin.val hab) (by decide)
    · rfl
  · intro hiso
    have htype : IsIso ((PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit).map
        threeToTwoSteadyHom) := Functor.map_isIso _ threeToTwoSteadyHom
    have h12 : (1 : Fin 3) = (2 : Fin 3) := ((isIso_iff_bijective _).mp htype).1 rfl
    exact absurd (congrArg Fin.val h12) (by decide)
  · intro hiso
    have htype : IsIso ((PointedCoalgebra.forgetToBase mooreAutomatonFunctor Unit).map
        twoToThreeSteadyHom) := Functor.map_isIso _ twoToThreeSteadyHom
    obtain ⟨b, hb⟩ := ((isIso_iff_bijective _).mp htype).2 (2 : Fin 3)
    cases b <;> exact absurd (congrArg Fin.val hb) (by decide)

/-- The `Option` monad on `Type u`. -/
@[expose]
def optionMonad : _root_.CategoryTheory.Monad (Type u) where
  toFunctor :=
    { obj := fun X ↦ Option X
      map := fun f ↦ TypeCat.ofHom (Option.map f)
      map_id := fun X ↦ by ext x; cases x <;> rfl
      map_comp := fun f g ↦ by ext x; cases x <;> rfl }
  η :=
    { app := fun X ↦ TypeCat.ofHom Option.some
      naturality := fun _ _ _ ↦ rfl }
  μ :=
    { app := fun X ↦ TypeCat.ofHom Option.join
      naturality := fun _ _ f ↦ by ext x; cases x <;> rfl }
  assoc := fun X ↦ by ext x; cases x <;> rfl
  left_unit := fun X ↦ by ext x; rfl
  right_unit := fun X ↦ by ext x; cases x <;> rfl

/-- `optionMonad` preserves epimorphisms (surjections) in `Type u`. -/
theorem optionMonad_preserves_epimorphisms :
    ∀ ⦃X Y : Type u⦄ {e : X ⟶ Y},
      epimorphisms (Type u) e → epimorphisms (Type u) (optionMonad.map e) := by
  intro X Y e he
  rw [epimorphisms.iff, epi_iff_surjective] at he ⊢
  rintro (_ | y)
  · exact ⟨none, rfl⟩
  · obtain ⟨x, rfl⟩ := he y
    exact ⟨some x, rfl⟩

/-- Eilenberg–Moore algebras `Monad.Algebra optionMonad` carry a lifted proper factorization system
of surjective-carried and injective-carried `optionMonad`-algebra homomorphisms. -/
theorem isProperFactorization_monadAlgebra_optionMonad :
    IsProperFactorization
      ((epimorphisms (Type u)).inverseImage (_root_.CategoryTheory.Monad.forget optionMonad.{u}))
      ((monomorphisms (Type u)).inverseImage
        (_root_.CategoryTheory.Monad.forget optionMonad.{u})) :=
  Monad.Algebra.isProperFactorization_epimorphisms_monomorphisms_type
    optionMonad_preserves_epimorphisms

/-- Two-element pointed set as an Eilenberg–Moore algebra for `optionMonad`. -/
@[expose]
def twoElemOptionAlgebra : _root_.CategoryTheory.Monad.Algebra optionMonad.{u} where
  A := ULift.{u} Bool
  a := TypeCat.ofHom fun x ↦ match x with
    | none => ULift.up false
    | some b => b
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

/-- Three-element pointed set as an Eilenberg–Moore algebra for `optionMonad`. -/
@[expose]
def threeElemOptionAlgebra : _root_.CategoryTheory.Monad.Algebra optionMonad.{u} where
  A := ULift.{u} (Fin 3)
  a := TypeCat.ofHom fun x ↦ match x with
    | none => ULift.up (0 : Fin 3)
    | some s => s
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

/-- Surjective-carried non-isomorphism in `Monad.Algebra optionMonad` from `threeElemOptionAlgebra`
onto `twoElemOptionAlgebra`. -/
@[expose]
def threeToTwoOptionHom : threeElemOptionAlgebra.{u} ⟶ twoElemOptionAlgebra.{u} where
  f := TypeCat.ofHom fun s ↦ ULift.up (s.down.val != 0)
  h := by
    ext x
    rcases x with _ | ⟨⟨s, hs⟩⟩
    · rfl
    · match s, hs with
      | 0, _ | 1, _ | 2, _ => rfl

/-- Injective-carried non-isomorphism in `Monad.Algebra optionMonad` from `twoElemOptionAlgebra`
into `threeElemOptionAlgebra`. -/
@[expose]
def twoToThreeOptionHom : twoElemOptionAlgebra.{u} ⟶ threeElemOptionAlgebra.{u} where
  f := TypeCat.ofHom fun b ↦ ULift.up (if b.down then (1 : Fin 3) else 0)
  h := by
    ext x
    rcases x with _ | ⟨b⟩
    · rfl
    · cases b; rfl

/-- Non-vacuity and non-degeneracy witness for `Monad.Algebra optionMonad`: both the lifted left
class and the lifted right class are strictly distinct from `isomorphisms (Monad.Algebra
optionMonad)`. -/
theorem exists_strict_factorization_monadAlgebra_optionMonad :
    ∃ (X Y Z : _root_.CategoryTheory.Monad.Algebra optionMonad.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
      ((epimorphisms (Type u)).inverseImage
        (_root_.CategoryTheory.Monad.forget optionMonad.{u})) i ∧
      ((monomorphisms (Type u)).inverseImage
        (_root_.CategoryTheory.Monad.forget optionMonad.{u})) p ∧
      ¬ IsIso i ∧ ¬ IsIso p := by
  refine ⟨threeElemOptionAlgebra, threeElemOptionAlgebra,
    twoElemOptionAlgebra, threeToTwoOptionHom, twoToThreeOptionHom, ?_, ?_, ?_, ?_⟩
  · exact (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by
      cases b
      · exact ⟨ULift.up (0 : Fin 3), rfl⟩
      · exact ⟨ULift.up (1 : Fin 3), rfl⟩
  · exact (mono_iff_injective _).mpr fun ⟨a⟩ ⟨b⟩ hab ↦ by
      have hval : (if a then (1 : Fin 3) else 0) = if b then 1 else 0 := ULift.up.inj hab
      cases a <;> cases b
      · rfl
      · exact absurd (congrArg Fin.val hval) (by decide)
      · exact absurd (congrArg Fin.val hval) (by decide)
      · rfl
  · intro hiso
    have htype : IsIso ((_root_.CategoryTheory.Monad.forget optionMonad.{u}).map
        threeToTwoOptionHom) := Functor.map_isIso _ threeToTwoOptionHom
    have h12 : (ULift.up (1 : Fin 3) : ULift.{u} (Fin 3)) = ULift.up (2 : Fin 3) :=
      ((isIso_iff_bijective _).mp htype).1 rfl
    exact absurd (congrArg Fin.val (ULift.up.inj h12)) (by decide)
  · intro hiso
    have htype : IsIso ((_root_.CategoryTheory.Monad.forget optionMonad.{u}).map
        twoToThreeOptionHom) := Functor.map_isIso _ twoToThreeOptionHom
    obtain ⟨⟨b⟩, hb⟩ := ((isIso_iff_bijective _).mp htype).2 (ULift.up (2 : Fin 3))
    have hval : (if b then (1 : Fin 3) else 0) = (2 : Fin 3) := ULift.up.inj hb
    cases b <;> exact absurd (congrArg Fin.val hval) (by decide)

end Endofunctor

end ConcreteWitnesses

end PaperLib.CategoryTheory
