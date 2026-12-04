/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Preadditive.CatCenter
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Single-Object Preadditive Categories, Universal Property, and Intrinsicness

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module establishes
the categorical dictionary between associative unital rings and single-object preadditive
categories, proves the universal property of `SingleObj R` for additive functors into arbitrary
preadditive categories, compares functor evaluation
`PaperLib.CategoryTheory.SingleObj.evalEndRingHom` with categorical-center evaluation
`CategoryTheory.CatCenter.evalEndRingHom` (documenting their genuine mathematical distinction and
proving their restriction, lifting, commutation, and noncommutative strictness bridges), and proves
both the intrinsic uniqueness of preadditive structure from binary products or binary coproducts
and one-sided biproduct automatic additivity for adjunctions together with sharpness witnesses on
`SingleObj (ZMod 5)`.

## Main definitions

* `PaperLib.CategoryTheory.SingleObj.toEndRingEquiv`,
  `PaperLib.RingHom.toSingleObjFunctor`, `PaperLib.RingEquiv.toSingleObjEquivalence`:
  single-object preadditive ring dictionary and functoriality.
* `PaperLib.CategoryTheory.SingleObj.liftFunctor`,
  `PaperLib.CategoryTheory.SingleObj.evalEndRingHom`,
  `PaperLib.CategoryTheory.SingleObj.liftFunctorIso`,
  `PaperLib.CategoryTheory.SingleObj.additiveFunctorEquiv`,
  `PaperLib.CategoryTheory.SingleObj.additiveFunctorAtEquiv`: universal property of `SingleObj R`.
* `PaperLib.CategoryTheory.SingleObj.zmodFiveCubeMulEquiv`,
  `PaperLib.CategoryTheory.SingleObj.zmodFiveCubeSingleObjEquivalence`: cubing monoid
  automorphism and non-additive self-equivalence of `SingleObj (ZMod 5)`.

## Main results

* `PaperLib.CategoryTheory.SingleObj.liftFunctor_evalEndRingHom`,
  `PaperLib.CategoryTheory.SingleObj.evalEndRingHom_liftFunctor`,
  `PaperLib.CategoryTheory.SingleObj.mapEndRingHom_liftFunctor_comp_toEndRingEquiv`:
  universal property identities for `SingleObj R`.
* `PaperLib.CategoryTheory.SingleObj.evalEndRingHom_id`,
  `PaperLib.CategoryTheory.SingleObj.bijective_evalEndRingHom_id`,
  `PaperLib.CategoryTheory.SingleObj.evalEndRingHom_id_comp_catCenterRingEquiv`,
  `PaperLib.CategoryTheory.SingleObj.evalEndRingHom_comp_catCenterRingEquiv`,
  `PaperLib.CategoryTheory.SingleObj.evalEndRingHom_catCenterRingEquiv_apply`,
  `PaperLib.CategoryTheory.SingleObj.evalEndRingHom_id_comp_catCenterCommRingEquiv`,
  `PaperLib.CategoryTheory.SingleObj.evalEndRingHom_comp_catCenterCommRingEquiv`,
  `PaperLib.CategoryTheory.SingleObj.evalEndRingHom_liftFunctor_catCenter`,
  `PaperLib.CategoryTheory.SingleObj.commute_catCenter_evalEndRingHom_evalEndRingHom`,
  `PaperLib.CategoryTheory.SingleObj.exists_evalEndRingHom_id_not_mem_center_matrix_fin_two_int`,
  `PaperLib.CategoryTheory.SingleObj.not_surjective_catCenter_evalEndRingHom_matrix_fin_two_int`:
  comparison and strictness bridge between `PaperLib.CategoryTheory.SingleObj.evalEndRingHom` and
  `CategoryTheory.CatCenter.evalEndRingHom`.
* `PaperLib.CategoryTheory.Preadditive.subsingleton_of_hasBinaryProducts`,
  `PaperLib.CategoryTheory.Preadditive.subsingleton_of_hasBinaryCoproducts`: uniqueness of
  preadditive structure from binary products or binary coproducts alone.
* `PaperLib.CategoryTheory.Functor.additive_of_preserves_binary_coproducts`,
  `PaperLib.CategoryTheory.Functor.preservesZeroMorphisms_of_preservesTerminal`,
  `PaperLib.CategoryTheory.Functor.additive_of_hasZeroObject_of_preserves_binary_products`,
  `PaperLib.CategoryTheory.Functor.preservesZeroMorphisms_of_preservesInitial`,
  `PaperLib.CategoryTheory.Functor.additive_of_hasZeroObject_of_preserves_binary_coproducts`,
  `PaperLib.CategoryTheory.Adjunction.left_additive_of_hasBinaryBiproducts_left`,
  `PaperLib.CategoryTheory.Adjunction.right_additive_of_hasBinaryBiproducts_left`,
  `PaperLib.CategoryTheory.Adjunction.left_additive_of_hasBinaryBiproducts_right`,
  `PaperLib.CategoryTheory.Adjunction.right_additive_of_hasBinaryBiproducts_right`,
  `PaperLib.CategoryTheory.Equivalence.functor_additive_of_hasBinaryBiproducts_left`,
  `PaperLib.CategoryTheory.Equivalence.inverse_additive_of_hasBinaryBiproducts_left`,
  `PaperLib.CategoryTheory.Equivalence.functor_additive_of_hasBinaryBiproducts_right`,
  `PaperLib.CategoryTheory.Equivalence.inverse_additive_of_hasBinaryBiproducts_right`: automatic
  additivity.
* `PaperLib.CategoryTheory.SingleObj.not_additive_zmodFiveCubeSingleObjEquivalence_functor`,
  `PaperLib.CategoryTheory.SingleObj.not_additive_zmodFiveCubeSingleObjEquivalence_inverse`,
  `PaperLib.CategoryTheory.SingleObj.exists_adjunction_singleObj_zmodFive_not_additive`,
  `PaperLib.CategoryTheory.SingleObj.exists_equivalence_singleObj_zmodFive_not_additive`,
  `PaperLib.CategoryTheory.SingleObj.additive_refl_toSingleObjEquivalence_zmodFive`,
  `PaperLib.CategoryTheory.SingleObj.exists_equivalence_singleObj_zmodFive_additive`,
  `PaperLib.CategoryTheory.SingleObj.not_hasBinaryBiproducts_singleObj_zmodFive`: sharpness
  witnesses on `SingleObj (ZMod 5)`.

## References

* B. Mitchell, *Rings with several objects*, Advances in Mathematics **8** (1972), 1--161,
  doi:10.1016/0001-8708(72)90002-3.
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics **5**, Springer-Verlag, New York (1998), doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2, MR1712872.
* E. Riehl, *Category theory in context*, Dover Publications (2017), ISBN 048680903X.

## Tags

single-object category, preadditive category, ring dictionary, universal property,
categorical center, automatic additivity, binary biproducts
-/

public section

universe u v w v' u'

namespace PaperLib

open _root_.CategoryTheory

/-! ### Section 1: Single-Object Preadditive Ring Dictionary -/

namespace CategoryTheory.SingleObj

section EndRingEquiv

variable (R : Type u) [Ring R]

/-- The canonical ring isomorphism between an associative unital ring `R` and the endomorphism ring
`End (SingleObj.star R)` of the unique object of `SingleObj R`, upgrading `SingleObj.toEnd R`. -/
@[expose] def toEndRingEquiv : R ≃+* End (SingleObj.star R) where
  __ := _root_.CategoryTheory.SingleObj.toEnd R
  map_add' _ _ := rfl

/-- Definitional unfolding of `PaperLib.CategoryTheory.SingleObj.toEndRingEquiv`. -/
theorem toEndRingEquiv_def :
    toEndRingEquiv R = { _root_.CategoryTheory.SingleObj.toEnd R with map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `PaperLib.CategoryTheory.SingleObj.toEndRingEquiv R` sends `r : R` to
`End.of r`. -/
theorem toEndRingEquiv_apply (r : R) : toEndRingEquiv R r = End.of r := rfl

/-- The underlying morphism of `PaperLib.CategoryTheory.SingleObj.toEndRingEquiv R r` is `r`. -/
@[simp, grind =] theorem toEndRingEquiv_apply_asHom (r : R) : (toEndRingEquiv R r).asHom = r := rfl

/-- The multiplicative equivalence underlying
`PaperLib.CategoryTheory.SingleObj.toEndRingEquiv R` is `SingleObj.toEnd R`. -/
@[simp, grind =]
theorem toEndRingEquiv_toMulEquiv :
    (toEndRingEquiv R : R ≃* End (SingleObj.star R)) = _root_.CategoryTheory.SingleObj.toEnd R :=
  rfl

/-- Inverse evaluation of `PaperLib.CategoryTheory.SingleObj.toEndRingEquiv R` extracts the
morphism `f.asHom`. -/
@[simp, grind =]
theorem toEndRingEquiv_symm_apply (f : End (SingleObj.star R)) :
    (toEndRingEquiv R).symm f = f.asHom := rfl

end EndRingEquiv

/-- Morphism types in `SingleObj M` inherit nontriviality from `M`. -/
scoped instance instNontrivialHom {M : Type u} [Nontrivial M] (x y : SingleObj M) :
    Nontrivial (x ⟶ y) := ‹Nontrivial M›

end CategoryTheory.SingleObj

namespace RingHom

section ToSingleObjFunctor

variable {R : Type u} {S : Type v} [Ring R] [Ring S] (φ : R →+* S)

/-- Every ring homomorphism `φ : R →+* S` induces an additive functor
`SingleObj R ⥤ SingleObj S` sending `SingleObj.star R` to `SingleObj.star S` and `r` to `φ r`. -/
@[expose] def toSingleObjFunctor : SingleObj R ⥤ SingleObj S where
  obj _ := SingleObj.star S
  map r := φ r
  map_id _ := φ.map_one
  map_comp x y := φ.map_mul y x

/-- Definitional unfolding of `PaperLib.RingHom.toSingleObjFunctor`. -/
theorem toSingleObjFunctor_def :
    toSingleObjFunctor φ =
      { obj := fun _ ↦ SingleObj.star S, map := fun r ↦ φ r,
        map_id := fun _ ↦ φ.map_one, map_comp := fun x y ↦ φ.map_mul y x } := rfl

/-- Object action of `PaperLib.RingHom.toSingleObjFunctor φ` sends every object to
`SingleObj.star S`. -/
@[simp, grind =]
theorem toSingleObjFunctor_obj (x : SingleObj R) :
    (toSingleObjFunctor φ).obj x = SingleObj.star S := rfl

/-- Morphism action of `PaperLib.RingHom.toSingleObjFunctor φ` applies `φ`. -/
@[simp, grind =]
theorem toSingleObjFunctor_map {x y : SingleObj R} (r : x ⟶ y) :
    (toSingleObjFunctor φ).map r = φ r := rfl

/-- `PaperLib.RingHom.toSingleObjFunctor` agrees with `MonoidHom.toFunctor` on
`φ.toMonoidHom`. -/
theorem toSingleObjFunctor_eq_toFunctor :
    toSingleObjFunctor φ = φ.toMonoidHom.toFunctor := rfl

/-- The functor `PaperLib.RingHom.toSingleObjFunctor φ` induced by a ring homomorphism `φ` is
additive. -/
instance instAdditiveToSingleObjFunctor : (toSingleObjFunctor φ).Additive where
  map_add := φ.map_add _ _

/-- The functor `PaperLib.RingHom.toSingleObjFunctor φ` is faithful if and only if `φ` is
injective. -/
@[grind =]
theorem faithful_toSingleObjFunctor_iff :
    (toSingleObjFunctor φ).Faithful ↔ Function.Injective φ :=
  ⟨fun h _ _ hxy ↦ h.map_injective (X := SingleObj.star R) (Y := SingleObj.star R) hxy,
    fun h ↦ ⟨fun hxy ↦ h hxy⟩⟩

/-- The functor `PaperLib.RingHom.toSingleObjFunctor φ` is full if and only if `φ` is
surjective. -/
@[grind =]
theorem full_toSingleObjFunctor_iff : (toSingleObjFunctor φ).Full ↔ Function.Surjective φ :=
  ⟨fun h s ↦ h.map_surjective (X := SingleObj.star R) (Y := SingleObj.star R) s,
    fun h ↦ ⟨fun s ↦ h s⟩⟩

/-- Every functor `PaperLib.RingHom.toSingleObjFunctor φ` between single-object categories is
essentially surjective. -/
instance essSurj_toSingleObjFunctor : (toSingleObjFunctor φ).EssSurj where
  mem_essImage y := ⟨SingleObj.star R, ⟨eqToIso (Subsingleton.elim _ y)⟩⟩

/-- The functor `PaperLib.RingHom.toSingleObjFunctor φ` is an equivalence of categories iff `φ`
is bijective. -/
@[grind =]
theorem isEquivalence_toSingleObjFunctor_iff :
    (toSingleObjFunctor φ).IsEquivalence ↔ Function.Bijective φ := by
  refine ⟨fun h ↦ ⟨(faithful_toSingleObjFunctor_iff φ).mp h.faithful,
      (full_toSingleObjFunctor_iff φ).mp h.full⟩, fun ⟨hInj, hSurj⟩ ↦ ?_⟩
  have : (toSingleObjFunctor φ).Faithful := (faithful_toSingleObjFunctor_iff φ).mpr hInj
  have : (toSingleObjFunctor φ).Full := (full_toSingleObjFunctor_iff φ).mpr hSurj
  exact {}

end ToSingleObjFunctor

/-- The identity ring homomorphism on `R` induces the identity functor on `SingleObj R`. -/
@[simp, grind =]
theorem toSingleObjFunctor_id (R : Type u) [Ring R] :
    toSingleObjFunctor (_root_.RingHom.id R) = 𝟭 (SingleObj R) := rfl

/-- Composition of ring homomorphisms maps to composition of induced functors on `SingleObj`. -/
@[simp, grind =]
theorem toSingleObjFunctor_comp {R : Type u} {S : Type v} {P : Type w} [Ring R] [Ring S] [Ring P]
    (ψ : S →+* P) (φ : R →+* S) :
    toSingleObjFunctor (ψ.comp φ) = toSingleObjFunctor φ ⋙ toSingleObjFunctor ψ := rfl

end RingHom

namespace RingEquiv

section ToSingleObjEquivalence

variable {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S)

/-- Every ring isomorphism `e : R ≃+* S` induces an equivalence of preadditive categories
`SingleObj R ≌ SingleObj S` whose functor and quasi-inverse are additive. -/
@[expose] def toSingleObjEquivalence : SingleObj R ≌ SingleObj S where
  functor := RingHom.toSingleObjFunctor e.toRingHom
  inverse := RingHom.toSingleObjFunctor e.symm.toRingHom
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp)
  functor_unitIso_comp _ := by simp [SingleObj.comp_as_mul, SingleObj.id_as_one]

/-- Definitional unfolding of `PaperLib.RingEquiv.toSingleObjEquivalence`. -/
theorem toSingleObjEquivalence_def :
    toSingleObjEquivalence e =
      { functor := RingHom.toSingleObjFunctor e.toRingHom,
        inverse := RingHom.toSingleObjFunctor e.symm.toRingHom,
        unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp),
        counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp),
        functor_unitIso_comp := fun _ ↦ by simp [SingleObj.comp_as_mul, SingleObj.id_as_one] } :=
  rfl

/-- The forward functor of `PaperLib.RingEquiv.toSingleObjEquivalence e` is
`PaperLib.RingHom.toSingleObjFunctor e.toRingHom`. -/
@[simp, grind =]
theorem toSingleObjEquivalence_functor :
    (toSingleObjEquivalence e).functor = RingHom.toSingleObjFunctor e.toRingHom := rfl

/-- The quasi-inverse of `PaperLib.RingEquiv.toSingleObjEquivalence e` is
`PaperLib.RingHom.toSingleObjFunctor e.symm.toRingHom`. -/
@[simp, grind =]
theorem toSingleObjEquivalence_inverse :
    (toSingleObjEquivalence e).inverse = RingHom.toSingleObjFunctor e.symm.toRingHom := rfl

/-- The forward functor of `PaperLib.RingEquiv.toSingleObjEquivalence e` is additive. -/
instance instAdditiveToSingleObjEquivalenceFunctor :
    (toSingleObjEquivalence e).functor.Additive :=
  inferInstanceAs (RingHom.toSingleObjFunctor e.toRingHom).Additive

/-- The quasi-inverse functor of `PaperLib.RingEquiv.toSingleObjEquivalence e` is additive. -/
instance instAdditiveToSingleObjEquivalenceInverse :
    (toSingleObjEquivalence e).inverse.Additive :=
  inferInstanceAs (RingHom.toSingleObjFunctor e.symm.toRingHom).Additive

/-- `PaperLib.RingEquiv.toSingleObjEquivalence` agrees with `MulEquiv.toSingleObjEquiv` on
`e.toMulEquiv`. -/
theorem toSingleObjEquivalence_eq_toSingleObjEquiv :
    toSingleObjEquivalence e = e.toMulEquiv.toSingleObjEquiv := by
  refine _root_.CategoryTheory.Equivalence.ext rfl rfl ?_ ?_ <;>
    exact heq_of_eq (Iso.ext (NatTrans.ext (funext fun _ ↦ rfl)))

/-- Symmetry coherence: `toSingleObjEquivalence e.symm` is `(toSingleObjEquivalence e).symm`. -/
@[simp, grind =]
theorem toSingleObjEquivalence_symm :
    toSingleObjEquivalence e.symm = (toSingleObjEquivalence e).symm := by
  refine _root_.CategoryTheory.Equivalence.ext rfl rfl ?_ ?_ <;>
    exact heq_of_eq (Iso.ext (NatTrans.ext (funext fun _ ↦ rfl)))

end ToSingleObjEquivalence

/-- Reflexivity coherence: `toSingleObjEquivalence (_root_.RingEquiv.refl R)` is
`Equivalence.refl`. -/
@[simp, grind =]
theorem toSingleObjEquivalence_refl (R : Type u) [Ring R] :
    toSingleObjEquivalence (_root_.RingEquiv.refl R) = _root_.CategoryTheory.Equivalence.refl := by
  refine _root_.CategoryTheory.Equivalence.ext rfl rfl ?_ ?_ <;>
    exact heq_of_eq (Iso.ext (NatTrans.ext (funext fun _ ↦ rfl)))

/-- Transitivity coherence: `toSingleObjEquivalence (e₁.trans e₂)` is the composite
equivalence. -/
@[simp, grind =]
theorem toSingleObjEquivalence_trans {R : Type u} {S : Type v} {P : Type w}
    [Ring R] [Ring S] [Ring P] (e₁ : R ≃+* S) (e₂ : S ≃+* P) :
    toSingleObjEquivalence (e₁.trans e₂) =
      (toSingleObjEquivalence e₁).trans (toSingleObjEquivalence e₂) := by
  refine _root_.CategoryTheory.Equivalence.ext rfl rfl ?_ ?_ <;>
    exact heq_of_eq (Iso.ext (NatTrans.ext (funext fun _ ↦ by
      dsimp [toSingleObjEquivalence, NatIso.ofComponents]
      simp [SingleObj.comp_as_mul, SingleObj.id_as_one])))

end RingEquiv

/-! ### Section 2: Functorial Lifting and Universal Property of `SingleObj R` -/

namespace CategoryTheory.SingleObj

section LiftingAndEval

variable {R : Type u} [Ring R] {C : Type u'} [Category.{v'} C] [Preadditive C]

/-- For an object `X` in a preadditive category `C` and a ring homomorphism `φ : R →+* End X`,
`PaperLib.CategoryTheory.SingleObj.liftFunctor X φ : SingleObj R ⥤ C` is the canonical additive
functor sending `SingleObj.star R` to `X` and each morphism `r : R` to `(φ r).asHom`. -/
@[expose] def liftFunctor (X : C) (φ : R →+* End X) : SingleObj R ⥤ C :=
  SingleObj.functor φ.toMonoidHom

/-- Definitional unfolding of `PaperLib.CategoryTheory.SingleObj.liftFunctor`. -/
theorem liftFunctor_def (X : C) (φ : R →+* End X) :
    liftFunctor X φ = SingleObj.functor φ.toMonoidHom := rfl

/-- Object action of `PaperLib.CategoryTheory.SingleObj.liftFunctor X φ` is constantly `X`. -/
@[simp, grind =]
theorem liftFunctor_obj (X : C) (φ : R →+* End X) (u : SingleObj R) :
    (liftFunctor X φ).obj u = X := rfl

/-- Morphism action of `PaperLib.CategoryTheory.SingleObj.liftFunctor X φ` sends `r` to
`(φ r).asHom`. -/
@[simp, grind =]
theorem liftFunctor_map (X : C) (φ : R →+* End X) {x y : SingleObj R} (r : x ⟶ y) :
    (liftFunctor X φ).map r = (φ r).asHom := rfl

/-- The lifted functor `PaperLib.CategoryTheory.SingleObj.liftFunctor X φ` of `φ : R →+* End X` is
additive. -/
instance instAdditiveLiftFunctor (X : C) (φ : R →+* End X) : (liftFunctor X φ).Additive where
  map_add {_ _ f g} := by change (φ (f + g)).asHom = _; rw [map_add]; rfl

/-- Composing `(liftFunctor X φ).mapEndRingHom (SingleObj.star R)` with `toEndRingEquiv R`
recovers `φ`. -/
@[grind =]
theorem mapEndRingHom_liftFunctor_comp_toEndRingEquiv (X : C) (φ : R →+* End X) :
    ((liftFunctor X φ).mapEndRingHom (SingleObj.star R)).comp
      (toEndRingEquiv R : R →+* End (SingleObj.star R)) = φ :=
  _root_.RingHom.ext fun r ↦ End.ext (by
    change (((liftFunctor X φ).mapEndRingHom (SingleObj.star R)) (toEndRingEquiv R r)).asHom =
      (φ r).asHom
    rw [Functor.mapEndRingHom_apply_asHom, toEndRingEquiv_apply_asHom, liftFunctor_map])

/-- Precomposing `liftFunctor X ψ` with `RingHom.toSingleObjFunctor φ` precomposes `ψ` with
`φ`. -/
theorem toSingleObjFunctor_comp_liftFunctor {S : Type v} [Ring S] (φ : R →+* S) (X : C)
    (ψ : S →+* End X) :
    RingHom.toSingleObjFunctor φ ⋙ liftFunctor X ψ = liftFunctor X (ψ.comp φ) := rfl

/-- Postcomposing `liftFunctor X φ` with an additive functor `G : C ⥤ D` postcomposes `φ` with
`G.mapEndRingHom X`. -/
theorem liftFunctor_comp {D : Type*} [Category* D] [Preadditive D] (X : C) (φ : R →+* End X)
    (G : C ⥤ D) [G.Additive] :
    liftFunctor X φ ⋙ G = liftFunctor (G.obj X) ((G.mapEndRingHom X).comp φ) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y r ↦ by
    obtain rfl : x = SingleObj.star R := rfl
    obtain rfl : y = SingleObj.star R := rfl
    simp only [Functor.comp_map, liftFunctor_map, _root_.RingHom.comp_apply,
      Functor.mapEndRingHom_apply_asHom]
    change G.map (φ r).asHom =
      eqToHom (rfl : G.obj X = G.obj X) ≫ G.map (φ r).asHom ≫ eqToHom (rfl : G.obj X = G.obj X)
    simp)

/-- For an additive functor `F : SingleObj R ⥤ C`,
`PaperLib.CategoryTheory.SingleObj.evalEndRingHom F` is the induced evaluation ring homomorphism
`R →+* End (F.obj (SingleObj.star R))` sending `r ↦ F.map r`.

This construction is mathematically distinct from `CategoryTheory.CatCenter.evalEndRingHom X :
CatCenter C →+* End X` (in `PaperLib.CategoryTheory.Preadditive.CatCenter`), which evaluates
the commutative categorical center `CatCenter C` at an object `X : C` and always lands in
`Subring.center (End X)`. By contrast, `PaperLib.CategoryTheory.SingleObj.evalEndRingHom F` accepts
an arbitrary (possibly noncommutative) ring `R` and any additive functor `F : SingleObj R ⥤ C`,
and its image need not lie in the center of `End (F.obj (SingleObj.star R))`. See
`evalEndRingHom_comp_catCenterRingEquiv`, `evalEndRingHom_liftFunctor_catCenter`, and
`exists_evalEndRingHom_id_not_mem_center_matrix_fin_two_int` for the exact comparison and
strictness bridge. -/
@[expose] def evalEndRingHom (F : SingleObj R ⥤ C) [F.Additive] :
    R →+* End (F.obj (SingleObj.star R)) :=
  (F.mapEndRingHom (SingleObj.star R)).comp (toEndRingEquiv R : R →+* End (SingleObj.star R))

/-- Definitional unfolding of `PaperLib.CategoryTheory.SingleObj.evalEndRingHom`. -/
theorem evalEndRingHom_def (F : SingleObj R ⥤ C) [F.Additive] :
    evalEndRingHom F =
      (F.mapEndRingHom (SingleObj.star R)).comp
        (toEndRingEquiv R : R →+* End (SingleObj.star R)) := rfl

/-- Underlying morphism of `evalEndRingHom F r` is `F.map r`. -/
@[simp, grind =]
theorem evalEndRingHom_apply_asHom (F : SingleObj R ⥤ C) [F.Additive] (r : R) :
    (evalEndRingHom F r).asHom = F.map r := by simp [evalEndRingHom]

/-- Evaluation of `evalEndRingHom F` sends `r` to `End.of (F.map r)`. -/
theorem evalEndRingHom_apply (F : SingleObj R ⥤ C) [F.Additive] (r : R) :
    evalEndRingHom F r = End.of (F.map r) := End.ext (evalEndRingHom_apply_asHom F r)

/-- Evaluating `PaperLib.CategoryTheory.SingleObj.liftFunctor X φ` recovers the ring homomorphism
`φ`. -/
@[simp, grind =]
theorem evalEndRingHom_liftFunctor (X : C) (φ : R →+* End X) :
    evalEndRingHom (liftFunctor X φ) = φ := mapEndRingHom_liftFunctor_comp_toEndRingEquiv X φ

/-- Evaluating `RingHom.toSingleObjFunctor φ` yields `φ` followed by `toEndRingEquiv S`. -/
theorem evalEndRingHom_toSingleObjFunctor {S : Type v} [Ring S] (φ : R →+* S) :
    evalEndRingHom (RingHom.toSingleObjFunctor φ) = (toEndRingEquiv S).toRingHom.comp φ :=
  _root_.RingHom.ext fun r ↦ End.ext (by
    change (evalEndRingHom (RingHom.toSingleObjFunctor φ) r).asHom =
      (toEndRingEquiv S (φ r)).asHom
    rw [evalEndRingHom_apply_asHom]
    rfl)

/-- Every additive functor `F : SingleObj R ⥤ C` coincides strictly with the lifting of its
evaluation ring homomorphism `evalEndRingHom F` at `F.obj (SingleObj.star R)`. -/
theorem liftFunctor_evalEndRingHom (F : SingleObj R ⥤ C) [F.Additive] :
    liftFunctor (F.obj (SingleObj.star R)) (evalEndRingHom F) = F :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y r ↦ by
    obtain rfl : x = SingleObj.star R := rfl
    obtain rfl : y = SingleObj.star R := rfl
    simp only [liftFunctor_map, evalEndRingHom_apply_asHom]
    change F.map r = eqToHom (rfl : F.obj (SingleObj.star R) = F.obj (SingleObj.star R)) ≫
      F.map r ≫ eqToHom (rfl : F.obj (SingleObj.star R) = F.obj (SingleObj.star R))
    simp)

/-- Canonical natural isomorphism between
`liftFunctor (F.obj (SingleObj.star R)) (evalEndRingHom F)` and `F`, whose component at
`SingleObj.star R` is `𝟙 (F.obj (SingleObj.star R))`. -/
@[expose] def liftFunctorIso (F : SingleObj R ⥤ C) [F.Additive] :
    liftFunctor (F.obj (SingleObj.star R)) (evalEndRingHom F) ≅ F :=
  eqToIso (liftFunctor_evalEndRingHom F)

/-- Definitional unfolding of `PaperLib.CategoryTheory.SingleObj.liftFunctorIso`. -/
theorem liftFunctorIso_def (F : SingleObj R ⥤ C) [F.Additive] :
    liftFunctorIso F = eqToIso (liftFunctor_evalEndRingHom F) := rfl

/-- The forward component of `liftFunctorIso F` at `SingleObj.star R` is the identity. -/
@[simp, grind =]
theorem liftFunctorIso_hom_app_star (F : SingleObj R ⥤ C) [F.Additive] :
    (liftFunctorIso F).hom.app (SingleObj.star R) = 𝟙 (F.obj (SingleObj.star R)) := by
  rw [liftFunctorIso_def, eqToIso.hom, eqToHom_app]
  exact eqToHom_refl (F.obj (SingleObj.star R)) _

/-- The inverse component of `liftFunctorIso F` at `SingleObj.star R` is the identity. -/
@[simp, grind =]
theorem liftFunctorIso_inv_app_star (F : SingleObj R ⥤ C) [F.Additive] :
    (liftFunctorIso F).inv.app (SingleObj.star R) = 𝟙 (F.obj (SingleObj.star R)) := by
  rw [liftFunctorIso_def, eqToIso.inv, eqToHom_app]
  exact eqToHom_refl (F.obj (SingleObj.star R)) _

variable (R C) in
/-- Universal property of `SingleObj R`: bundled additive functors `SingleObj R ⥤+ C` into any
preadditive category `C` correspond bijectively to pairs `⟨X, φ⟩` consisting of an object `X : C`
and a ring homomorphism `φ : R →+* End X`. -/
@[expose] def additiveFunctorEquiv : (SingleObj R ⥤+ C) ≃ Σ X : C, (R →+* End X) where
  toFun F := ⟨F.obj.obj (SingleObj.star R), evalEndRingHom F.obj⟩
  invFun p := AdditiveFunctor.of (liftFunctor p.1 p.2)
  left_inv F := ObjectProperty.FullSubcategory.ext (liftFunctor_evalEndRingHom F.obj)
  right_inv := fun ⟨X, φ⟩ ↦ congrArg (Sigma.mk X) (evalEndRingHom_liftFunctor X φ)

variable (R C) in
/-- Definitional unfolding of `PaperLib.CategoryTheory.SingleObj.additiveFunctorEquiv`. -/
theorem additiveFunctorEquiv_def :
    additiveFunctorEquiv R C =
      { toFun := fun F ↦ ⟨F.obj.obj (SingleObj.star R), evalEndRingHom F.obj⟩,
        invFun := fun p ↦ AdditiveFunctor.of (liftFunctor p.1 p.2),
        left_inv := fun F ↦ ObjectProperty.FullSubcategory.ext (liftFunctor_evalEndRingHom F.obj),
        right_inv := fun ⟨X, φ⟩ ↦ congrArg (Sigma.mk X) (evalEndRingHom_liftFunctor X φ) } := rfl

/-- Evaluation of `additiveFunctorEquiv R C` sends `F` to its image object and evaluation
homomorphism. -/
theorem additiveFunctorEquiv_apply (F : SingleObj R ⥤+ C) :
    additiveFunctorEquiv R C F = ⟨F.obj.obj (SingleObj.star R), evalEndRingHom F.obj⟩ := rfl

/-- First projection of `additiveFunctorEquiv R C F` is `F.obj.obj (SingleObj.star R)`. -/
@[simp, grind =]
theorem additiveFunctorEquiv_apply_fst (F : SingleObj R ⥤+ C) :
    (additiveFunctorEquiv R C F).1 = F.obj.obj (SingleObj.star R) := rfl

/-- Second projection of `additiveFunctorEquiv R C F` is `evalEndRingHom F.obj`. -/
@[simp, grind =]
theorem additiveFunctorEquiv_apply_snd (F : SingleObj R ⥤+ C) :
    (additiveFunctorEquiv R C F).2 = evalEndRingHom F.obj := rfl

/-- Inverse evaluation of `additiveFunctorEquiv R C` bundles `liftFunctor p.1 p.2`. -/
@[simp, grind =]
theorem additiveFunctorEquiv_symm_apply (p : Σ X : C, (R →+* End X)) :
    (additiveFunctorEquiv R C).symm p = AdditiveFunctor.of (liftFunctor p.1 p.2) := rfl

variable (R) in
/-- Fixed-object universal property of `SingleObj R`: for a fixed object `X : C`, additive functors
`F : SingleObj R ⥤+ C` satisfying `F.obj.obj (SingleObj.star R) = X` correspond bijectively to ring
homomorphisms `R →+* End X`. -/
@[expose] def additiveFunctorAtEquiv (X : C) :
    { F : SingleObj R ⥤+ C // F.obj.obj (SingleObj.star R) = X } ≃ (R →+* End X) where
  toFun F := (eqToIso F.2).endRingEquiv.toRingHom.comp (evalEndRingHom F.1.obj)
  invFun φ := ⟨AdditiveFunctor.of (liftFunctor X φ), rfl⟩
  left_inv := by
    rintro ⟨F, hF⟩
    cases hF
    have hId : ((eqToIso (rfl : F.obj.obj (SingleObj.star R) = F.obj.obj (SingleObj.star R))
        ).endRingEquiv.toRingHom).comp (evalEndRingHom F.obj) = evalEndRingHom F.obj :=
      _root_.RingHom.ext fun r ↦ End.ext (by simp)
    refine Subtype.ext (ObjectProperty.FullSubcategory.ext ?_)
    change liftFunctor (F.obj.obj (SingleObj.star R))
      (((eqToIso rfl).endRingEquiv.toRingHom).comp (evalEndRingHom F.obj)) = F.obj
    rw [hId]
    exact liftFunctor_evalEndRingHom F.obj
  right_inv φ := _root_.RingHom.ext fun r ↦ End.ext (by
    change ((eqToIso (rfl : (liftFunctor X φ).obj (SingleObj.star R) = X)).endRingEquiv
      (evalEndRingHom (liftFunctor X φ) r)).asHom = (φ r).asHom
    rw [evalEndRingHom_liftFunctor, Iso.endRingEquiv_apply_asHom]
    change (eqToIso (rfl : X = X)).inv ≫ (φ r).asHom ≫ (eqToIso (rfl : X = X)).hom = (φ r).asHom
    simp)

variable (R) in
/-- Definitional unfolding of `PaperLib.CategoryTheory.SingleObj.additiveFunctorAtEquiv`. -/
theorem additiveFunctorAtEquiv_def (X : C) :
    additiveFunctorAtEquiv R X =
      { toFun := fun F ↦ (eqToIso F.2).endRingEquiv.toRingHom.comp (evalEndRingHom F.1.obj),
        invFun := fun φ ↦ ⟨AdditiveFunctor.of (liftFunctor X φ), rfl⟩,
        left_inv := (additiveFunctorAtEquiv R X).left_inv,
        right_inv := (additiveFunctorAtEquiv R X).right_inv } := rfl

/-- Underlying morphism of `additiveFunctorAtEquiv R X F r` conjugates `F.1.obj.map r` along
`eqToHom F.2`. -/
@[simp, grind =]
theorem additiveFunctorAtEquiv_apply_asHom (X : C)
    (F : { F : SingleObj R ⥤+ C // F.obj.obj (SingleObj.star R) = X }) (r : R) :
    (additiveFunctorAtEquiv R X F r).asHom =
      eqToHom F.2.symm ≫ F.1.obj.map r ≫ eqToHom F.2 := by simp [additiveFunctorAtEquiv]

/-- At the canonical fiber witness `rfl`,
`PaperLib.CategoryTheory.SingleObj.additiveFunctorAtEquiv` reduces to
`PaperLib.CategoryTheory.SingleObj.evalEndRingHom`. -/
theorem additiveFunctorAtEquiv_mk_rfl (F : SingleObj R ⥤+ C) :
    additiveFunctorAtEquiv R (F.obj.obj (SingleObj.star R)) ⟨F, rfl⟩ = evalEndRingHom F.obj :=
  _root_.RingHom.ext fun r ↦ End.ext (by simp)

/-- Inverse evaluation of `additiveFunctorAtEquiv R X` lifts `φ` to `liftFunctor X φ` with fiber
witness `rfl`. -/
theorem additiveFunctorAtEquiv_symm_apply (X : C) (φ : R →+* End X) :
    (additiveFunctorAtEquiv R X).symm φ = ⟨AdditiveFunctor.of (liftFunctor X φ), rfl⟩ := rfl

/-- Underlying bundled additive functor of `(additiveFunctorAtEquiv R X).symm φ`. -/
@[simp, grind =]
theorem additiveFunctorAtEquiv_symm_apply_coe (X : C) (φ : R →+* End X) :
    ((additiveFunctorAtEquiv R X).symm φ : SingleObj R ⥤+ C) =
      AdditiveFunctor.of (liftFunctor X φ) := rfl

end LiftingAndEval

section CatCenterBridge

/-- Evaluating the identity functor `𝟭 (SingleObj R)` recovers `toEndRingEquiv R`. -/
@[simp, grind =]
theorem evalEndRingHom_id (R : Type u) [Ring R] :
    evalEndRingHom (𝟭 (SingleObj R)) = (toEndRingEquiv R).toRingHom :=
  _root_.RingHom.ext fun r ↦ End.ext (by
    change (evalEndRingHom (𝟭 (SingleObj R)) r).asHom = r
    rw [evalEndRingHom_apply_asHom]
    rfl)

/-- For every associative unital ring `R`,
`PaperLib.CategoryTheory.SingleObj.evalEndRingHom (𝟭 (SingleObj R))` is bijective onto
`End (SingleObj.star R)`. -/
theorem bijective_evalEndRingHom_id (R : Type u) [Ring R] :
    Function.Bijective (evalEndRingHom (𝟭 (SingleObj R))) := by
  rw [evalEndRingHom_id]
  exact (toEndRingEquiv R).bijective

/-- Restricting `PaperLib.CategoryTheory.SingleObj.evalEndRingHom (𝟭 (SingleObj R))` along
`CategoryTheory.SingleObj.catCenterRingEquiv R : CatCenter (SingleObj R) ≃+* Subring.center R`
recovers `CategoryTheory.CatCenter.evalEndRingHom (SingleObj.star R)`. -/
theorem evalEndRingHom_id_comp_catCenterRingEquiv (R : Type u) [Ring R] :
    (evalEndRingHom (𝟭 (SingleObj R))).comp
      ((Subring.center R).subtype.comp
        (_root_.CategoryTheory.SingleObj.catCenterRingEquiv R).toRingHom) =
      CatCenter.evalEndRingHom (SingleObj.star R) :=
  _root_.RingHom.ext fun _ ↦ End.ext (by simp)

/-- Restricting `PaperLib.CategoryTheory.SingleObj.evalEndRingHom F` along
`CatCenter (SingleObj R) ≃+* Subring.center R ↪ R` agrees with applying `F.mapEndRingHom` to
`CategoryTheory.CatCenter.evalEndRingHom (SingleObj.star R)`. -/
theorem evalEndRingHom_comp_catCenterRingEquiv {R : Type u} [Ring R]
    {C : Type u'} [Category.{v'} C] [Preadditive C] (F : SingleObj R ⥤ C) [F.Additive] :
    (evalEndRingHom F).comp
      ((Subring.center R).subtype.comp
        (_root_.CategoryTheory.SingleObj.catCenterRingEquiv R).toRingHom) =
      (F.mapEndRingHom (SingleObj.star R)).comp (CatCenter.evalEndRingHom (SingleObj.star R)) :=
  _root_.RingHom.ext fun z ↦ End.ext (by
    change (evalEndRingHom F (_root_.CategoryTheory.SingleObj.catCenterRingEquiv R z : R)).asHom =
      (F.mapEndRingHom (SingleObj.star R) (CatCenter.evalEndRingHom (SingleObj.star R) z)).asHom
    simp)

/-- Pointwise comparison: evaluating `PaperLib.CategoryTheory.SingleObj.evalEndRingHom F` at the
underlying ring element of `catCenterRingEquiv R z` equals `F.mapEndRingHom (SingleObj.star R)`
applied to `CategoryTheory.CatCenter.evalEndRingHom (SingleObj.star R) z`. -/
theorem evalEndRingHom_catCenterRingEquiv_apply {R : Type u} [Ring R]
    {C : Type u'} [Category.{v'} C] [Preadditive C] (F : SingleObj R ⥤ C) [F.Additive]
    (z : CatCenter (SingleObj R)) :
    evalEndRingHom F (_root_.CategoryTheory.SingleObj.catCenterRingEquiv R z : R) =
      F.mapEndRingHom (SingleObj.star R) (CatCenter.evalEndRingHom (SingleObj.star R) z) :=
  _root_.RingHom.congr_fun (evalEndRingHom_comp_catCenterRingEquiv F) z

/-- When `R` is commutative, composing
`PaperLib.CategoryTheory.SingleObj.evalEndRingHom (𝟭 (SingleObj R))` with
`CategoryTheory.SingleObj.catCenterCommRingEquiv R : CatCenter (SingleObj R) ≃+* R` recovers
`CategoryTheory.CatCenter.evalEndRingHom (SingleObj.star R)`. -/
theorem evalEndRingHom_id_comp_catCenterCommRingEquiv (R : Type u) [CommRing R] :
    (evalEndRingHom (𝟭 (SingleObj R))).comp
      (_root_.CategoryTheory.SingleObj.catCenterCommRingEquiv R).toRingHom =
      CatCenter.evalEndRingHom (SingleObj.star R) :=
  _root_.RingHom.ext fun _ ↦ End.ext (by simp)

/-- When `R` is commutative, composing `PaperLib.CategoryTheory.SingleObj.evalEndRingHom F` with
`CategoryTheory.SingleObj.catCenterCommRingEquiv R` agrees with applying
`F.mapEndRingHom (SingleObj.star R)` to
`CategoryTheory.CatCenter.evalEndRingHom (SingleObj.star R)`. -/
theorem evalEndRingHom_comp_catCenterCommRingEquiv {R : Type u} [CommRing R]
    {C : Type u'} [Category.{v'} C] [Preadditive C] (F : SingleObj R ⥤ C) [F.Additive] :
    (evalEndRingHom F).comp
      (_root_.CategoryTheory.SingleObj.catCenterCommRingEquiv R).toRingHom =
      (F.mapEndRingHom (SingleObj.star R)).comp (CatCenter.evalEndRingHom (SingleObj.star R)) :=
  _root_.RingHom.ext fun z ↦ End.ext (by
    change (evalEndRingHom F (_root_.CategoryTheory.SingleObj.catCenterCommRingEquiv R z)).asHom =
      (F.mapEndRingHom (SingleObj.star R) (CatCenter.evalEndRingHom (SingleObj.star R) z)).asHom
    simp)

/-- Viewing `CatCenter.evalEndRingHom X : CatCenter C →+* End X` through the universal property
of `SingleObj (CatCenter C)`, `PaperLib.CategoryTheory.SingleObj.evalEndRingHom` applied to the
lifted additive functor `liftFunctor X (CatCenter.evalEndRingHom X)` recovers
`CatCenter.evalEndRingHom X`. -/
theorem evalEndRingHom_liftFunctor_catCenter {C : Type u'} [Category.{v'} C] [Preadditive C]
    (X : C) :
    evalEndRingHom (liftFunctor X (CatCenter.evalEndRingHom X)) = CatCenter.evalEndRingHom X :=
  evalEndRingHom_liftFunctor X (CatCenter.evalEndRingHom X)

/-- For any additive functor `F : SingleObj R ⥤ C`, every central endomorphism
`CatCenter.evalEndRingHom (F.obj (SingleObj.star R)) z` commutes with every value
`PaperLib.CategoryTheory.SingleObj.evalEndRingHom F r` in `End (F.obj (SingleObj.star R))`. -/
theorem commute_catCenter_evalEndRingHom_evalEndRingHom {R : Type u} [Ring R]
    {C : Type u'} [Category.{v'} C] [Preadditive C] (F : SingleObj R ⥤ C) [F.Additive]
    (z : CatCenter C) (r : R) :
    Commute (CatCenter.evalEndRingHom (F.obj (SingleObj.star R)) z) (evalEndRingHom F r) :=
  (Subring.mem_center_iff.mp (CatCenter.evalEndRingHom_mem_center z (F.obj (SingleObj.star R)))
    (evalEndRingHom F r)).symm

/-- Noncommutative strictness witness: on `SingleObj (Matrix (Fin 2) (Fin 2) ℤ)`,
`PaperLib.CategoryTheory.SingleObj.evalEndRingHom (𝟭 _)` takes values outside the ring center of
`End (SingleObj.star (Matrix (Fin 2) (Fin 2) ℤ))`, whereas `CatCenter.evalEndRingHom` always
lands in the center. -/
theorem exists_evalEndRingHom_id_not_mem_center_matrix_fin_two_int :
    ∃ r : Matrix (Fin 2) (Fin 2) ℤ,
      evalEndRingHom (𝟭 (SingleObj (Matrix (Fin 2) (Fin 2) ℤ))) r ∉
        Subring.center (End (SingleObj.star (Matrix (Fin 2) (Fin 2) ℤ))) := by
  let e00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨e00, fun hMem ↦ ?_⟩
  have hComm := Subring.mem_center_iff.mp hMem (toEndRingEquiv _ e01)
  have hAsHom := congrArg End.asHom hComm
  have hMat : e01 * e00 = e00 * e01 := by
    simpa [evalEndRingHom_id, End.mul_asHom, SingleObj.comp_as_mul] using hAsHom
  have hEntry := congrFun (congrFun hMat 0) 1
  simp [e00, e01, Matrix.mul_apply] at hEntry

/-- Noncommutative strictness witness: `CatCenter.evalEndRingHom` at the unique object of
`SingleObj (Matrix (Fin 2) (Fin 2) ℤ)` is not surjective onto `End (SingleObj.star _)`, in
contrast with `bijective_evalEndRingHom_id`. -/
theorem not_surjective_catCenter_evalEndRingHom_matrix_fin_two_int :
    ¬ Function.Surjective
      (CatCenter.evalEndRingHom (SingleObj.star (Matrix (Fin 2) (Fin 2) ℤ))) := by
  intro hSurj
  obtain ⟨r, hr⟩ := exists_evalEndRingHom_id_not_mem_center_matrix_fin_two_int
  obtain ⟨z, hz⟩ := hSurj (evalEndRingHom (𝟭 (SingleObj (Matrix (Fin 2) (Fin 2) ℤ))) r)
  exact hr (hz ▸ CatCenter.evalEndRingHom_mem_center z _)

end CatCenterBridge

end CategoryTheory.SingleObj

/-! ### Section 3: Intrinsicness, Automatic Additivity, and Single-Object Sharpness -/

namespace CategoryTheory

namespace Preadditive

open _root_.CategoryTheory.Limits

/-- Any category admitting binary products admits at most one preadditive structure (without
assuming a prior zero-morphism structure or zero object). -/
theorem subsingleton_of_hasBinaryProducts {C : Type u} [Category.{v} C] [HasBinaryProducts C] :
    Subsingleton (_root_.CategoryTheory.Preadditive C) where
  allEq a b := by
    let _ : _root_.CategoryTheory.Preadditive C := a
    have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryProducts
    exact @Subsingleton.elim (_root_.CategoryTheory.Preadditive C)
      subsingleton_preadditive_of_hasBinaryBiproducts a b

/-- Any category admitting binary coproducts admits at most one preadditive structure (without
assuming a prior zero-morphism structure or zero object). -/
theorem subsingleton_of_hasBinaryCoproducts {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] :
    Subsingleton (_root_.CategoryTheory.Preadditive C) where
  allEq a b := by
    let _ : _root_.CategoryTheory.Preadditive C := a
    have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
    exact @Subsingleton.elim (_root_.CategoryTheory.Preadditive C)
      subsingleton_preadditive_of_hasBinaryBiproducts a b

end Preadditive

namespace Functor

section PreservesZeroMorphisms

open _root_.CategoryTheory.Limits

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D)

/-- Between categories `C` and `D` with zero morphisms, if `C` has a zero object, every functor
`F : C ⥤ D` preserving terminal objects (`Discrete PEmpty.{1}` limits) automatically preserves zero
morphisms. -/
theorem preservesZeroMorphisms_of_preservesTerminal
    [HasZeroObject C] [PreservesLimitsOfShape (Discrete PEmpty.{1}) F] :
    F.PreservesZeroMorphisms where
  map_zero X Y := by
    obtain ⟨Z, hZ⟩ := @HasZeroObject.zero C _ _
    have hTerm : IsTerminal (F.obj Z) := hZ.isTerminal.isTerminalObj F Z
    have hZero : IsZero (F.obj Z) := (IsZero.iff_id_eq_zero _).2 (hTerm.hom_ext _ _)
    calc
      F.map (0 : X ⟶ Y) = F.map ((0 : X ⟶ Z) ≫ (0 : Z ⟶ Y)) := by simp
      _ = F.map (0 : X ⟶ Z) ≫ F.map (0 : Z ⟶ Y) := F.map_comp _ _
      _ = 0 := by rw [hZero.eq_of_tgt (F.map 0) 0, zero_comp]

/-- Between categories `C` and `D` with zero morphisms, if `C` has a zero object, every functor
`F : C ⥤ D` preserving initial objects (`Discrete PEmpty.{1}` colimits) automatically preserves zero
morphisms. -/
theorem preservesZeroMorphisms_of_preservesInitial
    [HasZeroObject C] [PreservesColimitsOfShape (Discrete PEmpty.{1}) F] :
    F.PreservesZeroMorphisms where
  map_zero X Y := by
    obtain ⟨Z, hZ⟩ := @HasZeroObject.zero C _ _
    have hInit : IsInitial (F.obj Z) := hZ.isInitial.isInitialObj F Z
    have hZero : IsZero (F.obj Z) := (IsZero.iff_id_eq_zero _).2 (hInit.hom_ext _ _)
    calc
      F.map (0 : X ⟶ Y) = F.map ((0 : X ⟶ Z) ≫ (0 : Z ⟶ Y)) := by simp
      _ = F.map (0 : X ⟶ Z) ≫ F.map (0 : Z ⟶ Y) := F.map_comp _ _
      _ = 0 := by rw [hZero.eq_of_src (F.map 0) 0, comp_zero]

end PreservesZeroMorphisms

section AutomaticAdditivity

open _root_.CategoryTheory.Limits

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] (F : C ⥤ D)

/-- A functor `F : C ⥤ D` between preadditive categories that preserves zero morphisms and binary
coproducts is additive (dual to `CategoryTheory.Functor.additive_of_preserves_binary_products`). -/
theorem additive_of_preserves_binary_coproducts
    [HasBinaryCoproducts C] [PreservesColimitsOfShape (Discrete WalkingPair) F]
    [F.PreservesZeroMorphisms] : F.Additive := by
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact _root_.CategoryTheory.Functor.additive_of_preservesBinaryBiproducts F

/-- If `C` has a zero object and binary products, every functor `F : C ⥤ D` between preadditive
categories preserving terminal objects and binary products is additive. -/
theorem additive_of_hasZeroObject_of_preserves_binary_products
    [HasZeroObject C] [HasBinaryProducts C]
    [PreservesLimitsOfShape (Discrete PEmpty.{1}) F]
    [PreservesLimitsOfShape (Discrete WalkingPair) F] : F.Additive := by
  have := preservesZeroMorphisms_of_preservesTerminal F
  exact _root_.CategoryTheory.Functor.additive_of_preserves_binary_products F

/-- If `C` has a zero object and binary coproducts, every functor `F : C ⥤ D` between preadditive
categories preserving initial objects and binary coproducts is additive. -/
theorem additive_of_hasZeroObject_of_preserves_binary_coproducts
    [HasZeroObject C] [HasBinaryCoproducts C]
    [PreservesColimitsOfShape (Discrete PEmpty.{1}) F]
    [PreservesColimitsOfShape (Discrete WalkingPair) F] : F.Additive := by
  have := preservesZeroMorphisms_of_preservesInitial F
  exact additive_of_preserves_binary_coproducts F

end AutomaticAdditivity

end Functor

namespace Adjunction

section OneSidedBiproducts

open _root_.CategoryTheory.Limits

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] {F : C ⥤ D} {G : D ⥤ C}

/-- In an adjunction `adj : F ⊣ G` between preadditive categories, if `C` admits binary biproducts
(making no limit or colimit assumption on `D`), the left adjoint `F` is automatically additive. -/
theorem left_additive_of_hasBinaryBiproducts_left (adj : F ⊣ G) [HasBinaryBiproducts C] :
    F.Additive := by
  have : F.IsLeftAdjoint := ⟨G, ⟨adj⟩⟩
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact _root_.CategoryTheory.Functor.additive_of_preservesBinaryBiproducts F

/-- In an adjunction `adj : F ⊣ G` between preadditive categories, if `C` admits binary biproducts
(making no limit or colimit assumption on `D`), the right adjoint `G` is automatically additive. -/
theorem right_additive_of_hasBinaryBiproducts_left (adj : F ⊣ G) [HasBinaryBiproducts C] :
    G.Additive := by
  have := left_additive_of_hasBinaryBiproducts_left adj
  exact adj.right_adjoint_additive

/-- In an adjunction `adj : F ⊣ G` between preadditive categories, if `C` admits binary biproducts,
both `F` and `G` are automatically additive. -/
theorem additive_of_hasBinaryBiproducts_left (adj : F ⊣ G) [HasBinaryBiproducts C] :
    F.Additive ∧ G.Additive :=
  ⟨left_additive_of_hasBinaryBiproducts_left adj, right_additive_of_hasBinaryBiproducts_left adj⟩

/-- In an adjunction `adj : F ⊣ G` between preadditive categories, if `D` admits binary biproducts
(making no limit or colimit assumption on `C`), the right adjoint `G` is automatically additive. -/
theorem right_additive_of_hasBinaryBiproducts_right (adj : F ⊣ G) [HasBinaryBiproducts D] :
    G.Additive := by
  have : G.IsRightAdjoint := ⟨F, ⟨adj⟩⟩
  have := preservesBinaryBiproducts_of_preservesBinaryProducts G
  exact _root_.CategoryTheory.Functor.additive_of_preservesBinaryBiproducts G

/-- In an adjunction `adj : F ⊣ G` between preadditive categories, if `D` admits binary biproducts
(making no limit or colimit assumption on `C`), the left adjoint `F` is automatically additive. -/
theorem left_additive_of_hasBinaryBiproducts_right (adj : F ⊣ G) [HasBinaryBiproducts D] :
    F.Additive := by
  have := right_additive_of_hasBinaryBiproducts_right adj
  exact adj.left_adjoint_additive

/-- In an adjunction `adj : F ⊣ G` between preadditive categories, if `D` admits binary biproducts,
both `F` and `G` are automatically additive. -/
theorem additive_of_hasBinaryBiproducts_right (adj : F ⊣ G) [HasBinaryBiproducts D] :
    F.Additive ∧ G.Additive :=
  ⟨left_additive_of_hasBinaryBiproducts_right adj, right_additive_of_hasBinaryBiproducts_right adj⟩

end OneSidedBiproducts

end Adjunction

namespace Equivalence

section OneSidedBiproducts

open _root_.CategoryTheory.Limits

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] (e : C ≌ D)

/-- For an equivalence `e : C ≌ D` between preadditive categories, if `C` admits binary biproducts,
`e.functor` is automatically additive. -/
theorem functor_additive_of_hasBinaryBiproducts_left [HasBinaryBiproducts C] :
    e.functor.Additive := Adjunction.left_additive_of_hasBinaryBiproducts_left e.toAdjunction

/-- For an equivalence `e : C ≌ D` between preadditive categories, if `C` admits binary biproducts,
`e.inverse` is automatically additive. -/
theorem inverse_additive_of_hasBinaryBiproducts_left [HasBinaryBiproducts C] :
    e.inverse.Additive := Adjunction.right_additive_of_hasBinaryBiproducts_left e.toAdjunction

/-- For an equivalence `e : C ≌ D` between preadditive categories, if `D` admits binary biproducts,
`e.functor` is automatically additive. -/
theorem functor_additive_of_hasBinaryBiproducts_right [HasBinaryBiproducts D] :
    e.functor.Additive := Adjunction.left_additive_of_hasBinaryBiproducts_right e.toAdjunction

/-- For an equivalence `e : C ≌ D` between preadditive categories, if `D` admits binary biproducts,
`e.inverse` is automatically additive. -/
theorem inverse_additive_of_hasBinaryBiproducts_right [HasBinaryBiproducts D] :
    e.inverse.Additive := Adjunction.right_additive_of_hasBinaryBiproducts_right e.toAdjunction

end OneSidedBiproducts

end Equivalence

namespace SingleObj

section ZModFiveSharpness

/-- The Hom-group of `SingleObj (ZMod 5)` at `SingleObj.star (ZMod 5)` is nontrivial. -/
theorem zmodFive_singleObj_hom_nontrivial :
    Nontrivial (SingleObj.star (ZMod 5) ⟶ SingleObj.star (ZMod 5)) :=
  ⟨(0 : ZMod 5), (1 : ZMod 5), show (0 : ZMod 5) ≠ 1 by decide⟩

/-- The cubing map `x ↦ x ^ 3` on `ZMod 5` is an involutive multiplicative monoid automorphism. -/
@[expose] def zmodFiveCubeMulEquiv : ZMod 5 ≃* ZMod 5 where
  toFun x := x ^ 3
  invFun x := x ^ 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_mul' x y := mul_pow x y 3

/-- Definitional unfolding of `PaperLib.CategoryTheory.SingleObj.zmodFiveCubeMulEquiv`. -/
theorem zmodFiveCubeMulEquiv_def :
    zmodFiveCubeMulEquiv =
      { toFun := fun x ↦ x ^ 3, invFun := fun x ↦ x ^ 3,
        left_inv := fun x ↦ by fin_cases x <;> rfl,
        right_inv := fun x ↦ by fin_cases x <;> rfl,
        map_mul' := fun x y ↦ mul_pow x y 3 } := rfl

/-- Evaluation of `zmodFiveCubeMulEquiv` cubes elements of `ZMod 5`. -/
@[simp, grind =]
theorem zmodFiveCubeMulEquiv_apply (x : ZMod 5) : zmodFiveCubeMulEquiv x = x ^ 3 := rfl

/-- `zmodFiveCubeMulEquiv` is its own inverse. -/
@[simp, grind =]
theorem zmodFiveCubeMulEquiv_symm : zmodFiveCubeMulEquiv.symm = zmodFiveCubeMulEquiv := rfl

/-- Inverse evaluation of `zmodFiveCubeMulEquiv` cubes elements of `ZMod 5`. -/
theorem zmodFiveCubeMulEquiv_symm_apply (x : ZMod 5) : zmodFiveCubeMulEquiv.symm x = x ^ 3 := rfl

/-- The categorical self-equivalence of `SingleObj (ZMod 5)` induced by
`zmodFiveCubeMulEquiv`. -/
@[expose] def zmodFiveCubeSingleObjEquivalence : SingleObj (ZMod 5) ≌ SingleObj (ZMod 5) :=
  zmodFiveCubeMulEquiv.toSingleObjEquiv

/-- Definitional unfolding of
`PaperLib.CategoryTheory.SingleObj.zmodFiveCubeSingleObjEquivalence`. -/
theorem zmodFiveCubeSingleObjEquivalence_def :
    zmodFiveCubeSingleObjEquivalence = zmodFiveCubeMulEquiv.toSingleObjEquiv := rfl

/-- Object action of the forward functor of `zmodFiveCubeSingleObjEquivalence`. -/
@[simp, grind =]
theorem zmodFiveCubeSingleObjEquivalence_functor_obj (x : SingleObj (ZMod 5)) :
    zmodFiveCubeSingleObjEquivalence.functor.obj x = x := rfl

/-- Morphism action of the forward functor of `zmodFiveCubeSingleObjEquivalence`. -/
@[simp, grind =]
theorem zmodFiveCubeSingleObjEquivalence_functor_map (r : ZMod 5) :
    zmodFiveCubeSingleObjEquivalence.functor.map
      (X := SingleObj.star (ZMod 5)) (Y := SingleObj.star (ZMod 5)) r = (r ^ 3 : ZMod 5) := rfl

/-- Object action of the quasi-inverse functor of `zmodFiveCubeSingleObjEquivalence`. -/
@[simp, grind =]
theorem zmodFiveCubeSingleObjEquivalence_inverse_obj (x : SingleObj (ZMod 5)) :
    zmodFiveCubeSingleObjEquivalence.inverse.obj x = x := rfl

/-- Morphism action of the quasi-inverse functor of `zmodFiveCubeSingleObjEquivalence`. -/
@[simp, grind =]
theorem zmodFiveCubeSingleObjEquivalence_inverse_map (r : ZMod 5) :
    zmodFiveCubeSingleObjEquivalence.inverse.map
      (X := SingleObj.star (ZMod 5)) (Y := SingleObj.star (ZMod 5)) r = (r ^ 3 : ZMod 5) := rfl

/-- Sharpness witness: the forward functor of `zmodFiveCubeSingleObjEquivalence` on
`SingleObj (ZMod 5)` is not additive, since `(1 + 1)^3 = 3 ≠ 2 = 1^3 + 1^3` in `ZMod 5`. -/
theorem not_additive_zmodFiveCubeSingleObjEquivalence_functor :
    ¬ zmodFiveCubeSingleObjEquivalence.functor.Additive := by
  intro h
  have hAdd := @_root_.CategoryTheory.Functor.Additive.map_add _ _ _ _ _ _
    zmodFiveCubeSingleObjEquivalence.functor h
    (SingleObj.star (ZMod 5)) (SingleObj.star (ZMod 5)) (1 : ZMod 5) (1 : ZMod 5)
  rw [zmodFiveCubeSingleObjEquivalence_functor_map,
    zmodFiveCubeSingleObjEquivalence_functor_map] at hAdd
  exact absurd (hAdd : ((1 + 1 : ZMod 5) ^ 3 : ZMod 5) = (1 : ZMod 5) ^ 3 + (1 : ZMod 5) ^ 3)
    (show ((1 + 1 : ZMod 5) ^ 3 : ZMod 5) ≠ (1 : ZMod 5) ^ 3 + (1 : ZMod 5) ^ 3 by decide)

/-- The quasi-inverse functor of `zmodFiveCubeSingleObjEquivalence` on `SingleObj (ZMod 5)` is also
not additive. -/
theorem not_additive_zmodFiveCubeSingleObjEquivalence_inverse :
    ¬ zmodFiveCubeSingleObjEquivalence.inverse.Additive := by
  intro h
  have hAdd := @_root_.CategoryTheory.Functor.Additive.map_add _ _ _ _ _ _
    zmodFiveCubeSingleObjEquivalence.inverse h
    (SingleObj.star (ZMod 5)) (SingleObj.star (ZMod 5)) (1 : ZMod 5) (1 : ZMod 5)
  rw [zmodFiveCubeSingleObjEquivalence_inverse_map,
    zmodFiveCubeSingleObjEquivalence_inverse_map] at hAdd
  exact absurd (hAdd : ((1 + 1 : ZMod 5) ^ 3 : ZMod 5) = (1 : ZMod 5) ^ 3 + (1 : ZMod 5) ^ 3)
    (show ((1 + 1 : ZMod 5) ^ 3 : ZMod 5) ≠ (1 : ZMod 5) ^ 3 + (1 : ZMod 5) ^ 3 by decide)

/-- Sharpness witness for adjunctions: on the nontrivial preadditive category `SingleObj (ZMod 5)`,
there exist adjoint functors `F ⊣ G` (`zmodFiveCubeSingleObjEquivalence.toAdjunction`) such that
neither `F` nor `G` is additive. -/
theorem exists_adjunction_singleObj_zmodFive_not_additive :
    ∃ F G : SingleObj (ZMod 5) ⥤ SingleObj (ZMod 5),
      Nonempty (F ⊣ G) ∧ ¬ F.Additive ∧ ¬ G.Additive :=
  ⟨zmodFiveCubeSingleObjEquivalence.functor, zmodFiveCubeSingleObjEquivalence.inverse,
    ⟨zmodFiveCubeSingleObjEquivalence.toAdjunction⟩,
    not_additive_zmodFiveCubeSingleObjEquivalence_functor,
    not_additive_zmodFiveCubeSingleObjEquivalence_inverse⟩

/-- Negative witness on `SingleObj (ZMod 5)`: there exists a categorical self-equivalence whose
underlying functor is not additive. -/
theorem exists_equivalence_singleObj_zmodFive_not_additive :
    ∃ e : SingleObj (ZMod 5) ≌ SingleObj (ZMod 5), ¬ e.functor.Additive :=
  ⟨zmodFiveCubeSingleObjEquivalence, not_additive_zmodFiveCubeSingleObjEquivalence_functor⟩

/-- Positive witness on `SingleObj (ZMod 5)`: the equivalence induced by
`_root_.RingEquiv.refl (ZMod 5)` has an additive underlying functor. -/
theorem additive_refl_toSingleObjEquivalence_zmodFive :
    (RingEquiv.toSingleObjEquivalence (_root_.RingEquiv.refl (ZMod 5))).functor.Additive :=
  inferInstance

/-- Positive existential witness on `SingleObj (ZMod 5)`: there exists a categorical
self-equivalence whose underlying functor is additive. -/
theorem exists_equivalence_singleObj_zmodFive_additive :
    ∃ e : SingleObj (ZMod 5) ≌ SingleObj (ZMod 5), e.functor.Additive :=
  ⟨RingEquiv.toSingleObjEquivalence (_root_.RingEquiv.refl (ZMod 5)), inferInstance⟩

/-- As a corollary of one-sided biproduct automatic additivity and the non-additive self-equivalence
`zmodFiveCubeSingleObjEquivalence`, `SingleObj (ZMod 5)` does not admit binary biproducts. -/
theorem not_hasBinaryBiproducts_singleObj_zmodFive :
    ¬ _root_.CategoryTheory.Limits.HasBinaryBiproducts (SingleObj (ZMod 5)) := fun h ↦
  not_additive_zmodFiveCubeSingleObjEquivalence_functor
    (@Equivalence.functor_additive_of_hasBinaryBiproducts_left _ _ _ _ _ _
      zmodFiveCubeSingleObjEquivalence h)

end ZModFiveSharpness

end SingleObj

end CategoryTheory

end PaperLib
