/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Tilting.Defs.Examples
public import TauCeti.Algebra.Homology.DerivedCategory.Perfect
public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Resolving

import TauCeti.CategoryTheory.Exact.Resolution.HasFiniteResolution

/-!
# Derived Tilting Objects, Happel's Perfect Comparison Theorem, and Grothendieck Groups

This module bridges Bongartz--Miyashita partial $d$-tilting and $d$-tilting objects in an abelian
category `C` with presilting, pretilting, silting, and tilting objects in `DerivedCategory C`,
`DerivedCategory.Bounded C`, and `(TauCeti.DerivedCategory.Bounded.perfect C).FullSubcategory`,
establishes thick-envelope descent along finite resolutions and finite coresolutions, proves
Happel's perfect and bounded-derived tilting theorems, and derives Grothendieck-group resolution and
derived-equivalence invariance consequences. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.DerivedCategory.Bounded.perfectSingleObj`: degree-`0` embedding of a partial `d`-tilting
  object into `(TauCeti.DerivedCategory.Bounded.perfect C).FullSubcategory`.
* `CategoryTheory.Abelian.projectiveResolutionAbelianK0Equiv`: Weibel's projective resolution
  isomorphism $K_0(\mathrm{Proj}(\mathcal{C})) \simeq K_0(\mathcal{C})$.
* `CategoryTheory.Abelian.abelianK0EquivOfEquivalence`,
  `CategoryTheory.Abelian.abelianK0EquivOfBoundedDerivedEquiv`: invariance of abelian $K_0$ under
  equivalences of abelian categories and triangulated equivalences of bounded derived categories.

## Main results

* `DerivedCategory.subsingleton_hom_singleFunctor_shift_of_neg`,
  `DerivedCategory.hom_singleFunctor_shift_eq_zero_of_neg`,
  `TauCeti.DerivedCategory.Bounded.subsingleton_hom_singleFunctor_shift_of_neg`,
  `TauCeti.DerivedCategory.Bounded.hom_singleFunctor_shift_eq_zero_of_neg`: negative-degree
  shift-orthogonality of degree-`0` single complexes in $D(\mathcal{C})$ and $D^b(\mathcal{C})$.
* `DerivedCategory.isSelfOrthogonal_tfae`,
  `DerivedCategory.isPresilting_singleFunctor_obj_iff`,
  `DerivedCategory.isPretilting_singleFunctor_obj_iff`,
  `TauCeti.DerivedCategory.Bounded.isPresilting_singleFunctor_obj_iff`,
  `TauCeti.DerivedCategory.Bounded.isPretilting_singleFunctor_obj_iff`: equivalence between abelian
  self-orthogonality of $T$ and presilting/pretilting of $T[0]$ in $D(\mathcal{C})$ and
  $D^b(\mathcal{C})$.
* `DerivedCategory.hasFiniteResolution_le_inverseImage_singleFunctor`,
  `DerivedCategory.hasFiniteCoresolution_le_inverseImage_singleFunctor`,
  `TauCeti.DerivedCategory.Bounded.hasFiniteResolution_le_inverseImage_singleFunctor`,
  `TauCeti.DerivedCategory.Bounded.hasFiniteCoresolution_le_inverseImage_singleFunctor`:
  triangulated and thick descent along finite resolutions, finite coresolutions, and
  `TauCeti.additiveClosure`.
* `TauCeti.DerivedCategory.Bounded.perfect_singleFunctor_obj_of_hasProjectiveDimensionLE`,
  `TauCeti.DerivedCategory.Bounded.triangEnvelope_singleFunctor_obj_le_perfect`,
  `TauCeti.DerivedCategory.Bounded.perfect_le_triangEnvelope_singleFunctor_obj`,
  `TauCeti.DerivedCategory.Bounded.triangEnvelope_singleFunctor_obj_eq_perfect`,
  `TauCeti.DerivedCategory.Bounded.isTilting_perfectSingleObj`: Happel's perfect comparison and
  derived tilting theorem in $\mathrm{Perf}(\mathcal{C})$.
* `TauCeti.DerivedCategory.Bounded.perfect_eq_top_of_hasFiniteResolution_isProjective`,
  `TauCeti.DerivedCategory.Bounded.perfect_eq_top_of_forall_exists_hasProjectiveDimensionLE`,
  `TauCeti.DerivedCategory.Bounded.perfect_eq_top_of_hasProjectiveDimensionLE`,
  `TauCeti.DerivedCategory.Bounded.isTilting_singleFunctor_obj_of_hasFiniteResolution_isProjective`:
  global bounded derived tilting in $D^b(\mathcal{C})$ under finite projective resolutions.
* `CategoryTheory.Abelian.isResolving_abelian_isProjective`,
  `CategoryTheory.Abelian.projectiveResolutionAbelianK0Equiv_of`,
  `CategoryTheory.Abelian.abelianK0EquivOfEquivalence_of`,
  `CategoryTheory.Abelian.abelianK0EquivOfBoundedDerivedEquiv_of_singleFunctor`: resolving
  property of projectives and evaluation formulas for abelian $K_0$ equivalences.
* `TauCeti.DerivedCategory.Bounded.isTilting_singleFunctor_fgModuleCat_self`,
  `TauCeti.DerivedCategory.Bounded.not_isTilting_zero_fgModuleCat`,
  `TauCeti.DerivedCategory.Bounded.not_isPresilting_singleFunctor_simpleRep_biprod_kronecker`,
  `TauCeti.DerivedCategory.Bounded.exists_nontrivial_boundedDerived_isTilting`: concrete
  `[Nontrivial]` positive and negative bounded-derived tilting witnesses.

## References

* D. Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  London Mathematical Society Lecture Note Series **119**, Cambridge University Press, 1988,
  `doi:10.1017/cbo9780511629228`.
* Y. Miyashita, *Tilting modules of finite projective dimension*, Math. Z. **193** (1986),
  113--146, `doi:10.1007/bf01163359`.
* J. Rickard, *Morita theory for derived categories*, J. London Math. Soc. (2) **39** (1989),
  436--456, `doi:10.1112/jlms/s2-39.3.436`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, `doi:10.1017/cbo9781139644136`,
  ISBN `0-521-43500-5`.

## Tags

tilting theory, derived category, perfect complexes, silting object, Grothendieck group
-/

public section

universe w w' w₁'' w₂'' v' v u' u

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

section SharedTriangulatedHelpers

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated CategoryTheory.ObjectProperty TauCeti ZeroObject

private lemma additiveClosure_le_inverseImage_additive
    {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : C ⥤ D) [F.Additive] (S : ObjectProperty D) [S.IsTriangulated]
    [S.IsStableUnderRetracts] {T : C} (hT : S (F.obj T)) :
    additiveClosure T ≤ S.inverseImage F := by
  intro W hW
  obtain ⟨m, ⟨r⟩⟩ := additiveClosure_iff.mp hW
  have hSm : S (⨁ fun _ : Fin m ↦ F.obj T) :=
    S.prop_of_isLimit (biproduct.isLimit _) fun _ ↦ hT
  exact S.prop_of_retract (r.map F) (S.prop_of_iso (F.mapBiproduct _).symm hSm)

private lemma not_isSilting_zero_of_not_isZero
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {X : D} (hX : ¬ IsZero X) : ¬ IsSilting (0 : D) := by
  intro h
  have hgen := (isClassicalTriangulatedGenerator_iff _).mp h.generates
  let Z : ObjectProperty D := fun Y ↦ IsZero Y
  have : Z.ContainsZero := ⟨0, isZero_zero D, isZero_zero D⟩
  have : Z.IsClosedUnderIsomorphisms := ⟨fun e hY ↦ hY.of_iso e.symm⟩
  have : Z.IsStableUnderRetracts := ⟨fun r hY ↦
    (IsZero.iff_id_eq_zero _).mpr (by rw [← r.retract, hY.eq_of_src r.r 0, comp_zero])⟩
  have : Z.IsStableUnderShift ℤ := ⟨fun a ↦ ⟨fun Y hY ↦ (shiftFunctor D a).map_isZero hY⟩⟩
  have : Z.IsTriangulatedClosed₂ := IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦ by
    have := (Triangle.isZero₁_iff_isIso₂ _ hT).mp h₁
    exact h₃.of_iso (asIso T.mor₂)
  have : Z.IsTriangulated := {}
  have hle : (ObjectProperty.singleton (0 : D)).triangEnvelope ≤ Z :=
    (triangEnvelope_le_iff _).mpr fun Y hY ↦ by
      rw [singleton_iff] at hY; subst hY; exact isZero_zero D
  rw [hgen] at hle
  exact hX (hle X trivial)

end SharedTriangulatedHelpers

namespace DerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated CategoryTheory.Abelian CategoryTheory.ObjectProperty
  TauCeti ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

section NegativeShiftAndPretilting

/-- For any `X Y : C` and negative integer `n < 0`, the morphism type
`Hom_{D(C)}(X[0], Y[0]⟦n⟧)` is a subsingleton. -/
theorem subsingleton_hom_singleFunctor_shift_of_neg (X Y : C) {n : ℤ} (hn : n < 0) :
    Subsingleton ((singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧) where
  allEq f g := by
    let e : ((singleFunctor C 0).obj Y)⟦n⟧ ≅ (singleFunctor C (-n)).obj Y :=
      ((singleFunctors C).shiftIso n (-n) 0 (by lia)).app Y
    have : (((singleFunctor C 0).obj Y)⟦n⟧).IsGE (-n) := TStructure.t.isGE_of_iso e.symm (-n)
    rw [TStructure.t.zero f 0 (-n) (by lia), TStructure.t.zero g 0 (-n) (by lia)]

/-- In `DerivedCategory C`, every morphism `X[0] ⟶ Y[0]⟦n⟧` vanishes when `n < 0`. -/
theorem hom_singleFunctor_shift_eq_zero_of_neg {X Y : C} {n : ℤ} (hn : n < 0)
    (f : (singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧) : f = 0 :=
  (subsingleton_hom_singleFunctor_shift_of_neg X Y hn).elim f 0

/-- `(singleFunctor C 0).obj T` is presilting in `DerivedCategory C` iff `IsSelfOrthogonal T`. -/
theorem isPresilting_singleFunctor_obj_iff {T : C} :
    IsPresilting ((singleFunctor C 0).obj T) ↔ IsSelfOrthogonal T := by
  let _ : HasExt.{w} C := hasExt_of_hasDerivedCategory C
  rw [isPresilting_iff, isSelfOrthogonal_iff.{w}]
  refine ⟨fun h k e ↦ Ext.homAddEquiv.injective ?_, fun h n hn f ↦ ?_⟩
  · rw [map_zero]; exact h (k + 1 : ℕ) (by positivity) (Ext.homAddEquiv e)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by lia⟩
    obtain ⟨e, rfl⟩ := Ext.homAddEquiv.surjective (f : ShiftedHom _ _ ((k + 1 : ℕ) : ℤ))
    rw [h k e, map_zero]

/-- On `(singleFunctor C 0).obj T`, `IsPretilting` and `IsPresilting` coincide. -/
theorem isPretilting_singleFunctor_obj_iff_isPresilting {T : C} :
    IsPretilting ((singleFunctor C 0).obj T) ↔ IsPresilting ((singleFunctor C 0).obj T) := by
  refine ⟨IsPretilting.isPresilting, fun h ↦ (isPretilting_iff _).mpr fun n hn f ↦ ?_⟩
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · exact hom_singleFunctor_shift_eq_zero_of_neg hneg f
  · exact False.elim (hn rfl)
  · exact (isPresilting_iff _).mp h n hpos f

/-- `(singleFunctor C 0).obj T` is pretilting in `DerivedCategory C` iff `IsSelfOrthogonal T`. -/
theorem isPretilting_singleFunctor_obj_iff {T : C} :
    IsPretilting ((singleFunctor C 0).obj T) ↔ IsSelfOrthogonal T :=
  isPretilting_singleFunctor_obj_iff_isPresilting.trans isPresilting_singleFunctor_obj_iff

end NegativeShiftAndPretilting

section ResolutionDescent

/-- Any triangulated isomorphism-closed property `S` on `DerivedCategory C` pulls back along
`singleFunctor C 0` to a property stable under length-`n` finite resolutions. -/
theorem hasFiniteResolutionOfLength_le_inverseImage_singleFunctor
    (S : ObjectProperty (DerivedCategory C)) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]
    (n : ℕ) :
    (S.inverseImage (singleFunctor C 0)).hasFiniteResolutionOfLength n ≤
      S.inverseImage (singleFunctor C 0) := by
  intro X hX; induction hX with
  | zero _ hX => exact hX
  | succ E _ hE h₂ _ ih =>
    exact S.ext_of_isTriangulatedClosed₃ hE.singleTriangle hE.singleTriangle_distinguished ih h₂

/-- Any triangulated isomorphism-closed property `S` on `DerivedCategory C` pulls back along
`singleFunctor C 0` to a property closed under `hasFiniteResolution`. -/
theorem hasFiniteResolution_le_inverseImage_singleFunctor
    (S : ObjectProperty (DerivedCategory C)) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms] :
    (S.inverseImage (singleFunctor C 0)).hasFiniteResolution ≤
      S.inverseImage (singleFunctor C 0) := by
  intro X hX; obtain ⟨n, hn⟩ := hasFiniteResolution_iff.mp hX
  exact hasFiniteResolutionOfLength_le_inverseImage_singleFunctor S n X hn

/-- Any triangulated isomorphism-closed property `S` on `DerivedCategory C` pulls back along
`singleFunctor C 0` to a property stable under length-`n` finite coresolutions. -/
theorem hasFiniteCoresolutionOfLength_le_inverseImage_singleFunctor
    (S : ObjectProperty (DerivedCategory C)) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]
    (n : ℕ) :
    (S.inverseImage (singleFunctor C 0)).hasFiniteCoresolutionOfLength n ≤
      S.inverseImage (singleFunctor C 0) := by
  intro X hX; induction hX with
  | zero _ hX => exact hX
  | succ E _ hE h₂ _ ih =>
    exact S.ext_of_isTriangulatedClosed₁ hE.singleTriangle hE.singleTriangle_distinguished h₂ ih

/-- Any triangulated isomorphism-closed property `S` on `DerivedCategory C` pulls back along
`singleFunctor C 0` to a property closed under `hasFiniteCoresolution`. -/
theorem hasFiniteCoresolution_le_inverseImage_singleFunctor
    (S : ObjectProperty (DerivedCategory C)) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms] :
    (S.inverseImage (singleFunctor C 0)).hasFiniteCoresolution ≤
      S.inverseImage (singleFunctor C 0) :=
  iSup_le (hasFiniteCoresolutionOfLength_le_inverseImage_singleFunctor S)

/-- If `S` is a thick subcategory of `DerivedCategory C` containing `(singleFunctor C 0).obj T`,
then `TauCeti.additiveClosure T ≤ S.inverseImage (singleFunctor C 0)`. -/
theorem additiveClosure_le_inverseImage_singleFunctor
    (S : ObjectProperty (DerivedCategory C)) [S.IsTriangulated] [S.IsStableUnderRetracts] {T : C}
    (hT : S ((singleFunctor C 0).obj T)) :
    additiveClosure T ≤ S.inverseImage (singleFunctor C 0) :=
  additiveClosure_le_inverseImage_additive (singleFunctor C 0) S hT

/-- Thick descent along finite resolutions of `TauCeti.additiveClosure T` in `DerivedCategory C`. -/
theorem hasFiniteResolution_additiveClosure_le_inverseImage_singleFunctor
    (S : ObjectProperty (DerivedCategory C)) [S.IsTriangulated] [S.IsStableUnderRetracts] {T : C}
    (hT : S ((singleFunctor C 0).obj T)) :
    (additiveClosure T).hasFiniteResolution ≤ S.inverseImage (singleFunctor C 0) :=
  (hasFiniteResolution.monotone (additiveClosure_le_inverseImage_singleFunctor S hT)).trans
    (hasFiniteResolution_le_inverseImage_singleFunctor S)

/-- Thick descent along finite coresolutions of `TauCeti.additiveClosure T` in
`DerivedCategory C`. -/
theorem hasFiniteCoresolution_additiveClosure_le_inverseImage_singleFunctor
    (S : ObjectProperty (DerivedCategory C)) [S.IsTriangulated] [S.IsStableUnderRetracts] {T : C}
    (hT : S ((singleFunctor C 0).obj T)) :
    (additiveClosure T).hasFiniteCoresolution ≤ S.inverseImage (singleFunctor C 0) :=
  (hasFiniteCoresolution.monotone (additiveClosure_le_inverseImage_singleFunctor S hT)).trans
    (hasFiniteCoresolution_le_inverseImage_singleFunctor S)

end ResolutionDescent

end DerivedCategory

namespace TauCeti.DerivedCategory.Bounded

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated CategoryTheory.Abelian CategoryTheory.ObjectProperty ZeroObject

section BoundedTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For any `X Y : C` and negative integer `n < 0`, the morphism type
`Hom_{D^b(C)}(X^b[0], Y^b[0]⟦n⟧)` in `DerivedCategory.Bounded C` is a subsingleton. -/
theorem subsingleton_hom_singleFunctor_shift_of_neg (X Y : C) {n : ℤ} (hn : n < 0) :
    Subsingleton ((singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧) where
  allEq f g := _root_.DerivedCategory.Bounded.ι.map_injective <| by
    rw [← cancel_mono ((_root_.DerivedCategory.Bounded.ι.commShiftIso n).hom.app _)]
    exact (_root_.DerivedCategory.subsingleton_hom_singleFunctor_shift_of_neg X Y hn).elim _ _

/-- In `DerivedCategory.Bounded C`, every morphism `X^b[0] ⟶ Y^b[0]⟦n⟧` vanishes when `n < 0`. -/
theorem hom_singleFunctor_shift_eq_zero_of_neg {X Y : C} {n : ℤ} (hn : n < 0)
    (f : (singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧) : f = 0 :=
  (subsingleton_hom_singleFunctor_shift_of_neg X Y hn).elim f 0

/-- `(singleFunctor C 0).obj T` is presilting in `DerivedCategory.Bounded C` iff
`IsSelfOrthogonal T`. -/
theorem isPresilting_singleFunctor_obj_iff {T : C} :
    IsPresilting ((singleFunctor C 0).obj T) ↔ IsSelfOrthogonal T :=
  (isPresilting_map_iff _root_.DerivedCategory.Bounded.ι _).symm.trans
    _root_.DerivedCategory.isPresilting_singleFunctor_obj_iff

/-- `(singleFunctor C 0).obj T` is pretilting in `DerivedCategory.Bounded C` iff
`IsSelfOrthogonal T`. -/
theorem isPretilting_singleFunctor_obj_iff {T : C} :
    IsPretilting ((singleFunctor C 0).obj T) ↔ IsSelfOrthogonal T :=
  (isPretilting_map_iff _root_.DerivedCategory.Bounded.ι _).symm.trans
    _root_.DerivedCategory.isPretilting_singleFunctor_obj_iff

/-- On `(singleFunctor C 0).obj T` in `DerivedCategory.Bounded C`, `IsPretilting` and `IsPresilting`
coincide. -/
theorem isPretilting_singleFunctor_obj_iff_isPresilting {T : C} :
    IsPretilting ((singleFunctor C 0).obj T) ↔ IsPresilting ((singleFunctor C 0).obj T) :=
  isPretilting_singleFunctor_obj_iff.trans isPresilting_singleFunctor_obj_iff.symm

/-- `singleFunctor C 0` reflects and preserves zero objects. -/
@[simp] theorem isZero_singleFunctor_obj_iff (X : C) :
    IsZero ((singleFunctor C 0).obj X) ↔ IsZero X :=
  ⟨fun hZ ↦ IsZero.of_full_of_faithful_of_isZero (_root_.DerivedCategory.singleFunctor C 0) X
      (_root_.DerivedCategory.Bounded.ι.map_isZero hZ),
    fun hZ ↦ (singleFunctor C 0).map_isZero hZ⟩

/-- Any triangulated isomorphism-closed property `S` on `DerivedCategory.Bounded C` pulls back along
`singleFunctor C 0` to a property stable under length-`n` finite resolutions. -/
theorem hasFiniteResolutionOfLength_le_inverseImage_singleFunctor
    (S : ObjectProperty (_root_.DerivedCategory.Bounded C)) [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] (n : ℕ) :
    (S.inverseImage (singleFunctor C 0)).hasFiniteResolutionOfLength n ≤
      S.inverseImage (singleFunctor C 0) := by
  intro X hX; induction hX with
  | zero _ hX => exact hX
  | succ E _ hE h₂ _ ih =>
    exact S.ext_of_isTriangulatedClosed₃ hE.boundedSingleTriangle
      hE.boundedSingleTriangle_distinguished ih h₂

/-- Any triangulated isomorphism-closed property `S` on `DerivedCategory.Bounded C` pulls back along
`singleFunctor C 0` to a property closed under `hasFiniteResolution`. -/
theorem hasFiniteResolution_le_inverseImage_singleFunctor
    (S : ObjectProperty (_root_.DerivedCategory.Bounded C)) [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] :
    (S.inverseImage (singleFunctor C 0)).hasFiniteResolution ≤
      S.inverseImage (singleFunctor C 0) := by
  intro X hX; obtain ⟨n, hn⟩ := hasFiniteResolution_iff.mp hX
  exact hasFiniteResolutionOfLength_le_inverseImage_singleFunctor S n X hn

/-- Any triangulated isomorphism-closed property `S` on `DerivedCategory.Bounded C` pulls back along
`singleFunctor C 0` to a property stable under length-`n` finite coresolutions. -/
theorem hasFiniteCoresolutionOfLength_le_inverseImage_singleFunctor
    (S : ObjectProperty (_root_.DerivedCategory.Bounded C)) [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] (n : ℕ) :
    (S.inverseImage (singleFunctor C 0)).hasFiniteCoresolutionOfLength n ≤
      S.inverseImage (singleFunctor C 0) := by
  intro X hX; induction hX with
  | zero _ hX => exact hX
  | succ E _ hE h₂ _ ih =>
    exact S.ext_of_isTriangulatedClosed₁ hE.boundedSingleTriangle
      hE.boundedSingleTriangle_distinguished h₂ ih

/-- Any triangulated isomorphism-closed property `S` on `DerivedCategory.Bounded C` pulls back along
`singleFunctor C 0` to a property closed under `hasFiniteCoresolution`. -/
theorem hasFiniteCoresolution_le_inverseImage_singleFunctor
    (S : ObjectProperty (_root_.DerivedCategory.Bounded C)) [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] :
    (S.inverseImage (singleFunctor C 0)).hasFiniteCoresolution ≤
      S.inverseImage (singleFunctor C 0) :=
  iSup_le (hasFiniteCoresolutionOfLength_le_inverseImage_singleFunctor S)

/-- If `S` is a thick subcategory of `DerivedCategory.Bounded C` containing
`(singleFunctor C 0).obj T`, then
`TauCeti.additiveClosure T ≤ S.inverseImage (singleFunctor C 0)`. -/
theorem additiveClosure_le_inverseImage_singleFunctor
    (S : ObjectProperty (_root_.DerivedCategory.Bounded C)) [S.IsTriangulated]
    [S.IsStableUnderRetracts] {T : C} (hT : S ((singleFunctor C 0).obj T)) :
    additiveClosure T ≤ S.inverseImage (singleFunctor C 0) :=
  additiveClosure_le_inverseImage_additive (singleFunctor C 0) S hT

/-- Thick descent along finite resolutions of `TauCeti.additiveClosure T` in
`DerivedCategory.Bounded C`. -/
theorem hasFiniteResolution_additiveClosure_le_inverseImage_singleFunctor
    (S : ObjectProperty (_root_.DerivedCategory.Bounded C)) [S.IsTriangulated]
    [S.IsStableUnderRetracts] {T : C} (hT : S ((singleFunctor C 0).obj T)) :
    (additiveClosure T).hasFiniteResolution ≤ S.inverseImage (singleFunctor C 0) :=
  (hasFiniteResolution.monotone (additiveClosure_le_inverseImage_singleFunctor S hT)).trans
    (hasFiniteResolution_le_inverseImage_singleFunctor S)

/-- Thick descent along finite coresolutions of `TauCeti.additiveClosure T` in
`DerivedCategory.Bounded C`. -/
theorem hasFiniteCoresolution_additiveClosure_le_inverseImage_singleFunctor
    (S : ObjectProperty (_root_.DerivedCategory.Bounded C)) [S.IsTriangulated]
    [S.IsStableUnderRetracts] {T : C} (hT : S ((singleFunctor C 0).obj T)) :
    (additiveClosure T).hasFiniteCoresolution ≤ S.inverseImage (singleFunctor C 0) :=
  (hasFiniteCoresolution.monotone (additiveClosure_le_inverseImage_singleFunctor S hT)).trans
    (hasFiniteCoresolution_le_inverseImage_singleFunctor S)

/-- Every object admitting a finite projective resolution is perfect in degree `0`. -/
theorem perfect_singleFunctor_obj_of_hasFiniteResolution_isProjective {X : C}
    (hX : (isProjective C).hasFiniteResolution X) :
    perfect C ((singleFunctor C 0).obj X) :=
  hasFiniteResolution_le_inverseImage_singleFunctor (perfect C) X
    (hasFiniteResolution.monotone (fun _ hP ↦ perfect_singleFunctor_obj C 0 hP) X hX)

/-- Under `[EnoughProjectives C]`, any `T : C` with `HasProjectiveDimensionLE T d` satisfies
`perfect C ((singleFunctor C 0).obj T)`. -/
theorem perfect_singleFunctor_obj_of_hasProjectiveDimensionLE [EnoughProjectives C] (T : C)
    (d : ℕ) [hpd : HasProjectiveDimensionLE T d] :
    perfect C ((singleFunctor C 0).obj T) :=
  perfect_singleFunctor_obj_of_hasFiniteResolution_isProjective
    (hasFiniteResolutionOfLength.le_hasFiniteResolution T
      (hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE.mpr hpd))

/-- Under `[EnoughProjectives C]`, any `T : C` with `HasProjectiveDimensionLE T d` generates a thick
envelope contained in `perfect C`. -/
theorem triangEnvelope_singleFunctor_obj_le_perfect [EnoughProjectives C] (T : C) (d : ℕ)
    [HasProjectiveDimensionLE T d] :
    (ObjectProperty.singleton ((singleFunctor C 0).obj T)).triangEnvelope ≤ perfect C :=
  (triangEnvelope_le_iff _).mpr fun Y hY ↦ by
    rw [singleton_iff] at hY; subst hY
    exact perfect_singleFunctor_obj_of_hasProjectiveDimensionLE T d

/-- Under `[EnoughProjectives C]`, any partial `d`-tilting object `T` embeds into `perfect C` in
degree `0`. -/
theorem perfect_singleFunctor_obj_of_isPartialTilting [EnoughProjectives C] {T : C} {d : ℕ}
    (hT : IsPartialTilting T d) :
    perfect C ((singleFunctor C 0).obj T) := by
  have := (isPartialTilting_iff.mp hT).1
  exact perfect_singleFunctor_obj_of_hasProjectiveDimensionLE T d

/-- Under `[EnoughProjectives C]`, any partial `d`-tilting object `T` generates a thick envelope
contained in `perfect C`. -/
theorem triangEnvelope_singleFunctor_obj_le_perfect_of_isPartialTilting [EnoughProjectives C]
    {T : C} {d : ℕ} (hT : IsPartialTilting T d) :
    (ObjectProperty.singleton ((singleFunctor C 0).obj T)).triangEnvelope ≤ perfect C := by
  have := (isPartialTilting_iff.mp hT).1
  exact triangEnvelope_singleFunctor_obj_le_perfect T d

/-- Happel's perfect generation inclusion (without `[EnoughProjectives C]`): if every projective
object belongs to `(TauCeti.additiveClosure T).hasFiniteCoresolution`, then
`perfect C ≤ (ObjectProperty.singleton ((singleFunctor C 0).obj T)).triangEnvelope`. -/
theorem perfect_le_triangEnvelope_singleFunctor_obj {T : C}
    (hcores : isProjective C ≤ (additiveClosure T).hasFiniteCoresolution) :
    perfect C ≤ (ObjectProperty.singleton ((singleFunctor C 0).obj T)).triangEnvelope := by
  let S := (ObjectProperty.singleton ((singleFunctor C 0).obj T)).triangEnvelope
  have : (ObjectProperty.singleton ((singleFunctor C 0).obj T)).Nonempty :=
    ⟨_, (singleton_iff _ _).mpr rfl⟩
  have hT : S ((singleFunctor C 0).obj T) :=
    (ObjectProperty.singleton _).le_triangEnvelope _ ((singleton_iff _ _).mpr rfl)
  rw [perfect_eq, triangEnvelope_le_iff]
  intro Y hY
  obtain ⟨P, hP, ⟨e⟩⟩ := (projectiveSingle_iff C Y).mp hY
  exact S.prop_of_iso e.symm
    (hasFiniteCoresolution_additiveClosure_le_inverseImage_singleFunctor S hT P (hcores P hP))

/-- Happel's perfect comparison equality: under `[EnoughProjectives C]`, if `IsTiltingObject T d`,
then `(ObjectProperty.singleton ((singleFunctor C 0).obj T)).triangEnvelope = perfect C`. -/
theorem triangEnvelope_singleFunctor_obj_eq_perfect [EnoughProjectives C] {T : C} {d : ℕ}
    (hT : IsTiltingObject T d) :
    (ObjectProperty.singleton ((singleFunctor C 0).obj T)).triangEnvelope = perfect C := by
  obtain ⟨hpart, hcores⟩ := isTiltingObject_iff.mp hT
  exact le_antisymm (triangEnvelope_singleFunctor_obj_le_perfect_of_isPartialTilting hpart)
    (perfect_le_triangEnvelope_singleFunctor_obj
      (hcores.trans hasFiniteCoresolutionOfLength.le_hasFiniteCoresolution))

/-- A partial `d`-tilting object `T` placed in degree `0` as an object of the triangulated full
subcategory `(perfect C).FullSubcategory`. -/
@[expose] noncomputable def perfectSingleObj [EnoughProjectives C] {T : C} {d : ℕ}
    (hT : IsPartialTilting T d) : (perfect C).FullSubcategory :=
  ⟨(singleFunctor C 0).obj T, perfect_singleFunctor_obj_of_isPartialTilting hT⟩

/-- Definitional equation for `perfectSingleObj`. -/
lemma perfectSingleObj_def [EnoughProjectives C] {T : C} {d : ℕ} (hT : IsPartialTilting T d) :
    perfectSingleObj hT =
      ⟨(singleFunctor C 0).obj T, perfect_singleFunctor_obj_of_isPartialTilting hT⟩ := rfl

/-- The underlying bounded derived object of `perfectSingleObj hT` is
`(singleFunctor C 0).obj T`. -/
@[simp, grind =] lemma perfectSingleObj_obj [EnoughProjectives C] {T : C} {d : ℕ}
    (hT : IsPartialTilting T d) :
    (perfectSingleObj hT).obj = (singleFunctor C 0).obj T := rfl

/-- Happel's perfect tilting theorem: under `[EnoughProjectives C]`, if `IsTiltingObject T d`, then
`perfectSingleObj` is a tilting object of `(perfect C).FullSubcategory`. -/
theorem isTilting_perfectSingleObj [EnoughProjectives C] {T : C} {d : ℕ}
    (hT : IsTiltingObject T d) :
    IsTilting (perfectSingleObj (isTiltingObject_iff.mp hT).1) := by
  rw [isTilting_fullSubcategory_iff]
  refine ⟨isPretilting_singleFunctor_obj_iff.mpr
    (isPartialTilting_iff.mp (isTiltingObject_iff.mp hT).1).2, ?_⟩
  exact (triangEnvelope_singleFunctor_obj_eq_perfect hT).ge

/-- Corollary: under `[EnoughProjectives C]`, if `IsTiltingObject T d`, then `perfectSingleObj` is
also a silting object of `(perfect C).FullSubcategory`. -/
theorem isSilting_perfectSingleObj [EnoughProjectives C] {T : C} {d : ℕ}
    (hT : IsTiltingObject T d) :
    IsSilting (perfectSingleObj (isTiltingObject_iff.mp hT).1) :=
  (isTilting_perfectSingleObj hT).isSilting

/-- If every object of `C` admits a finite projective resolution, then `perfect C = ⊤` (every
bounded derived object is perfect, with no uniform global dimension bound required). -/
theorem perfect_eq_top_of_hasFiniteResolution_isProjective
    (hres : ∀ X : C, (isProjective C).hasFiniteResolution X) :
    perfect C = ⊤ := by
  rw [eq_top_iff]; intro Y _
  obtain ⟨K, hK⟩ := HomotopyCategory.Bounded.quotient_obj_surjective ((Qh C).objPreimage Y)
  have hQhK : perfect C ((Qh C).obj ((HomotopyCategory.Bounded.quotient C).obj K)) :=
    HomotopyCategory.Bounded.prop_quotient_obj ((perfect C).inverseImage (Qh C)) K fun m ↦
      (perfect C).prop_of_iso ((singleFunctorCompQhIso C 0).app (K.obj.X m)).symm
        (perfect_singleFunctor_obj_of_hasFiniteResolution_isProjective (hres (K.obj.X m)))
  rw [hK] at hQhK
  exact (perfect C).prop_of_iso ((Qh C).objObjPreimageIso Y) hQhK

/-- Under `[EnoughProjectives C]`, if every object `X : C` has finite projective dimension
(`∀ X, ∃ m, HasProjectiveDimensionLE X m`), then `perfect C = ⊤`. -/
theorem perfect_eq_top_of_forall_exists_hasProjectiveDimensionLE [EnoughProjectives C]
    (hpd : ∀ X : C, ∃ m : ℕ, HasProjectiveDimensionLE X m) :
    perfect C = ⊤ :=
  perfect_eq_top_of_hasFiniteResolution_isProjective fun X ↦ by
    obtain ⟨m, hm⟩ := hpd X
    exact hasFiniteResolutionOfLength.le_hasFiniteResolution X
      (hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE.mpr hm)

/-- Under `[EnoughProjectives C]` and uniform global dimension `≤ m`, `perfect C = ⊤`. -/
theorem perfect_eq_top_of_hasProjectiveDimensionLE [EnoughProjectives C] (m : ℕ)
    (hpd : ∀ X : C, HasProjectiveDimensionLE X m) :
    perfect C = ⊤ :=
  perfect_eq_top_of_forall_exists_hasProjectiveDimensionLE fun X ↦ ⟨m, hpd X⟩

/-- Global bounded derived tilting theorem: if every object of `C` admits a finite projective
resolution and `IsTiltingObject T d`, then `(singleFunctor C 0).obj T` is a tilting object of
`DerivedCategory.Bounded C`. -/
theorem isTilting_singleFunctor_obj_of_hasFiniteResolution_isProjective
    (hres : ∀ X : C, (isProjective C).hasFiniteResolution X) {T : C} {d : ℕ}
    (hT : IsTiltingObject T d) :
    IsTilting ((singleFunctor C 0).obj T) := by
  obtain ⟨hpart, hcores⟩ := isTiltingObject_iff.mp hT
  rw [isTilting_iff, isClassicalTriangulatedGenerator_iff, eq_top_iff,
    ← perfect_eq_top_of_hasFiniteResolution_isProjective hres]
  exact ⟨isPretilting_singleFunctor_obj_iff.mpr (isPartialTilting_iff.mp hpart).2,
    perfect_le_triangEnvelope_singleFunctor_obj
      (hcores.trans hasFiniteCoresolutionOfLength.le_hasFiniteCoresolution)⟩

/-- Under finite projective resolutions, `(singleFunctor C 0).obj T` is also silting in
`DerivedCategory.Bounded C` for any `d`-tilting object `T`. -/
theorem isSilting_singleFunctor_obj_of_hasFiniteResolution_isProjective
    (hres : ∀ X : C, (isProjective C).hasFiniteResolution X) {T : C} {d : ℕ}
    (hT : IsTiltingObject T d) :
    IsSilting ((singleFunctor C 0).obj T) :=
  (isTilting_singleFunctor_obj_of_hasFiniteResolution_isProjective hres hT).isSilting

/-- Under `[EnoughProjectives C]` and objectwise finite projective dimension, any `d`-tilting object
`T` embeds as a tilting object of `DerivedCategory.Bounded C`. -/
theorem isTilting_singleFunctor_obj_of_forall_exists_hasProjectiveDimensionLE
    [EnoughProjectives C] (hpd : ∀ X : C, ∃ m : ℕ, HasProjectiveDimensionLE X m) {T : C} {d : ℕ}
    (hT : IsTiltingObject T d) :
    IsTilting ((singleFunctor C 0).obj T) :=
  isTilting_singleFunctor_obj_of_hasFiniteResolution_isProjective (fun X ↦ by
    obtain ⟨m, hm⟩ := hpd X
    exact hasFiniteResolutionOfLength.le_hasFiniteResolution X
      (hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE.mpr hm)) hT

/-- Under `[EnoughProjectives C]` and uniform global dimension `≤ m`, any `d`-tilting object `T`
embeds as a tilting object of `DerivedCategory.Bounded C`. -/
theorem isTilting_singleFunctor_obj_of_hasProjectiveDimensionLE
    [EnoughProjectives C] (m : ℕ) (hpd : ∀ X : C, HasProjectiveDimensionLE X m) {T : C} {d : ℕ}
    (hT : IsTiltingObject T d) :
    IsTilting ((singleFunctor C 0).obj T) :=
  isTilting_singleFunctor_obj_of_forall_exists_hasProjectiveDimensionLE (fun X ↦ ⟨m, hpd X⟩) hT

end BoundedTheory

end TauCeti.DerivedCategory.Bounded

namespace DerivedCategory

open CategoryTheory CategoryTheory.Triangulated CategoryTheory.Abelian

/-- Equivalence of self-orthogonality of `T : C` with presilting and pretilting of `T[0]` in
`DerivedCategory C` and `DerivedCategory.Bounded C`. -/
theorem isSelfOrthogonal_tfae {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (T : C) :
    List.TFAE
      [IsSelfOrthogonal T,
        IsPresilting ((singleFunctor C 0).obj T),
        IsPretilting ((singleFunctor C 0).obj T),
        IsPresilting ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj T),
        IsPretilting ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj T)] := by
  tfae_have 1 ↔ 2 := isPresilting_singleFunctor_obj_iff.symm
  tfae_have 3 ↔ 1 := isPretilting_singleFunctor_obj_iff
  tfae_have 4 ↔ 1 := TauCeti.DerivedCategory.Bounded.isPresilting_singleFunctor_obj_iff
  tfae_have 5 ↔ 1 := TauCeti.DerivedCategory.Bounded.isPretilting_singleFunctor_obj_iff
  tfae_finish

end DerivedCategory

namespace CategoryTheory.Abelian

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty TauCeti

section GrothendieckGroups

/-- When every object of an abelian category `C` admits a finite projective resolution, the
projective objects form a resolving subcategory of `TauCeti.ExactStructure.abelian C`. -/
theorem isResolving_abelian_isProjective {C : Type u} [Category.{v} C] [Abelian C]
    (hres : ∀ X : C, (isProjective C).hasFiniteResolution X) :
    (ExactStructure.abelian C).IsResolving (ExactStructure.abelian C).isProjective := by
  refine ExactStructure.isResolving_isProjective (ExactStructure.abelian C) fun X ↦ ?_
  have heq : (ExactStructure.abelian C).isProjective = isProjective C := by
    ext Q; exact ExactStructure.abelian_isProjective_iff Q
  rw [heq, ExactStructure.abelian_admitsFiniteResolution]
  exact hres X

/-- Weibel's projective resolution isomorphism $K_0(\mathrm{Proj}(\mathcal{C})) \simeq
K_0(\mathcal{C})$ for an essentially small abelian category `C` in which every object admits a
finite projective resolution. -/
@[expose] noncomputable def projectiveResolutionAbelianK0Equiv {C : Type u} [Category.{v} C]
    [Abelian C] [EssentiallySmall.{w} C]
    (hres : ∀ X : C, (isProjective C).hasFiniteResolution X) :
    let _ := isResolving_abelian_isProjective hres
    ExactK0 ((ExactStructure.abelian C).resolvingSubcategory
      (ExactStructure.abelian C).isProjective) ≃+ AbelianK0 C :=
  let _ := isResolving_abelian_isProjective hres
  (ExactStructure.IsResolving.resolutionEquiv (ExactStructure.abelian C)
    (ExactStructure.abelian C).isProjective).trans (AbelianK0.toExactK0 C).symm

/-- `projectiveResolutionAbelianK0Equiv hres` sends the class of a projective object `P` to
`AbelianK0.of P.obj`. -/
@[simp] theorem projectiveResolutionAbelianK0Equiv_of {C : Type u} [Category.{v} C] [Abelian C]
    [EssentiallySmall.{w} C] (hres : ∀ X : C, (isProjective C).hasFiniteResolution X)
    (P : (ExactStructure.abelian C).isProjective.FullSubcategory) :
    projectiveResolutionAbelianK0Equiv hres (ExactK0.of P) = AbelianK0.of P.obj := by
  let _ := isResolving_abelian_isProjective hres
  simp [projectiveResolutionAbelianK0Equiv]

/-- Any equivalence `C ≌ D` between essentially small abelian categories induces an additive
isomorphism `AbelianK0 C ≃+ AbelianK0 D` (additivity is automatic in abelian categories). -/
@[expose] noncomputable def abelianK0EquivOfEquivalence
    {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [EssentiallySmall.{w'} D] (e : C ≌ D) :
    AbelianK0 C ≃+ AbelianK0 D :=
  let _ := e.functor.additive_of_preserves_binary_products
  AbelianK0.mapEquiv e

/-- `abelianK0EquivOfEquivalence e` sends `AbelianK0.of X` to `AbelianK0.of (e.functor.obj X)`. -/
@[simp] theorem abelianK0EquivOfEquivalence_of
    {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [EssentiallySmall.{w'} D] (e : C ≌ D) (X : C) :
    abelianK0EquivOfEquivalence e (AbelianK0.of X) = AbelianK0.of (e.functor.obj X) := by
  let _ := e.functor.additive_of_preserves_binary_products
  exact AbelianK0.mapEquiv_of e X

/-- `(abelianK0EquivOfEquivalence e).symm` sends `AbelianK0.of Y` to
`AbelianK0.of (e.inverse.obj Y)`. -/
@[simp] theorem abelianK0EquivOfEquivalence_symm_of
    {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [EssentiallySmall.{w'} D] (e : C ≌ D) (Y : D) :
    (abelianK0EquivOfEquivalence e).symm (AbelianK0.of Y) = AbelianK0.of (e.inverse.obj Y) := by
  let _ := e.functor.additive_of_preserves_binary_products
  exact AbelianK0.mapEquiv_symm_of e Y

/-- Any triangulated equivalence `DerivedCategory.Bounded C ≌ DerivedCategory.Bounded D` induces an
isomorphism `AbelianK0 C ≃+ AbelianK0 D` between the abelian Grothendieck groups. -/
@[expose] noncomputable def abelianK0EquivOfBoundedDerivedEquiv
    {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C] [HasDerivedCategory.{v} C]
    [EssentiallySmall.{w₁''} (DerivedCategory.Bounded C)]
    {D : Type u'} [Category.{v'} D] [Abelian D] [EssentiallySmall.{w'} D]
    [HasDerivedCategory.{v'} D] [EssentiallySmall.{w₂''} (DerivedCategory.Bounded D)]
    (E : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded D)
    [E.functor.CommShift ℤ] [E.functor.IsTriangulated] :
    AbelianK0 C ≃+ AbelianK0 D :=
  (AbelianK0.boundedDerivedK0Equiv C).trans
    ((TriangulatedK0.mapEquiv E).trans (AbelianK0.boundedDerivedK0Equiv D).symm)

/-- Under `AbelianK0.boundedDerivedK0Equiv D`, the image of `AbelianK0.of X` under
`abelianK0EquivOfBoundedDerivedEquiv E` is the class of `E.functor.obj (X[0])`. -/
@[simp] theorem abelianK0EquivOfBoundedDerivedEquiv_of_singleFunctor
    {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C] [HasDerivedCategory.{v} C]
    [EssentiallySmall.{w₁''} (DerivedCategory.Bounded C)]
    {D : Type u'} [Category.{v'} D] [Abelian D] [EssentiallySmall.{w'} D]
    [HasDerivedCategory.{v'} D] [EssentiallySmall.{w₂''} (DerivedCategory.Bounded D)]
    (E : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded D)
    [E.functor.CommShift ℤ] [E.functor.IsTriangulated] (X : C) :
    AbelianK0.boundedDerivedK0Equiv D
        (abelianK0EquivOfBoundedDerivedEquiv E (AbelianK0.of X)) =
      TriangulatedK0.of
        (E.functor.obj ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj X)) := by
  simp [abelianK0EquivOfBoundedDerivedEquiv]

end GrothendieckGroups

end CategoryTheory.Abelian

namespace TauCeti.DerivedCategory.Bounded

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated CategoryTheory.Abelian CategoryTheory.ObjectProperty
  TauCeti ZeroObject Quiver.Kronecker

section BoundedDerivedWitnesses

/-- Over any field `k`, `(FGModuleCat.of k k)[0]` is nonzero in
`DerivedCategory.Bounded (FGModuleCat.{u} k)`. -/
theorem not_isZero_singleFunctor_fgModuleCat_self {k : Type u} [Field k]
    [HasDerivedCategory.{w} (FGModuleCat.{u} k)] :
    ¬ IsZero ((singleFunctor (FGModuleCat.{u} k) 0).obj (FGModuleCat.of k k)) := by
  rw [isZero_singleFunctor_obj_iff]
  intro hZ
  have hsub : Subsingleton (FGModuleCat.of k k : Type u) :=
    ModuleCat.subsingleton_of_isZero
      ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_isZero hZ)
  exact one_ne_zero (hsub.elim (1 : k) (0 : k))

/-- Over any field `k`, `DerivedCategory.Bounded (FGModuleCat.{u} k)` is `[Nontrivial]`. -/
theorem nontrivial_fgModuleCat {k : Type u} [Field k]
    [HasDerivedCategory.{w} (FGModuleCat.{u} k)] :
    Nontrivial (_root_.DerivedCategory.Bounded (FGModuleCat.{u} k)) :=
  ⟨⟨0, (singleFunctor (FGModuleCat.{u} k) 0).obj (FGModuleCat.of k k),
    fun h ↦ not_isZero_singleFunctor_fgModuleCat_self (h ▸ isZero_zero _)⟩⟩

/-- Over any field `k`, `(FGModuleCat.of k k)[0]` is a tilting object of
`DerivedCategory.Bounded (FGModuleCat.{u} k)`. -/
theorem isTilting_singleFunctor_fgModuleCat_self {k : Type u} [Field k]
    [HasDerivedCategory.{w} (FGModuleCat.{u} k)] :
    IsTilting ((singleFunctor (FGModuleCat.{u} k) 0).obj (FGModuleCat.of k k)) :=
  isTilting_singleFunctor_obj_of_hasFiniteResolution_isProjective
    (fun X ↦ hasFiniteResolution.le X (FGModuleCat.projective k X))
    isTiltingObject_fgModuleCat_self

/-- Over any field `k`, `0` is not a tilting object of
`DerivedCategory.Bounded (FGModuleCat.{u} k)`. -/
theorem not_isTilting_zero_fgModuleCat {k : Type u} [Field k]
    [HasDerivedCategory.{w} (FGModuleCat.{u} k)] :
    ¬ IsTilting (0 : _root_.DerivedCategory.Bounded (FGModuleCat.{u} k)) :=
  fun h ↦ not_isSilting_zero_of_not_isZero not_isZero_singleFunctor_fgModuleCat_self h.isSilting

/-- On the oriented $A_2$ quiver over a field `k`, the Auslander--Platzeck--Reiten object
`(kroneckerAPRTilting k)[0]` is pretilting in
`DerivedCategory.Bounded (QuiverRep k (Quiver.Kronecker Unit))`. -/
theorem isPretilting_singleFunctor_kroneckerAPRTilting (k : Type) [Field k]
    [HasDerivedCategory.{w} (QuiverRep k (Quiver.Kronecker Unit))] :
    IsPretilting ((singleFunctor (QuiverRep k (Quiver.Kronecker Unit)) 0).obj
      (kroneckerAPRTilting k)) :=
  isPretilting_singleFunctor_obj_iff.mpr
    (isPartialTilting_iff.mp (isPartialTilting_kroneckerAPRTilting k)).2

/-- On the oriented $A_2$ quiver over a field `k`, $(S_1 \oplus S_2)[0]$ is not presilting in
`DerivedCategory.Bounded (QuiverRep k (Quiver.Kronecker Unit))`. -/
theorem not_isPresilting_singleFunctor_simpleRep_biprod_kronecker (k : Type) [Field k]
    [HasDerivedCategory.{w} (QuiverRep k (Quiver.Kronecker Unit))] :
    ¬ IsPresilting ((singleFunctor (QuiverRep k (Quiver.Kronecker Unit)) 0).obj
      (simpleRep k (Quiver.Kronecker Unit) src ⊞ simpleRep k (Quiver.Kronecker Unit) tgt)) :=
  mt isPresilting_singleFunctor_obj_iff.mp (not_isSelfOrthogonal_simpleRep_biprod_kronecker k)

/-- Explicit `[Nontrivial]` bounded derived category witness (`D^b(FGModuleCat ℚ)`) admitting both a
tilting single-complex object and a non-tilting object. -/
theorem exists_nontrivial_boundedDerived_isTilting :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (hD : HasDerivedCategory.{1} C)
      (_ : @Nontrivial (_root_.DerivedCategory.Bounded C))
      (T X : @_root_.DerivedCategory.Bounded C _ _ hD),
      @IsTilting _ _ _ _ _ _ _ T ∧ ¬ @IsTilting _ _ _ _ _ _ _ X := by
  let hD : HasDerivedCategory.{1} (FGModuleCat.{0} ℚ) := HasDerivedCategory.standard _
  exact ⟨FGModuleCat.{0} ℚ, inferInstance, inferInstance, hD, nontrivial_fgModuleCat,
    (singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ), 0,
    isTilting_singleFunctor_fgModuleCat_self, not_isTilting_zero_fgModuleCat⟩

end BoundedDerivedWitnesses

end TauCeti.DerivedCategory.Bounded
