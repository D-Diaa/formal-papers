/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.DerivedFourierMukai.DerivedCohPerf
public import PaperLib.AlgebraicGeometry.DerivedCategory.DGHochschildHKR
public import PaperLib.AlgebraicGeometry.DerivedFourierMukai.BridgelandManifold
public import PaperLib.CategoryTheory.Triangulated.Spherical
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.CategoryTheory.Shift.CommShift

/-!
# Categorical Hochschild Functoriality, Mukai Pairings, and Stability-Space Actions

Cross-module bridge integrating bounded coherent derived categories and spherical structures
(`DerivedCohPerf`, `Spherical`) with pretriangulated differential graded enhancements, categorical
Hochschild invariants, HKR decompositions, the Căldăraru--Mukai pairing, numerical Grothendieck
groups, and Bridgeland stability manifolds (`DGHochschildHKR`, `BridgelandManifold`).

## Main definitions

* `PaperLib.AlgebraicGeometry.hodgeMukaiPairingLinearEquiv` and
  `PaperLib.AlgebraicGeometry.hodgeMukaiAdjointEquiv`: upgrade of the Căldăraru--Mukai Hodge
  pairing to a `K`-linear equivalence under perfect Serre duality and its contragredient adjoint
  equivalence.
* `PaperLib.CategoryTheory.Triangulated.numericalGrothendieckEquivOfEquivalence`: functorial
  isomorphism on `NumericalGrothendieckGroup` induced by a pairing-preserving triangulated
  equivalence.
* `PaperLib.CategoryTheory.Triangulated.Slicing.mapEquivOfEquivalence`,
  `PaperLib.CategoryTheory.Triangulated.BridgelandStabilitySpace.mapOfEquivalence`,
  `PaperLib.CategoryTheory.Triangulated.BridgelandStabilitySpace.homeomorphOfEquivalence`,
  `PaperLib.CategoryTheory.Triangulated.BridgelandStabilitySpace.autoequivHomeomorph`, and
  `PaperLib.CategoryTheory.Triangulated.BridgelandStabilitySpace.isometryEquivOfEquivalence`:
  pushforward of Bridgeland slicings and stability conditions along triangulated equivalences and
  exact autoequivalences.
* `PaperLib.CategoryTheory.Triangulated.k0SphericalTwistEquiv` and
  `PaperLib.CategoryTheory.Triangulated.numericalSphericalTwistEquiv`: unified `d`-Calabi--Yau
  spherical twist automorphisms on `TriangulatedK0` and `NumericalGrothendieckGroup`.

## Main results

* `PaperLib.CategoryTheory.Triangulated.categoricalHochschildEquivOfEquivalence_one` and
  `PaperLib.CategoryTheory.Triangulated.categoricalHochschildEquivOfEquivalence_cup`: unit and
  Yoneda cup preservation for
  `PaperLib.CategoryTheory.Triangulated.categoricalHochschildEquivOfEquivalence`.
* `PaperLib.AlgebraicGeometry.areDerivedEquivOver_iff_boundedDerivedCohEquiv` and
  `PaperLib.AlgebraicGeometry.schemeHasCoherentDGEnhancement_iff_of_boundedDerivedCohEquiv`:
  characterization of `AreDerivedEquivOver` via `X.BoundedDerivedCoh ≌ Y.BoundedDerivedCoh` and
  transport of coherent pretriangulated dg-enhancements under standard Lean axioms.
* `PaperLib.AlgebraicGeometry.hodgeMukaiPairing_adjointEquiv`,
  `PaperLib.AlgebraicGeometry.mukaiEulerPairing_mukaiExpTwist`, and
  `PaperLib.AlgebraicGeometry.mukaiEulerPairing_sphericalMukaiReflection`: contragredient
  intertwining and invariance of `mukaiEulerPairing` under exponential twists and spherical
  reflections.
* `PaperLib.CategoryTheory.homEulerPairing_equiv`,
  `PaperLib.CategoryTheory.Triangulated.Slicing.edist_mapEquivOfEquivalence`, and
  `PaperLib.CategoryTheory.Triangulated.BridgelandStabilitySpace.homeomorphOfEquivalence_smul`:
  Euler-pairing invariance, isometric slicing pushforward, `UniversalCoverGL2Pos`-equivariance,
  and wall/chamber preimage compatibility on `BridgelandStabilitySpace`.
* `PaperLib.CategoryTheory.Triangulated.k0SphericalTwistEquiv_preserve_pairing`,
  `PaperLib.CategoryTheory.Triangulated.not_exists_spherical_twist_k0_formula_dim_zero_rat`, and
  `PaperLib.CategoryTheory.Triangulated.nontrivial_categoricalHochschild_zero_boundedDerivedRat`:
  pairing invariance of `k0SphericalTwistEquiv`, unconditional `d = 0` sharpness counterexample on
  `ℚ[0] ∈ D^b(FGMod_ℚ)`, and nontriviality of degree-`0` categorical Hochschild cohomology under
  standard Lean axioms.

## References

* Bondal--Kapranov (1990/1991), *Enhanced triangulated categories*, Mat. Sb. 181, no. 5, 669--683
  (English transl. Math. USSR-Sb. 70, no. 1, 93--107).
* Seidel--Thomas (2001), *Braid group actions on derived categories of coherent sheaves*, Duke
  Math. J. 108, no. 1, 37--108.
* Căldăraru (2005), *The Mukai pairing, II: the Hochschild--Kostant--Rosenberg isomorphism*,
  Adv. Math. 194, no. 1, 34--66.
* Huybrechts (2006), *Fourier--Mukai Transforms in Algebraic Geometry*, Oxford Univ. Press,
  Ch. 5--6 and §8.1.
* Bridgeland (2007), *Stability conditions on triangulated categories*, Ann. of Math. (2) 166,
  no. 2, 317--345, §8.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated AlgebraicGeometry
open PaperLib PaperLib.CategoryTheory.Triangulated PaperLib.AlgebraicGeometry
open scoped NNReal ENNReal MonoidalCategory

/-! ### 1. Graded Categorical Hochschild Algebra Functoriality & Bounded Coherent Equivalence -/

namespace PaperLib.CategoryTheory.Triangulated

section CategoricalHochschildFunctoriality

universe vR v v' u u'

/-- Componentwise evaluation of `categoricalHochschildEquivOfEquivalence` at an object `Y : T₂`. -/
@[simp, grind =]
theorem categoricalHochschildEquivOfEquivalence_app (R : Type vR) [CommRing R]
    {T₁ : Type u} [Category.{v} T₁] [Preadditive T₁] [Linear R T₁] [HasShift T₁ ℤ]
    {T₂ : Type u'} [Category.{v'} T₂] [Preadditive T₂] [Linear R T₂] [HasShift T₂ ℤ]
    (e : T₁ ≌ T₂) [e.functor.Additive] [CategoryTheory.Functor.Linear R e.functor]
    [e.functor.CommShift ℤ] (n : ℤ) (α : CategoricalHochschildCohomology T₁ n) (Y : T₂) :
    (categoricalHochschildEquivOfEquivalence R e n α).app Y =
      e.counitIso.inv.app Y ≫ e.functor.map (α.app (e.inverse.obj Y)) ≫
        (e.functor.commShiftIso n).hom.app (e.inverse.obj Y) ≫
        (e.counitIso.hom.app Y)⟦n⟧' := by
  change e.counitIso.inv.app Y ≫ (e.functor.map (α.app (e.inverse.obj Y)) ≫
    (e.functor.commShiftIso n).hom.app (e.inverse.obj Y)) ≫ (e.counitIso.hom.app Y)⟦n⟧' = _
  simp only [Category.assoc]

/-- On `Equivalence.refl`, `categoricalHochschildEquivOfEquivalence` is `LinearEquiv.refl`. -/
theorem categoricalHochschildEquivOfEquivalence_refl (R : Type vR) [CommRing R]
    (T : Type u) [Category.{v} T] [Preadditive T] [Linear R T] [HasShift T ℤ] (n : ℤ) :
    let _ : (CategoryTheory.Equivalence.refl (C := T)).functor.Additive :=
      inferInstanceAs (CategoryTheory.Functor.Additive (𝟭 T))
    let _ : (CategoryTheory.Equivalence.refl (C := T)).functor.CommShift ℤ := Functor.CommShift.id T
    let _ : CategoryTheory.Functor.Linear R
      (CategoryTheory.Equivalence.refl (C := T)).functor := ⟨fun _ _ ↦ rfl⟩
    categoricalHochschildEquivOfEquivalence R (CategoryTheory.Equivalence.refl (C := T)) n =
      LinearEquiv.refl R (CategoricalHochschildCohomology T n) := by
  let _ : (CategoryTheory.Equivalence.refl (C := T)).functor.Additive :=
    inferInstanceAs (CategoryTheory.Functor.Additive (𝟭 T))
  let _ : (CategoryTheory.Equivalence.refl (C := T)).functor.CommShift ℤ := Functor.CommShift.id T
  let _ : CategoryTheory.Functor.Linear R
    (CategoryTheory.Equivalence.refl (C := T)).functor := ⟨fun _ _ ↦ rfl⟩
  ext α X
  rw [categoricalHochschildEquivOfEquivalence_app, LinearEquiv.refl_apply]
  dsimp only [Equivalence.refl_counitIso, Equivalence.refl_functor, Equivalence.refl_inverse,
    Iso.refl_inv, Iso.refl_hom, NatTrans.id_app, Functor.comp_obj, Functor.id_obj, Functor.id_map]
  rw [Functor.commShiftIso_id_hom_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.id_comp, Category.comp_id]

/-- `categoricalHochschildEquivOfEquivalence` preserves the unit `categoricalHochschildOne`. -/
@[simp, grind =]
theorem categoricalHochschildEquivOfEquivalence_one (R : Type vR) [CommRing R]
    {T₁ : Type u} [Category.{v} T₁] [Preadditive T₁] [Linear R T₁] [HasShift T₁ ℤ]
    {T₂ : Type u'} [Category.{v'} T₂] [Preadditive T₂] [Linear R T₂] [HasShift T₂ ℤ]
    (e : T₁ ≌ T₂) [e.functor.Additive] [CategoryTheory.Functor.Linear R e.functor]
    [e.functor.CommShift ℤ] :
    categoricalHochschildEquivOfEquivalence R e 0 (categoricalHochschildOne T₁) =
      categoricalHochschildOne T₂ := by
  ext Y
  rw [categoricalHochschildEquivOfEquivalence_app, categoricalHochschildOne_app,
    categoricalHochschildOne_app, e.functor.commShiftIso_zero ℤ,
    Functor.CommShift.isoZero_hom_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  rw [e.functor.map_id, Category.id_comp]
  have hnat := (shiftFunctorZero T₂ ℤ).inv.naturality (e.counitIso.hom.app Y)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hnat
  rw [← hnat, Iso.inv_hom_id_app_assoc]

/-- **Multiplicativity of `categoricalHochschildEquivOfEquivalence`**: any `R`-linear
shift-commuting categorical equivalence `e : T₁ ≌ T₂` intertwines `categoricalHochschildCup` in
all degrees `p, q : ℤ`. -/
theorem categoricalHochschildEquivOfEquivalence_cup (R : Type vR) [CommRing R]
    {T₁ : Type u} [Category.{v} T₁] [Preadditive T₁] [Linear R T₁] [HasShift T₁ ℤ]
    {T₂ : Type u'} [Category.{v'} T₂] [Preadditive T₂] [Linear R T₂] [HasShift T₂ ℤ]
    (e : T₁ ≌ T₂) [e.functor.Additive] [CategoryTheory.Functor.Linear R e.functor]
    [e.functor.CommShift ℤ] {p q : ℤ}
    (α : CategoricalHochschildCohomology T₁ p) (β : CategoricalHochschildCohomology T₁ q) :
    categoricalHochschildEquivOfEquivalence R e (p + q) (categoricalHochschildCup α β) =
      categoricalHochschildCup (categoricalHochschildEquivOfEquivalence R e p α)
        (categoricalHochschildEquivOfEquivalence R e q β) := by
  ext Y
  rw [categoricalHochschildEquivOfEquivalence_app, categoricalHochschildCup_app,
    categoricalHochschildCup_app, categoricalHochschildEquivOfEquivalence_app,
    categoricalHochschildEquivOfEquivalence_app]
  let X := e.inverse.obj Y
  let εY : e.functor.obj X ⟶ Y := e.counitIso.hom.app Y
  have hadd : (e.functor.commShiftIso (p + q)).hom.app X =
      e.functor.map ((shiftFunctorAdd T₁ p q).hom.app X) ≫
        (e.functor.commShiftIso q).hom.app (X⟦p⟧) ≫ ((e.functor.commShiftIso p).hom.app X)⟦q⟧' ≫
        (shiftFunctorAdd T₂ p q).inv.app (e.functor.obj X) := by
    rw [e.functor.commShiftIso_add p q, Functor.CommShift.isoAdd_hom_app]
  have hcomm_counit : e.counitIso.inv.app (Y⟦p⟧) ≫ e.functor.map (β.app (e.inverse.obj (Y⟦p⟧))) ≫
      (e.functor.commShiftIso q).hom.app (e.inverse.obj (Y⟦p⟧)) ≫
      (e.counitIso.hom.app (Y⟦p⟧))⟦q⟧' =
      (e.counitIso.inv.app Y)⟦p⟧' ≫ (e.functor.commShiftIso p).inv.app X ≫
        e.functor.map (β.app (X⟦p⟧)) ≫ (e.functor.commShiftIso q).hom.app (X⟦p⟧) ≫
        ((e.functor.commShiftIso p).hom.app X)⟦q⟧' ≫ (εY⟦p⟧')⟦q⟧' := by
    let φ : X⟦p⟧ ⟶ e.inverse.obj (Y⟦p⟧) :=
      e.unitIso.hom.app (X⟦p⟧) ≫ e.inverse.map ((e.functor.commShiftIso p).hom.app X ≫ εY⟦p⟧')
    have heφ : e.functor.map φ =
        (e.functor.commShiftIso p).hom.app X ≫ εY⟦p⟧' ≫ e.counitIso.inv.app (Y⟦p⟧) := by
      dsimp only [φ]
      rw [e.functor.map_comp]
      have htri : e.functor.map (e.unitIso.hom.app (X⟦p⟧)) =
          e.counitIso.inv.app (e.functor.obj (X⟦p⟧)) := by
        rw [← Iso.cancel_iso_hom_right _ _ (e.counitIso.app (e.functor.obj (X⟦p⟧)))]
        simp
      rw [htri]
      have hc := e.counitIso.inv.naturality ((e.functor.commShiftIso p).hom.app X ≫ εY⟦p⟧')
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hc
      simpa only [Category.assoc] using hc.symm
    have hβ_nat := β.naturality φ
    have hcs_nat := (e.functor.commShiftIso q).hom.naturality φ
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
      at hβ_nat hcs_nat
    have hmap_β : e.functor.map φ ≫ e.functor.map (β.app (e.inverse.obj (Y⟦p⟧))) ≫
        (e.functor.commShiftIso q).hom.app (e.inverse.obj (Y⟦p⟧)) =
        e.functor.map (β.app (X⟦p⟧)) ≫ (e.functor.commShiftIso q).hom.app (X⟦p⟧) ≫
          (e.functor.map φ)⟦q⟧' := by
      rw [← Category.assoc, ← e.functor.map_comp, hβ_nat, e.functor.map_comp, Category.assoc,
        hcs_nat]
    rw [heφ] at hmap_β
    have h1 : e.counitIso.inv.app (Y⟦p⟧) ≫ e.functor.map (β.app (e.inverse.obj (Y⟦p⟧))) ≫
        (e.functor.commShiftIso q).hom.app (e.inverse.obj (Y⟦p⟧)) =
        (e.counitIso.inv.app Y)⟦p⟧' ≫ (e.functor.commShiftIso p).inv.app X ≫
          e.functor.map (β.app (X⟦p⟧)) ≫ (e.functor.commShiftIso q).hom.app (X⟦p⟧) ≫
          ((e.functor.commShiftIso p).hom.app X ≫ εY⟦p⟧' ≫ e.counitIso.inv.app (Y⟦p⟧))⟦q⟧' := by
      have hinv_ε : (e.counitIso.inv.app Y)⟦p⟧' ≫ εY⟦p⟧' = 𝟙 (Y⟦p⟧) := by
        rw [← Functor.map_comp, Iso.inv_hom_id_app]
        dsimp only [Functor.id_obj]; rw [CategoryTheory.Functor.map_id]
      calc e.counitIso.inv.app (Y⟦p⟧) ≫ e.functor.map (β.app (e.inverse.obj (Y⟦p⟧))) ≫
              (e.functor.commShiftIso q).hom.app (e.inverse.obj (Y⟦p⟧))
          = (e.counitIso.inv.app Y)⟦p⟧' ≫ (e.functor.commShiftIso p).inv.app X ≫
              ((e.functor.commShiftIso p).hom.app X ≫ εY⟦p⟧' ≫ e.counitIso.inv.app (Y⟦p⟧)) ≫
              e.functor.map (β.app (e.inverse.obj (Y⟦p⟧))) ≫
              (e.functor.commShiftIso q).hom.app (e.inverse.obj (Y⟦p⟧)) := by
              simp only [Category.assoc]
              rw [Iso.inv_hom_id_app_assoc, ← Category.assoc ((e.counitIso.inv.app Y)⟦p⟧'),
                hinv_ε]
              dsimp only [Functor.id_obj]; rw [Category.id_comp]
        _ = _ := by simp only [Category.assoc] at hmap_β ⊢; rw [hmap_β]
    have hcancel_q : (e.counitIso.inv.app (Y⟦p⟧))⟦q⟧' ≫ (e.counitIso.hom.app (Y⟦p⟧))⟦q⟧' =
        𝟙 ((Y⟦p⟧)⟦q⟧) := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app]
      dsimp only [Functor.id_obj]; rw [CategoryTheory.Functor.map_id]
    calc e.counitIso.inv.app (Y⟦p⟧) ≫ e.functor.map (β.app (e.inverse.obj (Y⟦p⟧))) ≫
            (e.functor.commShiftIso q).hom.app (e.inverse.obj (Y⟦p⟧)) ≫
            (e.counitIso.hom.app (Y⟦p⟧))⟦q⟧'
        = (e.counitIso.inv.app (Y⟦p⟧) ≫ e.functor.map (β.app (e.inverse.obj (Y⟦p⟧))) ≫
            (e.functor.commShiftIso q).hom.app (e.inverse.obj (Y⟦p⟧))) ≫
            (e.counitIso.hom.app (Y⟦p⟧))⟦q⟧' := by simp only [Category.assoc]
      _ = _ := by
          rw [h1]
          simp only [Functor.map_comp, Category.assoc]
          rw [hcancel_q, Category.comp_id]
  have hε_add := (shiftFunctorAdd T₂ p q).inv.naturality εY
  dsimp only [Functor.comp_obj, Functor.comp_map] at hε_add
  calc e.counitIso.inv.app Y ≫
          e.functor.map (α.app X ≫ β.app (X⟦p⟧) ≫ (shiftFunctorAdd T₁ p q).inv.app X) ≫
          (e.functor.commShiftIso (p + q)).hom.app X ≫ (εY)⟦p + q⟧'
      = e.counitIso.inv.app Y ≫ e.functor.map (α.app X) ≫ e.functor.map (β.app (X⟦p⟧)) ≫
          (e.functor.map ((shiftFunctorAdd T₁ p q).inv.app X) ≫
            e.functor.map ((shiftFunctorAdd T₁ p q).hom.app X)) ≫
          (e.functor.commShiftIso q).hom.app (X⟦p⟧) ≫ ((e.functor.commShiftIso p).hom.app X)⟦q⟧' ≫
          ((shiftFunctorAdd T₂ p q).inv.app (e.functor.obj X) ≫ (εY)⟦p + q⟧') := by
          rw [hadd, e.functor.map_comp, e.functor.map_comp]; simp only [Category.assoc]
    _ = e.counitIso.inv.app Y ≫ e.functor.map (α.app X) ≫ e.functor.map (β.app (X⟦p⟧)) ≫
          (e.functor.commShiftIso q).hom.app (X⟦p⟧) ≫ ((e.functor.commShiftIso p).hom.app X)⟦q⟧' ≫
          (εY⟦p⟧')⟦q⟧' ≫ (shiftFunctorAdd T₂ p q).inv.app Y := by
          rw [← e.functor.map_comp, Iso.inv_hom_id_app]
          dsimp only [Functor.comp_obj]
          rw [e.functor.map_id, Category.id_comp, ← hε_add]
    _ = (e.counitIso.inv.app Y ≫ e.functor.map (α.app X) ≫
          (e.functor.commShiftIso p).hom.app X ≫ εY⟦p⟧') ≫
          (e.counitIso.inv.app (Y⟦p⟧) ≫ e.functor.map (β.app (e.inverse.obj (Y⟦p⟧))) ≫
            (e.functor.commShiftIso q).hom.app (e.inverse.obj (Y⟦p⟧)) ≫
            (e.counitIso.hom.app (Y⟦p⟧))⟦q⟧') ≫ (shiftFunctorAdd T₂ p q).inv.app Y := by
          rw [hcomm_counit]
          have hinv : εY⟦p⟧' ≫ (e.counitIso.inv.app Y)⟦p⟧' = 𝟙 ((e.functor.obj X)⟦p⟧) := by
            rw [← Functor.map_comp, Iso.hom_inv_id_app]
            dsimp only [Functor.comp_obj, X]
            rw [CategoryTheory.Functor.map_id]
          simp only [Category.assoc]
          rw [← Category.assoc (εY⟦p⟧'), hinv, Category.id_comp, Iso.hom_inv_id_app_assoc]

end CategoricalHochschildFunctoriality

end PaperLib.CategoryTheory.Triangulated

namespace PaperLib.AlgebraicGeometry

section BoundedCohEquivalenceBridge

universe u

/-- Any `K`-linear shift-commuting triangulated equivalence between `X.BoundedDerivedCoh` and
`Y.BoundedDerivedCoh` on locally finite-type `K`-schemes induces `AreDerivedEquivOver K X Y`. -/
theorem areDerivedEquivOver_of_boundedDerivedCohEquiv {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (e : let _ := HasDerivedCategory.standard X.Modules
         let _ := HasDerivedCategory.standard Y.Modules
         X.BoundedDerivedCoh ≌ Y.BoundedDerivedCoh)
    (hShift : let _ := HasDerivedCategory.standard X.Modules
              let _ := HasDerivedCategory.standard Y.Modules; e.functor.CommShift ℤ)
    (hLin : let _ := HasDerivedCategory.standard X.Modules
            let _ := HasDerivedCategory.standard Y.Modules; e.functor.Linear K)
    (hTri : let _ := HasDerivedCategory.standard X.Modules
            let _ := HasDerivedCategory.standard Y.Modules; e.functor.IsTriangulated) :
    AreDerivedEquivOver K X Y := by
  let _ := HasDerivedCategory.standard X.Modules
  let _ := HasDerivedCategory.standard Y.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  let eX := Scheme.Modules.boundedDerivedCohEquivFinitePresentation X
  let eY := Scheme.Modules.boundedDerivedCohEquivFinitePresentation Y
  let _ : eX.inverse.CommShift ℤ := ObjectProperty.commShiftLift ..
  let _ : eY.functor.CommShift ℤ := ObjectProperty.commShiftLift ..
  have _ : eX.inverse.IsTriangulated :=
    (Scheme.Modules.derivedCoherentBounded X).isTriangulated_lift _ _
  have _ : eY.functor.IsTriangulated :=
    (Scheme.Modules.derivedFinitePresentationBounded Y).isTriangulated_lift _ _
  have _ : eX.inverse.Linear K := ⟨fun _ _ ↦ rfl⟩
  have _ : eY.functor.Linear K := ⟨fun _ _ ↦ rfl⟩
  let _ := hShift; have _ := hLin; have _ := hTri
  exact ⟨eX.symm.trans (e.trans eY),
    show (eX.inverse ⋙ e.functor ⋙ eY.functor).CommShift ℤ from inferInstance,
    show (eX.inverse ⋙ e.functor ⋙ eY.functor).Linear K from inferInstance,
    show (eX.inverse ⋙ e.functor ⋙ eY.functor).IsTriangulated from inferInstance⟩

/-- **Cross-shard characterization of `AreDerivedEquivOver`**: two locally finite-type `K`-schemes
`X` and `Y` satisfy `AreDerivedEquivOver K X Y` if and only if their bounded coherent derived
categories `X.BoundedDerivedCoh` and `Y.BoundedDerivedCoh` are equivalent via a `K`-linear
shift-commuting triangulated equivalence. -/
theorem areDerivedEquivOver_iff_boundedDerivedCohEquiv (K : Type u) [Field K]
    (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))] :
    AreDerivedEquivOver K X Y ↔
      let _ := HasDerivedCategory.standard X.Modules
      let _ := HasDerivedCategory.standard Y.Modules
      ∃ (e : X.BoundedDerivedCoh ≌ Y.BoundedDerivedCoh) (_ : e.functor.CommShift ℤ),
        e.functor.Linear K ∧ e.functor.IsTriangulated := by
  refine ⟨fun h ↦ ?_, fun ⟨e, hS, hL, hT⟩ ↦
    areDerivedEquivOver_of_boundedDerivedCohEquiv e hS hL hT⟩
  let _ := HasDerivedCategory.standard X.Modules
  let _ := HasDerivedCategory.standard Y.Modules
  let _ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  rcases h with ⟨E, hS, hL, hT⟩
  let _ := hS; have _ := hL; have _ := hT
  let eX := Scheme.Modules.boundedDerivedCohEquivFinitePresentation X
  let eY := Scheme.Modules.boundedDerivedCohEquivFinitePresentation Y
  let _ : eX.functor.CommShift ℤ := ObjectProperty.commShiftLift ..
  let _ : eY.inverse.CommShift ℤ := ObjectProperty.commShiftLift ..
  have _ : eX.functor.IsTriangulated :=
    (Scheme.Modules.derivedFinitePresentationBounded X).isTriangulated_lift _ _
  have _ : eY.inverse.IsTriangulated :=
    (Scheme.Modules.derivedCoherentBounded Y).isTriangulated_lift _ _
  have _ : eX.functor.Linear K := ⟨fun _ _ ↦ rfl⟩
  have _ : eY.inverse.Linear K := ⟨fun _ _ ↦ rfl⟩
  exact ⟨eX.trans (E.trans eY.symm),
    show (eX.functor ⋙ E.functor ⋙ eY.inverse).CommShift ℤ from inferInstance,
    show (eX.functor ⋙ E.functor ⋙ eY.inverse).Linear K from inferInstance,
    show (eX.functor ⋙ E.functor ⋙ eY.inverse).IsTriangulated from inferInstance⟩

/-- Any `K`-linear shift-commuting triangulated equivalence between `X.BoundedDerivedCoh` and
`Y.BoundedDerivedCoh` on locally finite-type `K`-schemes transports
`SchemeHasCoherentDGEnhancement K`. -/
theorem schemeHasCoherentDGEnhancement_iff_of_boundedDerivedCohEquiv {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (e : let _ := HasDerivedCategory.standard X.Modules
         let _ := HasDerivedCategory.standard Y.Modules
         X.BoundedDerivedCoh ≌ Y.BoundedDerivedCoh)
    (hShift : let _ := HasDerivedCategory.standard X.Modules
              let _ := HasDerivedCategory.standard Y.Modules; e.functor.CommShift ℤ)
    (hLin : let _ := HasDerivedCategory.standard X.Modules
            let _ := HasDerivedCategory.standard Y.Modules; e.functor.Linear K)
    (hTri : let _ := HasDerivedCategory.standard X.Modules
            let _ := HasDerivedCategory.standard Y.Modules; e.functor.IsTriangulated) :
    SchemeHasCoherentDGEnhancement K X ↔ SchemeHasCoherentDGEnhancement K Y :=
  schemeHasCoherentDGEnhancement_iff_of_areDerivedEquivOver
    (areDerivedEquivOver_of_boundedDerivedCohEquiv e hShift hLin hTri)

end BoundedCohEquivalenceBridge

/-! ### 2. Perfect Mukai Pairing and Twist/Reflection Isometries -/

section MukaiPairingAndHochschildBridge

universe u

/-- **Perfect Căldăraru–Mukai Hodge Pairing Equivalence**: when each bigraded Serre duality pairing
`serreEquiv p q : H^p(X, Ω^q) ≃ₗ[K] Dual K H^{d - p}(X, Ω^{d - q})` (`p, q ≤ d`) is a `K`-linear
equivalence, `hodgeMukaiPairing` upgrades to a `K`-linear equivalence
`hkrHodgeSpace K X d i ≃ₗ[K] Module.Dual K (hkrHodgeSpace K X d (-i))`. -/
noncomputable def hodgeMukaiPairingLinearEquiv (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (d : ℕ) (i : ℤ)
    (serreEquiv : ∀ p q : ℕ, p ≤ d → q ≤ d →
      hodgeCohomology K X p q ≃ₗ[K] Module.Dual K (hodgeCohomology K X (d - p) (d - q))) :
    hkrHodgeSpace K X d i ≃ₗ[K] Module.Dual K (hkrHodgeSpace K X d (-i)) := by
  classical
  let forwardMap := hodgeMukaiPairing K X d i fun p q hp hq ↦ (serreEquiv p q hp hq).toLinearMap
  let singleLM (rs : hkrHodgeIndexSet d (-i)) :
      hodgeCohomology K X rs.1.1 rs.1.2 →ₗ[K] hkrHodgeSpace K X d (-i) :=
    { toFun := fun w t ↦ if ht : t = rs then ht ▸ w else 0
      map_add' := fun w₁ w₂ ↦ funext fun t ↦ by
        dsimp only [Pi.add_apply]
        split_ifs with ht
        · subst ht; rfl
        · exact (zero_add 0).symm
      map_smul' := fun c w ↦ funext fun t ↦ by
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs with ht
        · subst ht; rfl
        · exact (smul_zero c).symm }
  let invLM : Module.Dual K (hkrHodgeSpace K X d (-i)) →ₗ[K] hkrHodgeSpace K X d i :=
    { toFun := fun φ pq ↦
        ((-1 : K) ^ pq.1.2) • (serreEquiv pq.1.1 pq.1.2
          (mem_hkrHodgeIndexSet_iff.mp pq.2).1 (mem_hkrHodgeIndexSet_iff.mp pq.2).2.1).symm
          (φ.comp (singleLM (serreHodgeIndexEquiv d i pq)))
      map_add' := fun φ₁ φ₂ ↦ funext fun pq ↦ by
        dsimp only [Pi.add_apply]
        have hadd : (φ₁ + φ₂).comp (singleLM (serreHodgeIndexEquiv d i pq)) =
            φ₁.comp (singleLM (serreHodgeIndexEquiv d i pq)) +
              φ₂.comp (singleLM (serreHodgeIndexEquiv d i pq)) := by ext w; simp
        rw [hadd, map_add, smul_add]
      map_smul' := fun c φ ↦ funext fun pq ↦ by
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        have hsmul : (c • φ).comp (singleLM (serreHodgeIndexEquiv d i pq)) =
            c • φ.comp (singleLM (serreHodgeIndexEquiv d i pq)) := by ext w; simp
        rw [hsmul, map_smul, smul_comm] }
  refine LinearEquiv.ofLinearMap forwardMap invLM ?_ ?_
  · refine LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change ∑ pq : hkrHodgeIndexSet d i, ((-1 : K) ^ pq.1.2) *
        (serreEquiv pq.1.1 pq.1.2 (mem_hkrHodgeIndexSet_iff.mp pq.2).1
          (mem_hkrHodgeIndexSet_iff.mp pq.2).2.1) (invLM φ pq)
          (v (serreHodgeIndexEquiv d i pq)) = φ v
    have hv_sum : v = ∑ rs : hkrHodgeIndexSet d (-i), singleLM rs (v rs) := by
      funext t
      rw [Finset.sum_apply, Finset.sum_eq_single t]
      · dsimp only [singleLM, LinearMap.coe_mk, AddHom.coe_mk]; simp
      · intro rs _ hne
        dsimp only [singleLM, LinearMap.coe_mk, AddHom.coe_mk]
        exact dite_eq_right_iff.mpr fun (h : t = rs) ↦ absurd h.symm hne
      · intro hnot; exact absurd (Finset.mem_univ t) hnot
    have hterm : ∀ pq : hkrHodgeIndexSet d i,
        ((-1 : K) ^ pq.1.2) *
          (serreEquiv pq.1.1 pq.1.2 (mem_hkrHodgeIndexSet_iff.mp pq.2).1
            (mem_hkrHodgeIndexSet_iff.mp pq.2).2.1) (invLM φ pq)
            (v (serreHodgeIndexEquiv d i pq)) =
          φ (singleLM (serreHodgeIndexEquiv d i pq) (v (serreHodgeIndexEquiv d i pq))) := by
      intro pq
      dsimp only [invLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul,
        ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
        LinearMap.comp_apply]
    rw [Finset.sum_congr rfl fun pq _ ↦ hterm pq]
    conv_rhs => rw [hv_sum, map_sum]
    exact Equiv.sum_comp (serreHodgeIndexEquiv d i) fun rs ↦ φ (singleLM rs (v rs))
  · refine LinearMap.ext fun u ↦ funext fun pq₀ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    let hp₀ := (mem_hkrHodgeIndexSet_iff.mp pq₀.2).1
    let hq₀ := (mem_hkrHodgeIndexSet_iff.mp pq₀.2).2.1
    let rs₀ := serreHodgeIndexEquiv d i pq₀
    have hcomp : (forwardMap u).comp (singleLM rs₀) =
        ((-1 : K) ^ pq₀.1.2) • (serreEquiv pq₀.1.1 pq₀.1.2 hp₀ hq₀) (u pq₀) := by
      ext w
      change ∑ pq : hkrHodgeIndexSet d i, ((-1 : K) ^ pq.1.2) *
          (serreEquiv pq.1.1 pq.1.2 (mem_hkrHodgeIndexSet_iff.mp pq.2).1
            (mem_hkrHodgeIndexSet_iff.mp pq.2).2.1) (u pq)
            (singleLM rs₀ w (serreHodgeIndexEquiv d i pq)) =
        ((-1 : K) ^ pq₀.1.2) * (serreEquiv pq₀.1.1 pq₀.1.2 hp₀ hq₀) (u pq₀) w
      rw [Finset.sum_eq_single pq₀]
      · dsimp only [singleLM, LinearMap.coe_mk, AddHom.coe_mk, rs₀]; simp
      · intro pq _ hne
        have hne' : serreHodgeIndexEquiv d i pq ≠ rs₀ := fun heq ↦
          hne ((serreHodgeIndexEquiv d i).injective heq)
        have h0 : singleLM rs₀ w (serreHodgeIndexEquiv d i pq) = 0 := by
          dsimp only [singleLM, LinearMap.coe_mk, AddHom.coe_mk]
          exact dite_eq_right_iff.mpr fun h ↦ absurd h hne'
        rw [h0, map_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ pq₀) hnot
    dsimp only [invLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hcomp, map_smul, LinearEquiv.symm_apply_apply, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- Underlying linear map of `hodgeMukaiPairingLinearEquiv` agrees with `hodgeMukaiPairing`. -/
@[simp, grind =]
theorem hodgeMukaiPairingLinearEquiv_apply (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (d : ℕ) (i : ℤ)
    (serreEquiv : ∀ p q : ℕ, p ≤ d → q ≤ d →
      hodgeCohomology K X p q ≃ₗ[K] Module.Dual K (hodgeCohomology K X (d - p) (d - q)))
    (u : hkrHodgeSpace K X d i) :
    hodgeMukaiPairingLinearEquiv K X d i serreEquiv u =
      hodgeMukaiPairing K X d i (fun p q hp hq ↦ (serreEquiv p q hp hq).toLinearMap) u := by rfl

/-- **Contragredient Mukai-Adjoint Equivalence**: given perfect Serre pairings on smooth `K`-schemes
`X` and `Y` of relative dimensions `dX` and `dY`, every `K`-linear isomorphism
`φ : hkrHodgeSpace K X dX (-i) ≃ₗ[K] hkrHodgeSpace K Y dY (-i)` canonically determines its
contragredient Mukai-adjoint isomorphism `φ† : hkrHodgeSpace K X dX i ≃ₗ[K] hkrHodgeSpace K Y dY i`
intertwining `hodgeMukaiPairing` between degrees `i` and `-i`. -/
noncomputable def hodgeMukaiAdjointEquiv (K : Type u) [Field K]
    (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] [Smooth (Y ↘ Spec (.of K))] (dX dY : ℕ) (i : ℤ)
    (serreX : ∀ p q : ℕ, p ≤ dX → q ≤ dX →
      hodgeCohomology K X p q ≃ₗ[K] Module.Dual K (hodgeCohomology K X (dX - p) (dX - q)))
    (serreY : ∀ p q : ℕ, p ≤ dY → q ≤ dY →
      hodgeCohomology K Y p q ≃ₗ[K] Module.Dual K (hodgeCohomology K Y (dY - p) (dY - q)))
    (φ : hkrHodgeSpace K X dX (-i) ≃ₗ[K] hkrHodgeSpace K Y dY (-i)) :
    hkrHodgeSpace K X dX i ≃ₗ[K] hkrHodgeSpace K Y dY i :=
  let dualPush : Module.Dual K (hkrHodgeSpace K X dX (-i)) ≃ₗ[K]
      Module.Dual K (hkrHodgeSpace K Y dY (-i)) :=
    { toFun := fun α ↦ α.comp φ.symm.toLinearMap
      invFun := fun β ↦ β.comp φ.toLinearMap
      left_inv := fun α ↦ by ext x; simp
      right_inv := fun β ↦ by ext y; simp
      map_add' := fun α₁ α₂ ↦ by ext y; simp
      map_smul' := fun c α ↦ by ext y; simp }
  (hodgeMukaiPairingLinearEquiv K X dX i serreX).trans
    (dualPush.trans (hodgeMukaiPairingLinearEquiv K Y dY i serreY).symm)

/-- `hodgeMukaiAdjointEquiv` intertwines `hodgeMukaiPairing` in degrees `(i, -i)`. -/
@[simp, grind =]
theorem hodgeMukaiPairing_adjointEquiv (K : Type u) [Field K]
    (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] [Smooth (Y ↘ Spec (.of K))] (dX dY : ℕ) (i : ℤ)
    (serreX : ∀ p q : ℕ, p ≤ dX → q ≤ dX →
      hodgeCohomology K X p q ≃ₗ[K] Module.Dual K (hodgeCohomology K X (dX - p) (dX - q)))
    (serreY : ∀ p q : ℕ, p ≤ dY → q ≤ dY →
      hodgeCohomology K Y p q ≃ₗ[K] Module.Dual K (hodgeCohomology K Y (dY - p) (dY - q)))
    (φ : hkrHodgeSpace K X dX (-i) ≃ₗ[K] hkrHodgeSpace K Y dY (-i))
    (u : hkrHodgeSpace K X dX i) (v : hkrHodgeSpace K X dX (-i)) :
    hodgeMukaiPairing K Y dY i (fun p q hp hq ↦ (serreY p q hp hq).toLinearMap)
        (hodgeMukaiAdjointEquiv K X Y dX dY i serreX serreY φ u) (φ v) =
      hodgeMukaiPairing K X dX i (fun p q hp hq ↦ (serreX p q hp hq).toLinearMap) u v := by
  dsimp only [hodgeMukaiAdjointEquiv, LinearEquiv.trans_apply]
  rw [← hodgeMukaiPairingLinearEquiv_apply, LinearEquiv.apply_symm_apply]
  simp

/-- Exponential B-field Mukai twists `mukaiExpTwist` preserve the Căldăraru-signed Mukai Euler
pairing `mukaiEulerPairing B` whenever `B` is symmetric and `B d d = 2 * k`. -/
theorem mukaiEulerPairing_mukaiExpTwist {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hB : B.IsSymm) {d : L} {k : R} (hd : B d d = 2 * k)
    (v w : R × L × R) :
    mukaiEulerPairing B (mukaiExpTwist B d k v) (mukaiExpTwist B d k w) =
      mukaiEulerPairing B v w := by
  rw [mukaiEulerPairing_def, mukaiEulerPairing_def, mukaiBilinForm_mukaiExpTwist hB hd]

/-- Spherical Mukai reflections `sphericalMukaiReflection` preserve the Căldăraru-signed Mukai
Euler pairing `mukaiEulerPairing B` whenever `B` is symmetric and `IsSphericalMukaiVector B v`. -/
theorem mukaiEulerPairing_sphericalMukaiReflection {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {B : LinearMap.BilinForm R L} (hB : B.IsSymm) (v : R × L × R)
    (hv : IsSphericalMukaiVector B v) (w₁ w₂ : R × L × R) :
    mukaiEulerPairing B (sphericalMukaiReflection B v hv w₁)
        (sphericalMukaiReflection B v hv w₂) = mukaiEulerPairing B w₁ w₂ := by
  rw [mukaiEulerPairing_def, mukaiEulerPairing_def, mukaiBilinForm_sphericalMukaiReflection hB v hv]

end MukaiPairingAndHochschildBridge
end PaperLib.AlgebraicGeometry

/-! ### 3. Euler-Pairing Invariance, `NumericalGrothendieckGroup` & Stability Manifold Action -/

namespace PaperLib.CategoryTheory
section HomEulerPairingEquiv
universe w v₁ v₂ u₁ u₂

/-- Any `k`-linear shift-commuting categorical equivalence `Φ : D₁ ≌ D₂` preserves the alternating
shifted-`Hom` Euler pairing `homEulerPairing k`. -/
theorem homEulerPairing_equiv (k : Type w) [Field k]
    {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁] [Linear k D₁] [HasShift D₁ ℤ]
    {D₂ : Type u₂} [Category.{v₂} D₂] [Preadditive D₂] [Linear k D₂] [HasShift D₂ ℤ]
    (Φ : D₁ ≌ D₂) [Φ.functor.Additive] [Φ.functor.Linear k] [Φ.functor.CommShift ℤ] (X Y : D₁) :
    homEulerPairing k (Φ.functor.obj X) (Φ.functor.obj Y) = homEulerPairing k X Y := by
  rw [homEulerPairing_def, homEulerPairing_def]
  refine finsum_congr fun i ↦ ?_
  let eHom : (Φ.functor.obj X ⟶ (Φ.functor.obj Y)⟦i⟧) ≃ₗ[k] (X ⟶ Y⟦i⟧) :=
    (Linear.homCongr k (Iso.refl (Φ.functor.obj X))
      ((Φ.functor.commShiftIso i).symm.app Y)).trans (Φ.functor.homLinearEquiv k X (Y⟦i⟧)).symm
  rw [eHom.finrank_eq]
end HomEulerPairingEquiv
end PaperLib.CategoryTheory

namespace PaperLib.CategoryTheory.Triangulated
section NumericalAndStabilityManifoldBridge
universe w₁ w₂ v₁ v₂ u₁ u₂ uV₁ uV₂

variable {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁] [HasZeroObject D₁] [HasShift D₁ ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D₁ n).Additive] [Pretriangulated D₁]
  {D₂ : Type u₂} [Category.{v₂} D₂] [Preadditive D₂] [HasZeroObject D₂] [HasShift D₂ ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D₂ n).Additive] [Pretriangulated D₂]

/-- Derived `CommShift ℤ` instance on `Φ.inverse` for cross-category equivalences. -/
private noncomputable local instance instCrossEquivInverseCommShift
    (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ] : Φ.inverse.CommShift ℤ := Φ.commShiftInverse ℤ
/-- Derived `Equivalence.CommShift ℤ` instance for cross-category equivalences. -/
private local instance instCrossEquivCommShift (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ] :
    Φ.CommShift ℤ := Φ.commShift_of_functor ℤ
/-- Derived `Equivalence.IsTriangulated` instance for cross-category equivalences. -/
private local instance instCrossEquivIsTriangulated (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [ht : Φ.functor.IsTriangulated] : Φ.IsTriangulated := Equivalence.IsTriangulated.mk' Φ ht

section NumericalGrothendieckTransport

variable [EssentiallySmall.{w₁} D₁] [EssentiallySmall.{w₂} D₂]

/-- **Functoriality of `NumericalGrothendieckGroup` under Triangulated Equivalences**: any
shift-commuting triangulated equivalence `Φ : D₁ ≌ D₂` whose `TriangulatedK0.map` intertwines
biadditive pairings `χ₁` and `χ₂` maps `numericalRadical χ₁` onto `numericalRadical χ₂` and
descends to `NumericalGrothendieckGroup χ₁ ≃+ NumericalGrothendieckGroup χ₂`. -/
noncomputable def numericalGrothendieckEquivOfEquivalence
    (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
    {χ₁ : TauCeti.TriangulatedK0 D₁ →+ TauCeti.TriangulatedK0 D₁ →+ ℤ}
    {χ₂ : TauCeti.TriangulatedK0 D₂ →+ TauCeti.TriangulatedK0 D₂ →+ ℤ}
    (hχ : ∀ x y : TauCeti.TriangulatedK0 D₁,
      χ₂ (TauCeti.TriangulatedK0.map Φ.functor x)
        (TauCeti.TriangulatedK0.map Φ.functor y) = χ₁ x y) :
    NumericalGrothendieckGroup χ₁ ≃+ NumericalGrothendieckGroup χ₂ := by
  let eK := TauCeti.TriangulatedK0.mapEquiv Φ
  have heK : ∀ x y : TauCeti.TriangulatedK0 D₁, χ₂ (eK x) (eK y) = χ₁ x y := fun x y ↦ by
    change χ₂ ((TauCeti.TriangulatedK0.mapEquiv Φ : _ →+ _) x)
      ((TauCeti.TriangulatedK0.mapEquiv Φ : _ →+ _) y) = χ₁ x y
    rw [TauCeti.TriangulatedK0.mapEquiv_toAddMonoidHom Φ]
    exact hχ x y
  refine QuotientAddGroup.congr (numericalRadical χ₁) (numericalRadical χ₂) eK ?_
  ext z
  simp only [AddSubgroup.mem_map, mem_numericalRadical_iff]
  refine ⟨fun ⟨x, ⟨hxL, hxR⟩, hxz⟩ ↦ ?_, fun ⟨hzL, hzR⟩ ↦ ?_⟩
  · subst hxz
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · change χ₂ (eK x) y = 0; rw [← eK.apply_symm_apply y, heK]; exact hxL _
    · change χ₂ y (eK x) = 0; rw [← eK.apply_symm_apply y, heK]; exact hxR _
  · refine ⟨eK.symm z, ⟨fun y ↦ ?_, fun y ↦ ?_⟩, eK.apply_symm_apply z⟩
    · rw [← heK, eK.apply_symm_apply]; exact hzL _
    · rw [← heK, eK.apply_symm_apply]; exact hzR _

/-- Action of `numericalGrothendieckEquivOfEquivalence` on object classes `numericalClass`. -/
@[simp, grind =]
theorem numericalGrothendieckEquivOfEquivalence_numericalClass
    (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
    {χ₁ : TauCeti.TriangulatedK0 D₁ →+ TauCeti.TriangulatedK0 D₁ →+ ℤ}
    {χ₂ : TauCeti.TriangulatedK0 D₂ →+ TauCeti.TriangulatedK0 D₂ →+ ℤ}
    (hχ : ∀ x y : TauCeti.TriangulatedK0 D₁,
      χ₂ (TauCeti.TriangulatedK0.map Φ.functor x)
        (TauCeti.TriangulatedK0.map Φ.functor y) = χ₁ x y)
    (E : D₁) :
    numericalGrothendieckEquivOfEquivalence Φ hχ (numericalClass χ₁ E) =
      numericalClass χ₂ (Φ.functor.obj E) := by
  rw [numericalClass_def, numericalClass_def, numericalGrothendieckMk_def,
    numericalGrothendieckMk_def, numericalGrothendieckEquivOfEquivalence]
  change QuotientAddGroup.mk (TauCeti.TriangulatedK0.mapEquiv Φ (TauCeti.TriangulatedK0.of E)) =
    QuotientAddGroup.mk (TauCeti.TriangulatedK0.of (Φ.functor.obj E))
  rw [TauCeti.TriangulatedK0.mapEquiv_of]

end NumericalGrothendieckTransport

section CrossCategorySlicingAndStability

private noncomputable def mapTowerCrossEquiv (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] {P : Slicing D₁} {E : D₂}
    (T : HarderNarasimhanTower P.slice (Φ.inverse.obj E)) :
    HarderNarasimhanTower (fun φ ↦ (P.slice φ).inverseImage Φ.inverse) E where
  length := T.length
  obj i := Φ.functor.obj (T.obj i)
  grade i := Φ.functor.obj (T.grade i)
  phase := T.phase
  isZero_zero := Φ.functor.map_isZero T.isZero_zero
  isoLast := Φ.functor.mapIso T.isoLast ≪≫ Φ.counitIso.app E
  phase_strictAnti := T.phase_strictAnti
  grade_mem i := (P.slice (T.phase i)).prop_of_iso (Φ.unitIso.app (T.grade i)) (T.grade_mem i)
  not_isZero_grade i hZ := T.not_isZero_grade i
    ((Φ.inverse.map_isZero hZ).of_iso (Φ.unitIso.app (T.grade i)))
  mor₁ i := Φ.functor.map (T.mor₁ i)
  mor₂ i := Φ.functor.map (T.mor₂ i)
  mor₃ i := Φ.functor.map (T.mor₃ i) ≫ (Φ.functor.commShiftIso (1 : ℤ)).hom.app (T.obj i.castSucc)
  distinguished i := Φ.functor.map_distinguished _ (T.distinguished i)

/-- Pushforward of a Bridgeland slicing `P : Slicing D₁` along any shift-commuting triangulated
equivalence `Φ : D₁ ≌ D₂`. -/
noncomputable def Slicing.mapEquivOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (P : Slicing D₁) : Slicing D₂ where
  slice φ := (P.slice φ).inverseImage Φ.inverse
  slice_shift n φ X :=
    ((P.slice (φ + n)).prop_iff_of_iso ((Φ.inverse.commShiftIso n).app X)).trans
      (P.slice_shift n φ (Φ.inverse.obj X))
  hom_eq_zero _ _ hφ _ _ hX hY f :=
    Φ.inverse.map_injective (by
      rw [Functor.map_zero]; exact P.hom_eq_zero hφ hX hY (Φ.inverse.map f))
  exists_harderNarasimhan E :=
    ⟨mapTowerCrossEquiv Φ (P.exists_harderNarasimhan (Φ.inverse.obj E)).some⟩

/-- Slice membership characterization for `Slicing.mapEquivOfEquivalence`. -/
@[simp, grind =]
theorem Slicing.mapEquivOfEquivalence_slice (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (P : Slicing D₁) (φ : ℝ) (X : D₂) :
    (Slicing.mapEquivOfEquivalence Φ P).slice φ X ↔ P.slice φ (Φ.inverse.obj X) := Iff.rfl

private lemma topPhase_mapEquivOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (P : Slicing D₁) {E : D₂} (hE : ¬ IsZero E) :
    (Slicing.mapEquivOfEquivalence Φ P).topPhase E hE =
      P.topPhase (Φ.inverse.obj E)
        (fun hZ ↦ hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)) := by
  let T := (P.exists_harderNarasimhan (Φ.inverse.obj E)).some
  have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
    hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
  rw [(Slicing.mapEquivOfEquivalence Φ P).topPhase_eq_tower_phase hE (mapTowerCrossEquiv Φ T),
    P.topPhase_eq_tower_phase hinv T]; rfl
private lemma botPhase_mapEquivOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (P : Slicing D₁) {E : D₂} (hE : ¬ IsZero E) :
    (Slicing.mapEquivOfEquivalence Φ P).botPhase E hE =
      P.botPhase (Φ.inverse.obj E)
        (fun hZ ↦ hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)) := by
  let T := (P.exists_harderNarasimhan (Φ.inverse.obj E)).some
  have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
    hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
  rw [(Slicing.mapEquivOfEquivalence Φ P).botPhase_eq_tower_phase hE (mapTowerCrossEquiv Φ T),
    P.botPhase_eq_tower_phase hinv T]; rfl
private lemma topPhase_iso_eq {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    (P : Slicing D) {A B : D} (e : A ≅ B) (hA : ¬ IsZero A) (hB : ¬ IsZero B) :
    P.topPhase A hA = P.topPhase B hB :=
  let T := (P.exists_harderNarasimhan A).some
  (P.topPhase_eq_tower_phase hA T).trans
    (P.topPhase_eq_tower_phase hB { T with isoLast := T.isoLast ≪≫ e }).symm
private lemma botPhase_iso_eq {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    (P : Slicing D) {A B : D} (e : A ≅ B) (hA : ¬ IsZero A) (hB : ¬ IsZero B) :
    P.botPhase A hA = P.botPhase B hB :=
  let T := (P.exists_harderNarasimhan A).some
  (P.botPhase_eq_tower_phase hA T).trans
    (P.botPhase_eq_tower_phase hB { T with isoLast := T.isoLast ≪≫ e }).symm

/-- Every shift-commuting triangulated equivalence `Φ : D₁ ≌ D₂` acts isometrically on Bridgeland
slicings (`(Slicing.mapEquivOfEquivalence Φ P).edist (Slicing.mapEquivOfEquivalence Φ Q) =
P.edist Q`). -/
theorem Slicing.edist_mapEquivOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (P Q : Slicing D₁) :
    (Slicing.mapEquivOfEquivalence Φ P).edist (Slicing.mapEquivOfEquivalence Φ Q) =
      P.edist Q := by
  apply le_antisymm
  · rw [Slicing.edist_def]
    refine iSup₂_le fun E hE ↦ ?_
    have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
      hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
    rw [topPhase_mapEquivOfEquivalence Φ P hE, topPhase_mapEquivOfEquivalence Φ Q hE,
      botPhase_mapEquivOfEquivalence Φ P hE, botPhase_mapEquivOfEquivalence Φ Q hE,
      Slicing.edist_def]
    exact le_iSup₂ (f := fun (X : D₁) (hX : ¬ IsZero X) ↦
      ENNReal.ofReal (max |P.topPhase X hX - Q.topPhase X hX|
        |P.botPhase X hX - Q.botPhase X hX|)) (Φ.inverse.obj E) hinv
  · rw [Slicing.edist_def]
    refine iSup₂_le fun X hX ↦ ?_
    have hFX : ¬ IsZero (Φ.functor.obj X) := fun hZ ↦
      hX ((Φ.inverse.map_isZero hZ).of_iso (Φ.unitIso.app X))
    have htP : (Slicing.mapEquivOfEquivalence Φ P).topPhase (Φ.functor.obj X) hFX =
        P.topPhase X hX :=
      (topPhase_mapEquivOfEquivalence Φ P hFX).trans
        (topPhase_iso_eq P (Φ.unitIso.app X).symm _ hX)
    have htQ : (Slicing.mapEquivOfEquivalence Φ Q).topPhase (Φ.functor.obj X) hFX =
        Q.topPhase X hX :=
      (topPhase_mapEquivOfEquivalence Φ Q hFX).trans
        (topPhase_iso_eq Q (Φ.unitIso.app X).symm _ hX)
    have hbP : (Slicing.mapEquivOfEquivalence Φ P).botPhase (Φ.functor.obj X) hFX =
        P.botPhase X hX :=
      (botPhase_mapEquivOfEquivalence Φ P hFX).trans
        (botPhase_iso_eq P (Φ.unitIso.app X).symm _ hX)
    have hbQ : (Slicing.mapEquivOfEquivalence Φ Q).botPhase (Φ.functor.obj X) hFX =
        Q.botPhase X hX :=
      (botPhase_mapEquivOfEquivalence Φ Q hFX).trans
        (botPhase_iso_eq Q (Φ.unitIso.app X).symm _ hX)
    rw [← htP, ← htQ, ← hbP, ← hbQ, Slicing.edist_def]
    exact le_iSup₂ (f := fun (Y : D₂) (hY : ¬ IsZero Y) ↦
      ENNReal.ofReal (max |(Slicing.mapEquivOfEquivalence Φ P).topPhase Y hY -
          (Slicing.mapEquivOfEquivalence Φ Q).topPhase Y hY|
        |(Slicing.mapEquivOfEquivalence Φ P).botPhase Y hY -
          (Slicing.mapEquivOfEquivalence Φ Q).botPhase Y hY|)) (Φ.functor.obj X) hFX

namespace BridgelandStabilitySpace

variable [EssentiallySmall.{w₁} D₁] [EssentiallySmall.{w₂} D₂]
variable {V₁ : Type uV₁} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
variable {V₂ : Type uV₂} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
variable {v₁ : TauCeti.TriangulatedK0 D₁ →+ V₁} {v₂ : TauCeti.TriangulatedK0 D₂ →+ V₂}

/-- Pushforward of a Bridgeland stability condition `σ ∈ BridgelandStabilitySpace D₁ v₁` along a
shift-commuting triangulated equivalence `Φ : D₁ ≌ D₂` and a continuous `ℝ`-linear equivalence
`M : V₁ ≃L[ℝ] V₂` intertwining `v₁` and `v₂`. -/
noncomputable def mapOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x))
    (σ : BridgelandStabilitySpace D₁ v₁) : BridgelandStabilitySpace D₂ v₂ := by
  have hv_inv : ∀ y : TauCeti.TriangulatedK0 D₂,
      M.symm (v₂ y) = v₁ (TauCeti.TriangulatedK0.map Φ.inverse y) := fun y ↦ by
    apply M.injective
    rw [M.apply_symm_apply, ← hv, ← TauCeti.TriangulatedK0.mapEquiv_toAddMonoidHom Φ]
    have hsymm : TauCeti.TriangulatedK0.map Φ.inverse y =
        (TauCeti.TriangulatedK0.mapEquiv Φ).symm y := by
      induction y using TauCeti.TriangulatedK0.induction_on with
      | zero => simp
      | of E => rw [TauCeti.TriangulatedK0.map_of, TauCeti.TriangulatedK0.mapEquiv_symm_of]
      | add a b iha ihb => rw [map_add, map_add, iha, ihb]
      | neg a iha => rw [map_neg, map_neg, iha]
    rw [hsymm]
    exact congrArg v₂ ((TauCeti.TriangulatedK0.mapEquiv Φ).apply_symm_apply y).symm
  refine
    { linearCharge := σ.linearCharge.comp M.symm.toContinuousLinearMap
      slicing := Slicing.mapEquivOfEquivalence Φ σ.slicing
      exists_pos_charge_eq := fun φ E hslice hE ↦ ?_
      hasSupportProperty := ?_ }
  · have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
      hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
    obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hinv
    refine ⟨m, hm, ?_⟩
    change σ.linearCharge (M.symm (v₂ (TauCeti.TriangulatedK0.of E))) = _
    rw [hv_inv, TauCeti.TriangulatedK0.map_of]
    exact hZ
  · rw [BridgelandPreStability.hasSupportProperty_iff]
    obtain ⟨C, hC, hsupp⟩ := BridgelandPreStability.hasSupportProperty_iff.mp σ.hasSupportProperty
    let Knorm : ℝ := ‖(M : V₁ →L[ℝ] V₂)‖ + 1
    have hKpos : 0 < Knorm := by dsimp [Knorm]; positivity
    refine ⟨Knorm * C, mul_pos hKpos hC, fun φ E hslice hE ↦ ?_⟩
    have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
      hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
    have hbound := hsupp φ hslice hinv
    change ‖v₁ (TauCeti.TriangulatedK0.of (Φ.inverse.obj E))‖ ≤
      C * ‖σ.linearCharge (v₁ (TauCeti.TriangulatedK0.of (Φ.inverse.obj E)))‖ at hbound
    have hvE : v₂ (TauCeti.TriangulatedK0.of E) =
        M (v₁ (TauCeti.TriangulatedK0.of (Φ.inverse.obj E))) := by
      apply M.symm.injective
      rw [M.symm_apply_apply, hv_inv, TauCeti.TriangulatedK0.map_of]
    change ‖v₂ (TauCeti.TriangulatedK0.of E)‖ ≤
      Knorm * C * ‖σ.linearCharge (M.symm (v₂ (TauCeti.TriangulatedK0.of E)))‖
    rw [hvE, M.symm_apply_apply]
    calc ‖(M : V₁ →L[ℝ] V₂) (v₁ (TauCeti.TriangulatedK0.of (Φ.inverse.obj E)))‖
        ≤ ‖(M : V₁ →L[ℝ] V₂)‖ * ‖v₁ (TauCeti.TriangulatedK0.of (Φ.inverse.obj E))‖ :=
          (M : V₁ →L[ℝ] V₂).le_opNorm _
      _ ≤ Knorm * ‖v₁ (TauCeti.TriangulatedK0.of (Φ.inverse.obj E))‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [Knorm]; linarith) (norm_nonneg _)
      _ ≤ Knorm * (C * ‖σ.linearCharge (v₁ (TauCeti.TriangulatedK0.of (Φ.inverse.obj E)))‖) :=
          mul_le_mul_of_nonneg_left hbound hKpos.le
      _ = Knorm * C * ‖σ.linearCharge (v₁ (TauCeti.TriangulatedK0.of (Φ.inverse.obj E)))‖ :=
          (mul_assoc _ _ _).symm

/-- Linear central charge of `mapOfEquivalence Φ M hv σ`. -/
@[simp, grind =]
theorem mapOfEquivalence_linearCharge (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x))
    (σ : BridgelandStabilitySpace D₁ v₁) :
    (mapOfEquivalence Φ M hv σ).linearCharge =
      σ.linearCharge.comp M.symm.toContinuousLinearMap := by rfl

/-- Underlying slicing of `mapOfEquivalence Φ M hv σ`. -/
@[simp, grind =]
theorem mapOfEquivalence_slicing (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x))
    (σ : BridgelandStabilitySpace D₁ v₁) :
    (mapOfEquivalence Φ M hv σ).slicing = Slicing.mapEquivOfEquivalence Φ σ.slicing := by rfl

private lemma lipschitz_mapOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x)) :
    Continuous (mapOfEquivalence Φ M hv) := by
  let L : ℝ≥0 := max 1 ‖(M.symm : V₂ →L[ℝ] V₁)‖₊
  suffices LipschitzWith L (mapOfEquivalence Φ M hv) from this.continuous
  intro σ τ
  rw [BridgelandStabilitySpace.edist_def, BridgelandStabilitySpace.edist_def,
    mapOfEquivalence_slicing, mapOfEquivalence_slicing, Slicing.edist_mapEquivOfEquivalence,
    mapOfEquivalence_linearCharge, mapOfEquivalence_linearCharge, mul_add]
  refine add_le_add ?_ ?_
  · calc σ.slicing.edist τ.slicing
        = 1 * σ.slicing.edist τ.slicing := (one_mul _).symm
      _ ≤ (L : ℝ≥0∞) * σ.slicing.edist τ.slicing := by
          gcongr; exact ENNReal.coe_le_coe.mpr (le_max_left 1 _)
  · have hsub : σ.linearCharge.comp M.symm.toContinuousLinearMap -
        τ.linearCharge.comp M.symm.toContinuousLinearMap =
        (σ.linearCharge - τ.linearCharge).comp M.symm.toContinuousLinearMap := by ext y; simp
    have hop : ‖(σ.linearCharge - τ.linearCharge).comp M.symm.toContinuousLinearMap‖ ≤
        (L : ℝ) * ‖σ.linearCharge - τ.linearCharge‖ := by
      calc ‖(σ.linearCharge - τ.linearCharge).comp M.symm.toContinuousLinearMap‖
          ≤ ‖σ.linearCharge - τ.linearCharge‖ * ‖(M.symm : V₂ →L[ℝ] V₁)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖(M.symm : V₂ →L[ℝ] V₁)‖ * ‖σ.linearCharge - τ.linearCharge‖ := mul_comm _ _
        _ ≤ (L : ℝ) * ‖σ.linearCharge - τ.linearCharge‖ :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)
    rw [hsub, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)]
    exact ENNReal.ofReal_le_ofReal hop

/-- **Homeomorphism of Bridgeland Stability Manifolds Induced by a Triangulated Equivalence**:
any shift-commuting triangulated equivalence `Φ : D₁ ≌ D₂` and continuous `ℝ`-linear equivalence
`M : V₁ ≃L[ℝ] V₂` satisfying `v₂ ([Φ X]) = M (v₁ [X])` induce a canonical homeomorphism
`BridgelandStabilitySpace D₁ v₁ ≃ₜ BridgelandStabilitySpace D₂ v₂`. -/
noncomputable def homeomorphOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x)) :
    BridgelandStabilitySpace D₁ v₁ ≃ₜ BridgelandStabilitySpace D₂ v₂ := by
  let _ : Φ.symm.functor.CommShift ℤ := Φ.commShiftInverse ℤ
  have _ : Φ.symm.functor.IsTriangulated := inferInstanceAs Φ.inverse.IsTriangulated
  have hv_symm : ∀ y : TauCeti.TriangulatedK0 D₂,
      v₁ (TauCeti.TriangulatedK0.map Φ.symm.functor y) = M.symm (v₂ y) := fun y ↦ by
    apply M.injective
    rw [M.apply_symm_apply, ← hv]
    congr 1
    induction y using TauCeti.TriangulatedK0.induction_on with
    | zero => simp
    | of E =>
      rw [TauCeti.TriangulatedK0.map_of, TauCeti.TriangulatedK0.map_of]
      exact TauCeti.TriangulatedK0.of_congr (Φ.counitIso.app E)
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | neg a iha => rw [map_neg, map_neg, iha]
  exact
    { toFun := mapOfEquivalence Φ M hv
      invFun := mapOfEquivalence Φ.symm M.symm hv_symm
      left_inv := fun σ ↦ by
        refine BridgelandStabilitySpace.ext ?_ (Slicing.ext (funext fun φ ↦ ?_))
        · ext x; simp
        · ext X
          simp only [mapOfEquivalence_slicing, Slicing.mapEquivOfEquivalence_slice]
          exact (σ.slicing.slice φ).prop_iff_of_iso (Φ.unitIso.app X).symm
      right_inv := fun τ ↦ by
        refine BridgelandStabilitySpace.ext ?_ (Slicing.ext (funext fun φ ↦ ?_))
        · ext y; simp
        · ext Y
          simp only [mapOfEquivalence_slicing, Slicing.mapEquivOfEquivalence_slice]
          exact (τ.slicing.slice φ).prop_iff_of_iso (Φ.counitIso.app Y)
      continuous_toFun := lipschitz_mapOfEquivalence Φ M hv
      continuous_invFun := lipschitz_mapOfEquivalence Φ.symm M.symm hv_symm }

/-- Linear central charge of `homeomorphOfEquivalence Φ M hv σ`. -/
@[simp, grind =]
theorem homeomorphOfEquivalence_linearCharge (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x))
    (σ : BridgelandStabilitySpace D₁ v₁) :
    (homeomorphOfEquivalence Φ M hv σ).linearCharge =
      σ.linearCharge.comp M.symm.toContinuousLinearMap := by rfl

/-- Underlying slicing of `homeomorphOfEquivalence Φ M hv σ`. -/
@[simp, grind =]
theorem homeomorphOfEquivalence_slicing (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x))
    (σ : BridgelandStabilitySpace D₁ v₁) :
    (homeomorphOfEquivalence Φ M hv σ).slicing =
      Slicing.mapEquivOfEquivalence Φ σ.slicing := by rfl

/-- **Autoequivalence Homeomorphism on `Stab_v(D)`**: specialization of `homeomorphOfEquivalence`
to an exact autoequivalence `Φ : D₁ ≌ D₁` and charge-space automorphism `M : V₁ ≃L[ℝ] V₁`. -/
noncomputable abbrev autoequivHomeomorph (Φ : D₁ ≌ D₁) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₁)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₁ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x)) :
    BridgelandStabilitySpace D₁ v₁ ≃ₜ BridgelandStabilitySpace D₁ v₁ :=
  homeomorphOfEquivalence Φ M hv

/-- When the charge-lattice equivalence `M : V₁ ≃ₗᵢ[ℝ] V₂` is a linear isometry equivalence,
`homeomorphOfEquivalence` upgrades to an exact `IsometryEquiv` of Bridgeland stability spaces. -/
noncomputable def isometryEquivOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃ₗᵢ[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x)) :
    BridgelandStabilitySpace D₁ v₁ ≃ᵢ BridgelandStabilitySpace D₂ v₂ :=
  let M' : V₁ ≃L[ℝ] V₂ := M.toContinuousLinearEquiv
  have hv' : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M' (v₁ x) := hv
  { toEquiv := (homeomorphOfEquivalence Φ M' hv').toEquiv
    isometry_toFun := fun σ τ ↦ by
      change edist (mapOfEquivalence Φ M' hv' σ) (mapOfEquivalence Φ M' hv' τ) = edist σ τ
      rw [BridgelandStabilitySpace.edist_def, BridgelandStabilitySpace.edist_def,
        mapOfEquivalence_slicing, mapOfEquivalence_slicing, Slicing.edist_mapEquivOfEquivalence,
        mapOfEquivalence_linearCharge, mapOfEquivalence_linearCharge]
      congr 2
      let f := σ.linearCharge - τ.linearCharge
      let g := f.comp M'.symm.toContinuousLinearMap
      have hsub : σ.linearCharge.comp M'.symm.toContinuousLinearMap -
          τ.linearCharge.comp M'.symm.toContinuousLinearMap = g := by ext y; simp [f, g]
      have h1 : ‖g‖ ≤ ‖f‖ :=
        ContinuousLinearMap.opNorm_le_bound g (norm_nonneg f) fun y ↦ by
          change ‖f (M.symm y)‖ ≤ ‖f‖ * ‖y‖
          simpa [M.symm.norm_map y] using f.le_opNorm (M.symm y)
      have h2 : ‖f‖ ≤ ‖g‖ :=
        ContinuousLinearMap.opNorm_le_bound f (norm_nonneg g) fun x ↦ by
          have hg : g (M x) = f x := by change f (M.symm (M x)) = f x; simp
          rw [← hg]; simpa [M.norm_map x] using g.le_opNorm (M x)
      rw [hsub, le_antisymm h1 h2] }

/-- Compatibility of `homeomorphOfEquivalence` with `chargeProj`. -/
@[grind =]
theorem chargeProj_homeomorphOfEquivalence (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x))
    (σ : BridgelandStabilitySpace D₁ v₁) :
    BridgelandStabilitySpace.chargeProj D₂ v₂ (homeomorphOfEquivalence Φ M hv σ) =
      (BridgelandStabilitySpace.chargeProj D₁ v₁ σ).comp M.symm.toContinuousLinearMap := by rfl

/-- Equivariance of `homeomorphOfEquivalence` with respect to `UniversalCoverGL2Pos`. -/
theorem homeomorphOfEquivalence_smul (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x))
    (g : Complex.UniversalCoverGL2Pos) (σ : BridgelandStabilitySpace D₁ v₁) :
    homeomorphOfEquivalence Φ M hv (g • σ) = g • homeomorphOfEquivalence Φ M hv σ := by
  refine BridgelandStabilitySpace.ext ?_ (Slicing.ext (funext fun φ ↦ ?_))
  · ext y; rfl
  · ext Y; rfl

/-- Preimage of `stabilityDeterminantWall D₂ v₂ (M x) (M y)` under `homeomorphOfEquivalence`. -/
@[simp, grind =]
theorem preimage_stabilityDeterminantWall_homeomorphOfEquivalence (Φ : D₁ ≌ D₂)
    [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x)) (x y : V₁) :
    homeomorphOfEquivalence Φ M hv ⁻¹' stabilityDeterminantWall D₂ v₂ (M x) (M y) =
      stabilityDeterminantWall D₁ v₁ x y := by
  ext σ; simp [stabilityDeterminantWall_def, determinantWall_def]

/-- Preimage of `stabilityMarginalWall D₂ v₂ (M x) (M y)` under `homeomorphOfEquivalence`. -/
@[simp, grind =]
theorem preimage_stabilityMarginalWall_homeomorphOfEquivalence (Φ : D₁ ≌ D₂)
    [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x)) (x y : V₁) :
    homeomorphOfEquivalence Φ M hv ⁻¹' stabilityMarginalWall D₂ v₂ (M x) (M y) =
      stabilityMarginalWall D₁ v₁ x y := by
  ext σ; simp [stabilityMarginalWall_def, marginalWall_def, determinantWall_def]

/-- Preimage of a finite-wall chamber complement under `homeomorphOfEquivalence`. -/
theorem preimage_stabilityChamberComplement_homeomorphOfEquivalence [DecidableEq V₂]
    (Φ : D₁ ≌ D₂) [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated] (M : V₁ ≃L[ℝ] V₂)
    (hv : ∀ x : TauCeti.TriangulatedK0 D₁,
      v₂ (TauCeti.TriangulatedK0.map Φ.functor x) = M (v₁ x)) (W : Finset (V₁ × V₁)) :
    homeomorphOfEquivalence Φ M hv ⁻¹'
        stabilityChamberComplement D₂ v₂ (W.image fun p ↦ (M p.1, M p.2)) =
      stabilityChamberComplement D₁ v₁ W := by
  ext σ
  simp only [stabilityChamberComplement_def, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion,
    Finset.mem_image, exists_prop, Prod.exists]
  constructor
  · intro h ⟨a, b, hab, hwall⟩
    exact h ⟨M a, M b, ⟨a, b, hab, rfl⟩,
      by simpa [preimage_stabilityDeterminantWall_homeomorphOfEquivalence] using hwall⟩
  · rintro h ⟨_, _, ⟨a, b, hab, heq⟩, hwall⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact h ⟨a, b, hab,
      by simpa [preimage_stabilityDeterminantWall_homeomorphOfEquivalence] using hwall⟩

end BridgelandStabilitySpace

end CrossCategorySlicingAndStability

end NumericalAndStabilityManifoldBridge

/-! ### 4. Calabi–Yau Spherical Grothendieck Twists -/

section SphericalTwistGrothendieckAndStability

universe w v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]

/-- **Unified $d$-Calabi–Yau Spherical Twist Automorphism on `TriangulatedK0`**: for any biadditive
Euler pairing `χ : TriangulatedK0 D →+ TriangulatedK0 D →+ ℤ`, integer `d : ℤ`, and class
`e : TriangulatedK0 D` satisfying `χ x y = (-1)^d χ y x` and `χ e e = 1 + (-1)^d`, the spherical
twist map `x ↦ x - χ e x • e` is an additive automorphism of `TriangulatedK0 D` with explicit
cotwist inverse `y ↦ y - χ y e • e`. -/
def k0SphericalTwistEquiv (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ)
    (d : ℤ) (e : TauCeti.TriangulatedK0 D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ e e = 1 + (d.negOnePow : ℤ)) :
    TauCeti.TriangulatedK0 D ≃+ TauCeti.TriangulatedK0 D where
  toFun x := x - χ e x • e
  invFun y := y - χ y e • e
  left_inv x := by
    have hc : χ (x - χ e x • e) e = -(χ e x) := by
      rw [map_sub, AddMonoidHom.sub_apply, map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul,
        hsymm x e, he]
      ring
    dsimp only; rw [hc, neg_zsmul, sub_neg_eq_add, sub_add_cancel]
  right_inv y := by
    have hc : χ e (y - χ y e • e) = -(χ y e) := by
      rw [map_sub, map_zsmul, smul_eq_mul, hsymm e y, he]
      ring
    dsimp only; rw [hc, neg_zsmul, sub_neg_eq_add, sub_add_cancel]
  map_add' x₁ x₂ := by rw [map_add, add_zsmul]; abel

/-- Forward formula `x ↦ x - χ e x • e` for `k0SphericalTwistEquiv`. -/
@[grind =]
theorem k0SphericalTwistEquiv_apply
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (d : ℤ)
    (e : TauCeti.TriangulatedK0 D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ e e = 1 + (d.negOnePow : ℤ)) (x : TauCeti.TriangulatedK0 D) :
    k0SphericalTwistEquiv χ d e hsymm he x = x - χ e x • e := by rfl

/-- Inverse cotwist formula `y ↦ y - χ y e • e` for `k0SphericalTwistEquiv`. -/
@[grind =]
theorem k0SphericalTwistEquiv_symm_apply
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (d : ℤ)
    (e : TauCeti.TriangulatedK0 D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ e e = 1 + (d.negOnePow : ℤ)) (y : TauCeti.TriangulatedK0 D) :
    (k0SphericalTwistEquiv χ d e hsymm he).symm y = y - χ y e • e := by rfl

/-- `k0SphericalTwistEquiv` preserves the Euler pairing `χ` in all Calabi–Yau dimensions `d : ℤ`. -/
theorem k0SphericalTwistEquiv_preserve_pairing
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (d : ℤ)
    (e : TauCeti.TriangulatedK0 D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ e e = 1 + (d.negOnePow : ℤ)) (x y : TauCeti.TriangulatedK0 D) :
    χ (k0SphericalTwistEquiv χ d e hsymm he x) (k0SphericalTwistEquiv χ d e hsymm he y) =
      χ x y := by
  rw [k0SphericalTwistEquiv_apply, k0SphericalTwistEquiv_apply]
  simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply, smul_eq_mul,
    hsymm x e, he]
  ring

/-- In even Calabi–Yau dimension (`Even d`), `k0SphericalTwistEquiv` reflects `e` to `-e`. -/
theorem k0SphericalTwistEquiv_self_even
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) {d : ℤ} (hd : Even d)
    (e : TauCeti.TriangulatedK0 D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ e e = 1 + (d.negOnePow : ℤ)) :
    k0SphericalTwistEquiv χ d e hsymm he e = -e := by
  rw [k0SphericalTwistEquiv_apply, he, Int.negOnePow_even d hd, Units.val_one]
  norm_num; abel

/-- In even Calabi–Yau dimension (`Even d`), `k0SphericalTwistEquiv` is an involution. -/
theorem k0SphericalTwistEquiv_involutive_even
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) {d : ℤ} (hd : Even d)
    (e : TauCeti.TriangulatedK0 D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ e e = 1 + (d.negOnePow : ℤ)) :
    Function.Involutive (k0SphericalTwistEquiv χ d e hsymm he) := fun x ↦ by
  have heq : k0SphericalTwistEquiv χ d e hsymm he (k0SphericalTwistEquiv χ d e hsymm he x) =
      (k0SphericalTwistEquiv χ d e hsymm he).symm (k0SphericalTwistEquiv χ d e hsymm he x) := by
    let y := k0SphericalTwistEquiv χ d e hsymm he x
    rw [k0SphericalTwistEquiv_apply, k0SphericalTwistEquiv_symm_apply, hsymm y e,
      Int.negOnePow_even d hd, Units.val_one, one_mul]
  rw [heq, AddEquiv.symm_apply_apply]

/-- In odd Calabi–Yau dimension (`Odd d`), `k0SphericalTwistEquiv` fixes `e` (`T_e(e) = e`). -/
theorem k0SphericalTwistEquiv_self_odd
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) {d : ℤ} (hd : Odd d)
    (e : TauCeti.TriangulatedK0 D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ e e = 1 + (d.negOnePow : ℤ)) :
    k0SphericalTwistEquiv χ d e hsymm he e = e := by
  rw [k0SphericalTwistEquiv_apply, he, Int.negOnePow_odd d hd, Units.val_neg, Units.val_one]
  simp

/-- Descent of `k0SphericalTwistEquiv` to an additive automorphism of
`NumericalGrothendieckGroup χ`. -/
def numericalSphericalTwistEquiv
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (d : ℤ)
    (e : TauCeti.TriangulatedK0 D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ e e = 1 + (d.negOnePow : ℤ)) :
    NumericalGrothendieckGroup χ ≃+ NumericalGrothendieckGroup χ := by
  let s := k0SphericalTwistEquiv χ d e hsymm he
  refine QuotientAddGroup.congr (numericalRadical χ) (numericalRadical χ) s ?_
  ext z
  simp only [AddSubgroup.mem_map, mem_numericalRadical_iff]
  refine ⟨fun ⟨x, ⟨hxL, hxR⟩, hxz⟩ ↦ ?_, fun ⟨hzL, hzR⟩ ↦ ?_⟩
  · subst hxz
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · change χ (s x) y = 0
      rw [← s.apply_symm_apply y, k0SphericalTwistEquiv_preserve_pairing]; exact hxL _
    · change χ y (s x) = 0
      rw [← s.apply_symm_apply y, k0SphericalTwistEquiv_preserve_pairing]; exact hxR _
  · refine ⟨s.symm z, ⟨fun y ↦ ?_, fun y ↦ ?_⟩, s.apply_symm_apply z⟩
    · rw [← k0SphericalTwistEquiv_preserve_pairing χ d e hsymm he, s.apply_symm_apply]; exact hzL _
    · rw [← k0SphericalTwistEquiv_preserve_pairing χ d e hsymm he, s.apply_symm_apply]; exact hzR _

/-- Action of `numericalSphericalTwistEquiv` on numerical object classes. -/
@[grind =]
theorem numericalSphericalTwistEquiv_numericalClass
    (χ : TauCeti.TriangulatedK0 D →+ TauCeti.TriangulatedK0 D →+ ℤ) (d : ℤ) (E₀ : D)
    (hsymm : ∀ x y : TauCeti.TriangulatedK0 D, χ x y = (d.negOnePow : ℤ) * χ y x)
    (he : χ (TauCeti.TriangulatedK0.of E₀) (TauCeti.TriangulatedK0.of E₀) = 1 + (d.negOnePow : ℤ))
    (X : D) :
    numericalSphericalTwistEquiv χ d (TauCeti.TriangulatedK0.of E₀) hsymm he
        (numericalClass χ X) =
      numericalClass χ X -
        χ (TauCeti.TriangulatedK0.of E₀) (TauCeti.TriangulatedK0.of X) • numericalClass χ E₀ := by
  rw [numericalClass_def, numericalClass_def, numericalGrothendieckMk_def,
    numericalSphericalTwistEquiv, ← map_zsmul, ← map_sub]; rfl
end SphericalTwistGrothendieckAndStability
end PaperLib.CategoryTheory.Triangulated

/-! ### 5. Authentic Witnesses & $d = 0$ Spherical-Twist Sharpness under Standard Lean Axioms -/

namespace PaperLib.CategoryTheory.Triangulated
section WitnessesAndSharpness
attribute [local instance] HasDerivedCategory.standard

/-- Local `EssentiallySmall` instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRatBridge :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) := essentiallySmallSelf.{0} _

/-- Orthogonal reflection `(u₀, u₁, u₂) ↦ (-u₀, -u₁, u₂)` on `EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def shiftChargeIsometry :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦
        (-u 0) • EuclideanSpace.single 0 1 + (-u 1) • EuclideanSpace.single 1 1 +
          (u 2) • EuclideanSpace.single 2 1
      map_add' := fun u w ↦ by simp only [PiLp.add_apply, neg_add, add_smul]; abel
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add]
        rw [← mul_neg, ← mul_neg, mul_smul, mul_smul, mul_smul] }
  have hinv : Function.Involutive f := fun u ↦ by ext i; fin_cases i <;> simp [f]
  exact
    { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
      norm_map' := fun u ↦ by
        change ‖f u‖ = ‖u‖
        have hsq : ‖f u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
            Fin.sum_univ_three]; simp [f]
        exact (sq_eq_sq₀ (norm_nonneg (f u)) (norm_nonneg u)).mp hsq }

/-- **Non-Identity Isometric Autoequivalence Witness on `Stab_v(D^b(FGMod_ℚ))` under Standard Lean
Axioms**: the shift autoequivalence `shiftEquiv _ 1` (`E ↦ E⟦1⟧`) induces an exact `IsometryEquiv`
moving `boundedDerivedRatStabilityPoint` to a distinct stability condition. -/
private theorem boundedDerivedRat_shift_stabilityIsometry_witness :
    let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
    ∃ e : BridgelandStabilitySpace D boundedDerivedRatEuclideanMap ≃ᵢ
        BridgelandStabilitySpace D boundedDerivedRatEuclideanMap,
      e boundedDerivedRatStabilityPoint ≠ boundedDerivedRatStabilityPoint := by
  let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
  let Φ : D ≌ D := CategoryTheory.shiftEquiv D (1 : ℤ)
  let _ : Φ.functor.CommShift ℤ := TauCeti.shiftFunctorCommShift D (1 : ℤ)
  have _ : Φ.functor.IsTriangulated :=
    ⟨fun T hT ↦ Pretriangulated.isomorphic_distinguished _
      (Pretriangulated.Triangle.shift_distinguished T hT (1 : ℤ)) _
      (TauCeti.shiftFunctorMapTriangleIso D (1 : ℤ) T)⟩
  have hv : ∀ x : TauCeti.TriangulatedK0 D,
      boundedDerivedRatEuclideanMap (TauCeti.TriangulatedK0.map Φ.functor x) =
        shiftChargeIsometry (boundedDerivedRatEuclideanMap x) := by
    intro x
    induction x using TauCeti.TriangulatedK0.induction_on with
    | zero => simp
    | of E =>
      rw [TauCeti.TriangulatedK0.map_of]
      change boundedDerivedRatEuclideanMap (TauCeti.TriangulatedK0.of (E⟦(1 : ℤ)⟧)) = _
      rw [TauCeti.TriangulatedK0.of_shift_one, map_neg]
      let x₀ := TauCeti.TriangulatedK0.of E
      let z := boundedDerivedRatPreStability.charge x₀
      have hmap : boundedDerivedRatEuclideanMap x₀ =
          z.re • EuclideanSpace.single 0 1 + z.im • EuclideanSpace.single 1 1 := rfl
      rw [hmap]; ext i; fin_cases i <;> simp [shiftChargeIsometry]
    | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
    | neg a iha => rw [map_neg, map_neg, map_neg, map_neg, iha]
  let eIso := BridgelandStabilitySpace.isometryEquivOfEquivalence Φ shiftChargeIsometry hv
  refine ⟨eIso, fun heq ↦ ?_⟩
  let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hZ := congrArg (fun σ ↦ σ.linearCharge u₀) heq
  have hu₀_charge : boundedDerivedRatEuclideanCharge u₀ = 1 := by
    change ((Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
      (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj 1) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)) u₀ = 1
    simp [u₀]
  have hlhs : (eIso boundedDerivedRatStabilityPoint).linearCharge u₀ = -1 := by
    change boundedDerivedRatEuclideanCharge (shiftChargeIsometry.symm u₀) = -1
    have hsymm : shiftChargeIsometry.symm u₀ = -u₀ := by
      apply shiftChargeIsometry.injective
      ext i; fin_cases i <;> simp [shiftChargeIsometry, u₀]
    rw [hsymm, map_neg, hu₀_charge]
  have hrhs : boundedDerivedRatStabilityPoint.linearCharge u₀ = 1 := hu₀_charge
  rw [hlhs, hrhs] at hZ; norm_num at hZ

/-- `ℚ[0]` is `0`-spherical in `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` with respect to the
identity twist. -/
private lemma isSpherical_zero_ratSingleZero :
    let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
    let E₀ : D := (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj
      (FGModuleCat.of ℚ ℚ)
    PaperLib.CategoryTheory.IsSpherical ℚ 0 (𝟭 D) E₀ := by
  let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
  let F := TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0
  let V := FGModuleCat.of ℚ ℚ
  let E₀ : D := F.obj V
  have _ : (DerivedCategory.Bounded.ι (C := FGModuleCat.{0} ℚ)).Linear ℚ := ⟨fun _ _ ↦ rfl⟩
  have _ : F.Linear ℚ := ⟨fun f c ↦ ObjectProperty.hom_ext _
    (Functor.map_smul (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0) c f)⟩
  have _ : F.Full :=
    { map_surjective := fun f ↦
        let ⟨g, hg⟩ := (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).map_surjective f.hom
        ⟨g, ObjectProperty.hom_ext _ hg⟩ }
  have _ : F.Faithful :=
    { map_injective := fun h ↦
        (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).map_injective
          (congrArg DerivedCategory.Bounded.ι.map h) }
  have h1 : Module.finrank ℚ (E₀ ⟶ E₀) = 1 := by
    let e : (E₀ ⟶ E₀) ≃ₗ[ℚ] ℚ :=
      (F.homLinearEquiv ℚ V V).symm.trans
        { toFun := fun f ↦ f.hom.hom (1 : ℚ)
          invFun := fun q ↦ FGModuleCat.ofHom (LinearMap.lsmul ℚ ℚ q)
          left_inv := fun f ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
            simpa [mul_comm] using (f.hom.hom.map_smul x (1 : ℚ)).symm
          right_inv := fun q ↦ mul_one q
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  have hvan : ∀ i : ℤ, i ≠ 0 → ∀ f : E₀ ⟶ E₀⟦i⟧, f = 0 := fun i hi f ↦ by
    apply DerivedCategory.Bounded.ι.map_injective
    rw [Functor.map_zero]
    let α := (DerivedCategory.Bounded.ι.commShiftIso i).hom.app E₀
    rw [← cancel_mono α, zero_comp]
    let g : (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj V ⟶
        ((DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj V)⟦i⟧ :=
      DerivedCategory.Bounded.ι.map f ≫ α
    change g = 0
    rcases lt_trichotomy i 0 with hneg | rfl | hpos
    · let e : ((DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj V)⟦i⟧ ≅
          (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) (-i)).obj V :=
        ((DerivedCategory.singleFunctors (FGModuleCat.{0} ℚ)).shiftIso i (-i) 0 (by omega)).app V
      have _ : (((DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).obj V)⟦i⟧).IsGE (-i) :=
        DerivedCategory.TStructure.t.isGE_of_iso e.symm (-i)
      exact DerivedCategory.TStructure.t.zero g 0 (-i) (by omega)
    · exact False.elim (hi rfl)
    · let _ : HasExt.{1} (FGModuleCat.{0} ℚ) :=
        hasExt_of_hasDerivedCategory (FGModuleCat.{0} ℚ)
      have _ : Projective V := FGModuleCat.projective ℚ V
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = ((m + 1 : ℕ) : ℤ) := ⟨(i - 1).toNat, by omega⟩
      obtain ⟨x, hx⟩ :=
        (Abelian.Ext.homAddEquiv (C := FGModuleCat.{0} ℚ) (X := V) (Y := V)
          (n := m + 1)).surjective (g : ShiftedHom _ _ ((m + 1 : ℕ) : ℤ))
      have hx0 : x = 0 := Abelian.Ext.eq_zero_of_projective x
      rw [hx0, map_zero] at hx
      exact hx.symm
  have hExc : _root_.CategoryTheory.IsExceptional ℚ E₀ :=
    (isExceptional_iff_finrank_eq_one ℚ E₀).mpr ⟨h1, hvan⟩
  exact PaperLib.CategoryTheory.IsExceptional.isSpherical_zero hExc ⟨Iso.refl _⟩

/-- **Unconditional Dimension-`0` Sharpness Counterexample for Seidel–Thomas Spherical Twist
Autoequivalence under Standard Lean Axioms**: in `D = DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`,
`E₀ = (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj
(FGModuleCat.of ℚ ℚ)` (`ℚ[0]`) satisfies `IsSpherical ℚ 0 (𝟭 D) E₀`, yet
`homEulerPairing ℚ E₀ E₀ = 1` and there exists NO shift-commuting triangulated equivalence
`T : D ≌ D` satisfying `[T(F)] = [F] - χ(E₀, F) • [E₀]` for all `F : D` (proving `0 < d` in the
Seidel–Thomas spherical-twist `K₀` formula is indispensable). -/
theorem not_exists_spherical_twist_k0_formula_dim_zero_rat :
    let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
    let E₀ : D := (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj
      (FGModuleCat.of ℚ ℚ)
    PaperLib.CategoryTheory.IsSpherical ℚ 0 (𝟭 D) E₀ ∧
      PaperLib.CategoryTheory.homEulerPairing ℚ E₀ E₀ = 1 ∧
      ¬ ∃ (T : D ≌ D) (_ : T.functor.CommShift ℤ) (_ : T.functor.IsTriangulated),
          ∀ F : D,
            (TauCeti.TriangulatedK0.of (T.functor.obj F) : TauCeti.TriangulatedK0.{1} D) =
              TauCeti.TriangulatedK0.of F -
                PaperLib.CategoryTheory.homEulerPairing ℚ E₀ F •
                  TauCeti.TriangulatedK0.of E₀ := by
  let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
  let E₀ : D := (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj
    (FGModuleCat.of ℚ ℚ)
  have hSph : PaperLib.CategoryTheory.IsSpherical ℚ 0 (𝟭 D) E₀ :=
    isSpherical_zero_ratSingleZero
  have hχ : PaperLib.CategoryTheory.homEulerPairing ℚ E₀ E₀ = 1 := by
    rw [PaperLib.CategoryTheory.homEulerPairing_eq_sum_of_vanish_outside ℚ ({0} : Finset ℤ)
      (fun i hi ↦ by
        rcases Finset.mem_singleton.mp hi with rfl
        let heq : (E₀ ⟶ E₀⟦(0 : ℤ)⟧) ≃ₗ[ℚ] (E₀ ⟶ E₀) :=
          Linear.homCongr ℚ (Iso.refl E₀) ((shiftFunctorZero D ℤ).app E₀)
        have := hSph.1.1
        exact Module.Finite.equiv heq.symm)
      (fun i hi ↦ hSph.2.2.1 i (Finset.notMem_singleton.mp hi) (Finset.notMem_singleton.mp hi)),
      Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_mul, hSph.2.1.2, Nat.cast_one]
  refine ⟨hSph, hχ, ?_⟩
  rintro ⟨T, hCS, hTri, hK0⟩
  let _ := hCS; have _ := hTri
  let _ : T.inverse.CommShift ℤ := T.commShiftInverse ℤ
  have _ : T.CommShift ℤ := T.commShift_of_functor ℤ
  have _ : T.IsTriangulated := Equivalence.IsTriangulated.mk' T hTri
  have hTE₀ : TauCeti.TriangulatedK0.of (T.functor.obj E₀) = 0 := by
    rw [hK0 E₀, hχ, one_zsmul, sub_self]
  have hE₀_zero : (TauCeti.TriangulatedK0.of E₀ : TauCeti.TriangulatedK0 D) = 0 :=
    (TauCeti.TriangulatedK0.mapEquiv T).injective
      (by rw [map_zero, TauCeti.TriangulatedK0.mapEquiv_of]; exact hTE₀)
  have hEq : (TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ))
      (TauCeti.AbelianK0.of (FGModuleCat.of ℚ ℚ)) = TauCeti.TriangulatedK0.of E₀ :=
    TauCeti.AbelianK0.boundedDerivedK0Equiv_of (FGModuleCat.of ℚ ℚ)
  rw [hE₀_zero] at hEq
  have hRk := congrArg (fun a ↦ TauCeti.AbelianK0.finrank ℚ
    ((TauCeti.AbelianK0.boundedDerivedK0Equiv (FGModuleCat.{0} ℚ)).symm a)) hEq
  rw [AddEquiv.symm_apply_apply, map_zero, map_zero, TauCeti.AbelianK0.finrank_of,
    Module.finrank_self, Nat.cast_one] at hRk
  exact one_ne_zero hRk

/-- **Nontriviality of Degree-`0` Categorical Hochschild Cohomology on `D^b(FGMod_ℚ)` under
Standard Lean Axioms**: `categoricalHochschildOne` is nonzero in
`CategoricalHochschildCohomology (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) 0`. -/
theorem nontrivial_categoricalHochschild_zero_boundedDerivedRat :
    Nontrivial
      (CategoricalHochschildCohomology (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) 0) := by
  let D := DerivedCategory.Bounded (FGModuleCat.{0} ℚ)
  refine ⟨categoricalHochschildOne D, 0, fun h10 ↦ ?_⟩
  have hcenter := congrArg (categoricalHochschildZeroEquivCenter ℚ D) h10
  rw [categoricalHochschildZeroEquivCenter_one, map_zero] at hcenter
  have happ := congrArg (fun η : 𝟭 D ⟶ 𝟭 D ↦ η.app boundedDerivedRatLineObj) hcenter
  exact hasSupportProperty_boundedDerivedRatPreStability.1
    ((IsZero.iff_id_eq_zero boundedDerivedRatLineObj).mpr happ)
end WitnessesAndSharpness
end PaperLib.CategoryTheory.Triangulated
