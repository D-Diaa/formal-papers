/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cellular.Bockstein
public import PaperLib.AlgebraicTopology.Cellular.Cochain
public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.AlgebraicTopology.Duality.ThomIsomorphism
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein

import PaperLib.AlgebraicTopology.Cohomology.ThomCoverIsomorphism
import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Cup
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic

/-!
# Cohomology Rings of Projective Spaces via the Gysin Sequence and Mod-Two Bockstein

This module derives the truncated polynomial singular cohomology algebra
`H^*(ℂPⁿ; K) ≃ₐ[K] K[X] / (X^{n+1})` from the Gysin sequence of the tautological line bundle and
`AlgebraicTopology.isThomIsoClass_of_compactSpace`, and constructs the mod-two Bockstein operation
`TopCat.modTwoSqOne` (`Sq¹`) to prove `a ⌣ a = Sq¹ a` and
`H^*(ℝP²; ℤ/2ℤ) ≃ₐ[ℤ/2ℤ] (ℤ/2ℤ)[X] / (X³)`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TopCat.modTwoCohomologyIntegralIso`: natural `ℤ`-module isomorphism comparing `Hⁿ(X; ℤ/2ℤ)`
  with integral-chain cohomology.
* `TopCat.modTwoSqOne`: the degree-`1` mod-two Bockstein operation
  `Sq¹ : H¹(X; ℤ/2ℤ) →ₗ[ZMod 2] H²(X; ℤ/2ℤ)`.
* `AlgebraicTopology.complexProjectiveThomClass`,
  `AlgebraicTopology.complexProjectiveHyperplaneClass`: canonical Thom and degree-`2` hyperplane
  (Euler) classes of the tautological line bundle over `ℂPⁿ`.
* `AlgebraicTopology.complexProjectiveCohomologyAlgEquiv`,
  `AlgebraicTopology.complexProjectiveZeroCohomologyAlgEquiv`,
  `AlgebraicTopology.complexProjectiveLineCohomologyAlgEquiv`,
  `AlgebraicTopology.complexProjectivePlaneCohomologyAlgEquiv`: truncated polynomial cohomology
  algebra isomorphisms `H^*(ℂPⁿ; K) ≃ₐ[K] K[X] / (X^{n+1})` and specializations to `n = 0, 1, 2`.
* `AlgebraicTopology.realProjectivePlaneModTwoGen`,
  `AlgebraicTopology.realProjectivePlaneModTwoCohomologyAlgEquiv`: unique nonzero class in
  `H¹(ℝP²; ℤ/2ℤ)` and the truncated polynomial algebra isomorphism
  `H^*(ℝP²; ℤ/2ℤ) ≃ₐ[ℤ/2ℤ] (ℤ/2ℤ)[X] / (X³)`.

## Main results

* `TopCat.modTwoSqOne_def`, `TopCat.modTwoSqOne_naturality`: unfolding and naturality of `Sq¹`.
* `TopCat.modTwoCohomology_cup_self_eq_modTwoSqOne`: degree-`1` mod-two cup-square Bockstein
  identity `a ⌣ a = Sq¹ a`.
* `TopCat.bijective_modTwoSqOne_of_int_cohomology`: bijectivity of `Sq¹` when `H¹(X; ℤ) = 0`,
  `H³(X; ℤ) = 0`, and `2 • H²(X; ℤ) = 0`.
* `AlgebraicTopology.isThomClass_complexProjectiveThomClass`,
  `AlgebraicTopology.isThomIsoClass_complexProjectiveThomClass`: Thom and Thom-isomorphism
  properties for `complexProjectiveThomClass`.
* `AlgebraicTopology.complexProjectiveHyperplaneClass_def`,
  `AlgebraicTopology.complexProjectiveHyperplaneClass_zero`,
  `AlgebraicTopology.bijective_smul_complexProjectiveHyperplaneClass_pow`,
  `AlgebraicTopology.complexProjectiveHyperplaneClass_pow_succ_eq_zero`,
  `AlgebraicTopology.complexProjectivePlane_hyperplaneClass_cup_self_ne_zero`: free generation of
  `H^{2k}(ℂPⁿ; K)` for `k ≤ n`, vanishing of `x^{n+1}`, and nontriviality of `x²` on `ℂP²`.
* `AlgebraicTopology.complexProjectiveCohomologyAlgEquiv_symm_mk_X`,
  `AlgebraicTopology.complexProjectiveCohomologyAlgEquiv_of_two_hyperplaneClass`: generator action
  of `complexProjectiveCohomologyAlgEquiv`.
* `AlgebraicTopology.bijective_modTwoSqOne_realProjectivePlane`,
  `AlgebraicTopology.realProjectivePlaneModTwoGen_def`,
  `AlgebraicTopology.realProjectivePlaneModTwoGen_ne_zero`,
  `AlgebraicTopology.span_realProjectivePlaneModTwoGen`,
  `AlgebraicTopology.realProjectivePlaneModTwoGen_cup_self_ne_zero`,
  `AlgebraicTopology.span_realProjectivePlaneModTwoGen_cup_self`,
  `AlgebraicTopology.realProjectivePlaneModTwoCohomologyAlgEquiv_symm_mk_X`,
  `AlgebraicTopology.realProjectivePlaneModTwoCohomologyAlgEquiv_of_one_gen`: bijectivity of
  `Sq¹` on `ℝP²`, nontriviality and spanning of `α` and `α ⌣ α`, and generator action of
  `realProjectivePlaneModTwoCohomologyAlgEquiv`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton University Press, 1974,
  `doi:10.1515/9781400881826`.
* G. E. Bredon, *Topology and Geometry*, Springer, 1993, `doi:10.1007/978-1-4757-6848-0`.

## Tags

singular cohomology, cohomology ring, complex projective space, real projective plane,
Gysin sequence, Thom isomorphism, Bockstein, Steenrod square
-/

public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory HomologicalComplex Module Set TauCeti
open scoped DirectSum Polynomial Simplicial Topology.Homotopy

universe w

local notation "tcMap" => TopCat.singularCohomologyMap
local notation "tcCMap" => TopCat.singularCochainComplexMap
local notation "tOf" => TopCat.of
local notation "tHom" => TopCat.ofHom
local notation "mOf" => ModuleCat.of
local notation "cHom" => ConcreteCategory.congr_hom
local notation "Bij" => Function.Bijective
local notation "cComp" => ConcreteCategory.comp_apply
local notation "cId" => ConcreteCategory.id_apply
local notation "cIsoBij" => ConcreteCategory.isIso_iff_bijective
local notation "hFunc" => HomologicalComplex.homologyFunctor
local notation "hMap" => HomologicalComplex.homologyMap
local notation "toSS" => TopCat.toSSet.obj
local notation "im2SE" => intModTwoShortComplex_shortExact
local notation "im2G" => intModTwoShortComplex.g
local notation "cVal" => cochainValuesEquiv
local notation "TLine" => ComplexProjectiveSpace.TautologicalLine
local notation "subZero" => ModuleCat.subsingleton_of_isZero
local notation "tcId" => TopCat.singularCohomologyMap_id
local notation "pX" => Polynomial.X
local notation "cAssoc" => Category.assoc
local notation "tcMapComp" => TopCat.singularCohomologyMap_comp
local notation "cupCochain" => TauCeti.ChainComplex.cupCochain
local notation "cupCycles" => TauCeti.ChainComplex.cupCycles
local notation "iCycCup" => TauCeti.ChainComplex.iCycles_cupCycles
local notation "leSymmApp" => LinearEquiv.apply_symm_apply
local notation "mcHomExt" => ModuleCat.hom_ext
local notation "lmExt" => LinearMap.ext
local notation "mcMono" => ModuleCat.mono_iff_injective
local notation "mcComp" => ModuleCat.comp_apply
local notation "mOf2" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "mOfZ" => ModuleCat.of ℤ ℤ
local notation "mOfZ2" => ModuleCat.of ℤ (ZMod 2)

private abbrev tcM (k : Type w) [CommRing k] (m : ModuleCat.{w} k) {X Y : TopCat.{w}} :=
  TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := m) (X := X) (Y := Y)

private abbrev lUi (k : Type) [CommRing k] := (λ_ (𝟙_ (ModuleCat.{0} k))).inv

private abbrev lUh (k : Type) [CommRing k] := (λ_ (𝟙_ (ModuleCat.{0} k))).hom

private abbrev cChain2 (x : TopCat.{0}) := TopCat.singularCochainComplex mOf2 (ZMod 2) mOf2 x

private abbrev cChainZ2 (x : TopCat.{0}) := TopCat.singularCochainComplex mOfZ ℤ mOfZ2 x

private abbrev cCoh2 (x : TopCat.{0}) := TopCat.singularCohomology mOf2 (ZMod 2) mOf2 x

private abbrev cCohZ2 (x : TopCat.{0}) := TopCat.singularCohomology mOfZ ℤ mOfZ2 x

private abbrev tcCohK (X : TopCat.{w}) (K : Type w) [CommRing K] (n : ℕ) :=
  X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n

private abbrev cpTop (n : ℕ) := TopCat.of (ComplexProjectiveSpace n)

private abbrev rpTop2 := TopCat.of (RealProjectiveSpace 2)

namespace TopCat

/-! ### 1. Mod-two Bockstein operation `Sq¹` and the cup-square identity -/

section ModTwoSqOne

private abbrev modTwoRes : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod 2))

private abbrev m2HC := modTwoRes.mapHomologicalComplex (.up ℕ)

private def m2ResIso (X : TopCat.{0}) :
    m2HC.obj (cChain2 X) ≅ X.singularCochainComplex mOf2 ℤ mOf2 :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦
    { hom := ConcreteCategory.ofHom
        (X := modTwoRes.obj ((cChain2 X).X n))
        (Y := (X.singularCochainComplex mOf2 ℤ mOf2).X n)
        { toFun := fun φ ↦ φ
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r φ ↦ mcHomExt <| lmExt fun x ↦ by
            change (r : ZMod 2) • φ.hom x = r • φ.hom x
            exact Int.cast_smul_eq_zsmul (ZMod 2) r (φ.hom x) }
      inv := ConcreteCategory.ofHom
        (X := (X.singularCochainComplex mOf2 ℤ mOf2).X n)
        (Y := modTwoRes.obj ((cChain2 X).X n))
        { toFun := fun φ ↦ φ
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r φ ↦ mcHomExt <| lmExt fun x ↦ by
            change r • φ.hom x = (r : ZMod 2) • φ.hom x
            exact (Int.cast_smul_eq_zsmul (ZMod 2) r (φ.hom x)).symm }
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }) (fun _ _ _ ↦ by ext; rfl)

private def m2ToInt (X : TopCat.{0}) : m2HC.obj (cChain2 X) ≅ cChainZ2 X :=
  m2ResIso X ≪≫ TauCeti.singularCochainComplexIntegralIso (ZMod 2) mOf2 X

/-- Natural `ℤ`-module isomorphism comparing `Hⁿ(X; ℤ/2ℤ)` with integral-chain cohomology. -/
def modTwoCohomologyIntegralIso (X : TopCat.{0}) (n : ℕ) :
    (ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod 2))).obj
        (X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
          (ModuleCat.of (ZMod 2) (ZMod 2)) n) ≅
      X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod 2)) n :=
  ((modTwoRes.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).app (X.singularCochainComplex
    (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)))).symm ≪≫
    HomologicalComplex.homologyMapIso (m2ToInt X) n

local notation "m2Iso" => modTwoCohomologyIntegralIso

private def m2Sq1H (X : TopCat.{0}) : modTwoRes.obj (cCoh2 X 1) ⟶ modTwoRes.obj (cCoh2 X 2) :=
  (m2Iso X 1).hom ≫ X.singularCohomologyBockstein mOfZ ℤ im2SE 1 2 rfl ≫
    hMap (((toSS X).chainComplex mOfZ).linearYonedaObjMap ℤ im2G) 2 ≫ (m2Iso X 2).inv

/-- The degree-`1` mod-two Bockstein operation `Sq¹ : H¹(X; ℤ/2ℤ) →ₗ[ZMod 2] H²(X; ℤ/2ℤ)`. -/
def modTwoSqOne (X : TopCat.{0}) :
    X.modTwoCohomology 1 →ₗ[ZMod 2] X.modTwoCohomology 2 where
  toFun a :=
    let a' : (ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod 2))).obj (X.singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 1) := a
    (X.modTwoCohomologyIntegralIso 2).inv (HomologicalComplex.homologyMap (((TopCat.toSSet.obj
      X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ intModTwoShortComplex.g) 2
      (X.singularCohomologyBockstein (ModuleCat.of ℤ ℤ) ℤ intModTwoShortComplex_shortExact 1 2 rfl
      ((X.modTwoCohomologyIntegralIso 1).hom a')))
  map_add' (a b : X.modTwoCohomology 1) := by
    let a' : modTwoRes.obj (X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) 1) := a
    let b' : modTwoRes.obj (X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) 1) := b
    exact (m2Sq1H X).hom.map_add a' b'
  map_smul' r (a : X.modTwoCohomology 1) := by
    have hr : r = 0 ∨ r = 1 := by revert r; decide
    rcases hr with rfl | rfl
    · have hz := (m2Sq1H X).hom.map_zero
      change (m2Sq1H X).hom ((0 : ZMod 2) • (a : modTwoRes.obj _)) =
        (0 : ZMod 2) • (m2Sq1H X).hom a
      rw [zero_smul, zero_smul]
      exact hz
    · change (m2Sq1H X).hom ((1 : ZMod 2) • (a : modTwoRes.obj _)) =
        (1 : ZMod 2) • (m2Sq1H X).hom a
      rw [one_smul, one_smul]

/-- Definitional unfolding of `TopCat.modTwoSqOne`. -/
theorem modTwoSqOne_def (X : TopCat.{0}) (a : X.modTwoCohomology 1) :
    X.modTwoSqOne a =
      let a' : (ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod 2))).obj
          (X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
            (ModuleCat.of (ZMod 2) (ZMod 2)) 1) := a
      (m2Iso X 2).inv (hMap (((toSS X).chainComplex (mOfZ)).linearYonedaObjMap ℤ im2G) 2
        (X.singularCohomologyBockstein (mOfZ) ℤ im2SE 1 2 rfl ((m2Iso X 1).hom a'))) := by
  rfl

private lemma m2IntHπ (X : TopCat.{0}) (n : ℕ) (ψ : (cChain2 X).cycles n) :
    (m2Iso X n).hom ((cChain2 X).homologyπ n ψ) =
      (cChainZ2 X).homologyπ n
        (cyclesMap (m2ToInt X).hom n ((((cChain2 X).sc n).mapCyclesIso modTwoRes).inv ψ)) := by
  let CZ2 := cChain2 X
  have hsc := cHom (ShortComplex.homologyπ_comp_mapHomologyIso_hom (CZ2.sc n) modTwoRes)
    (((CZ2.sc n).mapCyclesIso modTwoRes).inv ψ)
  simp only [cComp] at hsc
  have hhi : ((CZ2.sc n).mapCyclesIso modTwoRes).hom
      (((CZ2.sc n).mapCyclesIso modTwoRes).inv ψ) = ψ :=
    cHom ((CZ2.sc n).mapCyclesIso modTwoRes).inv_hom_id ψ
  have hmap : modTwoRes.map (CZ2.sc n).homologyπ
      (((CZ2.sc n).mapCyclesIso modTwoRes).hom
        (((CZ2.sc n).mapCyclesIso modTwoRes).inv ψ)) =
      CZ2.homologyπ n ψ := by
    rw [hhi]
    rfl
  rw [hmap] at hsc
  have hinv : ((modTwoRes.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).inv.app CZ2)
      (CZ2.homologyπ n ψ) =
      (m2HC.obj CZ2).homologyπ n (((CZ2.sc n).mapCyclesIso modTwoRes).inv ψ) := by
    let eApp := (modTwoRes.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).app CZ2
    have h1 : eApp.hom ((m2HC.obj CZ2).homologyπ n (((CZ2.sc n).mapCyclesIso modTwoRes).inv ψ)) =
        (CZ2.homologyπ n ψ : (hFunc _ (.up ℕ) n ⋙ modTwoRes).obj CZ2) := by
      change (modTwoRes.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).hom.app CZ2 _ = _
      rw [modTwoRes.mapHomologicalComplexCompHomologyFunctorIso_hom_app (.up ℕ) n CZ2]
      exact hsc
    have h2 := congrArg eApp.inv h1
    let w : (modTwoRes.mapHomologicalComplex (.up ℕ) ⋙
        hFunc (ModuleCat.{0} ℤ) (.up ℕ) n).obj CZ2 :=
      (m2HC.obj CZ2).homologyπ n (((CZ2.sc n).mapCyclesIso modTwoRes).inv ψ)
    have h3 : eApp.inv (eApp.hom w) = w := by
      have h3' := cHom eApp.hom_inv_id w
      rwa [cComp, cId] at h3'
    exact h2.symm.trans h3
  change hMap (m2ToInt X).hom n
      (((modTwoRes.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).inv.app CZ2)
        (CZ2.homologyπ n ψ)) = _
  rw [hinv]
  exact moduleCat_homologyMap_homologyπ ((m2ToInt X).hom) n
    (((CZ2.sc n).mapCyclesIso modTwoRes).inv ψ)

private lemma m2IntVal (X : TopCat.{0}) (n : ℕ) (φ : (cChain2 X).X n) (s : (toSS X) _⦋n⦌) :
    cVal ℤ mOfZ2 (toSS X) n ((m2ToInt X).hom.f n φ) s =
      cVal (ZMod 2) mOf2 (toSS X) n φ s :=
  TauCeti.cochainValuesEquiv_simplicialCochainComplexIntegralIso_hom
    (ZMod 2) mOf2 (toSS X) n φ s

private lemma m2IntNat {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    modTwoRes.map ((TopCat.singularCohomologyMap (R := mOf2) (k := ZMod 2) (M := mOf2)) f n) ≫
        (m2Iso X n).hom =
      (m2Iso Y n).hom ≫ (TopCat.singularCohomologyMap (R := mOfZ) (k := ℤ) (M := mOfZ2)) f n := by
  have h1 : (m2ResIso Y).hom ≫ TopCat.singularCochainComplexMap (R := mOf2) (k := ℤ) (M := mOf2) f =
      m2HC.map (tcCMap f) ≫ (m2ResIso X).hom := by
    ext m φ
    rfl
  have h2 : (m2ToInt Y).hom ≫ TopCat.singularCochainComplexMap (R := mOfZ) (k := ℤ) (M := mOfZ2) f =
      m2HC.map (tcCMap f) ≫ (m2ToInt X).hom := by
    dsimp only [m2ToInt]
    rw [Iso.trans_hom, Iso.trans_hom, cAssoc,
      ← TauCeti.singularCochainComplexIntegralIso_hom_naturality (ZMod 2) mOf2 X f,
      reassoc_of% h1]
  let CX := cChain2 X
  let CY := cChain2 Y
  let cf := TopCat.singularCochainComplexMap (R := mOf2) (k := ZMod 2) (M := mOf2) f
  have hnat :=
    (modTwoRes.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).inv.naturality cf
  have hhom :
      (modTwoRes.mapHomologicalComplex (.up ℕ) ⋙ hFunc (ModuleCat.{0} ℤ) (.up ℕ) n).map cf ≫
          (hFunc (ModuleCat.{0} ℤ) (.up ℕ) n).map (m2ToInt X).hom =
        (hFunc (ModuleCat.{0} ℤ) (.up ℕ) n).map (m2ToInt Y).hom ≫
          (hFunc (ModuleCat.{0} ℤ) (.up ℕ) n).map
            (TopCat.singularCochainComplexMap (R := mOfZ) (k := ℤ) (M := mOfZ2) f) := by
    change hMap (m2HC.map cf) n ≫ hMap (m2ToInt X).hom n =
      hMap (m2ToInt Y).hom n ≫ hMap (tcCMap f) n
    rw [← HomologicalComplex.homologyMap_comp, ← h2, HomologicalComplex.homologyMap_comp]
  change (hFunc (ModuleCat.{0} (ZMod 2)) (.up ℕ) n ⋙ modTwoRes).map cf ≫
      ((modTwoRes.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).inv.app CX ≫
        (hFunc (ModuleCat.{0} ℤ) (.up ℕ) n).map (m2ToInt X).hom) =
    ((modTwoRes.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).inv.app CY ≫
      (hFunc (ModuleCat.{0} ℤ) (.up ℕ) n).map (m2ToInt Y).hom) ≫
      (hFunc (ModuleCat.{0} ℤ) (.up ℕ) n).map
        (TopCat.singularCochainComplexMap (R := mOfZ) (k := ℤ) (M := mOfZ2) f)
  rw [← cAssoc, hnat, cAssoc, hhom, cAssoc]

/-- Naturality of `TopCat.modTwoSqOne` with respect to continuous maps. -/
theorem modTwoSqOne_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (a : Y.modTwoCohomology 1) :
    TopCat.singularCohomologyMap f 2 (Y.modTwoSqOne a) =
      X.modTwoSqOne (TopCat.singularCohomologyMap f 1 a) := by
  rw [modTwoSqOne_def, modTwoSqOne_def]
  let gY := hMap (((toSS Y).chainComplex mOfZ).linearYonedaObjMap ℤ im2G) 2
  let gX := hMap (((toSS X).chainComplex mOfZ).linearYonedaObjMap ℤ im2G) 2
  let a' : modTwoRes.obj (cCoh2 Y 1) := a
  let bY := Y.singularCohomologyBockstein mOfZ ℤ im2SE 1 2 rfl ((m2Iso Y 1).hom a')
  apply (mcMono (m2Iso X 2).hom).1 inferInstance
  have hcancel (z : cCohZ2 X 2) : (m2Iso X 2).hom ((m2Iso X 2).inv z) = z :=
    cHom (m2Iso X 2).inv_hom_id z
  rw [hcancel]
  let y₂ : modTwoRes.obj (cCoh2 Y 2) := (m2Iso Y 2).inv (gY bY)
  have h2 := cHom (m2IntNat f 2) y₂
  rw [cComp, cComp] at h2
  have hcancelY : (m2Iso Y 2).hom y₂ = gY bY := cHom (m2Iso Y 2).inv_hom_id (gY bY)
  rw [hcancelY] at h2
  have hL : (m2Iso X 2).hom
      ((TopCat.singularCohomologyMap (R := mOf2) (k := ZMod 2) (M := mOf2)) f 2 y₂) =
      (TopCat.singularCohomologyMap (R := mOfZ) (k := ℤ) (M := mOfZ2)) f 2 (gY bY) := h2
  rw [hL]
  have hgNat : gY ≫ tcMap f 2 = tcMap f 2 ≫ gX := by
    rw [TopCat.singularCohomologyMap, TopCat.singularCohomologyMap,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    exact ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map ℤ
      (SSet.chainComplexMap (TopCat.toSSet.map f) mOfZ) im2G
  have hBockNat := cHom (TopCat.singularCohomologyBockstein_naturality mOfZ ℤ im2SE f 1 2 rfl)
    ((m2Iso Y 1).hom a')
  have hBockStep :
      tcMap f 2 (Y.singularCohomologyBockstein mOfZ ℤ im2SE 1 2 rfl ((m2Iso Y 1).hom a')) =
        X.singularCohomologyBockstein mOfZ ℤ im2SE 1 2 rfl
          (tcMap f 1 ((m2Iso Y 1).hom a')) := by
    rw [← cComp, hBockNat, cComp]
  have hLHS : tcMap f 2 (gY bY) =
      gX (X.singularCohomologyBockstein mOfZ ℤ im2SE 1 2 rfl
        (tcMap f 1 ((m2Iso Y 1).hom a'))) := by
    rw [← cComp, hgNat, cComp]
    exact congrArg gX hBockStep
  have h1 := cHom (m2IntNat f 1) a'
  rw [cComp, cComp] at h1
  have h1' : (TopCat.singularCohomologyMap (R := mOfZ) (k := ℤ) (M := mOfZ2)) f 1
        ((m2Iso Y 1).hom a') =
      (m2Iso X 1).hom
        ((TopCat.singularCohomologyMap (R := mOf2) (k := ZMod 2) (M := mOf2)) f 1 a') :=
    h1.symm
  rw [hLHS, h1']

/-- **Mod-two cup-square Bockstein identity**: `a ⌣ a = Sq¹ a` for every `a ∈ H¹(X; ℤ/2ℤ)`. -/
theorem modTwoCohomology_cup_self_eq_modTwoSqOne (X : TopCat.{0}) (a : X.modTwoCohomology 1) :
    X.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom 1 1 2 rfl a a =
      X.modTwoSqOne a := by
  -- Step 1: Represent `a` by a `1`-cocycle and lift it to a `{0, 1}`-valued integral cochain.
  let SX := toSS X
  let S := X.singularCochainComplexCoefficientShortComplex mOfZ ℤ intModTwoShortComplex
  let C2 := cChain2 X
  let vZ := cVal ℤ mOfZ SX
  let vZ2 := cVal ℤ mOfZ2 SX
  let v2 := cVal (ZMod 2) mOf2 SX
  obtain ⟨α, rfl⟩ := C2.moduleCat_homologyπ_surjective 1 a
  let v : SX _⦋1⦌ → ZMod 2 := v2 1 (C2.iCycles 1 α)
  have hdv (τ : SX _⦋2⦌) : v (SX.δ 0 τ) - v (SX.δ 1 τ) + v (SX.δ 2 τ) = 0 := by
    have h0 := congrFun (congrArg (v2 2) (C2.moduleCat_d_iCycles_apply 1 2 α)) τ
    change v2 2 ((SX.chainComplex mOf2).linearYonedaObj (ZMod 2) mOf2 |>.d 1 2 (C2.iCycles 1 α)) τ =
      v2 2 0 τ at h0
    rw [cochainValuesEquiv_linearYonedaObj_d (ZMod 2) mOf2 SX 1 (C2.iCycles 1 α) τ, map_zero] at h0
    rw [Pi.zero_apply, Fin.sum_univ_three] at h0
    simpa [v, sub_eq_add_neg, add_assoc] using h0
  let x₂ : S.X₂.X 1 := (vZ 1).symm (fun σ ↦ ((v σ).val : ℤ))
  let y₁ : S.X₁.X 2 := (vZ 2).symm (fun τ ↦ (((v (SX.δ 2 τ)).val : ℤ) * ((v (SX.δ 0 τ)).val : ℤ)))
  have hZMod2Id (a0 a1 a2 : ZMod 2) (h : a0 - a1 + a2 = 0) :
      (a0.val : ℤ) - (a1.val : ℤ) + (a2.val : ℤ) = 2 * ((a2.val : ℤ) * (a0.val : ℤ)) := by
    revert a0 a1 a2 h
    decide
  have hS := X.shortExact_singularCochainComplexCoefficientShortComplex mOfZ ℤ im2SE
  -- Step 2: Check `2 • y₁ = d x₂` and `g(x₂) = α`, computing `β(a) = [y₁]`.
  have hf_y₁ : (S.f.f 2).hom y₁ = S.X₂.d 1 2 x₂ := by
    apply (vZ 2).injective
    funext τ
    have hSf : (S.f.f 2).hom y₁ = y₁ ≫ ((2 : ℤ) • 𝟙 mOfZ) :=
      (SX.chainComplex mOfZ).linearYonedaObjMap_f_hom_apply ℤ intModTwoShortComplex.f 2 y₁
    have h2y : vZ 2 ((S.f.f 2).hom y₁) τ = 2 * vZ 2 y₁ τ := by
      rw [hSf, Preadditive.comp_zsmul, Category.comp_id, map_zsmul, Pi.smul_apply]
      rfl
    have hE1 (σ : _) : cVal ℤ mOfZ SX 1 x₂ σ = ((v σ).val : ℤ) :=
      congrFun ((vZ 1).apply_symm_apply _) σ
    have hE2 : vZ 2 y₁ τ = ((v (SX.δ 2 τ)).val : ℤ) * ((v (SX.δ 0 τ)).val : ℤ) :=
      congrFun ((vZ 2).apply_symm_apply _) τ
    have hdx := cochainValuesEquiv_linearYonedaObj_d ℤ mOfZ SX 1 x₂ τ
    rw [h2y, hE2]
    refine Eq.trans ?_ hdx.symm
    rw [Fin.sum_univ_three, hE1, hE1, hE1]
    simpa [sub_eq_add_neg] using (hZMod2Id _ _ _ (hdv τ)).symm
  let z₁ : S.X₁.cycles 2 :=
    S.X₁.moduleCatCyclesMk y₁ 3 (by simp) (hS.d_eq_zero_of_f_eq_d_apply 1 2 x₂ y₁ hf_y₁ 3)
  let z₃ : S.X₃.cycles 1 :=
    cyclesMap (m2ToInt X).hom 1 (((C2.sc 1).mapCyclesIso modTwoRes).inv α)
  have hg_x₂ : (S.g.f 1).hom x₂ = S.X₃.iCycles 1 z₃ := by
    apply (vZ2 1).injective
    funext σ
    have hci : (m2HC.obj C2).iCycles 1 (((C2.sc 1).mapCyclesIso modTwoRes).inv α) =
        C2.iCycles 1 α :=
      cHom (ShortComplex.mapCyclesIso_inv_comp_iCycles (C2.sc 1) modTwoRes) α
    have hRHS : S.X₃.iCycles 1 z₃ = (m2ToInt X).hom.f 1 (C2.iCycles 1 α) := by
      change (cChainZ2 X).iCycles 1
          (cyclesMap (m2ToInt X).hom 1 (((C2.sc 1).mapCyclesIso modTwoRes).inv α)) = _
      rw [(m2HC.obj C2).moduleCat_iCycles_cyclesMap_apply 1 (m2ToInt X).hom _, hci]
    have hSg : (S.g.f 1).hom x₂ = x₂ ≫ im2G :=
      (SX.chainComplex mOfZ).linearYonedaObjMap_f_hom_apply ℤ im2G 1 x₂
    rw [hRHS, m2IntVal, hSg, cochainValuesEquiv_apply, mcComp,
      ← cochainValuesEquiv_apply ℤ mOfZ SX 1 x₂ σ]
    change ((vZ 1 x₂ σ : ℤ) : ZMod 2) = v σ
    rw [congrFun ((cVal ℤ mOfZ SX 1).apply_symm_apply _) σ]
    exact ZMod.natCast_zmod_val (v σ)
  have hBock : X.singularCohomologyBockstein mOfZ ℤ im2SE 1 2 rfl
        ((m2Iso X 1).hom (C2.homologyπ 1 α)) =
      S.X₁.homologyπ 2 z₁ := by
    rw [TopCat.singularCohomologyBockstein_eq_δ mOfZ ℤ X im2SE 1 2 rfl, m2IntHπ]
    refine hS.moduleCat_δ_homologyπ 1 2 (by simp) z₃ x₂ hg_x₂ z₁ ?_
    have hz1 : S.X₁.iCycles 2 z₁ = y₁ :=
      S.X₁.iCycles_moduleCatCyclesMk 2 y₁ 3 (by simp)
        (hS.d_eq_zero_of_f_eq_d_apply 1 2 x₂ y₁ hf_y₁ 3)
    rw [hz1]
    exact hf_y₁
  -- Step 3: Compare the mod-`2` reduction of `y₁` with the Alexander–Whitney cup square `α ⌣ α`.
  rw [modTwoSqOne_def]
  change X.singularCup (ZMod 2) (lUi (ZMod 2)) (lUh (ZMod 2)) 1 1 2 rfl
      (C2.homologyπ 1 α) (C2.homologyπ 1 α) =
    (m2Iso X 2).inv (hMap ((SX.chainComplex mOfZ).linearYonedaObjMap ℤ im2G) 2
      (X.singularCohomologyBockstein mOfZ ℤ im2SE 1 2 rfl ((m2Iso X 1).hom (C2.homologyπ 1 α))))
  rw [hBock]
  change X.singularCup (ZMod 2) (lUi (ZMod 2)) (lUh (ZMod 2)) 1 1 2 rfl
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).homologyπ 1 α)
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).homologyπ 1 α) =
    (m2Iso X 2).inv (hMap S.g 2 (S.X₁.homologyπ 2 z₁))
  rw [TopCat.singularCup_homologyπ]
  apply (mcMono (m2Iso X 2).hom).1 inferInstance
  have hcancel :
      (m2Iso X 2).hom ((m2Iso X 2).inv (hMap S.g 2 (S.X₁.homologyπ 2 z₁))) =
        hMap S.g 2 (S.X₁.homologyπ 2 z₁) :=
    cHom (m2Iso X 2).inv_hom_id _
  refine Eq.trans ?_ hcancel.symm
  have hLHS : (m2Iso X 2).hom ((cChain2 X).homologyπ 2 _) =
      (cChainZ2 X).homologyπ 2
        (cyclesMap (m2ToInt X).hom 2 ((((cChain2 X).sc 2).mapCyclesIso modTwoRes).inv
          (cupCycles (ZMod 2) (X.alexanderWhitneyDiagonal (lUi (ZMod 2))) (lUh (ZMod 2))
            1 1 2 rfl α α))) :=
    m2IntHπ X 2 _
  have hMapPi : hMap S.g 2 (S.X₁.homologyπ 2 z₁) = S.X₃.homologyπ 2 (cyclesMap S.g 2 z₁) :=
    moduleCat_homologyMap_homologyπ S.g 2 z₁
  refine hLHS.trans (Eq.trans ?_ hMapPi.symm)
  congr 1
  apply S.X₃.moduleCat_iCycles_injective
  apply (vZ2 2).injective
  funext τ
  let cupα : C2.cycles 2 :=
    cupCycles (ZMod 2) (X.alexanderWhitneyDiagonal (lUi (ZMod 2))) (lUh (ZMod 2)) 1 1 2 rfl α α
  have hci2 : (m2HC.obj C2).iCycles 2 (((C2.sc 2).mapCyclesIso modTwoRes).inv cupα) =
      C2.iCycles 2 cupα :=
    cHom (ShortComplex.mapCyclesIso_inv_comp_iCycles (C2.sc 2) modTwoRes) cupα
  have hSg2 : vZ2 2 (S.X₃.iCycles 2 (cyclesMap S.g 2 z₁)) τ = (vZ 2 y₁ τ : ZMod 2) := by
    let z₂ : S.X₂.cycles 2 := z₁
    have hic1 : S.X₂.iCycles 2 z₂ = y₁ :=
      S.X₁.iCycles_moduleCatCyclesMk 2 y₁ 3 (by simp)
        (hS.d_eq_zero_of_f_eq_d_apply 1 2 x₂ y₁ hf_y₁ 3)
    have hic : S.X₃.iCycles 2 (cyclesMap S.g 2 z₂) = (S.g.f 2).hom (S.X₂.iCycles 2 z₂) :=
      S.X₂.moduleCat_iCycles_cyclesMap_apply 2 S.g z₂
    have hSg : (S.g.f 2).hom y₁ = y₁ ≫ im2G :=
      (SX.chainComplex mOfZ).linearYonedaObjMap_f_hom_apply ℤ im2G 2 y₁
    change vZ2 2 (S.X₃.iCycles 2 (cyclesMap S.g 2 z₂)) τ = _
    rw [hic, hic1, hSg, cochainValuesEquiv_apply, mcComp,
      ← cochainValuesEquiv_apply ℤ mOfZ SX 2 y₁ τ]
    rfl
  rw [hSg2]
  have hicC2 :
      S.X₃.iCycles 2 (cyclesMap (m2ToInt X).hom 2 (((C2.sc 2).mapCyclesIso modTwoRes).inv cupα)) =
        (m2ToInt X).hom.f 2
          ((m2HC.obj C2).iCycles 2 (((C2.sc 2).mapCyclesIso modTwoRes).inv cupα)) :=
    (m2HC.obj C2).moduleCat_iCycles_cyclesMap_apply 2 (m2ToInt X).hom _
  rw [hicC2, hci2, m2IntVal, iCycCup, cochainValuesEquiv_apply]
  let α1 : (SX.chainComplex mOf2).X 1 ⟶ mOf2 := C2.iCycles 1 α
  have hcup := cHom (X.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ZMod 2)
    (lUi (ZMod 2)) (lUh (ZMod 2)) 1 1 2 rfl α1 α1 τ) (1 : ZMod 2)
  have hsub2 : SimplexCategory.subinterval 0 1 (by omega : 0 + 1 ≤ 2) = SimplexCategory.δ 2 := by
    ext i : 3
    fin_cases i <;> decide
  have hsub0 : SimplexCategory.subinterval 1 1 (by omega : 1 + 1 ≤ 2) = SimplexCategory.δ 0 := by
    ext i : 3
    fin_cases i <;> decide
  rw [hsub2, hsub0] at hcup
  let y₁' : (SX.chainComplex mOfZ).X 2 ⟶ mOfZ := y₁
  have hαval (j : Fin 3) :
      (SX.ιChainComplex (R := mOf2) ((SX.map (SimplexCategory.δ j).op) τ) ≫ α1) (1 : ZMod 2) =
        v (SX.δ j τ) :=
    (cochainValuesEquiv_apply (ZMod 2) mOf2 SX 1 α1 (SX.δ j τ)).symm
  change (SX.ιChainComplex τ ≫
      cupCochain (ZMod 2) (X.alexanderWhitneyDiagonal (lUi (ZMod 2))) (lUh (ZMod 2))
        1 1 2 rfl α1 α1) (1 : ZMod 2) =
    (vZ 2 y₁' τ : ZMod 2)
  rw [hcup, mcComp, mcComp, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    smul_eq_mul, hαval 2, hαval 0, congrFun ((cVal ℤ mOfZ SX 2).apply_symm_apply _) τ,
    Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Bijectivity of `Sq¹` when `H¹(X; ℤ) = 0`, `H³(X; ℤ) = 0`, and `2 • H²(X; ℤ) = 0`. -/
theorem bijective_modTwoSqOne_of_int_cohomology (X : TopCat.{0})
    (hH1 : IsZero (X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1))
    (hH3 : IsZero (X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 3))
    (h2 : ∀ x : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2, (2 : ℤ) • x = 0) :
    Function.Bijective X.modTwoSqOne := by
  let CX := (toSS X).chainComplex mOfZ
  let β12 := X.singularCohomologyBockstein mOfZ ℤ im2SE 1 2 rfl
  let gMap := hMap (CX.linearYonedaObjMap ℤ im2G) 2
  have h2zero : hMap (CX.linearYonedaObjMap ℤ intModTwoShortComplex.f) 2 = 0 := by
    have hf : CX.linearYonedaObjMap ℤ intModTwoShortComplex.f = (2 : ℤ) • 𝟙 _ := by
      ext m (g : CX.X m ⟶ mOfZ)
      exact (ChainComplex.linearYonedaObjMap_f_hom_apply ℤ _ intModTwoShortComplex.f m g).trans
        (by rw [Preadditive.comp_zsmul, Category.comp_id]; rfl)
    rw [hf]
    change (hFunc (ModuleCat.{0} ℤ) (.up ℕ) 2).map ((2 : ℤ) • 𝟙 _) = 0
    rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
    ext x
    simp only [ModuleCat.hom_zsmul, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact h2 x
  have : Mono β12 :=
    (X.singularCohomology_exact_coefficient₃ mOfZ ℤ im2SE 1 2 rfl).mono_g (hH1.eq_of_src _ _)
  have : Epi β12 :=
    (X.singularCohomology_exact_coefficient₁ mOfZ ℤ im2SE 1 2 rfl).epi_f h2zero
  have hβBij : Bij β12 := (cIsoBij _).1 (isIso_of_mono_of_epi _)
  have : Mono gMap := (X.singularCohomology_exact_coefficient₂ mOfZ ℤ im2SE 2).mono_g h2zero
  have : Epi gMap :=
    (X.singularCohomology_exact_coefficient₃ mOfZ ℤ im2SE 2 3 rfl).epi_f (hH3.eq_of_tgt _ _)
  have hgBij : Bij gMap := (cIsoBij _).1 (isIso_of_mono_of_epi _)
  exact (funext (modTwoSqOne_def X)).symm ▸
    (((cIsoBij (m2Iso X 2).inv).1 inferInstance).comp
      (hgBij.comp (hβBij.comp ((cIsoBij (m2Iso X 1).hom).1 inferInstance))))

end ModTwoSqOne

end TopCat

namespace AlgebraicTopology

/-! ### 2. Shared truncated-polynomial cohomology ring helpers -/

section SharedRingHelpers

private lemma bijTcHomEq {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {K : Type w}
    [CommRing K] (M : ModuleCat.{w} K) (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Bij ((tcM K M) (tHom e.toFun) n) := by
  obtain ⟨H₁⟩ := e.left_inv
  obtain ⟨H₂⟩ := e.right_inv
  have hL : (tcM K M) (tHom e.toFun) n ≫ tcMap (tHom e.invFun) n = 𝟙 _ := by
    rw [← tcMapComp, TopCat.Homotopy.congr_singularCohomologyMap
      (f := tHom e.invFun ≫ tHom e.toFun) (g := 𝟙 (tOf Y)) H₂, tcId]
  have hR : (tcM K M) (tHom e.invFun) n ≫ tcMap (tHom e.toFun) n = 𝟙 _ := by
    rw [← tcMapComp, TopCat.Homotopy.congr_singularCohomologyMap
      (f := tHom e.toFun ≫ tHom e.invFun) (g := 𝟙 (tOf X)) H₁, tcId]
  have : IsIso ((tcM K M) (tHom e.toFun) n) := ⟨tcMap (tHom e.invFun) n, hL, hR⟩
  exact (cIsoBij _).1 this

private lemma bijSmul1 {X : Type} [TopologicalSpace X] (x₀ : X) (K : Type) [CommRing K]
    (φ : (tOf X).singularCohomology (mOf K K) K (mOf K K) 0 ≃ₗ[K] K) :
    Bij (fun c : K ↦ c • (tOf X).singularCohomologyOne K) := by
  let P0 := tOf PUnit.{1}
  let pt : P0 ⟶ tOf X := tHom (ContinuousMap.const PUnit.{1} x₀)
  let evalPt : (tOf X).singularCohomology (mOf K K) K (mOf K K) 0 →ₗ[K] K :=
    (TopCat.singularCohomologyPointEval K P0 0).comp (tcMap pt 0).hom
  have heval1 : evalPt ((tOf X).singularCohomologyOne K) = 1 := by
    change TopCat.singularCohomologyPointEval K P0 0
        (tcMap pt 0 ((tOf X).singularCohomologyOne K)) = 1
    rw [TopCat.singularCohomologyMap_singularCohomologyOne,
      TopCat.singularCohomologyPointEval_zero_one]
  let u : K := φ ((tOf X).singularCohomologyOne K)
  let v : K := evalPt (φ.symm 1)
  have huv : u * v = 1 := by
    have h1 : φ.symm u = (tOf X).singularCohomologyOne K := φ.symm_apply_apply _
    have h2 : evalPt (φ.symm u) = u * v := by
      have : φ.symm u = u • φ.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    rw [← h2, h1, heval1]
  have hEq : (fun c : K ↦ c • (tOf X).singularCohomologyOne K) = φ.symm ∘ (fun c : K ↦ c * u) := by
    funext c
    rw [Function.comp_apply, ← smul_eq_mul, map_smul, LinearEquiv.symm_apply_apply]
  rw [hEq]
  have huv' : v * u = 1 := mul_comm v u ▸ huv
  exact φ.symm.bijective.comp
    ⟨fun a b h ↦ by
        have := congrArg (· * v) h
        simpa [mul_assoc, huv] using this,
      fun y ↦ ⟨y * v, by change (y * v) * u = y; rw [mul_assoc, huv', mul_one]⟩⟩

private lemma ofCupPow {X : TopCat.{0}} (K : Type) [CommRing K] {p : ℕ}
    (a : tcCohK X K p) (k : ℕ) :
    DirectSum.of (fun m ↦ (tcCohK X K m : Type)) (p * k) (X.singularCupPow K a k) =
      (DirectSum.of (fun m ↦ (tcCohK X K m : Type)) p a) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, TopCat.singularCohomologyRing_one]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.mul_zero p) (by
      rw [TopCat.singularCupPow_zero]
      exact heq_of_eq rfl))
  | succ m ih =>
    rw [pow_succ', ← ih, TopCat.singularCohomologyRing_of_mul_of]
    refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.add_comm p (p * m)).symm ?_)
    rw [TopCat.singularCupPow_succ]
    have hEq (d₁ d₂ : ℕ) (hd : d₁ = d₂) (h₁ : p + p * m = d₁) (h₂ : p + p * m = d₂) :
        HEq (X.singularCup K (λ_ _).inv (λ_ _).hom p (p * m) d₁ h₁ a (X.singularCupPow K a m))
          (X.singularCup K (λ_ _).inv (λ_ _).hom p (p * m) d₂ h₂ a
            (X.singularCupPow K a m)) := by
      subst hd
      exact HEq.rfl
    exact hEq _ _ (Nat.add_comm p (p * m)).symm _ _

private lemma tPolyBij {K : Type} [CommRing K] {A : Type} [Ring A] [Algebra K A] {x : A}
    {N : ℕ} (hx : x ^ N = 0) (hcoord : Bij (fun c : Fin N → K ↦ ∑ i : Fin N, c i • x ^ i.val)) :
    Bij (Ideal.Quotient.liftₐ (Ideal.span {(pX : Polynomial K) ^ N}) (Polynomial.aeval x)
      (fun p hp ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
        rw [map_mul, map_pow, Polynomial.aeval_X, hx, zero_mul])) := by
  let I := Ideal.span {(pX : Polynomial K) ^ N}
  let ψ := Ideal.Quotient.liftₐ I (Polynomial.aeval x) (fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    rw [map_mul, map_pow, Polynomial.aeval_X, hx, zero_mul])
  let enc : (Fin N → K) → Polynomial K ⧸ I :=
    fun c ↦ Ideal.Quotient.mk I (∑ i : Fin N, Polynomial.C (c i) * pX ^ i.val)
  have hcomp : ψ ∘ enc = fun c : Fin N → K ↦ ∑ i : Fin N, c i • x ^ i.val := by
    funext c
    simp only [Function.comp_apply, enc, ψ, Ideal.Quotient.liftₐ_apply, map_sum, map_mul,
      map_pow, Algebra.smul_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Polynomial.aeval x (Polynomial.C (c i)) * Polynomial.aeval x pX ^ i.val = _
    rw [Polynomial.aeval_C, Polynomial.aeval_X]
  have hencSurj : Function.Surjective enc := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    let r := p %ₘ ((pX : Polynomial K) ^ N)
    refine ⟨fun i ↦ r.coeff i.val, ?_⟩
    have hsub : p - r ∈ I := by
      have hdiv := Polynomial.modByMonic_add_div p ((pX : Polynomial K) ^ N)
      have hsubEq : p - r = (pX : Polynomial K) ^ N * (p /ₘ (pX ^ N)) := by
        dsimp only [r]
        linear_combination hdiv.symm
      rw [hsubEq]
      exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩
    have hrEq : ∑ i : Fin N, Polynomial.C (r.coeff i.val) * pX ^ i.val = r := by
      ext m
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < N
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro j _ hj
          rw [ite_eq_right]
          exact fun hjeq ↦ hj (Fin.ext hjeq.symm)
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero]
        · rcases Nat.eq_zero_or_pos N with rfl | _
          · simp [r]
          · rcases subsingleton_or_nontrivial K with _ | _
            · exact Subsingleton.elim _ _
            · exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
                (Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow N))
                (le_trans (Polynomial.degree_X_pow_le N)
                  (WithBot.coe_le_coe.2 (Nat.le_of_not_lt hm))))).symm
        · intro j _
          rw [ite_eq_right]
          omega
    change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I p
    rw [hrEq]
    exact (Ideal.Quotient.eq.2 hsub).symm
  have hencBij : Bij enc :=
    ⟨fun c₁ c₂ h ↦
      hcoord.1 ((congrFun hcomp c₁).symm.trans ((congrArg ψ h).trans (congrFun hcomp c₂))),
      hencSurj⟩
  exact (Function.Bijective.of_comp_iff ψ hencBij).1 (hcomp.symm ▸ hcoord)

private def tPolyEquiv {K : Type} [CommRing K] {A : Type} [Ring A] [Algebra K A] {x : A}
    {N : ℕ} (hx : x ^ N = 0) (hcoord : Bij (fun c : Fin N → K ↦ ∑ i : Fin N, c i • x ^ i.val)) :
    A ≃ₐ[K] Polynomial K ⧸ Ideal.span {(pX : Polynomial K) ^ N} :=
  (AlgEquiv.ofBijective (Ideal.Quotient.liftₐ (Ideal.span {(pX : Polynomial K) ^ N})
    (Polynomial.aeval x) (fun p hp ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
        rw [map_mul, map_pow, Polynomial.aeval_X, hx, zero_mul]))
    (tPolyBij hx hcoord)).symm

private lemma tPolySymmX {K : Type} [CommRing K] {A : Type} [Ring A] [Algebra K A] {x : A}
    {N : ℕ} (hx : x ^ N = 0) (hcoord : Bij (fun c : Fin N → K ↦ ∑ i : Fin N, c i • x ^ i.val)) :
    (tPolyEquiv hx hcoord).symm (Ideal.Quotient.mk (Ideal.span {(pX : Polynomial K) ^ N}) pX) =
      x := by
  dsimp only [tPolyEquiv]
  rw [AlgEquiv.symm_symm, AlgEquiv.ofBijective_apply, Ideal.Quotient.liftₐ_apply]
  exact Polynomial.aeval_X x

private lemma cohRingCoordBij {X : TopCat.{0}} (K : Type) [CommRing K] {d N : ℕ} (hd : 0 < d)
    (a : tcCohK X K d)
    (hpow : ∀ k : Fin N, Bij (fun c : K ↦ c • X.singularCupPow K a k.val))
    (hvanish : ∀ m : ℕ, (∀ k : Fin N, m ≠ d * k.val) → IsZero (tcCohK X K m)) :
    let x : X.SingularCohomologyRing K :=
      DirectSum.of (fun m ↦ (tcCohK X K m : Type)) d a
    Bij (fun c : Fin N → K ↦ ∑ i : Fin N, c i • x ^ i.val) := by
  intro x
  have evS (c : Fin N → K) (j : Fin N) :
      (∑ i : Fin N, c i • x ^ i.val) (d * j.val) = c j • X.singularCupPow K a j.val := by
    rw [DirectSum.sum_apply, Finset.sum_eq_single j]
    · rw [← ofCupPow K, DirectSum.smul_apply, DirectSum.of_eq_same]
    · intro i _ hij
      rw [← ofCupPow K, DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (fun h ↦
        hij (Fin.ext (Nat.mul_left_cancel hd h.symm))), smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  refine ⟨fun c₁ c₂ h ↦ funext fun j ↦
    (hpow j).1 ((evS c₁ j).symm.trans ((congrArg (fun w :
      X.SingularCohomologyRing K ↦ w (d * j.val)) h).trans (evS c₂ j))), fun z ↦ ?_⟩
  let c : Fin N → K := fun i ↦ ((hpow i).2 (z (d * i.val))).choose
  refine ⟨c, DirectSum.ext fun m ↦ ?_⟩
  by_cases hm : ∃ k : Fin N, m = d * k.val
  · obtain ⟨k, rfl⟩ := hm
    rw [evS c k]
    exact ((hpow k).2 (z (d * k.val))).choose_spec
  · exact (subZero (hvanish m (fun k hmk ↦ hm ⟨k, hmk⟩))).elim _ _

end SharedRingHelpers

/-! ### 3. Truncated polynomial cohomology ring of `ℂPⁿ` -/

section ComplexProjectiveSpaceRing

local instance instVecBundleTLinePSR (n : ℕ) : VectorBundle ℝ ℂ (TLine n) :=
  VectorBundle.restrictScalars ℝ ℂ ℂ (TLine n)

private lemma exThomTLine (n : ℕ) (K : Type) [CommRing K] :
    ∃ u : (thomPair ℂ (TLine n)).singularCohomology (mOf K K) K (mOf K K) (finrank ℝ ℂ),
      IsThomClass ℂ (TLine n) u :=
  (VectorBundleOrientation.complex ℂ (TLine n)).exists_isThomClass
    (by simp [Complex.finrank_real_complex]) K

/-- Canonical Thom class `u ∈ H²(γₙ¹, (γₙ¹)^\times; K)` for `TautologicalLine n` over `ℂPⁿ`. -/
def complexProjectiveThomClass (n : ℕ) (K : Type) [CommRing K] :
    (thomPair ℂ (ComplexProjectiveSpace.TautologicalLine n)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ ℂ) :=
  (exThomTLine n K).choose

/-- `complexProjectiveThomClass n K` is a Thom class for the tautological line bundle on `ℂPⁿ`. -/
theorem isThomClass_complexProjectiveThomClass (n : ℕ) (K : Type) [CommRing K] :
    IsThomClass ℂ (ComplexProjectiveSpace.TautologicalLine n) (complexProjectiveThomClass n K) :=
  (exThomTLine n K).choose_spec

/-- `complexProjectiveThomClass n K` is a Thom isomorphism class for every `K`-module `M`. -/
theorem isThomIsoClass_complexProjectiveThomClass (n : ℕ) (K : Type) [CommRing K]
    (M : ModuleCat.{0} K) :
    IsThomIsoClass ℂ (ComplexProjectiveSpace.TautologicalLine n) M
      (complexProjectiveThomClass n K) :=
  isThomIsoClass_of_compactSpace ℂ (TLine n) M (isThomClass_complexProjectiveThomClass n K)

/-- Canonical degree-`2` hyperplane/Euler class `x ∈ H²(ℂPⁿ; K)` of `TautologicalLine n`. -/
@[expose] def complexProjectiveHyperplaneClass (n : ℕ) (K : Type) [CommRing K] :
    (TopCat.of (ComplexProjectiveSpace n)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 2 :=
  eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) ℂ (ComplexProjectiveSpace.TautologicalLine n) 2
    (Complex.finrank_real_complex ▸ complexProjectiveThomClass n K)

local notation "cpHyp" => complexProjectiveHyperplaneClass

/-- Definitional unfolding of `AlgebraicTopology.complexProjectiveHyperplaneClass`. -/
theorem complexProjectiveHyperplaneClass_def (n : ℕ) (K : Type) [CommRing K] :
    complexProjectiveHyperplaneClass n K =
      eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) ℂ
        (ComplexProjectiveSpace.TautologicalLine n) 2
        (Complex.finrank_real_complex ▸ complexProjectiveThomClass n K) := rfl

/-- On `ℂP⁰` (a point), the degree-`2` hyperplane class vanishes. -/
@[simp] theorem complexProjectiveHyperplaneClass_zero (K : Type) [CommRing K] :
    complexProjectiveHyperplaneClass 0 K = 0 :=
  (subZero (ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := 0) (mOf K K) (mOf K K)
    (m := 2) (by omega))).elim _ _

private lemma zeroPuncTLine (n : ℕ) (K : Type) [CommRing K] {q : ℕ} (hq : q + 1 ≠ 2 * n + 1) :
    IsZero ((thomPair ℂ (TLine n)).snd.singularCohomology (mOf K K) K (mOf K K) (q + 1)) := by
  let eP := ComplexProjectiveSpace.puncturedTautologicalHomeomorph n
  let hDel : (thomPair ℂ (TLine n)).snd ≃ₜ ↥({0}ᶜ : Set (EuclideanSpace ℂ (Fin (n + 1)))) :=
    { toFun := fun v ↦ ⟨(eP ⟨v.1, mem_zeroSectionCompl.1 v.2⟩).1,
        (eP ⟨v.1, mem_zeroSectionCompl.1 v.2⟩).2⟩
      invFun := fun v ↦ ⟨(eP.symm ⟨v.1, v.2⟩).1, mem_zeroSectionCompl.2 (eP.symm ⟨v.1, v.2⟩).2⟩
      left_inv := fun v ↦ Subtype.ext (congrArg
        (fun z : {x : TotalSpace ℂ (TLine n) // x.2 ≠ 0} ↦ z.1)
        (eP.left_inv ⟨v.1, mem_zeroSectionCompl.1 v.2⟩))
      right_inv := fun v ↦ Subtype.ext (congrArg Subtype.val (eP.right_inv ⟨v.1, v.2⟩))
      continuous_toFun := (continuous_subtype_val.comp
        (eP.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (eP.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  have hdim : finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) =
      finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 2))) := by
    rw [finrank_real_eq_two_mul_finrank_complex, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  let hEquiv : ContinuousMap.HomotopyEquiv (thomPair ℂ (TLine n)).snd (TopCat.sphere.{0} (2 * n +
      1)) :=
    (hDel.toHomotopyEquiv.trans (complSingletonHomotopyEquivSphere 0)).trans
      ((sphereHomeomorphOfFinrankEq hdim).trans Homeomorph.ulift.symm).toHomotopyEquiv
  have : IsIso ((TopCat.singularCohomologyMap (R := mOf K K) (k := K) (M := mOf K K))
      (tHom hEquiv.toFun) (q + 1)) :=
    (cIsoBij _).2 (bijTcHomEq (K := K) (mOf K K) hEquiv (q + 1))
  exact (isZero_singularCohomology_topCatSphere_of_ne K (mOf K K) (2 * n + 1) q hq).of_iso
    (asIso ((TopCat.singularCohomologyMap (R := mOf K K) (k := K) (M := mOf K K))
      (tHom hEquiv.toFun) (q + 1))).symm

private lemma thomIsoCast {B : Type w} [TopologicalSpace B] (F : Type w) [TopologicalSpace F]
    (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [CommRing K]
    (M : ModuleCat.{w} K) {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (u : (thomPair F E).singularCohomology (mOf K K) K (mOf K K) r₁)
    (hu : IsThomIsoClass F E M u) : IsThomIsoClass F E M (h ▸ u) := by
  subst h
  exact hu

private lemma bijCupCPHyp (n : ℕ) (K : Type) [CommRing K] {k : ℕ} (hk : k < n) :
    Bij (fun a : tcCohK (cpTop n) K (2 * k) ↦
      (cpTop n).singularCup K (lUi K) (lUh K) (2 * k) 2 (2 * (k + 1)) (by omega) a
        (cpHyp n K)) := by
  let u₂ := Complex.finrank_real_complex ▸ complexProjectiveThomClass n K
  have hu₂ : IsThomIsoClass ℂ (TLine n) (mOf K K) u₂ :=
    thomIsoCast ℂ (TLine n) (mOf K K) Complex.finrank_real_complex
      (complexProjectiveThomClass n K) (isThomIsoClass_complexProjectiveThomClass n K (mOf K K))
  have hGysEq : ∀ a, (cpTop n).singularCup K (lUi K) (lUh K) (2 * k) 2 (2 * (k + 1)) (by omega) a
      (cpHyp n K) = gysinCupEuler ℂ (TLine n) (mOf K K) (2 * k) (2 * (k + 1)) (by omega) u₂ a :=
    fun a ↦ by
      rw [gysinCupEuler_apply, complexProjectiveHyperplaneClass_def,
        TopCat.singularCup_rightUnitor_eq_leftUnitor]
  have hmono : Mono (gysinCupEuler ℂ (TLine n) (mOf K K) (2 * k) (2 * (k + 1)) (by omega) u₂) :=
    (gysin_exact_connecting ℂ (TLine n) (mOf K K) (n := 2 * k + 1) (q := 2 * k) (m := 2 * (k + 1))
      (by omega) (by omega) hu₂).mono_g ((zeroPuncTLine n K (q := 2 * k) (by omega)).eq_of_src _ _)
  have hepi : Epi (gysinCupEuler ℂ (TLine n) (mOf K K) (2 * k) (2 * (k + 1)) (by omega) u₂) :=
    (gysin_exact_base ℂ (TLine n) (mOf K K) (p := 2 * k) (m := 2 * (k + 1)) (by omega) hu₂).epi_f
      ((zeroPuncTLine n K (q := 2 * k + 1) (by omega)).eq_of_tgt _ _)
  have : IsIso (gysinCupEuler ℂ (TLine n) (mOf K K) (2 * k) (2 * (k + 1)) (by omega) u₂) :=
    isIso_of_mono_of_epi _
  exact (funext hGysEq).symm ▸ (cIsoBij _).1 this

private lemma cupPowComm {X : TopCat.{0}} (K : Type) [CommRing K] (a : tcCohK X K 2) (k : ℕ) :
    X.singularCupPow K a (k + 1) =
      X.singularCup K (lUi K) (lUh K) (2 * k) 2 (2 * (k + 1)) (by omega)
        (X.singularCupPow K a k) a := by
  rw [TopCat.singularCupPow_succ]
  have hβ : (β_ (𝟙_ (ModuleCat.{0} K)) (𝟙_ (ModuleCat.{0} K))).hom ≫ lUh K = lUh K := by
    rw [braiding_tensorUnit_left, ← unitors_inv_equal, cAssoc, Iso.inv_hom_id, Category.comp_id]
  have hcomm := X.singularCup_gradedComm_tensorUnit K hβ (by omega : 2 + 2 * k = 2 * (k + 1)) a
    (X.singularCupPow K a k)
  rw [Even.neg_one_pow ⟨2 * k, by ring⟩, one_smul] at hcomm
  exact hcomm.symm

/-- For `k ≤ n`, cup powers `(complexProjectiveHyperplaneClass n K)^k` freely generate `H^{2k}`. -/
theorem bijective_smul_complexProjectiveHyperplaneClass_pow (n : ℕ) (K : Type) [CommRing K]
    {k : ℕ} (hk : k ≤ n) :
    Function.Bijective (fun c : K ↦
      c • (TopCat.of (ComplexProjectiveSpace n)).singularCupPow K
        (complexProjectiveHyperplaneClass n K) k) := by
  induction k with
  | zero =>
    let e0 := ComplexProjectiveSpace.singularCohomologyEquivSelf (n := n) K (mOf K K) (Nat.zero_le
      n)
    have h0 := bijSmul1 (ComplexProjectiveSpace.basePoint n) K e0
    have hEq0 : (fun c : K ↦ c • (cpTop n).singularCupPow K (cpHyp n K) 0) =
        fun c : K ↦ c • (cpTop n).singularCohomologyOne K := by
      funext c
      rw [TopCat.singularCupPow_zero]
    exact hEq0.symm ▸ h0
  | succ m ih =>
    have hEq : (fun c : K ↦ c • (cpTop n).singularCupPow K (cpHyp n K) (m + 1)) =
        (fun a ↦ (cpTop n).singularCup K (lUi K) (lUh K) (2 * m) 2 (2 * (m + 1)) (by omega) a
          (cpHyp n K)) ∘ (fun c : K ↦ c • (cpTop n).singularCupPow K (cpHyp n K) m) := by
      funext c
      rw [Function.comp_apply, cupPowComm, LinearMap.map_smul₂]
    rw [hEq]
    exact (bijCupCPHyp n K (by omega)).comp (ih (by omega))

/-- The `(n + 1)`-st cup power of `complexProjectiveHyperplaneClass n K` vanishes on `ℂPⁿ`. -/
theorem complexProjectiveHyperplaneClass_pow_succ_eq_zero (n : ℕ) (K : Type) [CommRing K] :
    (TopCat.of (ComplexProjectiveSpace n)).singularCupPow K
      (complexProjectiveHyperplaneClass n K) (n + 1) = 0 :=
  (subZero (ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := n) (mOf K K) (mOf K K)
    (m := 2 * (n + 1)) (by omega))).elim _ _

/-- On `ℂP²`, the cup square of the hyperplane class is nonzero over any nontrivial `K`. -/
theorem complexProjectivePlane_hyperplaneClass_cup_self_ne_zero (K : Type) [CommRing K]
    [Nontrivial K] :
    (TopCat.of (ComplexProjectiveSpace 2)).singularCup K
        (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom 2 2 4 rfl
        (complexProjectiveHyperplaneClass 2 K) (complexProjectiveHyperplaneClass 2 K) ≠ 0 := by
  have hpow2 : (cpTop 2).singularCupPow K (cpHyp 2 K) 2 =
      (cpTop 2).singularCup K (lUi K) (lUh K) 2 2 4 rfl (cpHyp 2 K) (cpHyp 2 K) := by
    rw [TopCat.singularCupPow_succ, TopCat.singularCupPow_succ, TopCat.singularCupPow_zero,
      TopCat.singularCup_singularCohomologyOne_right]
    rfl
  rw [← hpow2]
  intro h0
  exact one_ne_zero ((bijective_smul_complexProjectiveHyperplaneClass_pow 2 K (k := 2)
    (by omega)).1 (show (1 : K) • _ = (0 : K) • _ by rw [one_smul, zero_smul, h0]))

private lemma cpPow0 (n : ℕ) (K : Type) [CommRing K] :
    (DirectSum.of (fun m ↦ (tcCohK (cpTop n) K m : Type)) 2 (cpHyp n K)) ^ (n + 1) = 0 := by
  rw [← ofCupPow K (cpHyp n K) (n + 1), complexProjectiveHyperplaneClass_pow_succ_eq_zero, map_zero]

private lemma cpCoordBij (n : ℕ) (K : Type) [CommRing K] :
    let XCP := cpTop n
    let x : XCP.SingularCohomologyRing K :=
      DirectSum.of (fun m ↦ (tcCohK XCP K m : Type)) 2 (cpHyp n K)
    Bij (fun c : Fin (n + 1) → K ↦ ∑ i : Fin (n + 1), c i • x ^ i.val) :=
  cohRingCoordBij K (by omega) (cpHyp n K)
    (fun k ↦ bijective_smul_complexProjectiveHyperplaneClass_pow n K (Nat.le_of_lt_succ k.2))
    fun m hm ↦ by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hmOdd
      · have hk : ¬ (k < n + 1) := fun hlt ↦ hm ⟨k, hlt⟩ (two_mul k).symm
        exact ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := n) (mOf K K) (mOf K K)
          (m := k + k) (by omega)
      · exact ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := n) (mOf K K) (mOf K K)
          hmOdd

/-- **Singular cohomology ring of `ℂPⁿ`**: `H^*(ℂPⁿ; K) ≃ₐ[K] K[X] / (X^{n+1})`. -/
def complexProjectiveCohomologyAlgEquiv (n : ℕ) (K : Type) [CommRing K] :
    (TopCat.of (ComplexProjectiveSpace n)).SingularCohomologyRing K ≃ₐ[K]
      Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ (n + 1)} :=
  tPolyEquiv (cpPow0 n K) (cpCoordBij n K)

/-- `(complexProjectiveCohomologyAlgEquiv n K).symm` sends `X` to the hyperplane class. -/
@[simp] theorem complexProjectiveCohomologyAlgEquiv_symm_mk_X (n : ℕ) (K : Type) [CommRing K] :
    (complexProjectiveCohomologyAlgEquiv n K).symm
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ (n + 1)}) Polynomial.X) =
      DirectSum.of (fun m ↦
        ((TopCat.of (ComplexProjectiveSpace n)).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) m : Type))
        2 (complexProjectiveHyperplaneClass n K) :=
  tPolySymmX _ _

/-- `complexProjectiveCohomologyAlgEquiv n K` sends the hyperplane class to `X mod (X^{n+1})`. -/
@[simp]
theorem complexProjectiveCohomologyAlgEquiv_of_two_hyperplaneClass (n : ℕ) (K : Type) [CommRing K] :
    complexProjectiveCohomologyAlgEquiv n K
        (DirectSum.of (fun m ↦
          ((TopCat.of (ComplexProjectiveSpace n)).singularCohomology
            (ModuleCat.of K K) K (ModuleCat.of K K) m : Type))
          2 (complexProjectiveHyperplaneClass n K)) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ (n + 1)}) Polynomial.X := by
  rw [← complexProjectiveCohomologyAlgEquiv_symm_mk_X n K, AlgEquiv.apply_symm_apply]

/-- Specialization of `complexProjectiveCohomologyAlgEquiv` to `ℂP⁰`. -/
def complexProjectiveZeroCohomologyAlgEquiv (K : Type) [CommRing K] :
    (TopCat.of (ComplexProjectiveSpace 0)).SingularCohomologyRing K ≃ₐ[K]
      Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 1} :=
  complexProjectiveCohomologyAlgEquiv 0 K

/-- Specialization of `complexProjectiveCohomologyAlgEquiv` to `ℂP¹`. -/
def complexProjectiveLineCohomologyAlgEquiv (K : Type) [CommRing K] :
    (TopCat.of (ComplexProjectiveSpace 1)).SingularCohomologyRing K ≃ₐ[K]
      Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2} :=
  complexProjectiveCohomologyAlgEquiv 1 K

/-- Specialization of `complexProjectiveCohomologyAlgEquiv` to `ℂP²`. -/
def complexProjectivePlaneCohomologyAlgEquiv (K : Type) [CommRing K] :
    (TopCat.of (ComplexProjectiveSpace 2)).SingularCohomologyRing K ≃ₐ[K]
      Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 3} :=
  complexProjectiveCohomologyAlgEquiv 2 K

end ComplexProjectiveSpaceRing

/-! ### 4. Mod-two cohomology algebra of `ℝP²` via `Sq¹` -/

section RealProjectivePlaneRing

/-- On `ℝP²`, `TopCat.modTwoSqOne` is a bijection `H¹(ℝP²; ℤ/2ℤ) ≃ H²(ℝP²; ℤ/2ℤ)`. -/
theorem bijective_modTwoSqOne_realProjectivePlane :
    Function.Bijective (TopCat.of (RealProjectiveSpace 2)).modTwoSqOne := by
  refine TopCat.bijective_modTwoSqOne_of_int_cohomology rpTop2
    (RealProjectiveSpace.isZero_singularCohomology_int_of_odd (N := 2) (k := 1) (by decide)
      (by decide))
    (RealProjectiveSpace.isZero_singularCohomology_int_of_lt (N := 2) (k := 3) (by decide))
    fun x ↦ ?_
  let e := RealProjectiveSpace.singularCohomologyIntLinearEquivOfEven (N := 2) (k := 2) (by decide)
    (by decide) (by decide)
  apply e.injective
  rw [map_zsmul, map_zero]
  change (2 : ℤ) • (e x : ZMod 2) = 0
  rw [zsmul_eq_mul]
  change (0 : ZMod 2) * e x = 0
  exact zero_mul _

/-- The unique nonzero generator `α ∈ H¹(ℝP²; ℤ/2ℤ)`. -/
@[expose] def realProjectivePlaneModTwoGen :
    (TopCat.of (RealProjectiveSpace 2)).modTwoCohomology 1 :=
  (RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero (N := 2) (R := ZMod 2) (by decide)
    (k := 1) (by decide)).symm 1

local notation "rp2Gen" => realProjectivePlaneModTwoGen

/-- Definitional unfolding of `AlgebraicTopology.realProjectivePlaneModTwoGen`. -/
theorem realProjectivePlaneModTwoGen_def :
    realProjectivePlaneModTwoGen =
      (RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero (N := 2) (R := ZMod 2)
        (by decide) (k := 1) (by decide)).symm 1 := rfl

/-- `realProjectivePlaneModTwoGen` is nonzero in `H¹(ℝP²; ℤ/2ℤ)`. -/
theorem realProjectivePlaneModTwoGen_ne_zero : realProjectivePlaneModTwoGen ≠ 0 := by
  intro h
  have h1 := congrArg (RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero (N := 2) (R := ZMod 2)
    (by decide) (k := 1) (by decide)) h
  rw [realProjectivePlaneModTwoGen_def, leSymmApp, map_zero] at h1
  exact one_ne_zero h1

/-- `realProjectivePlaneModTwoGen` spans `H¹(ℝP²; ℤ/2ℤ)` over `ZMod 2`. -/
theorem span_realProjectivePlaneModTwoGen :
    Submodule.span (ZMod 2) {realProjectivePlaneModTwoGen} = ⊤ := by
  let e := RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero (N := 2) (R := ZMod 2)
    (by decide) (k := 1) (by decide)
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_span_singleton.2 ⟨e x, e.injective ?_⟩
  rw [map_smul, realProjectivePlaneModTwoGen_def, leSymmApp, smul_eq_mul, mul_one]

/-- The cup square `α ⌣ α` of `realProjectivePlaneModTwoGen` is nonzero in `H²(ℝP²; ℤ/2ℤ)`. -/
theorem realProjectivePlaneModTwoGen_cup_self_ne_zero :
    (TopCat.of (RealProjectiveSpace 2)).singularCup (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
        1 1 2 rfl realProjectivePlaneModTwoGen realProjectivePlaneModTwoGen ≠ 0 := by
  rw [TopCat.modTwoCohomology_cup_self_eq_modTwoSqOne]
  intro h
  exact realProjectivePlaneModTwoGen_ne_zero
    (bijective_modTwoSqOne_realProjectivePlane.1 (h.trans (map_zero _).symm))

/-- The cup square `α ⌣ α` spans `H²(ℝP²; ℤ/2ℤ)` over `ZMod 2`. -/
theorem span_realProjectivePlaneModTwoGen_cup_self :
    Submodule.span (ZMod 2)
        {(TopCat.of (RealProjectiveSpace 2)).singularCup (ZMod 2)
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
          1 1 2 rfl realProjectivePlaneModTwoGen realProjectivePlaneModTwoGen} = ⊤ := by
  rw [TopCat.modTwoCohomology_cup_self_eq_modTwoSqOne, eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := bijective_modTwoSqOne_realProjectivePlane.2 y
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
    (span_realProjectivePlaneModTwoGen.symm ▸ Submodule.mem_top : x ∈ _)
  exact Submodule.mem_span_singleton.2 ⟨c, (map_smul _ c _).symm⟩

private lemma rp2Pow0 : (DirectSum.of rpTop2.modTwoCohomology 1 rp2Gen) ^ 3 = 0 := by
  rw [← ofCupPow (ZMod 2) rp2Gen 3]
  have h0 : rpTop2.singularCupPow (ZMod 2) rp2Gen 3 = 0 :=
    (subZero (RealProjectiveSpace.isZero_singularCohomology_of_two_eq_zero_of_lt (N := 2)
      (R := ZMod 2) (by decide) (k := 1 * 3) (by omega))).elim _ _
  rw [h0, map_zero]

private lemma rp2CoordBij :
    let XRP := rpTop2
    let x : XRP.ModTwoCohomologyRing := DirectSum.of XRP.modTwoCohomology 1 rp2Gen
    Bij (fun c : Fin 3 → ZMod 2 ↦ ∑ i : Fin 3, c i • x ^ i.val) := by
  have hbij_zmod2 {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {v : V} (hv0 : v ≠ 0)
      (hspan : Submodule.span (ZMod 2) {v} = ⊤) : Bij (fun c : ZMod 2 ↦ c • v) :=
    ⟨fun c₁ c₂ h ↦ by
        have hsub : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
        by_contra hne
        have h0 : (c₁ - c₂) • v = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.2 h
        rw [hsub c₁ c₂ hne, one_smul] at h0
        exact hv0 h0,
      fun y ↦ Submodule.mem_span_singleton.1 (hspan.symm ▸ Submodule.mem_top : y ∈ _)⟩
  refine cohRingCoordBij (ZMod 2) (by omega) rp2Gen (fun k ↦ ?_) fun m hm ↦ ?_
  · fin_cases k
    · simpa only [TopCat.singularCupPow_zero] using bijSmul1
        (RealProjectiveSpace.mk 2 ⟨EuclideanSpace.single 0 1, by simp⟩) (ZMod 2)
        (RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero (N := 2) (R := ZMod 2)
          (by decide) (k := 0) (by decide))
    · have h1 : rpTop2.singularCupPow (ZMod 2) rp2Gen 1 = rp2Gen := by
        rw [TopCat.singularCupPow_one]
        rfl
      simpa only [h1] using hbij_zmod2
        realProjectivePlaneModTwoGen_ne_zero span_realProjectivePlaneModTwoGen
    · have h2 : rpTop2.singularCupPow (ZMod 2) rp2Gen 2 =
          rpTop2.singularCup (ZMod 2) (lUi (ZMod 2)) (lUh (ZMod 2)) 1 1 2 rfl rp2Gen rp2Gen := by
        rw [TopCat.singularCupPow_succ, TopCat.singularCupPow_one]
        rfl
      simpa only [h2] using hbij_zmod2
        realProjectivePlaneModTwoGen_cup_self_ne_zero span_realProjectivePlaneModTwoGen_cup_self
  · have hm3 : ¬ (m < 3) := fun hlt ↦ hm ⟨m, hlt⟩ (one_mul m).symm
    exact RealProjectiveSpace.isZero_singularCohomology_of_two_eq_zero_of_lt (N := 2) (R := ZMod 2)
      (by decide) (k := m) (by omega)

/-- **Mod-two cohomology algebra of `ℝP²`**: `H^*(ℝP²; ℤ/2ℤ) ≃ₐ[ℤ/2ℤ] (ℤ/2ℤ)[X] / (X³)`. -/
def realProjectivePlaneModTwoCohomologyAlgEquiv :
    (TopCat.of (RealProjectiveSpace 2)).ModTwoCohomologyRing ≃ₐ[ZMod 2]
      Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 3} :=
  tPolyEquiv rp2Pow0 rp2CoordBij

/-- `realProjectivePlaneModTwoCohomologyAlgEquiv.symm` sends `X` to the degree-`1` generator. -/
@[simp] theorem realProjectivePlaneModTwoCohomologyAlgEquiv_symm_mk_X :
    realProjectivePlaneModTwoCohomologyAlgEquiv.symm
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 3}) Polynomial.X) =
      DirectSum.of (TopCat.of (RealProjectiveSpace 2)).modTwoCohomology 1
        realProjectivePlaneModTwoGen :=
  tPolySymmX _ _

/-- `realProjectivePlaneModTwoCohomologyAlgEquiv` sends the degree-`1` generator to `X`. -/
@[simp] theorem realProjectivePlaneModTwoCohomologyAlgEquiv_of_one_gen :
    realProjectivePlaneModTwoCohomologyAlgEquiv
        (DirectSum.of (TopCat.of (RealProjectiveSpace 2)).modTwoCohomology 1
          realProjectivePlaneModTwoGen) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 3}) Polynomial.X := by
  rw [← realProjectivePlaneModTwoCohomologyAlgEquiv_symm_mk_X, AlgEquiv.apply_symm_apply]

end RealProjectivePlaneRing

end AlgebraicTopology

end

end
