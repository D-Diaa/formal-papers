/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SingularHomology.ChainUniversalCoefficient
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.Singular.Relative

import PaperLib.AlgebraicTopology.SingularHomology.UniversalCoefficient
import TauCeti.Algebra.Homology.ShortComplex.Splitting

/-!
# The Universal Coefficient Theorem for Relative Singular Homology

Relative simplicial and singular chain complexes are cokernels of monomorphic subcomplex inclusions,
so any additive functor `F : C ⥤ D` preserving coproducts and cokernels commutes canonically with
relative chain complexes (`PaperLib.SSetPair.chainComplexObjMapIso`). Composing the algebraic chain
universal coefficient comparison and `Tor_1` maps
(`PaperLib.AlgebraicTopology.SingularHomology.ChainUniversalCoefficient`) with
`C_•(Y, B; R) ⊗_k M ≅ C_•(Y, B; R ⊗_k M)` yields the **Universal Coefficient Theorem for relative
singular homology** (`TopPair`) over a commutative ring `k`, proved under standard Lean axioms:

1. **Degree zero** (`PaperLib.TopPair.isIso_relSingularUniversalCoefficientMap_zero`,
   `PaperLib.TopPair.relSingularUniversalCoefficientZeroIso`,
   `PaperLib.TopPair.isIso_relSingularUniversalCoefficientUnitMap_zero`): for every topological pair
   `P = (Y, B)` and all `k`-modules `R` and `M`,
   `κ_0(P; R, M) : H_0(Y, B; R) ⊗_k M ⟶ H_0(Y, B; R ⊗_k M)` is a `k`-linear isomorphism, natural
   in `P`, `R`, and `M`.
2. **Hereditary coefficient rings**
   (`PaperLib.TopPair.relSingularUniversalCoefficientShortComplex_shortExact`,
   `PaperLib.TopPair.relSingularUniversalCoefficientUnitShortComplex_shortExact`,
   `PaperLib.TopPair.relSingularUniversalCoefficientSplitting`,
   `PaperLib.TopPair.relSingularUniversalCoefficientUnitSplitting`,
   `PaperLib.TopPair.relSingularUniversalCoefficientUnitBiprodIso`): when every `k`-module has
   projective dimension at most `1`, for every projective `k`-module `R` (and specialized at `R = k`
   via the left unitor `k ⊗_k M ≅ M`) there is a split short exact sequence
   `0 ⟶ H_{m+1}(Y, B; k) ⊗_k M ⟶ H_{m+1}(Y, B; M) ⟶ Tor_1^k(M, H_m(Y, B; k)) ⟶ 0`, natural in
   morphisms of topological pairs and `k`-linear maps of coefficients.

## Main definitions

* `PaperLib.SSetPair.chainComplexObjMapIso`: canonical chain isomorphism
  `F(C_•(Q; R)) ≅ C_•(Q; F(R))` for an additive functor `F` preserving coproducts and cokernels.
* `PaperLib.TopPair.relSingularUniversalCoefficientMap`,
  `PaperLib.TopPair.relSingularUniversalCoefficientUnitMap`: relative singular universal coefficient
  comparison maps and their unit specializations at `R = k`.
* `PaperLib.TopPair.relSingularUniversalCoefficientZeroIso`: bundled degree-zero isomorphism
  `H_0(Y, B; R) ⊗_k M ≅ H_0(Y, B; R ⊗_k M)`.
* `PaperLib.TopPair.relSingularUniversalCoefficientToTor`,
  `PaperLib.TopPair.relSingularUniversalCoefficientUnitToTor`: relative singular `Tor_1`
  projections over hereditary commutative rings.
* `PaperLib.TopPair.relSingularUniversalCoefficientShortComplex`,
  `PaperLib.TopPair.relSingularUniversalCoefficientUnitShortComplex`,
  `PaperLib.TopPair.relSingularUniversalCoefficientShortComplexMap`,
  `PaperLib.TopPair.relSingularUniversalCoefficientUnitShortComplexMap`: relative universal
  coefficient short complexes and their naturality morphisms in pairs and coefficients.
* `PaperLib.TopPair.relSingularUniversalCoefficientSplitting`,
  `PaperLib.TopPair.relSingularUniversalCoefficientUnitSplitting`,
  `PaperLib.TopPair.relSingularUniversalCoefficientUnitBiprodIso`: splittings and direct-sum
  decompositions over hereditary commutative rings.

## Main results

* `PaperLib.SSetPair.map_chainComplexPi_comp_chainComplexObjMapIso_hom`,
  `PaperLib.SSetPair.chainComplexPi_comp_chainComplexObjMapIso_inv`,
  `PaperLib.SSetPair.chainComplexObjMapIso_hom_naturality`,
  `PaperLib.SSetPair.chainComplexObjMapIso_inv_naturality`,
  `PaperLib.SSetPair.chainComplexTensorRightIso_hom_coeff_naturality`,
  `PaperLib.SSetPair.chainComplexTensorRightIso_inv_coeff_naturality`: compatibility with quotient
  projections, pair naturality, and bifunctorial coefficient naturality for relative simplicial
  chains.
* `PaperLib.TopPair.singularHomologyMap_comp_coeffMap`: commutation of pair maps and coefficient
  maps in relative singular homology.
* `PaperLib.TopPair.relSingularUniversalCoefficientMap_naturality`,
  `PaperLib.TopPair.relSingularUniversalCoefficientMap_coeff_naturality`,
  `PaperLib.TopPair.relSingularUniversalCoefficientUnitMap_naturality`: naturality of the relative
  comparison maps in pairs and coefficients.
* `PaperLib.TopPair.isIso_relSingularUniversalCoefficientMap_zero`,
  `PaperLib.TopPair.isIso_relSingularUniversalCoefficientUnitMap_zero`: unconditional degree-zero
  isomorphisms.
* `PaperLib.TopPair.projective_singularChainComplex_X`: projectivity of relative singular chain
  modules for projective coefficients.
* `PaperLib.TopPair.relSingularUniversalCoefficientShortComplex_shortExact`,
  `PaperLib.TopPair.isSplitMono_relSingularUniversalCoefficientMap`,
  `PaperLib.TopPair.relSingularUniversalCoefficientUnitShortComplex_shortExact`,
  `PaperLib.TopPair.isSplitMono_relSingularUniversalCoefficientUnitMap`: short exactness and split
  monomorphism theorems over hereditary commutative rings.

## References

* [H. Cartan and S. Eilenberg, *Homological algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. VI, Section 3, MR77480.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  3, Section 3.A, Theorem 3A.3, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

universal coefficient theorem, relative singular homology, simplicial set pair, Tor functor,
hereditary ring
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe u

namespace PaperLib

namespace SSetPair

section FunctorMap

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasCoproducts.{u} C] [HasCoproducts.{u} D]
  (F : C ⥤ D) [F.Additive] [∀ T : Type u, PreservesColimitsOfShape (Discrete T) F]
  [PreservesColimitsOfShape WalkingParallelPair F]

omit [PreservesColimitsOfShape WalkingParallelPair F] in
private lemma chainComplexObjMapIso_hom_cond (R : C) (Q : _root_.SSetPair.{u}) :
    (F.mapHomologicalComplex (.down ℕ)).map (SSet.chainComplexMap Q.hom R) ≫
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app Q.right ≫
        Q.chainComplexπ (F.obj R)) = 0 := by
  have hnat := (SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality Q.hom
  dsimp at hnat ⊢
  rw [reassoc_of% hnat, _root_.SSetPair.chainComplex_condition, comp_zero]

omit [PreservesColimitsOfShape WalkingParallelPair F] in
private lemma chainComplexObjMapIso_inv_cond (R : C) (Q : _root_.SSetPair.{u}) :
    SSet.chainComplexMap Q.hom (F.obj R) ≫
      ((SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q.right ≫
        (F.mapHomologicalComplex (.down ℕ)).map (Q.chainComplexπ R)) = 0 := by
  have hnat := (SSet.chainComplexFunctorObjCompMapIso F R).inv.naturality Q.hom
  dsimp at hnat ⊢
  rw [reassoc_of% hnat, ← (F.mapHomologicalComplex (.down ℕ)).map_comp,
    _root_.SSetPair.chainComplex_condition, Functor.map_zero, comp_zero]

/-- Relative simplicial chains commute with an additive functor `F : C ⥤ D` preserving coproducts
and cokernels:
`(F.mapHomologicalComplex (.down ℕ)).obj (Q.chainComplex R) ≅ Q.chainComplex (F.obj R)`. -/
def chainComplexObjMapIso (R : C) (Q : _root_.SSetPair.{u}) :
    (F.mapHomologicalComplex (.down ℕ)).obj (Q.chainComplex R) ≅ Q.chainComplex (F.obj R) := by
  let hc₁ := isColimitCoforkMapOfIsColimit' (F.mapHomologicalComplex (.down ℕ))
    (Q.chainComplex_condition R) (Q.isColimitCokernelCoforkChainComplex R)
  let hc₂ := Q.isColimitCokernelCoforkChainComplex (F.obj R)
  obtain ⟨hom, h1⟩ := CokernelCofork.IsColimit.desc' hc₁
    ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app Q.right ≫ Q.chainComplexπ (F.obj R))
    (chainComplexObjMapIso_hom_cond F R Q)
  obtain ⟨inv, h2⟩ := CokernelCofork.IsColimit.desc' hc₂
    ((SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q.right ≫
      (F.mapHomologicalComplex (.down ℕ)).map (Q.chainComplexπ R))
    (chainComplexObjMapIso_inv_cond F R Q)
  dsimp [_root_.SSetPair.cokernelCoforkChainComplex] at hom h1 inv h2
  refine ⟨hom, inv, Cofork.IsColimit.hom_ext hc₁ ?_, Cofork.IsColimit.hom_ext hc₂ ?_⟩
  · dsimp
    rw [reassoc_of% h1, h2, Iso.hom_inv_id_app_assoc, Category.comp_id]
  · dsimp [_root_.SSetPair.cokernelCoforkChainComplex]
    rw [reassoc_of% h2, h1, Iso.inv_hom_id_app_assoc, Category.comp_id]

/-- Compatibility of `PaperLib.SSetPair.chainComplexObjMapIso` with the relative chain quotient
projection `Q.chainComplexπ`. -/
@[reassoc (attr := simp), grind =]
lemma map_chainComplexPi_comp_chainComplexObjMapIso_hom (R : C) (Q : _root_.SSetPair.{u}) :
    (F.mapHomologicalComplex (.down ℕ)).map (Q.chainComplexπ R) ≫
      (chainComplexObjMapIso F R Q).hom =
    (SSet.chainComplexFunctorObjCompMapIso F R).hom.app Q.right ≫ Q.chainComplexπ (F.obj R) := by
  let hc₁ := isColimitCoforkMapOfIsColimit' (F.mapHomologicalComplex (.down ℕ))
    (Q.chainComplex_condition R) (Q.isColimitCokernelCoforkChainComplex R)
  exact (CokernelCofork.IsColimit.desc' hc₁ _ (chainComplexObjMapIso_hom_cond F R Q)).2

/-- Compatibility of `(PaperLib.SSetPair.chainComplexObjMapIso F R Q).inv` with the relative chain
quotient projection `Q.chainComplexπ`. -/
@[reassoc (attr := simp), grind =]
lemma chainComplexPi_comp_chainComplexObjMapIso_inv (R : C) (Q : _root_.SSetPair.{u}) :
    Q.chainComplexπ (F.obj R) ≫ (chainComplexObjMapIso F R Q).inv =
      (SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q.right ≫
        (F.mapHomologicalComplex (.down ℕ)).map (Q.chainComplexπ R) := by
  rw [Iso.comp_inv_eq, Category.assoc, map_chainComplexPi_comp_chainComplexObjMapIso_hom,
    ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Naturality of `(PaperLib.SSetPair.chainComplexObjMapIso F R _).hom` in morphisms of
simplicial-set pairs. -/
@[reassoc]
lemma chainComplexObjMapIso_hom_naturality (R : C) {Q Q' : _root_.SSetPair.{u}} (g : Q ⟶ Q') :
    (F.mapHomologicalComplex (.down ℕ)).map (_root_.SSetPair.chainComplexMap g R) ≫
      (chainComplexObjMapIso F R Q').hom =
    (chainComplexObjMapIso F R Q).hom ≫ _root_.SSetPair.chainComplexMap g (F.obj R) := by
  let hc₁ := isColimitCoforkMapOfIsColimit' (F.mapHomologicalComplex (.down ℕ))
    (Q.chainComplex_condition R) (Q.isColimitCokernelCoforkChainComplex R)
  refine Cofork.IsColimit.hom_ext hc₁ ?_
  dsimp only [CokernelCofork.π_ofπ]
  rw [← (F.mapHomologicalComplex (.down ℕ)).map_comp_assoc,
    ← _root_.SSetPair.chainComplexπ_naturality,
    (F.mapHomologicalComplex (.down ℕ)).map_comp_assoc,
    map_chainComplexPi_comp_chainComplexObjMapIso_hom,
    map_chainComplexPi_comp_chainComplexObjMapIso_hom_assoc]
  have hnat := (SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality g.right
  dsimp at hnat
  rw [reassoc_of% hnat, _root_.SSetPair.chainComplexπ_naturality]

/-- Naturality of `(PaperLib.SSetPair.chainComplexObjMapIso F R _).inv` in morphisms of
simplicial-set pairs. -/
@[reassoc]
lemma chainComplexObjMapIso_inv_naturality (R : C) {Q Q' : _root_.SSetPair.{u}} (g : Q ⟶ Q') :
    _root_.SSetPair.chainComplexMap g (F.obj R) ≫ (chainComplexObjMapIso F R Q').inv =
      (chainComplexObjMapIso F R Q).inv ≫
        (F.mapHomologicalComplex (.down ℕ)).map (_root_.SSetPair.chainComplexMap g R) := by
  rw [Iso.comp_inv_eq, Category.assoc, chainComplexObjMapIso_hom_naturality,
    Iso.inv_hom_id_assoc]

end FunctorMap

section TensorRight

variable {k : Type u} [CommRing k]

/-- Coefficient naturality of `(PaperLib.SSetPair.chainComplexObjMapIso (tensorRight _) _ Q).hom`
in both `φ : R ⟶ R'` and `ψ : M ⟶ M'`. -/
@[reassoc]
lemma chainComplexTensorRightIso_hom_coeff_naturality {R R' M M' : ModuleCat.{u} k}
    (φ : R ⟶ R') (ψ : M ⟶ M') (Q : _root_.SSetPair.{u}) :
    (((tensorRight M).mapHomologicalComplex (.down ℕ)).map
        (((_root_.SSetPair.chainComplexFunctor _).map φ).app Q) ≫
      (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
        (Q.chainComplex R')) ≫
      (chainComplexObjMapIso (tensorRight M') R' Q).hom =
    (chainComplexObjMapIso (tensorRight M) R Q).hom ≫
      ((_root_.SSetPair.chainComplexFunctor _).map (φ ⊗ₘ ψ)).app Q := by
  let hc₁ := isColimitCoforkMapOfIsColimit' ((tensorRight M).mapHomologicalComplex (.down ℕ))
    (Q.chainComplex_condition R) (Q.isColimitCokernelCoforkChainComplex R)
  refine Cofork.IsColimit.hom_ext hc₁ ?_
  dsimp only [CokernelCofork.π_ofπ]
  have hπ1 : ((SSet.chainComplexFunctor (ModuleCat.{u} k)).map φ).app Q.right ≫
      Q.chainComplexπ R' =
    Q.chainComplexπ R ≫ ((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map φ).app Q :=
    congrArg (fun η ↦ η.app Q)
      ((_root_.SSetPair.chainComplexFunctorπ (ModuleCat.{u} k)).naturality φ)
  have hπ2 : ((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (φ ⊗ₘ ψ)).app Q.right ≫
      Q.chainComplexπ (R' ⊗ M') =
    Q.chainComplexπ (R ⊗ M) ≫
      ((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (φ ⊗ₘ ψ)).app Q :=
    congrArg (fun η ↦ η.app Q)
      ((_root_.SSetPair.chainComplexFunctorπ (ModuleCat.{u} k)).naturality (φ ⊗ₘ ψ))
  have hnatψ : (((tensorRight M).mapHomologicalComplex (.down ℕ)).map (Q.chainComplexπ R')) ≫
      (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ) (.down ℕ)).app
        (Q.chainComplex R') =
    (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ) (.down ℕ)).app
        (Q.right.chainComplex R') ≫
      (((tensorRight M').mapHomologicalComplex (.down ℕ)).map (Q.chainComplexπ R')) :=
    (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ)
      (.down ℕ)).naturality (Q.chainComplexπ R')
  have hstep1 : ((tensorRight M).mapHomologicalComplex (.down ℕ)).map (Q.chainComplexπ R) ≫
      ((((tensorRight M).mapHomologicalComplex (.down ℕ)).map
          (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map φ).app Q) ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ) (.down ℕ)).app
          (Q.chainComplex R')) ≫
        (chainComplexObjMapIso (tensorRight M') R' Q).hom) =
    ((((tensorRight M).mapHomologicalComplex (.down ℕ)).map
        (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map φ).app Q.right) ≫
      (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ) (.down ℕ)).app
        (Q.right.chainComplex R')) ≫
      (SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R').hom.app Q.right) ≫
        Q.chainComplexπ (R' ⊗ M') := by
    rw [← Category.assoc, ← Category.assoc,
      ← ((tensorRight M).mapHomologicalComplex (.down ℕ)).map_comp, ← hπ1,
      ((tensorRight M).mapHomologicalComplex (.down ℕ)).map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hnatψ, map_chainComplexPi_comp_chainComplexObjMapIso_hom]; rfl
  have hstep2 : ((tensorRight M).mapHomologicalComplex (.down ℕ)).map (Q.chainComplexπ R) ≫
      ((chainComplexObjMapIso (tensorRight M) R Q).hom ≫
        ((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (φ ⊗ₘ ψ)).app Q) =
    (SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app Q.right ≫
      (Q.chainComplexπ (R ⊗ M) ≫
        ((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (φ ⊗ₘ ψ)).app Q) := by
    rw [← Category.assoc, map_chainComplexPi_comp_chainComplexObjMapIso_hom]
    exact Category.assoc _ _ _
  rw [hstep1, SSet.chainComplexTensorRightIso_hom_coeff_naturality φ ψ Q.right, Category.assoc,
    hπ2, hstep2]

/-- Coefficient naturality of `(PaperLib.SSetPair.chainComplexObjMapIso (tensorRight _) _ Q).inv`
in both `φ : R ⟶ R'` and `ψ : M ⟶ M'`. -/
@[reassoc]
lemma chainComplexTensorRightIso_inv_coeff_naturality {R R' M M' : ModuleCat.{u} k}
    (φ : R ⟶ R') (ψ : M ⟶ M') (Q : _root_.SSetPair.{u}) :
    ((_root_.SSetPair.chainComplexFunctor _).map (φ ⊗ₘ ψ)).app Q ≫
        (chainComplexObjMapIso (tensorRight M') R' Q).inv =
      (chainComplexObjMapIso (tensorRight M) R Q).inv ≫
        ((tensorRight M).mapHomologicalComplex (.down ℕ)).map
          (((_root_.SSetPair.chainComplexFunctor _).map φ).app Q) ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
          (Q.chainComplex R') := by
  rw [Iso.comp_inv_eq, Category.assoc, chainComplexTensorRightIso_hom_coeff_naturality,
    Iso.inv_hom_id_assoc]

end TensorRight

end SSetPair

/-! ### Universal Coefficient Theorem for Relative Singular Homology (`TopPair`) -/

namespace TopPair

open _root_.TopPair (toSSetPair)

section CoefficientPairNaturality

/-- Naturality of coefficient maps in relative singular homology with respect to morphisms of
topological pairs `g : P ⟶ P'`. -/
@[reassoc]
theorem singularHomologyMap_comp_coeffMap {C : Type*} [Category* C] [HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    {R R' : C} (φ : R ⟶ R') (n : ℕ) :
    P.singularHomologyMap g R n ≫
        homologyMap (((_root_.SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P')) n =
      homologyMap (((_root_.SSetPair.chainComplexFunctor C).map φ).app (toSSetPair.obj P)) n ≫
        P.singularHomologyMap g R' n := by
  change homologyMap _ n ≫ homologyMap _ n = homologyMap _ n ≫ homologyMap _ n
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (homologyMap · n)
    (((_root_.SSetPair.chainComplexFunctor C).map φ).naturality (toSSetPair.map g))

end CoefficientPairNaturality

variable {k : Type u} [CommRing k]

section MapsAndDegreeZero

variable (P : _root_.TopPair.{u}) (R M : ModuleCat.{u} k)

/-- **Relative singular universal coefficient comparison map**
`κ_n(P; R, M) : H_n(Y, B; R) ⊗_k M ⟶ H_n(Y, B; R ⊗_k M)` for a topological pair `P = (Y, B)` and
`k`-modules `R` and `M`. -/
def relSingularUniversalCoefficientMap (n : ℕ) :
    P.singularHomology R n ⊗ M ⟶ P.singularHomology (R ⊗ M) n :=
  chainUniversalCoefficientMap (P.singularChainComplex R) M n ≫
    homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).hom n

/-- Definitional expansion of `PaperLib.TopPair.relSingularUniversalCoefficientMap`. -/
lemma relSingularUniversalCoefficientMap_def (n : ℕ) :
    relSingularUniversalCoefficientMap P R M n =
      chainUniversalCoefficientMap (P.singularChainComplex R) M n ≫
        homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).hom n :=
  (rfl)

/-- **Unit-specialized relative singular universal coefficient comparison map**
`κ_n(P; M) : H_n(Y, B; k) ⊗_k M ⟶ H_n(Y, B; M)`, obtained from
`PaperLib.TopPair.relSingularUniversalCoefficientMap` at `R = k` (`𝟙_ (ModuleCat.{u} k)`) via
`λ_ M : k ⊗_k M ≅ M`. -/
def relSingularUniversalCoefficientUnitMap (n : ℕ) :
    P.singularHomology (𝟙_ (ModuleCat.{u} k)) n ⊗ M ⟶ P.singularHomology M n :=
  relSingularUniversalCoefficientMap P (𝟙_ (ModuleCat.{u} k)) M n ≫
    homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M).hom).app
      (toSSetPair.obj P)) n

/-- Definitional expansion of `PaperLib.TopPair.relSingularUniversalCoefficientUnitMap`. -/
lemma relSingularUniversalCoefficientUnitMap_def (n : ℕ) :
    relSingularUniversalCoefficientUnitMap P M n =
      relSingularUniversalCoefficientMap P (𝟙_ (ModuleCat.{u} k)) M n ≫
        homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M).hom).app
          (toSSetPair.obj P)) n :=
  (rfl)

/-- Naturality of `PaperLib.TopPair.relSingularUniversalCoefficientMap` in morphisms of topological
pairs `g : P ⟶ P'`. -/
@[reassoc]
theorem relSingularUniversalCoefficientMap_naturality {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    (R M : ModuleCat.{u} k) (n : ℕ) :
    (P.singularHomologyMap g R n ▷ M) ≫ relSingularUniversalCoefficientMap P' R M n =
      relSingularUniversalCoefficientMap P R M n ≫ P.singularHomologyMap g (R ⊗ M) n := by
  rw [relSingularUniversalCoefficientMap_def, relSingularUniversalCoefficientMap_def]
  have h1 := chainUniversalCoefficientMap_naturality_left (P.singularChainComplexMap g R) M n
  have h2 := SSetPair.chainComplexObjMapIso_hom_naturality (tensorRight M) R (toSSetPair.map g)
  have hhom : homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map
        (P.singularChainComplexMap g R)) n ≫
      homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P')).hom n =
    homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).hom n ≫
      P.singularHomologyMap g (R ⊗ M) n := by
    rw [← homologyMap_comp, h2]
    exact homologyMap_comp _ _ n
  exact (Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans ((_ ≫= hhom).trans (Category.assoc _ _ _).symm)))

/-- Naturality of `PaperLib.TopPair.relSingularUniversalCoefficientMap` in `φ : R ⟶ R'` and
`ψ : M ⟶ M'`. -/
@[reassoc]
theorem relSingularUniversalCoefficientMap_coeff_naturality (P : _root_.TopPair.{u})
    {R R' M M' : ModuleCat.{u} k} (φ : R ⟶ R') (ψ : M ⟶ M') (n : ℕ) :
    (homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map φ).app
        (toSSetPair.obj P)) n ⊗ₘ ψ) ≫
      relSingularUniversalCoefficientMap P R' M' n =
    relSingularUniversalCoefficientMap P R M n ≫
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (φ ⊗ₘ ψ)).app
        (toSSetPair.obj P)) n := by
  rw [relSingularUniversalCoefficientMap_def, relSingularUniversalCoefficientMap_def]
  have h1 := chainUniversalCoefficientMap_naturality
    (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map φ).app (toSSetPair.obj P)) ψ n
  have h2 := SSetPair.chainComplexTensorRightIso_hom_coeff_naturality φ ψ (toSSetPair.obj P)
  have hhom : homologyMap ((((tensorRight M).mapHomologicalComplex (.down ℕ)).map
        (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map φ).app
          (toSSetPair.obj P))) ≫
      (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
        (P.singularChainComplex R')) n ≫
      homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M') R' (toSSetPair.obj P)).hom n =
    homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).hom n ≫
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (φ ⊗ₘ ψ)).app
        (toSSetPair.obj P)) n := by
    rw [← homologyMap_comp, h2]
    exact homologyMap_comp _ _ n
  exact (Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans ((_ ≫= hhom).trans (Category.assoc _ _ _).symm)))

/-- Naturality of `PaperLib.TopPair.relSingularUniversalCoefficientUnitMap` in both `g : P ⟶ P'`
and `ψ : M ⟶ M'`. -/
@[reassoc]
theorem relSingularUniversalCoefficientUnitMap_naturality {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (n : ℕ) :
    (P.singularHomologyMap g (𝟙_ (ModuleCat.{u} k)) n ⊗ₘ ψ) ≫
        relSingularUniversalCoefficientUnitMap P' M' n =
      relSingularUniversalCoefficientUnitMap P M n ≫
        homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map ψ).app
          (toSSetPair.obj P)) n ≫
          P.singularHomologyMap g M' n := by
  rw [tensorHom_def, Category.assoc, relSingularUniversalCoefficientUnitMap_def,
    relSingularUniversalCoefficientUnitMap_def]
  have h1 := relSingularUniversalCoefficientMap_coeff_naturality P' (𝟙 (𝟙_ (ModuleCat.{u} k))) ψ n
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, homologyMap_id, id_tensorHom] at h1
  have hlu : (𝟙_ (ModuleCat.{u} k) ◁ ψ) ≫ (λ_ M').hom = (λ_ M).hom ≫ ψ :=
    MonoidalCategory.leftUnitor_naturality ψ
  have hmap : homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map
        (𝟙_ (ModuleCat.{u} k) ◁ ψ)).app (toSSetPair.obj P')) n ≫
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M').hom).app
        (toSSetPair.obj P')) n =
    homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M).hom).app
        (toSSetPair.obj P')) n ≫
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map ψ).app
        (toSSetPair.obj P')) n := by
    rw [← homologyMap_comp, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, hlu,
      CategoryTheory.Functor.map_comp, NatTrans.comp_app, homologyMap_comp]
  rw [reassoc_of% h1, hmap, relSingularUniversalCoefficientMap_naturality_assoc,
    reassoc_of% singularHomologyMap_comp_coeffMap g (λ_ M).hom n,
    singularHomologyMap_comp_coeffMap g ψ n, Category.assoc]

/-- **Universal Coefficient Theorem for relative singular homology in degree zero**:
`κ_0(P; R, M)` is an isomorphism for every topological pair `P` and all `k`-modules `R` and `M`. -/
instance isIso_relSingularUniversalCoefficientMap_zero :
    IsIso (relSingularUniversalCoefficientMap P R M 0) := by
  rw [relSingularUniversalCoefficientMap_def]
  exact @IsIso.comp_isIso _ _ _ _ _
    (chainUniversalCoefficientMap (P.singularChainComplex R) M 0)
    (homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).hom 0)
    (isIso_chainUniversalCoefficientMap_zero (P.singularChainComplex R) M)
    ((homologyMapIso
      (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)) 0).isIso_hom)

/-- Bundled degree-zero isomorphism `H_0(Y, B; R) ⊗_k M ≅ H_0(Y, B; R ⊗_k M)`. -/
def relSingularUniversalCoefficientZeroIso :
    P.singularHomology R 0 ⊗ M ≅ P.singularHomology (R ⊗ M) 0 :=
  asIso (relSingularUniversalCoefficientMap P R M 0)

/-- The forward morphism of `PaperLib.TopPair.relSingularUniversalCoefficientZeroIso` is
`PaperLib.TopPair.relSingularUniversalCoefficientMap P R M 0`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientZeroIso_hom :
    (relSingularUniversalCoefficientZeroIso P R M).hom =
      relSingularUniversalCoefficientMap P R M 0 :=
  (rfl)

/-- **Unit-specialized degree-zero relative singular UCT isomorphism**
`H_0(Y, B; k) ⊗_k M ≅ H_0(Y, B; M)`. -/
instance isIso_relSingularUniversalCoefficientUnitMap_zero :
    IsIso (relSingularUniversalCoefficientUnitMap P M 0) := by
  rw [relSingularUniversalCoefficientUnitMap_def]
  exact @IsIso.comp_isIso _ _ _ _ _
    (relSingularUniversalCoefficientMap P (𝟙_ (ModuleCat.{u} k)) M 0)
    (homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M).hom).app
      (toSSetPair.obj P)) 0)
    (isIso_relSingularUniversalCoefficientMap_zero P (𝟙_ (ModuleCat.{u} k)) M)
    ((homologyMapIso (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).mapIso
      (λ_ M)).app (toSSetPair.obj P)) 0).isIso_hom)

end MapsAndDegreeZero

/-- Relative singular chain modules `C_q(Y, B; R)` with projective coefficients `R` are
projective. -/
theorem projective_singularChainComplex_X (P : _root_.TopPair.{u}) (R : ModuleCat.{u} k)
    [Module.Projective k R] (q : ℕ) :
    Projective ((P.singularChainComplex R).X q) :=
  _root_.SSetPair.projective_chainComplex_X R (toSSetPair.obj P) q

section Hereditary

/-- Local projective instance for relative singular chain modules inside `section Hereditary`. -/
local instance instProjectiveSingularChainComplexX (P : _root_.TopPair.{u}) (R : ModuleCat.{u} k)
    [Module.Projective k R] (q : ℕ) :
    Projective ((P.singularChainComplex R).X q) :=
  projective_singularChainComplex_X P R q

variable [∀ N : ModuleCat.{u} k, HasProjectiveDimensionLE N 1]

section ProjectiveR

variable (P : _root_.TopPair.{u}) (R M : ModuleCat.{u} k) [Module.Projective k R]

/-- Relative singular universal coefficient `Tor_1` morphism
`H_{m+1}(Y, B; R ⊗_k M) ⟶ Tor_1^k(M, H_m(Y, B; R))` over a hereditary commutative ring `k`. -/
def relSingularUniversalCoefficientToTor (m : ℕ) :
    P.singularHomology (R ⊗ M) (m + 1) ⟶
      ((Tor (ModuleCat.{u} k) 1).obj M).obj (P.singularHomology R m) :=
  homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).inv (m + 1) ≫
    chainUniversalCoefficientToTor (P.singularChainComplex R) M m

/-- Definitional expansion of `PaperLib.TopPair.relSingularUniversalCoefficientToTor`. -/
lemma relSingularUniversalCoefficientToTor_def (m : ℕ) :
    relSingularUniversalCoefficientToTor P R M m =
      homologyMap
          (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).inv (m + 1) ≫
        chainUniversalCoefficientToTor (P.singularChainComplex R) M m :=
  (rfl)

/-- The relative singular universal coefficient comparison map followed by the `Tor_1` projection
vanishes. -/
@[reassoc (attr := simp), grind =]
lemma relSingularUniversalCoefficientMap_comp_toTor (m : ℕ) :
    relSingularUniversalCoefficientMap P R M (m + 1) ≫
      relSingularUniversalCoefficientToTor P R M m = 0 := by
  rw [relSingularUniversalCoefficientMap_def, relSingularUniversalCoefficientToTor_def]
  have hiso : homologyMap
      (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).hom (m + 1) ≫
    homologyMap
      (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).inv (m + 1) = 𝟙 _ := by
    rw [← homologyMap_comp, Iso.hom_inv_id, homologyMap_id]
  exact (Category.assoc _ _ _).trans
    ((_ ≫= (Category.assoc _ _ _).symm.trans ((hiso =≫ _).trans (Category.id_comp _))).trans
      (chainUniversalCoefficientMap_comp_toTor _ M m))

/-- Naturality of `PaperLib.TopPair.relSingularUniversalCoefficientToTor` in morphisms of pairs
`g : P ⟶ P'` and `k`-linear maps `ψ : M ⟶ M'`. -/
@[reassoc]
theorem relSingularUniversalCoefficientToTor_naturality {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app
          (toSSetPair.obj P)) (m + 1) ≫
        P.singularHomologyMap g (R ⊗ M') (m + 1)) ≫
      relSingularUniversalCoefficientToTor P' R M' m =
    relSingularUniversalCoefficientToTor P R M m ≫
      ((Tor (ModuleCat.{u} k) 1).map ψ).app (P.singularHomology R m) ≫
      ((Tor (ModuleCat.{u} k) 1).obj M').map (P.singularHomologyMap g R m) := by
  rw [relSingularUniversalCoefficientToTor_def, relSingularUniversalCoefficientToTor_def]
  let Q := toSSetPair.obj P
  let Q' := toSSetPair.obj P'
  let α := P.singularChainComplexMap g R
  have h1 := chainUniversalCoefficientToTor_naturality (P.singularChainComplex R) M α ψ m
  have hcomm : (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app Q ≫
        _root_.SSetPair.chainComplexMap (toSSetPair.map g) (R ⊗ M')) ≫
      (SSetPair.chainComplexObjMapIso (tensorRight M') R Q').inv =
    (SSetPair.chainComplexObjMapIso (tensorRight M) R Q).inv ≫
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).map α ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
          (P'.singularChainComplex R)) := by
    have hc : (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app Q ≫
          (SSetPair.chainComplexObjMapIso (tensorRight M') R Q).inv) =
        (SSetPair.chainComplexObjMapIso (tensorRight M) R Q).inv ≫
          (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
            (P.singularChainComplex R) := by
      simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, id_tensorHom]
        using SSetPair.chainComplexTensorRightIso_inv_coeff_naturality (𝟙 R) ψ Q
    have hsp : _root_.SSetPair.chainComplexMap (toSSetPair.map g) (R ⊗ M') ≫
          (SSetPair.chainComplexObjMapIso (tensorRight M') R Q').inv =
        (SSetPair.chainComplexObjMapIso (tensorRight M') R Q).inv ≫
          ((tensorRight M').mapHomologicalComplex (.down ℕ)).map α :=
      SSetPair.chainComplexObjMapIso_inv_naturality (tensorRight M') R (toSSetPair.map g)
    have hnatψ : (((tensorRight M).mapHomologicalComplex (.down ℕ)).map α) ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ) (.down ℕ)).app
          (P'.singularChainComplex R) =
      (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ) (.down ℕ)).app
          (P.singularChainComplex R) ≫
        (((tensorRight M').mapHomologicalComplex (.down ℕ)).map α) :=
      (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ)
        (.down ℕ)).naturality α
    rw [Category.assoc, hsp, ← Category.assoc, hc, Category.assoc, hnatψ]
  have hhom : (homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map
          (R ◁ ψ)).app Q) (m + 1) ≫
        P.singularHomologyMap g (R ⊗ M') (m + 1)) ≫
      homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M') R Q').inv (m + 1) =
    homologyMap (SSetPair.chainComplexObjMapIso (tensorRight M) R Q).inv (m + 1) ≫
      homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map α ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
          (P'.singularChainComplex R)) (m + 1) := by
    have hlhs : homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map
            (R ◁ ψ)).app Q) (m + 1) ≫
        P.singularHomologyMap g (R ⊗ M') (m + 1) =
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app Q ≫
        _root_.SSetPair.chainComplexMap (toSSetPair.map g) (R ⊗ M')) (m + 1) :=
      (homologyMap_comp _ _ (m + 1)).symm
    rw [hlhs]
    exact (homologyMap_comp _ _ (m + 1)).symm.trans
      ((congrArg (homologyMap · (m + 1)) hcomm).trans (homologyMap_comp _ _ (m + 1)))
  exact (Category.assoc _ _ _).symm.trans ((hhom =≫ _).trans
    ((Category.assoc _ _ _).trans ((_ ≫= h1).trans (Category.assoc _ _ _).symm)))

/-- The **relative singular universal coefficient short complex**
`H_{m+1}(Y, B; R) ⊗_k M ⟶ H_{m+1}(Y, B; R ⊗_k M) ⟶ Tor_1^k(M, H_m(Y, B; R))`. -/
abbrev relSingularUniversalCoefficientShortComplex (m : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (relSingularUniversalCoefficientMap P R M (m + 1))
    (relSingularUniversalCoefficientToTor P R M m)
    (relSingularUniversalCoefficientMap_comp_toTor P R M m)

private def chainIsoRelSingularUniversalCoefficientShortComplex (m : ℕ) :
    chainUniversalCoefficientShortComplex (P.singularChainComplex R) M m ≅
      relSingularUniversalCoefficientShortComplex P R M m :=
  let e : (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj
      (P.singularChainComplex R)).homology (m + 1) ≅ P.singularHomology (R ⊗ M) (m + 1) :=
    homologyMapIso (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)) (m + 1)
  ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
    (Category.id_comp _).symm
    ((Category.assoc _ _ _).symm.trans
      ((e.hom_inv_id =≫ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))

/-- **Universal Coefficient Theorem for relative singular homology** (projective `R` over a
hereditary commutative ring `k`):
`0 ⟶ H_{m+1}(Y, B; R) ⊗_k M ⟶ H_{m+1}(Y, B; R ⊗_k M) ⟶ Tor_1^k(M, H_m(Y, B; R)) ⟶ 0` is short
exact. -/
theorem relSingularUniversalCoefficientShortComplex_shortExact (m : ℕ) :
    (relSingularUniversalCoefficientShortComplex P R M m).ShortExact :=
  ShortComplex.shortExact_of_iso
    (chainIsoRelSingularUniversalCoefficientShortComplex P R M m)
    (chainUniversalCoefficientShortComplex_shortExact (P.singularChainComplex R) M m)

/-- `PaperLib.TopPair.relSingularUniversalCoefficientMap` is a split monomorphism when `R` is
projective over a hereditary commutative ring `k`. -/
theorem isSplitMono_relSingularUniversalCoefficientMap (n : ℕ) :
    IsSplitMono (relSingularUniversalCoefficientMap P R M n) := by
  obtain ⟨⟨r, hr⟩⟩ :=
    (isSplitMono_chainUniversalCoefficientMap (P.singularChainComplex R) M n).exists_splitMono
  refine .mk' ⟨homologyMap
    (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).inv n ≫ r, ?_⟩
  rw [relSingularUniversalCoefficientMap_def]
  have hiso : homologyMap
      (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).hom n ≫
    homologyMap
      (SSetPair.chainComplexObjMapIso (tensorRight M) R (toSSetPair.obj P)).inv n = 𝟙 _ := by
    rw [← homologyMap_comp, Iso.hom_inv_id, homologyMap_id]
  exact (Category.assoc _ _ _).trans
    ((_ ≫= (Category.assoc _ _ _).symm.trans ((hiso =≫ _).trans (Category.id_comp _))).trans hr)

/-- **Splitting of the relative singular universal coefficient sequence** for projective `R` over a
hereditary commutative ring `k`. -/
def relSingularUniversalCoefficientSplitting (m : ℕ) :
    (relSingularUniversalCoefficientShortComplex P R M m).Splitting :=
  have := isSplitMono_relSingularUniversalCoefficientMap P R M (m + 1)
  .ofExactOfRetraction _ (relSingularUniversalCoefficientShortComplex_shortExact P R M m).exact
    (retraction (relSingularUniversalCoefficientMap P R M (m + 1))) (IsSplitMono.id _)
    (relSingularUniversalCoefficientShortComplex_shortExact P R M m).epi_g

/-- The retraction component `r` of `PaperLib.TopPair.relSingularUniversalCoefficientSplitting` is
the chosen retraction of `PaperLib.TopPair.relSingularUniversalCoefficientMap`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientSplitting_r (m : ℕ) :
    (relSingularUniversalCoefficientSplitting P R M m).r =
      retraction (relSingularUniversalCoefficientMap P R M (m + 1))
        (hf := isSplitMono_relSingularUniversalCoefficientMap P R M (m + 1)) :=
  (rfl)

/-- Morphism of relative singular universal coefficient short complexes induced by `g : P ⟶ P'` and
`ψ : M ⟶ M'`. -/
def relSingularUniversalCoefficientShortComplexMap {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    relSingularUniversalCoefficientShortComplex P R M m ⟶
      relSingularUniversalCoefficientShortComplex P' R M' m where
  τ₁ := P.singularHomologyMap g R (m + 1) ⊗ₘ ψ
  τ₂ := homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app
      (toSSetPair.obj P)) (m + 1) ≫
    P.singularHomologyMap g (R ⊗ M') (m + 1)
  τ₃ := ((Tor (ModuleCat.{u} k) 1).map ψ).app (P.singularHomology R m) ≫
    ((Tor (ModuleCat.{u} k) 1).obj M').map (P.singularHomologyMap g R m)
  comm₁₂ := by
    rw [tensorHom_def, Category.assoc]
    have h1 := relSingularUniversalCoefficientMap_coeff_naturality P' (𝟙 R) ψ (m + 1)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, homologyMap_id,
      id_tensorHom] at h1
    rw [h1, relSingularUniversalCoefficientMap_naturality_assoc]
    congr 1
    exact singularHomologyMap_comp_coeffMap g (R ◁ ψ) (m + 1)
  comm₂₃ := relSingularUniversalCoefficientToTor_naturality R g ψ m

/-- First component `τ₁` of `PaperLib.TopPair.relSingularUniversalCoefficientShortComplexMap`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientShortComplexMap_τ₁ {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (relSingularUniversalCoefficientShortComplexMap R g ψ m).τ₁ =
      P.singularHomologyMap g R (m + 1) ⊗ₘ ψ :=
  (rfl)

/-- Second component `τ₂` of `PaperLib.TopPair.relSingularUniversalCoefficientShortComplexMap`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientShortComplexMap_τ₂ {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (relSingularUniversalCoefficientShortComplexMap R g ψ m).τ₂ =
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app
          (toSSetPair.obj P)) (m + 1) ≫
        P.singularHomologyMap g (R ⊗ M') (m + 1) :=
  (rfl)

/-- Third component `τ₃` of `PaperLib.TopPair.relSingularUniversalCoefficientShortComplexMap`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientShortComplexMap_τ₃ {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (relSingularUniversalCoefficientShortComplexMap R g ψ m).τ₃ =
      ((Tor (ModuleCat.{u} k) 1).map ψ).app (P.singularHomology R m) ≫
        ((Tor (ModuleCat.{u} k) 1).obj M').map (P.singularHomologyMap g R m) :=
  (rfl)

end ProjectiveR

section UnitR

variable (P : _root_.TopPair.{u}) (M : ModuleCat.{u} k)

/-- Local projective instance for the tensor unit `k` inside `section UnitR`. -/
local instance instProjectiveTensorUnit : Module.Projective k (𝟙_ (ModuleCat.{u} k)) :=
  inferInstanceAs (Module.Projective k k)

/-- Unit-specialized relative singular universal coefficient `Tor_1` morphism
`H_{m+1}(Y, B; M) ⟶ Tor_1^k(M, H_m(Y, B; k))` via `(λ_ M).inv : M ⟶ k ⊗_k M`. -/
def relSingularUniversalCoefficientUnitToTor (m : ℕ) :
    P.singularHomology M (m + 1) ⟶
      ((Tor (ModuleCat.{u} k) 1).obj M).obj (P.singularHomology (𝟙_ (ModuleCat.{u} k)) m) :=
  homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M).inv).app
      (toSSetPair.obj P)) (m + 1) ≫
    relSingularUniversalCoefficientToTor P (𝟙_ (ModuleCat.{u} k)) M m

/-- Definitional expansion of `PaperLib.TopPair.relSingularUniversalCoefficientUnitToTor`. -/
lemma relSingularUniversalCoefficientUnitToTor_def (m : ℕ) :
    relSingularUniversalCoefficientUnitToTor P M m =
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M).inv).app
          (toSSetPair.obj P)) (m + 1) ≫
        relSingularUniversalCoefficientToTor P (𝟙_ (ModuleCat.{u} k)) M m :=
  (rfl)

/-- The unit-specialized relative singular universal coefficient comparison map followed by the
`Tor_1` projection vanishes. -/
@[reassoc (attr := simp), grind =]
lemma relSingularUniversalCoefficientUnitMap_comp_toTor (m : ℕ) :
    relSingularUniversalCoefficientUnitMap P M (m + 1) ≫
      relSingularUniversalCoefficientUnitToTor P M m = 0 := by
  rw [relSingularUniversalCoefficientUnitMap_def, relSingularUniversalCoefficientUnitToTor_def,
    Category.assoc, ← Category.assoc (homologyMap _ _), ← homologyMap_comp, ← NatTrans.comp_app,
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app, homologyMap_id, Category.id_comp,
    relSingularUniversalCoefficientMap_comp_toTor]

/-- Naturality of `PaperLib.TopPair.relSingularUniversalCoefficientUnitToTor` in `g : P ⟶ P'` and
`ψ : M ⟶ M'`. -/
@[reassoc]
theorem relSingularUniversalCoefficientUnitToTor_naturality {P P' : _root_.TopPair.{u}}
    (g : P ⟶ P') {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map ψ).app
          (toSSetPair.obj P)) (m + 1) ≫
        P.singularHomologyMap g M' (m + 1)) ≫
      relSingularUniversalCoefficientUnitToTor P' M' m =
    relSingularUniversalCoefficientUnitToTor P M m ≫
      ((Tor (ModuleCat.{u} k) 1).map ψ).app (P.singularHomology (𝟙_ (ModuleCat.{u} k)) m) ≫
      ((Tor (ModuleCat.{u} k) 1).obj M').map
        (P.singularHomologyMap g (𝟙_ (ModuleCat.{u} k)) m) := by
  rw [relSingularUniversalCoefficientUnitToTor_def, relSingularUniversalCoefficientUnitToTor_def]
  have hlu : ψ ≫ (λ_ M').inv = (λ_ M).inv ≫ (𝟙_ (ModuleCat.{u} k) ◁ ψ) :=
    MonoidalCategory.leftUnitor_inv_naturality ψ
  have hstep : (homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map ψ).app
          (toSSetPair.obj P)) (m + 1) ≫
        P.singularHomologyMap g M' (m + 1)) ≫
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M').inv).app
        (toSSetPair.obj P')) (m + 1) =
    homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M).inv).app
        (toSSetPair.obj P)) (m + 1) ≫
      (homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map
          (𝟙_ (ModuleCat.{u} k) ◁ ψ)).app (toSSetPair.obj P)) (m + 1) ≫
        P.singularHomologyMap g (𝟙_ (ModuleCat.{u} k) ⊗ M') (m + 1)) := by
    rw [Category.assoc, singularHomologyMap_comp_coeffMap g (λ_ M').inv (m + 1),
      ← Category.assoc, ← homologyMap_comp, ← NatTrans.comp_app,
      ← CategoryTheory.Functor.map_comp, hlu, CategoryTheory.Functor.map_comp, NatTrans.comp_app,
      homologyMap_comp, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((hstep =≫ _).trans
    ((Category.assoc _ _ _).trans
      ((_ ≫= relSingularUniversalCoefficientToTor_naturality (𝟙_ (ModuleCat.{u} k)) g ψ m).trans
        (Category.assoc _ _ _).symm)))

/-- The **unit-specialized relative singular universal coefficient short complex**
`H_{m+1}(Y, B; k) ⊗_k M ⟶ H_{m+1}(Y, B; M) ⟶ Tor_1^k(M, H_m(Y, B; k))`. -/
abbrev relSingularUniversalCoefficientUnitShortComplex (m : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (relSingularUniversalCoefficientUnitMap P M (m + 1))
    (relSingularUniversalCoefficientUnitToTor P M m)
    (relSingularUniversalCoefficientUnitMap_comp_toTor P M m)

private def relSingularUniversalCoefficientIsoUnitShortComplex (m : ℕ) :
    relSingularUniversalCoefficientShortComplex P (𝟙_ (ModuleCat.{u} k)) M m ≅
      relSingularUniversalCoefficientUnitShortComplex P M m :=
  let e : P.singularHomology (𝟙_ (ModuleCat.{u} k) ⊗ M) (m + 1) ≅ P.singularHomology M (m + 1) :=
    homologyMapIso
      (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).mapIso (λ_ M)).app
        (toSSetPair.obj P))
      (m + 1)
  ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
    (Category.id_comp _).symm
    ((Category.assoc _ _ _).symm.trans
      ((e.hom_inv_id =≫ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))

/-- **Universal Coefficient Theorem for relative singular homology** (`R = k` over a hereditary
commutative ring `k`):
`0 ⟶ H_{m+1}(Y, B; k) ⊗_k M ⟶ H_{m+1}(Y, B; M) ⟶ Tor_1^k(M, H_m(Y, B; k)) ⟶ 0` is short exact. -/
theorem relSingularUniversalCoefficientUnitShortComplex_shortExact (m : ℕ) :
    (relSingularUniversalCoefficientUnitShortComplex P M m).ShortExact :=
  ShortComplex.shortExact_of_iso
    (relSingularUniversalCoefficientIsoUnitShortComplex P M m)
    (relSingularUniversalCoefficientShortComplex_shortExact P (𝟙_ (ModuleCat.{u} k)) M m)

/-- Morphism of unit-specialized relative singular universal coefficient short complexes induced by
`g : P ⟶ P'` and `ψ : M ⟶ M'`, expressing joint naturality in pairs and coefficients. -/
def relSingularUniversalCoefficientUnitShortComplexMap {P P' : _root_.TopPair.{u}} (g : P ⟶ P')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    relSingularUniversalCoefficientUnitShortComplex P M m ⟶
      relSingularUniversalCoefficientUnitShortComplex P' M' m where
  τ₁ := P.singularHomologyMap g (𝟙_ (ModuleCat.{u} k)) (m + 1) ⊗ₘ ψ
  τ₂ := homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map ψ).app
      (toSSetPair.obj P)) (m + 1) ≫
    P.singularHomologyMap g M' (m + 1)
  τ₃ := ((Tor (ModuleCat.{u} k) 1).map ψ).app (P.singularHomology (𝟙_ (ModuleCat.{u} k)) m) ≫
    ((Tor (ModuleCat.{u} k) 1).obj M').map
      (P.singularHomologyMap g (𝟙_ (ModuleCat.{u} k)) m)
  comm₁₂ := relSingularUniversalCoefficientUnitMap_naturality g ψ (m + 1)
  comm₂₃ := relSingularUniversalCoefficientUnitToTor_naturality g ψ m

/-- First component `τ₁` of
`PaperLib.TopPair.relSingularUniversalCoefficientUnitShortComplexMap`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientUnitShortComplexMap_τ₁ {P P' : _root_.TopPair.{u}}
    (g : P ⟶ P') {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (relSingularUniversalCoefficientUnitShortComplexMap g ψ m).τ₁ =
      P.singularHomologyMap g (𝟙_ (ModuleCat.{u} k)) (m + 1) ⊗ₘ ψ :=
  (rfl)

/-- Second component `τ₂` of
`PaperLib.TopPair.relSingularUniversalCoefficientUnitShortComplexMap`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientUnitShortComplexMap_τ₂ {P P' : _root_.TopPair.{u}}
    (g : P ⟶ P') {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (relSingularUniversalCoefficientUnitShortComplexMap g ψ m).τ₂ =
      homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map ψ).app
          (toSSetPair.obj P)) (m + 1) ≫
        P.singularHomologyMap g M' (m + 1) :=
  (rfl)

/-- Third component `τ₃` of
`PaperLib.TopPair.relSingularUniversalCoefficientUnitShortComplexMap`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientUnitShortComplexMap_τ₃ {P P' : _root_.TopPair.{u}}
    (g : P ⟶ P') {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (relSingularUniversalCoefficientUnitShortComplexMap g ψ m).τ₃ =
      ((Tor (ModuleCat.{u} k) 1).map ψ).app (P.singularHomology (𝟙_ (ModuleCat.{u} k)) m) ≫
        ((Tor (ModuleCat.{u} k) 1).obj M').map
          (P.singularHomologyMap g (𝟙_ (ModuleCat.{u} k)) m) :=
  (rfl)

/-- `PaperLib.TopPair.relSingularUniversalCoefficientUnitMap` is a split monomorphism in every
degree over a hereditary commutative ring `k`. -/
theorem isSplitMono_relSingularUniversalCoefficientUnitMap (n : ℕ) :
    IsSplitMono (relSingularUniversalCoefficientUnitMap P M n) := by
  obtain ⟨⟨r, hr⟩⟩ :=
    (isSplitMono_relSingularUniversalCoefficientMap P (𝟙_ (ModuleCat.{u} k)) M n).exists_splitMono
  refine .mk' ⟨homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map
    (λ_ M).inv).app (toSSetPair.obj P)) n ≫ r, ?_⟩
  rw [relSingularUniversalCoefficientUnitMap_def]
  have hiso : homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map
      (λ_ M).hom).app (toSSetPair.obj P)) n ≫
    homologyMap (((_root_.SSetPair.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ M).inv).app
      (toSSetPair.obj P)) n = 𝟙 _ := by
    rw [← homologyMap_comp, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app, homologyMap_id]
  exact (Category.assoc _ _ _).trans
    ((_ ≫= (Category.assoc _ _ _).symm.trans ((hiso =≫ _).trans (Category.id_comp _))).trans hr)

/-- **Splitting of the unit-specialized relative singular universal coefficient sequence** over a
hereditary commutative ring `k`. -/
def relSingularUniversalCoefficientUnitSplitting (m : ℕ) :
    (relSingularUniversalCoefficientUnitShortComplex P M m).Splitting :=
  have := isSplitMono_relSingularUniversalCoefficientUnitMap P M (m + 1)
  .ofExactOfRetraction _ (relSingularUniversalCoefficientUnitShortComplex_shortExact P M m).exact
    (retraction (relSingularUniversalCoefficientUnitMap P M (m + 1))) (IsSplitMono.id _)
    (relSingularUniversalCoefficientUnitShortComplex_shortExact P M m).epi_g

/-- The retraction component `r` of
`PaperLib.TopPair.relSingularUniversalCoefficientUnitSplitting` is the chosen retraction of
`PaperLib.TopPair.relSingularUniversalCoefficientUnitMap`. -/
@[simp, grind =]
lemma relSingularUniversalCoefficientUnitSplitting_r (m : ℕ) :
    (relSingularUniversalCoefficientUnitSplitting P M m).r =
      retraction (relSingularUniversalCoefficientUnitMap P M (m + 1))
        (hf := isSplitMono_relSingularUniversalCoefficientUnitMap P M (m + 1)) :=
  (rfl)

/-- Direct-sum decomposition
`H_{m+1}(Y, B; M) ≅ (H_{m+1}(Y, B; k) ⊗_k M) ⊞ Tor_1^k(M, H_m(Y, B; k))`. -/
def relSingularUniversalCoefficientUnitBiprodIso (m : ℕ) :
    P.singularHomology M (m + 1) ≅
      (P.singularHomology (𝟙_ (ModuleCat.{u} k)) (m + 1) ⊗ M) ⊞
        ((Tor (ModuleCat.{u} k) 1).obj M).obj (P.singularHomology (𝟙_ (ModuleCat.{u} k)) m) :=
  (relSingularUniversalCoefficientUnitSplitting P M m).isoBinaryBiproduct

/-- Under `PaperLib.TopPair.relSingularUniversalCoefficientUnitBiprodIso`, the comparison map
`κ_{m+1}(P; M)` corresponds to the first biproduct inclusion `biprod.inl`. -/
@[reassoc (attr := simp), grind =]
lemma relSingularUniversalCoefficientUnitMap_comp_biprodIso_hom (m : ℕ) :
    relSingularUniversalCoefficientUnitMap P M (m + 1) ≫
        (relSingularUniversalCoefficientUnitBiprodIso P M m).hom =
      biprod.inl :=
  (relSingularUniversalCoefficientUnitSplitting P M m).f_isoBinaryBiproduct_hom

/-- Under `PaperLib.TopPair.relSingularUniversalCoefficientUnitBiprodIso`, projection onto the
second biproduct summand recovers `PaperLib.TopPair.relSingularUniversalCoefficientUnitToTor`. -/
@[reassoc (attr := simp), grind =]
lemma relSingularUniversalCoefficientUnitBiprodIso_hom_comp_snd (m : ℕ) :
    (relSingularUniversalCoefficientUnitBiprodIso P M m).hom ≫ biprod.snd =
      relSingularUniversalCoefficientUnitToTor P M m :=
  (relSingularUniversalCoefficientUnitSplitting P M m).isoBinaryBiproduct_hom_snd

end UnitR

end Hereditary

end TopPair

end PaperLib
