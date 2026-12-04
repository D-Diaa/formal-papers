/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreRelativeCross
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.Cellular.Homology
public import TauCeti.Topology.CWComplex.Classical.Zero

import TauCeti.AlgebraicTopology.Cellular.Augmentation

/-!
# Cellular Chain Complexes with Tensored Coefficients

For any relative CW complex `C ⊆ B`, commutative ring `R`, and `R`-module `M`, this module
identifies the tensored cellular chain complex `C_*(C; R) ⊗_R M` with `C_*(C; M)`
(`cellularChainComplexTensorIso`) and computes the
`(j, i)` matrix entry of `cellularDifferential C R k ▷ M` under the coproduct decomposition over
cells (`cellularDifferential_tensorRight_entry`).

## Main definitions

* `cellularChainComplexTensorIso`: natural chain
  complex isomorphism `C_*(C; R) ⊗_R M ≅ C_*(C; M)`.
* `cellCoprodProj`: coproduct coordinate projection
  `∐_{cell C n} M ⟶ M` onto cell `i`.

## Main results

* `coprod_hom_ext_of_cellCoprodProj`: extensionality
  for morphisms into `∐_{cell C n} M` via coordinate projections.
* `cellularDifferential_tensorRight_entry`: the
  `(j, i)` entry of `cellularDifferential C R k ▷ M` is multiplication by
  `cellularIncidence C R k i j`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2 and 3.B.
* C. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 3.6.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
  AlgebraicTopology Opposite Metric Set Topology Topology.RelCWComplex
open scoped Simplicial

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section CellularCoeffTensor

variable {R : Type u} [CommRing R]

private abbrev ptTop : TopCat.{u} := TopCat.of PUnit.{u + 1}

private def fstPtHomeo (X : TopCat.{u}) : (X ⊗ ptTop.{u} : TopCat.{u}) ≃ₜ X :=
  Homeomorph.prodPUnit X

private def fstPtIso (X : TopCat.{u}) : X ⊗ ptTop.{u} ≅ X :=
  TopCat.isoOfHomeo (fstPtHomeo X)

private def fstPtPairIso (X : TopCat.{u}) (A : Set X) :
    TopPair.ofSubset (CartesianMonoidalCategory.fst X ptTop.{u} ⁻¹' A) ≅ TopPair.ofSubset A :=
  TopPair.ofSubsetIso (fstPtHomeo X) fun _ ↦ Iff.rfl

private theorem fstPtPairIso_hom (X : TopCat.{u}) (A : Set X) :
    (fstPtPairIso X A).hom = TopPair.ofSubsetMap (fstPtIso X).hom fun _ hx ↦ hx :=
  TopPair.ofSubsetIso_hom (fstPtHomeo X) fun _ ↦ Iff.rfl

private abbrev lam (M : ModuleCat.{u} R) : ModuleCat.of R R ⊗ M ⟶ M :=
  (λ_ M).hom

private def pairCoeffShortComplexMap (P : TopPair.{u}) {M N : ModuleCat.{u} R} (φ : M ⟶ N) :
    P.singularChainComplexShortComplex M ⟶ P.singularChainComplexShortComplex N where
  τ₁ := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map φ).app (TopPair.toSSetPair.obj P).left
  τ₂ := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map φ).app (TopPair.toSSetPair.obj P).right
  τ₃ := ((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map φ).app (TopPair.toSSetPair.obj P)
  comm₁₂ := (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map φ).naturality
    (TopPair.toSSetPair.obj P).hom).symm
  comm₂₃ := by
    have h := TopPair.singularChainComplexπ_coefficient_naturality P φ
    rw [TauCeti.singularChainComplexFunctor_map_app] at h
    exact h

private theorem pairCoeff_singularHomologyδ_naturality (P : TopPair.{u})
    {M N : ModuleCat.{u} R} (φ : M ⟶ N) (n m : ℕ) (h : m + 1 = n) :
    HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map φ).app
          (TopPair.toSSetPair.obj P)) n ≫
        P.singularHomologyδ N n m h =
      P.singularHomologyδ M n m h ≫
        HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map φ).app
            (TopPair.toSSetPair.obj P).left) m :=
  (HomologicalComplex.HomologySequence.δ_naturality
    (pairCoeffShortComplexMap P φ)
    (P.shortExact_singularChainComplexShortComplex M)
    (P.shortExact_singularChainComplexShortComplex N) n m (by simpa)).symm

private theorem pairCoeff_singularHomologyπ_naturality (P : TopPair.{u})
    {M N : ModuleCat.{u} R} (φ : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map φ).app
          (TopPair.toSSetPair.obj P).right) n ≫
        P.singularHomologyπ N n =
      P.singularHomologyπ M n ≫
        HomologicalComplex.homologyMap
          (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map φ).app
            (TopPair.toSSetPair.obj P)) n :=
  ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ n)
      (pairCoeffShortComplexMap P φ).comm₂₃)).trans
    (HomologicalComplex.homologyMap_comp _ _ n)

private def coeffTensorAbs (X : TopCat.{u}) (M : ModuleCat.{u} R) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X ⊗ M ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj X :=
  (𝟙 _ ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)) ≫
    TopCat.singularHomologyCross X ptTop.{u} (ModuleCat.of R R) M n 0 n (add_zero n) ≫
    SSet.homologyMap (TopCat.toSSet.map (fstPtIso X).hom) (ModuleCat.of R R ⊗ M) n ≫
    HomologicalComplex.homologyMap
      (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).app (TopCat.toSSet.obj X)) n

private def coeffTensorRel (X : TopCat.{u}) (A : Set X) (M : ModuleCat.{u} R) (n : ℕ) :
    (TopPair.ofSubset A).singularHomology (ModuleCat.of R R) n ⊗ M ⟶
      (TopPair.ofSubset A).singularHomology M n :=
  (𝟙 _ ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)) ≫
    TopCat.singularHomologyCrossRel X ptTop.{u} A (ModuleCat.of R R) M n 0 n (add_zero n) ≫
    TopPair.singularHomologyMap (fstPtPairIso X A).hom (ModuleCat.of R R ⊗ M) n ≫
    HomologicalComplex.homologyMap
      (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).app
        (TopPair.toSSetPair.obj (TopPair.ofSubset A))) n

private theorem coeffTensorRel_comp_δ (X : TopCat.{u}) (A : Set X) (M : ModuleCat.{u} R) (n : ℕ) :
    coeffTensorRel X A M (n + 1) ≫ (TopPair.ofSubset A).singularHomologyδ M (n + 1) n =
      ((TopPair.ofSubset A).singularHomologyδ (ModuleCat.of R R) (n + 1) n ▷ M) ≫
        coeffTensorAbs (TopPair.ofSubset A).snd M n := by
  have h1 := pairCoeff_singularHomologyδ_naturality (TopPair.ofSubset A) (lam M) (n + 1) n rfl
  have h2 := TopPair.singularHomologyδ_naturality (ModuleCat.of R R ⊗ M)
    (fstPtPairIso X A).hom (n + 1) n
  have h3 := singularHomologyCrossRel_comp_delta R X ptTop.{u} A M rfl 0 (n + 1) n
    (add_zero (n + 1)) (add_zero n)
  have hsnd : (TopCat.prodPreimageFstIso X ptTop.{u} A).hom ≫
        TopPair.Hom.snd (fstPtPairIso X A).hom =
      (fstPtIso (TopPair.ofSubset A).snd).hom := by
    ext x
    apply Subtype.ext
    have hmap := ConcreteCategory.congr_hom (TopCat.prodPreimageFstIso_hom_comp_map X ptTop.{u} A) x
    rw [ConcreteCategory.comp_apply]
    change (TopPair.Hom.snd (fstPtPairIso X A).hom
        ((TopCat.prodPreimageFstIso X ptTop.{u} A).hom x)).1 =
      ((fstPtIso (TopPair.ofSubset A).snd).hom x).1
    rw [fstPtPairIso_hom]
    exact (TopPair.ofSubsetMap_snd_apply (fstPtIso X).hom (fun _ hx ↦ hx)
      ((TopCat.prodPreimageFstIso X ptTop.{u} A).hom x)).trans (congrArg Prod.fst hmap)
  have hwhisk : (𝟙 _ ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)) ≫
      ((TopPair.ofSubset A).singularHomologyδ (ModuleCat.of R R) (n + 1) n ▷ _) =
      ((TopPair.ofSubset A).singularHomologyδ (ModuleCat.of R R) (n + 1) n ▷ M) ≫
      (𝟙 _ ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)) := by
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have hcomp : SSet.homologyMap (TopCat.toSSet.map (TopCat.prodPreimageFstIso X ptTop.{u} A).hom)
        (ModuleCat.of R R ⊗ M) n ≫
      SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd (fstPtPairIso X A).hom))
        (ModuleCat.of R R ⊗ M) n =
      SSet.homologyMap (TopCat.toSSet.map (fstPtIso (TopPair.ofSubset A).snd).hom)
        (ModuleCat.of R R ⊗ M) n := by
    rw [← SSet.homologyMap_comp, ← Functor.map_comp, hsnd]
  let ε := (𝟙 ((TopPair.ofSubset A).singularHomology (ModuleCat.of R R) (n + 1)) ⊗ₘ
    inv (ptTop.{u}.singularHomology₀ε M))
  let cr := TopCat.singularHomologyCrossRel X ptTop.{u} A (ModuleCat.of R R) M (n + 1) 0 (n + 1)
    (add_zero (n + 1))
  let fpair := TopPair.singularHomologyMap (fstPtPairIso X A).hom (ModuleCat.of R R ⊗ M) (n + 1)
  let lamLeft := HomologicalComplex.homologyMap
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset A)).left) n
  let sMap := SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd (fstPtPairIso X A).hom))
    (ModuleCat.of R R ⊗ M) n
  let dProd :=
    (TopPair.ofSubset (CartesianMonoidalCategory.fst X ptTop.{u} ⁻¹' A)).singularHomologyδ
      (ModuleCat.of R R ⊗ M) (n + 1) n
  let dR := (TopPair.ofSubset A).singularHomologyδ (ModuleCat.of R R) (n + 1) n ▷ M
  let εSnd := 𝟙 (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
    (TopPair.ofSubset A).snd) ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)
  let crSnd := TopCat.singularHomologyCross (TopPair.ofSubset A).snd ptTop.{u}
    (ModuleCat.of R R) M n 0 n (add_zero n)
  let pIso := SSet.homologyMap (TopCat.toSSet.map (TopCat.prodPreimageFstIso X ptTop.{u} A).hom)
    (ModuleCat.of R R ⊗ M) n
  have s1 : coeffTensorRel X A M (n + 1) ≫ (TopPair.ofSubset A).singularHomologyδ M (n + 1) n =
      ε ≫ cr ≫ (fpair ≫ (TopPair.ofSubset A).singularHomologyδ (ModuleCat.of R R ⊗ M) (n + 1) n) ≫
        lamLeft := by
    refine (Category.assoc _ _ _).trans (congrArg (ε ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (cr ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (fpair ≫ ·) h1).trans (Category.assoc _ _ _).symm)
  have s2 : ε ≫ cr ≫ (fpair ≫ (TopPair.ofSubset A).singularHomologyδ (ModuleCat.of R R ⊗ M)
        (n + 1) n) ≫ lamLeft =
      (ε ≫ (cr ≫ dProd)) ≫ sMap ≫ lamLeft := by
    refine (congrArg (ε ≫ cr ≫ · ≫ lamLeft) h2.symm).trans ?_
    refine (congrArg (ε ≫ ·) ((congrArg (cr ≫ ·) (Category.assoc dProd sMap lamLeft)).trans
      (Category.assoc cr dProd (sMap ≫ lamLeft)).symm)).trans ?_
    exact (Category.assoc ε (cr ≫ dProd) (sMap ≫ lamLeft)).symm
  have s3 : (ε ≫ (cr ≫ dProd)) ≫ sMap ≫ lamLeft =
      dR ≫ coeffTensorAbs (TopPair.ofSubset A).snd M n := by
    refine ((congrArg (ε ≫ ·) h3) =≫ (sMap ≫ lamLeft)).trans ?_
    refine ((Category.assoc ε _ (crSnd ≫ pIso)).symm =≫ (sMap ≫ lamLeft)).trans ?_
    refine ((hwhisk =≫ (crSnd ≫ pIso)) =≫ (sMap ≫ lamLeft)).trans ?_
    refine (Category.assoc (dR ≫ εSnd) (crSnd ≫ pIso) (sMap ≫ lamLeft)).trans ?_
    refine (Category.assoc dR εSnd _).trans (congrArg (dR ≫ ·) ?_)
    refine congrArg (εSnd ≫ ·) ?_
    refine (Category.assoc crSnd pIso (sMap ≫ lamLeft)).trans (congrArg (crSnd ≫ ·) ?_)
    exact (Category.assoc pIso sMap lamLeft).symm.trans (hcomp =≫ lamLeft)
  exact s1.trans (s2.trans s3)

private theorem coeffTensorAbs_comp_π (X : TopCat.{u}) (A : Set X) (M : ModuleCat.{u} R) (n : ℕ) :
    coeffTensorAbs X M n ≫ (TopPair.ofSubset A).singularHomologyπ M n =
      ((TopPair.ofSubset A).singularHomologyπ (ModuleCat.of R R) n ▷ M) ≫
        coeffTensorRel X A M n := by
  have h1 := pairCoeff_singularHomologyπ_naturality (TopPair.ofSubset A) (lam M) n
  have h2 := TopPair.singularHomologyπ_naturality (R := ModuleCat.of R R ⊗ M)
    (fstPtPairIso X A).hom n
  have h3 := TopCat.singularHomologyCross_comp_singularHomologyπ X ptTop.{u} A
    (ModuleCat.of R R) M n 0 n (add_zero n)
  have hfst : TopPair.Hom.fst (fstPtPairIso X A).hom = (fstPtIso X).hom := by
    rw [fstPtPairIso_hom]
    exact TopPair.ofSubsetMap_fst _ _
  rw [hfst] at h2
  have hwhisk : (𝟙 _ ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)) ≫
      ((TopPair.ofSubset A).singularHomologyπ (ModuleCat.of R R) n ▷ _) =
      ((TopPair.ofSubset A).singularHomologyπ (ModuleCat.of R R) n ▷ M) ≫
      (𝟙 _ ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)) := by
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  let ε := (𝟙 (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X) ⊗ₘ
    inv (ptTop.{u}.singularHomology₀ε M))
  let cr := TopCat.singularHomologyCross X ptTop.{u} (ModuleCat.of R R) M n 0 n (add_zero n)
  let fX := SSet.homologyMap (TopCat.toSSet.map (fstPtIso X).hom) (ModuleCat.of R R ⊗ M) n
  let lamPair := HomologicalComplex.homologyMap
    (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset A))) n
  let πProd :=
    (TopPair.ofSubset (CartesianMonoidalCategory.fst X ptTop.{u} ⁻¹' A)).singularHomologyπ
      (ModuleCat.of R R ⊗ M) n
  let fpair := TopPair.singularHomologyMap (fstPtPairIso X A).hom (ModuleCat.of R R ⊗ M) n
  let πR := (TopPair.ofSubset A).singularHomologyπ (ModuleCat.of R R) n ▷ M
  let εRel := 𝟙 ((TopPair.ofSubset A).singularHomology (ModuleCat.of R R) n) ⊗ₘ
    inv (ptTop.{u}.singularHomology₀ε M)
  let crRel := TopCat.singularHomologyCrossRel X ptTop.{u} A (ModuleCat.of R R) M n 0 n (add_zero n)
  have s1 : coeffTensorAbs X M n ≫ (TopPair.ofSubset A).singularHomologyπ M n =
      ε ≫ cr ≫ (fX ≫ (TopPair.ofSubset A).singularHomologyπ (ModuleCat.of R R ⊗ M) n) ≫
        lamPair := by
    refine (Category.assoc _ _ _).trans (congrArg (ε ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (cr ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (fX ≫ ·) h1).trans (Category.assoc _ _ _).symm)
  have s2 : ε ≫ cr ≫ (fX ≫ (TopPair.ofSubset A).singularHomologyπ (ModuleCat.of R R ⊗ M) n) ≫
        lamPair =
      (ε ≫ (cr ≫ πProd)) ≫ fpair ≫ lamPair := by
    refine (congrArg (ε ≫ cr ≫ · ≫ lamPair) h2).trans ?_
    refine (congrArg (ε ≫ ·) ((congrArg (cr ≫ ·) (Category.assoc πProd fpair lamPair)).trans
      (Category.assoc cr πProd (fpair ≫ lamPair)).symm)).trans ?_
    exact (Category.assoc ε (cr ≫ πProd) (fpair ≫ lamPair)).symm
  have s3 : (ε ≫ (cr ≫ πProd)) ≫ fpair ≫ lamPair = πR ≫ coeffTensorRel X A M n := by
    refine ((congrArg (ε ≫ ·) h3) =≫ (fpair ≫ lamPair)).trans ?_
    refine ((Category.assoc ε _ crRel).symm =≫ (fpair ≫ lamPair)).trans ?_
    refine ((hwhisk =≫ crRel) =≫ (fpair ≫ lamPair)).trans ?_
    refine (Category.assoc (πR ≫ εRel) crRel (fpair ≫ lamPair)).trans ?_
    exact Category.assoc πR εRel (crRel ≫ fpair ≫ lamPair)
  exact s1.trans (s2.trans s3)

private theorem isIso_coeffTensorRel_of_concentrated (X : TopCat.{u}) (A : Set X)
    (M : ModuleCat.{u} R) (n : ℕ)
    (hzero : ∀ a, a ≠ n → IsZero ((TopPair.ofSubset A).singularHomology (ModuleCat.of R R) a))
    (hproj : Module.Projective R
      ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{u} R) (ModuleCat.of R R) n)) :
    IsIso (coeffTensorRel X A M n) := by
  let K := (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R)
  let L := (TopCat.toSSet.obj ptTop.{u}).chainComplex M
  have : ∀ k, Module.Projective R (K.X k) := fun k ↦ by
    have : Projective (((TopPair.toSSetPair.obj (TopPair.ofSubset A)).right.chainComplex
        (ModuleCat.of R R)).X k) := by
      dsimp [SSet.chainComplex, SSet.chainComplexFunctor, sigmaConst]
      infer_instance
    have : Projective (K.X k) :=
      SSetPair.projective_chainComplex_X (ModuleCat.of R R) _ k
    exact inferInstance
  have : ∀ k, Module.Projective R (K.homology k) := fun k ↦ by
    by_cases hk : k = n
    · subst hk
      exact hproj
    · have : Subsingleton (K.homology k) := ModuleCat.isZero_iff_subsingleton.1 (hzero k hk)
      exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton PUnit.{u + 1} (K.homology k))
  have : IsIso (TopCat.singularHomologyKunnethRel X ptTop.{u} A (ModuleCat.of R R) M n) :=
    (TopCat.isIso_singularHomologyKunnethRel_iff X ptTop.{u} A (ModuleCat.of R R) M n).2
      (HomologicalComplex.isIso_homologyKunneth_of_projective K L n)
  let ιn0 := GradedObject.Monoidal.ιTensorObj
    (fun a ↦ (TopPair.ofSubset A).singularHomology (ModuleCat.of R R) a)
    (fun b ↦ ((singularHomologyFunctor (ModuleCat.{u} R) b).obj M).obj ptTop.{u})
    n 0 n (add_zero n)
  have : IsIso ιn0 := GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_left _ _ hzero 0 n
    (add_zero n)
  have : IsIso (TopCat.singularHomologyCrossRel X ptTop.{u} A (ModuleCat.of R R) M n 0 n
      (add_zero n)) := by
    rw [← TopCat.ι_singularHomologyKunnethRel X ptTop.{u} A (ModuleCat.of R R) M n n 0
      (add_zero n)]
    infer_instance
  have : IsIso (HomologicalComplex.homologyMap
      (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).app
        (TopPair.toSSetPair.obj (TopPair.ofSubset A))) n) := by
    have : IsIso (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).app
        (TopPair.toSSetPair.obj (TopPair.ofSubset A))) :=
      inferInstanceAs (IsIso (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).mapIso
        (λ_ M)).hom.app _))
    infer_instance
  unfold coeffTensorRel
  infer_instance

end CellularCoeffTensor

section CWComplexCoeff

variable {B : Type u} [TopologicalSpace B] [T2Space B] {D : Set B}
  (C : Set B) [RelCWComplex C D] (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

private abbrev skelSubset (n : ℕ) : Set (TauCeti.skeletonObj C (n + 1)) :=
  Subtype.val ⁻¹' (skeletonLT C (n : ℕ∞) : Set B)

private def skelPairSubsetIso (n : ℕ) :
    TopPair.ofSubset (skelSubset C n) ≅ TauCeti.skeletonPair C n :=
  TopPair.ofSubsetPreimageValIso (X := TopCat.of B) (TauCeti.skeletonLT_subset_skeletonLT_succ C n)

private def cellularChainGroupTensorIso (n : ℕ) :
    TauCeti.cellularChainGroup C (ModuleCat.of R R) n ⊗ M ≅ TauCeti.cellularChainGroup C M n := by
  have hzero : ∀ a, a ≠ n →
      IsZero ((TopPair.ofSubset (skelSubset C n)).singularHomology (ModuleCat.of R R) a) :=
    fun a ha ↦ (TauCeti.isZero_singularHomology_skeletonPair_of_ne C (ModuleCat.of R R) ha).of_iso
      (TopPair.singularHomologyMapIso (ModuleCat.of R R) (skelPairSubsetIso C n) a)
  have hproj : Module.Projective R
      ((TopPair.ofSubset (skelSubset C n)).singularHomology (C := ModuleCat.{u} R)
        (ModuleCat.of R R) n) := by
    have hP : Projective (TauCeti.cellularChainGroup C (ModuleCat.of R R) n) := inferInstance
    have : Projective ((TopPair.ofSubset (skelSubset C n)).singularHomology
        (ModuleCat.of R R) n) :=
      Projective.of_iso
        (TopPair.singularHomologyMapIso (ModuleCat.of R R) (skelPairSubsetIso C n) n).symm hP
    exact inferInstance
  have : IsIso (coeffTensorRel (TauCeti.skeletonObj C (n + 1)) (skelSubset C n) M n) :=
    isIso_coeffTensorRel_of_concentrated (TauCeti.skeletonObj C (n + 1))
      (skelSubset C n) M n hzero hproj
  exact whiskerRightIso
      (TopPair.singularHomologyMapIso (ModuleCat.of R R) (skelPairSubsetIso C n) n).symm M ≪≫
    asIso (coeffTensorRel (TauCeti.skeletonObj C (n + 1)) (skelSubset C n) M n) ≪≫
    TopPair.singularHomologyMapIso M (skelPairSubsetIso C n) n

private theorem coeffTensorAbs_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (j : ℕ) :
    (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) j ▷ M) ≫ coeffTensorAbs Y M j =
      coeffTensorAbs X M j ≫ SSet.homologyMap (TopCat.toSSet.map f) M j := by
  have hcr := TopCat.singularHomologyCross_naturality f (𝟙 ptTop.{u})
    (ModuleCat.of R R) M j 0 j (add_zero j)
  rw [CategoryTheory.Functor.map_id] at hcr
  have hwh : (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) j ▷ M) ≫
      (𝟙 _ ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)) =
    (𝟙 _ ⊗ₘ inv (ptTop.{u}.singularHomology₀ε M)) ≫
      (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) j ⊗ₘ 𝟙 _) := by
    simp only [whiskerRight_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  have htop : SSet.homologyMap (TopCat.toSSet.map (f ⊗ₘ 𝟙 ptTop.{u}))
        (ModuleCat.of R R ⊗ M) j ≫
      SSet.homologyMap (TopCat.toSSet.map (fstPtIso Y).hom) (ModuleCat.of R R ⊗ M) j =
    SSet.homologyMap (TopCat.toSSet.map (fstPtIso X).hom) (ModuleCat.of R R ⊗ M) j ≫
      SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R ⊗ M) j := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
      show (f ⊗ₘ 𝟙 ptTop.{u}) ≫ (fstPtIso Y).hom = (fstPtIso X).hom ≫ f by
        ext x
        rfl]
  have hnatLam := ((HomologicalComplex.homologyMap_comp _ _ j).symm.trans
    (congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ j)
      (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).naturality
        (TopCat.toSSet.map f)))).trans (HomologicalComplex.homologyMap_comp _ _ j)
  let εX := (𝟙 (((singularHomologyFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)).obj X) ⊗ₘ
    inv (ptTop.{u}.singularHomology₀ε M))
  let crX := TopCat.singularHomologyCross X ptTop.{u} (ModuleCat.of R R) M j 0 j (add_zero j)
  let fX := SSet.homologyMap (TopCat.toSSet.map (fstPtIso X).hom) (ModuleCat.of R R ⊗ M) j
  let lamX := HomologicalComplex.homologyMap
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).app (TopCat.toSSet.obj X)) j
  let lamY := HomologicalComplex.homologyMap
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (lam M)).app (TopCat.toSSet.obj Y)) j
  let fM := SSet.homologyMap (TopCat.toSSet.map f) M j
  have s1 : (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) j ▷ M) ≫
        coeffTensorAbs Y M j =
      εX ≫ (crX ≫ SSet.homologyMap (TopCat.toSSet.map (f ⊗ₘ 𝟙 ptTop.{u}))
        (ModuleCat.of R R ⊗ M) j) ≫
        SSet.homologyMap (TopCat.toSSet.map (fstPtIso Y).hom) (ModuleCat.of R R ⊗ M) j ≫ lamY := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (hwh =≫ _).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (εX ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans (hcr =≫ _)
  have s2 : εX ≫ (crX ≫ SSet.homologyMap (TopCat.toSSet.map (f ⊗ₘ 𝟙 ptTop.{u}))
        (ModuleCat.of R R ⊗ M) j) ≫
        SSet.homologyMap (TopCat.toSSet.map (fstPtIso Y).hom) (ModuleCat.of R R ⊗ M) j ≫ lamY =
      εX ≫ crX ≫ fX ≫ lamX ≫ fM := by
    refine congrArg (εX ≫ ·) ?_
    refine (Category.assoc crX _ _).trans (congrArg (crX ≫ ·) ?_)
    refine ((Category.assoc _ _ lamY).symm.trans (htop =≫ lamY)).trans ?_
    exact (Category.assoc fX _ lamY).trans (congrArg (fX ≫ ·) hnatLam)
  have s3 : εX ≫ crX ≫ fX ≫ lamX ≫ fM = coeffTensorAbs X M j ≫ fM := by
    refine (congrArg (εX ≫ ·) ((congrArg (crX ≫ ·) (Category.assoc fX lamX fM).symm).trans
      (Category.assoc crX (fX ≫ lamX) fM).symm)).trans ?_
    exact (Category.assoc εX (crX ≫ fX ≫ lamX) fM).symm
  exact s1.trans (s2.trans s3)

/-- **Cellular chain complex with tensored coefficients.** For any relative CW complex `C ⊆ B`,
commutative ring `R`, and `R`-module `M`, tensoring the `R`-coefficient cellular chain complex
`C_*(C; R)` on the right with `M` is isomorphic as a chain complex to `C_*(C; M)`. -/
def cellularChainComplexTensorIso :
    ((tensorRight M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (TauCeti.cellularChainComplex C (ModuleCat.of R R)) ≅
      TauCeti.cellularChainComplex C M := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      eqToIso (by simp [TauCeti.cellularChainComplex_X]) ≪≫
      cellularChainGroupTensorIso C R M n ≪≫
      eqToIso (TauCeti.cellularChainComplex_X C M n).symm) ?_
  intro i j hij
  have hij' : j + 1 = i := by simpa using hij
  subst hij'
  simp only [Functor.mapHomologicalComplex_obj_d, TauCeti.cellularChainComplex_d, Iso.trans_hom,
    eqToIso.hom, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  erw [show ((tensorRight M).map (TauCeti.cellularDifferential C (ModuleCat.of R R) j)) =
      TauCeti.cellularDifferential C (ModuleCat.of R R) j ▷ M from rfl]
  simp only [TauCeti.cellularDifferential_eq_skeletonPairδ_comp_skeletonPairπ,
    cellularChainGroupTensorIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, asIso_hom,
    TopPair.singularHomologyMapIso_hom, TopPair.singularHomologyMapIso_inv, Category.assoc]
  rw [comp_whiskerRight_assoc]
  have hδnatM := TopPair.singularHomologyδ_naturality M (skelPairSubsetIso C (j + 1)).hom (j + 1) j
  have hπnatR := TopPair.singularHomologyπ_naturality (R := ModuleCat.of R R)
    (skelPairSubsetIso C j).inv j
  have hπnatM := TopPair.singularHomologyπ_naturality (R := M) (skelPairSubsetIso C j).hom j
  have hπR : TauCeti.skeletonPairπ C (ModuleCat.of R R) j ≫
      TopPair.singularHomologyMap (skelPairSubsetIso C j).inv (ModuleCat.of R R) j =
      (TopPair.ofSubset (skelSubset C j)).singularHomologyπ (ModuleCat.of R R) j := by
    dsimp only [skelPairSubsetIso] at hπnatR
    rw [TopPair.ofSubsetPreimageValIso_inv_fst] at hπnatR
    erw [← hπnatR, TopCat.toSSet.map_id, SSet.homologyMap_id, Category.id_comp]
  have hδR := TopPair.singularHomologyδ_naturality (ModuleCat.of R R)
    (skelPairSubsetIso C (j + 1)).hom (j + 1) j
  have hδR' : TauCeti.skeletonPairδ C (ModuleCat.of R R) j =
      TopPair.singularHomologyMap (skelPairSubsetIso C (j + 1)).inv
        (ModuleCat.of R R) (j + 1) ≫
      (TopPair.ofSubset (skelSubset C (j + 1))).singularHomologyδ (ModuleCat.of R R) (j + 1) j ≫
      SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd (skelPairSubsetIso C (j + 1)).hom))
        (ModuleCat.of R R) j := by
    refine (Category.id_comp _).symm.trans ?_
    refine (congrArg (· ≫ _) (by
      rw [← TopPair.singularHomologyMap_id, ← (skelPairSubsetIso C (j + 1)).inv_hom_id,
        TopPair.singularHomologyMap_comp])).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hδR.symm)
  let δR := TauCeti.skeletonPairδ C (ModuleCat.of R R) j
  let πR0 := TauCeti.skeletonPairπ C (ModuleCat.of R R) j
  let mInvJ := TopPair.singularHomologyMap (skelPairSubsetIso C j).inv (ModuleCat.of R R) j
  let mInvJ1 := TopPair.singularHomologyMap (skelPairSubsetIso C (j + 1)).inv
    (ModuleCat.of R R) (j + 1)
  let δSubR := (TopPair.ofSubset (skelSubset C (j + 1))).singularHomologyδ
    (ModuleCat.of R R) (j + 1) j
  let sndMapR := SSet.homologyMap
    (TopCat.toSSet.map (TopPair.Hom.snd (skelPairSubsetIso C (j + 1)).hom)) (ModuleCat.of R R) j
  let πSubR := (TopPair.ofSubset (skelSubset C j)).singularHomologyπ (ModuleCat.of R R) j
  have hR_base : δR ≫ πR0 ≫ mInvJ = mInvJ1 ≫ δSubR ≫ sndMapR ≫ πSubR := by
    refine (congrArg (δR ≫ ·) hπR).trans ((hδR' =≫ πSubR).trans ?_)
    exact (Category.assoc mInvJ1 (δSubR ≫ sndMapR) πSubR).trans
      (congrArg (mInvJ1 ≫ ·) (Category.assoc δSubR sndMapR πSubR))
  have hR_step : (δR ▷ M) ≫ (πR0 ▷ M) ≫ (mInvJ ▷ M) =
      (mInvJ1 ▷ M) ≫ (δSubR ▷ M) ≫ (sndMapR ▷ M) ≫ (πSubR ▷ M) := by
    refine ((congrArg ((δR ▷ M) ≫ ·) (comp_whiskerRight πR0 mInvJ M).symm).trans
      (comp_whiskerRight δR (πR0 ≫ mInvJ) M).symm).trans ?_
    refine (congrArg (· ▷ M) hR_base).trans ?_
    refine (comp_whiskerRight mInvJ1 (δSubR ≫ sndMapR ≫ πSubR) M).trans ?_
    refine congrArg ((mInvJ1 ▷ M) ≫ ·) ((comp_whiskerRight δSubR (sndMapR ≫ πSubR) M).trans ?_)
    exact congrArg ((δSubR ▷ M) ≫ ·) (comp_whiskerRight sndMapR πSubR M)
  have hπM : (TopPair.ofSubset (skelSubset C j)).singularHomologyπ M j ≫
      TopPair.singularHomologyMap (skelPairSubsetIso C j).hom M j =
      TauCeti.skeletonPairπ C M j := by
    dsimp only [skelPairSubsetIso] at hπnatM
    rw [TopPair.ofSubsetPreimageValIso_hom_fst] at hπnatM
    erw [← hπnatM, TopCat.toSSet.map_id, SSet.homologyMap_id, Category.id_comp]
  let cRel1 := coeffTensorRel (TauCeti.skeletonObj C (j + 2)) (skelSubset C (j + 1)) M (j + 1)
  let mHom1 := TopPair.singularHomologyMap (skelPairSubsetIso C (j + 1)).hom M (j + 1)
  let δM := TauCeti.skeletonPairδ C M j
  let πM0 := TauCeti.skeletonPairπ C M j
  let δSubM := (TopPair.ofSubset (skelSubset C (j + 1))).singularHomologyδ M (j + 1) j
  let sndMapM := SSet.homologyMap
    (TopCat.toSSet.map (TopPair.Hom.snd (skelPairSubsetIso C (j + 1)).hom)) M j
  let cAbs := coeffTensorAbs (TopPair.ofSubset (skelSubset C (j + 1))).snd M j
  let cAbs0 := coeffTensorAbs (TauCeti.skeletonObj C (j + 1)) M j
  let πSubM := (TopPair.ofSubset (skelSubset C j)).singularHomologyπ M j
  let cRel0 := coeffTensorRel (TauCeti.skeletonObj C (j + 1)) (skelSubset C j) M j
  let mHom0 := TopPair.singularHomologyMap (skelPairSubsetIso C j).hom M j
  have hcore : cRel1 ≫ mHom1 ≫ δM ≫ πM0 =
      (δSubR ▷ M) ≫ (sndMapR ▷ M) ≫ (πSubR ▷ M) ≫ cRel0 ≫ mHom0 := by
    have h1 := coeffTensorRel_comp_δ (TauCeti.skeletonObj C (j + 2)) (skelSubset C (j + 1)) M j
    have h2 := coeffTensorAbs_naturality R M (TopPair.Hom.snd (skelPairSubsetIso C (j + 1)).hom) j
    have h3 := coeffTensorAbs_comp_π (TauCeti.skeletonObj C (j + 1)) (skelSubset C j) M j
    have s1 : cRel1 ≫ mHom1 ≫ δM ≫ πM0 = (δSubR ▷ M) ≫ cAbs ≫ sndMapM ≫ πM0 := by
      refine (congrArg (cRel1 ≫ ·)
        (((Category.assoc mHom1 δM πM0).symm.trans (hδnatM.symm =≫ πM0)).trans
          (Category.assoc δSubM sndMapM πM0))).trans ?_
      refine ((Category.assoc cRel1 δSubM (sndMapM ≫ πM0)).symm.trans
        (h1 =≫ (sndMapM ≫ πM0))).trans ?_
      exact Category.assoc (δSubR ▷ M) cAbs (sndMapM ≫ πM0)
    have s2 : (δSubR ▷ M) ≫ cAbs ≫ sndMapM ≫ πM0 =
        (δSubR ▷ M) ≫ (sndMapR ▷ M) ≫ (πSubR ▷ M) ≫ cRel0 ≫ mHom0 := by
      refine congrArg ((δSubR ▷ M) ≫ ·) ?_
      refine (((Category.assoc cAbs sndMapM πM0).symm.trans (h2.symm =≫ πM0)).trans
        (Category.assoc (sndMapR ▷ M) cAbs0 πM0)).trans ?_
      refine congrArg ((sndMapR ▷ M) ≫ ·) ?_
      refine (congrArg (cAbs0 ≫ ·) hπM.symm).trans ?_
      exact ((Category.assoc cAbs0 πSubM mHom0).symm.trans (h3 =≫ mHom0)).trans
        (Category.assoc (πSubR ▷ M) cRel0 mHom0)
    exact s1.trans s2
  have hstep :
      (δR ▷ M) ≫ (πR0 ▷ M) ≫ (mInvJ ▷ M) ≫ cRel0 ≫ mHom0 =
      (mInvJ1 ▷ M) ≫ cRel1 ≫ mHom1 ≫ δM ≫ πM0 :=
    ((reassoc_of% hR_step) (cRel0 ≫ mHom0)).trans
      (congrArg ((mInvJ1 ▷ M) ≫ ·) hcore.symm)
  simpa only [Category.assoc] using
    congrArg (fun φ ↦ eqToHom _ ≫ φ ≫ eqToHom (TauCeti.cellularChainComplex_X C M j).symm)
      hstep.symm

omit [T2Space B] in
/-- The coproduct coordinate projection `∐_{cell C n} M ⟶ M` onto cell `i`. -/
def cellCoprodProj (n : ℕ) (i : cell C n) : (∐ fun _ : cell C n ↦ M) ⟶ M :=
  Sigma.desc fun l ↦ @ite _ (l = i) (Classical.decEq (cell C n) l i) (𝟙 M) 0

omit [T2Space B] in
@[reassoc (attr := simp)]
theorem iota_cellCoprodProj (n : ℕ) (l i : cell C n) :
    Sigma.ι (fun _ : cell C n ↦ M) l ≫ cellCoprodProj C R M n i =
      @ite _ (l = i) (Classical.decEq (cell C n) l i) (𝟙 M) 0 :=
  Sigma.ι_comp_desc _ l

omit [T2Space B] in
/-- Two morphisms into `∐_{cell C n} M` agree if they agree after every coordinate projection
`cellCoprodProj`. -/
theorem coprod_hom_ext_of_cellCoprodProj {Z : ModuleCat.{u} R} (n : ℕ)
    {f g : Z ⟶ ∐ fun _ : cell C n ↦ M}
    (h : ∀ i : cell C n, f ≫ cellCoprodProj C R M n i = g ≫ cellCoprodProj C R M n i) :
    f = g := by
  classical
  let e := ModuleCat.coprodIsoDirectSum (fun _ : cell C n ↦ M)
  rw [← cancel_mono e.hom]
  ext z i
  have hproj : ∀ (k : cell C n),
      (DirectSum.component R (cell C n) (fun _ ↦ M) k) ∘ₗ e.hom.hom =
        (cellCoprodProj C R M n k).hom := by
    intro k
    have hcat : e.hom ≫ ModuleCat.ofHom (DirectSum.component R (cell C n) (fun _ ↦ M) k) =
        cellCoprodProj C R M n k := by
      refine Sigma.hom_ext _ _ fun l ↦ ?_
      rw [iota_cellCoprodProj]
      ext m
      simp only [e, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        ModuleCat.ι_coprodIsoDirectSum_hom_apply, DirectSum.component.of]
      split_ifs with hlk
      · subst hlk
        simp
      · simp
    exact congrArg ModuleCat.Hom.hom hcat
  have hi := congrArg (fun φ : Z ⟶ M ↦ φ.hom z) (h i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi ⊢
  rw [← hproj i, LinearMap.comp_apply, LinearMap.comp_apply] at hi
  exact hi

/-- **Matrix entry formula for `cellularDifferential C R k ▷ M`.** Under the coproduct
identification `cellularChainGroup C R k ⊗ M ≅ (∐ R) ⊗ M ≅ ∐ M`, the `(j, i)` matrix entry of
`cellularDifferential C R k ▷ M` is multiplication by `cellularIncidence C R k i j`. -/
theorem cellularDifferential_tensorRight_entry (k : ℕ) (j : cell C (k + 1)) (i : cell C k) :
    ((Sigma.ι (fun _ : cell C (k + 1) ↦ ModuleCat.of R R) j ≫
        (TauCeti.cellularChainGroupIso C (ModuleCat.of R R) (k + 1)).inv) ▷ M) ≫
      (TauCeti.cellularDifferential C (ModuleCat.of R R) k ▷ M) ≫
      ((TauCeti.cellularChainGroupIso C (ModuleCat.of R R) k).hom ▷ M) ≫
      (inv (sigmaComparison (tensorRight M) (fun _ : cell C k ↦ ModuleCat.of R R)) ≫
        Limits.Sigma.map fun _ ↦ (λ_ M).hom) ≫
      cellCoprodProj C R M k i =
    TauCeti.cellularIncidence C R k i j • (λ_ M).hom := by
  classical
  have h1 :
      Sigma.ι (fun _ : cell C (k + 1) ↦ ModuleCat.of R R) j ≫
        (TauCeti.cellularChainGroupIso C (ModuleCat.of R R) (k + 1)).inv ≫
        TauCeti.cellularDifferential C (ModuleCat.of R R) k ≫
        (TauCeti.cellularChainGroupIso C (ModuleCat.of R R) k).hom ≫
        cellCoprodProj C R (ModuleCat.of R R) k i =
      TauCeti.cellularIncidence C R k i j • 𝟙 (ModuleCat.of R R) := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
    rw [show r = r • (1 : R) by simp]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, map_smul, ModuleCat.hom_smul,
      LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
    congr 1
    rw [(TauCeti.cellularChainBasis_apply C R (k + 1) j).symm,
      TauCeti.cellularDifferential_basis C R k j, Finsupp.sum, map_sum, map_sum,
      Finset.sum_eq_single i]
    · simp only [map_smul, TauCeti.cellularChainBasis_apply, Iso.inv_hom_id_apply]
      have hi := congrArg (fun φ ↦ φ.hom (1 : R)) (iota_cellCoprodProj C R (ModuleCat.of R R) k i i)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ↓reduceIte, ModuleCat.hom_id,
        LinearMap.id_apply] at hi
      rw [hi, TauCeti.cellularBoundaryColumn_apply]
    · intro l _ hli
      simp only [map_smul, TauCeti.cellularChainBasis_apply, Iso.inv_hom_id_apply]
      have hl := congrArg (fun φ ↦ φ.hom (1 : R)) (iota_cellCoprodProj C R (ModuleCat.of R R) k l i)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hli, ↓reduceIte, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hl
      rw [hl, smul_zero]
    · intro hi
      rw [Finsupp.notMem_support_iff.1 hi]
      simp
  have hproj_comm :
      (inv (sigmaComparison (tensorRight M) (fun _ : cell C k ↦ ModuleCat.of R R)) ≫
        Limits.Sigma.map fun _ ↦ (λ_ M).hom) ≫ cellCoprodProj C R M k i =
      (cellCoprodProj C R (ModuleCat.of R R) k i ▷ M) ≫ (λ_ M).hom := by
    rw [← cancel_epi (sigmaComparison (tensorRight M) (fun _ : cell C k ↦ ModuleCat.of R R))]
    refine Sigma.hom_ext _ _ fun l ↦ ?_
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [Sigma.ι_map_assoc, iota_cellCoprodProj]
    have hsc : Sigma.ι (fun _ : cell C k ↦ (tensorRight M).obj (ModuleCat.of R R)) l ≫
        sigmaComparison (tensorRight M) (fun _ : cell C k ↦ ModuleCat.of R R) =
        Sigma.ι (fun _ : cell C k ↦ ModuleCat.of R R) l ▷ M :=
      ι_comp_sigmaComparison (tensorRight M) (fun _ : cell C k ↦ ModuleCat.of R R) l
    rw [reassoc_of% hsc, ← comp_whiskerRight_assoc, iota_cellCoprodProj]
    split_ifs
    · simp
    · simp
  rw [hproj_comm, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, ← comp_whiskerRight]
  have h1' :
      (((Sigma.ι (fun _ : cell C (k + 1) ↦ ModuleCat.of R R) j ≫
            (TauCeti.cellularChainGroupIso C (ModuleCat.of R R) (k + 1)).inv) ≫
          TauCeti.cellularDifferential C (ModuleCat.of R R) k) ≫
        (TauCeti.cellularChainGroupIso C (ModuleCat.of R R) k).hom) ≫
        cellCoprodProj C R (ModuleCat.of R R) k i =
      TauCeti.cellularIncidence C R k i j • 𝟙 (ModuleCat.of R R) := by
    simpa only [Category.assoc] using h1
  rw [h1']
  ext x
  simp [ModuleCat.hom_smul]

end CWComplexCoeff

section ZeroCellHomology

/-- Every nonempty absolute CW complex has at least one `0`-cell. -/
theorem nonempty_cell_zero {B : TopCat.{u}} [T2Space B] [CWComplex (univ : Set B)] (b₀ : B) :
    Nonempty (cell (univ : Set B) 0) := by
  have hmem : b₀ ∈ (univ : Set B) := trivial
  rw [← union_iUnion_openCell_eq_complex (C := (univ : Set B)), empty_union, mem_iUnion] at hmem
  obtain ⟨n, hmem⟩ := hmem
  rw [mem_iUnion] at hmem
  obtain ⟨j, _⟩ := hmem
  have hrec : ∀ m : ℕ, Nonempty (cell (univ : Set B) m) → Nonempty (cell (univ : Set B) 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rintro ⟨c⟩
      rcases m with _ | k
      · exact ⟨c⟩
      · have hfr : map (k + 1) c (Pi.single 0 (1 : ℝ)) ∈
            (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞) : Set B) :=
          cellFrontier_subset_skeletonLT (k + 1) c
            ⟨Pi.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one], rfl⟩
        obtain ⟨m', hm', c', _⟩ := CWComplex.mem_skeletonLT_iff.mp hfr
        exact ih m' (by exact_mod_cast hm') ⟨c'⟩
  exact hrec n ⟨j⟩

/-- In a path-connected CW complex `B`, the canonical map
`M ──(ι j₀)──► C_0(B; R) ⊗ M ──(pOpcycles 0)──► H_0(C_*(B; R) ⊗ M)` induced by any `0`-cell `j₀`
is an isomorphism. -/
theorem isIso_zeroCell_to_homologyZero {B : TopCat.{u}} [T2Space B] [CWComplex (univ : Set B)]
    [PathConnectedSpace B] (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
    (j₀ : cell (univ : Set B) 0) :
    let K : ChainComplex (ModuleCat.{u} R) ℕ :=
      ((tensorRight M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (TauCeti.cellularChainComplex (univ : Set B) (ModuleCat.of R R))
    IsIso ((λ_ M).inv ≫
      (Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) j₀ ▷ M) ≫
      ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) 0).inv ▷ M) ≫
      eqToHom (congrArg (tensorRight M).obj
        (TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) 0).symm) ≫
      K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) := by
  intro K
  let C := TauCeti.cellularChainComplex (univ : Set B) (ModuleCat.of R R)
  let aug := TauCeti.cellularAugmentation (univ : Set B) (ModuleCat.of R R)
  let hX0 := TauCeti.cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) 0
  have haug_d : C.d 1 0 ≫ eqToHom hX0 ≫ aug = 0 := by
    rw [TauCeti.cellularChainComplex_d]
    simp [aug]
  have haug_M : K.d 1 0 ≫ (eqToHom (congrArg (tensorRight M).obj hX0) ≫ (aug ▷ M) ≫ (λ_ M).hom) =
      0 := by
    change (C.d 1 0 ▷ M) ≫ _ = 0
    have h1 : (C.d 1 0 ▷ M) ≫ (eqToHom hX0 ▷ M) ≫ (aug ▷ M) = 0 := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, haug_d, MonoidalPreadditive.zero_whiskerRight]
    have h2 : eqToHom (congrArg (tensorRight M).obj hX0) = eqToHom hX0 ▷ M :=
      (eqToHom_map (tensorRight M) _).symm
    rw [h2, ← Category.assoc, ← Category.assoc, Category.assoc (C.d 1 0 ▷ M), h1, zero_comp]
  let εM : K.homology 0 ⟶ M :=
    K.isoHomologyι₀.hom ≫
      K.descOpcycles (eqToHom (congrArg (tensorRight M).obj hX0) ≫ (aug ▷ M) ≫ (λ_ M).hom)
        1 (by simp) haug_M
  have : IsIso (C.descOpcycles (eqToHom hX0 ≫ aug) 1 (by simp) haug_d) := by
    dsimp only [aug, hX0]
    rw [TauCeti.descOpcycles_cellularAugmentation]
    have : PathConnectedSpace (TopCat.of (univ : Set B)) :=
      (Homeomorph.Set.univ B).symm.surjective.pathConnectedSpace
        (Homeomorph.Set.univ B).symm.continuous
    infer_instance
  have hcolimC : IsColimit (CokernelCofork.ofπ (eqToHom hX0 ≫ aug) haug_d) := by
    have hpi : C.pOpcycles 0 ≫ C.descOpcycles (eqToHom hX0 ≫ aug) 1 (by simp) haug_d =
        eqToHom hX0 ≫ aug := C.p_descOpcycles _ 1 (by simp) haug_d
    exact (C.opcyclesIsCokernel 1 0 (by simp)).ofIsoColimit
      (Cofork.ext (asIso (C.descOpcycles _ 1 _ haug_d)) hpi)
  have hcolimM : IsColimit (CokernelCofork.ofπ
      (eqToHom (congrArg (tensorRight M).obj hX0) ≫ (aug ▷ M) ≫ (λ_ M).hom) haug_M) := by
    have hpres := isColimitOfPreserves (tensorRight M) hcolimC
    let mkCoc {W : ModuleCat.{u} R} (w : K.X 0 ⟶ W) (hw : K.d 1 0 ≫ w = 0) :
        Cocone (parallelPair (C.d 1 0) 0 ⋙ tensorRight M) :=
      Cocone.mk W
        { app := fun x ↦ match x with
            | .zero => 0
            | .one => w
          naturality := by
            rintro (_ | _) (_ | _) g
            · cases g
              simp
            · cases g
              · change C.d 1 0 ▷ M ≫ w = 0 ≫ 𝟙 W
                rw [zero_comp]
                exact hw
              · simp
            · cases g
            · cases g
              simp }
    have hmap : eqToHom (congrArg (tensorRight M).obj hX0) ≫ (aug ▷ M) =
        (tensorRight M).map (eqToHom hX0 ≫ aug) := by
      rw [Functor.map_comp, eqToHom_map]
      rfl
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun {W} w hw ↦ (λ_ M).inv ≫ hpres.desc (mkCoc w hw))
      (fun {W} w hw ↦ by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc, hmap]
        exact hpres.fac (mkCoc w hw) WalkingParallelPair.one)
      (fun {W} w hw m hm ↦ by
        rw [Iso.eq_inv_comp]
        refine hpres.uniq (mkCoc w hw) ((λ_ M).hom ≫ m) fun x ↦ match x with
          | .zero => by
            change (tensorRight M).map (C.d 1 0 ≫ eqToHom hX0 ≫ aug) ≫ (λ_ M).hom ≫ m = 0
            rw [haug_d, Functor.map_zero, zero_comp]
          | .one => by
            change (tensorRight M).map (eqToHom hX0 ≫ aug) ≫ (λ_ M).hom ≫ m = w
            rw [← hmap, Category.assoc, ← Category.assoc _ _ m, ← Category.assoc _ _ m]
            exact hm)
  have : IsIso (K.descOpcycles
      (eqToHom (congrArg (tensorRight M).obj hX0) ≫ (aug ▷ M) ≫ (λ_ M).hom) 1
      (by simp) haug_M) := by
    have heq : K.descOpcycles _ 1 (by simp) haug_M =
        ((K.opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso hcolimM).hom :=
      (cancel_epi (K.pOpcycles 0)).1 ((K.p_descOpcycles _ 1 (by simp) haug_M).trans
        (IsColimit.comp_coconePointUniqueUpToIso_hom (K.opcyclesIsCokernel 1 0 (by simp))
          hcolimM WalkingParallelPair.one).symm)
    rw [heq]
    infer_instance
  have : IsIso εM := by
    dsimp only [εM]
    infer_instance
  have hcomp_id :
      ((λ_ M).inv ≫ (Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) j₀ ▷ M) ≫
        ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) 0).inv ▷ M) ≫
        eqToHom (congrArg (tensorRight M).obj hX0.symm) ≫
        K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫ εM = 𝟙 M := by
    dsimp only [εM, aug]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, K.p_descOpcycles]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc (Sigma.ι _ j₀),
      TauCeti.ι_cellularChainGroupIso_inv_comp_cellularAugmentation (univ : Set B)
        (ModuleCat.of R R) j₀, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  have : IsIso (((λ_ M).inv ≫
      (Sigma.ι (fun _ : cell (univ : Set B) 0 ↦ ModuleCat.of R R) j₀ ▷ M) ≫
      ((TauCeti.cellularChainGroupIso (univ : Set B) (ModuleCat.of R R) 0).inv ▷ M) ≫
      eqToHom (congrArg (tensorRight M).obj hX0.symm) ≫
      K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫ εM) := by
    rw [hcomp_id]
    infer_instance
  exact IsIso.of_isIso_comp_right _ εM

end ZeroCellHomology

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
