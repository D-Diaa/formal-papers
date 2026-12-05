/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.DiscreteTowerMilnor
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SpectralObject
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Constructions
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Canonical

/-!
# Shapiro's Lemma, the Hochschild–Serre Five-Term Sequence, and the Filtered Spectral Sequence

Develops Shapiro's lemma, the Hochschild–Serre five-term exact sequence, and the filtered
Hochschild–Serre spectral sequence for continuous cohomology of profinite groups and discrete
module towers under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.JannsenCohomology.DiscreteGModuleTower.coind`: coinduced tower of
  discrete `G`-modules from a subgroup `U`.
* `PaperLib.NumberTheory.JannsenCohomology.contCochainComplexInt`, `hsFiltrationSubmodule`,
  `hsIncreasingFiltration`, `hochschildSerreSpectralSequence`: the `ℤ`-indexed continuous cochain
  complex, Hochschild–Serre filtration, and filtered spectral sequence.

## Main results

* Low-degree and all-degree Shapiro isomorphisms for `contCohomology ℤ` and inverse-limit Shapiro
  isomorphisms `H^k_cont(G, lim (coind T)) ≃+ lim H^k_cont(U, T_n)` (`k = 0, 1, 2`).
* Exactness of the Hochschild–Serre five-term sequence
  `0 → H¹_cont(G ⧸ N, M^N) → H¹_cont(G, M) → H¹(N, M)^{G ⧸ N} →`
  `H²_cont(G ⧸ N, M^N) → H²_cont(G, M)`.
* Coboundary preservation and edge identification `F^n C^n ≃ C^n_cont(G ⧸ N, M)` for the
  Hochschild–Serre filtration.

## References

* G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. **74**
  (1953), 110–134.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapter I–II.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Chapter 6–7.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti

universe u v w

/-! ## Section 1: Shapiro's Lemma for Continuous Cohomology -/

section ShapiroAllDegrees

/-- All-degree Shapiro isomorphism
`H^n(G, Coind_U^G A) ≅ H^n(U, A)` for a closed subgroup `U` of a profinite group `G` and a
discrete continuous `U`-module `A`. -/
def shapiroContinuousCohomologyIso
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsClosed (U : Set G))
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A] (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ G (DiscreteCoind G U A)) ≅
      continuousCohomology n (ofDiscreteModule ℤ U A) :=
  TauCeti.ContinuousCohomology.shapiroIso U hU A n

/-- All-degree Shapiro isomorphism for smooth discrete topological representations over an
arbitrary topological ring `R`. -/
def shapiroContinuousCohomologyTopRepIso
    (R : Type v) [Ring R] [TopologicalSpace R]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsClosed (U : Set G))
    (A : SmoothDiscreteTopRep.{v, u, u} R U) (n : ℕ) :
    continuousCohomology n (coindTopRep R G U A).obj ≅ continuousCohomology n A.obj :=
  TauCeti.ContinuousCohomology.shapiroIsoTopRep U hU A n

/-- Vanishing of continuous cohomology transfers across coinduction in every degree. -/
theorem shapiroContinuousCohomology_subsingleton_iff
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsClosed (U : Set G))
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A] (n : ℕ) :
    Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G (DiscreteCoind G U A))) ↔
      Subsingleton (continuousCohomology n (ofDiscreteModule ℤ U A)) :=
  TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_discreteCoind_iff U hU A n

end ShapiroAllDegrees

section ShapiroContCohomology

/-- Scoped continuity of constant scalar multiplication on `DiscreteCoind G U A`, immediate from
the discrete topology on `DiscreteCoind G U A`. -/
scoped instance instContinuousConstSMulDiscreteCoind
    {R : Type u} [Ring R]
    {G : Type v} [Group G] [TopologicalSpace G]
    {U : Subgroup G}
    {A : Type w} [AddCommGroup A] [Module R A] [DistribMulAction U A] [SMulCommClass U R A] :
    ContinuousConstSMul R (DiscreteCoind G U A) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

private theorem evalLinear_subgroupSubtype_smul
    (R : Type u) [Ring R]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G)
    (A : Type w) [AddCommGroup A] [Module R A] [DistribMulAction U A] [SMulCommClass U R A]
    (u : U) (f : DiscreteCoind G U A) :
    DiscreteCoind.evalLinear (R := R) G U A (ContinuousMonoidHom.subgroupSubtype U u • f) =
      u • DiscreteCoind.evalLinear (R := R) G U A f := by
  rw [DiscreteCoind.evalLinear_apply, DiscreteCoind.evalLinear_apply,
    ← DiscreteCoind.eval_apply, ← DiscreteCoind.eval_apply]
  exact DiscreteCoind.eval_smul u f

/-- The canonical Shapiro homomorphism `H^k_cont(G, Coind_U^G A) ⟶ H^k_cont(U, A)` on continuous
inhomogeneous cohomology, induced by restriction to `U` and evaluation at `1`. -/
def contCohomologyShapiroMap
    (R : Type u) [Ring R]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : Subgroup G)
    (A : Type v) [AddCommGroup A] [Module R A] [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstSMul R A] [DistribMulAction U A] [SMulCommClass U R A] [ContinuousSMul U A]
    (k : ℕ) :
    contCohomology R G (DiscreteCoind G U A) k ⟶ contCohomology R U A k :=
  contCohomologyMap R (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.evalLinear (R := R) G U A) continuous_of_discreteTopology
    (evalLinear_subgroupSubtype_smul R G U A) k

/-- Naturality of `contCohomologyShapiroMap` with respect to `U`-equivariant `R`-linear maps. -/
theorem contCohomologyShapiroMap_naturality
    (R : Type u) [Ring R]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : Subgroup G)
    {A : Type v} [AddCommGroup A] [Module R A] [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstSMul R A] [DistribMulAction U A] [SMulCommClass U R A] [ContinuousSMul U A]
    {B : Type v} [AddCommGroup B] [Module R B] [TopologicalSpace B] [DiscreteTopology B]
    [ContinuousConstSMul R B] [DistribMulAction U B] [SMulCommClass U R B] [ContinuousSMul U B]
    (f : A →ₗ[R] B) (hf : ∀ (u : U) (a : A), f (u • a) = u • f a) (k : ℕ) :
    contCohomologyCoeffMap R G (DiscreteCoind.map f hf) continuous_of_discreteTopology
        (DiscreteCoind.map_smul f hf) k ≫ contCohomologyShapiroMap R G U B k =
      contCohomologyShapiroMap R G U A k ≫
        contCohomologyCoeffMap R U f continuous_of_discreteTopology hf k := by
  have hL :
      contCohomologyCoeffMap R G (DiscreteCoind.map f hf) continuous_of_discreteTopology
          (DiscreteCoind.map_smul f hf) k ≫ contCohomologyShapiroMap R G U B k =
        HomologicalComplex.homologyMap
          (contCochainComplexCoeffMap R G (DiscreteCoind.map f hf) continuous_of_discreteTopology
              (DiscreteCoind.map_smul f hf) ≫
            contCochainComplexMap R (ContinuousMonoidHom.subgroupSubtype U)
              (DiscreteCoind.evalLinear (R := R) G U B) continuous_of_discreteTopology
              (evalLinear_subgroupSubtype_smul R G U B)) k :=
    (HomologicalComplex.homologyMap_comp _ _ k).symm
  have hR :
      contCohomologyShapiroMap R G U A k ≫
          contCohomologyCoeffMap R U f continuous_of_discreteTopology hf k =
        HomologicalComplex.homologyMap
          (contCochainComplexMap R (ContinuousMonoidHom.subgroupSubtype U)
              (DiscreteCoind.evalLinear (R := R) G U A) continuous_of_discreteTopology
              (evalLinear_subgroupSubtype_smul R G U A) ≫
            contCochainComplexCoeffMap R U f continuous_of_discreteTopology hf) k :=
    (HomologicalComplex.homologyMap_comp _ _ k).symm
  rw [hL, hR]
  congr 1
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun c ↦ ?_
  let φG := contCochainComplexCoeffMap R G (DiscreteCoind.map f hf)
    continuous_of_discreteTopology (DiscreteCoind.map_smul f hf)
  let φB := contCochainComplexMap R (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.evalLinear (R := R) G U B) continuous_of_discreteTopology
    (evalLinear_subgroupSubtype_smul R G U B)
  let φA := contCochainComplexMap R (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.evalLinear (R := R) G U A) continuous_of_discreteTopology
    (evalLinear_subgroupSubtype_smul R G U A)
  let φU := contCochainComplexCoeffMap R U f continuous_of_discreteTopology hf
  have h1 := LinearMap.congr_fun (contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G)
    (DiscreteCoind.map f hf) continuous_of_discreteTopology (DiscreteCoind.map_smul f hf) n) c
  have h2 := LinearMap.congr_fun (contCochainComplexMap_f_hom R
    (ContinuousMonoidHom.subgroupSubtype U) (DiscreteCoind.evalLinear (R := R) G U B)
    continuous_of_discreteTopology (evalLinear_subgroupSubtype_smul R G U B) n)
    ((φG.f n).hom c)
  have h3 := LinearMap.congr_fun (contCochainComplexMap_f_hom R
    (ContinuousMonoidHom.subgroupSubtype U) (DiscreteCoind.evalLinear (R := R) G U A)
    continuous_of_discreteTopology (evalLinear_subgroupSubtype_smul R G U A) n) c
  have h4 := LinearMap.congr_fun (contCochainComplexMap_f_hom R (ContinuousMonoidHom.id U) f
    continuous_of_discreteTopology hf n) ((φA.f n).hom c)
  have hlhs : (φB.f n).hom ((φG.f n).hom c) = _ := h2.trans (congrArg _ h1)
  have hrhs : (φU.f n).hom ((φA.f n).hom c) = _ := h4.trans (congrArg _ h3)
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  let c₀ : ContCochain G (DiscreteCoind G U A) n := c
  refine ContinuousMap.ext fun u ↦ ?_
  change contCochainMap (ContinuousMonoidHom.subgroupSubtype U)
      (DiscreteCoind.evalLinear (R := R) G U B) continuous_of_discreteTopology n
        (contCochainMap (ContinuousMonoidHom.id G) (DiscreteCoind.map f hf)
          continuous_of_discreteTopology n c₀) u =
    contCochainMap (ContinuousMonoidHom.id U) f continuous_of_discreteTopology n
        (contCochainMap (ContinuousMonoidHom.subgroupSubtype U)
          (DiscreteCoind.evalLinear (R := R) G U A) continuous_of_discreteTopology n c₀) u
  rw [contCochainMap_apply, contCochainMap_apply, contCochainMap_apply, contCochainMap_apply]
  change DiscreteCoind.evalLinear (R := R) G U B
      (DiscreteCoind.map f hf (c₀ (fun i ↦ (u i : G)))) =
    f (DiscreteCoind.evalLinear (R := R) G U A (c₀ (fun i ↦ (u i : G))))
  rw [DiscreteCoind.evalLinear_apply, DiscreteCoind.evalLinear_apply, DiscreteCoind.map_apply]

/-- Degree-`0` Shapiro isomorphism `H⁰_cont(G, Coind_U^G A) ≃+ H⁰_cont(U, A)`. -/
def contCohomologyZeroShapiroEquiv
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : Subgroup G)
    (A : Type w) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A] :
    contCohomology ℤ G (DiscreteCoind G U A) 0 ≃+ contCohomology ℤ U A 0 :=
  ((contCohomologyZeroEquiv G (DiscreteCoind G U A)).trans
    (TauCeti.ContCohomology.explicitShapiro0 G U A)).trans
    (contCohomologyZeroEquiv U A).symm

theorem contCohomologyZeroShapiroEquiv_apply
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : Subgroup G)
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A]
    (x : contCohomology ℤ G (DiscreteCoind G U A) 0) :
    contCohomologyZeroShapiroEquiv G U A x = (contCohomologyShapiroMap ℤ G U A 0).hom x := by
  apply (contCohomologyZeroEquiv U A).injective
  apply Subtype.ext
  have h1 : (contCohomologyZeroEquiv U A (contCohomologyZeroShapiroEquiv G U A x) : A) =
      (contCohomologyZeroEquiv G (DiscreteCoind G U A) x : DiscreteCoind G U A) 1 := by
    dsimp only [contCohomologyZeroShapiroEquiv, AddEquiv.trans_apply]
    rw [AddEquiv.apply_symm_apply]
    exact TauCeti.ContCohomology.explicitShapiro0_apply _
  have h2 := contCohomologyZeroEquiv_map (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.evalLinear (R := ℤ) G U A) continuous_of_discreteTopology
    (evalLinear_subgroupSubtype_smul ℤ G U A) x
  exact h1.trans (h2.trans (DiscreteCoind.evalLinear_apply (R := ℤ) _)).symm

/-- Degree-`1` Shapiro isomorphism `H¹_cont(G, Coind_U^G A) ≃+ H¹_cont(U, A)`, obtained by
conjugating `TauCeti.ContCohomology.explicitShapiro1` along `contCohomologyOneEquiv`. -/
def contCohomologyOneShapiroEquiv
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsClosed (U : Set G))
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A] :
    contCohomology ℤ G (DiscreteCoind G U A) 1 ≃+ contCohomology ℤ U A 1 :=
  ((contCohomologyOneEquiv G (DiscreteCoind G U A)).trans
    (TauCeti.ContCohomology.explicitShapiro1 G U A hU)).trans
    (contCohomologyOneEquiv U A).symm

theorem contCohomologyOneShapiroEquiv_apply
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsClosed (U : Set G))
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A]
    (x : contCohomology ℤ G (DiscreteCoind G U A) 1) :
    contCohomologyOneShapiroEquiv G U hU A x = (contCohomologyShapiroMap ℤ G U A 1).hom x := by
  apply (contCohomologyOneEquiv U A).injective
  have h1 : contCohomologyOneEquiv U A (contCohomologyOneShapiroEquiv G U hU A x) =
      TauCeti.ContCohomology.explicitShapiroMap1 G U A
        (contCohomologyOneEquiv G (DiscreteCoind G U A) x) := by
    dsimp only [contCohomologyOneShapiroEquiv, AddEquiv.trans_apply]
    rw [AddEquiv.apply_symm_apply, TauCeti.ContCohomology.explicitShapiro1_apply]
  have hmap := contCohomologyOneEquiv_map (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.evalLinear (R := ℤ) G U A) continuous_of_discreteTopology
    (evalLinear_subgroupSubtype_smul ℤ G U A) x
  have heval : (DiscreteCoind.evalLinear (R := ℤ) G U A).toAddMonoidHom =
      DiscreteCoind.eval G U A := AddMonoidHom.ext fun f ↦ by
    change DiscreteCoind.evalLinear (R := ℤ) G U A f = DiscreteCoind.eval G U A f
    rw [DiscreteCoind.evalLinear_apply, DiscreteCoind.eval_apply]
  have h2 : TauCeti.ContCohomology.explicitShapiroMap1 G U A
      (contCohomologyOneEquiv G (DiscreteCoind G U A) x) =
      TauCeti.ContCohomology.explicitMap1 G (DiscreteCoind G U A) U A
        (ContinuousMonoidHom.subgroupSubtype U)
        (DiscreteCoind.evalLinear (R := ℤ) G U A).toAddMonoidHom
        continuous_of_discreteTopology (evalLinear_subgroupSubtype_smul ℤ G U A)
        (contCohomologyOneEquiv G (DiscreteCoind G U A) x) := by
    change TauCeti.ContCohomology.explicitMap1 G (DiscreteCoind G U A) U A
        (ContinuousMonoidHom.subgroupSubtype U) (DiscreteCoind.eval G U A)
        DiscreteCoind.continuous_eval (TauCeti.ContCohomology.eval_subgroupSubtype_smul G U A)
        (contCohomologyOneEquiv G (DiscreteCoind G U A) x) = _
    simp only [heval]
  exact h1.trans (h2.trans hmap.symm)

/-- Degree-`2` Shapiro isomorphism `H²_cont(G, Coind_U^G A) ≃+ H²_cont(U, A)`, obtained by
conjugating `TauCeti.ContCohomology.explicitShapiro2` along `contCohomologyTwoEquiv`. -/
def contCohomologyTwoShapiroEquiv
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsClosed (U : Set G))
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A] :
    contCohomology ℤ G (DiscreteCoind G U A) 2 ≃+ contCohomology ℤ U A 2 :=
  ((contCohomologyTwoEquiv G (DiscreteCoind G U A)).trans
    (TauCeti.ContCohomology.explicitShapiro2 G U A hU)).trans
    (contCohomologyTwoEquiv U A).symm

theorem contCohomologyTwoShapiroEquiv_apply
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (hU : IsClosed (U : Set G))
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A]
    (x : contCohomology ℤ G (DiscreteCoind G U A) 2) :
    contCohomologyTwoShapiroEquiv G U hU A x = (contCohomologyShapiroMap ℤ G U A 2).hom x := by
  apply (contCohomologyTwoEquiv U A).injective
  have h1 : contCohomologyTwoEquiv U A (contCohomologyTwoShapiroEquiv G U hU A x) =
      TauCeti.ContCohomology.explicitShapiroMap2 G U A
        (contCohomologyTwoEquiv G (DiscreteCoind G U A) x) := by
    dsimp only [contCohomologyTwoShapiroEquiv, AddEquiv.trans_apply]
    rw [AddEquiv.apply_symm_apply, TauCeti.ContCohomology.explicitShapiro2_apply]
  have hmap := contCohomologyTwoEquiv_map (ContinuousMonoidHom.subgroupSubtype U)
    (DiscreteCoind.evalLinear (R := ℤ) G U A) continuous_of_discreteTopology
    (evalLinear_subgroupSubtype_smul ℤ G U A) x
  have heval : (DiscreteCoind.evalLinear (R := ℤ) G U A).toAddMonoidHom =
      DiscreteCoind.eval G U A := AddMonoidHom.ext fun f ↦ by
    change DiscreteCoind.evalLinear (R := ℤ) G U A f = DiscreteCoind.eval G U A f
    rw [DiscreteCoind.evalLinear_apply, DiscreteCoind.eval_apply]
  have h2 : TauCeti.ContCohomology.explicitShapiroMap2 G U A
      (contCohomologyTwoEquiv G (DiscreteCoind G U A) x) =
      TauCeti.ContCohomology.explicitMap2 G (DiscreteCoind G U A) U A
        (ContinuousMonoidHom.subgroupSubtype U)
        (DiscreteCoind.evalLinear (R := ℤ) G U A).toAddMonoidHom
        continuous_of_discreteTopology (evalLinear_subgroupSubtype_smul ℤ G U A)
        (contCohomologyTwoEquiv G (DiscreteCoind G U A) x) := by
    rw [TauCeti.ContCohomology.explicitShapiroMap2_def]
    simp only [heval]
  exact h1.trans (h2.trans hmap.symm)

end ShapiroContCohomology

/-! ### Coinduced Discrete `G`-Module Towers and Inverse-Limit Shapiro's Lemma -/

namespace DiscreteGModuleTower

section CoindTower

variable {R : Type u} [Ring R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : Subgroup G)

/-- The coinduced discrete `G`-module tower `n ↦ Coind_U^G (T.obj n)` associated to a discrete
`U`-module tower `T`. -/
@[expose]
def coind (T : DiscreteGModuleTower.{u, v, w} R U) :
    DiscreteGModuleTower.{u, v, max v w} R G where
  obj n := DiscreteCoind G U (T.obj n)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  topologicalSpace _ := inferInstance
  discreteTopology _ := inferInstance
  distribMulAction _ := inferInstance
  smulCommClass _ := inferInstance
  continuousSMul _ := inferInstance
  transition n := DiscreteCoind.map (G := G) (U := U) (T.transition n) (T.transition_smul n)
  transition_smul n := DiscreteCoind.map_smul (T.transition n) (T.transition_smul n)

@[simp]
theorem coind_obj (T : DiscreteGModuleTower.{u, v, w} R U) (n : ℕ) :
    (T.coind G U).obj n = DiscreteCoind G U (T.obj n) := rfl

theorem coind_transition_apply (T : DiscreteGModuleTower.{u, v, w} R U) (n : ℕ)
    (f : DiscreteCoind G U (T.obj (n + 1))) (g : G) :
    (show DiscreteCoind G U (T.obj n) from (T.coind G U).transition n f) g =
      T.transition n (f g) :=
  DiscreteCoind.map_apply (T.transition n) (T.transition_smul n) f g

private def towerMap {H : Type v} [Group H] [TopologicalSpace H]
    (T : DiscreteGModuleTower.{u, v, w} R H) {m n : ℕ} (hmn : m ≤ n) :
    T.obj n →ₗ[R] T.obj m :=
  T.toModuleTower.transitionOfLE hmn

private theorem towerMap_refl {H : Type v} [Group H] [TopologicalSpace H]
    (T : DiscreteGModuleTower.{u, v, w} R H) (m : ℕ) (x : T.obj m) :
    towerMap T le_rfl x = x := by
  change T.toModuleTower.transitionOfLE le_rfl x = x
  rw [ModuleTower.transitionOfLE_refl]
  rfl

private theorem towerMap_succ {H : Type v} [Group H] [TopologicalSpace H]
    (T : DiscreteGModuleTower.{u, v, w} R H) {m n : ℕ} (hmn : m ≤ n) (x : T.obj (n + 1)) :
    towerMap T (Nat.le_succ_of_le hmn) x = towerMap T hmn (T.transition n x) := by
  have h1 := ModuleTower.transitionOfLE_transition T.toModuleTower hmn x
  rw [T.toModuleTower_transition] at h1
  exact h1.symm

private theorem towerMap_smul {H : Type v} [Group H] [TopologicalSpace H]
    (T : DiscreteGModuleTower.{u, v, w} R H) {m n : ℕ} (hmn : m ≤ n) (u : H) (x : T.obj n) :
    towerMap T hmn (u • x) = u • towerMap T hmn x := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [towerMap_refl, towerMap_refl]
  | succ n hmn ih =>
    rw [towerMap_succ T hmn, towerMap_succ T hmn, T.transition_smul, ih]

private def coindAt (T : DiscreteGModuleTower.{u, v, w} R U) (n : ℕ)
    (f : (T.coind G U).obj n) : DiscreteCoind G U (T.obj n) := f

private theorem coind_towerMap_apply (T : DiscreteGModuleTower.{u, v, w} R U)
    {m n : ℕ} (hmn : m ≤ n) (f : (T.coind G U).obj n) (g : G) :
    coindAt G U T m (towerMap (T.coind G U) hmn f) g =
      towerMap T hmn (coindAt G U T n f g) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [towerMap_refl (T.coind G U), towerMap_refl T]
  | succ n hmn ih =>
    rw [towerMap_succ (T.coind G U) hmn, towerMap_succ T hmn, ih]
    exact congrArg (towerMap T hmn) (T.coind_transition_apply G U n f g)

/-- **Mittag-Leffler preservation under coinduction**: for a closed subgroup `U` of a profinite
group `G`, if a discrete `U`-module tower `T` satisfies the Mittag-Leffler condition, then so does
its coinduced tower `T.coind G U`. -/
theorem isMittagLeffler_coind [TotallyDisconnectedSpace G] (hU : IsClosed (U : Set G))
    (T : DiscreteGModuleTower.{u, v, w} R U) (hML : T.toModuleTower.IsMittagLeffler) :
    (T.coind G U).toModuleTower.IsMittagLeffler := by
  rw [ModuleTower.isMittagLeffler_iff_ranges] at hML ⊢
  intro n
  obtain ⟨m, hnm, hm⟩ := hML n
  refine ⟨m, hnm, fun r hmr ↦ le_antisymm
    ((T.coind G U).toModuleTower.range_transitionOfLE_le hnm hmr) ?_⟩
  rintro _ ⟨f, rfl⟩
  let φm : T.obj m →ₗ[R] T.obj n := towerMap T hnm
  let φr : T.obj r →ₗ[R] T.obj n := towerMap T (hnm.trans hmr)
  have hrange : LinearMap.range φr = LinearMap.range φm := hm r hmr
  let I : Type w := LinearMap.range φm
  let : DistribMulAction U I :=
    { smul := fun u y ↦ ⟨u • y.1, by
        rcases y.2 with ⟨x, hx⟩
        exact ⟨u • x, by rw [show φm (u • x) = u • φm x from towerMap_smul T hnm u x, hx]⟩⟩
      one_smul := fun y ↦ Subtype.ext (one_smul U y.1)
      mul_smul := fun u₁ u₂ y ↦ Subtype.ext (mul_smul u₁ u₂ y.1)
      smul_zero := fun u ↦ Subtype.ext (smul_zero u)
      smul_add := fun u y₁ y₂ ↦ Subtype.ext (smul_add u y₁.1 y₂.1) }
  let ψ : T.obj r →+ I :=
    { toFun := fun x ↦ ⟨φr x, by
        have hmem : φr x ∈ LinearMap.range φr := ⟨x, rfl⟩
        rwa [hrange] at hmem⟩
      map_zero' := Subtype.ext (map_zero φr)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add φr x₁ x₂) }
  have hψ_smul : ∀ (u : U) (x : T.obj r), ψ (u • x) = u • ψ x := fun u x ↦
    Subtype.ext (towerMap_smul T (hnm.trans hmr) u x)
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ LinearMap.range φr := by rwa [hrange]
    rcases hy' with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let f₀ : DiscreteCoind G U (T.obj m) := f
  let target : TauCeti.coind G U I :=
    ⟨fun g ↦ ⟨φm (f₀ g), ⟨f₀ g, rfl⟩⟩,
      TauCeti.mem_coind_iff.2
        ⟨f₀.isLocallyConstant.comp (fun a : T.obj m ↦ (⟨φm a, ⟨a, rfl⟩⟩ : I)),
          fun u g ↦ Subtype.ext <| by
            change φm (f₀ ((u : G) * g)) = u • φm (f₀ g)
            rw [f₀.apply_mul, show φm (u • f₀ g) = u • φm (f₀ g) from
              towerMap_smul T hnm u (f₀ g)]⟩⟩
  obtain ⟨f'0, hf'0⟩ := TauCeti.coindMap_surjective hU ψ hψ_smul hψ_surj target
  let f' : DiscreteCoind G U (T.obj r) := (DiscreteCoind.toCoind G U (T.obj r)).symm f'0
  refine ⟨f', DiscreteCoind.ext fun g ↦ ?_⟩
  change coindAt G U T n (towerMap (T.coind G U) (hnm.trans hmr) f') g =
    coindAt G U T n (towerMap (T.coind G U) hnm f₀) g
  rw [T.coind_towerMap_apply G U (hnm.trans hmr) f' g, T.coind_towerMap_apply G U hnm f₀ g]
  have hg := congrArg (fun h : TauCeti.coind G U I ↦ ((h : G → I) g).1) hf'0
  rw [TauCeti.coindMap_apply] at hg
  change φr (f' g) = φm (f₀ g)
  have hfg : f' g = (f'0 : G → T.obj r) g := by
    rw [show f' = (DiscreteCoind.toCoind G U (T.obj r)).symm f'0 from rfl,
      DiscreteCoind.coe_toCoind_symm]
  rw [hfg]
  exact hg

end CoindTower

section InverseLimitShapiro

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U : Subgroup G) (hU : IsClosed (U : Set G))
  (T : DiscreteGModuleTower.{0, u, u} ℤ U)

private def linearEquivToAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {mA : Module ℤ A} {mB : Module ℤ B}
    (e : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ A B _ _ mA mB) : A ≃+ B where
  toFun x := e x
  invFun y := e.symm y
  left_inv x := e.left_inv x
  right_inv y := e.right_inv y
  map_add' x y := e.map_add x y

private def contCohomologyIntAddEquivOfModule
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction H M] [ContinuousSMul H M]
    (m₁ m₂ : Module ℤ M)
    (c₁ : @ContinuousConstSMul ℤ M _ m₁.toSMul)
    (c₂ : @ContinuousConstSMul ℤ M _ m₂.toSMul)
    (s₁ : @SMulCommClass H ℤ M _ m₁.toSMul)
    (s₂ : @SMulCommClass H ℤ M _ m₂.toSMul)
    (k : ℕ) :
    @contCohomology ℤ _ H _ _ _ M _ m₁ _ _ c₁ _ s₁ _ k ≃+
      @contCohomology ℤ _ H _ _ _ M _ m₂ _ _ c₂ _ s₂ _ k := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim m₁ m₂
  exact AddEquiv.refl _

private lemma finite_contCohomology_int_congr_module
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M : Type w} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction H M] [ContinuousSMul H M]
    (m₁ m₂ : Module ℤ M)
    (c₁ : @ContinuousConstSMul ℤ M _ m₁.toSMul)
    (c₂ : @ContinuousConstSMul ℤ M _ m₂.toSMul)
    (s₁ : @SMulCommClass H ℤ M _ m₁.toSMul)
    (s₂ : @SMulCommClass H ℤ M _ m₂.toSMul)
    (k : ℕ) :
    Finite (@contCohomology ℤ _ H _ _ _ M _ m₁ _ _ c₁ _ s₁ _ k) ↔
      Finite (@contCohomology ℤ _ H _ _ _ M _ m₂ _ _ c₂ _ s₂ _ k) := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim m₁ m₂
  rfl

omit [TotallyDisconnectedSpace G] in
private lemma bijective_contCohomologyShapiroMap_iff
    {A : Type u} [AddCommGroup A] (m : Module ℤ A) [TopologicalSpace A] [DiscreteTopology A]
    [c : @ContinuousConstSMul ℤ A _ m.toSMul]
    [DistribMulAction U A] [s : @SMulCommClass U ℤ A _ m.toSMul] [ContinuousSMul U A]
    (k : ℕ) :
    Function.Bijective
        (@contCohomologyShapiroMap ℤ _ G _ _ _ _ U A _ m _ _ c _ s _ k).hom ↔
      Function.Bijective
        (@contCohomologyShapiroMap ℤ _ G _ _ _ _ U A _ (AddCommGroup.toIntModule A)
          _ _ _ _ _ _ k).hom := by
  obtain rfl : m = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  rfl

private def coindCohomologyTowerShapiroHom (k : ℕ) :
    (T.coind G U).cochainComplexTower.homology k ⟶ T.cochainComplexTower.homology k :=
  mkModuleTowerHom
    (fun n ↦ (@contCohomologyShapiroMap ℤ _ G _ _ _ _ U (T.obj n) _ (T.instModuleObj n) _ _
      (T.instContinuousConstSMulObj n) _ (T.instSMulCommClassObj n) _ k).hom)
    fun n ↦ by
      have hnat := @contCohomologyShapiroMap_naturality ℤ _ G _ _ _ _ U
        (T.obj (n + 1)) _ (T.instModuleObj (n + 1)) _ _ (T.instContinuousConstSMulObj (n + 1))
        _ (T.instSMulCommClassObj (n + 1)) _
        (T.obj n) _ (T.instModuleObj n) _ _ (T.instContinuousConstSMulObj n)
        _ (T.instSMulCommClassObj n) _
        (T.transition n) (T.transition_smul n) k
      have hmap_coind :
          (T.coind G U).cochainComplexTower.map (homOfLE (Nat.le_succ n)).op =
            @contCochainComplexCoeffMap ℤ _ G _ _ _
              ((T.coind G U).obj (n + 1)) _ ((T.coind G U).instModuleObj (n + 1)) _ _
              ((T.coind G U).instContinuousConstSMulObj (n + 1)) _
              ((T.coind G U).instSMulCommClassObj (n + 1)) _
              ((T.coind G U).obj n) _ ((T.coind G U).instModuleObj n) _ _
              ((T.coind G U).instContinuousConstSMulObj n) _
              ((T.coind G U).instSMulCommClassObj n) _
              ((T.coind G U).transition n) continuous_of_discreteTopology
              ((T.coind G U).transition_smul n) :=
        Functor.ofOpSequence_map_homOfLE_succ _ n
      have htrans_coind : ((T.coind G U).cochainComplexTower.homology k).transition n =
          (@contCohomologyCoeffMap ℤ _ G _ _ _
            ((T.coind G U).obj (n + 1)) _ ((T.coind G U).instModuleObj (n + 1)) _ _
            ((T.coind G U).instContinuousConstSMulObj (n + 1)) _
            ((T.coind G U).instSMulCommClassObj (n + 1)) _
            ((T.coind G U).obj n) _ ((T.coind G U).instModuleObj n) _ _
            ((T.coind G U).instContinuousConstSMulObj n) _
            ((T.coind G U).instSMulCommClassObj n) _
            ((T.coind G U).transition n) continuous_of_discreteTopology
            ((T.coind G U).transition_smul n) k).hom := by
        rw [ModuleTower.transition_def]
        exact congrArg (fun f ↦ ModuleCat.Hom.hom (HomologicalComplex.homologyMap f k)) hmap_coind
      have hmap_T :
          T.cochainComplexTower.map (homOfLE (Nat.le_succ n)).op =
            @contCochainComplexCoeffMap ℤ _ U _ _ _
              (T.obj (n + 1)) _ (T.instModuleObj (n + 1)) _ _ (T.instContinuousConstSMulObj (n + 1))
              _ (T.instSMulCommClassObj (n + 1)) _
              (T.obj n) _ (T.instModuleObj n) _ _ (T.instContinuousConstSMulObj n)
              _ (T.instSMulCommClassObj n) _
              (T.transition n) continuous_of_discreteTopology (T.transition_smul n) :=
        Functor.ofOpSequence_map_homOfLE_succ _ n
      have htrans_T : (T.cochainComplexTower.homology k).transition n =
          (@contCohomologyCoeffMap ℤ _ U _ _ _
            (T.obj (n + 1)) _ (T.instModuleObj (n + 1)) _ _ (T.instContinuousConstSMulObj (n + 1))
            _ (T.instSMulCommClassObj (n + 1)) _
            (T.obj n) _ (T.instModuleObj n) _ _ (T.instContinuousConstSMulObj n)
            _ (T.instSMulCommClassObj n) _
            (T.transition n) continuous_of_discreteTopology (T.transition_smul n) k).hom := by
        rw [ModuleTower.transition_def]
        exact congrArg (fun f ↦ ModuleCat.Hom.hom (HomologicalComplex.homologyMap f k)) hmap_T
      rw [htrans_coind, htrans_T]
      exact congrArg ModuleCat.Hom.hom hnat

omit [TotallyDisconnectedSpace G] in
private theorem isIso_coindCohomologyTowerShapiroHom_of_bijective (k : ℕ)
    (hbij : ∀ n, Function.Bijective (contCohomologyShapiroMap ℤ G U (T.obj n) k).hom) :
    IsIso (T.coindCohomologyTowerShapiroHom G U k) := by
  have : ∀ x : ℕᵒᵖ, IsIso ((T.coindCohomologyTowerShapiroHom G U k).app x) := fun x ↦ by
    rcases x with ⟨n⟩
    have happ : ((T.coindCohomologyTowerShapiroHom G U k).app (op n)).hom =
        (@contCohomologyShapiroMap ℤ _ G _ _ _ _ U (T.obj n) _ (T.instModuleObj n) _ _
          (T.instContinuousConstSMulObj n) _ (T.instSMulCommClassObj n) _ k).hom :=
      mkModuleTowerHom_app_hom (R := ℤ) _ _ n
    exact (ConcreteCategory.isIso_iff_bijective _).2 (by
      change Function.Bijective ((T.coindCohomologyTowerShapiroHom G U k).app (op n)).hom
      rw [happ]
      exact (bijective_contCohomologyShapiroMap_iff G U (T.instModuleObj n) k).2 (hbij n))
  exact NatIso.isIso_of_isIso_app _

/-- **Inverse-limit Shapiro's lemma in degree `0`**: for a closed subgroup `U` of a profinite group
`G` and a Mittag-Leffler discrete `U`-module tower `T`,
`H⁰_cont(G, lim (coind T)) ≃+ lim H⁰_cont(U, T_n)`. -/
def contCohomologyZeroLimCoindEquiv (hML : T.toModuleTower.IsMittagLeffler) :
    contCohomology ℤ G (T.coind G U).LimModule 0 ≃+ (T.cochainComplexTower.homology 0).lim := by
  have hML' := T.isMittagLeffler_coind G U hU hML
  have : IsIso (T.coindCohomologyTowerShapiroHom G U 0) :=
    T.isIso_coindCohomologyTowerShapiroHom_of_bijective G U 0 fun n ↦ by
      have heq : ⇑(contCohomologyShapiroMap ℤ G U (T.obj n) 0).hom =
          ⇑(contCohomologyZeroShapiroEquiv G U (T.obj n)) :=
        funext fun x ↦ (contCohomologyZeroShapiroEquiv_apply G U (T.obj n) x).symm
      rw [heq]
      exact (contCohomologyZeroShapiroEquiv G U (T.obj n)).bijective
  exact (contCohomologyIntAddEquivOfModule (H := G) (M := (T.coind G U).LimModule)
      (AddCommGroup.toIntModule _) (T.coind G U).instModuleLimModule _ _ _ _ 0).trans
    (linearEquivToAddEquiv
      (((T.coind G U).jannsenMilnorZeroEquiv hML').trans
        (ModuleTower.limEquivOfIso (asIso (T.coindCohomologyTowerShapiroHom G U 0)))))

/-- **Inverse-limit Shapiro's lemma in degree `1`**: for a closed subgroup `U` of a profinite group
`G` and a Mittag-Leffler discrete `U`-module tower `T` with finite `H⁰_cont(U, T_n)`,
`H¹_cont(G, lim (coind T)) ≃+ lim H¹_cont(U, T_n)`. -/
def contCohomologyOneLimCoindEquiv (hML : T.toModuleTower.IsMittagLeffler)
    (hfin0 : ∀ n, Finite (contCohomology ℤ U (T.obj n) 0)) :
    contCohomology ℤ G (T.coind G U).LimModule 1 ≃+ (T.cochainComplexTower.homology 1).lim := by
  have hML' := T.isMittagLeffler_coind G U hU hML
  have hfin0' : ∀ n, Finite (@contCohomology ℤ _ G _ _ _ ((T.coind G U).obj n) _
      ((T.coind G U).instModuleObj n) _ _ ((T.coind G U).instContinuousConstSMulObj n) _
      ((T.coind G U).instSMulCommClassObj n) _ 0) := fun n ↦ by
    have hfinU : Finite (contCohomology ℤ U (T.obj n) 0) := hfin0 n
    have hfinG : Finite (contCohomology ℤ G (DiscreteCoind G U (T.obj n)) 0) :=
      Finite.of_equiv _ (contCohomologyZeroShapiroEquiv G U (T.obj n)).symm.toEquiv
    exact (finite_contCohomology_int_congr_module (H := G) (M := DiscreteCoind G U (T.obj n))
      ((T.coind G U).instModuleObj n) (AddCommGroup.toIntModule _) _ _ _ _ 0).2 hfinG
  have : IsIso (T.coindCohomologyTowerShapiroHom G U 1) :=
    T.isIso_coindCohomologyTowerShapiroHom_of_bijective G U 1 fun n ↦ by
      have heq : ⇑(contCohomologyShapiroMap ℤ G U (T.obj n) 1).hom =
          ⇑(contCohomologyOneShapiroEquiv G U hU (T.obj n)) :=
        funext fun x ↦ (contCohomologyOneShapiroEquiv_apply G U hU (T.obj n) x).symm
      rw [heq]
      exact (contCohomologyOneShapiroEquiv G U hU (T.obj n)).bijective
  exact (contCohomologyIntAddEquivOfModule (H := G) (M := (T.coind G U).LimModule)
      (AddCommGroup.toIntModule _) (T.coind G U).instModuleLimModule _ _ _ _ 1).trans
    (linearEquivToAddEquiv
      (((T.coind G U).jannsenMilnorIsoOfFinite hML' 0 hfin0').trans
        (ModuleTower.limEquivOfIso (asIso (T.coindCohomologyTowerShapiroHom G U 1)))))

/-- **Inverse-limit Shapiro's lemma in degree `2`**: for a closed subgroup `U` of a profinite group
`G` and a Mittag-Leffler discrete `U`-module tower `T` with finite `H¹_cont(U, T_n)`,
`H²_cont(G, lim (coind T)) ≃+ lim H²_cont(U, T_n)`. -/
def contCohomologyTwoLimCoindEquiv (hML : T.toModuleTower.IsMittagLeffler)
    (hfin1 : ∀ n, Finite (contCohomology ℤ U (T.obj n) 1)) :
    contCohomology ℤ G (T.coind G U).LimModule 2 ≃+ (T.cochainComplexTower.homology 2).lim := by
  have hML' := T.isMittagLeffler_coind G U hU hML
  have hfin1' : ∀ n, Finite (@contCohomology ℤ _ G _ _ _ ((T.coind G U).obj n) _
      ((T.coind G U).instModuleObj n) _ _ ((T.coind G U).instContinuousConstSMulObj n) _
      ((T.coind G U).instSMulCommClassObj n) _ 1) := fun n ↦ by
    have hfinU : Finite (contCohomology ℤ U (T.obj n) 1) := hfin1 n
    have hfinG : Finite (contCohomology ℤ G (DiscreteCoind G U (T.obj n)) 1) :=
      Finite.of_equiv _ (contCohomologyOneShapiroEquiv G U hU (T.obj n)).symm.toEquiv
    exact (finite_contCohomology_int_congr_module (H := G) (M := DiscreteCoind G U (T.obj n))
      ((T.coind G U).instModuleObj n) (AddCommGroup.toIntModule _) _ _ _ _ 1).2 hfinG
  have : IsIso (T.coindCohomologyTowerShapiroHom G U 2) :=
    T.isIso_coindCohomologyTowerShapiroHom_of_bijective G U 2 fun n ↦ by
      have heq : ⇑(contCohomologyShapiroMap ℤ G U (T.obj n) 2).hom =
          ⇑(contCohomologyTwoShapiroEquiv G U hU (T.obj n)) :=
        funext fun x ↦ (contCohomologyTwoShapiroEquiv_apply G U hU (T.obj n) x).symm
      rw [heq]
      exact (contCohomologyTwoShapiroEquiv G U hU (T.obj n)).bijective
  exact (contCohomologyIntAddEquivOfModule (H := G) (M := (T.coind G U).LimModule)
      (AddCommGroup.toIntModule _) (T.coind G U).instModuleLimModule _ _ _ _ 2).trans
    (linearEquivToAddEquiv
      (((T.coind G U).jannsenMilnorIsoOfFinite hML' 1 hfin1').trans
        (ModuleTower.limEquivOfIso (asIso (T.coindCohomologyTowerShapiroHom G U 2)))))

end InverseLimitShapiro

end DiscreteGModuleTower

/-! ## Section 2: Hochschild–Serre Five-Term Exact Sequence -/

section HochschildSerreFiveTerm

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type w) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (N : Subgroup G) [N.Normal]

/-- Inflation homomorphism `H^k_cont(G ⧸ N, M^N) ⟶ H^k_cont(G, M)` on continuous inhomogeneous
cohomology for a normal subgroup `N ⊴ G`. -/
@[expose]
def hsInflation [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] (k : ℕ) :
    contCohomology ℤ (G ⧸ N) (FixedPoints.addSubgroup N M) k ⟶ contCohomology ℤ G M k :=
  contCohomologyMap ℤ (Subgroup.quotientMkContinuousMonoidHom N)
    (FixedPoints.addSubgroup N M).subtype.toIntLinearMap
    continuous_subtype_val
    N.fixedPoints_subtype_quotientMk_smul k

/-- Restriction homomorphism `H^k_cont(G, M) ⟶ H^k_cont(N, M)` on continuous inhomogeneous
cohomology to a normal subgroup `N ⊴ G`. -/
@[expose]
def hsRestriction (k : ℕ) :
    contCohomology ℤ G M k ⟶ contCohomology ℤ N M k :=
  contCohomologyMap ℤ (ContinuousMonoidHom.subgroupSubtype N)
    (LinearMap.id : M →ₗ[ℤ] M) continuous_id (fun _ _ ↦ rfl) k

/-- Degree-`1` restriction from `H¹_cont(G, M)` into the conjugation-invariant subgroup
`H¹(N, M)^{G ⧸ N}`. -/
def contCohomologyResConj1 :
    contCohomology ℤ G M 1 →+ TauCeti.ContCohomology.H1ConjInvariants G M N :=
  (TauCeti.ContCohomology.explicitResConj1 G M N).comp (contCohomologyOneEquiv G M).toAddMonoidHom

@[simp]
theorem coe_contCohomologyResConj1 (x : contCohomology ℤ G M 1) :
    (contCohomologyResConj1 G M N x : TauCeti.ContCohomology.H1 N M) =
      contCohomologyOneEquiv N M ((hsRestriction G M N 1).hom x) := by
  change (TauCeti.ContCohomology.explicitResConj1 G M N (contCohomologyOneEquiv G M x) :
    TauCeti.ContCohomology.H1 N M) = _
  rw [TauCeti.ContCohomology.coe_explicitResConj1,
    TauCeti.ContCohomology.explicitRes1_eq_explicitMap1]
  have hid : (LinearMap.id : M →ₗ[ℤ] M).toAddMonoidHom = AddMonoidHom.id M :=
    AddMonoidHom.ext fun _ ↦ rfl
  have hmap := contCohomologyOneEquiv_map (ContinuousMonoidHom.subgroupSubtype N)
    (LinearMap.id : M →ₗ[ℤ] M) continuous_id (fun _ _ ↦ rfl) x
  simpa only [hsRestriction, hid] using hmap.symm

private theorem contCohomologyOneEquiv_infl1
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    (x : contCohomology ℤ (G ⧸ N) (FixedPoints.addSubgroup N M) 1) :
    contCohomologyOneEquiv G M ((hsInflation G M N 1).hom x) =
      TauCeti.ContCohomology.explicitInfl1 G M N
        (contCohomologyOneEquiv (G ⧸ N) (FixedPoints.addSubgroup N M) x) := by
  rw [TauCeti.ContCohomology.explicitInfl1_eq_explicitMap1]
  have hsub : (FixedPoints.addSubgroup N M).subtype.toIntLinearMap.toAddMonoidHom =
      (FixedPoints.addSubgroup N M).subtype := AddMonoidHom.ext fun _ ↦ rfl
  have hmap := contCohomologyOneEquiv_map (Subgroup.quotientMkContinuousMonoidHom N)
    (FixedPoints.addSubgroup N M).subtype.toIntLinearMap continuous_subtype_val
    N.fixedPoints_subtype_quotientMk_smul x
  simpa only [hsInflation, hsub] using hmap

private theorem contCohomologyTwoEquiv_infl2
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    (x : contCohomology ℤ (G ⧸ N) (FixedPoints.addSubgroup N M) 2) :
    contCohomologyTwoEquiv G M ((hsInflation G M N 2).hom x) =
      TauCeti.ContCohomology.explicitInfl2 G M N
        (contCohomologyTwoEquiv (G ⧸ N) (FixedPoints.addSubgroup N M) x) := by
  rw [TauCeti.ContCohomology.explicitInfl2_eq_explicitMap2]
  have hsub : (FixedPoints.addSubgroup N M).subtype.toIntLinearMap.toAddMonoidHom =
      (FixedPoints.addSubgroup N M).subtype := AddMonoidHom.ext fun _ ↦ rfl
  have hmap := contCohomologyTwoEquiv_map (Subgroup.quotientMkContinuousMonoidHom N)
    (FixedPoints.addSubgroup N M).subtype.toIntLinearMap continuous_subtype_val
    N.fixedPoints_subtype_quotientMk_smul x
  simpa only [hsInflation, hsub] using hmap

/-- **Injectivity of degree-`1` inflation**:
`H¹_cont(G ⧸ N, M^N) → H¹_cont(G, M)` is injective. -/
theorem hochschildSerre_infl1_injective
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] :
    Function.Injective (hsInflation G M N 1).hom := by
  intro x y hxy
  apply (contCohomologyOneEquiv (G ⧸ N) (FixedPoints.addSubgroup N M)).injective
  apply TauCeti.ContCohomology.explicitInfl1_injective G M N
  rw [← contCohomologyOneEquiv_infl1 G M N x, ← contCohomologyOneEquiv_infl1 G M N y, hxy]

/-- **Exactness of the Hochschild–Serre five-term sequence at `H¹_cont(G, M)`**:
`im(infl₁) = ker(res₁)`. -/
theorem hochschildSerre_exact_H1G
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)] :
    Function.Exact (hsInflation G M N 1).hom (contCohomologyResConj1 G M N) := by
  intro x
  have hker : contCohomologyResConj1 G M N x = 0 ↔
      contCohomologyOneEquiv G M x ∈ (TauCeti.ContCohomology.explicitResConj1 G M N).ker := Iff.rfl
  rw [hker, ← TauCeti.ContCohomology.explicitInfResConj_exact G M N]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(contCohomologyOneEquiv (G ⧸ N) (FixedPoints.addSubgroup N M)).symm y,
      (contCohomologyOneEquiv G M).injective ?_⟩
    rw [contCohomologyOneEquiv_infl1, AddEquiv.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    exact ⟨contCohomologyOneEquiv (G ⧸ N) (FixedPoints.addSubgroup N M) y,
      (contCohomologyOneEquiv_infl1 G M N y).symm⟩

/-- **Transgression homomorphism**
`tg : H¹(N, M)^{G ⧸ N} →+ H²_cont(G ⧸ N, M^N)` for a closed normal subgroup `N` of a profinite
group `G` and a discrete continuous `G`-module `M`. -/
def contCohomologyTransgression
    [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    (hN : IsClosed (N : Set G)) :
    TauCeti.ContCohomology.H1ConjInvariants G M N →+
      contCohomology ℤ (G ⧸ N) (FixedPoints.addSubgroup N M) 2 :=
  (contCohomologyTwoEquiv (G ⧸ N) (FixedPoints.addSubgroup N M)).symm.toAddMonoidHom.comp
    (TauCeti.ContCohomology.transgression G M N hN)

@[simp]
theorem contCohomologyTwoEquiv_transgression
    [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    (hN : IsClosed (N : Set G)) (y : TauCeti.ContCohomology.H1ConjInvariants G M N) :
    contCohomologyTwoEquiv (G ⧸ N) (FixedPoints.addSubgroup N M)
        (contCohomologyTransgression G M N hN y) =
      TauCeti.ContCohomology.transgression G M N hN y :=
  AddEquiv.apply_symm_apply _ _

/-- **Exactness of the Hochschild–Serre five-term sequence at `H¹(N, M)^{G ⧸ N}`**:
`im(res₁) = ker(tg)`. -/
theorem hochschildSerre_exact_H1N
    [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    (hN : IsClosed (N : Set G)) :
    Function.Exact (contCohomologyResConj1 G M N) (contCohomologyTransgression G M N hN) := by
  intro y
  have hker : contCohomologyTransgression G M N hN y = 0 ↔
      y ∈ (TauCeti.ContCohomology.transgression G M N hN).ker := by
    rw [AddMonoidHom.mem_ker, ← contCohomologyTwoEquiv_transgression G M N hN y]
    exact (AddEquiv.map_eq_zero_iff _).symm
  rw [hker, ← TauCeti.ContCohomology.fiveTerm_exact_H1N G M N hN]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(contCohomologyOneEquiv G M).symm x, by
      change TauCeti.ContCohomology.explicitResConj1 G M N
        (contCohomologyOneEquiv G M ((contCohomologyOneEquiv G M).symm x)) = y
      rw [AddEquiv.apply_symm_apply, hx]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨contCohomologyOneEquiv G M x, rfl⟩

/-- **Exactness of the Hochschild–Serre five-term sequence at `H²_cont(G ⧸ N, M^N)`**:
`im(tg) = ker(infl₂)`. -/
theorem hochschildSerre_exact_H2Q
    [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    (hN : IsClosed (N : Set G)) :
    Function.Exact (contCohomologyTransgression G M N hN) (hsInflation G M N 2).hom := by
  intro z
  have hker : (hsInflation G M N 2).hom z = 0 ↔
      contCohomologyTwoEquiv (G ⧸ N) (FixedPoints.addSubgroup N M) z ∈
        (TauCeti.ContCohomology.explicitInfl2 G M N).ker := by
    rw [AddMonoidHom.mem_ker, ← contCohomologyTwoEquiv_infl2 G M N z]
    exact (AddEquiv.map_eq_zero_iff _).symm
  rw [hker, ← TauCeti.ContCohomology.fiveTerm_exact_H2Q G M N hN]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, (contCohomologyTwoEquiv (G ⧸ N) (FixedPoints.addSubgroup N M)).injective ?_⟩
    rw [contCohomologyTwoEquiv_transgression, hy]
  · rintro ⟨y, rfl⟩
    exact ⟨y, (contCohomologyTwoEquiv_transgression G M N hN y).symm⟩

/-- **The Hochschild–Serre five-term exact sequence** for continuous cohomology:
`0 → H¹_cont(G ⧸ N, M^N) → H¹_cont(G, M) → H¹(N, M)^{G ⧸ N} → H²_cont(G ⧸ N, M^N) →
  H²_cont(G, M)`. -/
theorem hochschildSerre_fiveTerm_exact
    [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology M]
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    (hN : IsClosed (N : Set G)) :
    Function.Injective (hsInflation G M N 1).hom ∧
      Function.Exact (hsInflation G M N 1).hom (contCohomologyResConj1 G M N) ∧
      Function.Exact (contCohomologyResConj1 G M N) (contCohomologyTransgression G M N hN) ∧
      Function.Exact (contCohomologyTransgression G M N hN) (hsInflation G M N 2).hom :=
  ⟨hochschildSerre_infl1_injective G M N,
    hochschildSerre_exact_H1G G M N,
    hochschildSerre_exact_H1N G M N hN,
    hochschildSerre_exact_H2Q G M N hN⟩

end HochschildSerreFiveTerm

/-! ## Section 3: Hochschild–Serre Filtered Cochain Complex & Spectral Sequence -/

section ContCochainComplexInt

variable (R : Type u) [Ring R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]

/-- The degree-`n` (`n : ℤ`) module of the `ℤ`-indexed continuous inhomogeneous cochain complex:
`ContCochain G M k` for `n = k : ℕ` and `PUnit` for `n < 0`. -/
@[expose]
def contCochainIntObj : ℤ → ModuleCat.{max v w} R
  | Int.ofNat k => ModuleCat.of R (ContCochain G M k)
  | Int.negSucc _ => ModuleCat.of R PUnit.{max v w + 1}

/-- The degree-`n` differential of the `ℤ`-indexed continuous inhomogeneous cochain complex. -/
@[expose]
def contCochainIntD : ∀ n : ℤ,
    contCochainIntObj R G M n ⟶ contCochainIntObj R G M (n + 1)
  | Int.ofNat k => ModuleCat.ofHom (contCoboundary R G M k)
  | Int.negSucc _ => 0

/-- The `ℤ`-indexed continuous inhomogeneous cochain complex `C^•_cont(G, M)` in
`CochainComplex (ModuleCat R) ℤ`, supported in nonnegative degrees. -/
@[expose]
def contCochainComplexInt : CochainComplex (ModuleCat.{max v w} R) ℤ :=
  CochainComplex.of (contCochainIntObj R G M) (contCochainIntD R G M) fun n ↦ by
    cases n with
    | ofNat k =>
      apply ModuleCat.hom_ext
      exact contCoboundary_comp_contCoboundary R G M k
    | negSucc k =>
      simp only [contCochainIntD, Limits.zero_comp]

@[simp]
theorem contCochainComplexInt_X_ofNat (k : ℕ) :
    (contCochainComplexInt R G M).X (k : ℤ) = ModuleCat.of R (ContCochain G M k) := rfl

@[simp]
theorem contCochainComplexInt_X_negSucc (k : ℕ) :
    (contCochainComplexInt R G M).X (Int.negSucc k) = ModuleCat.of R PUnit.{max v w + 1} := rfl

@[simp]
theorem contCochainComplexInt_d_ofNat (k : ℕ) :
    (contCochainComplexInt R G M).d (k : ℤ) ((k : ℤ) + 1) =
      ModuleCat.ofHom (contCoboundary R G M k) := by
  simp only [contCochainComplexInt, CochainComplex.of_d, contCochainIntD]
  rfl

end ContCochainComplexInt

section HSFiltrationBasic

variable (R : Type u) [Ring R]
  (G : Type v) [Group G] [TopologicalSpace G]
  (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  (N : Subgroup G)

/-- The Hochschild–Serre decreasing filtration submodule `F^p C^n_cont(G, M)`:
- `⊤` for `p ≤ 0`,
- `⊥` for `p > n`,
- for `0 ≤ p ≤ n`, continuous `n`-cochains invariant under right-multiplying any of the last `p`
  coordinates (`n - p ≤ i < n`) by elements of `N`. -/
def hsFiltrationSubmodule (p : ℤ) (n : ℕ) : Submodule R (ContCochain G M n) :=
  if (n : ℤ) < p then ⊥
  else
    { carrier := { c : ContCochain G M n |
        ∀ (g : Fin n → G) (i : Fin n) (x : N),
          n - p.toNat ≤ (i : ℕ) → c (Function.update g i (g i * x)) = c g }
      zero_mem' := fun _ _ _ _ ↦ rfl
      add_mem' := fun {a b} ha hb g i x hi ↦ by
        simp only [ContinuousMap.add_apply, ha g i x hi, hb g i x hi]
      smul_mem' := fun r {a} ha g i x hi ↦ by
        simp only [ContinuousMap.smul_apply, ha g i x hi] }

theorem mem_hsFiltrationSubmodule_iff {p : ℤ} {n : ℕ} (hp : p ≤ n) {c : ContCochain G M n} :
    c ∈ hsFiltrationSubmodule R G M N p n ↔
      ∀ (g : Fin n → G) (i : Fin n) (x : N),
        n - p.toNat ≤ (i : ℕ) → c (Function.update g i (g i * x)) = c g := by
  simp only [hsFiltrationSubmodule, not_lt.mpr hp, ↓reduceIte]
  rfl

theorem hsFiltrationSubmodule_of_le_zero {p : ℤ} (hp : p ≤ 0) (n : ℕ) :
    hsFiltrationSubmodule R G M N p n = ⊤ := by
  rw [eq_top_iff]
  intro c _
  rw [mem_hsFiltrationSubmodule_iff R G M N (hp.trans (Int.natCast_nonneg n))]
  intro g i x hi
  have htoNat : p.toNat = 0 := Int.toNat_of_nonpos hp
  rw [htoNat, Nat.sub_zero] at hi
  exact absurd hi (not_le.mpr i.isLt)

@[simp]
theorem hsFiltrationSubmodule_zero (n : ℕ) :
    hsFiltrationSubmodule R G M N 0 n = ⊤ :=
  hsFiltrationSubmodule_of_le_zero R G M N le_rfl n

theorem hsFiltrationSubmodule_of_lt {p : ℤ} {n : ℕ} (h : (n : ℤ) < p) :
    hsFiltrationSubmodule R G M N p n = ⊥ := by
  simp only [hsFiltrationSubmodule, h, ↓reduceIte]

@[simp]
theorem hsFiltrationSubmodule_succ_self (n : ℕ) :
    hsFiltrationSubmodule R G M N ((n : ℤ) + 1) n = ⊥ :=
  hsFiltrationSubmodule_of_lt R G M N (lt_add_one (n : ℤ))

/-- Antitonicity of the Hochschild–Serre filtration: `F^{p₂} C^n ≤ F^{p₁} C^n` for `p₁ ≤ p₂`. -/
theorem hsFiltrationSubmodule_antitone (n : ℕ) :
    Antitone fun p : ℤ ↦ hsFiltrationSubmodule R G M N p n := by
  intro p₁ p₂ hle
  dsimp only
  by_cases h₂ : (n : ℤ) < p₂
  · rw [hsFiltrationSubmodule_of_lt R G M N h₂]; exact bot_le
  · have hp₂ : p₂ ≤ n := not_lt.mp h₂
    have hp₁ : p₁ ≤ n := hle.trans hp₂
    intro c hc
    rw [mem_hsFiltrationSubmodule_iff R G M N hp₁]
    rw [mem_hsFiltrationSubmodule_iff R G M N hp₂] at hc
    intro g i x hi
    exact hc g i x ((Nat.sub_le_sub_left (Int.toNat_le_toNat hle) n).trans hi)

end HSFiltrationBasic

private lemma update_fin_mul_eq {G : Type v} [Group G] [TopologicalSpace G]
    {M : Type w} [TopologicalSpace M] (N : Subgroup G) {n : ℕ} (c : ContCochain G M n)
    (hc : ∀ (g : Fin n → G) (i : Fin n) (x : N), c (Function.update g i (g i * x)) = c g)
    (g₁ g₂ : Fin n → G) (h : ∀ i, (g₁ i : G ⧸ N) = (g₂ i : G ⧸ N)) :
    c g₁ = c g₂ := by
  have hstep : ∀ k : ℕ, k ≤ n →
      c (fun i : Fin n ↦ if (i : ℕ) < k then g₂ i else g₁ i) = c g₁ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte]
    | succ k ih =>
      intro hk
      let idx : Fin n := ⟨k, hk⟩
      have hquot : (g₁ idx : G ⧸ N) = (g₂ idx : G ⧸ N) := h idx
      have hmem : (g₁ idx)⁻¹ * g₂ idx ∈ N := QuotientGroup.eq.mp hquot
      let x : N := ⟨(g₁ idx)⁻¹ * g₂ idx, hmem⟩
      let hprev : Fin n → G := fun i ↦ if (i : ℕ) < k then g₂ i else g₁ i
      have hupd : (fun i : Fin n ↦ if (i : ℕ) < k + 1 then g₂ i else g₁ i) =
          Function.update hprev idx (hprev idx * x) := by
        ext i
        by_cases hik : i = idx
        · subst hik
          simp only [hprev, idx, Nat.lt_add_one, ↓reduceIte, Function.update_self,
            lt_irrefl, x, mul_inv_cancel_left]
        · rw [Function.update_of_ne hik]
          have hne : (i : ℕ) ≠ k := fun h' ↦ hik (Fin.ext h')
          simp only [hprev, Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]
      rw [hupd, hc hprev idx x]
      exact ih (Nat.le_of_succ_le hk)
  have hfinal : (fun i : Fin n ↦ if (i : ℕ) < n then g₂ i else g₁ i) = g₂ := by
    ext i; simp [i.isLt]
  exact (hfinal ▸ hstep n le_rfl).symm

/-- **Edge identification of `F^n C^n_cont(G, M)`**: a continuous `n`-cochain belongs to the top
nontrivial filtration piece `F^n C^n_cont(G, M)` if and only if it factors continuously through
`(G ⧸ N)^n`. -/
theorem hsFiltration_top_mem_iff_factors_quotient
    (R : Type u) [Ring R]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] (N : Subgroup G) (n : ℕ) (c : ContCochain G M n) :
    c ∈ hsFiltrationSubmodule R G M N n n ↔
      ∃ c' : ContCochain (G ⧸ N) M n, ∀ g : Fin n → G, c g = c' (fun i ↦ (g i : G ⧸ N)) := by
  rw [mem_hsFiltrationSubmodule_iff R G M N le_rfl]
  simp only [Int.toNat_natCast, Nat.sub_self, Nat.zero_le, forall_true_left]
  constructor
  · intro hc
    let q : (Fin n → G) → (Fin n → G ⧸ N) := Pi.map fun _ ↦ (QuotientGroup.mk : G → G ⧸ N)
    have hq_open : IsOpenQuotientMap q :=
      IsOpenQuotientMap.piMap fun _ ↦ QuotientGroup.isOpenQuotientMap_mk
    have hq_surj : Function.Surjective q := hq_open.surjective
    let raw : (Fin n → G ⧸ N) → M := fun y ↦ c (Function.surjInv hq_surj y)
    have hraw : ∀ g : Fin n → G, raw (q g) = c g := fun g ↦
      update_fin_mul_eq N c hc (Function.surjInv hq_surj (q g)) g fun i ↦
        congrFun (Function.surjInv_eq hq_surj (q g)) i
    have hcont : Continuous raw :=
      (hq_open.isQuotientMap.continuous_iff).2 (by
        have hcomp : raw ∘ q = c := funext hraw
        rw [hcomp]; exact c.continuous)
    exact ⟨⟨raw, hcont⟩, fun g ↦ (hraw g).symm⟩
  · rintro ⟨c', hc'⟩ g i x
    rw [hc', hc']
    congr 1
    ext j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, QuotientGroup.eq]
      simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, inv_mem_iff] using x.2
    · rw [Function.update_of_ne hji]

section UpdateMulFace

variable {G : Type v} [Group G]

private theorem update_mulFace_of_lt {n : ℕ} (j : Fin n) (k : Fin (n + 1)) (g : Fin (n + 1) → G)
    (a : G) (hjk : (j : ℕ) + 1 < k) :
    mulFace j (Function.update g k a) =
      Function.update (mulFace j g) ⟨(k : ℕ) - 1, by omega⟩ a := by
  ext i
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · have h1 : i.castSucc ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h2 : i ≠ ⟨(k : ℕ) - 1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [mulFace_apply_of_lt _ _ _ hlt, Function.update_of_ne h1, Function.update_of_ne h2,
      mulFace_apply_of_lt _ _ _ hlt]
  · have h1 : i.castSucc ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h2 : i.succ ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h3 : i ≠ ⟨(k : ℕ) - 1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [mulFace_apply_of_eq _ _ _ heq, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, mulFace_apply_of_eq _ _ _ heq]
  · rw [mulFace_apply_of_gt _ _ _ hgt]
    by_cases hik : i.succ = k
    · have hik' : i = ⟨(k : ℕ) - 1, by omega⟩ := Fin.ext (by simp [← hik])
      rw [hik, hik', Function.update_self, Function.update_self]
    · have hik' : i ≠ ⟨(k : ℕ) - 1, by omega⟩ := fun h ↦ hik (Fin.ext (by simp [h]; omega))
      rw [Function.update_of_ne hik, Function.update_of_ne hik', mulFace_apply_of_gt _ _ _ hgt]

private theorem update_mulFace_of_eq_pred {n : ℕ} (j : Fin n) (k : Fin (n + 1))
    (g : Fin (n + 1) → G) (x : G) (hjk : (j : ℕ) + 1 = k) :
    mulFace j (Function.update g k (g k * x)) =
      Function.update (mulFace j g) j (mulFace j g j * x) := by
  ext i
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [mulFace_apply_of_lt _ _ _ hlt, Function.update_of_ne (Fin.ne_of_lt hlt),
      mulFace_apply_of_lt _ _ _ hlt]
    have h1 : i.castSucc ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [Function.update_of_ne h1]
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [mulFace_apply_of_eq _ _ _ rfl, Function.update_self, mulFace_apply_of_eq _ _ _ rfl]
    have h1 : i.castSucc ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h2 : i.succ = k := Fin.ext (by simp [hjk])
    rw [Function.update_of_ne h1, h2, Function.update_self, mul_assoc]
  · rw [mulFace_apply_of_gt _ _ _ hgt, Function.update_of_ne (Fin.ne_of_gt hgt),
      mulFace_apply_of_gt _ _ _ hgt]
    have h1 : i.succ ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [Function.update_of_ne h1]

private theorem update_mulFace_of_eq {n : ℕ} (j : Fin n) (k : Fin (n + 1))
    (g : Fin (n + 1) → G) (x : G) (hjk : (j : ℕ) = k) :
    mulFace j (Function.update g k (g k * x)) =
      Function.update (mulFace j g) j (mulFace j g j * ((g j.succ)⁻¹ * x * g j.succ)) := by
  ext i
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [mulFace_apply_of_lt _ _ _ hlt, Function.update_of_ne (Fin.ne_of_lt hlt),
      mulFace_apply_of_lt _ _ _ hlt]
    have h1 : i.castSucc ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [Function.update_of_ne h1]
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [mulFace_apply_of_eq _ _ _ rfl, Function.update_self, mulFace_apply_of_eq _ _ _ rfl]
    have h1 : i.castSucc = k := Fin.ext (by simp [hjk])
    have h2 : i.succ ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [h1, Function.update_self, Function.update_of_ne h2, ← h1]
    group
  · rw [mulFace_apply_of_gt _ _ _ hgt, Function.update_of_ne (Fin.ne_of_gt hgt),
      mulFace_apply_of_gt _ _ _ hgt]
    have h1 : i.succ ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [Function.update_of_ne h1]

private theorem update_mulFace_of_gt {n : ℕ} (j : Fin n) (k : Fin (n + 1))
    (g : Fin (n + 1) → G) (a : G) (hjk : (k : ℕ) < j) :
    mulFace j (Function.update g k a) =
      Function.update (mulFace j g) ⟨(k : ℕ), by omega⟩ a := by
  ext i
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [mulFace_apply_of_lt _ _ _ hlt]
    by_cases hik : i.castSucc = k
    · have hik' : i = ⟨(k : ℕ), by omega⟩ := Fin.ext (by simp [← hik])
      rw [hik, hik', Function.update_self, Function.update_self]
    · have hik' : i ≠ ⟨(k : ℕ), by omega⟩ := fun h ↦ hik (Fin.ext (by simp [h]))
      rw [Function.update_of_ne hik, Function.update_of_ne hik', mulFace_apply_of_lt _ _ _ hlt]
  · have h1 : i.castSucc ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h2 : i.succ ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h3 : i ≠ ⟨(k : ℕ), by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [mulFace_apply_of_eq _ _ _ heq, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, mulFace_apply_of_eq _ _ _ heq]
  · have h1 : i.succ ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h2 : i ≠ ⟨(k : ℕ), by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    rw [mulFace_apply_of_gt _ _ _ hgt, Function.update_of_ne h1, Function.update_of_ne h2,
      mulFace_apply_of_gt _ _ _ hgt]

end UpdateMulFace

section FilteredComplex

variable (R : Type u) [Ring R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]
  (N : Subgroup G) [N.Normal]

/-- **Coboundary preservation**: the inhomogeneous coboundary preserves the Hochschild–Serre
filtration, `d(F^p C^n_cont(G, M)) ⊆ F^p C^{n+1}_cont(G, M)`. -/
theorem hsFiltrationSubmodule_coboundary_mem (p : ℤ) (n : ℕ) {c : ContCochain G M n}
    (hc : c ∈ hsFiltrationSubmodule R G M N p n) :
    contCoboundary R G M n c ∈ hsFiltrationSubmodule R G M N p (n + 1) := by
  by_cases hp0 : p ≤ 0
  · rw [hsFiltrationSubmodule_of_le_zero R G M N hp0]; trivial
  · by_cases hpn : (n : ℤ) < p
    · rw [hsFiltrationSubmodule_of_lt R G M N hpn, Submodule.mem_bot] at hc
      rw [hc, map_zero]
      exact zero_mem _
    · have hp_pos : 0 < p := not_le.mp hp0
      have hp_le : p ≤ n := not_lt.mp hpn
      have hp_le' : p ≤ (n + 1 : ℕ) := hp_le.trans (by omega)
      rw [mem_hsFiltrationSubmodule_iff R G M N hp_le] at hc
      rw [mem_hsFiltrationSubmodule_iff R G M N hp_le']
      intro g k x hk
      have hp_toNat_pos : 0 < p.toNat := by omega
      have hk_pos : 0 < (k : ℕ) := by omega
      have hk0 : (0 : Fin (n + 1)) ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
      simp only [contCoboundary_apply]
      have hfirst : Function.update g k (g k * x) 0 •
          c (fun i : Fin n ↦ Function.update g k (g k * x) i.succ) =
          g 0 • c (fun i : Fin n ↦ g i.succ) := by
        rw [Function.update_of_ne hk0]
        congr 1
        let k' : Fin n := ⟨(k : ℕ) - 1, by omega⟩
        have hfun : (fun i : Fin n ↦ Function.update g k (g k * x) i.succ) =
            Function.update (fun i : Fin n ↦ g i.succ) k' (g k'.succ * x) := by
          ext i
          by_cases hik : i = k'
          · subst hik
            have hks : k'.succ = k := Fin.ext (by simp [k']; omega)
            rw [hks, Function.update_self, Function.update_self]
          · have hks : i.succ ≠ k := fun h ↦ hik (Fin.ext (by simp [k', ← h]))
            rw [Function.update_of_ne hks, Function.update_of_ne hik]
        rw [hfun]
        exact hc (fun i : Fin n ↦ g i.succ) k' x (by simp only [k']; omega)
      have hlast : c (fun i : Fin n ↦ Function.update g k (g k * x) i.castSucc) =
          c (fun i : Fin n ↦ g i.castSucc) := by
        by_cases hkn : (k : ℕ) = n
        · congr 1; ext i
          have hne : i.castSucc ≠ k := fun h ↦ by simp [Fin.ext_iff] at h; omega
          exact Function.update_of_ne hne _ _
        · let k' : Fin n := ⟨(k : ℕ), by omega⟩
          have hfun : (fun i : Fin n ↦ Function.update g k (g k * x) i.castSucc) =
              Function.update (fun i : Fin n ↦ g i.castSucc) k' (g k'.castSucc * x) := by
            ext i
            by_cases hik : i = k'
            · subst hik
              have hkc : k'.castSucc = k := Fin.ext (by simp [k'])
              rw [hkc, Function.update_self, Function.update_self]
            · have hkc : i.castSucc ≠ k := fun h ↦ hik (Fin.ext (by simp [k', ← h]))
              rw [Function.update_of_ne hkc, Function.update_of_ne hik]
          rw [hfun]
          exact hc (fun i : Fin n ↦ g i.castSucc) k' x (by simp only [k']; omega)
      have hmid : ∀ j : Fin n,
          c (mulFace j (Function.update g k (g k * x))) = c (mulFace j g) := fun j ↦ by
        by_cases h1 : (j : ℕ) + 1 < k
        · rw [update_mulFace_of_lt j k g (g k * (x : G)) h1]
          let k' : Fin n := ⟨(k : ℕ) - 1, by omega⟩
          have hgk : mulFace j g k' = g k := by
            rw [mulFace_apply_of_gt j g k' (by simp only [k']; omega)]
            exact congrArg g (Fin.ext (by simp [k']; omega))
          rw [← hgk]
          exact hc (mulFace j g) k' x (by simp only [k']; omega)
        · by_cases h2 : (j : ℕ) + 1 = k
          · rw [update_mulFace_of_eq_pred j k g (x : G) h2]
            exact hc (mulFace j g) j x (by omega)
          · by_cases h3 : (j : ℕ) = k
            · rw [update_mulFace_of_eq j k g (x : G) h3]
              let x' : N := ⟨(g j.succ)⁻¹ * (x : G) * g j.succ,
                by
                  have hconj := (‹N.Normal›).conj_mem (x : G) x.2 (g j.succ)⁻¹
                  simpa only [inv_inv] using hconj⟩
              exact hc (mulFace j g) j x' (by omega)
            · have h4 : (k : ℕ) < j := by omega
              rw [update_mulFace_of_gt j k g (g k * (x : G)) h4]
              let k' : Fin n := ⟨(k : ℕ), by omega⟩
              have hgk : mulFace j g k' = g k := by
                rw [mulFace_apply_of_lt j g k' (by simp only [k']; omega)]
                exact congrArg g (Fin.ext (by simp [k']))
              rw [← hgk]
              exact hc (mulFace j g) k' x (by simp only [k']; omega)
      rw [hfirst, hlast]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmid j]

/-- The `p`-th Hochschild–Serre filtration subcomplex `F^p C^•_cont(G, M)` as a `ℤ`-indexed
cochain complex in `ModuleCat R`. -/
def hsFiltrationObj (p : ℤ) : ℤ → ModuleCat.{max v w} R
  | Int.ofNat k => ModuleCat.of R (hsFiltrationSubmodule R G M N p k)
  | Int.negSucc _ => ModuleCat.of R PUnit.{max v w + 1}

private def hsFiltrationD (p : ℤ) : ∀ n : ℤ,
    hsFiltrationObj R G M N p n ⟶ hsFiltrationObj R G M N p (n + 1)
  | Int.ofNat k =>
    ModuleCat.ofHom
      ((contCoboundary R G M k).restrict fun _ hc ↦
        hsFiltrationSubmodule_coboundary_mem R G M N p k hc)
  | Int.negSucc _ => 0

/-- The `p`-th Hochschild–Serre filtration subcomplex `F^p C^•_cont(G, M)`. -/
def hsFiltrationComplex (p : ℤ) : CochainComplex (ModuleCat.{max v w} R) ℤ :=
  CochainComplex.of (hsFiltrationObj R G M N p) (hsFiltrationD R G M N p) fun n ↦ by
    cases n with
    | ofNat k =>
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun c ↦ Subtype.ext ?_
      change contCoboundary R G M (k + 1) (contCoboundary R G M k c.1) = 0
      exact LinearMap.congr_fun (contCoboundary_comp_contCoboundary R G M k) c.1
    | negSucc k =>
      simp only [hsFiltrationD, Limits.zero_comp]

private def hsFiltrationInclF (p : ℤ) : ∀ n : ℤ,
    (hsFiltrationComplex R G M N p).X n ⟶ (contCochainComplexInt R G M).X n
  | Int.ofNat k => ModuleCat.ofHom (hsFiltrationSubmodule R G M N p k).subtype
  | Int.negSucc _ => 𝟙 _

/-- Inclusion morphism `F^p C^•_cont(G, M) ⟶ C^•_cont(G, M)`. -/
def hsFiltrationIncl (p : ℤ) :
    hsFiltrationComplex R G M N p ⟶ contCochainComplexInt R G M where
  f := hsFiltrationInclF R G M N p
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    cases i with
    | ofNat k =>
      simp only [hsFiltrationComplex, contCochainComplexInt, CochainComplex.of_d,
        hsFiltrationInclF, hsFiltrationD, contCochainIntD]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun _ ↦ rfl
    | negSucc k =>
      simp only [hsFiltrationComplex, contCochainComplexInt, CochainComplex.of_d,
        hsFiltrationInclF, hsFiltrationD, contCochainIntD, Limits.zero_comp]
      exact Limits.comp_zero

instance instMonoHsFiltrationIncl (p : ℤ) : Mono (hsFiltrationIncl R G M N p) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n ↦ ?_
  cases n with
  | ofNat k =>
    exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  | negSucc _ =>
    change Mono (𝟙 _)
    infer_instance

/-- The Hochschild–Serre decreasing filtration `p ↦ F^p C^•_cont(G, M)` as a `ℤ`-indexed family
of subobjects of `contCochainComplexInt R G M`. -/
def hsDecreasingFiltration (p : ℤ) : Subobject (contCochainComplexInt R G M) :=
  Subobject.mk (hsFiltrationIncl R G M N p)

/-- Antitonicity of `hsDecreasingFiltration` as a family of subobjects. -/
theorem antitone_hsDecreasingFiltration : Antitone (hsDecreasingFiltration R G M N) := by
  intro p₁ p₂ hle
  let gF : ∀ n : ℤ,
      (hsFiltrationComplex R G M N p₂).X n ⟶ (hsFiltrationComplex R G M N p₁).X n
    | Int.ofNat k =>
      ModuleCat.ofHom (Submodule.inclusion (hsFiltrationSubmodule_antitone R G M N k hle))
    | Int.negSucc _ => 𝟙 _
  let g : hsFiltrationComplex R G M N p₂ ⟶ hsFiltrationComplex R G M N p₁ :=
    { f := gF
      comm' := fun i j hij ↦ by
        have hij' : i + 1 = j := hij
        subst hij'
        cases i with
        | ofNat k =>
          simp only [hsFiltrationComplex, CochainComplex.of_d, gF, hsFiltrationD]
          apply ModuleCat.hom_ext
          refine LinearMap.ext fun _ ↦ Subtype.ext rfl
        | negSucc k =>
          simp only [hsFiltrationComplex, CochainComplex.of_d, gF, hsFiltrationD,
            Limits.zero_comp]
          exact Limits.comp_zero }
  refine Subobject.mk_le_mk_of_comm g ?_
  ext n : 1
  cases n with
  | ofNat k =>
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun _ ↦ rfl
  | negSucc k =>
    change 𝟙 (ModuleCat.of R PUnit.{max v w + 1}) ≫ 𝟙 (ModuleCat.of R PUnit.{max v w + 1}) =
      𝟙 (ModuleCat.of R PUnit.{max v w + 1})
    exact Category.id_comp _

/-- The increasing filtration `q ↦ F^{-q} C^•_cont(G, M)` corresponding to the decreasing
Hochschild–Serre filtration. -/
def hsIncreasingFiltration (q : ℤ) : Subobject (contCochainComplexInt R G M) :=
  hsDecreasingFiltration R G M N (-q)

/-- Monotonicity of `hsIncreasingFiltration`. -/
theorem monotone_hsIncreasingFiltration : Monotone (hsIncreasingFiltration R G M N) :=
  (antitone_hsDecreasingFiltration R G M N).comp fun _ _ h ↦ neg_le_neg h

/-- **The Hochschild–Serre spectral sequence** attached to the filtered continuous cochain complex
`(C^•_cont(G, M), F^•)` via `CochainComplex.spectralSequence`. -/
def hochschildSerreSpectralSequence :
    SpectralSequence (ModuleCat.{max v w} R)
      (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2 :=
  CochainComplex.spectralSequence
    (CochainComplex.filtrationFunctor
      (hsIncreasingFiltration R G M N) (monotone_hsIncreasingFiltration R G M N))

/-- First-page identification of `hochschildSerreSpectralSequence` at `(p, q)` as the `(p + q)`-th
cohomology of the graded quotient `F^{-q-1} / F^{-q}`. -/
def hochschildSerreSpectralSequenceFirstPageXIso (p q : ℤ) :
    ((hochschildSerreSpectralSequence R G M N).page 2).X (p, q) ≅
      (Limits.cokernel
        ((CochainComplex.filtrationFunctor (hsIncreasingFiltration R G M N)
            (monotone_hsIncreasingFiltration R G M N)).map
          (homOfLE (CochainComplex.coe_le_coe_of_eq_add_one (rfl : q = q) rfl)))).homology
        (p + q) :=
  CochainComplex.spectralSequenceFirstPageXIsoCokernel
    (CochainComplex.filtrationFunctor
      (hsIncreasingFiltration R G M N) (monotone_hsIncreasingFiltration R G M N))
    (p, q) q (q + 1) rfl rfl (p + q) rfl

end FilteredComplex

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- For the trivial normal subgroup `N = ⊥`, every filtration submodule `F^p C^n_cont(G, M)` with
`p ≤ n` is the full cochain module `⊤`. -/
theorem hsFiltrationSubmodule_bot_eq_top
    (R : Type u) [Ring R]
    (G : Type v) [Group G] [TopologicalSpace G]
    (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M]
    {p : ℤ} {n : ℕ} (hp : p ≤ n) :
    hsFiltrationSubmodule R G M (⊥ : Subgroup G) p n = ⊤ := by
  rw [eq_top_iff]
  intro c _
  rw [mem_hsFiltrationSubmodule_iff R G M ⊥ hp]
  intro g i x _
  have hx : (x : G) = 1 := Subgroup.mem_bot.mp x.2
  rw [hx, mul_one, Function.update_eq_self]

section ZModTwoWitness

/-- Discrete topology on `Multiplicative (ZMod 2)` for the Hochschild–Serre witness. -/
local instance instTopologicalSpaceMultZModTwo : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥

local instance instDiscreteTopologyMultZModTwo : DiscreteTopology (Multiplicative (ZMod 2)) :=
  ⟨rfl⟩

local instance instIsTopologicalGroupMultZModTwo :
    IsTopologicalGroup (Multiplicative (ZMod 2)) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- Discrete topology on `ZMod 3` for the Hochschild–Serre witness. -/
local instance instTopologicalSpaceZModThree : TopologicalSpace (ZMod 3) := ⊥

local instance instDiscreteTopologyZModThree : DiscreteTopology (ZMod 3) := ⟨rfl⟩

local instance instIsTopologicalAddGroupZModThree : IsTopologicalAddGroup (ZMod 3) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- Trivial action of `Multiplicative (ZMod 2)` on `ZMod 3` for the Hochschild–Serre witness. -/
local instance instDistribMulActionMultZModTwoZModThree :
    DistribMulAction (Multiplicative (ZMod 2)) (ZMod 3) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

local instance instContinuousSMulMultZModTwoZModThree :
    ContinuousSMul (Multiplicative (ZMod 2)) (ZMod 3) :=
  ⟨continuous_of_discreteTopology⟩

local instance instContinuousSMulQuotBotZModThree :
    ContinuousSMul (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))
      (FixedPoints.addSubgroup (⊥ : Subgroup (Multiplicative (ZMod 2))) (ZMod 3)) :=
  ⟨continuous_of_discreteTopology⟩

/-- Concrete non-vacuity witness on the finite profinite group `G = Multiplicative (ZMod 2)` with
closed normal subgroup `N = ⊥` and discrete trivial `G`-module `M = ZMod 3`: the top filtration
cochain space `F^1 C^1` equals `⊤` (so `F^1 C^1 ≠ ⊥`), and the full Hochschild–Serre five-term
sequence is exact on this concrete instance. -/
private theorem hochschildSerre_zmodTwo_witness :
    let G := Multiplicative (ZMod 2)
    let N : Subgroup G := ⊥
    let hN : IsClosed (N : Set G) := isClosed_discrete _
    hsFiltrationSubmodule ℤ G (ZMod 3) N 1 1 = ⊤ ∧
      Function.Injective (hsInflation G (ZMod 3) N 1).hom ∧
      Function.Exact (hsInflation G (ZMod 3) N 1).hom (contCohomologyResConj1 G (ZMod 3) N) ∧
      Function.Exact (contCohomologyResConj1 G (ZMod 3) N)
        (contCohomologyTransgression G (ZMod 3) N hN) ∧
      Function.Exact (contCohomologyTransgression G (ZMod 3) N hN)
        (hsInflation G (ZMod 3) N 2).hom :=
  ⟨hsFiltrationSubmodule_bot_eq_top ℤ (Multiplicative (ZMod 2)) (ZMod 3) le_rfl,
    hochschildSerre_fiveTerm_exact (Multiplicative (ZMod 2)) (ZMod 3) ⊥ (isClosed_discrete _)⟩

end ZModTwoWitness

end NonVacuity

end PaperLib.NumberTheory.JannsenCohomology
