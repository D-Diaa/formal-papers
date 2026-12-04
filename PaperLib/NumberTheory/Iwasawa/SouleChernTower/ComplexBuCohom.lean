/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import PaperLib.AlgebraicTopology.Cellular.ComplexGrassmannian
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# Singular Cohomology of True `BU`, Universal Chern Classes, and Newton Power Sums

Establishes the universal cohomological and Newton power-sum infrastructure on the true
topological classifying space `complexBU = colim_n Gr_n(ℂ^{2n})` (ZERO generalized
Eilenberg–MacLane substitution):

1. **Connectivity and Cohomology/Homology of True `BU`**:
   `buStageToComplexBU n : Gr_n(ℂ^{2n}) ⟶ complexBU` is `(2 * n + 1)`-connected for `n ≥ 1`,
   identifying `H^m(complexBU; M)` and `H_m(complexBU; R)` with `buStage n` for `m ≤ 2 * n`.
   Consequently odd cohomology and homology vanish, homology is projective in every degree,
   cohomology is free/finite for free/finite coefficients, and
   `finrank K H^{2j}(complexBU; K) = finrank K H_{2j}(complexBU; K) = p(j)`.
2. **Universal Integral Chern Classes and Newton Power Sums**:
   constructs `buChernClass k ∈ H^{2k}(complexBU; ℤ)`, the universal integral Newton polynomial
   `newtonPoly m : MvPolynomial ℕ ℤ`, `newtonPowerSum f m`, and `buNewtonPowerSum m`, establishing
   splitting, additivity, orthogonal-complement negation, trivial vanishing, `buStep` stabilization,
   and the tensor-product binomial formula.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open scoped BigOperators DirectSum Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Connectivity of `buStageToComplexBU` and Cohomology/Homology of True `BU` -/

section BuCohomologyStability

private def buStageTwoMulEquiv (n : ℕ) : finiteGrassmannian ℂ n (n + n) ≃ₜ buStage n where
  toFun := finiteGrassmannian.map
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul n))).toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul n))).injective
  invFun := finiteGrassmannian.map
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul n))).symm.toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul n))).symm.injective
  left_inv V := Subtype.ext <| by
    rw [finiteGrassmannian.coe_map, finiteGrassmannian.coe_map, ← Submodule.map_comp]
    convert Submodule.map_id V.1
    ext v i; simp [LinearEquiv.funCongrLeft]
  right_inv V := Subtype.ext <| by
    rw [finiteGrassmannian.coe_map, finiteGrassmannian.coe_map, ← Submodule.map_comp]
    convert Submodule.map_id V.1
    ext v i; simp [LinearEquiv.funCongrLeft]
  continuous_toFun := finiteGrassmannian.continuous_map _ _
    (LinearMap.continuous_of_finiteDimensional _)
  continuous_invFun := finiteGrassmannian.continuous_map _ _
    (LinearMap.continuous_of_finiteDimensional _)

/-- `buStage n` is path-connected for every `n ≥ 1` (`\label{thm:sct-cbc-conn}`). -/
theorem pathConnectedSpace_buStage {n : ℕ} (hn : 1 ≤ n) : PathConnectedSpace (buStage n) := by
  have h0 := (subsingleton_pi0_and_pi1_grassmann (n := n) (q := n) hn).1
  have _ : PathConnectedSpace (finiteGrassmannian ℂ n (n + n)) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).mpr h0
  exact (buStageTwoMulEquiv n).surjective.pathConnectedSpace (buStageTwoMulEquiv n).continuous

/-- `buStage n` has trivial fundamental group for every `n ≥ 1` (`\label{thm:sct-cbc-conn}`). -/
theorem subsingleton_pi1_buStage {n : ℕ} (hn : 1 ≤ n) (x : buStage n) :
    Subsingleton (π_ 1 (buStage n) x) := by
  have _ : PathConnectedSpace (buStage n) := pathConnectedSpace_buStage hn
  have h1 := (subsingleton_pi0_and_pi1_grassmann (n := n) (q := n) hn).2
  have h1' : Subsingleton (π_ 1 (buStage n) (buStageTwoMulEquiv n (grassmannBase n n))) :=
    (HomotopyGroup.homeomorphEquivOfEq (N := Fin 1) (buStageTwoMulEquiv n) rfl).symm.subsingleton
  exact subsingleton_homotopyGroup_of_pathConnectedSpace h1'

/-- **`buStageToComplexBU n` is `(2 * n + 1)`-connected** for every `n ≥ 1`
(`\label{thm:sct-cbc-conn}`). -/
theorem isNConnected_buStageToComplexBU {n : ℕ} (hn : 1 ≤ n) :
    (buStageToComplexBU n).hom.IsNConnected (2 * n + 1) := by
  have _ : PathConnectedSpace (buStage n) := pathConnectedSpace_buStage hn
  have _ : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
  refine ⟨fun y ↦ ⟨buStageBase n, PathConnectedSpace.joined _ y⟩, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
  · rw [← ContinuousMap.injective_map_iff_of_path (buStageToComplexBU n).hom
      (PathConnectedSpace.somePath (buStageBase n) x)]
    rcases k with _ | _ | k'
    · have _ : Subsingleton (π_ 0 (buStage n) (buStageBase n)) :=
        (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).mp inferInstance
      exact Function.injective_of_subsingleton _
    · have _ : Subsingleton (π_ 1 (buStage n) (buStageBase n)) := subsingleton_pi1_buStage hn _
      exact Function.injective_of_subsingleton _
    · have hBij := (buStagePiMulEquivComplexBU (k := k' + 1) (n := n) (by omega)
        (by omega)).bijective
      have hEq : HomotopyGroup.map (N := Fin (k' + 2)) (buStageToComplexBU n).hom
            (rfl : buStageToComplexBU n (buStageBase n) = _) =
          HomotopyGroup.homeomorphEquivOfEq (N := Fin (k' + 2)) (Homeomorph.refl _)
              (buStageToComplexBU_base n).symm ∘
            ⇑(buStagePiMulEquivComplexBU (k := k' + 1) (n := n) (by omega) (by omega)) := by
        ext a
        exact (HomotopyGroup.map_congr (ContinuousMap.id_comp _).symm _ _ a).trans
          (HomotopyGroup.map_comp_apply (ContinuousMap.id _) (buStageToComplexBU_base n).symm
            (buStageToComplexBU n).hom (buStageToComplexBU_base n) a).symm
      rw [hEq]
      exact (Equiv.injective _).comp hBij.1
  · rw [← ContinuousMap.surjective_map_iff_of_path (buStageToComplexBU n).hom
      (PathConnectedSpace.somePath (buStageBase n) x)]
    rcases k with _ | _ | k'
    · have _ : Subsingleton (π_ 0 complexBU (buStageToComplexBU n (buStageBase n))) :=
        (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).mp inferInstance
      exact fun _ ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
    · have _ : Subsingleton (π_ 1 complexBU (buStageToComplexBU n (buStageBase n))) :=
        subsingleton_homotopyGroup_of_pathConnectedSpace subsingleton_pi1_complexBU
      exact fun _ ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
    · by_cases htop : k' + 2 = 2 * n + 1
      · have _ : Subsingleton (π_ (k' + 2) complexBU (buStageToComplexBU n (buStageBase n))) := by
          rw [htop]
          exact subsingleton_homotopyGroup_of_pathConnectedSpace
            (subsingleton_homotopyGroup_odd_complexBU n)
        exact fun _ ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
      · have hBij := (buStagePiMulEquivComplexBU (k := k' + 1) (n := n) (by omega)
          (by omega)).bijective
        have hEq : HomotopyGroup.map (N := Fin (k' + 2)) (buStageToComplexBU n).hom
              (rfl : buStageToComplexBU n (buStageBase n) = _) =
            HomotopyGroup.homeomorphEquivOfEq (N := Fin (k' + 2)) (Homeomorph.refl _)
                (buStageToComplexBU_base n).symm ∘
              ⇑(buStagePiMulEquivComplexBU (k := k' + 1) (n := n) (by omega) (by omega)) := by
          ext a
          exact (HomotopyGroup.map_congr (ContinuousMap.id_comp _).symm _ _ a).trans
            (HomotopyGroup.map_comp_apply (ContinuousMap.id _) (buStageToComplexBU_base n).symm
              (buStageToComplexBU n).hom (buStageToComplexBU_base n) a).symm
        rw [hEq]
        exact (Equiv.surjective _).comp hBij.2

/-- **Cohomology Stability of True `BU`**: `buStageToComplexBU n` induces an isomorphism
`H^m(complexBU; R, k, M) ≅ H^m(buStage n; R, k, M)` for all `1 ≤ n` and `m ≤ 2 * n`
(`\label{thm:sct-cbc-stab}`). -/
theorem isIso_singularCohomologyMap_buStageToComplexBU {R : Type} [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (buStageToComplexBU n) m) :=
  (isNConnected_buStageToComplexBU hn).isIso_singularCohomologyMap R k M (by omega)

/-- **Homology Stability of True `BU`**: `buStageToComplexBU n` induces an isomorphism
`H_m(buStage n; R) ≅ H_m(complexBU; R)` for all `1 ≤ n` and `m ≤ 2 * n`
(`\label{thm:sct-cbc-stab}`). -/
theorem isIso_singularHomologyMap_buStageToComplexBU (R : Type) [Ring R] {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} R) m).obj (ModuleCat.of R R)).map
      (buStageToComplexBU n)) :=
  (isNConnected_buStageToComplexBU hn).isIso_singularHomologyMap R (by omega)

/-- Odd-degree singular cohomology of `complexBU` vanishes over any commutative ring and module
(`\label{thm:sct-cbc-bu-cohom}`). -/
theorem isZero_singularCohomology_complexBU_of_odd {K : Type} [CommRing K] (M : ModuleCat.{0} K)
    {m : ℕ} (hm : Odd m) :
    IsZero (complexBU.singularCohomology (ModuleCat.of K K) K M m) := by
  let n := m + 1
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := K) K M (n := n) (m := m)
    (by omega) (by omega)
  exact (TauCeti.finiteGrassmannian.isZero_singularCohomology_of_odd (k := n) (n := 2 * n)
    (ModuleCat.of K K) M hm).of_iso (asIso (TopCat.singularCohomologyMap (buStageToComplexBU n) m))

/-- Odd-degree singular homology of `complexBU` vanishes over any commutative ring
(`\label{thm:sct-cbc-bu-cohom}`). -/
theorem isZero_singularHomology_complexBU_of_odd (R : Type) [CommRing R] {m : ℕ} (hm : Odd m) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) m).obj (ModuleCat.of R R)).obj
      complexBU) := by
  let n := m + 1
  have _ := isIso_singularHomologyMap_buStageToComplexBU R (n := n) (m := m) (by omega) (by omega)
  exact (TauCeti.finiteGrassmannian.isZero_singularHomology_of_odd (k := n) (n := 2 * n)
    (ModuleCat.of R R) hm).of_iso
      (asIso (((singularHomologyFunctor (ModuleCat.{0} R) m).obj (ModuleCat.of R R)).map
        (buStageToComplexBU n))).symm

/-- Singular homology of `complexBU` is projective in every degree
(`\label{thm:sct-cbc-bu-cohom}`). -/
theorem projective_singularHomology_complexBU (K : Type) [CommRing K] (m : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj
      complexBU) := by
  let n := m + 1
  have _ := isIso_singularHomologyMap_buStageToComplexBU K (n := n) (m := m) (by omega) (by omega)
  have _ : Projective (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of (buStage n))) :=
    TauCeti.finiteGrassmannian.projective_singularHomology (ModuleCat.of K K) m
  exact Projective.of_iso (asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj
    (ModuleCat.of K K)).map (buStageToComplexBU n))) inferInstance

/-- Whenever `M` is a free `K`-module, `H^m(complexBU; K, M)` is free
(`\label{thm:sct-cbc-bu-cohom}`). -/
theorem free_singularCohomology_complexBU (K : Type) [CommRing K] (M : ModuleCat.{0} K)
    [Module.Free K M] (m : ℕ) :
    Module.Free K (complexBU.singularCohomology (ModuleCat.of K K) K M m) := by
  let n := m + 1
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := K) K M (n := n) (m := m)
    (by omega) (by omega)
  have _ := TauCeti.finiteGrassmannian.free_singularCohomology (k := n) (n := 2 * n) K M m
  exact Module.Free.of_equiv
    (asIso (TopCat.singularCohomologyMap (buStageToComplexBU n) m)).toLinearEquiv.symm

/-- Whenever `M` is a finite `K`-module, `H^m(complexBU; K, M)` is finitely generated
(`\label{thm:sct-cbc-bu-cohom}`). -/
theorem finite_singularCohomology_complexBU (K : Type) [CommRing K] (M : ModuleCat.{0} K)
    [Module.Finite K M] (m : ℕ) :
    Module.Finite K (complexBU.singularCohomology (ModuleCat.of K K) K M m) := by
  let n := m + 1
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := K) K M (n := n) (m := m)
    (by omega) (by omega)
  have _ := TauCeti.finiteGrassmannian.finite_singularCohomology (k := n) (n := 2 * n) K M m
  exact Module.Finite.equiv
    (asIso (TopCat.singularCohomologyMap (buStageToComplexBU n) m)).toLinearEquiv.symm

private lemma fitsInBox_of_card_le {lam : YoungDiagram} {n : ℕ} (h : lam.card ≤ n) :
    lam.FitsInBox n n := by
  rw [YoungDiagram.fitsInBox_iff]
  have hcol : lam.colLen 0 ≤ lam.card := by
    have hsub : (Finset.range (lam.colLen 0)).image (fun i ↦ (i, 0)) ⊆ lam.cells := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_coe.mp (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_range] at hcard
  have hrow : lam.rowLen 0 ≤ lam.card := by
    have hsub : (Finset.range (lam.rowLen 0)).image (fun j ↦ (0, j)) ⊆ lam.cells := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_coe.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_range] at hcard
  exact ⟨hcol.trans h, hrow.trans h⟩

private lemma boxPartitionCount_eq_card_partition {j n : ℕ} (hjn : j ≤ n) :
    PaperLib.YoungDiagram.boxPartitionCount j n n = Fintype.card (Nat.Partition j) := by
  rw [PaperLib.YoungDiagram.boxPartitionCount_eq_natCard, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨⟨lam, _⟩, hcard⟩ ↦ YoungDiagram.equivPartition ⟨lam, hcard⟩
      invFun := fun p ↦
        let μ := YoungDiagram.equivPartition.symm p
        ⟨⟨μ.1, fitsInBox_of_card_le (μ.2.le.trans hjn)⟩, μ.2⟩
      left_inv := fun ⟨⟨lam, _⟩, hcard⟩ ↦ by
        ext1; ext1; dsimp only
        exact congrArg Subtype.val (YoungDiagram.equivPartition.left_inv ⟨lam, hcard⟩)
      right_inv := fun p ↦ YoungDiagram.equivPartition.right_inv p }

/-- **Exact Graded Partition-Number Rank of `H^{2j}(complexBU; K)`**:
over any nontrivial commutative ring `K` (satisfying `StrongRankCondition K`),
`finrank K H^{2j}(complexBU; K) = Fintype.card (Nat.Partition j)`
(`\label{thm:sct-cbc-bu-cohom}`). -/
theorem finrank_singularCohomology_complexBU (K : Type) [CommRing K] [StrongRankCondition K]
    (j : ℕ) :
    finrank K (complexBU.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (2 * j)) =
      Fintype.card (Nat.Partition j) := by
  let n := j + 1
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := K) K (ModuleCat.of K K)
    (n := n) (m := 2 * j) (by omega) (by omega)
  have hiso := (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (buStageToComplexBU n) (2 * j))).toLinearEquiv
  rw [hiso.finrank_eq, TauCeti.finiteGrassmannian.finrank_singularCohomology]
  have hcond : n ≤ 2 * n ∧ Even (2 * j) := ⟨by omega, ⟨j, by omega⟩⟩
  rw [ite_eq_left hcond, show 2 * j / 2 = j by omega, show 2 * n - n = n by omega]
  exact boxPartitionCount_eq_card_partition (by omega)

/-- **Exact Graded Partition-Number Rank of `H_{2j}(complexBU; K)`** over any field `K`
(`\label{thm:sct-cbc-bu-cohom}`). -/
theorem finrank_singularHomology_complexBU (K : Type) [Field K] (j : ℕ) :
    finrank K (((singularHomologyFunctor (ModuleCat.{0} K) (2 * j)).obj (ModuleCat.of K K)).obj
      complexBU) = Fintype.card (Nat.Partition j) := by
  rw [← TopCat.finrank_singularCohomology (k := K) complexBU (2 * j)]
  exact finrank_singularCohomology_complexBU K j

end BuCohomologyStability

/-! ### 2. Universal Integral Chern Classes and Newton Power Sums -/

section UniversalChernAndNewton

/-- Continuity of the stabilization map `buStep n : buStage n → buStage (n + 1)`
(`\label{def:sct-cbc-chern}`). -/
@[fun_prop] theorem continuous_buStep (n : ℕ) : Continuous (buStep n) :=
  (isClosedEmbedding_ambientStabilization (𝕜 := ℂ)).continuous.comp
    (isClosedEmbedding_rankStabilization (𝕜 := ℂ)).continuous

private lemma continuous_seqTrans_buStep {m n : ℕ} (hmn : m ≤ n) :
    Continuous (seqTrans buStep hmn) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rw [show seqTrans buStep hmn = id from funext (seqTrans_refl buStep 0)]
    exact continuous_id
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      rw [show seqTrans buStep hmn = id from funext (seqTrans_refl buStep _)]
      exact continuous_id
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      rw [show seqTrans buStep hmn = buStep n ∘ seqTrans buStep hle from
        funext (seqTrans_succ buStep hle)]
      exact (continuous_buStep n).comp (ih hle)

/-- **Universal `k`-th Integral Chern Class** `c_k ∈ H^{2k}(complexBU; ℤ)`
(`\label{def:sct-cbc-chern}`). -/
def buChernClass (k : ℕ) : complexBU.singularCohomology mZ ℤ mZ (2 * k) :=
  let n := max k 1
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
    (n := n) (m := 2 * k) (le_max_right k 1) (by omega)
  (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (buStageToComplexBU n) (2 * k))).inv (univChernClass n (2 * n) k)

private lemma singularCohomologyMap_buStep_univChernClass (n k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom ⟨buStep n, continuous_buStep n⟩) (2 * k)
        (univChernClass (n + 1) (2 * (n + 1)) k) =
      univChernClass n (2 * n) k := by
  have h1 := congrArg (fun w : (TopCat.of (buStage n)).EvenSingularCohomologyRing ℤ ↦ w k)
    (totalChernClass_buStep n)
  rw [totalChernClass_apply, totalChernClass_apply, ProjectiveFlagSplit.chernClass_id,
    ProjectiveFlagSplit.chernClass_eq_pullback] at h1
  exact h1

private lemma singularCohomologyMap_seqTrans_univChernClass {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom ⟨seqTrans buStep hmn, continuous_seqTrans_buStep hmn⟩) (2 * k)
        (univChernClass n (2 * n) k) =
      univChernClass m (2 * m) k := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    have hid : TopCat.ofHom ⟨seqTrans buStep hmn, continuous_seqTrans_buStep hmn⟩ =
        𝟙 (TopCat.of (buStage 0)) :=
      TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl
    rw [hid, TopCat.singularCohomologyMap_id, ModuleCat.id_apply]
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      have hid : TopCat.ofHom ⟨seqTrans buStep hmn, continuous_seqTrans_buStep hmn⟩ =
          𝟙 (TopCat.of (buStage (n + 1))) :=
        TopCat.hom_ext <| ContinuousMap.ext fun x ↦ seqTrans_refl buStep (n + 1) x
      rw [hid, TopCat.singularCohomologyMap_id, ModuleCat.id_apply]
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      have hcomp : TopCat.ofHom ⟨seqTrans buStep hmn, continuous_seqTrans_buStep hmn⟩ =
          TopCat.ofHom ⟨seqTrans buStep hle, continuous_seqTrans_buStep hle⟩ ≫
          TopCat.ofHom ⟨buStep n, continuous_buStep n⟩ :=
        TopCat.hom_ext <| ContinuousMap.ext fun x ↦ seqTrans_succ buStep hle x
      rw [hcomp, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
        singularCohomologyMap_buStep_univChernClass, ih hle]

/-- **Stage Compatibility of `buChernClass`**: for ALL `n, k : ℕ`, pulling back `buChernClass k`
along `buStageToComplexBU n` recovers `univChernClass n (2 * n) k`
(`\label{thm:sct-cbc-chern}`). -/
@[simp] theorem singularCohomologyMap_buStageToComplexBU_buChernClass (n k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU n) (2 * k) (buChernClass k) =
      univChernClass n (2 * n) k := by
  let N := max k 1
  have hN : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU N) (2 * k) (buChernClass k) = univChernClass N (2 * N) k := by
    unfold buChernClass
    have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
      (n := N) (m := 2 * k) (le_max_right k 1) (by omega)
    exact (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU N) (2 * k))).inv_hom_id_apply _
  rcases le_total n N with hle | hle
  · let tMap : TopCat.of (buStage n) ⟶ TopCat.of (buStage N) :=
      TopCat.ofHom ⟨seqTrans buStep hle, continuous_seqTrans_buStep hle⟩
    have hcomp : buStageToComplexBU n = tMap ≫ buStageToComplexBU N :=
      TopCat.hom_ext <| ContinuousMap.ext fun x ↦ (seqIncl_seqTrans buStep hle x).symm
    rw [hcomp, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply, hN]
    exact singularCohomologyMap_seqTrans_univChernClass hle k
  · have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
      (n := n) (m := 2 * k) (le_trans (le_max_right k 1) hle) (by omega)
    let tMap : TopCat.of (buStage N) ⟶ TopCat.of (buStage n) :=
      TopCat.ofHom ⟨seqTrans buStep hle, continuous_seqTrans_buStep hle⟩
    have hcomp : buStageToComplexBU N = tMap ≫ buStageToComplexBU n :=
      TopCat.hom_ext <| ContinuousMap.ext fun x ↦ (seqIncl_seqTrans buStep hle x).symm
    have hInj : Function.Injective (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        tMap (2 * k)) := by
      have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
        (n := N) (m := 2 * k) (le_max_right k 1) (by omega)
      have hM : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) tMap (2 * k) =
          inv (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
            (buStageToComplexBU n) (2 * k)) ≫
          TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
            (buStageToComplexBU N) (2 * k) := by
        rw [hcomp, TopCat.singularCohomologyMap_comp, IsIso.inv_hom_id_assoc]
      have _ : IsIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) tMap (2 * k)) := by
        rw [hM]; infer_instance
      exact (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        tMap (2 * k))).toLinearEquiv.injective
    apply hInj
    rw [singularCohomologyMap_seqTrans_univChernClass hle k, ← ModuleCat.comp_apply,
      ← TopCat.singularCohomologyMap_comp, ← hcomp, hN]

/-- Degree-0 universal Chern class equals `1 ∈ H⁰(complexBU; ℤ)` (`\label{thm:sct-cbc-chern}`). -/
@[simp] theorem buChernClass_zero : buChernClass 0 = complexBU.singularCohomologyOne ℤ := by
  have _ := isIso_singularCohomologyMap_buStageToComplexBU (R := ℤ) ℤ mZ
    (n := 1) (m := 0) le_rfl (by omega)
  apply (asIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (buStageToComplexBU 1) 0)).toLinearEquiv.injective
  change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU 1) (2 * 0) (buChernClass 0) =
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (buStageToComplexBU 1) 0 (complexBU.singularCohomologyOne ℤ)
  rw [singularCohomologyMap_buStageToComplexBU_buChernClass,
    TopCat.singularCohomologyMap_singularCohomologyOne]
  have h0 := chernClass_zero (ContinuousMap.id (buStage 1))
  simpa only [ProjectiveFlagSplit.chernClass_id] using h0

/-- **Universal Integral Newton Polynomial** `N_m(e_1, …, e_m) ∈ MvPolynomial ℕ ℤ` satisfying
`N_m(e_1(x), …, e_m(x)) = ∑_i x_i^m` (`\label{def:sct-cbc-newton}`). -/
def newtonPoly (m : ℕ) : MvPolynomial ℕ ℤ :=
  if m = 0 then 0
  else (-1 : MvPolynomial ℕ ℤ) ^ (m + 1) * (m : MvPolynomial ℕ ℤ) * MvPolynomial.X m -
    ∑ j ∈ (Finset.Ioo 0 m).attach,
      (-1 : MvPolynomial ℕ ℤ) ^ j.1 * MvPolynomial.X j.1 * newtonPoly (m - j.1)
termination_by m
decreasing_by
  have ⟨h1, h2⟩ := Finset.mem_Ioo.mp j.2
  omega

@[simp] theorem newtonPoly_zero : newtonPoly 0 = 0 := by rw [newtonPoly]; simp

/-- Recurrence equation for `newtonPoly m` (`0 < m`) (`\label{def:sct-cbc-newton}`). -/
theorem newtonPoly_pos_eq {m : ℕ} (hm : 0 < m) :
    newtonPoly m =
      (-1 : MvPolynomial ℕ ℤ) ^ (m + 1) * (m : MvPolynomial ℕ ℤ) * MvPolynomial.X m -
      ∑ j ∈ Finset.Ioo 0 m,
        (-1 : MvPolynomial ℕ ℤ) ^ j * MvPolynomial.X j * newtonPoly (m - j) := by
  conv_lhs => rw [newtonPoly]
  simp only [Nat.ne_of_gt hm, ↓reduceIte]
  congr 1
  exact Finset.sum_attach (Finset.Ioo 0 m) fun j ↦
    (-1 : MvPolynomial ℕ ℤ) ^ j * MvPolynomial.X j * newtonPoly (m - j)

/-- Evaluating `newtonPoly m` at elementary symmetric polynomials yields the `m`-th power sum
(`m > 0`) (`\label{thm:sct-cbc-newton}`). -/
theorem aeval_esymm_newtonPoly {ι R : Type*} [Fintype ι] [CommRing R] {m : ℕ} (hm : 0 < m) :
    MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm ι R k) (newtonPoly m) =
      MvPolynomial.psum ι R m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [newtonPoly_pos_eq hm, map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
      MvPolynomial.aeval_X, map_sum, MvPolynomial.psum_eq_mul_esymm_sub_sum ι R m hm]
    congr 1
    have hbij : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 ∈ Set.Ioo 0 m,
          (-1 : MvPolynomial ι R) ^ a.1 * MvPolynomial.esymm ι R a.1 * MvPolynomial.psum ι R a.2 =
        ∑ j ∈ Finset.Ioo 0 m,
          (-1 : MvPolynomial ι R) ^ j * MvPolynomial.esymm ι R j *
            MvPolynomial.psum ι R (m - j) := by
      refine Finset.sum_nbij' (fun a ↦ a.1) (fun j ↦ (j, m - j)) ?_ ?_ ?_ ?_ ?_
      · intro a ha; exact Finset.mem_Ioo.mpr (Finset.mem_filter.mp ha).2
      · intro j hj
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]
        have ⟨h0, hlt⟩ := Finset.mem_Ioo.mp hj
        exact ⟨by omega, h0, hlt⟩
      · intro a ha
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
        ext
        · rfl
        · dsimp; omega
      · intro j _; rfl
      · intro a ha
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
        rw [show a.2 = m - a.1 by omega]
    rw [hbij]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have ⟨h0, hlt⟩ := Finset.mem_Ioo.mp hj
    rw [map_mul, map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X,
      ih (m - j) (by omega) (by omega)]

/-- Every variable appearing in `newtonPoly m` has index in `1 ≤ k ≤ m`
(`\label{thm:sct-cbc-newton}`). -/
theorem newtonPoly_support_bounds {m : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ (newtonPoly m).support)
    {k : ℕ} (hk : μ k ≠ 0) : 1 ≤ k ∧ k ≤ m := by
  induction m using Nat.strong_induction_on generalizing μ with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : newtonPoly 0 = 0 := by rw [newtonPoly]; simp
      rw [h0, MvPolynomial.support_zero] at hμ; exact absurd hμ (Finset.notMem_empty _)
    · rw [newtonPoly_pos_eq hm] at hμ
      have hCmul : ∀ {c : ℤ} {p : MvPolynomial ℕ ℤ} {ν : ℕ →₀ ℕ},
          ν ∈ (MvPolynomial.C c * p).support → ν ∈ p.support := fun h ↦
        MvPolynomial.mem_support_iff.mpr fun hp ↦
          MvPolynomial.mem_support_iff.mp h (by rw [MvPolynomial.coeff_C_mul, hp, mul_zero])
      rcases Finset.mem_union.mp (MvPolynomial.support_sub ℕ _ _ hμ) with h1 | h2
      · have hX : μ ∈ (MvPolynomial.X m : MvPolynomial ℕ ℤ).support := by
          have hC : ((-1 : MvPolynomial ℕ ℤ) ^ (m + 1) * (m : MvPolynomial ℕ ℤ)) *
              MvPolynomial.X m = MvPolynomial.C ((-1 : ℤ) ^ (m + 1) * (m : ℤ)) *
              MvPolynomial.X m := by simp
          rw [hC] at h1
          exact hCmul h1
        rw [MvPolynomial.support_X, Finset.mem_singleton] at hX
        subst hX
        have hkm : k = m := by
          by_contra hne; exact hk (Finsupp.single_eq_of_ne hne)
        subst hkm; exact ⟨hm, le_rfl⟩
      · obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
        have ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
        have hC : ((-1 : MvPolynomial ℕ ℤ) ^ j * MvPolynomial.X j) * newtonPoly (m - j) =
            MvPolynomial.C ((-1 : ℤ) ^ j) * (MvPolynomial.X j * newtonPoly (m - j)) := by
          simp [mul_assoc]
        rw [hC] at hmem
        have hmul := MvPolynomial.support_mul _ _ (hCmul hmem)
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hmul
        rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
        subst ha
        by_cases hkj : k = j
        · subst hkj; omega
        · have hbk : b k ≠ 0 := by
            intro h0; apply hk; simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hkj, h0]
          have ⟨h1, h2'⟩ := ih (m - j) (by omega) hb hbk
          omega

/-- **Bundle Newton Power Sum** `s_m(f) ∈ H^{2m}(B; ℤ)` (`\label{def:sct-cbc-newton}`). -/
def newtonPowerSum {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) (m : ℕ) :
    (TopCat.of B).singularCohomology mZ ℤ mZ (2 * m) :=
  (MvPolynomial.aeval (fun k ↦ evenHomog k (chernClass f k)) (newtonPoly m)) m

/-- **Universal Newton Power Sum on True `BU`** `s_m ∈ H^{2m}(complexBU; ℤ)`
(`\label{def:sct-cbc-newton}`). -/
def buNewtonPowerSum (m : ℕ) : complexBU.singularCohomology mZ ℤ mZ (2 * m) :=
  (MvPolynomial.aeval (fun k ↦ evenHomog k (buChernClass k)) (newtonPoly m)) m

private lemma evenHomog_aeval_newtonPoly {X : TopCat.{0}}
    (c : ∀ k, X.singularCohomology mZ ℤ mZ (2 * k)) (m : ℕ) :
    MvPolynomial.aeval (fun k ↦ evenHomog k (c k)) (newtonPoly m) =
      evenHomog m ((MvPolynomial.aeval (fun k ↦ evenHomog k (c k)) (newtonPoly m)) m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : newtonPoly 0 = 0 := by rw [newtonPoly]; simp
      simp [h0, evenHomog_zero]
    · rw [newtonPoly_pos_eq hm, map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
        MvPolynomial.aeval_X, map_sum]
      have hPure : ∀ (z : X.EvenSingularCohomologyRing ℤ),
          (∀ l ≠ m, z l = 0) → z = evenHomog m (z m) := fun z hz ↦ by
        ext l
        by_cases hlm : l = m
        · subst hlm; simp
        · rw [hz l hlm, evenHomog_apply_of_ne (Ne.symm hlm)]
      refine hPure _ fun l hlm ↦ ?_
      have hL : (((-1 : X.EvenSingularCohomologyRing ℤ) ^ (m + 1) * (m : _) *
          evenHomog m (c m))) l = 0 := by
        have hEq : (-1 : X.EvenSingularCohomologyRing ℤ) ^ (m + 1) * (m : _) *
            evenHomog m (c m) =
            evenHomog m (((-1 : ℤ) ^ (m + 1) * (m : ℤ)) • c m) := by
          conv_rhs => rw [evenHomog_zsmul]
          rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.cast_natCast]
        rw [hEq, evenHomog_apply_of_ne hlm.symm]
      have hR : (∑ j ∈ Finset.Ioo 0 m,
          MvPolynomial.aeval (fun k ↦ evenHomog k (c k))
            ((-1 : MvPolynomial ℕ ℤ) ^ j * MvPolynomial.X j * newtonPoly (m - j))) l = 0 := by
        have hSumApp : ∀ (s : Finset ℕ) (g : ℕ → X.EvenSingularCohomologyRing ℤ),
            (∑ j ∈ s, g j) l = ∑ j ∈ s, g j l := by
          intro s g; classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
        rw [hSumApp]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
        rw [map_mul, map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X,
          ih (m - j) (by omega)]
        set a := c j
        set b := (MvPolynomial.aeval (fun k ↦ evenHomog k (c k)) (newtonPoly (m - j))) (m - j)
        have hMul : (-1 : X.EvenSingularCohomologyRing ℤ) ^ j * evenHomog j a *
            evenHomog (m - j) b =
            evenHomog (j + (m - j)) (((-1 : ℤ) ^ j) •
              (evenHomog j a * evenHomog (m - j) b) (j + (m - j))) := by
          rw [mul_assoc, evenHomog_mul,
            DirectSum.of_eq_same]
          conv_rhs => rw [evenHomog_zsmul]
          rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [hMul, show j + (m - j) = m by omega, evenHomog_apply_of_ne hlm.symm]
      rw [DirectSum.sub_apply, hL, hR, sub_zero]

/-- Degree-`m` homogeneous lift of `newtonPowerSum` equals `aeval (newtonPoly m)`
(`\label{thm:sct-cbc-newton}`). -/
theorem evenHomog_newtonPowerSum {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) (m : ℕ) :
    evenHomog m (newtonPowerSum f m) =
      MvPolynomial.aeval (fun k ↦ evenHomog k (chernClass f k)) (newtonPoly m) :=
  (evenHomog_aeval_newtonPoly (fun k ↦ chernClass f k) m).symm

/-- Degree-`m` homogeneous lift of `buNewtonPowerSum` equals `aeval (newtonPoly m)`
(`\label{thm:sct-cbc-newton}`). -/
theorem evenHomog_buNewtonPowerSum (m : ℕ) :
    evenHomog m (buNewtonPowerSum m) =
      MvPolynomial.aeval (fun k ↦ evenHomog k (buChernClass k)) (newtonPoly m) :=
  (evenHomog_aeval_newtonPoly (fun k ↦ buChernClass k) m).symm

/-- Naturality of `newtonPowerSum` under pullback (`\label{thm:sct-cbc-newton}`). -/
theorem newtonPowerSum_comp {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    {r N : ℕ} (f : C(B, finiteGrassmannian ℂ r N)) (g : C(B', B)) (m : ℕ) :
    newtonPowerSum (f.comp g) m =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (TopCat.ofHom g) (2 * m)
        (newtonPowerSum f m) := by
  have hE : evenHomog m (newtonPowerSum (f.comp g) m) =
      TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom g)
        (evenHomog m (newtonPowerSum f m)) := by
    calc evenHomog m (newtonPowerSum (f.comp g) m)
        = MvPolynomial.aeval (fun k ↦ evenHomog k (chernClass (f.comp g) k)) (newtonPoly m) :=
          evenHomog_newtonPowerSum (f.comp g) m
      _ = MvPolynomial.aeval (fun k ↦ TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom g)
            (evenHomog k (chernClass f k))) (newtonPoly m) := by
          congr 2; funext k
          rw [chernClass_comp, evenSingularCohomologyRingMap_evenHomog]
      _ = TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom g)
            (MvPolynomial.aeval (fun k ↦ evenHomog k (chernClass f k)) (newtonPoly m)) :=
          (AlgHom.congr_fun (MvPolynomial.comp_aeval (fun k ↦ evenHomog k (chernClass f k))
            (TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom g))) (newtonPoly m)).symm
      _ = TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom g)
            (evenHomog m (newtonPowerSum f m)) := by
          rw [← evenHomog_newtonPowerSum f m]
  have h1 := congrArg (fun w : (TopCat.of B').EvenSingularCohomologyRing ℤ ↦ w m) hE
  simp only [evenSingularCohomologyRingMap_evenHomog, evenHomog_apply_same] at h1
  exact h1

/-- Stage compatibility of `buNewtonPowerSum` (`\label{thm:sct-cbc-newton}`). -/
@[simp] theorem singularCohomologyMap_buStageToComplexBU_buNewtonPowerSum (n m : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (buStageToComplexBU n) (2 * m) (buNewtonPowerSum m) =
      newtonPowerSum (ContinuousMap.id (buStage n)) m := by
  have hE : TopCat.evenSingularCohomologyRingMap ℤ (buStageToComplexBU n)
        (evenHomog m (buNewtonPowerSum m)) =
      evenHomog m (newtonPowerSum (ContinuousMap.id (buStage n)) m) := by
    calc TopCat.evenSingularCohomologyRingMap ℤ (buStageToComplexBU n)
            (evenHomog m (buNewtonPowerSum m))
        = TopCat.evenSingularCohomologyRingMap ℤ (buStageToComplexBU n)
            (MvPolynomial.aeval (fun k ↦ evenHomog k (buChernClass k)) (newtonPoly m)) := by
          rw [evenHomog_buNewtonPowerSum]
      _ = MvPolynomial.aeval (fun k ↦ TopCat.evenSingularCohomologyRingMap ℤ (buStageToComplexBU n)
            (evenHomog k (buChernClass k))) (newtonPoly m) :=
          AlgHom.congr_fun (MvPolynomial.comp_aeval (fun k ↦ evenHomog k (buChernClass k))
            (TopCat.evenSingularCohomologyRingMap ℤ (buStageToComplexBU n))) (newtonPoly m)
      _ = MvPolynomial.aeval (fun k ↦ evenHomog k
            (chernClass (ContinuousMap.id (buStage n)) k)) (newtonPoly m) := by
          congr 2; funext k
          rw [evenSingularCohomologyRingMap_evenHomog,
            singularCohomologyMap_buStageToComplexBU_buChernClass, chernClass_id]
      _ = evenHomog m (newtonPowerSum (ContinuousMap.id (buStage n)) m) :=
          (evenHomog_newtonPowerSum _ m).symm
  have h1 := congrArg (fun w : (TopCat.of (buStage n)).EvenSingularCohomologyRing ℤ ↦ w m) hE
  simp only [evenSingularCohomologyRingMap_evenHomog, evenHomog_apply_same] at h1
  exact h1

/-- If `totalChernClass f = ∏ i : ι, (1 + evenHomog 1 (z i))`, then
`evenHomog m (newtonPowerSum f m) = ∑ i : ι, (evenHomog 1 (z i)) ^ m` (`1 ≤ m`)
(`\label{thm:sct-cbc-newton}`). -/
theorem evenHomog_newtonPowerSum_of_totalChernClass_prod
    {B : Type} [TopologicalSpace B] {r N : ℕ} (f : C(B, finiteGrassmannian ℂ r N))
    {ι : Type} [Fintype ι] (z : ι → (TopCat.of B).singularCohomology mZ ℤ mZ 2)
    (hT : totalChernClass f = ∏ i : ι, (1 + evenHomog 1 (z i)))
    {m : ℕ} (hm : 1 ≤ m) :
    evenHomog m (newtonPowerSum f m) = ∑ i : ι, (evenHomog 1 (z i)) ^ m := by
  classical
  let t : ι → (TopCat.of B).EvenSingularCohomologyRing ℤ := fun i ↦ evenHomog 1 (z i)
  have hck (k : ℕ) : evenHomog k (chernClass f k) =
      MvPolynomial.aeval t (MvPolynomial.esymm ι ℤ k) := by
    have hProd : ∏ i : ι, (1 + t i) =
        ∑ j ∈ Finset.range (Fintype.card ι + 1),
          MvPolynomial.aeval t (MvPolynomial.esymm ι ℤ j) := by
      have hL : ∏ i : ι, (1 + t i) =
          MvPolynomial.aeval t (∏ i : ι, ((1 : MvPolynomial ι ℤ) + MvPolynomial.X i)) := by
        simp
      rw [hL, ← map_sum]; congr 1
      have hPol : ∀ (s : Finset ι), ∏ i ∈ s, ((1 : MvPolynomial ι ℤ) + MvPolynomial.X i) =
          ∑ A ∈ s.powerset, ∏ i ∈ A, MvPolynomial.X i := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hDisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
            Finset.disjoint_left.mpr fun A hA hA' ↦ by
              obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA'
              exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
          rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hDisj, add_mul,
            one_mul, Finset.mul_sum, Finset.sum_image (fun A hA B hB hAB ↦ by
              have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
              have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
              simpa [Finset.erase_insert haA, Finset.erase_insert haB] using
                congrArg (fun u ↦ u.erase a) hAB)]
          congr 1
          refine Finset.sum_congr rfl fun A hA ↦ by
            rw [Finset.prod_insert (fun h ↦ ha (Finset.mem_powerset.mp hA h))]
      have hU : (Finset.range (Fintype.card ι + 1)).biUnion
          (fun j ↦ Finset.powersetCard j (Finset.univ : Finset ι)) =
          (Finset.univ : Finset ι).powerset := by
        ext A; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
          Finset.mem_powerset, Finset.subset_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨A.card, Nat.lt_succ_of_le (Finset.card_le_univ A), rfl⟩⟩
      rw [hPol Finset.univ, ← hU, Finset.sum_biUnion (fun i _ j _ hij ↦
        Finset.disjoint_left.mpr fun A hAi hAj ↦
          hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans (Finset.mem_powersetCard.mp hAj).2))]
      rfl
    have hPure (j : ℕ) : MvPolynomial.aeval t (MvPolynomial.esymm ι ℤ j) =
        evenHomog j ((MvPolynomial.aeval t (MvPolynomial.esymm ι ℤ j)) j) := by
      rw [MvPolynomial.esymm, map_sum]
      have hTerm (A : Finset ι) (hA : A.card = j) :
          MvPolynomial.aeval t (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial ι ℤ)) =
            evenHomog j ((MvPolynomial.aeval t
              (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial ι ℤ))) j) := by
        rw [map_prod]; simp only [MvPolynomial.aeval_X]
        induction A using Finset.induction_on generalizing j with
        | empty =>
          obtain rfl : j = 0 := by simpa using hA.symm
          simp [← evenHomog_zero_one]
        | @insert a A ha ihA =>
          rw [Finset.card_insert_of_notMem ha] at hA
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨A.card, hA.symm⟩
          rw [Finset.prod_insert ha, ihA j' (by omega), show t a = evenHomog 1 (z a) from rfl,
            evenHomog_mul]
          ext l; by_cases hl : l = j' + 1
          · subst hl
            have h1j : 1 + j' = j' + 1 := Nat.add_comm 1 j'
            have hcast : ∀ {d : ℕ} (hd : 1 + j' = d)
                (v : (TopCat.of B).singularCohomology mZ ℤ mZ (2 * (1 + j'))),
                DirectSum.of ((TopCat.of B).EvenSingularCohomologyGrade ℤ) (1 + j') v d =
                DirectSum.of ((TopCat.of B).EvenSingularCohomologyGrade ℤ) d
                  (DirectSum.of ((TopCat.of B).EvenSingularCohomologyGrade ℤ) (1 + j') v d) d :=
              fun _ _ ↦ (DirectSum.of_eq_same _ _).symm
            exact hcast h1j _
          · rw [DirectSum.of_eq_of_ne (1 + j') l _ (by omega),
              DirectSum.of_eq_of_ne (j' + 1) l _ hl]
      have hSum : ∀ (s : Finset (Finset ι))
          (g : Finset ι → (TopCat.of B).EvenSingularCohomologyRing ℤ),
          (∀ A ∈ s, g A = evenHomog j (g A j)) →
          ∑ A ∈ s, g A = evenHomog j ((∑ A ∈ s, g A) j) := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp [evenHomog_zero]
        | @insert A s hA ihs =>
          rw [Finset.sum_insert hA, hg A (Finset.mem_insert_self A s),
            ihs (fun B hB ↦ hg B (Finset.mem_insert_of_mem hB)), ← evenHomog_add]
          congr 1; simp [DirectSum.add_apply]
      exact hSum _ _ fun A hA ↦ hTerm A (Finset.mem_powersetCard.mp hA).2
    have hck_val : chernClass f k = (MvPolynomial.aeval t (MvPolynomial.esymm ι ℤ k)) k := by
      rw [← totalChernClass_apply, hT, hProd]
      have hSumApp : ∀ (s : Finset ℕ) (g : ℕ → (TopCat.of B).EvenSingularCohomologyRing ℤ),
          (∑ j ∈ s, g j) k = ∑ j ∈ s, g j k := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
      rw [hSumApp]
      by_cases hk : k < Fintype.card ι + 1
      · rw [Finset.sum_eq_single k]
        · intro j _ hjk
          rw [hPure j, evenHomog_apply_of_ne hjk]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · have h0 : MvPolynomial.esymm ι ℤ k = 0 := by
          rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by
            simpa only [Finset.card_univ] using (show Fintype.card ι < k by omega)),
            Finset.sum_empty]
        rw [h0, map_zero, DirectSum.zero_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [hPure j, evenHomog_apply_of_ne (by
          have := Finset.mem_range.mp hj; omega)]
    rw [hck_val, ← hPure k]
  rw [evenHomog_newtonPowerSum]
  have hcomp : MvPolynomial.aeval (fun k ↦ evenHomog k (chernClass f k)) (newtonPoly m) =
      MvPolynomial.aeval t
        (MvPolynomial.aeval (fun k ↦ MvPolynomial.esymm ι ℤ k) (newtonPoly m)) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2; funext k; exact hck k
  rw [hcomp, aeval_esymm_newtonPoly (by omega), MvPolynomial.psum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by simp [t]

/-- **Splitting Formula for `newtonPowerSum`**: over a compact base `B` with an
`OrthogonalSplitting S` of `f`, `evenHomog m (s_m(f)) = ∑ i, c₁(L_i)^m` (`1 ≤ m`)
(`\label{thm:sct-cbc-newton}`). -/
theorem evenHomog_newtonPowerSum_of_splitting {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r N : ℕ} {f : C(B, finiteGrassmannian ℂ r N)} (S : OrthogonalSplitting f)
    {m : ℕ} (hm : 1 ≤ m) :
    evenHomog m (newtonPowerSum f m) =
      ∑ i : Fin r, (evenHomog 1 (firstChernLine (S.line i))) ^ m :=
  evenHomog_newtonPowerSum_of_totalChernClass_prod f (fun i ↦ firstChernLine (S.line i))
    (totalChernClass_of_orthogonalSplitting S) hm

/-- **Additivity of `newtonPowerSum` under `blockSum`** for ALL spaces `B` (`1 ≤ m`)
(`\label{thm:sct-cbc-newton-props}`). -/
theorem newtonPowerSum_blockSum {B : Type} [TopologicalSpace B] {a b N M : ℕ}
    (f : C(B, finiteGrassmannian ℂ a N)) (g : C(B, finiteGrassmannian ℂ b M))
    {m : ℕ} (hm : 1 ≤ m) :
    newtonPowerSum ⟨fun x ↦ blockSum (f x) (g x),
        (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk g.continuous)⟩ m =
      newtonPowerSum f m + newtonPowerSum g m := by
  let G1 := finiteGrassmannian ℂ a N
  let G2 := finiteGrassmannian ℂ b M
  let bs : C(G1 × G2, finiteGrassmannian ℂ (a + b) (N + M)) :=
    ⟨fun p ↦ blockSum p.1 p.2, continuous_blockSum (𝕜 := ℂ)⟩
  suffices hUniv : newtonPowerSum bs m =
      newtonPowerSum (ContinuousMap.fst : C(G1 × G2, G1)) m +
      newtonPowerSum (ContinuousMap.snd : C(G1 × G2, G2)) m by
    let fg : C(B, G1 × G2) := ⟨fun x ↦ (f x, g x), f.continuous.prodMk g.continuous⟩
    have hEq : bs.comp fg = ⟨fun x ↦ blockSum (f x) (g x),
        (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk g.continuous)⟩ :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [← hEq, newtonPowerSum_comp, hUniv, map_add, ← newtonPowerSum_comp, ← newtonPowerSum_comp]
    rfl
  obtain ⟨Fl1, _, _, π₁, _, hInj1, ⟨S1⟩⟩ := exists_flagBundle_splitting a
    (ContinuousMap.fst : C(G1 × G2, G1))
  obtain ⟨Fl2, _, _, π₂, _, hInj2, ⟨S2⟩⟩ := exists_flagBundle_splitting b
    ((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁)
  let pFlag : C(Fl2, G1 × G2) := π₁.comp π₂
  have hInj : Function.Injective (TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)) := by
    have h : TopCat.ofHom pFlag = TopCat.ofHom π₂ ≫ TopCat.ofHom π₁ := rfl
    rw [h, TopCat.evenSingularCohomologyRingMap_comp]; exact hInj2.comp hInj1
  suffices hE : evenHomog m (newtonPowerSum bs m) =
      evenHomog m (newtonPowerSum (ContinuousMap.fst : C(G1 × G2, G1)) m +
        newtonPowerSum (ContinuousMap.snd : C(G1 × G2, G2)) m) by
    simpa only [evenHomog_apply_same] using
      congrArg (fun w : (TopCat.of (G1 × G2)).EvenSingularCohomologyRing ℤ ↦ w m) hE
  apply hInj
  have hPull (r' N' : ℕ) (h : C(G1 × G2, finiteGrassmannian ℂ r' N')) :
      TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)
          (evenHomog m (newtonPowerSum h m)) =
        evenHomog m (newtonPowerSum (h.comp pFlag) m) := by
    rw [evenSingularCohomologyRingMap_evenHomog, ← newtonPowerSum_comp]
  conv_rhs => rw [evenHomog_add, map_add]
  rw [hPull, hPull, hPull]
  let S1' := S1.pullback π₂
  have hFst : (ContinuousMap.fst : C(G1 × G2, G1)).comp pFlag =
      ((ContinuousMap.fst : C(G1 × G2, G1)).comp π₁).comp π₂ := rfl
  have hSnd : (ContinuousMap.snd : C(G1 × G2, G2)).comp pFlag =
      ((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁).comp π₂ := rfl
  have hBsEq : bs.comp pFlag =
      ⟨fun x ↦ blockSum (((ContinuousMap.fst : C(G1 × G2, G1)).comp pFlag) x)
        (((ContinuousMap.snd : C(G1 × G2, G2)).comp pFlag) x),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((ContinuousMap.fst : C(G1 × G2, G1)).comp pFlag).continuous.prodMk
          ((ContinuousMap.snd : C(G1 × G2, G2)).comp pFlag).continuous)⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  have hT : totalChernClass (bs.comp pFlag) =
      ∏ k : Fin (a + b), (1 + evenHomog 1
        (Fin.append (fun i ↦ firstChernLine (S1'.line i))
          (fun j ↦ firstChernLine (S2.line j)) k)) := by
    rw [hBsEq, totalChernClass_blockSum, hFst, hSnd, totalChernClass_of_orthogonalSplitting S1',
      totalChernClass_of_orthogonalSplitting S2, Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [evenHomog_newtonPowerSum_of_totalChernClass_prod (bs.comp pFlag) _ hT hm, Fin.sum_univ_add,
    hFst, hSnd, evenHomog_newtonPowerSum_of_splitting S1' hm,
    evenHomog_newtonPowerSum_of_splitting S2 hm]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Constant bundles have vanishing positive-degree `newtonPowerSum`
(`\label{thm:sct-cbc-newton-props}`). -/
theorem newtonPowerSum_const {B : Type} [TopologicalSpace B] {r N : ℕ}
    (V : finiteGrassmannian ℂ r N) {m : ℕ} (hm : 1 ≤ m) :
    newtonPowerSum (ContinuousMap.const B V) m = 0 := by
  have h0 : MvPolynomial.aeval (fun k ↦ evenHomog k (chernClass (ContinuousMap.const B V) k))
      (newtonPoly m) = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rw [newtonPoly_pos_eq (by omega), map_sub, map_mul, map_mul, map_pow, map_neg, map_one,
        map_natCast, MvPolynomial.aeval_X, map_sum]
      have hck : ∀ k, 1 ≤ k → chernClass (ContinuousMap.const B V) k = 0 := fun k hk ↦ by
        have hT := congrArg (fun w : (TopCat.of B).EvenSingularCohomologyRing ℤ ↦ w k)
          (totalChernClass_const (B := B) V)
        rw [totalChernClass_apply, TopCat.evenSingularCohomologyRing_one,
          DirectSum.of_eq_of_ne 0 k _ (by omega)] at hT
        exact hT
      rw [hck m hm, evenHomog_zero, mul_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
      rw [map_mul, ih (m - j) (by omega) (by omega), mul_zero]
  have h1 := evenHomog_newtonPowerSum (ContinuousMap.const B V) m
  rw [h0] at h1
  simpa only [evenHomog_apply_same, DirectSum.zero_apply] using
    congrArg (fun w : (TopCat.of B).EvenSingularCohomologyRing ℤ ↦ w m) h1

/-- **Orthogonal Complement Negation**: `s_m(Vᗮ) = - s_m(V)` (`1 ≤ m`)
(`\label{thm:sct-cbc-newton-props}`). -/
theorem newtonPowerSum_orthoComplement {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) {m : ℕ} (hm : 1 ≤ m) :
    newtonPowerSum ⟨fun x ↦ orthoComplement (f x),
        (continuous_orthoComplement r N).comp f.continuous⟩ m = -(newtonPowerSum f m) := by
  let g : C(B, finiteGrassmannian ℂ (N - r) N) :=
    ⟨fun x ↦ orthoComplement (f x), (continuous_orthoComplement r N).comp f.continuous⟩
  let fg : C(B, finiteGrassmannian ℂ (r + (N - r)) (N + N)) :=
    ⟨fun x ↦ blockSum (f x) (g x),
      (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk g.continuous)⟩
  have hSum : newtonPowerSum fg m = 0 := by
    have hT : totalChernClass fg = 1 := by
      rw [totalChernClass_blockSum f g, totalChernClass_mul_orthoComplement f]
    have hck : ∀ k, 1 ≤ k → chernClass fg k = 0 := fun k hk ↦ by
      have h := congrArg (fun w : (TopCat.of B).EvenSingularCohomologyRing ℤ ↦ w k) hT
      rw [totalChernClass_apply, TopCat.evenSingularCohomologyRing_one,
        DirectSum.of_eq_of_ne 0 k _ (by omega)] at h
      exact h
    have h0 : MvPolynomial.aeval (fun k ↦ evenHomog k (chernClass fg k)) (newtonPoly m) = 0 := by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rw [newtonPoly_pos_eq (by omega), map_sub, map_mul, map_mul, map_pow, map_neg, map_one,
          map_natCast, MvPolynomial.aeval_X, map_sum, hck m hm, evenHomog_zero, mul_zero,
          zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
        rw [map_mul, ih (m - j) (by omega) (by omega), mul_zero]
    have h1 := evenHomog_newtonPowerSum fg m
    rw [h0] at h1
    simpa only [evenHomog_apply_same, DirectSum.zero_apply] using
      congrArg (fun w : (TopCat.of B).EvenSingularCohomologyRing ℤ ↦ w m) h1
  rw [newtonPowerSum_blockSum f g hm] at hSum
  exact eq_neg_of_add_eq_zero_right hSum

/-- Stabilization invariance of `newtonPowerSum` under `buStep n` (`1 ≤ m`)
(`\label{thm:sct-cbc-newton-props}`). -/
theorem newtonPowerSum_buStep (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    newtonPowerSum ⟨buStep n, continuous_buStep n⟩ m =
      newtonPowerSum (ContinuousMap.id (buStage n)) m := by
  have _ := hm
  have hE : evenHomog m (newtonPowerSum ⟨buStep n, continuous_buStep n⟩ m) =
      evenHomog m (newtonPowerSum (ContinuousMap.id (buStage n)) m) := by
    rw [evenHomog_newtonPowerSum, evenHomog_newtonPowerSum]
    congr 2; funext k
    have hk := congrArg (fun w : (TopCat.of (buStage n)).EvenSingularCohomologyRing ℤ ↦ w k)
      (totalChernClass_buStep n)
    simpa only [totalChernClass_apply] using congrArg (evenHomog k) hk
  have h1 := congrArg (fun w : (TopCat.of (buStage n)).EvenSingularCohomologyRing ℤ ↦ w m) hE
  simpa only [evenHomog_apply_same] using h1

/-- **Tensor-Product Binomial Formula** for `newtonPowerSum` (`1 ≤ m`) for ALL spaces `B`
(`\label{thm:sct-cbc-newton-props}`). -/
theorem evenHomog_newtonPowerSum_tensorGrassmann {B : Type} [TopologicalSpace B] {a b N M : ℕ}
    (f : C(B, finiteGrassmannian ℂ a N)) (g : C(B, finiteGrassmannian ℂ b M))
    {m : ℕ} (hm : 1 ≤ m) :
    evenHomog m (newtonPowerSum ⟨fun x ↦ tensorGrassmann (f x) (g x),
        (continuous_tensorGrassmann a b N M).comp (f.continuous.prodMk g.continuous)⟩ m) =
      (b : ℤ) • evenHomog m (newtonPowerSum f m) +
      (a : ℤ) • evenHomog m (newtonPowerSum g m) +
      ∑ j ∈ Finset.Ioo 0 m, (m.choose j : ℤ) •
        (evenHomog j (newtonPowerSum f j) * evenHomog (m - j) (newtonPowerSum g (m - j))) := by
  let G1 := finiteGrassmannian ℂ a N
  let G2 := finiteGrassmannian ℂ b M
  let tg : C(G1 × G2, finiteGrassmannian ℂ (a * b) (N * M)) :=
    ⟨fun p ↦ tensorGrassmann p.1 p.2, continuous_tensorGrassmann a b N M⟩
  suffices hUniv : evenHomog m (newtonPowerSum tg m) =
      (b : ℤ) • evenHomog m (newtonPowerSum (ContinuousMap.fst : C(G1 × G2, G1)) m) +
      (a : ℤ) • evenHomog m (newtonPowerSum (ContinuousMap.snd : C(G1 × G2, G2)) m) +
      ∑ j ∈ Finset.Ioo 0 m, (m.choose j : ℤ) •
        (evenHomog j (newtonPowerSum (ContinuousMap.fst : C(G1 × G2, G1)) j) *
          evenHomog (m - j) (newtonPowerSum (ContinuousMap.snd : C(G1 × G2, G2)) (m - j))) by
    let fg : C(B, G1 × G2) := ⟨fun x ↦ (f x, g x), f.continuous.prodMk g.continuous⟩
    have hEq : tg.comp fg = ⟨fun x ↦ tensorGrassmann (f x) (g x),
        (continuous_tensorGrassmann a b N M).comp (f.continuous.prodMk g.continuous)⟩ :=
      ContinuousMap.ext fun _ ↦ rfl
    have hPull (r' N' : ℕ) (h : C(G1 × G2, finiteGrassmannian ℂ r' N')) (k : ℕ) :
        TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom fg)
            (evenHomog k (newtonPowerSum h k)) =
          evenHomog k (newtonPowerSum (h.comp fg) k) := by
      rw [evenSingularCohomologyRingMap_evenHomog, ← newtonPowerSum_comp]
    have hMap := congrArg (TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom fg)) hUniv
    simp only [map_add, map_zsmul, map_sum, map_mul, hPull, hEq] at hMap
    exact hMap
  obtain ⟨Fl1, _, _, π₁, _, hInj1, ⟨S1⟩⟩ := exists_flagBundle_splitting a
    (ContinuousMap.fst : C(G1 × G2, G1))
  obtain ⟨Fl2, _, _, π₂, _, hInj2, ⟨S2⟩⟩ := exists_flagBundle_splitting b
    ((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁)
  let pFlag : C(Fl2, G1 × G2) := π₁.comp π₂
  have hInj : Function.Injective (TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)) := by
    have h : TopCat.ofHom pFlag = TopCat.ofHom π₂ ≫ TopCat.ofHom π₁ := rfl
    rw [h, TopCat.evenSingularCohomologyRingMap_comp]; exact hInj2.comp hInj1
  apply hInj
  have hPull (r' N' : ℕ) (h : C(G1 × G2, finiteGrassmannian ℂ r' N')) (k : ℕ) :
      TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom pFlag)
          (evenHomog k (newtonPowerSum h k)) =
        evenHomog k (newtonPowerSum (h.comp pFlag) k) := by
    rw [evenSingularCohomologyRingMap_evenHomog, ← newtonPowerSum_comp]
  simp only [map_add, map_zsmul, map_sum, map_mul, hPull]
  let S1' := S1.pullback π₂
  have hFst : (ContinuousMap.fst : C(G1 × G2, G1)).comp pFlag =
      ((ContinuousMap.fst : C(G1 × G2, G1)).comp π₁).comp π₂ := rfl
  have hSnd : (ContinuousMap.snd : C(G1 × G2, G2)).comp pFlag =
      ((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁).comp π₂ := rfl
  let x : Fin a → (TopCat.of Fl2).EvenSingularCohomologyRing ℤ :=
    fun i ↦ evenHomog 1 (firstChernLine (S1'.line i))
  let y : Fin b → (TopCat.of Fl2).EvenSingularCohomologyRing ℤ :=
    fun j ↦ evenHomog 1 (firstChernLine (S2.line j))
  have hTgEq : tg.comp pFlag = ⟨fun p ↦ tensorGrassmann
      ((((ContinuousMap.fst : C(G1 × G2, G1)).comp π₁).comp π₂) p)
      ((((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁).comp π₂) p),
      (continuous_tensorGrassmann a b N M).comp
        ((((ContinuousMap.fst : C(G1 × G2, G1)).comp π₁).comp π₂).continuous.prodMk
          (((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁).comp π₂).continuous)⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  have hTot : totalChernClass (tg.comp pFlag) =
      ∏ p : Fin a × Fin b, (1 + evenHomog 1
        (firstChernLine (S1'.line p.1) + firstChernLine (S2.line p.2))) := by
    rw [hTgEq, totalChernClass_tensorGrassmann_of_splitting S1' S2]
    refine Finset.prod_congr rfl fun p _ ↦ by simp [add_assoc]
  have hLHS := evenHomog_newtonPowerSum_of_totalChernClass_prod (tg.comp pFlag) _ hTot hm
  rw [hLHS, hFst, hSnd, evenHomog_newtonPowerSum_of_splitting S1' hm,
    evenHomog_newtonPowerSum_of_splitting S2 hm]
  have hIoo : ∑ j ∈ Finset.Ioo 0 m, (m.choose j : ℤ) •
      (evenHomog j (newtonPowerSum (((ContinuousMap.fst : C(G1 × G2, G1)).comp π₁).comp π₂) j) *
        evenHomog (m - j) (newtonPowerSum
          (((ContinuousMap.snd : C(G1 × G2, G2)).comp π₁).comp π₂) (m - j))) =
      ∑ j ∈ Finset.Ioo 0 m, (m.choose j : ℤ) •
        ((∑ i : Fin a, x i ^ j) * (∑ l : Fin b, y l ^ (m - j))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have ⟨hj0, hjm⟩ := Finset.mem_Ioo.mp hj
    rw [evenHomog_newtonPowerSum_of_splitting S1' (by omega),
      evenHomog_newtonPowerSum_of_splitting S2 (by omega)]
  rw [hIoo]
  have hSumXY : ∑ p : Fin a × Fin b,
        (evenHomog 1 (firstChernLine (S1'.line p.1) + firstChernLine (S2.line p.2))) ^ m =
      ∑ i : Fin a, ∑ l : Fin b, (x i + y l) ^ m := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp [x, y]
  rw [hSumXY]
  have hBinom : ∑ i : Fin a, ∑ l : Fin b, (x i + y l) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) •
        ((∑ i : Fin a, x i ^ j) * (∑ l : Fin b, y l ^ (m - j))) := by
    simp_rw [add_pow]
    rw [Finset.sum_comm]
    have hSwap : ∀ l : Fin b, ∑ i : Fin a, ∑ j ∈ Finset.range (m + 1),
          x i ^ j * y l ^ (m - j) * (m.choose j : _) =
        ∑ j ∈ Finset.range (m + 1),
          (∑ i : Fin a, x i ^ j) * y l ^ (m - j) * (m.choose j : _) := fun l ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_mul]
    simp_rw [hSwap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_comm, zsmul_eq_mul, Int.cast_natCast]
  rw [hBinom, Finset.sum_range_succ]
  have hm1 : m = (m - 1) + 1 := by omega
  have hMid : ∑ k ∈ Finset.range (m - 1), (m.choose (k + 1) : ℤ) •
        ((∑ i : Fin a, x i ^ (k + 1)) * (∑ l : Fin b, y l ^ (m - (k + 1)))) =
      ∑ j ∈ Finset.Ioo 0 m, (m.choose j : ℤ) •
        ((∑ i : Fin a, x i ^ j) * (∑ l : Fin b, y l ^ (m - j))) := by
    have hIooEq : Finset.Ioo 0 m = (Finset.range (m - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext j; simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h0, hlt⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, hkj⟩ ↦ by omega⟩
    rw [hIooEq, Finset.sum_map]; rfl
  conv_lhs => rw [hm1, Finset.sum_range_succ', ← hm1]
  rw [hMid]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
    zsmul_eq_mul, Int.cast_natCast]
  ring

end UniversalChernAndNewton

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `ComplexBuCohom`:
1. `H^{2j}(complexBU; ℤ)` has exact partition ranks `p(0)=1, p(1)=1, p(2)=2, p(3)=3`;
2. `H^1(complexBU; ℤ) = 0` and `H^3(complexBU; ℤ) = 0` (odd vanishing sharpness);
3. `newtonPoly 1 = X 1` and `newtonPoly 2 = X 1 ^ 2 - 2 * X 2` (`\label{prop:sct-cbc-ground}`). -/
theorem ground_and_sharpness_complexBuCohom :
    finrank ℤ (complexBU.singularCohomology mZ ℤ mZ 0) = 1 ∧
      finrank ℤ (complexBU.singularCohomology mZ ℤ mZ 2) = 1 ∧
      finrank ℤ (complexBU.singularCohomology mZ ℤ mZ 4) = 2 ∧
      finrank ℤ (complexBU.singularCohomology mZ ℤ mZ 6) = 3 ∧
      IsZero (complexBU.singularCohomology mZ ℤ mZ 1) ∧
      IsZero (complexBU.singularCohomology mZ ℤ mZ 3) ∧
      newtonPoly 1 = MvPolynomial.X 1 ∧
      newtonPoly 2 = MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 2 := by
  have h0 : finrank ℤ (complexBU.singularCohomology mZ ℤ mZ 0) = Fintype.card (Nat.Partition 0) :=
    finrank_singularCohomology_complexBU ℤ 0
  have h1 : finrank ℤ (complexBU.singularCohomology mZ ℤ mZ 2) = Fintype.card (Nat.Partition 1) :=
    finrank_singularCohomology_complexBU ℤ 1
  have h2 : finrank ℤ (complexBU.singularCohomology mZ ℤ mZ 4) = Fintype.card (Nat.Partition 2) :=
    finrank_singularCohomology_complexBU ℤ 2
  have h3 : finrank ℤ (complexBU.singularCohomology mZ ℤ mZ 6) = Fintype.card (Nat.Partition 3) :=
    finrank_singularCohomology_complexBU ℤ 3
  have hc2 : Fintype.card (Nat.Partition 2) = 2 := by
    let p2 : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
    let p11 : Nat.Partition 2 := ⟨{1, 1}, by simp, by simp⟩
    have hne : p2 ≠ p11 := fun h ↦ by
      have := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h; simp [p2, p11] at this
    have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {p2, p11} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h2m : 2 ∈ p.parts
      · left; apply Nat.Partition.ext
        have hsub : p.parts.erase 2 = 0 := by
          by_contra hne'
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne'
          have ha_pos : 0 < a := p.parts_pos (Multiset.mem_of_mem_erase ha)
          have hsum := congrArg Multiset.sum (Multiset.cons_erase h2m)
          rw [p.parts_sum, Multiset.sum_cons] at hsum
          have : a ≤ (p.parts.erase 2).sum := Multiset.le_sum_of_mem ha
          omega
        simpa [p2, hsub] using (Multiset.cons_erase h2m).symm
      · right; apply Nat.Partition.ext
        have hmem1 : ∀ a ∈ p.parts, a = 1 := fun a ha ↦ by
          have ha_pos := p.parts_pos ha
          have ha_le : a ≤ 2 := p.parts_sum ▸ Multiset.le_sum_of_mem ha
          have ha_ne : a ≠ 2 := fun h ↦ h2m (h ▸ ha)
          omega
        have hcard : p.parts.card = 2 := by
          have hsum := p.parts_sum
          rw [Multiset.eq_replicate_of_mem hmem1, Multiset.sum_replicate, smul_eq_mul, mul_one]
            at hsum
          exact hsum
        rw [Multiset.eq_replicate_of_mem hmem1, hcard]; rfl
    rw [Fintype.card, huniv, Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have hc3 : Fintype.card (Nat.Partition 3) = 3 := by
    let p3 : Nat.Partition 3 := ⟨{3}, by simp, by simp⟩
    let p21 : Nat.Partition 3 := ⟨{2, 1}, by simp, by simp⟩
    let p111 : Nat.Partition 3 := ⟨{1, 1, 1}, by simp, by simp⟩
    have h12 : p3 ≠ p21 := fun h ↦ by
      have := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h; simp [p3, p21] at this
    have h13 : p3 ≠ p111 := fun h ↦ by
      have := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h; simp [p3, p111] at this
    have h23 : p21 ≠ p111 := fun h ↦ by
      have := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h; simp [p21, p111] at this
    have huniv : (Finset.univ : Finset (Nat.Partition 3)) = {p3, p21, p111} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h3m : 3 ∈ p.parts
      · left; apply Nat.Partition.ext
        have hsub : p.parts.erase 3 = 0 := by
          by_contra hne'
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne'
          have ha_pos := p.parts_pos (Multiset.mem_of_mem_erase ha)
          have hsum := congrArg Multiset.sum (Multiset.cons_erase h3m)
          rw [p.parts_sum, Multiset.sum_cons] at hsum
          have : a ≤ (p.parts.erase 3).sum := Multiset.le_sum_of_mem ha
          omega
        simpa [p3, hsub] using (Multiset.cons_erase h3m).symm
      · by_cases h2m : 2 ∈ p.parts
        · right; left; apply Nat.Partition.ext
          have hsum := congrArg Multiset.sum (Multiset.cons_erase h2m)
          rw [p.parts_sum, Multiset.sum_cons] at hsum
          have hrem1 : (p.parts.erase 2).sum = 1 := by omega
          have hmem : ∀ a ∈ p.parts.erase 2, a = 1 := fun a ha ↦ by
            have := p.parts_pos (Multiset.mem_of_mem_erase ha)
            have := hrem1 ▸ Multiset.le_sum_of_mem ha
            omega
          have hcard : (p.parts.erase 2).card = 1 := by
            rw [Multiset.eq_replicate_of_mem hmem, Multiset.sum_replicate, smul_eq_mul, mul_one]
              at hrem1
            exact hrem1
          have herase : p.parts.erase 2 = {1} := by
            rw [Multiset.eq_replicate_of_mem hmem, hcard]; rfl
          simpa [p21, herase] using (Multiset.cons_erase h2m).symm
        · right; right; apply Nat.Partition.ext
          have hmem1 : ∀ a ∈ p.parts, a = 1 := fun a ha ↦ by
            have ha_pos := p.parts_pos ha
            have ha_le : a ≤ 3 := p.parts_sum ▸ Multiset.le_sum_of_mem ha
            have ha_ne3 : a ≠ 3 := fun h ↦ h3m (h ▸ ha)
            have ha_ne2 : a ≠ 2 := fun h ↦ h2m (h ▸ ha)
            omega
          have hcard : p.parts.card = 3 := by
            have hsum := p.parts_sum
            rw [Multiset.eq_replicate_of_mem hmem1, Multiset.sum_replicate, smul_eq_mul, mul_one]
              at hsum
            exact hsum
          rw [Multiset.eq_replicate_of_mem hmem1, hcard]; rfl
    rw [Fintype.card, huniv, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hn1 : newtonPoly 1 = MvPolynomial.X 1 := by
    rw [newtonPoly_pos_eq (by omega)]
    have hIoo : Finset.Ioo 0 1 = ∅ := by decide
    rw [hIoo, Finset.sum_empty]; simp
  have hn2 : newtonPoly 2 = MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 2 := by
    rw [newtonPoly_pos_eq (by omega)]
    have hIoo : Finset.Ioo 0 2 = {1} := by decide
    rw [hIoo, Finset.sum_singleton, show 2 - 1 = 1 by omega, hn1]
    ring
  refine ⟨by simpa using h0, by simpa using h1, h2.trans hc2, h3.trans hc3,
    isZero_singularCohomology_complexBU_of_odd mZ ⟨0, rfl⟩,
    isZero_singularCohomology_complexBU_of_odd mZ ⟨1, rfl⟩, hn1, hn2⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
