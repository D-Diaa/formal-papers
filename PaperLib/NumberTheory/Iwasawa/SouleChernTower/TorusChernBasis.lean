/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSingBasis

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicChernGysin
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSingBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Exact Whitney-Sum Chern Formula on Diagonal Tori and `unitaryDiagTorusLift`

Computes the exact pullback of universal `BU` Chern classes along the diagonal unitary torus
representation `unitaryDiagTorus χ N : (Fin N → C) →* U(N)` (and in particular along the
Green–Brauer diagonal torus lift `unitaryDiagTorusLift Fq N`):

1. `brauerCircleChar Fq : Fqˣ ↪ Circle` and `unitaryDiagTorus_brauerCircleChar`: faithful
   circle-valued Brauer character recovering `unitaryDiagTorusLift Fq N`.
2. `singularCohomologyMap_unitaryDiagTorus_buChernClass`: exact integral pullback of
   `buChernClass k` equals the degree-`k` component of
   `∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i))`.
3. `singularCohomologyIntToRing_unitaryDiagTorus_buChernClass` and
   `prod_one_add_torusSingEvenT_apply`: exact mod-`R` elementary-symmetric expansion.
4. `not_two_smul_unitaryDiagTorus_two_buChernClass_two`: for every finite cyclic `C` of even
   order with faithful `χ`, the integral pullback of `c₂` to `B(Fin 2 → C)` is not divisible by `2`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Module MonoidalCategory
open Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicChernGysin
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSingBasis
open scoped BigOperators DirectSum

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusChernBasis

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Faithful Brauer Circle Character and Diagonal Unitary Torus Splitting -/

section DiagonalTorusChern

/-- Faithful circle-valued Brauer character `Fqˣ ↪ Circle` attached to `brauerLiftHom Fq`
(`\label{def:sct-tcb-brauer-circle}`). -/
def brauerCircleChar (Fq : Type*) [Field Fq] [Finite Fq] : Fqˣ →* Circle where
  toFun u :=
    ⟨(brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom u) : ℂ),
      mem_sphere_zero_iff_norm.mpr (norm_brauerLiftHom Fq _)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [map_mul, Units.val_mul]; rfl)

/-- `brauerCircleChar Fq` is injective (`\label{thm:sct-tcb-brauer-circle}`). -/
theorem injective_brauerCircleChar (Fq : Type*) [Field Fq] [Finite Fq] :
    Function.Injective (brauerCircleChar Fq) := by
  intro a b hab
  have hval :
      (brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom a) : ℂ) =
      (brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom b) : ℂ) :=
    congrArg Subtype.val hab
  have hu := brauerLiftHom_injective Fq (Units.ext hval)
  exact Units.ext ((algebraMap Fq (AlgebraicClosure Fq)).injective (congrArg Units.val hu))

/-- Diagonal unitary representation `(Fin N → C) →* U(N)` attached to any `χ : C →* Circle`
(`\label{def:sct-tcb-diag-torus}`). -/
def unitaryDiagTorus {C : Type*} [Group C] (χ : C →* Circle) (N : ℕ) :
    (Fin N → C) →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun u := ⟨Matrix.diagonal fun i ↦ (χ (u i) : ℂ), by
    rw [Matrix.diagonal_mem_unitary]
    refine Pi.mem_unitary_iff.mpr fun i ↦ ?_
    rw [Unitary.mem_iff, Complex.star_def, Complex.conj_mul', Complex.mul_conj', Circle.norm_coe]
    simp⟩
  map_one' := Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [hij]
  map_mul' u v := Subtype.ext <| by simp [Matrix.diagonal_mul_diagonal]

theorem unitaryDiagTorus_brauerCircleChar (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) :
    unitaryDiagTorus (brauerCircleChar Fq) N = unitaryDiagTorusLift Fq N := by
  ext u i j
  simp only [unitaryDiagTorus, unitaryDiagTorusLift_apply, brauerCircleChar, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rfl

private def initTorusHom (C : Type*) [Group C] (N : ℕ) :
    (Fin (N + 1) → C) →* (Fin N → C) where
  toFun u i := u i.castSucc
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma unitaryDiagTorus_succ {C : Type*} [Group C] (χ : C →* Circle) (N : ℕ) :
    unitaryDiagTorus χ (N + 1) =
      unitaryDirectSum ((unitaryDiagTorus χ N).comp (initTorusHom C N))
        ((CyclicChernGysin.unitaryOneDim χ).comp (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N))) := by
  apply MonoidHom.ext; intro u; apply Subtype.ext; ext i j
  change Matrix.diagonal (fun k ↦ (χ (u k) : ℂ)) i j =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.diagonal fun k : Fin N ↦ (χ (u k.castSucc) : ℂ)) 0 0
        (Matrix.diagonal fun _ : Fin 1 ↦ (χ (u (Fin.last N)) : ℂ))) i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hlast : finSumFinEquiv.symm (Fin.last N) = Sum.inr (0 : Fin 1) := by
    rw [Equiv.symm_apply_eq]; apply Fin.ext; simp [finSumFinEquiv]
  have hcast (k : Fin N) : finSumFinEquiv.symm k.castSucc = Sum.inl k := by
    rw [Equiv.symm_apply_eq]; apply Fin.ext; simp [finSumFinEquiv]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [hlast]
  · simp [hlast, hcast, (Fin.castSucc_ne_last j').symm]
  · simp [hlast, hcast, Fin.castSucc_ne_last i']
  · by_cases hij : i' = j'
    · subst hij; simp [hcast]
    · have hne : i'.castSucc ≠ j'.castSucc := fun h ↦ hij (Fin.castSucc_injective N h)
      simp [hcast, hij, hne]

private lemma totalChernClass_eq_of_grassmannHomotopic {B : Type} [TopologicalSpace B]
    {r₁ N₁ r₂ N₂ : ℕ} (h1 : r₁ ≤ N₁) (h2 : r₂ ≤ N₂)
    {f : C(B, finiteGrassmannian ℂ r₁ N₁)} {g : C(B, finiteGrassmannian ℂ r₂ N₂)}
    (h : GrassmannHomotopic f g) :
    totalChernClass f = totalChernClass g := by
  have hH := homotopic_grassmannToComplexBU_of_grassmannHomotopic h1 h2 h
  ext k
  rw [totalChernClass_apply, totalChernClass_apply,
    ← singularCohomologyMap_comp_grassmannToComplexBU_buChernClass h1 f k,
    ← singularCohomologyMap_comp_grassmannToComplexBU_buChernClass h2 g k]
  exact ConcreteCategory.congr_hom
    (TopCat.Homotopy.congr_singularCohomologyMap
      (f := TopCat.ofHom ((grassmannToComplexBU h1).comp f))
      (g := TopCat.ofHom ((grassmannToComplexBU h2).comp g)) hH.some mZ ℤ mZ (2 * k))
    (buChernClass k)

private lemma totalChernClass_rankOne {B : Type} [TopologicalSpace B] {N : ℕ}
    (f : C(B, finiteGrassmannian ℂ 1 N)) :
    totalChernClass f = 1 + evenHomog 1 (firstChernLine f) := by
  ext k
  rw [totalChernClass_apply, DirectSum.add_apply, TopCat.evenSingularCohomologyRing_one]
  cases k with
  | zero =>
    rw [chernClass_zero, DirectSum.of_eq_same, evenHomog_apply_of_ne (by omega),
      add_zero]
  | succ k =>
    cases k with
    | zero =>
      change chernClass f 1 =
        (DirectSum.of ((TopCat.of B).EvenSingularCohomologyGrade ℤ) 0
          ((TopCat.of B).singularCohomologyOne ℤ)) 1 + evenHomog 1 (firstChernLine f) 1
      rw [chernClass_one_eq_firstChernLine, DirectSum.of_eq_of_ne 0 1 _ (by omega), zero_add,
        evenHomog_apply_same]
    | succ k =>
      rw [chernClass_of_gt f (by omega), DirectSum.of_eq_of_ne 0 (k + 2) _ (by omega),
        evenHomog_apply_of_ne (by omega), add_zero]

private lemma totalChernClass_unitaryStageGrassmann_diag {C : Type} [Group C] (χ : C →* Circle)
    {M : ℕ} (hM : 1 ≤ M) :
    ∀ N : ℕ,
      totalChernClass (unitaryStageGrassmann (unitaryDiagTorus χ N) hM) =
        TopCat.evenSingularCohomologyRingMap ℤ
          (TopCat.ofHom (classifyingStageIncl (Fin N → C) M))
          (∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i)))
  | 0 => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, map_one]
    have hconst : unitaryStageGrassmann (unitaryDiagTorus χ 0) hM =
        ContinuousMap.const _ (default : finiteGrassmannian ℂ 0 (M * 0)) :=
      ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hconst, totalChernClass_const]
  | N + 1 => by
    have hEq := unitaryDiagTorus_succ χ N
    have hGH : GrassmannHomotopic (unitaryStageGrassmann (unitaryDiagTorus χ (N + 1)) hM)
        ⟨fun b ↦ finiteGrassmannian.blockSum
            (unitaryStageGrassmann ((unitaryDiagTorus χ N).comp (initTorusHom C N)) hM b)
            (unitaryStageGrassmann
              ((CyclicChernGysin.unitaryOneDim χ).comp (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)))
              hM b),
          (continuous_blockSum (𝕜 := ℂ)).comp
            ((unitaryStageGrassmann _ hM).continuous.prodMk
              (unitaryStageGrassmann _ hM).continuous)⟩ := by
      rw [hEq]; exact (grassmannHomotopic_unitaryDirectSum _ _ hM).symm
    have h1 : totalChernClass (unitaryStageGrassmann (unitaryDiagTorus χ (N + 1)) hM) =
        totalChernClass (unitaryStageGrassmann ((unitaryDiagTorus χ N).comp (initTorusHom C N))
          hM) *
        totalChernClass (unitaryStageGrassmann
          ((CyclicChernGysin.unitaryOneDim χ).comp (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)))
          hM) :=
      (totalChernClass_eq_of_grassmannHomotopic (Nat.le_mul_of_pos_left (N + 1) hM)
        (by have := Nat.le_mul_of_pos_left N hM; have := Nat.le_mul_of_pos_left 1 hM; omega)
        hGH).trans (totalChernClass_blockSum _ _)
    rw [h1, ← unitaryStageGrassmann_comp_map, ← unitaryStageGrassmann_comp_map,
      totalChernClass_comp, totalChernClass_comp,
      totalChernClass_unitaryStageGrassmann_diag χ hM N, totalChernClass_rankOne,
      ← classifyingStageIncl_cyclicLineChern χ hM]
    have hsq1 : TopCat.ofHom (classifyingStageMap (initTorusHom C N) M) ≫
        TopCat.ofHom (classifyingStageIncl (Fin N → C) M) =
      TopCat.ofHom (classifyingStageIncl (Fin (N + 1) → C) M) ≫
        TopCat.ofHom (initTorusHom C N).classifyingSpaceMap :=
      TopCat.ext fun b ↦ congrFun (congrArg DFunLike.coe
        (classifyingStageIncl_comp_map (initTorusHom C N) M)) b
    have hsq2 : TopCat.ofHom (classifyingStageMap (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)) M) ≫
        TopCat.ofHom (classifyingStageIncl C M) =
      TopCat.ofHom (classifyingStageIncl (Fin (N + 1) → C) M) ≫
        TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)).classifyingSpaceMap :=
      TopCat.ext fun b ↦ congrFun (congrArg DFunLike.coe
        (classifyingStageIncl_comp_map (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)) M)) b
    rw [← AlgHom.comp_apply, ← TopCat.evenSingularCohomologyRingMap_comp, hsq1,
      TopCat.evenSingularCohomologyRingMap_comp, AlgHom.comp_apply]
    have hlast : TopCat.evenSingularCohomologyRingMap ℤ
        (TopCat.ofHom (classifyingStageMap (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)) M))
        (1 + evenHomog 1 (TopCat.singularCohomologyMap (TopCat.ofHom (classifyingStageIncl C M))
          2 (cyclicLineChern χ))) =
      TopCat.evenSingularCohomologyRingMap ℤ
        (TopCat.ofHom (classifyingStageIncl (Fin (N + 1) → C) M))
        (1 + evenHomog 1 (torusSingTInt χ (N + 1) (Fin.last N))) := by
      simp only [map_add, map_one, evenSingularCohomologyRingMap_evenHomog]
      congr 2
      rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, torusSingTInt_eq_pullback,
        ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, hsq2]
    rw [hlast, ← map_mul, Fin.prod_univ_castSucc]
    congr 1; rw [map_prod]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_add, map_one, evenSingularCohomologyRingMap_evenHomog]
    congr 2
    rw [torusSingTInt_eq_pullback, torusSingTInt_eq_pullback, ← ModuleCat.comp_apply,
      ← TopCat.singularCohomologyMap_comp]
    have hcoord : TopCat.ofHom (initTorusHom C N).classifyingSpaceMap ≫
        TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap =
      TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i.castSucc).classifyingSpaceMap := by
      apply TopCat.ext; intro x
      change (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap
        ((initTorusHom C N).classifyingSpaceMap x) = _
      rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]; rfl
    rw [hcoord]

/-! ### 2. Exact Integral and Ring-Coefficient Torus Chern Formulas -/

/-- **Exact Integral Torus Chern Class Formula**: pulling back `buChernClass k` along
`classifyingMapOfUnitary (unitaryDiagTorus χ N)` yields the degree-`k` component of
`∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i))` (`\label{thm:sct-tcb-chern}`). -/
theorem singularCohomologyMap_unitaryDiagTorus_buChernClass {C : Type} [Group C] (χ : C →* Circle)
    (N k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N))) (2 * k) (buChernClass k) =
      (∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i))) k := by
  let M : ℕ := 2 * k + 2
  have hM : 1 ≤ M := by omega
  have hInj := (bijective_singularCohomologyMap_classifyingStageIncl (Fin N → C) ℤ ℤ
    (M := M) (q := 2 * k) (by omega)).1
  apply hInj
  have hL : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (classifyingStageIncl (Fin N → C) M)) (2 * k)
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N))) (2 * k) (buChernClass k)) =
      chernClass (unitaryStageGrassmann (unitaryDiagTorus χ N) hM) k := by
    change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl (Fin N → C) M)) (2 * k)
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N))) (2 * k) (buChernClass k)) =
      _
    rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
    have hfac : TopCat.ofHom (classifyingStageIncl (Fin N → C) M) ≫
        TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N)) =
        TopCat.ofHom ((grassmannToComplexBU (Nat.le_mul_of_pos_left N hM)).comp
          (unitaryStageGrassmann (unitaryDiagTorus χ N) hM)) :=
      TopCat.ext fun b ↦ (congrFun (congrArg DFunLike.coe
        (grassmannToComplexBU_comp_unitaryStageGrassmann (unitaryDiagTorus χ N) hM)) b).symm
    rw [hfac, singularCohomologyMap_comp_grassmannToComplexBU_buChernClass]
  rw [hL, ← totalChernClass_apply, totalChernClass_unitaryStageGrassmann_diag χ hM N]
  have hApply : ∀ (x : (TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyRing ℤ),
      TopCat.evenSingularCohomologyRingMap ℤ
          (TopCat.ofHom (classifyingStageIncl (Fin N → C) M)) x k =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom (classifyingStageIncl (Fin N → C) M)) (2 * k) (x k) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m a =>
      rw [TopCat.evenSingularCohomologyRingMap_of]
      by_cases hmk : m = k
      · subst hmk; simp
      · rw [DirectSum.of_eq_of_ne m k _ (Ne.symm hmk), DirectSum.of_eq_of_ne m k _ (Ne.symm hmk),
          map_zero]
    | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]
  exact hApply _

/-- **Exact Ring-Coefficient Torus Chern Formula**: reducing the pullback of `buChernClass k`
along `classifyingMapOfUnitary (unitaryDiagTorus χ N)` to any commutative ring `R` yields the
degree-`k` component of `∏ i : Fin N, (1 + torusSingEvenT χ R N i)` in
`EvenSingularCohomologyRing R` (`\label{thm:sct-tcb-chern-ring}`). -/
theorem singularCohomologyIntToRing_unitaryDiagTorus_buChernClass {C : Type} [Group C]
    (χ : C →* Circle) (R : Type) [CommRing R] (N k : ℕ) :
    singularCohomologyIntToRing (TopCat.of (classifyingSpace (Fin N → C))) R (2 * k)
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N))) (2 * k)
          (buChernClass k)) =
      (∏ i : Fin N, (1 + torusSingEvenT χ R N i)) k := by
  rw [singularCohomologyMap_unitaryDiagTorus_buChernClass,
    ← evenSingularCohomologyRingIntToRing_apply]
  have hprod : evenSingularCohomologyRingIntToRing (TopCat.of (classifyingSpace (Fin N → C))) R
      (∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i))) =
      ∏ i : Fin N, (1 + torusSingEvenT χ R N i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_add, map_one]
    change 1 + evenSingularCohomologyRingIntToRing _ R (DirectSum.of _ 1 _) = _
    rw [evenSingularCohomologyRingIntToRing_of, singularCohomologyIntToRing_torusSingTInt]
    rfl
  exact congrArg (fun w ↦ w k) hprod

/-- Elementary-symmetric sum expansion of `∏ i : Fin N, (1 + torusSingEvenT χ R N i)` in degree `k`
(`\label{thm:sct-tcb-chern-esymm}`). -/
theorem prod_one_add_torusSingEvenT_apply {C : Type} [Group C] (χ : C →* Circle)
    (R : Type) [CommRing R] (N k : ℕ) :
    (∏ i : Fin N, (1 + torusSingEvenT χ R N i)) k =
      ∑ S ∈ Finset.univ.powersetCard k, (∏ i ∈ S, torusSingEvenT χ R N i) k := by
  have hprod : ∏ i : Fin N, (1 + torusSingEvenT χ R N i) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, ∏ i ∈ S, torusSingEvenT χ R N i := by
    simpa only [add_comm] using Finset.prod_add_one (s := (Finset.univ : Finset (Fin N)))
      (f := fun i ↦ torusSingEvenT χ R N i)
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
      (v : (TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R n₁),
      ∃ w : (TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R n₂,
        DirectSum.of ((TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R)
          n₁ v =
        DirectSum.of ((TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R)
          n₂ w := by
    rintro _ _ rfl v; exact ⟨v, rfl⟩
  have hdeg : ∀ (S : Finset (Fin N)),
      ∃ a : (TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R S.card,
        ∏ i ∈ S, torusSingEvenT χ R N i =
          DirectSum.of ((TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R)
            S.card a := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨(TopCat.of (classifyingSpace (Fin N → C))).singularCohomologyOne R, rfl⟩
    | insert a S ha ih =>
      obtain ⟨b, hb⟩ := ih
      rw [Finset.prod_insert ha, hb, torusSingEvenT_eq_of,
        TopCat.evenSingularCohomologyRing_of_mul_of]
      have hc : 1 + S.card = (insert a S).card := by rw [Finset.card_insert_of_notMem ha]; omega
      exact hcast hc _
  rw [hprod]
  have hsum_app : ∀ (T : Finset (Finset (Fin N)))
      (f : Finset (Fin N) →
        (TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyRing R),
      (∑ S ∈ T, f S) k = ∑ S ∈ T, f S k := fun T f ↦
    map_sum (DirectSum.component R ℕ _ k) f T
  have hsub : (Finset.univ : Finset (Fin N)).powersetCard k ⊆
      (Finset.univ : Finset (Fin N)).powerset := fun S hS ↦
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
  rw [hsum_app, ← Finset.sum_subset hsub]
  intro S hS hnot
  rw [Finset.mem_powersetCard] at hnot
  have hne : S.card ≠ k := fun hc ↦ hnot ⟨Finset.mem_powerset.mp hS, hc⟩
  obtain ⟨a, ha⟩ := hdeg S
  rw [ha, DirectSum.of_eq_of_ne S.card k a (Ne.symm hne)]

/-- Exact degree-`4` rank-`2` torus Chern class formula: `c₂` pulls back to `t₀ ⌣ t₁`
(`\label{thm:sct-tcb-c2}`). -/
theorem singularCohomologyMap_unitaryDiagTorus_two_buChernClass_two {C : Type} [Group C]
    (χ : C →* Circle) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ 2))) 4 (buChernClass 2) =
      (TopCat.of (classifyingSpace (Fin 2 → C))).singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom
        2 2 4 rfl (torusSingTInt χ 2 0) (torusSingTInt χ 2 1) := by
  have h := singularCohomologyMap_unitaryDiagTorus_buChernClass χ 2 2
  rw [Fin.prod_univ_two, one_add_mul, mul_one_add] at h
  simp only [DirectSum.add_apply, ← evenHomog_zero_one, evenHomog_mul] at h
  rw [evenHomog_apply_of_ne (by omega), evenHomog_apply_of_ne (by omega),
    evenHomog_apply_of_ne (by omega), evenHomog_apply_same, zero_add, zero_add, zero_add] at h
  exact h

/-- For any finite cyclic group `C` of even order with faithful `χ : C ↪ Circle`, the integral
class `c₂(unitaryDiagTorus χ 2)` is NOT divisible by `2` in `H⁴(B(Fin 2 → C); ℤ)`
(`\label{thm:sct-tcb-c2-nondiv}`). -/
theorem not_two_smul_unitaryDiagTorus_two_buChernClass_two {C : Type} [CommGroup C] [Finite C]
    [IsCyclic C] (χ : C →* Circle) (hχ : Function.Injective χ) (h2 : 2 ∣ Nat.card C) :
    ∀ x : (TopCat.of (classifyingSpace (Fin 2 → C))).singularCohomology mZ ℤ mZ 4,
      (2 : ℤ) • x ≠
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ 2))) 4 (buChernClass 2) := by
  intro x hx
  have hred := congrArg
    (singularCohomologyIntToRing (TopCat.of (classifyingSpace (Fin 2 → C))) (ZMod 2) 4) hx
  rw [map_zsmul, singularCohomologyIntToRing_unitaryDiagTorus_buChernClass χ (ZMod 2) 2 2] at hred
  have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
  have hzero : (2 : ℤ) • singularCohomologyIntToRing
      (TopCat.of (classifyingSpace (Fin 2 → C))) (ZMod 2) 4 x = 0 := by
    rw [← Int.cast_smul_eq_zsmul (ZMod 2), h2z, zero_smul]
  rw [hzero] at hred
  obtain ⟨u, hu⟩ := exists_cyclicSingOne_ne_zero (C := C) (ℓ := 2) h2
  let α : DegTuple 2 4 := ⟨![2, 2], by simp [Fin.sum_univ_two]⟩
  have hmon : (∏ i : Fin 2, (1 + torusSingEvenT χ (ZMod 2) 2 i)) 2 =
      torusSingMonomial χ (ZMod 2) u α := by
    rw [Fin.prod_univ_two, one_add_mul, mul_one_add]
    simp only [DirectSum.add_apply, TopCat.evenSingularCohomologyRing_one, torusSingEvenT_eq_of,
      TopCat.evenSingularCohomologyRing_of_mul_of]
    rw [DirectSum.of_eq_of_ne 0 2 _ (by omega), DirectSum.of_eq_of_ne 1 2 _ (by omega),
      DirectSum.of_eq_of_ne 1 2 _ (by omega), DirectSum.of_eq_same, zero_add, zero_add, zero_add]
    have hring : torusSingRingMonomial χ (ZMod 2) u 2 α.1 =
        DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace (Fin 2 → C))).singularCohomology
          (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) m : Type)) 4
          ((TopCat.of (classifyingSpace (Fin 2 → C))).singularCup (ZMod 2)
            (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
            2 2 4 rfl (torusSingT χ (ZMod 2) 2 0) (torusSingT χ (ZMod 2) 2 1)) := by
      have hα0 : α.1 0 = 2 := rfl
      have hα1 : α.1 1 = 2 := rfl
      rw [torusSingRingMonomial_two, hα0, hα1, cyclicSingGen_two,
        TopCat.singularCohomologyRingMap_of, TopCat.singularCohomologyRingMap_of,
        ← torusSingT_eq_pullback, ← torusSingT_eq_pullback]
      exact TopCat.singularCohomologyRing_of_mul_of
        (TopCat.of (classifyingSpace (Fin 2 → C))) (ZMod 2) 2 2
        (torusSingT χ (ZMod 2) 2 0) (torusSingT χ (ZMod 2) 2 1)
    rw [torusSingMonomial_eq_apply, hring, DirectSum.of_eq_same]
  rw [hmon] at hred
  exact torusSingMonomial_ne_zero χ hχ h2 hu α hred.symm

end DiagonalTorusChern

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `TorusChernBasis` on `ℤˣ` and `𝔽_3`
(`\label{prop:sct-tcb-ground}`). -/
theorem ground_and_sharpness_torusChernBasis :
    Function.Injective (brauerCircleChar (ZMod 3)) ∧
      (∀ x : (TopCat.of (classifyingSpace (Fin 2 → ℤˣ))).singularCohomology mZ ℤ mZ 4,
        (2 : ℤ) • x ≠
          TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
            (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus unitsSignChar 2))) 4
            (buChernClass 2)) := by
  have hcard : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  exact ⟨injective_brauerCircleChar (ZMod 3),
    not_two_smul_unitaryDiagTorus_two_buChernClass_two unitsSignChar injective_unitsSignChar
      (by rw [hcard])⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusChernBasis
