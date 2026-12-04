/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# Integral-to-Ring Singular Cohomology Reduction and `BU` Chern Pullback

Provides the canonical integral-to-ring singular cohomology bridge for arbitrary commutative rings
`R : Type` and small topological spaces `X : TopCat.{0}`:

1. **`singularCohomologyMap_comp_grassmannToComplexBU_buChernClass`**: pulling back
   `buChernClass k` along `grassmannToComplexBU h ∘ f` recovers `chernClass f k`.
2. **Integral-to-Ring Singular Cohomology Comparison**:
   `singularCohomologyRingVsIntEquiv` identifies `H^n(X; R, R) ≃ₗ[ℤ] H^n(X; ℤ, R)` naturally;
   `singularCohomologyIntToRing` reduces integral classes `H^n(X; ℤ) →ₗ[ℤ] H^n(X; R)` compatibly
   with pullbacks and singular cup products (`singularCohomologyRingVsIntEquiv_cup_intToRing`,
   `singularCohomologyIntToRing_cup`).
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Set Topology
open TauCeti TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open scoped BigOperators Simplicial

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Composition Helper for `buChernClass` Pullback -/

section GrassmannBUChern

/-- Pullback of `buChernClass k` along `grassmannToComplexBU h ∘ f` equals `chernClass f k`
(`\label{thm:sct-ccr-bu-chern}`). -/
theorem singularCohomologyMap_comp_grassmannToComplexBU_buChernClass {B : Type}
    [TopologicalSpace B] {r N : ℕ} (h : r ≤ N) (f : C(B, finiteGrassmannian ℂ r N)) (k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom ((grassmannToComplexBU h).comp f)) (2 * k) (buChernClass k) =
      chernClass f k := by
  have hfac : TopCat.ofHom ((grassmannToComplexBU h).comp f) =
      TopCat.ofHom f ≫ TopCat.ofHom (grassmannToComplexBU h) := rfl
  rw [hfac, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
    singularCohomologyMap_grassmannToComplexBU_buChernClass]
  rw [ProjectiveFlagSplit.chernClass_eq_pullback]

end GrassmannBUChern

/-! ### 2. Integral-to-Ring Singular Cohomology Comparison -/

section IntToRingCohomology

private def toIntCochain (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ) :
    (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).X n ≃ₗ[ℤ]
      (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).X n :=
  let e1 : (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R) ≃ₗ[ℤ]
      ((TopCat.toSSet.obj X) _⦋n⦌ → R) :=
    TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n
  let e2 : (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶ ModuleCat.of ℤ R) ≃ₗ[ℤ]
      ((TopCat.toSSet.obj X) _⦋n⦌ → R) :=
    TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n
  e1.trans e2.symm

private lemma cochainValuesEquiv_toIntCochain (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n
        (toIntCochain X R n φ) σ =
      TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n φ σ :=
  congrFun (LinearEquiv.apply_symm_apply
    (TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n)
    (TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n φ)) σ

private lemma cochainValuesEquiv_toIntCochain_symm (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (ψ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n
        ((toIntCochain X R n).symm ψ) σ =
      TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n ψ σ :=
  congrFun (LinearEquiv.apply_symm_apply
    (TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n)
    (TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n ψ)) σ

private lemma toIntCochain_d (X : TopCat.{0}) (R : Type) [CommRing R] (i j : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).X i) :
    (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).d i j
        (toIntCochain X R i φ) =
      toIntCochain X R j
        ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).d i j φ) := by
  by_cases hrel : (ComplexShape.up ℕ).Rel i j
  · have h : i + 1 = j := hrel
    subst h
    apply (TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) (i + 1)).injective
    funext σ
    rw [cochainValuesEquiv_toIntCochain,
      TauCeti.ChainComplex.linearYonedaObj_d_apply, TauCeti.ChainComplex.linearYonedaObj_d_apply]
    let φ' : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X i ⟶ ModuleCat.of R R := φ
    let ψ' : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X i ⟶ ModuleCat.of ℤ R :=
      toIntCochain X R i φ
    change TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) (i + 1)
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).d (i + 1) i ≫ ψ') σ =
      TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) (i + 1)
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).d (i + 1) i ≫ φ') σ
    rw [TauCeti.cochainValuesEquiv_d, TauCeti.cochainValuesEquiv_d]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact congrArg (((-1 : ℤ) ^ k.val) • ·) (cochainValuesEquiv_toIntCochain X R i φ _)
  · rw [HomologicalComplex.shape _ i j hrel, HomologicalComplex.shape _ i j hrel]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

private lemma toIntCochain_symm_d (X : TopCat.{0}) (R : Type) [CommRing R] (i j : ℕ)
    (ψ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).X i) :
    (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).d i j
        ((toIntCochain X R i).symm ψ) =
      (toIntCochain X R j).symm
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).d i j ψ) := by
  apply (toIntCochain X R j).injective
  rw [LinearEquiv.apply_symm_apply, ← toIntCochain_d, LinearEquiv.apply_symm_apply]

private lemma toIntCochain_map {X Y : TopCat.{0}} (f : X ⟶ Y) (R : Type) [CommRing R] (n : ℕ)
    (φ : (Y.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).X n) :
    toIntCochain X R n
        ((TopCat.singularCochainComplexMap (R := ModuleCat.of R R) (k := R)
          (M := ModuleCat.of R R) f).f n φ) =
      (TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ R) f).f n (toIntCochain Y R n φ) := by
  apply (TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n).injective
  funext σ
  rw [cochainValuesEquiv_toIntCochain]
  let φ' : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R := φ
  let ψ' : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶ ModuleCat.of ℤ R :=
    toIntCochain Y R n φ
  change TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n
      ((SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f n ≫ φ') σ =
    TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n
      ((SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ)).f n ≫ ψ') σ
  rw [TauCeti.cochainValuesEquiv_chainComplexMap, TauCeti.cochainValuesEquiv_chainComplexMap]
  exact (cochainValuesEquiv_toIntCochain Y R n φ _).symm

private def ringToIntCycle (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).cycles n) :
    (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).cycles n :=
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  CZR.moduleCatCyclesMk (toIntCochain X R n (C_R.iCycles n φ)) (n + 1) (by simp) (by
    rw [toIntCochain_d, C_R.iCycles_d_apply n (n + 1) φ, map_zero])

private def intToRingCycle (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (ψ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).cycles n) :
    (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).cycles n :=
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  C_R.moduleCatCyclesMk ((toIntCochain X R n).symm (CZR.iCycles n ψ)) (n + 1) (by simp) (by
    rw [toIntCochain_symm_d, CZR.iCycles_d_apply n (n + 1) ψ, map_zero])

private lemma ringToIntCycle_homologyπ_eq (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    {φ₁ φ₂ : (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).cycles n}
    (h : (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ n φ₁ =
      (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ n φ₂) :
    (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).homologyπ n
        (ringToIntCycle X R n φ₁) =
      (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).homologyπ n
        (ringToIntCycle X R n φ₂) := by
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  obtain ⟨y, hy⟩ := (C_R.moduleCat_homologyπ_eq_iff (m := (ComplexShape.up ℕ).prev n) rfl _ _).1 h
  rw [CZR.moduleCat_homologyπ_eq_iff (m := (ComplexShape.up ℕ).prev n) rfl]
  refine ⟨toIntCochain X R _ y, ?_⟩
  dsimp only [C_R, CZR]
  simp only [ringToIntCycle, HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [toIntCochain_d, hy, map_sub]

private lemma intToRingCycle_homologyπ_eq (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    {ψ₁ ψ₂ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).cycles n}
    (h : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).homologyπ n ψ₁ =
      (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).homologyπ n ψ₂) :
    (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ n
        (intToRingCycle X R n ψ₁) =
      (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ n
        (intToRingCycle X R n ψ₂) := by
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  obtain ⟨y, hy⟩ := (CZR.moduleCat_homologyπ_eq_iff (m := (ComplexShape.up ℕ).prev n) rfl _ _).1 h
  rw [C_R.moduleCat_homologyπ_eq_iff (m := (ComplexShape.up ℕ).prev n) rfl]
  refine ⟨(toIntCochain X R _).symm y, ?_⟩
  dsimp only [C_R, CZR]
  simp only [intToRingCycle, HomologicalComplex.iCycles_moduleCatCyclesMk]
  rw [toIntCochain_symm_d, hy, map_sub]

private def ringToIntFun (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n) :
    X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R) n :=
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  CZR.homologyπ n (ringToIntCycle X R n (Classical.choose (C_R.moduleCat_homologyπ_surjective n a)))

private lemma ringToIntFun_homologyπ (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).cycles n) :
    ringToIntFun X R n
        ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ n φ) =
      (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).homologyπ n
        (ringToIntCycle X R n φ) :=
  ringToIntCycle_homologyπ_eq X R n (Classical.choose_spec
    ((X.singularCochainComplex (ModuleCat.of R R) R
      (ModuleCat.of R R)).moduleCat_homologyπ_surjective n _))

private def intToRingFun (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (b : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R) n) :
    X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n :=
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  C_R.homologyπ n (intToRingCycle X R n (Classical.choose (CZR.moduleCat_homologyπ_surjective n b)))

private lemma intToRingFun_homologyπ (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (ψ : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).cycles n) :
    intToRingFun X R n
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).homologyπ n ψ) =
      (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ n
        (intToRingCycle X R n ψ) :=
  intToRingCycle_homologyπ_eq X R n (Classical.choose_spec
    ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ R)).moduleCat_homologyπ_surjective n _))

private lemma ringToIntFun_zero (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ) :
    ringToIntFun X R n 0 = 0 := by
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  have h0 : C_R.homologyπ n 0 = 0 := map_zero (C_R.homologyπ n).hom
  rw [← h0, ringToIntFun_homologyπ]
  have hz : ringToIntCycle X R n 0 = 0 := by
    apply CZR.moduleCat_iCycles_injective n
    dsimp only [CZR]
    simp only [ringToIntCycle, HomologicalComplex.iCycles_moduleCatCyclesMk, map_zero]
  rw [hz]; exact map_zero (CZR.homologyπ n).hom

private lemma ringToIntFun_add (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ)
    (a b : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n) :
    ringToIntFun X R n (a + b) = ringToIntFun X R n a + ringToIntFun X R n b := by
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  obtain ⟨φ₁, rfl⟩ := C_R.moduleCat_homologyπ_surjective n a
  obtain ⟨φ₂, rfl⟩ := C_R.moduleCat_homologyπ_surjective n b
  rw [← map_add (C_R.homologyπ n).hom, ringToIntFun_homologyπ, ringToIntFun_homologyπ,
    ringToIntFun_homologyπ, ← map_add (CZR.homologyπ n).hom]
  congr 1
  apply CZR.moduleCat_iCycles_injective n
  dsimp only [CZR]
  simp only [ringToIntCycle, map_add, HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- Canonical `ℤ`-linear equivalence between `H^n(X; R, R)` (computed over `R`) and `H^n(X; ℤ, R)`
(computed from integral singular chains with values in `R`) (`\label{def:sct-ccr-ring-int}`). -/
def singularCohomologyRingVsIntEquiv (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ) :
    X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n ≃ₗ[ℤ]
      X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R) n :=
  let C_R := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  { toFun := ringToIntFun X R n
    map_add' := ringToIntFun_add X R n
    map_smul' := fun z a ↦ by
      simp only [RingHom.id_apply]
      let fAdd : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n →+
          X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R) n :=
        { toFun := ringToIntFun X R n
          map_zero' := ringToIntFun_zero X R n
          map_add' := ringToIntFun_add X R n }
      have h1 := fAdd.map_zsmul z a
      have h2 := Int.cast_smul_eq_zsmul ℤ z (ringToIntFun X R n a)
      rw [Int.cast_id] at h2
      exact h1.trans h2.symm
    invFun := intToRingFun X R n
    left_inv := fun a ↦ by
      obtain ⟨φ, rfl⟩ := C_R.moduleCat_homologyπ_surjective n a
      rw [ringToIntFun_homologyπ, intToRingFun_homologyπ]
      congr 1
      apply C_R.moduleCat_iCycles_injective n
      dsimp only [C_R]
      simp only [intToRingCycle, ringToIntCycle, HomologicalComplex.iCycles_moduleCatCyclesMk,
        LinearEquiv.symm_apply_apply]
    right_inv := fun b ↦ by
      obtain ⟨ψ, rfl⟩ := CZR.moduleCat_homologyπ_surjective n b
      rw [intToRingFun_homologyπ, ringToIntFun_homologyπ]
      congr 1
      apply CZR.moduleCat_iCycles_injective n
      dsimp only [CZR]
      simp only [intToRingCycle, ringToIntCycle, HomologicalComplex.iCycles_moduleCatCyclesMk,
        LinearEquiv.apply_symm_apply] }

private lemma singularCohomologyRingVsIntEquiv_homologyπ (X : TopCat.{0}) (R : Type) [CommRing R]
    (n : ℕ)
    (φ : (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).cycles n) :
    singularCohomologyRingVsIntEquiv X R n
        ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ n φ) =
      (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)).homologyπ n
        (ringToIntCycle X R n φ) :=
  ringToIntFun_homologyπ X R n φ

/-- Naturality of `singularCohomologyRingVsIntEquiv` along continuous maps
(`\label{lem:sct-ccr-ring-int}`). -/
theorem singularCohomologyRingVsIntEquiv_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (R : Type) [CommRing R] (n : ℕ)
    (a : Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n) :
    singularCohomologyRingVsIntEquiv X R n
        (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          f n a) =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ R)
        f n (singularCohomologyRingVsIntEquiv Y R n a) := by
  let C_RY := Y.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  obtain ⟨φ, rfl⟩ := C_RY.moduleCat_homologyπ_surjective n a
  rw [TopCat.singularCohomologyMap, HomologicalComplex.moduleCat_homologyMap_homologyπ,
    singularCohomologyRingVsIntEquiv_homologyπ, singularCohomologyRingVsIntEquiv_homologyπ,
    TopCat.singularCohomologyMap, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ R)).moduleCat_iCycles_injective n
  simp only [ringToIntCycle]
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact toIntCochain_map f R n (C_RY.iCycles n φ)

/-- Canonical reduction map `H^n(X; ℤ) →ₗ[ℤ] H^n(X; R)` for any commutative ring `R : Type`
(`\label{def:sct-ccr-ring-int}`). -/
def singularCohomologyIntToRing (X : TopCat.{0}) (R : Type) [CommRing R] (n : ℕ) :
    X.singularCohomology mZ ℤ mZ n →ₗ[ℤ]
      X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n :=
  (singularCohomologyRingVsIntEquiv X R n).symm.toLinearMap.comp
    (HomologicalComplex.homologyMap (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ
      (ModuleCat.ofHom (Int.castAddHom R).toIntLinearMap)) n).hom

@[simp] theorem singularCohomologyRingVsIntEquiv_intToRing (X : TopCat.{0}) (R : Type) [CommRing R]
    (n : ℕ) (x : X.singularCohomology mZ ℤ mZ n) :
    singularCohomologyRingVsIntEquiv X R n (singularCohomologyIntToRing X R n x) =
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ
        (ModuleCat.ofHom (Int.castAddHom R).toIntLinearMap)) n x := by
  simp only [singularCohomologyIntToRing, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- Naturality of `singularCohomologyIntToRing` along continuous maps
(`\label{lem:sct-ccr-ring-int}`). -/
theorem singularCohomologyIntToRing_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (R : Type) [CommRing R] (n : ℕ) (a : Y.singularCohomology mZ ℤ mZ n) :
    singularCohomologyIntToRing X R n
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f n a) =
      TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        f n (singularCohomologyIntToRing Y R n a) := by
  apply (singularCohomologyRingVsIntEquiv X R n).injective
  rw [singularCohomologyRingVsIntEquiv_naturality]
  simp only [singularCohomologyIntToRing, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  have hnat : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f n ≫
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ
        (ModuleCat.ofHom (Int.castAddHom R).toIntLinearMap)) n =
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj Y).chainComplex mZ).linearYonedaObjMap ℤ
        (ModuleCat.ofHom (Int.castAddHom R).toIntLinearMap)) n ≫
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ R) f n := by
    rw [TopCat.singularCohomologyMap, TopCat.singularCohomologyMap,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    exact (_root_.ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map ℤ
      (SSet.chainComplexMap (TopCat.toSSet.map f) mZ)
      (ModuleCat.ofHom (Int.castAddHom R).toIntLinearMap)).symm
  exact ConcreteCategory.congr_hom hnat a

/-- Compatibility of `singularCohomologyRingVsIntEquiv` with cupping an `R`-class on the left by
an integral class (reduced to `R`) on the right (`\label{lem:sct-ccr-ring-int}`). -/
theorem singularCohomologyRingVsIntEquiv_cup_intToRing (X : TopCat.{0}) (R : Type) [CommRing R]
    {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (b : X.singularCohomology mZ ℤ mZ q) :
    singularCohomologyRingVsIntEquiv X R n
        (X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h
          a (singularCohomologyIntToRing X R q b)) =
      X.singularCup ℤ (λ_ mZ).inv (ρ_ (ModuleCat.of ℤ R)).hom p q n h
        (singularCohomologyRingVsIntEquiv X R p a) b := by
  let CR := X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let CZ := X.singularCochainComplex mZ ℤ mZ
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  obtain ⟨φ, rfl⟩ := CR.moduleCat_homologyπ_surjective p a
  obtain ⟨ψ, rfl⟩ := CZ.moduleCat_homologyπ_surjective q b
  let castM : mZ ⟶ ModuleCat.of ℤ R := ModuleCat.ofHom (Int.castAddHom R).toIntLinearMap
  let ψZ : CZR.X q :=
    (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ castM).f q (CZ.iCycles q ψ)
  let ψR : CR.X q := (toIntCochain X R q).symm ψZ
  have hψR_d : CR.d q (q + 1) ψR = 0 := by
    have hZ0 : CZR.d q (q + 1) ψZ = 0 :=
      HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero
        (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ castM) q (q + 1)
        (CZ.iCycles q ψ) (CZ.iCycles_d_apply q (q + 1) ψ)
    rw [toIntCochain_symm_d, hZ0, map_zero]
  let ψRCyc : CR.cycles q := CR.moduleCatCyclesMk ψR (q + 1) (by simp) hψR_d
  have hRed : singularCohomologyIntToRing X R q (CZ.homologyπ q ψ) = CR.homologyπ q ψRCyc := by
    apply (singularCohomologyRingVsIntEquiv X R q).injective
    rw [singularCohomologyRingVsIntEquiv_homologyπ]
    simp only [singularCohomologyIntToRing, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    change HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ castM) q
        (CZ.homologyπ q ψ) = _
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
    congr 1
    apply CZR.moduleCat_iCycles_injective q
    simp only [ringToIntCycle]
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, CZR.iCycles_moduleCatCyclesMk,
      CR.iCycles_moduleCatCyclesMk]
    exact (LinearEquiv.apply_symm_apply (toIntCochain X R q) ψZ).symm
  rw [hRed]
  have hCupπ :
      X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h
          (CR.homologyπ p φ) (CR.homologyπ q ψRCyc) =
        CR.homologyπ n (TauCeti.ChainComplex.cupCycles R
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} R))).inv)
          (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h φ ψRCyc) :=
    TopCat.singularCup_homologyπ (X := X) R (λ_ (𝟙_ (ModuleCat.{0} R))).inv
      (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h φ ψRCyc
  have hCupπZ :
      X.singularCup ℤ (λ_ mZ).inv (ρ_ (ModuleCat.of ℤ R)).hom p q n h
          (CZR.homologyπ p (ringToIntCycle X R p φ)) (CZ.homologyπ q ψ) =
        CZR.homologyπ n (TauCeti.ChainComplex.cupCycles ℤ
          (X.alexanderWhitneyDiagonal (λ_ mZ).inv) (ρ_ (ModuleCat.of ℤ R)).hom p q n h
          (ringToIntCycle X R p φ) ψ) :=
    TopCat.singularCup_homologyπ (X := X) ℤ (λ_ mZ).inv (ρ_ (ModuleCat.of ℤ R)).hom p q n h
      (ringToIntCycle X R p φ) ψ
  rw [hCupπ, singularCohomologyRingVsIntEquiv_homologyπ, singularCohomologyRingVsIntEquiv_homologyπ,
    hCupπZ]
  congr 1
  apply CZR.moduleCat_iCycles_injective n
  apply (TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n).injective
  funext σ
  simp only [ringToIntCycle]
  rw [CZR.iCycles_moduleCatCyclesMk, cochainValuesEquiv_toIntCochain]
  let φR' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} R))).X p ⟶
      𝟙_ (ModuleCat.{0} R) := CR.iCycles p φ
  let ψR' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} R))).X q ⟶
      𝟙_ (ModuleCat.{0} R) := CR.iCycles q ψRCyc
  have hLHS : TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n
      (CR.iCycles n (TauCeti.ChainComplex.cupCycles R
        (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} R))).inv)
        (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h φ ψRCyc)) σ =
      ((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} R)) σ ≫
        TauCeti.ChainComplex.cupCochain R
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} R))).inv)
          (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h φR' ψR') 1 := by
    rw [TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.cochainValuesEquiv_apply,
      ← ModuleCat.comp_apply]
    rfl
  let φZ' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).X p ⟶ ModuleCat.of ℤ R :=
    toIntCochain X R p (CR.iCycles p φ)
  let ψZ' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).X q ⟶
      𝟙_ (ModuleCat.{0} ℤ) := CZ.iCycles q ψ
  have hRHS : TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n
      (CZR.iCycles n (TauCeti.ChainComplex.cupCycles ℤ
        (X.alexanderWhitneyDiagonal (λ_ mZ).inv) (ρ_ (ModuleCat.of ℤ R)).hom p q n h
        (CZR.moduleCatCyclesMk (toIntCochain X R p (CR.iCycles p φ)) (p + 1) (by simp)
          (by rw [toIntCochain_d, CR.iCycles_d_apply p (p + 1) φ, map_zero])) ψ)) σ =
      ((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ ≫
        TauCeti.ChainComplex.cupCochain ℤ
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv)
          (ρ_ (ModuleCat.of ℤ R)).hom p q n h φZ' ψZ') 1 := by
    rw [TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.cochainValuesEquiv_apply,
      ← ModuleCat.comp_apply]
    have hi : CZR.iCycles p
        (CZR.moduleCatCyclesMk (toIntCochain X R p (CR.iCycles p φ)) (p + 1) (by simp)
          (by rw [toIntCochain_d, CR.iCycles_d_apply p (p + 1) φ, map_zero])) =
        toIntCochain X R p (CR.iCycles p φ) :=
      CZR.iCycles_moduleCatCyclesMk _ _ _ _ _
    exact congrArg (fun x : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).X p ⟶
        ModuleCat.of ℤ R ↦
      ((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ ≫
        TauCeti.ChainComplex.cupCochain ℤ
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv)
          (ρ_ (ModuleCat.of ℤ R)).hom p q n h x ψZ') 1) hi
  rw [hLHS, hRHS, TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal,
    TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  have hEval1 : ConcreteCategory.hom φZ'
      ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) 1) =
      ConcreteCategory.hom φR'
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R)
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) 1) := by
    rw [← TauCeti.cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) p,
      ← TauCeti.cochainValuesEquiv_apply R (ModuleCat.of R R) (TopCat.toSSet.obj X) p]
    exact cochainValuesEquiv_toIntCochain X R p (CR.iCycles p φ) _
  have hEval2 : ConcreteCategory.hom ψR'
      ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R)
        ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ) 1) =
      ((ConcreteCategory.hom ψZ'
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ) 1) : ℤ) :
        R) := by
    rw [← TauCeti.cochainValuesEquiv_apply R (ModuleCat.of R R) (TopCat.toSSet.obj X) q]
    dsimp only [ψR']
    rw [CR.iCycles_moduleCatCyclesMk, cochainValuesEquiv_toIntCochain_symm]
    have hψZ : ψZ = ψZ' ≫ castM :=
      _root_.ChainComplex.linearYonedaObjMap_f_hom_apply ℤ ((TopCat.toSSet.obj X).chainComplex mZ)
        castM q (CZ.iCycles q ψ)
    rw [hψZ, TauCeti.cochainValuesEquiv_apply, ModuleCat.comp_apply]
    rfl
  rw [hEval1, hEval2, smul_eq_mul, zsmul_eq_mul, mul_comm]

/-- `singularCohomologyIntToRing` preserves singular cup products
(`\label{lem:sct-ccr-ring-int}`). -/
theorem singularCohomologyIntToRing_cup (X : TopCat.{0}) (R : Type) [CommRing R]
    {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology mZ ℤ mZ p) (b : X.singularCohomology mZ ℤ mZ q) :
    singularCohomologyIntToRing X R n
        (X.singularCup ℤ (λ_ mZ).inv (ρ_ mZ).hom p q n h a b) =
      X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h
        (singularCohomologyIntToRing X R p a) (singularCohomologyIntToRing X R q b) := by
  apply (singularCohomologyRingVsIntEquiv X R n).injective
  rw [singularCohomologyRingVsIntEquiv_cup_intToRing]
  simp only [singularCohomologyIntToRing, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  let CZ := X.singularCochainComplex mZ ℤ mZ
  let CZR := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
  obtain ⟨φ, rfl⟩ := CZ.moduleCat_homologyπ_surjective p a
  obtain ⟨ψ, rfl⟩ := CZ.moduleCat_homologyπ_surjective q b
  let castM : mZ ⟶ ModuleCat.of ℤ R := ModuleCat.ofHom (Int.castAddHom R).toIntLinearMap
  change HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ castM) n
      (X.singularCup ℤ (λ_ mZ).inv (ρ_ mZ).hom p q n h (CZ.homologyπ p φ) (CZ.homologyπ q ψ)) =
    X.singularCup ℤ (λ_ mZ).inv (ρ_ (ModuleCat.of ℤ R)).hom p q n h
      (HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ castM) p (CZ.homologyπ p φ))
      (CZ.homologyπ q ψ)
  rw [TopCat.singularCup_homologyπ, HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ, TopCat.singularCup_homologyπ]
  congr 1
  apply CZR.moduleCat_iCycles_injective n
  apply (TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n).injective
  funext σ
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, TauCeti.ChainComplex.iCycles_cupCycles,
    TauCeti.ChainComplex.iCycles_cupCycles, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  let φ' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).X p ⟶
      𝟙_ (ModuleCat.{0} ℤ) := CZ.iCycles p φ
  let ψ' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).X q ⟶
      𝟙_ (ModuleCat.{0} ℤ) := CZ.iCycles q ψ
  have hL : TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n
      ((((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ castM).f n
        (TauCeti.ChainComplex.cupCochain ℤ (X.alexanderWhitneyDiagonal (λ_ mZ).inv) (ρ_ mZ).hom
          p q n h φ' ψ')) σ =
      castM (((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ ≫
        TauCeti.ChainComplex.cupCochain ℤ
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv)
          (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p q n h φ' ψ') 1) := by
    rw [_root_.ChainComplex.linearYonedaObjMap_f_hom_apply, TauCeti.cochainValuesEquiv_apply,
      ModuleCat.comp_apply, ModuleCat.comp_apply]
  have hR : TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (TopCat.toSSet.obj X) n
      (TauCeti.ChainComplex.cupCochain ℤ (X.alexanderWhitneyDiagonal (λ_ mZ).inv)
        (ρ_ (ModuleCat.of ℤ R)).hom p q n h
        ((((TopCat.toSSet.obj X).chainComplex mZ).linearYonedaObjMap ℤ castM).f p φ') ψ') σ =
      ((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ ≫
        TauCeti.ChainComplex.cupCochain ℤ
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv)
          (ρ_ (ModuleCat.of ℤ R)).hom p q n h (φ' ≫ castM) ψ') 1 := by
    rw [_root_.ChainComplex.linearYonedaObjMap_f_hom_apply, TauCeti.cochainValuesEquiv_apply,
      ModuleCat.comp_apply]
  rw [hL, hR, TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal,
    TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact map_smul castM.hom _ _

end IntToRingCohomology

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `ChernCoeffReduce` (`\label{prop:sct-ccr-ground}`). -/
theorem ground_and_sharpness_chernCoeffReduce :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (grassmannToComplexBU (r := 1) (N := 2) (by omega))) 2 (buChernClass 1) =
      univChernClass 1 2 1 ∧
    Function.Bijective (singularCohomologyRingVsIntEquiv (TopCat.of PUnit.{1}) (ZMod 2) 0) :=
  ⟨singularCohomologyMap_grassmannToComplexBU_buChernClass (by omega) 1,
    (singularCohomologyRingVsIntEquiv (TopCat.of PUnit.{1}) (ZMod 2) 0).bijective⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
