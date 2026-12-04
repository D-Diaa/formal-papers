/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqualizerSpace
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqualizerSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology

/-!
# Canonical Mod-`ℓ` Odd Cohomology Classes on `adamsEqSpace`

Constructs the canonical mod-`ℓ` odd cohomology classes
`adamsEqOddClass q hq r ℓ hℓ m ∈ H^{2*m+1}(adamsEqSpace q hq r; ZMod ℓ)` (`q ≥ 2`, `ℓ ∣ q^r - 1`)
from the integral cochain prism calculus of `PrismCupHomotopy`, and proves all key algebraic and
functorial laws:

1. **Mod-`ℓ` Cohomology Class of an Integral Cochain with `ℓ ∣ d α`**:
   defines `modPrimeClassOfCochain`, proves pullback naturality, linearity, coboundary/multiple
   vanishing, agreement with `singularCohomologyIntToRing` on integral cocycles, the torsion
   nonvanishing criterion `modPrimeClassOfCochain_ne_zero_of_not_dvd`, and left/right cup product
   compatibility with reduced integral cocycles.
2. **Canonical `adamsOddClassOfHomotopy` and `adamsEqOddClass`**:
   constructs `adamsOddCochain` (`α_{m+1}(H) := P_H(ζ_{m+1}) - f^*(η_{m+1})`) satisfying
   `d(α_{m+1}(H)) = ((q^r)^{m+1} - 1) • f^*(ζ_{m+1})`, defines `adamsOddClassOfHomotopy` and
   `adamsEqOddClass`, proves strict pullback naturality, and proves:
   - **Extension-Killing Invariance** (`adamsOddClassOfHomotopy_eq_of_ext_kill`): invariance
     whenever an extension `ι : X ⟶ X_L` kills `H^{2*m+1}(X_L; ℤ) → H^{2*m+1}(X; ℤ)`;
   - **Degree-`1` Nonvanishing** (`adamsOddClassOfHomotopy_zero_ne_zero_of_order`): nonvanishing
     of `e_1(H) ∈ H^1(X; ZMod ℓ)` whenever `((q^r - 1) / ℓ) • f^*(c_1) ≠ 0 ∈ H^2(X; ℤ)`;
   - **Line-Bundle Higher-Degree Vanishing** (`adamsOddClassOfHomotopy_eq_zero_of_lineBundle`):
     vanishing of `e_{m+1}(H) ∈ H^{2*m+1}(X; ZMod ℓ)` for all `m ≥ 1` (`m + 1 ≥ 2`) whenever `H`
     factors through `Gr_1(ℂ^D)`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory CartesianMonoidalCategory
open Opposite Set Topology TauCeti TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqualizerSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open scoped BigOperators Simplicial Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqCohom

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Mod-`ℓ` Cohomology Class of an Integral Cochain with `ℓ ∣ d α` -/

section ModPrimeCochains

/-- Reduction map `ℤ ⟶ ModuleCat.of ℤ (ZMod ℓ)` of coefficient modules. -/
private def intToZModHom (ℓ : ℕ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod ℓ) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod ℓ)).toIntLinearMap

/-- Reduction of an integral cochain `α ∈ C^n(X; ℤ)` to `C^n(X; ℤ, ZMod ℓ)`. -/
def reduceCochainZMod (X : TopCat.{0}) (ℓ n : ℕ)
    (α : (X.singularCochainComplex mZ ℤ mZ).X n) :
    (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))).X n :=
  (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
    (intToZModHom ℓ)).f n α

private lemma reduceCochainZMod_d (X : TopCat.{0}) (ℓ n : ℕ)
    (α : (X.singularCochainComplex mZ ℤ mZ).X n) :
    (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))).d n (n + 1)
        (reduceCochainZMod X ℓ n α) =
      reduceCochainZMod X ℓ (n + 1) ((X.singularCochainComplex mZ ℤ mZ).d n (n + 1) α) :=
  HomologicalComplex.Hom.comm_apply
    (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
      (intToZModHom ℓ)) n (n + 1) α

private def cochainEvalZ (X : TopCat.{0}) (n : ℕ) :
    (X.singularCochainComplex mZ ℤ mZ).X n ≃ₗ[ℤ] ((TopCat.toSSet.obj X) _⦋n⦌ → ℤ) :=
  TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n

private def cochainEvalM (X : TopCat.{0}) (ℓ n : ℕ) :
    (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))).X n ≃ₗ[ℤ]
      ((TopCat.toSSet.obj X) _⦋n⦌ → ZMod ℓ) :=
  TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ (ZMod ℓ)) (TopCat.toSSet.obj X) n

private lemma cochainEvalM_reduceCochainZMod (X : TopCat.{0}) (ℓ n : ℕ)
    (α : (X.singularCochainComplex mZ ℤ mZ).X n) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainEvalM X ℓ n (reduceCochainZMod X ℓ n α) s = (cochainEvalZ X n α s : ZMod ℓ) := by
  unfold cochainEvalM cochainEvalZ reduceCochainZMod
  let α' : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶ ModuleCat.of ℤ ℤ := α
  have h1 := _root_.ChainComplex.linearYonedaObjMap_f_hom_apply
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)) (k := ℤ) (intToZModHom ℓ) n α'
  change TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ (ZMod ℓ)) (TopCat.toSSet.obj X) n
    ((((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
      (intToZModHom ℓ)).f n α') s = _
  rw [h1, TauCeti.cochainValuesEquiv_comp]
  rfl

private lemma reduceCochainZMod_zero (X : TopCat.{0}) (ℓ n : ℕ) :
    reduceCochainZMod X ℓ n 0 = 0 :=
  map_zero _

private lemma reduceCochainZMod_sub (X : TopCat.{0}) (ℓ n : ℕ)
    (α₁ α₂ : (X.singularCochainComplex mZ ℤ mZ).X n) :
    reduceCochainZMod X ℓ n (α₁ - α₂) =
      reduceCochainZMod X ℓ n α₁ - reduceCochainZMod X ℓ n α₂ :=
  map_sub _ _ _

private lemma reduceCochainZMod_nsmul_eq_zero (X : TopCat.{0}) (ℓ n : ℕ)
    (β : (X.singularCochainComplex mZ ℤ mZ).X n) :
    reduceCochainZMod X ℓ n (ℓ • β) = 0 := by
  apply (cochainEvalM X ℓ n).injective
  funext s
  rw [cochainEvalM_reduceCochainZMod, map_nsmul, map_zero, Pi.smul_apply, Pi.zero_apply,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private lemma singularCochainComplexMap_reduceCochainZMod {X Y : TopCat.{0}} (f : X ⟶ Y)
    (ℓ n : ℕ) (α : (Y.singularCochainComplex mZ ℤ mZ).X n) :
    (TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ (ZMod ℓ)) f).f n (reduceCochainZMod Y ℓ n α) =
      reduceCochainZMod X ℓ n
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f n α) := by
  apply (cochainEvalM X ℓ n).injective
  funext s
  rw [cochainEvalM_reduceCochainZMod]
  have h1 : cochainEvalM X ℓ n
        ((TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ (ZMod ℓ)) f).f n (reduceCochainZMod Y ℓ n α)) s =
      cochainEvalM Y ℓ n (reduceCochainZMod Y ℓ n α) ((TopCat.toSSet.map f).app _ s) :=
    TauCeti.cochainValuesEquiv_chainComplexMap ℤ (ModuleCat.of ℤ (ZMod ℓ)) (TopCat.toSSet.obj X)
      (TopCat.toSSet.map f) n (reduceCochainZMod Y ℓ n α) s
  have h2 : cochainEvalZ X n
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f n α) s =
      cochainEvalZ Y n α ((TopCat.toSSet.map f).app _ s) :=
    TauCeti.cochainValuesEquiv_chainComplexMap ℤ mZ (TopCat.toSSet.obj X)
      (TopCat.toSSet.map f) n α s
  rw [h1, h2, cochainEvalM_reduceCochainZMod]

/-- Mod-`ℓ` singular cohomology class `[α mod ℓ] ∈ H^n(X; ZMod ℓ)` of an integral `n`-cochain `α`
whose coboundary is divisible by `ℓ` (`\label{def:sct-aec-mod-class}`). -/
def modPrimeClassOfCochain (X : TopCat.{0}) (ℓ n : ℕ)
    (α : (X.singularCochainComplex mZ ℤ mZ).X n)
    (hα : ∃ β : (X.singularCochainComplex mZ ℤ mZ).X (n + 1),
      (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) α = ℓ • β) :
    X.singularCohomology (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ)
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) n :=
  let C := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))
  have hd : C.d n (n + 1) (reduceCochainZMod X ℓ n α) = 0 := by
    obtain ⟨β, hβ⟩ := hα
    rw [reduceCochainZMod_d, hβ, reduceCochainZMod_nsmul_eq_zero]
  (singularCohomologyRingVsIntEquiv X (ZMod ℓ) n).symm
    (C.homologyπ n (C.moduleCatCyclesMk (reduceCochainZMod X ℓ n α) (n + 1) (by simp) hd))

/-- Pullback naturality of `modPrimeClassOfCochain` (`\label{lem:sct-aec-mod-nat}`). -/
theorem singularCohomologyMap_modPrimeClassOfCochain {X Y : TopCat.{0}} (f : X ⟶ Y) (ℓ n : ℕ)
    (α : (Y.singularCochainComplex mZ ℤ mZ).X n)
    (hα : ∃ β, (Y.singularCochainComplex mZ ℤ mZ).d n (n + 1) α = ℓ • β)
    (hα' : ∃ β', (X.singularCochainComplex mZ ℤ mZ).d n (n + 1)
      ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f n α) = ℓ • β') :
    TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) f n (modPrimeClassOfCochain Y ℓ n α hα) =
      modPrimeClassOfCochain X ℓ n
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f n α) hα' := by
  apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) n).injective
  rw [singularCohomologyRingVsIntEquiv_naturality]
  simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply]
  rw [TopCat.singularCohomologyMap, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ZMod ℓ))).moduleCat_iCycles_injective n
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact singularCochainComplexMap_reduceCochainZMod f ℓ n α

/-- Additivity of `modPrimeClassOfCochain` (`\label{lem:sct-aec-mod-add}`). -/
theorem modPrimeClassOfCochain_add (X : TopCat.{0}) (ℓ n : ℕ)
    (α₁ α₂ : (X.singularCochainComplex mZ ℤ mZ).X n)
    (h₁ : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) α₁ = ℓ • β)
    (h₂ : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) α₂ = ℓ • β)
    (h₁₂ : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) (α₁ + α₂) = ℓ • β) :
    modPrimeClassOfCochain X ℓ n (α₁ + α₂) h₁₂ =
      modPrimeClassOfCochain X ℓ n α₁ h₁ + modPrimeClassOfCochain X ℓ n α₂ h₂ := by
  apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) n).injective
  simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply, ← map_add]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ZMod ℓ))).moduleCat_iCycles_injective n
  simp only [map_add, HomologicalComplex.iCycles_moduleCatCyclesMk, reduceCochainZMod]

/-- Subtraction of `modPrimeClassOfCochain` (`\label{lem:sct-aec-mod-add}`). -/
theorem modPrimeClassOfCochain_sub (X : TopCat.{0}) (ℓ n : ℕ)
    (α₁ α₂ : (X.singularCochainComplex mZ ℤ mZ).X n)
    (h₁ : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) α₁ = ℓ • β)
    (h₂ : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) α₂ = ℓ • β)
    (h₁₂ : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) (α₁ - α₂) = ℓ • β) :
    modPrimeClassOfCochain X ℓ n (α₁ - α₂) h₁₂ =
      modPrimeClassOfCochain X ℓ n α₁ h₁ - modPrimeClassOfCochain X ℓ n α₂ h₂ := by
  apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) n).injective
  simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply, ← map_sub]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ZMod ℓ))).moduleCat_iCycles_injective n
  simp only [map_sub, HomologicalComplex.iCycles_moduleCatCyclesMk, reduceCochainZMod]

/-- Coboundaries give zero under `modPrimeClassOfCochain` (`\label{lem:sct-aec-mod-cobdry}`). -/
theorem modPrimeClassOfCochain_d_eq_zero (X : TopCat.{0}) (ℓ n : ℕ)
    (β : (X.singularCochainComplex mZ ℤ mZ).X n)
    (hd : ∃ γ, (X.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2)
      ((X.singularCochainComplex mZ ℤ mZ).d n (n + 1) β) = ℓ • γ) :
    modPrimeClassOfCochain X ℓ (n + 1)
        ((X.singularCochainComplex mZ ℤ mZ).d n (n + 1) β) hd = 0 := by
  apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) (n + 1)).injective
  simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply, map_zero]
  let C := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))
  rw [C.moduleCat_homologyπ_eq_zero_iff (m := n) (by simp)]
  refine ⟨reduceCochainZMod X ℓ n β, ?_⟩
  apply C.moduleCat_iCycles_injective (n + 1)
  rw [C.moduleCat_iCycles_toCycles_apply, C.iCycles_moduleCatCyclesMk, reduceCochainZMod_d]

/-- Multiples of `ℓ` give zero under `modPrimeClassOfCochain` (`\label{lem:sct-aec-mod-zero}`). -/
theorem modPrimeClassOfCochain_nsmul_eq_zero (X : TopCat.{0}) (ℓ n : ℕ)
    (β : (X.singularCochainComplex mZ ℤ mZ).X n)
    (hβ : ∃ γ, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) (ℓ • β) = ℓ • γ) :
    modPrimeClassOfCochain X ℓ n (ℓ • β) hβ = 0 := by
  apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) n).injective
  simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply, map_zero]
  let C := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))
  have hcyc : C.moduleCatCyclesMk (reduceCochainZMod X ℓ n (ℓ • β)) (n + 1) (by simp)
      (by obtain ⟨γ, hγ⟩ := hβ; rw [reduceCochainZMod_d, hγ, reduceCochainZMod_nsmul_eq_zero]) =
      0 := by
    apply C.moduleCat_iCycles_injective n
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, map_zero, reduceCochainZMod_nsmul_eq_zero]
  rw [hcyc, map_zero]

/-- On an integral cocycle `ζ`, `modPrimeClassOfCochain` agrees with `singularCohomologyIntToRing`
(`\label{lem:sct-aec-mod-int}`). -/
theorem modPrimeClassOfCochain_of_cocycle (X : TopCat.{0}) (ℓ n : ℕ)
    (ζ : (X.singularCochainComplex mZ ℤ mZ).X n)
    (hζ : (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) ζ = 0)
    (hζ' : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) ζ = ℓ • β) :
    modPrimeClassOfCochain X ℓ n ζ hζ' =
      singularCohomologyIntToRing X (ZMod ℓ) n
        ((X.singularCochainComplex mZ ℤ mZ).homologyπ n
          ((X.singularCochainComplex mZ ℤ mZ).moduleCatCyclesMk ζ (n + 1) (by simp) hζ)) := by
  apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) n).injective
  simp only [modPrimeClassOfCochain, singularCohomologyRingVsIntEquiv_intToRing,
    LinearEquiv.apply_symm_apply]
  let φ := ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
    (intToZModHom ℓ)
  let c : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).cycles n :=
    (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk
      ζ (n + 1) (by simp) hζ
  change _ = (HomologicalComplex.homologyMap φ n)
    ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n c)
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ZMod ℓ))).moduleCat_iCycles_injective n
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  simp only [c, HomologicalComplex.iCycles_moduleCatCyclesMk, φ, reduceCochainZMod]

/-- **Torsion Nonvanishing Criterion**: if `d α = (m * ℓ) • ζ` for a cocycle `ζ` of degree `n + 2`
with `ℓ ≠ 0`, and `m • [ζ] ≠ 0 ∈ H^{n+2}(X; ℤ)`, then `modPrimeClassOfCochain X ℓ (n + 1) α _ ≠ 0`
(`\label{thm:sct-aec-torsion-ne-zero}`). -/
theorem modPrimeClassOfCochain_ne_zero_of_not_dvd (X : TopCat.{0}) {ℓ m n : ℕ} (hℓ : ℓ ≠ 0)
    (α : (X.singularCochainComplex mZ ℤ mZ).X (n + 1))
    (ζ : (X.singularCochainComplex mZ ℤ mZ).X (n + 2))
    (hζ : (X.singularCochainComplex mZ ℤ mZ).d (n + 2) (n + 3) ζ = 0)
    (hd : (X.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2) α = (m * ℓ) • ζ)
    (hne : m • ((X.singularCochainComplex mZ ℤ mZ).homologyπ (n + 2)
        ((X.singularCochainComplex mZ ℤ mZ).moduleCatCyclesMk ζ (n + 3) (by simp) hζ)) ≠ 0) :
    modPrimeClassOfCochain X ℓ (n + 1) α ⟨m • ζ, by rw [hd, mul_nsmul]⟩ ≠ 0 := by
  intro h0
  have h1 : (singularCohomologyRingVsIntEquiv X (ZMod ℓ) (n + 1))
      (modPrimeClassOfCochain X ℓ (n + 1) α ⟨m • ζ, by rw [hd, mul_nsmul]⟩) = 0 := by
    rw [h0, map_zero]
  simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply] at h1
  let CZ := X.singularCochainComplex mZ ℤ mZ
  let CM := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))
  obtain ⟨bMod, hbMod⟩ := (CM.moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) _).mp h1
  have hdb : CM.d n (n + 1) bMod = reduceCochainZMod X ℓ (n + 1) α := by
    have h2 := congrArg (CM.iCycles (n + 1)) hbMod
    dsimp only [CM] at h2 ⊢
    simpa only [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] using h2
  let b : CZ.X n := (cochainEvalZ X n).symm (fun s ↦ ((cochainEvalM X ℓ n bMod s).val : ℤ))
  have hb_red : reduceCochainZMod X ℓ n b = bMod := by
    have : NeZero ℓ := ⟨hℓ⟩
    apply (cochainEvalM X ℓ n).injective
    funext s
    rw [cochainEvalM_reduceCochainZMod, LinearEquiv.apply_symm_apply, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hdiff0 : reduceCochainZMod X ℓ (n + 1) (α - CZ.d n (n + 1) b) = 0 := by
    rw [reduceCochainZMod_sub, ← reduceCochainZMod_d, hb_red, hdb, sub_self]
  have hdiv : ∀ s : (TopCat.toSSet.obj X) _⦋n + 1⦌,
      ∃ c : ℤ, (ℓ : ℤ) * c = cochainEvalZ X (n + 1) (α - CZ.d n (n + 1) b) s := by
    intro s
    have hval := congrFun (congrArg (cochainEvalM X ℓ (n + 1)) hdiff0) s
    rw [cochainEvalM_reduceCochainZMod, map_zero, Pi.zero_apply] at hval
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hval
    exact ⟨c, hc.symm⟩
  let γ : CZ.X (n + 1) := (cochainEvalZ X (n + 1)).symm (fun s ↦ (hdiv s).choose)
  have hγ : ℓ • γ = α - CZ.d n (n + 1) b := by
    apply (cochainEvalZ X (n + 1)).injective
    funext s
    rw [map_nsmul, Pi.smul_apply, LinearEquiv.apply_symm_apply, nsmul_eq_mul]
    exact (hdiv s).choose_spec
  have hLift : CZ.d (n + 1) (n + 2) (ℓ • γ) = CZ.d (n + 1) (n + 2) α := by
    rw [hγ, map_sub]
    have hdd : CZ.d (n + 1) (n + 2) (CZ.d n (n + 1) b) = 0 := by
      have h2 := congrArg (fun k ↦ k b) (CZ.d_comp_d n (n + 1) (n + 2))
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using h2
    rw [hdd, sub_zero]
  rw [map_nsmul, hd, mul_nsmul] at hLift
  have hdγ : CZ.d (n + 1) (n + 2) γ = m • ζ := by
    apply (cochainEvalZ X (n + 2)).injective
    funext s
    have hval := congrFun (congrArg (cochainEvalZ X (n + 2)) hLift) s
    rw [map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hval
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ) hval
  apply hne
  rw [← map_nsmul, CZ.moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp)]
  refine ⟨γ, ?_⟩
  apply CZ.moduleCat_iCycles_injective (n + 2)
  rw [CZ.moduleCat_iCycles_toCycles_apply, map_nsmul, CZ.iCycles_moduleCatCyclesMk, hdγ]

/-- **Cup Product Compatibility on the Right (`[α mod ℓ] ⌣ [ζ]_ℓ = [(α ⌣ ζ) mod ℓ]`)**
(`\label{lem:sct-aec-mod-cup-right}`). -/
theorem modPrimeClassOfCochain_cup_cocycle (X : TopCat.{0}) (ℓ p q n : ℕ) (h : p + q = n)
    (α : (X.singularCochainComplex mZ ℤ mZ).X p)
    (hα : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d p (p + 1) α = ℓ • β)
    (ζ : (X.singularCochainComplex mZ ℤ mZ).X q)
    (hζ : (X.singularCochainComplex mZ ℤ mZ).d q (q + 1) ζ = 0)
    (hcup : ∃ γ, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1)
      (intCupCochain X p q n h α ζ) = ℓ • γ) :
    X.singularCup (ZMod ℓ) (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h
        (modPrimeClassOfCochain X ℓ p α hα)
        (singularCohomologyIntToRing X (ZMod ℓ) q
          ((X.singularCochainComplex mZ ℤ mZ).homologyπ q
            ((X.singularCochainComplex mZ ℤ mZ).moduleCatCyclesMk ζ (q + 1) (by simp) hζ))) =
      modPrimeClassOfCochain X ℓ n (intCupCochain X p q n h α ζ) hcup := by
  apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) n).injective
  rw [← TopCat.singularCup_rightUnitor_eq_leftUnitor X (ZMod ℓ) p q n h]
  change (singularCohomologyRingVsIntEquiv X (ZMod ℓ) n)
      (X.singularCup (ZMod ℓ) (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h
        (modPrimeClassOfCochain X ℓ p α hα)
        (singularCohomologyIntToRing X (ZMod ℓ) q _)) = _
  rw [singularCohomologyRingVsIntEquiv_cup_intToRing X (ZMod ℓ) h]
  simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply]
  let cα := (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ZMod ℓ))).moduleCatCyclesMk (reduceCochainZMod X ℓ p α) (p + 1) (by simp)
    (by obtain ⟨β, hβ⟩ := hα; rw [reduceCochainZMod_d, hβ, reduceCochainZMod_nsmul_eq_zero])
  let cζ := (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk ζ (q + 1) (by simp) hζ
  have hcupπ := TopCat.singularCup_homologyπ X ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv
    (ρ_ (ModuleCat.of ℤ (ZMod ℓ))).hom p q n h cα cζ
  refine hcupπ.trans ?_
  congr 1
  apply (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ZMod ℓ))).moduleCat_iCycles_injective n
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  apply (cochainEvalM X ℓ n).injective
  funext s
  have hL : cochainEvalM X ℓ n
      ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ (ZMod ℓ))).iCycles n
        (TauCeti.ChainComplex.cupCycles ℤ (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ ℤ)).inv)
          (ρ_ (ModuleCat.of ℤ (ZMod ℓ))).hom p q n h cα cζ)) s =
      ((cochainEvalZ X p α
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) : ℤ) :
          ZMod ℓ) *
        ((cochainEvalZ X q ζ
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) : ℤ) :
          ZMod ℓ) := by
    let φ' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).X p ⟶
        ModuleCat.of ℤ (ZMod ℓ) :=
      (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))).iCycles p cα
    let ψ' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).X q ⟶
        𝟙_ (ModuleCat.{0} ℤ) :=
      (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).iCycles q cζ
    have hStep : cochainEvalM X ℓ n
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
          (ModuleCat.of ℤ (ZMod ℓ))).iCycles n
          (TauCeti.ChainComplex.cupCycles ℤ
            (X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ ℤ)).inv)
            (ρ_ (ModuleCat.of ℤ (ZMod ℓ))).hom p q n h cα cζ)) s =
        ((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) s ≫
          TauCeti.ChainComplex.cupCochain ℤ
            (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv)
            (ρ_ (ModuleCat.of ℤ (ZMod ℓ))).hom p q n h φ' ψ') 1 := by
      change TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ (ZMod ℓ)) (TopCat.toSSet.obj X) n _ s = _
      rw [TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.cochainValuesEquiv_apply,
        ← ModuleCat.comp_apply]
      rfl
    rw [hStep, TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal,
      ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
      ModuleCat.comp_apply, ModuleCat.comp_apply]
    have h1 : ConcreteCategory.hom φ'
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) 1) =
        ((cochainEvalZ X p α
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) : ℤ) :
          ZMod ℓ) := by
      rw [← TauCeti.cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ (ZMod ℓ)) (TopCat.toSSet.obj X) p]
      dsimp only [φ', cα]
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
      exact cochainEvalM_reduceCochainZMod X ℓ p α _
    have h2 : ConcreteCategory.hom ψ'
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) 1) =
        cochainEvalZ X q ζ
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) := by
      rw [← TauCeti.cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) q]
      dsimp only [ψ', cζ]
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
      rfl
    rw [h1, h2, zsmul_eq_mul, mul_comm]
  have hR : cochainEvalM X ℓ n
      (reduceCochainZMod X ℓ n (intCupCochain X p q n h α ζ)) s =
      ((cochainEvalZ X p α
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) : ℤ) :
          ZMod ℓ) *
        ((cochainEvalZ X q ζ
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) : ℤ) :
          ZMod ℓ) := by
    rw [cochainEvalM_reduceCochainZMod]
    change ((TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n
      (intCupCochain X p q n h α ζ) s : ℤ) : ZMod ℓ) = _
    rw [cochainValuesEquiv_intCupCochain, Int.cast_mul]
    rfl
  exact hL.trans hR.symm

/-- **Cup Product Compatibility on the Left (`[ζ]_ℓ ⌣ [α mod ℓ] = [(ζ ⌣ α) mod ℓ]`)**
(`\label{lem:sct-aec-mod-cup-left}`). -/
theorem cocycle_cup_modPrimeClassOfCochain (X : TopCat.{0}) (ℓ p q n : ℕ) (h : p + q = n)
    (ζ : (X.singularCochainComplex mZ ℤ mZ).X p)
    (hζ : (X.singularCochainComplex mZ ℤ mZ).d p (p + 1) ζ = 0)
    (α : (X.singularCochainComplex mZ ℤ mZ).X q)
    (hα : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d q (q + 1) α = ℓ • β)
    (hcup : ∃ γ, (X.singularCochainComplex mZ ℤ mZ).d n (n + 1)
      (intCupCochain X p q n h ζ α) = ℓ • γ) :
    X.singularCup (ZMod ℓ) (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h
        (singularCohomologyIntToRing X (ZMod ℓ) p
          ((X.singularCochainComplex mZ ℤ mZ).homologyπ p
            ((X.singularCochainComplex mZ ℤ mZ).moduleCatCyclesMk ζ (p + 1) (by simp) hζ)))
        (modPrimeClassOfCochain X ℓ q α hα) =
      modPrimeClassOfCochain X ℓ n (intCupCochain X p q n h ζ α) hcup := by
  let e := singularCohomologyRingVsIntEquiv X (ZMod ℓ) n
  apply e.injective
  let C_Z := X.singularCochainComplex mZ ℤ mZ
  let C_M := X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))
  let C_R := X.singularCochainComplex (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ)
    (ModuleCat.of (ZMod ℓ) (ZMod ℓ))
  have hdα : C_M.d q (q + 1) (reduceCochainZMod X ℓ q α) = 0 := by
    obtain ⟨β, hβ⟩ := hα
    rw [reduceCochainZMod_d, hβ, reduceCochainZMod_nsmul_eq_zero]
  have hdζ : C_M.d p (p + 1) (reduceCochainZMod X ℓ p ζ) = 0 := by
    rw [reduceCochainZMod_d, hζ, reduceCochainZMod_zero]
  have hA : singularCohomologyIntToRing X (ZMod ℓ) p
        (C_Z.homologyπ p (C_Z.moduleCatCyclesMk ζ (p + 1) (by simp) hζ)) =
      C_R.homologyπ p (intToRingCycle X (ZMod ℓ) p
        (C_M.moduleCatCyclesMk (reduceCochainZMod X ℓ p ζ) (p + 1) (by simp) hdζ)) := by
    apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) p).injective
    rw [← modPrimeClassOfCochain_of_cocycle X ℓ p ζ hζ ⟨0, by rw [hζ, smul_zero]⟩]
    simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply]
    rw [singularCohomologyRingVsIntEquiv_homologyπ]
    congr 1
    apply C_M.moduleCat_iCycles_injective p
    dsimp only [C_M, ringToIntCycle, intToRingCycle]
    simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]
  have hB : modPrimeClassOfCochain X ℓ q α hα =
      C_R.homologyπ q (intToRingCycle X (ZMod ℓ) q
        (C_M.moduleCatCyclesMk (reduceCochainZMod X ℓ q α) (q + 1) (by simp) hdα)) := by
    apply (singularCohomologyRingVsIntEquiv X (ZMod ℓ) q).injective
    simp only [modPrimeClassOfCochain, LinearEquiv.apply_symm_apply]
    rw [singularCohomologyRingVsIntEquiv_homologyπ]
    congr 1
    apply C_M.moduleCat_iCycles_injective q
    dsimp only [C_M, ringToIntCycle, intToRingCycle]
    simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]
  rw [hA, hB]
  let cRζ := intToRingCycle X (ZMod ℓ) p
    (C_M.moduleCatCyclesMk (reduceCochainZMod X ℓ p ζ) (p + 1) (by simp) hdζ)
  let cRα := intToRingCycle X (ZMod ℓ) q
    (C_M.moduleCatCyclesMk (reduceCochainZMod X ℓ q α) (q + 1) (by simp) hdα)
  have hcupπ := TopCat.singularCup_homologyπ X (ZMod ℓ)
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h cRζ cRα
  refine (congrArg e hcupπ).trans ?_
  have hLHS : e ((TopCat.singularCochainComplex (𝟙_ (ModuleCat.{0} (ZMod ℓ))) (ZMod ℓ)
        (𝟙_ (ModuleCat.{0} (ZMod ℓ))) X).homologyπ n
        (TauCeti.ChainComplex.cupCycles (ZMod ℓ)
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv)
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h cRζ cRα)) =
      C_M.homologyπ n (ringToIntCycle X (ZMod ℓ) n
        (TauCeti.ChainComplex.cupCycles (ZMod ℓ)
          (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv)
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h cRζ cRα)) :=
    singularCohomologyRingVsIntEquiv_homologyπ X (ZMod ℓ) n _
  rw [hLHS]
  simp only [e, modPrimeClassOfCochain, LinearEquiv.apply_symm_apply]
  congr 1
  apply C_M.moduleCat_iCycles_injective n
  dsimp only [C_M]
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  apply (cochainEvalM X ℓ n).injective
  funext s
  have h1 : cochainEvalM X ℓ n
      ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))).iCycles n
        (ringToIntCycle X (ZMod ℓ) n
          (TauCeti.ChainComplex.cupCycles (ZMod ℓ)
            (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv)
            (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h cRζ cRα))) s =
      ((cochainEvalZ X p ζ
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) : ℤ) :
          ZMod ℓ) *
        ((cochainEvalZ X q α
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) : ℤ) :
          ZMod ℓ) := by
    let φR' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).X p ⟶
        𝟙_ (ModuleCat.{0} (ZMod ℓ)) := C_R.iCycles p cRζ
    let ψR' : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).X q ⟶
        𝟙_ (ModuleCat.{0} (ZMod ℓ)) := C_R.iCycles q cRα
    have hStep : cochainEvalM X ℓ n
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod ℓ))).iCycles n
          (ringToIntCycle X (ZMod ℓ) n
            (TauCeti.ChainComplex.cupCycles (ZMod ℓ)
              (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv)
              (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h cRζ cRα))) s =
        ((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} (ZMod ℓ))) s ≫
          TauCeti.ChainComplex.cupCochain (ZMod ℓ)
            (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv)
            (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom p q n h φR' ψR') 1 := by
      change TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ (ZMod ℓ)) (TopCat.toSSet.obj X) n _ s = _
      simp only [ringToIntCycle]
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk, cochainValuesEquiv_toIntCochain,
        TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.cochainValuesEquiv_apply,
        ← ModuleCat.comp_apply]
      rfl
    rw [hStep, TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal]
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    have hEvalζ : ConcreteCategory.hom φR'
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ))
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) 1) =
        ((cochainEvalZ X p ζ
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) : ℤ) :
          ZMod ℓ) := by
      rw [← TauCeti.cochainValuesEquiv_apply (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ))
        (TopCat.toSSet.obj X) p]
      dsimp only [φR', C_R, cRζ, intToRingCycle]
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk, cochainValuesEquiv_toIntCochain_symm,
        HomologicalComplex.iCycles_moduleCatCyclesMk]
      exact cochainEvalM_reduceCochainZMod X ℓ p ζ _
    have hEvalα : ConcreteCategory.hom ψR'
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ))
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) 1) =
        ((cochainEvalZ X q α
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) : ℤ) :
          ZMod ℓ) := by
      rw [← TauCeti.cochainValuesEquiv_apply (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ))
        (TopCat.toSSet.obj X) q]
      dsimp only [ψR', C_R, cRα, intToRingCycle]
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk, cochainValuesEquiv_toIntCochain_symm,
        HomologicalComplex.iCycles_moduleCatCyclesMk]
      exact cochainEvalM_reduceCochainZMod X ℓ q α _
    rw [hEvalζ, hEvalα, smul_eq_mul]
  have h2 : cochainEvalM X ℓ n
      (reduceCochainZMod X ℓ n (intCupCochain X p q n h ζ α)) s =
      ((cochainEvalZ X p ζ
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) : ℤ) :
          ZMod ℓ) *
        ((cochainEvalZ X q α
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) : ℤ) :
          ZMod ℓ) := by
    rw [cochainEvalM_reduceCochainZMod]
    change ((TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n
      (intCupCochain X p q n h ζ α) s : ℤ) : ZMod ℓ) = _
    rw [cochainValuesEquiv_intCupCochain, Int.cast_mul]
    rfl
  exact h1.trans h2.symm

end ModPrimeCochains

/-! ### 2. Canonical `adamsOddClassOfHomotopy`, `adamsEqOddClass`, and Key Laws -/

section AdamsOddClasses

private lemma exists_buChernCocycle (k : ℕ) :
    ∃ ζ : (complexBU.singularCochainComplex mZ ℤ mZ).cycles (2 * k),
      (complexBU.singularCochainComplex mZ ℤ mZ).homologyπ (2 * k) ζ = buChernClass k :=
  (complexBU.singularCochainComplex mZ ℤ mZ).moduleCat_homologyπ_surjective (2 * k) (buChernClass k)

/-- Fixed integral singular cocycle representing `buChernClass k` on `complexBU`
(`\label{def:sct-aec-chern-cocycle}`). -/
def buChernCocycle (k : ℕ) : (complexBU.singularCochainComplex mZ ℤ mZ).X (2 * k) :=
  (complexBU.singularCochainComplex mZ ℤ mZ).iCycles (2 * k) (exists_buChernCocycle k).choose

theorem d_buChernCocycle (k : ℕ) :
    (complexBU.singularCochainComplex mZ ℤ mZ).d (2 * k) (2 * k + 1) (buChernCocycle k) = 0 := by
  unfold buChernCocycle
  exact HomologicalComplex.moduleCat_d_iCycles_apply _ (2 * k) (2 * k + 1) _

theorem homologyπ_buChernCocycle (k : ℕ) :
    (complexBU.singularCochainComplex mZ ℤ mZ).homologyπ (2 * k)
        ((complexBU.singularCochainComplex mZ ℤ mZ).moduleCatCyclesMk
          (buChernCocycle k) (2 * k + 1) (by simp) (d_buChernCocycle k)) =
      buChernClass k := by
  have hcyc : (complexBU.singularCochainComplex mZ ℤ mZ).moduleCatCyclesMk
        (buChernCocycle k) (2 * k + 1) (by simp) (d_buChernCocycle k) =
      (exists_buChernCocycle k).choose := by
    apply (complexBU.singularCochainComplex mZ ℤ mZ).moduleCat_iCycles_injective (2 * k)
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; rfl
  rw [hcyc]
  exact (exists_buChernCocycle k).choose_spec

private lemma exists_buAdamsCoboundary (q : ℕ) (hq : 2 ≤ q) (r m : ℕ) :
    ∃ η : (complexBU.singularCochainComplex mZ ℤ mZ).X (2 * m + 1),
      (complexBU.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * (m + 1)) η =
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (adamsPsiIter q (by omega) r)).f (2 * (m + 1)) (buChernCocycle (m + 1)) -
          (((q ^ r : ℕ) ^ (m + 1) : ℕ) • buChernCocycle (m + 1)) := by
  let C := complexBU.singularCochainComplex mZ ℤ mZ
  let z : C.X (2 * (m + 1)) :=
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsiIter q (by omega) r)).f (2 * (m + 1)) (buChernCocycle (m + 1)) -
      (((q ^ r : ℕ) ^ (m + 1) : ℕ) • buChernCocycle (m + 1))
  have hz : C.d (2 * (m + 1)) (2 * (m + 1) + 1) z = 0 := by
    dsimp only [C, z]
    rw [map_sub, map_nsmul, d_buChernCocycle (m + 1), smul_zero, sub_zero]
    have hcomm := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsiIter q (by omega) r)) (2 * (m + 1)) (2 * (m + 1) + 1) (buChernCocycle (m + 1))
    rw [d_buChernCocycle, map_zero] at hcomm
    exact hcomm
  let zc : C.cycles (2 * (m + 1)) := C.moduleCatCyclesMk z (2 * (m + 1) + 1) (by simp) hz
  have hπ0 : C.homologyπ (2 * (m + 1)) zc = 0 := by
    let c₀ : C.cycles (2 * (m + 1)) := (exists_buChernCocycle (m + 1)).choose
    have hzc : zc =
        (HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ)
          (M := mZ) (adamsPsiIter q (by omega) r)) (2 * (m + 1))) c₀ -
          (((q ^ r : ℕ) ^ (m + 1) : ℕ) • c₀) := by
      apply C.moduleCat_iCycles_injective (2 * (m + 1))
      simp only [zc, map_sub, map_nsmul, HomologicalComplex.iCycles_moduleCatCyclesMk,
        HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, z, buChernCocycle, c₀]
      rfl
    rw [hzc, map_sub, map_nsmul, ← HomologicalComplex.moduleCat_homologyMap_homologyπ,
      (exists_buChernCocycle (m + 1)).choose_spec]
    change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (adamsPsiIter q (by omega) r) (2 * (m + 1)) (buChernClass (m + 1)) -
      (((q ^ r : ℕ) ^ (m + 1) : ℕ) • buChernClass (m + 1)) = 0
    rw [singularCohomologyMap_adamsPsiIter_buChernClass (by omega) r (m + 1), ← natCast_zsmul]
    push_cast
    exact sub_self _
  have hprev : (ComplexShape.up ℕ).prev (2 * (m + 1)) = 2 * m + 1 := by
    change (ComplexShape.up ℕ).prev (2 * m + 2) = 2 * m + 1; simp
  obtain ⟨η, hη⟩ := (C.moduleCat_homologyπ_eq_zero_iff (m := 2 * m + 1) hprev zc).mp hπ0
  refine ⟨η, ?_⟩
  have h1 := congrArg (C.iCycles (2 * (m + 1))) hη
  simpa only [zc, C.iCycles_moduleCatCyclesMk, C.moduleCat_iCycles_toCycles_apply] using h1

/-- Fixed integral cochain `η_{m+1} ∈ C^{2*m+1}(complexBU; ℤ)` with
`d(η_{m+1}) = (ψ^Q)^*(ζ_{m+1}) - Q^{m+1} • ζ_{m+1}` (`\label{def:sct-aec-adams-cobdry}`). -/
def buAdamsCoboundary (q : ℕ) (hq : 2 ≤ q) (r m : ℕ) :
    (complexBU.singularCochainComplex mZ ℤ mZ).X (2 * m + 1) :=
  (exists_buAdamsCoboundary q hq r m).choose

theorem d_buAdamsCoboundary (q : ℕ) (hq : 2 ≤ q) (r m : ℕ) :
    (complexBU.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * (m + 1))
        (buAdamsCoboundary q hq r m) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
          (adamsPsiIter q (by omega) r)).f (2 * (m + 1)) (buChernCocycle (m + 1)) -
        (((q ^ r : ℕ) ^ (m + 1) : ℕ) • buChernCocycle (m + 1)) :=
  (exists_buAdamsCoboundary q hq r m).choose_spec

/-- Integral transgressed `(2*m+1)`-cochain `α_{m+1}(H) := P_H(ζ_{m+1}) - f^*(η_{m+1})`
associated to a homotopy `H : f ≫ (ψ^q)^r ≃ f` (`\label{def:sct-aec-alpha}`). -/
def adamsOddCochain {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q) {r : ℕ} (m : ℕ)
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    (X.singularCochainComplex mZ ℤ mZ).X (2 * m + 1) :=
  prismCochain H (2 * m + 1) (buChernCocycle (m + 1)) -
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (2 * m + 1)
      (buAdamsCoboundary q hq r m)

theorem prismCochain_buChernCocycle_eq_adamsOddCochain_add {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q)
    {r : ℕ} (m : ℕ) {f : X ⟶ complexBU}
    (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    prismCochain H (2 * m + 1) (buChernCocycle (m + 1)) =
      adamsOddCochain hq m H +
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (2 * m + 1)
          (buAdamsCoboundary q hq r m) := by
  unfold adamsOddCochain; abel

/-- Exact coboundary of `adamsOddCochain`: `d(α_{m+1}(H)) = ((q^r)^{m+1} - 1) • f^*(ζ_{m+1})`
(`\label{lem:sct-aec-d-alpha}`). -/
theorem d_adamsOddCochain {X : TopCat.{0}} {q : ℕ} (hq : 2 ≤ q) {r : ℕ} (m : ℕ)
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    (X.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * (m + 1)) (adamsOddCochain hq m H) =
      (((q ^ r : ℕ) ^ (m + 1) - 1) •
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (2 * (m + 1))
          (buChernCocycle (m + 1))) := by
  unfold adamsOddCochain
  rw [map_sub]
  have hd1 : (X.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * (m + 1))
      (prismCochain H (2 * m + 1) (buChernCocycle (m + 1))) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
        (f ≫ adamsPsiIter q (by omega) r)).f (2 * (m + 1)) (buChernCocycle (m + 1)) -
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (2 * (m + 1))
        (buChernCocycle (m + 1)) :=
    d_prismCochain_of_cocycle H (2 * m + 1) (buChernCocycle (m + 1)) (d_buChernCocycle (m + 1))
  rw [hd1]
  have hcomm := HomologicalComplex.Hom.comm_apply
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f)
    (2 * m + 1) (2 * (m + 1)) (buAdamsCoboundary q hq r m)
  rw [hcomm, d_buAdamsCoboundary q hq r m, map_sub, map_nsmul,
    TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  have hle : 1 ≤ (q ^ r) ^ (m + 1) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  have hsub : ((q ^ r) ^ (m + 1) - 1) •
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (2 * (m + 1))
          (buChernCocycle (m + 1)) =
      ((q ^ r) ^ (m + 1)) •
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (2 * (m + 1))
          (buChernCocycle (m + 1)) -
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (2 * (m + 1))
        (buChernCocycle (m + 1)) := by
    rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_sub hle, Nat.cast_one, sub_zsmul, one_zsmul,
      sub_eq_add_neg]
  rw [hsub]
  abel

private lemma dvd_pow_sub_one_of_dvd {a ℓ k : ℕ} (h : ℓ ∣ a - 1) :
    ℓ ∣ a ^ k - 1 := by
  have h1 := Nat.sub_dvd_pow_sub_pow a 1 k
  rw [one_pow] at h1
  exact dvd_trans h h1

/-- Cast a `TopCat.Homotopy` along categorical endpoint equalities. -/
def homotopyCast {X Y : TopCat.{0}} {f₀ f₁ g₀ g₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ g₀) (hf : f₀ = f₁) (hg : g₀ = g₁) : TopCat.Homotopy f₁ g₁ :=
  H.cast (congrArg TopCat.Hom.hom hf) (congrArg TopCat.Hom.hom hg)

@[simp] theorem homotopyCast_apply {X Y : TopCat.{0}} {f₀ f₁ g₀ g₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ g₀) (hf : f₀ = f₁) (hg : g₀ = g₁) (p : unitInterval × X) :
    homotopyCast H hf hg p = H p := by
  unfold homotopyCast; rfl

@[simp] theorem prismCochain_homotopyCast {X Y : TopCat.{0}} {f₀ f₁ g₀ g₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ g₀) (hf : f₀ = f₁) (hg : g₀ = g₁) (n : ℕ)
    (φ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 1)) :
    prismCochain (homotopyCast H hf hg) n φ = prismCochain H n φ :=
  prismCochain_cast H hf hg n φ

/-- Canonical mod-`ℓ` odd cohomology class `e_{m+1}(H) ∈ H^{2*m+1}(X; ZMod ℓ)` attached to a
homotopy `H : f ≫ (ψ^q)^r ≃ f` (`q ≥ 2`, `ℓ ∣ q^r - 1`)
(`\label{def:sct-aec-odd-class-homotopy}`). -/
def adamsOddClassOfHomotopy {X : TopCat.{0}} (q : ℕ) (hq : 2 ≤ q) (r ℓ : ℕ)
    (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ)
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    X.singularCohomology (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ)
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (2 * m + 1) :=
  modPrimeClassOfCochain X ℓ (2 * m + 1) (adamsOddCochain hq m H) <| by
    obtain ⟨t, ht⟩ := dvd_pow_sub_one_of_dvd (k := m + 1) hℓ
    refine ⟨t • (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f
      (2 * (m + 1)) (buChernCocycle (m + 1)), ?_⟩
    change (X.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * (m + 1))
      (adamsOddCochain hq m H) = _
    rw [d_adamsOddCochain hq m H, ht, mul_nsmul']

theorem adamsOddClassOfHomotopy_eq_modPrimeClass {X : TopCat.{0}} (q : ℕ) (hq : 2 ≤ q)
    (r ℓ : ℕ) (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ) {f : X ⟶ complexBU}
    (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f)
    (hdiv : ∃ β, (X.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * m + 1 + 1)
      (adamsOddCochain hq m H) = ℓ • β) :
    adamsOddClassOfHomotopy q hq r ℓ hℓ m H =
      modPrimeClassOfCochain X ℓ (2 * m + 1) (adamsOddCochain hq m H) hdiv := by
  unfold adamsOddClassOfHomotopy; rfl

/-- Precomposition naturality of `adamsOddClassOfHomotopy` (`\label{lem:sct-aec-odd-nat}`). -/
theorem singularCohomologyMap_adamsOddClassOfHomotopy {W X : TopCat.{0}} (u : W ⟶ X)
    (q : ℕ) (hq : 2 ≤ q) (r ℓ : ℕ) (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ)
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) u (2 * m + 1)
        (adamsOddClassOfHomotopy q hq r ℓ hℓ m H) =
      adamsOddClassOfHomotopy q hq r ℓ hℓ m
        (homotopyCast (homotopyWhiskerLeft u H) (Category.assoc u f _).symm rfl) := by
  rw [adamsOddClassOfHomotopy, singularCohomologyMap_modPrimeClassOfCochain]
  · congr 1
    unfold adamsOddCochain
    rw [map_sub, ← prismCochain_whiskerLeft, prismCochain_homotopyCast,
      TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  · obtain ⟨t, ht⟩ := dvd_pow_sub_one_of_dvd (k := m + 1) hℓ
    refine ⟨t • (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (u ≫ f)).f
      (2 * (m + 1)) (buChernCocycle (m + 1)), ?_⟩
    change (W.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * (m + 1)) _ = _
    have hcomm := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u)
      (2 * m + 1) (2 * (m + 1)) (adamsOddCochain hq m H)
    rw [hcomm, d_adamsOddCochain hq m H, map_nsmul, ht, mul_nsmul',
      TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply]

/-- Canonical homotopy `adamsEqProj q hq r ≫ (ψ^q)^r ≃ adamsEqProj q hq r` on `adamsEqSpace q hq r`
(`\label{def:sct-aec-eq-homotopy}`). -/
def adamsEqHomotopy (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    TopCat.Homotopy (adamsEqProj q hq r ≫ adamsPsiIter q (by omega) r) (adamsEqProj q hq r) where
  toFun p := p.2.path p.1
  continuous_toFun := continuous_eval.comp
    (((continuous_homotopyEqualizer_path _).comp continuous_snd).prodMk continuous_fst)
  map_zero_left p := p.source
  map_one_left p := p.target

/-- Universal lift into `adamsEqSpace q hq r` from `(f : X ⟶ complexBU, H : f ≫ ψ^Q ≃ f)`
(`\label{def:sct-aec-eq-lift}`). -/
def adamsEqSpaceLift {X : TopCat.{0}} (q : ℕ) (hq : 2 ≤ q) (r : ℕ)
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    X ⟶ adamsEqSpace q hq r :=
  TopCat.ofHom ⟨fun x ↦
    ⟨f x, ⟨fun t ↦ H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero x, H.apply_one x⟩, by
    refine continuous_homotopyEqualizer_mk _ _ f.hom.continuous ?_
    exact ContinuousMap.continuous_of_continuous_uncurry _
      (H.continuous.comp (continuous_snd.prodMk continuous_fst))⟩

@[simp] theorem adamsEqSpaceLift_proj {X : TopCat.{0}} (q : ℕ) (hq : 2 ≤ q) (r : ℕ)
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    adamsEqSpaceLift q hq r H ≫ adamsEqProj q hq r = f :=
  TopCat.ext fun _ ↦ rfl

theorem homotopyWhiskerLeft_adamsEqSpaceLift {X : TopCat.{0}} (q : ℕ) (hq : 2 ≤ q) (r : ℕ)
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    homotopyCast (homotopyWhiskerLeft (adamsEqSpaceLift q hq r H) (adamsEqHomotopy q hq r))
        (by rw [← Category.assoc, adamsEqSpaceLift_proj]) (adamsEqSpaceLift_proj q hq r H) = H := by
  ext ⟨t, x⟩
  rw [homotopyCast_apply]
  rfl

/-- **Canonical Mod-`ℓ` Odd Cohomology Class `e_{m+1} ∈ H^{2*m+1}(adamsEqSpace q hq r; ZMod ℓ)`**
for `q ≥ 2`, `ℓ ∣ q^r - 1` (`\label{def:sct-aec-eq-odd-class}`). -/
def adamsEqOddClass (q : ℕ) (hq : 2 ≤ q) (r ℓ : ℕ) (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ) :
    (adamsEqSpace q hq r).singularCohomology (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ)
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (2 * m + 1) :=
  adamsOddClassOfHomotopy q hq r ℓ hℓ m (adamsEqHomotopy q hq r)

/-- Pulling back `adamsEqOddClass` along any `g : X ⟶ adamsEqSpace q hq r` recovers
`adamsOddClassOfHomotopy` on the induced homotopy `g ◁ adamsEqHomotopy`
(`\label{thm:sct-aec-eq-pullback}`). -/
theorem singularCohomologyMap_adamsEqOddClass {X : TopCat.{0}}
    (q : ℕ) (hq : 2 ≤ q) (r ℓ : ℕ) (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ)
    (g : X ⟶ adamsEqSpace q hq r) :
    TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) g (2 * m + 1)
        (adamsEqOddClass q hq r ℓ hℓ m) =
      adamsOddClassOfHomotopy q hq r ℓ hℓ m
        (homotopyCast (homotopyWhiskerLeft g (adamsEqHomotopy q hq r))
          (Category.assoc g _ _).symm rfl) :=
  singularCohomologyMap_adamsOddClassOfHomotopy g q hq r ℓ hℓ m (adamsEqHomotopy q hq r)

/-- Pulling back `adamsEqOddClass` along `adamsEqSpaceLift q hq r H` recovers
`adamsOddClassOfHomotopy q hq r ℓ hℓ m H` (`\label{thm:sct-aec-eq-pullback}`). -/
theorem singularCohomologyMap_adamsEqSpaceLift_adamsEqOddClass {X : TopCat.{0}}
    (q : ℕ) (hq : 2 ≤ q) (r ℓ : ℕ) (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ)
    {f : X ⟶ complexBU} (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f) :
    TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (adamsEqSpaceLift q hq r H) (2 * m + 1)
        (adamsEqOddClass q hq r ℓ hℓ m) =
      adamsOddClassOfHomotopy q hq r ℓ hℓ m H := by
  rw [singularCohomologyMap_adamsEqOddClass]
  have hEq : adamsEqSpaceLift q hq r H ≫ adamsEqProj q hq r = f := adamsEqSpaceLift_proj q hq r H
  refine Eq.trans ?_ (congrArg (adamsOddClassOfHomotopy q hq r ℓ hℓ m)
    (homotopyWhiskerLeft_adamsEqSpaceLift q hq r H))
  cases hEq
  rfl

/-- **Homotopy-Difference Integral Cocycle & Extension-Killing Invariance Theorem**:
if `ι : X ⟶ X_L`, `σ_L : X_L ⟶ X_L` satisfies `ι ≫ σ_L = ι`, and `ι^* = 0` on
`H^{2*m+1}(X_L; ℤ) → H^{2*m+1}(X; ℤ)`, then ANY two homotopies `H₁ : f₁ ≫ ψ^Q ≃ σ_L ≫ f₁` and
`H₂ : f₂ ≫ ψ^Q ≃ σ_L ≫ f₂` on `X_L` connected by `J : f₁ ≃ f₂` restrict along `ι` to the EXACT
SAME mod-`ℓ` odd class `adamsOddClassOfHomotopy` on `X` (`\label{thm:sct-aec-ext-kill}`). -/
theorem adamsOddClassOfHomotopy_eq_of_ext_kill {X X_L : TopCat.{0}} (ι : X ⟶ X_L)
    (σ_L : X_L ⟶ X_L) (hισ : ι ≫ σ_L = ι)
    (q : ℕ) (hq : 2 ≤ q) (r ℓ : ℕ) (hℓ : ℓ ∣ q ^ r - 1) (m : ℕ)
    (hKill : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) ι (2 * m + 1) = 0)
    {f₁ f₂ : X_L ⟶ complexBU} (J : TopCat.Homotopy f₁ f₂)
    (H₁ : TopCat.Homotopy (f₁ ≫ adamsPsiIter q (by omega) r) (σ_L ≫ f₁))
    (H₂ : TopCat.Homotopy (f₂ ≫ adamsPsiIter q (by omega) r) (σ_L ≫ f₂)) :
    adamsOddClassOfHomotopy q hq r ℓ hℓ m
        (homotopyCast (homotopyWhiskerLeft ι H₁) (Category.assoc ι f₁ _).symm
          (by rw [← Category.assoc, hισ])) =
      adamsOddClassOfHomotopy q hq r ℓ hℓ m
        (homotopyCast (homotopyWhiskerLeft ι H₂) (Category.assoc ι f₂ _).symm
          (by rw [← Category.assoc, hισ])) := by
  let ψ := adamsPsiIter q (by omega) r
  let ζ := buChernCocycle (m + 1)
  let η := buAdamsCoboundary q hq r m
  let H₁' := homotopyCast (homotopyWhiskerLeft ι H₁) (Category.assoc ι f₁ ψ).symm
    (by rw [← Category.assoc, hισ])
  let H₂' := homotopyCast (homotopyWhiskerLeft ι H₂) (Category.assoc ι f₂ ψ).symm
    (by rw [← Category.assoc, hισ])
  let ω_L : (X_L.singularCochainComplex mZ ℤ mZ).X (2 * m + 1) :=
    prismCochain H₁ (2 * m + 1) ζ - prismCochain H₂ (2 * m + 1) ζ -
      prismCochain (homotopyWhiskerRight J ψ) (2 * m + 1) ζ +
      prismCochain (homotopyWhiskerLeft σ_L J) (2 * m + 1) ζ
  have hω_L : (X_L.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * (m + 1)) ω_L = 0 := by
    simp only [ω_L, map_add, map_sub]
    change (X_L.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * m + 1 + 1) _ -
      (X_L.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * m + 1 + 1) _ -
      (X_L.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * m + 1 + 1) _ +
      (X_L.singularCochainComplex mZ ℤ mZ).d (2 * m + 1) (2 * m + 1 + 1) _ = 0
    rw [d_prismCochain_of_cocycle H₁ (2 * m + 1) ζ (d_buChernCocycle (m + 1)),
      d_prismCochain_of_cocycle H₂ (2 * m + 1) ζ (d_buChernCocycle (m + 1)),
      d_prismCochain_of_cocycle (homotopyWhiskerRight J ψ) (2 * m + 1) ζ
        (d_buChernCocycle (m + 1)),
      d_prismCochain_of_cocycle (homotopyWhiskerLeft σ_L J) (2 * m + 1) ζ
        (d_buChernCocycle (m + 1))]
    abel
  let CL := X_L.singularCochainComplex mZ ℤ mZ
  let CX := X.singularCochainComplex mZ ℤ mZ
  let ωc : CL.cycles (2 * m + 1) := CL.moduleCatCyclesMk ω_L (2 * (m + 1)) (by simp; omega) hω_L
  have hιπ0 : CX.homologyπ (2 * m + 1)
      (HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ)
        (M := mZ) ι) (2 * m + 1) ωc) = 0 := by
    rw [← HomologicalComplex.moduleCat_homologyMap_homologyπ]
    change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) ι (2 * m + 1)
      (CL.homologyπ (2 * m + 1) ωc) = 0
    rw [hKill]; rfl
  obtain ⟨β, hβ⟩ := (CX.moduleCat_homologyπ_eq_zero_iff (m := 2 * m) (by simp) _).mp hιπ0
  have hι_ω : (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ι).f (2 * m + 1)
      ω_L = CX.d (2 * m) (2 * m + 1) β := by
    have h1 := congrArg (CX.iCycles (2 * m + 1)) hβ
    dsimp only [ωc, CX, CL] at h1 ⊢
    simpa only [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] using h1.symm
  let J' := homotopyWhiskerLeft ι J
  have hJ'_left : homotopyWhiskerLeft ι (homotopyWhiskerLeft σ_L J) =
      homotopyCast J' (by rw [← Category.assoc, hισ]) (by rw [← Category.assoc, hισ]) := by
    ext ⟨t, x⟩
    rw [homotopyCast_apply]
    change J (t, σ_L (ι x)) = J (t, ι x)
    have hx : σ_L (ι x) = ι x := congrArg (fun g : X ⟶ X_L ↦ g x) hισ
    rw [hx]
  have hJ'_right : homotopyWhiskerLeft ι (homotopyWhiskerRight J ψ) =
      homotopyCast (homotopyWhiskerRight J' ψ) (Category.assoc ι f₁ ψ).symm
        (Category.assoc ι f₂ ψ).symm := by
    ext ⟨t, x⟩
    rw [homotopyCast_apply]
    rfl
  have hJ_dη : CX.d (2 * m) (2 * m + 1) (prismCochain J' (2 * m) η) +
      prismCochain J' (2 * m + 1) ((complexBU.singularCochainComplex mZ ℤ mZ).d (2 * m + 1)
        (2 * (m + 1)) η) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₁)).f (2 * m + 1) η -
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₂)).f (2 * m + 1) η :=
    d_prismCochain_add_prismCochain_d J' (2 * m) η
  have hJ_ψ : prismCochain (homotopyWhiskerRight J' ψ) (2 * m + 1) ζ -
      prismCochain J' (2 * m + 1) ζ =
      (((q ^ r) ^ (m + 1) - 1) • prismCochain J' (2 * m + 1) ζ) +
        prismCochain J' (2 * m + 1) ((complexBU.singularCochainComplex mZ ℤ mZ).d (2 * m + 1)
          (2 * (m + 1)) η) := by
    have hwr : prismCochain (homotopyWhiskerRight J' ψ) (2 * m + 1) ζ =
        prismCochain J' (2 * m + 1)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ψ).f
            (2 * (m + 1)) ζ) :=
      prismCochain_whiskerRight J' ψ (2 * m + 1) ζ
    rw [hwr, d_buAdamsCoboundary q hq r m, map_sub, map_nsmul]
    have hle : 1 ≤ (q ^ r) ^ (m + 1) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have hsub : ((q ^ r) ^ (m + 1) - 1) • prismCochain J' (2 * m + 1) ζ =
        ((q ^ r) ^ (m + 1)) • prismCochain J' (2 * m + 1) ζ - prismCochain J' (2 * m + 1) ζ := by
      rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_sub hle, Nat.cast_one, sub_zsmul, one_zsmul,
        sub_eq_add_neg]
    rw [hsub]; abel
  have hDiff : adamsOddCochain hq m H₁' - adamsOddCochain hq m H₂' =
      CX.d (2 * m) (2 * m + 1) (β - prismCochain J' (2 * m) η) +
        (((q ^ r) ^ (m + 1) - 1) • prismCochain J' (2 * m + 1) ζ) := by
    have hι_eval : (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) ι).f (2 * m + 1)
        ω_L =
        prismCochain H₁' (2 * m + 1) ζ - prismCochain H₂' (2 * m + 1) ζ -
          prismCochain (homotopyWhiskerRight J' ψ) (2 * m + 1) ζ +
          prismCochain J' (2 * m + 1) ζ := by
      simp only [ω_L, map_add, map_sub, ← prismCochain_whiskerLeft, hJ'_left, hJ'_right,
        prismCochain_homotopyCast]
      simp only [H₁', H₂', prismCochain_homotopyCast]
    rw [map_sub, ← hι_ω, hι_eval]
    unfold adamsOddCochain
    have h1 : (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₁)).f
          (2 * m + 1) η -
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₂)).f
          (2 * m + 1) η =
        CX.d (2 * m) (2 * m + 1) (prismCochain J' (2 * m) η) +
          (prismCochain (homotopyWhiskerRight J' ψ) (2 * m + 1) ζ -
            prismCochain J' (2 * m + 1) ζ -
            (((q ^ r) ^ (m + 1) - 1) • prismCochain J' (2 * m + 1) ζ)) := by
      rw [← hJ_dη, hJ_ψ]; abel
    have h2 : (prismCochain H₁' (2 * m + 1) ζ -
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₁)).f
            (2 * m + 1) η) -
        (prismCochain H₂' (2 * m + 1) ζ -
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₂)).f
            (2 * m + 1) η) =
        (prismCochain H₁' (2 * m + 1) ζ - prismCochain H₂' (2 * m + 1) ζ) -
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₁)).f
            (2 * m + 1) η -
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₂)).f
            (2 * m + 1) η) := by
      abel
    rw [h2, h1]; abel
  obtain ⟨t, ht⟩ := dvd_pow_sub_one_of_dvd (k := m + 1) hℓ
  apply sub_eq_zero.mp
  change adamsOddClassOfHomotopy q hq r ℓ hℓ m H₁' -
    adamsOddClassOfHomotopy q hq r ℓ hℓ m H₂' = 0
  rw [adamsOddClassOfHomotopy, adamsOddClassOfHomotopy, ← modPrimeClassOfCochain_sub]
  · simp only [hDiff, ht, mul_nsmul']
    rw [modPrimeClassOfCochain_add]
    · rw [modPrimeClassOfCochain_d_eq_zero, modPrimeClassOfCochain_nsmul_eq_zero, add_zero]
    · exact ⟨0, by
        have hdd := ConcreteCategory.congr_hom
          (CX.d_comp_d (2 * m) (2 * m + 1) (2 * (m + 1))) (β - prismCochain J' (2 * m) η)
        change CX.d (2 * m + 1) (2 * (m + 1)) (CX.d (2 * m) (2 * m + 1) _) = ℓ • 0
        simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply, smul_zero] using hdd⟩
    · exact ⟨CX.d (2 * m + 1) (2 * (m + 1)) (t • prismCochain J' (2 * m + 1) ζ), map_nsmul _ _ _⟩
  · have hdd : CX.d (2 * m + 1) (2 * (m + 1))
        (adamsOddCochain hq m H₁' - adamsOddCochain hq m H₂') =
        ℓ • (t • ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₁)).f
          (2 * (m + 1)) ζ -
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (ι ≫ f₂)).f
          (2 * (m + 1)) ζ)) := by
      rw [map_sub, d_adamsOddCochain hq m H₁', d_adamsOddCochain hq m H₂', ht, mul_nsmul',
        mul_nsmul', smul_sub, smul_sub]
    exact ⟨_, hdd⟩

/-- **Degree-`1` Nonvanishing Criterion**: if `ℓ ≠ 0`, `ℓ ∣ q^r - 1`, and
`((q^r - 1) / ℓ) • f^*(buChernClass 1) ≠ 0` in `H^2(X; ℤ)`, then
`adamsOddClassOfHomotopy q hq r ℓ hℓ 0 H ≠ 0` in `H^1(X; ZMod ℓ)`
(`\label{thm:sct-aec-deg1-ne-zero}`). -/
theorem adamsOddClassOfHomotopy_zero_ne_zero_of_order {X : TopCat.{0}} (q : ℕ) (hq : 2 ≤ q)
    (r ℓ : ℕ) (hℓ0 : ℓ ≠ 0) (hℓ : ℓ ∣ q ^ r - 1) {f : X ⟶ complexBU}
    (H : TopCat.Homotopy (f ≫ adamsPsiIter q (by omega) r) f)
    (hne : ((q ^ r - 1) / ℓ) •
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f 2 (buChernClass 1)) ≠ 0) :
    adamsOddClassOfHomotopy q hq r ℓ hℓ 0 H ≠ 0 := by
  have hmul : ((q ^ r - 1) / ℓ) * ℓ = q ^ r - 1 := Nat.div_mul_cancel hℓ
  have hd : (X.singularCochainComplex mZ ℤ mZ).d 1 2 (adamsOddCochain hq 0 H) =
      (((q ^ r - 1) / ℓ) * ℓ) •
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f 2
          (buChernCocycle 1) := by
    rw [hmul]
    have h0 := d_adamsOddCochain hq 0 H
    change (X.singularCochainComplex mZ ℤ mZ).d 1 2 (adamsOddCochain hq 0 H) =
      ((q ^ r) ^ 1 - 1) • _ at h0
    simpa only [pow_one] using h0
  have hζf : (X.singularCochainComplex mZ ℤ mZ).d 2 3
      ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f 2
        (buChernCocycle 1)) = 0 := by
    have hcomm := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f) 2 3 (buChernCocycle 1)
    rw [d_buChernCocycle 1, map_zero] at hcomm
    exact hcomm
  have hne' : ((q ^ r - 1) / ℓ) •
      ((X.singularCochainComplex mZ ℤ mZ).homologyπ 2
        ((X.singularCochainComplex mZ ℤ mZ).moduleCatCyclesMk
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f 2
            (buChernCocycle 1)) 3 (by simp) hζf)) ≠ 0 := by
    have hEq : (X.singularCochainComplex mZ ℤ mZ).homologyπ 2
        ((X.singularCochainComplex mZ ℤ mZ).moduleCatCyclesMk
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f 2
            (buChernCocycle 1)) 3 (by simp) hζf) =
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) f 2 (buChernClass 1) := by
      rw [← homologyπ_buChernCocycle 1, TopCat.singularCohomologyMap,
        HomologicalComplex.moduleCat_homologyMap_homologyπ]
      congr 1
      apply (X.singularCochainComplex mZ ℤ mZ).moduleCat_iCycles_injective 2
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
        HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
        HomologicalComplex.iCycles_moduleCatCyclesMk]
    rw [hEq]
    exact hne
  exact modPrimeClassOfCochain_ne_zero_of_not_dvd X (n := 0) hℓ0
    (adamsOddCochain hq 0 H) _ hζf hd hne'

private lemma isZero_singularCohomology_grassmannOne_of_odd {D : ℕ} (hD : 1 ≤ D)
    {k : ℕ} (hk : Odd k) :
    IsZero ((TopCat.of (finiteGrassmannian ℂ 1 D)).singularCohomology mZ ℤ mZ k) := by
  obtain ⟨n, rfl⟩ : ∃ n, n + 1 = D := ⟨D - 1, by omega⟩
  have hCP : IsZero ((TopCat.of (ComplexProjectiveSpace n)).singularCohomology mZ ℤ mZ k) :=
    ComplexProjectiveSpace.isZero_singularCohomology_of_odd mZ mZ hk
  exact hCP.of_iso
    (((ComplexProjectiveSpace.grassmannianHomeomorph n).toHomotopyEquiv).singularCohomologyIso
      mZ ℤ mZ k)

/-- **Degree-`m ≥ 1` (`k = m + 1 ≥ 2`) Vanishing for `Gr_1`-Factored Homotopies**:
if `f = L ≫ grassmannToComplexBU hD` on `X`, and `H : f ≫ ψ^Q ≃ f` is concatenated from a
universal homotopy `H_A` on `Gr_1(ℂ^D)` (`incl_D ≫ ψ^Q ≃ pow ≫ incl_{D'}`) and a homotopy `H_B`
INSIDE `Gr_1(ℂ^{D'})` (`L ≫ pow ≃ L ≫ emb`), then `adamsOddClassOfHomotopy q hq r ℓ hℓ m H = 0`
for EVERY `m ≥ 1` (`\label{thm:sct-aec-line-vanish}`). -/
theorem adamsOddClassOfHomotopy_eq_zero_of_lineBundle {X : TopCat.{0}} {D D' : ℕ}
    (hD : 1 ≤ D) (hDD' : D ≤ D')
    (L : X ⟶ TopCat.of (finiteGrassmannian ℂ 1 D))
    (pow : TopCat.of (finiteGrassmannian ℂ 1 D) ⟶ TopCat.of (finiteGrassmannian ℂ 1 D'))
    (q : ℕ) (hq : 2 ≤ q) (r ℓ : ℕ) (hℓ : ℓ ∣ q ^ r - 1) {m : ℕ} (hm : 1 ≤ m)
    (H_A : TopCat.Homotopy
      (TopCat.ofHom (grassmannToComplexBU hD) ≫ adamsPsiIter q (by omega) r)
      (pow ≫ TopCat.ofHom (grassmannToComplexBU (hD.trans hDD'))))
    (H_B : TopCat.Homotopy (L ≫ pow)
      (L ≫ TopCat.ofHom ⟨ambientInclusion hDD', continuous_ambientInclusion (𝕜 := ℂ) hDD'⟩))
    (H : TopCat.Homotopy
      ((L ≫ TopCat.ofHom (grassmannToComplexBU hD)) ≫ adamsPsiIter q (by omega) r)
      (L ≫ TopCat.ofHom (grassmannToComplexBU hD)))
    (hH_eq : H =
      (homotopyCast (homotopyWhiskerLeft L H_A) (Category.assoc L _ _).symm
          (Category.assoc L _ _).symm).trans
        (homotopyCast
          (homotopyWhiskerRight H_B (TopCat.ofHom (grassmannToComplexBU (hD.trans hDD')))) rfl
          (by
            rw [Category.assoc]
            congr 1
            exact TopCat.ext fun V ↦ grassmannToComplexBU_ambientInclusion hD hDD' V))) :
    adamsOddClassOfHomotopy q hq r ℓ hℓ m H = 0 := by
  let ψ := adamsPsiIter q (by omega) r
  let ζ := buChernCocycle (m + 1)
  let η := buAdamsCoboundary q hq r m
  let inclD : TopCat.of (finiteGrassmannian ℂ 1 D) ⟶ complexBU :=
    TopCat.ofHom (grassmannToComplexBU hD)
  let inclD' : TopCat.of (finiteGrassmannian ℂ 1 D') ⟶ complexBU :=
    TopCat.ofHom (grassmannToComplexBU (hD.trans hDD'))
  let emb : TopCat.of (finiteGrassmannian ℂ 1 D) ⟶ TopCat.of (finiteGrassmannian ℂ 1 D') :=
    TopCat.ofHom ⟨ambientInclusion hDD', continuous_ambientInclusion (𝕜 := ℂ) hDD'⟩
  have hemb_incl : emb ≫ inclD' = inclD :=
    TopCat.ext fun V ↦ grassmannToComplexBU_ambientInclusion hD hDD' V
  have hc0 : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) inclD' (2 * (m + 1))
      (buChernClass (m + 1)) = 0 :=
    (singularCohomologyMap_grassmannToComplexBU_buChernClass (hD.trans hDD') (m + 1)).trans (by
      exact univChernClass_of_gt (by omega))
  let CD' := (TopCat.of (finiteGrassmannian ℂ 1 D')).singularCochainComplex mZ ℤ mZ
  let CD := (TopCat.of (finiteGrassmannian ℂ 1 D)).singularCochainComplex mZ ℤ mZ
  have hζD' : CD'.d (2 * (m + 1)) (2 * (m + 1) + 1)
      ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) inclD').f (2 * (m + 1)) ζ) =
      0 := by
    have hcomm := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) inclD')
      (2 * (m + 1)) (2 * (m + 1) + 1) ζ
    rw [d_buChernCocycle (m + 1), map_zero] at hcomm
    exact hcomm
  have hπD'0 : CD'.homologyπ (2 * (m + 1)) (CD'.moduleCatCyclesMk
      ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) inclD').f (2 * (m + 1)) ζ)
      (2 * (m + 1) + 1) (by simp) hζD') = 0 := by
    rw [← hc0, ← homologyπ_buChernCocycle (m + 1), TopCat.singularCohomologyMap,
      HomologicalComplex.moduleCat_homologyMap_homologyπ]
    congr 1
    apply CD'.moduleCat_iCycles_injective (2 * (m + 1))
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hprev : (ComplexShape.up ℕ).prev (2 * (m + 1)) = 2 * m + 1 := by
    change (ComplexShape.up ℕ).prev (2 * m + 2) = 2 * m + 1; simp
  obtain ⟨γ', hγ'0⟩ :=
    (CD'.moduleCat_homologyπ_eq_zero_iff (m := 2 * m + 1) hprev _).mp hπD'0
  have hγ' : CD'.d (2 * m + 1) (2 * (m + 1)) γ' =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) inclD').f (2 * (m + 1)) ζ := by
    have h1 := congrArg (CD'.iCycles (2 * (m + 1))) hγ'0
    dsimp only [CD'] at h1 ⊢
    simpa only [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk] using h1
  let γ : CD.X (2 * m + 1) :=
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) emb).f (2 * m + 1) γ'
  have hγ : CD.d (2 * m + 1) (2 * (m + 1)) γ =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) inclD).f (2 * (m + 1)) ζ := by
    have hcomm := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) emb)
      (2 * m + 1) (2 * (m + 1)) γ'
    rw [hcomm, hγ', ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      ← TopCat.singularCochainComplexMap_comp, hemb_incl]
  let δ_A : CD.X (2 * m + 1) :=
    prismCochain H_A (2 * m + 1) ζ -
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) inclD).f (2 * m + 1) η -
      ((q ^ r) ^ (m + 1)) • γ +
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) pow).f (2 * m + 1) γ'
  have hδ_A : CD.d (2 * m + 1) (2 * (m + 1)) δ_A = 0 := by
    simp only [δ_A, map_add, map_sub, map_nsmul]
    have hdA : CD.d (2 * m + 1) (2 * (m + 1)) (prismCochain H_A (2 * m + 1) ζ) =
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (inclD ≫ ψ)).f
          (2 * (m + 1)) ζ -
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (pow ≫ inclD')).f
          (2 * (m + 1)) ζ :=
      d_prismCochain_of_cocycle H_A (2 * m + 1) ζ (d_buChernCocycle (m + 1))
    rw [hdA]
    have hc1 := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) inclD)
      (2 * m + 1) (2 * (m + 1)) η
    have hc2 := HomologicalComplex.Hom.comm_apply
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) pow)
      (2 * m + 1) (2 * (m + 1)) γ'
    rw [hc1, d_buAdamsCoboundary q hq r m, map_sub, map_nsmul, hγ, hc2, hγ',
      TopCat.singularCochainComplexMap_comp, TopCat.singularCochainComplexMap_comp,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
      ModuleCat.comp_apply]
    abel
  have hZeroGr := isZero_singularCohomology_grassmannOne_of_odd hD ⟨m, rfl⟩
  obtain ⟨β_A, hβ_A⟩ := exists_d_eq_of_isZero_cohomology hZeroGr δ_A hδ_A
  let CX := X.singularCochainComplex mZ ℤ mZ
  have hB_prism : prismCochain (homotopyWhiskerRight H_B inclD') (2 * m + 1) ζ =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (L ≫ pow)).f (2 * m + 1) γ' -
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (L ≫ emb)).f (2 * m + 1) γ' -
      CX.d (2 * m) (2 * m + 1) (prismCochain H_B (2 * m) γ') := by
    have hwr : prismCochain (homotopyWhiskerRight H_B inclD') (2 * m + 1) ζ =
        prismCochain H_B (2 * m + 1)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) inclD').f
            (2 * (m + 1)) ζ) :=
      prismCochain_whiskerRight H_B inclD' (2 * m + 1) ζ
    have hcomm : CX.d (2 * m) (2 * m + 1) (prismCochain H_B (2 * m) γ') +
        prismCochain H_B (2 * m + 1) (CD'.d (2 * m + 1) (2 * (m + 1)) γ') =
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (L ≫ pow)).f (2 * m + 1) γ' -
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) (L ≫ emb)).f
          (2 * m + 1) γ' :=
      d_prismCochain_add_prismCochain_d H_B (2 * m) γ'
    rw [hwr, ← hγ', eq_sub_of_add_eq' hcomm]
  obtain ⟨β_tr, hβ_tr⟩ := exists_d_eq_prismCochain_trans_sub_bu
    (homotopyCast (homotopyWhiskerLeft L H_A) (Category.assoc L _ _).symm
      (Category.assoc L _ _).symm)
    (homotopyCast (homotopyWhiskerRight H_B inclD') rfl (by rw [Category.assoc, hemb_incl]))
    m ζ (d_buChernCocycle (m + 1))
  have hAlpha : adamsOddCochain hq m H =
      CX.d (2 * m) (2 * m + 1)
        (β_tr + (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m) β_A -
          prismCochain H_B (2 * m) γ') +
        (((q ^ r) ^ (m + 1) - 1) •
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m + 1) γ) := by
    have hLβ : CX.d (2 * m) (2 * m + 1)
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m) β_A) =
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m + 1) δ_A := by
      have hc := HomologicalComplex.Hom.comm_apply
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L)
        (2 * m) (2 * m + 1) β_A
      rw [hc, hβ_A]
    have hle : 1 ≤ (q ^ r) ^ (m + 1) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have hsub : ((q ^ r) ^ (m + 1) - 1) •
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m + 1) γ =
        ((q ^ r) ^ (m + 1)) •
          (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m + 1) γ -
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m + 1) γ := by
      rw [← natCast_zsmul, ← natCast_zsmul, Nat.cast_sub hle, Nat.cast_one, sub_zsmul, one_zsmul,
        sub_eq_add_neg]
    rw [map_sub, map_add, hβ_tr, hLβ, hsub]
    simp only [δ_A, map_add, map_sub, map_nsmul, ← prismCochain_whiskerLeft,
      prismCochain_homotopyCast, hB_prism, TopCat.singularCochainComplexMap_comp,
      HomologicalComplex.comp_f, ModuleCat.comp_apply, γ]
    unfold adamsOddCochain
    rw [hH_eq, TopCat.singularCochainComplexMap_comp, HomologicalComplex.comp_f,
      ModuleCat.comp_apply]
    abel
  obtain ⟨t, ht⟩ := dvd_pow_sub_one_of_dvd (k := m + 1) hℓ
  rw [adamsOddClassOfHomotopy]
  change modPrimeClassOfCochain X ℓ (2 * m + 1) (adamsOddCochain hq m H) _ = 0
  simp only [hAlpha, ht, mul_nsmul']
  rw [modPrimeClassOfCochain_add]
  · rw [modPrimeClassOfCochain_d_eq_zero, modPrimeClassOfCochain_nsmul_eq_zero, add_zero]
  · exact ⟨0, by
      have hdd := ConcreteCategory.congr_hom (CX.d_comp_d (2 * m) (2 * m + 1) (2 * (m + 1)))
        (β_tr + (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m) β_A -
          prismCochain H_B (2 * m) γ')
      change CX.d (2 * m + 1) (2 * (m + 1)) (CX.d (2 * m) (2 * m + 1) _) = ℓ • 0
      simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply, smul_zero] using hdd⟩
  · exact ⟨CX.d (2 * m + 1) (2 * (m + 1)) (t •
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) L).f (2 * m + 1) γ),
      map_nsmul _ _ _⟩

end AdamsOddClasses

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `AdamsEqCohom`:
1. `adamsEqOddClass 3 _ 1 2 _ 0` is well-defined on `adamsEqSpace 3 _ 1` (`2 ∣ 3^1 - 1`);
2. `2 ∣ 3 ^ 1 - 1` whereas `3 ∤ 3 ^ 1 - 1` (`\label{prop:sct-aec-ground}`). -/
theorem ground_and_sharpness_adamsEqCohom :
    Nonempty ((adamsEqSpace 3 (by omega) 1).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 1) ∧
      (2 ∣ 3 ^ 1 - 1) ∧ ¬ (3 ∣ 3 ^ 1 - 1) :=
  ⟨⟨adamsEqOddClass 3 (by omega) 1 2 (by decide) 0⟩, by decide, by decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqCohom
