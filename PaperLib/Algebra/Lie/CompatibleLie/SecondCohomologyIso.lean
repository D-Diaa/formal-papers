/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.CompatibleLie.Complex

import Mathlib.Tactic.Abel
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Trivial-Coefficient Degree-2 Compatible Lie Cohomology Comparison

This module identifies the degree-2 cocycles, coboundaries, and second cohomology of the general
compatible Lie algebra cochain complex
`CompatibleLie.compatibleCochainComplex R L V (CompatibleLie.CompatibleLieModule.trivial R L V)`
with the explicit cocycle-pair cohomology `CompatibleLie.CompatibleTwoCocycle R L V`,
`CompatibleLie.CompatibleTwoCoboundary R L V`, and `CompatibleLie.CompatibleSecondCohomology R L V`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.CompatibleLie.twoCocycleComplexEquiv`: `R`-linear equivalence between `ker δ²` of the
  general compatible cochain complex and `CompatibleLie.CompatibleTwoCocycle R L V`.
* `PaperLib.CompatibleLie.compatibleSecondCohomologyEquivQuotient`: `R`-linear equivalence between
  `CompatibleLie.CompatibleSecondCohomology R L V` and `ker δ² / im δ¹`.
* `PaperLib.CompatibleLie.compatibleSecondCohomologyIso`: `ModuleCat R` isomorphism between
  `ModuleCat.of R (CompatibleLie.CompatibleSecondCohomology R L V)` and
  `CompatibleLie.compatibleCohomology R L V (CompatibleLie.CompatibleLieModule.trivial R L V) 2`.

## Main results

* `PaperLib.CompatibleLie.twoCocycleComplexEquiv_apply_val₁`,
  `PaperLib.CompatibleLie.twoCocycleComplexEquiv_apply_val₂`,
  `PaperLib.CompatibleLie.twoCocycleComplexEquiv_symm_apply_zero`,
  `PaperLib.CompatibleLie.twoCocycleComplexEquiv_symm_apply_one`: componentwise evaluation
  formulas for `PaperLib.CompatibleLie.twoCocycleComplexEquiv`.
* `PaperLib.CompatibleLie.twoCoboundary_eq_range_diffOne`: identification of `im δ¹` under
  `PaperLib.CompatibleLie.twoCocycleComplexEquiv` with
  `CompatibleLie.CompatibleTwoCoboundary R L V`.
* `PaperLib.CompatibleLie.compatibleSecondCohomologyEquivQuotient_apply_mk`,
  `PaperLib.CompatibleLie.compatibleSecondCohomologyEquivQuotient_symm_apply_mk`: quotient-coset
  evaluation formulas for `PaperLib.CompatibleLie.compatibleSecondCohomologyEquivQuotient`.
* `PaperLib.CompatibleLie.compatibleSecondCohomologyIso_apply`: explicit class-level
  formula for `(PaperLib.CompatibleLie.compatibleSecondCohomologyIso R L V).hom` on
  `CompatibleLie.secondCohomologyMk R L V ω`.

## References

* I. Z. Golubchik and V. V. Sokolov, *Compatible Lie Brackets and Integrable Equations of the
  Principal Chiral Model Type*, Functional Analysis and Its Applications **36** (2002), 172–181,
  doi:10.1023/a:1020141820038.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, Vol. 38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.

## Tags

compatible Lie algebra, Chevalley-Eilenberg cohomology, second cohomology, two-cocycle
-/

public section

universe u v w

namespace PaperLib.CompatibleLie

open _root_.CompatibleLie
open scoped _root_.CompatibleLie

section DegreeTwoComparison

open TauCeti.LieModule.Cohomology

variable (R : Type u) (L : Type v) (V : Type w) [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup V] [Module R V]

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
private theorem altTwo_neg_left (ω : L [⋀^Fin 2]→ₗ[R] V) (x y : L) :
    ω ![-x, y] = -ω ![x, y] := by
  have hmap := ω.map_update_smul ![x, y] 0 (-1 : R) x
  have hupd0 : Function.update ![x, y] 0 ((-1 : R) • x) = ![-x, y] := by
    ext i; fin_cases i <;> simp
  have hupd1 : Function.update ![x, y] 0 x = ![x, y] := by
    ext i; fin_cases i <;> simp
  rw [hupd0, hupd1] at hmap
  simpa using hmap

private theorem twoCochainEquiv_ceDiff₁_trivial (ω : L [⋀^Fin 2]→ₗ[R] V) (x y z : L) :
    CompatibleLieModule.ceDiff₁ (CompatibleLieModule.trivial R L V) 2 ω ![x, y, z] =
      -(ω ![⁅x, y⁆₁, z] + ω ![⁅z, x⁆₁, y] + ω ![⁅y, z⁆₁, x]) := by
  have hlhs :
      CompatibleLieModule.ceDiff₁ (CompatibleLieModule.trivial R L V) 2 ω ![x, y, z] =
        (TauCeti.LieModule.Cohomology.d R (CompatibleLieAlgebra.FirstLie L)
          (CompatibleLieModule.FirstMod (CompatibleLieModule.trivial R L V)) 2
          (CompatibleLieModule.transportAlt CompatibleLieAlgebra.FirstLie.linearEquiv.toLinearMap
            (CompatibleLieModule.FirstMod.linearEquiv
              (CompatibleLieModule.trivial R L V)).symm.toLinearMap 2 ω)
          ![⟨x⟩, ⟨y⟩, ⟨z⟩]).val := by
    rw [CompatibleLieModule.ceDiff₁_apply]
    congr 2; ext k; fin_cases k <;> rfl
  rw [hlhs, ← d₂₃_twoCochainEquiv]
  change CompatibleLieModule.FirstMod.linearEquiv (CompatibleLieModule.trivial R L V)
    (LieModule.Cohomology.d₂₃ R (CompatibleLieAlgebra.FirstLie L)
      (CompatibleLieModule.FirstMod (CompatibleLieModule.trivial R L V))
      (twoCochainEquiv R (CompatibleLieAlgebra.FirstLie L)
        (CompatibleLieModule.FirstMod (CompatibleLieModule.trivial R L V))
        (CompatibleLieModule.transportAlt CompatibleLieAlgebra.FirstLie.linearEquiv.toLinearMap
          (CompatibleLieModule.FirstMod.linearEquiv
            (CompatibleLieModule.trivial R L V)).symm.toLinearMap 2 ω))
      ⟨x⟩ ⟨y⟩ ⟨z⟩) = _
  rw [LieModule.Cohomology.d₂₃_apply]
  simp only [map_sub, map_add, CompatibleLieModule.FirstMod.linearEquiv_apply,
    CompatibleLieModule.FirstMod.bracket_val, CompatibleLieModule.trivial_act₁,
    twoCochainEquiv_apply, CompatibleLieModule.transportAlt_apply, LinearEquiv.coe_coe,
    CompatibleLieAlgebra.FirstLie.linearEquiv_apply,
    CompatibleLieModule.FirstMod.linearEquiv_symm_apply]
  have hfun : ∀ (u v w : L),
      (fun i : Fin 2 ↦ (![⁅(⟨u⟩ : CompatibleLieAlgebra.FirstLie L), ⟨v⟩⁆,
        (⟨w⟩ : CompatibleLieAlgebra.FirstLie L)] i).val) =
        ![⁅u, v⁆₁, w] := fun _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  simp_rw [hfun]
  rw [CompatibleLieAlgebra.bracket₁_skew x z, altTwo_neg_left]
  abel

private theorem twoCochainEquiv_ceDiff₂_trivial (ω : L [⋀^Fin 2]→ₗ[R] V) (x y z : L) :
    CompatibleLieModule.ceDiff₂ (CompatibleLieModule.trivial R L V) 2 ω ![x, y, z] =
      -(ω ![⁅x, y⁆₂, z] + ω ![⁅z, x⁆₂, y] + ω ![⁅y, z⁆₂, x]) := by
  have hlhs :
      CompatibleLieModule.ceDiff₂ (CompatibleLieModule.trivial R L V) 2 ω ![x, y, z] =
        (TauCeti.LieModule.Cohomology.d R (CompatibleLieAlgebra.SecondLie L)
          (CompatibleLieModule.SecondMod (CompatibleLieModule.trivial R L V)) 2
          (CompatibleLieModule.transportAlt CompatibleLieAlgebra.SecondLie.linearEquiv.toLinearMap
            (CompatibleLieModule.SecondMod.linearEquiv
              (CompatibleLieModule.trivial R L V)).symm.toLinearMap 2 ω)
          ![⟨x⟩, ⟨y⟩, ⟨z⟩]).val := by
    rw [CompatibleLieModule.ceDiff₂_apply]
    congr 2; ext k; fin_cases k <;> rfl
  rw [hlhs, ← d₂₃_twoCochainEquiv]
  change CompatibleLieModule.SecondMod.linearEquiv (CompatibleLieModule.trivial R L V)
    (LieModule.Cohomology.d₂₃ R (CompatibleLieAlgebra.SecondLie L)
      (CompatibleLieModule.SecondMod (CompatibleLieModule.trivial R L V))
      (twoCochainEquiv R (CompatibleLieAlgebra.SecondLie L)
        (CompatibleLieModule.SecondMod (CompatibleLieModule.trivial R L V))
        (CompatibleLieModule.transportAlt CompatibleLieAlgebra.SecondLie.linearEquiv.toLinearMap
          (CompatibleLieModule.SecondMod.linearEquiv
            (CompatibleLieModule.trivial R L V)).symm.toLinearMap 2 ω))
      ⟨x⟩ ⟨y⟩ ⟨z⟩) = _
  rw [LieModule.Cohomology.d₂₃_apply]
  simp only [map_sub, map_add, CompatibleLieModule.SecondMod.linearEquiv_apply,
    CompatibleLieModule.SecondMod.bracket_val, CompatibleLieModule.trivial_act₂,
    twoCochainEquiv_apply, CompatibleLieModule.transportAlt_apply, LinearEquiv.coe_coe,
    CompatibleLieAlgebra.SecondLie.linearEquiv_apply,
    CompatibleLieModule.SecondMod.linearEquiv_symm_apply]
  have hfun : ∀ (u v w : L),
      (fun i : Fin 2 ↦ (![⁅(⟨u⟩ : CompatibleLieAlgebra.SecondLie L), ⟨v⟩⁆,
        (⟨w⟩ : CompatibleLieAlgebra.SecondLie L)] i).val) =
        ![⁅u, v⁆₂, w] := fun _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  simp_rw [hfun]
  rw [CompatibleLieAlgebra.bracket₂_skew x z, altTwo_neg_left]
  abel

private theorem ceDiff₁_trivial_one_apply (φ : L [⋀^Fin 1]→ₗ[R] V) (x y : L) :
    CompatibleLieModule.ceDiff₁ (CompatibleLieModule.trivial R L V) 1 φ ![x, y] =
      -(φ ![⁅x, y⁆₁]) := by
  have hlhs :
      CompatibleLieModule.ceDiff₁ (CompatibleLieModule.trivial R L V) 1 φ ![x, y] =
        (twoCochainEquiv R (CompatibleLieAlgebra.FirstLie L)
          (CompatibleLieModule.FirstMod (CompatibleLieModule.trivial R L V))
          (TauCeti.LieModule.Cohomology.d R (CompatibleLieAlgebra.FirstLie L)
            (CompatibleLieModule.FirstMod (CompatibleLieModule.trivial R L V)) 1
            (CompatibleLieModule.transportAlt CompatibleLieAlgebra.FirstLie.linearEquiv.toLinearMap
              (CompatibleLieModule.FirstMod.linearEquiv
                (CompatibleLieModule.trivial R L V)).symm.toLinearMap 1 φ))
          ⟨x⟩ ⟨y⟩).val := by
    rw [CompatibleLieModule.ceDiff₁_apply, twoCochainEquiv_apply]
    congr 2; ext k; fin_cases k <;> rfl
  rw [hlhs, twoCochainEquiv_d_one]
  change CompatibleLieModule.FirstMod.linearEquiv (CompatibleLieModule.trivial R L V)
    (LieModule.Cohomology.d₁₂ R (CompatibleLieAlgebra.FirstLie L)
      (CompatibleLieModule.FirstMod (CompatibleLieModule.trivial R L V))
      (oneCochainEquiv R (CompatibleLieAlgebra.FirstLie L)
        (CompatibleLieModule.FirstMod (CompatibleLieModule.trivial R L V))
        (CompatibleLieModule.transportAlt CompatibleLieAlgebra.FirstLie.linearEquiv.toLinearMap
          (CompatibleLieModule.FirstMod.linearEquiv
            (CompatibleLieModule.trivial R L V)).symm.toLinearMap 1 φ))
      ⟨x⟩ ⟨y⟩) = _
  rw [LieModule.Cohomology.d₁₂_apply_apply]
  simp only [map_sub, CompatibleLieModule.FirstMod.linearEquiv_apply,
    CompatibleLieModule.FirstMod.bracket_val, CompatibleLieModule.trivial_act₁,
    oneCochainEquiv_apply, CompatibleLieModule.transportAlt_apply, LinearEquiv.coe_coe,
    CompatibleLieAlgebra.FirstLie.linearEquiv_apply,
    CompatibleLieModule.FirstMod.linearEquiv_symm_apply]
  have hfun : (fun i : Fin 1 ↦
      (![(⁅(⟨x⟩ : CompatibleLieAlgebra.FirstLie L), ⟨y⟩⁆ :
        CompatibleLieAlgebra.FirstLie L)] i).val) = ![⁅x, y⁆₁] := by
    ext i; fin_cases i; rfl
  rw [hfun]
  abel

private theorem ceDiff₂_trivial_one_apply (φ : L [⋀^Fin 1]→ₗ[R] V) (x y : L) :
    CompatibleLieModule.ceDiff₂ (CompatibleLieModule.trivial R L V) 1 φ ![x, y] =
      -(φ ![⁅x, y⁆₂]) := by
  have hlhs :
      CompatibleLieModule.ceDiff₂ (CompatibleLieModule.trivial R L V) 1 φ ![x, y] =
        (twoCochainEquiv R (CompatibleLieAlgebra.SecondLie L)
          (CompatibleLieModule.SecondMod (CompatibleLieModule.trivial R L V))
          (TauCeti.LieModule.Cohomology.d R (CompatibleLieAlgebra.SecondLie L)
            (CompatibleLieModule.SecondMod (CompatibleLieModule.trivial R L V)) 1
            (CompatibleLieModule.transportAlt CompatibleLieAlgebra.SecondLie.linearEquiv.toLinearMap
              (CompatibleLieModule.SecondMod.linearEquiv
                (CompatibleLieModule.trivial R L V)).symm.toLinearMap 1 φ))
          ⟨x⟩ ⟨y⟩).val := by
    rw [CompatibleLieModule.ceDiff₂_apply, twoCochainEquiv_apply]
    congr 2; ext k; fin_cases k <;> rfl
  rw [hlhs, twoCochainEquiv_d_one]
  change CompatibleLieModule.SecondMod.linearEquiv (CompatibleLieModule.trivial R L V)
    (LieModule.Cohomology.d₁₂ R (CompatibleLieAlgebra.SecondLie L)
      (CompatibleLieModule.SecondMod (CompatibleLieModule.trivial R L V))
      (oneCochainEquiv R (CompatibleLieAlgebra.SecondLie L)
        (CompatibleLieModule.SecondMod (CompatibleLieModule.trivial R L V))
        (CompatibleLieModule.transportAlt CompatibleLieAlgebra.SecondLie.linearEquiv.toLinearMap
          (CompatibleLieModule.SecondMod.linearEquiv
            (CompatibleLieModule.trivial R L V)).symm.toLinearMap 1 φ))
      ⟨x⟩ ⟨y⟩) = _
  rw [LieModule.Cohomology.d₁₂_apply_apply]
  simp only [map_sub, CompatibleLieModule.SecondMod.linearEquiv_apply,
    CompatibleLieModule.SecondMod.bracket_val, CompatibleLieModule.trivial_act₂,
    oneCochainEquiv_apply, CompatibleLieModule.transportAlt_apply, LinearEquiv.coe_coe,
    CompatibleLieAlgebra.SecondLie.linearEquiv_apply,
    CompatibleLieModule.SecondMod.linearEquiv_symm_apply]
  have hfun : (fun i : Fin 1 ↦
      (![(⁅(⟨x⟩ : CompatibleLieAlgebra.SecondLie L), ⟨y⟩⁆ :
        CompatibleLieAlgebra.SecondLie L)] i).val) = ![⁅x, y⁆₂] := by
    ext i; fin_cases i; rfl
  rw [hfun]
  abel

private def altTwoToBilin (α : L [⋀^Fin 2]→ₗ[R] V) : L →ₗ[R] L →ₗ[R] V where
  toFun x :=
    { toFun := fun y ↦ α ![x, y]
      map_add' := fun y₁ y₂ ↦ by
        have h := α.map_update_add ![x, y₁] 1 y₁ y₂
        have hm : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := by
          ext i; fin_cases i <;> simp
        have h1 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := by ext i; fin_cases i <;> simp
        have h2 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := by ext i; fin_cases i <;> simp
        rw [hm, h1, h2] at h; exact h
      map_smul' := fun r y ↦ by
        have h := α.map_update_smul ![x, y] 1 r y
        have hm : Function.update ![x, y] 1 (r • y) = ![x, r • y] := by
          ext i; fin_cases i <;> simp
        have h1 : Function.update ![x, y] 1 y = ![x, y] := by ext i; fin_cases i <;> simp
        rw [hm, h1] at h; exact h }
  map_add' x₁ x₂ := by
    ext y
    have h := α.map_update_add ![x₁, y] 0 x₁ x₂
    have hm : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := by
      ext i; fin_cases i <;> simp
    have h1 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by ext i; fin_cases i <;> simp
    have h2 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by ext i; fin_cases i <;> simp
    rw [hm, h1, h2] at h; exact h
  map_smul' r x := by
    ext y
    have h := α.map_update_smul ![x, y] 0 r x
    have hm : Function.update ![x, y] 0 (r • x) = ![r • x, y] := by
      ext i; fin_cases i <;> simp
    have h1 : Function.update ![x, y] 0 x = ![x, y] := by ext i; fin_cases i <;> simp
    rw [hm, h1] at h; exact h

private def altOneToLinear (φ : L [⋀^Fin 1]→ₗ[R] V) : L →ₗ[R] V where
  toFun x := -(φ ![x])
  map_add' x₁ x₂ := by
    have h := φ.map_update_add ![x₁] 0 x₁ x₂
    have hm : Function.update ![x₁] 0 (x₁ + x₂) = ![x₁ + x₂] := by ext i; fin_cases i; simp
    have h1 : Function.update ![x₁] 0 x₁ = ![x₁] := by ext i; fin_cases i; simp
    have h2 : Function.update ![x₁] 0 x₂ = ![x₂] := by ext i; fin_cases i; simp
    rw [hm, h1, h2] at h
    simp [h]; abel
  map_smul' r x := by
    have h := φ.map_update_smul ![x] 0 r x
    have hm : Function.update ![x] 0 (r • x) = ![r • x] := by ext i; fin_cases i; simp
    have h1 : Function.update ![x] 0 x = ![x] := by ext i; fin_cases i; simp
    rw [hm, h1] at h
    simp [h]

private def altToTwoCocycle
    (ω : LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1)) :
    CompatibleTwoCocycle R L V :=
  let b₁ := altTwoToBilin R L V (ω.1 0)
  let b₂ := altTwoToBilin R L V (ω.1 1)
  have hker := LinearMap.mem_ker.mp ω.2
  CompatibleTwoCocycle.ofBilin b₁ b₂
    (fun x ↦ (ω.1 0).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide))
    (fun x ↦ (ω.1 1).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide))
    (fun x y z ↦ by
      -- Step 1: Extract the degree-2 component `j = 0` (`d₁² ω₁ = 0`).
      have h0 : (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1 ω.1) 0
          ![x, y, z] = 0 := by rw [hker]; rfl
      rw [compatibleDiffSucc_apply] at h0
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false,
        add_zero] at h0
      rw [twoCochainEquiv_ceDiff₁_trivial, neg_eq_zero] at h0
      exact h0)
    (fun x y z ↦ by
      -- Step 2: Extract the degree-2 component `j = 2` (`d₂² ω₂ = 0`).
      have h2 : (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1 ω.1) 2
          ![x, y, z] = 0 := by rw [hker]; rfl
      rw [compatibleDiffSucc_apply] at h2
      change (0 + CompatibleLieModule.ceDiff₂ (CompatibleLieModule.trivial R L V) 2 (ω.1 1))
        ![x, y, z] = 0 at h2
      rw [zero_add, twoCochainEquiv_ceDiff₂_trivial, neg_eq_zero] at h2
      exact h2)
    (fun x y z ↦ by
      -- Step 3: Extract the middle component `j = 1` (`d₁² ω₂ + d₂² ω₁ = 0`).
      have h1 : (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1 ω.1) 1
          ![x, y, z] = 0 := by rw [hker]; rfl
      change (CompatibleLieModule.ceDiff₁ (CompatibleLieModule.trivial R L V) 2 (ω.1 1) +
        CompatibleLieModule.ceDiff₂ (CompatibleLieModule.trivial R L V) 2 (ω.1 0)) ![x, y, z] = 0
        at h1
      rw [add_apply, twoCochainEquiv_ceDiff₁_trivial, twoCochainEquiv_ceDiff₂_trivial] at h1
      have hneg := congr_arg Neg.neg h1
      rw [neg_zero] at hneg
      have hre :
          b₁ ⁅x, y⁆₂ z + b₁ ⁅z, x⁆₂ y + b₁ ⁅y, z⁆₂ x +
              b₂ ⁅x, y⁆₁ z + b₂ ⁅z, x⁆₁ y + b₂ ⁅y, z⁆₁ x =
            -(-(ω.1 1 ![⁅x, y⁆₁, z] + ω.1 1 ![⁅z, x⁆₁, y] + ω.1 1 ![⁅y, z⁆₁, x]) +
              -(ω.1 0 ![⁅x, y⁆₂, z] + ω.1 0 ![⁅z, x⁆₂, y] + ω.1 0 ![⁅y, z⁆₂, x])) := by
        change ω.1 0 ![⁅x, y⁆₂, z] + ω.1 0 ![⁅z, x⁆₂, y] + ω.1 0 ![⁅y, z⁆₂, x] +
            ω.1 1 ![⁅x, y⁆₁, z] + ω.1 1 ![⁅z, x⁆₁, y] + ω.1 1 ![⁅y, z⁆₁, x] = _
        abel
      exact hre.trans hneg)

private def twoCocycleAlt₁ (ω : CompatibleTwoCocycle R L V) : L [⋀^Fin 2]→ₗ[R] V :=
  ((TauCeti.LieModule.Cohomology.twoCochainEquiv (R := R)
    (L := CompatibleLieAlgebra.FirstLie L)
    (M := TrivialLieModule R (CompatibleLieAlgebra.FirstLie L) V)).symm
    ω.cocycle₁.1).compLinearMap CompatibleLieAlgebra.FirstLie.linearEquiv.symm.toLinearMap

private def twoCocycleAlt₂ (ω : CompatibleTwoCocycle R L V) : L [⋀^Fin 2]→ₗ[R] V :=
  ((TauCeti.LieModule.Cohomology.twoCochainEquiv (R := R)
    (L := CompatibleLieAlgebra.SecondLie L)
    (M := TrivialLieModule R (CompatibleLieAlgebra.SecondLie L) V)).symm
    ω.cocycle₂.1).compLinearMap CompatibleLieAlgebra.SecondLie.linearEquiv.symm.toLinearMap

private theorem twoCocycleAlt₁_apply (ω : CompatibleTwoCocycle R L V) (a b : L) :
    twoCocycleAlt₁ R L V ω ![a, b] = ω.val₁ a b := by
  change ((twoCochainEquiv (R := R) (L := CompatibleLieAlgebra.FirstLie L)
      (M := TrivialLieModule R (CompatibleLieAlgebra.FirstLie L) V)).symm ω.cocycle₁.1)
      (fun i : Fin 2 ↦ (⟨![a, b] i⟩ : CompatibleLieAlgebra.FirstLie L)) = _
  have hf : (fun i : Fin 2 ↦ (⟨![a, b] i⟩ : CompatibleLieAlgebra.FirstLie L)) =
      ![(⟨a⟩ : CompatibleLieAlgebra.FirstLie L), ⟨b⟩] := by
    ext i; fin_cases i <;> rfl
  rw [hf, twoCochainEquiv_symm_apply]
  rfl

private theorem twoCocycleAlt₂_apply (ω : CompatibleTwoCocycle R L V) (a b : L) :
    twoCocycleAlt₂ R L V ω ![a, b] = ω.val₂ a b := by
  change ((twoCochainEquiv (R := R) (L := CompatibleLieAlgebra.SecondLie L)
      (M := TrivialLieModule R (CompatibleLieAlgebra.SecondLie L) V)).symm ω.cocycle₂.1)
      (fun i : Fin 2 ↦ (⟨![a, b] i⟩ : CompatibleLieAlgebra.SecondLie L)) = _
  have hf : (fun i : Fin 2 ↦ (⟨![a, b] i⟩ : CompatibleLieAlgebra.SecondLie L)) =
      ![(⟨a⟩ : CompatibleLieAlgebra.SecondLie L), ⟨b⟩] := by
    ext i; fin_cases i <;> rfl
  rw [hf, twoCochainEquiv_symm_apply]
  rfl

private def twoCocycleToAlt (ω : CompatibleTwoCocycle R L V) :
    LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1) :=
  ⟨![twoCocycleAlt₁ R L V ω, twoCocycleAlt₂ R L V ω], by
    rw [LinearMap.mem_ker]
    ext j v
    have hv : v = ![v 0, v 1, v 2] := by ext k; fin_cases k <;> rfl
    rw [hv]
    fin_cases j
    · rw [compatibleDiffSucc_apply]
      change (CompatibleLieModule.ceDiff₁ (CompatibleLieModule.trivial R L V) 2
        (twoCocycleAlt₁ R L V ω) + 0) ![v 0, v 1, v 2] = 0
      rw [add_zero, twoCochainEquiv_ceDiff₁_trivial, twoCocycleAlt₁_apply, twoCocycleAlt₁_apply,
        twoCocycleAlt₁_apply, ω.cocycle₁_id, neg_zero]
    · rw [compatibleDiffSucc_apply]
      change (CompatibleLieModule.ceDiff₁ (CompatibleLieModule.trivial R L V) 2
          (twoCocycleAlt₂ R L V ω) +
        CompatibleLieModule.ceDiff₂ (CompatibleLieModule.trivial R L V) 2
          (twoCocycleAlt₁ R L V ω)) ![v 0, v 1, v 2] = 0
      rw [add_apply, twoCochainEquiv_ceDiff₁_trivial, twoCochainEquiv_ceDiff₂_trivial,
        twoCocycleAlt₂_apply, twoCocycleAlt₂_apply, twoCocycleAlt₂_apply,
        twoCocycleAlt₁_apply, twoCocycleAlt₁_apply, twoCocycleAlt₁_apply]
      have hm := congr_arg Neg.neg (ω.mixed_cocycle (v 0) (v 1) (v 2))
      rw [neg_zero] at hm
      calc
        _ = -(ω.val₁ ⁅v 0, v 1⁆₂ (v 2) + ω.val₁ ⁅v 2, v 0⁆₂ (v 1) + ω.val₁ ⁅v 1, v 2⁆₂ (v 0) +
              ω.val₂ ⁅v 0, v 1⁆₁ (v 2) + ω.val₂ ⁅v 2, v 0⁆₁ (v 1) + ω.val₂ ⁅v 1, v 2⁆₁ (v 0)) := by
            abel
        _ = 0 := hm
    · rw [compatibleDiffSucc_apply]
      change (0 + CompatibleLieModule.ceDiff₂ (CompatibleLieModule.trivial R L V) 2
        (twoCocycleAlt₂ R L V ω)) ![v 0, v 1, v 2] = 0
      rw [zero_add, twoCochainEquiv_ceDiff₂_trivial, twoCocycleAlt₂_apply, twoCocycleAlt₂_apply,
        twoCocycleAlt₂_apply, ω.cocycle₂_id, neg_zero]⟩

/-- Identification of `ker δ²` of
`compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)` with
`CompatibleTwoCocycle R L V` as `R`-modules. -/
def twoCocycleComplexEquiv :
    LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1) ≃ₗ[R]
      CompatibleTwoCocycle R L V where
  toFun := altToTwoCocycle R L V
  invFun := twoCocycleToAlt R L V
  left_inv ω := by
    ext j v
    have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv]
    fin_cases j
    · change twoCocycleAlt₁ R L V (altToTwoCocycle R L V ω) ![v 0, v 1] = ω.1 0 ![v 0, v 1]
      rw [twoCocycleAlt₁_apply]
      rfl
    · change twoCocycleAlt₂ R L V (altToTwoCocycle R L V ω) ![v 0, v 1] = ω.1 1 ![v 0, v 1]
      rw [twoCocycleAlt₂_apply]
      rfl
  right_inv ω := by
    ext x y
    · change (twoCocycleToAlt R L V ω).1 0 ![x, y] = ω.val₁ x y
      exact twoCocycleAlt₁_apply R L V ω x y
    · change (twoCocycleToAlt R L V ω).1 1 ![x, y] = ω.val₂ x y
      exact twoCocycleAlt₂_apply R L V ω x y
  map_add' _ _ := by ext x y <;> rfl
  map_smul' _ _ := by ext x y <;> rfl

@[simp]
theorem twoCocycleComplexEquiv_apply_val₁
    (ω : LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1))
    (x y : L) :
    (twoCocycleComplexEquiv R L V ω).val₁ x y = ω.1 0 ![x, y] := by
  simp [twoCocycleComplexEquiv, altToTwoCocycle, altTwoToBilin]

@[simp]
theorem twoCocycleComplexEquiv_apply_val₂
    (ω : LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1))
    (x y : L) :
    (twoCocycleComplexEquiv R L V ω).val₂ x y = ω.1 1 ![x, y] := by
  simp [twoCocycleComplexEquiv, altToTwoCocycle, altTwoToBilin]

@[simp]
theorem twoCocycleComplexEquiv_symm_apply_zero
    (ω : CompatibleTwoCocycle R L V) (x y : L) :
    ((twoCocycleComplexEquiv R L V).symm ω).1 0 ![x, y] = ω.val₁ x y :=
  twoCocycleAlt₁_apply R L V ω x y

@[simp]
theorem twoCocycleComplexEquiv_symm_apply_one
    (ω : CompatibleTwoCocycle R L V) (x y : L) :
    ((twoCocycleComplexEquiv R L V).symm ω).1 1 ![x, y] = ω.val₂ x y :=
  twoCocycleAlt₂_apply R L V ω x y

/-- The image of `compatibleDiffSucc ... 0` transported through `twoCocycleComplexEquiv`
coincides with `CompatibleTwoCoboundary R L V`. -/
theorem twoCoboundary_eq_range_diffOne :
    Submodule.map (twoCocycleComplexEquiv R L V).toLinearMap
      (LinearMap.range
        ((compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0).codRestrict
          (LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1))
          (fun x ↦ LinearMap.mem_ker.mpr (LinearMap.congr_fun
            (compatibleDiffSucc_comp_compatibleDiffSucc R L V
              (CompatibleLieModule.trivial R L V) 0) x)))) =
      CompatibleTwoCoboundary R L V := by
  ext ω
  rw [Submodule.mem_map]
  change (∃ x, (x ∈ LinearMap.range
      ((compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0).codRestrict
        (LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1))
        (fun x ↦ LinearMap.mem_ker.mpr (LinearMap.congr_fun
          (compatibleDiffSucc_comp_compatibleDiffSucc R L V
            (CompatibleLieModule.trivial R L V) 0) x)))) ∧
      twoCocycleComplexEquiv R L V x = ω) ↔
    ω ∈ CompatibleTwoCoboundary R L V
  rw [mem_compatibleTwoCoboundary_iff]
  constructor
  · -- Step 1: Any `δ¹ φ` maps under `twoCocycleComplexEquiv` to `d₁₂Compatible (-φ(0))`.
    rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
    refine ⟨altOneToLinear R L V (φ 0), ?_⟩
    ext x y
    · rw [d₁₂Compatible_val₁, twoCocycleComplexEquiv_apply_val₁]
      change -(φ 0 ![⁅x, y⁆₁]) =
        (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0 φ) 0 ![x, y]
      rw [compatibleDiffSucc_apply]
      change -(φ 0 ![⁅x, y⁆₁]) = (CompatibleLieModule.ceDiff₁ _ 1 (φ 0) + 0) ![x, y]
      rw [add_zero]
      exact (ceDiff₁_trivial_one_apply R L V (φ 0) x y).symm
    · rw [d₁₂Compatible_val₂, twoCocycleComplexEquiv_apply_val₂]
      change -(φ 0 ![⁅x, y⁆₂]) =
        (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0 φ) 1 ![x, y]
      rw [compatibleDiffSucc_apply]
      change -(φ 0 ![⁅x, y⁆₂]) = (0 + CompatibleLieModule.ceDiff₂ _ 1 (φ 0)) ![x, y]
      rw [zero_add (CompatibleLieModule.ceDiff₂ _ 1 (φ 0))]
      exact (ceDiff₂_trivial_one_apply R L V (φ 0) x y).symm
  · -- Step 2: Conversely, any coboundary `d₁₂Compatible ψ` arises from `fun _ ↦ -ψ`.
    rintro ⟨ψ, rfl⟩
    let φ1 : L [⋀^Fin 1]→ₗ[R] V :=
      ((oneCochainEquiv R (CompatibleLieAlgebra.FirstLie L) V).symm
        ((-ψ).comp CompatibleLieAlgebra.FirstLie.linearEquiv.toLinearMap)).compLinearMap
        CompatibleLieAlgebra.FirstLie.linearEquiv.symm.toLinearMap
    refine ⟨_, ⟨fun _ ↦ φ1, rfl⟩, ?_⟩
    ext x y
    · rw [twoCocycleComplexEquiv_apply_val₁, d₁₂Compatible_val₁]
      change (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0
        (fun _ ↦ φ1)) 0 ![x, y] = ψ ⁅x, y⁆₁
      rw [compatibleDiffSucc_apply]
      change (CompatibleLieModule.ceDiff₁ _ 1 φ1 + 0) ![x, y] = ψ ⁅x, y⁆₁
      rw [add_zero, ceDiff₁_trivial_one_apply]
      have hφ1 : φ1 ![⁅x, y⁆₁] = -ψ ⁅x, y⁆₁ := by
        dsimp only [φ1]
        simp [oneCochainEquiv_symm_apply]
      rw [hφ1, neg_neg]
    · rw [twoCocycleComplexEquiv_apply_val₂, d₁₂Compatible_val₂]
      change (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0
        (fun _ ↦ φ1)) 1 ![x, y] = ψ ⁅x, y⁆₂
      rw [compatibleDiffSucc_apply]
      change (0 + CompatibleLieModule.ceDiff₂ _ 1 φ1) ![x, y] = ψ ⁅x, y⁆₂
      rw [zero_add (CompatibleLieModule.ceDiff₂ _ 1 φ1), ceDiff₂_trivial_one_apply]
      have hφ1 : φ1 ![⁅x, y⁆₂] = -ψ ⁅x, y⁆₂ := by
        dsimp only [φ1]
        simp [oneCochainEquiv_symm_apply]
      rw [hφ1, neg_neg]

/-- `R`-linear equivalence between `CompatibleSecondCohomology R L V` and `ker δ² / im δ¹`
of the general compatible cochain complex for the trivial representation. -/
noncomputable def compatibleSecondCohomologyEquivQuotient :
    CompatibleSecondCohomology R L V ≃ₗ[R]
      (LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1) ⧸
        LinearMap.range
          ((compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0).codRestrict
            (LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1))
            (fun x ↦ LinearMap.mem_ker.mpr (LinearMap.congr_fun
              (compatibleDiffSucc_comp_compatibleDiffSucc R L V
                (CompatibleLieModule.trivial R L V) 0) x)))) :=
  (Submodule.Quotient.equiv
    (LinearMap.range
      ((compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0).codRestrict
        (LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1))
        (fun x ↦ LinearMap.mem_ker.mpr (LinearMap.congr_fun
          (compatibleDiffSucc_comp_compatibleDiffSucc R L V
            (CompatibleLieModule.trivial R L V) 0) x))))
    (CompatibleTwoCoboundary R L V)
    (twoCocycleComplexEquiv R L V)
    (twoCoboundary_eq_range_diffOne R L V)).symm

@[simp]
theorem compatibleSecondCohomologyEquivQuotient_apply_mk (ω : CompatibleTwoCocycle R L V) :
    compatibleSecondCohomologyEquivQuotient R L V (secondCohomologyMk R L V ω) =
      Submodule.Quotient.mk ((twoCocycleComplexEquiv R L V).symm ω) := by
  rw [secondCohomologyMk_apply, compatibleSecondCohomologyEquivQuotient]
  rfl

@[simp]
theorem compatibleSecondCohomologyEquivQuotient_symm_apply_mk
    (ω : LinearMap.ker (compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1)) :
    (compatibleSecondCohomologyEquivQuotient R L V).symm (Submodule.Quotient.mk ω) =
      secondCohomologyMk R L V (twoCocycleComplexEquiv R L V ω) := by
  rw [secondCohomologyMk_apply, compatibleSecondCohomologyEquivQuotient, LinearEquiv.symm_symm]
  rfl

private theorem compatibleCochainComplex_sc_g_eq :
    ((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).sc' 1 2 3).g.hom =
      compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 1 :=
  congr_arg ModuleCat.Hom.hom
    (compatibleCochainComplex_d_succ R L V (CompatibleLieModule.trivial R L V) 1)

private theorem compatibleCochainComplex_sc_f_eq :
    ((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).sc' 1 2 3).f.hom =
      compatibleDiffSucc R L V (CompatibleLieModule.trivial R L V) 0 :=
  congr_arg ModuleCat.Hom.hom
    (compatibleCochainComplex_d_succ R L V (CompatibleLieModule.trivial R L V) 0)

private noncomputable def compatibleSecondCohomologyProj :
    CompatibleTwoCocycle R L V →ₗ[R]
      ((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).sc' 1 2
        3).moduleCatLeftHomologyData.H :=
  let ρ := CompatibleLieModule.trivial R L V
  let S := (compatibleCochainComplex R L V ρ).sc' 1 2 3
  let eKer : LinearMap.ker (compatibleDiffSucc R L V ρ 1) ≃ₗ[R] LinearMap.ker S.g.hom :=
    LinearEquiv.ofEq _ _ (congr_arg LinearMap.ker (compatibleCochainComplex_sc_g_eq R L V).symm)
  S.moduleCatLeftHomologyData.π.hom.comp
    (eKer.toLinearMap.comp (twoCocycleComplexEquiv R L V).symm.toLinearMap)

private theorem compatibleSecondCohomologyProj_surjective :
    Function.Surjective (compatibleSecondCohomologyProj R L V) := by
  let ρ := CompatibleLieModule.trivial R L V
  let S := (compatibleCochainComplex R L V ρ).sc' 1 2 3
  let eKer : LinearMap.ker (compatibleDiffSucc R L V ρ 1) ≃ₗ[R] LinearMap.ker S.g.hom :=
    LinearEquiv.ofEq _ _ (congr_arg LinearMap.ker (compatibleCochainComplex_sc_g_eq R L V).symm)
  exact S.moduleCatLeftHomologyData_π_hom_surjective.comp
    (eKer.surjective.comp (twoCocycleComplexEquiv R L V).symm.surjective)

private theorem ker_compatibleSecondCohomologyProj :
    LinearMap.ker (compatibleSecondCohomologyProj R L V) = CompatibleTwoCoboundary R L V := by
  let ρ := CompatibleLieModule.trivial R L V
  let S := (compatibleCochainComplex R L V ρ).sc' 1 2 3
  have hf : S.f.hom = compatibleDiffSucc R L V ρ 0 := compatibleCochainComplex_sc_f_eq R L V
  let eKer : LinearMap.ker (compatibleDiffSucc R L V ρ 1) ≃ₗ[R] LinearMap.ker S.g.hom :=
    LinearEquiv.ofEq _ _ (congr_arg LinearMap.ker (compatibleCochainComplex_sc_g_eq R L V).symm)
  ext ω
  rw [LinearMap.mem_ker]
  change S.moduleCatLeftHomologyData.π.hom (eKer ((twoCocycleComplexEquiv R L V).symm ω)) = 0 ↔
    ω ∈ CompatibleTwoCoboundary R L V
  have h0 : S.moduleCatLeftHomologyData.π.hom (0 : LinearMap.ker S.g.hom) = 0 :=
    LinearMap.map_zero _
  have hpi := S.moduleCatLeftHomologyData_π_hom_eq_iff
    (eKer ((twoCocycleComplexEquiv R L V).symm ω)) 0
  rw [h0, Submodule.coe_zero, sub_zero] at hpi
  rw [hpi]
  constructor
  · rintro ⟨y, hy⟩
    have hy' : compatibleDiffSucc R L V ρ 0 y =
        ((twoCocycleComplexEquiv R L V).symm ω).1 := by
      rw [← hf]
      exact hy
    have him : ((twoCocycleComplexEquiv R L V).symm ω) ∈ LinearMap.range
        ((compatibleDiffSucc R L V ρ 0).codRestrict
          (LinearMap.ker (compatibleDiffSucc R L V ρ 1))
          (fun x ↦ LinearMap.mem_ker.mpr (LinearMap.congr_fun
            (compatibleDiffSucc_comp_compatibleDiffSucc R L V ρ 0) x))) :=
      ⟨y, Subtype.ext hy'⟩
    have him2 : ω ∈ Submodule.map (twoCocycleComplexEquiv R L V).toLinearMap
        (LinearMap.range ((compatibleDiffSucc R L V ρ 0).codRestrict _ _)) :=
      ⟨(twoCocycleComplexEquiv R L V).symm ω, him,
        (twoCocycleComplexEquiv R L V).apply_symm_apply ω⟩
    rwa [twoCoboundary_eq_range_diffOne R L V] at him2
  · intro hω
    rw [← twoCoboundary_eq_range_diffOne R L V] at hω
    rcases hω with ⟨c, ⟨y, hy⟩, rfl⟩
    refine ⟨y, ?_⟩
    have heKer : (eKer ((twoCocycleComplexEquiv R L V).symm
        ((twoCocycleComplexEquiv R L V).toLinearMap c))).1 = c.1 := by
      change ((twoCocycleComplexEquiv R L V).symm (twoCocycleComplexEquiv R L V c)).1 = c.1
      rw [LinearEquiv.symm_apply_apply]
    rw [heKer]
    have hfy : S.f.hom y = compatibleDiffSucc R L V ρ 0 y := by rw [hf]; rfl
    exact hfy.trans (congr_arg Subtype.val hy)

private noncomputable def compatibleSecondCohomologyLeftEquiv :
    CompatibleSecondCohomology R L V ≃ₗ[R]
      ((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).sc' 1 2
        3).moduleCatLeftHomologyData.H :=
  let qMap := Submodule.liftQ (CompatibleTwoCoboundary R L V)
    (compatibleSecondCohomologyProj R L V)
    (le_of_eq (ker_compatibleSecondCohomologyProj R L V).symm)
  have hqBij : Function.Bijective qMap := by
    refine ⟨?_, fun h ↦ ?_⟩
    · dsimp only [qMap]
      rw [← LinearMap.ker_eq_bot,
        Submodule.ker_liftQ_eq_bot _ _ _ (le_of_eq (ker_compatibleSecondCohomologyProj R L V))]
    · obtain ⟨ω, rfl⟩ := compatibleSecondCohomologyProj_surjective R L V h
      exact ⟨secondCohomologyMk R L V ω, by
        rw [secondCohomologyMk_apply]; exact Submodule.liftQ_apply _ _ _⟩
  LinearEquiv.ofBijective qMap hqBij

private theorem compatibleSecondCohomologyLeftEquiv_apply_mk (ω : CompatibleTwoCocycle R L V) :
    compatibleSecondCohomologyLeftEquiv R L V (secondCohomologyMk R L V ω) =
      compatibleSecondCohomologyProj R L V ω := by
  rw [secondCohomologyMk_apply]
  exact Submodule.liftQ_apply (CompatibleTwoCoboundary R L V)
    (compatibleSecondCohomologyProj R L V) (h := (ker_compatibleSecondCohomologyProj R L V).ge) ω

/-- Isomorphism in `ModuleCat R` between `CompatibleSecondCohomology R L V` and
`compatibleCohomology R L V (CompatibleLieModule.trivial R L V) 2`. -/
noncomputable def compatibleSecondCohomologyIso :
    ModuleCat.of R (CompatibleSecondCohomology R L V) ≅
      compatibleCohomology R L V (CompatibleLieModule.trivial R L V) 2 :=
  let K := compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)
  let S := K.sc' 1 2 3
  (compatibleSecondCohomologyLeftEquiv R L V).toModuleIso ≪≫
    S.moduleCatHomologyIso.symm ≪≫
    (K.homologyIsoSc' 1 2 3 (by simp) (by simp)).symm

/-- Explicit class-level evaluation formula for `(compatibleSecondCohomologyIso R L V).hom`
on `secondCohomologyMk R L V ω`. -/
theorem compatibleSecondCohomologyIso_apply (ω : CompatibleTwoCocycle R L V) :
    (compatibleSecondCohomologyIso R L V).hom (secondCohomologyMk R L V ω) =
      ((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).homologyIsoSc'
        1 2 3 (by simp) (by simp)).inv
        (((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).sc' 1 2
            3).moduleCatHomologyIso.inv
          (((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).sc' 1 2
              3).moduleCatLeftHomologyData.π.hom
            ((LinearEquiv.ofEq _ _
              (congr_arg LinearMap.ker
                (congr_arg ModuleCat.Hom.hom
                  (compatibleCochainComplex_d_succ R L V
                    (CompatibleLieModule.trivial R L V) 1)).symm))
              ((twoCocycleComplexEquiv R L V).symm ω)))) := by
  change ((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).homologyIsoSc'
      1 2 3 (by simp) (by simp)).inv
      (((compatibleCochainComplex R L V (CompatibleLieModule.trivial R L V)).sc' 1 2
          3).moduleCatHomologyIso.inv
        (compatibleSecondCohomologyLeftEquiv R L V (secondCohomologyMk R L V ω))) = _
  rw [compatibleSecondCohomologyLeftEquiv_apply_mk]
  rfl

end DegreeTwoComparison

end PaperLib.CompatibleLie

end
