/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Hecke.BoundaryLogDeriv

import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Dirichlet

/-!
# Boundary Examples and Non-Vacuity Benchmarks for Hecke L-Functions

This module instantiates the boundary oscillation and convergence theory of
`PaperLib.NumberTheory.Hecke.BoundaryLogDeriv` and `PaperLib.NumberTheory.Hecke.HeckeBoundary`
over `ℚ`, verifying that both branches of the norm-one idele class group `C_ℚ¹` dichotomy are
inhabited on genuine characters:

1. **Trivial on `C_ℚ¹`**: `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly_rat_one_bench`
   specializes `heckeCharVonMangoldtPoly_trivial_on_normOne` to `χ = 1` on `ℚ` and the compact
   singleton `{1 + I}`, obtaining the `1 + I` oscillation identity, decay of the analytic
   remainder to `0`, and Mertens' `O(1)` bound at `1`.
2. **Nontrivial on `C_ℚ¹`**: `PaperLib.NumberTheory.Hecke.exists_nontrivial_on_normOne_rat_bench`
   inflates the nontrivial quadratic Dirichlet character modulo `3` via
   `TauCeti.GlobalNumberFields.ratDirichletEquiv` to a unitary finite-order Hecke character
   `χ : HeckeCharacter ℚ` nontrivial on `IdeleClassGroup.normOne ℚ` with convergence
   `heckeCharVonMangoldtPoly χ 1 x → -logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) 1`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.NumberTheory.Hecke.heckeCharVonMangoldtPoly_rat_one_bench`: benchmark instantiation of
  the trivial-on-`C_ℚ¹` boundary theorem at `χ = 1` over `ℚ`.
* `PaperLib.NumberTheory.Hecke.exists_nontrivial_on_normOne_rat_bench`: concrete unitary Hecke
  character over `ℚ` nontrivial on `C_ℚ¹` (from the quadratic character modulo `3`) satisfying
  1-line convergence at `s = 1`.

## References

* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer-Verlag, New York (1980), doi:10.1007/978-1-4757-5927-3.
* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen*,
  Math. Z. **6** (1920), 11--51, doi:10.1007/bf01202991.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin (1999), doi:10.1007/978-3-662-03983-0.
-/

public noncomputable section

open Asymptotics Complex Filter NumberField Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions Topology
open scoped NNReal NumberField

namespace PaperLib.NumberTheory.Hecke

/-- Non-vacuity benchmark for the trivial-on-`C_ℚ¹` branch: the trivial character `1` on `ℚ`
with compact singleton `{1 + I}` satisfies every hypothesis of
`heckeCharVonMangoldtPoly_trivial_on_normOne`. -/
theorem heckeCharVonMangoldtPoly_rat_one_bench :
    ∃ f : ℝ → ℂ → ℂ,
      (∀ x : ℝ, 1 < x → ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ (f x) s) ∧
      (∀ x : ℝ, 1 < x →
        heckeCharVonMangoldtPoly (1 : HeckeCharacter ℚ) (1 + Complex.I) x =
          -logDeriv (dedekindZetaC ℚ) (1 + Complex.I) +
            (x : ℂ) ^ (-Complex.I) / (-Complex.I) + f x (1 + Complex.I)) ∧
      Tendsto (fun x : ℝ ↦ f x (1 + Complex.I)) atTop (𝓝 0) ∧
      (fun x : ℝ ↦ heckeCharVonMangoldtPoly (1 : HeckeCharacter ℚ) 1 x - (Real.log x : ℂ))
        =O[atTop] fun _ ↦ (1 : ℝ) := by
  obtain ⟨t₀, f, hχ, han, heq, hunif, hmert⟩ :=
    heckeCharVonMangoldtPoly_trivial_on_normOne (K := ℚ)
      HeckeCharacter.shift_one (fun _ _ ↦ rfl)
      (S := {1 + Complex.I}) isCompact_singleton
      (by intro z hz; simp [Set.mem_singleton_iff.mp hz])
  have ht0 : t₀ = 0 := by
    have h0 : HeckeCharacter.normPow ℚ (-(Complex.I * t₀)) = HeckeCharacter.normPow ℚ 0 := by
      rw [← hχ, HeckeCharacter.normPow_zero]
    have hneg := heckeCharacter_normPow_injective h0
    have him := congrArg Complex.im hneg
    simpa using him
  subst ht0
  refine ⟨f, han, fun x hx ↦ ?_, ?_, ?_⟩
  · have h := heq x hx (1 + Complex.I) (by simp) (by simp)
    simpa using h
  · exact hunif.tendsto_at (Set.mem_singleton (1 + Complex.I))
  · simpa using hmert

/-- Non-vacuity benchmark for the nontrivial-on-`C_ℚ¹` branch: constructs a unitary Hecke
character `χ : HeckeCharacter ℚ` nontrivial on `IdeleClassGroup.normOne ℚ` (via the nontrivial
quadratic Dirichlet character modulo `3`) and verifies convergence of
`heckeCharVonMangoldtPoly χ 1 x` to `-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) 1` as
`x → ∞`. -/
theorem exists_nontrivial_on_normOne_rat_bench :
    ∃ (χ : HeckeCharacter ℚ) (hχ : χ.shift = 0),
      (∃ c ∈ IdeleClassGroup.normOne ℚ, χ c ≠ 1) ∧
      Tendsto (fun x : ℝ ↦ heckeCharVonMangoldtPoly χ 1 x) atTop
        (𝓝 (-logDeriv (unitaryHeckeLFunctionMeromorphic χ hχ) 1)) := by
  let φ : (ZMod 3)ˣ →* ℂˣ :=
    { toFun := fun u ↦ if (u : ZMod 3) = 1 then (1 : ℂˣ) else (-1 : ℂˣ)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have ha : (a : ZMod 3) = 1 ∨ (a : ZMod 3) = 2 := by
          fin_cases a <;> decide
        have hb : (b : ZMod 3) = 1 ∨ (b : ZMod 3) = 2 := by
          fin_cases b <;> decide
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · simp [Units.val_mul, ha, hb]
        · have hne : (2 : ZMod 3) ≠ 1 := by decide
          simp [Units.val_mul, ha, hb, hne]
        · have hne : (2 : ZMod 3) ≠ 1 := by decide
          simp [Units.val_mul, ha, hb, hne]
        · have hne : (2 : ZMod 3) ≠ 1 := by decide
          have h22 : (2 : ZMod 3) * 2 = 1 := by decide
          simp [Units.val_mul, ha, hb, hne, h22] }
  let χ_dir : DirichletCharacter ℂ 3 := MulChar.ofUnitHom φ
  have hχ_dir_ne : χ_dir ≠ 1 := by
    intro h1
    have hval := congrArg (fun ψ : DirichletCharacter ℂ 3 ↦ ψ (2 : ZMod 3)) h1
    have h2 : IsUnit (2 : ZMod 3) := by decide
    obtain ⟨u, hu⟩ := h2
    have hne : (2 : ZMod 3) ≠ 1 := by decide
    have hu1 : u ≠ 1 := fun h ↦ hne (hu.symm.trans (by simp [h]))
    have hval1 : χ_dir (2 : ZMod 3) = -1 := by
      rw [← hu]
      change (MulChar.ofUnitHom φ (u : ZMod 3) : ℂ) = -1
      rw [MulChar.ofUnitHom_coe]
      simp [φ, hu1]
    have hval2 : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 :=
      MulChar.one_apply ⟨u, hu⟩
    rw [hval1, hval2] at hval
    norm_num at hval
  let η : RayClassCharacter (ratModulus 3 (by decide)) :=
    (ratDirichletEquiv 3 (by decide)).symm χ_dir
  have hη_ne : η ≠ 1 := by
    intro h1
    apply hχ_dir_ne
    have := congrArg (ratDirichletEquiv 3 (by decide)) h1
    simpa [η] using this
  let χ : HeckeCharacter ℚ := HeckeCharacter.ofRayClassCharacter _ η
  have hχ : χ.shift = 0 := HeckeCharacter.shift_ofRayClassCharacter η
  have hχ_fin : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofRayClassCharacter η
  have hχ_ne : χ ≠ 1 := fun h1 ↦ hη_ne (HeckeCharacter.ofRayClassCharacter_eq_one_iff.mp h1)
  have hnt : ∃ c ∈ IdeleClassGroup.normOne ℚ, χ c ≠ 1 := by
    rw [unitaryHeckeCharacter_nontrivial_on_normOne_iff hχ]
    intro t ht
    obtain ⟨n, hn_pos, hn_pow⟩ := (HeckeCharacter.isFiniteOrder_iff χ).mp hχ_fin
    have hpow1 : HeckeCharacter.normPow ℚ ((n : ℂ) * (Complex.I * t)) = 1 := by
      refine ContinuousMonoidHom.ext fun c ↦ ?_
      have hc := hn_pow c
      rw [ht] at hc
      apply Units.ext
      rw [HeckeCharacter.normPow_apply, ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one]
      have hpow_c : (((HeckeCharacter.normPow ℚ (Complex.I * t) c : ℂˣ) : ℂ) ^ n) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hc
      rw [HeckeCharacter.normPow_apply] at hpow_c
      rw [← Complex.cpow_nat_mul, mul_comm (n : ℂ)] at hpow_c
      simpa [mul_comm] using hpow_c
    have h0 : (n : ℂ) * (Complex.I * t) = 0 := by
      rw [← HeckeCharacter.normPow_zero] at hpow1
      exact heckeCharacter_normPow_injective hpow1
    have ht0 : t = 0 := by
      have h1 := mul_eq_zero.mp h0
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have h2 := h1.resolve_left hn0
      have h3 := (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
      exact Complex.ofReal_eq_zero.mp h3
    rw [ht0, Complex.ofReal_zero, mul_zero, HeckeCharacter.normPow_zero] at ht
    exact hχ_ne ht
  refine ⟨χ, hχ, hnt, ?_⟩
  have hunif := tendstoUniformlyOn_heckeCharVonMangoldtPoly hχ hnt
    (S := {(1 : ℂ)}) isCompact_singleton (by intro z hz; simp [Set.mem_singleton_iff.mp hz])
  exact hunif.tendsto_at (Set.mem_singleton 1)

end PaperLib.NumberTheory.Hecke
