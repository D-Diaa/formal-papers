/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RadialNodalSchrodinger.Defs

import PaperLib.Analysis.PDE.RadialNodalSchrodinger.TanakaPillar
import PaperLib.Meta.Megatheorem

/-!
# Open Three-Dimensional Subcritical Radial Nodal Ball Uniqueness Conjecture

While positive radial solutions (`P = 0`) of `-Δ_rad u + u = |u|^{p - 1} u` on `B_ρ ⊂ ℝ³` are
unconditionally unique and radially non-degenerate for all `ρ > 0` and `1 < p < 5`
(Kwong 1989; Zhang 1992; Kabeya–Tanaka 1999), and sign-changing cubic radial solutions (`p = 3`) are
unconditionally unique and radially non-degenerate for all `0 < ρ ≤ 1` and all nodal counts `P : ℕ`
(Tanaka 2016), uniqueness and radial non-degeneracy of sign-changing (`P ≥ 1`) radial solutions on
larger three-dimensional balls `ρ > 1` (and general subcritical exponents `1 < p < 5`) remain a
well-known open problem in elliptic PDE theory.

This module states the object-wise predicate
`PaperLib.RadialNodalSchrodinger.RadialNodalBallUniquenessAt ρ p P` and the global subcritical
conjecture `PaperLib.RadialNodalSchrodinger.RadialNodalBallUniquenessConjecture` as `Prop`
definitions under standard Lean axioms, proves unmarked spatial-amplitude rescaling equivalences
and boundary-sharpness refutations (`p = 1` and `p ≥ 5`) under standard Lean axioms, and records
the unconditionally proved `P = 0` (`1 < p < 5`, `ρ > 0`) and `p = 3`, `0 < ρ ≤ 1` special cases
as `@[megatheorem_corollary]` theorems.

## Main definitions

All declarations below live in namespace `PaperLib.RadialNodalSchrodinger`:

- `RadialNodalBallUniquenessAt`: object-wise existence, uniqueness on `[0, ρ]`, and radial
  non-degeneracy predicate for positive-origin `P`-nodal solutions on `B_ρ ⊂ ℝ³`.
- `RadialNodalBallUniquenessConjecture`: global subcritical (`ρ > 0`, `1 < p < 5`, `P : ℕ`)
  conjecture.

## Main results

All declarations below live in namespace `PaperLib.RadialNodalSchrodinger`:

- `RadialNodalBallUniquenessAt.existsUnique_and_nonDegenerate_rescaled`,
  `radialNodalBallUniquenessConjecture_iff_forall_rescaled`,
  `RadialNodalBallUniquenessConjecture.cubicUnitBall_existsUnique_and_nonDegenerate`: unmarked
  conditional rescaling consequences and equivalence under standard Lean axioms.
- `not_radialNodalBallUniquenessAt_one`, `not_radialNodalBallUniquenessAt_of_five_le`: unmarked
  endpoint sharpness refutations at `p = 1` and `p ≥ 5` under standard Lean axioms.
- `radialNodalBallUniquenessAt_zero`, `radialNodalBallUniquenessAt_three_of_le_one`: unconditionally
  proved special cases (`@[megatheorem_corollary]`).

## References

* [S. Tanaka, *Uniqueness of sign-changing radial solutions for Δu - u + |u|^{p-1}u = 0 in some
  ball and annulus*][tanaka-2016], J. Math. Anal. Appl. **439** (2016), no. 1, 154–170,
  Theorem 1.3, Proposition 4.1, and Lemma 5.2, doi:10.1016/j.jmaa.2016.02.036.
* [M. K. Kwong, *Uniqueness of positive solutions of Δu - u + u^p = 0 in R^n*][kwong-1989],
  Arch. Rational Mech. Anal. **105** (1989), no. 3, 243–266, Theorem 2,
  doi:10.1007/BF00251502.
* [Y. Kabeya and K. Tanaka, *Uniqueness of positive radial solutions of semilinear elliptic
  equations in R^n and Séré's non-degeneracy condition*][kabeya-tanaka-1999],
  Commun. Partial Differ. Equ. **24** (1999), no. 3–4, 563–598,
  doi:10.1080/03605309908821434.

## Tags

radial Schrödinger equation, nodal solutions, uniqueness conjecture, radial non-degeneracy
-/

public section

noncomputable section

open Set

namespace PaperLib.RadialNodalSchrodinger

/-! ### 1. Canonical Open Conjecture Statements -/

section Statement

/-- Object-wise radial nodal existence, uniqueness on `[0, ρ]`, and radial non-degeneracy predicate
for `-Δ_rad u + u = |u|^{p - 1} u` on `B_ρ ⊂ ℝ³` at nodal count `P : ℕ`. -/
def RadialNodalBallUniquenessAt (ρ p : ℝ) (P : ℕ) : Prop :=
  ∃ u : ℝ → ℝ,
    IsRadialNodalPowerSol ρ p 1 1 P u ∧
    (∀ v : ℝ → ℝ, IsRadialNodalPowerSol ρ p 1 1 P v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
    IsRadialPowerNonDegenerate ρ p 1 1 u

theorem radialNodalBallUniquenessAt_def (ρ p : ℝ) (P : ℕ) :
    RadialNodalBallUniquenessAt ρ p P ↔
      ∃ u : ℝ → ℝ,
        IsRadialNodalPowerSol ρ p 1 1 P u ∧
        (∀ v : ℝ → ℝ, IsRadialNodalPowerSol ρ p 1 1 P v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
        IsRadialPowerNonDegenerate ρ p 1 1 u := by
  unfold RadialNodalBallUniquenessAt; rfl

/-- **Three-Dimensional Subcritical Radial Nodal Ball Uniqueness Conjecture**
(Tanaka 2016): for every ball radius `ρ > 0`, subcritical exponent `1 < p < 5`, and nodal count
`P : ℕ`, `RadialNodalBallUniquenessAt ρ p P` holds. -/
def RadialNodalBallUniquenessConjecture : Prop :=
  ∀ ⦃ρ p : ℝ⦄, 0 < ρ → 1 < p → p < 5 → ∀ P : ℕ, RadialNodalBallUniquenessAt ρ p P

theorem radialNodalBallUniquenessConjecture_def :
    RadialNodalBallUniquenessConjecture ↔
      ∀ ⦃ρ p : ℝ⦄, 0 < ρ → 1 < p → p < 5 → ∀ P : ℕ, RadialNodalBallUniquenessAt ρ p P := by
  unfold RadialNodalBallUniquenessConjecture; rfl

end Statement

/-! ### 2. Conditional Rescaling Equivalences and Endpoint Sharpness (under standard Lean axioms) -/

section StandardLeanAxiomsProperties

/-- Spatial-amplitude transfer (under standard Lean axioms) from
`RadialNodalBallUniquenessAt (√λ * ρ) p P` to the general `(ρ, p, λ, μ, P)` problem. -/
theorem RadialNodalBallUniquenessAt.existsUnique_and_nonDegenerate_rescaled {ρ p lam μ : ℝ}
    {P : ℕ} (h : RadialNodalBallUniquenessAt (√lam * ρ) p P) (hp1 : 1 < p) (hlam : 0 < lam)
    (hμ : 0 < μ) :
    ∃ u : ℝ → ℝ,
      IsRadialNodalPowerSol ρ p lam μ P u ∧
      (∀ v : ℝ → ℝ, IsRadialNodalPowerSol ρ p lam μ P v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
      IsRadialPowerNonDegenerate ρ p lam μ u := by
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hα : 0 < radialPowerScaleFactor p lam μ := radialPowerScaleFactor_pos hlam hμ
  obtain ⟨w, hw_sol, hw_uniq, hw_nd⟩ := h
  refine ⟨radialPowerUnscale p lam μ w, ?_, ?_, ?_⟩
  · rw [← isRadialNodalPowerSol_rescale_iff hp1 hlam hμ P, radialPowerRescale_unscale hlam hμ]
    exact hw_sol
  · intro v hv r hr
    have hv_resc : IsRadialNodalPowerSol (√lam * ρ) p 1 1 P (radialPowerRescale p lam μ v) :=
      (isRadialNodalPowerSol_rescale_iff hp1 hlam hμ P v).mpr hv
    have hs : √lam * r ∈ Set.Icc 0 (√lam * ρ) :=
      ⟨mul_nonneg hsq.le hr.1, mul_le_mul_of_nonneg_left hr.2 hsq.le⟩
    have heq := hw_uniq (radialPowerRescale p lam μ v) hv_resc (√lam * r) hs
    rw [radialPowerRescale_apply, mul_div_cancel_left₀ r hsq.ne'] at heq
    calc v r = (radialPowerScaleFactor p lam μ)⁻¹ * (radialPowerScaleFactor p lam μ * v r) := by
          rw [inv_mul_cancel_left₀ hα.ne']
      _ = radialPowerUnscale p lam μ w r := by
          rw [heq, radialPowerUnscale_apply]
  · rw [← isRadialPowerNonDegenerate_rescale_iff hp1 hlam hμ, radialPowerRescale_unscale hlam hμ]
    exact hw_nd

/-- Equivalence (under standard Lean axioms) between `RadialNodalBallUniquenessConjecture` and
existence, uniqueness on `[0, ρ]`, and radial non-degeneracy across all positive parameters
`(ρ, λ, μ)` and `1 < p < 5`. -/
theorem radialNodalBallUniquenessConjecture_iff_forall_rescaled :
    RadialNodalBallUniquenessConjecture ↔
      ∀ ⦃ρ p lam μ : ℝ⦄, 0 < ρ → 1 < p → p < 5 → 0 < lam → 0 < μ → ∀ P : ℕ,
        ∃ u : ℝ → ℝ,
          IsRadialNodalPowerSol ρ p lam μ P u ∧
          (∀ v : ℝ → ℝ, IsRadialNodalPowerSol ρ p lam μ P v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
          IsRadialPowerNonDegenerate ρ p lam μ u := by
  constructor
  · intro hconj ρ p lam μ hρ hp1 hp5 hlam hμ P
    have hball := hconj (mul_pos (Real.sqrt_pos.mpr hlam) hρ) hp1 hp5 P
    exact hball.existsUnique_and_nonDegenerate_rescaled hp1 hlam hμ
  · intro hall ρ p hρ hp1 hp5 P
    exact hall hρ hp1 hp5 zero_lt_one zero_lt_one P

/-- Conditional cubic unit-ball specialization (under standard Lean axioms) for arbitrary `λ > 0`,
`μ > 0`, and `P : ℕ`. -/
theorem RadialNodalBallUniquenessConjecture.cubicUnitBall_existsUnique_and_nonDegenerate
    (hconj : RadialNodalBallUniquenessConjecture) {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (P : ℕ) :
    ∃ u : ℝ → ℝ,
      IsRadialNodalPowerSol 1 3 lam μ P u ∧
      (∀ v : ℝ → ℝ, IsRadialNodalPowerSol 1 3 lam μ P v → ∀ r ∈ Set.Icc 0 1, v r = u r) ∧
      IsRadialPowerNonDegenerate 1 3 lam μ u :=
  (radialNodalBallUniquenessConjecture_iff_forall_rescaled.mp hconj)
    zero_lt_one (by norm_num) (by norm_num) hlam hμ P

/-- Sharpness of the lower exponent bound `1 < p`: at `p = 1`, `-Δ_rad u + u = u` reduces to
`-Δ_rad u = 0`, which admits no positive-origin `P`-nodal solution on `B_ρ` (`ρ > 0`). -/
theorem not_radialNodalBallUniquenessAt_one {ρ : ℝ} (hρ : 0 < ρ) (P : ℕ) :
    ¬ RadialNodalBallUniquenessAt ρ 1 P := by
  rintro ⟨u, hu_nodal, _, _⟩
  obtain ⟨hu_sol, _, hu0⟩ := isRadialNodalPowerSol_iff.mp hu_nodal
  have hu_harm : IsRadialPowerBallSol ρ 1 0 0 u :=
    ⟨hu_sol.contDiff_two, hu_sol.deriv_zero, hu_sol.eval_radius, fun r hr ↦ by
      have heq := hu_sol.eq_on_Ioo r hr
      rw [signedPower_one] at heq
      linarith⟩
  have hzero :=
    eq_zero_on_Icc_of_isRadialPowerBallSol_of_nonpos hρ le_rfl le_rfl le_rfl hu_harm 0
      (left_mem_Icc.mpr hρ.le)
  exact hu0.ne' hzero

/-- Sharpness of the upper Sobolev exponent bound `p < 5`: for `p ≥ 5` and `ρ > 0`, Pohozaev's
identity rules out any positive-origin `P`-nodal radial solution on `B_ρ`. -/
theorem not_radialNodalBallUniquenessAt_of_five_le {ρ p : ℝ} (hρ : 0 < ρ) (hp5 : 5 ≤ p) (P : ℕ) :
    ¬ RadialNodalBallUniquenessAt ρ p P := by
  rintro ⟨u, hu_sol, _, _⟩
  exact not_isRadialNodalPowerSol_of_five_le hρ hp5 zero_lt_one zero_le_one P u hu_sol

end StandardLeanAxiomsProperties

/-! ### 3. Unconditionally Proved Special Cases (`@[megatheorem_corollary]`) -/

section ProvedSpecialCases

/-- For `P = 0`, `RadialNodalBallUniquenessAt ρ p 0` holds unconditionally for all `ρ > 0` and
`1 < p < 5` by Kwong–Zhang–Kabeya–Tanaka. -/
@[megatheorem_corollary]
theorem radialNodalBallUniquenessAt_zero {ρ p : ℝ} (hρ : 0 < ρ) (hp1 : 1 < p) (hp5 : p < 5) :
    RadialNodalBallUniquenessAt ρ p 0 := by
  obtain ⟨u, hu_sol, _, hu_uniq, hu_nd⟩ :=
    kwong_zhang_kabeyaTanaka_radialPositiveBall_existsUnique_and_nonDegenerate hρ hp1 hp5
  exact ⟨u, hu_sol, hu_uniq, hu_nd⟩

/-- For `p = 3` and `0 < ρ ≤ 1`, `RadialNodalBallUniquenessAt ρ 3 P` holds unconditionally for every
nodal count `P : ℕ` by Tanaka (2016). -/
@[megatheorem_corollary]
theorem radialNodalBallUniquenessAt_three_of_le_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (P : ℕ) :
    RadialNodalBallUniquenessAt ρ 3 P :=
  tanaka_cubicRadialNodalBall_existsUnique_and_nonDegenerate hρ hρ1 P

end ProvedSpecialCases

end PaperLib.RadialNodalSchrodinger
