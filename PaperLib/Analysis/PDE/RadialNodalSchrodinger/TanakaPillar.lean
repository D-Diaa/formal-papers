/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RadialNodalSchrodinger.Defs
import PaperLib.Meta.Megatheorem

/-!
# Published Uniqueness and Non-Degeneracy Pillars for Radial Schrödinger Equations on Balls

This module states the two canonical published uniqueness and radial non-degeneracy pillars on
three-dimensional balls `B_ρ ⊂ ℝ³` for semilinear power-type Schrödinger equations:

1. **Kwong (1989) – Zhang (1992) – Kabeya–Tanaka (1999)**: for every `ρ > 0` and subcritical
   exponent `1 < p < 5`, the normalized problem `-Δ_rad u + u = |u|^{p - 1} u` on `B_ρ` admits a
   positive-origin `0`-nodal classical radial solution `u` (strictly positive on `[0, ρ)`), unique
   on `[0, ρ]`, which is radially non-degenerate on `B_ρ`.
2. **Tanaka (2016, Theorem 1.3 & Lemma 5.2)**: for every `0 < ρ ≤ 1` and nodal count `P : ℕ`, the
   normalized cubic problem `-Δ_rad u + u = u³` on `B_ρ` admits a positive-origin `P`-nodal
   classical radial solution `u`, unique on `[0, ρ]`, which is radially non-degenerate on `B_ρ`.

Using the standard Lean axioms spatial and amplitude scaling equivalences proved in
`PaperLib.Analysis.PDE.RadialNodalSchrodinger.Defs`, we derive `@[megatheorem_corollary]`
existence, uniqueness, and radial non-degeneracy theorems for general positive parameters `(λ, μ)`,
alongside unmarked standard Lean axioms base and endpoint-sharpness theorems.

## Main results

All declarations below live in namespace `PaperLib.RadialNodalSchrodinger`:

- `kwong_zhang_kabeyaTanaka_radialPositiveBall_existsUnique_and_nonDegenerate`: canonical
  subcritical positive-solution uniqueness and radial non-degeneracy pillar (`P = 0`, `1 < p < 5`,
  `ρ > 0`).
- `tanaka_cubicRadialNodalBall_existsUnique_and_nonDegenerate`: canonical Tanaka cubic
  sign-changing radial uniqueness and radial non-degeneracy pillar (`p = 3`, `0 < ρ ≤ 1`, `P : ℕ`).
- `radialPositiveBall_existsUnique_and_nonDegenerate`: rescaled positive-solution corollary for
  `ρ > 0`, `1 < p < 5`, `λ > 0`, `μ > 0`.
- `cubicRadialNodalBall_existsUnique_and_nonDegenerate`: rescaled cubic `P`-nodal corollary for
  `ρ > 0`, `λ > 0`, `μ > 0`, `√λ * ρ ≤ 1`.
- `cubicRadialUnitBall_existsUnique_and_nonDegenerate`: unified unit-ball (`ρ = 1`) cubic
  corollary covering `P = 0` for all `λ > 0` and arbitrary `P : ℕ` for `0 < λ ≤ 1`.
- `exists_radialPositiveBall_trivial_nonDegenerate`: unconditional trivial-branch solvability and
  radial non-degeneracy for `u ≡ 0` (`p > 1`).
- `not_exists_radialPositiveBall_of_five_le`: unconditional Pohozaev nonexistence of positive
  radial solutions for `p ≥ 5`.
- `exists_two_distinct_radialPositiveBall_one`: unconditional linear eigenmode non-uniqueness and
  degeneracy counterexample at `p = 1`.
- `not_exists_cubicRadialNodalBall_of_nonpos`: unconditional defocusing nonexistence of cubic
  nodal solutions for `λ ≥ 0`, `μ ≤ 0`.

## References

* [M. K. Kwong, *Uniqueness of positive solutions of Δu - u + u^p = 0 in R^n*][kwong-1989],
  Arch. Rational Mech. Anal. **105** (1989), no. 3, 243–266, Theorem 2,
  doi:10.1007/BF00251502.
* L. Q. Zhang, *Uniqueness of positive solutions of Δu - u + u^p = 0 in a ball*,
  Commun. Partial Differ. Equ. **17** (1992), no. 7–8, 1141–1164, Theorem 1.1.
* [Y. Kabeya and K. Tanaka, *Uniqueness of positive radial solutions of semilinear elliptic
  equations in R^n and Séré's non-degeneracy condition*][kabeya-tanaka-1999],
  Commun. Partial Differ. Equ. **24** (1999), no. 3–4, 563–598,
  doi:10.1080/03605309908821434.
* [S. Tanaka, *Uniqueness of sign-changing radial solutions for Δu - u + |u|^{p-1}u = 0 in some
  ball and annulus*][tanaka-2016], J. Math. Anal. Appl. **439** (2016), no. 1, 154–170,
  Theorem 1.3, Proposition 4.1, and Lemma 5.2, doi:10.1016/j.jmaa.2016.02.036.

## Tags

radial Schrödinger equation, uniqueness, radial non-degeneracy, nodal solutions, Pohozaev identity
-/

public section

noncomputable section

open Set

namespace PaperLib.RadialNodalSchrodinger

/-! ### 1. Canonical Published Uniqueness and Non-Degeneracy Pillars -/

section Pillars

/-- **Kwong–Zhang–Kabeya–Tanaka Positive Radial Uniqueness and Non-Degeneracy Pillar**
(M. K. Kwong, *Arch. Rational Mech. Anal.* **105** (1989), no. 3, 243–266, Theorem 2,
doi:10.1007/BF00251502; L. Q. Zhang, *Commun. Partial Differ. Equ.* **17** (1992), no. 7–8,
1141–1164, Theorem 1.1; Y. Kabeya and K. Tanaka, *Commun. Partial Differ. Equ.* **24** (1999),
no. 3–4, 563–598, doi:10.1080/03605309908821434): for every ball radius `ρ > 0` and subcritical
exponent `1 < p < 5` in `ℝ³`, the radial equation `-Δ_rad u + u = |u|^{p - 1} u` on `B_ρ` admits a
positive-origin `0`-nodal classical radial solution `u` that is strictly positive on `[0, ρ)`,
unique on `[0, ρ]`, and radially non-degenerate on `B_ρ`.
-/
megatheorem kwong_zhang_kabeyaTanaka_radialPositiveBall_existsUnique_and_nonDegenerate {ρ p : ℝ}
    (hρ : 0 < ρ) (hp1 : 1 < p) (hp5 : p < 5) :
    ∃ u : ℝ → ℝ,
      IsRadialNodalPowerSol ρ p 1 1 0 u ∧
      (∀ r ∈ Set.Ico 0 ρ, 0 < u r) ∧
      (∀ v : ℝ → ℝ, IsRadialNodalPowerSol ρ p 1 1 0 v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
      IsRadialPowerNonDegenerate ρ p 1 1 u

/-- **Tanaka Cubic Sign-Changing Radial Uniqueness and Non-Degeneracy Pillar**
(S. Tanaka, *Uniqueness of sign-changing radial solutions for Δu - u + |u|^{p-1}u = 0 in some ball
and annulus*, *J. Math. Anal. Appl.* **439** (2016), no. 1, 154–170, Theorem 1.3, Proposition 4.1,
and Lemma 5.2, doi:10.1016/j.jmaa.2016.02.036): for every ball radius `0 < ρ ≤ 1` in `ℝ³` and every
nodal count
`P : ℕ`, the cubic radial equation `-Δ_rad u + u = u³` on `B_ρ` admits a positive-origin `P`-nodal
classical radial solution `u`, unique on `[0, ρ]`, which is radially non-degenerate on `B_ρ`.
-/
megatheorem tanaka_cubicRadialNodalBall_existsUnique_and_nonDegenerate {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (P : ℕ) :
    ∃ u : ℝ → ℝ,
      IsRadialNodalPowerSol ρ 3 1 1 P u ∧
      (∀ v : ℝ → ℝ, IsRadialNodalPowerSol ρ 3 1 1 P v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
      IsRadialPowerNonDegenerate ρ 3 1 1 u

end Pillars

/-! ### 2. Rescaled `@[megatheorem_corollary]` Consequences -/

section RescaledCorollaries

/-- Rescaled subcritical positive radial existence, strict interior positivity, uniqueness on
`[0, ρ]`, and radial non-degeneracy for `-Δ_rad u + λ u = μ |u|^{p - 1} u` on `B_ρ ⊂ ℝ³`. -/
@[megatheorem_corollary]
theorem radialPositiveBall_existsUnique_and_nonDegenerate {ρ p lam μ : ℝ}
    (hρ : 0 < ρ) (hp1 : 1 < p) (hp5 : p < 5) (hlam : 0 < lam) (hμ : 0 < μ) :
    ∃ u : ℝ → ℝ,
      IsRadialNodalPowerSol ρ p lam μ 0 u ∧
      (∀ r ∈ Set.Ico 0 ρ, 0 < u r) ∧
      (∀ v : ℝ → ℝ, IsRadialNodalPowerSol ρ p lam μ 0 v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
      IsRadialPowerNonDegenerate ρ p lam μ u := by
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hα : 0 < radialPowerScaleFactor p lam μ := radialPowerScaleFactor_pos hlam hμ
  obtain ⟨w, hw_sol, hw_pos, hw_uniq, hw_nd⟩ :=
    kwong_zhang_kabeyaTanaka_radialPositiveBall_existsUnique_and_nonDegenerate
      (mul_pos hsq hρ) hp1 hp5
  refine ⟨radialPowerUnscale p lam μ w, ?_, ?_, ?_, ?_⟩
  · rw [← isRadialNodalPowerSol_rescale_iff hp1 hlam hμ 0, radialPowerRescale_unscale hlam hμ]
    exact hw_sol
  · intro r hr
    have hs : √lam * r ∈ Set.Ico 0 (√lam * ρ) :=
      ⟨mul_nonneg hsq.le hr.1, mul_lt_mul_of_pos_left hr.2 hsq⟩
    rw [radialPowerUnscale_apply]
    exact mul_pos (inv_pos.mpr hα) (hw_pos (√lam * r) hs)
  · intro v hv r hr
    have hv_resc : IsRadialNodalPowerSol (√lam * ρ) p 1 1 0 (radialPowerRescale p lam μ v) :=
      (isRadialNodalPowerSol_rescale_iff hp1 hlam hμ 0 v).mpr hv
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

/-- Rescaled cubic sign-changing radial existence, uniqueness on `[0, ρ]`, and radial
non-degeneracy for `-Δ_rad u + λ u = μ u³` on `B_ρ ⊂ ℝ³` whenever `√λ * ρ ≤ 1`. -/
@[megatheorem_corollary]
theorem cubicRadialNodalBall_existsUnique_and_nonDegenerate {ρ lam μ : ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hμ : 0 < μ) (hscale : √lam * ρ ≤ 1) (P : ℕ) :
    ∃ u : ℝ → ℝ,
      IsRadialNodalPowerSol ρ 3 lam μ P u ∧
      (∀ v : ℝ → ℝ, IsRadialNodalPowerSol ρ 3 lam μ P v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
      IsRadialPowerNonDegenerate ρ 3 lam μ u := by
  have hp1 : (1 : ℝ) < 3 := by norm_num
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hα : 0 < radialPowerScaleFactor 3 lam μ := radialPowerScaleFactor_pos hlam hμ
  obtain ⟨w, hw_sol, hw_uniq, hw_nd⟩ :=
    tanaka_cubicRadialNodalBall_existsUnique_and_nonDegenerate (mul_pos hsq hρ) hscale P
  refine ⟨radialPowerUnscale 3 lam μ w, ?_, ?_, ?_⟩
  · rw [← isRadialNodalPowerSol_rescale_iff hp1 hlam hμ P, radialPowerRescale_unscale hlam hμ]
    exact hw_sol
  · intro v hv r hr
    have hv_resc : IsRadialNodalPowerSol (√lam * ρ) 3 1 1 P (radialPowerRescale 3 lam μ v) :=
      (isRadialNodalPowerSol_rescale_iff hp1 hlam hμ P v).mpr hv
    have hs : √lam * r ∈ Set.Icc 0 (√lam * ρ) :=
      ⟨mul_nonneg hsq.le hr.1, mul_le_mul_of_nonneg_left hr.2 hsq.le⟩
    have heq := hw_uniq (radialPowerRescale 3 lam μ v) hv_resc (√lam * r) hs
    rw [radialPowerRescale_apply, mul_div_cancel_left₀ r hsq.ne'] at heq
    calc v r = (radialPowerScaleFactor 3 lam μ)⁻¹ * (radialPowerScaleFactor 3 lam μ * v r) := by
          rw [inv_mul_cancel_left₀ hα.ne']
      _ = radialPowerUnscale 3 lam μ w r := by
          rw [heq, radialPowerUnscale_apply]
  · rw [← isRadialPowerNonDegenerate_rescale_iff hp1 hlam hμ, radialPowerRescale_unscale hlam hμ]
    exact hw_nd

/-- Unified unit-ball (`ρ = 1`) cubic radial existence, uniqueness on `[0, 1]`, and radial
non-degeneracy for `-Δ_rad u + λ u = μ u³`: holds for `P = 0` at every `λ > 0`, and for arbitrary
`P : ℕ` whenever `0 < λ ≤ 1`. -/
@[megatheorem_corollary]
theorem cubicRadialUnitBall_existsUnique_and_nonDegenerate {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) {P : ℕ} (hregime : P = 0 ∨ lam ≤ 1) :
    ∃ u : ℝ → ℝ,
      IsRadialNodalPowerSol 1 3 lam μ P u ∧
      (∀ v : ℝ → ℝ, IsRadialNodalPowerSol 1 3 lam μ P v → ∀ r ∈ Set.Icc 0 1, v r = u r) ∧
      IsRadialPowerNonDegenerate 1 3 lam μ u := by
  rcases hregime with rfl | hlam1
  · obtain ⟨u, hu_sol, _, hu_uniq, hu_nd⟩ :=
      radialPositiveBall_existsUnique_and_nonDegenerate (p := 3) zero_lt_one (by norm_num)
        (by norm_num) hlam hμ
    exact ⟨u, hu_sol, hu_uniq, hu_nd⟩
  · have hscale : √lam * 1 ≤ 1 := by
      rw [mul_one]
      exact Real.sqrt_le_one.mpr hlam1
    exact cubicRadialNodalBall_existsUnique_and_nonDegenerate zero_lt_one hlam hμ hscale P

end RescaledCorollaries

/-! ### 3. Unmarked Base and Sharpness Theorems (under standard Lean axioms) -/

section BaseAndSharpness

/-- For every `ρ > 0` and `p > 1`, the zero profile `u ≡ 0` is a classical radial solution of
`-Δ_rad u + u = |u|^{p - 1} u` on `B_ρ` and is radially non-degenerate on `B_ρ`. -/
theorem exists_radialPositiveBall_trivial_nonDegenerate {ρ p : ℝ} (hρ : 0 < ρ) (hp1 : 1 < p) :
    IsRadialPowerBallSol ρ p 1 1 0 ∧ IsRadialPowerNonDegenerate ρ p 1 1 0 := by
  refine ⟨⟨contDiff_const, by simp, rfl, fun r _ ↦ ?_⟩,
    isRadialPowerNonDegenerate_zero hρ hp1 zero_le_one⟩
  rw [radialLaplacian3D_def, show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl]
  simp [signedPower_zero]

/-- Sharpness of `p < 5`: for `ρ > 0` and `p ≥ 5`, no positive-origin `0`-nodal classical radial
solution of `-Δ_rad u + u = |u|^{p - 1} u` exists on `B_ρ`. -/
theorem not_exists_radialPositiveBall_of_five_le {ρ p : ℝ} (hρ : 0 < ρ) (hp5 : 5 ≤ p) :
    ¬ ∃ u : ℝ → ℝ, IsRadialNodalPowerSol ρ p 1 1 0 u := by
  rintro ⟨u, hu⟩
  exact not_isRadialNodalPowerSol_of_five_le hρ hp5 zero_lt_one zero_le_one 0 u hu

/-- Sharpness of `p > 1`: at `p = 1` and resonant parameter `μ = 1 + (π / ρ)^2`, there exist two
distinct positive-origin `0`-nodal radial solutions on `B_ρ` (`ρ > 0`), and `u₁` fails to be
radially non-degenerate. -/
theorem exists_two_distinct_radialPositiveBall_one {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u₁ u₂ : ℝ → ℝ,
      IsRadialNodalPowerSol ρ 1 1 (1 + (Real.pi / ρ) ^ 2) 0 u₁ ∧
      IsRadialNodalPowerSol ρ 1 1 (1 + (Real.pi / ρ) ^ 2) 0 u₂ ∧
      u₁ ≠ u₂ ∧
      ¬ IsRadialPowerNonDegenerate ρ 1 1 (1 + (Real.pi / ρ) ^ 2) u₁ :=
  ⟨radialSincEigenmode ρ 1, radialSincEigenmode ρ 2,
    isRadialNodalPowerSol_radialSincEigenmode hρ zero_lt_one,
    isRadialNodalPowerSol_radialSincEigenmode hρ (by norm_num),
    radialSincEigenmode_ne_of_ne ρ (by norm_num),
    not_isRadialPowerNonDegenerate_radialSincEigenmode hρ 1⟩

/-- Defocusing sharpness: for `ρ > 0`, `λ ≥ 0`, `μ ≤ 0`, and every `P : ℕ`, no positive-origin
`P`-nodal classical radial solution of `-Δ_rad u + λ u = μ u³` exists on `B_ρ`. -/
theorem not_exists_cubicRadialNodalBall_of_nonpos {ρ lam μ : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam)
    (hμ : μ ≤ 0) (P : ℕ) :
    ¬ ∃ u : ℝ → ℝ, IsRadialNodalPowerSol ρ 3 lam μ P u := by
  rintro ⟨u, hu⟩
  exact not_isRadialNodalPowerSol_of_nonpos hρ (by norm_num) hlam hμ P u hu

example :
    IsRadialPowerBallSol 1 3 1 1 0 ∧
      IsRadialPowerNonDegenerate 1 3 1 1 0 ∧
      ¬ ∃ u : ℝ → ℝ, IsRadialNodalPowerSol 1 3 1 (-1) 0 u :=
  ⟨(exists_radialPositiveBall_trivial_nonDegenerate zero_lt_one (by norm_num)).1,
    (exists_radialPositiveBall_trivial_nonDegenerate zero_lt_one (by norm_num)).2,
    not_exists_cubicRadialNodalBall_of_nonpos zero_lt_one zero_le_one (by norm_num) 0⟩

end BaseAndSharpness

end PaperLib.RadialNodalSchrodinger
