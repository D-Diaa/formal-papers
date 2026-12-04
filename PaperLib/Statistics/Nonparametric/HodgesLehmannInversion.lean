/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# General Hodges–Lehmann Monotone Test-Inversion Estimators and Asymptotic Normality

This module develops the general Hodges–Lehmann test-inversion construction for an antitone
estimating function `g : ℝ → ℝ` around a reference level `μ : ℝ`:

* `ProbabilityTheory.hlLower g μ` (`sSup {τ : ℝ | μ < g τ}`),
* `ProbabilityTheory.hlUpper g μ` (`sInf {τ : ℝ | g τ < μ}`), and
* `ProbabilityTheory.hlEstimator g μ` (`(hlLower g μ + hlUpper g μ) / 2`).

We establish the deterministic order bounds and inversion inequalities, translation equivariance,
rational-grid `sSup`/`sInf` characterizations, Borel measurability from rational-coordinate
measurability, the finite-sample probability sandwich relating sublevel events of `hlUpper`,
`hlEstimator`, and `hlLower` to sublevel events of `g`, a sharp deterministic step-function
boundary witness showing why strict inequality `< a` is required in the right-hand bound, and the
Hodges–Lehmann central limit theorem via local alternatives together with a Gaussian-location
example.

## Main definitions

* `ProbabilityTheory.hlLower`, `ProbabilityTheory.hlUpper`, `ProbabilityTheory.hlEstimator`:
  lower, upper, and midpoint Hodges–Lehmann test-inversion estimators.

## Main results

* `ProbabilityTheory.hlLower_def`, `ProbabilityTheory.hlLower_apply`,
  `ProbabilityTheory.hlUpper_def`, `ProbabilityTheory.hlUpper_apply`,
  `ProbabilityTheory.hlEstimator_def`, `ProbabilityTheory.hlEstimator_apply`: definitional
  unfolding identities.
* `ProbabilityTheory.bddAbove_lt_of_antitone`, `ProbabilityTheory.bddBelow_lt_of_antitone`,
  `ProbabilityTheory.hlLower_le_hlUpper`, `ProbabilityTheory.hlLower_le_hlEstimator`,
  `ProbabilityTheory.hlEstimator_le_hlUpper`, `ProbabilityTheory.hlUpper_le_of_lt`,
  `ProbabilityTheory.le_hlLower_of_lt`, `ProbabilityTheory.hlEstimator_le_of_lt`,
  `ProbabilityTheory.le_hlEstimator_of_lt`, `ProbabilityTheory.le_of_hlLower_lt`,
  `ProbabilityTheory.le_of_hlUpper_lt`, `ProbabilityTheory.le_of_hlEstimator_lt`: deterministic
  order and inversion API for antitone estimating functions.
* `ProbabilityTheory.hlLower_shift`, `ProbabilityTheory.hlUpper_shift`,
  `ProbabilityTheory.hlEstimator_shift`, `ProbabilityTheory.hlEstimator_shift_of_antitone`:
  translation equivariance under horizontal shifts `τ ↦ g (τ - c)`.
* `ProbabilityTheory.hlLower_eq_sSup_rat`, `ProbabilityTheory.hlUpper_eq_sInf_rat`,
  `ProbabilityTheory.measurable_hlLower`, `ProbabilityTheory.measurable_hlUpper`,
  `ProbabilityTheory.measurable_hlEstimator`: rational restriction identities and Borel
  measurability.
* `ProbabilityTheory.measureReal_hlEstimator_sandwich`,
  `ProbabilityTheory.measureReal_hlEstimator_sandwich_add`,
  `ProbabilityTheory.exists_antitone_step_hlUpper_le_gt`: finite-sample probability sandwich and
  sharp step-function witness.
* `ProbabilityTheory.measureReal_le_eq_of_map_eq`,
  `ProbabilityTheory.tendsto_measureReal_hlEstimator_sub_le`,
  `ProbabilityTheory.tendsto_measureReal_hlEstimator_sub_le_of_map_eq`,
  `ProbabilityTheory.tendstoInDistribution_hlEstimator`,
  `ProbabilityTheory.tendstoInDistribution_hlEstimator_of_gaussianReal`,
  `ProbabilityTheory.exists_gaussianLocation_hlEstimator_witness`: asymptotic distribution theory
  via local alternatives and a Gaussian-location example.

## References

* J. L. Hodges Jr. and E. L. Lehmann, *Estimates of Location Based on Rank Tests*, Ann. Math.
  Statist. **34** (1963), 598–611, doi:10.1214/aoms/1177704172.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511802256.
* J. Hájek, Z. Šidák, and P. K. Sen, *Theory of Rank Tests*, Academic Press / Elsevier, 1999,
  doi:10.1016/b978-0-12-642350-1.x5017-6, ISBN 0-12-642350-4, Zbl 0944.62045.

## Tags

Hodges-Lehmann estimator, nonparametric statistics, test inversion, asymptotic normality,
local alternatives
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. General Hodges–Lehmann Estimator Definitions -/

section Definitions

/-- Lower Hodges–Lehmann test-inversion endpoint `sSup {τ : ℝ | μ < g τ}` for an antitone
estimating function `g : ℝ → ℝ` at reference level `μ : ℝ`. -/
@[expose] def hlLower (g : ℝ → ℝ) (μ : ℝ) : ℝ :=
  sSup {τ : ℝ | μ < g τ}

/-- Function-level unfolding of `ProbabilityTheory.hlLower`. -/
theorem hlLower_def (g : ℝ → ℝ) :
    hlLower g = fun μ ↦ sSup {τ : ℝ | μ < g τ} := by
  rfl

/-- Pointwise unfolding of `ProbabilityTheory.hlLower`. -/
@[grind =]
theorem hlLower_apply (g : ℝ → ℝ) (μ : ℝ) :
    hlLower g μ = sSup {τ : ℝ | μ < g τ} := by
  rfl

/-- Upper Hodges–Lehmann test-inversion endpoint `sInf {τ : ℝ | g τ < μ}` for an antitone
estimating function `g : ℝ → ℝ` at reference level `μ : ℝ`. -/
@[expose] def hlUpper (g : ℝ → ℝ) (μ : ℝ) : ℝ :=
  sInf {τ : ℝ | g τ < μ}

/-- Function-level unfolding of `ProbabilityTheory.hlUpper`. -/
theorem hlUpper_def (g : ℝ → ℝ) :
    hlUpper g = fun μ ↦ sInf {τ : ℝ | g τ < μ} := by
  rfl

/-- Pointwise unfolding of `ProbabilityTheory.hlUpper`. -/
@[grind =]
theorem hlUpper_apply (g : ℝ → ℝ) (μ : ℝ) :
    hlUpper g μ = sInf {τ : ℝ | g τ < μ} := by
  rfl

/-- Hodges–Lehmann midpoint estimator `(hlLower g μ + hlUpper g μ) / 2` obtained by inverting an
antitone estimating function `g : ℝ → ℝ` around reference level `μ : ℝ`. -/
@[expose] def hlEstimator (g : ℝ → ℝ) (μ : ℝ) : ℝ :=
  (hlLower g μ + hlUpper g μ) / 2

/-- Function-level unfolding of `ProbabilityTheory.hlEstimator`. -/
theorem hlEstimator_def (g : ℝ → ℝ) :
    hlEstimator g = fun μ ↦ (hlLower g μ + hlUpper g μ) / 2 := by
  rfl

/-- Pointwise unfolding of `ProbabilityTheory.hlEstimator`. -/
@[grind =]
theorem hlEstimator_apply (g : ℝ → ℝ) (μ : ℝ) :
    hlEstimator g μ = (hlLower g μ + hlUpper g μ) / 2 := by
  rfl

end Definitions

/-! ### 2. Deterministic Order, Sandwich, Shift, and Measurability API -/

section DeterministicOrder

/-- For an antitone function `g : ℝ → ℝ` and level `μ`, nonemptiness of `{τ | g τ < μ}` implies
that `{τ | μ < g τ}` is bounded above. -/
theorem bddAbove_lt_of_antitone {g : ℝ → ℝ} {μ : ℝ} (hg : Antitone g)
    (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) :
    BddAbove {τ : ℝ | μ < g τ} := by
  obtain ⟨b, hb⟩ := hhi
  refine ⟨b, fun τ hτ ↦ ?_⟩
  by_contra! hlt
  exact not_lt_of_ge (hg hlt.le) (lt_trans hb hτ)

/-- For an antitone function `g : ℝ → ℝ` and level `μ`, nonemptiness of `{τ | μ < g τ}` implies
that `{τ | g τ < μ}` is bounded below. -/
theorem bddBelow_lt_of_antitone {g : ℝ → ℝ} {μ : ℝ} (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) :
    BddBelow {τ : ℝ | g τ < μ} := by
  obtain ⟨a, ha⟩ := hlo
  refine ⟨a, fun τ hτ ↦ ?_⟩
  by_contra! hlt
  exact not_lt_of_ge (hg hlt.le) (lt_trans hτ ha)

/-- For an antitone function `g : ℝ → ℝ` with nonempty crossing sets around `μ`, the lower
Hodges--Lehmann endpoint does not exceed the upper endpoint. -/
theorem hlLower_le_hlUpper {g : ℝ → ℝ} {μ : ℝ} (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) :
    hlLower g μ ≤ hlUpper g μ := by
  rw [hlLower_apply, hlUpper_apply]
  refine csSup_le hlo fun τ₁ h₁ ↦ le_csInf hhi fun τ₂ h₂ ↦ ?_
  by_contra! hlt
  exact not_lt_of_ge (hg hlt.le) (lt_trans h₂ h₁)

/-- For an antitone function `g : ℝ → ℝ` with nonempty crossing sets around `μ`,
`hlLower g μ ≤ hlEstimator g μ`. -/
theorem hlLower_le_hlEstimator {g : ℝ → ℝ} {μ : ℝ} (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) :
    hlLower g μ ≤ hlEstimator g μ := by
  rw [hlEstimator_apply]
  linarith [hlLower_le_hlUpper hg hlo hhi]

/-- For an antitone function `g : ℝ → ℝ` with nonempty crossing sets around `μ`,
`hlEstimator g μ ≤ hlUpper g μ`. -/
theorem hlEstimator_le_hlUpper {g : ℝ → ℝ} {μ : ℝ} (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) :
    hlEstimator g μ ≤ hlUpper g μ := by
  rw [hlEstimator_apply]
  linarith [hlLower_le_hlUpper hg hlo hhi]

/-- If `g : ℝ → ℝ` is antitone with `{τ | μ < g τ}` nonempty and `g a < μ`, then
`hlUpper g μ ≤ a`. -/
theorem hlUpper_le_of_lt {g : ℝ → ℝ} {μ a : ℝ} (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (ha : g a < μ) :
    hlUpper g μ ≤ a := by
  rw [hlUpper_apply]
  exact csInf_le (bddBelow_lt_of_antitone hg hlo) ha

/-- If `g : ℝ → ℝ` is antitone with `{τ | g τ < μ}` nonempty and `μ < g a`, then
`a ≤ hlLower g μ`. -/
theorem le_hlLower_of_lt {g : ℝ → ℝ} {μ a : ℝ} (hg : Antitone g)
    (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) (ha : μ < g a) :
    a ≤ hlLower g μ := by
  rw [hlLower_apply]
  exact le_csSup (bddAbove_lt_of_antitone hg hhi) ha

/-- If `g : ℝ → ℝ` is antitone with `{τ | μ < g τ}` nonempty and `g a < μ`, then
`hlEstimator g μ ≤ a`. -/
theorem hlEstimator_le_of_lt {g : ℝ → ℝ} {μ a : ℝ} (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (ha : g a < μ) :
    hlEstimator g μ ≤ a :=
  (hlEstimator_le_hlUpper hg hlo ⟨a, ha⟩).trans (hlUpper_le_of_lt hg hlo ha)

/-- If `g : ℝ → ℝ` is antitone with `{τ | g τ < μ}` nonempty and `μ < g a`, then
`a ≤ hlEstimator g μ`. -/
theorem le_hlEstimator_of_lt {g : ℝ → ℝ} {μ a : ℝ} (hg : Antitone g)
    (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) (ha : μ < g a) :
    a ≤ hlEstimator g μ :=
  (le_hlLower_of_lt hg hhi ha).trans (hlLower_le_hlEstimator hg ⟨a, ha⟩ hhi)

/-- If `g : ℝ → ℝ` is antitone with `{τ | g τ < μ}` nonempty and `hlLower g μ < a`, then
`g a ≤ μ`. -/
theorem le_of_hlLower_lt {g : ℝ → ℝ} {μ a : ℝ} (hg : Antitone g)
    (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) (ha : hlLower g μ < a) :
    g a ≤ μ := by
  by_contra! hlt
  exact not_le_of_gt ha (le_hlLower_of_lt hg hhi hlt)

/-- If `g : ℝ → ℝ` is antitone with `{τ | g τ < μ}` nonempty and `hlUpper g μ < a`, then
`g a ≤ μ`. -/
theorem le_of_hlUpper_lt {g : ℝ → ℝ} {μ a : ℝ} (hg : Antitone g)
    (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) (ha : hlUpper g μ < a) :
    g a ≤ μ := by
  by_contra! hlt
  have hle : a ≤ hlUpper g μ :=
    (le_hlLower_of_lt hg hhi hlt).trans (hlLower_le_hlUpper hg ⟨a, hlt⟩ hhi)
  exact not_le_of_gt ha hle

/-- If `g : ℝ → ℝ` is antitone with `{τ | g τ < μ}` nonempty and `hlEstimator g μ < a`, then
`g a ≤ μ`. -/
theorem le_of_hlEstimator_lt {g : ℝ → ℝ} {μ a : ℝ} (hg : Antitone g)
    (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) (ha : hlEstimator g μ < a) :
    g a ≤ μ := by
  by_contra! hlt
  exact not_le_of_gt ha (le_hlEstimator_of_lt hg hhi hlt)

end DeterministicOrder

section ShiftEquivariance

private lemma setOf_comp_sub_eq_image_add (P : ℝ → Prop) (c : ℝ) :
    {τ : ℝ | P (τ - c)} = (· + c) '' {τ : ℝ | P τ} := by
  ext τ
  simp only [mem_ofPred_eq, mem_image]
  exact ⟨fun h ↦ ⟨τ - c, h, sub_add_cancel τ c⟩, fun ⟨σ, hσ, hστ⟩ ↦ by simpa [← hστ] using hσ⟩

/-- Translation equivariance of `hlLower` under horizontal shift `τ ↦ g (τ - c)` when
`{τ | μ < g τ}` is nonempty and bounded above. -/
theorem hlLower_shift {g : ℝ → ℝ} {μ : ℝ} (c : ℝ) (hlo : Set.Nonempty {τ : ℝ | μ < g τ})
    (hbdd : BddAbove {τ : ℝ | μ < g τ}) :
    hlLower (fun τ ↦ g (τ - c)) μ = hlLower g μ + c := by
  rw [hlLower_apply, hlLower_apply, setOf_comp_sub_eq_image_add (fun τ ↦ μ < g τ) c]
  obtain ⟨b, hb⟩ := hbdd
  have hbdd' : BddAbove ((· + c) '' {τ : ℝ | μ < g τ}) := by
    refine ⟨b + c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [hb hx]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hlo.image _) ?_
    rintro y ⟨x, hx, rfl⟩
    linarith [le_csSup ⟨b, hb⟩ hx]
  · rw [← le_sub_iff_add_le]
    refine csSup_le hlo fun x hx ↦ le_sub_iff_add_le.mpr ?_
    exact le_csSup hbdd' ⟨x, hx, rfl⟩

/-- Translation equivariance of `hlUpper` under horizontal shift `τ ↦ g (τ - c)` when
`{τ | g τ < μ}` is nonempty and bounded below. -/
theorem hlUpper_shift {g : ℝ → ℝ} {μ : ℝ} (c : ℝ) (hhi : Set.Nonempty {τ : ℝ | g τ < μ})
    (hbdd : BddBelow {τ : ℝ | g τ < μ}) :
    hlUpper (fun τ ↦ g (τ - c)) μ = hlUpper g μ + c := by
  rw [hlUpper_apply, hlUpper_apply, setOf_comp_sub_eq_image_add (fun τ ↦ g τ < μ) c]
  obtain ⟨a, ha⟩ := hbdd
  have hbdd' : BddBelow ((· + c) '' {τ : ℝ | g τ < μ}) := by
    refine ⟨a + c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [ha hx]
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf hhi fun x hx ↦ sub_le_iff_le_add.mpr ?_
    exact csInf_le hbdd' ⟨x, hx, rfl⟩
  · refine le_csInf (hhi.image _) ?_
    rintro y ⟨x, hx, rfl⟩
    linarith [csInf_le ⟨a, ha⟩ hx]

/-- Translation equivariance of `hlEstimator` under horizontal shift `τ ↦ g (τ - c)` when the
upper and lower crossing sets are nonempty and bounded above/below respectively. -/
theorem hlEstimator_shift {g : ℝ → ℝ} {μ : ℝ} (c : ℝ)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (hbdd_hi : BddAbove {τ : ℝ | μ < g τ})
    (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) (hbdd_lo : BddBelow {τ : ℝ | g τ < μ}) :
    hlEstimator (fun τ ↦ g (τ - c)) μ = hlEstimator g μ + c := by
  rw [hlEstimator_apply, hlEstimator_apply, hlLower_shift c hlo hbdd_hi,
    hlUpper_shift c hhi hbdd_lo]
  ring

/-- Translation equivariance of `hlEstimator` for an antitone function `g : ℝ → ℝ` with nonempty
crossing sets around `μ`. -/
theorem hlEstimator_shift_of_antitone {g : ℝ → ℝ} {μ : ℝ} (c : ℝ) (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) :
    hlEstimator (fun τ ↦ g (τ - c)) μ = hlEstimator g μ + c :=
  hlEstimator_shift c hlo (bddAbove_lt_of_antitone hg hhi) hhi
    (bddBelow_lt_of_antitone hg hlo)

end ShiftEquivariance

section RationalMeasurability

/-- For an antitone function `g : ℝ → ℝ` with nonempty crossing sets around `μ`, `hlLower g μ`
equals the supremum over rationals `q : ℚ` satisfying `μ < g q`. -/
theorem hlLower_eq_sSup_rat {g : ℝ → ℝ} {μ : ℝ} (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) :
    hlLower g μ = sSup ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | μ < g q}) := by
  rw [hlLower_apply]
  have hsub : (fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | μ < g q} ⊆ {τ : ℝ | μ < g τ} := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq
  obtain ⟨τ₀, hτ₀⟩ := hlo
  obtain ⟨q₀, hq₀_lt⟩ := exists_rat_lt τ₀
  have hq₀ : (q₀ : ℝ) ∈ (fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | μ < g q} :=
    ⟨q₀, lt_of_lt_of_le hτ₀ (hg hq₀_lt.le), rfl⟩
  have hne_rat : ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | μ < g q}).Nonempty := ⟨q₀, hq₀⟩
  have hbdd : BddAbove {τ : ℝ | μ < g τ} := bddAbove_lt_of_antitone hg hhi
  refine le_antisymm ?_ (csSup_le_csSup hbdd hne_rat hsub)
  refine csSup_le ⟨τ₀, hτ₀⟩ fun τ hτ ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self τ hε)
  have hq_mem : (q : ℝ) ∈ (fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | μ < g q} :=
    ⟨q, lt_of_lt_of_le hτ (hg hq_hi.le), rfl⟩
  have hq_le : (q : ℝ) ≤ sSup ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | μ < g q}) :=
    le_csSup (hbdd.mono hsub) hq_mem
  linarith

/-- For an antitone function `g : ℝ → ℝ` with nonempty crossing sets around `μ`, `hlUpper g μ`
equals the infimum over rationals `q : ℚ` satisfying `g q < μ`. -/
theorem hlUpper_eq_sInf_rat {g : ℝ → ℝ} {μ : ℝ} (hg : Antitone g)
    (hlo : Set.Nonempty {τ : ℝ | μ < g τ}) (hhi : Set.Nonempty {τ : ℝ | g τ < μ}) :
    hlUpper g μ = sInf ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | g q < μ}) := by
  rw [hlUpper_apply]
  have hsub : (fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | g q < μ} ⊆ {τ : ℝ | g τ < μ} := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq
  obtain ⟨τ₀, hτ₀⟩ := hhi
  obtain ⟨q₀, hq₀_gt⟩ := exists_rat_gt τ₀
  have hq₀ : (q₀ : ℝ) ∈ (fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | g q < μ} :=
    ⟨q₀, lt_of_le_of_lt (hg hq₀_gt.le) hτ₀, rfl⟩
  have hne_rat : ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | g q < μ}).Nonempty := ⟨q₀, hq₀⟩
  have hbdd : BddBelow {τ : ℝ | g τ < μ} := bddBelow_lt_of_antitone hg hlo
  refine le_antisymm (csInf_le_csInf hbdd hne_rat hsub) ?_
  refine le_csInf ⟨τ₀, hτ₀⟩ fun τ hτ ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right τ hε)
  have hq_mem : (q : ℝ) ∈ (fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | g q < μ} :=
    ⟨q, lt_of_le_of_lt (hg hq_lo.le) hτ, rfl⟩
  have hle_q : sInf ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | g q < μ}) ≤ (q : ℝ) :=
    csInf_le (hbdd.mono hsub) hq_mem
  linarith

/-- Measurability of `ω ↦ hlLower (g ω) μ` when each `g ω` is antitone with nonempty crossing
sets around `μ` and `ω ↦ g ω q` is measurable for every rational `q : ℚ`. -/
@[fun_prop]
theorem measurable_hlLower {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ} {μ : ℝ}
    (hg : ∀ ω, Antitone (g ω))
    (hlo : ∀ ω, Set.Nonempty {τ : ℝ | μ < g ω τ})
    (hhi : ∀ ω, Set.Nonempty {τ : ℝ | g ω τ < μ})
    (hmeas : ∀ q : ℚ, Measurable (fun ω ↦ g ω q)) :
    Measurable (fun ω ↦ hlLower (g ω) μ) := by
  refine measurable_of_Ioi fun r ↦ ?_
  have hset : (fun ω ↦ hlLower (g ω) μ) ⁻¹' Ioi r =
      ⋃ q : ℚ, ⋃ (_ : r < (q : ℝ)), {ω : Ω | μ < g ω q} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro hr
      rw [hlLower_eq_sSup_rat (hg ω) (hlo ω) (hhi ω)] at hr
      obtain ⟨τ₀, hτ₀⟩ := hlo ω
      obtain ⟨q₀, hq₀⟩ := exists_rat_lt τ₀
      have hne : ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | μ < g ω q}).Nonempty :=
        ⟨q₀, q₀, lt_of_lt_of_le hτ₀ (hg ω hq₀.le), rfl⟩
      obtain ⟨x, ⟨q, hq, rfl⟩, hrx⟩ := exists_lt_of_lt_csSup hne hr
      exact ⟨q, hrx, hq⟩
    · rintro ⟨q, hrq, hq⟩
      exact lt_of_lt_of_le hrq (le_hlLower_of_lt (hg ω) (hhi ω) hq)
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_lt measurable_const (hmeas q)

/-- Measurability of `ω ↦ hlUpper (g ω) μ` when each `g ω` is antitone with nonempty crossing
sets around `μ` and `ω ↦ g ω q` is measurable for every rational `q : ℚ`. -/
@[fun_prop]
theorem measurable_hlUpper {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ} {μ : ℝ}
    (hg : ∀ ω, Antitone (g ω))
    (hlo : ∀ ω, Set.Nonempty {τ : ℝ | μ < g ω τ})
    (hhi : ∀ ω, Set.Nonempty {τ : ℝ | g ω τ < μ})
    (hmeas : ∀ q : ℚ, Measurable (fun ω ↦ g ω q)) :
    Measurable (fun ω ↦ hlUpper (g ω) μ) := by
  refine measurable_of_Iio fun r ↦ ?_
  have hset : (fun ω ↦ hlUpper (g ω) μ) ⁻¹' Iio r =
      ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < r), {ω : Ω | g ω q < μ} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro hr
      rw [hlUpper_eq_sInf_rat (hg ω) (hlo ω) (hhi ω)] at hr
      obtain ⟨τ₀, hτ₀⟩ := hhi ω
      obtain ⟨q₀, hq₀⟩ := exists_rat_gt τ₀
      have hne : ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | g ω q < μ}).Nonempty :=
        ⟨q₀, q₀, lt_of_le_of_lt (hg ω hq₀.le) hτ₀, rfl⟩
      obtain ⟨x, ⟨q, hq, rfl⟩, hxr⟩ := exists_lt_of_csInf_lt hne hr
      exact ⟨q, hxr, hq⟩
    · rintro ⟨q, hqr, hq⟩
      exact lt_of_le_of_lt (hlUpper_le_of_lt (hg ω) (hlo ω) hq) hqr
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_lt (hmeas q) measurable_const

/-- Measurability of `ω ↦ hlEstimator (g ω) μ` when each `g ω` is antitone with nonempty crossing
sets around `μ` and `ω ↦ g ω q` is measurable for every rational `q : ℚ`. -/
@[fun_prop]
theorem measurable_hlEstimator {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ} {μ : ℝ}
    (hg : ∀ ω, Antitone (g ω))
    (hlo : ∀ ω, Set.Nonempty {τ : ℝ | μ < g ω τ})
    (hhi : ∀ ω, Set.Nonempty {τ : ℝ | g ω τ < μ})
    (hmeas : ∀ q : ℚ, Measurable (fun ω ↦ g ω q)) :
    Measurable (fun ω ↦ hlEstimator (g ω) μ) := by
  have hlower := measurable_hlLower hg hlo hhi hmeas
  have hupper := measurable_hlUpper hg hlo hhi hmeas
  have hmid : (fun ω ↦ hlEstimator (g ω) μ) =
      fun ω ↦ (hlLower (g ω) μ + hlUpper (g ω) μ) / 2 := by
    ext ω
    rw [hlEstimator_apply]
  rw [hmid]
  exact (hlower.add hupper).div_const 2

end RationalMeasurability

/-! ### 3. Finite-Sample Probability Sandwich and Sharp Counterexample -/

section ProbabilitySandwich

/-- Finite-sample probability sandwich for the Hodges--Lehmann endpoints and estimator: for an
antitone random function `g : Ω → ℝ → ℝ` with nonempty crossing sets around `μ` and any `a : ℝ`,
sublevel probabilities satisfy
`P.real {g · a < μ} ≤ P.real {hlUpper ≤ a} ≤ P.real {hlEstimator ≤ a} ≤ P.real {hlLower ≤ a}`
and strict-threshold probabilities satisfy
`P.real {hlUpper < a} ≤ P.real {hlEstimator < a} ≤ P.real {hlLower < a} ≤ P.real {g · a ≤ μ}`. -/
theorem measureReal_hlEstimator_sandwich {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (g : Ω → ℝ → ℝ) (μ a : ℝ)
    (hg : ∀ ω, Antitone (g ω))
    (hlo : ∀ ω, Set.Nonempty {τ : ℝ | μ < g ω τ})
    (hhi : ∀ ω, Set.Nonempty {τ : ℝ | g ω τ < μ}) :
    P.real {ω | g ω a < μ} ≤ P.real {ω | hlUpper (g ω) μ ≤ a} ∧
      P.real {ω | hlUpper (g ω) μ ≤ a} ≤ P.real {ω | hlEstimator (g ω) μ ≤ a} ∧
      P.real {ω | hlEstimator (g ω) μ ≤ a} ≤ P.real {ω | hlLower (g ω) μ ≤ a} ∧
      P.real {ω | hlUpper (g ω) μ < a} ≤ P.real {ω | hlEstimator (g ω) μ < a} ∧
      P.real {ω | hlEstimator (g ω) μ < a} ≤ P.real {ω | hlLower (g ω) μ < a} ∧
      P.real {ω | hlLower (g ω) μ < a} ≤ P.real {ω | g ω a ≤ μ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact measureReal_mono fun ω hω ↦ hlUpper_le_of_lt (hg ω) (hlo ω) hω
  · exact measureReal_mono fun ω hω ↦
      (hlEstimator_le_hlUpper (hg ω) (hlo ω) (hhi ω)).trans hω
  · exact measureReal_mono fun ω hω ↦
      (hlLower_le_hlEstimator (hg ω) (hlo ω) (hhi ω)).trans hω
  · exact measureReal_mono fun ω hω ↦
      lt_of_le_of_lt (hlEstimator_le_hlUpper (hg ω) (hlo ω) (hhi ω)) hω
  · exact measureReal_mono fun ω hω ↦
      lt_of_le_of_lt (hlLower_le_hlEstimator (hg ω) (hlo ω) (hhi ω)) hω
  · exact measureReal_mono fun ω hω ↦ le_of_hlLower_lt (hg ω) (hhi ω) hω

/-- Shifted non-strict probability sandwich for `δ > 0`:
`P.real {g · a < μ} ≤ P.real {hlUpper ≤ a} ≤ P.real {hlEstimator ≤ a} ≤ P.real {hlLower ≤ a}`
and `P.real {hlLower ≤ a} ≤ P.real {g · (a + δ) ≤ μ}`. -/
theorem measureReal_hlEstimator_sandwich_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (g : Ω → ℝ → ℝ) (μ a δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ ω, Antitone (g ω))
    (hlo : ∀ ω, Set.Nonempty {τ : ℝ | μ < g ω τ})
    (hhi : ∀ ω, Set.Nonempty {τ : ℝ | g ω τ < μ}) :
    P.real {ω | g ω a < μ} ≤ P.real {ω | hlUpper (g ω) μ ≤ a} ∧
      P.real {ω | hlUpper (g ω) μ ≤ a} ≤ P.real {ω | hlEstimator (g ω) μ ≤ a} ∧
      P.real {ω | hlEstimator (g ω) μ ≤ a} ≤ P.real {ω | hlLower (g ω) μ ≤ a} ∧
      P.real {ω | hlLower (g ω) μ ≤ a} ≤ P.real {ω | g ω (a + δ) ≤ μ} := by
  have hs := measureReal_hlEstimator_sandwich P g μ a hg hlo hhi
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  exact measureReal_mono fun ω hω ↦
    le_of_hlLower_lt (hg ω) (hhi ω) (lt_of_le_of_lt hω (lt_add_of_pos_right a hδ))

/-- Sharp deterministic step-function boundary witness (`g τ = if τ ≤ 0 then 2 else 1`, `μ = 3/2`,
`a = 0`) showing `hlLower g μ = 0`, `hlEstimator g μ = 0`, `hlUpper g μ = 0`, so `hlUpper g μ ≤ a`
holds while `μ < g a`. This demonstrates that the strict threshold `< a` in the upper bound of
`ProbabilityTheory.measureReal_hlEstimator_sandwich` is sharp. -/
theorem exists_antitone_step_hlUpper_le_gt :
    ∃ (g : ℝ → ℝ) (μ a : ℝ), Antitone g ∧
      Set.Nonempty {τ : ℝ | μ < g τ} ∧ Set.Nonempty {τ : ℝ | g τ < μ} ∧
      hlLower g μ = 0 ∧ hlEstimator g μ = 0 ∧ hlUpper g μ = 0 ∧
      hlUpper g μ ≤ a ∧ μ < g a := by
  let g : ℝ → ℝ := fun τ ↦ if τ ≤ 0 then 2 else 1
  have hg : Antitone g := by
    intro x y hxy
    dsimp [g]
    by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;> simp [hx, hy]
    linarith
  have hlo_set : {τ : ℝ | (3 / 2 : ℝ) < g τ} = Set.Iic 0 := by
    ext τ
    change (3 / 2 : ℝ) < (if τ ≤ 0 then 2 else 1) ↔ τ ≤ 0
    split_ifs with hτ
    · exact ⟨fun _ ↦ hτ, fun _ ↦ by norm_num⟩
    · exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (hτ h)⟩
  have hhi_set : {τ : ℝ | g τ < (3 / 2 : ℝ)} = Set.Ioi 0 := by
    ext τ
    change (if τ ≤ 0 then 2 else 1) < (3 / 2 : ℝ) ↔ 0 < τ
    split_ifs with hτ
    · exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (by linarith)⟩
    · exact ⟨fun _ ↦ lt_of_not_ge hτ, fun _ ↦ by norm_num⟩
  have hlo : Set.Nonempty {τ : ℝ | (3 / 2 : ℝ) < g τ} := by
    rw [hlo_set]
    exact ⟨0, le_rfl⟩
  have hhi : Set.Nonempty {τ : ℝ | g τ < (3 / 2 : ℝ)} := by
    rw [hhi_set]
    exact ⟨1, zero_lt_one⟩
  have hLower : hlLower g (3 / 2) = 0 := by
    rw [hlLower_apply, hlo_set]
    exact csSup_Iic
  have hUpper : hlUpper g (3 / 2) = 0 := by
    rw [hlUpper_apply, hhi_set]
    exact csInf_Ioi
  have hEst : hlEstimator g (3 / 2) = 0 := by
    rw [hlEstimator_apply, hLower, hUpper]
    norm_num
  refine ⟨g, 3 / 2, 0, hg, hlo, hhi, hLower, hEst, hUpper, hUpper.le, ?_⟩
  dsimp [g]
  simp only [le_refl, ↓reduceIte]
  norm_num

end ProbabilitySandwich

/-! ### 4. General Hodges–Lehmann CLT via Local Alternatives -/

section Asymptotics

private lemma mul_sub_le_neg_iff {d y μ ε : ℝ} (hd : 0 < d) :
    d * (y - μ) ≤ -ε ↔ y ≤ μ - ε / d := by
  constructor <;> intro h
  · have h' : d * y ≤ d * (μ - ε / d) := by
      rw [mul_sub, mul_div_cancel₀ ε hd.ne']
      linarith
    exact le_of_mul_le_mul_left h' hd
  · have h' : d * y ≤ d * (μ - ε / d) := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_sub, mul_div_cancel₀ ε hd.ne'] at h'
    linarith

private lemma mul_sub_le_iff_le_add_div {c x τ₀ h : ℝ} (hc : 0 < c) :
    c * (x - τ₀) ≤ h ↔ x ≤ τ₀ + h / c := by
  constructor <;> intro hle
  · have h' : c * x ≤ c * (τ₀ + h / c) := by
      rw [mul_add, mul_div_cancel₀ h hc.ne']
      linarith
    exact le_of_mul_le_mul_left h' hc
  · have h' : c * x ≤ c * (τ₀ + h / c) := mul_le_mul_of_nonneg_left hle hc.le
    rw [mul_add, mul_div_cancel₀ h hc.ne'] at h'
    linarith

/-- Sublevel probability equality from equality of pushforward laws. -/
theorem measureReal_le_eq_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hg : AEMeasurable g Q) (hmap : P.map f = Q.map g) (x : ℝ) :
    P.real {ω | f ω ≤ x} = Q.real {ω | g ω ≤ x} := by
  have hP : P.real {ω | f ω ≤ x} = cdf (P.map f) x :=
    (Measure.cdf_map P f hf x).symm
  have hQ : Q.real {ω | g ω ≤ x} = cdf (Q.map g) x :=
    (Measure.cdf_map Q g hg x).symm
  rw [hP, hQ, hmap]

private lemma measureReal_local_le_hlEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} [∀ τ, IsProbabilityMeasure (P τ)]
    {t : Ω → ℝ → ℝ} {μ c d τ₀ h ε : ℝ} (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    (ht_anti : ∀ ω, Antitone (t ω))
    (ht_nonempty : ∀ ω, Set.Nonempty {τ : ℝ | μ < t ω τ} ∧ Set.Nonempty {τ : ℝ | t ω τ < μ})
    (ht_shift : ∀ δ x,
      (P τ₀).real {ω | t ω (τ₀ + δ) ≤ x} = (P (τ₀ - δ)).real {ω | t ω τ₀ ≤ x}) :
    (P (τ₀ - h / c)).real {ω | d * (t ω τ₀ - μ) ≤ -ε} ≤
      (P τ₀).real {ω | c * (hlEstimator (t ω) μ - τ₀) ≤ h} := by
  have hs := measureReal_hlEstimator_sandwich (P τ₀) t μ (τ₀ + h / c)
    ht_anti (fun ω ↦ (ht_nonempty ω).1) (fun ω ↦ (ht_nonempty ω).2)
  calc (P (τ₀ - h / c)).real {ω | d * (t ω τ₀ - μ) ≤ -ε}
      = (P (τ₀ - h / c)).real {ω | t ω τ₀ ≤ μ - ε / d} := by
        congr 1; ext ω; simp only [mem_ofPred_eq]; exact mul_sub_le_neg_iff hd
    _ = (P τ₀).real {ω | t ω (τ₀ + h / c) ≤ μ - ε / d} := (ht_shift (h / c) (μ - ε / d)).symm
    _ ≤ (P τ₀).real {ω | t ω (τ₀ + h / c) < μ} :=
        measureReal_mono fun ω hω ↦ lt_of_le_of_lt hω (sub_lt_self μ (div_pos hε hd))
    _ ≤ (P τ₀).real {ω | hlEstimator (t ω) μ ≤ τ₀ + h / c} := hs.1.trans hs.2.1
    _ = (P τ₀).real {ω | c * (hlEstimator (t ω) μ - τ₀) ≤ h} := by
        congr 1; ext ω; simp only [mem_ofPred_eq]; exact (mul_sub_le_iff_le_add_div hc).symm

private lemma measureReal_hlEstimator_le_local
    {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} [∀ τ, IsProbabilityMeasure (P τ)]
    {t : Ω → ℝ → ℝ} {μ c d τ₀ h η : ℝ} (hc : 0 < c) (hd : 0 < d) (hη : 0 < η)
    (ht_anti : ∀ ω, Antitone (t ω))
    (ht_nonempty : ∀ ω, Set.Nonempty {τ : ℝ | μ < t ω τ} ∧ Set.Nonempty {τ : ℝ | t ω τ < μ})
    (ht_shift : ∀ δ x,
      (P τ₀).real {ω | t ω (τ₀ + δ) ≤ x} = (P (τ₀ - δ)).real {ω | t ω τ₀ ≤ x}) :
    (P τ₀).real {ω | c * (hlEstimator (t ω) μ - τ₀) ≤ h} ≤
      (P (τ₀ - (h + η) / c)).real {ω | d * (t ω τ₀ - μ) ≤ 0} := by
  have hs := measureReal_hlEstimator_sandwich_add (P τ₀) t μ (τ₀ + h / c)
    (η / c) (div_pos hη hc) ht_anti
    (fun ω ↦ (ht_nonempty ω).1) (fun ω ↦ (ht_nonempty ω).2)
  have hadd : τ₀ + h / c + η / c = τ₀ + (h + η) / c := by ring
  calc (P τ₀).real {ω | c * (hlEstimator (t ω) μ - τ₀) ≤ h}
      = (P τ₀).real {ω | hlEstimator (t ω) μ ≤ τ₀ + h / c} := by
        congr 1; ext ω; simp only [mem_ofPred_eq]; exact mul_sub_le_iff_le_add_div hc
    _ ≤ (P τ₀).real {ω | t ω (τ₀ + (h + η) / c) ≤ μ} := by
        simpa only [hadd] using hs.2.2.1.trans hs.2.2.2
    _ = (P (τ₀ - (h + η) / c)).real {ω | t ω τ₀ ≤ μ} := ht_shift ((h + η) / c) μ
    _ = (P (τ₀ - (h + η) / c)).real {ω | d * (t ω τ₀ - μ) ≤ 0} := by
        congr 1; ext ω; simp only [mem_ofPred_eq]
        exact ⟨fun hle ↦ mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hle),
          fun hle ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right hle hd)⟩

/-- **General Hodges–Lehmann local-alternative asymptotic theorem**: if `t N ω` is antitone with
nonempty crossing sets around `μ N`, satisfies shift compatibility `(P N τ₀).real {t N · (τ₀ + δ)
≤ x} = (P N (τ₀ - δ)).real {t N · τ₀ ≤ x}`, and has local-alternative sublevel limit
`(P N (τ₀ - h / c N)).real {d N * (t N · τ₀ - μ N) ≤ x} → cdf ν ((x + h * B) / A)` toward a
continuous limit law `ν`, then `(P N τ₀).real {c N * (hlEstimator (t N ·) (μ N) - τ₀) ≤ h} →
cdf ν (h * B / A)` for every `h : ℝ`. -/
theorem tendsto_measureReal_hlEstimator_sub_le
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → ℝ → Measure (Ω N)} [∀ N τ, IsProbabilityMeasure (P N τ)]
    {t : (N : ℕ) → Ω N → ℝ → ℝ} {μ c d : ℕ → ℝ} {τ₀ A B : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hc : ∀ N, 0 < c N) (hd : ∀ N, 0 < d N)
    (ht_anti : ∀ N ω, Antitone (t N ω))
    (ht_nonempty : ∀ N ω,
      Set.Nonempty {τ : ℝ | μ N < t N ω τ} ∧ Set.Nonempty {τ : ℝ | t N ω τ < μ N})
    (ht_shift : ∀ N δ x,
      (P N τ₀).real {ω | t N ω (τ₀ + δ) ≤ x} = (P N (τ₀ - δ)).real {ω | t N ω τ₀ ≤ x})
    (ht_local : ∀ h x : ℝ,
      Tendsto (fun N ↦ (P N (τ₀ - h / c N)).real {ω | d N * (t N ω τ₀ - μ N) ≤ x})
        atTop (𝓝 (cdf ν ((x + h * B) / A)))) :
    ∀ h : ℝ,
      Tendsto (fun N ↦ (P N τ₀).real {ω | c N * (hlEstimator (t N ω) (μ N) - τ₀) ≤ h})
        atTop (𝓝 (cdf ν (h * B / A))) := by
  intro h
  -- Step 1: Use continuity of `cdf ν` to pick shifts `ε, η > 0` within `γ / 2` of the limit.
  have hcdf_cont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  rw [Metric.tendsto_nhds]
  intro γ hγ
  have hcont_lo : Continuous (fun ε : ℝ ↦ cdf ν ((-ε + h * B) / A)) :=
    hcdf_cont.comp ((continuous_neg.add continuous_const).div_const A)
  have hcont_hi : Continuous (fun η : ℝ ↦ cdf ν ((h + η) * B / A)) :=
    hcdf_cont.comp (((continuous_const.add continuous_id).mul continuous_const).div_const A)
  obtain ⟨δ₁, hδ₁, hε_bound⟩ := Metric.continuousAt_iff.mp (hcont_lo.continuousAt (x := 0))
    (γ / 2) (half_pos hγ)
  obtain ⟨δ₂, hδ₂, hη_bound⟩ := Metric.continuousAt_iff.mp (hcont_hi.continuousAt (x := 0))
    (γ / 2) (half_pos hγ)
  let ε : ℝ := δ₁ / 2
  let η : ℝ := δ₂ / 2
  have hε_pos : 0 < ε := half_pos hδ₁
  have hη_pos : 0 < η := half_pos hδ₂
  have hε_dist : dist (cdf ν ((-ε + h * B) / A)) (cdf ν (h * B / A)) < γ / 2 := by
    simpa [ε, neg_zero, zero_add] using hε_bound (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact half_lt_self hδ₁)
  have hη_dist : dist (cdf ν ((h + η) * B / A)) (cdf ν (h * B / A)) < γ / 2 := by
    simpa [η, add_zero] using hη_bound (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact half_lt_self hδ₂)
  -- Step 2: Combine local-alternative convergence at `(h, -ε)` and `(h + η, 0)` with the sandwich.
  have hloc_lo := (ht_local h (-ε)).eventually (Metric.ball_mem_nhds _ (half_pos hγ))
  have hloc_hi := (ht_local (h + η) 0).eventually (Metric.ball_mem_nhds _ (half_pos hγ))
  filter_upwards [hloc_lo, hloc_hi] with N hN_lo hN_hi
  rw [Real.dist_eq] at hε_dist hη_dist hN_lo hN_hi ⊢
  have hlo_N := measureReal_local_le_hlEstimator (hc N) (hd N) hε_pos
    (ht_anti N) (ht_nonempty N) (ht_shift N) (h := h)
  have hhi_N := measureReal_hlEstimator_le_local (hc N) (hd N) hη_pos
    (ht_anti N) (ht_nonempty N) (ht_shift N) (h := h)
  simp only [zero_add] at hN_hi
  rw [abs_lt] at hε_dist hη_dist hN_lo hN_hi ⊢
  constructor <;> linarith

/-- Pushforward-law variant of `ProbabilityTheory.tendsto_measureReal_hlEstimator_sub_le`
deriving shift compatibility from equality of pushforward laws
`(P N τ₀).map (fun ω ↦ t N ω (τ₀ + δ)) = (P N (τ₀ - δ)).map (fun ω ↦ t N ω τ₀)`. -/
theorem tendsto_measureReal_hlEstimator_sub_le_of_map_eq
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → ℝ → Measure (Ω N)} [∀ N τ, IsProbabilityMeasure (P N τ)]
    {t : (N : ℕ) → Ω N → ℝ → ℝ} {μ c d : ℕ → ℝ} {τ₀ A B : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hc : ∀ N, 0 < c N) (hd : ∀ N, 0 < d N)
    (ht_anti : ∀ N ω, Antitone (t N ω))
    (ht_nonempty : ∀ N ω,
      Set.Nonempty {τ : ℝ | μ N < t N ω τ} ∧ Set.Nonempty {τ : ℝ | t N ω τ < μ N})
    (ht_meas : ∀ N τ, Measurable (fun ω ↦ t N ω τ))
    (ht_map : ∀ N δ,
      (P N τ₀).map (fun ω ↦ t N ω (τ₀ + δ)) = (P N (τ₀ - δ)).map (fun ω ↦ t N ω τ₀))
    (ht_local : ∀ h x : ℝ,
      Tendsto (fun N ↦ (P N (τ₀ - h / c N)).real {ω | d N * (t N ω τ₀ - μ N) ≤ x})
        atTop (𝓝 (cdf ν ((x + h * B) / A)))) :
    ∀ h : ℝ,
      Tendsto (fun N ↦ (P N τ₀).real {ω | c N * (hlEstimator (t N ω) (μ N) - τ₀) ≤ h})
        atTop (𝓝 (cdf ν (h * B / A))) :=
  tendsto_measureReal_hlEstimator_sub_le hc hd ht_anti ht_nonempty
    (fun N δ x ↦ measureReal_le_eq_of_map_eq (ht_meas N (τ₀ + δ)).aemeasurable
      (ht_meas N τ₀).aemeasurable (ht_map N δ) x)
    ht_local

private lemma aemeasurable_scaled_hlEstimator
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {t : Ω → ℝ → ℝ} {μ c τ₀ : ℝ}
    (ht_anti : ∀ ω, Antitone (t ω))
    (ht_nonempty : ∀ ω, Set.Nonempty {τ : ℝ | μ < t ω τ} ∧ Set.Nonempty {τ : ℝ | t ω τ < μ})
    (ht_meas : ∀ q : ℚ, Measurable (fun ω ↦ t ω q)) :
    AEMeasurable (fun ω ↦ c * (hlEstimator (t ω) μ - τ₀)) Q :=
  (((measurable_hlEstimator ht_anti (fun ω ↦ (ht_nonempty ω).1)
    (fun ω ↦ (ht_nonempty ω).2) ht_meas).sub_const τ₀).const_mul c).aemeasurable

private lemma cdf_map_scaled_hlEstimator
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {t : Ω → ℝ → ℝ} {μ c τ₀ : ℝ}
    (hX : AEMeasurable (fun ω ↦ c * (hlEstimator (t ω) μ - τ₀)) Q) (h : ℝ) :
    cdf (Q.map (fun ω ↦ c * (hlEstimator (t ω) μ - τ₀))) h =
      Q.real {ω | c * (hlEstimator (t ω) μ - τ₀) ≤ h} := by
  simpa only [Set.preimage, Set.mem_Iic] using Measure.cdf_map Q _ hX h

/-- General convergence-in-distribution Hodges–Lehmann theorem toward a rescaled continuous
probability measure `ν` with `0 < A` and `0 < B`. -/
theorem tendstoInDistribution_hlEstimator
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → ℝ → Measure (Ω N)} [∀ N τ, IsProbabilityMeasure (P N τ)]
    {t : (N : ℕ) → Ω N → ℝ → ℝ} {μ c d : ℕ → ℝ} {τ₀ A B : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hc : ∀ N, 0 < c N) (hd : ∀ N, 0 < d N) (hA : 0 < A) (hB : 0 < B)
    (ht_anti : ∀ N ω, Antitone (t N ω))
    (ht_nonempty : ∀ N ω,
      Set.Nonempty {τ : ℝ | μ N < t N ω τ} ∧ Set.Nonempty {τ : ℝ | t N ω τ < μ N})
    (ht_meas : ∀ N (q : ℚ), Measurable (fun ω ↦ t N ω q))
    (ht_shift : ∀ N δ x,
      (P N τ₀).real {ω | t N ω (τ₀ + δ) ≤ x} = (P N (τ₀ - δ)).real {ω | t N ω τ₀ ≤ x})
    (ht_local : ∀ h x : ℝ,
      Tendsto (fun N ↦ (P N (τ₀ - h / c N)).real {ω | d N * (t N ω τ₀ - μ N) ≤ x})
        atTop (𝓝 (cdf ν ((x + h * B) / A)))) :
    TendstoInDistribution (fun N ω ↦ c N * (hlEstimator (t N ω) (μ N) - τ₀)) atTop
      (fun x : ℝ ↦ (A / B) * x) (fun N ↦ P N τ₀) ν := by
  have hX : ∀ N, AEMeasurable (fun ω ↦ c N * (hlEstimator (t N ω) (μ N) - τ₀)) (P N τ₀) :=
    fun N ↦ aemeasurable_scaled_hlEstimator (P N τ₀) (ht_anti N) (ht_nonempty N) (ht_meas N)
  have hZ : AEMeasurable (fun x : ℝ ↦ (A / B) * x) ν :=
    (measurable_id.const_mul (A / B)).aemeasurable
  refine TendstoInDistribution.of_tendsto_cdf hX hZ fun h ↦ ?_
  have hcdf_Z : cdf (ν.map (fun x : ℝ ↦ (A / B) * x)) h = cdf ν (h * B / A) := by
    have haff := TauCeti.Probability.cdf_map_affine_of_pos (μ := ν) (a := 0) (b := A / B)
      (div_pos hA hB) h
    simp only [zero_add, sub_zero] at haff
    rw [haff]
    congr 1
    field_simp [hA.ne', hB.ne']
  simp_rw [cdf_map_scaled_hlEstimator (P _ τ₀) (hX _) h, hcdf_Z]
  exact tendsto_measureReal_hlEstimator_sub_le hc hd ht_anti ht_nonempty ht_shift ht_local h

/-- **Hodges–Lehmann asymptotic normality theorem** via local alternatives: under standard
Gaussian local-alternative convergence
`(P N (τ₀ - h / c N)).real {d N * (t N · τ₀ - μ N) ≤ x} → cdf (gaussianReal 0 1) ((x + h * B) / A)`
with `A > 0` and `B > 0`, the centered and rescaled Hodges–Lehmann estimator
`c N * (hlEstimator (t N ω) (μ N) - τ₀)` converges in distribution under `P N τ₀` to
`gaussianReal 0 (NNReal.mk ((A / B) ^ 2) (sq_nonneg _))`. -/
theorem tendstoInDistribution_hlEstimator_of_gaussianReal
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → ℝ → Measure (Ω N)} [∀ N τ, IsProbabilityMeasure (P N τ)]
    {t : (N : ℕ) → Ω N → ℝ → ℝ} {μ c d : ℕ → ℝ} {τ₀ A B : ℝ}
    (hc : ∀ N, 0 < c N) (hd : ∀ N, 0 < d N) (hA : 0 < A) (hB : 0 < B)
    (ht_anti : ∀ N ω, Antitone (t N ω))
    (ht_nonempty : ∀ N ω,
      Set.Nonempty {τ : ℝ | μ N < t N ω τ} ∧ Set.Nonempty {τ : ℝ | t N ω τ < μ N})
    (ht_meas : ∀ N (q : ℚ), Measurable (fun ω ↦ t N ω q))
    (ht_shift : ∀ N δ x,
      (P N τ₀).real {ω | t N ω (τ₀ + δ) ≤ x} = (P N (τ₀ - δ)).real {ω | t N ω τ₀ ≤ x})
    (ht_local : ∀ h x : ℝ,
      Tendsto (fun N ↦ (P N (τ₀ - h / c N)).real {ω | d N * (t N ω τ₀ - μ N) ≤ x})
        atTop (𝓝 (cdf (gaussianReal 0 1) ((x + h * B) / A)))) :
    TendstoInDistribution (fun N ω ↦ c N * (hlEstimator (t N ω) (μ N) - τ₀)) atTop
      (id : ℝ → ℝ) (fun N ↦ P N τ₀)
      (gaussianReal 0 (NNReal.mk ((A / B) ^ 2) (sq_nonneg _))) := by
  have hX : ∀ N, AEMeasurable (fun ω ↦ c N * (hlEstimator (t N ω) (μ N) - τ₀)) (P N τ₀) :=
    fun N ↦ aemeasurable_scaled_hlEstimator (P N τ₀) (ht_anti N) (ht_nonempty N) (ht_meas N)
  have hv_pos : (0 : ℝ) < (A / B) ^ 2 := sq_pos_of_pos (div_pos hA hB)
  have hv_ne : NNReal.mk ((A / B) ^ 2) (sq_nonneg _) ≠ 0 :=
    NNReal.coe_ne_zero.mp hv_pos.ne'
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine TendstoInDistribution.of_tendsto_cdf hX aemeasurable_id fun h ↦ ?_
  have hcdf_lim :
      cdf ((gaussianReal 0 (NNReal.mk ((A / B) ^ 2) (sq_nonneg _))).map (id : ℝ → ℝ)) h =
        cdf (gaussianReal 0 1) (h * B / A) := by
    rw [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne h]
    congr 1
    rw [sub_zero, NNReal.coe_mk, Real.sqrt_sq (div_pos hA hB).le]
    field_simp [hA.ne', hB.ne']
  simp_rw [cdf_map_scaled_hlEstimator (P _ τ₀) (hX _) h, hcdf_lim]
  exact tendsto_measureReal_hlEstimator_sub_le hc hd ht_anti ht_nonempty ht_shift ht_local h

end Asymptotics

/-! ### 5. Gaussian Location Example -/

section Witness

/-- Concrete Gaussian-location example instantiating every hypothesis of
`ProbabilityTheory.tendstoInDistribution_hlEstimator_of_gaussianReal` on `Ω N = ℝ` with
`P N τ = gaussianReal τ (NNReal.mk (4 / (N + 1)) _)`, `t N ω τ = ω - τ`, `μ N = 0`, `τ₀ = 2`,
`c N = d N = √(N + 1)`, `A = 2`, `B = 1`, verifying `hlEstimator (t N ω) 0 = ω` and weak
convergence `√(N + 1) * (hlEstimator (t N ω) 0 - 2) → gaussianReal 0 4`. -/
theorem exists_gaussianLocation_hlEstimator_witness :
    let P : (N : ℕ) → ℝ → Measure ℝ :=
      fun N τ ↦ gaussianReal τ (NNReal.mk (4 / ((N : ℝ) + 1)) (by positivity))
    ∃ (t : (N : ℕ) → ℝ → ℝ → ℝ) (c : ℕ → ℝ),
      (∀ N τ, IsProbabilityMeasure (P N τ)) ∧
      (∀ N, c N = √((N : ℝ) + 1)) ∧
      (∀ N, 0 < c N) ∧
      (∀ N ω, t N ω = fun τ ↦ ω - τ) ∧
      (∀ N ω, hlEstimator (t N ω) 0 = ω) ∧
      (∀ N ω, Antitone (t N ω)) ∧
      (∀ N ω, Set.Nonempty {τ : ℝ | (0 : ℝ) < t N ω τ} ∧
        Set.Nonempty {τ : ℝ | t N ω τ < (0 : ℝ)}) ∧
      (∀ N (q : ℚ), Measurable (fun ω ↦ t N ω q)) ∧
      (∀ N δ x, (P N 2).real {ω | t N ω (2 + δ) ≤ x} =
        (P N (2 - δ)).real {ω | t N ω 2 ≤ x}) ∧
      (∀ h x : ℝ, Tendsto (fun N ↦ (P N (2 - h / c N)).real {ω | c N * (t N ω 2 - 0) ≤ x})
        atTop (𝓝 (cdf (gaussianReal 0 1) ((x + h * 1) / 2)))) ∧
      TendstoInDistribution (fun N ω ↦ c N * (hlEstimator (t N ω) 0 - 2)) atTop
        (id : ℝ → ℝ) (fun N ↦ P N 2)
        (gaussianReal 0 (NNReal.mk ((2 / 1 : ℝ) ^ 2) (sq_nonneg _))) := by
  let v : ℕ → ℝ≥0 := fun N ↦ NNReal.mk (4 / ((N : ℝ) + 1)) (by positivity)
  let P : (N : ℕ) → ℝ → Measure ℝ := fun N τ ↦ gaussianReal τ (v N)
  let t : (N : ℕ) → ℝ → ℝ → ℝ := fun _ ω τ ↦ ω - τ
  let c : ℕ → ℝ := fun N ↦ √((N : ℝ) + 1)
  have hc_pos (N : ℕ) : 0 < c N := Real.sqrt_pos.mpr (by positivity)
  have ht_anti (N : ℕ) (ω : ℝ) : Antitone (t N ω) := by
    intro a b hab
    dsimp [t]
    linarith
  have ht_ne (N : ℕ) (ω : ℝ) :
      Set.Nonempty {τ : ℝ | (0 : ℝ) < t N ω τ} ∧ Set.Nonempty {τ : ℝ | t N ω τ < (0 : ℝ)} :=
    ⟨⟨ω - 1, by dsimp [t]; linarith⟩, ⟨ω + 1, by dsimp [t]; linarith⟩⟩
  have ht_est (N : ℕ) (ω : ℝ) : hlEstimator (t N ω) 0 = ω := by
    have h1 : {τ : ℝ | (0 : ℝ) < t N ω τ} = Set.Iio ω := by
      ext τ; dsimp [t]; simp [sub_pos]
    have h2 : {τ : ℝ | t N ω τ < (0 : ℝ)} = Set.Ioi ω := by
      ext τ; dsimp [t]; simp
    have hlo : hlLower (t N ω) 0 = ω := by
      rw [hlLower_apply, h1]
      exact csSup_Iio
    have hhi : hlUpper (t N ω) 0 = ω := by
      rw [hlUpper_apply, h2]
      exact csInf_Ioi
    rw [hlEstimator_apply, hlo, hhi]
    ring
  have ht_meas (N : ℕ) (q : ℚ) : Measurable (fun ω ↦ t N ω q) :=
    measurable_id.sub_const _
  have ht_meas_real (N : ℕ) (τ : ℝ) : Measurable (fun ω ↦ t N ω τ) :=
    measurable_id.sub_const τ
  have ht_shift (N : ℕ) (δ x : ℝ) :
      (P N 2).real {ω | t N ω (2 + δ) ≤ x} = (P N (2 - δ)).real {ω | t N ω 2 ≤ x} := by
    have h1 : HasLaw (fun ω ↦ t N ω (2 + δ)) (gaussianReal (2 - (2 + δ)) (v N)) (P N 2) :=
      gaussianReal_sub_const (HasLaw.id (μ := gaussianReal 2 (v N))) (2 + δ)
    have h2 : HasLaw (fun ω ↦ t N ω 2) (gaussianReal ((2 - δ) - 2) (v N)) (P N (2 - δ)) :=
      gaussianReal_sub_const (HasLaw.id (μ := gaussianReal (2 - δ) (v N))) 2
    have hmean : (2 : ℝ) - (2 + δ) = (2 - δ) - 2 := by ring
    exact measureReal_le_eq_of_map_eq (ht_meas_real N (2 + δ)).aemeasurable
      (ht_meas_real N 2).aemeasurable
      (by
        rw [h1.map_eq, h2.map_eq, hmean]) x
  have ht_local (h x : ℝ) :
      Tendsto (fun N ↦ (P N (2 - h / c N)).real {ω | c N * (t N ω 2 - 0) ≤ x})
        atTop (𝓝 (cdf (gaussianReal 0 1) ((x + h * 1) / 2))) := by
    have heq (N : ℕ) :
        (P N (2 - h / c N)).real {ω | c N * (t N ω 2 - 0) ≤ x} =
          cdf (gaussianReal 0 1) ((x + h * 1) / 2) := by
      have hsub : HasLaw (fun ω ↦ ω - 2) (gaussianReal (-h / c N) (v N)) (P N (2 - h / c N)) := by
        have h0 : HasLaw (fun ω : ℝ ↦ ω - 2)
            (gaussianReal ((2 - h / c N) - 2) (v N)) (P N (2 - h / c N)) :=
          gaussianReal_sub_const (HasLaw.id (μ := gaussianReal (2 - h / c N) (v N))) 2
        simpa only [show (2 - h / c N) - 2 = -h / c N by ring] using h0
      have hmul : HasLaw (fun ω ↦ c N * (t N ω 2 - 0))
          (gaussianReal (-h) (NNReal.mk 4 (by norm_num))) (P N (2 - h / c N)) := by
        have hm := gaussianReal_const_mul hsub (c N)
        have hmean : c N * (-h / c N) = -h := by
          field_simp [(hc_pos N).ne']
        have hvar : NNReal.mk ((c N) ^ 2) (sq_nonneg _) * v N = NNReal.mk 4 (by norm_num) := by
          ext
          dsimp [c, v]
          rw [Real.sq_sqrt (by positivity)]
          field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']
        simpa only [t, sub_zero, hmean, hvar] using hm
      have hcdf := Measure.cdf_map (P N (2 - h / c N)) (fun ω ↦ c N * (t N ω 2 - 0))
        hmul.aemeasurable x
      have hset : (fun ω ↦ c N * (t N ω 2 - 0)) ⁻¹' Set.Iic x =
          {ω | c N * (t N ω 2 - 0) ≤ x} := rfl
      rw [← hset, ← hcdf, hmul.map_eq,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (-h)
          (NNReal.coe_ne_zero.mp (by norm_num)) x]
      congr 1
      rw [NNReal.coe_mk, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    simp_rw [heq]
    exact tendsto_const_nhds
  refine ⟨t, c, fun _ _ ↦ inferInstance, fun _ ↦ rfl, hc_pos, fun _ _ ↦ rfl, ht_est,
    ht_anti, ht_ne, ht_meas, ht_shift, ht_local, ?_⟩
  exact tendstoInDistribution_hlEstimator_of_gaussianReal hc_pos hc_pos (by norm_num) (by norm_num)
    ht_anti (fun N ω ↦ ht_ne N ω) ht_meas ht_shift ht_local

end Witness

end ProbabilityTheory

end
