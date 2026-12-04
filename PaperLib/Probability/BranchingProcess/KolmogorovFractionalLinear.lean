/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BranchingProcess.HarrisSevastyanov
public import PaperLib.Probability.BranchingProcess.FractionalLinear

import PaperLib.Probability.BranchingProcess.KolmogorovConstant

/-!
# Fractional Linear Closed Form for Kolmogorov's Constant

This module evaluates `ProbabilityTheory.gwExtinctionSlope`, `ProbabilityTheory.gwKolmogorovLimit`,
and `ProbabilityTheory.kolmogorovConstant` in exact closed form for the fractional linear
generating-function family `PaperLib.ProbabilityTheory.fractionalLinearMeasure`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.ProbabilityTheory.gwExtinctionSlope_fractionalLinearMeasure`: exact extinction slope
  $\gamma$ of `fractionalLinearMeasure p₀ ρ` across `0 < p₀ < 1`, `0 ≤ ρ < 1`, `p₀ ≠ ρ`.
- `PaperLib.ProbabilityTheory.gwKolmogorovLimit_fractionalLinearMeasure`: closed-form evaluation
  $K(s) = (q - s) / (1 + (\rho / |p_0 - \rho|)(q - s))$ on $s \in [0, 1)$.
- `PaperLib.ProbabilityTheory.kolmogorovConstant_fractionalLinearMeasure`: closed-form Kolmogorov
  constant $\kappa = q / (1 + q \cdot \rho / |p_0 - \rho|)$.
- `PaperLib.ProbabilityTheory.kolmogorovConstant_fractionalLinearMeasure_of_lt`: subcritical
  specialization ($\rho < p_0$) giving $\kappa = 1 / (1 + \rho / (p_0 - \rho))$.

## References

- T. E. Harris, *The Theory of Branching Processes*, Springer, 1963,
  `doi:10.1007/978-3-642-51866-9`.
- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972,
  `doi:10.1007/978-3-642-65371-1`.

## Tags

branching process, Galton-Watson, fractional linear distribution, Kolmogorov constant,
Schröder limit
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Generating-function and extinction helpers for fractional linear laws -/

private lemma abs_mul_lt_one_of_mem_Ioo {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : |ρ * t| < 1 := by
  rw [abs_mul, abs_of_nonneg hρ0]
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simp
  · exact (mul_lt_mul_of_pos_left (abs_lt.mpr ht) hρ_pos).trans (by linarith)

private lemma abs_mul_lt_one_of_mem_Ico {ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hx : x ∈ Ico (0 : ℝ) 1) : |ρ * x| < 1 := by
  rw [abs_mul, abs_of_nonneg hρ0, abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_right hρ0 hx.2.le).trans_lt hρ1

private lemma pgf_fractionalLinearMeasure_eqOn_Ioo {p₀ ρ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    EqOn (TauCeti.Probability.pgf id (fractionalLinearMeasure p₀ ρ))
      (fun t ↦ (p₀ + (1 - p₀ - ρ) * t) / (1 - ρ * t)) (Ioo (-1 : ℝ) 1) :=
  fun _ ht ↦ pgf_fractionalLinearMeasure hp₀0.le hp₀1.le hρ0 hρ1
    (abs_mul_lt_one_of_mem_Ioo hρ0 hρ1 ht)

private lemma deriv_fractionalLinear_aux {p₀ ρ s : ℝ} (hs : 1 - ρ * s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (p₀ + (1 - p₀ - ρ) * t) / (1 - ρ * t))
      ((1 - p₀) * (1 - ρ) / (1 - ρ * s) ^ 2) s := by
  have hnum : HasDerivAt (fun t : ℝ ↦ p₀ + (1 - p₀ - ρ) * t) (0 + (1 - p₀ - ρ) * 1) s :=
    (hasDerivAt_const s p₀).add ((hasDerivAt_id s).const_mul (1 - p₀ - ρ))
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - ρ * t) (0 - ρ * 1) s :=
    (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul ρ)
  convert hnum.div hden hs using 1
  field_simp [hs]
  ring

private lemma gwExtinctionProb_fractionalLinearMeasure_eq_ite {p₀ ρ : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    gwExtinctionProb (fractionalLinearMeasure p₀ ρ) =
      if ρ < p₀ then 1 else p₀ / ρ := by
  rw [gwExtinctionProb_fractionalLinearMeasure hp₀0.le hp₀1.le hρ0 hρ1]
  by_cases hρ : ρ = 0
  · subst hρ
    simp [hp₀0, hp₀0.ne']
  · have hρp : 0 < ρ := hρ0.lt_of_ne' hρ
    split_ifs with hlt
    · exact min_eq_left ((one_le_div hρp).mpr hlt.le)
    · exact min_eq_right ((div_le_one hρp).mpr (le_of_not_gt hlt))

private lemma gwExtinctionProb_fractionalLinearMeasure_of_lt {p₀ ρ : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlt : ρ < p₀) :
    gwExtinctionProb (fractionalLinearMeasure p₀ ρ) = 1 := by
  rw [gwExtinctionProb_fractionalLinearMeasure_eq_ite hp₀0 hp₀1 hρ0 hρ1,
    ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

private lemma gwExtinctionProb_fractionalLinearMeasure_of_gt {p₀ ρ : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hgt : p₀ < ρ) :
    gwExtinctionProb (fractionalLinearMeasure p₀ ρ) = p₀ / ρ := by
  rw [gwExtinctionProb_fractionalLinearMeasure_eq_ite hp₀0 hp₀1 hρ0 hρ1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt]

/-- Extinction slope of `fractionalLinearMeasure p₀ ρ`. -/
theorem gwExtinctionSlope_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : p₀ ≠ ρ) :
    gwExtinctionSlope (fractionalLinearMeasure p₀ ρ) =
      if ρ < p₀ then (1 - p₀) / (1 - ρ) else (1 - ρ) / (1 - p₀) := by
  have := isProbabilityMeasure_fractionalLinearMeasure hp₀0.le hp₀1.le hρ0 hρ1
  rw [gwExtinctionSlope_def]
  rcases lt_or_gt_of_ne hne.symm with hlt | hgt
  · rw [gwExtinctionProb_fractionalLinearMeasure_of_lt hp₀0 hp₀1 hρ0 hρ1 hlt,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1),
      offspringMean_fractionalLinearMeasure hp₀0.le hp₀1.le hρ0 hρ1]
  · have hρp : 0 < ρ := hp₀0.trans hgt
    have hq_lt1 : p₀ / ρ < 1 := (div_lt_one hρp).mpr hgt
    rw [gwExtinctionProb_fractionalLinearMeasure_of_gt hp₀0 hp₀1 hρ0 hρ1 hgt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt, ite_eq_left_iff.mpr fun h ↦ absurd hq_lt1 h]
    have hmem : p₀ / ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [div_pos hp₀0 hρp], hq_lt1⟩
    have heq : TauCeti.Probability.pgf id (fractionalLinearMeasure p₀ ρ) =ᶠ[𝓝 (p₀ / ρ)]
        fun t ↦ (p₀ + (1 - p₀ - ρ) * t) / (1 - ρ * t) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem)
        (pgf_fractionalLinearMeasure_eqOn_Ioo hp₀0 hp₀1 hρ0 hρ1)
    have h1ρp₀ : 1 - ρ * (p₀ / ρ) = 1 - p₀ := by field_simp [hρp.ne']
    have hd : HasDerivAt (TauCeti.Probability.pgf id (fractionalLinearMeasure p₀ ρ))
        ((1 - p₀) * (1 - ρ) / (1 - ρ * (p₀ / ρ)) ^ 2) (p₀ / ρ) :=
      (deriv_fractionalLinear_aux (by rw [h1ρp₀]; linarith)).congr_of_eventuallyEq heq
    rw [hd.deriv, h1ρp₀]
    field_simp [(sub_pos.mpr hp₀1).ne']

private lemma gwExtinctionSlope_fractionalLinearMeasure_of_lt {p₀ ρ : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlt : ρ < p₀) :
    gwExtinctionSlope (fractionalLinearMeasure p₀ ρ) = (1 - p₀) / (1 - ρ) := by
  rw [gwExtinctionSlope_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 hlt.ne',
    ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

private lemma gwExtinctionSlope_fractionalLinearMeasure_of_gt {p₀ ρ : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hgt : p₀ < ρ) :
    gwExtinctionSlope (fractionalLinearMeasure p₀ ρ) = (1 - ρ) / (1 - p₀) := by
  rw [gwExtinctionSlope_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 hgt.ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt]

private lemma gwExtinctionSlope_fractionalLinearMeasure_mem_Ioo {p₀ ρ : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : p₀ ≠ ρ) :
    gwExtinctionSlope (fractionalLinearMeasure p₀ ρ) ∈ Ioo (0 : ℝ) 1 := by
  rw [gwExtinctionSlope_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 hne]
  split_ifs with hlt
  · refine ⟨div_pos (sub_pos.mpr hp₀1) (sub_pos.mpr hρ1), ?_⟩
    rw [div_lt_one (sub_pos.mpr hρ1)]
    linarith
  · refine ⟨div_pos (sub_pos.mpr hρ1) (sub_pos.mpr hp₀1), ?_⟩
    rw [div_lt_one (sub_pos.mpr hp₀1)]
    linarith [lt_of_le_of_ne (le_of_not_gt hlt) hne]

/-! ### Forward invariance and exact Möbius recurrence -/

private lemma pgf_fractionalLinearMeasure_mem_Ico_ne {p₀ ρ x : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : p₀ ≠ ρ)
    (hx : x ∈ Ico (0 : ℝ) 1) (hxq : x ≠ gwExtinctionProb (fractionalLinearMeasure p₀ ρ)) :
    TauCeti.Probability.pgf id (fractionalLinearMeasure p₀ ρ) x ∈ Ico (0 : ℝ) 1 ∧
      TauCeti.Probability.pgf id (fractionalLinearMeasure p₀ ρ) x ≠
        gwExtinctionProb (fractionalLinearMeasure p₀ ρ) := by
  let μ := fractionalLinearMeasure p₀ ρ
  have := isProbabilityMeasure_fractionalLinearMeasure hp₀0.le hp₀1.le hρ0 hρ1
  have hden : 0 < 1 - ρ * x := by
    have : ρ * x < 1 := (mul_le_of_le_one_right hρ0 hx.2.le).trans_lt hρ1
    linarith
  have hx_pgf : TauCeti.Probability.pgf id μ x = (p₀ + (1 - p₀ - ρ) * x) / (1 - ρ * x) :=
    pgf_fractionalLinearMeasure hp₀0.le hp₀1.le hρ0 hρ1 (abs_mul_lt_one_of_mem_Ico hρ0 hρ1 hx)
  have h0x : 0 ≤ TauCeti.Probability.pgf id μ x := by
    have hp0 : 0 ≤ TauCeti.Probability.pgf id μ 0 := by simp [TauCeti.Probability.pgf_zero]
    exact hp0.trans (monotoneOn_pgf_Icc_unit μ ⟨le_rfl, zero_le_one⟩ ⟨hx.1, hx.2.le⟩ hx.1)
  have hx1 : TauCeti.Probability.pgf id μ x < 1 := by
    rw [hx_pgf, div_lt_one hden]
    nlinarith [sub_pos.mpr hp₀1, sub_pos.mpr hx.2]
  have hxq_next : TauCeti.Probability.pgf id μ x ≠ gwExtinctionProb μ := by
    rw [hx_pgf]
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · rw [gwExtinctionProb_fractionalLinearMeasure_of_lt hp₀0 hp₀1 hρ0 hρ1 hlt, ne_eq,
        div_eq_one_iff_eq hden.ne']
      intro heq
      have hfac : (1 - p₀) * (1 - x) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · exact hx.2.ne (by linarith)
    · have hρp : 0 < ρ := hp₀0.trans hgt
      rw [gwExtinctionProb_fractionalLinearMeasure_of_gt hp₀0 hp₀1 hρ0 hρ1 hgt]
      intro heq
      have h1 : (p₀ + (1 - p₀ - ρ) * x) * ρ = p₀ * (1 - ρ * x) := by
        have := congrArg (· * (1 - ρ * x) * ρ) heq
        field_simp [hden.ne', hρp.ne'] at this
        linarith
      have h2 : (1 - ρ) * (p₀ - ρ * x) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h21 | h22
      · linarith
      · apply hxq
        rw [gwExtinctionProb_fractionalLinearMeasure_of_gt hp₀0 hp₀1 hρ0 hρ1 hgt]
        field_simp [hρp.ne']
        linarith
  exact ⟨⟨h0x, hx1⟩, hxq_next⟩

private lemma mobius_residual_step_fractionalLinearMeasure {p₀ ρ x : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : p₀ ≠ ρ)
    (hx : x ∈ Ico (0 : ℝ) 1) (hxq : x ≠ gwExtinctionProb (fractionalLinearMeasure p₀ ρ)) :
    let μ := fractionalLinearMeasure p₀ ρ
    let q := gwExtinctionProb μ
    let σ := gwExtinctionSlope μ
    let γ := ρ / |p₀ - ρ|
    1 / (q - TauCeti.Probability.pgf id μ x) + γ = (1 / σ) * (1 / (q - x) + γ) := by
  let μ := fractionalLinearMeasure p₀ ρ
  let q := gwExtinctionProb μ
  let σ := gwExtinctionSlope μ
  let γ := ρ / |p₀ - ρ|
  have hden : 1 - ρ * x ≠ 0 := by
    have : ρ * x < 1 := (mul_le_of_le_one_right hρ0 hx.2.le).trans_lt hρ1
    linarith
  have hx_pgf : TauCeti.Probability.pgf id μ x = (p₀ + (1 - p₀ - ρ) * x) / (1 - ρ * x) :=
    pgf_fractionalLinearMeasure hp₀0.le hp₀1.le hρ0 hρ1 (abs_mul_lt_one_of_mem_Ico hρ0 hρ1 hx)
  dsimp only [μ, q, σ, γ]
  rw [hx_pgf]
  rcases lt_or_gt_of_ne hne.symm with hlt | hgt
  · rw [gwExtinctionProb_fractionalLinearMeasure_of_lt hp₀0 hp₀1 hρ0 hρ1 hlt,
      gwExtinctionSlope_fractionalLinearMeasure_of_lt hp₀0 hp₀1 hρ0 hρ1 hlt,
      abs_of_pos (sub_pos.mpr hlt)]
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have h1pg : 1 - (p₀ + (1 - p₀ - ρ) * x) / (1 - ρ * x) =
        (1 - p₀) * (1 - x) / (1 - ρ * x) := by
      field_simp [hden]
      ring
    rw [h1pg]
    field_simp [hden, hx1, (sub_pos.mpr hp₀1).ne', (sub_pos.mpr hρ1).ne', (sub_pos.mpr hlt).ne']
    ring
  · have hρp : 0 < ρ := hp₀0.trans hgt
    have hqq : gwExtinctionProb μ = p₀ / ρ :=
      gwExtinctionProb_fractionalLinearMeasure_of_gt hp₀0 hp₀1 hρ0 hρ1 hgt
    have hxq' : p₀ / ρ - x ≠ 0 := by rw [← hqq]; exact sub_ne_zero.mpr hxq.symm
    rw [hqq, gwExtinctionSlope_fractionalLinearMeasure_of_gt hp₀0 hp₀1 hρ0 hρ1 hgt,
      abs_of_neg (sub_neg.mpr hgt), neg_sub]
    have hqpg : p₀ / ρ - (p₀ + (1 - p₀ - ρ) * x) / (1 - ρ * x) =
        ((1 - ρ) / (1 - ρ * x)) * (p₀ / ρ - x) := by
      field_simp [hden, hρp.ne']
      ring
    rw [hqpg]
    have hpρx : p₀ - ρ * x ≠ 0 := by
      intro h0
      apply hxq'
      have h1 : p₀ / ρ - x = (p₀ - ρ * x) / ρ := by field_simp [hρp.ne']
      rw [h1, h0, zero_div]
    field_simp [hden, hρp.ne', hpρx, (sub_pos.mpr hp₀1).ne', (sub_pos.mpr hρ1).ne',
      (sub_pos.mpr hgt).ne']
    ring

private lemma mobius_denom_pos_fractionalLinearMeasure {p₀ ρ s : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : p₀ ≠ ρ) (hs : s ∈ Ico (0 : ℝ) 1) :
    0 < 1 + (ρ / |p₀ - ρ|) * (gwExtinctionProb (fractionalLinearMeasure p₀ ρ) - s) := by
  rcases lt_or_gt_of_ne hne.symm with hlt | hgt
  · rw [gwExtinctionProb_fractionalLinearMeasure_of_lt hp₀0 hp₀1 hρ0 hρ1 hlt]
    have hγ_nn : 0 ≤ ρ / |p₀ - ρ| := div_nonneg hρ0 (abs_nonneg _)
    nlinarith [hs.2]
  · have hρp : 0 < ρ := hp₀0.trans hgt
    rw [gwExtinctionProb_fractionalLinearMeasure_of_gt hp₀0 hp₀1 hρ0 hρ1 hgt,
      abs_of_neg (sub_neg.mpr hgt), neg_sub]
    have hid : 1 + (ρ / (ρ - p₀)) * (p₀ / ρ - s) = (ρ * (1 - s)) / (ρ - p₀) := by
      field_simp [hρp.ne', (sub_pos.mpr hgt).ne']
      ring
    rw [hid]
    exact div_pos (mul_pos hρp (sub_pos.mpr hs.2)) (sub_pos.mpr hgt)

/-! ### Closed-form Kolmogorov–Schröder limit and Kolmogorov constant -/

/-- Exact closed form of `gwKolmogorovLimit` for `fractionalLinearMeasure p₀ ρ`:
when `0 < p₀ < 1`, `0 ≤ ρ < 1`, `p₀ ≠ ρ`, and `s ∈ Ico 0 1`,
`gwKolmogorovLimit (fractionalLinearMeasure p₀ ρ) s = (q - s) / (1 + (ρ / |p₀ - ρ|) * (q - s))`. -/
theorem gwKolmogorovLimit_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : p₀ ≠ ρ) {s : ℝ} (hs : s ∈ Ico 0 1) :
    gwKolmogorovLimit (fractionalLinearMeasure p₀ ρ) s =
      (gwExtinctionProb (fractionalLinearMeasure p₀ ρ) - s) /
        (1 + (ρ / |p₀ - ρ|) * (gwExtinctionProb (fractionalLinearMeasure p₀ ρ) - s)) := by
  have := isProbabilityMeasure_fractionalLinearMeasure hp₀0.le hp₀1.le hρ0 hρ1
  set μ := fractionalLinearMeasure p₀ ρ
  set q := gwExtinctionProb μ
  set σ := gwExtinctionSlope μ
  set γ := ρ / |p₀ - ρ|
  rcases eq_or_ne s q with rfl | hsq
  · simp [μ, q]
  · -- Step 1: Forward-iterate `[0, 1) \ {q}` invariance and the one-step Möbius recurrence.
    have ⟨hσ_pos, hσ_lt1⟩ := gwExtinctionSlope_fractionalLinearMeasure_mem_Ioo hp₀0 hp₀1 hρ0 hρ1 hne
    have hmem_it : ∀ n : ℕ, (TauCeti.Probability.pgf id μ)^[n] s ∈ Ico (0 : ℝ) 1 ∧
        (TauCeti.Probability.pgf id μ)^[n] s ≠ q := fun n ↦ by
      induction n with
      | zero => exact ⟨hs, hsq⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact pgf_fractionalLinearMeasure_mem_Ico_ne hp₀0 hp₀1 hρ0 hρ1 hne ih.1 ih.2
    have hind : ∀ n : ℕ, 1 / gwResidual μ n s + γ = (1 / σ) ^ n * (1 / (q - s) + γ) := by
      intro n
      induction n with
      | zero => simp [gwResidual_zero, q]
      | succ n ih =>
        rw [gwResidual_apply, Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
        exact mobius_residual_step_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 hne
          (hmem_it n).1 (hmem_it n).2
    -- Step 2: Solve for `σ ^ n / gwResidual μ n s` and pass to the limit as `n → ∞`.
    have h_inv_seq : ∀ n : ℕ,
        σ ^ n / gwResidual μ n s = (1 / (q - s) + γ) - σ ^ n * γ := fun n ↦ by
      have hpow_ne : σ ^ n ≠ 0 := (pow_pos hσ_pos n).ne'
      have h1 : σ ^ n * (1 / gwResidual μ n s + γ) = 1 / (q - s) + γ := by
        rw [hind n, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
      linarith [show σ ^ n * (1 / gwResidual μ n s + γ) =
        σ ^ n / gwResidual μ n s + σ ^ n * γ by ring]
    have ht_inv : Tendsto (fun n : ℕ ↦ σ ^ n / gwResidual μ n s) atTop (𝓝 (1 / (q - s) + γ)) := by
      simp_rw [h_inv_seq]
      simpa using (tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ_pos.le hσ_lt1).mul_const γ))
    -- Step 3: Invert the nonzero limit to evaluate `gwKolmogorovLimit μ s`.
    have hden_pos : 0 < 1 + γ * (q - s) :=
      mobius_denom_pos_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 hne hs
    have hlim_ne : 1 / (q - s) + γ ≠ 0 := by
      rw [show 1 / (q - s) + γ = (1 + γ * (q - s)) / (q - s) by
        field_simp [sub_ne_zero.mpr (Ne.symm hsq)]]
      exact div_ne_zero hden_pos.ne' (sub_ne_zero.mpr (Ne.symm hsq))
    have ht_res : Tendsto (fun n : ℕ ↦ gwResidual μ n s / σ ^ n) atTop
        (𝓝 ((q - s) / (1 + γ * (q - s)))) := by
      have hinv2 := ht_inv.inv₀ hlim_ne
      have heq1 : (fun n : ℕ ↦ (σ ^ n / gwResidual μ n s)⁻¹) =
          fun n ↦ gwResidual μ n s / σ ^ n := by funext n; rw [inv_div]
      have heq2 : (1 / (q - s) + γ)⁻¹ = (q - s) / (1 + γ * (q - s)) := by
        field_simp [sub_ne_zero.mpr (Ne.symm hsq), hden_pos.ne']
      rwa [heq1, heq2] at hinv2
    exact ht_res.limUnder_eq

/-- Exact closed form of `kolmogorovConstant` for `fractionalLinearMeasure p₀ ρ`:
`kolmogorovConstant (fractionalLinearMeasure p₀ ρ) = q / (1 + q * (ρ / |p₀ - ρ|))`. -/
theorem kolmogorovConstant_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : p₀ ≠ ρ) :
    kolmogorovConstant (fractionalLinearMeasure p₀ ρ) =
      gwExtinctionProb (fractionalLinearMeasure p₀ ρ) /
        (1 + gwExtinctionProb (fractionalLinearMeasure p₀ ρ) * (ρ / |p₀ - ρ|)) := by
  rw [kolmogorovConstant_def,
    gwKolmogorovLimit_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 hne ⟨le_rfl, zero_lt_one⟩,
    sub_zero, mul_comm (ρ / |p₀ - ρ|)]

/-- Subcritical specialization of `kolmogorovConstant_fractionalLinearMeasure`: when `ρ < p₀`,
`kolmogorovConstant (fractionalLinearMeasure p₀ ρ) = 1 / (1 + ρ / (p₀ - ρ))` (which equals
`(p₀ - ρ) / p₀`). -/
theorem kolmogorovConstant_fractionalLinearMeasure_of_lt {p₀ ρ : ℝ} (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlt : ρ < p₀) :
    kolmogorovConstant (fractionalLinearMeasure p₀ ρ) = 1 / (1 + ρ / (p₀ - ρ)) := by
  rw [kolmogorovConstant_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 hlt.ne',
    gwExtinctionProb_fractionalLinearMeasure_of_lt hp₀0 hp₀1 hρ0 hρ1 hlt, one_mul,
    abs_of_pos (sub_pos.mpr hlt)]

example : kolmogorovConstant (fractionalLinearMeasure (1 / 2) (1 / 4)) = 1 / 2 := by
  rw [kolmogorovConstant_fractionalLinearMeasure_of_lt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end PaperLib.ProbabilityTheory
