/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.FukNagaev.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Fuk–Nagaev Probability Inequalities for I.I.D. Sums and Sample Means

This module specializes the independent-sum Fuk–Nagaev concentration inequalities from
`PaperLib.Probability.Concentration.FukNagaev.Basic` to i.i.d. finite sums, sample means, and
existential sequence forms in both moment regimes ($1 \le r \le 2$ and $r \ge 2$), together with
private Rademacher and skewed two-point non-vacuity and sharpness witnesses, all proved under
standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_sub_mean_ge_le_of_le_two`,
  `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_sub_mean_gt_le_of_le_two`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sampleMean_sub_mean_ge_le_of_le_two`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sampleMean_sub_mean_gt_le_of_le_two`: i.i.d. sum
  and sample-mean Fuk–Nagaev / von Bahr–Esseen tail bounds for $1 \le r \le 2$.
* `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_sub_mean_ge_le_fukNagaev_iid`,
  `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_sub_mean_gt_le_fukNagaev_iid`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sampleMean_sub_mean_ge_le_fukNagaev_iid`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sampleMean_sub_mean_gt_le_fukNagaev_iid`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sampleMean_sub_mean_ge_le_fukNagaev_iid_of_var_pos`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sampleMean_sub_mean_gt_le_fukNagaev_iid_of_var_pos`:
  factor-one two-sided i.i.d. sum and sample-mean Fuk–Nagaev inequalities for $r \ge 2$.
* `PaperLib.ProbabilityTheory.exists_fukNagaev_sampleMean_le_two`,
  `PaperLib.ProbabilityTheory.exists_fukNagaev_sampleMean_ge_two`: existential sequence forms for
  i.i.d. sample means in both regimes.

## References

* D. Kh. Fuk and S. V. Nagaev, *Probability inequalities for sums of independent random variables*,
  Theory of Probability and Its Applications **16** (1971), no. 4, 643–660,
  doi:10.1137/1116071.
* B. von Bahr and C.-G. Esseen, *Inequalities for the $r$th absolute moment of a sum of random
  variables, $1 \le r \le 2$*, Annals of Mathematical Statistics **36** (1965), no. 1, 299–303,
  doi:10.1214/aoms/1177700291.
* V. V. Petrov, *Sums of Independent Random Variables*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **82**, Springer, Berlin, 1975, doi:10.1007/978-3-642-65809-9.

## Tags

probability, concentration inequalities, Fuk-Nagaev inequality, sample mean, heavy tails
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Fuk–Nagaev Inequalities for I.I.D. Sums and Sample Means -/

section IID

private lemma centered_iid_props
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    let μ : ℝ := ∫ ω₀, Y₀ ω₀ ∂P₀
    let X : ι → Ω → ℝ := fun j ω ↦ Y j ω - μ
    (∀ j ∈ s, AEMeasurable (X j) P) ∧
    iIndepFun (s.restrict X) P ∧
    (∀ j ∈ s, IdentDistrib (X j) (fun ω₀ ↦ Y₀ ω₀ - μ) P P₀) ∧
    (∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P) ∧
    (∀ j ∈ s, ∫ ω, X j ω ∂P = 0) ∧
    (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P = (s.card : ℝ) * ∫ ω₀, |Y₀ ω₀ - μ| ^ r ∂P₀) := by
  intro μ X
  have hY₀_L1 : Integrable Y₀ P₀ := integrable_of_integrable_abs_rpow hr hY₀_meas hY₀_int
  have hX₀_r : Integrable (fun ω₀ ↦ |Y₀ ω₀ - μ| ^ r) P₀ :=
    integrable_abs_sub_integral_rpow hr hY₀_meas hY₀_int
  have hX_meas : ∀ j ∈ s, AEMeasurable (X j) P :=
    fun j hj ↦ (hident j hj).aemeasurable_fst.sub_const μ
  have hX_ind : iIndepFun (s.restrict X) P :=
    hind.comp (fun _ : s ↦ fun t : ℝ ↦ t - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hX_ident : ∀ j ∈ s, IdentDistrib (X j) (fun ω₀ ↦ Y₀ ω₀ - μ) P P₀ :=
    fun j hj ↦ (hident j hj).comp (measurable_id.sub_const μ)
  have hX_r : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P := fun j hj ↦
    ((hX_ident j hj).comp (continuous_abs.measurable.pow_const r)).integrable_iff.mpr hX₀_r
  have hX_mean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0 := fun j hj ↦ by
    rw [(hX_ident j hj).integral_eq, integral_sub hY₀_L1 (integrable_const μ),
      integral_const, probReal_univ, one_smul, sub_self]
  have hsum_r : ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P = (s.card : ℝ) * ∫ ω₀, |Y₀ ω₀ - μ| ^ r ∂P₀ := by
    have hterm : ∀ j ∈ s, ∫ ω, |X j ω| ^ r ∂P = ∫ ω₀, |Y₀ ω₀ - μ| ^ r ∂P₀ := fun j hj ↦ by
      simpa only [Function.comp_def] using
        ((hX_ident j hj).comp (continuous_abs.measurable.pow_const r)).integral_eq
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨hX_meas, hX_ind, hX_ident, hX_r, hX_mean, hsum_r⟩

private lemma sampleMean_event_ge_eq {Ω ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (Y : ι → Ω → ℝ) (μ x : ℝ) :
    {ω | x ≤ |(s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - μ|} =
      {ω | (s.card : ℝ) * x ≤ |∑ j ∈ s, (Y j ω - μ)|} := by
  have hn_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  ext ω
  simp only [Set.mem_ofPred_eq]
  have hsub : (s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - μ =
      (s.card : ℝ)⁻¹ * ∑ j ∈ s, (Y j ω - μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hn_pos.ne']
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), le_inv_mul_iff₀ hn_pos]

private lemma sampleMean_event_gt_eq {Ω ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (Y : ι → Ω → ℝ) (μ x : ℝ) :
    {ω | x < |(s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - μ|} =
      {ω | (s.card : ℝ) * x < |∑ j ∈ s, (Y j ω - μ)|} := by
  have hn_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  ext ω
  simp only [Set.mem_ofPred_eq]
  have hsub : (s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - μ =
      (s.card : ℝ)⁻¹ * ∑ j ∈ s, (Y j ω - μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hn_pos.ne']
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), lt_inv_mul_iff₀ hn_pos]

/-- **I.I.D. Fuk–Nagaev sum inequality (`1 ≤ r ≤ 2`, non-strict tail)**: for i.i.d. real random
variables `(Y j)_{j ∈ s}` with common law `Y₀` and finite `r`-th absolute moment (`1 ≤ r ≤ 2`),
`P.real {ω | u ≤ |∑ j ∈ s, (Y j ω - μ)|} ≤ 2 ^ (2 - r) * s.card * μ_r * u ^ (-r)`. -/
theorem measureReal_abs_finset_sum_sub_mean_ge_le_of_le_two
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r u : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hu : 0 < u)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    P.real {ω | u ≤ |∑ j ∈ s, (Y j ω - ∫ ω₀, Y₀ ω₀ ∂P₀)|} ≤
      (2 : ℝ) ^ (2 - r) * (s.card : ℝ) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        u ^ (-r) := by
  obtain ⟨hX_meas, hX_ind, _, hX_r, hX_mean, hsum_r⟩ :=
    centered_iid_props hr1 hY₀_meas hY₀_int hind hident
  have h := measureReal_abs_finset_sum_ge_le_of_le_two hr1 hr2 hu hX_meas hX_ind hX_r hX_mean
  rw [hsum_r] at h
  linarith

/-- **I.I.D. Fuk–Nagaev sum inequality (`1 ≤ r ≤ 2`, strict tail)**. -/
theorem measureReal_abs_finset_sum_sub_mean_gt_le_of_le_two
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r u : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hu : 0 < u)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    P.real {ω | u < |∑ j ∈ s, (Y j ω - ∫ ω₀, Y₀ ω₀ ∂P₀)|} ≤
      (2 : ℝ) ^ (2 - r) * (s.card : ℝ) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        u ^ (-r) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)).trans
    (measureReal_abs_finset_sum_sub_mean_ge_le_of_le_two hr1 hr2 hu hY₀_meas hY₀_int hind hident)

/-- **I.I.D. Fuk–Nagaev sample-mean inequality (`1 ≤ r ≤ 2`, non-strict tail)**: for nonempty finite
`s` and `x > 0`,
`P.real {ω | x ≤ |bar Y_s - μ|} ≤ 2 ^ (2 - r) * μ_r * |s| ^ (1 - r) * x ^ (-r)`. -/
theorem measureReal_abs_sampleMean_sub_mean_ge_le_of_le_two
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} (hs : s.Nonempty) {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r x : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hx : 0 < x)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    P.real {ω | x ≤ |(s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - ∫ ω₀, Y₀ ω₀ ∂P₀|} ≤
      (2 : ℝ) ^ (2 - r) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        (s.card : ℝ) ^ (1 - r) * x ^ (-r) := by
  have hn_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [sampleMean_event_ge_eq hs]
  have h := measureReal_abs_finset_sum_sub_mean_ge_le_of_le_two hr1 hr2 (mul_pos hn_pos hx)
    hY₀_meas hY₀_int hind hident
  have hpow : (s.card : ℝ) * ((s.card : ℝ) * x) ^ (-r) = (s.card : ℝ) ^ (1 - r) * x ^ (-r) := by
    rw [Real.mul_rpow hn_pos.le hx.le, ← mul_assoc,
      show (s.card : ℝ) * (s.card : ℝ) ^ (-r) = (s.card : ℝ) ^ (1 : ℝ) * (s.card : ℝ) ^ (-r) by
        rw [Real.rpow_one],
      ← Real.rpow_add hn_pos, sub_eq_add_neg]
  calc P.real {ω | (s.card : ℝ) * x ≤ |∑ j ∈ s, (Y j ω - ∫ ω₀, Y₀ ω₀ ∂P₀)|}
      ≤ (2 : ℝ) ^ (2 - r) * (s.card : ℝ) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
          ((s.card : ℝ) * x) ^ (-r) := h
    _ = (2 : ℝ) ^ (2 - r) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
          ((s.card : ℝ) * ((s.card : ℝ) * x) ^ (-r)) := by ring
    _ = (2 : ℝ) ^ (2 - r) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
          (s.card : ℝ) ^ (1 - r) * x ^ (-r) := by rw [hpow]; ring

/-- **I.I.D. Fuk–Nagaev sample-mean inequality (`1 ≤ r ≤ 2`, strict tail)**. -/
theorem measureReal_abs_sampleMean_sub_mean_gt_le_of_le_two
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} (hs : s.Nonempty) {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r x : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hx : 0 < x)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    P.real {ω | x < |(s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - ∫ ω₀, Y₀ ω₀ ∂P₀|} ≤
      (2 : ℝ) ^ (2 - r) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        (s.card : ℝ) ^ (1 - r) * x ^ (-r) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)).trans
    (measureReal_abs_sampleMean_sub_mean_ge_le_of_le_two hs hr1 hr2 hx hY₀_meas hY₀_int hind hident)

/-- **I.I.D. Fuk–Nagaev sum inequality (`r ≥ 2`, non-strict tail)**: for i.i.d. real random
variables `(Y j)_{j ∈ s}` with common law `Y₀` and finite `r`-th absolute moment (`r ≥ 2`),
`P.real {ω | u ≤ |∑ (Y j - μ)|} ≤ C_FN(r) |s| μ_r u^(-r) + exp(-c_FN(r) u^2 / (|s| σ^2))`
(with exponential term `0` when `|s| σ^2 = 0`). -/
theorem measureReal_abs_finset_sum_sub_mean_ge_le_fukNagaev_iid
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r u : ℝ}
    (hr : 2 ≤ r) (hu : 0 < u)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    P.real {ω | u ≤ |∑ j ∈ s, (Y j ω - ∫ ω₀, Y₀ ω₀ ∂P₀)|} ≤
      fukNagaevPolyConst r * (s.card : ℝ) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        u ^ (-r) +
        if (s.card : ℝ) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀) = 0 then 0
        else Real.exp (-(fukNagaevExpConst r * u ^ 2 /
          ((s.card : ℝ) * ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀))) := by
  obtain ⟨hX_meas, hX_ind, hX_ident, hX_r, hX_mean, hsum_r⟩ :=
    centered_iid_props (by linarith) hY₀_meas hY₀_int hind hident
  have hsum_sq : ∑ j ∈ s, ∫ ω, (Y j ω - ∫ ω₀, Y₀ ω₀ ∂P₀) ^ 2 ∂P =
      (s.card : ℝ) * ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀ := by
    have hterm : ∀ j ∈ s, ∫ ω, (Y j ω - ∫ ω₀, Y₀ ω₀ ∂P₀) ^ 2 ∂P =
        ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀ := fun j hj ↦ by
      have hsq : ∫ ω, (Y j ω - ∫ ω₀, Y₀ ω₀ ∂P₀) ^ 2 ∂P =
          ∫ ω₀, (Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀) ^ 2 ∂P₀ := by
        simpa only [Function.comp_def] using
          ((hX_ident j hj).comp (continuous_pow 2).measurable).integral_eq
      rw [hsq]
      exact integral_congr_ae (ae_of_all _ fun ω₀ ↦ (sq_abs _).symm)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have h := measureReal_abs_finset_sum_ge_le_fukNagaev hr hu hX_meas hX_ind hX_r hX_mean
  rw [hsum_r, hsum_sq] at h
  have hdiv : fukNagaevPolyConst r * ((s.card : ℝ) * ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) /
      u ^ r = fukNagaevPolyConst r * (s.card : ℝ) *
      (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) * u ^ (-r) := by
    rw [Real.rpow_neg hu.le, div_eq_mul_inv]; ring
  rwa [hdiv] at h

/-- **I.I.D. Fuk–Nagaev sum inequality (`r ≥ 2`, strict tail)**. -/
theorem measureReal_abs_finset_sum_sub_mean_gt_le_fukNagaev_iid
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r u : ℝ}
    (hr : 2 ≤ r) (hu : 0 < u)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    P.real {ω | u < |∑ j ∈ s, (Y j ω - ∫ ω₀, Y₀ ω₀ ∂P₀)|} ≤
      fukNagaevPolyConst r * (s.card : ℝ) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        u ^ (-r) +
        if (s.card : ℝ) * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀) = 0 then 0
        else Real.exp (-(fukNagaevExpConst r * u ^ 2 /
          ((s.card : ℝ) * ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀))) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)).trans
    (measureReal_abs_finset_sum_sub_mean_ge_le_fukNagaev_iid hr hu hY₀_meas hY₀_int hind hident)

/-- **I.I.D. Fuk–Nagaev sample-mean inequality (`r ≥ 2`, non-strict tail)**: for nonempty finite
`s` and `x > 0`,
`P.real {ω | x ≤ |bar Y_s - μ|} ≤ C_FN(r) μ_r |s|^(1 - r) x^(-r) + exp(-c_FN(r) |s| x^2 / σ^2)`
(with exponential term `0` when `σ^2 = 0`). -/
theorem measureReal_abs_sampleMean_sub_mean_ge_le_fukNagaev_iid
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} (hs : s.Nonempty) {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r x : ℝ}
    (hr : 2 ≤ r) (hx : 0 < x)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    P.real {ω | x ≤ |(s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - ∫ ω₀, Y₀ ω₀ ∂P₀|} ≤
      fukNagaevPolyConst r * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        (s.card : ℝ) ^ (1 - r) * x ^ (-r) +
        if (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀) = 0 then 0
        else Real.exp (-(fukNagaevExpConst r * (s.card : ℝ) * x ^ 2 /
          ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀)) := by
  have hn_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [sampleMean_event_ge_eq hs]
  have h := measureReal_abs_finset_sum_sub_mean_ge_le_fukNagaev_iid hr (mul_pos hn_pos hx)
    hY₀_meas hY₀_int hind hident
  have hpow : (s.card : ℝ) * ((s.card : ℝ) * x) ^ (-r) = (s.card : ℝ) ^ (1 - r) * x ^ (-r) := by
    rw [Real.mul_rpow hn_pos.le hx.le, ← mul_assoc,
      show (s.card : ℝ) * (s.card : ℝ) ^ (-r) = (s.card : ℝ) ^ (1 : ℝ) * (s.card : ℝ) ^ (-r) by
        rw [Real.rpow_one],
      ← Real.rpow_add hn_pos, sub_eq_add_neg]
  have hpoly : fukNagaevPolyConst r * (s.card : ℝ) *
      (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) * ((s.card : ℝ) * x) ^ (-r) =
      fukNagaevPolyConst r * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        (s.card : ℝ) ^ (1 - r) * x ^ (-r) := by
    calc fukNagaevPolyConst r * (s.card : ℝ) *
          (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) * ((s.card : ℝ) * x) ^ (-r)
        = fukNagaevPolyConst r * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
          ((s.card : ℝ) * ((s.card : ℝ) * x) ^ (-r)) := by ring
      _ = fukNagaevPolyConst r * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
          (s.card : ℝ) ^ (1 - r) * x ^ (-r) := by rw [hpow]; ring
  set σ2 : ℝ := ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀
  have hiff : ((s.card : ℝ) * σ2 = 0) ↔ (σ2 = 0) :=
    mul_eq_zero.trans (or_iff_right hn_pos.ne')
  have hexp_eq : fukNagaevExpConst r * ((s.card : ℝ) * x) ^ 2 / ((s.card : ℝ) * σ2) =
      fukNagaevExpConst r * (s.card : ℝ) * x ^ 2 / σ2 := by
    by_cases hσ : σ2 = 0
    · simp [hσ]
    · field_simp [hn_pos.ne', hσ]
  rw [hpoly] at h
  by_cases hσ : σ2 = 0
  · simp only [hσ, mul_zero, ↓reduceIte] at h ⊢
    exact h
  · simp only [mt hiff.mp hσ, hσ, ↓reduceIte] at h ⊢
    rwa [hexp_eq] at h

/-- **I.I.D. Fuk–Nagaev sample-mean inequality (`r ≥ 2`, strict tail)**. -/
theorem measureReal_abs_sampleMean_sub_mean_gt_le_fukNagaev_iid
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} (hs : s.Nonempty) {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r x : ℝ}
    (hr : 2 ≤ r) (hx : 0 < x)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀) :
    P.real {ω | x < |(s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - ∫ ω₀, Y₀ ω₀ ∂P₀|} ≤
      fukNagaevPolyConst r * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        (s.card : ℝ) ^ (1 - r) * x ^ (-r) +
        if (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀) = 0 then 0
        else Real.exp (-(fukNagaevExpConst r * (s.card : ℝ) * x ^ 2 /
          ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀)) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)).trans
    (measureReal_abs_sampleMean_sub_mean_ge_le_fukNagaev_iid hs hr hx hY₀_meas hY₀_int hind hident)

/-- **I.I.D. Fuk–Nagaev sample-mean inequality (`r ≥ 2`, positive-variance form, non-strict tail)**.
-/
theorem measureReal_abs_sampleMean_sub_mean_ge_le_fukNagaev_iid_of_var_pos
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} (hs : s.Nonempty) {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r x : ℝ}
    (hr : 2 ≤ r) (hx : 0 < x)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀)
    (hvar : 0 < ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀) :
    P.real {ω | x ≤ |(s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - ∫ ω₀, Y₀ ω₀ ∂P₀|} ≤
      fukNagaevPolyConst r * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        (s.card : ℝ) ^ (1 - r) * x ^ (-r) +
        Real.exp (-(fukNagaevExpConst r * (s.card : ℝ) * x ^ 2 /
          ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀)) := by
  simpa only [hvar.ne', ↓reduceIte] using
    measureReal_abs_sampleMean_sub_mean_ge_le_fukNagaev_iid hs hr hx hY₀_meas hY₀_int hind hident

/-- **I.I.D. Fuk–Nagaev sample-mean inequality (`r ≥ 2`, positive-variance form, strict tail)**. -/
theorem measureReal_abs_sampleMean_sub_mean_gt_le_fukNagaev_iid_of_var_pos
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {s : Finset ι} (hs : s.Nonempty) {Y : ι → Ω → ℝ} {Y₀ : Ω₀ → ℝ} {r x : ℝ}
    (hr : 2 ≤ r) (hx : 0 < x)
    (hY₀_meas : AEMeasurable Y₀ P₀)
    (hY₀_int : Integrable (fun ω₀ ↦ |Y₀ ω₀| ^ r) P₀)
    (hind : iIndepFun (s.restrict Y) P)
    (hident : ∀ j ∈ s, IdentDistrib (Y j) Y₀ P P₀)
    (hvar : 0 < ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀) :
    P.real {ω | x < |(s.card : ℝ)⁻¹ * (∑ j ∈ s, Y j ω) - ∫ ω₀, Y₀ ω₀ ∂P₀|} ≤
      fukNagaevPolyConst r * (∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ r ∂P₀) *
        (s.card : ℝ) ^ (1 - r) * x ^ (-r) +
        Real.exp (-(fukNagaevExpConst r * (s.card : ℝ) * x ^ 2 /
          ∫ ω₀, |Y₀ ω₀ - ∫ ω', Y₀ ω' ∂P₀| ^ 2 ∂P₀)) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)).trans
    (measureReal_abs_sampleMean_sub_mean_ge_le_fukNagaev_iid_of_var_pos hs hr hx hY₀_meas
      hY₀_int hind hident hvar)

universe u

/-- **Existential sequence form of the Fuk–Nagaev sample-mean inequality (`1 ≤ r ≤ 2`)**:
there exists `C > 0` depending only on `r` bounding `P(|bar Y_n - E[Y_0]| > x)` for every i.i.d.
sequence `(Y_j)_{j ∈ ℕ}` with `E[|Y_0|^r] < ∞`, every `n ≥ 1`, and every `x > 0`. -/
theorem exists_fukNagaev_sampleMean_le_two {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Y : ℕ → Ω → ℝ},
      iIndepFun Y P → (∀ j, IdentDistrib (Y j) (Y 0) P P) →
      AEMeasurable (Y 0) P → Integrable (fun ω ↦ |Y 0 ω| ^ r) P →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, 0 < x →
        P.real {ω | x < |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|} ≤
          C * (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P) * (n : ℝ) ^ (1 - r) * x ^ (-r) := by
  refine ⟨vonBahrEsseenTailConst r, vonBahrEsseenTailConst_pos r, ?_⟩
  intro Ω _ P _ Y hind hident hY0_meas hY0_int n hn x hx
  have hs : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hres := measureReal_abs_sampleMean_sub_mean_gt_le_of_le_two hs hr1 hr2 hx
    hY0_meas hY0_int (iIndepFun.precomp (f := Y) Subtype.val_injective hind) (fun j _ ↦ hident j)
  simpa only [Finset.card_range, vonBahrEsseenTailConst_eq] using hres

/-- **Existential sequence form of the Fuk–Nagaev sample-mean inequality (`r ≥ 2`)**:
there exist `c, C > 0` depending only on `r` bounding `P(|bar Y_n - E[Y_0]| > x)` for every i.i.d.
sequence `(Y_j)_{j ∈ ℕ}` with `E[|Y_0|^r] < ∞`, every `n ≥ 1`, and every `x > 0` (with tail
probability `0` when the variance vanishes). -/
theorem exists_fukNagaev_sampleMean_ge_two {r : ℝ} (hr : 2 ≤ r) :
    ∃ c > 0, ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Y : ℕ → Ω → ℝ},
      iIndepFun Y P → (∀ j, IdentDistrib (Y j) (Y 0) P P) →
      AEMeasurable (Y 0) P → Integrable (fun ω ↦ |Y 0 ω| ^ r) P →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, 0 < x →
        (0 < ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P →
          P.real {ω | x < |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|} ≤
            C * (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P) * (n : ℝ) ^ (1 - r) * x ^ (-r) +
              Real.exp (-(c * (n : ℝ) * x ^ 2 /
                ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P))) ∧
        (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P = 0 →
          P.real {ω | x < |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|} = 0) := by
  refine ⟨fukNagaevExpConst r, fukNagaevExpConst_pos hr,
    fukNagaevPolyConst r, fukNagaevPolyConst_pos r, ?_⟩
  intro Ω _ P _ Y hind hident hY0_meas hY0_int n hn x hx
  have hs : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hind_s : iIndepFun ((Finset.range n).restrict Y) P :=
    iIndepFun.precomp (f := Y) Subtype.val_injective hind
  constructor
  · intro hvar
    have hres := measureReal_abs_sampleMean_sub_mean_gt_le_fukNagaev_iid_of_var_pos hs hr hx
      hY0_meas hY0_int hind_s (fun j _ ↦ hident j) hvar
    simpa only [Finset.card_range] using hres
  · intro hvar0
    obtain ⟨hX_meas, _, hX_ident, hX_r, _, _⟩ :=
      centered_iid_props (by linarith) hY0_meas hY0_int hind_s (fun j _ ↦ hident j)
    have hsum_sq0 : ∑ j ∈ Finset.range n, ∫ ω, (Y j ω - ∫ ω', Y 0 ω' ∂P) ^ 2 ∂P = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hsq : ∫ ω, (Y j ω - ∫ ω', Y 0 ω' ∂P) ^ 2 ∂P =
          ∫ ω, (Y 0 ω - ∫ ω', Y 0 ω' ∂P) ^ 2 ∂P := by
        simpa only [Function.comp_def] using
          ((hX_ident j hj).comp (continuous_pow 2).measurable).integral_eq
      rw [hsq]
      exact (integral_congr_ae (ae_of_all _ fun ω ↦ (sq_abs _).symm)).trans hvar0
    have hsum0 := ae_finset_sum_eq_zero_of_sum_sq_eq_zero hr hX_meas hX_r hsum_sq0
    rw [show (n : ℝ) = ((Finset.range n).card : ℝ) by rw [Finset.card_range],
      sampleMean_event_gt_eq hs, Finset.card_range, measureReal_eq_zero_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum0)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro h0
    rw [h0, abs_zero] at hω
    have hnx : 0 < (n : ℝ) * x := mul_pos (Nat.cast_pos.mpr (by omega)) hx
    linarith

end IID

/-! ### 2. Private Non-Vacuity and Hypothesis Sharpness Witnesses -/

section Witnesses

private lemma infinitePi_rademacher_stats (r : ℝ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    iIndepFun Y P ∧ (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧ AEMeasurable (Y 0) P ∧
      Integrable (fun ω ↦ |Y 0 ω| ^ r) P ∧ (∫ ω, Y 0 ω ∂P = 0) ∧
      (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P = 1) ∧
      (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P = 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        (2 : ℝ) ^ (-(n : ℤ)) ≤
          P.real {ω | (1 / 2 : ℝ) <
            |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|}) := by
  let μ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hInd : iIndepFun Y P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hLaw : ∀ j, HasLaw (Y j) μ P := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ ↦ μ) j).hasLaw
  have hIdent : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦ (hLaw j).identDistrib (hLaw 0)
  have hY0_meas : AEMeasurable (Y 0) P := (hLaw 0).aemeasurable
  have hId0 : IdentDistrib (Y 0) id P μ := (hLaw 0).identDistrib ⟨aemeasurable_id, Measure.map_id⟩
  have hInt_μ : Integrable (fun t : ℝ ↦ |t| ^ r) μ := by
    dsimp only [μ]
    rw [TauCeti.Probability.rademacherMeasure_eq, ENNReal.smul_def, ENNReal.smul_def]
    exact ((integrable_dirac (by norm_num)).smul_measure ENNReal.coe_ne_top).add_measure
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.coe_ne_top)
  have hInt : Integrable (fun ω ↦ |Y 0 ω| ^ r) P :=
    (hId0.comp (continuous_abs.measurable.pow_const r)).integrable_iff.mpr hInt_μ
  have hMean : ∫ ω, Y 0 ω ∂P = 0 :=
    (hLaw 0).integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hAbs_ae : ∀ᵐ t ∂μ, |t| = 1 := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ |t| = 1} ⊆ ({1, -1} : Set ℝ)ᶜ := fun t ht hmem ↦ by
      rcases hmem with rfl | rfl <;> simp at ht
    refine measure_mono_null hsub ?_
    dsimp only [μ]
    rw [TauCeti.Probability.rademacherMeasure_eq]
    simp [Measure.dirac_apply']
  have hMom_r : ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P = 1 := by
    rw [hMean]
    simp only [sub_zero]
    have htr : ∫ ω, |Y 0 ω| ^ r ∂P = ∫ t : ℝ, |t| ^ r ∂μ := by
      simpa only [Function.comp_def, id_eq] using
        (hId0.comp (continuous_abs.measurable.pow_const r)).integral_eq
    rw [htr]
    have hae : (fun t : ℝ ↦ |t| ^ r) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hAbs_ae] with t ht
      rw [ht, Real.one_rpow]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hMom_2 : ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P = 1 := by
    rw [hMean]
    simp only [sub_zero]
    have htr : ∫ ω, |Y 0 ω| ^ 2 ∂P = ∫ t : ℝ, |t| ^ 2 ∂μ := by
      simpa only [Function.comp_def, id_eq] using
        (hId0.comp (continuous_abs.measurable.pow_const 2)).integral_eq
    rw [htr]
    have hae : (fun t : ℝ ↦ |t| ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hAbs_ae] with t ht
      rw [ht, one_pow]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hTail : ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ (-(n : ℤ)) ≤
        P.real {ω | (1 / 2 : ℝ) <
          |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|} := by
    intro n hn
    rw [hMean]
    simp only [sub_zero]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hSub : ((Finset.range n : Set ℕ).pi fun _ ↦ ({1} : Set ℝ)) ⊆
        {ω : ℕ → ℝ | (1 / 2 : ℝ) < |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Y j ω|} := fun ω hω ↦ by
      change (1 / 2 : ℝ) < |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ω j|
      rw [Finset.sum_congr rfl fun j hj ↦ (hω j hj : ω j = 1), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn_pos.ne', abs_one]
      norm_num
    have hCyl : P.real ((Finset.range n : Set ℕ).pi fun _ ↦ ({1} : Set ℝ)) =
        (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton 1]
      simp only [μ, TauCeti.Probability.rademacherMeasure_singleton, or_true, ↓reduceIte,
        Finset.prod_const, Finset.card_range, ENNReal.toReal_pow, one_div, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, zpow_neg, zpow_natCast, inv_pow]
    rw [← hCyl]
    exact measureReal_mono hSub (measure_ne_top P _)
  exact ⟨hInd, hIdent, hY0_meas, hInt, hMean, hMom_r, hMom_2, hTail⟩

/-- Private non-vacuity witness for `1 ≤ r ≤ 2`: i.i.d. symmetric Rademacher variables at
`r = 3 / 2`, `n = 64`, `x = 1 / 2` give a strictly positive tail bounded above by `1 / 2 < 1`. -/
private theorem rademacher_fukNagaev_le_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ),
      iIndepFun Y P ∧ (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧ AEMeasurable (Y 0) P ∧
      Integrable (fun ω ↦ |Y 0 ω| ^ (3 / 2 : ℝ)) P ∧
      (0 : ℝ) < (2 : ℝ) ^ (-(64 : ℤ)) ∧
      (2 : ℝ) ^ (-(64 : ℤ)) ≤
        P.real {ω | (1 / 2 : ℝ) <
          |(64 : ℝ)⁻¹ * (∑ j ∈ Finset.range 64, Y j ω) - ∫ ω', Y 0 ω' ∂P|} ∧
      P.real {ω | (1 / 2 : ℝ) <
          |(64 : ℝ)⁻¹ * (∑ j ∈ Finset.range 64, Y j ω) - ∫ ω', Y 0 ω' ∂P|} ≤
        (2 : ℝ) ^ (2 - (3 / 2 : ℝ)) * (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ (3 / 2 : ℝ) ∂P) *
          (64 : ℝ) ^ (1 - (3 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      (2 : ℝ) ^ (2 - (3 / 2 : ℝ)) * (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ (3 / 2 : ℝ) ∂P) *
          (64 : ℝ) ^ (1 - (3 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 2 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  obtain ⟨hInd, hIdent, hY0_meas, hInt, _, hMom_r, _, hTail⟩ :=
    infinitePi_rademacher_stats (3 / 2 : ℝ)
  have hs : (Finset.range 64).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hBound := measureReal_abs_sampleMean_sub_mean_gt_le_of_le_two hs
    (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hY0_meas hInt
    (iIndepFun.precomp (f := Y) Subtype.val_injective hInd)
    (fun j _ ↦ hIdent j)
  simp only [Finset.card_range, Nat.cast_ofNat] at hBound
  have hEval : (2 : ℝ) ^ (2 - (3 / 2 : ℝ)) * (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ (3 / 2 : ℝ) ∂P) *
      (64 : ℝ) ^ (1 - (3 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 2 := by
    rw [hMom_r, mul_one, show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num,
      show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (6 : ℝ) * -(1 / 2 : ℝ) = -3 by norm_num,
      one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, Y, hInd, hIdent, hY0_meas, hInt,
    by positivity, hTail 64 (by omega), hBound, hEval⟩

private lemma two_rpow_mul_lt_half_of_large {r C : ℝ} {n : ℕ} (hr : 2 ≤ r) (hC : 0 < C)
    (hn : ((2 : ℝ) ^ (r + 1) * C) ^ (1 / (r - 1)) < (n : ℝ)) :
    C * (n : ℝ) ^ (1 - r) * (1 / 2 : ℝ) ^ (-r) < 1 / 2 := by
  have hr1_pos : 0 < r - 1 := by linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hn hr1_pos
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1_pos.ne', Real.rpow_one] at hpow
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hhalf : (1 / 2 : ℝ) ^ (-r) = (2 : ℝ) ^ r := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  rw [hhalf, show 1 - r = -(r - 1) by ring, Real.rpow_neg hn_pos.le]
  have h2r1 : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
  rw [h2r1] at hpow
  rw [show C * ((n : ℝ) ^ (r - 1))⁻¹ * (2 : ℝ) ^ r =
    (C * (2 : ℝ) ^ r) / (n : ℝ) ^ (r - 1) by ring,
    div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
  linarith

private lemma exp_quarter_lt_half_of_large {c : ℝ} {n : ℕ} (hc : 0 < c)
    (hn : 4 * Real.log 2 / c < (n : ℝ)) :
    Real.exp (-(c * (n : ℝ) * (1 / 2 : ℝ) ^ 2 / 1)) < 1 / 2 := by
  have h1 : Real.log 2 < c * (n : ℝ) * (1 / 2 : ℝ) ^ 2 / 1 := by
    have hmul := (div_lt_iff₀ hc).mp hn
    linarith
  have h2 := Real.exp_lt_exp.mpr (neg_lt_neg h1)
  have h3 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rwa [h3] at h2

/-- Private non-vacuity witness for every `r ≥ 2`: i.i.d. symmetric Rademacher variables at
`x = 1 / 2` and sufficiently large `n` give a strictly positive tail with Fuk–Nagaev upper bound
strictly below `1`. -/
private theorem rademacher_fukNagaev_ge_two {r : ℝ} (hr : 2 ≤ r) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ) (n : ℕ),
      1 ≤ n ∧ iIndepFun Y P ∧ (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧ AEMeasurable (Y 0) P ∧
      Integrable (fun ω ↦ |Y 0 ω| ^ r) P ∧ (0 < ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P) ∧
      (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) ∧
      (2 : ℝ) ^ (-(n : ℤ)) ≤
        P.real {ω | (1 / 2 : ℝ) <
          |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|} ∧
      fukNagaevPolyConst r * (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P) *
          (n : ℝ) ^ (1 - r) * (1 / 2 : ℝ) ^ (-r) +
        Real.exp (-(fukNagaevExpConst r * (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
          ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P)) < 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  obtain ⟨hInd, hIdent, hY0_meas, hInt, _, hMom_r, hMom_2, hTail⟩ :=
    infinitePi_rademacher_stats r
  have hC_pos : 0 < fukNagaevPolyConst r := fukNagaevPolyConst_pos r
  have hc_pos : 0 < fukNagaevExpConst r := fukNagaevExpConst_pos hr
  set n1 : ℕ := Nat.ceil (((2 : ℝ) ^ (r + 1) * fukNagaevPolyConst r) ^ (1 / (r - 1))) + 1
  set n2 : ℕ := Nat.ceil (4 * Real.log 2 / fukNagaevExpConst r) + 1
  set n : ℕ := max n1 n2
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) (le_max_left n1 n2)
  have hn_gt1 : ((2 : ℝ) ^ (r + 1) * fukNagaevPolyConst r) ^ (1 / (r - 1)) < (n : ℝ) := by
    have h1 : ((2 : ℝ) ^ (r + 1) * fukNagaevPolyConst r) ^ (1 / (r - 1)) < (n1 : ℝ) := by
      dsimp only [n1]; push_cast
      linarith [Nat.le_ceil (((2 : ℝ) ^ (r + 1) * fukNagaevPolyConst r) ^ (1 / (r - 1)))]
    exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (le_max_left n1 n2))
  have hn_gt2 : 4 * Real.log 2 / fukNagaevExpConst r < (n : ℝ) := by
    have h2 : 4 * Real.log 2 / fukNagaevExpConst r < (n2 : ℝ) := by
      dsimp only [n2]; push_cast; linarith [Nat.le_ceil (4 * Real.log 2 / fukNagaevExpConst r)]
    exact lt_of_lt_of_le h2 (Nat.cast_le.mpr (le_max_right n1 n2))
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, Y, n, hn1, hInd, hIdent, hY0_meas, hInt,
    by rw [hMom_2]; norm_num, by positivity, hTail n hn1, ?_⟩
  rw [hMom_r, hMom_2, mul_one]
  linarith [two_rpow_mul_lt_half_of_large hr hC_pos hn_gt1,
    exp_quarter_lt_half_of_large hc_pos hn_gt2]

/-- Private sharpness witness: dropping mutual independence breaks both Fuk–Nagaev regimes. -/
private theorem not_iIndepFun_fukNagaev_fails :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ),
      (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧ AEMeasurable (Y 0) P ∧
      (∀ r : ℝ, 1 ≤ r → Integrable (fun ω ↦ |Y 0 ω| ^ r) P ∧
        ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P = 1) ∧
      (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P = 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        P.real {ω | (1 / 2 : ℝ) <
          |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|} = 1) ∧
      (∀ r : ℝ, 1 < r → ∀ C : ℝ, 0 < C →
        ∃ n : ℕ, 1 ≤ n ∧
          C * (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P) * (n : ℝ) ^ (1 - r) * (1 / 2 : ℝ) ^ (-r) <
            P.real {ω | (1 / 2 : ℝ) <
              |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|}) ∧
      (∀ r : ℝ, 2 ≤ r → ∀ c C : ℝ, 0 < c → 0 < C →
        ∃ n : ℕ, 1 ≤ n ∧
          C * (∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P) * (n : ℝ) ^ (1 - r) * (1 / 2 : ℝ) ^ (-r) +
            Real.exp (-(c * (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
              ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ 2 ∂P)) <
            P.real {ω | (1 / 2 : ℝ) <
              |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j ω) - ∫ ω', Y 0 ω' ∂P|}) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let Y : ℕ → ℝ → ℝ := fun _ t ↦ t
  have hIdent : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun _ ↦
    IdentDistrib.refl measurable_id.aemeasurable
  have hMean : ∫ t, Y 0 t ∂P = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have hAbs_ae : ∀ᵐ t ∂P, |t| = 1 := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ |t| = 1} ⊆ ({1, -1} : Set ℝ)ᶜ := fun t ht hmem ↦ by
      rcases hmem with rfl | rfl <;> simp at ht
    refine measure_mono_null hsub ?_
    dsimp only [P]
    rw [TauCeti.Probability.rademacherMeasure_eq]
    simp [Measure.dirac_apply']
  have hMom : ∀ r : ℝ, 1 ≤ r → Integrable (fun t ↦ |Y 0 t| ^ r) P ∧
      ∫ t, |Y 0 t - ∫ t', Y 0 t' ∂P| ^ r ∂P = 1 := by
    intro r _
    have hInt : Integrable (fun t : ℝ ↦ |t| ^ r) P := by
      dsimp only [P]
      rw [TauCeti.Probability.rademacherMeasure_eq, ENNReal.smul_def, ENNReal.smul_def]
      exact ((integrable_dirac (by norm_num)).smul_measure ENNReal.coe_ne_top).add_measure
        ((integrable_dirac (by norm_num)).smul_measure ENNReal.coe_ne_top)
    refine ⟨hInt, ?_⟩
    rw [hMean]
    simp only [sub_zero, Y]
    have hae : (fun t : ℝ ↦ |t| ^ r) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hAbs_ae] with t ht; rw [ht, Real.one_rpow]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hVar : ∫ t, |Y 0 t - ∫ t', Y 0 t' ∂P| ^ 2 ∂P = 1 := by
    rw [hMean]
    simp only [sub_zero, Y]
    have hae : (fun t : ℝ ↦ |t| ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hAbs_ae] with t ht; rw [ht, one_pow]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hProb : ∀ n : ℕ, 1 ≤ n →
      P.real {t | (1 / 2 : ℝ) <
        |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, Y j t) - ∫ t', Y 0 t' ∂P|} = 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hMean]
    simp only [sub_zero, Y, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
    have hcompl0 : P ({t : ℝ | (1 / 2 : ℝ) < |t|}ᶜ) = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.1 hAbs_ae)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at ht ⊢
      linarith
    have hmeas : MeasurableSet {t : ℝ | (1 / 2 : ℝ) < |t|} :=
      continuous_abs.measurable measurableSet_Ioi
    have hcr : P.real ({t : ℝ | (1 / 2 : ℝ) < |t|}ᶜ) = 0 := by
      rw [measureReal_def, hcompl0, ENNReal.toReal_zero]
    linarith [probReal_compl_eq_one_sub (μ := P) hmeas]
  refine ⟨ℝ, inferInstance, P, inferInstance, Y, hIdent, measurable_id.aemeasurable,
    hMom, hVar, hProb, ?_, ?_⟩
  · intro r hr C hC
    have hr1_pos : 0 < r - 1 := by linarith
    set n : ℕ := Nat.ceil (((2 : ℝ) ^ r * C) ^ (1 / (r - 1))) + 1
    have hn1 : 1 ≤ n := Nat.le_add_left 1 _
    refine ⟨n, hn1, ?_⟩
    rw [hProb n hn1, (hMom r hr.le).right, mul_one]
    have hn_gt : ((2 : ℝ) ^ r * C) ^ (1 / (r - 1)) < (n : ℝ) := by
      dsimp only [n]; push_cast
      linarith [Nat.le_ceil (((2 : ℝ) ^ r * C) ^ (1 / (r - 1)))]
    have hpow := Real.rpow_lt_rpow (by positivity) hn_gt hr1_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1_pos.ne', Real.rpow_one] at hpow
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hhalf : (1 / 2 : ℝ) ^ (-r) = (2 : ℝ) ^ r := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
    rw [hhalf, show 1 - r = -(r - 1) by ring, Real.rpow_neg hn_pos.le,
      show C * ((n : ℝ) ^ (r - 1))⁻¹ * (2 : ℝ) ^ r =
        ((2 : ℝ) ^ r * C) / (n : ℝ) ^ (r - 1) by ring,
      div_lt_one (Real.rpow_pos_of_pos hn_pos _)]
    exact hpow
  · intro r hr c C hc hC
    set n1 : ℕ := Nat.ceil (((2 : ℝ) ^ (r + 1) * C) ^ (1 / (r - 1))) + 1
    set n2 : ℕ := Nat.ceil (4 * Real.log 2 / c) + 1
    set n : ℕ := max n1 n2
    have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) (le_max_left n1 n2)
    refine ⟨n, hn1, ?_⟩
    rw [hProb n hn1, (hMom r (by linarith)).right, hVar, mul_one]
    have hn_gt1 : ((2 : ℝ) ^ (r + 1) * C) ^ (1 / (r - 1)) < (n : ℝ) := by
      have h1 : ((2 : ℝ) ^ (r + 1) * C) ^ (1 / (r - 1)) < (n1 : ℝ) := by
        dsimp only [n1]; push_cast
        linarith [Nat.le_ceil (((2 : ℝ) ^ (r + 1) * C) ^ (1 / (r - 1)))]
      exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (le_max_left n1 n2))
    have hn_gt2 : 4 * Real.log 2 / c < (n : ℝ) := by
      have h2 : 4 * Real.log 2 / c < (n2 : ℝ) := by
        dsimp only [n2]; push_cast; linarith [Nat.le_ceil (4 * Real.log 2 / c)]
      exact lt_of_lt_of_le h2 (Nat.cast_le.mpr (le_max_right n1 n2))
    linarith [two_rpow_mul_lt_half_of_large hr hC hn_gt1,
      exp_quarter_lt_half_of_large hc hn_gt2]

/-- Private sharpness witness: for every `c > 0`, omitting the polynomial moment term invalidates
the `r ≥ 2` bound on a centered skewed two-point distribution at `n = 1`, `x = 1`. -/
private theorem fukNagaev_without_poly_term_fails {c : ℝ} (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ),
      AEMeasurable Y₀ P ∧ (∫ ω, Y₀ ω ∂P = 0) ∧
      (0 < ∫ ω, |Y₀ ω - ∫ ω', Y₀ ω' ∂P| ^ 2 ∂P) ∧
      (∀ r : ℝ, 2 ≤ r → Integrable (fun ω ↦ |Y₀ ω| ^ r) P) ∧
      Real.exp (-(c * 1 * (1 : ℝ) ^ 2 / ∫ ω, |Y₀ ω - ∫ ω', Y₀ ω' ∂P| ^ 2 ∂P)) <
        P.real {ω | (1 : ℝ) < |Y₀ ω - ∫ ω', Y₀ ω' ∂P|} := by
  set pval : ℝ := min (1 / 2) (c ^ 2 / 256)
  have hp_pos : 0 < pval := lt_min (by norm_num) (by positivity)
  have hp_le_half : pval ≤ 1 / 2 := min_le_left _ _
  have hp_le_c : pval ≤ c ^ 2 / 256 := min_le_right _ _
  have h1mp : 1 / 2 ≤ 1 - pval := by linarith
  have h1mp_pos : 0 < 1 - pval := by linarith
  let p : unitInterval := ⟨pval, hp_pos.le, by linarith⟩
  let b : ℝ := -(2 * pval / (1 - pval))
  let P : Measure ℝ := ProbabilityTheory.bernoulliMeasure (2 : ℝ) b p
  have hMean : ∫ t : ℝ, t ∂P = 0 := by
    dsimp only [P]
    rw [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
    dsimp only [p, b]
    field_simp [h1mp_pos.ne']; ring
  have hVar : ∫ t : ℝ, |t - ∫ t', t' ∂P| ^ 2 ∂P = 4 * pval / (1 - pval) := by
    rw [hMean]
    simp only [sub_zero, sq_abs]
    dsimp only [P]
    rw [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
    dsimp only [p, b]
    field_simp [h1mp_pos.ne']; ring
  have hInt : ∀ r : ℝ, 2 ≤ r → Integrable (fun t : ℝ ↦ |t| ^ r) P := fun r _ ↦
    ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
  have hTail : pval ≤ P.real {t : ℝ | (1 : ℝ) < |t - ∫ t', t' ∂P|} := by
    rw [hMean]
    simp only [sub_zero]
    have hsub : ({(2 : ℝ)} : Set ℝ) ⊆ {t : ℝ | (1 : ℝ) < |t|} := fun t ht ↦ by
      rw [Set.mem_singleton_iff.mp ht]; norm_num
    have h2_ne_b : b ≠ 2 := by
      dsimp only [b]
      have : -(2 * pval / (1 - pval)) < 0 := neg_lt_zero.mpr (by positivity)
      linarith
    have hmeas : P.real ({(2 : ℝ)} : Set ℝ) = pval := by
      dsimp only [P]
      rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton 2) rfl h2_ne_b]
    rw [← hmeas]
    exact measureReal_mono hsub (measure_ne_top P _)
  have hlt : Real.exp (-(c * 1 * (1 : ℝ) ^ 2 / (4 * pval / (1 - pval)))) < pval := by
    set u : ℝ := c * (1 - pval) / (4 * pval)
    have hu_eq : c * 1 * (1 : ℝ) ^ 2 / (4 * pval / (1 - pval)) = u := by
      dsimp only [u]; field_simp [hp_pos.ne', h1mp_pos.ne']
    rw [hu_eq]
    have hu_ge : c / (8 * pval) ≤ u := by
      dsimp only [u]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcp : 0 < c * pval := mul_pos hc hp_pos
      nlinarith
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
    have hexp_gt : u ^ 2 / 2 < Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu_pos.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, div_one, pow_one, zero_add] at h
      linarith
    have h1 : Real.exp (-u) < 2 / u ^ 2 := by
      rw [Real.exp_neg, lt_div_iff₀ (sq_pos_of_pos hu_pos), inv_mul_eq_div,
        div_lt_iff₀ (Real.exp_pos u)]
      linarith
    have h2 : 2 / u ^ 2 ≤ 2 / (c / (8 * pval)) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hu_ge 2)
    have h3 : 2 / (c / (8 * pval)) ^ 2 = pval * (128 * pval / c ^ 2) := by
      field_simp [hc.ne', hp_pos.ne']; ring
    have h4 : pval * (128 * pval / c ^ 2) ≤ pval / 2 := by
      have h128 : 128 * pval / c ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hc)]
        linarith
      nlinarith
    linarith
  refine ⟨ℝ, inferInstance, P, inferInstance, id, measurable_id.aemeasurable, hMean,
    by dsimp only [id_eq]; rw [hVar]; positivity, hInt, ?_⟩
  dsimp only [id_eq]
  rw [hVar]
  exact lt_of_lt_of_le hlt hTail

/-- Private sharpness witness: under the empty-sum convention `bar Y_0 = 0`, dropping `n ≥ 1`
breaks the sample-mean inequality even for deterministic `Y_j ≡ 1`. -/
private theorem empty_sampleMean_fukNagaev_fails :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ),
      iIndepFun Y P ∧ (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧ AEMeasurable (Y 0) P ∧
      (∀ r : ℝ, 1 ≤ r → Integrable (fun ω ↦ |Y 0 ω| ^ r) P ∧
        ∫ ω, |Y 0 ω - ∫ ω', Y 0 ω' ∂P| ^ r ∂P = 0) ∧
      P.real {ω | (1 / 2 : ℝ) <
        |((0 : ℕ) : ℝ)⁻¹ * (∑ j ∈ Finset.range 0, Y j ω) - ∫ ω', Y 0 ω' ∂P|} = 1 := by
  let P : Measure PUnit := Measure.dirac PUnit.unit
  let Y : ℕ → PUnit → ℝ := fun _ _ ↦ 1
  have hInd : iIndepFun Y P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases h : ∀ i ∈ s, (1 : ℝ) ∈ sets i
    · have h1 : (⋂ i ∈ s, Y i ⁻¹' sets i) = Set.univ := by
        ext ⟨⟩; simpa [Y] using h
      have h2 : ∀ i ∈ s, Y i ⁻¹' sets i = Set.univ := fun i hi ↦ by
        ext ⟨⟩; simp [Y, h i hi]
      rw [h1, measure_univ, Finset.prod_congr rfl fun i hi ↦ by rw [h2 i hi, measure_univ],
        Finset.prod_const_one]
    · push Not at h
      obtain ⟨i₀, hi₀, hni₀⟩ := h
      have h1 : (⋂ i ∈ s, Y i ⁻¹' sets i) = ∅ := by
        ext ⟨⟩
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]
        exact ⟨i₀, hi₀, hni₀⟩
      have h2 : Y i₀ ⁻¹' sets i₀ = ∅ := by
        ext ⟨⟩; simp [Y, hni₀]
      rw [h1, measure_empty, eq_comm, Finset.prod_eq_zero hi₀ (by rw [h2, measure_empty])]
  have hIdent : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun _ ↦ IdentDistrib.refl aemeasurable_const
  have hMean : ∫ ω, Y 0 ω ∂P = 1 := by
    simp [Y, P]
  refine ⟨PUnit, inferInstance, P, inferInstance, Y, hInd, hIdent, aemeasurable_const, ?_, ?_⟩
  · intro r hr
    refine ⟨by dsimp only [Y]; exact integrable_const _, ?_⟩
    simp [Y, hMean, Real.zero_rpow (by linarith : r ≠ 0)]
  · rw [hMean]
    simp only [Nat.cast_zero, inv_zero, Finset.range_zero, Finset.sum_empty, mul_zero, zero_sub,
      abs_neg, abs_one]
    have : {ω : PUnit | (1 / 2 : ℝ) < 1} = Set.univ := by ext; norm_num
    rw [this, probReal_univ]

end Witnesses

end PaperLib.ProbabilityTheory
