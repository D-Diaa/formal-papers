/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Gumbel.Moments

import PaperLib.Probability.Distributions.GumbelLogit
import PaperLib.Probability.Distributions.GumbelTruncation

/-!
# Scaled Gumbel-Max LogSumExp Law, Expectations, and Multinomial Logit Probabilities

This module generalizes the standard unit-scale Gumbel-Max identities to arbitrary location `m : ℝ`
and positive scale `s > 0` (equivalently inverse scale `ν = s⁻¹ > 0`), with particular emphasis
on zero-mean Gumbel preference shocks `m = -(s * Real.eulerMascheroniConstant)`.

## Main declarations

- `ProbabilityTheory.hasLaw_sup'_add_gumbelMeasure_of_pos`:
  for independent `gumbelMeasure m s` variables `(ξ z)_{z ∈ J}` with `0 < s`, the shifted
  maximum `J.sup' hJ (fun z ↦ u z + ξ z)` has law
  `gumbelMeasure (m + s * J.logSumExp (fun z ↦ u z / s)) s`.
- `ProbabilityTheory.integral_sup'_add_gumbelMeasure`:
  exact expectation formula `m + s * Real.eulerMascheroniConstant + s * J.logSumExp (u / s)`.
- `ProbabilityTheory.integral_sup'_add_gumbelMeasure_zeroMean`:
  under mean-zero inverse-scale `ν > 0` shocks (`s = ν⁻¹`, `m = -(ν⁻¹ * γ)`),
  `∫ ω, J.sup' hJ (fun z ↦ u z + ξ z ω) ∂P = ν⁻¹ * J.logSumExp (fun z ↦ ν * u z)`.
- `ProbabilityTheory.measure_eq_sup'_add_of_gumbel_of_pos`,
  `ProbabilityTheory.measureReal_eq_sup'_add_of_gumbel_of_pos`,
  `ProbabilityTheory.measureReal_forall_lt_add_of_gumbel_of_pos`:
  scaled multinomial logit choice probabilities `J.softmax (fun z ↦ u z / s) i`.
- `ProbabilityTheory.integral_pi_sup'_add_gumbelMeasure_zeroMean`,
  `ProbabilityTheory.measureReal_pi_eq_sup'_univ_add_of_gumbel_of_pos`:
  product-measure specializations over `Measure.pi`.
- `ProbabilityTheory.integral_pi_fin2_zeroMean_log_two`,
  `ProbabilityTheory.gumbelMeasure_nonpos_scale_eq_zero`:
  non-vacuity and scale-sign sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal ProbabilityTheory BigOperators

namespace ProbabilityTheory

section Helpers

private lemma standardize_gumbel_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hs : 0 < s) (hX : HasLaw X (gumbelMeasure m s) P) :
    HasLaw (fun ω ↦ -(m / s) + s⁻¹ * X ω) (gumbelMeasure 0 1) P := by
  have h := hasLaw_affine_gumbelMeasure (inv_pos.mpr hs) (-(m / s)) hX
  have hm : -(m / s) + s⁻¹ * m = 0 := by
    field_simp [hs.ne']
    ring
  have hs1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
  simpa only [hm, hs1] using h

private lemma iIndepFun_standardize {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℝ} (m s : ℝ) (hindep : iIndepFun ξ P) :
    iIndepFun (fun z ω ↦ -(m / s) + s⁻¹ * ξ z ω) P :=
  hindep.comp (fun _ x ↦ -(m / s) + s⁻¹ * x) fun _ ↦ by fun_prop

private lemma sup'_add_eq_affine_std {ι : Type*} {J : Finset ι} (hJ : J.Nonempty)
    (m s : ℝ) (hs : 0 < s) (u x : ι → ℝ) :
    J.sup' hJ (fun z ↦ u z + x z) =
      m + s * J.sup' hJ (fun z ↦ (-(m / s) + s⁻¹ * x z) + u z / s) := by
  have hpoint : ∀ z : ι, u z + x z = m + s * (-(m / s) + s⁻¹ * x z + u z / s) := fun z ↦ by
    field_simp [hs.ne']
    ring
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hJ _ fun z hz ↦ ?_
    rw [hpoint z]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun w ↦ -(m / s) + s⁻¹ * x w + u w / s) hz) hs.le) m
  · rcases Finset.exists_mem_eq_sup' hJ (fun z ↦ -(m / s) + s⁻¹ * x z + u z / s) with
      ⟨z₀, hz₀, hmax⟩
    rw [hmax, ← hpoint z₀]
    exact Finset.le_sup' (f := fun z ↦ u z + x z) hz₀

private lemma strictMono_affine_gumbel {m s : ℝ} (hs : 0 < s) :
    StrictMono (fun t : ℝ ↦ m + s * t) := fun _ _ hab ↦
  add_lt_add_right (mul_lt_mul_of_pos_left hab hs) m

end Helpers

/-! ### Scaled Gumbel-Max Law and LogSumExp Expectation -/

section GumbelLogSumExp

/-- **Scaled Gumbel-max law.** Let `J` be a nonempty finite set, `0 < s`, `m : ℝ`, `(ξ z)_{z ∈ J}`
mutually independent variables with law `gumbelMeasure m s`, and `u : ι → ℝ` deterministic
shifts. Then `J.sup' hJ (fun z ↦ u z + ξ z)` has law
`gumbelMeasure (m + s * J.logSumExp (fun z ↦ u z / s)) s`. -/
theorem hasLaw_sup'_add_gumbelMeasure_of_pos {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} (hJ : J.Nonempty) {m s : ℝ} (hs : 0 < s) {ξ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ξ P)
    (hlaw : ∀ z ∈ J, HasLaw (ξ z) (gumbelMeasure m s) P) :
    HasLaw (fun ω ↦ J.sup' hJ fun z ↦ u z + ξ z ω)
      (gumbelMeasure (m + s * J.logSumExp fun z ↦ u z / s) s) P := by
  let ζ : ι → Ω → ℝ := fun z ω ↦ -(m / s) + s⁻¹ * ξ z ω
  have hindep_ζ : iIndepFun ζ P := iIndepFun_standardize m s hindep
  have hlaw_ζ : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P := fun z hz ↦
    standardize_gumbel_hasLaw hs (hlaw z hz)
  have hstd : HasLaw (fun ω ↦ J.sup' hJ fun z ↦ ζ z ω + u z / s)
      (gumbelMeasure (J.logSumExp fun z ↦ u z / s) 1) P := by
    simpa only [Finset.logSumExp_def] using
      hasLaw_sup'_add_gumbelMeasure (c := fun z ↦ u z / s) hJ hindep_ζ hlaw_ζ
  have haff := hasLaw_affine_gumbelMeasure hs m hstd
  have hfun : (fun ω ↦ m + s * J.sup' hJ fun z ↦ ζ z ω + u z / s) =
      fun ω ↦ J.sup' hJ fun z ↦ u z + ξ z ω := by
    funext ω
    exact (sup'_add_eq_affine_std hJ m s hs u fun z ↦ ξ z ω).symm
  simpa only [hfun, mul_one] using haff

/-- **Expected maximum of shifted scaled Gumbel variables.** Under the hypotheses of
`hasLaw_sup'_add_gumbelMeasure_of_pos`, the expectation of `J.sup' hJ (fun z ↦ u z + ξ z)` equals
`m + s * Real.eulerMascheroniConstant + s * J.logSumExp (fun z ↦ u z / s)`. -/
theorem integral_sup'_add_gumbelMeasure {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} (hJ : J.Nonempty) {m s : ℝ} (hs : 0 < s) {ξ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ξ P)
    (hlaw : ∀ z ∈ J, HasLaw (ξ z) (gumbelMeasure m s) P) :
    ∫ ω, (J.sup' hJ fun z ↦ u z + ξ z ω) ∂P =
      m + s * Real.eulerMascheroniConstant + s * J.logSumExp (fun z ↦ u z / s) := by
  have hmax := hasLaw_sup'_add_gumbelMeasure_of_pos hJ hs u hindep hlaw
  have hint : ∫ ω, (J.sup' hJ fun z ↦ u z + ξ z ω) ∂P =
      ∫ x, x ∂(P.map fun ω ↦ J.sup' hJ fun z ↦ u z + ξ z ω) :=
    (integral_map hmax.aemeasurable aestronglyMeasurable_id).symm
  rw [hint, hmax.map_eq, integral_id_gumbelMeasure hs]
  ring

/-- **Mean-zero inverse-scale Gumbel-max expectation identity.** If `0 < ν` and `(ξ z)_{z ∈ J}` are
independent mean-zero Gumbel shocks with inverse scale `ν` (location `-(ν⁻¹ * γ)` and scale `ν⁻¹`),
then `∫ ω, J.sup' hJ (fun z ↦ u z + ξ z ω) ∂P = ν⁻¹ * J.logSumExp (fun z ↦ ν * u z)`. -/
theorem integral_sup'_add_gumbelMeasure_zeroMean {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} (hJ : J.Nonempty) {ν : ℝ} (hν : 0 < ν)
    {ξ : ι → Ω → ℝ} (u : ι → ℝ) (hindep : iIndepFun ξ P)
    (hlaw : ∀ z ∈ J,
      HasLaw (ξ z) (gumbelMeasure (-(ν⁻¹ * Real.eulerMascheroniConstant)) ν⁻¹) P) :
    ∫ ω, (J.sup' hJ fun z ↦ u z + ξ z ω) ∂P =
      ν⁻¹ * J.logSumExp (fun z ↦ ν * u z) := by
  rw [integral_sup'_add_gumbelMeasure hJ (inv_pos.mpr hν) u hindep hlaw]
  have hdiv : (fun z ↦ u z / ν⁻¹) = fun z ↦ ν * u z := by
    funext z
    rw [div_inv_eq_mul, mul_comm]
  rw [hdiv]
  ring

/-- Product-measure specialization of `integral_sup'_add_gumbelMeasure_zeroMean` on `ι → ℝ`
for a finite nonempty index type `ι`. -/
theorem integral_pi_sup'_add_gumbelMeasure_zeroMean {ι : Type*} [Fintype ι] [Nonempty ι]
    {ν : ℝ} (hν : 0 < ν) (u : ι → ℝ) :
    ∫ ξ : ι → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun z ↦ u z + ξ z)
        ∂(Measure.pi fun _ : ι ↦ gumbelMeasure (-(ν⁻¹ * Real.eulerMascheroniConstant)) ν⁻¹) =
      ν⁻¹ * Finset.univ.logSumExp (fun z ↦ ν * u z) := by
  let μ := gumbelMeasure (-(ν⁻¹ * Real.eulerMascheroniConstant)) ν⁻¹
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gumbelMeasure (inv_pos.mpr hν) _
  have hindep : iIndepFun (fun z (ξ : ι → ℝ) ↦ ξ z) (Measure.pi fun _ : ι ↦ μ) :=
    iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ z ∈ (Finset.univ : Finset ι),
      HasLaw (fun ξ : ι → ℝ ↦ ξ z) μ (Measure.pi fun _ : ι ↦ μ) := fun z _ ↦
    (measurePreserving_eval (fun _ : ι ↦ μ) z).hasLaw
  exact integral_sup'_add_gumbelMeasure_zeroMean Finset.univ_nonempty hν u hindep hlaw

end GumbelLogSumExp

/-! ### Scaled Multinomial Logit Choice Probabilities -/

section ScaledLogitChoice

/-- **Scaled Gumbel-Max logit choice law (`ℝ≥0∞` form).** For any location `m : ℝ`, positive
scale `0 < s`, finite set `J`, `i ∈ J`, deterministic utilities `u : ι → ℝ`, and independent
`gumbelMeasure m s` shocks `(ξ z)_{z ∈ J}`, the probability that `i` attains the maximum equals
`ENNReal.ofReal (J.softmax (fun z ↦ u z / s) i)`. -/
theorem measure_eq_sup'_add_of_gumbel_of_pos {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {m s : ℝ} (hs : 0 < s) {ξ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ξ P)
    (hlaw : ∀ z ∈ J, HasLaw (ξ z) (gumbelMeasure m s) P) :
    P {ω | u i + ξ i ω = J.sup' ⟨i, hi⟩ fun z ↦ u z + ξ z ω} =
      ENNReal.ofReal (J.softmax (fun z ↦ u z / s) i) := by
  let ζ : ι → Ω → ℝ := fun z ω ↦ -(m / s) + s⁻¹ * ξ z ω
  have hindep_ζ : iIndepFun ζ P := iIndepFun_standardize m s hindep
  have hlaw_ζ : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P := fun z hz ↦
    standardize_gumbel_hasLaw hs (hlaw z hz)
  have hset : {ω | u i + ξ i ω = J.sup' ⟨i, hi⟩ fun z ↦ u z + ξ z ω} =
      {ω | ζ i ω + u i / s = J.sup' ⟨i, hi⟩ fun z ↦ ζ z ω + u z / s} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [sup'_add_eq_affine_std ⟨i, hi⟩ m s hs u fun z ↦ ξ z ω]
    have hxi : u i + ξ i ω = m + s * (ζ i ω + u i / s) := by
      dsimp [ζ]
      field_simp [hs.ne']
      ring
    rw [hxi]
    exact (strictMono_affine_gumbel hs).injective.eq_iff
  rw [hset]
  exact measure_eq_sup'_add_of_gumbel hi (fun z ↦ u z / s) hindep_ζ hlaw_ζ

/-- **Scaled Gumbel-Max logit choice law (`ℝ` form).** -/
theorem measureReal_eq_sup'_add_of_gumbel_of_pos {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {i : ι} (hi : i ∈ J) {m s : ℝ} (hs : 0 < s)
    {ξ : ι → Ω → ℝ} (u : ι → ℝ) (hindep : iIndepFun ξ P)
    (hlaw : ∀ z ∈ J, HasLaw (ξ z) (gumbelMeasure m s) P) :
    P.real {ω | u i + ξ i ω = J.sup' ⟨i, hi⟩ fun z ↦ u z + ξ z ω} =
      J.softmax (fun z ↦ u z / s) i := by
  rw [measureReal_def, measure_eq_sup'_add_of_gumbel_of_pos hi hs u hindep hlaw,
    ENNReal.toReal_ofReal (J.softmax_nonneg _ i)]

/-- **Strict scaled Gumbel-Max logit choice law (`ℝ` form).** -/
theorem measureReal_forall_lt_add_of_gumbel_of_pos {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {i : ι} (hi : i ∈ J) {m s : ℝ} (hs : 0 < s)
    {ξ : ι → Ω → ℝ} (u : ι → ℝ) (hindep : iIndepFun ξ P)
    (hlaw : ∀ z ∈ J, HasLaw (ξ z) (gumbelMeasure m s) P) :
    P.real {ω | ∀ j ∈ J, j ≠ i → u j + ξ j ω < u i + ξ i ω} =
      J.softmax (fun z ↦ u z / s) i := by
  let ζ : ι → Ω → ℝ := fun z ω ↦ -(m / s) + s⁻¹ * ξ z ω
  have hindep_ζ : iIndepFun ζ P := iIndepFun_standardize m s hindep
  have hlaw_ζ : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P := fun z hz ↦
    standardize_gumbel_hasLaw hs (hlaw z hz)
  have hset : {ω | ∀ j ∈ J, j ≠ i → u j + ξ j ω < u i + ξ i ω} =
      {ω | ∀ j ∈ J, j ≠ i → ζ j ω + u j / s < ζ i ω + u i / s} := by
    ext ω
    simp only [mem_ofPred_eq]
    refine forall₂_congr fun j _ ↦ imp_congr_right fun _ ↦ ?_
    have hj : u j + ξ j ω = m + s * (ζ j ω + u j / s) := by
      dsimp [ζ]
      field_simp [hs.ne']
      ring
    have hi_eq : u i + ξ i ω = m + s * (ζ i ω + u i / s) := by
      dsimp [ζ]
      field_simp [hs.ne']
      ring
    rw [hj, hi_eq]
    exact (strictMono_affine_gumbel hs).lt_iff_lt
  rw [hset]
  exact measureReal_forall_lt_add_of_gumbel hi (fun z ↦ u z / s) hindep_ζ hlaw_ζ

/-- Product-measure specialization of the scaled Gumbel-Max logit choice law on `ι → ℝ`. -/
theorem measureReal_pi_eq_sup'_univ_add_of_gumbel_of_pos {ι : Type*} [Fintype ι] (i : ι)
    {m s : ℝ} (hs : 0 < s) (u : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gumbelMeasure m s).real
        {ξ | u i + ξ i = Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun z ↦ u z + ξ z} =
      Finset.univ.softmax (fun z ↦ u z / s) i := by
  let μ := gumbelMeasure m s
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gumbelMeasure hs m
  have hindep : iIndepFun (fun z (ξ : ι → ℝ) ↦ ξ z) (Measure.pi fun _ : ι ↦ μ) :=
    iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ z ∈ (Finset.univ : Finset ι),
      HasLaw (fun ξ : ι → ℝ ↦ ξ z) μ (Measure.pi fun _ : ι ↦ μ) := fun z _ ↦
    (measurePreserving_eval (fun _ : ι ↦ μ) z).hasLaw
  exact measureReal_eq_sup'_add_of_gumbel_of_pos (Finset.mem_univ i) hs u hindep hlaw

end ScaledLogitChoice

/-! ### Non-Vacuity and Scale-Sign Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: for two options with utilities `(0, Real.log 2)` and independent
mean-zero unit-inverse-scale Gumbel shocks, the expected maximum equals `Real.log 3`. -/
theorem integral_pi_fin2_zeroMean_log_two :
    ∫ ξ : Fin 2 → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun z ↦ (![0, Real.log 2] : Fin 2 → ℝ) z + ξ z)
        ∂(Measure.pi fun _ : Fin 2 ↦
          gumbelMeasure (-(1⁻¹ * Real.eulerMascheroniConstant)) 1⁻¹) =
      Real.log 3 := by
  rw [integral_pi_sup'_add_gumbelMeasure_zeroMean one_pos (![0, Real.log 2] : Fin 2 → ℝ),
    inv_one, one_mul, Finset.logSumExp_def]
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero,
    Real.exp_log two_pos]
  norm_num

/-- Sharpness witness: when the scale parameter satisfies `s ≤ 0`, `gumbelMeasure m s` degenerates
to the zero measure rather than a probability law, so positive scale `0 < s` is essential. -/
theorem gumbelMeasure_nonpos_scale_eq_zero {m s : ℝ} (hs : s ≤ 0) :
    gumbelMeasure m s = 0 ∧ ¬ IsProbabilityMeasure (gumbelMeasure m s) := by
  refine ⟨gumbelMeasure_of_nonpos hs m, fun hprob ↦ ?_⟩
  have h0 : gumbelMeasure m s Set.univ = 0 := by simp [gumbelMeasure_of_nonpos hs m]
  have h1 : gumbelMeasure m s Set.univ = 1 := hprob.measure_univ
  exact zero_ne_one (h0.symm.trans h1)

end Witnesses

end ProbabilityTheory
