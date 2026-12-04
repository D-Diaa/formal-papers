/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonMaximal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Boundedness and Endpoint Sharpness of the Calderón Maximal Operator

This module develops Bochner-integral and `Lp`-norm strong-type `(p, p)` APIs (`1 < p < ∞`),
explicit one-dimensional sphere-measure computations, positivity of the `L²(ℝ)` integral on the
unit-ball indicator, and a `p = 1` sharpness counterexample for
`PaperLib.MeasureTheory.calderonMaximalReal`.

## Main results

* `PaperLib.MeasureTheory.calderonMaximalReal_rpow_integrable`: `calderonMaximalReal μ p h ^ p`
  is `μ`-integrable for `1 < p` and `h ∈ Lᵖ(μ)`.
* `PaperLib.MeasureTheory.calderonMaximalReal_rpow_integral_le`: real Bochner-integral
  strong-type `(p, p)` bound
  `∫ x, calderonMaximalReal μ p h x ^ p ∂μ ≤ C(μ, p) * ∫ x, ‖h x‖ ^ p ∂μ`.
* `PaperLib.MeasureTheory.memLp_toLp_norm_calderonMaximalReal_le`: `Lp`-norm strong-type `(p, p)`
  bound for `calderonMaximalReal μ p h`.
* `PaperLib.MeasureTheory.eLpNorm_calderonMaximalReal_sub_le`,
  `PaperLib.MeasureTheory.tendsto_eLpNorm_calderonMaximalReal_of_tendsto`,
  `PaperLib.MeasureTheory.tendsto_calderonMaximalReal_Lp_of_tendsto`,
  `PaperLib.MeasureTheory.tendsto_calderonMaximalReal_Lp_of_tendsto_Lp`: `eLpNorm`-Lipschitz
  estimate and `eLpNorm`/`Lp`-norm convergence of `calderonMaximalReal μ p (h i)` from
  `eLpNorm` or `Lp` convergence.
* `PaperLib.MeasureTheory.toSphere_real_apply_univ_real`,
  `PaperLib.MeasureTheory.toSphere_real_singleton_neg_one`,
  `PaperLib.MeasureTheory.toSphere_real_singleton_one`: exact `(volume : Measure ℝ).toSphere`
  evaluations on `ℝ`.
* `PaperLib.MeasureTheory.memLp_indicator_ball_real`,
  `PaperLib.MeasureTheory.memLp_calderonMaximalReal_two_indicator_ball`,
  `PaperLib.MeasureTheory.integral_calderonMaximalReal_two_indicator_ball_pos`: `L²(ℝ)`
  membership and strict positivity for `calderonMaximalReal volume 2` on the unit-ball indicator.
* `PaperLib.MeasureTheory.dirMaximal_indicator_ball_neg_one_ge`,
  `PaperLib.MeasureTheory.not_memLp_calderonMaximalReal_one_indicator_ball`: counterexample
  showing failure of strong-type `(1, 1)` boundedness on `ℝ`.

## References

* D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Grundlehren der
  mathematischen Wissenschaften 314, Springer, 1996, doi:10.1007/978-3-662-03282-4.
* M. Christ, *Weak type `(1, 1)` bounds for rough operators*, Ann. of Math. (2) 128 (1988),
  no. 1, 19–42, doi:10.2307/1971461.
* R. A. DeVore and R. C. Sharpley, *Maximal functions measuring smoothness*, Mem. Amer. Math.
  Soc. 47 (1984), no. 293, doi:10.1090/memo/0293.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 250, Springer,
  2014, doi:10.1007/978-1-4939-1230-8.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series 30, Princeton University Press, 1971, doi:10.1515/9781400883882.

## Tags

Calderón maximal operator, directional maximal function, harmonic analysis, Lp boundedness
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Bochner-integral and `Lp`-norm strong-type `(p, p)` bounds (`1 < p < ∞`) -/

section RealIntegralAndLp

/-- For `1 < p` and `h ∈ Lᵖ(μ)`, the `p`-th power of `calderonMaximalReal μ p h` is
`μ`-integrable. -/
theorem calderonMaximalReal_rpow_integrable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ} (hp : 1 < p) {h : E → F} (hh : MemLp h (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ calderonMaximalReal μ p h x ^ p) μ := by
  have hm : MemLp (calderonMaximalReal μ p h) (ENNReal.ofReal p) μ :=
    memLp_calderonMaximalReal μ hp hh
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hint := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hint
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (calderonMaximalReal_nonneg μ p h x)]

/-- Strong-type `(p, p)` real Bochner-integral bound for `calderonMaximalReal` (`1 < p < ∞`). -/
theorem calderonMaximalReal_rpow_integral_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ} (hp : 1 < p) {h : E → F} (hh : MemLp h (ENNReal.ofReal p) μ) :
    ∫ x, calderonMaximalReal μ p h x ^ p ∂μ ≤
      μ.toSphere.real univ * (4 * p * 4 ^ p / (p - 1)) * ∫ x, ‖h x‖ ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let c : ℝ := 4 * p * 4 ^ p / (p - 1)
  have hc_nn : 0 ≤ c := div_nonneg (by positivity) (sub_pos.mpr hp).le
  have hLHS_int : Integrable (fun x ↦ calderonMaximalReal μ p h x ^ p) μ :=
    calderonMaximalReal_rpow_integrable μ hp hh
  have hRHS_int : Integrable (fun x ↦ ‖h x‖ ^ p) μ := by
    have hm_norm : AEStronglyMeasurable (fun x ↦ ‖h x‖) μ := hh.aestronglyMeasurable.norm
    have hn : MemLp (fun x ↦ ‖h x‖) (ENNReal.ofReal p) μ := by
      rw [memLp_iff]
      exact (eLpNorm_mono_eNorm hm_norm fun x ↦ by simp).trans_lt hh.eLpNorm_lt_top
    have hint := hn.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hint
    exact hint.congr (.of_forall fun x ↦ by simp only [Real.norm_of_nonneg (norm_nonneg _)])
  have hLHS_nn : 0 ≤ᵐ[μ] fun x ↦ calderonMaximalReal μ p h x ^ p :=
    .of_forall fun x ↦ Real.rpow_nonneg (calderonMaximalReal_nonneg μ p h x) _
  have hRHS_nn : 0 ≤ᵐ[μ] fun x ↦ ‖h x‖ ^ p :=
    .of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hLHS_eq : ENNReal.ofReal (∫ x, calderonMaximalReal μ p h x ^ p ∂μ) ≤
      ∫⁻ x, calderonMaximal μ p h x ^ p ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hLHS_int hLHS_nn]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (calderonMaximalReal_nonneg μ p h x) hp0.le,
      calderonMaximalReal_def]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le
  have hRHS_eq : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖h x‖ ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRHS_int hRHS_nn]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hSph_eq : μ.toSphere univ = ENNReal.ofReal (μ.toSphere.real univ) :=
    (ENNReal.ofReal_toReal (measure_lt_top μ.toSphere univ).ne).symm
  have hC_eq : μ.toSphere univ * ENNReal.ofReal c = ENNReal.ofReal (μ.toSphere.real univ * c) := by
    rw [hSph_eq, ← ENNReal.ofReal_mul measureReal_nonneg]
  have hmain : ENNReal.ofReal (∫ x, calderonMaximalReal μ p h x ^ p ∂μ) ≤
      ENNReal.ofReal (μ.toSphere.real univ * c * ∫ x, ‖h x‖ ^ p ∂μ) := by
    calc ENNReal.ofReal (∫ x, calderonMaximalReal μ p h x ^ p ∂μ)
        ≤ ∫⁻ x, calderonMaximal μ p h x ^ p ∂μ := hLHS_eq
      _ ≤ μ.toSphere univ * ENNReal.ofReal c * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ :=
          lintegral_rpow_calderonMaximal_le μ hh.aestronglyMeasurable.eNorm hp
      _ = ENNReal.ofReal (μ.toSphere.real univ * c) * ENNReal.ofReal (∫ x, ‖h x‖ ^ p ∂μ) := by
          rw [hC_eq, hRHS_eq]
      _ = ENNReal.ofReal (μ.toSphere.real univ * c * ∫ x, ‖h x‖ ^ p ∂μ) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg measureReal_nonneg hc_nn)]
  have hRHS_real_nn : 0 ≤ μ.toSphere.real univ * c * ∫ x, ‖h x‖ ^ p ∂μ :=
    mul_nonneg (mul_nonneg measureReal_nonneg hc_nn) (integral_nonneg_of_ae hRHS_nn)
  exact (ENNReal.ofReal_le_ofReal_iff hRHS_real_nn).mp hmain

/-- Strong-type `(p, p)` `Lp`-norm bound for `calderonMaximalReal` (`1 < p < ∞`). -/
theorem memLp_toLp_norm_calderonMaximalReal_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ} (hp : 1 < p) {h : E → F} (hh : MemLp h (ENNReal.ofReal p) μ) :
    ‖(memLp_calderonMaximalReal μ hp hh).toLp (calderonMaximalReal μ p h)‖ ≤
      (μ.toSphere.real univ * (4 * p * 4 ^ p / (p - 1))) ^ (1 / p) * ‖hh.toLp h‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let c : ℝ := 4 * p * 4 ^ p / (p - 1)
  have hc_nn : 0 ≤ c := div_nonneg (by positivity) (sub_pos.mpr hp).le
  let C : ℝ≥0∞ := (μ.toSphere univ * ENNReal.ofReal c) ^ (1 / p)
  have hC_ne_top : C ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le
      (ENNReal.mul_ne_top (measure_lt_top μ.toSphere univ).ne ENNReal.ofReal_ne_top)).ne
  have hC_toReal : C.toReal = (μ.toSphere.real univ * c) ^ (1 / p) := by
    dsimp [C]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn, Measure.real_def]
  rw [Lp.norm_toLp, Lp.norm_toLp]
  have hle := eLpNorm_calderonMaximalReal_le μ hh.aestronglyMeasurable.eNorm hp
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top hC_ne_top hh.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, hC_toReal] at hm

/-- `eLpNorm`-Lipschitz continuity of `calderonMaximalReal` for `1 < p < ∞`. -/
theorem eLpNorm_calderonMaximalReal_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ} (hp : 1 < p) {h₁ h₂ : E → F} (hh₁ : MemLp h₁ (ENNReal.ofReal p) μ)
    (hh₂ : MemLp h₂ (ENNReal.ofReal p) μ) :
    eLpNorm (calderonMaximalReal μ p h₁ - calderonMaximalReal μ p h₂)
        (ENNReal.ofReal p) μ ≤
      (μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1))) ^ (1 / p) *
        eLpNorm (h₁ - h₂) (ENNReal.ofReal p) μ := by
  have hm₁ : Measurable (calderonMaximalReal μ p h₁) :=
    measurable_calderonMaximalReal_of_aemeasurable μ p hh₁.aestronglyMeasurable.eNorm
  have hm₂ : Measurable (calderonMaximalReal μ p h₂) :=
    measurable_calderonMaximalReal_of_aemeasurable μ p hh₂.aestronglyMeasurable.eNorm
  have hdiff_meas : AEStronglyMeasurable
      (calderonMaximalReal μ p h₁ - calderonMaximalReal μ p h₂) μ :=
    (hm₁.sub hm₂).aestronglyMeasurable
  have hae : ∀ᵐ x ∂μ,
      ‖(calderonMaximalReal μ p h₁ - calderonMaximalReal μ p h₂) x‖ₑ ≤
        ‖calderonMaximalReal μ p (h₁ - h₂) x‖ₑ := by
    filter_upwards [PaperLib.MeasureTheory.MemLp.ae_calderonMaximal_lt_top hp hh₁,
      PaperLib.MeasureTheory.MemLp.ae_calderonMaximal_lt_top hp hh₂]
      with x hx₁ hx₂
    have hbound := abs_calderonMaximalReal_sub_le μ hp.le
      hh₁.aestronglyMeasurable.eNorm hh₂.aestronglyMeasurable.eNorm hx₁.ne hx₂.ne
    simpa only [Pi.sub_apply, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_of_nonneg (calderonMaximalReal_nonneg μ p _ x)] using
      ENNReal.ofReal_le_ofReal hbound
  have hmono : eLpNorm (calderonMaximalReal μ p h₁ - calderonMaximalReal μ p h₂)
      (ENNReal.ofReal p) μ ≤
      eLpNorm (calderonMaximalReal μ p (h₁ - h₂)) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_eNorm_ae hdiff_meas hae
  have hh_sub : AEMeasurable (fun y ↦ ‖(h₁ - h₂) y‖ₑ) μ :=
    (hh₁.aestronglyMeasurable.sub hh₂.aestronglyMeasurable).eNorm
  exact hmono.trans (eLpNorm_calderonMaximalReal_le μ hh_sub hp)

/-- Convergence of `eLpNorm (calderonMaximalReal μ p (h i) - calderonMaximalReal μ p h₀)` to `0`
when `eLpNorm (h i - h₀) (ENNReal.ofReal p) μ → 0` (`1 < p < ∞`). -/
theorem tendsto_eLpNorm_calderonMaximalReal_of_tendsto {E F ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ} (hp : 1 < p) {fi : Filter ι} {h : ι → E → F} {h₀ : E → F}
    (hh : ∀ i, MemLp (h i) (ENNReal.ofReal p) μ) (hh₀ : MemLp h₀ (ENNReal.ofReal p) μ)
    (htend : Tendsto (fun i ↦ eLpNorm (h i - h₀) (ENNReal.ofReal p) μ) fi (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (calderonMaximalReal μ p (h i) - calderonMaximalReal μ p h₀)
        (ENNReal.ofReal p) μ) fi (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let C : ℝ≥0∞ := (μ.toSphere univ * ENNReal.ofReal (4 * p * 4 ^ p / (p - 1))) ^ (1 / p)
  have hC_ne_top : C ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le
      (ENNReal.mul_ne_top (measure_lt_top μ.toSphere univ).ne ENNReal.ofReal_ne_top)).ne
  have hmul : Tendsto (fun i ↦ C * eLpNorm (h i - h₀) (ENNReal.ofReal p) μ) fi (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htend (Or.inr hC_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ zero_le) (fun i ↦ eLpNorm_calderonMaximalReal_sub_le μ hp (hh i) hh₀)

/-- Convergence in `Lp ℝ (ENNReal.ofReal p) μ` of `calderonMaximalReal μ p (h i)` when
`eLpNorm (h i - h₀) (ENNReal.ofReal p) μ → 0` (`1 < p < ∞`). -/
theorem tendsto_calderonMaximalReal_Lp_of_tendsto {E F ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) {fi : Filter ι}
    {h : ι → E → F} {h₀ : E → F}
    (hh : ∀ i, MemLp (h i) (ENNReal.ofReal p) μ) (hh₀ : MemLp h₀ (ENNReal.ofReal p) μ)
    (htend : Tendsto (fun i ↦ eLpNorm (h i - h₀) (ENNReal.ofReal p) μ) fi (𝓝 0)) :
    Tendsto (fun i ↦ (memLp_calderonMaximalReal μ hp (hh i)).toLp
        (calderonMaximalReal μ p (h i))) fi
      (𝓝 ((memLp_calderonMaximalReal μ hp hh₀).toLp (calderonMaximalReal μ p h₀))) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  exact tendsto_eLpNorm_calderonMaximalReal_of_tendsto μ hp hh hh₀ htend

/-- Convergence in `Lp ℝ (ENNReal.ofReal p) μ` of `calderonMaximalReal μ p (h i)` when
`h i → h₀` in `Lp F (ENNReal.ofReal p) μ` (`1 < p < ∞`). -/
theorem tendsto_calderonMaximalReal_Lp_of_tendsto_Lp {E F ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) {fi : Filter ι}
    {h : ι → Lp F (ENNReal.ofReal p) μ} {h₀ : Lp F (ENNReal.ofReal p) μ}
    (htend : Tendsto h fi (𝓝 h₀)) :
    Tendsto (fun i ↦ (memLp_calderonMaximalReal μ hp (Lp.memLp (h i))).toLp
        (calderonMaximalReal μ p (h i))) fi
      (𝓝 ((memLp_calderonMaximalReal μ hp (Lp.memLp h₀)).toLp
        (calderonMaximalReal μ p h₀))) :=
  tendsto_calderonMaximalReal_Lp_of_tendsto μ hp (fun i ↦ Lp.memLp (h i)) (Lp.memLp h₀)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' h h₀).mp htend)

end RealIntegralAndLp

/-! ### 2. One-dimensional sphere measure and unit-ball indicator bounds -/

section OneDimExamples

private lemma Ioo_smul_singleton_neg_one :
    Ioo (0 : ℝ) 1 • {(-1 : ℝ)} = Ioo (-1 : ℝ) 0 := by
  ext x
  rw [Set.mem_smul]
  simp only [mem_Ioo, mem_singleton_iff, smul_eq_mul]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, b, rfl, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx0⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, -1, rfl, by ring⟩

private lemma Ioo_smul_singleton_one :
    Ioo (0 : ℝ) 1 • {(1 : ℝ)} = Ioo (0 : ℝ) 1 := by
  ext x
  rw [Set.mem_smul]
  simp [mem_Ioo]

/-- The canonical one-dimensional sphere measure `(volume : Measure ℝ).toSphere` has total mass
`2`. -/
theorem toSphere_real_apply_univ_real :
    (volume : Measure ℝ).toSphere univ = 2 := by
  rw [Measure.toSphere_apply_univ, Module.finrank_self, Nat.cast_one, one_mul,
    Real.volume_ball]
  norm_num

/-- On `ℝ`, the singleton `{⟨-1, _⟩}` in the unit sphere has `(volume : Measure ℝ).toSphere`
measure `1`. -/
theorem toSphere_real_singleton_neg_one :
    (volume : Measure ℝ).toSphere {⟨(-1 : ℝ), by simp⟩} = 1 := by
  let u : sphere (0 : ℝ) 1 := ⟨(-1 : ℝ), by simp⟩
  rw [Measure.toSphere_apply' _ (measurableSet_singleton u), Module.finrank_self, Nat.cast_one,
    one_mul, image_singleton, Ioo_smul_singleton_neg_one, Real.volume_Ioo]
  norm_num

/-- On `ℝ`, the singleton `{⟨1, _⟩}` in the unit sphere has `(volume : Measure ℝ).toSphere`
measure `1`. -/
theorem toSphere_real_singleton_one :
    (volume : Measure ℝ).toSphere {⟨(1 : ℝ), by simp⟩} = 1 := by
  let u : sphere (0 : ℝ) 1 := ⟨(1 : ℝ), by simp⟩
  rw [Measure.toSphere_apply' _ (measurableSet_singleton u), Module.finrank_self, Nat.cast_one,
    one_mul, image_singleton, Ioo_smul_singleton_one, Real.volume_Ioo]
  norm_num

/-- The indicator of the open unit ball `ball (0 : ℝ) 1` belongs to `Lᵖ(ℝ)` for every `0 < p`. -/
theorem memLp_indicator_ball_real {p : ℝ} (hp : 0 < p) :
    MemLp (indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)) (ENNReal.ofReal p) volume := by
  let h : ℝ → ℝ := indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)
  have hm : AEStronglyMeasurable h volume :=
    (measurable_one.indicator measurableSet_ball).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
  have hint : ∫⁻ x, ‖h x‖ₑ ^ p ∂volume = 2 := by
    have heq : (fun x ↦ ‖h x‖ₑ ^ p) = (ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ ball (0 : ℝ) 1
      · simp [h, hx]
      · simp [h, hx, ENNReal.zero_rpow_of_pos hp]
    rw [heq, lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul,
      Real.volume_ball]
    norm_num
  rw [hint]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le (by norm_num)

/-- `calderonMaximalReal volume 2` applied to the unit-ball indicator belongs to `L²(ℝ)`. -/
theorem memLp_calderonMaximalReal_two_indicator_ball :
    MemLp (calderonMaximalReal volume 2 (indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)))
      (ENNReal.ofReal 2) volume :=
  memLp_calderonMaximalReal volume one_lt_two (memLp_indicator_ball_real two_pos)

private lemma calderonMaximal_indicator_ball_le_two {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    calderonMaximal volume p (indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)) x ≤ 2 ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle : ∀ᵐ y ∂(volume : Measure ℝ),
      ‖indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ) y‖ₑ ≤ ‖(1 : ℝ)‖ₑ :=
    .of_forall fun y ↦ by
      by_cases hy : y ∈ ball (0 : ℝ) 1 <;> simp [hy]
  calc calderonMaximal volume p (indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)) x
      ≤ calderonMaximal volume p (fun _ : ℝ ↦ (1 : ℝ)) x :=
        calderonMaximal_mono_ae volume hp0.le hle x
    _ = (volume : Measure ℝ).toSphere univ ^ (1 / p) * ‖(1 : ℝ)‖ₑ :=
        calderonMaximal_const volume hp0 (1 : ℝ) x
    _ = 2 ^ (1 / p) := by
        rw [toSphere_real_apply_univ_real]
        simp

/-- `calderonMaximalReal volume 2` of the unit-ball indicator has strictly positive `L²(ℝ)`
integral. -/
theorem integral_calderonMaximalReal_two_indicator_ball_pos :
    0 < ∫ x, calderonMaximalReal volume 2
      (indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)) x ^ 2 ∂volume := by
  let h : ℝ → ℝ := indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)
  have hint : Integrable (fun x ↦ calderonMaximalReal volume 2 h x ^ 2) volume := by
    simpa only [Real.rpow_two] using
      calderonMaximalReal_rpow_integrable volume one_lt_two (memLp_indicator_ball_real two_pos)
  have hdir (x : ℝ) (hx : x ∈ ball (0 : ℝ) 1) (ν : sphere (0 : ℝ) 1) :
      1 ≤ dirMaximal h x ν := by
    have hball : -1 < x ∧ x < 1 := by simpa [mem_ball, Real.dist_eq, abs_lt] using hx
    have hnorm : |(ν : ℝ)| = 1 := by
      rw [← Real.norm_eq_abs]
      exact norm_eq_of_mem_sphere ν
    have hray_ge {t : ℝ} (ht : 0 < t)
        (hsub : ∀ s ∈ Ioo (0 : ℝ) t, x + s * (ν : ℝ) ∈ ball (0 : ℝ) 1) :
        1 ≤ dirMaximal h x ν := by
      have heq : ∫⁻ s in Ioo 0 t, ‖h (x + s • (ν : ℝ))‖ₑ ∂volume = ENNReal.ofReal t := by
        calc ∫⁻ s in Ioo 0 t, ‖h (x + s • (ν : ℝ))‖ₑ ∂volume
            = ∫⁻ _ in Ioo 0 t, (1 : ℝ≥0∞) ∂volume :=
              setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
                simp [h, smul_eq_mul, hsub s hs]
          _ = ENNReal.ofReal t := by rw [setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]
      have havg := rayAverage_le_dirMaximal h x (ν : ℝ) ht
      rwa [heq, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]
        at havg
    rcases abs_eq zero_le_one |>.mp hnorm with hν | hν
    · refine hray_ge (sub_pos.mpr hball.2) fun s hs ↦ ?_
      rw [hν, mul_one, mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · refine hray_ge (t := 1 + x) (by linarith [hball.1]) fun s hs ↦ ?_
      rw [hν, mul_neg_one, mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hlow (x : ℝ) (hx : x ∈ ball (0 : ℝ) 1) :
      1 ≤ calderonMaximalReal volume 2 h x ^ 2 := by
    have hge : 1 ≤ calderonMaximal volume 2 h x := by
      rw [calderonMaximal_def]
      have hint_ge : (1 : ℝ≥0∞) ≤
          ∫⁻ ν : sphere (0 : ℝ) 1, dirMaximal h x ν ^ (2 : ℝ) ∂(volume : Measure ℝ).toSphere := by
        calc (1 : ℝ≥0∞)
            ≤ 2 := by norm_num
          _ = ∫⁻ _ : sphere (0 : ℝ) 1, (1 : ℝ≥0∞) ∂(volume : Measure ℝ).toSphere := by
              rw [lintegral_const, toSphere_real_apply_univ_real, one_mul]
          _ ≤ ∫⁻ ν : sphere (0 : ℝ) 1, dirMaximal h x ν ^ (2 : ℝ)
                ∂(volume : Measure ℝ).toSphere :=
              lintegral_mono fun ν ↦ by simpa using ENNReal.rpow_le_rpow (hdir x hx ν) zero_le_two
      simpa using ENNReal.rpow_le_rpow hint_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlt_top : calderonMaximal volume 2 h x < ∞ :=
      (calderonMaximal_indicator_ball_le_two one_le_two x).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by norm_num))
    have hreal_ge : 1 ≤ calderonMaximalReal volume 2 h x := by
      rw [calderonMaximalReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hlt_top.ne hge
    nlinarith
  have hball_le : (2 : ℝ) ≤
      ∫ x in ball (0 : ℝ) 1, calderonMaximalReal volume 2 h x ^ 2 ∂volume := by
    have hconst : (2 : ℝ) = ∫ _ in ball (0 : ℝ) 1, (1 : ℝ) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_ball]
      norm_num
    refine hconst.trans_le ?_
    exact setIntegral_mono_on (integrableOn_const (by rw [Real.volume_ball]; norm_num))
      hint.integrableOn measurableSet_ball hlow
  have hle_total : ∫ x in ball (0 : ℝ) 1, calderonMaximalReal volume 2 h x ^ 2 ∂volume ≤
      ∫ x, calderonMaximalReal volume 2 h x ^ 2 ∂volume :=
    setIntegral_le_integral hint (.of_forall fun x ↦ sq_nonneg _)
  linarith

end OneDimExamples

/-! ### 3. `p = 1` endpoint sharpness counterexample -/

section EndpointSharpness

/-- On `1 < x`, the directional maximal function of `indicator (ball (0 : ℝ) 1) 1` along `-1`
is bounded below by `ENNReal.ofReal (2 / (x + 1))`. -/
theorem dirMaximal_indicator_ball_neg_one_ge {x : ℝ} (hx : 1 < x) :
    ENNReal.ofReal (2 / (x + 1)) ≤
      dirMaximal (indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)) x (-1) := by
  let h : ℝ → ℝ := indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)
  have ht : 0 < x + 1 := by linarith
  have hsub : Ioo (x - 1) (x + 1) ⊆ Ioo 0 (x + 1) :=
    Ioo_subset_Ioo_left (sub_nonneg.mpr hx.le)
  have hmem : ∀ s ∈ Ioo (x - 1) (x + 1), x + -s ∈ ball (0 : ℝ) 1 := by
    intro s hs
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hint_ge : (2 : ℝ≥0∞) ≤ ∫⁻ s in Ioo 0 (x + 1), ‖h (x + s • (-1 : ℝ))‖ₑ ∂volume := by
    calc (2 : ℝ≥0∞)
        = ENNReal.ofReal ((x + 1) - (x - 1)) := by norm_num
      _ = ∫⁻ _ in Ioo (x - 1) (x + 1), (1 : ℝ≥0∞) ∂volume := by
          rw [setLIntegral_const, one_mul, Real.volume_Ioo]
      _ = ∫⁻ s in Ioo (x - 1) (x + 1), ‖h (x + s • (-1 : ℝ))‖ₑ ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            simp [h, smul_eq_mul, hmem s hs]
      _ ≤ ∫⁻ s in Ioo 0 (x + 1), ‖h (x + s • (-1 : ℝ))‖ₑ ∂volume :=
          lintegral_mono_set hsub
  have havg := rayAverage_le_dirMaximal h x (-1) ht
  calc ENNReal.ofReal (2 / (x + 1))
      = ENNReal.ofReal 2 / ENNReal.ofReal (x + 1) := ENNReal.ofReal_div_of_pos ht
    _ = (ENNReal.ofReal (x + 1))⁻¹ * 2 := by
        rw [div_eq_mul_inv, mul_comm]; norm_num
    _ ≤ (ENNReal.ofReal (x + 1))⁻¹ *
          ∫⁻ s in Ioo 0 (x + 1), ‖h (x + s • (-1 : ℝ))‖ₑ ∂volume := by gcongr
    _ ≤ dirMaximal h x (-1) := havg

/-- Endpoint sharpness at `p = 1`: although `h := indicator (ball (0 : ℝ) 1) 1 ∈ L¹(ℝ)`,
`calderonMaximalReal volume 1 h ∉ L¹(ℝ)`. -/
theorem not_memLp_calderonMaximalReal_one_indicator_ball :
    ¬ MemLp (calderonMaximalReal volume 1 (indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ))) 1 volume := by
  intro hmem
  let h : ℝ → ℝ := indicator (ball (0 : ℝ) 1) (1 : ℝ → ℝ)
  have he1 : ∫⁻ x, ‖calderonMaximalReal volume 1 h x‖ₑ ∂volume < ∞ := by
    simpa only [memLp_iff, eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable] using hmem
  have hIoi_lt : ∫⁻ x in Ioi (1 : ℝ), calderonMaximal volume 1 h x ∂volume < ∞ := by
    have heq : ∀ x, calderonMaximal volume 1 h x = ‖calderonMaximalReal volume 1 h x‖ₑ := by
      intro x
      have hfin : calderonMaximal volume 1 h x ≠ ⊤ :=
        ((calderonMaximal_indicator_ball_le_two le_rfl x).trans_lt
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by norm_num))).ne
      rw [calderonMaximalReal_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin]
    simpa only [heq] using (setLIntegral_le_lintegral (Ioi (1 : ℝ)) _).trans_lt he1
  let uNeg : sphere (0 : ℝ) 1 := ⟨(-1 : ℝ), by simp⟩
  have hlow (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      ENNReal.ofReal (2 / (x + 1)) ≤ calderonMaximal volume 1 h x := by
    calc ENNReal.ofReal (2 / (x + 1))
        ≤ dirMaximal h x (-1) := dirMaximal_indicator_ball_neg_one_ge hx
      _ = (volume : Measure ℝ).toSphere {uNeg} * dirMaximal h x uNeg ^ (1 : ℝ) := by
          rw [toSphere_real_singleton_neg_one, one_mul, ENNReal.rpow_one]
      _ = ∫⁻ ν in {uNeg}, dirMaximal h x ν ^ (1 : ℝ) ∂(volume : Measure ℝ).toSphere := by
          rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
            mul_comm]
      _ ≤ ∫⁻ ν : sphere (0 : ℝ) 1, dirMaximal h x ν ^ (1 : ℝ)
            ∂(volume : Measure ℝ).toSphere :=
          setLIntegral_le_lintegral _ _
      _ = calderonMaximal volume 1 h x := by
          rw [calderonMaximal_def, div_one, ENNReal.rpow_one]
  have hdiv_lt : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (2 / (x + 1)) ∂volume < ∞ :=
    (setLIntegral_mono' measurableSet_Ioi hlow).trans_lt hIoi_lt
  have hinv_lt : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((x + 1)⁻¹) ∂volume < ∞ := by
    have hle : ∀ x ∈ Ioi (1 : ℝ), ENNReal.ofReal ((x + 1)⁻¹) ≤ ENNReal.ofReal (2 / (x + 1)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_eq_one_div]
      gcongr
      · linarith [mem_Ioi.mp hx]
      · norm_num
    exact (setLIntegral_mono' measurableSet_Ioi hle).trans_lt hdiv_lt
  have hshift : ∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal y⁻¹ ∂volume =
      ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((x + 1)⁻¹) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_right_eq_self _ 1]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · have hx2 : x + 1 ∈ Ioi (2 : ℝ) := by
        rw [mem_Ioi] at hx ⊢
        linarith
      simp [hx, hx2]
    · have hx2 : x + 1 ∉ Ioi (2 : ℝ) := by
        rw [mem_Ioi] at hx ⊢
        linarith
      simp [hx, hx2]
  have hint_Ioi : IntegrableOn (·⁻¹ : ℝ → ℝ) (Ioi (2 : ℝ)) volume := by
    refine ⟨measurable_inv.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∫⁻ y in Ioi (2 : ℝ), ‖y⁻¹‖ₑ ∂volume =
        ∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal y⁻¹ ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [Real.eNorm_of_nonneg (inv_nonneg.mpr (by linarith [mem_Ioi.mp hy]))]
    rw [heq, hshift]
    exact hinv_lt
  exact not_integrableOn_Ioi_inv hint_Ioi

end EndpointSharpness

end PaperLib.MeasureTheory
