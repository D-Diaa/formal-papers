/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Sobolev.Translation
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Whole-Space `L^p` Translation Estimates on `W^{1,p}(E)` and `W^{s,p}(E)`

This module proves quantitative whole-space `L^p` translation modulus bounds on finite-dimensional
real inner product spaces `E` (`d = Module.finrank ℝ E`) for both first-order Sobolev functions
`W^{1,p}(E)` (Leoni 2017) and fractional Gagliardo--Sobolev functions `W^{s,p}(E)` (Leoni 2023),
with the sharp explicit dimensional constant `(2^{p-1} (1 + 2^{d + s p}) / ω_d)^{1/p}` where
`ω_d = volume.real (Metric.ball (0 : E) 1)`.

## Main declarations

* `TauCeti.W1p.norm_gradient_eq_rpow_integral`,
  `TauCeti.W1p.eLpNorm_value_comp_add_sub_le`,
  `TauCeti.W1p.eLpNorm_value_comp_sub_sub_le`,
  `TauCeti.W1p.integrable_abs_value_sub_rpow`,
  `TauCeti.W1p.rpow_integral_abs_value_sub_le`,
  `TauCeti.W1p.rpow_integral_abs_value_sub_le_rpow_integral_gradient`,
  `TauCeti.W1p.eLpNorm_value_comp_sub_sub_le_ofReal`,
  `TauCeti.W1p.rpow_integral_abs_value_sub_le_ofReal`,
  `TauCeti.W1p.rpow_integral_abs_value_sub_le_rpow_integral_gradient_ofReal`:
  whole-space `L^p` translation modulus `‖u(· - y) - u‖_{L^p} ≤ ‖∇u‖_{L^p} ‖y‖` on
  `W^{1,p}(E)` for `1 ≤ p < ∞`.
* `MeasureTheory.fractionalTranslationConst`, `MeasureTheory.fractionalTranslationConst_def`,
  `MeasureTheory.fractionalTranslationConst_pos`, `MeasureTheory.fractionalTranslationConst_rpow`,
  `MeasureTheory.fractionalTranslationConst_real_eq`:
  the explicit dimensional constant `(2^{p-1} (1 + 2^{d + s p}) / ω_d)^{1/p}` and its basic API.
* `MeasureTheory.lintegral_enorm_sub_translate_rpow_le`,
  `MeasureTheory.eLpNorm_sub_translate_le_gagliardoEnergy`,
  `MeasureTheory.eLpNorm_add_translate_le_gagliardoEnergy`,
  `MeasureTheory.integrable_abs_sub_translate_rpow_of_gagliardoEnergy_ne_top`,
  `MeasureTheory.rpow_integral_abs_sub_translate_le_of_gagliardoEnergy_ne_top`,
  `MeasureTheory.rpow_integral_abs_add_translate_le_of_gagliardoEnergy_ne_top`,
  `TauCeti.MemWsp.eLpNorm_sub_translate_le`,
  `TauCeti.MemWsp.rpow_integral_abs_sub_translate_le`,
  `TauCeti.MemWsp.rpow_integral_abs_add_translate_le`,
  `TauCeti.MemWsp.rpow_integral_abs_sub_translate_le_wspNorm`:
  whole-space `L^p` translation modulus
  `‖f(· - y) - f‖_{L^p} ≤ C_{d,s,p} [f]_{W^{s,p}(E)} ‖y‖^s` for `1 ≤ p` and `0 < s`.
* `MeasureTheory.exists_w1p_bump_translation_witness`,
  `MeasureTheory.exists_memWsp_bump_translation_witness`,
  `MeasureTheory.memWsp_indicator_Ioo_zero_one`,
  `MeasureTheory.rpow_integral_abs_sub_translate_indicator_Ioo_zero_one`,
  `MeasureTheory.not_exists_gt_half_rate_indicator_Ioo_zero_one`,
  `MeasureTheory.not_exists_w1p_ae_eq_indicator_Ioo_zero_one`:
  non-vacuity bump witnesses and a fractional indicator sharpness witness showing `W^{1/4, 2}(ℝ)`
  attains the sublinear `O(|y|^{1/2})` translation rate and does not lie in `W^{1,2}(ℝ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

namespace MeasureTheory

/-! ### Private `L^p` / `lintegral` conversion helpers -/

section Helpers

private theorem one_le_of_fact_one_le_ofReal {p : ℝ} [h : Fact (1 ≤ ENNReal.ofReal p)] :
    1 ≤ p := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := h.out
  have hp_pos : 0 < p := ENNReal.ofReal_pos.mp (lt_of_lt_of_le zero_lt_one hp1)
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hp_pos.le] at hp1

private theorem lintegral_enorm_rpow_eq_ofReal_integral {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {f : α → F} (hf : MemLp f p μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ p.toReal ∂μ = ENNReal.ofReal (∫ x : α, ‖f x‖ ^ p.toReal ∂μ) := by
  have hpr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_rpow hp0 hp_top)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr]

private theorem rpow_integral_norm_eq_toReal_eLpNorm {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {g : α → F} (hg : MemLp g p μ) :
    (eLpNorm g p μ).toReal = (∫ x : α, ‖g x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, lintegral_enorm_rpow_eq_ofReal_integral hp0 hp_top hg,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

end Helpers

/-! ### Whole-space `W^{1,p}(E)` `L^p` translation bound -/

end MeasureTheory

namespace TauCeti.W1p

section W1pBasic

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- For `u ∈ W^{1,p}(E)` with `1 ≤ p < ∞`, the `L^p` norm `‖W1p.gradient u‖` equals the Bochner
integral `(∫ x, ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal)`. -/
theorem norm_gradient_eq_rpow_integral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu ⊤ p) :
    ‖W1p.gradient u‖ = (∫ x : E, ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hg : MemLp (W1p.gradient u : E → E) p mu := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
  rw [Lp.norm_def]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    rpow_integral_norm_eq_toReal_eLpNorm hp0 hp hg

private theorem memLp_value_comp_sub_sub {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p mu ⊤ p) (y : E) :
    MemLp (fun x : E ↦ W1p.value u (x - y) - W1p.value u x) p mu := by
  have h1 : MemLp (fun x : E ↦ W1p.value u (x + (-y))) p mu :=
    (W1p.memLp_value u).comp_measurePreserving (measurePreserving_add_right mu (-y))
  have h2 : MemLp (fun x : E ↦ W1p.value u (x + (-y)) - W1p.value u x) p mu :=
    h1.sub (W1p.memLp_value u)
  simpa only [sub_eq_add_neg] using h2

/-- For `u ∈ W^{1,p}(E)` (`1 ≤ p < ∞`) and `y : E`, `x ↦ |W1p.value u (x - y) - W1p.value u x| ^ p`
is integrable on `E`. -/
theorem integrable_abs_value_sub_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu ⊤ p) (y : E) :
    Integrable (fun x : E ↦ |W1p.value u (x - y) - W1p.value u x| ^ p.toReal) mu := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  simpa only [Real.norm_eq_abs] using
    (W1p.memLp_value_comp_sub_sub u y).integrable_norm_rpow hp0 hp

end W1pBasic

section W1pTranslation

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private theorem eLpNorm_value_comp_add_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu ⊤ p) (y : E) :
    eLpNorm (fun x ↦ W1p.value u (x + y) - W1p.value u x) p mu ≤ ‖y‖ₑ * ‖W1p.gradient u‖ₑ :=
  W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient y (W1p.mem_w1p0Submodule_top hp u)

/-- Whole-space `eLpNorm` backward translation estimate for `u ∈ W^{1,p}(E)` (`1 ≤ p < ∞`):
`eLpNorm (fun x ↦ W1p.value u (x - y) - W1p.value u x) p mu ≤ ‖y‖ₑ * ‖W1p.gradient u‖ₑ`. -/
theorem eLpNorm_value_comp_sub_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu ⊤ p) (y : E) :
    eLpNorm (fun x ↦ W1p.value u (x - y) - W1p.value u x) p mu ≤ ‖y‖ₑ * ‖W1p.gradient u‖ₑ := by
  simpa only [sub_eq_add_neg, eNorm_neg] using eLpNorm_value_comp_add_sub_le hp u (-y)

/-- Whole-space `L^p` translation modulus for `u ∈ W^{1,p}(E)` (`1 ≤ p < ∞`):
`(∫ x, |W1p.value u (x - y) - W1p.value u x| ^ p.toReal ∂mu) ^ (1 / p.toReal) ≤
‖W1p.gradient u‖ * ‖y‖`. -/
theorem rpow_integral_abs_value_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p mu ⊤ p) (y : E) :
    (∫ x : E, |W1p.value u (x - y) - W1p.value u x| ^ p.toReal ∂mu) ^ (1 / p.toReal) ≤
      ‖W1p.gradient u‖ * ‖y‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hfin : ‖y‖ₑ * ‖W1p.gradient u‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top eNorm_lt_top.ne eNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono hfin (W1p.eLpNorm_value_comp_sub_sub_le hp u y)
  rw [rpow_integral_norm_eq_toReal_eLpNorm hp0 hp (W1p.memLp_value_comp_sub_sub u y),
    ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm, mul_comm] at htoReal
  simpa only [Real.norm_eq_abs] using htoReal

/-- Whole-space `L^p` translation modulus for `u ∈ W^{1,p}(E)` (`1 ≤ p < ∞`) with the gradient
written explicitly as a Bochner integral:
`(∫ x, |W1p.value u (x - y) - W1p.value u x| ^ p.toReal ∂mu) ^ (1 / p.toReal) ≤
(∫ x, ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) * ‖y‖`. -/
theorem rpow_integral_abs_value_sub_le_rpow_integral_gradient {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (u : W1p mu ⊤ p) (y : E) :
    (∫ x : E, |W1p.value u (x - y) - W1p.value u x| ^ p.toReal ∂mu) ^ (1 / p.toReal) ≤
      (∫ x : E, ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) * ‖y‖ := by
  rw [← W1p.norm_gradient_eq_rpow_integral hp u]
  exact W1p.rpow_integral_abs_value_sub_le hp u y

/-- Whole-space `eLpNorm` translation modulus for `u : W1p mu ⊤ (ENNReal.ofReal p)` (`1 ≤ p`). -/
theorem eLpNorm_value_comp_sub_sub_le_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p mu ⊤ (ENNReal.ofReal p)) (y : E) :
    eLpNorm (fun x ↦ W1p.value u (x - y) - W1p.value u x) (ENNReal.ofReal p) mu ≤
      ‖y‖ₑ * ‖W1p.gradient u‖ₑ :=
  W1p.eLpNorm_value_comp_sub_sub_le ENNReal.ofReal_ne_top u y

/-- Whole-space `L^p` translation modulus for `u : W1p mu ⊤ (ENNReal.ofReal p)` (`1 ≤ p`):
`(∫ x, |W1p.value u (x - y) - W1p.value u x| ^ p ∂mu) ^ (1 / p) ≤ ‖W1p.gradient u‖ * ‖y‖`. -/
theorem rpow_integral_abs_value_sub_le_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p mu ⊤ (ENNReal.ofReal p)) (y : E) :
    (∫ x : E, |W1p.value u (x - y) - W1p.value u x| ^ p ∂mu) ^ (1 / p) ≤
      ‖W1p.gradient u‖ * ‖y‖ := by
  have hp1 : 1 ≤ p := one_le_of_fact_one_le_ofReal (p := p)
  have h := W1p.rpow_integral_abs_value_sub_le ENNReal.ofReal_ne_top u y
  rwa [ENNReal.toReal_ofReal (zero_le_one.trans hp1)] at h

/-- Whole-space `L^p` translation modulus for `u : W1p mu ⊤ (ENNReal.ofReal p)` (`1 ≤ p`) with the
gradient written explicitly as a Bochner integral. -/
theorem rpow_integral_abs_value_sub_le_rpow_integral_gradient_ofReal {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p mu ⊤ (ENNReal.ofReal p)) (y : E) :
    (∫ x : E, |W1p.value u (x - y) - W1p.value u x| ^ p ∂mu) ^ (1 / p) ≤
      (∫ x : E, ‖W1p.gradient u x‖ ^ p ∂mu) ^ (1 / p) * ‖y‖ := by
  have hp1 : 1 ≤ p := one_le_of_fact_one_le_ofReal (p := p)
  have h := W1p.rpow_integral_abs_value_sub_le_rpow_integral_gradient ENNReal.ofReal_ne_top u y
  rwa [ENNReal.toReal_ofReal (zero_le_one.trans hp1)] at h

end W1pTranslation

end TauCeti.W1p

namespace MeasureTheory

/-! ### Fractional `W^{s,p}(E)` `L^p` translation bound -/

/-- The explicit dimensional constant
`(2^{p - 1} (1 + 2^{d + p s}) / ω_d)^{1/p}` in the fractional `W^{s,p}(E)` translation
modulus bound, where `d = Module.finrank ℝ E` and `ω_d = volume.real (Metric.ball (0 : E) 1)`. -/
def fractionalTranslationConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p s : ℝ) : ℝ :=
  ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + p * s)) /
    (volume : Measure E).real (Metric.ball (0 : E) 1)) ^ (1 / p)

section FractionalTranslation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unfolding lemma for `MeasureTheory.fractionalTranslationConst`. -/
theorem fractionalTranslationConst_def (p s : ℝ) :
    fractionalTranslationConst E p s =
      ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + p * s)) /
        (volume : Measure E).real (Metric.ball (0 : E) 1)) ^ (1 / p) := by
  rfl

/-- Positivity of `MeasureTheory.fractionalTranslationConst` for every `p, s : ℝ`. -/
theorem fractionalTranslationConst_pos (p s : ℝ) :
    0 < fractionalTranslationConst E p s := by
  have hω : 0 < (volume : Measure E).real (Metric.ball (0 : E) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  have hnum : 0 < (2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + p * s)) := by
    positivity
  exact Real.rpow_pos_of_pos (div_pos hnum hω) _

/-- Raising `MeasureTheory.fractionalTranslationConst` to the `p`-th power when `p ≠ 0`. -/
theorem fractionalTranslationConst_rpow {p : ℝ} (hp : p ≠ 0) (s : ℝ) :
    fractionalTranslationConst E p s ^ p =
      (2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + p * s)) /
        (volume : Measure E).real (Metric.ball (0 : E) 1) := by
  have hω : 0 < (volume : Measure E).real (Metric.ball (0 : E) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  have hbase : 0 ≤ (2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + p * s)) /
      (volume : Measure E).real (Metric.ball (0 : E) 1) := by
    positivity
  rw [fractionalTranslationConst_def, ← Real.rpow_mul hbase, one_div_mul_cancel hp, Real.rpow_one]

/-- Exact evaluation of `MeasureTheory.fractionalTranslationConst` on `ℝ`,
where `finrank ℝ ℝ = 1` and `volume.real (Metric.ball (0 : ℝ) 1) = 2`. -/
theorem fractionalTranslationConst_real_eq (p s : ℝ) :
    fractionalTranslationConst ℝ p s =
      ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ (1 + p * s)) / 2) ^ (1 / p) := by
  have hω : (volume : Measure ℝ).real (Metric.ball (0 : ℝ) 1) = 2 := by
    rw [Real.ball_eq_Ioo, Measure.real_def, Real.volume_Ioo]
    norm_num
  rw [fractionalTranslationConst_def, Module.finrank_self, Nat.cast_one, hω]

private theorem enorm_add_rpow_le_two_rpow_sub_one {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have htri : ‖a + b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := eNorm_add_le a b
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have htwo : ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) = (2 : ℝ≥0∞) ^ (p - 1) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc ‖a + b‖ₑ ^ p
      ≤ (‖a‖ₑ + ‖b‖ₑ) ^ p := ENNReal.rpow_le_rpow htri hp0
    _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by rw [htwo]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pointwise_enorm_sub_translate_bound {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (g : E → ℝ) {y : E} {x z : E} (hz : z ∈ Metric.ball (0 : E) ‖y‖) :
    let Φ : E → E → ℝ≥0∞ := fun u v ↦ ‖g u - g v‖ₑ ^ p / ‖u - v‖ₑ ^ α
    ‖g (x - y) - g x‖ₑ ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
        (ENNReal.ofReal ((2 * ‖y‖) ^ α) * Φ (x - y) (x + z) +
         ENNReal.ofReal (‖y‖ ^ α) * Φ (x + z) x) := by
  intro Φ
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [mem_ball_zero_iff] at hz
  have hsum :
      ‖g (x - y) - g x‖ₑ ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
          (‖g (x - y) - g (x + z)‖ₑ ^ p + ‖g (x + z) - g x‖ₑ ^ p) := by
    have hsplit : g (x - y) - g x = (g (x - y) - g (x + z)) + (g (x + z) - g x) := by ring
    rw [hsplit]
    exact enorm_add_rpow_le_two_rpow_sub_one hp _ _
  have hterm1 :
      ‖g (x - y) - g (x + z)‖ₑ ^ p ≤ ENNReal.ofReal ((2 * ‖y‖) ^ α) * Φ (x - y) (x + z) := by
    have hsub_ne : (x - y) - (x + z) ≠ 0 := by
      intro h0
      have hyz : z = -y := by
        have : -(y + z) = 0 := by
          calc -(y + z) = (x - y) - (x + z) := by abel
            _ = 0 := h0
        exact eq_neg_of_add_eq_zero_right (neg_eq_zero.mp this)
      rw [hyz, norm_neg] at hz
      exact lt_irrefl ‖y‖ hz
    have hnorm_le : ‖(x - y) - (x + z)‖ ≤ 2 * ‖y‖ := by
      calc ‖(x - y) - (x + z)‖ = ‖-(y + z)‖ := by congr 1; abel
        _ = ‖y + z‖ := norm_neg _
        _ ≤ ‖y‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖y‖ + ‖y‖ := add_le_add le_rfl hz.le
        _ = 2 * ‖y‖ := by ring
    have hb0 : ‖(x - y) - (x + z)‖ₑ ^ α ≠ 0 :=
      (ENNReal.rpow_pos (eNorm_pos.mpr hsub_ne) eNorm_lt_top.ne).ne'
    have hb_top : ‖(x - y) - (x + z)‖ₑ ^ α ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hα.le eNorm_lt_top.ne
    have hb_le : ‖(x - y) - (x + z)‖ₑ ^ α ≤ ENNReal.ofReal ((2 * ‖y‖) ^ α) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hα.le)
    calc ‖g (x - y) - g (x + z)‖ₑ ^ p
        = Φ (x - y) (x + z) * ‖(x - y) - (x + z)‖ₑ ^ α :=
          (ENNReal.div_mul_cancel hb0 hb_top).symm
      _ ≤ Φ (x - y) (x + z) * ENNReal.ofReal ((2 * ‖y‖) ^ α) := mul_le_mul_right hb_le _
      _ = ENNReal.ofReal ((2 * ‖y‖) ^ α) * Φ (x - y) (x + z) := mul_comm _ _
  have hterm2 : ‖g (x + z) - g x‖ₑ ^ p ≤ ENNReal.ofReal (‖y‖ ^ α) * Φ (x + z) x := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [ENNReal.zero_rpow_of_pos hp_pos]
    · have hsub_ne : (x + z) - x ≠ 0 := by simpa [add_sub_cancel_left] using hz0
      have hb0 : ‖(x + z) - x‖ₑ ^ α ≠ 0 :=
        (ENNReal.rpow_pos (eNorm_pos.mpr hsub_ne) eNorm_lt_top.ne).ne'
      have hb_top : ‖(x + z) - x‖ₑ ^ α ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hα.le eNorm_lt_top.ne
      have hnorm_le : ‖(x + z) - x‖ ≤ ‖y‖ := by simpa [add_sub_cancel_left] using hz.le
      have hb_le : ‖(x + z) - x‖ₑ ^ α ≤ ENNReal.ofReal (‖y‖ ^ α) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hα.le)
      calc ‖g (x + z) - g x‖ₑ ^ p
          = Φ (x + z) x * ‖(x + z) - x‖ₑ ^ α := (ENNReal.div_mul_cancel hb0 hb_top).symm
        _ ≤ Φ (x + z) x * ENNReal.ofReal (‖y‖ ^ α) := mul_le_mul_right hb_le _
        _ = ENNReal.ofReal (‖y‖ ^ α) * Φ (x + z) x := mul_comm _ _
  exact hsum.trans (mul_le_mul_right (add_le_add hterm1 hterm2) _)

private theorem lintegral_double_translate_term1_le {p s : ℝ} {g : E → ℝ} (B : Set E) (y : E) :
    ∫⁻ x : E, ∫⁻ z in B,
        ‖g (x - y) - g (x + z)‖ₑ ^ p /
          ‖(x - y) - (x + z)‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume ≤
      gagliardoEnergy p s Set.univ g := by
  let Φ : E → E → ℝ≥0∞ :=
    fun u v ↦ ‖g u - g v‖ₑ ^ p / ‖u - v‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
  calc ∫⁻ x : E, ∫⁻ z in B, Φ (x - y) (x + z) ∂volume ∂volume
      ≤ ∫⁻ x : E, ∫⁻ z : E, Φ (x - y) (x + z) ∂volume ∂volume :=
        lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ x : E, ∫⁻ w : E, Φ (x - y) w ∂volume ∂volume :=
        lintegral_congr fun x ↦ lintegral_add_left_eq_self (fun w ↦ Φ (x - y) w) x
    _ = ∫⁻ u : E, ∫⁻ w : E, Φ u w ∂volume ∂volume := by
        simpa only [sub_eq_add_neg] using
          lintegral_add_right_eq_self (fun u ↦ ∫⁻ w : E, Φ u w ∂volume) (-y)
    _ = gagliardoEnergy p s Set.univ g := by
        simp only [gagliardoEnergy_def, Measure.restrict_univ, Φ]

private theorem lintegral_double_translate_term2_le {p s : ℝ} {g : E → ℝ} (B : Set E) :
    ∫⁻ x : E, ∫⁻ z in B,
        ‖g (x + z) - g x‖ₑ ^ p /
          ‖(x + z) - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume ≤
      gagliardoEnergy p s Set.univ g := by
  let Φ : E → E → ℝ≥0∞ :=
    fun u v ↦ ‖g u - g v‖ₑ ^ p / ‖u - v‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
  calc ∫⁻ x : E, ∫⁻ z in B, Φ (x + z) x ∂volume ∂volume
      ≤ ∫⁻ x : E, ∫⁻ z : E, Φ (x + z) x ∂volume ∂volume :=
        lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ x : E, ∫⁻ z : E, Φ x (x + z) ∂volume ∂volume :=
        lintegral_congr fun x ↦ lintegral_congr fun z ↦ by simp only [Φ, eNorm_sub_rev]
    _ = ∫⁻ x : E, ∫⁻ w : E, Φ x w ∂volume ∂volume :=
        lintegral_congr fun x ↦ lintegral_add_left_eq_self (fun w ↦ Φ x w) x
    _ = gagliardoEnergy p s Set.univ g := by
        simp only [gagliardoEnergy_def, Measure.restrict_univ, Φ]

private theorem lintegral_double_translate_rhs_eq (Φ : E → E → ℝ≥0∞)
    (hΦ_m : Measurable (fun w : E × E ↦ Φ w.1 w.2)) (c a b : ℝ≥0∞) (B : Set E) (y : E) :
    ∫⁻ x : E, ∫⁻ z in B, c * (a * Φ (x - y) (x + z) + b * Φ (x + z) x) ∂volume ∂volume =
      c * (a * (∫⁻ x : E, ∫⁻ z in B, Φ (x - y) (x + z) ∂volume ∂volume) +
           b * (∫⁻ x : E, ∫⁻ z in B, Φ (x + z) x ∂volume ∂volume)) := by
  have hΦ1_m : Measurable (fun z : E × E ↦ Φ (z.1 - y) (z.1 + z.2)) :=
    hΦ_m.comp ((measurable_fst.sub measurable_const).prodMk (measurable_fst.add measurable_snd))
  have hΦ2_m : Measurable (fun z : E × E ↦ Φ (z.1 + z.2) z.1) :=
    hΦ_m.comp ((measurable_fst.add measurable_snd).prodMk measurable_fst)
  have hT1_m : Measurable (fun x : E ↦ ∫⁻ z in B, Φ (x - y) (x + z) ∂volume) :=
    hΦ1_m.lintegral_prod_right' (ν := volume.restrict B)
  have hT2_m : Measurable (fun x : E ↦ ∫⁻ z in B, Φ (x + z) x ∂volume) :=
    hΦ2_m.lintegral_prod_right' (ν := volume.restrict B)
  have hinner : ∀ x : E,
      ∫⁻ z in B, c * (a * Φ (x - y) (x + z) + b * Φ (x + z) x) ∂volume =
        c * (a * (∫⁻ z in B, Φ (x - y) (x + z) ∂volume) +
             b * (∫⁻ z in B, Φ (x + z) x ∂volume)) := fun x ↦ by
    have hm1' : Measurable (fun z : E ↦ Φ (x - y) (x + z)) :=
      hΦ1_m.comp measurable_prodMk_left
    have hm2' : Measurable (fun z : E ↦ Φ (x + z) x) :=
      hΦ2_m.comp measurable_prodMk_left
    have hm1 : Measurable (fun z : E ↦ a * Φ (x - y) (x + z)) :=
      measurable_const.mul hm1'
    have hm2 : Measurable (fun z : E ↦ b * Φ (x + z) x) :=
      measurable_const.mul hm2'
    have hm12 : Measurable (fun z : E ↦ a * Φ (x - y) (x + z) + b * Φ (x + z) x) :=
      hm1.add hm2
    rw [lintegral_const_mul _ hm12, lintegral_add_left hm1,
      lintegral_const_mul _ hm1', lintegral_const_mul _ hm2']
  simp_rw [hinner]
  have hmT1 : Measurable (fun x : E ↦ a * ∫⁻ z in B, Φ (x - y) (x + z) ∂volume) :=
    measurable_const.mul hT1_m
  have hmT2 : Measurable (fun x : E ↦ b * ∫⁻ z in B, Φ (x + z) x ∂volume) :=
    measurable_const.mul hT2_m
  have hmT12 :
      Measurable (fun x : E ↦
        a * (∫⁻ z in B, Φ (x - y) (x + z) ∂volume) + b * (∫⁻ z in B, Φ (x + z) x ∂volume)) :=
    hmT1.add hmT2
  rw [lintegral_const_mul _ hmT12, lintegral_add_left hmT1,
    lintegral_const_mul _ hT1_m, lintegral_const_mul _ hT2_m]

/-- Energy-level fractional `L^p` translation estimate on `E` for `1 ≤ p`, `0 < s`, and any
`AEStronglyMeasurable` function `f : E → ℝ` (allowing infinite Gagliardo energy). -/
theorem lintegral_enorm_sub_translate_rpow_le {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) (y : E) :
    ∫⁻ x : E, ‖f (x - y) - f x‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (fractionalTranslationConst E p s ^ p) * ‖y‖ₑ ^ (p * s) *
        gagliardoEnergy p s Set.univ f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne y 0 with rfl | hy
  · simp [ENNReal.zero_rpow_of_pos hp_pos]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set d : ℕ := Module.finrank ℝ E
  set α : ℝ := (d : ℝ) + p * s
  have hα_pos : 0 < α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) (mul_pos hp_pos hs)
  set r : ℝ := ‖y‖
  set B : Set E := Metric.ball (0 : E) r
  set ω : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hω : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  have hf_ae : f =ᵐ[volume] hf.aemeasurable.mk f := hf.aemeasurable.ae_eq_mk
  have hshift_ae :
      (fun x : E ↦ f (x - y)) =ᵐ[volume] fun x : E ↦ hf.aemeasurable.mk f (x - y) := by
    have hcomp := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae_eq_comp hf_ae
    simpa only [Function.comp_def, ← sub_eq_add_neg] using hcomp
  have hlhs_congr :
      ∫⁻ x : E, ‖f (x - y) - f x‖ₑ ^ p ∂volume =
        ∫⁻ x : E, ‖hf.aemeasurable.mk f (x - y) - hf.aemeasurable.mk f x‖ₑ ^ p ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae, hshift_ae] with x hx1 hx2
    rw [hx1, hx2]
  have hrhs_congr :
      gagliardoEnergy p s Set.univ f = gagliardoEnergy p s Set.univ (hf.aemeasurable.mk f) :=
    gagliardoEnergy_congr_ae (by simpa only [Measure.restrict_univ] using hf_ae)
  rw [hlhs_congr, hrhs_congr]
  generalize hg : hf.aemeasurable.mk f = g
  have hg_m : Measurable g := hg ▸ hf.aemeasurable.measurable_mk
  let Φ : E → E → ℝ≥0∞ := fun u v ↦ ‖g u - g v‖ₑ ^ p / ‖u - v‖ₑ ^ α
  have hΦ_m : Measurable (fun w : E × E ↦ Φ w.1 w.2) :=
    ((((hg_m.comp measurable_fst).sub (hg_m.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const α)
  have hdouble :
      ∫⁻ x : E, ∫⁻ _z in B, ‖g (x - y) - g x‖ₑ ^ p ∂volume ∂volume ≤
        ∫⁻ x : E, ∫⁻ z in B,
          ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal ((2 * r) ^ α) * Φ (x - y) (x + z) +
             ENNReal.ofReal (r ^ α) * Φ (x + z) x) ∂volume ∂volume :=
    lintegral_mono fun x ↦ setLIntegral_mono_ae' measurableSet_ball
      (ae_of_all _ fun z hz ↦ pointwise_enorm_sub_translate_bound hp hα_pos g hz)
  have hlhs_eq :
      ∫⁻ x : E, ∫⁻ _z in B, ‖g (x - y) - g x‖ₑ ^ p ∂volume ∂volume =
        (∫⁻ x : E, ‖g (x - y) - g x‖ₑ ^ p ∂volume) * volume B := by
    have hm : Measurable (fun x : E ↦ ‖g (x - y) - g x‖ₑ ^ p) :=
      (((hg_m.comp (measurable_id.sub measurable_const)).sub hg_m).eNorm).pow_const p
    simp_rw [setLIntegral_const, lintegral_mul_const _ hm]
  have hrhs_eq := lintegral_double_translate_rhs_eq Φ hΦ_m
    (ENNReal.ofReal ((2 : ℝ) ^ (p - 1))) (ENNReal.ofReal ((2 * r) ^ α)) (ENNReal.ofReal (r ^ α))
    B y
  have hT1_le := lintegral_double_translate_term1_le (p := p) (s := s) (g := g) B y
  have hT2_le := lintegral_double_translate_term2_le (p := p) (s := s) (g := g) B
  have hball_eq : volume B = ENNReal.ofReal (r ^ d) * ENNReal.ofReal ω := by
    have hV : (volume : Measure E) (Metric.ball (0 : E) 1) = ENNReal.ofReal ω :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [show B = Metric.ball (0 : E) r from rfl, Measure.addHaar_ball_of_pos volume 0 hy_pos, hV]
  have hrα_eq : r ^ α = r ^ d * r ^ (p * s) := by
    rw [show α = (d : ℝ) + p * s from rfl, Real.rpow_add hy_pos, Real.rpow_natCast]
  have h2r_eq : (2 * r) ^ α = (2 : ℝ) ^ α * (r ^ d * r ^ (p * s)) := by
    rw [Real.mul_rpow two_pos.le hy_pos.le, hrα_eq]
  have hbound :
      (∫⁻ x : E, ‖g (x - y) - g x‖ₑ ^ p ∂volume) * (ENNReal.ofReal (r ^ d) * ENNReal.ofReal ω) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ α)) *
          (ENNReal.ofReal (r ^ d) * ENNReal.ofReal (r ^ (p * s)))) *
          gagliardoEnergy p s Set.univ g := by
    rw [← hball_eq, ← hlhs_eq]
    refine hdouble.trans (hrhs_eq.trans_le ?_)
    have hsum_le :
        ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal ((2 * r) ^ α) *
                (∫⁻ x : E, ∫⁻ z in B, Φ (x - y) (x + z) ∂volume ∂volume) +
              ENNReal.ofReal (r ^ α) *
                (∫⁻ x : E, ∫⁻ z in B, Φ (x + z) x ∂volume ∂volume)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal ((2 * r) ^ α) * gagliardoEnergy p s Set.univ g +
              ENNReal.ofReal (r ^ α) * gagliardoEnergy p s Set.univ g) := by
      gcongr
    refine hsum_le.trans_eq ?_
    rw [h2r_eq, hrα_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one]
    ring
  have hrd0 : ENNReal.ofReal (r ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hy_pos d)).ne'
  have hrd_top : ENNReal.ofReal (r ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hω0 : ENNReal.ofReal ω ≠ 0 := (ENNReal.ofReal_pos.mpr hω).ne'
  have hω_top : ENNReal.ofReal ω ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcancel_rd :
      (∫⁻ x : E, ‖g (x - y) - g x‖ₑ ^ p ∂volume) * ENNReal.ofReal ω ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ α)) *
          ENNReal.ofReal (r ^ (p * s)) * gagliardoEnergy p s Set.univ g := by
    refine (ENNReal.mul_le_mul_iff_left hrd0 hrd_top).mp ?_
    calc (∫⁻ x : E, ‖g (x - y) - g x‖ₑ ^ p ∂volume) * ENNReal.ofReal ω * ENNReal.ofReal (r ^ d)
        = (∫⁻ x : E, ‖g (x - y) - g x‖ₑ ^ p ∂volume) *
            (ENNReal.ofReal (r ^ d) * ENNReal.ofReal ω) := by ring
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ α)) *
            (ENNReal.ofReal (r ^ d) * ENNReal.ofReal (r ^ (p * s)))) *
            gagliardoEnergy p s Set.univ g := hbound
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ α)) *
            ENNReal.ofReal (r ^ (p * s)) * gagliardoEnergy p s Set.univ g *
            ENNReal.ofReal (r ^ d) := by ring
  have hdiv_ω :
      ∫⁻ x : E, ‖g (x - y) - g x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ α) / ω) *
          ENNReal.ofReal (r ^ (p * s)) * gagliardoEnergy p s Set.univ g := by
    have hrhs_div :
        (ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ α)) *
            ENNReal.ofReal (r ^ (p * s)) * gagliardoEnergy p s Set.univ g) / ENNReal.ofReal ω =
          ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ α) / ω) *
            ENNReal.ofReal (r ^ (p * s)) * gagliardoEnergy p s Set.univ g := by
      rw [ENNReal.mul_div_right_comm, ENNReal.mul_div_right_comm, ENNReal.ofReal_div_of_pos hω]
    rw [← hrhs_div]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hω0) (Or.inl hω_top)).mpr hcancel_rd
  have hconst_pow :
      (2 : ℝ) ^ (p - 1) * (1 + (2 : ℝ) ^ α) / ω = fractionalTranslationConst E p s ^ p := by
    simpa [d, α, ω] using (fractionalTranslationConst_rpow hp_pos.ne' s).symm
  have hr_enorm : ENNReal.ofReal (r ^ (p * s)) = ‖y‖ₑ ^ (p * s) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hy_pos.le (by positivity), ofReal_norm]
  rwa [hconst_pow, hr_enorm] at hdiv_ω

private theorem aestronglyMeasurable_sub_translate {f : E → ℝ} (hf : AEStronglyMeasurable f volume)
    (y : E) :
    AEStronglyMeasurable (fun x : E ↦ f (x - y) - f x) volume := by
  have hshift : AEStronglyMeasurable (fun x : E ↦ f (x + (-y))) volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume (-y))
  have hsub : AEStronglyMeasurable (fun x : E ↦ f (x + (-y)) - f x) volume := hshift.sub hf
  simpa only [← sub_eq_add_neg] using hsub

/-- Whole-space fractional `eLpNorm` translation estimate for `1 ≤ p`, `0 < s`, and any
`AEStronglyMeasurable` function `f : E → ℝ`:
`eLpNorm (fun x ↦ f (x - y) - f x) (ENNReal.ofReal p) volume ≤
ENNReal.ofReal (fractionalTranslationConst E p s) * (gagliardoEnergy p s Set.univ f) ^ (1 / p) *
‖y‖ₑ ^ s`. -/
theorem eLpNorm_sub_translate_le_gagliardoEnergy {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) (y : E) :
    eLpNorm (fun x ↦ f (x - y) - f x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (fractionalTranslationConst E p s) *
        gagliardoEnergy p s Set.univ f ^ (1 / p) * ‖y‖ₑ ^ s := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (aestronglyMeasurable_sub_translate hf y), htoReal]
  have hpow := ENNReal.rpow_le_rpow (lintegral_enorm_sub_translate_rpow_le hp hs hf y)
    (one_div_pos.mpr hp_pos).le
  refine hpow.trans_eq ?_
  have hconst_pos : 0 < fractionalTranslationConst E p s := fractionalTranslationConst_pos p s
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hconst_pos.le _)
      (one_div_pos.mpr hp_pos).le,
    ← Real.rpow_mul hconst_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← ENNReal.rpow_mul, mul_right_comm p s (1 / p), mul_one_div_cancel hp_pos.ne', one_mul]
  ring

/-- Forward-translation variant of `TauCeti.eLpNorm_sub_translate_le_gagliardoEnergy`. -/
theorem eLpNorm_add_translate_le_gagliardoEnergy {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) (y : E) :
    eLpNorm (fun x ↦ f (x + y) - f x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (fractionalTranslationConst E p s) *
        gagliardoEnergy p s Set.univ f ^ (1 / p) * ‖y‖ₑ ^ s := by
  simpa only [sub_neg_eq_add, eNorm_neg] using
    eLpNorm_sub_translate_le_gagliardoEnergy hp hs hf (-y)

private theorem memLp_sub_translate_of_gagliardoEnergy_ne_top {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : gagliardoEnergy p s Set.univ f ≠ ⊤)
    (y : E) :
    MemLp (fun x ↦ f (x - y) - f x) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hbd := eLpNorm_sub_translate_le_gagliardoEnergy hp hs hf y
  have hfin :
      ENNReal.ofReal (fractionalTranslationConst E p s) *
          gagliardoEnergy p s Set.univ f ^ (1 / p) * ‖y‖ₑ ^ s < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp_pos).le hg).lt_top)
      (ENNReal.rpow_ne_top_of_nonneg hs.le eNorm_lt_top.ne).lt_top
  exact hbd.trans_lt hfin

/-- For `1 ≤ p`, `0 < s`, and any `AEStronglyMeasurable` function `f : E → ℝ` with finite
Gagliardo energy `gagliardoEnergy p s Set.univ f ≠ ⊤`, `x ↦ |f (x - y) - f x| ^ p` is
integrable on `E`. -/
theorem integrable_abs_sub_translate_rpow_of_gagliardoEnergy_ne_top {p s : ℝ} (hp : 1 ≤ p)
    (hs : 0 < s) {f : E → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : gagliardoEnergy p s Set.univ f ≠ ⊤) (y : E) :
    Integrable (fun x : E ↦ |f (x - y) - f x| ^ p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hint := (memLp_sub_translate_of_gagliardoEnergy_ne_top hp hs hf hg y).integrable_norm_rpow
    hp0 ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using hint

/-- Whole-space fractional `L^p` translation bound (Bochner integral form) for `1 ≤ p`, `0 < s`,
and any `AEStronglyMeasurable` function `f : E → ℝ` with finite Gagliardo energy:
`(∫ x, |f (x - y) - f x| ^ p ∂volume) ^ (1 / p) ≤
fractionalTranslationConst E p s * gagliardoSeminorm p s Set.univ f * ‖y‖ ^ s`. -/
theorem rpow_integral_abs_sub_translate_le_of_gagliardoEnergy_ne_top {p s : ℝ} (hp : 1 ≤ p)
    (hs : 0 < s) {f : E → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : gagliardoEnergy p s Set.univ f ≠ ⊤) (y : E) :
    (∫ x : E, |f (x - y) - f x| ^ p ∂volume) ^ (1 / p) ≤
      fractionalTranslationConst E p s * gagliardoSeminorm p s Set.univ f * ‖y‖ ^ s := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hmem := memLp_sub_translate_of_gagliardoEnergy_ne_top hp hs hf hg y
  have hfin :
      ENNReal.ofReal (fractionalTranslationConst E p s) *
          gagliardoEnergy p s Set.univ f ^ (1 / p) * ‖y‖ₑ ^ s ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp_pos).le hg))
      (ENNReal.rpow_ne_top_of_nonneg hs.le eNorm_lt_top.ne)
  have htoReal := ENNReal.toReal_mono hfin (eLpNorm_sub_translate_le_gagliardoEnergy hp hs hf y)
  have hrhs_y : (‖y‖ₑ ^ s).toReal = ‖y‖ ^ s := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hs.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg y) _)]
  rw [rpow_integral_norm_eq_toReal_eLpNorm hp0 ENNReal.ofReal_ne_top hmem,
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (fractionalTranslationConst_pos p s).le,
    ← ENNReal.toReal_rpow, hrhs_y, ← gagliardoSeminorm_def] at htoReal
  simpa only [Real.norm_eq_abs] using htoReal

/-- Forward-translation variant of
`MeasureTheory.rpow_integral_abs_sub_translate_le_of_gagliardoEnergy_ne_top`. -/
theorem rpow_integral_abs_add_translate_le_of_gagliardoEnergy_ne_top {p s : ℝ} (hp : 1 ≤ p)
    (hs : 0 < s) {f : E → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : gagliardoEnergy p s Set.univ f ≠ ⊤) (y : E) :
    (∫ x : E, |f (x + y) - f x| ^ p ∂volume) ^ (1 / p) ≤
      fractionalTranslationConst E p s * gagliardoSeminorm p s Set.univ f * ‖y‖ ^ s := by
  simpa only [sub_neg_eq_add, norm_neg] using
    rpow_integral_abs_sub_translate_le_of_gagliardoEnergy_ne_top hp hs hf hg (-y)

end FractionalTranslation

end MeasureTheory

namespace TauCeti.MemWsp

section MemWspTranslation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Whole-space fractional `eLpNorm` translation bound for `f ∈ W^{s,p}(E)` (`1 ≤ p`, `0 < s`). -/
theorem eLpNorm_sub_translate_le {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) {f : E → ℝ}
    (hf : MemWsp p s Set.univ f) (y : E) :
    eLpNorm (fun x ↦ f (x - y) - f x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (fractionalTranslationConst E p s) *
        gagliardoEnergy p s Set.univ f ^ (1 / p) * ‖y‖ₑ ^ s :=
  eLpNorm_sub_translate_le_gagliardoEnergy hp hs
    (by simpa only [Measure.restrict_univ] using hf.memLp.aestronglyMeasurable) y

/-- Whole-space fractional `L^p` translation bound for `f ∈ W^{s,p}(E)` (`1 ≤ p`, `0 < s`) in
Gagliardo-seminorm form:
`(∫ x, |f (x - y) - f x| ^ p ∂volume) ^ (1 / p) ≤
fractionalTranslationConst E p s * gagliardoSeminorm p s Set.univ f * ‖y‖ ^ s`. -/
theorem rpow_integral_abs_sub_translate_le {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {f : E → ℝ} (hf : MemWsp p s Set.univ f) (y : E) :
    (∫ x : E, |f (x - y) - f x| ^ p ∂volume) ^ (1 / p) ≤
      fractionalTranslationConst E p s * gagliardoSeminorm p s Set.univ f * ‖y‖ ^ s :=
  rpow_integral_abs_sub_translate_le_of_gagliardoEnergy_ne_top hp hs
    (by simpa only [Measure.restrict_univ] using hf.memLp.aestronglyMeasurable)
    hf.gagliardoEnergy_ne_top y

/-- Forward-translation variant of `TauCeti.MemWsp.rpow_integral_abs_sub_translate_le`. -/
theorem rpow_integral_abs_add_translate_le {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {f : E → ℝ} (hf : MemWsp p s Set.univ f) (y : E) :
    (∫ x : E, |f (x + y) - f x| ^ p ∂volume) ^ (1 / p) ≤
      fractionalTranslationConst E p s * gagliardoSeminorm p s Set.univ f * ‖y‖ ^ s :=
  rpow_integral_abs_add_translate_le_of_gagliardoEnergy_ne_top hp hs
    (by simpa only [Measure.restrict_univ] using hf.memLp.aestronglyMeasurable)
    hf.gagliardoEnergy_ne_top y

/-- Whole-space fractional `L^p` translation bound for `f ∈ W^{s,p}(E)` (`1 ≤ p`, `0 < s`) in
`W^{s,p}(E)`-norm form:
`(∫ x, |f (x - y) - f x| ^ p ∂volume) ^ (1 / p) ≤
fractionalTranslationConst E p s * wspNorm p s Set.univ f * ‖y‖ ^ s`. -/
theorem rpow_integral_abs_sub_translate_le_wspNorm {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    {f : E → ℝ} (hf : MemWsp p s Set.univ f) (y : E) :
    (∫ x : E, |f (x - y) - f x| ^ p ∂volume) ^ (1 / p) ≤
      fractionalTranslationConst E p s * wspNorm p s Set.univ f * ‖y‖ ^ s := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hmem_lp : MemLp f (ENNReal.ofReal p) volume := by
    simpa only [Measure.restrict_univ] using hf.memLp
  have hfin_lp : ∫⁻ x in (Set.univ : Set E), ‖f x‖ₑ ^ p ∂volume ≠ ⊤ := by
    rw [Measure.restrict_univ]
    have hv := hmem_lp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      hmem_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le] at hv
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hv
    exact lt_irrefl ⊤ hv
  have hsemi : gagliardoSeminorm p s Set.univ f ≤ wspNorm p s Set.univ f :=
    gagliardoSeminorm_le_wspNorm hp_pos s Set.univ hfin_lp hf.gagliardoEnergy_ne_top
  have hC0 : 0 ≤ fractionalTranslationConst E p s := (fractionalTranslationConst_pos p s).le
  have hy0 : 0 ≤ ‖y‖ ^ s := Real.rpow_nonneg (norm_nonneg y) _
  exact (hf.rpow_integral_abs_sub_translate_le hp hs y).trans (by gcongr)

end MemWspTranslation

end TauCeti.MemWsp

namespace MeasureTheory

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem pos_eLpNorm_of_cont_pos {g : ℝ → ℝ} (hg_cont : Continuous g) {x₀ : ℝ}
    (hg0 : g x₀ ≠ 0) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hg_mem : MemLp g p volume) :
    0 < (eLpNorm g p volume).toReal := by
  set c : ℝ := |g x₀| / 2
  have hc_def : c = |g x₀| / 2 := rfl
  have hc_pos : 0 < c := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hg_cont x₀ c hc_pos
  have hball_pos : 0 < volume (Metric.ball x₀ δ) := Metric.measure_ball_pos volume x₀ hδ_pos
  have hconst :
      eLpNorm ((Metric.ball x₀ δ).indicator (fun _ ↦ c)) p volume ≤ eLpNorm g p volume := by
    refine eLpNorm_mono_ae (aestronglyMeasurable_const.indicator measurableSet_ball)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball x₀ δ
    · have hdist : |g x - g x₀| < c := by simpa [Real.dist_eq] using hδ x hx
      have hge : c ≤ |g x| := by
        have htri : |g x₀| - |g x| ≤ |g x - g x₀| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (g x₀) (g x)
        linarith [hc_def]
      simpa [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos hc_pos] using hge
    · simp [Set.indicator_of_notMem hx]
  have hind :
      eLpNorm ((Metric.ball x₀ δ).indicator (fun _ ↦ c)) p volume =
        ‖c‖ₑ * volume (Metric.ball x₀ δ) ^ (1 / p.toReal) :=
    eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet hp0 hp_top
  have hpos_e : 0 < eLpNorm g p volume := by
    rw [hind] at hconst
    refine lt_of_lt_of_le ?_ hconst
    exact ENNReal.mul_pos (eNorm_pos.mpr hc_pos.ne').ne'
      (ENNReal.rpow_pos hball_pos measure_ball_lt_top.ne).ne'
  exact ENNReal.toReal_pos hpos_e.ne' hg_mem.eLpNorm_lt_top.ne

/-- Active non-vacuity witness for the whole-space `W^{1,p}` translation bound on `ℝ`: for every
`1 ≤ p < ∞`, there exists a compactly supported smooth Sobolev function `u : W1p volume ⊤ p` with
`0 < ‖W1p.value u‖`, `0 < ‖W1p.gradient u‖`, and strictly positive translation increment at `y = 2`,
satisfying the whole-space translation bound for every `y : ℝ`. -/
theorem exists_w1p_bump_translation_witness {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ u : W1p (volume : Measure ℝ) ⊤ p,
      0 < ‖W1p.value u‖ ∧ 0 < ‖W1p.gradient u‖ ∧
      0 < (∫ x : ℝ, |W1p.value u (x - 2) - W1p.value u x| ^ p.toReal ∂volume) ^ (1 / p.toReal) ∧
      ∀ y : ℝ,
        (∫ x : ℝ, |W1p.value u (x - y) - W1p.value u x| ^ p.toReal ∂volume) ^ (1 / p.toReal) ≤
          ‖W1p.gradient u‖ * ‖y‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨g, hgs, hgc, hg, _, hg0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : ℝ)) zero_lt_one))
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hmem_g : MemLp g p volume := hg1.continuous.memLp_of_hasCompactSupport hgc
  have hmem_grad : MemLp (∇ g) p volume := hgc.memLp_gradient hg1
  obtain ⟨u, huv, -, hunorm, hgnorm⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := (volume : Measure ℝ)) (p := p)
      hg1 hgc
  have hu_pos : 0 < ‖W1p.value u‖ := by
    rw [hunorm]
    exact pos_eLpNorm_of_cont_pos hg1.continuous (by linarith) hp0 hp hmem_g
  have hg2 : g 2 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    have hball : (2 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := hgs h
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    norm_num at hball
  have hmvt : ∃ c ∈ Set.Ioo (0 : ℝ) 2, deriv g c = (g 2 - g 0) / (2 - 0) :=
    exists_hasDerivAt_eq_slope g (deriv g) (by norm_num) hg1.continuous.continuousOn
      fun x _ ↦ (hg1.differentiable one_ne_zero x).hasDerivAt
  obtain ⟨c, _, hderiv_c⟩ := hmvt
  have hgrad_c : ∇ g c ≠ 0 := by
    intro h0
    have hpair : ⟪∇ g c, (1 : ℝ)⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    have hderiv_val : ⟪∇ g c, (1 : ℝ)⟫_ℝ = deriv g c := by
      have hfderiv : fderiv ℝ g c 1 = deriv g c := by
        simp
      rw [inner_gradient_left, hfderiv]
    rw [hderiv_val, hderiv_c, hg2, hg0] at hpair
    norm_num at hpair
  have hgrad_cont : Continuous (∇ g) :=
    (InnerProductSpace.toDual ℝ ℝ).symm.continuous.comp (hg1.continuous_fderiv one_ne_zero)
  have hgrad_pos : 0 < ‖W1p.gradient u‖ := by
    rw [hgnorm]
    exact pos_eLpNorm_of_cont_pos hgrad_cont hgrad_c hp0 hp hmem_grad
  have hdiff_pos :
      0 < (∫ x : ℝ, |W1p.value u (x - 2) - W1p.value u x| ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
    have hshift_ae : (fun x : ℝ ↦ W1p.value u (x - 2)) =ᵐ[volume] fun x : ℝ ↦ g (x - 2) := by
      have hcomp := (measurePreserving_add_right volume (-2 : ℝ)).quasiMeasurePreserving.ae_eq_comp
        huv
      simpa only [Function.comp_def, ← sub_eq_add_neg] using hcomp
    have heq_int :
        ∫ x : ℝ, |W1p.value u (x - 2) - W1p.value u x| ^ p.toReal ∂volume =
          ∫ x : ℝ, |g (x - 2) - g x| ^ p.toReal ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [huv, hshift_ae] with x hx1 hx2
      rw [hx1, hx2]
    have hnorm_eq : ‖W1p.value u‖ = (∫ x : ℝ, |g x| ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
      rw [hunorm, rpow_integral_norm_eq_toReal_eLpNorm hp0 hp hmem_g]
      simp only [Real.norm_eq_abs]
    have hg_int_pos : 0 < ∫ x : ℝ, |g x| ^ p.toReal ∂volume := by
      by_contra hle
      push Not at hle
      have hnonneg : 0 ≤ ∫ x : ℝ, |g x| ^ p.toReal ∂volume :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hzero : ∫ x : ℝ, |g x| ^ p.toReal ∂volume = 0 := le_antisymm hle hnonneg
      rw [hzero, Real.zero_rpow (one_div_pos.mpr hpr).ne'] at hnorm_eq
      linarith
    have hdiff_int : Integrable (fun x : ℝ ↦ |g (x - 2) - g x| ^ p.toReal) volume := by
      have h1 : MemLp (fun x : ℝ ↦ g (x + (-2 : ℝ))) p volume :=
        hmem_g.comp_measurePreserving (measurePreserving_add_right volume (-2 : ℝ))
      have hmem_d : MemLp (fun x : ℝ ↦ g (x - 2) - g x) p volume := by
        have h2 : MemLp (fun x : ℝ ↦ g (x + (-2 : ℝ)) - g x) p volume := h1.sub hmem_g
        simpa only [← sub_eq_add_neg] using h2
      simpa only [Real.norm_eq_abs] using hmem_d.integrable_norm_rpow hp0 hp
    have hball_eq :
        ∫ x : ℝ, |g x| ^ p.toReal ∂volume =
          ∫ x in Metric.ball (0 : ℝ) 1, |g x| ^ p.toReal ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hxt : x ∉ tsupport g := fun h ↦ hx (hgs h)
      rw [image_eq_zero_of_notMem_tsupport hxt, abs_zero, Real.zero_rpow hpr.ne']
    have hball_diff :
        ∫ x in Metric.ball (0 : ℝ) 1, |g x| ^ p.toReal ∂volume =
          ∫ x in Metric.ball (0 : ℝ) 1, |g (x - 2) - g x| ^ p.toReal ∂volume := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
      have hx2 : x - 2 ∉ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        rintro ⟨_, hlt⟩
        linarith [hx.2]
      have hxt : x - 2 ∉ tsupport g := fun h ↦ hx2 (hgs h)
      rw [image_eq_zero_of_notMem_tsupport hxt, zero_sub, abs_neg]
    have hpos_int : 0 < ∫ x : ℝ, |g (x - 2) - g x| ^ p.toReal ∂volume := by
      calc 0 < ∫ x : ℝ, |g x| ^ p.toReal ∂volume := hg_int_pos
        _ = ∫ x in Metric.ball (0 : ℝ) 1, |g x| ^ p.toReal ∂volume := hball_eq
        _ = ∫ x in Metric.ball (0 : ℝ) 1, |g (x - 2) - g x| ^ p.toReal ∂volume := hball_diff
        _ ≤ ∫ x : ℝ, |g (x - 2) - g x| ^ p.toReal ∂volume :=
            setIntegral_le_integral hdiff_int (ae_of_all _ fun _ ↦
              Real.rpow_nonneg (abs_nonneg _) _)
    rw [heq_int]
    exact Real.rpow_pos_of_pos hpos_int _
  exact ⟨u, hu_pos, hgrad_pos, hdiff_pos, fun y ↦ W1p.rpow_integral_abs_value_sub_le hp u y⟩

/-- Active non-vacuity witness for the fractional `W^{s,p}` translation bound on `ℝ`: for every
`1 ≤ p` and `0 < s < 1`, there exists a smooth compactly supported `f ∈ W_0^{s,p}(B(0, 1))` with
`0 < gagliardoSeminorm p s Set.univ f` and strictly positive translation increment at `y = 2`,
satisfying the Leoni fractional translation bound for every `y : ℝ`. -/
theorem exists_memWsp_bump_translation_witness {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) :
    ∃ f : ℝ → ℝ,
      MemWspZero p s (Metric.ball (0 : ℝ) 1) f ∧
      0 < gagliardoSeminorm p s Set.univ f ∧
      0 < (∫ x : ℝ, |f (x - 2) - f x| ^ p ∂volume) ^ (1 / p) ∧
      ∀ y : ℝ,
        (∫ x : ℝ, |f (x - y) - f x| ^ p ∂volume) ^ (1 / p) ≤
          fractionalTranslationConst ℝ p s * gagliardoSeminorm p s Set.univ f * ‖y‖ ^ s := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨g, hgs, hgc, hg, _, hg0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : ℝ)) zero_lt_one))
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hmem_g : MemLp g (ENNReal.ofReal p) volume :=
    hg1.continuous.memLp_of_hasCompactSupport hgc
  obtain ⟨u, huv, -, -, -⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := (volume : Measure ℝ))
      (p := ENNReal.ofReal p) hg1 hgc
  have hwsp_u := W1p.memWsp_top (E := ℝ) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hs0 hs1 u
  rw [htoReal] at hwsp_u
  have hwsp_g : MemWsp p s Set.univ g :=
    hwsp_u.congr_ae (by simpa only [Measure.restrict_univ] using huv)
  have hwsp0 : MemWspZero p s (Metric.ball (0 : ℝ) 1) g := by
    rw [memWspZero_def]
    refine ⟨hwsp_g, ?_⟩
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgs h)
  have hnorm_pos : 0 < (eLpNorm g (ENNReal.ofReal p) volume).toReal :=
    pos_eLpNorm_of_cont_pos hg1.continuous (by linarith) hp0 ENNReal.ofReal_ne_top hmem_g
  have hg_int_pos : 0 < ∫ x : ℝ, |g x| ^ p ∂volume := by
    have hnorm_eq :
        (eLpNorm g (ENNReal.ofReal p) volume).toReal = (∫ x : ℝ, |g x| ^ p ∂volume) ^ (1 / p) := by
      simpa only [htoReal, Real.norm_eq_abs] using
        rpow_integral_norm_eq_toReal_eLpNorm hp0 ENNReal.ofReal_ne_top hmem_g
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ ∫ x : ℝ, |g x| ^ p ∂volume :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hzero : ∫ x : ℝ, |g x| ^ p ∂volume = 0 := le_antisymm hle hnonneg
    rw [hzero, Real.zero_rpow (one_div_pos.mpr hp_pos).ne'] at hnorm_eq
    linarith
  have hdiff_int : Integrable (fun x : ℝ ↦ |g (x - 2) - g x| ^ p) volume :=
    integrable_abs_sub_translate_rpow_of_gagliardoEnergy_ne_top hp hs0
      hg1.continuous.aestronglyMeasurable hwsp_g.gagliardoEnergy_ne_top 2
  have hball_eq :
      ∫ x : ℝ, |g x| ^ p ∂volume = ∫ x in Metric.ball (0 : ℝ) 1, |g x| ^ p ∂volume := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hxt : x ∉ tsupport g := fun h ↦ hx (hgs h)
    rw [image_eq_zero_of_notMem_tsupport hxt, abs_zero, Real.zero_rpow hp_pos.ne']
  have hball_diff :
      ∫ x in Metric.ball (0 : ℝ) 1, |g x| ^ p ∂volume =
        ∫ x in Metric.ball (0 : ℝ) 1, |g (x - 2) - g x| ^ p ∂volume := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
    have hx2 : x - 2 ∉ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      rintro ⟨_, hlt⟩
      linarith [hx.2]
    have hxt : x - 2 ∉ tsupport g := fun h ↦ hx2 (hgs h)
    rw [image_eq_zero_of_notMem_tsupport hxt, zero_sub, abs_neg]
  have hdiff_pos : 0 < (∫ x : ℝ, |g (x - 2) - g x| ^ p ∂volume) ^ (1 / p) := by
    refine Real.rpow_pos_of_pos ?_ _
    calc 0 < ∫ x : ℝ, |g x| ^ p ∂volume := hg_int_pos
      _ = ∫ x in Metric.ball (0 : ℝ) 1, |g x| ^ p ∂volume := hball_eq
      _ = ∫ x in Metric.ball (0 : ℝ) 1, |g (x - 2) - g x| ^ p ∂volume := hball_diff
      _ ≤ ∫ x : ℝ, |g (x - 2) - g x| ^ p ∂volume :=
          setIntegral_le_integral hdiff_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hbd : ∀ y : ℝ,
      (∫ x : ℝ, |g (x - y) - g x| ^ p ∂volume) ^ (1 / p) ≤
        fractionalTranslationConst ℝ p s * gagliardoSeminorm p s Set.univ g * ‖y‖ ^ s :=
    fun y ↦ hwsp_g.rpow_integral_abs_sub_translate_le hp hs0 y
  have hsemi_pos : 0 < gagliardoSeminorm p s Set.univ g := by
    rcases (gagliardoSeminorm_nonneg p s Set.univ g).eq_or_lt with h0 | hpos
    · exfalso
      have h2 := hbd 2
      rw [← h0, mul_zero, zero_mul] at h2
      linarith
    · exact hpos
  exact ⟨g, hwsp0, hsemi_pos, hdiff_pos, hbd⟩

private theorem setLIntegral_enorm_sub_rpow_Iic_zero {x : ℝ} (hx : 0 < x) :
    ∫⁻ y in Set.Iic (0 : ℝ), ‖x - y‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume =
      ENNReal.ofReal (2 * x ^ (-(1 / 2 : ℝ))) := by
  have hneg :
      ∫⁻ y in Set.Iic (0 : ℝ), ‖x - y‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume =
        ∫⁻ u in Set.Ici (0 : ℝ), ‖x + u‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
      ext u; simp
    rw [← hmp.setLIntegral_comp_preimage_emb hemb (fun y : ℝ ↦ ‖x - y‖ₑ ^ (-(3 / 2 : ℝ)))
      (Set.Iic (0 : ℝ)), hpre]
    exact setLIntegral_congr_fun measurableSet_Ici fun u _ ↦ by simp [sub_eq_add_neg]
  have hadd :
      ∫⁻ u in Set.Ici (0 : ℝ), ‖x + u‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume =
        ∫⁻ t in Set.Ici x, ‖t‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume := by
    have hmp := measurePreserving_add_left (volume : Measure ℝ) x
    have hemb := (Homeomorph.addLeft x).measurableEmbedding
    have hpre : (x + ·) ⁻¹' Set.Ici x = Set.Ici (0 : ℝ) := by
      ext u; simp [Set.mem_Ici]
    rw [← hpre]
    exact hmp.setLIntegral_comp_preimage_emb hemb (fun t : ℝ ↦ ‖t‖ₑ ^ (-(3 / 2 : ℝ)))
      (Set.Ici x)
  have hIoi :
      ∫⁻ t in Set.Ici x, ‖t‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume =
        ∫⁻ t in Set.Ioi x, ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) ∂volume := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := hx.trans ht
    rw [← ofReal_norm, Real.norm_of_nonneg ht0.le, ENNReal.ofReal_rpow_of_pos ht0]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Set.Ioi x) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  have hval : ∫ t in Set.Ioi x, t ^ (-(3 / 2 : ℝ)) ∂volume = 2 * x ^ (-(1 / 2 : ℝ)) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hx]
    ring_nf
  have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioi x), 0 ≤ t ^ (-(3 / 2 : ℝ)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun t ht ↦ Real.rpow_nonneg (hx.trans ht).le _)
  rw [hneg, hadd, hIoi, ← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]

private theorem setLIntegral_enorm_sub_rpow_Ici_one {x : ℝ} (hx : x < 1) :
    ∫⁻ y in Set.Ici (1 : ℝ), ‖x - y‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume =
      ENNReal.ofReal (2 * (1 - x) ^ (-(1 / 2 : ℝ))) := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx
  have hsub :
      ∫⁻ y in Set.Ici (1 : ℝ), ‖x - y‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume =
        ∫⁻ t in Set.Ici (1 - x), ‖t‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (-x)
    have hemb := (Homeomorph.addRight (-x)).measurableEmbedding
    have hpre : (· + (-x)) ⁻¹' Set.Ici (1 - x) = Set.Ici (1 : ℝ) := by
      ext y; simp [Set.mem_Ici, sub_eq_add_neg]
    calc ∫⁻ y in Set.Ici (1 : ℝ), ‖x - y‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume
        = ∫⁻ y in (· + (-x)) ⁻¹' Set.Ici (1 - x), ‖y + (-x)‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume := by
          rw [hpre]
          refine setLIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
          rw [eNorm_sub_rev, sub_eq_add_neg]
      _ = ∫⁻ t in Set.Ici (1 - x), ‖t‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume :=
          hmp.setLIntegral_comp_preimage_emb hemb (fun t : ℝ ↦ ‖t‖ₑ ^ (-(3 / 2 : ℝ)))
            (Set.Ici (1 - x))
  have hIoi :
      ∫⁻ t in Set.Ici (1 - x), ‖t‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume =
        ∫⁻ t in Set.Ioi (1 - x), ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) ∂volume := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := hx1.trans ht
    rw [← ofReal_norm, Real.norm_of_nonneg ht0.le, ENNReal.ofReal_rpow_of_pos ht0]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 - x)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx1
  have hval :
      ∫ t in Set.Ioi (1 - x), t ^ (-(3 / 2 : ℝ)) ∂volume = 2 * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hx1]
    ring_nf
  have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 - x)), 0 ≤ t ^ (-(3 / 2 : ℝ)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun t ht ↦ Real.rpow_nonneg (hx1.trans ht).le _)
  rw [hsub, hIoi, ← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]

/-- Sharpness witness in `W^{1/4, 2}(ℝ)`: the indicator `f = 𝟏_{(0, 1)}` belongs to `W^{1/4, 2}(ℝ)`.
Combined with `TauCeti.rpow_integral_abs_sub_translate_indicator_Ioo_zero_one` and
`TauCeti.not_exists_w1p_ae_eq_indicator_Ioo_zero_one`, this separates `W^{s,p}(ℝ)` from
`W^{1,p}(ℝ)`. -/
theorem memWsp_indicator_Ioo_zero_one :
    MemWsp 2 (1 / 4 : ℝ) Set.univ (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) := by
  let f : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hf_m : Measurable f := measurable_const.indicator measurableSet_Ioo
  have hmem_lp : MemLp f (ENNReal.ofReal 2) (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ, memLp_iff,
      eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet (by norm_num)
        ENNReal.ofReal_ne_top]
    simp [Real.volume_Ioo]
  rw [memWsp_iff]
  refine ⟨hmem_lp, ?_⟩
  have hexp : (Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 4 : ℝ) = 3 / 2 := by
    rw [Module.finrank_self, Nat.cast_one]; norm_num
  rw [gagliardoEnergy_def, Measure.restrict_univ]
  simp_rw [hexp]
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ‖x - y‖ₑ ^ (-(3 / 2 : ℝ))
  have hpt : ∀ x y : ℝ,
      ‖f x - f y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (3 / 2 : ℝ) ≤
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (K x) y) x +
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (fun z ↦ K y z) x) y := by
    intro x y
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · simp [f, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · have h1 : ‖f x - f y‖ₑ = 1 := by
        simp [f, Set.indicator_of_mem hx, Set.indicator_of_notMem hy]
      rw [h1, ENNReal.one_rpow, one_div, ← ENNReal.rpow_neg]
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_compl hy),
        Set.indicator_of_notMem hy, K]
      exact le_add_right le_rfl
    · have h1 : ‖f x - f y‖ₑ = 1 := by
        simp [f, Set.indicator_of_notMem hx, Set.indicator_of_mem hy]
      rw [h1, ENNReal.one_rpow, one_div, ← ENNReal.rpow_neg]
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (Set.mem_compl hx), K, eNorm_sub_rev]
      exact le_add_left le_rfl
    · simp [f, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  have hK_m : Measurable (fun z : ℝ × ℝ ↦ K z.1 z.2) :=
    ((measurable_fst.sub measurable_snd).eNorm).pow_const _
  have hm1 : Measurable (fun z : ℝ × ℝ ↦
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (K z.1) z.2) z.1) := by
    simp only [Set.indicator_apply]
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
      (Measurable.ite (measurableSet_Ioo.compl.preimage measurable_snd) hK_m measurable_const)
      measurable_const
  have hm2 : Measurable (fun z : ℝ × ℝ ↦
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (fun t ↦ K z.2 t) z.1)
        z.2) := by
    simp only [Set.indicator_apply]
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
      (Measurable.ite (measurableSet_Ioo.compl.preimage measurable_fst)
        (hK_m.comp measurable_swap) measurable_const) measurable_const
  have hswap :
      (∫⁻ x : ℝ, ∫⁻ y : ℝ,
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (fun z ↦ K y z) x) y ∂volume ∂volume) =
      ∫⁻ y : ℝ, ∫⁻ x : ℝ,
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (K y) x) y ∂volume ∂volume :=
    lintegral_lintegral_swap hm2.aemeasurable
  have hbound :
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖f x - f y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (3 / 2 : ℝ) ∂volume ∂volume) ≤
        2 * ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          (∫⁻ y in (Set.Ioo (0 : ℝ) 1)ᶜ, K x y ∂volume) ∂volume := by
    have hmono :
        (∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖f x - f y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (3 / 2 : ℝ) ∂volume ∂volume) ≤
          ∫⁻ x : ℝ, ∫⁻ y : ℝ,
            ((Set.Ioo (0 : ℝ) 1).indicator
              (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (K x) y) x +
            (Set.Ioo (0 : ℝ) 1).indicator
              (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (fun z ↦ K y z) x) y) ∂volume ∂volume :=
      lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    have hm1_x : ∀ x : ℝ, Measurable (fun y : ℝ ↦
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (K x) y) x) :=
      fun x ↦ hm1.comp measurable_prodMk_left
    have hadd_in : ∀ x : ℝ,
        (∫⁻ y : ℝ,
          ((Set.Ioo (0 : ℝ) 1).indicator
            (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (K x) y) x +
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (fun z ↦ K y z) x) y) ∂volume) =
        (∫⁻ y : ℝ,
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (K x) y) x ∂volume) +
        (∫⁻ y : ℝ,
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (fun z ↦ K y z) x) y ∂volume) :=
      fun x ↦ lintegral_add_left (hm1_x x) _
    simp_rw [hadd_in] at hmono
    rw [lintegral_add_left (hm1.lintegral_prod_right'), hswap] at hmono
    have hsimp :
        (∫⁻ x : ℝ, ∫⁻ y : ℝ,
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun _ ↦ (Set.Ioo (0 : ℝ) 1)ᶜ.indicator (K x) y) x ∂volume ∂volume) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in (Set.Ioo (0 : ℝ) 1)ᶜ, K x y ∂volume ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem hx, lintegral_indicator measurableSet_Ioo.compl]
      · simp [Set.indicator_of_notMem hx]
    rw [hsimp] at hmono
    simpa only [two_mul] using hmono
  have hinner_le : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ y in (Set.Ioo (0 : ℝ) 1)ᶜ, K x y ∂volume ≤
        ENNReal.ofReal (2 * x ^ (-(1 / 2 : ℝ)) + 2 * (1 - x) ^ (-(1 / 2 : ℝ))) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hcompl : (Set.Ioo (0 : ℝ) 1)ᶜ = Set.Iic (0 : ℝ) ∪ Set.Ici (1 : ℝ) := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
        not_and, not_lt]
      constructor
      · intro h
        rcases le_or_gt y 0 with hy0 | hy0
        · exact Or.inl hy0
        · exact Or.inr (h hy0)
      · rintro (hy0 | hy1) hy_pos
        · linarith
        · exact hy1
    rw [hcompl]
    refine (lintegral_union_le _ _ _).trans_eq ?_
    rw [setLIntegral_enorm_sub_rpow_Iic_zero hx0, setLIntegral_enorm_sub_rpow_Ici_one hx.2,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hint_outer1 : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (by norm_num)).const_mul 2
  have hint_outer2 :
      IntegrableOn (fun x : ℝ ↦ 2 * (1 - x) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume := by
    have hmp := measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
    have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hcomp := hmp.comp hneg
    let φ : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft (1 : ℝ))
    have hφ : (φ : ℝ → ℝ) = fun x ↦ 1 - x :=
      funext fun x ↦ by simp [φ, sub_eq_add_neg]
    have hemb : MeasurableEmbedding (fun x : ℝ ↦ 1 - x) := hφ ▸ φ.measurableEmbedding
    have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp' : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume := by
      simpa [Function.comp_def, sub_eq_add_neg, add_comm] using hcomp
    rw [← hpre]
    exact (hmp'.integrableOn_comp_preimage hemb).mpr hint_outer1
  have hint_sum :
      IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-(1 / 2 : ℝ)) + 2 * (1 - x) ^ (-(1 / 2 : ℝ)))
        (Set.Ioo 0 1) volume :=
    hint_outer1.add hint_outer2
  have houter_lt :
      ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * x ^ (-(1 / 2 : ℝ)) + 2 * (1 - x) ^ (-(1 / 2 : ℝ))) ∂volume < ⊤ := by
    have hnn :
        ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          0 ≤ 2 * x ^ (-(1 / 2 : ℝ)) + 2 * (1 - x) ^ (-(1 / 2 : ℝ)) :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦ by
        have hx0 : 0 ≤ x := hx.1.le
        have hx1 : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
        positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum hnn]
    exact ENNReal.ofReal_lt_top
  have htot_lt :
      2 * ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in (Set.Ioo (0 : ℝ) 1)ᶜ, K x y ∂volume ∂volume < ⊤ := by
    refine ENNReal.mul_lt_top (by norm_num) ?_
    have hstep :
        (∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in (Set.Ioo (0 : ℝ) 1)ᶜ, K x y ∂volume ∂volume) ≤
          ∫⁻ x in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * x ^ (-(1 / 2 : ℝ)) + 2 * (1 - x) ^ (-(1 / 2 : ℝ))) ∂volume :=
      setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all volume hinner_le)
    exact hstep.trans_lt houter_lt
  exact (hbound.trans_lt htot_lt).ne

/-- Exact `L^2` translation modulus for the indicator `f = 𝟏_{(0, 1)}` on `ℝ`: for every
`y ∈ (0, 1)`, `(∫ x, |f (x - y) - f x| ^ 2) ^ (1 / 2) = √(2 y)`. -/
theorem rpow_integral_abs_sub_translate_indicator_Ioo_zero_one {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    (∫ x : ℝ,
        |Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (x - y) -
          Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x| ^ (2 : ℝ) ∂volume) ^
        (1 / (2 : ℝ)) =
      Real.sqrt (2 * y) := by
  let f : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hpt :
      (fun x : ℝ ↦ |f (x - y) - f x| ^ (2 : ℝ)) =
        (Set.Ioc 0 y).indicator (fun _ ↦ (1 : ℝ)) +
          (Set.Ico 1 (1 + y)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    simp only [Pi.add_apply]
    by_cases h1 : x ∈ Set.Ioc 0 y <;> by_cases h2 : x ∈ Set.Ico 1 (1 + y)
    · exfalso; linarith [h1.2, h2.1]
    · have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1.1, h1.2.trans_lt hy1⟩
      have hxy : x - y ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ by linarith [h.1, h1.2]
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
      simp only [f, Set.indicator_of_mem hx, Set.indicator_of_notMem hxy, zero_sub, abs_neg,
        abs_one, Real.one_rpow]
    · have hx : x ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ by linarith [h.2, h2.1]
      have hxy : x - y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h2.1, hy1], by linarith [h2.2]⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
      simp only [f, Set.indicator_of_notMem hx, Set.indicator_of_mem hxy, sub_zero, abs_one,
        Real.one_rpow]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · have hxy : x - y ∈ Set.Ioo (0 : ℝ) 1 := by
          have hyx : y < x := by
            by_contra hle
            exact h1 ⟨hx.1, not_lt.mp hle⟩
          exact ⟨sub_pos.mpr hyx, by linarith [hx.2]⟩
        simp only [f, Set.indicator_of_mem hx, Set.indicator_of_mem hxy, sub_self, abs_zero,
          Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
      · have hxy : x - y ∉ Set.Ioo (0 : ℝ) 1 := by
          intro hxy'
          rcases le_or_gt x 0 with hle0 | hgt0
          · linarith [hxy'.1]
          · have hx_ge : 1 ≤ x := not_lt.mp fun hlt ↦ hx ⟨hgt0, hlt⟩
            have h1y : 1 + y ≤ x := by
              by_contra hlt
              exact h2 ⟨hx_ge, not_le.mp hlt⟩
            linarith [hxy'.2]
        simp only [f, Set.indicator_of_notMem hx, Set.indicator_of_notMem hxy, sub_self, abs_zero,
          Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  have hi1 : Integrable ((Set.Ioc 0 y).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := (1 : ℝ))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hi2 : Integrable ((Set.Ico 1 (1 + y)).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (C := (1 : ℝ))
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  have hint_eq : ∫ x : ℝ, |f (x - y) - f x| ^ (2 : ℝ) ∂volume = 2 * y := by
    rw [hpt]
    change ∫ x : ℝ,
      ((Set.Ioc 0 y).indicator (fun _ ↦ (1 : ℝ)) x +
        (Set.Ico 1 (1 + y)).indicator (fun _ ↦ (1 : ℝ)) x) ∂volume = 2 * y
    rw [integral_add hi1 hi2, integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ico, setIntegral_const, setIntegral_const,
      Measure.real_def, Measure.real_def, Real.volume_Ioc, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hint_eq, ← Real.sqrt_eq_rpow]

/-- Sharpness of the translation exponent `1 / 2`: for `f = 𝟏_{(0, 1)}` and any `α > 1 / 2`
and `C : ℝ`, there exists `y ∈ (0, 1)` where the `L^2` translation modulus of `f` strictly exceeds
`C * ‖y‖ ^ α`. -/
theorem not_exists_gt_half_rate_indicator_Ioo_zero_one {C α : ℝ} (hα : 1 / 2 < α) :
    ∃ y ∈ Set.Ioo (0 : ℝ) 1,
      C * ‖y‖ ^ α <
        (∫ x : ℝ,
            |Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (x - y) -
              Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x| ^ (2 : ℝ) ∂volume) ^
          (1 / (2 : ℝ)) := by
  have hδ : 0 < α - 1 / 2 := sub_pos.mpr hα
  set K : ℝ := max C 1
  have hpow_tend : Tendsto (fun y : ℝ ↦ y ^ (α - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ y ^ (α - 1 / 2)) 0 :=
      (Real.continuous_rpow_const hδ.le).continuousAt
    have ht : Tendsto (fun y : ℝ ↦ y ^ (α - 1 / 2)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (α - 1 / 2))) :=
      hcont.tendsto
    rw [Real.zero_rpow hδ.ne'] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  obtain ⟨y, hy0, hy1, hylt⟩ : ∃ y : ℝ, 0 < y ∧ y < 1 ∧ K * y ^ (α - 1 / 2) < Real.sqrt 2 := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    have hlt_ev : ∀ᶠ y in 𝓝[>] (0 : ℝ), K * y ^ (α - 1 / 2) < Real.sqrt 2 :=
      (hpow_tend.const_mul K).eventually (gt_mem_nhds (by
        simpa only [mul_zero] using Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
    obtain ⟨y, hy_mem, hy_lt⟩ := Filter.nonempty_of_mem (Filter.inter_mem hIoo hlt_ev)
    exact ⟨y, hy_mem.1, hy_mem.2, hy_lt⟩
  refine ⟨y, ⟨hy0, hy1⟩, ?_⟩
  rw [rpow_integral_abs_sub_translate_indicator_Ioo_zero_one hy0 hy1,
    Real.norm_of_nonneg hy0.le, Real.sqrt_mul zero_le_two]
  simp_rw [Real.sqrt_eq_rpow]
  have hsplit : y ^ α = y ^ (1 / 2 : ℝ) * y ^ (α - 1 / 2) := by
    rw [← Real.rpow_add hy0]; ring_nf
  calc C * y ^ α ≤ K * y ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy0.le _)
    _ = (K * y ^ (α - 1 / 2)) * y ^ (1 / 2 : ℝ) := by rw [hsplit]; ring
    _ < (2 : ℝ) ^ (1 / (2 : ℝ)) * y ^ (1 / 2 : ℝ) := by
        refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hy0 _)
        simpa only [Real.sqrt_eq_rpow, one_div] using hylt

/-- The fractional Sobolev function `𝟏_{(0, 1)} ∈ W^{1/4, 2}(ℝ)` does not belong to `W^{1,2}(ℝ)`:
no `u : W1p volume ⊤ 2` has value a.e. equal to `𝟏_{(0, 1)}`. -/
theorem not_exists_w1p_ae_eq_indicator_Ioo_zero_one :
    ¬ ∃ u : W1p (volume : Measure ℝ) ⊤ 2,
      W1p.value u =ᵐ[volume] Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
  rintro ⟨u, hu⟩
  let f : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  obtain ⟨y, _, hy⟩ := not_exists_gt_half_rate_indicator_Ioo_zero_one (C := ‖W1p.gradient u‖)
    (α := 1) (by norm_num)
  have hbound := TauCeti.W1p.rpow_integral_abs_value_sub_le ENNReal.ofNat_ne_top u y
  have hshift : (fun x : ℝ ↦ W1p.value u (x - y)) =ᵐ[volume] fun x : ℝ ↦ f (x - y) := by
    have hcomp := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae_eq_comp hu
    simpa only [Function.comp_def, ← sub_eq_add_neg] using hcomp
  have heq :
      ∫ x : ℝ, |W1p.value u (x - y) - W1p.value u x| ^ (2 : ℝ) ∂volume =
        ∫ x : ℝ, |f (x - y) - f x| ^ (2 : ℝ) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hu, hshift] with x hx1 hx2
    rw [hx1, hx2]
  simp only [ENNReal.toReal_ofNat] at hbound
  rw [heq] at hbound
  simp only [Real.rpow_one] at hy
  linarith

end Witnesses

end MeasureTheory
