/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Polar Rearrangements, Radial Bathtub Principle, and Weighted Power-Moment Embeddings

This module develops polar-coordinate formulas for symmetric decreasing rearrangements, a general
bathtub inequality for radially nondecreasing weights on finite-dimensional real normed spaces,
exact decreasing-rearrangement evaluations for radial power-law weights, and the sharp Lorentz
space embeddings for weighted power moments. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Radial power-substitution measure identity**:
   The pushforward of `ρ ↦ ENNReal.ofReal (c * d * ρ ^ (d - 1)) dρ` on `(0, ∞)` under
   `ρ ↦ c * ρ ^ d` (`c > 0`, `1 ≤ d`) is `volume.restrict (Set.Ioi 0)`.
2. **Polar-coordinate decreasing rearrangement integral**:
   For an additive Haar measure `μ` on a nontrivial `d`-dimensional real normed space `E` with
   `ω_d = μ.real (Metric.ball 0 1)` and any Borel measurable `Φ : ℝ → ℝ≥0∞`,
   `∫⁻ x, Φ ‖x‖ * TauCeti.schwarzRearrangement μ f x ∂μ =`
   `  ∫⁻ t in Set.Ioi 0, Φ ((t / ω_d) ^ (d : ℝ)⁻¹) * μ.decreasingRearrangement f t`.
3. **General radial bathtub principle**:
   For any Borel measurable weight `Φ : ℝ → ℝ≥0∞` nondecreasing on `[0, ∞)` and any `μ`-a.e.
   measurable `f : E → ℝ≥0∞`,
   `∫⁻ x, Φ ‖x‖ * TauCeti.schwarzRearrangement μ f x ∂μ ≤ ∫⁻ x, Φ ‖x‖ * f x ∂μ`,
   with equality whenever `f` is radially nonincreasing everywhere (which also implies
   `Measurable f`).
4. **Weighted power moments and sharp Lorentz embeddings**:
   `PaperLib.MeasureTheory.eWeightedMoment f r p μ :=`
   `  ∫⁻ x, ‖x‖ₑ ^ r * ‖f x‖ₑ ^ p ∂μ`
   satisfies the sharp critical and subcritical embedding
   `eLorentzNorm f (ENNReal.ofReal (d * p / (d + r))) (ENNReal.ofReal p) μ ≤`
   `  ENNReal.ofReal (ω_d ^ (r / (d * p))) * eWeightedMoment f r p μ ^ (1 / p)`
   for `1 < p < ∞` and `r > 0`, with equality when `‖f ·‖ₑ` is radially nonincreasing,
   together with the complementary critical source estimate
   `∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal (ω_d ^ ((p - 1) / p)) *`
   `  eLorentzNorm (fun x ↦ ENNReal.ofReal (‖x‖ ^ (d * (p - 1) / p)) * ‖f x‖ₑ)`
   `    (ENNReal.ofReal p) 1 μ`.

## Main definitions

* `PaperLib.MeasureTheory.eWeightedMoment`: extended weighted power moment functional.

## Main results

* `PaperLib.MeasureTheory.map_measure_radial_pow_eq`,
  `PaperLib.MeasureTheory.setLIntegral_Ioi_eq_radial_pow`: radial power-substitution pushforward
  and lower integral identity on `(0, ∞)`.
* `PaperLib.MeasureTheory.lintegral_radial_mul_schwarzRearrangement_eq`: exact polar-coordinate
  formula for radial weights paired with `TauCeti.schwarzRearrangement μ f`.
* `PaperLib.MeasureTheory.lintegral_radial_mono_mul_schwarzRearrangement_le`: bathtub inequality
  for radially nondecreasing weights.
* `PaperLib.MeasureTheory.measurable_of_radial_antitone`: Borel measurability of everywhere
  radially nonincreasing functions `E → ℝ≥0∞`.
* `PaperLib.MeasureTheory.lintegral_radial_mul_schwarzRearrangement_eq_self`: equality when the
  integrand is radially nonincreasing.
* `PaperLib.MeasureTheory.decreasingRearrangement_norm_rpow_neg`: exact formula for
  `(‖·‖ ^ (-α))*`.
* `PaperLib.MeasureTheory.eWeightedMoment_zero`,
  `PaperLib.MeasureTheory.eWeightedMoment_zero_measure`,
  `PaperLib.MeasureTheory.eWeightedMoment_congr_ae`,
  `PaperLib.MeasureTheory.eWeightedMoment_mono_ae`,
  `PaperLib.MeasureTheory.eWeightedMoment_neg`,
  `PaperLib.MeasureTheory.eWeightedMoment_const_smul`: basic semantic interface for
  `eWeightedMoment`.
* `PaperLib.MeasureTheory.eLorentzNorm_le_mul_eWeightedMoment_rpow`,
  `PaperLib.MeasureTheory.eLorentzNorm_eq_mul_eWeightedMoment_rpow`: sharp moment-to-Lorentz
  embedding and equality condition.
* `PaperLib.MeasureTheory.lintegral_enorm_le_mul_eLorentzNorm_weighted`: complementary critical
  source Lorentz estimate.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics, vol. 14,
  American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/014`.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics, vol. 249,
  Springer, New York, 2014, `doi:10.1007/978-1-4939-1194-3`.

## Tags

Lorentz space, Schwarz rearrangement, decreasing rearrangement, bathtub principle, weighted moment
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ENNReal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section RadialMeasureSubst

private lemma pow_le_iff_le_rpow_inv {c b ρ : ℝ} {d : ℕ}
    (hc : 0 < c) (hb : 0 < b) (hρ : 0 ≤ ρ) (hd : 1 ≤ d) :
    c * ρ ^ d ≤ b ↔ ρ ≤ (b / c) ^ (d : ℝ)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [← le_div_iff₀' hc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := Real.rpow_le_rpow (pow_nonneg hρ d) h (inv_pos.mpr hd_pos).le
    rw [← Real.rpow_natCast ρ d, ← Real.rpow_mul hρ, mul_inv_cancel₀ hd_pos.ne',
      Real.rpow_one] at h1
    exact h1
  · have h1 := Real.rpow_le_rpow hρ h hd_pos.le
    rw [Real.rpow_natCast ρ d, Real.rpow_inv_rpow (div_pos hb hc).le hd_pos.ne'] at h1
    exact h1

private lemma measure_radial_pow_preimage_Iic {c b : ℝ} (hc : 0 < c) {d : ℕ} (hd : 1 ≤ d) :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity
        fun ρ ↦ ENNReal.ofReal (c * d * ρ ^ (d - 1)))
      ((fun ρ : ℝ ↦ c * ρ ^ d) ⁻¹' Iic b) =
      volume.restrict (Ioi (0 : ℝ)) (Iic b) := by
  set φ : ℝ → ℝ := fun ρ ↦ c * ρ ^ d
  have hφ : Measurable φ := by fun_prop
  have hs_gt : (-1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ (d - 1 : ℕ) := Nat.cast_nonneg _
    linarith
  rcases le_or_gt b 0 with hb | hb
  · have hempty₁ : Ioi (0 : ℝ) ∩ φ ⁻¹' Iic b = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ρ ⟨(hρ : 0 < ρ), (hle : c * ρ ^ d ≤ b)⟩ ↦
        (hle.trans hb).not_gt (mul_pos hc (pow_pos hρ d))
    have hempty₂ : Iic b ∩ Ioi (0 : ℝ) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ρ ⟨hle, hρ⟩ ↦ (hρ.trans_le hle).not_ge hb
    rw [withDensity_apply _ (hφ measurableSet_Iic), ← lintegral_indicator (hφ measurableSet_Iic),
      ← lintegral_indicator measurableSet_Ioi, indicator_indicator, hempty₁, indicator_empty,
      lintegral_zero, Measure.restrict_apply measurableSet_Iic, hempty₂, measure_empty]
  · set R : ℝ := (b / c) ^ (d : ℝ)⁻¹
    have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hb hc) _
    have hinter₁ : φ ⁻¹' Iic b ∩ Ioi (0 : ℝ) = Ioc 0 R := by
      ext ρ
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc, φ]
      refine ⟨fun ⟨hle, hρ⟩ ↦ ⟨hρ, (pow_le_iff_le_rpow_inv hc hb hρ.le hd).1 hle⟩,
        fun ⟨hρ, hle⟩ ↦ ⟨(pow_le_iff_le_rpow_inv hc hb hρ.le hd).2 hle, hρ⟩⟩
    have hinter₂ : Iic b ∩ Ioi (0 : ℝ) = Ioc 0 b := by
      ext t; simp [and_comm]
    have hae_eq : volume.restrict (Ioc (0 : ℝ) R) = volume.restrict (Ioo (0 : ℝ) R) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have hint_eq : ∫⁻ ρ in Ioc (0 : ℝ) R, ENNReal.ofReal (c * d * ρ ^ (d - 1)) =
        ENNReal.ofReal b := by
      have hpt : ∀ ρ : ℝ, ENNReal.ofReal (c * d * ρ ^ (d - 1)) =
          ENNReal.ofReal (c * d) * ENNReal.ofReal (ρ ^ ((d - 1 : ℕ) : ℝ)) := fun ρ ↦ by
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast]
      simp_rw [hpt]
      rw [hae_eq, lintegral_const_mul _ (by fun_prop),
        TauCeti.lintegral_ofReal_rpow_Ioo hs_gt hR.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : ((d - 1 : ℕ) : ℝ) + 1 = d := by
        have : d - 1 + 1 = d := Nat.sub_add_cancel hd
        exact_mod_cast this
      rw [hexp, show R ^ (d : ℝ) = b / c from Real.rpow_inv_rpow (div_pos hb hc).le
        (Nat.cast_ne_zero.mpr (by omega))]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [withDensity_apply _ (hφ measurableSet_Iic),
      Measure.restrict_restrict (hφ measurableSet_Iic), hinter₁, hint_eq,
      Measure.restrict_apply measurableSet_Iic, hinter₂, Real.volume_Ioc, sub_zero]

/-- Pushforward of the radial Jacobian measure `c * d * ρ ^ (d - 1) dρ` on `(0, ∞)` under
`ρ ↦ c * ρ ^ d` (`c > 0`, `1 ≤ d`) equals Lebesgue measure on `(0, ∞)`. -/
theorem map_measure_radial_pow_eq {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : 1 ≤ d) :
    Measure.map (fun ρ : ℝ ↦ c * ρ ^ d)
        ((volume.restrict (Ioi (0 : ℝ))).withDensity
          fun ρ ↦ ENNReal.ofReal (c * d * ρ ^ (d - 1))) =
      volume.restrict (Ioi (0 : ℝ)) := by
  set φ : ℝ → ℝ := fun ρ ↦ c * ρ ^ d
  set μ₀ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity
    fun ρ ↦ ENNReal.ofReal (c * d * ρ ^ (d - 1))
  have hφ : Measurable φ := by fun_prop
  refine (Measure.ext_of_Ioc (volume.restrict (Ioi (0 : ℝ))) (Measure.map φ μ₀)
    fun a b hab ↦ ?_).symm
  have ha_eq : Measure.map φ μ₀ (Iic a) = volume.restrict (Ioi (0 : ℝ)) (Iic a) := by
    rw [Measure.map_apply hφ measurableSet_Iic]
    exact measure_radial_pow_preimage_Iic hc hd
  have hb_eq : Measure.map φ μ₀ (Iic b) = volume.restrict (Ioi (0 : ℝ)) (Iic b) := by
    rw [Measure.map_apply hφ measurableSet_Iic]
    exact measure_radial_pow_preimage_Iic hc hd
  have ha_fin : volume.restrict (Ioi (0 : ℝ)) (Iic a) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Iic]
    have hsub : Iic a ∩ Ioi (0 : ℝ) ⊆ Ioc 0 (max a 0) := fun x ⟨hxa, hx0⟩ ↦
      ⟨hx0, hxa.trans (le_max_left a 0)⟩
    exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsub)
  have hsdiff : Iic b \ Iic a = Ioc a b := by
    ext x; simp [and_comm]
  rw [← hsdiff, measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet
      ha_fin,
    measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet
      (ha_eq ▸ ha_fin),
    ha_eq, hb_eq]

/-- Substitution `t = c * ρ ^ d` (`c > 0`, `1 ≤ d`) in a lower integral over `(0, ∞)`. -/
theorem setLIntegral_Ioi_eq_radial_pow {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), f t =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (c * d * ρ ^ (d - 1)) * f (c * ρ ^ d) := by
  have hφ : Measurable fun ρ : ℝ ↦ c * ρ ^ d := by fun_prop
  conv_lhs =>
    rw [← map_measure_radial_pow_eq hc hd, lintegral_map hf hφ,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _
        (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [Pi.mul_apply]

end RadialMeasureSubst

section PolarRearrangement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [BorelSpace E] [Nontrivial E] in
private lemma unitBall_volume_pos (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < μ.real (ball (0 : E) 1) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne

omit [BorelSpace E] [Nontrivial E] in
private lemma unitBall_volume_eq_ofReal (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (ball (0 : E) 1) = ENNReal.ofReal (μ.real (ball (0 : E) 1)) :=
  (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm

private lemma lintegral_radial_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : E, F ‖x‖ ∂μ =
      ENNReal.ofReal (Module.finrank ℝ E * μ.real (ball (0 : E) 1)) *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) * F ρ := by
  set d : ℕ := Module.finrank ℝ E
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun x : E ↦ F ‖x‖)
    (hF.comp measurable_norm)]
  have hsphere : ∀ u : sphere (0 : E) 1,
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) * F ‖ρ • (u : E)‖) =
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) * F ρ := fun u ↦
    setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : ρ ∈ Ioi (0 : ℝ)) ↦ by
      have hn : ‖ρ • (u : E)‖ = ρ := by
        simp [norm_smul, norm_eq_of_mem_sphere u, Real.norm_of_nonneg hρ.le]
      rw [hn]
  rw [lintegral_congr hsphere, lintegral_const,
    ← ENNReal.ofReal_toReal (measure_ne_top μ.toSphere univ), ← measureReal_def,
    Measure.toSphere_real_apply_univ, mul_comm]

private lemma schwarzRearrangement_eq_decreasingRearrangement (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ≥0∞) (x : E) :
    TauCeti.schwarzRearrangement μ f x =
      μ.decreasingRearrangement f (μ.real (ball (0 : E) 1) * ‖x‖ ^ Module.finrank ℝ E) := by
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [TauCeti.lt_schwarzRearrangement_iff, μ.lt_decreasingRearrangement_iff]
  have hball : μ (ball (0 : E) ‖x‖) =
      ENNReal.ofReal (μ.real (ball (0 : E) 1) * ‖x‖ ^ Module.finrank ℝ E) := by
    rw [μ.addHaar_ball 0 (norm_nonneg x), unitBall_volume_eq_ofReal μ,
      ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg x) _), mul_comm]
  rw [hball]

/-- Exact polar-coordinate evaluation of `∫⁻ x, Φ ‖x‖ * TauCeti.schwarzRearrangement μ f x ∂μ` in
terms of the one-dimensional decreasing rearrangement `μ.decreasingRearrangement f` on `(0, ∞)`. -/
theorem lintegral_radial_mul_schwarzRearrangement_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) (f : E → ℝ≥0∞) :
    ∫⁻ x, Φ ‖x‖ * TauCeti.schwarzRearrangement μ f x ∂μ =
      ∫⁻ t in Ioi (0 : ℝ),
        Φ ((t / μ.real (ball (0 : E) 1)) ^ (Module.finrank ℝ E : ℝ)⁻¹) *
          μ.decreasingRearrangement f t := by
  set d : ℕ := Module.finrank ℝ E
  set ω : ℝ := μ.real (ball (0 : E) 1)
  have hd : 1 ≤ d := Module.finrank_pos
  have hω : 0 < ω := unitBall_volume_pos μ
  have hpt : (fun x : E ↦ Φ ‖x‖ * TauCeti.schwarzRearrangement μ f x) =
      fun x : E ↦ Φ ‖x‖ * μ.decreasingRearrangement f (ω * ‖x‖ ^ d) :=
    funext fun x ↦ by rw [schwarzRearrangement_eq_decreasingRearrangement μ f x]
  rw [hpt]
  set F : ℝ → ℝ≥0∞ := fun ρ ↦ Φ ρ * μ.decreasingRearrangement f (ω * ρ ^ d)
  have hF : Measurable F :=
    hΦ.mul ((μ.measurable_decreasingRearrangement f).comp (by fun_prop))
  rw [lintegral_radial_eq μ hF, ← lintegral_const_mul _ (by fun_prop)]
  set G : ℝ → ℝ≥0∞ := fun t ↦
    Φ ((t / ω) ^ (d : ℝ)⁻¹) * μ.decreasingRearrangement f t
  have hG : Measurable G :=
    (hΦ.comp ((measurable_id.div_const ω).pow_const _)).mul
      (μ.measurable_decreasingRearrangement f)
  rw [setLIntegral_Ioi_eq_radial_pow hω hd hG]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : ρ ∈ Ioi (0 : ℝ)) ↦ ?_
  have hrad : ((ω * ρ ^ d) / ω) ^ (d : ℝ)⁻¹ = ρ := by
    rw [mul_div_cancel_left₀ _ hω.ne', ← Real.rpow_natCast,
      Real.rpow_rpow_inv hρ.le (Nat.cast_ne_zero.mpr (by omega))]
  have hjac : ENNReal.ofReal (d * ω) * ENNReal.ofReal (ρ ^ (d - 1)) =
      ENNReal.ofReal (ω * d * ρ ^ (d - 1)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  dsimp [F, G]
  rw [hrad, ← mul_assoc, ← mul_assoc, hjac]
  ring

omit [Nontrivial E] in
private lemma schwarzRearrangement_lt_eq_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ≥0∞) (s : ℝ) {R : ℝ} (hR : μ (ball (0 : E) R) = μ {x | ENNReal.ofReal s < f x}) :
    {x | ENNReal.ofReal s < TauCeti.schwarzRearrangement μ f x} = ball (0 : E) R := by
  rw [TauCeti.setOf_lt_schwarzRearrangement]
  change {x | μ (ball (0 : E) ‖x‖) < μ {x | ENNReal.ofReal s < f x}} = ball (0 : E) R
  rw [← hR]
  exact μ.setOf_addHaar_ball_norm_lt_addHaar_ball R

/-- **Radial bathtub rearrangement principle**: for any function `Φ : ℝ → ℝ≥0∞` that is
nondecreasing on `[0, ∞)` (`0 ≤ r₁ ≤ r₂ → Φ r₁ ≤ Φ r₂`) and any `μ`-a.e. measurable function
`f : E → ℝ≥0∞`, replacing `f` by `TauCeti.schwarzRearrangement μ f` can only decrease the
`Φ ‖x‖`-weighted integral over `E`. -/
theorem lintegral_radial_mono_mul_schwarzRearrangement_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : ℝ → ℝ≥0∞} (hΦ_meas : Measurable Φ)
    (hΦ_mono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → Φ r₁ ≤ Φ r₂)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, Φ ‖x‖ * TauCeti.schwarzRearrangement μ f x ∂μ ≤
      ∫⁻ x, Φ ‖x‖ * f x ∂μ := by
  -- Step 1: reduce via the two-function layer-cake representation to superlevel intersections.
  set fS := TauCeti.schwarzRearrangement μ f
  rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ
      (f := fun x : E ↦ Φ ‖x‖) (g := fS)
      (hΦ_meas.comp measurable_norm).aemeasurable
      (TauCeti.measurable_schwarzRearrangement μ f).aemeasurable,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ
      (f := fun x : E ↦ Φ ‖x‖) (g := f)
      (hΦ_meas.comp measurable_norm).aemeasurable hf]
  refine lintegral_mono fun s ↦ lintegral_mono fun t ↦ ?_
  set A : Set E := {x | ENNReal.ofReal t < Φ ‖x‖}
  set B : Set E := {x | ENNReal.ofReal s < f x}
  set B' : Set E := {x | ENNReal.ofReal s < fS x}
  have hB_eq : μ B' = μ B := TauCeti.addHaar_setOf_lt_schwarzRearrangement μ f _
  rcases eq_empty_or_nonempty B' with hB'0 | ⟨_, _⟩
  · simp [hB'0]
  -- Step 2: compare `μ (A ∩ B')` and `μ (A ∩ B)` according to whether `μ B = ∞` or `μ B < ∞`.
  rcases eq_or_ne (μ B) ∞ with hm_top | hm_fin
  · rcases eq_or_ne (μ (A ∩ B')) 0 with h0 | hpos
    · simp [h0]
    obtain ⟨x₁, hx₁A, _⟩ := nonempty_of_measure_ne_zero hpos
    have hAc_sub : Aᶜ ⊆ closedBall (0 : E) ‖x₁‖ := by
      intro y hy
      rw [mem_compl_iff, mem_ofPred_eq, not_lt] at hy
      rw [mem_closedBall_zero_iff]
      by_contra hlt; push Not at hlt
      exact ((hx₁A : ENNReal.ofReal t < Φ ‖x₁‖).trans_le
        (hΦ_mono (norm_nonneg x₁) hlt.le)).not_ge hy
    have hAc_fin : μ Aᶜ ≠ ∞ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono hAc_sub)
    have hB_sub : B ⊆ (A ∩ B) ∪ Aᶜ := fun y hy ↦ by
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨hyA, hy⟩
      · exact Or.inr hyA
    have hAB_top : μ (A ∩ B) = ∞ := by
      by_contra hfin
      have hlt : μ B < ∞ := (measure_mono hB_sub).trans_lt
        ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin,
          lt_top_iff_ne_top.mpr hAc_fin⟩))
      exact hm_top.not_lt hlt
    rw [hAB_top]
    exact le_top
  · obtain ⟨R, _, hR⟩ := μ.exists_nonneg_addHaar_ball_eq hm_fin
    have hB'_ball : B' = ball (0 : E) R := schwarzRearrangement_lt_eq_ball μ f s hR
    rcases eq_or_ne (μ (A ∩ B')) 0 with h0 | hpos
    · simp [h0]
    obtain ⟨x₁, hx₁A, hx₁B'⟩ := nonempty_of_measure_ne_zero hpos
    have hAc_sub : Aᶜ ⊆ B' := by
      intro y hy
      rw [mem_compl_iff, mem_ofPred_eq, not_lt] at hy
      rw [hB'_ball, mem_ball_zero_iff]
      by_contra hle; push Not at hle
      have hlt1 : ENNReal.ofReal t < Φ ‖x₁‖ := hx₁A
      have hle2 : Φ ‖x₁‖ ≤ Φ ‖y‖ := by
        refine hΦ_mono (norm_nonneg x₁) ?_
        rw [hB'_ball, mem_ball_zero_iff] at hx₁B'
        exact (hx₁B'.trans_le hle).le
      exact (hlt1.trans_le hle2).not_ge hy
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const (hΦ_meas.comp measurable_norm)
    have hsdiff1 : B' \ A = Aᶜ := by
      rw [Set.sdiff_eq, inter_comm]
      exact inter_eq_left.mpr hAc_sub
    have hle_c : μ (B \ A) ≤ μ (B' \ A) := by
      rw [hsdiff1]; exact measure_mono (Set.sdiff_subset_compl B A)
    have hfin_c : μ (B \ A) ≠ ∞ :=
      ne_top_of_le_ne_top hm_fin (measure_mono Set.sdiff_subset)
    have hsum : μ (A ∩ B') + μ (B \ A) ≤ μ (A ∩ B) + μ (B \ A) := by
      calc μ (A ∩ B') + μ (B \ A)
          ≤ μ (A ∩ B') + μ (B' \ A) := add_le_add_right hle_c _
        _ = μ B' := by rw [inter_comm]; exact measure_inter_add_sdiff B' hA_meas
        _ = μ B := hB_eq
        _ = μ (A ∩ B) + μ (B \ A) := by
          rw [inter_comm]; exact (measure_inter_add_sdiff₀ B hA_meas.nullMeasurableSet).symm
    exact ENNReal.le_of_add_le_add_right hfin_c hsum

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Any everywhere radially nonincreasing function `f : E → ℝ≥0∞` on a nontrivial normed space `E`
factors through an antitone function of `‖x‖` and is therefore Borel measurable. -/
theorem measurable_of_radial_antitone {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [OpensMeasurableSpace E'] [Nontrivial E']
    {f : E' → ℝ≥0∞} (hf_anti : ∀ ⦃x y : E'⦄, ‖x‖ ≤ ‖y‖ → f y ≤ f x) :
    Measurable f := by
  obtain ⟨z, hz⟩ := exists_ne (0 : E')
  set u : E' := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  set φ : ℝ → ℝ≥0∞ := fun r ↦ f (max r 0 • u)
  have hφ_anti : Antitone φ := fun r₁ r₂ h₁₂ ↦ hf_anti <| by
    simp only [norm_smul, hu, mul_one, Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max_right 0 h₁₂
  have hf_eq : f = fun x ↦ φ ‖x‖ := funext fun x ↦ by
    have hnorm : ‖max ‖x‖ 0 • u‖ = ‖x‖ := by
      simp [norm_smul, hu]
    exact le_antisymm (hf_anti hnorm.le) (hf_anti hnorm.ge)
  rw [hf_eq]
  exact hφ_anti.measurable.comp measurable_norm

/-- **Radial anti-monotonicity self-rearrangement**: if `f : E → ℝ≥0∞` satisfies
`‖x‖ ≤ ‖y‖ → f y ≤ f x` everywhere, then for every measurable `Φ : ℝ → ℝ≥0∞`,
`∫⁻ x, Φ ‖x‖ * TauCeti.schwarzRearrangement μ f x ∂μ = ∫⁻ x, Φ ‖x‖ * f x ∂μ`. -/
theorem lintegral_radial_mul_schwarzRearrangement_eq_self (μ : Measure E) [μ.IsAddHaarMeasure]
    {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) {f : E → ℝ≥0∞}
    (hf_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → f y ≤ f x) :
    ∫⁻ x, Φ ‖x‖ * TauCeti.schwarzRearrangement μ f x ∂μ =
      ∫⁻ x, Φ ‖x‖ * f x ∂μ := by
  -- Step 1: deduce Borel measurability of `f` from radial anti-monotonicity along a unit vector.
  have hf_meas : Measurable f := measurable_of_radial_antitone hf_anti
  -- Step 2: show `B = {f > s}` and `B' = {f♯ > s}` agree `μ`-a.e. for each `s`.
  rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ
      (f := fun x : E ↦ Φ ‖x‖) (g := TauCeti.schwarzRearrangement μ f)
      (hΦ.comp measurable_norm).aemeasurable
      (TauCeti.measurable_schwarzRearrangement μ f).aemeasurable,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ
      (f := fun x : E ↦ Φ ‖x‖) (g := f)
      (hΦ.comp measurable_norm).aemeasurable hf_meas.aemeasurable]
  refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
  set A : Set E := {x | ENNReal.ofReal t < Φ ‖x‖}
  set B : Set E := {x | ENNReal.ofReal s < f x}
  set B' : Set E := {x | ENNReal.ofReal s < TauCeti.schwarzRearrangement μ f x}
  suffices hBB' : B =ᵐ[μ] B' from measure_congr (EventuallyEqSet.rfl.inter hBB'.symm)
  have hdown : ∀ ⦃x y : E⦄, y ∈ B → ‖x‖ ≤ ‖y‖ → x ∈ B := fun x y hy hxy ↦
    lt_of_lt_of_le hy (hf_anti hxy)
  rcases eq_empty_or_nonempty B with hB0 | ⟨_, _⟩
  · have hB'0 : B' = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      change ENNReal.ofReal s < TauCeti.schwarzRearrangement μ f x at hx
      rw [TauCeti.lt_schwarzRearrangement_iff] at hx
      change μ (ball (0 : E) ‖x‖) < μ B at hx
      rw [hB0, measure_empty] at hx
      exact not_lt_zero hx
    rw [hB0, hB'0]
  rcases eq_or_ne (μ B) ∞ with hm_top | hm_fin
  · have hB_univ : B = univ := eq_univ_iff_forall.mpr fun x ↦ by
      by_contra hx
      have hsub : B ⊆ closedBall (0 : E) ‖x‖ := fun y hy ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hle; push Not at hle
        exact hx (hdown hy hle.le)
      have hlt : μ B < ∞ := (measure_mono hsub).trans_lt (measure_closedBall_lt_top (μ := μ))
      exact hm_top.not_lt hlt
    have hB'_univ : B' = univ := eq_univ_iff_forall.mpr fun x ↦ by
      change ENNReal.ofReal s < TauCeti.schwarzRearrangement μ f x
      rw [TauCeti.lt_schwarzRearrangement_iff]
      change μ (ball (0 : E) ‖x‖) < μ B
      rw [hB_univ, measure_univ_of_isAddLeftInvariant]
      exact measure_ball_lt_top
    rw [hB_univ, hB'_univ]
  · obtain ⟨R, hR0, hR⟩ := μ.exists_nonneg_addHaar_ball_eq hm_fin
    have hB'_ball : B' = ball (0 : E) R := schwarzRearrangement_lt_eq_ball μ f s hR
    have hB_sub : B ⊆ closedBall (0 : E) R := fun y hy ↦ by
      rw [mem_closedBall_zero_iff]; by_contra hlt; push Not at hlt
      have hsub : ball (0 : E) ‖y‖ ⊆ B := fun x hx ↦ hdown hy (mem_ball_zero_iff.mp hx).le
      have hlt_meas : μ (ball (0 : E) R) < μ (ball (0 : E) ‖y‖) :=
        (μ.addHaar_ball_lt_addHaar_ball_iff 0 hR0).mpr hlt
      exact ((hlt_meas.trans_le (measure_mono hsub)).trans_eq hR.symm).false
    have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hf_meas
    rw [hB'_ball]
    exact (μ.ae_eq_closedBall_of_subset_of_measure_eq hB_meas.nullMeasurableSet hB_sub
      (hR.symm.trans (μ.addHaar_closedBall_eq_addHaar_ball 0 R).symm)).trans
      (μ.addHaar_closedBall_ae_eq_ball 0 R)

private lemma eq_of_forall_ofReal_lt_iff {a b : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → (ENNReal.ofReal r < a ↔ ENNReal.ofReal r < b)) : a = b :=
  le_antisymm
    (ENNReal.le_of_forall_pos_nnreal_lt fun r hr ha ↦
      ENNReal.ofReal_coe_nnreal ▸ ((h r hr).1 (ENNReal.ofReal_coe_nnreal.symm ▸ ha)).le)
    (ENNReal.le_of_forall_pos_nnreal_lt fun r hr hb ↦
      ENNReal.ofReal_coe_nnreal ▸ ((h r hr).2 (ENNReal.ofReal_coe_nnreal.symm ▸ hb)).le)

/-- Decreasing rearrangement of the radial power weight `x ↦ ‖x‖ ^ (-α)` (`α > 0`) on `E`:
for every `t > 0`, `(‖·‖ ^ (-α))* t = (μ.real (ball 0 1) / t) ^ (α / dim E)`. -/
theorem decreasingRearrangement_norm_rpow_neg (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    μ.decreasingRearrangement (fun x : E ↦ ENNReal.ofReal (‖x‖ ^ (-α))) t =
      ENNReal.ofReal ((μ.real (ball (0 : E) 1) / t) ^ (α / Module.finrank ℝ E)) := by
  set d : ℕ := Module.finrank ℝ E
  set ω : ℝ := μ.real (ball (0 : E) 1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hω : 0 < ω := unitBall_volume_pos μ
  refine eq_of_forall_ofReal_lt_iff fun c hc ↦ ?_
  rw [μ.lt_decreasingRearrangement_iff,
    ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (div_pos hω ht) _)]
  set R : ℝ := c ^ (-α⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos hc _
  have hset : {y : E | ENNReal.ofReal c < ENNReal.ofReal (‖y‖ ^ (-α))} =
      ball (0 : E) R \ {0} := by
    ext y
    rw [Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq, mem_ball_zero_iff,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [Real.zero_rpow (neg_ne_zero.mpr hα.ne'), not_lt.mpr hc.le]
    · have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hc_eq : c = R ^ (-α) := by
        rw [← Real.rpow_mul hc.le, neg_mul_neg, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      rw [hc_eq]
      refine ⟨fun hlt ↦ ⟨?_, hy⟩, fun ⟨hlt, _⟩ ↦
        Real.rpow_lt_rpow_of_neg hy0 hlt (neg_lt_zero.mpr hα)⟩
      have h1 := Real.rpow_lt_rpow (by positivity) hlt (inv_pos.mpr hα)
      rw [← Real.rpow_mul hy0.le, ← Real.rpow_mul hR.le, neg_mul, mul_inv_cancel₀ hα.ne',
        Real.rpow_neg_one, Real.rpow_neg_one] at h1
      exact (inv_lt_inv₀ hR hy0).mp h1
  have hmeas : μ (ball (0 : E) R \ {0}) = ENNReal.ofReal (ω * c ^ (-d / α)) := by
    rw [measure_sdiff_null (measure_singleton (0 : E)), μ.addHaar_ball 0 hR.le,
      unitBall_volume_eq_ofReal μ, ← ENNReal.ofReal_mul (pow_nonneg hR.le d)]
    congr 1
    rw [mul_comm, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, show (-α⁻¹) * d = -d / α by ring]
  rw [hset, hmeas, ENNReal.ofReal_lt_ofReal_iff (mul_pos hω (Real.rpow_pos_of_pos hc _))]
  have hswap : t < ω * c ^ (-d / α) ↔ c < (ω / t) ^ (α / d) := by
    have hdα : 0 < (d : ℝ) / α := div_pos hd_pos hα
    rw [show (-d / α : ℝ) = -(d / α) by ring, Real.rpow_neg hc.le, ← div_eq_mul_inv,
      lt_div_iff₀ (Real.rpow_pos_of_pos hc _), ← lt_div_iff₀' ht]
    have hpow := Real.rpow_lt_rpow_iff (x := c) (y := (ω / t) ^ (α / d)) hc.le
      (Real.rpow_pos_of_pos (div_pos hω ht) _).le hdα
    rw [← Real.rpow_mul (div_pos hω ht).le,
      show (α / d) * (d / α) = 1 by field_simp, Real.rpow_one] at hpow
    exact hpow
  exact hswap

end PolarRearrangement

section WeightedMoments

/-- The **extended weighted power moment** `M_{r,p}^{(E)}(f) = ∫⁻ x, ‖x‖ₑ ^ r * ‖f x‖ₑ ^ p ∂μ`. -/
def eWeightedMoment {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [ENorm F] (f : E → F) (r p : ℝ) (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ x : E, ‖x‖ₑ ^ r * ‖f x‖ₑ ^ p ∂μ

@[simp]
theorem eWeightedMoment_zero {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [TopologicalSpace F] [ESeminormedAddMonoid F]
    (r : ℝ) {p : ℝ} (hp : 0 < p) (μ : Measure E) :
    eWeightedMoment (0 : E → F) r p μ = 0 := by
  simp [eWeightedMoment, ENNReal.zero_rpow_of_pos hp]

/-- `PaperLib.MeasureTheory.eWeightedMoment` vanishes identically on the zero measure. -/
@[simp]
theorem eWeightedMoment_zero_measure {E F : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [ENorm F] (f : E → F) (r p : ℝ) :
    eWeightedMoment f r p (0 : Measure E) = 0 := by
  simp [eWeightedMoment]

/-- Almost-everywhere norm equality preserves `PaperLib.MeasureTheory.eWeightedMoment`. -/
theorem eWeightedMoment_congr_ae {E F₁ F₂ : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [ENorm F₁] [ENorm F₂] {μ : Measure E} {f : E → F₁} {g : E → F₂}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) (r p : ℝ) :
    eWeightedMoment f r p μ = eWeightedMoment g r p μ := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  simp only [hx]

/-- Pointwise a.e. monotonicity of `PaperLib.MeasureTheory.eWeightedMoment` for `0 ≤ p`. -/
@[gcongr only]
theorem eWeightedMoment_mono_ae {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [ENorm F] {μ : Measure E} {f g : E → F}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (r : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    eWeightedMoment f r p μ ≤ eWeightedMoment g r p μ := by
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hx hp) _

/-- Sign invariance of `PaperLib.MeasureTheory.eWeightedMoment`. -/
@[simp]
theorem eWeightedMoment_neg {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [SeminormedAddCommGroup F] (f : E → F) (r p : ℝ) (μ : Measure E) :
    eWeightedMoment (-f) r p μ = eWeightedMoment f r p μ := by
  simp [eWeightedMoment, eNorm_neg]

/-- Scalar homogeneity of `PaperLib.MeasureTheory.eWeightedMoment` for `0 ≤ p`. -/
theorem eWeightedMoment_const_smul {𝕜 E F : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (c : 𝕜) (f : E → F) (r : ℝ) {p : ℝ} (hp : 0 ≤ p) (μ : Measure E) :
    eWeightedMoment (c • f) r p μ = ‖c‖ₑ ^ p * eWeightedMoment f r p μ := by
  simp only [eWeightedMoment, Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top)]
  refine lintegral_congr fun x ↦ by ring

private lemma eLorentzNorm_rpow_eq_lorentz_enorm {E F : Type*} [MeasurableSpace E] [ENorm F]
    (f : E → F) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (μ : Measure E) :
    eLorentzNorm f (ENNReal.ofReal s) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p / s - 1)) *
        μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ ^ p) t := by
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLorentzNorm_eq_lintegral_rpow f hs0 hp0 ENNReal.ofReal_ne_top μ]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hs.le]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_pos ht,
    ← μ.decreasingRearrangement_rpow (fun x ↦ ‖f x‖ₑ) hp t]
  have halg : ENNReal.ofReal (t ^ (s⁻¹ * p)) * (ENNReal.ofReal t)⁻¹ =
      ENNReal.ofReal (t ^ (p / s - 1)) := by
    rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    congr 1
    rw [Real.rpow_sub ht, Real.rpow_one, mul_comm s⁻¹ p, div_eq_mul_inv p s,
      div_eq_mul_inv (t ^ (p * s⁻¹)) t]
  calc ENNReal.ofReal (t ^ (s⁻¹ * p)) * μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ ^ p) t *
        (ENNReal.ofReal t)⁻¹
      = ENNReal.ofReal (t ^ (s⁻¹ * p)) * (ENNReal.ofReal t)⁻¹ *
          μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ ^ p) t := by ring
    _ = _ := by rw [halg]

private lemma ofReal_norm_rpow_eq_enorm_rpow {E' : Type*} [SeminormedAddGroup E'] {x : E'} {r : ℝ}
    (hr : 0 ≤ r) :
    ENNReal.ofReal (‖x‖ ^ r) = ‖x‖ₑ ^ r := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hr]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma eLorentzNorm_rpow_eq_radial_schwarz {F : Type*} [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) {r p : ℝ} (hr : 0 < r) (hp : 1 < p) :
    eLorentzNorm f
        (ENNReal.ofReal (Module.finrank ℝ E * p / (Module.finrank ℝ E + r)))
        (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal (μ.real (ball (0 : E) 1) ^ (r / Module.finrank ℝ E)) *
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ r) *
          TauCeti.schwarzRearrangement μ (fun y ↦ ‖f y‖ₑ ^ p) x ∂μ := by
  set d : ℕ := Module.finrank ℝ E
  set ω : ℝ := μ.real (ball (0 : E) 1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hω : 0 < ω := unitBall_volume_pos μ
  have hp0 : 0 < p := zero_lt_one.trans hp
  set s : ℝ := d * p / (d + r)
  have hs : 0 < s := by positivity
  have hexp_sr : p / s - 1 = r / d := by
    dsimp [s]; have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp; ring
  have hpol := lintegral_radial_mul_schwarzRearrangement_eq μ
    (f := fun y ↦ ‖f y‖ₑ ^ p) (Φ := fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ r)) (by fun_prop)
  rw [hpol, eLorentzNorm_rpow_eq_lorentz_enorm f hs hp0 μ, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hrpow : ((t / ω) ^ (d : ℝ)⁻¹) ^ r = ω ^ (-(r / d)) * t ^ (r / d) := by
    rw [← Real.rpow_mul (div_pos ht hω).le, Real.div_rpow ht.le hω.le,
      Real.rpow_neg hω.le]
    ring_nf
  rw [hrpow, ENNReal.ofReal_mul (by positivity), hexp_sr, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hω, add_neg_cancel, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

private lemma rpow_inv_ofReal_ball_volume {ω : ℝ} (hω : 0 < ω) {d : ℕ} {r p : ℝ} (hp : 0 < p)
    (X : ℝ≥0∞) :
    (ENNReal.ofReal (ω ^ (r / d)) * X) ^ (1 / p) =
      ENNReal.ofReal (ω ^ (r / (d * p))) * X ^ (1 / p) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hω _), ← Real.rpow_mul hω.le,
    show (r / d) * (1 / p) = r / (d * p) by ring]

/-- **Sharp moment-to-Lorentz embedding**: on a nontrivial `d`-dimensional real normed space
`E` with additive Haar measure `μ`, for `1 < p < ∞`, `r > 0`, and `s_r = d * p / (d + r)`, every
a.e. measurable function `f : E → F` satisfies
`eLorentzNorm f (ENNReal.ofReal s_r) (ENNReal.ofReal p) μ ≤`
`  ENNReal.ofReal (ω_d ^ (r / (d * p))) * eWeightedMoment f r p μ ^ (1 / p)`. -/
theorem eLorentzNorm_le_mul_eWeightedMoment_rpow {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEStronglyMeasurable f μ) {r p : ℝ} (hr : 0 < r) (hp : 1 < p) :
    eLorentzNorm f (ENNReal.ofReal (Module.finrank ℝ E * p / (Module.finrank ℝ E + r)))
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (μ.real (ball (0 : E) 1) ^ (r / (Module.finrank ℝ E * p))) *
        eWeightedMoment f r p μ ^ (1 / p) := by
  have hω : 0 < μ.real (ball (0 : E) 1) := unitBall_volume_pos μ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpol' := eLorentzNorm_rpow_eq_radial_schwarz μ f hr hp
  have hbat := lintegral_radial_mono_mul_schwarzRearrangement_le μ
    (Φ := fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ r)) (by fun_prop)
    (fun r₁ r₂ hr₁ hr₁₂ ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr₁ hr₁₂ hr.le))
    (hf.eNorm.pow_const p)
  have hmoment_eq : (∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ r) * ‖f x‖ₑ ^ p ∂μ) =
      eWeightedMoment f r p μ := by
    dsimp [eWeightedMoment]
    exact lintegral_congr fun x ↦ by rw [ofReal_norm_rpow_eq_enorm_rpow hr.le]
  have hp_ineq : eLorentzNorm f
        (ENNReal.ofReal (Module.finrank ℝ E * p / (Module.finrank ℝ E + r)))
        (ENNReal.ofReal p) μ ^ p ≤
      ENNReal.ofReal (μ.real (ball (0 : E) 1) ^ (r / Module.finrank ℝ E)) *
        eWeightedMoment f r p μ := by
    rw [hpol', ← hmoment_eq]
    gcongr
  have hroot := ENNReal.rpow_le_rpow hp_ineq (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    rpow_inv_ofReal_ball_volume hω hp0] at hroot
  exact hroot

/-- **Equality in the moment-to-Lorentz embedding**: when `‖f ·‖ₑ` is radially nonincreasing
(`‖x‖ ≤ ‖y‖ → ‖f y‖ₑ ≤ ‖f x‖ₑ`), exact equality holds in
`eLorentzNorm_le_mul_eWeightedMoment_rpow`. -/
theorem eLorentzNorm_eq_mul_eWeightedMoment_rpow {F : Type*} [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F)
    (hf_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → ‖f y‖ₑ ≤ ‖f x‖ₑ)
    {r p : ℝ} (hr : 0 < r) (hp : 1 < p) :
    eLorentzNorm f (ENNReal.ofReal (Module.finrank ℝ E * p / (Module.finrank ℝ E + r)))
        (ENNReal.ofReal p) μ =
      ENNReal.ofReal (μ.real (ball (0 : E) 1) ^ (r / (Module.finrank ℝ E * p))) *
        eWeightedMoment f r p μ ^ (1 / p) := by
  have hω : 0 < μ.real (ball (0 : E) 1) := unitBall_volume_pos μ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → (‖f y‖ₑ ^ p) ≤ (‖f x‖ₑ ^ p) := fun x y hxy ↦
    ENNReal.rpow_le_rpow (hf_anti hxy) hp0.le
  have hpol' := eLorentzNorm_rpow_eq_radial_schwarz μ f hr hp
  have hself := lintegral_radial_mul_schwarzRearrangement_eq_self μ
    (Φ := fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ r)) (by fun_prop) hg_anti
  have hmoment_eq : (∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ r) * ‖f x‖ₑ ^ p ∂μ) =
      eWeightedMoment f r p μ := by
    dsimp [eWeightedMoment]
    exact lintegral_congr fun x ↦ by rw [ofReal_norm_rpow_eq_enorm_rpow hr.le]
  have hp_eq : eLorentzNorm f
        (ENNReal.ofReal (Module.finrank ℝ E * p / (Module.finrank ℝ E + r)))
        (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal (μ.real (ball (0 : E) 1) ^ (r / Module.finrank ℝ E)) *
        eWeightedMoment f r p μ := by
    rw [hpol', hself, ← hmoment_eq]
  have hroot := congrArg (fun u : ℝ≥0∞ ↦ u ^ (1 / p)) hp_eq
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    rpow_inv_ofReal_ball_volume hω hp0] at hroot
  exact hroot

/-- **Complementary critical source Lorentz embedding**: for `1 < p < ∞` with conjugate exponent
`p' = p / (p - 1)`,
`∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal (ω_d ^ (1 / p')) *`
`  eLorentzNorm (fun x ↦ ENNReal.ofReal (‖x‖ ^ (d / p')) * ‖f x‖ₑ) (ENNReal.ofReal p) 1 μ`. -/
theorem lintegral_enorm_le_mul_eLorentzNorm_weighted {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x : E, ‖f x‖ₑ ∂μ ≤
      ENNReal.ofReal (μ.real (ball (0 : E) 1) ^ ((p - 1) / p)) *
        eLorentzNorm (fun x : E ↦ ENNReal.ofReal (‖x‖ ^ (Module.finrank ℝ E * (p - 1) / p)) *
          ‖f x‖ₑ) (ENNReal.ofReal p) 1 μ := by
  set d : ℕ := Module.finrank ℝ E
  set ω : ℝ := μ.real (ball (0 : E) 1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hω : 0 < ω := unitBall_volume_pos μ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hexp_pos : 0 < (d : ℝ) * (p - 1) / p := by positivity
  set h : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ ((d : ℝ) * (p - 1) / p)) * ‖f x‖ₑ
  set w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) * (p - 1) / p)))
  have hh_meas : AEMeasurable h μ :=
    ((ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).aemeasurable).mul hf.eNorm
  have hw_meas : AEMeasurable w μ :=
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).aemeasurable
  have h0_null : μ ({0} : Set E) = 0 := measure_singleton (0 : E)
  have hfac : (fun x : E ↦ ‖f x‖ₑ) =ᵐ[μ] fun x : E ↦ h x * w x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0_null] with x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    dsimp [h, w]
    rw [mul_assoc, mul_comm ‖f x‖ₑ, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hxn.le _), ← Real.rpow_add hxn,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hhl := TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul μ hh_meas hw_meas
  have hpol := lintegral_radial_mul_schwarzRearrangement_eq μ
    (f := w) (Φ := fun ρ : ℝ ↦ μ.decreasingRearrangement h (ω * ρ ^ d)) (by fun_prop)
  have hint_eq :
      ∫⁻ x, TauCeti.schwarzRearrangement μ h x * TauCeti.schwarzRearrangement μ w x ∂μ =
        ∫⁻ t in Ioi (0 : ℝ),
          μ.decreasingRearrangement h t * μ.decreasingRearrangement w t := by
    have hcongr1 :
        ∫⁻ x, TauCeti.schwarzRearrangement μ h x * TauCeti.schwarzRearrangement μ w x ∂μ =
          ∫⁻ x, μ.decreasingRearrangement h (ω * ‖x‖ ^ d) *
            TauCeti.schwarzRearrangement μ w x ∂μ :=
      lintegral_congr fun x ↦ by rw [schwarzRearrangement_eq_decreasingRearrangement μ h x]
    rw [hcongr1, hpol]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hrad : ω * ((t / ω) ^ (d : ℝ)⁻¹) ^ d = t := by
      rw [← Real.rpow_natCast, Real.rpow_inv_rpow (div_pos ht hω).le hd_pos.ne',
        mul_div_cancel₀ _ hω.ne']
    rw [hrad]
  have hrhs_eq : (∫⁻ t in Ioi (0 : ℝ),
        μ.decreasingRearrangement h t * μ.decreasingRearrangement w t) =
      ENNReal.ofReal (ω ^ ((p - 1) / p)) * eLorentzNorm h (ENNReal.ofReal p) 1 μ := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    rw [eLorentzNorm_eq_lintegral_rpow h hp_ne0 one_ne_zero ENNReal.one_ne_top μ]
    simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, eNorm_eq_self]
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [decreasingRearrangement_norm_rpow_neg μ hexp_pos ht,
      show (((d : ℝ) * (p - 1) / p) / d) = (p - 1) / p by
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp,
      Real.div_rpow hω.le ht.le, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht _)]
    have hpow : ENNReal.ofReal t ^ p⁻¹ * (ENNReal.ofReal t)⁻¹ =
        (ENNReal.ofReal (t ^ ((p - 1) / p)))⁻¹ := by
      rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_inv_of_pos ht,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _)]
      congr 1
      have hexp : p⁻¹ = 1 - (p - 1) / p := by field_simp; ring
      rw [hexp, Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv, mul_right_comm t,
        mul_inv_cancel₀ ht.ne', one_mul]
    rw [div_eq_mul_inv, ← hpow]
    ring
  exact ((lintegral_congr_ae hfac).trans_le hhl).trans_eq (hint_eq.trans hrhs_eq)

-- Non-vacuity witness on Euclidean space: the annular indicator `1_{B(0, 1) \ B(0, 1/2)}`
-- has strictly positive, finite `eWeightedMoment` for all `d ≥ 1`, `r ∈ ℝ`, and `p > 0`.
example (d : ℕ) [NeZero d] (r : ℝ) {p : ℝ} (hp : 0 < p) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := (ball 0 1 \ ball 0 (1 / 2 : ℝ)).indicator 1
    AEStronglyMeasurable g volume ∧ 0 < eWeightedMoment g r p volume ∧
      eWeightedMoment g r p volume < ∞ := by
  set S : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1 \ ball 0 (1 / 2 : ℝ)
  set g : EuclideanSpace ℝ (Fin d) → ℝ := S.indicator 1
  have hS_meas : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  refine ⟨aestronglyMeasurable_const.indicator hS_meas, ?_, ?_⟩
  · have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 : ℝ) ⊆ ball 0 1 :=
      ball_subset_ball (by norm_num)
    have hlt_meas :
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 : ℝ)) <
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      refine (volume.addHaar_ball_lt_addHaar_ball_iff 0 ?_).mpr (by norm_num)
      positivity
    have hS_pos : 0 < volume S := by
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
      exact tsub_pos_of_lt hlt_meas
    set c : ℝ≥0∞ := min (ENNReal.ofReal ((1 / 2 : ℝ) ^ r)) 1
    have hc_pos : 0 < c := lt_min (ENNReal.ofReal_pos.mpr (by positivity)) one_pos
    have hlow : c * volume S ≤ eWeightedMoment g r p volume := by
      dsimp [eWeightedMoment, g]
      rw [← setLIntegral_const S c, ← lintegral_indicator hS_meas]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, eNorm_one, ENNReal.one_rpow,
          mul_one, ← ofReal_norm]
        rcases le_or_gt 0 r with hr | hr
        · refine (min_le_left _ _).trans ?_
          rw [ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le (by norm_num)
            (not_lt.mp (mem_ball_zero_iff.not.mp hx.2)))]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (by positivity) (not_lt.mp (mem_ball_zero_iff.not.mp hx.2)) hr)
        · refine (min_le_right _ _).trans ?_
          have hx1 : ENNReal.ofReal ‖x‖ ≤ 1 :=
            ENNReal.ofReal_le_one.mpr (mem_ball_zero_iff.mp hx.1).le
          simpa using ENNReal.rpow_le_rpow_of_exponent_ge hx1 hr.le
      · simp [hx]
    exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hS_pos.ne') hlow
  · set M : ℝ≥0∞ := max (ENNReal.ofReal ((1 / 2 : ℝ) ^ r)) 1
    have hM_top : M < ∞ := max_lt ENNReal.ofReal_lt_top ENNReal.one_lt_top
    have hle : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ₑ ^ r * ‖g x‖ₑ ^ p ≤ (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ M) x :=
      fun x ↦ by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx.1]
        dsimp [g]
        rw [indicator_of_mem hx, Pi.one_apply, eNorm_one, ENNReal.one_rpow, mul_one, ← ofReal_norm]
        rcases le_or_gt 0 r with hr | hr
        · refine le_trans ?_ (le_max_right _ _)
          have hx1 : ENNReal.ofReal ‖x‖ ≤ 1 :=
            ENNReal.ofReal_le_one.mpr (mem_ball_zero_iff.mp hx.1).le
          simpa using ENNReal.rpow_le_rpow hx1 hr
        · refine le_trans ?_ (le_max_left _ _)
          have hx_low : (1 / 2 : ℝ) ≤ ‖x‖ := not_lt.mp (mem_ball_zero_iff.not.mp hx.2)
          rw [ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le (by norm_num) hx_low)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by norm_num) hx_low hr.le)
      · dsimp [g]
        simp [hx, ENNReal.zero_rpow_of_pos hp]
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    exact ENNReal.mul_lt_top hM_top measure_ball_lt_top

end WeightedMoments

end PaperLib.MeasureTheory

