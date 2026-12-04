/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Relaxed Burg (Logarithmic) Measure Entropy

This module develops the measure-theoretic relaxed Burg (logarithmic) entropy functional on
arbitrary measurable spaces, together with its Lebesgue decomposition properties, finiteness
criteria, constrained Legendre–Fenchel variational inequality, exact Rayleigh–Jeans equilibrium
characterization allowing singular zero-mode condensates, and concrete two-point examples on
`Bool`. All results are proved under standard Lean axioms.

In the Demengel–Temam relaxation of convex functionals of measures `μ` relative to a reference
measure `ν`, the convex integrand `U(r) = -ln r` has vanishing recession constant
`U'(∞) = lim_{r → ∞} U(r) / r = 0` and takes the boundary value `+∞` at `r = 0`. Modeling the
logarithm directly via `ENNReal.log : ℝ≥0∞ → EReal` (`ENNReal.log 0 = ⊥`, `ENNReal.log ⊤ = ⊤`)
yields an `EReal`-valued entropy assigning zero weight to the singular part `μ.singularPart ν` in
the Lebesgue decomposition `μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)`.

## Main definitions

* `PaperLib.InformationTheory.burgEntropy`: the relaxed Burg (logarithmic) measure entropy
  `∫ ln (dμ / dν) dν` valued in `EReal`.

## Main results

* `PaperLib.InformationTheory.toENNReal_log_le_self`,
  `PaperLib.InformationTheory.lintegral_toENNReal_log_rnDeriv_le`,
  `PaperLib.InformationTheory.lintegral_toENNReal_log_rnDeriv_ne_top`,
  `PaperLib.InformationTheory.burgEntropy_ne_top`: upper bound and upper finiteness for finite
  measures `μ`.
* `PaperLib.InformationTheory.burgEntropy_congr_rnDeriv`,
  `PaperLib.InformationTheory.burgEntropy_add_of_mutuallySingular`,
  `PaperLib.InformationTheory.burgEntropy_eq_withDensity_rnDeriv`,
  `PaperLib.InformationTheory.burgEntropy_of_mutuallySingular`: Radon–Nikodym congruence and
  singular-part invariance.
* `PaperLib.InformationTheory.burgEntropy_eq_bot_of_measure_rnDeriv_zero_ne_zero`,
  `PaperLib.InformationTheory.burgEntropy_eq_coe_integral`,
  `PaperLib.InformationTheory.burgEntropy_ne_bot_iff`,
  `PaperLib.InformationTheory.burgEntropy_withDensity_ofReal`: finiteness criterion and Bochner
  integral representation.
* `PaperLib.InformationTheory.integrable_log_inv_of_bdd_above`,
  `PaperLib.InformationTheory.integral_withDensity_inv`,
  `PaperLib.InformationTheory.burgEntropy_le_withDensity_inv_add`,
  `PaperLib.InformationTheory.burgEntropy_eq_withDensity_inv_add_iff`,
  `PaperLib.InformationTheory.burgEntropy_le_of_integral_le`,
  `PaperLib.InformationTheory.burgEntropy_eq_iff_of_integral_eq`: constrained Legendre–Fenchel
  variational inequality and exact Rayleigh–Jeans equilibrium characterization.

## References

* T. J. Ulrych and T. N. Bishop, *Maximum entropy spectral analysis and autoregressive
  decomposition*, Reviews of Geophysics **13** (1975), no. 1, 183–200,
  doi:10.1029/rg013i001p00183.
* F. Demengel and R. Temam, *Convex functions of a measure and applications*, Indiana University
  Mathematics Journal **33** (1984), no. 5, 673–709, Zbl 0581.46036.

## Tags

Burg entropy, logarithmic entropy, Radon–Nikodym derivative, Lebesgue decomposition,
Rayleigh–Jeans equilibrium
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

/-! ### Scalar logarithm and extended-real helpers -/

/-- For every extended nonnegative real `r : ℝ≥0∞`, the positive part `(ENNReal.log r).toENNReal`
of its extended logarithm is at most `r`. -/
theorem toENNReal_log_le_self (r : ℝ≥0∞) : (ENNReal.log r).toENNReal ≤ r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  rcases eq_or_ne r ⊤ with rfl | hrt
  · simp
  have hpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  rw [ENNReal.log_pos_real hr0 hrt, EReal.real_coe_toENNReal]
  calc ENNReal.ofReal (Real.log r.toReal)
      ≤ ENNReal.ofReal r.toReal :=
        ENNReal.ofReal_le_ofReal ((Real.log_le_sub_one_of_pos hpos).trans (by linarith))
    _ = r := ENNReal.ofReal_toReal hrt

private lemma log_eq_sub_one_iff {t : ℝ} (ht : 0 < t) : Real.log t = t - 1 ↔ t = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hexp : t = Real.exp (t - 1) := by rw [← h, Real.exp_log ht]
  have hlt : (t - 1) + 1 < Real.exp (t - 1) := Real.add_one_lt_exp (sub_ne_zero.2 hne)
  linarith

/-! ### Burg (Logarithmic) Relaxed Measure Entropy -/

section BurgEntropy

variable {α : Type*} [MeasurableSpace α]

/-- The relaxed Burg (logarithmic) measure entropy `∫ ln (dμ / dν) dν` of a measure `μ` relative
to a reference measure `ν`, valued in `EReal`. It evaluates `ENNReal.log (μ.rnDeriv ν x)`
(`⊥` where `μ.rnDeriv ν x = 0`, `⊤` where `μ.rnDeriv ν x = ⊤`), returning `⊤` if the positive
part has infinite `ν`-integral and the difference of positive and negative `ν`-integrals otherwise.
Singular components mutually singular with `ν` make zero contribution. -/
@[expose] noncomputable def burgEntropy (ν μ : Measure α) : EReal :=
  if ∫⁻ x, (ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν = ⊤ then ⊤
  else ((∫⁻ x, (ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (-ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `burgEntropy`. -/
theorem burgEntropy_def (ν μ : Measure α) :
    burgEntropy ν μ =
      if ∫⁻ x, (ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν = ⊤ then ⊤
      else ((∫⁻ x, (ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν : ℝ≥0∞) : EReal) := rfl

@[simp, grind =]
theorem burgEntropy_zero_left (μ : Measure α) : burgEntropy 0 μ = 0 := by
  simp [burgEntropy]

/-- Against a nonzero reference measure `ν`, the zero measure has Burg entropy `⊥` (`-∞`). -/
@[simp, grind =]
theorem burgEntropy_zero_right_of_neZero (ν : Measure α) [NeZero ν] : burgEntropy ν 0 = ⊥ := by
  have hpos : ∫⁻ x, (ENNReal.log ((0 : Measure α).rnDeriv ν x)).toENNReal ∂ν = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [Measure.rnDeriv_zero ν] with x hx
    simp [hx]
  have hneg : ∫⁻ x, (-ENNReal.log ((0 : Measure α).rnDeriv ν x)).toENNReal ∂ν = ⊤ := by
    have hae : (fun x ↦ (-ENNReal.log ((0 : Measure α).rnDeriv ν x)).toENNReal) =ᵐ[ν]
        fun _ ↦ (⊤ : ℝ≥0∞) := by
      filter_upwards [Measure.rnDeriv_zero ν] with x hx
      simp [hx]
    rw [lintegral_congr_ae hae, lintegral_const,
      ENNReal.top_mul (Measure.measure_univ_ne_zero.2 (NeZero.ne ν))]
  rw [burgEntropy_def, hpos, hneg]
  simp

@[simp, grind =]
theorem burgEntropy_self (ν : Measure α) [SigmaFinite ν] : burgEntropy ν ν = 0 := by
  have hpos : ∫⁻ x, (ENNReal.log (ν.rnDeriv ν x)).toENNReal ∂ν = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [Measure.rnDeriv_self ν] with x hx
    simp [hx]
  have hneg : ∫⁻ x, (-ENNReal.log (ν.rnDeriv ν x)).toENNReal ∂ν = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [Measure.rnDeriv_self ν] with x hx
    simp [hx]
  rw [burgEntropy_def, hpos, hneg]
  simp

/-- For arbitrary measures `ν` and `μ`, the lower Lebesgue `ν`-integral of the positive part
`(ENNReal.log (μ.rnDeriv ν x)).toENNReal` is bounded above by the total mass `μ Set.univ`. -/
theorem lintegral_toENNReal_log_rnDeriv_le (ν μ : Measure α) :
    ∫⁻ x, (ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν ≤ μ Set.univ :=
  (lintegral_mono fun _ ↦ toENNReal_log_le_self _).trans Measure.lintegral_rnDeriv_le

/-- For any finite measure `μ`, the positive part `(ENNReal.log (μ.rnDeriv ν x)).toENNReal` has
finite `ν`-integral, bounded above by `μ Set.univ < ⊤`. -/
theorem lintegral_toENNReal_log_rnDeriv_ne_top {ν μ : Measure α} [IsFiniteMeasure μ] :
    ∫⁻ x, (ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν ≠ ⊤ :=
  ((lintegral_toENNReal_log_rnDeriv_le ν μ).trans_lt (measure_lt_top μ Set.univ)).ne

/-- For any finite measure `μ`, the Burg entropy `burgEntropy ν μ` is never `⊤` (`+∞`). -/
theorem burgEntropy_ne_top {ν μ : Measure α} [IsFiniteMeasure μ] : burgEntropy ν μ ≠ ⊤ := by
  have hA := lintegral_toENNReal_log_rnDeriv_ne_top (ν := ν) (μ := μ)
  rw [burgEntropy_def, ite_eq_right_iff.2 fun h ↦ (hA h).elim, ← EReal.coe_ennreal_toReal hA]
  intro htop
  exact (EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))).not_gt
    (htop ▸ EReal.coe_lt_top _)

/-- `burgEntropy ν μ` depends on `μ` only through the `ν`-almost-everywhere class of `μ.rnDeriv ν`.
-/
theorem burgEntropy_congr_rnDeriv {ν μ₁ μ₂ : Measure α}
    (h : μ₁.rnDeriv ν =ᵐ[ν] μ₂.rnDeriv ν) : burgEntropy ν μ₁ = burgEntropy ν μ₂ := by
  have h1 : ∫⁻ x, (ENNReal.log (μ₁.rnDeriv ν x)).toENNReal ∂ν =
      ∫⁻ x, (ENNReal.log (μ₂.rnDeriv ν x)).toENNReal ∂ν :=
    lintegral_congr_ae (h.mono fun _ hx ↦ congrArg (EReal.toENNReal ∘ ENNReal.log) hx)
  have h2 : ∫⁻ x, (-ENNReal.log (μ₁.rnDeriv ν x)).toENNReal ∂ν =
      ∫⁻ x, (-ENNReal.log (μ₂.rnDeriv ν x)).toENNReal ∂ν :=
    lintegral_congr_ae (h.mono fun _ hx ↦ congrArg (fun r ↦ (-ENNReal.log r).toENNReal) hx)
  rw [burgEntropy_def, burgEntropy_def, h1, h2]

/-- Adding a σ-finite measure `σ` mutually singular with `ν` leaves `burgEntropy ν μ` unchanged:
singular condensates carry zero Burg entropy. -/
theorem burgEntropy_add_of_mutuallySingular {ν μ σ : Measure α}
    [SigmaFinite ν] [SigmaFinite μ] [SigmaFinite σ] (hσ : σ ⟂ₘ ν) :
    burgEntropy ν (μ + σ) = burgEntropy ν μ :=
  burgEntropy_congr_rnDeriv (Measure.rnDeriv_add_of_mutuallySingular μ σ ν hσ)

/-- For σ-finite `ν`, `burgEntropy ν μ` coincides with the Burg entropy of the absolutely
continuous part `ν.withDensity (μ.rnDeriv ν)`. -/
theorem burgEntropy_eq_withDensity_rnDeriv (ν μ : Measure α) [SigmaFinite ν] :
    burgEntropy ν μ = burgEntropy ν (ν.withDensity (μ.rnDeriv ν)) :=
  burgEntropy_congr_rnDeriv
    (Measure.rnDeriv_withDensity ν (Measure.measurable_rnDeriv μ ν)).symm

/-- Against a nonzero reference measure `ν`, every measure mutually singular with `ν` has Burg
entropy `⊥` (`-∞`). -/
theorem burgEntropy_of_mutuallySingular {ν μ : Measure α} [NeZero ν] (h : μ ⟂ₘ ν) :
    burgEntropy ν μ = ⊥ := by
  rw [burgEntropy_congr_rnDeriv (h.rnDeriv_ae_eq_zero.trans (Measure.rnDeriv_zero ν).symm)]
  exact burgEntropy_zero_right_of_neZero ν

/-- If `μ` is finite and `μ.rnDeriv ν` vanishes on a set of positive `ν`-measure, then
`burgEntropy ν μ = ⊥`. -/
theorem burgEntropy_eq_bot_of_measure_rnDeriv_zero_ne_zero {ν μ : Measure α} [IsFiniteMeasure μ]
    (h0 : ν {x | μ.rnDeriv ν x = 0} ≠ 0) : burgEntropy ν μ = ⊥ := by
  have hA := lintegral_toENNReal_log_rnDeriv_ne_top (ν := ν) (μ := μ)
  let S : Set α := {x | μ.rnDeriv ν x = 0}
  have hS_meas : MeasurableSet S :=
    (Measure.measurable_rnDeriv μ ν) (measurableSet_singleton 0)
  have hB : ∫⁻ x, (-ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν = ⊤ := by
    rw [← top_le_iff]
    calc (⊤ : ℝ≥0∞)
        = ⊤ * ν S := (ENNReal.top_mul h0).symm
      _ = ∫⁻ _ in S, ⊤ ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, (-ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν := by
          refine setLIntegral_mono' hS_meas fun x hx ↦ ?_
          have hx0 : μ.rnDeriv ν x = 0 := hx
          simp [hx0]
      _ ≤ ∫⁻ x, (-ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν :=
          setLIntegral_le_lintegral _ _
  rw [burgEntropy_def, ite_eq_right_iff.2 fun h ↦ (hA h).elim,
    ← EReal.coe_ennreal_toReal hA, hB]
  simp

/-- When `(μ.rnDeriv ν x).toReal > 0` `ν`-almost everywhere and `Real.log (μ.rnDeriv ν x).toReal`
is `ν`-integrable, `burgEntropy ν μ` equals the Bochner integral `∫ x, ln (dμ / dν) ∂ν`. -/
theorem burgEntropy_eq_coe_integral {ν μ : Measure α}
    (hpos : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal)
    (hint : Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) ν) :
    burgEntropy ν μ = ((∫ x, Real.log (μ.rnDeriv ν x).toReal ∂ν : ℝ) : EReal) := by
  have hpos_eq : ∫⁻ x, (ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν =
      ∫⁻ x, ENNReal.ofReal (Real.log (μ.rnDeriv ν x).toReal) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with x hx
    rw [ENNReal.log_pos_real' hx, EReal.real_coe_toENNReal]
  have hneg_eq : ∫⁻ x, (-ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν =
      ∫⁻ x, ENNReal.ofReal (-Real.log (μ.rnDeriv ν x).toReal) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with x hx
    rw [ENNReal.log_pos_real' hx, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  have h₁ : ∫⁻ x, ENNReal.ofReal (Real.log (μ.rnDeriv ν x).toReal) ∂ν ≠ ⊤ :=
    hint.lintegral_lt_top.ne
  have h₂ : ∫⁻ x, ENNReal.ofReal (-Real.log (μ.rnDeriv ν x).toReal) ∂ν ≠ ⊤ :=
    hint.neg.lintegral_lt_top.ne
  rw [burgEntropy_def, hpos_eq, hneg_eq, ite_eq_right_iff.2 fun h ↦ (h₁ h).elim,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, EReal.coe_sub,
    EReal.coe_ennreal_toReal h₁, EReal.coe_ennreal_toReal h₂]

/-- For a finite measure `μ`, `burgEntropy ν μ ≠ ⊥` if and only if `(μ.rnDeriv ν x).toReal > 0`
`ν`-almost everywhere and `Real.log (μ.rnDeriv ν x).toReal` is `ν`-integrable. -/
theorem burgEntropy_ne_bot_iff {ν μ : Measure α} [IsFiniteMeasure μ] :
    burgEntropy ν μ ≠ ⊥ ↔
      (∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal) ∧
        Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) ν := by
  refine ⟨fun hne ↦ ?_, fun ⟨hpos, hint⟩ ↦ ?_⟩
  · have hzero : ν {x | μ.rnDeriv ν x = 0} = 0 := by
      by_contra h0
      exact hne (burgEntropy_eq_bot_of_measure_rnDeriv_zero_ne_zero h0)
    have hae_ne_zero : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≠ 0 := by
      simpa [ae_iff] using hzero
    have hpos : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal := by
      filter_upwards [hae_ne_zero, Measure.rnDeriv_ne_top μ ν] with x hx0 hxt
      exact ENNReal.toReal_pos hx0 hxt
    refine ⟨hpos, ?_⟩
    have hA := lintegral_toENNReal_log_rnDeriv_ne_top (ν := ν) (μ := μ)
    have hB : ∫⁻ x, (-ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν ≠ ⊤ := by
      intro hB_top
      apply hne
      rw [burgEntropy_def, ite_eq_right_iff.2 fun h ↦ (hA h).elim,
        ← EReal.coe_ennreal_toReal hA, hB_top]
      simp
    refine ⟨(Measure.measurable_rnDeriv μ ν).ennreal_toReal.log.aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).2 ?_⟩
    have hle : (fun x ↦ ENNReal.ofReal ‖Real.log (μ.rnDeriv ν x).toReal‖) ≤ᵐ[ν]
        fun x ↦ (ENNReal.log (μ.rnDeriv ν x)).toENNReal +
          (-ENNReal.log (μ.rnDeriv ν x)).toENNReal := by
      filter_upwards [hpos] with x hx
      rw [ENNReal.log_pos_real' hx, ← EReal.coe_neg, EReal.real_coe_toENNReal,
        EReal.real_coe_toENNReal, Real.norm_eq_abs, abs_eq_max_neg, ENNReal.ofReal_max]
      exact max_le le_self_add le_add_self
    calc ∫⁻ x, ENNReal.ofReal ‖Real.log (μ.rnDeriv ν x).toReal‖ ∂ν
        ≤ ∫⁻ x, ((ENNReal.log (μ.rnDeriv ν x)).toENNReal +
            (-ENNReal.log (μ.rnDeriv ν x)).toENNReal) ∂ν := lintegral_mono_ae hle
      _ = ∫⁻ x, (ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν +
            ∫⁻ x, (-ENNReal.log (μ.rnDeriv ν x)).toENNReal ∂ν :=
          lintegral_add_left
            (measurable_ereal_toENNReal.comp (Measure.measurable_rnDeriv μ ν).ennreal_log) _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hA.lt_top, hB.lt_top⟩
  · rw [burgEntropy_eq_coe_integral hpos hint]
    exact EReal.coe_ne_bot _

/-- For σ-finite `ν` and a `ν`-almost-everywhere positive density `f` with `ln f` integrable
against `ν`, the Burg entropy of `ν.withDensity (ENNReal.ofReal ∘ f)` is `∫ ln f ∂ν`. -/
theorem burgEntropy_withDensity_ofReal {ν : Measure α} [SigmaFinite ν] {f : α → ℝ}
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) ν) :
    burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ((∫ x, Real.log (f x) ∂ν : ℝ) : EReal) := by
  have hf_meas : AEMeasurable f ν :=
    (Real.measurable_exp.comp_aemeasurable hlog_int.aemeasurable).congr
      (hf_pos.mono fun x hx ↦ Real.exp_log hx)
  let μ := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hrn : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = f x := by
    filter_upwards [Measure.rnDeriv_withDensity₀ ν hf_meas.ennreal_ofReal, hf_pos] with x hx hfx
    rw [hx, ENNReal.toReal_ofReal hfx.le]
  have hpos_rn : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal := by
    filter_upwards [hrn, hf_pos] with x hx hfx using hx.symm ▸ hfx
  have hlog_congr : (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) =ᵐ[ν] fun x ↦ Real.log (f x) :=
    hrn.mono fun _ hx ↦ congrArg Real.log hx
  rw [burgEntropy_eq_coe_integral hpos_rn (hlog_int.congr hlog_congr.symm),
    integral_congr_ae hlog_congr]

/-- On a finite measure space `(α, ν)`, if a dispersion function `ψ` is `ν`-almost-everywhere
positive, essentially bounded above, and has `ν`-integrable reciprocal `ψ⁻¹`, then `ln (ψ⁻¹)` is
also `ν`-integrable. -/
theorem integrable_log_inv_of_bdd_above {ν : Measure α} [IsFiniteMeasure ν] {ψ : α → ℝ} {C : ℝ}
    (hpos : ∀ᵐ x ∂ν, 0 < ψ x) (hbdd : ∀ᵐ x ∂ν, ψ x ≤ C)
    (hinv : Integrable (fun x ↦ (ψ x)⁻¹) ν) :
    Integrable (fun x ↦ Real.log ((ψ x)⁻¹)) ν := by
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine (hinv.add (integrable_const (Real.log M))).mono'
    (Real.measurable_log.comp_aemeasurable hinv.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hpos, hbdd] with x hx_pos hx_bdd
  have hxM : ψ x ≤ M := hx_bdd.trans (le_max_left C 1)
  have hy_pos : 0 < (ψ x)⁻¹ := inv_pos.2 hx_pos
  have hMy : M⁻¹ ≤ (ψ x)⁻¹ := inv_anti₀ hx_pos hxM
  have h_upper : Real.log ((ψ x)⁻¹) ≤ (ψ x)⁻¹ :=
    (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have h_lower : -Real.log M ≤ Real.log ((ψ x)⁻¹) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hM_pos) hMy
  rw [Pi.add_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Under the Rayleigh–Jeans equilibrium measure `μ_R = ν.withDensity (ENNReal.ofReal ∘ ψ⁻¹)`, the
Bochner integral of `ψ` equals `ν.real Set.univ` (the total reference mass when `ν` is finite). -/
theorem integral_withDensity_inv {ν : Measure α} {ψ : α → ℝ}
    (hψ_meas : AEMeasurable ψ ν) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x) :
    ∫ x, ψ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) = ν.real Set.univ := by
  have hd_meas : AEMeasurable (fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) ν :=
    hψ_meas.inv.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae : (fun x ↦ (ENNReal.ofReal ((ψ x)⁻¹)).toReal • ψ x) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hψ_pos] with x hx
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 hx.le), smul_eq_mul, inv_mul_cancel₀ hx.ne']
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]

private lemma integral_lebesgueDecomposition_rnDeriv {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_int : Integrable ψ μ) :
    Integrable ψ (μ.singularPart ν) ∧
      Integrable (fun x ↦ ψ x * (μ.rnDeriv ν x).toReal) ν ∧
      ∫ x, ψ x ∂μ = ∫ x, ψ x ∂(μ.singularPart ν) + ∫ x, ψ x * (μ.rnDeriv ν x).toReal ∂ν := by
  have hdecomp : μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν) :=
    μ.haveLebesgueDecomposition_add ν
  have hψ_sum : Integrable ψ (μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)) :=
    hdecomp ▸ hψ_int
  have hψ_sing : Integrable ψ (μ.singularPart ν) := hψ_sum.left_of_add_measure
  have hψ_ac : Integrable ψ (ν.withDensity (μ.rnDeriv ν)) := hψ_sum.right_of_add_measure
  have hψf : Integrable (fun x ↦ ψ x * (μ.rnDeriv ν x).toReal) ν :=
    (integrable_withDensity_iff (Measure.measurable_rnDeriv μ ν)
      (Measure.rnDeriv_lt_top μ ν)).1 hψ_ac
  refine ⟨hψ_sing, hψf, ?_⟩
  conv_lhs => rw [hdecomp]
  rw [integral_add_measure hψ_sing hψ_ac,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν)
      (Measure.rnDeriv_lt_top μ ν)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- **Burg Variational Inequality (Legendre–Fenchel Form)**: for finite measures `ν, μ` and a
nonnegative dispersion `ψ` that is `ν`-almost-everywhere positive with `ln (ψ⁻¹) ∈ L¹(ν)` and
`ψ ∈ L¹(μ)`, the Burg entropy of `μ` is bounded above by the Burg entropy of the Rayleigh–Jeans
measure `μ_R = ν.withDensity (ENNReal.ofReal ∘ ψ⁻¹)` plus `∫ ψ ∂μ - ν.real Set.univ`. -/
theorem burgEntropy_le_withDensity_inv_add {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hlog_int : Integrable (fun x ↦ Real.log ((ψ x)⁻¹)) ν) (hψ_int : Integrable ψ μ) :
    burgEntropy ν μ ≤
      burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) +
        ((∫ x, ψ x ∂μ - ν.real Set.univ : ℝ) : EReal) := by
  by_cases hbot : burgEntropy ν μ = ⊥
  · rw [hbot]
    exact bot_le
  obtain ⟨hf_pos, hf_log_int⟩ := (burgEntropy_ne_bot_iff (ν := ν) (μ := μ)).1 hbot
  obtain ⟨_, hψf_int, hψ_decomp⟩ := integral_lebesgueDecomposition_rnDeriv (ν := ν) hψ_int
  rw [burgEntropy_eq_coe_integral hf_pos hf_log_int,
    burgEntropy_withDensity_ofReal (hψ_pos.mono fun _ hx ↦ inv_pos.2 hx) hlog_int,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsing_nn : 0 ≤ ∫ x, ψ x ∂(μ.singularPart ν) := integral_nonneg hψ_nn
  have hpt : (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) ≤ᵐ[ν]
      fun x ↦ Real.log ((ψ x)⁻¹) + ψ x * (μ.rnDeriv ν x).toReal - 1 := by
    filter_upwards [hf_pos, hψ_pos] with x hfx hψx
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hfx hψx)
    rw [Real.log_mul hfx.ne' hψx.ne'] at hlog
    rw [Real.log_inv]
    linarith
  have hint_sum : Integrable (fun x ↦ Real.log ((ψ x)⁻¹) + ψ x * (μ.rnDeriv ν x).toReal) ν :=
    hlog_int.add hψf_int
  have hint_rhs : Integrable
      (fun x ↦ Real.log ((ψ x)⁻¹) + ψ x * (μ.rnDeriv ν x).toReal - 1) ν :=
    hint_sum.sub (integrable_const 1)
  have hint_le := integral_mono_ae hf_log_int hint_rhs hpt
  rw [integral_sub hint_sum (integrable_const 1),
    integral_add hlog_int hψf_int, integral_const, smul_eq_mul, mul_one] at hint_le
  linarith

/-- **Burg Variational Equality Characterization**: equality holds in
`burgEntropy_le_withDensity_inv_add` if and only if the absolutely continuous density `(dμ / dν)`
equals the Rayleigh–Jeans profile `ψ⁻¹` `ν`-almost everywhere and `μ.singularPart ν` is supported
on the zero-mode set `{x | ψ x = 0}` (`∫ ψ ∂(μ.singularPart ν) = 0`). -/
theorem burgEntropy_eq_withDensity_inv_add_iff {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hlog_int : Integrable (fun x ↦ Real.log ((ψ x)⁻¹)) ν) (hψ_int : Integrable ψ μ) :
    burgEntropy ν μ =
        burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) +
          ((∫ x, ψ x ∂μ - ν.real Set.univ : ℝ) : EReal) ↔
      (∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = (ψ x)⁻¹) ∧ ∫ x, ψ x ∂(μ.singularPart ν) = 0 := by
  obtain ⟨_, hψf_int, hψ_decomp⟩ :=
    integral_lebesgueDecomposition_rnDeriv (ν := ν) hψ_int
  have hμR : burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) =
      ((∫ x, Real.log ((ψ x)⁻¹) ∂ν : ℝ) : EReal) :=
    burgEntropy_withDensity_ofReal (hψ_pos.mono fun _ hx ↦ inv_pos.2 hx) hlog_int
  refine ⟨fun heq ↦ ?_, fun ⟨hrn, hsing⟩ ↦ ?_⟩
  · -- Step 1: Rule out `⊥` and pass to the finite Bochner integral representation.
    rw [hμR, ← EReal.coe_add] at heq
    have hne_bot : burgEntropy ν μ ≠ ⊥ := by
      rw [heq]
      exact EReal.coe_ne_bot _
    obtain ⟨hf_pos, hf_log_int⟩ := (burgEntropy_ne_bot_iff (ν := ν) (μ := μ)).1 hne_bot
    rw [burgEntropy_eq_coe_integral hf_pos hf_log_int, EReal.coe_eq_coe_iff] at heq
    -- Step 2: Introduce the nonnegative pointwise Legendre–Fenchel gap `g` and split the defect.
    let g : α → ℝ := fun x ↦
      (ψ x * (μ.rnDeriv ν x).toReal - 1) -
        (Real.log (μ.rnDeriv ν x).toReal - Real.log ((ψ x)⁻¹))
    have hg_int : Integrable g ν :=
      (hψf_int.sub (integrable_const 1)).sub (hf_log_int.sub hlog_int)
    have hg_nn : 0 ≤ᵐ[ν] g := by
      filter_upwards [hf_pos, hψ_pos] with x hfx hψx
      have hlog := Real.log_le_sub_one_of_pos (mul_pos hfx hψx)
      rw [Real.log_mul hfx.ne' hψx.ne'] at hlog
      dsimp only [g, Pi.zero_apply]
      rw [Real.log_inv]
      linarith
    have hg_integral : ∫ x, g x ∂ν =
        ∫ x, ψ x * (μ.rnDeriv ν x).toReal ∂ν - ν.real Set.univ -
          (∫ x, Real.log (μ.rnDeriv ν x).toReal ∂ν - ∫ x, Real.log ((ψ x)⁻¹) ∂ν) := by
      have hg1 : Integrable (fun x ↦ ψ x * (μ.rnDeriv ν x).toReal - 1) ν :=
        hψf_int.sub (integrable_const 1)
      have hg2 : Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal - Real.log ((ψ x)⁻¹)) ν :=
        hf_log_int.sub hlog_int
      dsimp only [g]
      rw [integral_sub hg1 hg2, integral_sub hψf_int (integrable_const 1),
        integral_sub hf_log_int hlog_int, integral_const, smul_eq_mul, mul_one]
    have hg_int_nn : 0 ≤ ∫ x, g x ∂ν := integral_nonneg_of_ae hg_nn
    have hsing_nn : 0 ≤ ∫ x, ψ x ∂(μ.singularPart ν) := integral_nonneg hψ_nn
    have hsum_zero : ∫ x, g x ∂ν + ∫ x, ψ x ∂(μ.singularPart ν) = 0 := by linarith
    obtain ⟨hg_zero, hsing_zero⟩ := (add_eq_zero_iff_of_nonneg hg_int_nn hsing_nn).1 hsum_zero
    -- Step 3: Vanishing of `∫ g dν` forces `f · ψ = 1` `ν`-almost everywhere.
    have hg_ae_zero : g =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).1 hg_zero
    refine ⟨?_, hsing_zero⟩
    filter_upwards [hg_ae_zero, hf_pos, hψ_pos] with x hgx hfx hψx
    have hprod_pos : 0 < (μ.rnDeriv ν x).toReal * ψ x := mul_pos hfx hψx
    have hlog_eq : Real.log ((μ.rnDeriv ν x).toReal * ψ x) =
        (μ.rnDeriv ν x).toReal * ψ x - 1 := by
      dsimp only [g, Pi.zero_apply] at hgx
      rw [Real.log_mul hfx.ne' hψx.ne']
      rw [Real.log_inv] at hgx
      linarith
    have hmul_one : (μ.rnDeriv ν x).toReal * ψ x = 1 := (log_eq_sub_one_iff hprod_pos).1 hlog_eq
    exact eq_inv_of_mul_eq_one_left hmul_one
  · have hf_pos : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal := by
      filter_upwards [hrn, hψ_pos] with x hx hψx using hx.symm ▸ inv_pos.2 hψx
    have hlog_congr : (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) =ᵐ[ν]
        fun x ↦ Real.log ((ψ x)⁻¹) := hrn.mono fun _ hx ↦ congrArg Real.log hx
    have hf_log_int : Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) ν :=
      hlog_int.congr hlog_congr.symm
    have hprod_eq : ∫ x, ψ x * (μ.rnDeriv ν x).toReal ∂ν = ν.real Set.univ := by
      have hae : (fun x ↦ ψ x * (μ.rnDeriv ν x).toReal) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hrn, hψ_pos] with x hx hψx
        rw [hx, mul_inv_cancel₀ hψx.ne']
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
    have hμ_eq : ∫ x, ψ x ∂μ = ν.real Set.univ := by
      rw [hψ_decomp, hsing, zero_add, hprod_eq]
    rw [burgEntropy_eq_coe_integral hf_pos hf_log_int, integral_congr_ae hlog_congr, hμR, hμ_eq,
      sub_self, EReal.coe_zero, add_zero]

/-- Constrained Burg maximization bound: if `∫ ψ ∂μ ≤ ν.real Set.univ`, then `burgEntropy ν μ` is
at most the Burg entropy of `ν.withDensity (ENNReal.ofReal ∘ ψ⁻¹)`. -/
theorem burgEntropy_le_of_integral_le {ν μ : Measure α} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hlog_int : Integrable (fun x ↦ Real.log ((ψ x)⁻¹)) ν) (hψ_int : Integrable ψ μ)
    (hle : ∫ x, ψ x ∂μ ≤ ν.real Set.univ) :
    burgEntropy ν μ ≤ burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) := by
  calc burgEntropy ν μ
      ≤ burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) +
          ((∫ x, ψ x ∂μ - ν.real Set.univ : ℝ) : EReal) :=
        burgEntropy_le_withDensity_inv_add hψ_nn hψ_pos hlog_int hψ_int
    _ ≤ burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) + 0 := by
        gcongr
        exact EReal.coe_nonpos.2 (sub_nonpos.2 hle)
    _ = burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) := add_zero _

/-- Constrained Burg maximization equality criterion: under the linear moment constraint
`∫ ψ ∂μ = ν.real Set.univ`, `μ` attains the maximum Burg entropy if and only if
`(μ.rnDeriv ν x).toReal = (ψ x)⁻¹` `ν`-almost everywhere and `∫ ψ ∂(μ.singularPart ν) = 0`. -/
theorem burgEntropy_eq_iff_of_integral_eq {ν μ : Measure α} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hlog_int : Integrable (fun x ↦ Real.log ((ψ x)⁻¹)) ν) (hψ_int : Integrable ψ μ)
    (heq : ∫ x, ψ x ∂μ = ν.real Set.univ) :
    burgEntropy ν μ = burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) ↔
      (∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = (ψ x)⁻¹) ∧ ∫ x, ψ x ∂(μ.singularPart ν) = 0 := by
  have hsub : ((∫ x, ψ x ∂μ - ν.real Set.univ : ℝ) : EReal) = 0 := by simp [heq]
  simpa [hsub] using burgEntropy_eq_withDensity_inv_add_iff hψ_nn hψ_pos hlog_int hψ_int

end BurgEntropy

/-! ### Concrete Two-Point Separation and Condensation Examples on `Bool` -/

section BoolExamples

private lemma rnDeriv_smul_dirac_true_count_false (c : ℝ≥0) :
    (((c : ℝ≥0) • Measure.dirac true : Measure Bool).rnDeriv Measure.count) false = 0 := by
  let μ : Measure Bool := c • Measure.dirac true
  have hmeas_false : MeasurableSet ({false} : Set Bool) := trivial
  have hle := Measure.withDensity_rnDeriv_le μ (Measure.count : Measure Bool) ({false} : Set Bool)
  rw [withDensity_apply _ hmeas_false, lintegral_singleton, Measure.count_singleton' hmeas_false,
    mul_one] at hle
  have hμ0 : μ ({false} : Set Bool) = 0 := by simp [μ]
  exact nonpos_iff_eq_zero.1 (hμ0 ▸ hle)

private lemma count_rnDeriv_dirac_true_zero_ne_zero (c : ℝ≥0) :
    (Measure.count : Measure Bool)
      {b : Bool | (((c : ℝ≥0) • Measure.dirac true : Measure Bool).rnDeriv Measure.count) b = 0} ≠
        0 := by
  intro h0
  have hsub : ({false} : Set Bool) ⊆
      {b : Bool | (((c : ℝ≥0) • Measure.dirac true : Measure Bool).rnDeriv Measure.count) b = 0} :=
    singleton_subset_iff.2 (rnDeriv_smul_dirac_true_count_false c)
  have hfalse : (Measure.count : Measure Bool) {false} = 0 :=
    measure_mono_null hsub h0
  simp at hfalse

-- Finite Burg entropy example on `Bool`: `burgEntropy Measure.count Measure.count = 0 ≠ ⊥`.
example :
    burgEntropy (Measure.count : Measure Bool) Measure.count = 0 ∧
      burgEntropy (Measure.count : Measure Bool) Measure.count ≠ ⊥ :=
  ⟨burgEntropy_self _, by simp⟩

-- Collapse example on `Bool`: `Measure.dirac true` vanishes on `{false}` where `Measure.count`
-- assigns mass `1`, so `burgEntropy Measure.count (Measure.dirac true) = ⊥`.
example : burgEntropy (Measure.count : Measure Bool) (Measure.dirac true) = ⊥ := by
  simpa using burgEntropy_eq_bot_of_measure_rnDeriv_zero_ne_zero
    (count_rnDeriv_dirac_true_zero_ne_zero 1)

-- Strict inequality vs equality example for the constrained Burg variational bound on `Bool`:
-- for `ν = Measure.count` and `ψ = 1`, `μ_eq = Measure.count` and `μ_lt = 2 • Measure.dirac true`
-- share `∫ ψ ∂μ = 2 = ν.real univ`, while `burgEntropy ν μ_lt < burgEntropy ν μ_eq`.
example :
    let ν : Measure Bool := Measure.count
    let ψ : Bool → ℝ := fun _ ↦ 1
    let μR : Measure Bool := ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)
    let μlt : Measure Bool := (2 : ℝ≥0) • Measure.dirac true
    ∫ x, ψ x ∂ν = ν.real univ ∧
      ∫ x, ψ x ∂μlt = ν.real univ ∧
      burgEntropy ν ν = burgEntropy ν μR ∧
      burgEntropy ν μlt < burgEntropy ν μR := by
  dsimp only
  have hμR_eq : (Measure.count : Measure Bool).withDensity
      (fun _ : Bool ↦ ENNReal.ofReal ((1 : ℝ)⁻¹)) = Measure.count := by simp
  have hcount_univ : (Measure.count : Measure Bool).real univ = 2 := by
    rw [measureReal_def, Measure.count_univ]
    norm_num
  have hbot : burgEntropy (Measure.count : Measure Bool) ((2 : ℝ≥0) • Measure.dirac true) = ⊥ :=
    burgEntropy_eq_bot_of_measure_rnDeriv_zero_ne_zero (count_rnDeriv_dirac_true_zero_ne_zero 2)
  refine ⟨by simp, ?_, by rw [hμR_eq], ?_⟩
  · rw [hcount_univ, integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
    norm_num
  · rw [hμR_eq, burgEntropy_self, hbot]
    exact EReal.bot_lt_zero

-- Zero-mode singular condensate example on `Bool`: relative to `ν = Measure.dirac false` with
-- `ψ false = 1`, `ψ true = 0`, `μ = Measure.dirac false + Measure.dirac true` has nonzero
-- singular part `Measure.dirac true` yet attains exact equality in the Burg variational bound.
example :
    let ν : Measure Bool := Measure.dirac false
    let ψ : Bool → ℝ := fun b ↦ if b then 0 else 1
    let μ : Measure Bool := Measure.dirac false + Measure.dirac true
    μ.singularPart ν ≠ 0 ∧
      burgEntropy ν μ =
        burgEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal ((ψ x)⁻¹)) +
          ((∫ x, ψ x ∂μ - ν.real univ : ℝ) : EReal) := by
  dsimp only
  let ν : Measure Bool := Measure.dirac false
  let μ : Measure Bool := Measure.dirac false + Measure.dirac true
  have hperp : (Measure.dirac true : Measure Bool) ⟂ₘ ν :=
    ⟨{false}, trivial, by simp, by simp [ν]⟩
  have hsing_eq : μ.singularPart ν = Measure.dirac true := by
    rw [Measure.singularPart_add, Measure.singularPart_self, zero_add,
      Measure.singularPart_eq_self.2 hperp]
  have hsing_ne : μ.singularPart ν ≠ 0 := by
    rw [hsing_eq]
    exact NeZero.ne _
  have hdirac : ∀ᵐ b ∂ν, b = false :=
    (ae_dirac_iff (a := false) (p := fun b : Bool ↦ b = false) trivial).2 rfl
  have hψ_pos : ∀ᵐ b ∂ν, 0 < (if b then (0 : ℝ) else 1) :=
    hdirac.mono fun b hb ↦ by subst hb; norm_num
  refine ⟨hsing_ne, ?_⟩
  rw [burgEntropy_eq_withDensity_inv_add_iff (fun b ↦ by cases b <;> norm_num)
    hψ_pos Integrable.of_finite Integrable.of_finite]
  refine ⟨?_, ?_⟩
  · have hrn : μ.rnDeriv ν =ᵐ[ν] ν.rnDeriv ν :=
      Measure.rnDeriv_add_of_mutuallySingular ν (Measure.dirac true) ν hperp
    filter_upwards [hrn, Measure.rnDeriv_self ν, hdirac] with b hb1 hb2 hbf
    subst hbf
    change ((μ.rnDeriv ν) false).toReal = _
    simp [hb1, hb2]
  · rw [hsing_eq, integral_dirac]
    simp

end BoolExamples

end PaperLib.InformationTheory
