/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Lattice
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.BoundedVariation.Approximation
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Calibration
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Composition
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Interoperability Bridge: Coarea Formula, Divergence Calibrations, and Caccioppoli Perimeters

This module develops an interoperability API for Caccioppoli perimeters, divergence calibrations,
truncated coarea layer-cake decompositions, and smooth Meyers–Serrin approximation transfers on
finite-dimensional real inner product spaces `E` equipped with an additive Haar measure `μ`:

- **Caccioppoli perimeter Boolean algebra & BV lattice stability**: symmetric-difference perimeter
  bound `PaperLib.Analysis.BoundedVariation.perimeter_symmDiff_le_add`, Boolean closure of
  finite-perimeter sets, and BV lattice submodularity in `TauCeti.MemBV` and `TauCeti.BV`.
- **Divergence calibrations & variational minimality**: `IsDivergenceCalibration`, its invariance
  and symmetry laws, total-variation and perimeter minimality under boundary agreement outside `Ω`,
  and a smooth defining-function shell calibration bridge.
- **Coarea truncation & layer-cake decomposition**: three-band coarea splitting for thresholds
  `a ≤ b`, nonnegative `(0, ∞)` coarea and layer-cake formulas, unconditional convergence of
  symmetric truncations, and BV stability under interval clamping.
- **Smooth strict approximation & lower semicontinuity transfer**: `C¹(Ω)` lower semicontinuity
  under `L¹_loc(Ω)` and `L¹(Ω)` convergence, Meyers–Serrin `C^∞(Ω)` relaxation, strict norm
  approximation in `TauCeti.BV`, and `BV` closedness transfer.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.BoundedVariation.IsDivergenceCalibration`: divergence calibration predicate
  for a test vector field `ψ : 𝓓(U, E)` relative to interior open domain `Ω` and ambient open
  domain `U`.

## Main results

* `PaperLib.Analysis.BoundedVariation.perimeter_symmDiff_le_add`,
  `PaperLib.Analysis.BoundedVariation.perimeter_finite_closure`: symmetric-difference perimeter
  bound and Boolean closure of finite-perimeter sets.
* `PaperLib.Analysis.BoundedVariation.memBV_sup_inf_variation_le`,
  `PaperLib.Analysis.BoundedVariation.bv_sup_add_inf_totalVariationOn_le`: lattice stability and
  submodularity on `TauCeti.MemBV` and `TauCeti.BV`.
* `PaperLib.Analysis.BoundedVariation.calibration_minimizes_bv_energy_bridge`,
  `PaperLib.Analysis.BoundedVariation.IsDivergenceCalibration.minimizes_totalVariationOn`,
  `PaperLib.Analysis.BoundedVariation.calibration_minimizes_perimeter`,
  `PaperLib.Analysis.BoundedVariation.smoothDefining_shell_calibrated_perimeter_bound`:
  divergence-calibration energy and perimeter minimality and smooth shell calibration bound.
* `PaperLib.Analysis.BoundedVariation.coarea_truncation_layerCake_eq`,
  `PaperLib.Analysis.BoundedVariation.coarea_layerCake_nonneg_eq`,
  `PaperLib.Analysis.BoundedVariation.tendsto_totalVariationOn_symmetric_truncation`,
  `PaperLib.Analysis.BoundedVariation.memBV_max_min_const`: three-band coarea splitting,
  nonnegative layer-cake identities, symmetric truncation convergence, and clamping stability.
* `PaperLib.Analysis.BoundedVariation.smoothApprox_lowerSemicontinuity_tv`,
  `PaperLib.Analysis.BoundedVariation.smoothApprox_lowerSemicontinuity_tv_of_tendsto_L1`,
  `PaperLib.Analysis.BoundedVariation.totalVariationOn_eq_iInf_liminf_contDiffOn`,
  `PaperLib.Analysis.BoundedVariation.bv_strictApprox_norm_tendsto`,
  `PaperLib.Analysis.BoundedVariation.memBV_of_tendsto_L1_of_fderiv_bounded`: smooth `C¹`/`C^∞`
  lower semicontinuity, Meyers–Serrin relaxation, strict BV norm convergence, and closedness.

## References

* [H. Federer, *Geometric Measure Theory*][Federer1996] (1996), Springer-Verlag Berlin Heidelberg,
  Section 4.5, doi:10.1007/978-3-642-62010-2.
* [L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of
  functions*][lawrenceronald2025] (2025), Boca Raton, FL: CRC Press, Chapter 5,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.
-/

public section

noncomputable section

namespace PaperLib.Analysis.BoundedVariation

open MeasureTheory Filter Metric Set TopologicalSpace TestFunction
open scoped ENNReal NNReal Topology ContDiff Distributions symmDiff

/-! ### Section 1: Caccioppoli Perimeter Submodularity and BV Lattice Stability -/

section PerimeterSubmodularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- **Symmetric-difference perimeter bound.** For null-measurable sets `s` and `t` on `Ω`,
`perimeter μ Ω (s ∆ t) ≤ perimeter μ Ω s + perimeter μ Ω t`, proved via `1_{s ∆ t} = |1_s - 1_t|`
and `1`-Lipschitz composition. -/
theorem perimeter_symmDiff_le_add {s t : Set E}
    (hs : NullMeasurableSet s (μ.restrict Ω)) (ht : NullMeasurableSet t (μ.restrict Ω)) :
    TauCeti.perimeter μ Ω (s ∆ t) ≤ TauCeti.perimeter μ Ω s + TauCeti.perimeter μ Ω t := by
  have hind : (s ∆ t).indicator (1 : E → ℝ) =
      (norm : ℝ → ℝ) ∘ (s.indicator 1 - t.indicator 1) := by
    ext x
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;>
      simp [mem_symmDiff, hxs, hxt]
  have hloc_s : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ :=
    locallyIntegrableOn_indicator_const hs 1
  have hloc_t : LocallyIntegrableOn (t.indicator (1 : E → ℝ)) Ω μ :=
    locallyIntegrableOn_indicator_const ht 1
  rw [TauCeti.perimeter_def, hind]
  calc
    TauCeti.totalVariationOn μ Ω ((norm : ℝ → ℝ) ∘ (s.indicator 1 - t.indicator 1)) ≤
        ((1 : ℝ≥0) : ℝ≥0∞) * TauCeti.totalVariationOn μ Ω (s.indicator 1 - t.indicator 1) :=
      TauCeti.totalVariationOn_comp_lipschitz_le (hloc_s.sub hloc_t)
        (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ))
    _ = TauCeti.totalVariationOn μ Ω (s.indicator 1 + (-t.indicator 1)) := by
      rw [ENNReal.coe_one, one_mul, sub_eq_add_neg]
    _ ≤ TauCeti.totalVariationOn μ Ω (s.indicator 1) +
          TauCeti.totalVariationOn μ Ω (-t.indicator 1) :=
      TauCeti.totalVariationOn_add_le hloc_s
    _ = TauCeti.perimeter μ Ω s + TauCeti.perimeter μ Ω t := by
      rw [TauCeti.totalVariationOn_neg, ← TauCeti.perimeter_def, ← TauCeti.perimeter_def]

/-- **Closure of finite-perimeter sets under Boolean operations.** If `s` and `t` are
null-measurable on `Ω` with finite perimeter in `Ω`, then `s ∪ t`, `s ∩ t`, `s \ t`, and `s ∆ t`
all have finite perimeter in `Ω`. -/
theorem perimeter_finite_closure {s t : Set E}
    (hs : NullMeasurableSet s (μ.restrict Ω)) (ht : NullMeasurableSet t (μ.restrict Ω))
    (hs_fin : TauCeti.perimeter μ Ω s < ⊤) (ht_fin : TauCeti.perimeter μ Ω t < ⊤) :
    TauCeti.perimeter μ Ω (s ∪ t) < ⊤ ∧
      TauCeti.perimeter μ Ω (s ∩ t) < ⊤ ∧
      TauCeti.perimeter μ Ω (s \ t) < ⊤ ∧
      TauCeti.perimeter μ Ω (s ∆ t) < ⊤ := by
  have hsum : TauCeti.perimeter μ Ω s + TauCeti.perimeter μ Ω t < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hs_fin, ht_fin⟩
  exact ⟨(TauCeti.perimeter_union_le hs ht).trans_lt hsum,
    (TauCeti.perimeter_inter_le hs ht).trans_lt hsum,
    (TauCeti.perimeter_diff_le hs ht).trans_lt hsum,
    (perimeter_symmDiff_le_add hs ht).trans_lt hsum⟩

/-- **Lattice stability and submodularity on `MemBV`.** If `u, v` belong to `MemBV μ Ω`, then so
do `u ⊔ v` and `u ⊓ v`, and their total variations satisfy
`|D(u ⊔ v)|(Ω) + |D(u ⊓ v)|(Ω) ≤ |Du|(Ω) + |Dv|(Ω)`. -/
theorem memBV_sup_inf_variation_le {u v : E → ℝ}
    (hu : TauCeti.MemBV μ Ω u) (hv : TauCeti.MemBV μ Ω v) :
    TauCeti.MemBV μ Ω (u ⊔ v) ∧
      TauCeti.MemBV μ Ω (u ⊓ v) ∧
      TauCeti.totalVariationOn μ Ω (u ⊔ v) + TauCeti.totalVariationOn μ Ω (u ⊓ v) ≤
        TauCeti.totalVariationOn μ Ω u + TauCeti.totalVariationOn μ Ω v :=
  ⟨hu.sup hv, hu.inf hv,
    TauCeti.totalVariationOn_sup_add_totalVariationOn_inf_le
      hu.integrableOn.locallyIntegrableOn hv.integrableOn.locallyIntegrableOn⟩

/-- **Lattice submodularity on `TauCeti.BV μ Ω`.** The almost-everywhere BV lattice operations
satisfy `|D(u ⊔ v)|(Ω) + |D(u ⊓ v)|(Ω) ≤ |Du|(Ω) + |Dv|(Ω)`. -/
theorem bv_sup_add_inf_totalVariationOn_le (u v : TauCeti.BV μ Ω) :
    TauCeti.totalVariationOn μ Ω (u ⊔ v : TauCeti.BV μ Ω) +
      TauCeti.totalVariationOn μ Ω (u ⊓ v : TauCeti.BV μ Ω) ≤
      TauCeti.totalVariationOn μ Ω u + TauCeti.totalVariationOn μ Ω v := by
  rw [TauCeti.totalVariationOn_congr_ae (TauCeti.BV.coeFn_sup u v),
    TauCeti.totalVariationOn_congr_ae (TauCeti.BV.coeFn_inf u v)]
  exact TauCeti.totalVariationOn_sup_add_totalVariationOn_inf_le
    u.integrableOn.locallyIntegrableOn v.integrableOn.locallyIntegrableOn

private lemma perimeter_Ioo_real {a b : ℝ} (hab : a < b) :
    TauCeti.perimeter volume ⊤ (Ioo a b) = 2 := by
  have hr : 0 < (b - a) / 2 := by linarith
  have hball : Metric.ball ((a + b) / 2) ((b - a) / 2) = Ioo a b := by
    ext x
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hvol : (volume : Measure ℝ) (Metric.ball (0 : ℝ) 1) = 2 := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]
    norm_num
  rw [← hball, TauCeti.perimeter_ball (μ := (volume : Measure ℝ)) hr, Module.finrank_self,
    Nat.sub_self, pow_zero, ENNReal.ofReal_one, Nat.cast_one, one_mul, one_mul, hvol]

-- Non-vacuity and strict perimeter submodularity check on `ℝ`: `s = (0, 1)`, `t = (1, 2)`.
example :
    let s : Set ℝ := Ioo 0 1
    let t : Set ℝ := Ioo 1 2
    TauCeti.perimeter volume ⊤ s = 2 ∧
      TauCeti.perimeter volume ⊤ t = 2 ∧
      TauCeti.perimeter volume ⊤ (s ∪ t) = 2 ∧
      TauCeti.perimeter volume ⊤ (s ∩ t) = 0 ∧
      TauCeti.perimeter volume ⊤ (s ∪ t) + TauCeti.perimeter volume ⊤ (s ∩ t) <
        TauCeti.perimeter volume ⊤ s + TauCeti.perimeter volume ⊤ t := by
  let s : Set ℝ := Ioo 0 1
  let t : Set ℝ := Ioo 1 2
  have hs : TauCeti.perimeter volume ⊤ s = 2 := perimeter_Ioo_real (by norm_num)
  have ht : TauCeti.perimeter volume ⊤ t = 2 := perimeter_Ioo_real (by norm_num)
  have hunion_ae : (s ∪ t) =ᵐ[volume.restrict (⊤ : Opens ℝ)] Ioo (0 : ℝ) 2 := by
    rw [Opens.coe_top, Measure.restrict_univ]
    change volume {x | ¬(x ∈ s ∪ t ↔ x ∈ Ioo (0 : ℝ) 2)} = 0
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))
    simp only [mem_ofPred_eq, mem_union, mem_Ioo, s, t] at hx
    rcases eq_or_ne x 1 with rfl | hne
    · simp
    · exfalso
      apply hx
      constructor <;> intro h
      · rcases h with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h.1, hlt⟩
        · exact Or.inr ⟨hgt, h.2⟩
  have hunion : TauCeti.perimeter volume ⊤ (s ∪ t) = 2 := by
    rw [TauCeti.perimeter_congr_ae hunion_ae]
    exact perimeter_Ioo_real (by norm_num)
  have hinter : TauCeti.perimeter volume ⊤ (s ∩ t) = 0 := by
    have hdisj : s ∩ t = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, s, t]
      intro h
      linarith [h.1.2, h.2.1]
    rw [hdisj, TauCeti.perimeter_empty]
  refine ⟨hs, ht, hunion, hinter, ?_⟩
  rw [hs, ht, hunion, hinter]
  norm_num

end PerimeterSubmodularity

/-! ### Section 2: Divergence-Calibration Minimality and Shell Calibration Bridge -/

section CalibrationMinimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A test vector field `ψ ∈ 𝓓(U, E)` is a **divergence calibration** for `u : E → ℝ` relative to
interior domain `Ω` and ambient domain `U` if `‖ψ‖ ≤ 1` everywhere, `div ψ = 0` on `Ω`, and `ψ`
attains equality in the variational duality `|Du|(U) = ∫_U (div ψ) u dμ`. -/
def IsDivergenceCalibration (μ : Measure E) (U Ω : Opens E) (ψ : 𝓓(U, E)) (u : E → ℝ) :
    Prop :=
  (∀ x, ‖ψ x‖ ≤ 1) ∧
    (∀ x ∈ (Ω : Set E), divergenceCLM ψ x = 0) ∧
    TauCeti.totalVariationOn μ U u = ENNReal.ofReal (∫ x, divergenceCLM ψ x * u x ∂μ)

/-- Defining characterization of `IsDivergenceCalibration`. -/
theorem isDivergenceCalibration_def {μ : Measure E} {U Ω : Opens E} {ψ : 𝓓(U, E)}
    {u : E → ℝ} :
    IsDivergenceCalibration μ U Ω ψ u ↔
      (∀ x, ‖ψ x‖ ≤ 1) ∧
        (∀ x ∈ (Ω : Set E), divergenceCLM ψ x = 0) ∧
        TauCeti.totalVariationOn μ U u = ENNReal.ofReal (∫ x, divergenceCLM ψ x * u x ∂μ) :=
  Iff.rfl

/-- Pointwise norm bound `‖ψ x‖ ≤ 1` extracted from a divergence calibration. -/
theorem IsDivergenceCalibration.norm_le {μ : Measure E} {U Ω : Opens E} {ψ : 𝓓(U, E)}
    {u : E → ℝ} (hcal : IsDivergenceCalibration μ U Ω ψ u) (x : E) : ‖ψ x‖ ≤ 1 :=
  hcal.1 x

/-- Interior vanishing `divergenceCLM ψ x = 0` on `Ω` extracted from a divergence calibration. -/
theorem IsDivergenceCalibration.divergenceCLM_eq_zero {μ : Measure E} {U Ω : Opens E}
    {ψ : 𝓓(U, E)} {u : E → ℝ} (hcal : IsDivergenceCalibration μ U Ω ψ u)
    {x : E} (hx : x ∈ (Ω : Set E)) : divergenceCLM ψ x = 0 :=
  hcal.2.1 x hx

/-- Variational duality equality extracted from a divergence calibration. -/
theorem IsDivergenceCalibration.totalVariationOn_eq {μ : Measure E} {U Ω : Opens E}
    {ψ : 𝓓(U, E)} {u : E → ℝ} (hcal : IsDivergenceCalibration μ U Ω ψ u) :
    TauCeti.totalVariationOn μ U u = ENNReal.ofReal (∫ x, divergenceCLM ψ x * u x ∂μ) :=
  hcal.2.2

/-- Divergence calibrations restrict monotonically to smaller interior domains `Ω' ≤ Ω`. -/
theorem IsDivergenceCalibration.mono {μ : Measure E} {U Ω Ω' : Opens E} {ψ : 𝓓(U, E)}
    {u : E → ℝ} (hcal : IsDivergenceCalibration μ U Ω ψ u) (hΩ : Ω' ≤ Ω) :
    IsDivergenceCalibration μ U Ω' ψ u :=
  ⟨hcal.1, fun x hx ↦ hcal.2.1 x (hΩ hx), hcal.2.2⟩

/-- Divergence calibration is invariant under `μ.restrict U`-a.e. modifications of `u`. -/
theorem isDivergenceCalibration_congr_ae {μ : Measure E} {U Ω : Opens E}
    {ψ : 𝓓(U, E)} {u v : E → ℝ} (h : u =ᵐ[μ.restrict U] v) :
    IsDivergenceCalibration μ U Ω ψ u ↔ IsDivergenceCalibration μ U Ω ψ v := by
  have hint : ∫ x, divergenceCLM ψ x * u x ∂μ = ∫ x, divergenceCLM ψ x * v x ∂μ := by
    simp_rw [← smul_eq_mul]
    rw [← TauCeti.setIntegral_smul_eq_integral_smul (μ := μ) (w := u) (divergenceCLM ψ),
      ← TauCeti.setIntegral_smul_eq_integral_smul (μ := μ) (w := v) (divergenceCLM ψ)]
    exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])
  simp only [isDivergenceCalibration_def, TauCeti.totalVariationOn_congr_ae h, hint]

/-- Transfer a divergence calibration across `μ.restrict U`-a.e. agreement. -/
theorem IsDivergenceCalibration.congr_ae {μ : Measure E} {U Ω : Opens E}
    {ψ : 𝓓(U, E)} {u v : E → ℝ} (hcal : IsDivergenceCalibration μ U Ω ψ u)
    (h : u =ᵐ[μ.restrict U] v) : IsDivergenceCalibration μ U Ω ψ v :=
  (isDivergenceCalibration_congr_ae h).mp hcal

/-- Simultaneous sign reversal `(-ψ, -u)` preserves divergence calibration. -/
theorem isDivergenceCalibration_neg {μ : Measure E} {U Ω : Opens E} {ψ : 𝓓(U, E)}
    {u : E → ℝ} :
    IsDivergenceCalibration μ U Ω (-ψ) (-u) ↔ IsDivergenceCalibration μ U Ω ψ u := by
  have hnorm : (∀ x, ‖(-ψ) x‖ ≤ 1) ↔ ∀ x, ‖ψ x‖ ≤ 1 := by
    simp only [FunLike.coe_neg, Pi.neg_apply, norm_neg]
  have hdiv : (∀ x ∈ (Ω : Set E), divergenceCLM (-ψ) x = 0) ↔
      ∀ x ∈ (Ω : Set E), divergenceCLM ψ x = 0 := by
    simp only [map_neg, FunLike.coe_neg, Pi.neg_apply, neg_eq_zero]
  have hint : ∫ x, divergenceCLM (-ψ) x * (-u) x ∂μ = ∫ x, divergenceCLM ψ x * u x ∂μ := by
    congr 1 with x
    simp only [map_neg, FunLike.coe_neg, Pi.neg_apply, neg_mul_neg]
  simp only [isDivergenceCalibration_def, hnorm, hdiv, TauCeti.totalVariationOn_neg, hint]

/-- Against an additive Haar measure, adding a constant preserves divergence calibration. -/
theorem isDivergenceCalibration_add_const [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U Ω : Opens E} {ψ : 𝓓(U, E)} {u : E → ℝ} (c : ℝ)
    (hcal : IsDivergenceCalibration μ U Ω ψ u) :
    IsDivergenceCalibration μ U Ω ψ (fun x ↦ u x + c) := by
  refine ⟨hcal.1, hcal.2.1, ?_⟩
  rw [TauCeti.totalVariationOn_add_const, hcal.2.2]
  congr 1
  have hc_int : Integrable (fun x ↦ divergenceCLM ψ x * c) μ :=
    ((divergenceCLM ψ).integrable
      ((MeasureTheory.locallyIntegrable_const 1).locallyIntegrableOn _)).mul_const c
  have hc0 : ∫ x, divergenceCLM ψ x * c ∂μ = 0 := by
    rw [integral_mul_const, TestFunction.integral_divergenceCLM_eq_zero, zero_mul]
  simp_rw [mul_add]
  by_cases hu : Integrable (fun x ↦ divergenceCLM ψ x * u x) μ
  · rw [integral_add hu hc_int, hc0, add_zero]
  · rw [integral_undef hu, integral_undef fun h ↦ hu <| by
      simpa only [Pi.sub_def, add_sub_cancel_right] using h.sub hc_int]

/-- Positive scalar multiples preserve divergence calibration. -/
theorem isDivergenceCalibration_smul_nonneg {μ : Measure E} {U Ω : Opens E} {ψ : 𝓓(U, E)}
    {u : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hcal : IsDivergenceCalibration μ U Ω ψ u) :
    IsDivergenceCalibration μ U Ω ψ (c • u) := by
  refine ⟨hcal.1, hcal.2.1, ?_⟩
  rw [TauCeti.totalVariationOn_smul_of_nonneg hc, hcal.2.2, ← ENNReal.ofReal_mul hc,
    ← integral_const_mul]
  congr 2 with x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Divergence-calibration BV energy minimality bridge.** If `ψ ∈ 𝓓(U, E)` has `‖ψ‖ ≤ 1`,
vanishes in divergence on `Ω`, and calibrates `u` on `U`, then `|Du|(U) ≤ |Dv|(U)` for every
competitor `v` agreeing `μ`-a.e. with `u` outside `Ω`. -/
theorem calibration_minimizes_bv_energy_bridge {μ : Measure E} {U Ω : Opens E}
    (ψ : 𝓓(U, E)) (hψ_norm : ∀ x, ‖ψ x‖ ≤ 1)
    (hψ_div : ∀ x ∈ (Ω : Set E), divergenceCLM ψ x = 0) {u v : E → ℝ}
    (hcal : TauCeti.totalVariationOn μ U u = ENNReal.ofReal (∫ x, divergenceCLM ψ x * u x ∂μ))
    (hbdry : ∀ᵐ x ∂μ, x ∉ (Ω : Set E) → v x = u x) :
    TauCeti.totalVariationOn μ U u ≤ TauCeti.totalVariationOn μ U v := by
  have heq : ∫ x, divergenceCLM ψ x * u x ∂μ = ∫ x, divergenceCLM ψ x * v x ∂μ := by
    refine integral_congr_ae (hbdry.mono fun x hx ↦ ?_)
    dsimp only
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simp only [hψ_div x hxΩ, zero_mul]
    · rw [hx hxΩ]
  rw [hcal, heq]
  exact TauCeti.ofReal_integral_le_totalVariationOn ψ hψ_norm

/-- Unpacked `IsDivergenceCalibration` energy minimality. -/
theorem IsDivergenceCalibration.minimizes_totalVariationOn {μ : Measure E} {U Ω : Opens E}
    {ψ : 𝓓(U, E)} {u v : E → ℝ} (hcal : IsDivergenceCalibration μ U Ω ψ u)
    (hbdry : ∀ᵐ x ∂μ, x ∉ (Ω : Set E) → v x = u x) :
    TauCeti.totalVariationOn μ U u ≤ TauCeti.totalVariationOn μ U v :=
  calibration_minimizes_bv_energy_bridge ψ hcal.1 hcal.2.1 hcal.2.2 hbdry

/-- **Divergence-calibration perimeter minimality.** If `ψ ∈ 𝓓(U, E)` has `‖ψ‖ ≤ 1`, vanishes in
divergence on `Ω`, and calibrates `s` on `U` (`P(s; U) = ENNReal.ofReal (∫_s div ψ dμ)`), then
`P(s; U) ≤ P(t; U)` for every competitor `t` agreeing `μ`-a.e. with `s` outside `Ω`. -/
theorem calibration_minimizes_perimeter {μ : Measure E} {U Ω : Opens E}
    (ψ : 𝓓(U, E)) (hψ_norm : ∀ x, ‖ψ x‖ ≤ 1)
    (hψ_div : ∀ x ∈ (Ω : Set E), divergenceCLM ψ x = 0) {s t : Set E}
    (hs : NullMeasurableSet s μ)
    (hcal : TauCeti.perimeter μ U s = ENNReal.ofReal (∫ x in s, divergenceCLM ψ x ∂μ))
    (hbdry : ∀ᵐ x ∂μ, x ∉ (Ω : Set E) → (x ∈ t ↔ x ∈ s)) :
    TauCeti.perimeter μ U s ≤ TauCeti.perimeter μ U t := by
  have hcal_ind : TauCeti.totalVariationOn μ U (s.indicator 1) =
      ENNReal.ofReal (∫ x, divergenceCLM ψ x * s.indicator 1 x ∂μ) := by
    rw [← TauCeti.perimeter_def, hcal, ← integral_indicator₀ hs]
    congr 2 with x
    by_cases hx : x ∈ s <;> simp [hx]
  have hbdry_ind : ∀ᵐ x ∂μ, x ∉ (Ω : Set E) → t.indicator (1 : E → ℝ) x = s.indicator 1 x :=
    hbdry.mono fun x hx hxΩ ↦ by by_cases hxs : x ∈ s <;> simp [hx hxΩ, hxs]
  rw [TauCeti.perimeter_def, TauCeti.perimeter_def]
  exact calibration_minimizes_bv_energy_bridge ψ hψ_norm hψ_div hcal_ind hbdry_ind

/-- **Smooth defining-function shell calibration bridge.** Combines
`ContDiff.exists_testFunction_fderiv_apply_eq_neg_norm` and `ContDiff.setIntegral_norm_fderiv_le`
with `TauCeti.perimeter`: a smooth defining function `w : E → ℝ` with compact `{w ≥ -δ}` and
nonvanishing derivative on `{w = 0}` admits a shell width `η > 0` and test field `ψ ∈ 𝓓(⊤, E)`
with `‖ψ‖ ≤ 1` calibrating the shell `{0 < w < η}` by `P({w > 0}; ⊤)` plus the `L¹` divergence
error on the shell. -/
theorem smoothDefining_shell_calibrated_perimeter_bound [BorelSpace E]
    {w : E → ℝ} (hw : ContDiff ℝ ∞ w) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x | -δ ≤ w x}) (hreg : ∀ x, w x = 0 → fderiv ℝ w x ≠ 0) :
    ∃ η > 0, ∃ ψ : 𝓓(⊤, E), (∀ x, ‖ψ x‖ ≤ 1) ∧
      (∀ x, |w x| ≤ η → fderiv ℝ w x (ψ x) = -‖fderiv ℝ w x‖) ∧
      ENNReal.ofReal (∫ x in w ⁻¹' Ioo 0 η, ‖fderiv ℝ w x‖) ≤
        ENNReal.ofReal η *
          (TauCeti.perimeter volume ⊤ {x | 0 < w x} +
            ENNReal.ofReal (∫ x in w ⁻¹' Ioo 0 η, |divergenceCLM ψ x|)) := by
  obtain ⟨η, hη, ψ, hψ1, hψeq⟩ := hw.exists_testFunction_fderiv_apply_eq_neg_norm hδ hK hreg
  refine ⟨η, hη, ψ, hψ1, hψeq, ?_⟩
  have hshell := (hw.of_le (by simp)).setIntegral_norm_fderiv_le hη ψ fun x hx ↦
    hψeq x (abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩)
  have hperim : ENNReal.ofReal (∫ x, divergenceCLM ψ x * {x | 0 < w x}.indicator 1 x) ≤
      TauCeti.perimeter volume ⊤ {x | 0 < w x} := by
    rw [TauCeti.perimeter_def]
    exact TauCeti.ofReal_integral_le_totalVariationOn ψ hψ1
  have h1 : ENNReal.ofReal (∫ x in w ⁻¹' Ioo 0 η, ‖fderiv ℝ w x‖) ≤
      ENNReal.ofReal η *
        (ENNReal.ofReal (∫ x, divergenceCLM ψ x * {x | 0 < w x}.indicator 1 x) +
          ENNReal.ofReal (∫ x in w ⁻¹' Ioo 0 η, |divergenceCLM ψ x|)) := by
    calc
      ENNReal.ofReal (∫ x in w ⁻¹' Ioo 0 η, ‖fderiv ℝ w x‖) ≤
          ENNReal.ofReal (η * ((∫ x, divergenceCLM ψ x * {x | 0 < w x}.indicator 1 x) +
            ∫ x in w ⁻¹' Ioo 0 η, |divergenceCLM ψ x|)) := ENNReal.ofReal_le_ofReal hshell
      _ = ENNReal.ofReal η *
            ENNReal.ofReal ((∫ x, divergenceCLM ψ x * {x | 0 < w x}.indicator 1 x) +
              ∫ x in w ⁻¹' Ioo 0 η, |divergenceCLM ψ x|) := ENNReal.ofReal_mul hη.le
      _ ≤ ENNReal.ofReal η *
            (ENNReal.ofReal (∫ x, divergenceCLM ψ x * {x | 0 < w x}.indicator 1 x) +
              ENNReal.ofReal (∫ x in w ⁻¹' Ioo 0 η, |divergenceCLM ψ x|)) :=
        mul_le_mul_right ENNReal.ofReal_add_le _
  exact h1.trans (mul_le_mul_right (add_le_add_left hperim _) _)

private lemma deriv_smoothTransition_zero : deriv Real.smoothTransition 0 = 0 := by
  have hcont := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hlim_left : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hnb : Real.smoothTransition =ᶠ[𝓝 y] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
      exact Real.smoothTransition.zero_of_nonpos hz.le
    exact (hnb.deriv_eq.trans (deriv_const y 0)).symm
  exact tendsto_nhds_unique (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds) hlim_left

private def plateauFun (x : ℝ) : ℝ :=
  -(Real.smoothTransition (x + 1) * (1 - Real.smoothTransition (x - 1)))

private lemma plateauFun_contDiff : ContDiff ℝ ∞ plateauFun :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const) |>.mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))).neg

private lemma plateauFun_hasCompactSupport : HasCompactSupport plateauFun := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) fun x hx ↦ ?_
  rcases not_and_or.mp hx with hlt | hgt
  · have h0 : Real.smoothTransition (x + 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [not_le.mp hlt])
    simp [plateauFun, h0]
  · have h1 : Real.smoothTransition (x - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [not_le.mp hgt])
    simp [plateauFun, h1]

private def plateauTestFun : 𝓓((⊤ : Opens ℝ), ℝ) :=
  ⟨plateauFun, plateauFun_contDiff, plateauFun_hasCompactSupport,
    by simp only [Opens.coe_top, subset_univ]⟩

private lemma plateauTestFun_norm_le (x : ℝ) : ‖plateauTestFun x‖ ≤ 1 := by
  change |plateauFun x| ≤ 1
  dsimp [plateauFun]
  rw [abs_neg, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _)))]
  nlinarith [Real.smoothTransition.nonneg (x + 1), Real.smoothTransition.le_one (x + 1),
    Real.smoothTransition.nonneg (x - 1), Real.smoothTransition.le_one (x - 1)]

private lemma plateauTestFun_eq_neg_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    plateauTestFun x = -1 := by
  have h1 : Real.smoothTransition (x + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [hx.1])
  have h0 : Real.smoothTransition (x - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])
  simp [plateauTestFun, plateauFun, h1, h0]

private lemma plateauTestFun_divergence_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    divergenceCLM plateauTestFun x = 0 := by
  have hloc : plateauFun =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have h1 : Real.smoothTransition (y + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hy.1])
    have h0 : Real.smoothTransition (y - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [hy.2])
    simp [plateauFun, h1, h0]
  rw [TestFunction.divergenceCLM_apply_eq_deriv]
  exact hloc.deriv_eq.trans (deriv_const x (-1))

private lemma totalVariationOn_clampedRamp :
    TauCeti.totalVariationOn volume ⊤ (fun x : ℝ ↦ max 0 (min x 1)) = 1 := by
  let u : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hu_lip : LocallyLipschitzOn (⊤ : Opens ℝ) u :=
    ((LipschitzWith.id.min_const 1).const_max 0).locallyLipschitz.locallyLipschitzOn
  rw [hu_lip.totalVariationOn_eq_setLIntegral_enorm_fderiv, Opens.coe_top, Measure.restrict_univ]
  have hae : (fun x : ℝ ↦ ‖fderiv ℝ u x‖ₑ) =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator 1 := by
    have hzero : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
      Set.Countable.measure_zero (Set.to_countable _) volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with hx0 | hx0
    · have hloc : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hx0] with y hy
        simp only [mem_Iio] at hy
        simp [u, min_eq_left (by linarith : y ≤ 1), le_of_lt hy]
      have hf0 : fderiv ℝ u x = 0 := by rw [hloc.fderiv_eq, fderiv_const_apply]
      rw [hf0, eNorm_eq_nnNorm]
      simp [not_lt.mpr hx0.le]
    · rcases lt_or_gt_of_ne hx.2 with hx1 | hx1
      · have hloc : u =ᶠ[𝓝 x] id := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with y hy
          simp [u, min_eq_left hy.2.le, max_eq_right hy.1.le]
        have hfid : fderiv ℝ u x = ContinuousLinearMap.id ℝ ℝ :=
          hloc.fderiv_eq.trans fderiv_fun_id
        rw [hfid, eNorm_eq_nnNorm]
        simp [hx0, hx1]
      · have hloc : u =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hx1] with y hy
          simp [u, min_eq_right hy.le]
        have hf1 : fderiv ℝ u x = 0 := by rw [hloc.fderiv_eq, fderiv_const_apply]
        rw [hf1, eNorm_eq_nnNorm]
        simp [not_lt.mpr hx1.le]
  rw [lintegral_congr_ae hae, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
  norm_num

private lemma integral_plateauTestFun_clampedRamp :
    ∫ x : ℝ, divergenceCLM plateauTestFun x * max 0 (min x 1) = 1 := by
  let u : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hsplit : (fun x ↦ divergenceCLM plateauTestFun x * u x) =
      (Ioc (1 : ℝ) 2).indicator (deriv plateauFun) := by
    ext x
    rw [TestFunction.divergenceCLM_apply_eq_deriv, plateauTestFun, coe_mk]
    by_cases hx1 : x ≤ 1
    · have hnot : x ∉ Ioc (1 : ℝ) 2 := fun h ↦ absurd h.1 (not_lt.mpr hx1)
      rw [indicator_of_notMem hnot]
      rcases le_or_gt x 0 with hx0 | hx0
      · have hu0 : u x = 0 := by simp [u, min_eq_left (by linarith : x ≤ 1), hx0]
        rw [hu0, mul_zero]
      · rcases eq_or_lt_of_le hx1 with rfl | hlt
        · have hloc : plateauFun =ᶠ[𝓝 (1 : ℝ)] fun y ↦ -(1 - Real.smoothTransition (y - 1)) := by
            filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
            simp only [mem_Ioi] at hy
            have hplus : Real.smoothTransition (y + 1) = 1 :=
              Real.smoothTransition.one_of_one_le (by linarith)
            simp [plateauFun, hplus]
          have hderiv_eq :
              deriv plateauFun 1 = deriv (fun y ↦ Real.smoothTransition (y - 1) - 1) 1 := by
            rw [hloc.deriv_eq]; congr 1 with y; ring
          have hd : HasDerivAt (fun y : ℝ ↦ Real.smoothTransition (y - 1) - 1)
              (deriv Real.smoothTransition 0) 1 := by
            have := ((hasDerivAt_id (1 : ℝ)).sub_const 1).smoothTransition.sub_const 1
            simpa [id, mul_one] using this
          rw [hderiv_eq, hd.deriv, deriv_smoothTransition_zero, zero_mul]
        · have h0 := plateauTestFun_divergence_zero ⟨hx0, hlt⟩
          rw [TestFunction.divergenceCLM_apply_eq_deriv, plateauTestFun, coe_mk] at h0
          rw [h0, zero_mul]
    · have hgt1 : 1 < x := lt_of_not_ge hx1
      have hu1 : u x = 1 := by simp [u, min_eq_right hgt1.le]
      by_cases hx2 : x ≤ 2
      · rw [indicator_of_mem (s := Ioc (1 : ℝ) 2) ⟨hgt1, hx2⟩, hu1, mul_one]
      · have hgt2 : 2 < x := lt_of_not_ge hx2
        have hnot : x ∉ Ioc (1 : ℝ) 2 := fun h ↦ absurd h.2 (not_le.mpr hgt2)
        have hloc : plateauFun =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt2] with y hy
          simp only [mem_Ioi] at hy
          have h1 : Real.smoothTransition (y - 1) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith)
          simp [plateauFun, h1]
        rw [indicator_of_notMem hnot, hloc.deriv_eq]
        simp
  rw [hsplit, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := plateauFun) (f' := deriv plateauFun) (a := (1 : ℝ)) (b := 2)
    (fun x _ ↦ (plateauFun_contDiff.differentiable (by simp) x).hasDerivAt)
    ((plateauFun_contDiff.continuous_deriv (by simp)).intervalIntegrable 1 2)
  have hval2 : plateauFun 2 = 0 := by
    have h1 : Real.smoothTransition ((2 : ℝ) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp [plateauFun, h1]
  have hval1 : plateauFun 1 = -1 := by
    have hplus : Real.smoothTransition ((1 : ℝ) + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp [plateauFun, hplus]
  rw [hftc, hval2, hval1]
  norm_num

-- Non-vacuity check for `IsDivergenceCalibration` on `ℝ` with clamped ramp `u` and `Ω = (0, 1)`.
example :
    let u : ℝ → ℝ := fun x ↦ max 0 (min x 1)
    let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    ∃ ψ : 𝓓(⊤, ℝ),
      IsDivergenceCalibration volume ⊤ Ω ψ u ∧
        (∀ x ∈ Icc (0 : ℝ) 1, ψ x = -1) ∧
        TauCeti.totalVariationOn volume ⊤ u = 1 ∧
        u 0 = 0 ∧ u 1 = 1 := by
  refine ⟨plateauTestFun,
    ⟨plateauTestFun_norm_le, fun x hx ↦ plateauTestFun_divergence_zero hx, ?_⟩,
    fun x hx ↦ plateauTestFun_eq_neg_one hx, totalVariationOn_clampedRamp, by simp, by simp⟩
  rw [totalVariationOn_clampedRamp, integral_plateauTestFun_clampedRamp, ENNReal.ofReal_one]

end CalibrationMinimality

/-! ### Section 3: Coarea Truncation and Layer-Cake Decomposition -/

section CoareaTruncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- **Three-band coarea truncation layer-cake identity.** For `u` locally integrable on `Ω` and
thresholds `a ≤ b`, the total variation splits additively across `(-∞, a)`, `[a, b)`, and
`[b, ∞)`:
`|D(min u a)|(Ω) + |D(max a (min u b))|(Ω) + |D(max u b)|(Ω) = |Du|(Ω)`. -/
theorem coarea_truncation_layerCake_eq {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    {a b : ℝ} (hab : a ≤ b) :
    TauCeti.totalVariationOn μ Ω (fun x ↦ min (u x) a) +
        TauCeti.totalVariationOn μ Ω (fun x ↦ max a (min (u x) b)) +
        TauCeti.totalVariationOn μ Ω (fun x ↦ max (u x) b) =
      TauCeti.totalVariationOn μ Ω u := by
  have h1 : TauCeti.totalVariationOn μ Ω (fun x ↦ min (u x) a) +
      TauCeti.totalVariationOn μ Ω (fun x ↦ max (u x) a) =
      TauCeti.totalVariationOn μ Ω u :=
    TauCeti.totalVariationOn_min_const_add_max_const hu a
  have hmax_loc : LocallyIntegrableOn (fun x ↦ max (u x) a) Ω μ := by
    simpa only [Pi.sup_def] using hu.sup (locallyIntegrableOn_const a)
  have h2 : TauCeti.totalVariationOn μ Ω (fun x ↦ min (max (u x) a) b) +
      TauCeti.totalVariationOn μ Ω (fun x ↦ max (max (u x) a) b) =
      TauCeti.totalVariationOn μ Ω (fun x ↦ max (u x) a) :=
    TauCeti.totalVariationOn_min_const_add_max_const hmax_loc b
  have hmin_eq : (fun x ↦ min (max (u x) a) b) = fun x ↦ max a (min (u x) b) := by
    ext x
    rcases le_total (u x) a with hxa | hax
    · rw [max_eq_right hxa, min_eq_left hab, min_eq_left (hxa.trans hab), max_eq_left hxa]
    · rw [max_eq_left hax, max_eq_right (le_min hax hab)]
  have hmax_eq : (fun x ↦ max (max (u x) a) b) = fun x ↦ max (u x) b := by
    ext x
    rw [max_assoc, max_eq_right hab]
  rw [hmin_eq, hmax_eq] at h2
  rw [add_assoc, h2, h1]

/-- **Nonnegative coarea & layer-cake identity.** If `0 ≤ᵐ[μ.restrict Ω] u` and `u` is locally
integrable on `Ω`, then both the total variation and the `L¹(Ω)` norm are `(0, ∞)` layer-cake
integrals over superlevel sets `{t < u}`. -/
theorem coarea_layerCake_nonneg_eq {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    (hu0 : 0 ≤ᵐ[μ.restrict Ω] u) :
    TauCeti.totalVariationOn μ Ω u =
        ∫⁻ t in Ioi (0 : ℝ), TauCeti.perimeter μ Ω {x | t < u x} ∧
      ∫⁻ x in Ω, ‖u x‖ₑ ∂μ =
        ∫⁻ t in Ioi (0 : ℝ), μ.restrict Ω {x | t < u x} := by
  have htv : TauCeti.totalVariationOn μ Ω u =
      ∫⁻ t in Ioi (0 : ℝ), TauCeti.perimeter μ Ω {x | t < u x} := by
    rw [TauCeti.totalVariationOn_eq_lintegral_perimeter hu, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with hneg | hpos
    · have hnot : t ∉ Ioi (0 : ℝ) := not_lt.mpr hneg.le
      rw [indicator_of_notMem hnot]
      have hae_set : {x | t < u x} =ᵐ[μ.restrict Ω] (univ : Set E) := by
        filter_upwards [hu0] with x hx
        exact ⟨fun _ ↦ mem_univ x, fun _ ↦ hneg.trans_le hx⟩
      rw [TauCeti.perimeter_congr_ae hae_set, TauCeti.perimeter_univ]
    · rw [indicator_of_mem hpos]
  have hL1 : ∫⁻ x in Ω, ‖u x‖ₑ ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ.restrict Ω {x | t < u x} := by
    have hnorm : (fun x ↦ ‖u x‖ₑ) =ᵐ[μ.restrict Ω] fun x ↦ ENNReal.ofReal (u x) :=
      hu0.mono fun x hx ↦ Real.eNorm_of_nonneg hx
    rw [lintegral_congr_ae hnorm, lintegral_eq_lintegral_meas_lt (μ.restrict Ω)
      hu0 hu.aestronglyMeasurable.aemeasurable]
  exact ⟨htv, hL1⟩

/-- **Unconditional convergence of symmetric truncations.** For ANY locally integrable `u` on `Ω`
(even with infinite total variation), the truncated variations
`|D(max (-a) (min u a))|(Ω)` converge monotonically to `|Du|(Ω)` as `a → ∞`. -/
theorem tendsto_totalVariationOn_symmetric_truncation {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) :
    Tendsto (fun a : ℝ ↦ TauCeti.totalVariationOn μ Ω (fun x ↦ max (-a) (min (u x) a)))
      atTop (𝓝 (TauCeti.totalVariationOn μ Ω u)) := by
  -- Step 1: rewrite truncated variation via coarea over `[-a, a)`.
  have hco (a : ℝ) : TauCeti.totalVariationOn μ Ω (fun x ↦ max (-a) (min (u x) a)) =
      ∫⁻ t in Ico (-a) a, TauCeti.perimeter μ Ω {x | t < u x} :=
    TauCeti.totalVariationOn_max_min_const_eq_lintegral_perimeter hu (-a) a
  simp_rw [hco, ← lintegral_indicator measurableSet_Ico,
    TauCeti.totalVariationOn_eq_lintegral_perimeter hu]
  have hm : Measurable fun t ↦ TauCeti.perimeter μ Ω {x | t < u x} :=
    TauCeti.measurable_perimeter_setOf_lt hu.aestronglyMeasurable.aemeasurable
  -- Step 2: establish monotone convergence along integer thresholds `n : ℕ`.
  have hmono : Monotone fun n : ℕ ↦
      (Ico (-(n : ℝ)) (n : ℝ)).indicator fun t ↦ TauCeti.perimeter μ Ω {x | t < u x} := by
    intro i j hij t
    by_cases ht : t ∈ Ico (-(i : ℝ)) (i : ℝ)
    · have hij_r : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
      have htj : t ∈ Ico (-(j : ℝ)) (j : ℝ) := ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 hij_r⟩
      simp [ht, htj]
    · simp [ht]
  have hsup : ⋃ n : ℕ, Ico (-(n : ℝ)) (n : ℝ) = univ := by
    refine eq_univ_of_forall fun t ↦ mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact ⟨n, ⟨by linarith [neg_abs_le t], (le_abs_self t).trans_lt hn⟩⟩
  have hlim_nat : Tendsto (fun n : ℕ ↦
      ∫⁻ t, (Ico (-(n : ℝ)) (n : ℝ)).indicator (fun t ↦ TauCeti.perimeter μ Ω {x | t < u x}) t)
      atTop (𝓝 (∫⁻ t, TauCeti.perimeter μ Ω {x | t < u x})) := by
    have hsup_pt (t : ℝ) : (⨆ n : ℕ, (Ico (-(n : ℝ)) (n : ℝ)).indicator
        (fun s ↦ TauCeti.perimeter μ Ω {x | s < u x}) t) =
        TauCeti.perimeter μ Ω {x | t < u x} := by
      have ht_mem : ∃ n : ℕ, t ∈ Ico (-(n : ℝ)) (n : ℝ) := by
        have ht_u : t ∈ ⋃ n : ℕ, Ico (-(n : ℝ)) (n : ℝ) := hsup.symm ▸ mem_univ t
        exact mem_iUnion.mp ht_u
      rcases ht_mem with ⟨N, hN⟩
      refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ t) ?_
      exact le_iSup_of_le N (by rw [indicator_of_mem hN])
    have hl := lintegral_iSup (μ := volume) (fun n ↦ hm.indicator measurableSet_Ico) hmono
    simp_rw [hsup_pt] at hl
    rw [hl]
    exact tendsto_atTop_iSup fun i j hij ↦ lintegral_mono (hmono hij)
  -- Step 3: extend from `ℕ` to `atTop : Filter ℝ` via order-topology sandwiching.
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hlim_nat.eventually (lt_mem_nhds hc)).exists
    filter_upwards [eventually_ge_atTop (N : ℝ)] with a ha
    refine lt_of_lt_of_le hN (lintegral_mono fun t ↦ ?_)
    by_cases ht : t ∈ Ico (-(N : ℝ)) (N : ℝ)
    · have hta : t ∈ Ico (-a) a := ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 ha⟩
      simp [ht, hta]
    · simp [ht]
  · exact Eventually.of_forall fun a ↦ (lintegral_mono fun t ↦ indicator_le_self _ _ t).trans_lt hc

/-- **BV stability of interval clamping.** If `u ∈ MemBV μ Ω` and `a ≤ 0 ≤ b`, then the clamped
function `x ↦ max a (min (u x) b)` belongs to `MemBV μ Ω` on arbitrary-measure domains `Ω`; if
`μ Ω < ∞`, this holds for all `a, b : ℝ`. -/
theorem memBV_max_min_const {u : E → ℝ} (hu : TauCeti.MemBV μ Ω u) {a b : ℝ}
    (hdom : (a ≤ 0 ∧ 0 ≤ b) ∨ μ Ω ≠ ⊤) :
    TauCeti.MemBV μ Ω (fun x ↦ max a (min (u x) b)) := by
  have hvar : TauCeti.totalVariationOn μ Ω (fun x ↦ max a (min (u x) b)) < ⊤ :=
    (TauCeti.totalVariationOn_max_min_const_le hu.integrableOn.locallyIntegrableOn a b).trans_lt
      hu.totalVariationOn_lt_top
  refine TauCeti.memBV_iff.mpr ⟨?_, hvar⟩
  rcases hdom with ⟨ha0, hb0⟩ | hfin
  · -- Case 1: `a ≤ 0 ≤ b`, dominate by `|u|` when `a ≤ b` and vanish identically otherwise.
    rcases le_or_gt a b with hab | hba
    · refine Integrable.mono hu.integrableOn ?_ ?_
      · exact ((continuous_const.max
          (continuous_id.min continuous_const)).comp_aestronglyMeasurable
          hu.integrableOn.aestronglyMeasurable)
      · refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
        constructor
        · exact (le_min (neg_abs_le (u x)) (by linarith [abs_nonneg (u x)])).trans
            (le_max_right _ _)
        · exact max_le (ha0.trans (abs_nonneg _)) ((min_le_left _ _).trans (le_abs_self _))
    · have hconst : (fun x : E ↦ max a (min (u x) b)) = 0 := by
        ext x
        have ha_eq : a = 0 := by linarith
        rw [ha_eq]
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [hconst]
      exact integrableOn_zero
  · -- Case 2: `μ Ω ≠ ⊤`, use boundedness by `max |a| |b|` on a finite-measure domain.
    have hmeas : AEStronglyMeasurable (fun x ↦ max a (min (u x) b)) (μ.restrict Ω) :=
      (continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
        hu.integrableOn.aestronglyMeasurable
    have hbdd : ∀ᵐ x ∂μ.restrict Ω, ‖max a (min (u x) b)‖ ≤ max |a| |b| := by
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [le_max_left a (min (u x) b), neg_abs_le a, le_max_left |a| |b|]
      · exact max_le ((le_abs_self a).trans (le_max_left _ _))
          ((min_le_right _ _).trans ((le_abs_self b).trans (le_max_right _ _)))
    have : IsFiniteMeasure (μ.restrict Ω) :=
      ⟨lt_top_iff_ne_top.mpr (by simpa [Measure.restrict_apply_univ] using hfin)⟩
    exact (memLp_top_of_bound hmeas (max |a| |b|) hbdd).integrable le_top

-- Sanity check for three-band coarea splitting on the clamped ramp at `a = 1 / 3`, `b = 2 / 3`.
example :
    let u : ℝ → ℝ := fun x ↦ max 0 (min x 1)
    TauCeti.totalVariationOn volume ⊤ (fun x ↦ min (u x) (1 / 3)) +
        TauCeti.totalVariationOn volume ⊤ (fun x ↦ max (1 / 3) (min (u x) (2 / 3))) +
        TauCeti.totalVariationOn volume ⊤ (fun x ↦ max (u x) (2 / 3)) =
      TauCeti.totalVariationOn volume ⊤ u := by
  let u : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hu : LocallyIntegrableOn u ⊤ volume :=
    ((continuous_const.max
      (continuous_id.min continuous_const)).locallyIntegrable).locallyIntegrableOn _
  exact coarea_truncation_layerCake_eq hu (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)

end CoareaTruncation

/-! ### Section 4: Smooth Strict Approximation and Lower Semicontinuity Transfer -/

section SmoothApproximationTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiffOn_one_locallyLipschitzOn {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω) :
    LocallyLipschitzOn Ω f := fun x hx ↦ by
  obtain ⟨K, t, ht, hK⟩ := (hf.contDiffAt (Ω.isOpen.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- **Lower semicontinuity along `C¹(Ω)` approximations converging in `L¹_loc(Ω)`.** If `u` is
locally integrable on `Ω` and `w i → u` in `L¹_loc(Ω)` with `ContDiffOn ℝ 1 (w i) Ω` eventually
along `l`, then `|Du|(Ω) ≤ liminf_l ∫_Ω ‖∇(w i)‖`. -/
theorem smoothApprox_lowerSemicontinuity_tv {ι : Type*} {l : Filter ι}
    {w : ι → E → ℝ} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    (hw : ∀ᶠ i in l, ContDiffOn ℝ 1 (w i) Ω)
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun i ↦ ∫⁻ x in K, ‖w i x - u x‖ₑ ∂μ) l (𝓝 0)) :
    TauCeti.totalVariationOn μ Ω u ≤
      liminf (fun i ↦ ∫⁻ x in Ω, ‖fderiv ℝ (w i) x‖ₑ ∂μ) l := by
  have hloc : ∀ᶠ i in l, LocallyIntegrableOn (w i) Ω μ :=
    hw.mono fun _ hi ↦ hi.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have heq : (fun i ↦ TauCeti.totalVariationOn μ Ω (w i)) =ᶠ[l]
      fun i ↦ ∫⁻ x in Ω, ‖fderiv ℝ (w i) x‖ₑ ∂μ :=
    hw.mono fun _ hi ↦
      (contDiffOn_one_locallyLipschitzOn hi).totalVariationOn_eq_setLIntegral_enorm_fderiv
  rw [← liminf_congr heq]
  exact TauCeti.totalVariationOn_le_liminf hloc hu hconv

/-- **Lower semicontinuity along `C¹(Ω)` approximations converging in `L¹(Ω)`.** -/
theorem smoothApprox_lowerSemicontinuity_tv_of_tendsto_L1 {ι : Type*} {l : Filter ι}
    {w : ι → E → ℝ} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    (hw : ∀ᶠ i in l, ContDiffOn ℝ 1 (w i) Ω)
    (hconv : Tendsto (fun i ↦ ∫⁻ x in Ω, ‖w i x - u x‖ₑ ∂μ) l (𝓝 0)) :
    TauCeti.totalVariationOn μ Ω u ≤
      liminf (fun i ↦ ∫⁻ x in Ω, ‖fderiv ℝ (w i) x‖ₑ ∂μ) l :=
  smoothApprox_lowerSemicontinuity_tv hu hw fun _ _ hKΩ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ ↦ zero_le)
      fun _ ↦ lintegral_mono_set hKΩ

/-- **Meyers–Serrin relaxation identity.** For any `u` locally integrable on `Ω`, `|Du|(Ω)`
equals the infimum of `liminf_{n → ∞} ∫_Ω ‖∇(w n)‖` over all sequences `w n ∈ C^∞(Ω)` converging
to `u` in `L¹(Ω)`. -/
theorem totalVariationOn_eq_iInf_liminf_contDiffOn {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) :
    TauCeti.totalVariationOn μ Ω u =
      ⨅ (w : ℕ → E → ℝ)
        (_ : (∀ n, ContDiffOn ℝ ∞ (w n) Ω) ∧
          Tendsto (fun n ↦ ∫⁻ x in Ω, ‖w n x - u x‖ₑ ∂μ) atTop (𝓝 0)),
        liminf (fun n ↦ ∫⁻ x in Ω, ‖fderiv ℝ (w n) x‖ₑ ∂μ) atTop := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun w ⟨hw_smooth, hw_L1⟩ ↦ ?_
    exact smoothApprox_lowerSemicontinuity_tv_of_tendsto_L1 hu
      (.of_forall fun n ↦ (hw_smooth n).of_le (by simp)) hw_L1
  · obtain ⟨w, hw_smooth, hw_L1, hw_grad⟩ :=
      hu.exists_contDiffOn_tendsto_setLIntegral_enorm_fderiv
    refine iInf₂_le_of_le w ⟨hw_smooth, hw_L1⟩ ?_
    rw [hw_grad.liminf_eq]

/-- **Strict smooth approximation in `TauCeti.BV μ Ω`.** Every `u : TauCeti.BV μ Ω` admits a
sequence `w n ∈ C^∞(Ω) ∩ BV(Ω)` converging to `u` in `L¹(Ω)` with `|D(w n)|(Ω) → |Du|(Ω)` and
`‖BV.ofFunction (w n) _‖ → ‖u‖`. -/
theorem bv_strictApprox_norm_tendsto (u : TauCeti.BV μ Ω) :
    ∃ (w : ℕ → E → ℝ) (hwBV : ∀ n, TauCeti.MemBV μ Ω (w n)),
      (∀ n, ContDiffOn ℝ ∞ (w n) Ω) ∧
        Tendsto (fun n ↦ ∫⁻ x in Ω, ‖w n x - u x‖ₑ ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ TauCeti.totalVariationOn μ Ω (w n)) atTop
          (𝓝 (TauCeti.totalVariationOn μ Ω u)) ∧
        Tendsto (fun n ↦ ‖TauCeti.BV.ofFunction (w n) (hwBV n)‖) atTop (𝓝 ‖u‖) := by
  -- Step 1: extract strict smooth approximation and shift tail into `BV(Ω)`.
  obtain ⟨w, hw_smooth, hw_L1, hw_tv⟩ :=
    u.integrableOn.locallyIntegrableOn.exists_contDiffOn_strict_approximation
  have hfin_u : TauCeti.totalVariationOn μ Ω u ≠ (∞ : ℝ≥0∞) := u.totalVariationOn_lt_top.ne
  have hev_L1 : ∀ᶠ n in atTop, ∫⁻ x in Ω, ‖w n x - u x‖ₑ ∂μ < (∞ : ℝ≥0∞) :=
    hw_L1.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hev_tv : ∀ᶠ n in atTop, TauCeti.totalVariationOn μ Ω (w n) < (∞ : ℝ≥0∞) :=
    hw_tv.eventually (gt_mem_nhds u.totalVariationOn_lt_top)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_L1.and hev_tv)
  let w' : ℕ → E → ℝ := fun n ↦ w (n + N)
  have hw'_smooth : ∀ n, ContDiffOn ℝ ∞ (w' n) Ω := fun n ↦ hw_smooth (n + N)
  have hw'_L1 : Tendsto (fun n ↦ ∫⁻ x in Ω, ‖w' n x - u x‖ₑ ∂μ) atTop (𝓝 0) :=
    hw_L1.comp (tendsto_add_atTop_nat N)
  have hw'_tv : Tendsto (fun n ↦ TauCeti.totalVariationOn μ Ω (w' n)) atTop
      (𝓝 (TauCeti.totalVariationOn μ Ω u)) :=
    hw_tv.comp (tendsto_add_atTop_nat N)
  have hw'_BV : ∀ n, TauCeti.MemBV μ Ω (w' n) := fun n ↦ by
    have hNn := hN (n + N) (Nat.le_add_left N n)
    have hdiff_int : IntegrableOn (fun x ↦ w' n x - u x) Ω μ :=
      ⟨((hw'_smooth n).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).sub
        u.integrableOn.aestronglyMeasurable, hNn.1⟩
    have hw_int : IntegrableOn (w' n) Ω μ :=
      (hdiff_int.add u.integrableOn).congr (ae_of_all _ fun x ↦ by simp)
    exact TauCeti.memBV_iff.mpr ⟨hw_int, hNn.2⟩
  refine ⟨w', hw'_BV, hw'_smooth, hw'_L1, hw'_tv, ?_⟩
  -- Step 2: prove `L¹(Ω)` norm convergence `‖(ofFunction (w' n)).toL1‖ → ‖u.toL1‖`.
  have hL1_toL1 : Tendsto (fun n ↦ ‖(TauCeti.BV.ofFunction (w' n) (hw'_BV n)).toL1‖) atTop
      (𝓝 ‖u.toL1‖) := by
    have hdist : Tendsto (fun n ↦ ‖(TauCeti.BV.ofFunction (w' n) (hw'_BV n)).toL1 - u.toL1‖)
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun n ↦ (∫⁻ x in Ω, ‖w' n x - u x‖ₑ ∂μ).toReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hw'_L1
      refine hreal.congr fun n ↦ ?_
      have heq_ae : ⇑((TauCeti.BV.ofFunction (w' n) (hw'_BV n)).toL1 - u.toL1) =ᵐ[μ.restrict Ω]
          fun x ↦ w' n x - u x := by
        have h1 : (TauCeti.BV.ofFunction (w' n) (hw'_BV n) : E → ℝ) =ᵐ[μ.restrict Ω] w' n :=
          TauCeti.BV.coeFn_ofFunction (w' n) (hw'_BV n)
        filter_upwards [Lp.coeFn_sub (TauCeti.BV.ofFunction (w' n) (hw'_BV n)).toL1 u.toL1,
          h1] with x hsub hx1
        rw [hsub, Pi.sub_apply]
        change (TauCeti.BV.ofFunction (w' n) (hw'_BV n) : E → ℝ) x - u x = w' n x - u x
        rw [hx1]
      have hmeas_diff : AEStronglyMeasurable (fun x ↦ w' n x - u x) (μ.restrict Ω) :=
        ((hw'_BV n).integrableOn.aestronglyMeasurable).sub u.integrableOn.aestronglyMeasurable
      rw [Lp.norm_def, eLpNorm_congr_ae heq_ae, eLpNorm_one_eq_lintegral_eNorm hmeas_diff]
    have hcont : Continuous fun y : E →₁[μ.restrict Ω] ℝ ↦ ‖y‖ := continuous_norm
    have htend : Tendsto (fun n ↦ (TauCeti.BV.ofFunction (w' n) (hw'_BV n)).toL1) atTop
        (𝓝 u.toL1) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hdist
    exact (hcont.tendsto u.toL1).comp htend
  -- Step 3: combine `L¹(Ω)` norm convergence with real total-variation convergence.
  have htv_real : Tendsto (fun n ↦ (TauCeti.totalVariationOn μ Ω
      (TauCeti.BV.ofFunction (w' n) (hw'_BV n))).toReal) atTop
      (𝓝 (TauCeti.totalVariationOn μ Ω u).toReal) := by
    simp_rw [TauCeti.BV.totalVariationOn_ofFunction]
    exact ((ENNReal.tendsto_toReal hfin_u).comp hw'_tv).congr fun _ ↦ rfl
  simp_rw [TauCeti.BV.norm_def]
  exact hL1_toL1.add htv_real

/-- **Closedness transfer for `C¹(Ω)` approximations in `L¹(Ω)`.** If `u` is integrable on `Ω`
and `w i → u` in `L¹(Ω)` along a filter `l` with `ContDiffOn ℝ 1 (w i) Ω` eventually and
`liminf_l ∫_Ω ‖∇(w i)‖ ≤ C < ∞`, then `u ∈ MemBV μ Ω` with `|Du|(Ω) ≤ C`. -/
theorem memBV_of_tendsto_L1_of_fderiv_bounded {ι : Type*} {l : Filter ι}
    {w : ι → E → ℝ} {u : E → ℝ} (hu : IntegrableOn u Ω μ)
    (hw : ∀ᶠ i in l, ContDiffOn ℝ 1 (w i) Ω)
    (hconv : Tendsto (fun i ↦ ∫⁻ x in Ω, ‖w i x - u x‖ₑ ∂μ) l (𝓝 0))
    {C : ℝ≥0∞} (hC : C < (∞ : ℝ≥0∞))
    (hlim : liminf (fun i ↦ ∫⁻ x in Ω, ‖fderiv ℝ (w i) x‖ₑ ∂μ) l ≤ C) :
    TauCeti.MemBV μ Ω u ∧ TauCeti.totalVariationOn μ Ω u ≤ C := by
  have htv : TauCeti.totalVariationOn μ Ω u ≤ C :=
    (smoothApprox_lowerSemicontinuity_tv_of_tendsto_L1 hu.locallyIntegrableOn hw hconv).trans hlim
  exact ⟨TauCeti.memBV_iff.mpr ⟨hu, htv.trans_lt hC⟩, htv⟩

end SmoothApproximationTransfer

end PaperLib.Analysis.BoundedVariation

end
