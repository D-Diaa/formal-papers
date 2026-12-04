/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.TimeScales.Exponential
public import PaperLib.Analysis.TimeScales.IteratedIntegral

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Complex Hilger Exponential, Vector Dynamic Derivatives, and Periodicity on Time Scales

This module extends `PaperLib.Analysis.TimeScales.Exponential` and
`PaperLib.Analysis.TimeScales.IteratedIntegral` with the complex Hilger exponential function
`TimeScale.hilgerExp`, complex regressivity, cylinder continuity for complex-valued functions,
vector $\Delta$-derivatives and jump/continuity APIs for both `hilgerExp` and `timeScaleExp`, the
positive-real-part circle-plus product formula, periodicity shift and monodromy invariance, and
scaled-integer specializations under standard Lean axioms:

1. **Complex regressivity & cylinder transformation**: `TimeScale.IsComplexRegressive`,
   `TimeScale.IsRegressive.toComplex`, `TimeScale.exp_mu_mul_cylinderTransformC_of_ne_zero`,
   `TimeScale.exp_mu_mul_cylinderTransformC`, and
   `TimeScale.IsRdContinuous.cylinderTransformC_complex`.
2. **Complex Hilger exponential `hilgerExp`**: `TimeScale.hilgerExp`, cocycle, inversion, forward
   jump, continuity, $\mathrm{rd}$-continuity, vector $\Delta$-derivative
   `TimeScale.hasVecDeltaDerivAt_hilgerExp`, compatibility with `timeScaleExpC` and `timeScaleExp`,
   and the circle-plus product identities `TimeScale.hilgerExp_mul_of_re_pos` and
   `TimeScale.hilgerExp_I_mul_hilgerExp_neg_I`.
3. **Real `timeScaleExp` extensions & periodicity**: `TimeScale.timeScaleExp_sigma`,
   `TimeScale.continuousOn_timeScaleExp_left`, `TimeScale.isRdContinuous_timeScaleExp_left`,
   `TimeScale.hasVecDeltaDerivAt_timeScaleExp`, `TimeScale.hasDeltaDerivAt_timeScaleExp_kappaTop`,
   `TimeScale.signedDeltaIntegral_add_period_of_periodic`,
   `TimeScale.IsPeriodic.hilgerExp_add_period`, `TimeScale.IsPeriodic.timeScaleExp_add_period`,
   `TimeScale.IsPeriodic.timeScaleExp_period_eq`, and `TimeScale.timeScaleExp_scaledInt_eq`.
-/

public section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace TimeScale

/-! ### 1. Complex Regressivity and Cylinder Continuity -/

section ComplexRegressiveAndCylinder

/-- A complex-valued function `p : ℝ → ℂ` is regressive on a time scale `𝕋` if
`1 + 𝕋.mu t * p t ≠ 0` at every `t ∈ 𝕋.kappaTop`. -/
@[expose] def IsComplexRegressive (𝕋 : TimeScale) (p : ℝ → ℂ) : Prop :=
  ∀ t ∈ 𝕋.kappaTop, 1 + (𝕋.mu t : ℂ) * p t ≠ 0

/-- Definitional expansion of `TimeScale.IsComplexRegressive`. -/
theorem isComplexRegressive_def (𝕋 : TimeScale) (p : ℝ → ℂ) :
    𝕋.IsComplexRegressive p = ∀ t ∈ 𝕋.kappaTop, 1 + (𝕋.mu t : ℂ) * p t ≠ 0 :=
  rfl

/-- Characterization of `TimeScale.IsComplexRegressive`. -/
@[simp, grind =]
theorem isComplexRegressive_iff {𝕋 : TimeScale} {p : ℝ → ℂ} :
    𝕋.IsComplexRegressive p ↔ ∀ t ∈ 𝕋.kappaTop, 1 + (𝕋.mu t : ℂ) * p t ≠ 0 :=
  Iff.rfl

/-- Complexification of a real regressive function is complex-regressive. -/
theorem IsRegressive.toComplex {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p) :
    𝕋.IsComplexRegressive (fun t ↦ (p t : ℂ)) := by
  intro t ht hzero
  dsimp only at hzero
  apply hp.2 t ht
  exact_mod_cast hzero

/-- On all of `𝕋`, `1 + (𝕋.mu t : ℂ) * p t ≠ 0` whenever `p` is complex-regressive on `𝕋`. -/
theorem IsComplexRegressive.one_add_mu_mul_ne_zero {𝕋 : TimeScale} {p : ℝ → ℂ}
    (hp : 𝕋.IsComplexRegressive p) {t : ℝ} (ht : t ∈ 𝕋) :
    1 + (𝕋.mu t : ℂ) * p t ≠ 0 := by
  by_cases hkt : t ∈ 𝕋.kappaTop
  · exact hp t hkt
  · have hmu : 𝕋.mu t = 0 := by
      rw [mu_def, sigma_eq_self_of_not_exists (fun ⟨s, hs, hts⟩ ↦ hkt ⟨ht, Or.inl ⟨s, hs, hts⟩⟩),
        sub_self]
    simp [hmu]

/-- Fundamental exponential-cylinder identity `exp (μ(t) * ξ_{μ(t)}(p(t))) = 1 + μ(t) * p(t)`
whenever `1 + μ(t) * p(t) ≠ 0`. -/
theorem exp_mu_mul_cylinderTransformC_of_ne_zero {𝕋 : TimeScale} {p : ℝ → ℂ} {t : ℝ}
    (hne : 1 + (𝕋.mu t : ℂ) * p t ≠ 0) :
    Complex.exp ((𝕋.mu t : ℂ) * cylinderTransformC (𝕋.mu t) (p t)) =
      1 + (𝕋.mu t : ℂ) * p t := by
  by_cases hmu : 𝕋.mu t = 0
  · simp [hmu]
  · have hmu_c : (𝕋.mu t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu
    rw [cylinderTransformC_of_ne_zero hmu]
    have hmul : (𝕋.mu t : ℂ) * (1 / (𝕋.mu t : ℂ) * Complex.log (1 + (𝕋.mu t : ℂ) * p t)) =
        Complex.log (1 + (𝕋.mu t : ℂ) * p t) := by
      field_simp [hmu_c]
    rw [hmul, Complex.exp_log hne]

/-- Fundamental exponential-cylinder identity for complex-regressive `p` at `t ∈ 𝕋`. -/
theorem exp_mu_mul_cylinderTransformC {𝕋 : TimeScale} {p : ℝ → ℂ}
    (hp : 𝕋.IsComplexRegressive p) {t : ℝ} (ht : t ∈ 𝕋) :
    Complex.exp ((𝕋.mu t : ℂ) * cylinderTransformC (𝕋.mu t) (p t)) =
      1 + (𝕋.mu t : ℂ) * p t :=
  exp_mu_mul_cylinderTransformC_of_ne_zero (hp.one_add_mu_mul_ne_zero ht)

private noncomputable def complexLogSlope (w : ℂ) : ℂ :=
  if w = 0 then 1 else Complex.log (1 + w) / w

private lemma complexLogSlope_zero : complexLogSlope 0 = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma continuousAt_complexLogSlope_zero : ContinuousAt complexLogSlope 0 := by
  have hderiv : HasDerivAt Complex.log (1 : ℂ) 1 := by
    simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have hslope : Tendsto (fun w : ℂ ↦ Complex.log (1 + w) / w) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    simp [smul_eq_mul, div_eq_inv_mul]
  rw [continuousAt_iff_punctured_nhds, complexLogSlope_zero]
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h hw).symm

private lemma cylinderTransformC_eq_complexLogSlope_mul (𝕋 : TimeScale) (p : ℝ → ℂ) (t : ℝ) :
    cylinderTransformC (𝕋.mu t) (p t) = complexLogSlope ((𝕋.mu t : ℂ) * p t) * p t := by
  by_cases hmu : 𝕋.mu t = 0
  · rw [hmu, cylinderTransformC_zero, Complex.ofReal_zero, zero_mul, complexLogSlope_zero,
      one_mul]
  · rw [cylinderTransformC_of_ne_zero hmu]
    by_cases hp : p t = 0
    · simp [hp]
    · have hmu_c : (𝕋.mu t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu
      have hw : (𝕋.mu t : ℂ) * p t ≠ 0 := mul_ne_zero hmu_c hp
      rw [complexLogSlope, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      field_simp [hmu_c, hp]

private lemma mu_tendsto_zero_of_sigma_eq {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋)
    (hsig : 𝕋.sigma t = t) :
    Tendsto 𝕋.mu (nhdsWithin t (𝕋 : Set ℝ)) (𝓝 0) := by
  by_cases hgt : ∃ u ∈ 𝕋, t < u
  · exact mu_tendsto_zero_of_isRightDense ⟨ht, hgt, hsig⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε, hε, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (𝕋.mu_nonneg s)]
    rw [Real.dist_eq] at hst
    rcases lt_trichotomy s t with hlt | rfl | hgt_s
    · have hsig_s : 𝕋.sigma s ≤ t := sigma_le_of_mem_of_lt ht hlt
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hst
      rw [mu_def]
      linarith
    · rw [mu_def, hsig, sub_self]
      exact hε
    · exact absurd ⟨s, hs, hgt_s⟩ hgt

/-- If `p : ℝ → ℂ` is `rd`-continuous on `𝕋`, then `τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)` is
`rd`-continuous on `𝕋`. -/
theorem IsRdContinuous.cylinderTransformC_complex {𝕋 : TimeScale} {p : ℝ → ℂ}
    (hp : 𝕋.IsRdContinuous p) :
    𝕋.IsRdContinuous (fun τ ↦ TimeScale.cylinderTransformC (𝕋.mu τ) (p τ)) := by
  have hmu_c : 𝕋.IsRdContinuous (fun τ : ℝ ↦ (𝕋.mu τ : ℂ)) :=
    𝕋.isRdContinuous_mu.comp_continuous Complex.continuous_ofReal
  have hw : 𝕋.IsRdContinuous (fun τ : ℝ ↦ (𝕋.mu τ : ℂ) * p τ) := hmu_c.mul hp
  refine ⟨fun t hrd ↦ ?_, fun t hld ↦ ?_⟩
  · have hmu0 : (𝕋.mu t : ℂ) * p t = 0 := by
      rw [hrd.mu_eq_zero, Complex.ofReal_zero, zero_mul]
    have hcat : ContinuousAt complexLogSlope ((𝕋.mu t : ℂ) * p t) :=
      hmu0 ▸ continuousAt_complexLogSlope_zero
    have h1 : ContinuousWithinAt (fun s ↦ complexLogSlope ((𝕋.mu s : ℂ) * p s))
        (𝕋 : Set ℝ) t :=
      ContinuousAt.comp_continuousWithinAt (g := complexLogSlope)
        (f := fun s ↦ (𝕋.mu s : ℂ) * p s) hcat (hw.1 t hrd)
    have h2 : ContinuousWithinAt (fun s ↦ complexLogSlope ((𝕋.mu s : ℂ) * p s) * p s)
        (𝕋 : Set ℝ) t :=
      h1.mul (hp.1 t hrd)
    exact h2.congr (fun s _ ↦ cylinderTransformC_eq_complexLogSlope_mul 𝕋 p s)
      (cylinderTransformC_eq_complexLogSlope_mul 𝕋 p t)
  · rcases hp.2 t hld with ⟨Lp, hLp⟩
    have hmu_lim := mu_tendsto_zero_of_isLeftDense hld
    have hw_lim : Tendsto (fun s : ℝ ↦ (𝕋.mu s : ℂ) * p s)
        (𝓝[(𝕋 : Set ℝ) ∩ Set.Iio t] t) (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp hmu_lim
      simpa using h1.mul hLp
    refine ⟨Lp, ?_⟩
    have hprod := (continuousAt_complexLogSlope_zero.tendsto.comp hw_lim).mul hLp
    rw [complexLogSlope_zero, one_mul] at hprod
    exact hprod.congr fun s ↦ (cylinderTransformC_eq_complexLogSlope_mul 𝕋 p s).symm

end ComplexRegressiveAndCylinder

/-! ### 2. Complex Hilger Exponential and Circle-Plus Product Identities -/

section HilgerExp

/-- The complex Hilger exponential function
$e_p(t, s) = \exp\!\left(\int_s^t \xi_{\mu(\tau)}(p(\tau))\,\Delta\tau\right)$ on `𝕋` for
complex-valued `p : ℝ → ℂ`. -/
@[expose] noncomputable def hilgerExp (𝕋 : TimeScale) (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  Complex.exp (𝕋.signedDeltaIntegral s t fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ))

/-- Unfolding lemma for `TimeScale.hilgerExp`. -/
theorem hilgerExp_def (𝕋 : TimeScale) (p : ℝ → ℂ) (t s : ℝ) :
    𝕋.hilgerExp p t s =
      Complex.exp (𝕋.signedDeltaIntegral s t fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)) :=
  rfl

/-- Normalization at identical endpoints: `𝕋.hilgerExp p s s = 1`. -/
@[simp]
theorem hilgerExp_self (𝕋 : TimeScale) (p : ℝ → ℂ) (s : ℝ) :
    𝕋.hilgerExp p s s = 1 := by
  simp [hilgerExp_def]

/-- Nonvanishing of the complex Hilger exponential: `𝕋.hilgerExp p t s ≠ 0`. -/
theorem hilgerExp_ne_zero (𝕋 : TimeScale) (p : ℝ → ℂ) (t s : ℝ) :
    𝕋.hilgerExp p t s ≠ 0 :=
  Complex.exp_ne_zero _

/-- Semigroup (cocycle) identity `e_p(t, u) * e_p(u, s) = e_p(t, s)` for `rd`-continuous `p` and
`t, u, s ∈ 𝕋`. -/
theorem hilgerExp_mul_hilgerExp {𝕋 : TimeScale} {p : ℝ → ℂ} (hp : 𝕋.IsRdContinuous p)
    {t u s : ℝ} (ht : t ∈ 𝕋) (hu : u ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.hilgerExp p t u * 𝕋.hilgerExp p u s = 𝕋.hilgerExp p t s := by
  rw [hilgerExp_def, hilgerExp_def, hilgerExp_def, ← Complex.exp_add, add_comm,
    IsRdContinuous.signedDeltaIntegral_add hp.cylinderTransformC_complex hs hu ht]

/-- Reciprocal identity `(𝕋.hilgerExp p t s)⁻¹ = 𝕋.hilgerExp p s t`. -/
theorem hilgerExp_inv (𝕋 : TimeScale) (p : ℝ → ℂ) (t s : ℝ) :
    (𝕋.hilgerExp p t s)⁻¹ = 𝕋.hilgerExp p s t := by
  rw [hilgerExp_def, hilgerExp_def, signedDeltaIntegral_swap 𝕋 s t, Complex.exp_neg]

/-- Forward jump identity `e_p(σ(t), s) = (1 + μ(t) * p(t)) * e_p(t, s)` for `t, s ∈ 𝕋` and
`rd`-continuous complex-regressive `p`. -/
theorem hilgerExp_sigma {𝕋 : TimeScale} {p : ℝ → ℂ} (hp : 𝕋.IsRdContinuous p)
    (hreg : 𝕋.IsComplexRegressive p) {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.hilgerExp p (𝕋.sigma t) s = (1 + (𝕋.mu t : ℂ) * p t) * 𝕋.hilgerExp p t s := by
  rw [← hilgerExp_mul_hilgerExp hp (sigma_mem ht) ht hs, hilgerExp_def,
    signedDeltaIntegral_sigma ht, Complex.real_smul, exp_mu_mul_cylinderTransformC hreg ht]

/-- Continuity of `t ↦ 𝕋.hilgerExp p t s` on `𝕋` for `s ∈ 𝕋` and `rd`-continuous `p`. -/
theorem continuousOn_hilgerExp_left {𝕋 : TimeScale} {p : ℝ → ℂ} (hp : 𝕋.IsRdContinuous p)
    {s : ℝ} (hs : s ∈ 𝕋) :
    ContinuousOn (fun t ↦ 𝕋.hilgerExp p t s) (𝕋 : Set ℝ) :=
  Complex.continuous_exp.comp_continuousOn
    (continuousOn_signedDeltaIntegral hs hp.cylinderTransformC_complex)

/-- `rd`-continuity of `t ↦ 𝕋.hilgerExp p t s` on `𝕋` for `s ∈ 𝕋` and `rd`-continuous `p`. -/
theorem isRdContinuous_hilgerExp_left {𝕋 : TimeScale} {p : ℝ → ℂ} (hp : 𝕋.IsRdContinuous p)
    {s : ℝ} (hs : s ∈ 𝕋) :
    𝕋.IsRdContinuous (fun t ↦ 𝕋.hilgerExp p t s) :=
  continuousOn_isRdContinuous (continuousOn_hilgerExp_left hp hs)

/-- Vector $\Delta$-derivative of `τ ↦ 𝕋.hilgerExp p τ s` at any `t ∈ 𝕋.kappaTop` where `p` is
continuous within `𝕋`. -/
theorem hasVecDeltaDerivAt_hilgerExp_of_continuousWithinAt {𝕋 : TimeScale} {p : ℝ → ℂ}
    (hp : 𝕋.IsRdContinuous p) (hreg : 𝕋.IsComplexRegressive p) {s t : ℝ} (hs : s ∈ 𝕋)
    (ht : t ∈ 𝕋.kappaTop) (hcont : ContinuousWithinAt p (𝕋 : Set ℝ) t) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerExp p τ s)
      (p t * 𝕋.hilgerExp p t s) t := by
  have htT : t ∈ 𝕋 := 𝕋.kappaTop_subset_carrier ht
  rcases eq_or_lt_of_le (𝕋.le_sigma t) with hsig | hrs
  · have hmu0 : 𝕋.mu t = 0 := by rw [mu_def, hsig.symm, sub_self]
    have hw_lim : Tendsto (fun τ : ℝ ↦ (𝕋.mu τ : ℂ) * p τ) (nhdsWithin t (𝕋 : Set ℝ)) (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp
        (mu_tendsto_zero_of_sigma_eq htT hsig.symm)
      simpa using h1.mul hcont
    have hg_cont : ContinuousWithinAt (fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ))
        (𝕋 : Set ℝ) t := by
      rw [ContinuousWithinAt, hmu0, cylinderTransformC_zero]
      have hprod := (continuousAt_complexLogSlope_zero.tendsto.comp hw_lim).mul hcont
      rw [complexLogSlope_zero, one_mul] at hprod
      exact hprod.congr fun τ ↦ (cylinderTransformC_eq_complexLogSlope_mul 𝕋 p τ).symm
    have hF := hasVecDeltaDerivAt_signedDeltaIntegral hs ht hp.cylinderTransformC_complex hg_cont
    rw [hmu0, cylinderTransformC_zero,
      PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_sigma_eq ht hsig.symm] at hF
    have hexp := hF.cexp
    rw [mul_comm] at hexp
    exact (PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_sigma_eq ht hsig.symm).mpr hexp
  · rw [PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_lt_sigma ht hrs]
    refine ⟨continuousOn_hilgerExp_left hp hs t htT, ?_⟩
    have hmu_ne : 𝕋.mu t ≠ 0 := by rw [mu_def]; linarith
    rw [hilgerExp_sigma hp hreg htT hs, Complex.real_smul]
    have hnum : (1 + (𝕋.mu t : ℂ) * p t) * 𝕋.hilgerExp p t s - 𝕋.hilgerExp p t s =
        (𝕋.mu t : ℂ) * (p t * 𝕋.hilgerExp p t s) := by
      ring
    rw [hnum, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hmu_ne,
      Complex.ofReal_one, one_mul]

/-- Fundamental vector $\Delta$-differential equation `(e_p(·, s))^Δ(t) = p(t) * e_p(t, s)` at
every `t ∈ 𝕋` admitting a strictly larger point `u ∈ 𝕋` (`s ∈ 𝕋`, `p` `rd`-continuous and
complex-regressive). -/
theorem hasVecDeltaDerivAt_hilgerExp {𝕋 : TimeScale} {p : ℝ → ℂ} (hp : 𝕋.IsRdContinuous p)
    (hreg : 𝕋.IsComplexRegressive p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋)
    (hgt : ∃ u ∈ 𝕋, t < u) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerExp p τ s)
      (p t * 𝕋.hilgerExp p t s) t := by
  rcases isRightDense_or_isRightScattered ht hgt with hrd | hrs
  · exact hasVecDeltaDerivAt_hilgerExp_of_continuousWithinAt hp hreg hs hrd.mem_kappaTop
      (hp.1 t hrd)
  · rw [PaperLib.TimeScale.hasVecDeltaDerivAt_iff_of_lt_sigma hrs.mem_kappaTop hrs.2]
    refine ⟨continuousOn_hilgerExp_left hp hs t ht, ?_⟩
    have hmu_ne : 𝕋.mu t ≠ 0 := hrs.mu_pos.ne'
    rw [hilgerExp_sigma hp hreg ht hs, Complex.real_smul]
    have hnum : (1 + (𝕋.mu t : ℂ) * p t) * 𝕋.hilgerExp p t s - 𝕋.hilgerExp p t s =
        (𝕋.mu t : ℂ) * (p t * 𝕋.hilgerExp p t s) := by
      ring
    rw [hnum, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hmu_ne,
      Complex.ofReal_one, one_mul]

/-- Vector $\Delta$-differential equation for `𝕋.hilgerExp` at any non-maximal point
`t ∈ 𝕋.kappaTop`. -/
theorem hasVecDeltaDerivAt_hilgerExp_kappaTop {𝕋 : TimeScale} {p : ℝ → ℂ}
    (hp : 𝕋.IsRdContinuous p) (hreg : 𝕋.IsComplexRegressive p) {s t : ℝ} (hs : s ∈ 𝕋)
    (ht : t ∈ 𝕋.kappaTop) (hnotmax : ¬ IsGreatest (𝕋 : Set ℝ) t) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun τ ↦ 𝕋.hilgerExp p τ s)
      (p t * 𝕋.hilgerExp p t s) t := by
  have hgt : ∃ u ∈ 𝕋, t < u := by
    by_contra hne
    exact hnotmax ⟨ht.1, fun u hu ↦ not_lt.mp fun htu ↦ hne ⟨u, hu, htu⟩⟩
  exact hasVecDeltaDerivAt_hilgerExp hp hreg hs ht.1 hgt

/-- Compatibility of `hilgerExp` on complexified real functions with `timeScaleExpC`. -/
theorem hilgerExp_ofReal_eq_timeScaleExpC (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.hilgerExp (fun τ ↦ (p τ : ℂ)) t s = 𝕋.timeScaleExpC p t s :=
  rfl

/-- Compatibility between real `timeScaleExp` and complex `hilgerExp` for regressive real `p`
and `t, s ∈ 𝕋`. -/
theorem ofReal_timeScaleExp_eq_hilgerExp {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    (𝕋.timeScaleExp p t s : ℂ) = 𝕋.hilgerExp (fun τ ↦ (p τ : ℂ)) t s :=
  ofReal_timeScaleExp hp ht hs

private lemma complex_log_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x * y) = Complex.log x + Complex.log y := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  have hax : |x.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hay : |y.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  rw [abs_lt] at hax hay
  refine (Complex.log_mul_eq_add_log_iff hx0 hy0).mpr ⟨by linarith, by linarith⟩

private lemma mem_kappaTop_of_mem_Ico {𝕋 : TimeScale} {a b τ : ℝ} (hb : b ∈ 𝕋)
    (hτ : τ ∈ 𝕋.Ico a b) : τ ∈ 𝕋.kappaTop := by
  rcases mem_Ico.mp hτ with ⟨_, hτb, hτT⟩
  exact mem_kappaTop_iff.mpr ⟨hτT, Or.inl ⟨b, hb, hτb⟩⟩

/-- Circle-plus product identity `e_p(t, s) * e_q(t, s) = e_r(t, s)` when `r = p ⊕ q` on
`𝕋.kappaTop` and `1 + μ(τ) p(τ)` and `1 + μ(τ) q(τ)` have strictly positive real parts
(`s, t ∈ 𝕋`). -/
theorem hilgerExp_mul_of_re_pos {𝕋 : TimeScale} {p q r : ℝ → ℂ}
    (hp : 𝕋.IsRdContinuous p) (hq : 𝕋.IsRdContinuous q)
    (hp_re : ∀ τ ∈ 𝕋.kappaTop, 0 < (1 + (𝕋.mu τ : ℂ) * p τ).re)
    (hq_re : ∀ τ ∈ 𝕋.kappaTop, 0 < (1 + (𝕋.mu τ : ℂ) * q τ).re)
    (hr_eq : ∀ τ ∈ 𝕋.kappaTop, r τ = p τ + q τ + (𝕋.mu τ : ℂ) * p τ * q τ)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerExp p t s * 𝕋.hilgerExp q t s = 𝕋.hilgerExp r t s := by
  have hcyl_add : ∀ τ ∈ 𝕋.kappaTop,
      cylinderTransformC (𝕋.mu τ) (p τ) + cylinderTransformC (𝕋.mu τ) (q τ) =
        cylinderTransformC (𝕋.mu τ) (r τ) := by
    intro τ hτ
    by_cases hmu : 𝕋.mu τ = 0
    · simp [hmu, hr_eq τ hτ]
    · have hprod : (1 + (𝕋.mu τ : ℂ) * p τ) * (1 + (𝕋.mu τ : ℂ) * q τ) =
          1 + (𝕋.mu τ : ℂ) * r τ := by
        rw [hr_eq τ hτ]
        ring
      rw [cylinderTransformC_of_ne_zero hmu, cylinderTransformC_of_ne_zero hmu,
        cylinderTransformC_of_ne_zero hmu, ← mul_add,
        ← complex_log_mul_of_re_pos (hp_re τ hτ) (hq_re τ hτ), hprod]
  have hint_le : ∀ {a b : ℝ}, a ∈ 𝕋 → b ∈ 𝕋 → a ≤ b →
      𝕋.signedDeltaIntegral a b (fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)) +
          𝕋.signedDeltaIntegral a b (fun τ ↦ cylinderTransformC (𝕋.mu τ) (q τ)) =
        𝕋.signedDeltaIntegral a b (fun τ ↦ cylinderTransformC (𝕋.mu τ) (r τ)) := by
    intro a b ha hb hab
    rw [← signedDeltaIntegral_add_of_le hab
      (hp.cylinderTransformC_complex.integrableOn_deltaMeasure_Ico ha hb)
      (hq.cylinderTransformC_complex.integrableOn_deltaMeasure_Ico ha hb)]
    refine signedDeltaIntegral_congr_Ico hab fun τ hτ ↦ ?_
    exact hcyl_add τ (mem_kappaTop_of_mem_Ico hb hτ)
  rw [hilgerExp_def, hilgerExp_def, hilgerExp_def, ← Complex.exp_add]
  congr 1
  rcases le_total s t with hst | hts
  · exact hint_le hs ht hst
  · rw [signedDeltaIntegral_swap 𝕋 t s, signedDeltaIntegral_swap 𝕋 t s,
      signedDeltaIntegral_swap 𝕋 t s, ← neg_add, hint_le ht hs hts]

/-- Modulus-squared identity `e_{iφ}(t, s) * e_{-iφ}(t, s) = e_{μφ²}(t, s)` for real
`rd`-continuous `φ` and `s, t ∈ 𝕋`. -/
theorem hilgerExp_I_mul_hilgerExp_neg_I {𝕋 : TimeScale} {φ : ℝ → ℝ} (hφ : 𝕋.IsRdContinuous φ)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerExp (fun τ ↦ Complex.I * (φ τ : ℂ)) t s *
        𝕋.hilgerExp (fun τ ↦ -Complex.I * (φ τ : ℂ)) t s =
      (𝕋.timeScaleExp (fun τ ↦ 𝕋.mu τ * (φ τ) ^ 2) t s : ℂ) := by
  have hφ_c : 𝕋.IsRdContinuous (fun τ ↦ (φ τ : ℂ)) :=
    hφ.comp_continuous Complex.continuous_ofReal
  have hp : 𝕋.IsRdContinuous (fun τ ↦ Complex.I * (φ τ : ℂ)) :=
    hφ_c.comp_continuous (continuous_const.mul continuous_id)
  have hq : 𝕋.IsRdContinuous (fun τ ↦ -Complex.I * (φ τ : ℂ)) :=
    hφ_c.comp_continuous (continuous_const.mul continuous_id)
  have hp_re : ∀ τ ∈ 𝕋.kappaTop, 0 < (1 + (𝕋.mu τ : ℂ) * (Complex.I * (φ τ : ℂ))).re := by
    intro τ _
    simp [Complex.add_re, Complex.mul_re]
  have hq_re : ∀ τ ∈ 𝕋.kappaTop, 0 < (1 + (𝕋.mu τ : ℂ) * (-Complex.I * (φ τ : ℂ))).re := by
    intro τ _
    simp [Complex.add_re, Complex.mul_re]
  have hr_eq : ∀ τ ∈ 𝕋.kappaTop,
      ((𝕋.mu τ * (φ τ) ^ 2 : ℝ) : ℂ) =
        Complex.I * (φ τ : ℂ) + -Complex.I * (φ τ : ℂ) +
          (𝕋.mu τ : ℂ) * (Complex.I * (φ τ : ℂ)) * (-Complex.I * (φ τ : ℂ)) := by
    intro τ _
    push_cast
    calc (𝕋.mu τ : ℂ) * (φ τ : ℂ) ^ 2
        = (𝕋.mu τ : ℂ) * (-(Complex.I * Complex.I)) * (φ τ : ℂ) ^ 2 := by
            rw [Complex.I_mul_I]
            ring
      _ = Complex.I * (φ τ : ℂ) + -Complex.I * (φ τ : ℂ) +
            (𝕋.mu τ : ℂ) * (Complex.I * (φ τ : ℂ)) * (-Complex.I * (φ τ : ℂ)) := by ring
  have hreg_r : 𝕋.IsRegressive (fun τ ↦ 𝕋.mu τ * (φ τ) ^ 2) := by
    refine ⟨𝕋.isRdContinuous_mu.mul (hφ.comp_continuous (continuous_pow 2)), fun τ _ ↦ ?_⟩
    have hsq : 0 ≤ (𝕋.mu τ * φ τ) ^ 2 := sq_nonneg _
    nlinarith
  rw [hilgerExp_mul_of_re_pos hp hq hp_re hq_re hr_eq hs ht,
    ← ofReal_timeScaleExp_eq_hilgerExp hreg_r ht hs]

end HilgerExp

/-! ### 3. Real Time-Scale Exponential Extensions, Periodicity, and Grid Specialization -/

section RealExtensionsAndPeriodicity

/-- Forward jump identity `𝕋.timeScaleExp p (𝕋.sigma t) s = (1 + 𝕋.mu t * p t) *
𝕋.timeScaleExp p t s` for real regressive `p` and `t, s ∈ 𝕋`. -/
theorem timeScaleExp_sigma {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp p (𝕋.sigma t) s = (1 + 𝕋.mu t * p t) * 𝕋.timeScaleExp p t s := by
  have hpc : 𝕋.IsRdContinuous (fun τ ↦ (p τ : ℂ)) :=
    hp.1.comp_continuous Complex.continuous_ofReal
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_timeScaleExp_eq_hilgerExp hp (sigma_mem ht) hs,
    ofReal_timeScaleExp_eq_hilgerExp hp ht hs]
  exact hilgerExp_sigma hpc hp.toComplex ht hs

/-- Continuity of `t ↦ 𝕋.timeScaleExp p t s` on `𝕋` for `rd`-continuous `p` and `s ∈ 𝕋`. -/
theorem continuousOn_timeScaleExp_left {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s : ℝ} (hs : s ∈ 𝕋) :
    ContinuousOn (fun t ↦ 𝕋.timeScaleExp p t s) (𝕋 : Set ℝ) := by
  have hpc : 𝕋.IsRdContinuous (fun τ ↦ (p τ : ℂ)) :=
    hp.comp_continuous Complex.continuous_ofReal
  exact Complex.continuous_re.comp_continuousOn (continuousOn_hilgerExp_left hpc hs)

/-- `rd`-continuity of `t ↦ 𝕋.timeScaleExp p t s` on `𝕋` for `rd`-continuous `p` and `s ∈ 𝕋`. -/
theorem isRdContinuous_timeScaleExp_left {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p)
    {s : ℝ} (hs : s ∈ 𝕋) :
    𝕋.IsRdContinuous (fun t ↦ 𝕋.timeScaleExp p t s) :=
  continuousOn_isRdContinuous (continuousOn_timeScaleExp_left hp hs)

/-- Vector $\Delta$-derivative of `τ ↦ 𝕋.timeScaleExp p τ s` at `t ∈ 𝕋` admitting `u ∈ 𝕋` with
`t < u` (`s ∈ 𝕋`, `p` regressive). -/
theorem hasVecDeltaDerivAt_timeScaleExp {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hgt : ∃ u ∈ 𝕋, t < u) :
    PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun u ↦ 𝕋.timeScaleExp p u s)
      (p t * 𝕋.timeScaleExp p t s) t :=
  PaperLib.TimeScale.hasVecDeltaDerivAt_real_codomain_iff.mpr
    (hasDeltaDerivAt_timeScaleExp hp hs ht hgt)

/-- Dynamic $\Delta$-derivative of `τ ↦ 𝕋.timeScaleExp p τ s` at any non-maximal point
`t ∈ 𝕋.kappaTop` (`s ∈ 𝕋`, `p` regressive). -/
theorem hasDeltaDerivAt_timeScaleExp_kappaTop {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hnotmax : ¬ IsGreatest (𝕋 : Set ℝ) t) :
    𝕋.HasDeltaDerivAt (fun u ↦ 𝕋.timeScaleExp p u s) (p t * 𝕋.timeScaleExp p t s) t := by
  have hgt : ∃ u ∈ 𝕋, t < u := by
    by_contra hne
    exact hnotmax ⟨ht.1, fun u hu ↦ not_lt.mp fun htu ↦ hne ⟨u, hu, htu⟩⟩
  exact hasDeltaDerivAt_timeScaleExp hp hs ht.1 hgt

private lemma tsum_indicator_rightScattered_eq {𝕋 : TimeScale} (B : Set ℝ) :
    (∑' t : 𝕋.rightScatteredSet,
        ENNReal.ofReal (𝕋.mu t.1) * Measure.dirac t.1 B) =
      ∑' t : ↥(𝕋.rightScatteredSet ∩ B), ENNReal.ofReal (𝕋.mu t.1) := by
  classical
  have h1 : (∑' t : 𝕋.rightScatteredSet,
        ENNReal.ofReal (𝕋.mu t.1) * Measure.dirac t.1 B) =
      ∑' t : 𝕋.rightScatteredSet,
        ({t : 𝕋.rightScatteredSet | t.1 ∈ B}.indicator
          (fun t ↦ ENNReal.ofReal (𝕋.mu t.1))) t := by
    refine tsum_congr fun t ↦ ?_
    by_cases ht : t.1 ∈ B <;> simp [Measure.dirac_apply, ht]
  have hsub := tsum_subtype {t : 𝕋.rightScatteredSet | t.1 ∈ B}
    (fun t : 𝕋.rightScatteredSet ↦ ENNReal.ofReal (𝕋.mu t.1))
  rw [h1, ← hsub]
  let e : {t : 𝕋.rightScatteredSet | t.1 ∈ B} ≃ ↥(𝕋.rightScatteredSet ∩ B) :=
    { toFun := fun t ↦ ⟨t.1.1, ⟨t.1.2, t.2⟩⟩
      invFun := fun t ↦ ⟨⟨t.1, t.2.1⟩, t.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.tsum_eq fun t ↦ ENNReal.ofReal (𝕋.mu t.1)

private lemma map_add_right_deltaMeasure_restrict_Ico {𝕋 : TimeScale} {P s t : ℝ}
    (hP : 𝕋.IsPeriodic P) (hs : s ∈ 𝕋) :
    (𝕋.deltaMeasure.restrict (𝕋.Ico s t)).map (fun x : ℝ ↦ x + P) =
      𝕋.deltaMeasure.restrict (𝕋.Ico (s + P) (t + P)) := by
  refine Measure.ext fun A hA ↦ ?_
  let g : ℝ → ℝ := fun x ↦ x + P
  have hg_meas : Measurable g := measurable_id.add_const P
  rw [Measure.map_apply hg_meas hA, Measure.restrict_apply (hg_meas hA), Measure.restrict_apply hA]
  let B : Set ℝ := g ⁻¹' A ∩ 𝕋.Ico s t
  let B' : Set ℝ := A ∩ 𝕋.Ico (s + P) (t + P)
  have hB_sub : B ⊆ 𝕋 := fun x hx ↦ hx.2.2
  have hB'_sub : B' ⊆ 𝕋 := fun y hy ↦ hy.2.2
  have hpre : g ⁻¹' B' = B := by
    ext x
    simp only [mem_preimage, B', B, g, mem_inter_iff, mem_Ico]
    constructor
    · rintro ⟨hxA, h1, h2, hxP⟩
      have hsx : s ≤ x := by linarith
      exact ⟨hxA, hsx, by linarith, (hP.add_period_mem_iff_of_le hs hsx).mp hxP⟩
    · rintro ⟨hxA, h1, h2, hxT⟩
      exact ⟨hxA, by linarith, by linarith, hP.add_mem hxT⟩
  change 𝕋.deltaMeasure B = 𝕋.deltaMeasure B'
  rw [deltaMeasure_def, add_apply, add_apply]
  have hvol : (volume.restrict (𝕋 : Set ℝ)) B = (volume.restrict (𝕋 : Set ℝ)) B' := by
    have hB_meas : MeasurableSet B := (hg_meas hA).inter (𝕋.measurableSet_Ico s t)
    have hB'_meas : MeasurableSet B' := hA.inter (𝕋.measurableSet_Ico (s + P) (t + P))
    rw [Measure.restrict_apply hB_meas, Measure.restrict_apply hB'_meas,
      Set.inter_eq_left.mpr hB_sub, Set.inter_eq_left.mpr hB'_sub, ← hpre]
    have hvol_map : volume.map g = volume := map_add_right_eq_self (volume : Measure ℝ) P
    calc volume (g ⁻¹' B')
        = (volume.map g) B' := (Measure.map_apply hg_meas hB'_meas).symm
      _ = volume B' := by rw [hvol_map]
  have hsum : (Measure.sum
        (fun u : 𝕋.rightScatteredSet ↦ ENNReal.ofReal (𝕋.mu u.1) • Measure.dirac u.1)) B =
      (Measure.sum
        (fun u : 𝕋.rightScatteredSet ↦ ENNReal.ofReal (𝕋.mu u.1) • Measure.dirac u.1)) B' := by
    rw [Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
    simp only [smul_apply, smul_eq_mul]
    rw [tsum_indicator_rightScattered_eq B, tsum_indicator_rightScattered_eq B']
    let e : ↥(𝕋.rightScatteredSet ∩ B) ≃ ↥(𝕋.rightScatteredSet ∩ B') :=
      { toFun := fun u ↦ ⟨u.1 + P, by
          have huT : u.1 ∈ 𝕋 := hB_sub u.2.2
          have hmu_pos : 0 < 𝕋.mu (u.1 + P) := by
            rw [hP.mu_add_period huT]
            exact u.2.1.mu_pos
          have hu'_rs : 𝕋.IsRightScattered (u.1 + P) :=
            ⟨hP.add_mem huT, by rw [mu_def] at hmu_pos; linarith⟩
          have hu'_B' : u.1 + P ∈ B' := (Set.ext_iff.mp hpre u.1).mpr u.2.2
          exact ⟨hu'_rs, hu'_B'⟩⟩
        invFun := fun v ↦ ⟨v.1 - P, by
          have hv_B' : g (v.1 - P) ∈ B' := by
            have hgv : g (v.1 - P) = v.1 := by simp [g]
            rw [hgv]
            exact v.2.2
          have hv_mem : v.1 - P ∈ B := by rwa [← hpre, mem_preimage]
          have hv_T : v.1 - P ∈ 𝕋 := hB_sub hv_mem
          have hmu_pos : 0 < 𝕋.mu (v.1 - P) := by
            have hmu_eq := hP.mu_add_period hv_T
            have hv_eq : v.1 - P + P = v.1 := by ring
            rw [hv_eq] at hmu_eq
            rw [← hmu_eq]
            exact v.2.1.mu_pos
          have hv_rs : 𝕋.IsRightScattered (v.1 - P) :=
            ⟨hv_T, by rw [mu_def] at hmu_pos; linarith⟩
          exact ⟨hv_rs, hv_mem⟩⟩
        left_inv := fun u ↦ Subtype.ext (by ring)
        right_inv := fun v ↦ Subtype.ext (by ring) }
    have htsum : (∑' u : ↥(𝕋.rightScatteredSet ∩ B), ENNReal.ofReal (𝕋.mu (e u).1)) =
        ∑' v : ↥(𝕋.rightScatteredSet ∩ B'), ENNReal.ofReal (𝕋.mu v.1) :=
      e.tsum_eq (fun v ↦ ENNReal.ofReal (𝕋.mu v.1))
    rw [← htsum]
    refine tsum_congr fun u ↦ ?_
    change ENNReal.ofReal (𝕋.mu u.1) = ENNReal.ofReal (𝕋.mu (u.1 + P))
    rw [hP.mu_add_period (hB_sub u.2.2)]
  rw [hvol, hsum]

/-- Period-shift invariance of `signedDeltaIntegral`: on a `P`-periodic time scale `𝕋`, for any
`f : ℝ → E` that is `P`-periodic on `𝕋` and `s, t ∈ 𝕋`,
`𝕋.signedDeltaIntegral (s + P) (t + P) f = 𝕋.signedDeltaIntegral s t f`. -/
theorem signedDeltaIntegral_add_period_of_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P) {f : ℝ → E}
    (hf_per : ∀ τ ∈ 𝕋, f (τ + P) = f τ) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.signedDeltaIntegral (s + P) (t + P) f = 𝕋.signedDeltaIntegral s t f := by
  have hle_case : ∀ {a b : ℝ}, a ∈ 𝕋 → a ≤ b →
      𝕋.signedDeltaIntegral (a + P) (b + P) f = 𝕋.signedDeltaIntegral a b f := by
    intro a b ha hab
    have habP : a + P ≤ b + P := by linarith
    rw [signedDeltaIntegral_of_le habP, signedDeltaIntegral_of_le hab]
    have hemb : MeasurableEmbedding (fun x : ℝ ↦ x + P) :=
      (Homeomorph.addRight P).isClosedEmbedding.measurableEmbedding
    have hmap := map_add_right_deltaMeasure_restrict_Ico hP ha (t := b)
    change ∫ y, f y ∂(𝕋.deltaMeasure.restrict (𝕋.Ico (a + P) (b + P))) =
      ∫ x, f x ∂(𝕋.deltaMeasure.restrict (𝕋.Ico a b))
    rw [← hmap, hemb.integral_map]
    refine setIntegral_congr_fun (𝕋.measurableSet_Ico a b) fun x hx ↦ ?_
    exact hf_per x (mem_Ico.mp hx).2.2
  rcases le_total s t with hst | hts
  · exact hle_case hs hst
  · rw [signedDeltaIntegral_swap 𝕋 (t + P) (s + P), signedDeltaIntegral_swap 𝕋 t s,
      hle_case ht hts]

/-- Period-shift invariance `e_p(t + P, s + P) = e_p(t, s)` for `hilgerExp` on a `P`-periodic
time scale `𝕋` when `p : ℝ → ℂ` is `P`-periodic on `𝕋` (`s, t ∈ 𝕋`). -/
theorem IsPeriodic.hilgerExp_add_period {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P)
    {p : ℝ → ℂ} (hp_per : ∀ τ ∈ 𝕋, p (τ + P) = p τ) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerExp p (t + P) (s + P) = 𝕋.hilgerExp p t s := by
  have hcyl_per : ∀ τ ∈ 𝕋,
      cylinderTransformC (𝕋.mu (τ + P)) (p (τ + P)) = cylinderTransformC (𝕋.mu τ) (p τ) := by
    intro τ hτ
    rw [hP.mu_add_period hτ, hp_per τ hτ]
  rw [hilgerExp_def, hilgerExp_def, signedDeltaIntegral_add_period_of_periodic hP hcyl_per hs ht]

/-- Base-point independence of the period monodromy factor `e_p(t + P, t) = e_p(s + P, s)` for
`hilgerExp` on a `P`-periodic time scale `𝕋` (`s, t ∈ 𝕋`). -/
theorem IsPeriodic.hilgerExp_period_eq {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P)
    {p : ℝ → ℂ} (hp : 𝕋.IsRdContinuous p) (hp_per : ∀ τ ∈ 𝕋, p (τ + P) = p τ)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.hilgerExp p (t + P) t = 𝕋.hilgerExp p (s + P) s := by
  have htP : t + P ∈ 𝕋 := hP.add_mem ht
  have hsP : s + P ∈ 𝕋 := hP.add_mem hs
  have h1 := hilgerExp_mul_hilgerExp hp htP hsP hs
  have h2 := hilgerExp_mul_hilgerExp hp htP ht hs
  rw [hP.hilgerExp_add_period hp_per hs ht] at h1
  have heq : 𝕋.hilgerExp p (t + P) t * 𝕋.hilgerExp p t s =
      𝕋.hilgerExp p (s + P) s * 𝕋.hilgerExp p t s := by
    calc 𝕋.hilgerExp p (t + P) t * 𝕋.hilgerExp p t s
        = 𝕋.hilgerExp p (t + P) s := h2
      _ = 𝕋.hilgerExp p t s * 𝕋.hilgerExp p (s + P) s := h1.symm
      _ = 𝕋.hilgerExp p (s + P) s * 𝕋.hilgerExp p t s := mul_comm _ _
  exact mul_right_cancel₀ (hilgerExp_ne_zero 𝕋 p t s) heq

/-- Period-shift invariance `e_p(t + P, s + P) = e_p(t, s)` for `timeScaleExp` on a
`P`-periodic time scale `𝕋` when `p : ℝ → ℝ` is `P`-periodic on `𝕋` (`s, t ∈ 𝕋`). -/
theorem IsPeriodic.timeScaleExp_add_period {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P)
    {p : ℝ → ℝ} (hp_per : ∀ τ ∈ 𝕋, p (τ + P) = p τ) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.timeScaleExp p (t + P) (s + P) = 𝕋.timeScaleExp p t s := by
  have hpc_per : ∀ τ ∈ 𝕋, (p (τ + P) : ℂ) = (p τ : ℂ) := fun τ hτ ↦ by rw [hp_per τ hτ]
  rw [timeScaleExp_def, timeScaleExp_def, ← hilgerExp_ofReal_eq_timeScaleExpC,
    ← hilgerExp_ofReal_eq_timeScaleExpC, hP.hilgerExp_add_period hpc_per hs ht]

/-- Base-point independence of the period monodromy factor `e_p(t + P, t) = e_p(s + P, s)` for
`timeScaleExp` on a `P`-periodic time scale `𝕋` (`s, t ∈ 𝕋`, `p` regressive). -/
theorem IsPeriodic.timeScaleExp_period_eq {𝕋 : TimeScale} {P : ℝ} (hP : 𝕋.IsPeriodic P)
    {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p) (hp_per : ∀ τ ∈ 𝕋, p (τ + P) = p τ)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) :
    𝕋.timeScaleExp p (t + P) t = 𝕋.timeScaleExp p (s + P) s := by
  have htP : t + P ∈ 𝕋 := hP.add_mem ht
  have hsP : s + P ∈ 𝕋 := hP.add_mem hs
  have h1 := timeScaleExp_mul_timeScaleExp hp htP hsP hs
  have h2 := timeScaleExp_mul_timeScaleExp hp htP ht hs
  rw [hP.timeScaleExp_add_period hp_per hs ht] at h1
  have heq : 𝕋.timeScaleExp p (t + P) t * 𝕋.timeScaleExp p t s =
      𝕋.timeScaleExp p (s + P) s * 𝕋.timeScaleExp p t s := by
    linarith
  exact mul_right_cancel₀ (timeScaleExp_ne_zero hp ht hs) heq

/-- On `scaledInt h hh` (`h > 0`), `hilgerExp p (n * h) (m * h)` equals the finite product
`∏ k ∈ Finset.Ico m n, (1 + h * p (k * h))` for `m ≤ n`. -/
theorem hilgerExp_scaledInt_eq {h : ℝ} (hh : 0 < h) {p : ℝ → ℂ} {m n : ℤ} (hmn : m ≤ n)
    (hp : ∀ k ∈ Finset.Ico m n, 1 + (h : ℂ) * p ((k : ℝ) * h) ≠ 0) :
    (scaledInt h hh).hilgerExp p ((n : ℝ) * h) ((m : ℝ) * h) =
      ∏ k ∈ Finset.Ico m n, (1 + (h : ℂ) * p ((k : ℝ) * h)) := by
  rw [hilgerExp_def, signedDeltaIntegral_scaledInt_eq hh hmn, Complex.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [mu_scaledInt h hh k, cylinderTransformC_of_ne_zero hh.ne', Complex.real_smul]
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hmul : (h : ℂ) * ((1 / (h : ℂ)) * Complex.log (1 + (h : ℂ) * p ((k : ℝ) * h))) =
      Complex.log (1 + (h : ℂ) * p ((k : ℝ) * h)) := by
    field_simp [hh_c]
  rw [hmul, Complex.exp_log (hp k hk)]

/-- On `scaledInt h hh` (`h > 0`), `timeScaleExp p (n * h) (m * h)` equals the finite product
`∏ k ∈ Finset.Ico m n, (1 + h * p (k * h))` for `m ≤ n`. -/
theorem timeScaleExp_scaledInt_eq {h : ℝ} (hh : 0 < h) {p : ℝ → ℝ} {m n : ℤ} (hmn : m ≤ n)
    (hp : ∀ k ∈ Finset.Ico m n, 1 + h * p ((k : ℝ) * h) ≠ 0) :
    (scaledInt h hh).timeScaleExp p ((n : ℝ) * h) ((m : ℝ) * h) =
      ∏ k ∈ Finset.Ico m n, (1 + h * p ((k : ℝ) * h)) := by
  rw [timeScaleExp_def, ← hilgerExp_ofReal_eq_timeScaleExpC,
    hilgerExp_scaledInt_eq hh hmn (fun k hk ↦ by exact_mod_cast hp k hk)]
  have hcast : (∏ k ∈ Finset.Ico m n, (1 + (h : ℂ) * (p ((k : ℝ) * h) : ℂ))) =
      ((∏ k ∈ Finset.Ico m n, (1 + h * p ((k : ℝ) * h)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

end RealExtensionsAndPeriodicity

end TimeScale
