module

public import PaperLib.NumericalAnalysis.Approximation.DeSinc
public import PaperLib.Analysis.Fourier.BochnerPlancherel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Raised-Cosine Pulse and Spectrum

This module defines the frequency-domain raised-cosine spectrum
`PaperLib.Fourier.raisedCosineSpectrum` and the time-domain raised-cosine pulse
`PaperLib.Fourier.raisedCosinePulse` for symbol period `Ts > 0` and roll-off factor `β ∈ [0, 1]`,
establishes their fundamental analytic, Nyquist zero-crossing, and decay properties, and proves
exact Bochner–Fourier inversion, continuity, and $L^2(\mathbb{R})$ membership.

## Main declarations

* `PaperLib.Fourier.raisedCosineSpectrum`, `PaperLib.Fourier.raisedCosineSpectrum_def`,
  `PaperLib.Fourier.raisedCosineSpectrum_neg`, `PaperLib.Fourier.raisedCosineSpectrum_nonneg`,
  `PaperLib.Fourier.raisedCosineSpectrum_eq_zero_of_lt`,
  `PaperLib.Fourier.integrable_raisedCosineSpectrum`,
  `PaperLib.Fourier.memLp_raisedCosineSpectrum`: raised-cosine frequency spectrum, symmetry,
  nonnegativity, compact support, and $L^1 / L^2$ integrability.
* `PaperLib.Fourier.raisedCosinePulse`, `PaperLib.Fourier.raisedCosinePulse_def`,
  `PaperLib.Fourier.raisedCosinePulse_zero`, `PaperLib.Fourier.raisedCosinePulse_neg`,
  `PaperLib.Fourier.raisedCosinePulse_quarter_pi`, `PaperLib.Fourier.raisedCosinePulse_of_ne`,
  `PaperLib.Fourier.raisedCosinePulse_nyquist`: raised-cosine pulse, normalization at `0`, even
  symmetry, removable-singularity evaluation at `|t| = Ts / (2 * β)`, and Nyquist zero crossings at
  nonzero integer multiples of `Ts`.
* `PaperLib.Fourier.abs_raisedCosinePulse_le`, `PaperLib.Fourier.abs_raisedCosinePulse_le_div`,
  `PaperLib.Fourier.abs_raisedCosinePulse_le_cubed`: uniform bound, $O(|t|^{-1})$ envelope, and
  $O(|t|^{-3})$ asymptotic tail decay for `0 < β`.
* `PaperLib.Fourier.bochnerFourierInv_raisedCosineSpectrum`,
  `PaperLib.Fourier.continuous_raisedCosinePulse`,
  `PaperLib.Fourier.measurable_raisedCosinePulse`, `PaperLib.Fourier.memLp_raisedCosinePulse`:
  exact Bochner–Fourier inversion from `PaperLib.Fourier.raisedCosineSpectrum` to
  `PaperLib.Fourier.raisedCosinePulse`, everywhere continuity, Borel measurability for all
  `Ts β : ℝ`, and $L^2(\mathbb{R})$ membership.

## References

* Loukas Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
* Ewa Matusiak and Yonina C. Eldar, *Sub-Nyquist Sampling of Short Pulses*,
  IEEE Trans. Signal Process. 60 (2011), no. 3, 1134–1148,
  DOI `10.1109/tsp.2011.2176934`.
* M. Unser, A. Aldroubi, and M. Eden, *On the asymptotic convergence of B-spline wavelets to Gabor
  functions*, IEEE Trans. Inform. Theory 38 (1992), no. 2, 864–872,
  DOI `10.1109/18.119742`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Interval InnerProductSpace Real

namespace PaperLib.Fourier

/-! ### 1. Raised-Cosine Spectrum -/

/-- Frequency-domain raised-cosine spectrum with symbol period `Ts` and roll-off factor `β`.
For `0 < Ts` and `0 ≤ β ≤ 1`, it equals `Ts / √(2π)` on `|ξ| ≤ π (1 - β) / Ts`, transitions
via a raised cosine on `π (1 - β) / Ts < |ξ| ≤ π (1 + β) / Ts`, and vanishes outside
`[-π (1 + β) / Ts, π (1 + β) / Ts]`. -/
@[expose]
def raisedCosineSpectrum (Ts β ξ : ℝ) : ℝ :=
  if |ξ| ≤ π * (1 - β) / Ts then Ts / Real.sqrt (2 * π)
  else if |ξ| ≤ π * (1 + β) / Ts then
    (Ts / (2 * Real.sqrt (2 * π))) *
      (1 + Real.cos (Ts / (2 * β) * (|ξ| - π * (1 - β) / Ts)))
  else 0

/-- Definitional formula for `PaperLib.Fourier.raisedCosineSpectrum`. -/
theorem raisedCosineSpectrum_def (Ts β ξ : ℝ) :
    raisedCosineSpectrum Ts β ξ =
      if |ξ| ≤ π * (1 - β) / Ts then Ts / Real.sqrt (2 * π)
      else if |ξ| ≤ π * (1 + β) / Ts then
        (Ts / (2 * Real.sqrt (2 * π))) *
          (1 + Real.cos (Ts / (2 * β) * (|ξ| - π * (1 - β) / Ts)))
      else 0 :=
  rfl

/-- Even symmetry of `PaperLib.Fourier.raisedCosineSpectrum`. -/
@[simp, grind =]
theorem raisedCosineSpectrum_neg (Ts β ξ : ℝ) :
    raisedCosineSpectrum Ts β (-ξ) = raisedCosineSpectrum Ts β ξ := by
  simp only [raisedCosineSpectrum_def, abs_neg]

/-- Nonnegativity of `PaperLib.Fourier.raisedCosineSpectrum` for `0 < Ts`. -/
theorem raisedCosineSpectrum_nonneg {Ts β : ℝ} (hTs : 0 < Ts) (ξ : ℝ) :
    0 ≤ raisedCosineSpectrum Ts β ξ := by
  rw [raisedCosineSpectrum_def]
  split_ifs
  · positivity
  · refine mul_nonneg (by positivity) ?_
    linarith [Real.neg_one_le_cos (Ts / (2 * β) * (|ξ| - π * (1 - β) / Ts))]
  · exact le_rfl

/-- Vanishing of `PaperLib.Fourier.raisedCosineSpectrum` strictly outside
`[-π (1 + β) / Ts, π (1 + β) / Ts]` for `0 < Ts` and `0 ≤ β`. -/
theorem raisedCosineSpectrum_eq_zero_of_lt {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) {ξ : ℝ} (hξ : π * (1 + β) / Ts < |ξ|) :
    raisedCosineSpectrum Ts β ξ = 0 := by
  have hle : π * (1 - β) / Ts ≤ π * (1 + β) / Ts := by
    refine div_le_div_of_nonneg_right ?_ hTs.le
    nlinarith [Real.pi_pos]
  rw [raisedCosineSpectrum_def]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

private lemma raisedCosineSpectrum_le {Ts β : ℝ} (hTs : 0 < Ts) (ξ : ℝ) :
    raisedCosineSpectrum Ts β ξ ≤ Ts / Real.sqrt (2 * π) := by
  rw [raisedCosineSpectrum_def]
  split_ifs
  · exact le_rfl
  · have hcos : 1 + Real.cos (Ts / (2 * β) * (|ξ| - π * (1 - β) / Ts)) ≤ 2 := by
      linarith [Real.cos_le_one (Ts / (2 * β) * (|ξ| - π * (1 - β) / Ts))]
    calc
      (Ts / (2 * Real.sqrt (2 * π))) *
          (1 + Real.cos (Ts / (2 * β) * (|ξ| - π * (1 - β) / Ts)))
        ≤ (Ts / (2 * Real.sqrt (2 * π))) * 2 :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = Ts / Real.sqrt (2 * π) := by ring
  · positivity

private lemma measurable_raisedCosineSpectrum (Ts β : ℝ) :
    Measurable (raisedCosineSpectrum Ts β) := by
  have hfn : raisedCosineSpectrum Ts β = fun ξ ↦
      if |ξ| ≤ π * (1 - β) / Ts then Ts / Real.sqrt (2 * π)
      else if |ξ| ≤ π * (1 + β) / Ts then
        (Ts / (2 * Real.sqrt (2 * π))) *
          (1 + Real.cos (Ts / (2 * β) * (|ξ| - π * (1 - β) / Ts)))
      else 0 :=
    funext (raisedCosineSpectrum_def Ts β)
  rw [hfn]
  have hs1 : MeasurableSet {ξ : ℝ | |ξ| ≤ π * (1 - β) / Ts} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hs2 : MeasurableSet {ξ : ℝ | |ξ| ≤ π * (1 + β) / Ts} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  refine Measurable.ite hs1 measurable_const (Measurable.ite hs2 ?_ measurable_const)
  exact (continuous_const.mul (continuous_const.add
    (Real.continuous_cos.comp (continuous_const.mul
      (continuous_abs.sub continuous_const))))).measurable

private lemma norm_raisedCosineSpectrum_le_indicator {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (ξ : ℝ) :
    ‖raisedCosineSpectrum Ts β ξ‖ ≤
      (Set.Icc (-(π * (1 + β) / Ts)) (π * (1 + β) / Ts)).indicator
        (fun _ ↦ Ts / Real.sqrt (2 * π)) ξ := by
  rw [Real.norm_of_nonneg (raisedCosineSpectrum_nonneg hTs ξ)]
  by_cases hξ : ξ ∈ Set.Icc (-(π * (1 + β) / Ts)) (π * (1 + β) / Ts)
  · rw [Set.indicator_of_mem hξ]
    exact raisedCosineSpectrum_le hTs ξ
  · rw [Set.indicator_of_notMem hξ]
    have hlt : π * (1 + β) / Ts < |ξ| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
      rcases hξ with h | h
      · rw [abs_of_neg (by
          have hpos : 0 ≤ π * (1 + β) / Ts := by positivity
          linarith)]
        linarith
      · exact lt_of_lt_of_le h (le_abs_self ξ)
    rw [raisedCosineSpectrum_eq_zero_of_lt hTs hβ₀ hlt]

private lemma integrable_indicator_Icc_const (σ M : ℝ) :
    Integrable ((Set.Icc (-σ) σ).indicator (fun _ : ℝ ↦ M)) volume :=
  (integrableOn_const
    (hs := (isCompact_Icc (a := -σ) (b := σ)).measure_lt_top.ne)).integrable_indicator
    measurableSet_Icc

/-- Lebesgue integrability of `PaperLib.Fourier.raisedCosineSpectrum` on `ℝ` for `0 < Ts` and
`0 ≤ β`. -/
theorem integrable_raisedCosineSpectrum {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) :
    MeasureTheory.Integrable (raisedCosineSpectrum Ts β) :=
  (integrable_indicator_Icc_const (π * (1 + β) / Ts) (Ts / Real.sqrt (2 * π))).mono'
    (measurable_raisedCosineSpectrum Ts β).aestronglyMeasurable
    (.of_forall (norm_raisedCosineSpectrum_le_indicator hTs hβ₀))

/-- Square-integrability of `PaperLib.Fourier.raisedCosineSpectrum` on `ℝ` for `0 < Ts` and
`0 ≤ β`. -/
theorem memLp_raisedCosineSpectrum {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) :
    MeasureTheory.MemLp (raisedCosineSpectrum Ts β) 2 := by
  let σ₂ := π * (1 + β) / Ts
  let M := Ts / Real.sqrt (2 * π)
  let g : ℝ → ℝ := (Set.Icc (-σ₂) σ₂).indicator (fun _ ↦ M)
  have hg_int : Integrable g volume := integrable_indicator_Icc_const σ₂ M
  have hg_sq : Integrable (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) volume := by
    refine (integrable_indicator_Icc_const σ₂ (M ^ 2)).congr (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Set.Icc (-σ₂) σ₂ <;> simp [g, hξ, sq_abs]
  have hg_mem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr hg_sq
  exact hg_mem.mono (measurable_raisedCosineSpectrum Ts β).aestronglyMeasurable
    (.of_forall fun ξ ↦ (norm_raisedCosineSpectrum_le_indicator hTs hβ₀ ξ).trans
      (le_abs_self _))

/-! ### 2. Raised-Cosine Pulse -/

/-- Time-domain raised-cosine pulse with symbol period `Ts` and roll-off factor `β`, defined via
`Approximation.normSinc` with the removable singularities at `|t| = Ts / (2 * β)` (`0 < β`)
resolved to `(π / 4) * Approximation.normSinc (1 / (2 * β))`. -/
@[expose]
def raisedCosinePulse (Ts β t : ℝ) : ℝ :=
  if 0 < β ∧ |t| = Ts / (2 * β) then
    (π / 4) * Approximation.normSinc (1 / (2 * β))
  else
    Approximation.normSinc (t / Ts) * Real.cos (π * β * t / Ts) /
      (1 - (2 * β * t / Ts) ^ 2)

/-- Definitional formula for `PaperLib.Fourier.raisedCosinePulse`. -/
theorem raisedCosinePulse_def (Ts β t : ℝ) :
    raisedCosinePulse Ts β t =
      if 0 < β ∧ |t| = Ts / (2 * β) then
        (π / 4) * Approximation.normSinc (1 / (2 * β))
      else
        Approximation.normSinc (t / Ts) * Real.cos (π * β * t / Ts) /
          (1 - (2 * β * t / Ts) ^ 2) :=
  rfl

/-- Unit normalization `raisedCosinePulse Ts β 0 = 1` at the origin for `0 < Ts`. -/
@[simp]
theorem raisedCosinePulse_zero {Ts β : ℝ} (hTs : 0 < Ts) :
    raisedCosinePulse Ts β 0 = 1 := by
  rw [raisedCosinePulse_def]
  split_ifs with h
  · exfalso
    have hpos : 0 < Ts / (2 * β) := div_pos hTs (by linarith [h.1])
    have h0 : |(0 : ℝ)| = 0 := abs_zero
    linarith [h.2, h0]
  · simp [Approximation.normSinc_zero]

/-- Even symmetry of `PaperLib.Fourier.raisedCosinePulse`. -/
@[simp, grind =]
theorem raisedCosinePulse_neg (Ts β t : ℝ) :
    raisedCosinePulse Ts β (-t) = raisedCosinePulse Ts β t := by
  rw [raisedCosinePulse_def, raisedCosinePulse_def]
  simp only [abs_neg, neg_div, Approximation.normSinc_neg, mul_neg, Real.cos_neg, neg_sq]

/-- Value of `PaperLib.Fourier.raisedCosinePulse` at the removable singularity `|t| = Ts / (2 * β)`
for `0 < β`. -/
theorem raisedCosinePulse_quarter_pi {Ts β t : ℝ} (hβ : 0 < β) (ht : |t| = Ts / (2 * β)) :
    raisedCosinePulse Ts β t = (π / 4) * Approximation.normSinc (1 / (2 * β)) := by
  rw [raisedCosinePulse_def]
  exact ite_eq_left ⟨hβ, ht⟩

/-- Evaluation of `PaperLib.Fourier.raisedCosinePulse` away from the removable singularities
`0 < β ∧ |t| = Ts / (2 * β)`. -/
theorem raisedCosinePulse_of_ne {Ts β t : ℝ} (ht : ¬ (0 < β ∧ |t| = Ts / (2 * β))) :
    raisedCosinePulse Ts β t =
      Approximation.normSinc (t / Ts) * Real.cos (π * β * t / Ts) /
        (1 - (2 * β * t / Ts) ^ 2) := by
  rw [raisedCosinePulse_def]
  exact ite_eq_right ht

/-- Borel measurability of `t ↦ PaperLib.Fourier.raisedCosinePulse Ts β t` for all `Ts β : ℝ`. -/
theorem measurable_raisedCosinePulse (Ts β : ℝ) : Measurable (raisedCosinePulse Ts β) := by
  classical
  have hs : MeasurableSet {t : ℝ | 0 < β ∧ |t| = Ts / (2 * β)} := by
    have h1 : MeasurableSet {_t : ℝ | 0 < β} := MeasurableSet.const (0 < β)
    have h2 : MeasurableSet {t : ℝ | |t| = Ts / (2 * β)} :=
      isClosed_eq continuous_abs continuous_const |>.measurableSet
    exact h1.inter h2
  have hgen : Measurable (fun t : ℝ ↦
      Approximation.normSinc (t / Ts) * Real.cos (π * β * t / Ts) /
        (1 - (2 * β * t / Ts) ^ 2)) := by
    have h1 : Measurable (fun t : ℝ ↦ Approximation.normSinc (t / Ts)) :=
      Approximation.continuous_normSinc.measurable.comp (measurable_id.div_const Ts)
    have h2 : Measurable (fun t : ℝ ↦ Real.cos (π * β * t / Ts)) :=
      (Real.continuous_cos.comp (by fun_prop)).measurable
    have h3 : Measurable (fun t : ℝ ↦ 1 - (2 * β * t / Ts) ^ 2) :=
      (by fun_prop : Continuous (fun t : ℝ ↦ 1 - (2 * β * t / Ts) ^ 2)).measurable
    exact (h1.mul h2).div h3
  exact Measurable.ite hs measurable_const hgen

/-- Nyquist zero-ISI property: `raisedCosinePulse Ts β (k * Ts) = 0` for every nonzero integer
`k ≠ 0` when `0 < Ts`. -/
theorem raisedCosinePulse_nyquist {Ts β : ℝ} (hTs : 0 < Ts) {k : ℤ} (hk : k ≠ 0) :
    raisedCosinePulse Ts β (k * Ts) = 0 := by
  rw [raisedCosinePulse_def]
  split_ifs with h
  · obtain ⟨hβ, hkt⟩ := h
    have hk_eq : (1 / (2 * β) : ℝ) = ((k.natAbs : ℤ) : ℝ) := by
      have habs : |(k : ℝ) * Ts| = |(k : ℝ)| * Ts := by
        rw [abs_mul, abs_of_pos hTs]
      have h1 : |(k : ℝ)| = 1 / (2 * β) := by
        rw [habs] at hkt
        field_simp [hTs.ne', hβ.ne'] at hkt ⊢
        linarith
      rw [← h1, ← Int.cast_abs, Int.abs_eq_natAbs]
    have hne : (k.natAbs : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
    rw [hk_eq, Approximation.normSinc_intCast, ite_eq_right hne, mul_zero]
  · rw [mul_div_cancel_right₀ _ hTs.ne', Approximation.normSinc_intCast, ite_eq_right hk,
      zero_mul, zero_div]

private lemma abs_cos_pi_mul_div_le (v : ℝ) :
    |Real.cos (π * v) / (1 - 4 * v ^ 2)| ≤ π / 2 := by
  wlog hv : 0 ≤ v generalizing v
  · have h := this (-v) (by linarith)
    simpa [mul_neg, Real.cos_neg, neg_sq] using h
  rcases lt_trichotomy v (1 / 2) with hv_lt | rfl | hv_gt
  · have h1 : 0 < 1 - 2 * v := by linarith
    have h2 : 1 ≤ 1 + 2 * v := by linarith
    have hden : 1 - 2 * v ≤ 1 - 4 * v ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 h1.le
      linarith
    have hcos_eq : Real.cos (π * v) = Real.sin (π * (1 / 2 - v)) := by
      rw [show π * (1 / 2 - v) = π / 2 - π * v by ring, Real.sin_pi_div_two_sub]
    have h0 : 0 ≤ π * (1 / 2 - v) := mul_nonneg Real.pi_pos.le (by linarith)
    have hcos_nonneg : 0 ≤ Real.cos (π * v) := by
      rw [hcos_eq]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by nlinarith [Real.pi_pos])
    have hcos_le : Real.cos (π * v) ≤ (π / 2) * (1 - 2 * v) := by
      rw [hcos_eq]
      have hsin : |Real.sin (π * (1 / 2 - v))| ≤ |π * (1 / 2 - v)| := Real.abs_sin_le_abs
      have hsin_nn : 0 ≤ Real.sin (π * (1 / 2 - v)) := hcos_eq ▸ hcos_nonneg
      rw [abs_of_nonneg hsin_nn, abs_of_nonneg h0] at hsin
      have hlin : π * (1 / 2 - v) = (π / 2) * (1 - 2 * v) := by ring
      linarith [hlin]
    rw [abs_of_nonneg (div_nonneg hcos_nonneg (by linarith))]
    calc
      Real.cos (π * v) / (1 - 4 * v ^ 2)
        ≤ ((π / 2) * (1 - 2 * v)) / (1 - 2 * v) :=
          div_le_div₀ (by positivity) hcos_le h1 hden
      _ = π / 2 := mul_div_cancel_right₀ _ h1.ne'
  · norm_num
    positivity
  · rcases le_or_gt v 1 with hv_le | hv_gt1
    · have h1 : 0 < 2 * v - 1 := by linarith
      have h2 : 0 < 1 + 2 * v := by linarith
      have hden_pos : 0 < 4 * v ^ 2 - 1 := by
        have : 4 * v ^ 2 - 1 = (2 * v - 1) * (1 + 2 * v) := by ring
        rw [this]
        exact mul_pos h1 h2
      have hden_ge : 2 * v - 1 ≤ |1 - 4 * v ^ 2| := by
        rw [abs_sub_comm, abs_of_pos hden_pos]
        have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + 2 * v) h1.le
        linarith
      have hcos_eq : Real.cos (π * v) = -Real.sin (π * (v - 1 / 2)) := by
        rw [show π * (v - 1 / 2) = π * v - π / 2 by ring, Real.sin_sub_pi_div_two, neg_neg]
      have h0 : 0 ≤ π * (v - 1 / 2) := mul_nonneg Real.pi_pos.le (by linarith)
      have hcos_le : |Real.cos (π * v)| ≤ (π / 2) * (2 * v - 1) := by
        rw [hcos_eq, abs_neg]
        have hsin : |Real.sin (π * (v - 1 / 2))| ≤ |π * (v - 1 / 2)| := Real.abs_sin_le_abs
        have hsin_nn : 0 ≤ Real.sin (π * (v - 1 / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi h0 (by nlinarith [Real.pi_pos])
        rw [abs_of_nonneg hsin_nn, abs_of_nonneg h0] at hsin
        have hlin : π * (v - 1 / 2) = (π / 2) * (2 * v - 1) := by ring
        rw [abs_of_nonneg hsin_nn]
        linarith [hlin]
      rw [abs_div]
      calc
        |Real.cos (π * v)| / |1 - 4 * v ^ 2|
          ≤ ((π / 2) * (2 * v - 1)) / (2 * v - 1) :=
            div_le_div₀ (by positivity) hcos_le h1 hden_ge
        _ = π / 2 := mul_div_cancel_right₀ _ h1.ne'
    · have hden_ge : 3 ≤ |1 - 4 * v ^ 2| := by
        rw [abs_sub_comm, abs_of_pos (by nlinarith)]
        nlinarith
      rw [abs_div]
      calc
        |Real.cos (π * v)| / |1 - 4 * v ^ 2|
          ≤ 1 / 3 := div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by norm_num) hden_ge
        _ ≤ π / 2 := by linarith [Real.pi_gt_three]

/-- Uniform bound `|raisedCosinePulse Ts β t| ≤ π / 2` for all `Ts, β, t : ℝ`. -/
theorem abs_raisedCosinePulse_le (Ts β t : ℝ) :
    |raisedCosinePulse Ts β t| ≤ π / 2 := by
  by_cases ht : 0 < β ∧ |t| = Ts / (2 * β)
  · obtain ⟨hβ, ht_eq⟩ := ht
    rw [raisedCosinePulse_quarter_pi hβ ht_eq, abs_mul, abs_of_pos (by positivity)]
    calc
      (π / 4) * |Approximation.normSinc (1 / (2 * β))|
        ≤ (π / 4) * 1 :=
          mul_le_mul_of_nonneg_left (Approximation.abs_normSinc_le_one _) (by positivity)
      _ ≤ π / 2 := by linarith [Real.pi_pos]
  · rw [raisedCosinePulse_of_ne ht]
    have hrew : Approximation.normSinc (t / Ts) * Real.cos (π * β * t / Ts) /
          (1 - (2 * β * t / Ts) ^ 2) =
        Approximation.normSinc (t / Ts) *
          (Real.cos (π * (β * t / Ts)) / (1 - 4 * (β * t / Ts) ^ 2)) := by
      rw [mul_div_assoc]
      congr 2
      · rw [mul_assoc π β t, mul_div_assoc]
      · rw [mul_assoc 2 β t, mul_div_assoc, mul_pow]
        norm_num
    rw [hrew, abs_mul]
    calc
      |Approximation.normSinc (t / Ts)| *
          |Real.cos (π * (β * t / Ts)) / (1 - 4 * (β * t / Ts) ^ 2)|
        ≤ 1 * (π / 2) :=
          mul_le_mul (Approximation.abs_normSinc_le_one _)
            (abs_cos_pi_mul_div_le _) (abs_nonneg _) zero_le_one
      _ = π / 2 := one_mul _

/-- Inverse-linear envelope bound `|raisedCosinePulse Ts β t| ≤ Ts / (2 * |t|)` for `t ≠ 0` and
`0 < Ts`. -/
theorem abs_raisedCosinePulse_le_div {Ts β : ℝ}
    (hTs : 0 < Ts) {t : ℝ} (ht : t ≠ 0) :
    |raisedCosinePulse Ts β t| ≤ Ts / (2 * |t|) := by
  by_cases hsing : 0 < β ∧ |t| = Ts / (2 * β)
  · obtain ⟨hβ, ht_eq⟩ := hsing
    rw [raisedCosinePulse_quarter_pi hβ ht_eq,
      Approximation.normSinc_of_ne_zero (by positivity)]
    have hval : (π / 4) * (Real.sin (π * (1 / (2 * β))) / (π * (1 / (2 * β)))) =
        (β / 2) * Real.sin (π / (2 * β)) := by
      field_simp [Real.pi_ne_zero, hβ.ne']
      ring
    rw [hval, abs_mul, abs_of_pos (by positivity)]
    have hβ_eq : β = Ts / (2 * |t|) := by
      rw [ht_eq]
      field_simp [hTs.ne', hβ.ne']
    calc
      (β / 2) * |Real.sin (π / (2 * β))|
        ≤ (β / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ β := by linarith
      _ = Ts / (2 * |t|) := hβ_eq
  · rw [raisedCosinePulse_of_ne hsing,
      Approximation.normSinc_of_ne_zero (div_ne_zero ht hTs.ne')]
    have hrew : (Real.sin (π * (t / Ts)) / (π * (t / Ts))) * Real.cos (π * β * t / Ts) /
          (1 - (2 * β * t / Ts) ^ 2) =
        (Real.sin (π * t / Ts) / ((π * t) / Ts)) *
          (Real.cos (π * (β * t / Ts)) / (1 - 4 * (β * t / Ts) ^ 2)) := by
      rw [mul_div_assoc]
      congr 1
      · rw [mul_div_assoc π t Ts]
      · congr 1
        · rw [mul_assoc π β t, mul_div_assoc]
        · rw [mul_assoc 2 β t, mul_div_assoc, mul_pow]
          norm_num
    rw [hrew, abs_mul, abs_div, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hTs]
    have hsinc : |Real.sin (π * t / Ts)| / (π * |t| / Ts) ≤ Ts / (π * |t|) := by
      rw [div_div_eq_mul_div, mul_comm |Real.sin (π * t / Ts)| Ts]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hTs.le (Real.abs_sin_le_one _)) (by positivity)
    calc
      (|Real.sin (π * t / Ts)| / (π * |t| / Ts)) *
          |Real.cos (π * (β * t / Ts)) / (1 - 4 * (β * t / Ts) ^ 2)|
        ≤ (Ts / (π * |t|)) * (π / 2) :=
          mul_le_mul hsinc (abs_cos_pi_mul_div_le _) (abs_nonneg _) (by positivity)
      _ = Ts / (2 * |t|) := by
          field_simp [Real.pi_ne_zero, abs_ne_zero.mpr ht]

/-- Cubic asymptotic tail bound `|raisedCosinePulse Ts β t| ≤ Ts ^ 3 / (3 * π * β ^ 2 * |t| ^ 3)`
for `0 < Ts`, `0 < β`, and `Ts / β ≤ |t|`. -/
theorem abs_raisedCosinePulse_le_cubed {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 < β) {t : ℝ} (ht : Ts / β ≤ |t|) :
    |raisedCosinePulse Ts β t| ≤ Ts ^ 3 / (3 * π * β ^ 2 * |t| ^ 3) := by
  have ht_pos : 0 < |t| := lt_of_lt_of_le (div_pos hTs hβ₀) ht
  have hsing : ¬ (0 < β ∧ |t| = Ts / (2 * β)) := by
    rintro ⟨_, heq⟩
    have hlt : Ts / (2 * β) < Ts / β :=
      div_lt_div_of_pos_left hTs hβ₀ (by linarith)
    linarith
  rw [raisedCosinePulse_of_ne hsing,
    Approximation.normSinc_of_ne_zero (div_ne_zero (abs_pos.mp ht_pos) hTs.ne')]
  set v : ℝ := β * |t| / Ts
  have hv_ge : 1 ≤ v := by
    rw [le_div_iff₀ hTs, one_mul, mul_comm]
    exact (div_le_iff₀ hβ₀).mp ht
  have hden_ge : 3 * v ^ 2 ≤ |1 - (2 * β * t / Ts) ^ 2| := by
    have hsq_eq : (2 * β * t / Ts) ^ 2 = 4 * v ^ 2 := by
      have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      calc
        (2 * β * t / Ts) ^ 2 = 4 * β ^ 2 * t ^ 2 / Ts ^ 2 := by ring
        _ = 4 * β ^ 2 * |t| ^ 2 / Ts ^ 2 := by rw [this]
        _ = 4 * v ^ 2 := by dsimp [v]; ring
    rw [hsq_eq, abs_sub_comm, abs_of_pos (by nlinarith)]
    nlinarith
  have hnum_le : |Real.sin (π * (t / Ts))| * |Real.cos (π * β * t / Ts)| ≤ 1 :=
    (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hrew : (Real.sin (π * (t / Ts)) / (π * (t / Ts))) * Real.cos (π * β * t / Ts) /
        (1 - (2 * β * t / Ts) ^ 2) =
      (Real.sin (π * (t / Ts)) * Real.cos (π * β * t / Ts)) /
        (((π * t) / Ts) * (1 - (2 * β * t / Ts) ^ 2)) := by
    rw [div_mul_eq_mul_div, div_div, mul_div_assoc π t Ts]
  rw [hrew, abs_div, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hTs]
  have hprod_ge : (3 * π * β ^ 2 * |t| ^ 3) / Ts ^ 3 ≤
      (π * |t| / Ts) * |1 - (2 * β * t / Ts) ^ 2| := by
    have heq : (3 * π * β ^ 2 * |t| ^ 3) / Ts ^ 3 = (π * |t| / Ts) * (3 * v ^ 2) := by
      dsimp [v]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
  calc
    |Real.sin (π * (t / Ts))| * |Real.cos (π * β * t / Ts)| /
        ((π * |t| / Ts) * |1 - (2 * β * t / Ts) ^ 2|)
      ≤ 1 / ((3 * π * β ^ 2 * |t| ^ 3) / Ts ^ 3) :=
        div_le_div₀ zero_le_one hnum_le (by positivity) hprod_ge
    _ = Ts ^ 3 / (3 * π * β ^ 2 * |t| ^ 3) := one_div_div _ _

/-! ### 3. Exact Bochner-Fourier Inversion, Continuity, and $L^2$ Membership -/

private lemma integral_cos_mul_add (a b ω φ : ℝ) :
    ∫ ξ in a..b, Real.cos (ω * ξ + φ) =
      if ω = 0 then (b - a) * Real.cos φ
      else (Real.sin (ω * b + φ) - Real.sin (ω * a + φ)) / ω := by
  by_cases hω : ω = 0
  · subst hω
    simp [intervalIntegral.integral_const]
  · have hderiv : ∀ ξ ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x + φ) / ω)
          (Real.cos (ω * ξ + φ)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun x : ℝ ↦ ω * x + φ) ω ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul ω).add_const φ
      simpa [mul_div_cancel_right₀ _ hω] using
        ((Real.hasDerivAt_sin (ω * ξ + φ)).comp ξ h1).div_const ω
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable a b),
      ite_eq_right hω, sub_div]

private lemma bochnerFourierInv_raisedCosineSpectrum_eq_interval {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (t : ℝ) :
    MeasureTheory.bochnerFourierInv (fun ξ ↦ (raisedCosineSpectrum Ts β ξ : ℂ)) t =
      ((2 / Real.sqrt (2 * π) *
        ∫ ξ in (0 : ℝ)..(π * (1 + β) / Ts),
          Real.cos (ξ * t) * raisedCosineSpectrum Ts β ξ : ℝ) : ℂ) := by
  rw [MeasureTheory.bochnerFourierInv_def, Module.finrank_self ℝ]
  let σ₂ : ℝ := π * (1 + β) / Ts
  have hσ₂_nonneg : 0 ≤ σ₂ := by positivity
  let g : ℝ → ℂ := fun ξ ↦
    Complex.exp ((ξ * t : ℂ) * Complex.I) * (raisedCosineSpectrum Ts β ξ : ℂ)
  have hg_int : Integrable g volume := by
    refine (integrable_raisedCosineSpectrum hTs hβ₀).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        (Complex.measurable_ofReal.comp
          (measurable_raisedCosineSpectrum Ts β)).aestronglyMeasurable)
    · have hexp : ‖Complex.exp ((ξ * t : ℂ) * Complex.I)‖ = 1 := by
        have harg : (ξ * t : ℂ) * Complex.I = ((ξ * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      dsimp [g]
      rw [norm_mul, hexp, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (raisedCosineSpectrum_nonneg hTs ξ)]
  have hint_eq : (∫ ξ : ℝ, Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) •
        (raisedCosineSpectrum Ts β ξ : ℂ)) = ∫ ξ in (-σ₂)..σ₂, g ξ := by
    have hind : (fun ξ : ℝ ↦ Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) •
          (raisedCosineSpectrum Ts β ξ : ℂ)) =
        (Set.Icc (-σ₂) σ₂).indicator g := by
      ext ξ
      by_cases hξ : ξ ∈ Set.Icc (-σ₂) σ₂
      · simp [g, hξ, RCLike.inner_apply, mul_comm]
      · have hlt : σ₂ < |ξ| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
          rcases hξ with h | h
          · rw [abs_of_neg (by linarith)]
            linarith
          · exact lt_of_lt_of_le h (le_abs_self ξ)
        simp [hξ, raisedCosineSpectrum_eq_zero_of_lt hTs hβ₀ hlt]
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp : ∫ ξ in (-σ₂)..0, g ξ = ∫ ξ in (0 : ℝ)..σ₂, g (-ξ) := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := σ₂) g).symm
    simp only [neg_zero] at h
    exact h
  rw [hint_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := -σ₂) (b := 0))
      (hg_int.intervalIntegrable (a := 0) (b := σ₂)),
    hcomp,
    ← intervalIntegral.integral_add (hg_int.comp_neg.intervalIntegrable (a := 0) (b := σ₂))
      (hg_int.intervalIntegrable (a := 0) (b := σ₂))]
  have hsum_eq : (fun ξ : ℝ ↦ g (-ξ) + g ξ) = fun ξ : ℝ ↦
      ((2 * (Real.cos (ξ * t) * raisedCosineSpectrum Ts β ξ) : ℝ) : ℂ) := by
    ext ξ
    dsimp [g]
    rw [raisedCosineSpectrum_neg]
    have h1 : Complex.exp (((-ξ : ℝ) * t : ℂ) * Complex.I) =
        Complex.cos (ξ * t) - Complex.sin (ξ * t) * Complex.I := by
      rw [show (((-ξ : ℝ) * t : ℂ) * Complex.I) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp [sub_eq_add_neg]
    have h2 : Complex.exp ((ξ * t : ℂ) * Complex.I) =
        Complex.cos (ξ * t) + Complex.sin (ξ * t) * Complex.I := by
      rw [show ((ξ * t : ℂ) * Complex.I) = ((ξ * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp
    rw [← add_mul, h1, h2]
    push_cast
    ring
  rw [hsum_eq, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hpow : (2 * π) ^ (-(1 : ℕ) / 2 : ℝ) = 1 / Real.sqrt (2 * π) := by
    rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, one_div]
  rw [hpow]
  ring

private lemma integral_cos_mul_raisedCosineSpectrum_zero {Ts : ℝ} (hTs : 0 < Ts) (t : ℝ) :
    (2 / Real.sqrt (2 * π)) *
        ∫ ξ in (0 : ℝ)..(π * (1 + 0) / Ts), Real.cos (ξ * t) * raisedCosineSpectrum Ts 0 ξ =
      raisedCosinePulse Ts 0 t := by
  have hcongr : ∫ ξ in (0 : ℝ)..(π * (1 + 0) / Ts),
        Real.cos (ξ * t) * raisedCosineSpectrum Ts 0 ξ =
      ∫ ξ in (0 : ℝ)..(π / Ts), (Ts / Real.sqrt (2 * π)) * Real.cos (t * ξ + 0) := by
    rw [show π * (1 + (0 : ℝ)) / Ts = π / Ts by ring]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at hξ
    have hle : π / Ts = π * (1 - (0 : ℝ)) / Ts := by ring
    have habs : |ξ| ≤ π * (1 - (0 : ℝ)) / Ts := by
      rw [abs_of_nonneg hξ.1, ← hle]
      exact hξ.2
    rw [raisedCosineSpectrum_def, ite_eq_left habs, mul_comm (Real.cos (ξ * t)),
      mul_comm ξ t, add_zero]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_cos_mul_add]
  have hsqrt_ne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte, sub_zero, Real.cos_zero, mul_one, raisedCosinePulse_zero hTs]
    field_simp [hTs.ne', Real.pi_ne_zero, hsqrt_ne]
    rw [Real.sq_sqrt (by positivity)]
  · rw [ite_eq_right ht, raisedCosinePulse_of_ne (by norm_num),
      Approximation.normSinc_of_ne_zero (div_ne_zero ht hTs.ne')]
    simp only [mul_zero, add_zero, Real.sin_zero, sub_zero, mul_one, Real.cos_zero,
      zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_one]
    have harg : t * (π / Ts) = π * (t / Ts) := by ring
    rw [harg]
    field_simp [hTs.ne', Real.pi_ne_zero, ht, hsqrt_ne]
    rw [Real.sq_sqrt (by positivity)]

private lemma raisedCosineSpectrum_eq_on_transition {Ts β ξ : ℝ}
    (hTs : 0 < Ts) (hβ₁ : β ≤ 1)
    (h1 : π * (1 - β) / Ts ≤ ξ) (h2 : ξ ≤ π * (1 + β) / Ts) :
    raisedCosineSpectrum Ts β ξ =
      (Ts / (2 * Real.sqrt (2 * π))) *
        (1 + Real.cos (Ts / (2 * β) * (ξ - π * (1 - β) / Ts))) := by
  have hσ₁_nonneg : 0 ≤ π * (1 - β) / Ts :=
    div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hβ₁)) hTs.le
  have hξ_nonneg : 0 ≤ ξ := hσ₁_nonneg.trans h1
  rw [raisedCosineSpectrum_def]
  split_ifs with ha hb
  · have heq : ξ = π * (1 - β) / Ts := le_antisymm (abs_le.mp ha).2 h1
    rw [heq]
    simp only [sub_self, mul_zero, Real.cos_zero]
    ring
  · rw [abs_of_nonneg hξ_nonneg]
  · exfalso
    exact hb (abs_le.mpr ⟨by linarith, h2⟩)

private lemma integral_cos_mul_raisedCosineSpectrum_left {Ts β t : ℝ}
    (hTs : 0 < Ts) (hβ₁ : β ≤ 1) :
    ∫ ξ in (0 : ℝ)..(π * (1 - β) / Ts), Real.cos (ξ * t) * raisedCosineSpectrum Ts β ξ =
      (Ts / Real.sqrt (2 * π)) * ∫ ξ in (0 : ℝ)..(π * (1 - β) / Ts), Real.cos (t * ξ + 0) := by
  have hσ₁_nonneg : 0 ≤ π * (1 - β) / Ts :=
    div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hβ₁)) hTs.le
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [Set.uIcc_of_le hσ₁_nonneg] at hξ
  have habs : |ξ| ≤ π * (1 - β) / Ts := by rw [abs_of_nonneg hξ.1]; exact hξ.2
  rw [raisedCosineSpectrum_def, ite_eq_left habs, mul_comm (Real.cos (ξ * t)),
     mul_comm ξ t, add_zero]

private lemma integral_cos_mul_raisedCosineSpectrum_right {Ts β t : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∫ ξ in (π * (1 - β) / Ts)..(π * (1 + β) / Ts),
        Real.cos (ξ * t) * raisedCosineSpectrum Ts β ξ =
      (Ts / (2 * Real.sqrt (2 * π))) *
        ((∫ ξ in (π * (1 - β) / Ts)..(π * (1 + β) / Ts), Real.cos (t * ξ + 0)) +
          ((1 / 2) * (∫ ξ in (π * (1 - β) / Ts)..(π * (1 + β) / Ts),
            Real.cos ((t + Ts / (2 * β)) * ξ + (-(Ts / (2 * β) * (π * (1 - β) / Ts))))) +
           (1 / 2) * (∫ ξ in (π * (1 - β) / Ts)..(π * (1 + β) / Ts),
            Real.cos ((t - Ts / (2 * β)) * ξ + (Ts / (2 * β) * (π * (1 - β) / Ts)))))) := by
  let σ₁ : ℝ := π * (1 - β) / Ts
  let σ₂ : ℝ := π * (1 + β) / Ts
  let α : ℝ := Ts / (2 * β)
  have hσ₁_le_σ₂ : σ₁ ≤ σ₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le) hTs.le
  have hc1 : IntervalIntegrable (fun ξ : ℝ ↦ Real.cos (t * ξ + 0)) volume σ₁ σ₂ :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable σ₁ σ₂
  have hc2 : IntervalIntegrable
      (fun ξ : ℝ ↦ Real.cos ((t + α) * ξ + (-(α * σ₁)))) volume σ₁ σ₂ :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable σ₁ σ₂
  have hc3 : IntervalIntegrable
      (fun ξ : ℝ ↦ Real.cos ((t - α) * ξ + (α * σ₁))) volume σ₁ σ₂ :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable σ₁ σ₂
  rw [← intervalIntegral.integral_const_mul (1 / 2) _,
    ← intervalIntegral.integral_const_mul (1 / 2) _,
    ← intervalIntegral.integral_add (hc2.const_mul _) (hc3.const_mul _),
    ← intervalIntegral.integral_add hc1 ((hc2.const_mul _).add (hc3.const_mul _)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [Set.uIcc_of_le hσ₁_le_σ₂] at hξ
  rw [raisedCosineSpectrum_eq_on_transition hTs hβ₁ hξ.1 hξ.2]
  have hprod : Real.cos (ξ * t) * Real.cos (α * (ξ - σ₁)) =
      (1 / 2) * Real.cos ((t + α) * ξ + (-(α * σ₁))) +
        (1 / 2) * Real.cos ((t - α) * ξ + (α * σ₁)) := by
    have h2 := Real.two_mul_cos_mul_cos (ξ * t) (α * (ξ - σ₁))
    have ha1 : ξ * t + α * (ξ - σ₁) = (t + α) * ξ + (-(α * σ₁)) := by ring
    have ha2 : ξ * t - α * (ξ - σ₁) = (t - α) * ξ + (α * σ₁) := by ring
    rw [ha1, ha2] at h2
    linarith
  calc
    Real.cos (ξ * t) * ((Ts / (2 * Real.sqrt (2 * π))) * (1 + Real.cos (α * (ξ - σ₁))))
      = (Ts / (2 * Real.sqrt (2 * π))) *
          (Real.cos (ξ * t) + Real.cos (ξ * t) * Real.cos (α * (ξ - σ₁))) := by ring
    _ = (Ts / (2 * Real.sqrt (2 * π))) * (Real.cos (t * ξ + 0) +
          ((1 / 2) * Real.cos ((t + α) * ξ + (-(α * σ₁))) +
           (1 / 2) * Real.cos ((t - α) * ξ + (α * σ₁)))) := by
        rw [hprod, mul_comm ξ t, add_zero]

private lemma integral_cos_mul_raisedCosineSpectrum_pos_aux {Ts β t : ℝ}
    (hTs : 0 < Ts) (hβ : 0 < β) (hβ₁ : β ≤ 1) (ht_pos : 0 < t) :
    (2 / Real.sqrt (2 * π)) *
        ∫ ξ in (0 : ℝ)..(π * (1 + β) / Ts), Real.cos (ξ * t) * raisedCosineSpectrum Ts β ξ =
      raisedCosinePulse Ts β t := by
  have hint_real : Integrable
      (fun ξ : ℝ ↦ Real.cos (ξ * t) * raisedCosineSpectrum Ts β ξ) volume := by
    refine (integrable_raisedCosineSpectrum hTs hβ.le).mono'
      ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.mul
        (measurable_raisedCosineSpectrum Ts β).aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (raisedCosineSpectrum_nonneg hTs ξ)]
    exact mul_le_of_le_one_left (raisedCosineSpectrum_nonneg hTs ξ)
      (Real.abs_cos_le_one _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_real.intervalIntegrable (a := 0) (b := π * (1 - β) / Ts))
      (hint_real.intervalIntegrable (a := π * (1 - β) / Ts) (b := π * (1 + β) / Ts)),
    integral_cos_mul_raisedCosineSpectrum_left hTs hβ₁,
    integral_cos_mul_raisedCosineSpectrum_right hTs hβ.le hβ₁,
    integral_cos_mul_add, integral_cos_mul_add, integral_cos_mul_add, integral_cos_mul_add]
  set σ₁ : ℝ := π * (1 - β) / Ts
  set σ₂ : ℝ := π * (1 + β) / Ts
  set α : ℝ := Ts / (2 * β)
  have hα_pos : 0 < α := by positivity
  have hsqrt_ne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hta_ne : t + α ≠ 0 := (add_pos ht_pos hα_pos).ne'
  have hασ₂ : α * σ₂ = α * σ₁ + π := by
    dsimp [α, σ₁, σ₂]
    field_simp [hTs.ne', hβ.ne']
    ring
  have hασ₁ : α * σ₁ = π / (2 * β) - π / 2 := by
    dsimp [α, σ₁]
    field_simp [hTs.ne', hβ.ne']
  by_cases hta : t = α
  · subst hta
    simp only [ht_ne, ↓reduceIte, hta_ne, sub_self, mul_zero, add_zero, Real.sin_zero, sub_zero]
    have hsin2 : Real.sin (α * σ₂) = -Real.sin (α * σ₁) := by
      rw [hασ₂, Real.sin_add_pi]
    have hsin3 : Real.sin ((α + α) * σ₂ + -(α * σ₁)) = Real.sin (α * σ₁) := by
      rw [show (α + α) * σ₂ + -(α * σ₁) = 2 * (α * σ₂) - α * σ₁ by ring, hασ₂,
        show 2 * (α * σ₁ + π) - α * σ₁ = α * σ₁ + 2 * π by ring, Real.sin_add_two_pi]
    have hsin3' : Real.sin ((α + α) * σ₁ + -(α * σ₁)) = Real.sin (α * σ₁) := by
      rw [show (α + α) * σ₁ + -(α * σ₁) = α * σ₁ by ring]
    have hcos4 : Real.cos (α * σ₁) = Real.sin (π / (2 * β)) := by
      rw [hασ₁, Real.cos_sub_pi_div_two]
    have hdiff_σ : σ₂ - σ₁ = π / α := by
      dsimp [α, σ₁, σ₂]
      field_simp [hTs.ne', hβ.ne']
      ring
    rw [hsin2, hsin3, hsin3', sub_self, zero_div, hcos4, hdiff_σ,
      raisedCosinePulse_quarter_pi hβ (by rw [abs_of_pos hα_pos]),
      Approximation.normSinc_of_ne_zero (by positivity)]
    have harg : π * (1 / (2 * β)) = π / (2 * β) := by ring
    rw [harg]
    dsimp [α]
    field_simp [hTs.ne', hβ.ne', Real.pi_ne_zero, hsqrt_ne]
    rw [Real.sq_sqrt (by positivity)]
    ring
  · have htma_ne : t - α ≠ 0 := sub_ne_zero.mpr hta
    have hsing : ¬ (0 < β ∧ |t| = Ts / (2 * β)) := by
      rintro ⟨_, heq⟩
      rw [abs_of_pos ht_pos] at heq
      exact hta heq
    simp only [ht_ne, ↓reduceIte, hta_ne, htma_ne, mul_zero, add_zero, Real.sin_zero, sub_zero]
    have hsin3 : Real.sin ((t + α) * σ₂ + -(α * σ₁)) = -Real.sin (t * σ₂) := by
      rw [show (t + α) * σ₂ + -(α * σ₁) = t * σ₂ + (α * σ₂ - α * σ₁) by ring, hασ₂,
        add_sub_cancel_left, Real.sin_add_pi]
    have hsin3' : Real.sin ((t + α) * σ₁ + -(α * σ₁)) = Real.sin (t * σ₁) := by
      rw [show (t + α) * σ₁ + -(α * σ₁) = t * σ₁ by ring]
    have hsin4 : Real.sin ((t - α) * σ₂ + α * σ₁) = -Real.sin (t * σ₂) := by
      rw [show (t - α) * σ₂ + α * σ₁ = t * σ₂ - (α * σ₂ - α * σ₁) by ring, hασ₂,
        add_sub_cancel_left, Real.sin_sub_pi]
    have hsin4' : Real.sin ((t - α) * σ₁ + α * σ₁) = Real.sin (t * σ₁) := by
      rw [show (t - α) * σ₁ + α * σ₁ = t * σ₁ by ring]
    have hsum_sin : Real.sin (t * σ₁) + Real.sin (t * σ₂) =
        2 * Real.sin (π * (t / Ts)) * Real.cos (π * β * t / Ts) := by
      have ha1 : t * σ₁ = π * (t / Ts) - π * β * t / Ts := by dsimp [σ₁]; ring
      have ha2 : t * σ₂ = π * (t / Ts) + π * β * t / Ts := by dsimp [σ₂]; ring
      rw [ha1, ha2, Real.sin_sub, Real.sin_add]
      ring
    rw [hsin3, hsin3', hsin4, hsin4', raisedCosinePulse_of_ne hsing,
      Approximation.normSinc_of_ne_zero (div_ne_zero ht_pos.ne' hTs.ne')]
    have hrew_sum : -Real.sin (t * σ₂) - Real.sin (t * σ₁) =
        -(Real.sin (t * σ₁) + Real.sin (t * σ₂)) := by ring
    rw [hrew_sum]
    have hden_rew : 1 - (2 * β * t / Ts) ^ 2 = -((t + α) * (t - α)) / α ^ 2 := by
      dsimp [α]
      field_simp [hTs.ne', hβ.ne']
      ring
    calc
      (2 / Real.sqrt (2 * π)) *
          ((Ts / Real.sqrt (2 * π)) * (Real.sin (t * σ₁) / t) +
            (Ts / (2 * Real.sqrt (2 * π))) *
              ((Real.sin (t * σ₂) - Real.sin (t * σ₁)) / t +
                ((1 / 2) * (-(Real.sin (t * σ₁) + Real.sin (t * σ₂)) / (t + α)) +
                 (1 / 2) * (-(Real.sin (t * σ₁) + Real.sin (t * σ₂)) / (t - α)))))
        = (2 / Real.sqrt (2 * π)) * ((Ts / (2 * Real.sqrt (2 * π))) *
            (Real.sin (t * σ₁) + Real.sin (t * σ₂)) *
            (1 / t - (1 / 2) * (1 / (t + α) + 1 / (t - α)))) := by ring
      _ = (2 / Real.sqrt (2 * π)) * ((Ts / (2 * Real.sqrt (2 * π))) *
            (2 * Real.sin (π * (t / Ts)) * Real.cos (π * β * t / Ts)) *
            (1 / t - (1 / 2) * (1 / (t + α) + 1 / (t - α)))) := by rw [hsum_sin]
      _ = (Real.sin (π * (t / Ts)) / (π * (t / Ts))) * Real.cos (π * β * t / Ts) /
            (1 - (2 * β * t / Ts) ^ 2) := by
          rw [hden_rew]
          field_simp [hTs.ne', hα_pos.ne', Real.pi_ne_zero, ht_ne, hsqrt_ne, hta_ne, htma_ne]
          rw [Real.sq_sqrt (by positivity)]
          ring

private lemma integral_cos_mul_raisedCosineSpectrum_pos_zero {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ : 0 < β) (hβ₁ : β ≤ 1) :
    (2 / Real.sqrt (2 * π)) *
        ∫ ξ in (0 : ℝ)..(π * (1 + β) / Ts), Real.cos (ξ * 0) * raisedCosineSpectrum Ts β ξ =
      raisedCosinePulse Ts β 0 := by
  have hint_all : Integrable
      (fun ξ : ℝ ↦ Real.cos (ξ * 0) * raisedCosineSpectrum Ts β ξ) volume := by
    simpa using integrable_raisedCosineSpectrum hTs hβ.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.intervalIntegrable (a := 0) (b := π * (1 - β) / Ts))
      (hint_all.intervalIntegrable (a := π * (1 - β) / Ts) (b := π * (1 + β) / Ts)),
    integral_cos_mul_raisedCosineSpectrum_left hTs hβ₁,
    integral_cos_mul_raisedCosineSpectrum_right hTs hβ.le hβ₁,
    integral_cos_mul_add, integral_cos_mul_add, integral_cos_mul_add, integral_cos_mul_add]
  simp only [zero_add, zero_sub, zero_mul, add_zero, sub_zero, Real.cos_zero, mul_one,
    Real.sin_zero]
  set σ₁ : ℝ := π * (1 - β) / Ts
  set σ₂ : ℝ := π * (1 + β) / Ts
  set α : ℝ := Ts / (2 * β)
  have hα_pos : 0 < α := by positivity
  have hsin_eq : Real.sin (α * σ₂ + -(α * σ₁)) = 0 := by
    have : α * σ₂ + -(α * σ₁) = π := by
      dsimp [α, σ₁, σ₂]
      field_simp [hTs.ne', hβ.ne']
      ring
    rw [this, Real.sin_pi]
  have hsin_neg_eq : Real.sin (-α * σ₂ + α * σ₁) = 0 := by
    have : -α * σ₂ + α * σ₁ = -π := by
      dsimp [α, σ₁, σ₂]
      field_simp [hTs.ne', hβ.ne']
      ring
    rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [ite_eq_right hα_pos.ne', ite_eq_right (neg_ne_zero.mpr hα_pos.ne'),
    hsin_eq, hsin_neg_eq]
  simp only [↓reduceIte, add_neg_cancel, neg_mul, neg_add_cancel, Real.sin_zero]
  rw [raisedCosinePulse_zero hTs]
  have hsqrt_ne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp [σ₁, σ₂]
  field_simp [hTs.ne', Real.pi_ne_zero, hsqrt_ne]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Exact Bochner–Fourier inversion of `PaperLib.Fourier.raisedCosineSpectrum`: for `0 < Ts` and
`0 ≤ β ≤ 1`, `bochnerFourierInv (fun ξ ↦ (raisedCosineSpectrum Ts β ξ : ℂ)) t` equals
`(raisedCosinePulse Ts β t : ℂ)`. -/
theorem bochnerFourierInv_raisedCosineSpectrum {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (t : ℝ) :
    MeasureTheory.bochnerFourierInv (fun ξ ↦ (raisedCosineSpectrum Ts β ξ : ℂ)) t =
      (raisedCosinePulse Ts β t : ℂ) := by
  rw [bochnerFourierInv_raisedCosineSpectrum_eq_interval hTs hβ₀ t]
  congr 1
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ_pos
  · exact integral_cos_mul_raisedCosineSpectrum_zero hTs t
  · rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hcongr : ∫ ξ in (0 : ℝ)..(π * (1 + β) / Ts),
            Real.cos (ξ * t) * raisedCosineSpectrum Ts β ξ =
          ∫ ξ in (0 : ℝ)..(π * (1 + β) / Ts),
            Real.cos (ξ * (-t)) * raisedCosineSpectrum Ts β ξ := by
        refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
        rw [mul_neg, Real.cos_neg]
      rw [hcongr,
        integral_cos_mul_raisedCosineSpectrum_pos_aux hTs hβ_pos hβ₁ (neg_pos.mpr ht_neg),
        raisedCosinePulse_neg]
    · exact integral_cos_mul_raisedCosineSpectrum_pos_zero hTs hβ_pos hβ₁
    · exact integral_cos_mul_raisedCosineSpectrum_pos_aux hTs hβ_pos hβ₁ ht_pos

/-- Continuity of `PaperLib.Fourier.raisedCosinePulse` on `ℝ` for `0 < Ts` and `0 ≤ β ≤ 1`. -/
theorem continuous_raisedCosinePulse {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    Continuous (raisedCosinePulse Ts β) := by
  let σ₂ : ℝ := π * (1 + β) / Ts
  let M : ℝ := Ts / Real.sqrt (2 * π)
  let F : ℝ → ℝ → ℂ := fun t ξ ↦
    Complex.exp ((ξ * t : ℂ) * Complex.I) * (raisedCosineSpectrum Ts β ξ : ℂ)
  let bound : ℝ → ℝ := (Set.Icc (-σ₂) σ₂).indicator (fun _ ↦ M)
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t ↦
    ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp
        (measurable_raisedCosineSpectrum Ts β)).aestronglyMeasurable)
  have hF_bound : ∀ t : ℝ, ∀ᵐ ξ ∂volume, ‖F t ξ‖ ≤ bound ξ := by
    intro t
    refine .of_forall fun ξ ↦ ?_
    dsimp [F]
    have hexp : ‖Complex.exp ((ξ * t : ℂ) * Complex.I)‖ = 1 := by
      have harg : (ξ * t : ℂ) * Complex.I = ((ξ * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, one_mul, Complex.norm_real]
    exact norm_raisedCosineSpectrum_le_indicator hTs hβ₀ ξ
  have hF_cont : ∀ᵐ ξ ∂volume, Continuous (fun t : ℝ ↦ F t ξ) :=
    .of_forall fun ξ ↦ by dsimp [F]; fun_prop
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ ξ : ℝ, F t ξ) :=
    MeasureTheory.continuous_of_dominated hF_meas hF_bound
      (integrable_indicator_Icc_const σ₂ M) hF_cont
  have hcomplex_eq : (fun t : ℝ ↦ (raisedCosinePulse Ts β t : ℂ)) =
      fun t : ℝ ↦ ((2 * π) ^ (-(1 : ℕ) / 2 : ℝ) : ℝ) • ∫ ξ : ℝ, F t ξ := by
    ext t
    rw [← bochnerFourierInv_raisedCosineSpectrum hTs hβ₀ hβ₁ t,
      MeasureTheory.bochnerFourierInv_def, Module.finrank_self ℝ]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [F, RCLike.inner_apply, mul_comm]
  have hcomplex_cont : Continuous (fun t : ℝ ↦ (raisedCosinePulse Ts β t : ℂ)) := by
    rw [hcomplex_eq]
    exact (continuous_const (y := ((2 * π) ^ (-(1 : ℕ) / 2 : ℝ) : ℝ))).smul hint_cont
  simpa [Function.comp_def] using Complex.continuous_re.comp hcomplex_cont

/-- Square-integrability of `PaperLib.Fourier.raisedCosinePulse` on `ℝ` for `0 < Ts` and
`0 ≤ β ≤ 1`. -/
theorem memLp_raisedCosinePulse {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    MeasureTheory.MemLp (raisedCosinePulse Ts β) 2 := by
  let fHat : ℝ → ℂ := fun ξ ↦ (raisedCosineSpectrum Ts β ξ : ℂ)
  have hf_int : Integrable fHat volume :=
    Complex.ofRealCLM.integrable_comp (integrable_raisedCosineSpectrum hTs hβ₀)
  have hf_mem : MemLp fHat 2 volume :=
    Complex.ofRealCLM.comp_memLp' (memLp_raisedCosineSpectrum hTs hβ₀)
  let g : Lp ℂ 2 volume := (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hf_mem.toLp fHat)
  have hae : (⇑g : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (raisedCosinePulse Ts β t : ℂ) := by
    filter_upwards [hf_int.coeFn_bochnerPlancherelEquiv_symm_toLp hf_mem] with t ht
    rw [ht, bochnerFourierInv_raisedCosineSpectrum hTs hβ₀ hβ₁ t]
  have hmemC : MemLp (fun t : ℝ ↦ (raisedCosinePulse Ts β t : ℂ)) 2 volume :=
    (Lp.memLp g).ae_eq hae
  simpa [Function.comp_def] using Complex.reCLM.comp_memLp' hmemC

end PaperLib.Fourier
