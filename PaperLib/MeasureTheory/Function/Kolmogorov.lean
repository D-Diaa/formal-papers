/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import PaperLib.MeasureTheory.Function.LorentzSpace

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import PaperLib.MeasureTheory.Function.LorentzDecomposition
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Kolmogorov's Weak-`L^r` to `L^q` Embedding Inequality

On any measure space `(α, μ)` and target type `E` equipped with an extended norm (`ENorm`),
Kolmogorov's inequality bounds the `q`-th power integral of `‖f ·‖ₑ` in terms of the total
measure `μ Set.univ` and the weak-`L^r` quasinorm `eLorentzNorm f (ENNReal.ofReal r) ∞ μ` for all
exponents `0 < q < r`. All results are proved unconditionally under standard Lean axioms without
measurability hypotheses on `f`.

## Main results

* `MeasureTheory.lintegral_rpow_le_eLorentzNorm_top`: global Kolmogorov weak-`L^r` to `L^q`
  embedding inequality on `(α, μ)` for `0 < q < r`.
* `MeasureTheory.setLIntegral_rpow_le_eLorentzNorm_top`: localized version on an arbitrary subset
  `S : Set α` with respect to `μ.restrict S`.
* `MeasureTheory.setLAverage_rpow_le_eLorentzNorm_normalized`: scale-invariant normalized average
  version on sets of finite measure `μ S ≠ ∞`.
* `MeasureTheory.not_exists_lintegral_rpow_le_eLorentzNorm_top_self`: sharpness at the critical
  endpoint `q = r` on `((0, 1), volume)`.

## References

* J. García-Cuerva and J. L. Rubio de Francia, *Weighted Norm Inequalities and Related Topics*,
  North-Holland, Amsterdam, 1985, p. 485, `doi:10.1016/s0304-0208(08)x7154-3`.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, New York, 2014,
  `doi:10.1007/978-1-4939-1194-3`.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Private Layer-Cake and Monotonicity Helpers -/

private lemma eLorentzNorm_top_right_mono_enorm {α E₁ E₂ : Type*} [MeasurableSpace α]
    [ENorm E₁] [ENorm E₂] {g : α → E₁} {f : α → E₂} (hgf : ∀ x, ‖g x‖ₑ ≤ ‖f x‖ₑ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (μ : Measure α) :
    eLorentzNorm g p ∞ μ ≤ eLorentzNorm f p ∞ μ := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt g hp0 hptop μ,
    eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop μ]
  refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
  gcongr
  exact hgf _

private lemma eLorentzNorm_top_right_mono_measure {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {μ ν : Measure α} (hμν : μ ≤ ν) :
    eLorentzNorm f p ∞ μ ≤ eLorentzNorm f p ∞ ν := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop μ,
    eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 hptop ν]
  refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
  gcongr

private lemma lintegral_rpow_le_eLorentzNorm_top_of_pos_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ0 : μ Set.univ ≠ 0) (hμtop : μ Set.univ ≠ ∞)
    {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) {q r : ℝ} (hq : 0 < q) (hqr : q < r)
    (hA0 : eLorentzNorm u (ENNReal.ofReal r) ∞ μ ≠ 0)
    (hAtop : eLorentzNorm u (ENNReal.ofReal r) ∞ μ ≠ ∞) :
    ∫⁻ x, u x ^ q ∂μ ≤
      ENNReal.ofReal (r / (r - q)) * μ Set.univ ^ (1 - q / r) *
        eLorentzNorm u (ENNReal.ofReal r) ∞ μ ^ q := by
  have hr : 0 < r := hq.trans hqr
  have hrq : 0 < r - q := sub_pos.2 hqr
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  set A : ℝ≥0∞ := eLorentzNorm u (ENNReal.ofReal r) ∞ μ
  set a : ℝ := A.toReal
  set m : ℝ := (μ Set.univ).toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAtop
  have hm : 0 < m := ENNReal.toReal_pos hμ0 hμtop
  have ha_ofReal : ENNReal.ofReal a = A := ENNReal.ofReal_toReal hAtop
  have hm_ofReal : ENNReal.ofReal m = μ Set.univ := ENNReal.ofReal_toReal hμtop
  set T : ℝ := a * m ^ (-(1 / r))
  have hT : 0 < T := mul_pos ha (Real.rpow_pos_of_pos hm _)
  set φ : ℝ → ℝ≥0∞ := fun t ↦ μ {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (q - 1))
  -- Step 1: Rewrite the Lebesgue integral via the layer-cake formula and split at `T`.
  have hlayer : ∫⁻ x, u x ^ q ∂μ = ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), φ t :=
    TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hu hq
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), φ t ≤ (∫⁻ t in Ioo 0 T, φ t) + ∫⁻ t in Ioi T, φ t := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact lintegral_union_le φ (Ioc 0 T) (Ioi T)
  -- Step 2: Bound the low-level region `(0, T)` by total measure `m`.
  have hlow : ∫⁻ t in Ioo 0 T, φ t ≤ ENNReal.ofReal (m * (T ^ q / q)) := by
    have hle : φ ≤ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ ENNReal.ofReal m * ENNReal.ofReal (t ^ (q - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      dsimp only [φ]
      gcongr
      rw [hm_ofReal]
      exact measure_mono (subset_univ _)
    calc
      ∫⁻ t in Ioo 0 T, φ t ≤
          ∫⁻ t in Ioo 0 T, ENNReal.ofReal m * ENNReal.ofReal (t ^ (q - 1)) :=
        lintegral_mono_ae hle
      _ = ENNReal.ofReal m * ∫⁻ t in Ioo 0 T, ENNReal.ofReal (t ^ (q - 1)) :=
        lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal m * ENNReal.ofReal (T ^ (q - 1 + 1) / (q - 1 + 1)) := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hT.le]
      _ = ENNReal.ofReal (m * (T ^ q / q)) := by
        rw [sub_add_cancel, ← ENNReal.ofReal_mul hm.le]
  -- Step 3: Bound the high-level tail `(T, ∞)` via the weak-`L^r` Chebyshev estimate.
  have hhigh : ∫⁻ t in Ioi T, φ t ≤ ENNReal.ofReal (a ^ r * (T ^ (q - r) / (r - q))) := by
    have hle : φ ≤ᵐ[volume.restrict (Ioi T)]
        fun t ↦ ENNReal.ofReal (a ^ r) * ENNReal.ofReal (t ^ (q - r - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (htT : T < t)
      have ht : 0 < t := hT.trans htT
      have hmeas := meas_enorm_gt_le_div_eLorentzNorm_top u hr0 ENNReal.ofReal_ne_top ht μ
      simp only [eNorm_eq_self, ENNReal.toReal_ofReal hr.le] at hmeas
      calc
        φ t ≤ (A / ENNReal.ofReal t) ^ r * ENNReal.ofReal (t ^ (q - 1)) := by
          dsimp only [φ, A]
          gcongr
        _ = ENNReal.ofReal ((a / t) ^ r) * ENNReal.ofReal (t ^ (q - 1)) := by
          rw [← ha_ofReal, ← ENNReal.ofReal_div_of_pos ht,
            ENNReal.ofReal_rpow_of_pos (div_pos ha ht)]
        _ = ENNReal.ofReal (a ^ r) * ENNReal.ofReal (t ^ (q - r - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.div_rpow ha.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_assoc,
            ← Real.rpow_add ht]
          ring_nf
    calc
      ∫⁻ t in Ioi T, φ t ≤
          ∫⁻ t in Ioi T, ENNReal.ofReal (a ^ r) * ENNReal.ofReal (t ^ (q - r - 1)) :=
        lintegral_mono_ae hle
      _ = ENNReal.ofReal (a ^ r) * ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (q - r - 1)) :=
        lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (a ^ r) * ENNReal.ofReal (-T ^ (q - r - 1 + 1) / (q - r - 1 + 1)) := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hT]
      _ = ENNReal.ofReal (a ^ r * (T ^ (q - r) / (r - q))) := by
        rw [sub_add_cancel, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← neg_div_neg_eq, neg_neg, neg_sub]
  -- Step 4: Combine both regions at the optimal threshold `T = a * m ^ (-(1 / r))`.
  have halg : q * (m * (T ^ q / q) + a ^ r * (T ^ (q - r) / (r - q))) =
      (r / (r - q)) * m ^ (1 - q / r) * a ^ q := by
    have hTq : m * T ^ q = m ^ (1 - q / r) * a ^ q := by
      dsimp only [T]
      rw [Real.mul_rpow ha.le (by positivity), mul_left_comm m (a ^ q), mul_comm (a ^ q),
        ← Real.rpow_mul hm.le]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one m]
      rw [← Real.rpow_add hm]
      congr 1
      ring
    have hTqr : a ^ r * T ^ (q - r) = m ^ (1 - q / r) * a ^ q := by
      dsimp only [T]
      rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul hm.le, ← mul_assoc,
        ← Real.rpow_add ha, mul_comm (a ^ (r + (q - r)))]
      congr 1
      · congr 1
        field_simp [hr.ne']
        ring
      · congr 1
        ring
    calc
      q * (m * (T ^ q / q) + a ^ r * (T ^ (q - r) / (r - q))) =
          m * T ^ q + (q / (r - q)) * (a ^ r * T ^ (q - r)) := by
        field_simp [hq.ne', hrq.ne']
      _ = m ^ (1 - q / r) * a ^ q + (q / (r - q)) * (m ^ (1 - q / r) * a ^ q) := by
        rw [hTq, hTqr]
      _ = (1 + q / (r - q)) * m ^ (1 - q / r) * a ^ q := by ring
      _ = (r / (r - q)) * m ^ (1 - q / r) * a ^ q := by
        congr 2
        field_simp [hrq.ne']
        ring
  calc
    ∫⁻ x, u x ^ q ∂μ = ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), φ t := hlayer
    _ ≤ ENNReal.ofReal q *
        (ENNReal.ofReal (m * (T ^ q / q)) + ENNReal.ofReal (a ^ r * (T ^ (q - r) / (r - q)))) := by
      gcongr
      exact hsplit.trans (add_le_add hlow hhigh)
    _ = ENNReal.ofReal (q * (m * (T ^ q / q) + a ^ r * (T ^ (q - r) / (r - q)))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq.le]
    _ = ENNReal.ofReal ((r / (r - q)) * m ^ (1 - q / r) * a ^ q) := by rw [halg]
    _ = ENNReal.ofReal (r / (r - q)) * μ Set.univ ^ (1 - q / r) * A ^ q := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_pos hm, hm_ofReal, ← ENNReal.ofReal_rpow_of_pos ha, ha_ofReal]

private lemma lintegral_rpow_le_eLorentzNorm_top_aemeasurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) {q r : ℝ} (hq : 0 < q)
    (hqr : q < r) :
    ∫⁻ x, u x ^ q ∂μ ≤
      ENNReal.ofReal (r / (r - q)) * μ Set.univ ^ (1 - q / r) *
        eLorentzNorm u (ENNReal.ofReal r) ∞ μ ^ q := by
  have hr : 0 < r := hq.trans hqr
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  set A : ℝ≥0∞ := eLorentzNorm u (ENNReal.ofReal r) ∞ μ
  by_cases hA0 : A = 0
  · have hu0 : ∀ᵐ x ∂μ, u x = 0 := by
      simpa [eNorm_eq_self] using
        ae_enorm_eq_zero_of_eLorentzNorm_top_right_eq_zero hr0 ENNReal.ofReal_ne_top hA0
    have hlint0 : ∫⁻ x, u x ^ q ∂μ = 0 := by
      rw [lintegral_congr_ae (hu0.mono fun x hx ↦ by rw [hx, ENNReal.zero_rpow_of_pos hq]),
        lintegral_zero]
    rw [hlint0]
    exact zero_le
  by_cases hμ0 : μ Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.1 hμ0, lintegral_zero_measure]
    exact zero_le
  have h1qr : 0 < 1 - q / r := sub_pos.2 ((div_lt_one hr).2 hqr)
  have hC1 : ENNReal.ofReal (r / (r - q)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos hr (sub_pos.2 hqr))).ne'
  have hC3 : A ^ q ≠ 0 := by
    intro h0
    rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨h, -⟩ | ⟨-, hlt⟩
    · exact hA0 h
    · exact hq.not_gt hlt
  by_cases hμtop : μ Set.univ = ∞
  · rw [hμtop, ENNReal.top_rpow_of_pos h1qr, ENNReal.mul_top hC1, ENNReal.top_mul hC3]
    exact le_top
  by_cases hAtop : A = ∞
  · have hC2 : μ Set.univ ^ (1 - q / r) ≠ 0 := by
      intro h0
      rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨h, -⟩ | ⟨-, hlt⟩
      · exact hμ0 h
      · exact h1qr.not_gt hlt
    rw [hAtop, ENNReal.top_rpow_of_pos hq, ENNReal.mul_top (mul_ne_zero hC1 hC2)]
    exact le_top
  exact lintegral_rpow_le_eLorentzNorm_top_of_pos_lt_top hμ0 hμtop hu hq hqr hA0 hAtop

/-! ### Main Kolmogorov Inequalities and Critical-Endpoint Sharpness -/

/-- **Kolmogorov's weak-`L^r` to `L^q` embedding inequality.** For any measure space `(α, μ)`,
extended-normed target `E`, function `f : α → E`, and exponents `0 < q < r`, the lower Lebesgue
integral of `‖f ·‖ₑ ^ q` is bounded by `(r / (r - q)) * μ(univ)^(1 - q / r)` times the `q`-th
power of the weak-`L^r` quasinorm `eLorentzNorm f (ENNReal.ofReal r) ∞ μ`. -/
theorem lintegral_rpow_le_eLorentzNorm_top {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (f : α → E) {q r : ℝ} (hq : 0 < q) (hqr : q < r) :
    ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (r / (r - q)) * μ Set.univ ^ (1 - q / r) *
        eLorentzNorm f (ENNReal.ofReal r) ∞ μ ^ q := by
  have hr : 0 < r := hq.trans hqr
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  obtain ⟨w, hwm, hwle, hweq⟩ := exists_measurable_le_lintegral_eq μ (fun x ↦ ‖f x‖ₑ ^ q)
  set u : α → ℝ≥0∞ := fun x ↦ w x ^ (1 / q)
  have hum : Measurable u := hwm.pow_const (1 / q)
  have huq : ∀ x, u x ^ q = w x := fun x ↦ by
    dsimp only [u]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  have huf : ∀ x, ‖u x‖ₑ ≤ ‖f x‖ₑ := fun x ↦ by
    rw [eNorm_eq_self]
    calc
      w x ^ (1 / q) ≤ (‖f x‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (hwle x) (by positivity)
      _ = ‖f x‖ₑ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  calc
    ∫⁻ x, ‖f x‖ₑ ^ q ∂μ = ∫⁻ x, w x ∂μ := hweq
    _ = ∫⁻ x, u x ^ q ∂μ := by simp_rw [huq]
    _ ≤ ENNReal.ofReal (r / (r - q)) * μ Set.univ ^ (1 - q / r) *
          eLorentzNorm u (ENNReal.ofReal r) ∞ μ ^ q :=
      lintegral_rpow_le_eLorentzNorm_top_aemeasurable μ hum.aemeasurable hq hqr
    _ ≤ ENNReal.ofReal (r / (r - q)) * μ Set.univ ^ (1 - q / r) *
          eLorentzNorm f (ENNReal.ofReal r) ∞ μ ^ q := by
      gcongr
      exact eLorentzNorm_top_right_mono_enorm huf hr0 ENNReal.ofReal_ne_top μ

/-- **Localized Kolmogorov weak-`L^r` to `L^q` inequality on a subset.** For any subset `S : Set α`
and `0 < q < r`, the set integral of `‖f ·‖ₑ ^ q` over `S` is bounded in terms of `μ S` and the
weak-`L^r` quasinorm of `f` with respect to `μ.restrict S`. -/
theorem setLIntegral_rpow_le_eLorentzNorm_top {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) (S : Set α) (f : α → E) {q r : ℝ} (hq : 0 < q) (hqr : q < r) :
    ∫⁻ x in S, ‖f x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (r / (r - q)) * μ S ^ (1 - q / r) *
        eLorentzNorm f (ENNReal.ofReal r) ∞ (μ.restrict S) ^ q := by
  simpa [Measure.restrict_apply_univ] using
    lintegral_rpow_le_eLorentzNorm_top (μ.restrict S) f hq hqr

/-- **Normalized Kolmogorov average inequality.** On any subset `S : Set α` of finite measure
`μ S ≠ ∞` and for `0 < q < r`, the `μ`-average of `‖f ·‖ₑ ^ q` over `S` is bounded by
`(r / (r - q))` times the `q`-th power of the weak-`L^r` quasinorm under the normalized measure
`(μ S)⁻¹ • μ.restrict S`. -/
theorem setLAverage_rpow_le_eLorentzNorm_normalized {α E : Type*} [MeasurableSpace α] [ENorm E]
    (μ : Measure α) {S : Set α} (hS : μ S ≠ ∞) (f : α → E) {q r : ℝ} (hq : 0 < q)
    (hqr : q < r) :
    ⨍⁻ x in S, ‖f x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (r / (r - q)) *
        eLorentzNorm f (ENNReal.ofReal r) ∞ ((μ S)⁻¹ • μ.restrict S) ^ q := by
  rw [setLAverage_eq']
  by_cases hS0 : μ S = 0
  · rw [Measure.restrict_eq_zero.2 hS0, smul_zero, lintegral_zero_measure]
    exact zero_le
  · have h := lintegral_rpow_le_eLorentzNorm_top ((μ S)⁻¹ • μ.restrict S) f hq hqr
    have huniv : ((μ S)⁻¹ • μ.restrict S) Set.univ = 1 := by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hS0 hS]
    rwa [huniv, ENNReal.one_rpow, mul_one] at h

/-- **Endpoint failure of Kolmogorov's inequality at `q = r`.** On the finite-measure space
`((0, 1), volume)` and for every `r > 0`, no finite constant controls `∫⁻ x in (0, 1), ‖f x‖ₑ ^ r`
by `eLorentzNorm f (ENNReal.ofReal r) ∞ (volume.restrict (0, 1)) ^ r` across all `f : ℝ → ℝ`. -/
theorem not_exists_lintegral_rpow_le_eLorentzNorm_top_self {r : ℝ} (hr : 0 < r) :
    ¬ ∃ C : ℝ≥0, ∀ f : ℝ → ℝ,
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ‖f x‖ₑ ^ r ∂volume ≤
        (C : ℝ≥0∞) *
          eLorentzNorm f (ENNReal.ofReal r) ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ^ r := by
  rintro ⟨C, hC⟩
  set p : ℝ≥0∞ := ENNReal.ofReal r
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hspec := hC (weakLpPowerProfile p)
  have hnorm_le :
      eLorentzNorm (weakLpPowerProfile p) p ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤ 1 := by
    calc
      eLorentzNorm (weakLpPowerProfile p) p ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
          eLorentzNorm (weakLpPowerProfile p) p ∞ (volume.restrict (Set.Ioi (0 : ℝ))) :=
        eLorentzNorm_top_right_mono_measure _ hp0 hptop
          (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl)
      _ = 1 := eLorentzNorm_weakLpPowerProfile_top hp0 hptop
  have hrhs_lt_top :
      (C : ℝ≥0∞) *
          eLorentzNorm (weakLpPowerProfile p) p ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ^ r <
        ∞ := by
    calc
      (C : ℝ≥0∞) *
            eLorentzNorm (weakLpPowerProfile p) p ∞ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ^ r ≤
          (C : ℝ≥0∞) * 1 ^ r := by gcongr
      _ = (C : ℝ≥0∞) := by rw [ENNReal.one_rpow, mul_one]
      _ < ∞ := ENNReal.coe_lt_top
  have hlhs_eq :
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ‖weakLpPowerProfile p x‖ₑ ^ r ∂volume =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hpinv : (p⁻¹).toReal = r⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
    rw [weakLpPowerProfile_of_pos p hx.1, hpinv, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx.1 _), ← Real.rpow_mul hx.1.le,
      neg_mul, inv_mul_cancel₀ hr.ne']
  have hlhs_top : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) ∂volume = ∞ := by
    by_contra hne
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun x : ℝ ↦ x ^ (-1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact Real.rpow_nonneg hx.1.le (-1)
    have hint := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).1 hne
    exact lt_irrefl (-1 : ℝ) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hint)
  rw [hlhs_eq, hlhs_top] at hspec
  exact lt_irrefl ∞ (lt_of_le_of_lt hspec hrhs_lt_top)

end MeasureTheory
