/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ScreenedFractional.MorreyEmbedding

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Average

/-!
# 1D Fractional Hardy Endpoint Inequalities and Strip Boundary Traces

One-dimensional fractional Hardy endpoint inequalities on `(a, b) ⊆ ℝ` (`1 ≤ p`, `1 < s * p`) for
`intervalTraceLeft` and `intervalTraceRight`, together with the strip boundary trace operators
`stripTraceLower` and `stripTraceUpper` on `WithLp 2 (E × ℝ)`. Re-exports `MorreyEmbedding`.

## Main declarations

* `Sobolev.lintegral_Ioo_sub_intervalTraceLeft_div_rpow_le`,
  `Sobolev.lintegral_Ioo_sub_intervalTraceRight_div_rpow_le`: 1D fractional Hardy endpoint
  inequalities on `(a, b)`.
* `Sobolev.stripDomain`, `Sobolev.stripTraceLower`, `Sobolev.stripTraceUpper`: strip domain and
  vertical-slice boundary traces on `WithLp 2 (E × ℝ)`, with continuity evaluation, a.e.
  invariance, slice-energy measurability, and integrated strip trace bounds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Sobolev

/-! ### 1D Fractional Hardy Endpoint Inequalities (Leoni [fss, Cor. 1.76]) -/

section HardyEndpoint

private lemma ennreal_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
  have htri : a + b ≤ 2 * max a b :=
    (add_le_add (le_max_left a b) (le_max_right a b)).trans_eq (two_mul _).symm
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow htri hp
    _ = (2 : ℝ≥0∞) ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_right ?_ _; rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

private lemma enorm_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) :=
  (ENNReal.rpow_le_rpow (eNorm_add_le a b) hp).trans (ennreal_add_rpow_le hp ‖a‖ₑ ‖b‖ₑ)

private lemma enorm_sub_rpow_le_mul_div {x y q M u v p : ℝ} (hq : 0 < q) (hM : 0 < M)
    (hxy : |x - y| ≤ M) (hp : 0 < p) :
    ‖u - v‖ₑ ^ p ≤ ENNReal.ofReal M ^ q * (‖u - v‖ₑ ^ p / ‖x - y‖ₑ ^ q) := by
  rcases eq_or_ne u v with rfl | huv; · simp [hp]
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hq,
      ENNReal.div_zero (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr huv)) eNorm_ne_top).ne',
      ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hM) ENNReal.ofReal_ne_top).ne']
    exact le_top
  have hq0 : ‖x - y‖ₑ ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr
    (eNorm_ne_zero.mpr (sub_ne_zero.mpr hne))) eNorm_ne_top).ne'
  calc ‖u - v‖ₑ ^ p = ‖x - y‖ₑ ^ q * (‖u - v‖ₑ ^ p / ‖x - y‖ₑ ^ q) :=
        (ENNReal.mul_div_cancel hq0 (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top)).symm
    _ ≤ ENNReal.ofReal M ^ q * (‖u - v‖ₑ ^ p / ‖x - y‖ₑ ^ q) := by
        gcongr; rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hxy

private lemma measure_Ioo_ne_top (a b : ℝ) : volume (Set.Ioo a b) ≠ ⊤ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

private lemma enorm_sub_setAverage_rpow_le {μ : Measure ℝ} {s : Set ℝ} (hs0 : μ s ≠ 0)
    (hst : μ s ≠ ⊤) {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : IntegrableOn f s μ) (c : ℝ) :
    ‖c - ⨍ z in s, f z ∂μ‖ₑ ^ p ≤ (μ s)⁻¹ * ∫⁻ z in s, ‖c - f z‖ₑ ^ p ∂μ := by
  rw [show c - ⨍ z in s, f z ∂μ = ⨍ z in s, (c - f z) ∂μ by
    rw [setAverage_fun_sub (integrableOn_const hst) hf, setAverage_const hs0 hst]]
  exact enorm_setAverage_rpow_le hp

private lemma enorm_setAverage_sub_rpow_le {μ : Measure ℝ} {s : Set ℝ} (hs0 : μ s ≠ 0)
    (hst : μ s ≠ ⊤) {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : IntegrableOn f s μ) (c : ℝ) :
    ‖(⨍ z in s, f z ∂μ) - c‖ₑ ^ p ≤ (μ s)⁻¹ * ∫⁻ z in s, ‖f z - c‖ₑ ^ p ∂μ := by
  rw [show (⨍ z in s, f z ∂μ) - c = ⨍ z in s, (f z - c) ∂μ by
    rw [setAverage_fun_sub hf (integrableOn_const hst), setAverage_const hs0 hst]]
  exact enorm_setAverage_rpow_le hp

private lemma ofReal_rpow_inv_mul_one_add {r s p : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (r ^ (p * s)))⁻¹ * ((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r ^ (1 + p * s)) =
      1 := by
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _), ← ENNReal.ofReal_inv_of_pos hr,
    ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hr.le _))]
  have halg : (r ^ (p * s))⁻¹ * (r⁻¹ * r ^ (1 + p * s)) = 1 := by
    rw [Real.rpow_add hr, Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hr _).ne']
  rw [halg, ENNReal.ofReal_one]

private lemma inv_volume_Ioo_div_two {r : ℝ} :
    (volume (Set.Ioo (r / 2) r))⁻¹ = ENNReal.ofReal 2 * (ENNReal.ofReal r)⁻¹ := by
  rw [Real.volume_Ioo, show r - r / 2 = 2⁻¹ * r by ring,
    ENNReal.ofReal_mul (inv_nonneg.mpr zero_le_two), ENNReal.mul_inv
      (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos two_pos, inv_inv]

private lemma inv_volume_Ioo_div_four {r : ℝ} :
    (volume (Set.Ioo (r / 4) (r / 2)))⁻¹ = ENNReal.ofReal 4 * (ENNReal.ofReal r)⁻¹ := by
  rw [Real.volume_Ioo, show r / 2 - r / 4 = 4⁻¹ * r by ring,
    ENNReal.ofReal_mul (inv_nonneg.mpr (by norm_num)), ENNReal.mul_inv
      (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]

private lemma tsum_rpow_le_weighted_tsum {p θ : ℝ} (hp : 1 ≤ p) (hθ : 0 < θ) (a : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, a k) ^ p ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(θ / p))) ^ (1 - p)) *
        ∑' k : ℕ, ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) * a k ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set ρ : ℝ := (2 : ℝ) ^ (-(θ / p))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hc₀_pos : 0 < 1 - ρ :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (div_pos hθ hp0)))
  set w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 - ρ) * ρ ^ k)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ ENNReal.ofReal_pos.mpr (mul_pos hc₀_pos (pow_pos hρ_pos k))
  set μ_w : Measure ℕ := Measure.count.withDensity w
  have hμ_univ : μ_w Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
    have hw_eq : (fun k : ℕ ↦ w k) = fun k ↦ ENNReal.ofReal (1 - ρ) * (ENNReal.ofReal ρ) ^ k := by
      ext k; simp only [w, ENNReal.ofReal_mul hc₀_pos.le, ENNReal.ofReal_pow hρ_pos.le]
    rw [hw_eq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    conv_lhs => rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hρ_pos.le]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc₀_pos).ne' ENNReal.ofReal_ne_top
  let b : ℕ → ℝ≥0∞ := fun k ↦ (w k)⁻¹ * a k
  have hb_int : ∫⁻ k : ℕ, b k ∂μ_w = ∑' k : ℕ, a k := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable w)
      (measurable_of_countable b), lintegral_count]
    refine tsum_congr fun k ↦ ?_
    simp only [Pi.mul_apply, b, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (hw_pos k).ne' ENNReal.ofReal_ne_top, one_mul]
  have hjens := rpow_lintegral_le_measure_univ_rpow_mul (μ := μ_w) (u := b) hp
  rw [hb_int, hμ_univ, ENNReal.one_rpow, one_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable w)
      ((measurable_of_countable b).pow_const p), lintegral_count] at hjens
  refine hjens.trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  simp only [Pi.mul_apply, b]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc, ENNReal.inv_rpow,
    ← mul_assoc (ENNReal.ofReal ((1 - ρ) ^ (1 - p)))]
  refine mul_le_mul_left ?_ (a k ^ p)
  have hwk_pos : 0 < (1 - ρ) * ρ ^ k := mul_pos hc₀_pos (pow_pos hρ_pos k)
  have hpow_eq : w k * ((w k) ^ p)⁻¹ = ENNReal.ofReal (((1 - ρ) * ρ ^ k) ^ (1 - p)) := by
    rw [show w k = ENNReal.ofReal ((1 - ρ) * ρ ^ k) from rfl, ENNReal.ofReal_rpow_of_pos hwk_pos,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hwk_pos _),
      ← ENNReal.ofReal_mul hwk_pos.le]
    congr 1; rw [Real.rpow_sub hwk_pos, Real.rpow_one, div_eq_mul_inv]
  rw [hpow_eq, Real.mul_rpow hc₀_pos.le (pow_nonneg hρ_pos.le k),
    ENNReal.ofReal_mul (Real.rpow_nonneg hc₀_pos.le _)]
  refine mul_le_mul_right ?_ _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [ρ]; rw [← Real.rpow_mul two_pos.le]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hcoeff : -(θ / p) * ((k : ℝ) * (1 - p)) = (k : ℝ) * θ * ((p - 1) / p) := by
    field_simp [hp0.ne']; ring
  rw [hcoeff]
  have hle : (p - 1) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hθ.le]

private lemma hardy_avg_measurable {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun r : ℝ ↦ ⨍ u in Set.Ioo (r / 2) r, g u ∂volume) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 / 2 < q.2 ∧ q.2 < q.1} :=
    (measurableSet_lt (measurable_fst.div_const 2) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hA_eq : (fun r : ℝ ↦ ⨍ u in Set.Ioo (r / 2) r, g u ∂volume) =
      fun r ↦ (if 0 < r then (r / 2)⁻¹ else 0) * ∫ u : ℝ, Set.indicator
        {q : ℝ × ℝ | q.1 / 2 < q.2 ∧ q.2 < q.1} (fun q ↦ g q.2) (r, u) ∂volume := by
    ext r
    rcases le_or_gt r 0 with hr | hr
    · have hemp : Set.Ioo (r / 2) r = ∅ := Set.Ioo_eq_empty (by linarith)
      rw [hemp]; simp [not_lt.mpr hr]
    · have hvol : volume.real (Set.Ioo (r / 2) r) = r / 2 := by
        rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
      simp only [setAverage_eq, smul_eq_mul, hvol, hr, ite_true]
      congr 1; rw [← integral_indicator measurableSet_Ioo]; rfl
  rw [hA_eq]
  exact (Measurable.ite measurableSet_Ioi (measurable_id.div_const 2).inv measurable_const).mul
    (StronglyMeasurable.integral_prod_right'
      ((hg.comp continuous_snd).stronglyMeasurable.indicator hS)).measurable

private lemma hardy_avg_tendsto {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ ↦ ⨍ u in Set.Ioo ((t / 2 ^ k) / 2) (t / 2 ^ k), g u ∂volume)
      atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) :
      Tendsto (fun k : ℕ ↦ t / (2 : ℝ) ^ k) atTop (𝓝 0)) δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  set r : ℝ := t / (2 : ℝ) ^ k
  have hr_pos : 0 < r := div_pos ht (pow_pos two_pos k)
  have hr_lt : r < δ := by
    have h := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at h; exact h
  have hvol_pos : volume (Set.Ioo (r / 2) r) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hmem : ∀ᵐ y ∂volume.restrict (Set.Ioo (r / 2) r), g y ∈ closedBall (g 0) (ε / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ (hδ_sub (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hy.1])]; exact hy.2.trans hr_lt)).le
  exact (mem_closedBall.mp (Convex.set_average_mem (convex_closedBall (g 0) (ε / 2))
    isClosed_closedBall hvol_pos (measure_Ioo_ne_top _ _) hmem
    (hg.continuousOn.integrableOn_Icc (μ := volume).mono_set Ioo_subset_Icc_self))).trans_lt
    (half_lt_self hε)

private lemma hardy_diff_lintegral_le {p s L : ℝ} (hp : 1 ≤ p) (hq : 0 < 1 + p * s)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ t in Set.Ioo 0 L, ‖g t - ⨍ u in Set.Ioo (t / 2) t, g u ∂volume‖ₑ ^ p /
        ENNReal.ofReal (t ^ (s * p)) ∂volume ≤ 2 * gagliardoEnergy p s (Set.Ioo 0 L) g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h_pt : ∀ t ∈ Set.Ioo 0 L, ‖g t - ⨍ u in Set.Ioo (t / 2) t, g u ∂volume‖ₑ ^ p /
        ENNReal.ofReal (t ^ (s * p)) ≤
      2 * ∫⁻ u in Set.Ioo 0 L, ‖g t - g u‖ₑ ^ p / ‖t - u‖ₑ ^ (1 + p * s) ∂volume := by
    intro t ht; have ht0 : 0 < t := ht.1
    have hvol_pos : volume (Set.Ioo (t / 2) t) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have havg := enorm_sub_setAverage_rpow_le hvol_pos (measure_Ioo_ne_top _ _) hp
      (hg.continuousOn.integrableOn_Icc (μ := volume).mono_set Ioo_subset_Icc_self) (g t)
    have hI_sub : Set.Ioo (t / 2) t ⊆ Set.Ioo 0 L :=
      fun u hu ↦ ⟨by linarith [hu.1], hu.2.trans ht.2⟩
    have hkern : ∫⁻ u in Set.Ioo (t / 2) t, ‖g t - g u‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal t ^ (1 + p * s) *
          ∫⁻ u in Set.Ioo 0 L, ‖g t - g u‖ₑ ^ p / ‖t - u‖ₑ ^ (1 + p * s) ∂volume := by
      calc _ ≤ ∫⁻ u in Set.Ioo (t / 2) t, ENNReal.ofReal t ^ (1 + p * s) *
              (‖g t - g u‖ₑ ^ p / ‖t - u‖ₑ ^ (1 + p * s)) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun u hu ↦ enorm_sub_rpow_le_mul_div hq ht0
              (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩) hp0
        _ = ENNReal.ofReal t ^ (1 + p * s) *
              ∫⁻ u in Set.Ioo (t / 2) t, ‖g t - g u‖ₑ ^ p / ‖t - u‖ₑ ^ (1 + p * s) ∂volume :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
        _ ≤ _ := by gcongr
    have hcoeff : (ENNReal.ofReal (t ^ (s * p)))⁻¹ *
        ((ENNReal.ofReal 2 * (ENNReal.ofReal t)⁻¹) * ENNReal.ofReal t ^ (1 + p * s)) = 2 := by
      have h1 := congrArg (· * (2 : ℝ≥0∞)) (ofReal_rpow_inv_mul_one_add ht0 (s := s) (p := p))
      rw [one_mul, mul_comm p s] at h1
      simpa only [mul_assoc, mul_left_comm, mul_comm, ENNReal.ofReal_ofNat] using h1
    calc _ = (ENNReal.ofReal (t ^ (s * p)))⁻¹ *
            ‖g t - ⨍ u in Set.Ioo (t / 2) t, g u ∂volume‖ₑ ^ p := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (ENNReal.ofReal (t ^ (s * p)))⁻¹ * ((ENNReal.ofReal 2 * (ENNReal.ofReal t)⁻¹) *
            (ENNReal.ofReal t ^ (1 + p * s) *
              ∫⁻ u in Set.Ioo 0 L, ‖g t - g u‖ₑ ^ p / ‖t - u‖ₑ ^ (1 + p * s) ∂volume)) := by
          gcongr; exact havg.trans (by rw [inv_volume_Ioo_div_two]; exact mul_le_mul_right hkern _)
      _ = ((ENNReal.ofReal (t ^ (s * p)))⁻¹ *
            ((ENNReal.ofReal 2 * (ENNReal.ofReal t)⁻¹) * ENNReal.ofReal t ^ (1 + p * s))) *
            ∫⁻ u in Set.Ioo 0 L, ‖g t - g u‖ₑ ^ p / ‖t - u‖ₑ ^ (1 + p * s) ∂volume := by ring
      _ = _ := by rw [hcoeff]
  calc _ ≤ ∫⁻ t in Set.Ioo 0 L,
          2 * ∫⁻ u in Set.Ioo 0 L, ‖g t - g u‖ₑ ^ p / ‖t - u‖ₑ ^ (1 + p * s) ∂volume ∂volume :=
        setLIntegral_mono' measurableSet_Ioo h_pt
    _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num), gagliardoEnergy_real_def]

private lemma hardy_dyadic_lintegral_le {p s L : ℝ} (hp : 1 ≤ p) (hq : 0 < 1 + p * s)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ r in Set.Ioo 0 L, ‖(⨍ u in Set.Ioo (r / 2) r, g u ∂volume) -
          (⨍ u in Set.Ioo (r / 4) (r / 2), g u ∂volume)‖ₑ ^ p /
        ENNReal.ofReal (r ^ (s * p)) ∂volume ≤ 8 * gagliardoEnergy p s (Set.Ioo 0 L) g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let K_ker : ℝ → ℝ → ℝ≥0∞ := fun u w ↦ ‖g u - g w‖ₑ ^ p / ‖u - w‖ₑ ^ (1 + p * s)
  have hK_meas : Measurable (fun q : ℝ × ℝ ↦ K_ker q.1 q.2) :=
    (((hg.comp continuous_fst).sub (hg.comp continuous_snd)).measurable.eNorm.pow_const p).div
      ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const (1 + p * s))
  have h_step : ∀ r ∈ Set.Ioo 0 L, ‖(⨍ u in Set.Ioo (r / 2) r, g u ∂volume) -
        (⨍ u in Set.Ioo (r / 4) (r / 2), g u ∂volume)‖ₑ ^ p / ENNReal.ofReal (r ^ (s * p)) ≤
      8 * ((ENNReal.ofReal r)⁻¹ *
        ∫⁻ u in Set.Ioo (r / 2) r, ∫⁻ w in Set.Ioo (r / 4) (r / 2), K_ker u w ∂volume ∂volume) := by
    intro r hr; have hr0 : 0 < r := hr.1
    have hv1_pos : volume (Set.Ioo (r / 2) r) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hv2_pos : volume (Set.Ioo (r / 4) (r / 2)) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hg1 := hg.continuousOn.integrableOn_Icc (μ := volume).mono_set
      (Ioo_subset_Icc_self (a := r / 2) (b := r))
    have hg2 := hg.continuousOn.integrableOn_Icc (μ := volume).mono_set
      (Ioo_subset_Icc_self (a := r / 4) (b := r / 2))
    set A2 := ⨍ w in Set.Ioo (r / 4) (r / 2), g w ∂volume
    have havg1 := enorm_setAverage_sub_rpow_le hv1_pos (measure_Ioo_ne_top _ _) hp hg1 A2
    have hinner : ∀ u : ℝ, ‖g u - A2‖ₑ ^ p ≤
        (volume (Set.Ioo (r / 4) (r / 2)))⁻¹ *
          ∫⁻ w in Set.Ioo (r / 4) (r / 2), ‖g u - g w‖ₑ ^ p ∂volume :=
      fun u ↦ enorm_sub_setAverage_rpow_le hv2_pos (measure_Ioo_ne_top _ _) hp hg2 (g u)
    have hM_top : ENNReal.ofReal r ^ (1 + p * s) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
    have hdouble :
        ∫⁻ u in Set.Ioo (r / 2) r, ∫⁻ w in Set.Ioo (r / 4) (r / 2), ‖g u - g w‖ₑ ^ p ∂volume
            ∂volume ≤ ENNReal.ofReal r ^ (1 + p * s) * ∫⁻ u in Set.Ioo (r / 2) r,
            ∫⁻ w in Set.Ioo (r / 4) (r / 2), K_ker u w ∂volume ∂volume := by
      calc _ ≤ ∫⁻ u in Set.Ioo (r / 2) r, ∫⁻ w in Set.Ioo (r / 4) (r / 2),
              ENNReal.ofReal r ^ (1 + p * s) * K_ker u w ∂volume ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun u hu ↦ setLIntegral_mono' measurableSet_Ioo
              fun w hw ↦ enorm_sub_rpow_le_mul_div hq hr0
                (abs_le.mpr ⟨by linarith [hu.1, hw.2, hr0], by linarith [hu.2, hw.1, hr0]⟩) hp0
        _ = _ := by simp_rw [lintegral_const_mul' _ _ hM_top]
    have hcoeff : (ENNReal.ofReal (r ^ (s * p)))⁻¹ * ((ENNReal.ofReal 2 * (ENNReal.ofReal r)⁻¹) *
        ((ENNReal.ofReal 4 * (ENNReal.ofReal r)⁻¹) * ENNReal.ofReal r ^ (1 + p * s))) =
        8 * (ENNReal.ofReal r)⁻¹ := by
      have h1 := congrArg (· * (8 * (ENNReal.ofReal r)⁻¹))
        (ofReal_rpow_inv_mul_one_add hr0 (s := s) (p := p))
      rw [one_mul, mul_comm p s] at h1
      have h24 : ENNReal.ofReal 2 * ENNReal.ofReal 4 = 8 := by
        rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]; norm_num
      rw [mul_comm s p]
      calc (ENNReal.ofReal (r ^ (p * s)))⁻¹ * ((ENNReal.ofReal 2 * (ENNReal.ofReal r)⁻¹) *
              ((ENNReal.ofReal 4 * (ENNReal.ofReal r)⁻¹) * ENNReal.ofReal r ^ (1 + p * s)))
          = (ENNReal.ofReal (r ^ (p * s)))⁻¹ * ((ENNReal.ofReal r)⁻¹ *
              ENNReal.ofReal r ^ (1 + p * s)) * ((ENNReal.ofReal 2 * ENNReal.ofReal 4) *
              (ENNReal.ofReal r)⁻¹) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (ENNReal.ofReal (r ^ (p * s)))⁻¹ * ((ENNReal.ofReal r)⁻¹ *
              ENNReal.ofReal r ^ (1 + p * s)) * (8 * (ENNReal.ofReal r)⁻¹) := by rw [h24]
        _ = _ := by simpa only [mul_comm p s] using h1
    calc _ = (ENNReal.ofReal (r ^ (s * p)))⁻¹ *
            ‖(⨍ u in Set.Ioo (r / 2) r, g u ∂volume) - A2‖ₑ ^ p := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (ENNReal.ofReal (r ^ (s * p)))⁻¹ * ((volume (Set.Ioo (r / 2) r))⁻¹ *
            ((volume (Set.Ioo (r / 4) (r / 2)))⁻¹ * (ENNReal.ofReal r ^ (1 + p * s) *
              ∫⁻ u in Set.Ioo (r / 2) r, ∫⁻ w in Set.Ioo (r / 4) (r / 2),
                K_ker u w ∂volume ∂volume))) := by
          gcongr
          exact havg1.trans (mul_le_mul_right (((lintegral_mono hinner).trans_eq
            (lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hv2_pos))).trans
            (mul_le_mul_right hdouble _)) _)
      _ = ((ENNReal.ofReal (r ^ (s * p)))⁻¹ * ((ENNReal.ofReal 2 * (ENNReal.ofReal r)⁻¹) *
            ((ENNReal.ofReal 4 * (ENNReal.ofReal r)⁻¹) * ENNReal.ofReal r ^ (1 + p * s)))) *
            ∫⁻ u in Set.Ioo (r / 2) r, ∫⁻ w in Set.Ioo (r / 4) (r / 2),
              K_ker u w ∂volume ∂volume := by
          rw [inv_volume_Ioo_div_two, inv_volume_Ioo_div_four]; ring
      _ = _ := by rw [hcoeff, mul_assoc]
  let S₃ : Set (ℝ × ℝ × ℝ) := {z | z.1 ∈ Set.Ioo 0 L ∧ z.2.1 ∈ Set.Ioo (z.1 / 2) z.1 ∧
    z.2.2 ∈ Set.Ioo (z.1 / 4) (z.1 / 2)}
  have hS₃ : MeasurableSet S₃ := (measurableSet_Ioo.preimage measurable_fst).inter
    (((measurableSet_lt (measurable_fst.div_const 2) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)).inter
      ((measurableSet_lt (measurable_fst.div_const 4) (measurable_snd.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.div_const 2))))
  let F₃ : ℝ → ℝ × ℝ → ℝ≥0∞ := fun r q ↦
    S₃.indicator (fun z : ℝ × ℝ × ℝ ↦ (ENNReal.ofReal z.1)⁻¹ * K_ker z.2.1 z.2.2) (r, q)
  have hF₃_meas : Measurable (fun z : ℝ × ℝ × ℝ ↦ F₃ z.1 z.2) :=
    ((measurable_fst.ennreal_ofReal.inv).mul (hK_meas.comp measurable_snd)).indicator hS₃
  have hF₃_val : ∀ r u w : ℝ, F₃ r (u, w) =
      if r ∈ Set.Ioo 0 L ∧ u ∈ Set.Ioo (r / 2) r ∧ w ∈ Set.Ioo (r / 4) (r / 2) then
        (ENNReal.ofReal r)⁻¹ * K_ker u w else 0 := fun r u w ↦ by
    simp only [F₃, S₃, Set.indicator_apply, Set.mem_ofPred_eq]
  have hstep1 :
      ∫⁻ r in Set.Ioo 0 L, (ENNReal.ofReal r)⁻¹ * ∫⁻ u in Set.Ioo (r / 2) r,
          ∫⁻ w in Set.Ioo (r / 4) (r / 2), K_ker u w ∂volume ∂volume ∂volume =
        ∫⁻ r : ℝ, ∫⁻ q : ℝ × ℝ, F₃ r q ∂(volume.prod volume) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r ↦ ?_
    rw [lintegral_prod (F₃ r) (hF₃_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    by_cases hr : r ∈ Set.Ioo 0 L
    · rw [Set.indicator_of_mem hr, ← lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr.1).ne'),
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioo (r / 2) r
      · rw [Set.indicator_of_mem hu, ← lintegral_const_mul' _ _
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr.1).ne'),
          ← lintegral_indicator measurableSet_Ioo]
        exact lintegral_congr fun w ↦ by
          by_cases hw : w ∈ Set.Ioo (r / 4) (r / 2)
          · rw [Set.indicator_of_mem hw, hF₃_val]; simp [hr, hu, hw]
          · simp [hF₃_val, hw]
      · simp [hF₃_val, hu]
    · simp [hF₃_val, hr]
  have htonelli :
      ∫⁻ r in Set.Ioo 0 L, (ENNReal.ofReal r)⁻¹ * ∫⁻ u in Set.Ioo (r / 2) r,
          ∫⁻ w in Set.Ioo (r / 4) (r / 2), K_ker u w ∂volume ∂volume ∂volume ≤
        gagliardoEnergy p s (Set.Ioo 0 L) g := by
    rw [hstep1, lintegral_lintegral_swap hF₃_meas.aemeasurable]
    calc _ ≤ ∫⁻ q : ℝ × ℝ, (Set.Ioo 0 L ×ˢ Set.Ioo 0 L).indicator
            (fun q ↦ K_ker q.1 q.2) q ∂(volume.prod volume) := by
          refine lintegral_mono fun ⟨u, w⟩ ↦ ?_
          by_cases huw : (u, w) ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L
          · rw [Set.indicator_of_mem huw]
            calc ∫⁻ r : ℝ, F₃ r (u, w) ∂volume
                ≤ ∫⁻ r : ℝ, (Set.Ioo u (2 * u)).indicator
                    (fun _ ↦ (ENNReal.ofReal u)⁻¹ * K_ker u w) r ∂volume :=
                  lintegral_mono fun r ↦ by
                    rw [hF₃_val]
                    split_ifs with hc
                    · rw [Set.indicator_of_mem (s := Set.Ioo u (2 * u))
                        ⟨hc.2.1.2, by linarith [hc.2.1.1]⟩]
                      gcongr; exact hc.2.1.2.le
                    · simp
              _ = ((ENNReal.ofReal u)⁻¹ * ENNReal.ofReal u) * K_ker u w := by
                  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
                    show 2 * u - u = u by ring]; ring
              _ = K_ker u w := by
                  rw [ENNReal.inv_mul_cancel
                      (ENNReal.ofReal_pos.mpr huw.1.1).ne' ENNReal.ofReal_ne_top, one_mul]
          · rw [Set.indicator_of_notMem huw]
            have hzero : ∀ r : ℝ, F₃ r (u, w) = 0 := fun r ↦ by
              rw [hF₃_val]; split_ifs with hc
              · exfalso; exact huw ⟨⟨by linarith [hc.1.1, hc.2.1.1], hc.2.1.2.trans hc.1.2⟩,
                  ⟨by linarith [hc.1.1, hc.2.2.1], hc.2.2.2.trans (by linarith [hc.1.1, hc.1.2])⟩⟩
              · rfl
            simp [hzero]
      _ = gagliardoEnergy p s (Set.Ioo 0 L) g := by
          rw [lintegral_prod _
              (hK_meas.indicator (measurableSet_Ioo.prod measurableSet_Ioo)).aemeasurable,
            gagliardoEnergy_real_def, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ Set.Ioo 0 L
          · rw [Set.indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioo]
            exact lintegral_congr fun w ↦ by
              by_cases hw : w ∈ Set.Ioo 0 L
              · rw [Set.indicator_of_mem (s := Set.Ioo 0 L) hw,
                  Set.indicator_of_mem (s := Set.Ioo 0 L ×ˢ Set.Ioo 0 L) ⟨hu, hw⟩]
              · rw [Set.indicator_of_notMem (s := Set.Ioo 0 L) hw,
                  Set.indicator_of_notMem (s := Set.Ioo 0 L ×ˢ Set.Ioo 0 L) (by simp [hw])]
          · rw [Set.indicator_of_notMem (s := Set.Ioo 0 L) hu]
            exact (lintegral_congr fun w ↦
              Set.indicator_of_notMem (s := Set.Ioo 0 L ×ˢ Set.Ioo 0 L) (fun h ↦ hu h.1) _).trans
              lintegral_zero
  calc _ ≤ ∫⁻ r in Set.Ioo 0 L, 8 * ((ENNReal.ofReal r)⁻¹ *
            ∫⁻ u in Set.Ioo (r / 2) r, ∫⁻ w in Set.Ioo (r / 4) (r / 2), K_ker u w ∂volume ∂volume)
          ∂volume := setLIntegral_mono' measurableSet_Ioo h_step
    _ = 8 * ∫⁻ r in Set.Ioo 0 L, (ENNReal.ofReal r)⁻¹ *
          ∫⁻ u in Set.Ioo (r / 2) r, ∫⁻ w in Set.Ioo (r / 4) (r / 2), K_ker u w ∂volume ∂volume
          ∂volume := lintegral_const_mul' _ _ (by norm_num)
    _ ≤ _ := by gcongr

private lemma hardy_scale_lintegral_le {p s L : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) (hL : 0 < L)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ t in Set.Ioo 0 L, ‖(⨍ u in Set.Ioo (t / 2) t, g u ∂volume) - g 0‖ₑ ^ p /
        ENNReal.ofReal (t ^ (s * p)) ∂volume ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-((s * p - 1) / (2 * p)))) ^ (1 - p) *
        (1 - (2 : ℝ) ^ (-((s * p - 1) / 2)))⁻¹) * (8 * gagliardoEnergy p s (Set.Ioo 0 L) g) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq : 0 < 1 + p * s := by linarith
  set A : ℝ → ℝ := fun r ↦ ⨍ u in Set.Ioo (r / 2) r, g u ∂volume
  have hA_meas : Measurable A := hardy_avg_measurable hg
  set θ : ℝ := (s * p - 1) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_div : θ / p = (s * p - 1) / (2 * p) := by dsimp only [θ]; ring
  have h_telesc : ∀ t ∈ Set.Ioo 0 L, ‖A t - g 0‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(θ / p))) ^ (1 - p)) *
        ∑' k : ℕ, ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
          (‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p))) := by
    intro t ht
    have hsum_le : ‖A t - g 0‖ₑ ≤ ∑' k : ℕ, ‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ := by
      have hN : ∀ N : ℕ, ‖A t - A (t / 2 ^ N)‖ₑ ≤
          ∑' k : ℕ, ‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ := fun N ↦ by
        refine le_trans ?_ (sum_le_tsum (Finset.range N))
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ]
          calc ‖A t - A (t / 2 ^ (n + 1))‖ₑ
              = ‖(A t - A (t / 2 ^ n)) + (A (t / 2 ^ n) - A (t / 2 ^ (n + 1)))‖ₑ := by congr 1; ring
            _ ≤ ‖A t - A (t / 2 ^ n)‖ₑ + ‖A (t / 2 ^ n) - A (t / 2 ^ (n + 1))‖ₑ := eNorm_add_le _ _
            _ ≤ _ := by gcongr
      exact le_of_tendsto ((continuous_eNorm.tendsto _).comp
        (tendsto_const_nhds.sub (hardy_avg_tendsto hg ht.1))) (Eventually.of_forall hN)
    have hrpow := (ENNReal.rpow_le_rpow hsum_le hp0.le).trans
      (tsum_rpow_le_weighted_tsum hp hθ_pos fun k ↦ ‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ)
    calc ‖A t - g 0‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p))
        = (ENNReal.ofReal (t ^ (s * p)))⁻¹ * ‖A t - g 0‖ₑ ^ p := by rw [ENNReal.div_eq_inv_mul]
      _ ≤ (ENNReal.ofReal (t ^ (s * p)))⁻¹ *
            (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(θ / p))) ^ (1 - p)) *
              ∑' k : ℕ, ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
                ‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ ^ p) := by gcongr
      _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(θ / p))) ^ (1 - p)) *
            ((ENNReal.ofReal (t ^ (s * p)))⁻¹ *
              ∑' k : ℕ, ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
                ‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ ^ p) := by ring
      _ = _ := by
          congr 1; rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_; rw [ENNReal.div_eq_inv_mul]; ring
  have hterm_meas : ∀ k : ℕ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
      (‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)))) := fun k ↦
    measurable_const.mul ((((hA_meas.comp (measurable_id.div_const _)).sub
      (hA_meas.comp (measurable_id.div_const _))).eNorm.pow_const p).div
      ((measurable_id.pow_const _).ennreal_ofReal))
  have hterm_scale : ∀ k : ℕ,
      ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
          (‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p))) ∂volume ≤
        (ENNReal.ofReal ((2 : ℝ) ^ (-θ))) ^ k *
          ∫⁻ r in Set.Ioo 0 L, ‖A r - A (r / 2)‖ₑ ^ p / ENNReal.ofReal (r ^ (s * p)) ∂volume := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
    have hsmul_vol : ENNReal.ofReal ((2 : ℝ) ^ k) • volume.map ((2 : ℝ) ^ k * ·) = volume := by
      simpa [abs_of_pos h2k_pos] using Real.smul_map_volume_mul_left h2k_pos.ne'
    conv_lhs => rw [← hsmul_vol]
    rw [← lintegral_indicator measurableSet_Ioo, lintegral_smul_measure,
      lintegral_map ((hterm_meas k).indicator measurableSet_Ioo) (measurable_const_mul _)]
    have hind_eq : ∀ r : ℝ,
        Set.indicator (Set.Ioo 0 L) (fun t ↦ ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
          (‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p))))
          ((2 : ℝ) ^ k * r) =
          (Set.Ioo 0 (L / 2 ^ k)).indicator (fun r ↦ ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(s * p))) *
            (‖A r - A (r / 2)‖ₑ ^ p / ENNReal.ofReal (r ^ (s * p)))) r := fun r ↦ by
      have hmem : (2 : ℝ) ^ k * r ∈ Set.Ioo 0 L ↔ r ∈ Set.Ioo 0 (L / 2 ^ k) := by
        simp only [Set.mem_Ioo, mul_pos_iff_of_pos_left h2k_pos, lt_div_iff₀' h2k_pos]
      by_cases hr : r ∈ Set.Ioo 0 (L / 2 ^ k)
      · rw [Set.indicator_of_mem (hmem.mpr hr), Set.indicator_of_mem hr,
          mul_div_cancel_left₀ r h2k_pos.ne', show (2 : ℝ) ^ k * r / (2 : ℝ) ^ (k + 1) = r / 2 by
            rw [pow_succ]; field_simp [h2k_pos.ne'],
          Real.mul_rpow h2k_pos.le hr.1.le, ENNReal.ofReal_mul (Real.rpow_nonneg h2k_pos.le _),
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos h2k_pos _),
          ← Real.rpow_neg h2k_pos.le]
        ring
      · rw [Set.indicator_of_notMem (mt hmem.mp hr), Set.indicator_of_notMem hr]
    simp_rw [hind_eq]
    rw [lintegral_indicator measurableSet_Ioo,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      smul_eq_mul, ← mul_assoc]
    have hpow_k : ENNReal.ofReal ((2 : ℝ) ^ k) *
        (ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(s * p)))) =
        (ENNReal.ofReal ((2 : ℝ) ^ (-θ))) ^ k := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
        ← ENNReal.ofReal_mul h2k_pos.le, ← ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _)]
      congr 1; rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ (-θ)), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; dsimp only [θ]; ring
    rw [hpow_k]
    exact mul_le_mul_right (lintegral_mono_set
      (Set.Ioo_subset_Ioo_right (div_le_self hL.le (one_le_pow₀ one_le_two)))) _
  have hdyad := hardy_dyadic_lintegral_le (L := L) hp hq hg
  calc _ ≤ ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(θ / p))) ^ (1 - p)) *
          ∑' k : ℕ, ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
            (‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p))) ∂volume :=
        setLIntegral_mono' measurableSet_Ioo h_telesc
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(θ / p))) ^ (1 - p)) * ∑' k : ℕ,
          ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (2 ^ ((k : ℝ) * θ)) *
            (‖A (t / 2 ^ k) - A (t / 2 ^ (k + 1))‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)))
            ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
        exact lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable
    _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(θ / p))) ^ (1 - p)) *
          ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-θ))) ^ k *
            ∫⁻ r in Set.Ioo 0 L, ‖A r - A (r / 2)‖ₑ ^ p / ENNReal.ofReal (r ^ (s * p)) ∂volume :=
        mul_le_mul_right (tsum_le_tsum hterm_scale) _
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-((s * p - 1) / (2 * p)))) ^ (1 - p) *
          (1 - (2 : ℝ) ^ (-θ))⁻¹) *
          ∫⁻ r in Set.Ioo 0 L, ‖A r - A (r / 2)‖ₑ ^ p / ENNReal.ofReal (r ^ (s * p)) ∂volume := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.rpow_nonneg two_pos.le _),
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr
            (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ_pos))),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg
            (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (neg_nonpos.mpr (div_pos hθ_pos hp0).le))) _), hθ_div]
    _ ≤ _ := mul_le_mul_right (by
        have hA2 : (fun r ↦ ‖A r - A (r / 2)‖ₑ ^ p / ENNReal.ofReal (r ^ (s * p))) =
            fun r ↦ ‖(⨍ u in Set.Ioo (r / 2) r, g u ∂volume) -
              (⨍ u in Set.Ioo (r / 4) (r / 2), g u ∂volume)‖ₑ ^ p /
              ENNReal.ofReal (r ^ (s * p)) := by
          ext r; simp only [A, div_div, show (2 : ℝ) * 2 = 4 by norm_num]
        simpa only [hA2] using hdyad) _

private lemma lintegral_Ioo_zero_sub_div_rpow_le_of_continuous
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ t in Set.Ioo 0 L, ‖g t - g 0‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)) ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * (2 + 8 * ((1 - (2 : ℝ) ^ (-((s * p - 1) / (2 * p)))) ^ (1 - p) *
        (1 - (2 : ℝ) ^ (-((s * p - 1) / 2)))⁻¹))) * gagliardoEnergy p s (Set.Ioo 0 L) g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq : 0 < 1 + p * s := by linarith
  set A : ℝ → ℝ := fun r ↦ ⨍ u in Set.Ioo (r / 2) r, g u ∂volume
  have hm_diff : AEMeasurable (fun t : ℝ ↦ ‖g t - A t‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)))
      (volume.restrict (Set.Ioo 0 L)) :=
    (((hg.measurable.sub (hardy_avg_measurable hg)).eNorm.pow_const p).div
      ((measurable_id.pow_const _).ennreal_ofReal)).aemeasurable
  have h_combine : ∀ t ∈ Set.Ioo 0 L, ‖g t - g 0‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)) ≤
      (2 : ℝ≥0∞) ^ p * (‖g t - A t‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)) +
        ‖A t - g 0‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p))) := fun t _ ↦ by
    have hsplit := enorm_add_rpow_le hp0.le (g t - A t) (A t - g 0)
    rw [show (g t - A t) + (A t - g 0) = g t - g 0 by ring] at hsplit
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_add]
    exact (mul_le_mul_right hsplit _).trans_eq (by ring)
  set c₁ : ℝ := (1 - (2 : ℝ) ^ (-((s * p - 1) / (2 * p)))) ^ (1 - p) *
    (1 - (2 : ℝ) ^ (-((s * p - 1) / 2)))⁻¹
  have hc₁_nn : 0 ≤ c₁ := mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (neg_nonpos.mpr (div_pos (sub_pos.mpr hsp) (by positivity)).le))) _)
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (neg_nonpos.mpr (div_pos (sub_pos.mpr hsp) two_pos).le))))
  have hdiff := hardy_diff_lintegral_le (L := L) hp hq hg
  have hscale := hardy_scale_lintegral_le hp hsp hL hg
  calc _ ≤ ∫⁻ t in Set.Ioo 0 L, (2 : ℝ≥0∞) ^ p * (‖g t - A t‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)) +
          ‖A t - g 0‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p))) ∂volume :=
        setLIntegral_mono' measurableSet_Ioo h_combine
    _ = (2 : ℝ≥0∞) ^ p *
          ((∫⁻ t in Set.Ioo 0 L, ‖g t - A t‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)) ∂volume) +
          ∫⁻ t in Set.Ioo 0 L, ‖A t - g 0‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)) ∂volume) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)),
          lintegral_add_left' hm_diff]
    _ ≤ (2 : ℝ≥0∞) ^ p * (2 * gagliardoEnergy p s (Set.Ioo 0 L) g +
          ENNReal.ofReal c₁ * (8 * gagliardoEnergy p s (Set.Ioo 0 L) g)) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * (2 + 8 * c₁)) * gagliardoEnergy p s (Set.Ioo 0 L) g := by
        rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos, ← ENNReal.ofReal_ofNat 8,
          ← mul_assoc (ENNReal.ofReal c₁), mul_comm (ENNReal.ofReal c₁),
          ← ENNReal.ofReal_mul (by norm_num), ← add_mul, ← ENNReal.ofReal_add (by norm_num)
            (mul_nonneg (by norm_num) hc₁_nn),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]

/-- **1D Fractional Hardy Endpoint Inequality (Left Endpoint, Leoni [fss, Cor. 1.76])**:
there exists `C > 0` depending only on `p` and `s` (`1 ≤ p`, `1 < s * p`) such that the weighted
integral `∫⁻ t in Ioo a b, ‖f t - intervalTraceLeft a b f‖ₑ ^ p / ofReal ((t - a) ^ (s * p))`
is at most `ENNReal.ofReal C * gagliardoEnergy p s (Set.Ioo a b) f`. -/
theorem lintegral_Ioo_sub_intervalTraceLeft_div_rpow_le {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < b → ∀ {f : ℝ → ℝ},
      LocallyIntegrableOn f (Set.Ioo a b) volume → gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤ →
      ∫⁻ t in Set.Ioo a b,
          ‖f t - intervalTraceLeft a b f‖ₑ ^ p / ENNReal.ofReal ((t - a) ^ (s * p)) ∂volume ≤
        ENNReal.ofReal C * gagliardoEnergy p s (Set.Ioo a b) f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set C : ℝ := (2 : ℝ) ^ p * (2 + 8 * ((1 - (2 : ℝ) ^ (-((s * p - 1) / (2 * p)))) ^ (1 - p) *
    (1 - (2 : ℝ) ^ (-((s * p - 1) / 2)))⁻¹))
  have hC : 0 < C := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (-((s * p - 1) / (2 * p))) := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (div_pos (sub_pos.mpr hsp)
        (by positivity))))
    have h2 : 0 < 1 - (2 : ℝ) ^ (-((s * p - 1) / 2)) := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (neg_lt_zero.mpr (div_pos (sub_pos.mpr hsp) two_pos)))
    dsimp only [C]; positivity
  refine ⟨C, hC, fun {a b} hab {f} hf_loc hf_fin ↦ ?_⟩
  have hs0 : 0 ≤ s := (pos_of_mul_pos_left (zero_lt_one.trans hsp) hp0.le).le
  set ū := intervalContinuousRep a b f
  have hcont := continuous_intervalContinuousRep hab hp hsp hf_loc hf_fin
  have hae := ae_eq_intervalContinuousRep_Ioo hab hp hs0 hf_loc hf_fin
  let g : ℝ → ℝ := fun t ↦ ū (a + t)
  have hg0 : g 0 = intervalTraceLeft a b f := by
    dsimp only [g, ū]; rw [add_zero, intervalContinuousRep_left]
  have hmp : MeasurePreserving (fun t : ℝ ↦ a + t)
      (volume.restrict (Set.Ioo 0 (b - a))) (volume.restrict (Set.Ioo a b)) := by
    have hpre : (fun t : ℝ ↦ a + t) ⁻¹' Set.Ioo a b = Set.Ioo 0 (b - a) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have hres := (measurePreserving_add_left volume a).restrict_preimage
      (measurableSet_Ioo (a := a) (b := b))
    rwa [hpre] at hres
  have hemb := (MeasurableEquiv.addLeft a).measurableEmbedding
  have h_lhs :
      (∫⁻ t in Set.Ioo a b,
          ‖f t - intervalTraceLeft a b f‖ₑ ^ p / ENNReal.ofReal ((t - a) ^ (s * p)) ∂volume) =
        ∫⁻ t in Set.Ioo 0 (b - a), ‖g t - g 0‖ₑ ^ p / ENNReal.ofReal (t ^ (s * p)) ∂volume := by
    rw [lintegral_congr_ae (hae.mono fun t ht ↦ by rw [ht, ← hg0]),
      ← hmp.lintegral_comp_emb hemb (fun t ↦ ‖ū t - g 0‖ₑ ^ p / ENNReal.ofReal ((t - a) ^ (s * p)))]
    refine lintegral_congr fun t ↦ ?_
    dsimp only [g]; rw [add_sub_cancel_left]
  have h_ene : gagliardoEnergy p s (Set.Ioo 0 (b - a)) g = gagliardoEnergy p s (Set.Ioo a b) f := by
    rw [gagliardoEnergy_congr_ae hae, gagliardoEnergy_real_def, gagliardoEnergy_real_def]
    have hinner : ∀ x : ℝ, (∫⁻ y in Set.Ioo 0 (b - a),
          ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s) ∂volume) =
        ∫⁻ y' in Set.Ioo a b, ‖ū (a + x) - ū y'‖ₑ ^ p / ‖(a + x) - y'‖ₑ ^ (1 + p * s) ∂volume := by
      intro x
      have hcongr : (fun y : ℝ ↦ ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ (1 + p * s)) =
          fun y ↦ ‖ū (a + x) - ū (a + y)‖ₑ ^ p / ‖(a + x) - (a + y)‖ₑ ^ (1 + p * s) := by
        ext y; simp [g, add_sub_add_left_eq_sub]
      rw [hcongr]
      exact hmp.lintegral_comp_emb hemb
        (fun y' ↦ ‖ū (a + x) - ū y'‖ₑ ^ p / ‖(a + x) - y'‖ₑ ^ (1 + p * s))
    simp_rw [hinner]
    exact hmp.lintegral_comp_emb hemb
      (fun x' ↦ ∫⁻ y' in Set.Ioo a b, ‖ū x' - ū y'‖ₑ ^ p / ‖x' - y'‖ₑ ^ (1 + p * s) ∂volume)
  rw [h_lhs, ← h_ene]
  exact lintegral_Ioo_zero_sub_div_rpow_le_of_continuous hp hsp (sub_pos.mpr hab)
    (hcont.comp (continuous_const.add continuous_id))

/-- **1D Fractional Hardy Endpoint Inequality (Right Endpoint, Leoni [fss, Cor. 1.76])**:
there exists `C > 0` depending only on `p` and `s` (`1 ≤ p`, `1 < s * p`) such that the weighted
integral `∫⁻ t in Ioo a b, ‖f t - intervalTraceRight a b f‖ₑ ^ p / ofReal ((b - t) ^ (s * p))`
is at most `ENNReal.ofReal C * gagliardoEnergy p s (Set.Ioo a b) f`. -/
theorem lintegral_Ioo_sub_intervalTraceRight_div_rpow_le {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, a < b → ∀ {f : ℝ → ℝ},
      LocallyIntegrableOn f (Set.Ioo a b) volume → gagliardoEnergy p s (Set.Ioo a b) f ≠ ⊤ →
      ∫⁻ t in Set.Ioo a b,
          ‖f t - intervalTraceRight a b f‖ₑ ^ p / ENNReal.ofReal ((b - t) ^ (s * p)) ∂volume ≤
        ENNReal.ofReal C * gagliardoEnergy p s (Set.Ioo a b) f := by
  obtain ⟨C, hC, hL⟩ := lintegral_Ioo_sub_intervalTraceLeft_div_rpow_le hp hsp
  refine ⟨C, hC, fun {a b} hab {f} hf_loc hf_fin ↦ ?_⟩
  let f_rev : ℝ → ℝ := fun t ↦ f (a + b - t)
  have h1 := hL hab (locallyIntegrableOn_timeReverse hf_loc)
    (by rw [gagliardoEnergy_timeReverse]; exact hf_fin)
  rw [intervalTraceLeft_timeReverse hab hp hsp hf_loc hf_fin, gagliardoEnergy_timeReverse] at h1
  have hcongr :
      (fun t : ℝ ↦ ‖f_rev t - intervalTraceRight a b f‖ₑ ^ p / ENNReal.ofReal ((t - a) ^ (s * p))) =
        fun t ↦ ‖f (a + b - t) - intervalTraceRight a b f‖ₑ ^ p /
          ENNReal.ofReal ((b - (a + b - t)) ^ (s * p)) := by
    ext t; simp only [f_rev]; congr 3; ring
  rw [← (measurePreserving_sub_left_Ioo a b).lintegral_comp_emb
    (MeasurableEquiv.subLeft (a + b)).measurableEmbedding
    (fun t ↦ ‖f t - intervalTraceRight a b f‖ₑ ^ p / ENNReal.ofReal ((b - t) ^ (s * p))), ← hcongr]
  exact h1

end HardyEndpoint

/-! ### Strip Boundary Trace Operators on `WithLp 2 (E × ℝ)` -/

section StripTrace

/-- Open strip-like domain `{x = (x', x_N) | η₁ x' < x_N ∧ x_N < η₂ x'}` in `WithLp 2 (E × ℝ)`. -/
def stripDomain {E : Type*} (η₁ η₂ : E → ℝ) : Set (WithLp 2 (E × ℝ)) :=
  {x | η₁ (WithLp.ofLp x).1 < (WithLp.ofLp x).2 ∧ (WithLp.ofLp x).2 < η₂ (WithLp.ofLp x).1}

theorem stripDomain_def {E : Type*} (η₁ η₂ : E → ℝ) :
    stripDomain η₁ η₂ =
      {x | η₁ (WithLp.ofLp x).1 < (WithLp.ofLp x).2 ∧ (WithLp.ofLp x).2 < η₂ (WithLp.ofLp x).1} :=
  rfl

@[simp, grind =]
theorem mem_stripDomain_iff {E : Type*} (η₁ η₂ : E → ℝ) (x : WithLp 2 (E × ℝ)) :
    x ∈ stripDomain η₁ η₂ ↔
      η₁ (WithLp.ofLp x).1 < (WithLp.ofLp x).2 ∧ (WithLp.ofLp x).2 < η₂ (WithLp.ofLp x).1 :=
  Iff.rfl

/-- `stripDomain η₁ η₂` is open when `η₁` and `η₂` are continuous. -/
theorem isOpen_stripDomain {E : Type*} [TopologicalSpace E] {η₁ η₂ : E → ℝ}
    (hη₁ : Continuous η₁) (hη₂ : Continuous η₂) : IsOpen (stripDomain η₁ η₂) :=
  (isOpen_lt (hη₁.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E ℝ)))
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E ℝ))).inter
    (isOpen_lt (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E ℝ))
      (hη₂.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E ℝ))))

/-- `stripDomain η₁ η₂` is measurable when `η₁` and `η₂` are measurable. -/
theorem measurableSet_stripDomain {E : Type*} [MeasurableSpace E] {η₁ η₂ : E → ℝ}
    (hη₁ : Measurable η₁) (hη₂ : Measurable η₂) : MeasurableSet (stripDomain η₁ η₂) :=
  (measurableSet_lt (hη₁.comp (measurable_fst.comp (WithLp.measurable_ofLp 2 (E × ℝ))))
    (measurable_snd.comp (WithLp.measurable_ofLp 2 (E × ℝ)))).inter
    (measurableSet_lt (measurable_snd.comp (WithLp.measurable_ofLp 2 (E × ℝ)))
      (hη₂.comp (measurable_fst.comp (WithLp.measurable_ofLp 2 (E × ℝ)))))

/-- Lower boundary trace `u(x', η₁(x')⁺)` on `stripDomain η₁ η₂`. -/
def stripTraceLower {E : Type*} (η₁ η₂ : E → ℝ) (u : WithLp 2 (E × ℝ) → ℝ) (x' : E) : ℝ :=
  intervalTraceLeft (η₁ x') (η₂ x') (fun t ↦ u (WithLp.toLp 2 (x', t)))

/-- Upper boundary trace `u(x', η₂(x')⁻)` on `stripDomain η₁ η₂`. -/
def stripTraceUpper {E : Type*} (η₁ η₂ : E → ℝ) (u : WithLp 2 (E × ℝ) → ℝ) (x' : E) : ℝ :=
  intervalTraceRight (η₁ x') (η₂ x') (fun t ↦ u (WithLp.toLp 2 (x', t)))

theorem stripTraceLower_def {E : Type*} (η₁ η₂ : E → ℝ) (u : WithLp 2 (E × ℝ) → ℝ) (x' : E) :
    stripTraceLower η₁ η₂ u x' =
      intervalTraceLeft (η₁ x') (η₂ x') (fun t ↦ u (WithLp.toLp 2 (x', t))) := rfl

theorem stripTraceUpper_def {E : Type*} (η₁ η₂ : E → ℝ) (u : WithLp 2 (E × ℝ) → ℝ) (x' : E) :
    stripTraceUpper η₁ η₂ u x' =
      intervalTraceRight (η₁ x') (η₂ x') (fun t ↦ u (WithLp.toLp 2 (x', t))) := rfl

@[simp]
theorem stripTraceLower_zero {E : Type*} (η₁ η₂ : E → ℝ) :
    stripTraceLower η₁ η₂ 0 = 0 := by
  ext x'; change intervalTraceLeft (η₁ x') (η₂ x') 0 = 0; simp

@[simp]
theorem stripTraceUpper_zero {E : Type*} (η₁ η₂ : E → ℝ) :
    stripTraceUpper η₁ η₂ 0 = 0 := by
  ext x'; change intervalTraceRight (η₁ x') (η₂ x') 0 = 0; simp

@[simp]
theorem stripTraceLower_const {E : Type*} {η₁ η₂ : E → ℝ} {x' : E}
    (hη : η₁ x' < η₂ x') (c : ℝ) : stripTraceLower η₁ η₂ (fun _ ↦ c) x' = c :=
  intervalTraceLeft_const hη c

@[simp]
theorem stripTraceUpper_const {E : Type*} {η₁ η₂ : E → ℝ} {x' : E}
    (hη : η₁ x' < η₂ x') (c : ℝ) : stripTraceUpper η₁ η₂ (fun _ ↦ c) x' = c :=
  intervalTraceRight_const hη c

theorem stripTraceLower_eq_of_continuousOn {E : Type*} [TopologicalSpace E]
    {η₁ η₂ : E → ℝ} {u : WithLp 2 (E × ℝ) → ℝ}
    (hu : ContinuousOn u {x : WithLp 2 (E × ℝ) |
      η₁ (WithLp.ofLp x).1 ≤ (WithLp.ofLp x).2 ∧ (WithLp.ofLp x).2 ≤ η₂ (WithLp.ofLp x).1})
    {x' : E} (hη : η₁ x' < η₂ x') :
    stripTraceLower η₁ η₂ u x' = u (WithLp.toLp 2 (x', η₁ x')) :=
  intervalTraceLeft_eq_of_continuousOn hη .rfl
    (hu.comp ((WithLp.prod_continuous_toLp 2 E ℝ).comp
      (continuous_const.prodMk continuous_id)).continuousOn fun _ ht ↦ ht)

theorem stripTraceUpper_eq_of_continuousOn {E : Type*} [TopologicalSpace E]
    {η₁ η₂ : E → ℝ} {u : WithLp 2 (E × ℝ) → ℝ}
    (hu : ContinuousOn u {x : WithLp 2 (E × ℝ) |
      η₁ (WithLp.ofLp x).1 ≤ (WithLp.ofLp x).2 ∧ (WithLp.ofLp x).2 ≤ η₂ (WithLp.ofLp x).1})
    {x' : E} (hη : η₁ x' < η₂ x') :
    stripTraceUpper η₁ η₂ u x' = u (WithLp.toLp 2 (x', η₂ x')) :=
  intervalTraceRight_eq_of_continuousOn hη .rfl
    (hu.comp ((WithLp.prod_continuous_toLp 2 E ℝ).comp
      (continuous_const.prodMk continuous_id)).continuousOn fun _ ht ↦ ht)

section StripMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_slice_eq_of_ae_stripDomain {η₁ η₂ : E → ℝ}
    (hη₁ : Measurable η₁) (hη₂ : Measurable η₂) {u v : WithLp 2 (E × ℝ) → ℝ}
    (huv : u =ᵐ[volume.restrict (stripDomain η₁ η₂)] v) :
    ∀ᵐ x' : E ∂volume, (fun t ↦ u (WithLp.toLp 2 (x', t))) =ᵐ[volume.restrict
      (Set.Ioo (η₁ x') (η₂ x'))] (fun t ↦ v (WithLp.toLp 2 (x', t))) := by
  have h1 := (ae_restrict_iff' (measurableSet_stripDomain hη₁ hη₂)).mp huv
  have h2 : ∀ᵐ p : E × ℝ ∂(volume : Measure E).prod volume,
      WithLp.toLp 2 p ∈ stripDomain η₁ η₂ → u (WithLp.toLp 2 p) = v (WithLp.toLp 2 p) := by
    rw [← Measure.volume_eq_prod]
    exact (WithLp.volume_preserving_toLp E ℝ).quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with x' hx'
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact hx'

theorem stripTraceLower_ae_eq_of_ae_eq {η₁ η₂ : E → ℝ} (hη₁ : Measurable η₁) (hη₂ : Measurable η₂)
    {u v : WithLp 2 (E × ℝ) → ℝ} (huv : u =ᵐ[volume.restrict (stripDomain η₁ η₂)] v) :
    stripTraceLower η₁ η₂ u =ᵐ[volume] stripTraceLower η₁ η₂ v :=
  (ae_slice_eq_of_ae_stripDomain hη₁ hη₂ huv).mono fun _ hx' ↦ intervalTraceLeft_congr_ae hx'

theorem stripTraceUpper_ae_eq_of_ae_eq {η₁ η₂ : E → ℝ} (hη₁ : Measurable η₁) (hη₂ : Measurable η₂)
    {u v : WithLp 2 (E × ℝ) → ℝ} (huv : u =ᵐ[volume.restrict (stripDomain η₁ η₂)] v) :
    stripTraceUpper η₁ η₂ u =ᵐ[volume] stripTraceUpper η₁ η₂ v :=
  (ae_slice_eq_of_ae_stripDomain hη₁ hη₂ huv).mono fun _ hx' ↦ intervalTraceRight_congr_ae hx'

/-- A function locally integrable on `stripDomain η₁ η₂` restricts to a locally integrable
vertical slice `t ↦ u (WithLp.toLp 2 (x', t))` on `(η₁ x', η₂ x')` for almost every `x'`. -/
theorem ae_locallyIntegrableOn_slice_of_locallyIntegrableOn {η₁ η₂ : E → ℝ}
    (hη₁ : Continuous η₁) (hη₂ : Continuous η₂) {u : WithLp 2 (E × ℝ) → ℝ}
    (hu : LocallyIntegrableOn u (stripDomain η₁ η₂) volume) :
    ∀ᵐ x' : E ∂volume, LocallyIntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t)))
      (Set.Ioo (η₁ x') (η₂ x')) volume := by
  let q := TopologicalSpace.denseSeq E
  let U : ℕ × ℕ → Set E := fun ik ↦ closedBall (q ik.1) (1 / ((ik.2 : ℝ) + 1))
  let P : ℕ × ℕ × ℚ × ℚ → Prop := fun idx ↦ (idx.2.2.1 : ℝ) < idx.2.2.2 ∧
    ∀ y' ∈ U (idx.1, idx.2.1), η₁ y' < idx.2.2.1 ∧ (idx.2.2.2 : ℝ) < η₂ y'
  have hpiece : ∀ idx : ℕ × ℕ × ℚ × ℚ, P idx → ∀ᵐ x' : E ∂volume, x' ∈ U (idx.1, idx.2.1) →
      IntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t)))
        (Set.Icc (idx.2.2.1 : ℝ) idx.2.2.2) volume := by
    intro idx hP
    set K := Set.Icc (idx.2.2.1 : ℝ) idx.2.2.2
    have hcomp : IsCompact (WithLp.toLp 2 '' (U (idx.1, idx.2.1) ×ˢ K)) :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).image (WithLp.prod_continuous_toLp 2 E ℝ)
    have hsub : WithLp.toLp 2 '' (U (idx.1, idx.2.1) ×ˢ K) ⊆ stripDomain η₁ η₂ := by
      rintro _ ⟨⟨y', t⟩, ⟨hy', ht⟩, rfl⟩
      exact ⟨(hP.2 y' hy').1.trans_le ht.1, ht.2.trans_lt (hP.2 y' hy').2⟩
    have hpre : (WithLp.toLp 2 : E × ℝ → WithLp 2 (E × ℝ)) ⁻¹'
        (WithLp.toLp 2 '' (U (idx.1, idx.2.1) ×ˢ K)) = U (idx.1, idx.2.1) ×ˢ K := by
      ext p; simp
    have hint_prod : IntegrableOn (fun p : E × ℝ ↦ u (WithLp.toLp 2 p))
        (U (idx.1, idx.2.1) ×ˢ K) volume := by
      rw [IntegrableOn]
      have h1 := ((WithLp.volume_preserving_toLp E ℝ).integrableOn_comp_preimage
        (MeasurableEquiv.toLp 2 (E × ℝ)).measurableEmbedding).mpr
        (hu.integrableOn_compact_subset hsub hcomp)
      rwa [hpre] at h1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
    exact (ae_restrict_iff' measurableSet_closedBall).mp (Integrable.prod_right_ae hint_prod)
  have hall : ∀ᵐ x' : E ∂volume, ∀ idx : ℕ × ℕ × ℚ × ℚ, P idx → x' ∈ U (idx.1, idx.2.1) →
      IntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t)))
        (Set.Icc (idx.2.2.1 : ℝ) idx.2.2.2) volume :=
    ae_all_iff.mpr fun idx ↦ by
      by_cases hP : P idx
      · exact (hpiece idx hP).mono fun _ hx _ ↦ hx
      · exact Eventually.of_forall fun _ h ↦ absurd h hP
  filter_upwards [hall] with x' hx' t ht
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn ht.1
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn ht.2
  have hnhds : {y' : E | η₁ y' < c ∧ (d : ℝ) < η₂ y'} ∈ 𝓝 x' :=
    Filter.inter_mem (hη₁.continuousAt.preimage_mem_nhds (Iio_mem_nhds hc1))
      (hη₂.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hd2))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E) x'
    (1 / ((k : ℝ) + 1)) (by positivity)
  have hP : P (i, k, c, d) := ⟨hc2.trans hd1, fun y' hy' ↦ hδ_sub (mem_ball.mpr (by
    have h1 := mem_closedBall.mp hy'
    calc dist y' x' ≤ dist y' (q i) + dist (q i) x' := dist_triangle _ _ _
      _ = dist y' (q i) + dist x' (q i) := by rw [dist_comm (q i) x']
      _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by linarith
      _ < δ := by linarith))⟩
  exact ⟨Set.Icc (c : ℝ) d, nhdsWithin_le_nhds (Icc_mem_nhds hc2 hd1), hx' (i, k, c, d) hP hi.le⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma measurable_gagliardoEnergy_slice {p s : ℝ} {η₁ η₂ : E → ℝ}
    (hη₁ : Measurable η₁) (hη₂ : Measurable η₂) {u₀ : WithLp 2 (E × ℝ) → ℝ} (hu₀ : Measurable u₀) :
    Measurable (fun x' : E ↦
      gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x')) (fun t ↦ u₀ (WithLp.toLp 2 (x', t)))) := by
  simp_rw [gagliardoEnergy_real_def]
  let S : Set ((E × ℝ) × ℝ) := {z | η₁ z.1.1 < z.1.2 ∧ z.1.2 < η₂ z.1.1 ∧
    η₁ z.1.1 < z.2 ∧ z.2 < η₂ z.1.1}
  have hset : MeasurableSet S :=
    (measurableSet_lt (hη₁.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst)).inter
      ((measurableSet_lt (measurable_snd.comp measurable_fst)
        (hη₂.comp (measurable_fst.comp measurable_fst))).inter
        ((measurableSet_lt (hη₁.comp (measurable_fst.comp measurable_fst)) measurable_snd).inter
          (measurableSet_lt measurable_snd (hη₂.comp (measurable_fst.comp measurable_fst)))))
  have hval : Measurable (fun z : (E × ℝ) × ℝ ↦
      ‖u₀ (WithLp.toLp 2 z.1) - u₀ (WithLp.toLp 2 (z.1.1, z.2))‖ₑ ^ p /
        ‖z.1.2 - z.2‖ₑ ^ (1 + p * s)) :=
    (((hu₀.comp ((WithLp.measurable_toLp 2 (E × ℝ)).comp measurable_fst)).sub
      (hu₀.comp ((WithLp.measurable_toLp 2 (E × ℝ)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).eNorm.pow_const p).div
      (((measurable_snd.comp measurable_fst).sub measurable_snd).eNorm.pow_const (1 + p * s))
  have hm1 : Measurable (fun q : E × ℝ ↦
      ∫⁻ r : ℝ, S.indicator (fun z : (E × ℝ) × ℝ ↦
        ‖u₀ (WithLp.toLp 2 z.1) - u₀ (WithLp.toLp 2 (z.1.1, z.2))‖ₑ ^ p /
          ‖z.1.2 - z.2‖ₑ ^ (1 + p * s)) (q, r) ∂volume) :=
    (hval.indicator hset).lintegral_prod_right'
  have hm : Measurable (fun x' : E ↦ ∫⁻ t : ℝ, ∫⁻ r : ℝ, S.indicator (fun z : (E × ℝ) × ℝ ↦
      ‖u₀ (WithLp.toLp 2 z.1) - u₀ (WithLp.toLp 2 (z.1.1, z.2))‖ₑ ^ p /
        ‖z.1.2 - z.2‖ₑ ^ (1 + p * s)) ((x', t), r) ∂volume ∂volume) :=
    hm1.lintegral_prod_right'
  convert hm using 1; ext x'
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Set.Ioo (η₁ x') (η₂ x')
  · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun r ↦ by
      by_cases hr : r ∈ Set.Ioo (η₁ x') (η₂ x')
      · rw [Set.indicator_of_mem (s := Set.Ioo (η₁ x') (η₂ x')) hr,
          Set.indicator_of_mem (s := S) ⟨ht.1, ht.2, hr.1, hr.2⟩]
      · rw [Set.indicator_of_notMem (s := Set.Ioo (η₁ x') (η₂ x')) hr,
          Set.indicator_of_notMem (s := S) (fun h ↦ hr ⟨h.2.2.1, h.2.2.2⟩)]
  · rw [Set.indicator_of_notMem (s := Set.Ioo (η₁ x') (η₂ x')) ht]
    have h0 : ∫⁻ r : ℝ, S.indicator (fun z : (E × ℝ) × ℝ ↦
        ‖u₀ (WithLp.toLp 2 z.1) - u₀ (WithLp.toLp 2 (z.1.1, z.2))‖ₑ ^ p /
          ‖z.1.2 - z.2‖ₑ ^ (1 + p * s)) ((x', t), r) ∂volume = 0 :=
      (lintegral_congr fun r ↦
        Set.indicator_of_notMem (s := S) (fun h ↦ ht ⟨h.1, h.2.1⟩) _).trans lintegral_zero
    exact h0.symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma stronglyMeasurable_setAverage_Ioo_slice
    {α β : E → ℝ} (hα : Measurable α) (hβ : Measurable β)
    {u₀ : WithLp 2 (E × ℝ) → ℝ} (hu₀ : Measurable u₀) :
    StronglyMeasurable (fun x' : E ↦
      ⨍ s in Set.Ioo (α x') (β x'), u₀ (WithLp.toLp 2 (x', s)) ∂volume) := by
  have hS : MeasurableSet {p : E × ℝ | α p.1 < p.2 ∧ p.2 < β p.1} :=
    (measurableSet_lt (hα.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hβ.comp measurable_fst))
  have hF : StronglyMeasurable (Set.indicator {p : E × ℝ | α p.1 < p.2 ∧ p.2 < β p.1}
      (fun p ↦ u₀ (WithLp.toLp 2 p))) :=
    (hu₀.comp (WithLp.measurable_toLp 2 (E × ℝ))).stronglyMeasurable.indicator hS
  have heq : (fun x' : E ↦ ⨍ s in Set.Ioo (α x') (β x'), u₀ (WithLp.toLp 2 (x', s)) ∂volume) =
      fun x' ↦ (if α x' < β x' then (β x' - α x')⁻¹ else 0) *
        ∫ s : ℝ, Set.indicator {p : E × ℝ | α p.1 < p.2 ∧ p.2 < β p.1}
          (fun p ↦ u₀ (WithLp.toLp 2 p)) (x', s) ∂volume := by
    ext x'
    rcases le_or_gt (β x') (α x') with h | h
    · rw [Set.Ioo_eq_empty_of_le h]; simp [not_lt.mpr h]
    · have hvol : volume.real (Set.Ioo (α x') (β x')) = β x' - α x' := by
        rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr h).le]
      simp only [setAverage_eq, smul_eq_mul, hvol, h, ite_true]
      congr 1; rw [← integral_indicator measurableSet_Ioo]; rfl
  rw [heq]
  exact (Measurable.ite (measurableSet_lt hα hβ)
    (hβ.sub hα).inv measurable_const).stronglyMeasurable.mul
    (StronglyMeasurable.integral_prod_right' hF)

private lemma tendsto_setAverage_Ioo_of_ae_continuous {a b L : ℝ} {f ū : ℝ → ℝ}
    (hae : f =ᵐ[volume.restrict (Set.Ioo a b)] ū) (hcont : Continuous ū)
    {a_seq b_seq : ℕ → ℝ} (hab_seq : ∀ n, a_seq n < b_seq n)
    (hsub_seq : ∀ n, Set.Ioo (a_seq n) (b_seq n) ⊆ Set.Ioo a b)
    (ha_lim : Tendsto a_seq atTop (𝓝 L)) (hb_lim : Tendsto b_seq atTop (𝓝 L)) :
    Tendsto (fun n ↦ ⨍ t in Set.Ioo (a_seq n) (b_seq n), f t ∂volume) atTop (𝓝 (ū L)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := L))
    (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha_lim δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hb_lim δ hδ
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hvol_pos : volume (Set.Ioo (a_seq n) (b_seq n)) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab_seq n))).ne'
  rw [setAverage_congr_fun measurableSet_Ioo
    (((ae_restrict_iff' measurableSet_Ioo).mp hae).mono fun _ ht hmem ↦ ht (hsub_seq n hmem))]
  have ha_mem := hN₁ n (le_trans (le_max_left _ _) hn)
  have hb_mem := hN₂ n (le_trans (le_max_right _ _) hn)
  have hmem : ∀ᵐ y ∂volume.restrict (Set.Ioo (a_seq n) (b_seq n)), ū y ∈ closedBall (ū L) (ε / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ (hδ_sub (by
      rw [Real.dist_eq] at ha_mem hb_mem ⊢
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp ha_mem).1, hy.1],
        by linarith [(abs_lt.mp hb_mem).2, hy.2]⟩)).le
  exact (mem_closedBall.mp (Convex.set_average_mem (convex_closedBall (ū L) (ε / 2))
    isClosed_closedBall hvol_pos (measure_Ioo_ne_top _ _) hmem
    (hcont.continuousOn.integrableOn_Icc (μ := volume).mono_set Ioo_subset_Icc_self))).trans_lt
    (half_lt_self hε)

private lemma aestronglyMeasurable_stripTrace_aux
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) {η₁ η₂ : E → ℝ} (hη₁ : Measurable η₁)
    (hη₂ : Measurable η₂) {u : WithLp 2 (E × ℝ) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (stripDomain η₁ η₂)))
    (hloc : ∀ᵐ x' : E ∂volume,
      LocallyIntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t))) (Set.Ioo (η₁ x') (η₂ x')) volume)
    (hfin : ∫⁻ x' : E, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
        (fun t ↦ u (WithLp.toLp 2 (x', t))) ∂volume ≠ ⊤) :
    AEStronglyMeasurable (stripTraceLower η₁ η₂ u) volume ∧
      AEStronglyMeasurable (stripTraceUpper η₁ η₂ u) volume := by
  set u₀ : WithLp 2 (E × ℝ) → ℝ := hu.mk u
  have hu₀_meas : Measurable u₀ := hu.stronglyMeasurable_mk.measurable
  have hu_eq : u =ᵐ[volume.restrict (stripDomain η₁ η₂)] u₀ := hu.ae_eq_mk
  have hslice_eq := ae_slice_eq_of_ae_stripDomain hη₁ hη₂ hu_eq
  have hfin_ae : ∀ᵐ x' : E ∂volume, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
      (fun t ↦ u₀ (WithLp.toLp 2 (x', t))) ≠ ⊤ := by
    have hE_eq : (fun x' : E ↦ gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
          (fun t ↦ u (WithLp.toLp 2 (x', t)))) =ᵐ[volume]
        fun x' : E ↦ gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
          (fun t ↦ u₀ (WithLp.toLp 2 (x', t))) :=
      hslice_eq.mono fun _ hx' ↦ gagliardoEnergy_congr_ae hx'
    exact (ae_lt_top' (measurable_gagliardoEnergy_slice hη₁ hη₂ hu₀_meas).aemeasurable
      (by rwa [← lintegral_congr_ae hE_eq])).mono fun _ h ↦ h.ne
  have hloc₀ : ∀ᵐ x' : E ∂volume, LocallyIntegrableOn (fun t ↦ u₀ (WithLp.toLp 2 (x', t)))
      (Set.Ioo (η₁ x') (η₂ x')) volume := by
    filter_upwards [hloc, hslice_eq] with x' hloc' hslice'
    rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed] at hloc' ⊢
    intro K hK_sub hK_comp
    exact (hloc' K hK_sub hK_comp).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset hK_sub hslice')
  let TL : ℕ → E → ℝ := fun n x' ↦
    ⨍ s in Set.Ioo (η₁ x') (η₁ x' + (η₂ x' - η₁ x') / ((n : ℝ) + 2)),
      u₀ (WithLp.toLp 2 (x', s)) ∂volume
  let TU : ℕ → E → ℝ := fun n x' ↦
    ⨍ s in Set.Ioo (η₂ x' - (η₂ x' - η₁ x') / ((n : ℝ) + 2)) (η₂ x'),
      u₀ (WithLp.toLp 2 (x', s)) ∂volume
  have hTL_sm : ∀ n, AEStronglyMeasurable (TL n) volume := fun n ↦
    (stronglyMeasurable_setAverage_Ioo_slice hη₁
      (hη₁.add ((hη₂.sub hη₁).div_const _)) hu₀_meas).aestronglyMeasurable
  have hTU_sm : ∀ n, AEStronglyMeasurable (TU n) volume := fun n ↦
    (stronglyMeasurable_setAverage_Ioo_slice
      (hη₂.sub ((hη₂.sub hη₁).div_const _)) hη₂ hu₀_meas).aestronglyMeasurable
  have hconv : ∀ᵐ x' : E ∂volume,
      Tendsto (fun n ↦ TL n x') atTop (𝓝 (stripTraceLower η₁ η₂ u₀ x')) ∧
        Tendsto (fun n ↦ TU n x') atTop (𝓝 (stripTraceUpper η₁ η₂ u₀ x')) := by
    filter_upwards [hloc₀, hfin_ae] with x' hx_loc hx_fin
    by_cases hη : η₁ x' < η₂ x'
    · set f := fun t : ℝ ↦ u₀ (WithLp.toLp 2 (x', t))
      have hs0 : 0 ≤ s :=
        (pos_of_mul_pos_left (zero_lt_one.trans hsp) (zero_lt_one.trans_le hp).le).le
      have hae := ae_eq_intervalContinuousRep_Ioo hη hp hs0 hx_loc hx_fin
      have hcont := continuous_intervalContinuousRep hη hp hsp hx_loc hx_fin
      have hstep0 : Tendsto (fun n : ℕ ↦ (η₂ x' - η₁ x') / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hstep_pos : ∀ n : ℕ, 0 < (η₂ x' - η₁ x') / ((n : ℝ) + 2) ∧
          (η₂ x' - η₁ x') / ((n : ℝ) + 2) < η₂ x' - η₁ x' := fun n ↦
        ⟨div_pos (sub_pos.mpr hη) (by positivity),
         div_lt_self (sub_pos.mpr hη) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      constructor
      · rw [stripTraceLower_def, ← intervalContinuousRep_left f]
        exact tendsto_setAverage_Ioo_of_ae_continuous hae hcont
          (fun n ↦ by linarith [(hstep_pos n).1])
          (fun n t ht ↦ ⟨ht.1, by linarith [ht.2, (hstep_pos n).2]⟩)
          tendsto_const_nhds (by simpa using tendsto_const_nhds.add hstep0)
      · rw [stripTraceUpper_def, ← intervalContinuousRep_right hη f]
        exact tendsto_setAverage_Ioo_of_ae_continuous hae hcont
          (fun n ↦ by linarith [(hstep_pos n).1])
          (fun n t ht ↦ ⟨by linarith [ht.1, (hstep_pos n).2], ht.2⟩)
          (by simpa using tendsto_const_nhds.sub hstep0) tendsto_const_nhds
    · have hemp : Set.Ioo (η₁ x') (η₂ x') = ∅ := Set.Ioo_eq_empty_of_le (not_lt.mp hη)
      have h0 : TauCeti.MeasureTheory.preciseRepresentative 0
          (fun t ↦ u₀ (WithLp.toLp 2 (x', t))) = 0 := funext fun t ↦
        TauCeti.MeasureTheory.preciseRepresentative_eq_of_tendsto (by simp)
      have hL0 : stripTraceLower η₁ η₂ u₀ x' = 0 := by
        rw [stripTraceLower_def, intervalTraceLeft_def, hemp, Measure.restrict_empty, h0]
        exact tendsto_const_nhds.limUnder_eq
      have hU0 : stripTraceUpper η₁ η₂ u₀ x' = 0 := by
        rw [stripTraceUpper_def, intervalTraceRight_def, hemp, Measure.restrict_empty, h0]
        exact tendsto_const_nhds.limUnder_eq
      have hdiv : ∀ n : ℕ, (η₂ x' - η₁ x') / ((n : ℝ) + 2) ≤ 0 := fun n ↦
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hη)) (by positivity)
      have hTL0 : ∀ n, TL n x' = 0 := fun n ↦ by
        dsimp only [TL]; rw [Set.Ioo_eq_empty_of_le (by linarith [hdiv n])]; simp
      have hTU0 : ∀ n, TU n x' = 0 := fun n ↦ by
        dsimp only [TU]; rw [Set.Ioo_eq_empty_of_le (by linarith [hdiv n])]; simp
      simp [hL0, hU0, hTL0, hTU0]
  exact ⟨(aestronglyMeasurable_of_tendsto_ae atTop hTL_sm (hconv.mono fun _ h ↦ h.1)).congr
      (stripTraceLower_ae_eq_of_ae_eq hη₁ hη₂ hu_eq.symm),
    (aestronglyMeasurable_of_tendsto_ae atTop hTU_sm (hconv.mono fun _ h ↦ h.2)).congr
      (stripTraceUpper_ae_eq_of_ae_eq hη₁ hη₂ hu_eq.symm)⟩

/-- `stripTraceLower η₁ η₂ u` is `AEStronglyMeasurable` when `u` is `AEStronglyMeasurable` on the
strip domain and has integrable vertical-slice Gagliardo energy (`1 ≤ p`, `1 < s * p`). -/
theorem aestronglyMeasurable_stripTraceLower
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) {η₁ η₂ : E → ℝ} (hη₁ : Measurable η₁)
    (hη₂ : Measurable η₂) {u : WithLp 2 (E × ℝ) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (stripDomain η₁ η₂)))
    (hloc : ∀ᵐ x' : E ∂volume,
      LocallyIntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t))) (Set.Ioo (η₁ x') (η₂ x')) volume)
    (hfin : ∫⁻ x' : E, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
        (fun t ↦ u (WithLp.toLp 2 (x', t))) ∂volume ≠ ⊤) :
    AEStronglyMeasurable (stripTraceLower η₁ η₂ u) volume :=
  (aestronglyMeasurable_stripTrace_aux hp hsp hη₁ hη₂ hu hloc hfin).1

/-- `stripTraceUpper η₁ η₂ u` is `AEStronglyMeasurable` when `u` is `AEStronglyMeasurable` on the
strip domain and has integrable vertical-slice Gagliardo energy (`1 ≤ p`, `1 < s * p`). -/
theorem aestronglyMeasurable_stripTraceUpper
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) {η₁ η₂ : E → ℝ} (hη₁ : Measurable η₁)
    (hη₂ : Measurable η₂) {u : WithLp 2 (E × ℝ) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (stripDomain η₁ η₂)))
    (hloc : ∀ᵐ x' : E ∂volume,
      LocallyIntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t))) (Set.Ioo (η₁ x') (η₂ x')) volume)
    (hfin : ∫⁻ x' : E, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
        (fun t ↦ u (WithLp.toLp 2 (x', t))) ∂volume ≠ ⊤) :
    AEStronglyMeasurable (stripTraceUpper η₁ η₂ u) volume :=
  (aestronglyMeasurable_stripTrace_aux hp hsp hη₁ hη₂ hu hloc hfin).2

/-- `stripTraceLower η₁ η₂ u` is `AEStronglyMeasurable` when `u` is locally integrable on the
strip domain with continuous bounds `η₁, η₂` and integrable vertical-slice Gagliardo energy. -/
theorem aestronglyMeasurable_stripTraceLower_of_locallyIntegrableOn
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) {η₁ η₂ : E → ℝ} (hη₁ : Continuous η₁)
    (hη₂ : Continuous η₂) {u : WithLp 2 (E × ℝ) → ℝ}
    (hu : LocallyIntegrableOn u (stripDomain η₁ η₂) volume)
    (hfin : ∫⁻ x' : E, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
        (fun t ↦ u (WithLp.toLp 2 (x', t))) ∂volume ≠ ⊤) :
    AEStronglyMeasurable (stripTraceLower η₁ η₂ u) volume :=
  aestronglyMeasurable_stripTraceLower hp hsp hη₁.measurable hη₂.measurable hu.aestronglyMeasurable
    (ae_locallyIntegrableOn_slice_of_locallyIntegrableOn hη₁ hη₂ hu) hfin

/-- `stripTraceUpper η₁ η₂ u` is `AEStronglyMeasurable` when `u` is locally integrable on the
strip domain with continuous bounds `η₁, η₂` and integrable vertical-slice Gagliardo energy. -/
theorem aestronglyMeasurable_stripTraceUpper_of_locallyIntegrableOn
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) {η₁ η₂ : E → ℝ} (hη₁ : Continuous η₁)
    (hη₂ : Continuous η₂) {u : WithLp 2 (E × ℝ) → ℝ}
    (hu : LocallyIntegrableOn u (stripDomain η₁ η₂) volume)
    (hfin : ∫⁻ x' : E, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
        (fun t ↦ u (WithLp.toLp 2 (x', t))) ∂volume ≠ ⊤) :
    AEStronglyMeasurable (stripTraceUpper η₁ η₂ u) volume :=
  aestronglyMeasurable_stripTraceUpper hp hsp hη₁.measurable hη₂.measurable hu.aestronglyMeasurable
    (ae_locallyIntegrableOn_slice_of_locallyIntegrableOn hη₁ hη₂ hu) hfin

/-- Integrated strip boundary difference bound from vertical-slice Gagliardo energy. -/
theorem lintegral_stripTraceUpper_sub_lower_div_rpow_le
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {η₁ η₂ : E → ℝ}, (∀ᵐ x' : E ∂volume, η₁ x' < η₂ x') →
      ∀ {u : WithLp 2 (E × ℝ) → ℝ},
      (∀ᵐ x' : E ∂volume, LocallyIntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t)))
        (Set.Ioo (η₁ x') (η₂ x')) volume) →
      (∀ᵐ x' : E ∂volume, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
        (fun t ↦ u (WithLp.toLp 2 (x', t))) ≠ ⊤) →
      ∫⁻ x' : E, ‖stripTraceUpper η₁ η₂ u x' - stripTraceLower η₁ η₂ u x'‖ₑ ^ p /
          ENNReal.ofReal ((η₂ x' - η₁ x') ^ (s * p - 1)) ∂volume ≤
        ENNReal.ofReal C * ∫⁻ x' : E, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
          (fun t ↦ u (WithLp.toLp 2 (x', t))) ∂volume := by
  obtain ⟨C, hC, hbd⟩ := abs_intervalTraceRight_sub_left_rpow_le hp hsp
  refine ⟨C, hC, fun {η₁ η₂} hη {u} hloc hfin ↦ ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hη, hloc, hfin] with x' hx_η hx_loc hx_fin
  have hpos : 0 < (η₂ x' - η₁ x') ^ (s * p - 1) :=
    Real.rpow_pos_of_pos (sub_pos.mpr hx_η) _
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  refine (hbd hx_η hx_loc hx_fin).trans_eq ?_
  rw [ENNReal.ofReal_mul hC.le, mul_comm (ENNReal.ofReal C), mul_assoc, mul_comm (ENNReal.ofReal _)]

/-- Integrated strip lower-boundary Hardy inequality from vertical-slice Gagliardo energy. -/
theorem lintegral_stripDomain_sub_stripTraceLower_div_rpow_le
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {η₁ η₂ : E → ℝ}, (∀ᵐ x' : E ∂volume, η₁ x' < η₂ x') →
      ∀ {u : WithLp 2 (E × ℝ) → ℝ},
      (∀ᵐ x' : E ∂volume, LocallyIntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t)))
        (Set.Ioo (η₁ x') (η₂ x')) volume) →
      (∀ᵐ x' : E ∂volume, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
        (fun t ↦ u (WithLp.toLp 2 (x', t))) ≠ ⊤) →
      ∫⁻ x' : E, ∫⁻ t in Set.Ioo (η₁ x') (η₂ x'),
          ‖u (WithLp.toLp 2 (x', t)) - stripTraceLower η₁ η₂ u x'‖ₑ ^ p /
            ENNReal.ofReal ((t - η₁ x') ^ (s * p)) ∂volume ∂volume ≤
        ENNReal.ofReal C * ∫⁻ x' : E, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
          (fun t ↦ u (WithLp.toLp 2 (x', t))) ∂volume := by
  obtain ⟨C, hC, hbd⟩ := lintegral_Ioo_sub_intervalTraceLeft_div_rpow_le hp hsp
  refine ⟨C, hC, fun {η₁ η₂} hη {u} hloc hfin ↦ ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (by
    filter_upwards [hη, hloc, hfin] with x' hx_η hx_loc hx_fin
    exact hbd hx_η hx_loc hx_fin)

/-- Integrated strip upper-boundary Hardy inequality from vertical-slice Gagliardo energy. -/
theorem lintegral_stripDomain_sub_stripTraceUpper_div_rpow_le
    {p s : ℝ} (hp : 1 ≤ p) (hsp : 1 < s * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {η₁ η₂ : E → ℝ}, (∀ᵐ x' : E ∂volume, η₁ x' < η₂ x') →
      ∀ {u : WithLp 2 (E × ℝ) → ℝ},
      (∀ᵐ x' : E ∂volume, LocallyIntegrableOn (fun t ↦ u (WithLp.toLp 2 (x', t)))
        (Set.Ioo (η₁ x') (η₂ x')) volume) →
      (∀ᵐ x' : E ∂volume, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
        (fun t ↦ u (WithLp.toLp 2 (x', t))) ≠ ⊤) →
      ∫⁻ x' : E, ∫⁻ t in Set.Ioo (η₁ x') (η₂ x'),
          ‖u (WithLp.toLp 2 (x', t)) - stripTraceUpper η₁ η₂ u x'‖ₑ ^ p /
            ENNReal.ofReal ((η₂ x' - t) ^ (s * p)) ∂volume ∂volume ≤
        ENNReal.ofReal C * ∫⁻ x' : E, gagliardoEnergy p s (Set.Ioo (η₁ x') (η₂ x'))
          (fun t ↦ u (WithLp.toLp 2 (x', t))) ∂volume := by
  obtain ⟨C, hC, hbd⟩ := lintegral_Ioo_sub_intervalTraceRight_div_rpow_le hp hsp
  refine ⟨C, hC, fun {η₁ η₂} hη {u} hloc hfin ↦ ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (by
    filter_upwards [hη, hloc, hfin] with x' hx_η hx_loc hx_fin
    exact hbd hx_η hx_loc hx_fin)

end StripMeasure

end StripTrace

end Sobolev
