/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SemmesGreen

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Smooth Mollification and Convergence Helpers for Beltrami Pullback Integrals

This module provides:
1. Elementary uniform/L¹ integral convergence lemmas (`tendstoUniformlyOn_mul_of_bounded`,
   `tendsto_intervalIntegral_of_ev_unif`, `tendsto_setIntegral_mul_of_unif_L1`,
   `continuousOn_symm_intervalIntegral`, `tendsto_avg_vert_integral_of_unif`).
2. `semmesHorizStrip_slice_integrable`: Fubini slice integrability and iterated integrability on
   `semmesHorizStrip A σ η` for `σ ∈ {1, -1}`.
3. `exists_mollified_beltrami_approx`: smooth (`C²`) mollification of a compactly supported
   `k`-Beltrami solution `ρ` on `closedBall 0 (2 * B + 2)`, with simultaneous uniform convergence
   of `u n → ρ`, uniform convergence of `D n → fderiv ℝ ρ` away from `tsupport μ`, and `L¹`
   convergence of `D n → fderiv ℝ ρ` on `closedBall 0 (2 * B + 2)`.
-/

@[expose] public section

open MeasureTheory Measure Filter Topology Set Metric TopologicalSpace
open scoped ENNReal NNReal ComplexOrder Convolution ContDiff

namespace Complex

section UniformIntegralHelpers

/-- Product of two uniformly convergent sequences with bounded limits converges uniformly. -/
theorem tendstoUniformlyOn_mul_of_bounded {α : Type*} {S : Set α}
    {F G : ℕ → α → ℂ} {f g : α → ℂ}
    (hF : TendstoUniformlyOn F f atTop S) (hG : TendstoUniformlyOn G g atTop S)
    {Mf Mg : ℝ} (hMf : ∀ x ∈ S, ‖f x‖ ≤ Mf) (hMg : ∀ x ∈ S, ‖g x‖ ≤ Mg) :
    TendstoUniformlyOn (fun n x ↦ F n x * G n x) (fun x ↦ f x * g x) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  set M₁ : ℝ := max Mf 0 + 1
  set M₂ : ℝ := max Mg 0 + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  have hF1 := hF (min (ε / (2 * M₂)) 1) (lt_min (by positivity) zero_lt_one)
  have hG1 := hG (ε / (2 * (M₁ + 1))) (by positivity)
  filter_upwards [hF1, hG1] with n hnF hnG x hx
  have hdF : ‖f x - F n x‖ < min (ε / (2 * M₂)) 1 := by
    simpa [dist_eq_norm] using hnF x hx
  have hdG : ‖g x - G n x‖ < ε / (2 * (M₁ + 1)) := by
    simpa [dist_eq_norm] using hnG x hx
  have hFn_le : ‖F n x‖ ≤ M₁ + 1 := by
    have htri : ‖F n x‖ ≤ ‖f x‖ + ‖F n x - f x‖ := by
      simpa [add_sub_cancel] using norm_add_le (f x) (F n x - f x)
    have hlt1 : ‖F n x - f x‖ < 1 := by
      rw [norm_sub_rev]; exact hdF.trans_le (min_le_right _ _)
    linarith [hMf x hx, le_max_left Mf 0]
  have hgx_le : ‖g x‖ ≤ M₂ := le_trans (hMg x hx) (by linarith [le_max_left Mg 0])
  have hsplit : f x * g x - F n x * G n x = (f x - F n x) * g x + F n x * (g x - G n x) := by
    ring
  rw [dist_eq_norm, hsplit]
  calc ‖(f x - F n x) * g x + F n x * (g x - G n x)‖
      ≤ ‖f x - F n x‖ * ‖g x‖ + ‖F n x‖ * ‖g x - G n x‖ := by
        simpa [norm_mul] using norm_add_le ((f x - F n x) * g x) (F n x * (g x - G n x))
    _ ≤ (ε / (2 * M₂)) * M₂ + (M₁ + 1) * ‖g x - G n x‖ := by
        gcongr
        · exact (hdF.trans_le (min_le_left _ _)).le
    _ < (ε / (2 * M₂)) * M₂ + (M₁ + 1) * (ε / (2 * (M₁ + 1))) := by
        have hpos : 0 < M₁ + 1 := by positivity
        linarith [mul_lt_mul_of_pos_left hdG hpos]
    _ = ε := by
        have h1 : (M₁ + 1) ≠ 0 := by positivity
        field_simp [hM₂.ne', h1]
        ring

/-- Interval integral convergence for eventually continuous uniformly convergent integrands. -/
theorem tendsto_intervalIntegral_of_ev_unif {a b : ℝ} (hab : a ≤ b)
    {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hFc : ∀ᶠ n : ℕ in atTop, ContinuousOn (F n) (Icc a b)) (hfc : ContinuousOn f (Icc a b))
    (hunif : TendstoUniformlyOn F f atTop (Icc a b)) :
    Tendsto (fun n ↦ ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlen : 0 < b - a + 1 := by linarith
  have hu := Metric.tendstoUniformlyOn_iff.mp hunif (ε / (b - a + 1)) (by positivity)
  filter_upwards [hu, hFc] with n hn hnc
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (hnc.intervalIntegrable_of_Icc hab) (hfc.intervalIntegrable_of_Icc hab)]
  have hbd : ∀ t ∈ uIoc a b, ‖F n t - f t‖ ≤ ε / (b - a + 1) := fun t ht ↦ by
    have htm : t ∈ Icc a b := by
      have h1 := uIoc_subset_uIcc ht
      rwa [uIcc_of_le hab] at h1
    have hlt := hn t htm
    rw [dist_eq_norm, norm_sub_rev] at hlt
    exact hlt.le
  calc ‖∫ t in a..b, (F n t - f t)‖
      ≤ (ε / (b - a + 1)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = (b - a) * (ε / (b - a + 1)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]
    _ < (b - a + 1) * (ε / (b - a + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := by field_simp [hlen.ne']

/-- Convergence of `∫_S gₙ hₙ → ∫_S g h` when `gₙ → g` uniformly and `hₙ → h` in `L¹(S)`. -/
theorem tendsto_setIntegral_mul_of_unif_L1 {S : Set ℂ} (hSm : MeasurableSet S)
    (hS_comp : IsCompact S) {gn : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {hn : ℕ → ℂ → ℂ} {h : ℂ → ℂ}
    (hgc : ContinuousOn g S) (hgnc : ∀ n, ContinuousOn (gn n) S)
    (hhnc : ∀ n, ContinuousOn (hn n) S) (hh_int : IntegrableOn h S volume)
    (hg_unif : TendstoUniformlyOn gn g atTop S)
    (hh_L1 : Tendsto (fun n ↦ ∫⁻ z in S, ‖hn n z - h z‖ₑ ∂volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z in S, gn n z * hn n z ∂volume) atTop
      (𝓝 (∫ z in S, g z * h z ∂volume)) := by
  obtain ⟨Mg, hMg⟩ := hS_comp.exists_bound_of_continuousOn hgc
  set M₁ : ℝ := max Mg 0 + 1
  have hM₁_pos : 0 < M₁ := by positivity
  set Mh : ℝ := ∫ z in S, ‖h z‖ ∂volume
  have hMh_nn : 0 ≤ Mh := setIntegral_nonneg hSm fun _ _ ↦ norm_nonneg _
  have hgh_int : IntegrableOn (fun z ↦ g z * h z) S volume := by
    refine (hh_int.norm.const_mul M₁).mono'
      ((hgc.aestronglyMeasurable hSm).mul hh_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hSm] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hMg z hz).trans (by linarith [le_max_left Mg 0])) (norm_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δg : ℝ := min (ε / (2 * (Mh + 1))) 1
  have hδg_pos : 0 < δg := lt_min (by positivity) zero_lt_one
  set δh : ℝ := ε / (2 * (M₁ + 1))
  have hδh_pos : 0 < δh := by positivity
  have hug := Metric.tendstoUniformlyOn_iff.mp hg_unif δg hδg_pos
  have hul := hh_L1.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδh_pos))
  filter_upwards [hug, hul] with n hgn hhn
  have hgn_bd : ∀ z ∈ S, ‖gn n z‖ ≤ M₁ + 1 := fun z hz ↦ by
    have hd : ‖gn n z - g z‖ < 1 := by
      have h1 := hgn z hz
      rw [dist_eq_norm, norm_sub_rev] at h1
      exact h1.trans_le (min_le_right _ _)
    have htri : ‖gn n z‖ ≤ ‖g z‖ + ‖gn n z - g z‖ := by
      simpa [add_sub_cancel] using norm_add_le (g z) (gn n z - g z)
    linarith [hMg z hz, le_max_left Mg 0]
  have hgn_hn_int : IntegrableOn (fun z ↦ gn n z * hn n z) S volume :=
    ((hgnc n).mul (hhnc n)).integrableOn_compact hS_comp
  have hdiff_h_int : IntegrableOn (fun z ↦ hn n z - h z) S volume :=
    ((hhnc n).integrableOn_compact hS_comp).sub hh_int
  have hL1_lt : ∫ z in S, ‖hn n z - h z‖ ∂volume < δh := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hδh_pos,
      ofReal_integral_norm_eq_lintegral_eNorm hdiff_h_int]
    exact hhn
  have hsub_int : IntegrableOn (fun z ↦ gn n z * hn n z - g z * h z) S volume :=
    hgn_hn_int.sub hgh_int
  have hdom_int : IntegrableOn
      (fun z ↦ (M₁ + 1) * ‖hn n z - h z‖ + (ε / (2 * (Mh + 1))) * ‖h z‖) S volume :=
    (hdiff_h_int.norm.const_mul (M₁ + 1)).add (hh_int.norm.const_mul (ε / (2 * (Mh + 1))))
  rw [dist_eq_norm, ← integral_sub hgn_hn_int hgh_int]
  calc ‖∫ z in S, (gn n z * hn n z - g z * h z) ∂volume‖
      ≤ ∫ z in S, ‖gn n z * hn n z - g z * h z‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ z in S, ((M₁ + 1) * ‖hn n z - h z‖ + (ε / (2 * (Mh + 1))) * ‖h z‖) ∂volume := by
        refine setIntegral_mono_on hsub_int.norm hdom_int hSm fun z hz ↦ ?_
        have hsp : gn n z * hn n z - g z * h z =
            gn n z * (hn n z - h z) + (gn n z - g z) * h z := by ring
        have hdg : ‖gn n z - g z‖ ≤ ε / (2 * (Mh + 1)) := by
          have h1 := hgn z hz
          rw [dist_eq_norm, norm_sub_rev] at h1
          exact (h1.trans_le (min_le_left _ _)).le
        calc ‖gn n z * hn n z - g z * h z‖
            = ‖gn n z * (hn n z - h z) + (gn n z - g z) * h z‖ := by rw [hsp]
          _ ≤ ‖gn n z‖ * ‖hn n z - h z‖ + ‖gn n z - g z‖ * ‖h z‖ := by
              simpa [norm_mul] using norm_add_le (gn n z * (hn n z - h z)) ((gn n z - g z) * h z)
          _ ≤ (M₁ + 1) * ‖hn n z - h z‖ + (ε / (2 * (Mh + 1))) * ‖h z‖ := by
              gcongr
              exact hgn_bd z hz
    _ = (M₁ + 1) * (∫ z in S, ‖hn n z - h z‖ ∂volume) +
          (ε / (2 * (Mh + 1))) * Mh := by
        rw [integral_add (hdiff_h_int.norm.const_mul _) (hh_int.norm.const_mul _),
          integral_const_mul, integral_const_mul]
    _ < (M₁ + 1) * δh + (ε / (2 * (Mh + 1))) * (Mh + 1) := by
        have h1 : (M₁ + 1) * (∫ z in S, ‖hn n z - h z‖ ∂volume) < (M₁ + 1) * δh :=
          mul_lt_mul_of_pos_left hL1_lt (by positivity)
        have h2 : (ε / (2 * (Mh + 1))) * Mh ≤ (ε / (2 * (Mh + 1))) * (Mh + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = ε := by
        have ha : (M₁ + 1) ≠ 0 := by positivity
        have hb : (Mh + 1) ≠ 0 := by positivity
        simp only [δh]
        field_simp [ha, hb]
        ring

/-- Continuity of `ε ↦ ∫ y in (-ε)..ε, f y` on `[0, R]` for `f` continuous on `[-R, R]`. -/
theorem continuousOn_symm_intervalIntegral {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-R) R)) :
    ContinuousOn (fun ε : ℝ ↦ ∫ y in (-ε)..ε, f y) (Icc 0 R) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  rw [Metric.continuousOn_iff]
  intro ε₀ hε₀ δ hδ
  refine ⟨δ / (2 * M'), by positivity, fun ε hε hdist ↦ ?_⟩
  have hsub : ∀ {a b : ℝ}, a ∈ Icc (-R) R → b ∈ Icc (-R) R →
      IntervalIntegrable f volume a b := fun {a b} ha hb ↦
    (hf.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hε0m : -ε₀ ∈ Icc (-R) R := ⟨by linarith [hε₀.2], by linarith [hε₀.1]⟩
  have hε0p : ε₀ ∈ Icc (-R) R := ⟨by linarith [hε₀.1], hε₀.2⟩
  have hεm : -ε ∈ Icc (-R) R := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hεp : ε ∈ Icc (-R) R := ⟨by linarith [hε.1], hε.2⟩
  have hsplit : (∫ y in (-ε)..ε, f y) - (∫ y in (-ε₀)..ε₀, f y) =
      (∫ y in (-ε)..(-ε₀), f y) + (∫ y in ε₀..ε, f y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hsub hεm hε0m) (hsub hε0m hε0p)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hsub hεm hε0p) (hsub hε0p hεp)
    rw [← h2, ← h1]
    ring
  have hbd : ∀ {a b : ℝ}, a ∈ Icc (-R) R → b ∈ Icc (-R) R →
      ‖∫ y in a..b, f y‖ ≤ M' * |b - a| := fun {a b} ha hb ↦ by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hym : y ∈ Icc (-R) R := uIcc_subset_Icc ha hb (uIoc_subset_uIcc hy)
    exact (hM y hym).trans (by linarith [le_max_left M 0])
  rw [dist_eq_norm, hsplit]
  have hd1 : |(-ε₀) - (-ε)| = |ε - ε₀| := by
    rw [show (-ε₀) - (-ε) = ε - ε₀ by ring]
  have hd_lt : |ε - ε₀| < δ / (2 * M') := by simpa [Real.dist_eq] using hdist
  calc ‖(∫ y in (-ε)..(-ε₀), f y) + (∫ y in ε₀..ε, f y)‖
      ≤ ‖∫ y in (-ε)..(-ε₀), f y‖ + ‖∫ y in ε₀..ε, f y‖ := norm_add_le _ _
    _ ≤ M' * |(-ε₀) - (-ε)| + M' * |ε - ε₀| := add_le_add (hbd hεm hε0m) (hbd hε0p hεp)
    _ = 2 * M' * |ε - ε₀| := by rw [hd1]; ring
    _ < 2 * M' * (δ / (2 * M')) := mul_lt_mul_of_pos_left hd_lt (by positivity)
    _ = δ := by field_simp [hM'_pos.ne']

/-- Uniform convergence passes under `∫ ε in Icc η (2*η), ∫ y in (-ε)..ε, ·`. -/
theorem tendsto_avg_vert_integral_of_unif {η : ℝ} (hη : 0 < η)
    {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hFc : ∀ n, ContinuousOn (F n) (Icc (-(2 * η)) (2 * η)))
    (hfc : ContinuousOn f (Icc (-(2 * η)) (2 * η)))
    (hunif : TendstoUniformlyOn F f atTop (Icc (-(2 * η)) (2 * η))) :
    Tendsto (fun n ↦ ∫ ε in Icc η (2 * η), ∫ y in (-ε)..ε, F n y ∂volume) atTop
      (𝓝 (∫ ε in Icc η (2 * η), ∫ y in (-ε)..ε, f y ∂volume)) := by
  have hint_c : ∀ {g : ℝ → ℂ}, ContinuousOn g (Icc (-(2 * η)) (2 * η)) →
      IntegrableOn (fun ε : ℝ ↦ ∫ y in (-ε)..ε, g y) (Icc η (2 * η)) volume := fun hg ↦
    ((continuousOn_symm_intervalIntegral (by positivity) hg).mono
      (Icc_subset_Icc hη.le le_rfl)).integrableOn_compact isCompact_Icc
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hden : 0 < 4 * η ^ 2 + 1 := by positivity
  have hu := Metric.tendstoUniformlyOn_iff.mp hunif (δ / (4 * η ^ 2 + 1)) (by positivity)
  filter_upwards [hu] with n hn
  rw [dist_eq_norm, ← integral_sub (hint_c (hFc n)) (hint_c hfc)]
  have hpt : ∀ ε ∈ Icc η (2 * η),
      ‖(∫ y in (-ε)..ε, F n y) - (∫ y in (-ε)..ε, f y)‖ ≤
        4 * η * (δ / (4 * η ^ 2 + 1)) := fun ε hε ↦ by
    have hsub : Icc (-ε) ε ⊆ Icc (-(2 * η)) (2 * η) :=
      Icc_subset_Icc (by linarith [hε.2]) hε.2
    rw [← intervalIntegral.integral_sub
      (((hFc n).mono hsub).intervalIntegrable_of_Icc (by linarith [hε.1]))
      ((hfc.mono hsub).intervalIntegrable_of_Icc (by linarith [hε.1]))]
    have hbd : ∀ y ∈ uIoc (-ε) ε, ‖F n y - f y‖ ≤ δ / (4 * η ^ 2 + 1) := fun y hy ↦ by
      have hym : y ∈ Icc (-(2 * η)) (2 * η) := by
        have h1 := uIoc_subset_uIcc hy
        rw [uIcc_of_le (by linarith [hε.1])] at h1
        exact hsub h1
      have h1 := hn y hym
      rw [dist_eq_norm, norm_sub_rev] at h1
      exact h1.le
    calc ‖∫ y in (-ε)..ε, (F n y - f y)‖
        ≤ (δ / (4 * η ^ 2 + 1)) * |ε - (-ε)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = 2 * ε * (δ / (4 * η ^ 2 + 1)) := by
          rw [show ε - (-ε) = 2 * ε by ring, abs_of_nonneg (by linarith [hε.1]), mul_comm]
      _ ≤ 4 * η * (δ / (4 * η ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [hε.2]) (by positivity)
  calc ‖∫ ε in Icc η (2 * η), ((∫ y in (-ε)..ε, F n y) - (∫ y in (-ε)..ε, f y)) ∂volume‖
      ≤ ∫ ε in Icc η (2 * η), ‖(∫ y in (-ε)..ε, F n y) - (∫ y in (-ε)..ε, f y)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Icc η (2 * η), (4 * η * (δ / (4 * η ^ 2 + 1))) ∂volume :=
        setIntegral_mono_on ((hint_c (hFc n)).sub (hint_c hfc)).norm
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpt
    _ = 4 * η ^ 2 * (δ / (4 * η ^ 2 + 1)) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
    _ < (4 * η ^ 2 + 1) * (δ / (4 * η ^ 2 + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = δ := by field_simp [hden.ne']

/-- Iterated Fubini and slice integrability on `semmesHorizStrip A σ η` for `σ ∈ {1, -1}`. -/
theorem semmesHorizStrip_slice_integrable {A σ η : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : ℂ → ℂ}
    (hf : IntegrableOn f (semmesHorizStrip A σ η) volume) :
    IntegrableOn (fun ε : ℝ ↦ ∫ x in Icc (-A) A, f ((x : ℂ) + ((σ * ε : ℝ) : ℂ) * I))
      (Icc η (2 * η)) volume ∧
    ∀ᵐ ε : ℝ ∂(volume.restrict (Icc η (2 * η))),
      IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + ((σ * ε : ℝ) : ℂ) * I)) (Icc (-A) A) volume := by
  have hmp : MeasurePreserving measurableEquivRealProd.symm (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]; exact volume_preserving_equiv_real_prod.symm
  have hbox : ∀ {c d : ℝ}, IntegrableOn f (equivRealProdCLM ⁻¹' (Icc (-A) A ×ˢ Icc c d)) volume →
      Integrable (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * I))
        ((volume.restrict (Icc (-A) A)).prod (volume.restrict (Icc c d))) := fun {c d} hI ↦ by
    have hpre : measurableEquivRealProd.symm ⁻¹'
        (equivRealProdCLM ⁻¹' (Icc (-A) A ×ˢ Icc c d)) = Icc (-A) A ×ˢ Icc c d := by
      ext p; simp [measurableEquivRealProd]
    rw [Measure.prod_restrict]
    have h1 := (hmp.integrableOn_comp_preimage
      measurableEquivRealProd.symm.measurableEmbedding).mpr hI
    rw [hpre] at h1
    exact h1.congr_fun (fun p _ ↦ by simp [measurableEquivRealProd, equivRealProdCLM_symm_apply])
      (measurableSet_Icc.prod measurableSet_Icc)
  rcases hσ with rfl | rfl
  · rw [semmesHorizStrip_eq_preimage_pos] at hf
    have hfi := hbox hf
    refine ⟨?_, ?_⟩
    · exact hfi.integral_prod_right.congr (ae_of_all _ fun ε ↦ by simp)
    · filter_upwards [hfi.prod_left_ae] with ε hε
      exact hε.congr (ae_of_all _ fun x ↦ by simp)
  · rw [semmesHorizStrip_eq_preimage_neg] at hf
    have hfi := hbox hf
    have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hneg_sub : (fun x : ℝ ↦ -x) ⁻¹' Icc (-(2 * η)) (-η) = Icc η (2 * η) := by
      ext ε; simp only [mem_preimage, mem_Icc]
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · have h := (hmp_neg.integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
        (by exact hfi.integral_prod_right : IntegrableOn _ (Icc (-(2 * η)) (-η)) volume)
      rw [show (fun x : ℝ ↦ -x) ⁻¹' Icc (-(2 * η)) (-η) = Icc η (2 * η) from hneg_sub] at h
      exact h.congr (ae_of_all _ fun ε ↦ by simp)
    · have h1 : ∀ᵐ y : ℝ ∂volume, y ∈ Icc (-(2 * η)) (-η) →
          IntegrableOn (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (Icc (-A) A) volume :=
        (ae_restrict_iff' measurableSet_Icc).mp hfi.prod_left_ae
      have h2 := hmp_neg.quasiMeasurePreserving.ae h1
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h2] with ε hε hmem
      have hmem' : -ε ∈ Icc (-(2 * η)) (-η) := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      simpa using hε hmem'

end UniformIntegralHelpers

section MollifiedBeltramiApprox

/-- Smooth (`C²`) mollification of a compact Beltrami solution `ρ` on `closedBall 0 (2 * B + 2)`,
with simultaneous uniform convergence of `u n → ρ`, uniform convergence of `D n → fderiv ℝ ρ`
away from `tsupport μ`, and `L¹` convergence of `D n → fderiv ℝ ρ` everywhere on
`closedBall 0 (2 * B + 2)`. -/
theorem exists_mollified_beltrami_approx {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    (hA_μ : ∀ z ∈ tsupport μ, ‖z‖ < A) :
    ∃ (u : ℕ → ℂ → ℂ) (D : ℕ → ℂ → (ℂ →L[ℝ] ℂ)),
      (∀ n, ContDiff ℝ 2 (u n)) ∧
      (∀ n, Continuous (D n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) (2 * B + 2), fderiv ℝ (u n) z = D n z) ∧
      TendstoUniformlyOn u (ρ : ℂ → ℂ) atTop (closedBall (0 : ℂ) (2 * B + 2)) ∧
      TendstoUniformlyOn D (fderiv ℝ (ρ : ℂ → ℂ)) atTop
        {z ∈ closedBall (0 : ℂ) (2 * B + 2) | A ≤ ‖z‖} ∧
      IntegrableOn (fderiv ℝ (ρ : ℂ → ℂ)) (closedBall (0 : ℂ) (2 * B + 2)) volume ∧
      Tendsto (fun n ↦ ∫⁻ z in closedBall (0 : ℂ) (2 * B + 2),
        ‖D n z - fderiv ℝ (ρ : ℂ → ℂ) z‖ₑ ∂volume) atTop (𝓝 0) := by
  have hu : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℂ) (ρ : ℂ → ℂ) (fderiv ℝ (ρ : ℂ → ℂ)) :=
    hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn hρ.isQuasiconformalHomeomorphOn
  have hB_pos : 0 < B := hA.trans hAB
  set S : Set ℂ := closedBall (0 : ℂ) (2 * B + 2)
  set Ω' : Opens ℂ := ⟨ball (0 : ℂ) (2 * B + 4), isOpen_ball⟩
  have hS_comp : IsCompact S := isCompact_closedBall (0 : ℂ) (2 * B + 2)
  have hS_thick : thickening 1 S ⊆ (Ω' : Set ℂ) := fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.mp hz
    rw [mem_closedBall_zero_iff] at hw
    change z ∈ ball (0 : ℂ) (2 * B + 4)
    rw [mem_ball_zero_iff]
    have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
      simpa [add_sub_cancel] using norm_add_le w (z - w)
    rw [dist_eq_norm] at hzw
    linarith
  have hS_sub_Ω' : S ⊆ (Ω' : Set ℂ) := (self_subset_thickening zero_lt_one S).trans hS_thick
  have hK4_comp : IsCompact (closedBall (0 : ℂ) (2 * B + 4)) :=
    isCompact_closedBall (0 : ℂ) (2 * B + 4)
  have huK : IntegrableOn (ρ : ℂ → ℂ) (closedBall (0 : ℂ) (2 * B + 4)) volume :=
    hu.locallyIntegrableOn.integrableOn_compact_subset (subset_univ _) hK4_comp
  have hDuK : IntegrableOn (fderiv ℝ (ρ : ℂ → ℂ)) (closedBall (0 : ℂ) (2 * B + 4)) volume :=
    hu.locallyIntegrableOn_deriv.integrableOn_compact_subset (subset_univ _) hK4_comp
  have hΩ'_sub : (Ω' : Set ℂ) ⊆ closedBall (0 : ℂ) (2 * B + 4) := ball_subset_closedBall
  let φ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (by norm_num : (0 : ℝ) < 1 / 2)
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (by norm_num : (0 : ℝ) < 1 / 2)
  have hball : ∀ (n : ℕ) (z : ℂ), z ∈ S → closedBall z (φ n).rOut ⊆ (Ω' : Set ℂ) :=
    fun n z hz y hy ↦ by
      have hr : (φ n).rOut < 1 := by
        simp only [φ, ContDiffBump.rOut_shrinking]
        have h1 : (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 :=
          div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      exact hS_thick (mem_thickening_iff.mpr ⟨z, hz, (mem_closedBall.mp hy).trans_lt hr⟩)
  let uext : ℂ → ℂ := (Ω' : Set ℂ).indicator (ρ : ℂ → ℂ)
  let Dext : ℂ → (ℂ →L[ℝ] ℂ) := (Ω' : Set ℂ).indicator (fderiv ℝ (ρ : ℂ → ℂ))
  have huext : Integrable uext volume :=
    (huK.mono_set hΩ'_sub).integrable_indicator Ω'.isOpen.measurableSet
  have hDext : Integrable Dext volume :=
    (hDuK.mono_set hΩ'_sub).integrable_indicator Ω'.isOpen.measurableSet
  let u : ℕ → ℂ → ℂ := fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uext
  let D : ℕ → ℂ → (ℂ →L[ℝ] ℂ) :=
    fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dext
  refine ⟨u, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed (n := 2)) huext.locallyIntegrable
  · intro n
    exact (φ n).hasCompactSupport_normed.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).continuous_normed hDext.locallyIntegrable
  · intro n z hz
    have h := (hu.mono (subset_univ _)).hasFDerivAt_indicator_convolution_normed (p := 1) (q := 1)
      (memLp_one_iff_integrable.2 (huK.mono_set hΩ'_sub))
      (memLp_one_iff_integrable.2 (hDuK.mono_set hΩ'_sub))
      le_rfl le_rfl (φ n) z (hball n z hz)
    have h' : HasFDerivAt (u n) (D n z) z := by simpa only [convolution_flip] using h
    exact h'.fderiv
  · have hUC_u : UniformContinuousOn uext (thickening 1 S) := by
      have hρ_uc : UniformContinuousOn (ρ : ℂ → ℂ) (closedBall (0 : ℂ) (2 * B + 4)) :=
        hK4_comp.uniformContinuousOn_of_continuous ρ.continuous.continuousOn
      rw [Metric.uniformContinuousOn_iff] at hρ_uc ⊢
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hρ_uc ε hε
      refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
      have hx' := hS_thick hx
      have hy' := hS_thick hy
      simpa only [uext, indicator_of_mem hx', indicator_of_mem hy'] using
        h x (hΩ'_sub hx') y (hΩ'_sub hy') hxy
    refine (ContDiffBump.tendstoUniformlyOn_normed_convolution hφ zero_lt_one hUC_u
      huext.aestronglyMeasurable).congr_right fun z hz ↦ ?_
    simp only [uext, indicator_of_mem (hS_sub_Ω' hz)]
  · set K_hol : Set ℂ := {z ∈ S | A ≤ ‖z‖}
    have hK_comp : IsCompact K_hol :=
      hS_comp.inter_right (isClosed_le continuous_const continuous_norm)
    set U_hol : Set ℂ := (Ω' : Set ℂ) \ tsupport μ
    have hU_open : IsOpen U_hol := Ω'.isOpen.sdiff (isClosed_tsupport μ)
    have hK_sub_U : K_hol ⊆ U_hol := fun z ⟨hzS, hzA⟩ ↦
      ⟨hS_sub_Ω' hzS, fun hm ↦ not_lt.mpr hzA (hA_μ z hm)⟩
    obtain ⟨δh, hδh_pos, hδh_sub⟩ :=
      hK_comp.exists_cthickening_subset_open hU_open hK_sub_U
    have hD_cont : ContinuousOn (fderiv ℝ (ρ : ℂ → ℂ)) (tsupport μ)ᶜ := by
      have hcd : ContDiffOn ℝ 1 (ρ : ℂ → ℂ) (tsupport μ)ᶜ :=
        (((analyticOnNhd_iff_differentiableOn (isClosed_tsupport μ).isOpen_compl).mpr
          hρ.differentiableOn_compl_tsupport).contDiffOn
            (isClosed_tsupport μ).isOpen_compl.uniqueDiffOn).restrict_scalars ℝ
      exact hcd.continuousOn_fderiv_of_isOpen (isClosed_tsupport μ).isOpen_compl le_rfl
    have hD_uc : UniformContinuousOn Dext (thickening δh K_hol) := by
      have hc_cth : IsCompact (cthickening δh K_hol) := hK_comp.cthickening
      have hcth_sub_compl : cthickening δh K_hol ⊆ (tsupport μ)ᶜ :=
        hδh_sub.trans (Set.sdiff_subset_compl _ _)
      have huc := hc_cth.uniformContinuousOn_of_continuous (hD_cont.mono hcth_sub_compl)
      rw [Metric.uniformContinuousOn_iff] at huc ⊢
      intro ε hε
      obtain ⟨r, hr, h⟩ := huc ε hε
      refine ⟨r, hr, fun x hx y hy hxy ↦ ?_⟩
      have hx_c : x ∈ cthickening δh K_hol := thickening_subset_cthickening δh K_hol hx
      have hy_c : y ∈ cthickening δh K_hol := thickening_subset_cthickening δh K_hol hy
      have hx_Ω' : x ∈ (Ω' : Set ℂ) := (hδh_sub hx_c).1
      have hy_Ω' : y ∈ (Ω' : Set ℂ) := (hδh_sub hy_c).1
      simpa only [Dext, indicator_of_mem hx_Ω', indicator_of_mem hy_Ω'] using h x hx_c y hy_c hxy
    refine (ContDiffBump.tendstoUniformlyOn_normed_convolution hφ hδh_pos hD_uc
      hDext.aestronglyMeasurable).congr_right fun z hz ↦ ?_
    simp only [Dext, indicator_of_mem (hS_sub_Ω' hz.1)]
  · exact hDuK.mono_set (closedBall_subset_closedBall (by linarith))
  · refine (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ
      hDext.locallyIntegrable hS_comp).congr fun n ↦ ?_
    exact setLIntegral_congr_fun measurableSet_closedBall fun z hz ↦ by
      simp only [D, Dext, indicator_of_mem (hS_sub_Ω' hz)]

end MollifiedBeltramiApprox

end Complex
