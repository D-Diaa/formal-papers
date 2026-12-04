/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Poincaré, Order Monotonicity, and Fréchet–Kolmogorov Compactness in `W^{s,p}`

This module extends `PaperLib.Analysis.Sobolev.GagliardoWsp` with the core functional-analytic
tools for the fractional Sobolev spaces `W^{s,p}(Ω)` and `W_0^{s,p}(Ω)` on finite-dimensional
real inner product spaces `E`:

  1. **Fractional Poincaré inequality**
     (`MeasureTheory.exists_integral_rpow_le_diam_rpow_mul_gagliardoEnergy_of_memWspZero` and
     `MeasureTheory.exists_eLpNorm_le_diam_rpow_mul_gagliardoSeminorm_of_memWspZero`) on bounded
     measurable sets `K : Set E` for `1 ≤ p` and `0 < s < 1`.
  2. **Order monotonicity**
     (`MeasureTheory.exists_wspNorm_le_of_le_order` and `MeasureTheory.memWsp_of_le_order`)
     for `1 ≤ p` and `0 < s ≤ s' < 1`, together with the energy-level comparison
     `MeasureTheory.exists_gagliardoEnergy_le_of_le_order`.
  3. **Fractional `L^p` translation modulus and Fréchet–Kolmogorov compactness**
     (`MeasureTheory.exists_lintegral_translate_sub_rpow_le_gagliardoEnergy`,
     `MeasureTheory.totallyBounded_lp_of_gagliardoEnergy_bounded_support`, and
     `MeasureTheory.exists_subseq_tendsto_lp_of_memWspZero_bdd`) for all `1 ≤ p < ∞` and
     `0 < s < 1`.

## Main declarations

* `MeasureTheory.exists_integral_rpow_le_diam_rpow_mul_gagliardoEnergy_of_memWspZero`
* `MeasureTheory.exists_eLpNorm_le_diam_rpow_mul_gagliardoSeminorm_of_memWspZero`
* `MeasureTheory.exists_gagliardoEnergy_le_of_le_order`
* `MeasureTheory.memWsp_of_le_order`
* `MeasureTheory.exists_wspNorm_le_of_le_order`
* `MeasureTheory.exists_lintegral_translate_sub_rpow_le_gagliardoEnergy`
* `MeasureTheory.gagliardoEnergy_le_liminf_of_ae_tendsto`
* `MeasureTheory.totallyBounded_lp_of_gagliardoEnergy_bounded_support`
* `MeasureTheory.exists_subseq_tendsto_lp_of_memWspZero_bdd`
* `MeasureTheory.exists_memWspZero_ball_pos_poincare_and_order`
* `MeasureTheory.not_exists_poincare_univ`
* `MeasureTheory.not_totallyBounded_lp_of_gagliardoEnergy_univ`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

/-- Finiteness of the exterior closed-ball kernel integral
`∫⁻ z in (closedBall 0 1)ᶜ, ‖z‖ₑ ^ (-(n + α))` for `α > 0`. -/
private lemma setLIntegral_compl_closedBall_enorm_rpow_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {α : ℝ} (hα : 0 < α) :
    ∫⁻ z in (closedBall (0 : E) 1)ᶜ,
      ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume < ⊤ := by
  have hint : IntegrableOn (fun z : E ↦ ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + α)))
      (closedBall (0 : E) 1)ᶜ (volume : Measure E) :=
    (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) one_pos).mpr (by linarith)
  have hof : ∫⁻ z in (closedBall (0 : E) 1)ᶜ,
      ENNReal.ofReal (‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + α))) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_congr_ae ?_).trans_lt hof
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
  have hz0 : 0 < ‖z‖ := one_pos.trans (by simpa [mem_closedBall_zero_iff] using hz)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz0]

/-- Triangle-type bound `‖a - b‖ₑ ^ p ≤ 2 ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p)` for `0 ≤ p`. -/
private lemma enorm_sub_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a - b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have h1 : ‖a - b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    eNorm_sub_le.trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
  calc ‖a - b‖ₑ ^ p ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 hp
    _ = (2 : ℝ≥0∞) ^ p * (max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
      rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
      · rw [max_eq_right h]; exact mul_le_mul_right le_add_self _
      · rw [max_eq_left h]; exact mul_le_mul_right le_self_add _

/-- Finiteness of `∫⁻ x in K, ‖u x‖ₑ ^ p` from `MemLp u (ENNReal.ofReal p) (volume.restrict K)`. -/
private lemma lintegral_enorm_rpow_ne_top_of_memLp
    {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : ℝ} (hp : 0 < p) {u : E → ℝ} (hu : MemLp u (ENNReal.ofReal p) μ) :
    ∫⁻ x : E, ‖u x‖ₑ ^ p ∂μ ≠ ⊤ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hv := hu.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at hv
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hv
  exact lt_irrefl ⊤ hv

/-- Extracting `1 ≤ p` from `1 ≤ ENNReal.ofReal p`. -/
private lemma one_le_of_one_le_ofReal {p : ℝ} (hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p) : 1 ≤ p := by
  have hp0 : 0 < p := by
    by_contra hle
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hp
    exact absurd hp (by norm_num)
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hp0.le] at hp

/-- Measurability of `x ↦ ∫⁻ y in K ∩ T x, F (x, y)` via product-indicator lifting. -/
private lemma measurable_setLIntegral_inter_kernel
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    (K : Set E) {S : Set (E × E)} (hS : MeasurableSet S)
    {F : E × E → ℝ≥0∞} (hF : Measurable F) {T : E → Set E} (hT : ∀ x, MeasurableSet (T x))
    (hmem : ∀ x y, y ∈ T x ↔ (x, y) ∈ S) :
    Measurable fun x : E ↦ ∫⁻ y in K ∩ T x, F (x, y) ∂μ := by
  have h_eq : (fun x : E ↦ ∫⁻ y in K ∩ T x, F (x, y) ∂μ) =
      fun x : E ↦ ∫⁻ y in K, S.indicator F (x, y) ∂μ := by
    ext x
    rw [inter_comm K, ← setLIntegral_indicator (hT x)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ T x
    · rw [indicator_of_mem hy, indicator_of_mem ((hmem x y).mp hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt (hmem x y).mpr hy)]
  rw [h_eq]; exact (hF.indicator hS).lintegral_prod_right'

/-! ### Fractional Poincaré inequality on `W_0^{s,p}(K)` -/

section Poincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Finiteness and positivity of `∫⁻ z in (ball 0 1)ᶜ, ‖z‖ₑ ^ (-(n + α))` for `α > 0`. -/
private lemma setLIntegral_compl_ball_enorm_rpow_pos_and_lt_top {α : ℝ} (hα : 0 < α) :
    0 < (∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume) ∧
      (∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume) < ⊤ := by
  have hlt_closed := setLIntegral_compl_closedBall_enorm_rpow_lt_top (E := E) hα
  have h_ann_lt : ∫⁻ z in closedBall (0 : E) 1 \ ball (0 : E) 1,
      ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume < ⊤ := by
    calc ∫⁻ z in closedBall (0 : E) 1 \ ball (0 : E) 1,
            ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume
        ≤ ∫⁻ _ in closedBall (0 : E) 1 \ ball (0 : E) 1, (1 : ℝ≥0∞) ∂volume := by
          refine lintegral_mono_ae ((ae_restrict_mem
            (isClosed_closedBall.measurableSet.diff measurableSet_ball)).mono fun z hz ↦ ?_)
          have hz_ge : 1 ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz.2
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hz_ge),
            ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hz_ge (by linarith))
      _ = (volume : Measure E) (closedBall (0 : E) 1 \ ball (0 : E) 1) := by simp
      _ ≤ (volume : Measure E) (closedBall (0 : E) 1) := measure_mono Set.sdiff_subset
      _ < ⊤ := measure_closedBall_lt_top
  have hlt : ∫⁻ z in (ball (0 : E) 1)ᶜ,
      ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume < ⊤ := by
    have hsplit : (ball (0 : E) 1)ᶜ =
        (closedBall (0 : E) 1)ᶜ ∪ (closedBall (0 : E) 1 \ ball (0 : E) 1) := by
      ext z
      simp only [mem_compl_iff, mem_ball_zero_iff, mem_union, mem_closedBall_zero_iff,
        Set.mem_sdiff, not_lt, not_le]
      exact ⟨fun hz ↦ by rcases lt_or_ge 1 ‖z‖ with h | h <;> tauto,
        fun hz ↦ by rcases hz with h | h <;> linarith⟩
    calc ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume
        ≤ ∫⁻ z in (closedBall (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume +
            ∫⁻ z in closedBall (0 : E) 1 \ ball (0 : E) 1,
              ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume := by
          rw [hsplit]; exact lintegral_union_le _ _ _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hlt_closed, h_ann_lt⟩
  refine ⟨?_, hlt⟩
  have hsub : ball (0 : E) 2 \ closedBall (0 : E) 1 ⊆ (ball (0 : E) 1)ᶜ := fun z hz ↦ by
    simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact (by simpa [mem_closedBall_zero_iff] using hz.2 : 1 < ‖z‖).le
  have hpos_ann : 0 < (volume : Measure E) (ball (0 : E) 2 \ closedBall (0 : E) 1) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have he_norm : ‖(3 / 2 / ‖v‖) • v‖ = 3 / 2 := by simp [norm_smul, norm_ne_zero_iff.mpr hv]
    refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos volume ⟨(3 / 2 / ‖v‖) • v, ?_⟩
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, he_norm, not_le]; norm_num
  have hlow : ENNReal.ofReal ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) + α))) *
      (volume : Measure E) (ball (0 : E) 2 \ closedBall (0 : E) 1) ≤
      ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume := by
    calc ENNReal.ofReal ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) + α))) *
          (volume : Measure E) (ball (0 : E) 2 \ closedBall (0 : E) 1)
        = ∫⁻ _ in ball (0 : E) 2 \ closedBall (0 : E) 1,
            ENNReal.ofReal ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) + α))) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in ball (0 : E) 2 \ closedBall (0 : E) 1,
            ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume := by
          refine lintegral_mono_ae ((ae_restrict_mem
            (measurableSet_ball.diff isClosed_closedBall.measurableSet)).mono fun z hz ↦ ?_)
          have hz_pos : 0 < ‖z‖ := by
            have : 1 < ‖z‖ := by simpa [mem_closedBall_zero_iff] using hz.2
            linarith
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz_pos]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hz_pos
            (mem_ball_zero_iff.mp hz.1).le (by linarith [Module.finrank_pos (R := ℝ) (M := E)]))
      _ ≤ ∫⁻ z in (ball (0 : E) 1)ᶜ,
            ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume := lintegral_mono_set hsub
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos_ann.ne')
    hlow

omit [Nontrivial E] in
/-- Scaling and translation invariance of the exterior kernel integral: for `y : E`, `R > 0`, and
`α > 0`, `∫⁻ x in (ball y R)ᶜ, ‖x - y‖ₑ ^ (-(n + α)) = ENNReal.ofReal (R ^ (-α)) * I`, where
`I = ∫⁻ z in (ball 0 1)ᶜ, ‖z‖ₑ ^ (-(n + α))`. -/
private lemma setLIntegral_compl_ball_enorm_sub_rpow_eq {α R : ℝ} (hR : 0 < R) (y : E) :
    ∫⁻ x in (ball y R)ᶜ, ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume =
      ENNReal.ofReal (R ^ (-α)) *
        ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume := by
  let n : ℕ := Module.finrank ℝ E
  have htrans : ∫⁻ x in (ball y R)ᶜ, ‖x - y‖ₑ ^ (-((n : ℝ) + α)) ∂volume =
      ∫⁻ w in (ball (0 : E) R)ᶜ, ‖w‖ₑ ^ (-((n : ℝ) + α)) ∂volume := by
    rw [← lintegral_indicator measurableSet_ball.compl,
      ← lintegral_indicator measurableSet_ball.compl, ← lintegral_add_right_eq_self _ y]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ (ball (0 : E) R)ᶜ
    · have hwy : w + y ∈ (ball y R)ᶜ := by simpa [mem_ball, dist_eq_norm] using hw
      simp [hw, hwy]
    · have hwy : w + y ∉ (ball y R)ᶜ := by simpa [mem_ball, dist_eq_norm] using hw
      simp [hw, hwy]
  rw [htrans]
  have hdil := (volume : Measure E).lintegral_comp_inv_smul
    (fun z : E ↦ ((ball (0 : E) 1)ᶜ).indicator (fun t ↦ ‖t‖ₑ ^ (-((n : ℝ) + α))) z) hR.ne'
  rw [← lintegral_indicator measurableSet_ball.compl,
    ← lintegral_indicator measurableSet_ball.compl]
  have hind : (fun w : E ↦ ((ball (0 : E) R)ᶜ).indicator (fun t ↦ ‖t‖ₑ ^ (-((n : ℝ) + α))) w) =
      fun w : E ↦ ENNReal.ofReal (R ^ (-((n : ℝ) + α))) *
        ((ball (0 : E) 1)ᶜ).indicator (fun t ↦ ‖t‖ₑ ^ (-((n : ℝ) + α))) (R⁻¹ • w) := by
    funext w
    by_cases hw : w ∈ (ball (0 : E) R)ᶜ
    · have hw1 : R⁻¹ • w ∈ (ball (0 : E) 1)ᶜ := by
        simp only [mem_compl_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hR), not_lt] at hw ⊢
        calc (1 : ℝ) = R⁻¹ * R := (inv_mul_cancel₀ hR.ne').symm
          _ ≤ R⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hR.le)
      rw [indicator_of_mem hw, indicator_of_mem hw1]
      conv_lhs => rw [show w = R • (R⁻¹ • w) by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]]
      rw [eNorm_smul, ENNReal.mul_rpow_of_ne_top (by simp) (by simp), ← ofReal_norm,
        Real.norm_eq_abs, abs_of_pos hR, ENNReal.ofReal_rpow_of_pos hR]
    · have hw1 : R⁻¹ • w ∉ (ball (0 : E) 1)ᶜ := by
        simp only [mem_compl_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hR), not_lt] at hw ⊢
        rw [not_le] at hw ⊢
        exact (mul_lt_mul_of_pos_left hw (inv_pos.mpr hR)).trans_eq (inv_mul_cancel₀ hR.ne')
      simp [hw, hw1]
  rw [hind, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdil, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [abs_of_pos (pow_pos hR n), ← Real.rpow_natCast R n, ← Real.rpow_add hR]
  congr 1; ring

/-- **Fractional Poincaré inequality (energy form).**
For `1 ≤ p` and `0 < s < 1`, there exists `C > 0` depending only on `E`, `s`, and `p` such that
every bounded measurable set `K : Set E` and every `u : E → ℝ` with `MemWspZero p s K u` satisfies
`∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal (C * Metric.diam K ^ (s * p)) *
  gagliardoEnergy p s Set.univ u`. -/
theorem exists_integral_rpow_le_diam_rpow_mul_gagliardoEnergy_of_memWspZero
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (_hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set E}, MeasurableSet K → Bornology.IsBounded K →
      ∀ {u : E → ℝ}, MemWspZero p s K u →
        ∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal (C * Metric.diam K ^ (s * p)) * gagliardoEnergy p s Set.univ u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hI_pos, hI_lt⟩ :=
    setLIntegral_compl_ball_enorm_rpow_pos_and_lt_top (E := E) (mul_pos hs0 hp0)
  let I : ℝ≥0∞ :=
    ∫⁻ z in (ball (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + s * p)) ∂volume
  let C : ℝ := (2 : ℝ) ^ (s * p) / I.toReal
  have hI_real_pos : 0 < I.toReal := ENNReal.toReal_pos hI_pos.ne' hI_lt.ne
  refine ⟨C, div_pos (Real.rpow_pos_of_pos zero_lt_two _) hI_real_pos,
    fun {K} hK_meas hK_bdd {u} hu ↦ ?_⟩
  rcases le_or_gt (Metric.diam K) 0 with hd0 | hd_pos
  · have hd_eq : Metric.diam K = 0 := le_antisymm hd0 diam_nonneg
    have hK_sub : K.Subsingleton := ediam_eq_zero_iff.mp <| by
      rw [Metric.diam] at hd_eq
      exact (ENNReal.toReal_eq_zero_iff _).mp hd_eq |>.resolve_right hK_bdd.ediam_ne_top
    have hK_vol : (volume : Measure E) K = 0 := by
      rcases hK_sub.eq_empty_or_singleton with rfl | ⟨x₀, rfl⟩ <;> simp
    simp [Measure.restrict_eq_zero.mpr hK_vol]
  · let d : ℝ := Metric.diam K
    have hd2_pos : 0 < 2 * d := by positivity
    have hcoeff_eq :
        ENNReal.ofReal ((2 * d) ^ (-(s * p))) * I = (ENNReal.ofReal (C * d ^ (s * p)))⁻¹ := by
      have hI_eq : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI_lt.ne).symm
      rw [hI_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1; rw [Real.rpow_neg hd2_pos.le, Real.mul_rpow zero_le_two hd_pos.le]
      simp only [C, d]; field_simp [hI_real_pos.ne', (Real.rpow_pos_of_pos hd_pos (s * p)).ne']
    have hu_asm : AEStronglyMeasurable u volume := by
      simpa [Measure.restrict_univ] using hu.memWsp_univ.memLp.aestronglyMeasurable
    have hu_meas : AEMeasurable u volume := hu_asm.aemeasurable
    let u' : E → ℝ := hu_meas.mk u
    have hu_eq : u =ᵐ[volume] u' := hu_meas.ae_eq_mk
    have hu'_ae0 : ∀ᵐ x ∂volume.restrict Kᶜ, u' x = 0 := by
      filter_upwards [hu.ae_eq_zero_compl, ae_restrict_of_ae hu_eq] with x hx1 hx2
      exact hx2.symm.trans hx1
    have h_lhs : ∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume = ∫⁻ y in K, ‖u' y‖ₑ ^ p ∂volume :=
      lintegral_congr_ae (ae_restrict_of_ae (hu_eq.mono fun x hx ↦ by dsimp only; rw [hx]))
    rw [h_lhs, gagliardoEnergy_congr_ae (by simpa using hu_eq)]
    have hinner_eq : ∀ y ∈ K, ∫⁻ x in (ball y (2 * d))ᶜ,
          ‖u' y‖ₑ ^ p / ‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume =
        ‖u' y‖ₑ ^ p * (ENNReal.ofReal ((2 * d) ^ (-(s * p))) * I) := fun y _ ↦ by
      rw [← setLIntegral_compl_ball_enorm_sub_rpow_eq (E := E) (α := s * p) hd2_pos y,
        ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne)]
      exact lintegral_congr fun x ↦ by
        rw [div_eq_mul_inv, eNorm_sub_rev y x, ← ENNReal.rpow_neg, mul_comm p s]
    have hdom_y : ∀ y ∈ K, ‖u' y‖ₑ ^ p * (ENNReal.ofReal (C * d ^ (s * p)))⁻¹ ≤
        ∫⁻ x : E, ‖u' y - u' x‖ₑ ^ p / ‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume := by
      intro y hy; rw [← hcoeff_eq, ← hinner_eq y hy]
      have hsub : (ball y (2 * d))ᶜ ⊆ Kᶜ := fun x hx hxK ↦ by
        have hdist : dist x y ≤ d := dist_le_diam_of_mem hK_bdd hxK hy
        have hnot : 2 * d ≤ dist x y := by simpa [mem_compl_iff, mem_ball] using hx
        linarith
      calc ∫⁻ x in (ball y (2 * d))ᶜ,
              ‖u' y‖ₑ ^ p / ‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume
          = ∫⁻ x in (ball y (2 * d))ᶜ,
              ‖u' y - u' x‖ₑ ^ p / ‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hu'_ae0] with x hx
            rw [hx, sub_zero]
        _ ≤ ∫⁻ x : E, ‖u' y - u' x‖ₑ ^ p / ‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume :=
            setLIntegral_le_lintegral _ _
    have hint_le : (ENNReal.ofReal (C * d ^ (s * p)))⁻¹ * ∫⁻ y in K, ‖u' y‖ₑ ^ p ∂volume ≤
        gagliardoEnergy p s Set.univ u' := by
      rw [← lintegral_const_mul _ (hu_meas.measurable_mk.eNorm.pow_const p),
        gagliardoEnergy_def, Measure.restrict_univ]
      calc ∫⁻ y in K, (ENNReal.ofReal (C * d ^ (s * p)))⁻¹ * ‖u' y‖ₑ ^ p ∂volume
          ≤ ∫⁻ y in K, ∫⁻ x : E,
              ‖u' y - u' x‖ₑ ^ p / ‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume :=
            lintegral_mono_ae ((ae_restrict_mem hK_meas).mono fun y hy ↦ by
              rw [mul_comm]; exact hdom_y y hy)
        _ ≤ ∫⁻ y : E, ∫⁻ x : E,
              ‖u' y - u' x‖ₑ ^ p / ‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume :=
            setLIntegral_le_lintegral _ _
    have hcoeff_pos : ENNReal.ofReal (C * d ^ (s * p)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _) hI_real_pos)
        (Real.rpow_pos_of_pos hd_pos _))).ne'
    calc ∫⁻ y in K, ‖u' y‖ₑ ^ p ∂volume
        = ENNReal.ofReal (C * d ^ (s * p)) *
            ((ENNReal.ofReal (C * d ^ (s * p)))⁻¹ * ∫⁻ y in K, ‖u' y‖ₑ ^ p ∂volume) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hcoeff_pos ENNReal.ofReal_ne_top, one_mul]
      _ ≤ ENNReal.ofReal (C * d ^ (s * p)) * gagliardoEnergy p s Set.univ u' :=
          mul_le_mul_right hint_le _

/-- **Fractional Poincaré inequality (`L^p` norm form).**
For `1 ≤ p` and `0 < s < 1`, there exists `C > 0` depending only on `E`, `s`, and `p` such that
every bounded measurable set `K : Set E` and every `u : E → ℝ` with `MemWspZero p s K u` satisfies
`(eLpNorm u (ENNReal.ofReal p) (volume.restrict K)).toReal ≤
  C * Metric.diam K ^ s * gagliardoSeminorm p s Set.univ u`. -/
theorem exists_eLpNorm_le_diam_rpow_mul_gagliardoSeminorm_of_memWspZero
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set E}, MeasurableSet K → Bornology.IsBounded K →
      ∀ {u : E → ℝ}, MemWspZero p s K u →
        (eLpNorm u (ENNReal.ofReal p) (volume.restrict K)).toReal ≤
          C * Metric.diam K ^ s * gagliardoSeminorm p s Set.univ u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_integral_rpow_le_diam_rpow_mul_gagliardoEnergy_of_memWspZero (E := E) hp hs0 hs1
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀_pos _, fun {K} hK_meas hK_bdd {u} hu ↦ ?_⟩
  have hcoeff_nn : 0 ≤ C₀ * Metric.diam K ^ (s * p) :=
    mul_nonneg hC₀_pos.le (Real.rpow_nonneg diam_nonneg _)
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.memWsp_univ.gagliardoEnergy_ne_top)
    (hC₀ hK_meas hK_bdd hu)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff_nn] at hle
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 ENNReal.ofReal_ne_top
      hu.memWsp.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow]
  calc (∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume).toReal ^ (1 / p)
      ≤ (C₀ * Metric.diam K ^ (s * p) * (gagliardoEnergy p s Set.univ u).toReal) ^ (1 / p) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hle (one_div_pos.mpr hp0).le
    _ = C₀ ^ (1 / p) * (Metric.diam K ^ (s * p)) ^ (1 / p) *
          (gagliardoEnergy p s Set.univ u).toReal ^ (1 / p) := by
        rw [Real.mul_rpow hcoeff_nn ENNReal.toReal_nonneg,
          Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg diam_nonneg _)]
    _ = C₀ ^ (1 / p) * Metric.diam K ^ s * gagliardoSeminorm p s Set.univ u := by
        rw [← Real.rpow_mul diam_nonneg, show s * p * (1 / p) = s by field_simp [hp0.ne'],
          gagliardoSeminorm_def]

end Poincare

/-! ### Order monotonicity `W^{s', p}(K) ↪ W^{s, p}(K)` for `s ≤ s'` -/

section OrderMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **Order monotonicity of Gagliardo energy (`s ≤ s'`).**
For `1 ≤ p` and `0 < s ≤ s' < 1`, there exists `C > 0` depending only on `E`, `p`, and `s` such
that every measurable set `K : Set E` and every measurable `u : E → ℝ` satisfy
`gagliardoEnergy p s K u ≤ gagliardoEnergy p s' K u + ENNReal.ofReal C * ∫⁻ x in K, ‖u x‖ₑ ^ p`. -/
theorem exists_gagliardoEnergy_le_of_le_order {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s' : ℝ}, s ≤ s' → s' < 1 →
      ∀ {K : Set E}, MeasurableSet K → ∀ {u : E → ℝ},
        AEMeasurable u (volume.restrict K) →
          gagliardoEnergy p s K u ≤
            gagliardoEnergy p s' K u + ENNReal.ofReal C * ∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsp : 0 < p * s := mul_pos hp0 hs0
  let n : ℕ := Module.finrank ℝ E
  let J : ℝ≥0∞ := ∫⁻ z in (closedBall (0 : E) 1)ᶜ, ‖z‖ₑ ^ (-((n : ℝ) + p * s)) ∂volume
  have hJ_lt : J < ⊤ := setLIntegral_compl_closedBall_enorm_rpow_lt_top hsp
  let C : ℝ := ((2 : ℝ) ^ (p + 1) * J.toReal) + 1
  have hC_pos : 0 < C := by positivity
  have hC_bound : (2 : ℝ≥0∞) ^ p * 2 * J ≤ ENNReal.ofReal C := by
    have hJ_eq : J = ENNReal.ofReal J.toReal := (ENNReal.ofReal_toReal hJ_lt.ne).symm
    have h2p : (2 : ℝ≥0∞) ^ p * 2 = ENNReal.ofReal ((2 : ℝ) ^ (p + 1)) := by
      rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add_one two_ne_zero p]
    rw [h2p, hJ_eq, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨C, hC_pos, fun {s'} hss' _ {K} hK_meas {u} hu_m ↦ ?_⟩
  let u' : E → ℝ := hu_m.mk u
  have hu_eq : u =ᵐ[volume.restrict K] u' := hu_m.ae_eq_mk
  have hu'_m : Measurable u' := hu_m.measurable_mk
  have h_lp : ∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume = ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume :=
    lintegral_congr_ae (hu_eq.mono fun x hx ↦ by dsimp only; rw [hx])
  have h_en' : gagliardoEnergy p s' K u = gagliardoEnergy p s' K u' :=
    gagliardoEnergy_congr_ae hu_eq
  rw [gagliardoEnergy_congr_ae hu_eq, h_en', h_lp]
  have hsplit_y : ∀ x : E,
      ∫⁻ y in K, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ≤
        ∫⁻ y in K ∩ closedBall x 1,
            ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s') ∂volume +
          (2 : ℝ≥0∞) ^ p * ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
            (‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume := fun x ↦ by
    let S₁ : Set E := K ∩ closedBall x 1
    let S₂ : Set E := K ∩ (closedBall x 1)ᶜ
    have hS₂ : MeasurableSet S₂ := hK_meas.inter isClosed_closedBall.measurableSet.compl
    have hK_eq : K = S₁ ∪ S₂ := by
      ext y; simp only [S₁, S₂, mem_inter_iff, mem_union, mem_compl_iff]; tauto
    have h_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hy2.2 hy1.2
    have h_near : ∫⁻ y in S₁, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ≤
        ∫⁻ y in S₁, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s') ∂volume := by
      refine lintegral_mono_ae ((ae_restrict_mem
        (hK_meas.inter isClosed_closedBall.measurableSet)).mono fun y hy ↦ ?_)
      have hxy1 : ‖x - y‖ₑ ≤ 1 := by
        rw [eNorm_sub_rev]
        simpa [mem_closedBall, dist_eq_norm, ← ofReal_norm, ← ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy.2)
      exact ENNReal.div_le_div_left (ENNReal.rpow_le_rpow_of_exponent_ge hxy1 (by nlinarith)) _
    have h_far : ∫⁻ y in S₂, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ≤
        (2 : ℝ≥0∞) ^ p * ∫⁻ y in S₂,
          (‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num))]
      refine lintegral_mono fun y ↦ ?_
      calc ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s)
          ≤ ((2 : ℝ≥0∞) ^ p * (‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p)) / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) :=
            ENNReal.div_le_div_right (enorm_sub_rpow_le hp0.le (u' x) (u' y)) _
        _ = (2 : ℝ≥0∞) ^ p * ((‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) / ‖x - y‖ₑ ^ ((n : ℝ) + p * s)) := by
            rw [mul_div_assoc]
    calc ∫⁻ y in K, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume
        = ∫⁻ y in S₁, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume +
            ∫⁻ y in S₂, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume := by
          rw [hK_eq, lintegral_union hS₂ h_disj]
      _ ≤ _ := add_le_add h_near h_far
  have hnear_int : ∫⁻ x in K, ∫⁻ y in K ∩ closedBall x 1,
      ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s') ∂volume ∂volume ≤
      gagliardoEnergy p s' K u' := by
    rw [gagliardoEnergy_def]; exact lintegral_mono fun x ↦ lintegral_mono_set inter_subset_left
  have hker_eq : ∀ x : E,
      ∫⁻ y in (closedBall x 1)ᶜ, (‖x - y‖ₑ ^ ((n : ℝ) + p * s))⁻¹ ∂volume = J := fun x ↦ by
    dsimp only [J]
    rw [← lintegral_indicator isClosed_closedBall.measurableSet.compl,
      ← lintegral_indicator isClosed_closedBall.measurableSet.compl,
      ← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ (closedBall (0 : E) 1)ᶜ
    · have hxz : x + z ∈ (closedBall x 1)ᶜ := by
        simpa [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hz
      rw [indicator_of_mem hxz, indicator_of_mem hz]
      simp only [sub_add_cancel_left, eNorm_neg]; rw [ENNReal.rpow_neg]
    · have hxz : x + z ∉ (closedBall x 1)ᶜ := by
        simpa [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hz
      simp [hz, hxz]
  have hfar_x : ∀ x : E,
      ∫⁻ y in K ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ≤
        J * ‖u' x‖ₑ ^ p := fun x ↦ by
    calc ∫⁻ y in K ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume
        ≤ ∫⁻ y in (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume :=
          lintegral_mono_set inter_subset_right
      _ = ‖u' x‖ₑ ^ p * ∫⁻ y in (closedBall x 1)ᶜ, (‖x - y‖ₑ ^ ((n : ℝ) + p * s))⁻¹ ∂volume := by
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne)]
          exact lintegral_congr fun _ ↦ div_eq_mul_inv _ _
      _ = J * ‖u' x‖ₑ ^ p := by rw [hker_eq x, mul_comm]
  have hfar_y : ∫⁻ x in K, ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
        ‖u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume ≤
      J * ∫⁻ y in K, ‖u' y‖ₑ ^ p ∂volume := by
    have hswap : ∫⁻ x in K, ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
          ‖u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume =
        ∫⁻ y in K, ∫⁻ x in K ∩ (closedBall y 1)ᶜ,
          ‖u' y‖ₑ ^ p / ‖y - x‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume := by
      have hm : Measurable fun z : E × E ↦ ((closedBall z.1 1)ᶜ).indicator
          (fun y ↦ ‖u' y‖ₑ ^ p / ‖z.1 - y‖ₑ ^ ((n : ℝ) + p * s)) z.2 := by
        have h_eq : (fun z : E × E ↦ ((closedBall z.1 1)ᶜ).indicator
              (fun y ↦ ‖u' y‖ₑ ^ p / ‖z.1 - y‖ₑ ^ ((n : ℝ) + p * s)) z.2) =
            {z : E × E | (1 : ℝ) < ‖z.1 - z.2‖}.indicator
              (fun z : E × E ↦ ‖u' z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((n : ℝ) + p * s)) := by
          ext ⟨x, y⟩
          by_cases hxy : (1 : ℝ) < ‖x - y‖ <;>
            simp [mem_closedBall, dist_eq_norm, norm_sub_rev, hxy]
        rw [h_eq]
        exact Measurable.indicator (((hu'_m.comp measurable_snd).eNorm.pow_const p).div
          ((measurable_fst.sub measurable_snd).eNorm.pow_const _))
          (measurableSet_lt measurable_const
            (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)))
      have h1 : ∀ x : E, ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
            ‖u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume =
          ∫⁻ y in K, ((closedBall x 1)ᶜ).indicator
            (fun y ↦ ‖u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s)) y ∂volume :=
        fun x ↦ by rw [inter_comm K, setLIntegral_indicator isClosed_closedBall.measurableSet.compl]
      have h2 : ∀ y : E, ∫⁻ x in K ∩ (closedBall y 1)ᶜ,
            ‖u' y‖ₑ ^ p / ‖y - x‖ₑ ^ ((n : ℝ) + p * s) ∂volume =
          ∫⁻ x in K, ((closedBall y 1)ᶜ).indicator
            (fun x ↦ ‖u' y‖ₑ ^ p / ‖y - x‖ₑ ^ ((n : ℝ) + p * s)) x ∂volume :=
        fun y ↦ by rw [inter_comm K, setLIntegral_indicator isClosed_closedBall.measurableSet.compl]
      simp_rw [h1, h2]; rw [lintegral_lintegral_swap hm.aemeasurable]
      refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
      by_cases hyx : y ∈ (closedBall x 1)ᶜ
      · have hxy : x ∈ (closedBall y 1)ᶜ := by simpa [mem_closedBall, dist_comm] using hyx
        rw [indicator_of_mem hyx, indicator_of_mem hxy, eNorm_sub_rev]
      · have hxy : x ∉ (closedBall y 1)ᶜ := by simpa [mem_closedBall, dist_comm] using hyx
        rw [indicator_of_notMem hyx, indicator_of_notMem hxy]
    rw [hswap, ← lintegral_const_mul _ (hu'_m.eNorm.pow_const p)]
    exact lintegral_mono fun y ↦ hfar_x y
  have hm1 : Measurable fun x : E ↦
      ∫⁻ y in K ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume :=
    measurable_setLIntegral_inter_kernel volume K
      (measurableSet_lt (measurable_const : Measurable fun _ : E × E ↦ (1 : ℝ))
        (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)))
      (((hu'_m.comp measurable_fst).eNorm.pow_const p).div
        ((measurable_fst.sub measurable_snd).eNorm.pow_const _))
      (fun _ ↦ isClosed_closedBall.measurableSet.compl)
      (fun x y ↦ by simp [mem_closedBall, dist_eq_norm, norm_sub_rev])
  have hfar_int : (2 : ℝ≥0∞) ^ p * ∫⁻ x in K, ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
        (‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume ≤
      ENNReal.ofReal C * ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume := by
    have hsplit_xy : ∀ x : E, ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
          (‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume =
        (∫⁻ y in K ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume) +
          ∫⁻ y in K ∩ (closedBall x 1)ᶜ, ‖u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume :=
      fun x ↦ by
        rw [← lintegral_add_left (by fun_prop)]
        exact lintegral_congr fun _ ↦ ENNReal.add_div
    simp_rw [hsplit_xy]; rw [lintegral_add_left hm1]
    have hsum_le : (∫⁻ x in K, ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
            ‖u' x‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume) +
          (∫⁻ x in K, ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
            ‖u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume) ≤
        2 * J * ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume := by
      calc _ ≤ J * ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume + J * ∫⁻ y in K, ‖u' y‖ₑ ^ p ∂volume :=
            add_le_add (by
              rw [← lintegral_const_mul _ (hu'_m.eNorm.pow_const p)]
              exact lintegral_mono fun x ↦ hfar_x x) hfar_y
        _ = 2 * J * ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume := by ring
    calc (2 : ℝ≥0∞) ^ p * _ ≤ (2 : ℝ≥0∞) ^ p * (2 * J * ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume) :=
          mul_le_mul_right hsum_le _
      _ = ((2 : ℝ≥0∞) ^ p * 2 * J) * ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume := by ring
      _ ≤ ENNReal.ofReal C * ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume := mul_le_mul_left hC_bound _
  have hm_near : Measurable fun x : E ↦
      ∫⁻ y in K ∩ closedBall x 1, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s') ∂volume :=
    measurable_setLIntegral_inter_kernel volume K
      (measurableSet_le (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd))
        (measurable_const : Measurable fun _ : E × E ↦ (1 : ℝ)))
      ((((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm.pow_const p).div
        ((measurable_fst.sub measurable_snd).eNorm.pow_const _))
      (fun _ ↦ isClosed_closedBall.measurableSet)
      (fun x y ↦ by simp [mem_closedBall, dist_eq_norm, norm_sub_rev])
  rw [gagliardoEnergy_def]
  calc ∫⁻ x in K, ∫⁻ y in K, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume
      ≤ ∫⁻ x in K, ((∫⁻ y in K ∩ closedBall x 1,
            ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s') ∂volume) +
          (2 : ℝ≥0∞) ^ p * ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
            (‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume) ∂volume :=
        lintegral_mono hsplit_y
    _ = (∫⁻ x in K, ∫⁻ y in K ∩ closedBall x 1,
            ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s') ∂volume ∂volume) +
          (2 : ℝ≥0∞) ^ p * ∫⁻ x in K, ∫⁻ y in K ∩ (closedBall x 1)ᶜ,
            (‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume ∂volume := by
        rw [lintegral_add_left hm_near,
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num))]
    _ ≤ gagliardoEnergy p s' K u' + ENNReal.ofReal C * ∫⁻ x in K, ‖u' x‖ₑ ^ p ∂volume :=
        add_le_add hnear_int hfar_int

/-- **Order monotonicity of `W^{s,p}(K)` membership.**
For `1 ≤ p` and `0 < s ≤ s' < 1`, if `u ∈ W^{s', p}(K)` on a measurable set `K : Set E`, then
`u ∈ W^{s, p}(K)`. -/
theorem memWsp_of_le_order {p s s' : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hss' : s ≤ s') (hs'1 : s' < 1)
    {K : Set E} (hK_meas : MeasurableSet K) {u : E → ℝ} (hu : MemWsp p s' K u) :
    MemWsp p s K u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, _, hC⟩ := exists_gagliardoEnergy_le_of_le_order (E := E) hp hs0
  have hfin_lp := lintegral_enorm_rpow_ne_top_of_memLp hp0 hu.memLp
  refine (memWsp_iff _ _ _ _).mpr ⟨hu.memLp, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hu.gagliardoEnergy_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_lp⟩)
    (hC hss' hs'1 hK_meas hu.memLp.aestronglyMeasurable.aemeasurable)⟩

/-- **Order monotonicity of the `W^{s,p}(K)` norm (`s ≤ s'`).**
For `1 ≤ p` and `0 < s ≤ s' < 1`, there exists `C > 0` depending only on `E`, `p`, and `s` such
that every measurable set `K : Set E` and every `u ∈ W^{s', p}(K)` satisfy
`wspNorm p s K u ≤ C * wspNorm p s' K u`. -/
theorem exists_wspNorm_le_of_le_order {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s' : ℝ}, s ≤ s' → s' < 1 →
      ∀ {K : Set E}, MeasurableSet K → ∀ {u : E → ℝ}, MemWsp p s' K u →
        wspNorm p s K u ≤ C * wspNorm p s' K u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_gagliardoEnergy_le_of_le_order (E := E) hp hs0
  refine ⟨(1 + C₀) ^ (1 / p), Real.rpow_pos_of_pos (by positivity) _,
    fun {s'} hss' hs'1 {K} hK_meas {u} hu ↦ ?_⟩
  have hfin_lp := lintegral_enorm_rpow_ne_top_of_memLp hp0 hu.memLp
  have henergy : (∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s K u ≤
      ENNReal.ofReal (1 + C₀) * ((∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s' K u) := by
    have hle := hC₀ hss' hs'1 hK_meas hu.memLp.aestronglyMeasurable.aemeasurable
    calc (∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s K u
        ≤ (∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) +
            (gagliardoEnergy p s' K u + ENNReal.ofReal C₀ * ∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) :=
          add_le_add le_rfl hle
      _ = ENNReal.ofReal (1 + C₀) * (∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s' K u := by
          rw [ENNReal.ofReal_add zero_le_one hC₀_pos.le, ENNReal.ofReal_one]; ring
      _ ≤ ENNReal.ofReal (1 + C₀) * (∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) +
            ENNReal.ofReal (1 + C₀) * gagliardoEnergy p s' K u :=
          add_le_add le_rfl (le_mul_of_one_le_left zero_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)))
      _ = ENNReal.ofReal (1 + C₀) *
            ((∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s' K u) := by ring
  have hfin_rhs : ENNReal.ofReal (1 + C₀) *
      ((∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s' K u) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hfin_lp, hu.gagliardoEnergy_ne_top⟩)
  rw [wspNorm_def, wspNorm_def]
  calc ((∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s K u).toReal ^ (1 / p)
      ≤ (ENNReal.ofReal (1 + C₀) *
            ((∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s' K u)).toReal ^ (1 / p) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin_rhs henergy)
          (one_div_pos.mpr hp0).le
    _ = (1 + C₀) ^ (1 / p) *
          ((∫⁻ x in K, ‖u x‖ₑ ^ p ∂volume) + gagliardoEnergy p s' K u).toReal ^ (1 / p) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]

end OrderMonotonicity

/-! ### Fractional `L^p` translation modulus and Fréchet–Kolmogorov compactness -/

section FractionalCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Measure-preserving shear equivalence `(x, z) ↦ (x, x + z)` on `E × E`. -/
private lemma shear_measurePreserving_volume :
    let e1 : E × E ≃ᵐ E × E :=
      { toFun := fun w ↦ (w.1, w.1 + w.2), invFun := fun w ↦ (w.1, w.2 - w.1),
        left_inv := fun ⟨x, z⟩ ↦ by simp, right_inv := fun ⟨x, y⟩ ↦ by simp,
        measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd),
        measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
    MeasurePreserving e1 ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) := by
  intro e1
  refine ⟨e1.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply e1.measurable (hs.prod ht), Measure.prod_apply (e1.measurable (hs.prod ht))]
  have hsec : ∀ x : E, (volume : Measure E) (Prod.mk x ⁻¹' (e1 ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ ↦ (volume : Measure E) t) x := fun x ↦ by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' (e1 ⁻¹' (s ×ˢ t)) = (x + ·) ⁻¹' t by
        ext z; simp [e1, hx], measure_preimage_add volume x t]
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' (e1 ⁻¹' (s ×ˢ t)) = ∅ by
        ext z; simp [e1, hx], measure_empty]
  simp_rw [hsec, lintegral_indicator hs, setLIntegral_const, mul_comm]

/-- **Fractional `L^p` translation-modulus estimate** for `1 ≤ p < ∞` and `0 < s < 1`:
there exists `C > 0` depending only on `E`, `p`, and `s` such that every a.e. measurable
`u : E → ℝ` and translation vector `h : E` satisfy
`∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal C * ‖h‖ₑ ^ (p * s) *
  gagliardoEnergy p s Set.univ u`. -/
theorem exists_lintegral_translate_sub_rpow_le_gagliardoEnergy
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (_hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, AEMeasurable u volume → ∀ h : E,
      ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal C * ‖h‖ₑ ^ (p * s) * gagliardoEnergy p s Set.univ u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let n : ℕ := Module.finrank ℝ E
  let ω : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (measure_ball_pos (volume : Measure E) 0 one_pos).ne' measure_ball_lt_top.ne
  let C : ℝ := 2 ^ (p + 1) * 3 ^ ((n : ℝ) + p * s) / ((2 : ℝ) ^ n * ω)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {u} hu_m h ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · simp [ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (mul_pos hp0 hs0)]
  have hh0 : 0 < ‖h‖ := norm_pos_iff.mpr hh
  let u' : E → ℝ := hu_m.mk u
  have hu_eq : u =ᵐ[volume] u' := hu_m.ae_eq_mk
  have hu'_m : Measurable u' := hu_m.measurable_mk
  have h_lhs : ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume =
      ∫⁻ x : E, ‖u' (x + h) - u' x‖ₑ ^ p ∂volume := by
    have hshift : (fun x : E ↦ u (x + h)) =ᵐ[volume] fun x : E ↦ u' (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hu_eq
    exact lintegral_congr_ae (by filter_upwards [hu_eq, hshift] with x h1 h2; rw [h1, h2])
  rw [h_lhs, gagliardoEnergy_congr_ae (by simpa using hu_eq)]
  let B : Set E := ball (0 : E) (2 * ‖h‖)
  have hB_pos : 0 < (volume : Measure E) B := measure_ball_pos volume 0 (by positivity)
  have hB_ne_top : (volume : Measure E) B ≠ ⊤ := measure_ball_lt_top.ne
  have hB_eq : (volume : Measure E) B = ENNReal.ofReal ((2 : ℝ) ^ n * ‖h‖ ^ n * ω) := by
    change (volume : Measure E) (ball (0 : E) (2 * ‖h‖)) = _
    rw [(volume : Measure E).addHaar_ball_of_pos (0 : E) (by positivity : 0 < 2 * ‖h‖),
      show (volume : Measure E) (ball (0 : E) 1) = ENNReal.ofReal ω from
        (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm,
      ← ENNReal.ofReal_mul (by positivity), mul_pow]
  let Φ : E × E → ℝ≥0∞ := fun w ↦ ‖u' w.1 - u' w.2‖ₑ ^ p / ‖w.1 - w.2‖ₑ ^ ((n : ℝ) + p * s)
  let e1 : E × E ≃ᵐ E × E :=
    { toFun := fun w ↦ (w.1, w.1 + w.2), invFun := fun w ↦ (w.1, w.2 - w.1),
      left_inv := fun ⟨x, z⟩ ↦ by simp, right_inv := fun ⟨x, y⟩ ↦ by simp,
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd),
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  have hmp1 : MeasurePreserving e1 ((volume : Measure E).prod volume)
      ((volume : Measure E).prod volume) := shear_measurePreserving_volume
  let e2 : E × E ≃ᵐ E × E :=
    e1.trans ((MeasurableEquiv.addRight h).prodCongr (MeasurableEquiv.refl E))
  have hmp2 : MeasurePreserving e2 ((volume : Measure E).prod volume)
      ((volume : Measure E).prod volume) :=
    ((measurePreserving_add_right (volume : Measure E) h).prod (MeasurePreserving.id volume)).comp
      hmp1
  have hΦ_m : Measurable Φ :=
    ((((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hI_eq : ∫⁻ w : E × E, Φ w ∂((volume : Measure E).prod volume) =
      gagliardoEnergy p s Set.univ u' := by
    rw [gagliardoEnergy_def, Measure.restrict_univ, lintegral_prod _ hΦ_m.aemeasurable]
  have h1_eq : ∫⁻ w : E × E, Φ (e1 w) ∂((volume : Measure E).prod volume) =
      gagliardoEnergy p s Set.univ u' :=
    (hmp1.lintegral_comp_emb e1.measurableEmbedding Φ).trans hI_eq
  have h2_eq : ∫⁻ w : E × E, Φ (e2 w) ∂((volume : Measure E).prod volume) =
      gagliardoEnergy p s Set.univ u' :=
    (hmp2.lintegral_comp_emb e2.measurableEmbedding Φ).trans hI_eq
  let R : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * (3 * ‖h‖ₑ) ^ ((n : ℝ) + p * s)
  have hR_ne_top : R ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (by norm_num) eNorm_lt_top.ne))
  have hpt : ∀ w : E × E, w.2 ∈ B →
      ‖u' (w.1 + h) - u' w.1‖ₑ ^ p ≤ R * (Φ (e2 w) + Φ (e1 w)) := by
    rintro ⟨x, z⟩ hzB; rw [mem_ball_zero_iff] at hzB
    have hz_le : ‖z‖ₑ ≤ 2 * ‖h‖ₑ := by
      simp only [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal hzB.le
    have hnorm1 : ‖x - (x + z)‖ₑ ≤ 3 * ‖h‖ₑ := by
      rw [sub_add_cancel_left, eNorm_neg]; exact hz_le.trans (mul_le_mul_left (by norm_num) _)
    have hnorm2 : ‖(x + h) - (x + z)‖ₑ ≤ 3 * ‖h‖ₑ := by
      rw [add_sub_add_left_eq_sub]
      exact eNorm_sub_le.trans ((add_le_add le_rfl hz_le).trans_eq (by ring))
    have hscale : ∀ (a : ℝ) (w : E), ‖w‖ₑ ≤ 3 * ‖h‖ₑ → (w = 0 → a = 0) →
        ‖a‖ₑ ^ p ≤ (3 * ‖h‖ₑ) ^ ((n : ℝ) + p * s) * (‖a‖ₑ ^ p / ‖w‖ₑ ^ ((n : ℝ) + p * s)) :=
      fun a w hw_le hw0 ↦ by
        rcases eq_or_ne w 0 with rfl | hne
        · simp [hw0 rfl, ENNReal.zero_rpow_of_pos hp0]
        have hne0 : ‖w‖ₑ ^ ((n : ℝ) + p * s) ≠ 0 :=
          (ENNReal.rpow_pos (eNorm_pos.mpr hne) eNorm_lt_top.ne).ne'
        have hnetop : ‖w‖ₑ ^ ((n : ℝ) + p * s) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_lt_top.ne
        calc ‖a‖ₑ ^ p = ‖w‖ₑ ^ ((n : ℝ) + p * s) * (‖a‖ₑ ^ p / ‖w‖ₑ ^ ((n : ℝ) + p * s)) :=
              (ENNReal.mul_div_cancel hne0 hnetop).symm
          _ ≤ (3 * ‖h‖ₑ) ^ ((n : ℝ) + p * s) * (‖a‖ₑ ^ p / ‖w‖ₑ ^ ((n : ℝ) + p * s)) :=
              mul_le_mul_left (ENNReal.rpow_le_rpow hw_le (by positivity)) _
    have h1 : ‖u' x - u' (x + z)‖ₑ ^ p ≤ (3 * ‖h‖ₑ) ^ ((n : ℝ) + p * s) * Φ (e1 (x, z)) := by
      simpa only [Φ, e1, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] using
        hscale (u' x - u' (x + z)) (x - (x + z)) hnorm1 (fun hw ↦ by
          have hzx : z = 0 := by rw [sub_add_cancel_left, neg_eq_zero] at hw; exact hw
          simp [hzx])
    have h2 : ‖u' (x + h) - u' (x + z)‖ₑ ^ p ≤
        (3 * ‖h‖ₑ) ^ ((n : ℝ) + p * s) * Φ (e2 (x, z)) := by
      have he2 : e2 (x, z) = (x + h, x + z) := rfl
      rw [he2]; exact hscale (u' (x + h) - u' (x + z)) ((x + h) - (x + z)) hnorm2 (fun hw ↦ by
        rw [sub_eq_zero] at hw; simp only [add_left_cancel hw, sub_self])
    have htri : ‖u' (x + h) - u' x‖ₑ ^ p ≤
        (2 : ℝ≥0∞) ^ p * (‖u' (x + h) - u' (x + z)‖ₑ ^ p + ‖u' x - u' (x + z)‖ₑ ^ p) := by
      rw [show u' (x + h) - u' x = (u' (x + h) - u' (x + z)) - (u' x - u' (x + z)) by ring]
      exact enorm_sub_rpow_le hp0.le _ _
    calc ‖u' (x + h) - u' x‖ₑ ^ p
        ≤ (2 : ℝ≥0∞) ^ p * (‖u' (x + h) - u' (x + z)‖ₑ ^ p + ‖u' x - u' (x + z)‖ₑ ^ p) := htri
      _ ≤ (2 : ℝ≥0∞) ^ p * ((3 * ‖h‖ₑ) ^ ((n : ℝ) + p * s) * Φ (e2 (x, z)) +
            (3 * ‖h‖ₑ) ^ ((n : ℝ) + p * s) * Φ (e1 (x, z))) := mul_le_mul_right (add_le_add h2 h1) _
      _ = R * (Φ (e2 (x, z)) + Φ (e1 (x, z))) := by simp only [R]; ring
  have hprod_le : (volume : Measure E) B * ∫⁻ x : E, ‖u' (x + h) - u' x‖ₑ ^ p ∂volume ≤
      R * (2 * gagliardoEnergy p s Set.univ u') := by
    have hm_lhs : Measurable fun x : E ↦ ‖u' (x + h) - u' x‖ₑ ^ p :=
      (((hu'_m.comp (measurable_id.add measurable_const)).sub hu'_m).eNorm).pow_const p
    have hm_prod_lhs : Measurable fun w : E × E ↦ ‖u' (w.1 + h) - u' w.1‖ₑ ^ p :=
      hm_lhs.comp measurable_fst
    calc (volume : Measure E) B * ∫⁻ x : E, ‖u' (x + h) - u' x‖ₑ ^ p ∂volume
        = ∫⁻ w : E × E, ‖u' (w.1 + h) - u' w.1‖ₑ ^ p ∂((volume : Measure E).prod
            (volume.restrict B)) := by
          rw [lintegral_prod _ hm_prod_lhs.aemeasurable]; simp_rw [lintegral_const,
            Measure.restrict_apply_univ]; rw [lintegral_mul_const _ hm_lhs, mul_comm]
      _ ≤ ∫⁻ w : E × E, R * (Φ (e2 w) + Φ (e1 w)) ∂((volume : Measure E).prod
            (volume.restrict B)) := lintegral_mono_ae (((Measure.ae_prod_iff_ae_ae
          (measurableSet_ball.preimage measurable_snd)).mpr
            (ae_of_all _ fun _ ↦ ae_restrict_mem measurableSet_ball)).mono fun w hw ↦ hpt w hw)
      _ ≤ ∫⁻ w : E × E, R * (Φ (e2 w) + Φ (e1 w)) ∂((volume : Measure E).prod volume) :=
          lintegral_mono' (Measure.prod_mono le_rfl Measure.restrict_le_self) le_rfl
      _ = R * (2 * gagliardoEnergy p s Set.univ u') := by
          rw [lintegral_const_mul' _ _ hR_ne_top,
            lintegral_add_left (show Measurable fun w ↦ Φ (e2 w) from hΦ_m.comp e2.measurable),
            h2_eq, h1_eq, two_mul]
  have hcoeff_eq : R * 2 = ENNReal.ofReal C * ‖h‖ₑ ^ (p * s) * (volume : Measure E) B := by
    rw [hB_eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh0,
      ← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    have hR_real : R * 2 = ENNReal.ofReal (2 ^ (p + 1) * (3 * ‖h‖) ^ ((n : ℝ) + p * s)) := by
      simp only [R, ← ofReal_norm]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_pos zero_lt_two,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 3 * ‖h‖),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Real.rpow_add_one two_ne_zero p]; ring
    rw [hR_real]; congr 1
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hh0.le, Real.rpow_add hh0, Real.rpow_natCast]
    simp only [C]; field_simp [hω_pos.ne', hh0.ne']
  calc ∫⁻ x : E, ‖u' (x + h) - u' x‖ₑ ^ p ∂volume
      = ((volume : Measure E) B)⁻¹ *
          ((volume : Measure E) B * ∫⁻ x : E, ‖u' (x + h) - u' x‖ₑ ^ p ∂volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hB_pos.ne' hB_ne_top, one_mul]
    _ ≤ ((volume : Measure E) B)⁻¹ * (R * (2 * gagliardoEnergy p s Set.univ u')) :=
        mul_le_mul_right hprod_le _
    _ = ((volume : Measure E) B)⁻¹ *
          ((ENNReal.ofReal C * ‖h‖ₑ ^ (p * s) * (volume : Measure E) B) *
            gagliardoEnergy p s Set.univ u') := by rw [← mul_assoc R 2, hcoeff_eq]
    _ = ENNReal.ofReal C * ‖h‖ₑ ^ (p * s) * gagliardoEnergy p s Set.univ u' := by
        rw [show ((volume : Measure E) B)⁻¹ *
              ((ENNReal.ofReal C * ‖h‖ₑ ^ (p * s) * (volume : Measure E) B) *
                gagliardoEnergy p s Set.univ u') =
            (((volume : Measure E) B)⁻¹ * (volume : Measure E) B) *
              (ENNReal.ofReal C * ‖h‖ₑ ^ (p * s) * gagliardoEnergy p s Set.univ u') by ring,
          ENNReal.inv_mul_cancel hB_pos.ne' hB_ne_top, one_mul]

/-- Double-lintegral Fatou lemma obtained by applying `lintegral_liminf_le` twice. -/
private lemma lintegral_lintegral_le_liminf_of_ae_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {F : ℕ → α → α → ℝ≥0∞} {G : α → α → ℝ≥0∞}
    (hFm : ∀ k, Measurable (Function.uncurry (F k)))
    (hae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Tendsto (fun k ↦ F k x y) atTop (𝓝 (G x y))) :
    ∫⁻ x : α, ∫⁻ y : α, G x y ∂μ ∂μ ≤ liminf (fun k ↦ ∫⁻ x : α, ∫⁻ y : α, F k x y ∂μ ∂μ) atTop := by
  have hinner : ∀ᵐ x ∂μ, ∫⁻ y : α, G x y ∂μ ≤ liminf (fun k ↦ ∫⁻ y : α, F k x y ∂μ) atTop := by
    filter_upwards [hae] with x hx
    rw [lintegral_congr_ae (hx.mono fun y hy ↦ hy.liminf_eq.symm)]
    exact lintegral_liminf_le fun k ↦ (hFm k).comp measurable_prodMk_left
  calc ∫⁻ x : α, ∫⁻ y : α, G x y ∂μ ∂μ
      ≤ ∫⁻ x : α, liminf (fun k ↦ ∫⁻ y : α, F k x y ∂μ) atTop ∂μ := lintegral_mono_ae hinner
    _ ≤ liminf (fun k ↦ ∫⁻ x : α, ∫⁻ y : α, F k x y ∂μ ∂μ) atTop :=
        lintegral_liminf_le fun k ↦ (hFm k).lintegral_prod_right'

/-- **Fatou lower semicontinuity of Gagliardo energy under a.e. pointwise convergence.**
For any `0 ≤ p`, `s : ℝ`, `Ω : Set E`, and sequence `u_k : E → ℝ` converging
`volume.restrict Ω`-a.e. to `v : E → ℝ` (with `u_k` and `v` a.e. measurable on `Ω`),
`gagliardoEnergy p s Ω v ≤ liminf (fun k ↦ gagliardoEnergy p s Ω (u k)) atTop`. -/
theorem gagliardoEnergy_le_liminf_of_ae_tendsto {p s : ℝ} (_hp : 0 ≤ p) {Ω : Set E}
    {u : ℕ → E → ℝ} {v : E → ℝ} (hu : ∀ k, AEMeasurable (u k) (volume.restrict Ω))
    (hv : AEMeasurable v (volume.restrict Ω))
    (hae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k ↦ u k x) atTop (𝓝 (v x))) :
    gagliardoEnergy p s Ω v ≤ liminf (fun k ↦ gagliardoEnergy p s Ω (u k)) atTop := by
  let μ : Measure E := volume.restrict Ω
  let u' : ℕ → E → ℝ := fun k ↦ (hu k).mk (u k)
  let v' : E → ℝ := hv.mk v
  have hu'_m : ∀ k, Measurable (u' k) := fun k ↦ (hu k).measurable_mk
  have hu_eq : ∀ k, u k =ᵐ[μ] u' k := fun k ↦ (hu k).ae_eq_mk
  have hv_eq : v =ᵐ[μ] v' := hv.ae_eq_mk
  have hae' : ∀ᵐ x ∂μ, Tendsto (fun k ↦ u' k x) atTop (𝓝 (v' x)) := by
    filter_upwards [hae, hv_eq, ae_all_iff.mpr hu_eq] with x hx hxv hxu
    exact (hxv ▸ hx).congr fun k ↦ hxu k
  let n : ℕ := Module.finrank ℝ E
  let F : ℕ → E → E → ℝ≥0∞ := fun k x y ↦ ‖u' k x - u' k y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s)
  let G : E → E → ℝ≥0∞ := fun x y ↦ ‖v' x - v' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s)
  have hFm : ∀ k, Measurable (Function.uncurry (F k)) := fun k ↦
    ((((hu'_m k).comp measurable_fst).sub ((hu'_m k).comp measurable_snd)).eNorm.pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hae_FG : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Tendsto (fun k ↦ F k x y) atTop (𝓝 (G x y)) := by
    filter_upwards [hae'] with x hx
    filter_upwards [hae'] with y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp only [F, G, sub_self, eNorm_zero]; exact tendsto_const_nhds
    · have hD0 : ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ≠ 0 :=
        (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr hxy)) eNorm_lt_top.ne).ne'
      exact ENNReal.Tendsto.div_const
        ((ENNReal.continuous_rpow_const.tendsto _).comp (hx.sub hy).eNorm) (Or.inr hD0)
  rw [gagliardoEnergy_congr_ae hv_eq]
  have hcongr_u : (fun k ↦ gagliardoEnergy p s Ω (u k)) =
      fun k ↦ ∫⁻ x : E, ∫⁻ y : E, F k x y ∂μ ∂μ := by
    ext k; rw [gagliardoEnergy_congr_ae (hu_eq k), gagliardoEnergy_def]
  rw [hcongr_u, gagliardoEnergy_def]
  exact lintegral_lintegral_le_liminf_of_ae_tendsto μ hFm hae_FG

/-- **Fréchet–Kolmogorov total boundedness for `W_0^{s,p}(K)` sublevels.**
For any bounded set `K : Set E`, `1 ≤ p < ∞`, `0 < s < 1`, and `M ≥ 0`, the sublevel
`{u : Lp ℝ (ENNReal.ofReal p) volume | (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
  gagliardoEnergy p s Set.univ u ≤ ENNReal.ofReal M ∧ ‖u‖ ≤ M}`
is `TotallyBounded` in `Lp ℝ (ENNReal.ofReal p) volume`. -/
theorem totallyBounded_lp_of_gagliardoEnergy_bounded_support {K : Set E}
    (hK_bdd : Bornology.IsBounded K) {p s M : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hs0 : 0 < s) (hs1 : s < 1) (hM : 0 ≤ M) :
    TotallyBounded {u : Lp ℝ (ENNReal.ofReal p) volume |
      (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      gagliardoEnergy p s Set.univ u ≤ ENNReal.ofReal M ∧ ‖u‖ ≤ M} := by
  have hp : 1 ≤ p := one_le_of_one_le_ofReal Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_lintegral_translate_sub_rpow_le_gagliardoEnergy (E := E) hp hs0 hs1
  refine TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
    (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hK_bdd (fun _ h ↦ h.1)
    (M := ENNReal.ofReal M) ENNReal.ofReal_ne_top (fun u h ↦ by
      rw [← Lp.eNorm_def]; simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal h.2.2)
    fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨1, one_pos, fun _ _ _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let η : ℝ := (ε.toReal) ^ p / (C * (M + 1))
  have hη_pos : 0 < η := div_pos (Real.rpow_pos_of_pos hε_pos p) (by positivity)
  refine ⟨η ^ (1 / (p * s)), Real.rpow_pos_of_pos hη_pos _, fun u ⟨_, hu_en, _⟩ h hh ↦ ?_⟩
  have htrans_le := hC (Lp.aestronglyMeasurable u).aemeasurable h
  have hpow_h : ‖h‖ₑ ^ (p * s) ≤ ENNReal.ofReal η := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg h) (mul_pos hp0 hs0).le]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (Real.rpow_le_rpow (norm_nonneg h) hh.le (mul_pos hp0 hs0).le).trans_eq
      (by rw [← Real.rpow_mul hη_pos.le, one_div_mul_cancel (mul_pos hp0 hs0).ne', Real.rpow_one])
  have hu_en' : gagliardoEnergy p s Set.univ u ≤ ENNReal.ofReal (M + 1) :=
    hu_en.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hlint_le : ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal (ε.toReal ^ p) :=
    calc ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume
        ≤ ENNReal.ofReal C * ‖h‖ₑ ^ (p * s) * gagliardoEnergy p s Set.univ u := htrans_le
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal η * ENNReal.ofReal (M + 1) := by gcongr
      _ = ENNReal.ofReal (ε.toReal ^ p) := by
          rw [← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [η]; field_simp [hC_pos.ne', (by positivity : (0 : ℝ) < M + 1).ne']
  have hdiff_m : AEStronglyMeasurable (fun x : E ↦ u (x + h) - u x) volume :=
    ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
      (measurePreserving_add_right volume h).quasiMeasurePreserving).sub (Lp.aestronglyMeasurable u)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 ENNReal.ofReal_ne_top hdiff_m,
    ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume) ^ (1 / p)
      ≤ (ENNReal.ofReal (ε.toReal ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint_le (one_div_pos.mpr hp0).le
    _ = ENNReal.ofReal ε.toReal := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε_pos.le _) (one_div_pos.mpr hp0).le,
          ← Real.rpow_mul hε_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- **Sequential Rellich–Kondrachov compactness in `W_0^{s,p}(K)`.**
Let `K : Set E` be bounded, `1 ≤ p < ∞`, and `0 < s < 1`. Every sequence `u_k : E → ℝ` satisfying
`MemWspZero p s K (u_k)` with uniformly bounded `gagliardoEnergy p s Set.univ (u_k)` and
`L^p(E)` norm admits a strictly increasing subsequence `u ∘ φ` and a limit `v : E → ℝ` with
`MemWspZero p s K v` such that `u (φ k) → v` strongly in `L^p(E)` and `volume`-a.e., and
`gagliardoEnergy p s Set.univ v ≤ liminf (fun k ↦ gagliardoEnergy p s Set.univ (u (φ k))) atTop`. -/
theorem exists_subseq_tendsto_lp_of_memWspZero_bdd {K : Set E} (hK_bdd : Bornology.IsBounded K)
    {p s M : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) (hM : 0 ≤ M) {u : ℕ → E → ℝ}
    (hu_mem : ∀ k, MemWspZero p s K (u k))
    (hu_en : ∀ k, gagliardoEnergy p s Set.univ (u k) ≤ ENNReal.ofReal M)
    (hu_lp : ∀ k, (eLpNorm (u k) (ENNReal.ofReal p) volume).toReal ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ), StrictMono φ ∧ MemWspZero p s K v ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x))) ∧
      gagliardoEnergy p s Set.univ v ≤
        liminf (fun k ↦ gagliardoEnergy p s Set.univ (u (φ k))) atTop := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfact : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  let hu_memLp : ∀ k, MemLp (u k) (ENNReal.ofReal p) volume := fun k ↦ by
    simpa [Measure.restrict_univ] using (hu_mem k).memWsp_univ.memLp
  let U : ℕ → Lp ℝ (ENNReal.ofReal p) volume := fun k ↦ (hu_memLp k).toLp (u k)
  let S : Set (Lp ℝ (ENNReal.ofReal p) volume) := {f |
    (∀ᵐ x ∂volume, x ∉ closure K → f x = 0) ∧
    gagliardoEnergy p s Set.univ f ≤ ENNReal.ofReal M ∧ ‖f‖ ≤ M}
  have hU_mem : ∀ k, U k ∈ S := fun k ↦ by
    refine ⟨?_, ?_, by rw [Lp.norm_toLp]; exact hu_lp k⟩
    · have hcompl : ∀ᵐ x ∂volume.restrict Kᶜ, (U k) x = 0 := by
        filter_upwards [(hu_mem k).ae_eq_zero_compl,
          ae_restrict_of_ae (hu_memLp k).coeFn_toLp] with x hx1 hx2
        exact hx2.trans hx1
      exact (ae_restrict_iff' isClosed_closure.measurableSet.compl).mp
        (ae_mono (Measure.restrict_mono (compl_subset_compl.mpr subset_closure) le_rfl) hcompl)
    · rw [gagliardoEnergy_congr_ae (by simpa using (hu_memLp k).coeFn_toLp)]; exact hu_en k
  have hS_comp : IsCompact (closure S) :=
    (totallyBounded_lp_of_gagliardoEnergy_bounded_support hK_bdd.closure hs0 hs1 hM).closure
      |>.isCompact_of_isClosed isClosed_closure
  obtain ⟨V, -, ψ, hψ_mono, hψ_tend⟩ := hS_comp.tendsto_subseq fun k ↦ subset_closure (hU_mem k)
  obtain ⟨χ, hχ_mono, hχ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hψ_tend).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (V x)) := by
    have h_all : ∀ᵐ x ∂volume, ∀ k, U (φ k) x = u (φ k) x :=
      ae_all_iff.mpr fun k ↦ (hu_memLp (φ k)).coeFn_toLp
    filter_upwards [hχ_ae, h_all] with x hx_lim hx_eq
    exact hx_lim.congr fun k ↦ hx_eq k
  have h_dist := tendsto_iff_dist_tendsto_zero.mp (hψ_tend.comp hχ_mono.tendsto_atTop)
  have hφ_eLp : Tendsto (fun k ↦ eLpNorm (fun x ↦ u (φ k) x - V x) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
    have h_eq : (fun k ↦ ENNReal.ofReal (dist (U (φ k)) V)) =
        fun k ↦ eLpNorm (⇑(U (φ k)) - ⇑V) (ENNReal.ofReal p) volume := by
      ext k; rw [dist_eq_norm, ofReal_norm, Lp.eNorm_def]; exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
    have h_tend := (ENNReal.continuous_ofReal.tendsto 0).comp h_dist
    rw [ENNReal.ofReal_zero] at h_tend
    change Tendsto (fun k ↦ ENNReal.ofReal (dist (U (φ k)) V)) atTop (𝓝 0) at h_tend
    rw [h_eq] at h_tend
    refine h_tend.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hu_memLp (φ k)).coeFn_toLp] with x hx; simp only [U, Pi.sub_apply, hx]
  have hV_en : gagliardoEnergy p s Set.univ V ≤
      liminf (fun k ↦ gagliardoEnergy p s Set.univ (u (φ k))) atTop :=
    gagliardoEnergy_le_liminf_of_ae_tendsto hp0.le
      (fun k ↦ by
        simpa [Measure.restrict_univ] using (hu_memLp (φ k)).aestronglyMeasurable.aemeasurable)
      (by simpa [Measure.restrict_univ] using (Lp.aestronglyMeasurable V).aemeasurable)
      (by simpa [Measure.restrict_univ] using hφ_ae)
  have hV_supp : ∀ᵐ x ∂volume.restrict Kᶜ, (V : E → ℝ) x = 0 := by
    filter_upwards [ae_restrict_of_ae hφ_ae,
      ae_all_iff.mpr fun k ↦ (hu_mem (φ k)).ae_eq_zero_compl] with x hx_lim hx0
    exact tendsto_nhds_unique hx_lim (by simp_rw [hx0]; exact tendsto_const_nhds)
  have hV_en_ne_top : gagliardoEnergy p s Set.univ (V : E → ℝ) ≠ ⊤ :=
    ((hV_en.trans (liminf_le_of_frequently_le'
      (Frequently.of_forall fun k ↦ hu_en (φ k)))).trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨φ, V, hψ_mono.comp hχ_mono, (memWspZero_iff _ _ _ _).mpr ⟨(memWsp_iff _ _ _ _).mpr
    ⟨by simpa [Measure.restrict_univ] using Lp.memLp V, hV_en_ne_top⟩, hV_supp⟩,
    hφ_eLp, hφ_ae, hV_en⟩

end FractionalCompactness

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Smooth bump function in `W_0^{s,p}(ball 0 r)` with strictly positive `L^p(ball 0 r)` energy. -/
private lemma exists_smooth_bump_memWspZero_ball {r p s : ℝ} (hr : 0 < r) (hp : 1 ≤ p)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : E → ℝ, Continuous u ∧ tsupport u ⊆ ball (0 : E) r ∧
      MemWspZero p s (ball (0 : E) r) u ∧ 0 < ∫⁻ x in ball (0 : E) r, ‖u x‖ₑ ^ p ∂volume := by
  obtain ⟨g, hgs, hgc, hg, _, hg0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    ((isOpen_ball (x := (0 : E)) (ε := r)).mem_nhds (mem_ball_self hr))
  let Ω₀ : Opens E := ⟨ball (0 : E) r, isOpen_ball⟩
  have hfact : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  let φ : 𝓓(Ω₀, ℝ) := ⟨g, hg, hgc, hgs⟩
  let w : W1p0 (volume : Measure E) Ω₀ (ENNReal.ofReal p) :=
    ⟨W1p.ofTestFunctionₗ volume Ω₀ (ENNReal.ofReal p) φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hmem_ind := W1p0.memWspZero_indicator ENNReal.ofReal_ne_top hs0 hs1 w
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)] at hmem_ind
  have hae : (Ω₀ : Set E).indicator
      (W1p.value (w : W1p (volume : Measure E) Ω₀ (ENNReal.ofReal p))) =ᵐ[volume] g := by
    have hφ_ae :=
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω₀) (p := ENNReal.ofReal p) φ
    refine ((ae_eq_restrict_iff_indicator_ae_eq Ω₀.isOpen.measurableSet).mp hφ_ae).trans
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Ω₀ : Set E)
    · exact Set.indicator_of_mem hx g
    · rw [Set.indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hgs hxt)).symm
  have hmem_g : MemWspZero p s (ball (0 : E) r) g := by
    refine (memWspZero_iff _ _ _ _).mpr ⟨hmem_ind.memWsp_univ.congr_ae (by simpa using hae), ?_⟩
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
    exact image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hgs hxt)
  let U : Set E := ball (0 : E) r ∩ g ⁻¹' Ioi (1 / 2)
  have hU_open : IsOpen U := isOpen_ball.inter (isOpen_Ioi.preimage hg.continuous)
  have hU_pos : 0 < (volume : Measure E) U :=
    hU_open.measure_pos volume ⟨0, mem_ball_self hr, by rw [mem_preimage, mem_Ioi, hg0]; norm_num⟩
  have hpos_int : 0 < ∫⁻ x in ball (0 : E) r, ‖g x‖ₑ ^ p ∂volume := by
    calc 0 < ENNReal.ofReal ((1 / 2 : ℝ) ^ p) * (volume : Measure E) U :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hU_pos.ne'
      _ = ∫⁻ _ in U, ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in U, ‖g x‖ₑ ^ p ∂volume := by
          refine lintegral_mono_ae ((ae_restrict_mem hU_open.measurableSet).mono fun x hx ↦ ?_)
          have hnorm_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ ‖g x‖ₑ := by
            rw [← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (le_trans hx.2.le (le_abs_self _))
          rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
          exact ENNReal.rpow_le_rpow hnorm_ge (zero_le_one.trans hp)
      _ ≤ ∫⁻ x in ball (0 : E) r, ‖g x‖ₑ ^ p ∂volume := lintegral_mono_set inter_subset_left
  exact ⟨g, hg.continuous, hgs, hmem_g, hpos_int⟩

/-- **Positive witness:** for `1 ≤ p` and `0 < s ≤ s' < 1`, there exists
`u ∈ W_0^{s', p}(ball 0 1) ⊆ W_0^{s, p}(ball 0 1)` with strictly positive `L^p(ball 0 1)` norm,
Gagliardo seminorm, and `W^{s,p}(ball 0 1)` norm, nontrivially instantiating both the fractional
Poincaré inequality and order monotonicity. -/
theorem exists_memWspZero_ball_pos_poincare_and_order {p s s' : ℝ} (hp : 1 ≤ p)
    (hs0 : 0 < s) (hss' : s ≤ s') (hs'1 : s' < 1) :
    ∃ u : E → ℝ, MemWspZero p s' (ball (0 : E) 1) u ∧
      MemWspZero p s (ball (0 : E) 1) u ∧
      0 < (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball (0 : E) 1))).toReal ∧
      0 < gagliardoSeminorm p s Set.univ u ∧ 0 < wspNorm p s (ball (0 : E) 1) u ∧
      (∃ C₁ > 0, (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball (0 : E) 1))).toReal ≤
        C₁ * Metric.diam (ball (0 : E) 1) ^ s * gagliardoSeminorm p s Set.univ u) ∧
      (∃ C₂ > 0, wspNorm p s (ball (0 : E) 1) u ≤ C₂ * wspNorm p s' (ball (0 : E) 1) u) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨u, _, _, hu_s', hpos_int⟩ :=
    exists_smooth_bump_memWspZero_ball (E := E) one_pos hp (hs0.trans_le hss') hs'1
  have hu_s : MemWspZero p s (ball (0 : E) 1) u := (memWspZero_iff _ _ _ _).mpr
    ⟨memWsp_of_le_order hp hs0 hss' hs'1 MeasurableSet.univ hu_s'.memWsp_univ,
      hu_s'.ae_eq_zero_compl⟩
  have hpos_lp : 0 < (eLpNorm u (ENNReal.ofReal p) (volume.restrict (ball (0 : E) 1))).toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hu_s.memWsp.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.toReal_rpow]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos_int.ne'
      (lintegral_enorm_rpow_ne_top_of_memLp hp0 hu_s.memWsp.memLp)) _
  obtain ⟨C₀, _, hC₀⟩ := exists_integral_rpow_le_diam_rpow_mul_gagliardoEnergy_of_memWspZero
    (E := E) hp hs0 (hss'.trans_lt hs'1)
  have hEn_ne0 : gagliardoEnergy p s Set.univ u ≠ 0 := fun h0 ↦ by
    have hle := hC₀ measurableSet_ball isBounded_ball hu_s
    simp only [h0, mul_zero] at hle; exact (lt_of_lt_of_le hpos_int hle).false
  have hpos_semi : 0 < gagliardoSeminorm p s Set.univ u := by
    rw [gagliardoSeminorm_def]
    exact Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hEn_ne0 hu_s.memWsp_univ.gagliardoEnergy_ne_top) _
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_le_diam_rpow_mul_gagliardoSeminorm_of_memWspZero
    (E := E) hp hs0 (hss'.trans_lt hs'1)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_wspNorm_le_of_le_order (E := E) hp hs0
  exact ⟨u, hu_s', hu_s, hpos_lp, hpos_semi,
    lt_of_lt_of_le hpos_lp (hu_s.memWsp.eLpNorm_toReal_le_wspNorm hp0),
    ⟨C₁, hC₁_pos, hC₁ measurableSet_ball isBounded_ball hu_s⟩,
    ⟨C₂, hC₂_pos, hC₂ hss' hs'1 measurableSet_ball hu_s'.memWsp⟩⟩

omit [Nontrivial E] in
/-- Scaling of whole-space Gagliardo energy under dilation `x ↦ R⁻¹ • x`. -/
private lemma gagliardoEnergy_univ_comp_inv_smul {p s R : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hR : 0 < R) (u : E → ℝ) :
    gagliardoEnergy p s Set.univ (fun x ↦ u (R⁻¹ • x)) =
      ENNReal.ofReal (R ^ ((Module.finrank ℝ E : ℝ) - p * s)) * gagliardoEnergy p s Set.univ u := by
  simp only [gagliardoEnergy_def, Measure.restrict_univ]; set n : ℕ := Module.finrank ℝ E
  let K : ℝ≥0∞ := ENNReal.ofReal (R ^ ((n : ℝ) + p * s))
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
  have hker : ∀ x y : E, ‖u (R⁻¹ • x) - u (R⁻¹ • y)‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) =
      K⁻¹ * (‖u (R⁻¹ • x) - u (R⁻¹ • y)‖ₑ ^ p / ‖R⁻¹ • x - R⁻¹ • y‖ₑ ^ ((n : ℝ) + p * s)) :=
    fun x y ↦ by
      have hxy : x - y = R • (R⁻¹ • x - R⁻¹ • y) := by
        rw [smul_sub, smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne']
      have hden : ‖x - y‖ₑ ^ ((n : ℝ) + p * s) = K * ‖R⁻¹ • x - R⁻¹ • y‖ₑ ^ ((n : ℝ) + p * s) := by
        conv_lhs => rw [hxy]
        rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ofReal_norm,
          Real.norm_eq_abs, abs_of_pos hR, ENNReal.ofReal_rpow_of_pos hR]
      rw [hden, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hK0) (Or.inl ENNReal.ofReal_ne_top),
        ← mul_assoc, mul_comm (‖u _ - u _‖ₑ ^ p) K⁻¹, mul_assoc, div_eq_mul_inv]
  have hinner : ∀ x : E,
      ∫⁻ y : E, ‖u (R⁻¹ • x) - u (R⁻¹ • y)‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume =
        K⁻¹ * ENNReal.ofReal (R ^ n) * ∫⁻ y : E,
          ‖u (R⁻¹ • x) - u y‖ₑ ^ p / ‖R⁻¹ • x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume := fun x ↦ by
    simp_rw [hker x]; rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hK0),
      (volume : Measure E).lintegral_comp_inv_smul
        (fun z : E ↦ ‖u (R⁻¹ • x) - u z‖ₑ ^ p / ‖R⁻¹ • x - z‖ₑ ^ ((n : ℝ) + p * s)) hR.ne',
      abs_of_pos (pow_pos hR n), mul_assoc]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hK0)
      ENNReal.ofReal_ne_top),
    (volume : Measure E).lintegral_comp_inv_smul
      (fun a : E ↦ ∫⁻ y : E, ‖u a - u y‖ₑ ^ p / ‖a - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume) hR.ne',
    abs_of_pos (pow_pos hR n), ← mul_assoc]; congr 1
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_neg hR.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_natCast R n, ← Real.rpow_add hR, ← Real.rpow_add hR]; congr 2; ring

omit [Nontrivial E] in
/-- Translation invariance of whole-space Gagliardo energy under `x ↦ x - a`. -/
private lemma gagliardoEnergy_univ_comp_sub (p s : ℝ) (a : E) (u : E → ℝ) :
    gagliardoEnergy p s Set.univ (fun x ↦ u (x - a)) = gagliardoEnergy p s Set.univ u := by
  simp only [gagliardoEnergy_def, Measure.restrict_univ]; set n : ℕ := Module.finrank ℝ E
  have hinner : ∀ x : E,
      ∫⁻ y : E, ‖u (x - a) - u (y - a)‖ₑ ^ p / ‖x - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume =
        ∫⁻ y : E, ‖u (x - a) - u y‖ₑ ^ p / ‖(x - a) - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume := fun x ↦ by
    rw [← lintegral_add_right_eq_self
      (fun y : E ↦ ‖u (x - a) - u y‖ₑ ^ p / ‖(x - a) - y‖ₑ ^ ((n : ℝ) + p * s)) (-a)]
    exact lintegral_congr fun y ↦ by
      congr 2 <;> [simp only [sub_eq_add_neg]; (simp only [sub_eq_add_neg]; abel_nf)]
  simp_rw [hinner]
  rw [← lintegral_add_right_eq_self
    (fun b : E ↦ ∫⁻ y : E, ‖u b - u y‖ₑ ^ p / ‖b - y‖ₑ ^ ((n : ℝ) + p * s) ∂volume) (-a)]
  exact lintegral_congr fun x ↦ by simp only [sub_eq_add_neg]

/-- **Negative sharpness witness (Poincaré fails on `Set.univ`):** dropping boundedness of `K`
breaks the Poincaré inequality, since dilations `u_R(x) = u(R⁻¹ • x)` scale the `L^p(E)` integral
by `R^n` and the Gagliardo energy by `R^{n - p s}` (`p s > 0`). -/
theorem not_exists_poincare_univ {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ ∃ C : ℝ, ∀ u : E → ℝ, MemWspZero p s Set.univ u →
      ∫⁻ x in (Set.univ : Set E), ‖u x‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal C * gagliardoEnergy p s Set.univ u := by
  rintro ⟨C, hC⟩; have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨u, hu_cont, _, hu_mem, hI₀_ball⟩ :=
    exists_smooth_bump_memWspZero_ball (E := E) one_pos hp hs0 hs1
  let n : ℕ := Module.finrank ℝ E
  let I₀ : ℝ≥0∞ := ∫⁻ x : E, ‖u x‖ₑ ^ p ∂volume
  let E₀ : ℝ≥0∞ := gagliardoEnergy p s Set.univ u
  have hI₀_pos : 0 < I₀ := hI₀_ball.trans_le (setLIntegral_le_lintegral _ _)
  have hI₀_top : I₀ ≠ ⊤ := lintegral_enorm_rpow_ne_top_of_memLp hp0
    (by simpa [Measure.restrict_univ] using hu_mem.memWsp_univ.memLp)
  have hE₀_top : E₀ ≠ ⊤ := hu_mem.memWsp_univ.gagliardoEnergy_ne_top
  let R : ℝ := max 2 (((max C 1 * E₀.toReal + 1) / I₀.toReal) ^ (1 / (p * s)))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  let uR : E → ℝ := fun x ↦ u (R⁻¹ • x)
  have huR_lp_eq : ∫⁻ x : E, ‖uR x‖ₑ ^ p ∂volume = ENNReal.ofReal (R ^ n) * I₀ := by
    simpa [uR, I₀, n, abs_of_pos (pow_pos hR n)] using
      (volume : Measure E).lintegral_comp_inv_smul (fun z : E ↦ ‖u z‖ₑ ^ p) hR.ne'
  have huR_en_eq : gagliardoEnergy p s Set.univ uR = ENNReal.ofReal (R ^ ((n : ℝ) - p * s)) * E₀ :=
    gagliardoEnergy_univ_comp_inv_smul hp0.le hs0.le hR u
  have huR_mem : MemWspZero p s Set.univ uR := by
    have huR_asm : AEStronglyMeasurable uR volume :=
      (hu_cont.comp (continuous_const_smul R⁻¹)).aestronglyMeasurable
    have huR_eLp_lt : eLpNorm uR (ENNReal.ofReal p) volume < ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top huR_asm, ENNReal.toReal_ofReal hp0.le, huR_lp_eq]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₀_top)
    refine (memWspZero_iff _ _ _ _).mpr ⟨(memWsp_iff _ _ _ _).mpr
      ⟨by rw [Measure.restrict_univ]; exact memLp_iff.mpr huR_eLp_lt,
        by rw [huR_en_eq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE₀_top⟩, by simp⟩
  have hle := hC uR huR_mem; rw [Measure.restrict_univ, huR_lp_eq, huR_en_eq] at hle
  have hC_pos : 0 < C := by
    by_contra hCn
    simp only [ENNReal.ofReal_of_nonpos (not_lt.mp hCn), zero_mul, nonpos_iff_eq_zero,
      mul_eq_zero] at hle
    exact hle.elim (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne' hI₀_pos.ne'
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE₀_top))
    hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le n), ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _),
    ENNReal.toReal_ofReal hC_pos.le, show R ^ n = R ^ ((n : ℝ) - p * s) * R ^ (p * s) by
      rw [← Real.rpow_natCast R n, ← Real.rpow_add hR]; ring_nf,
    mul_assoc, mul_left_comm C] at hreal
  have hcancel := le_of_mul_le_mul_left hreal (Real.rpow_pos_of_pos hR _)
  have hR_big : (max C 1 * E₀.toReal + 1) / I₀.toReal ≤ R ^ (p * s) := by
    have hbase : 0 ≤ (max C 1 * E₀.toReal + 1) / I₀.toReal := by positivity
    calc (max C 1 * E₀.toReal + 1) / I₀.toReal
        = (((max C 1 * E₀.toReal + 1) / I₀.toReal) ^ (1 / (p * s))) ^ (p * s) := by
          rw [← Real.rpow_mul hbase, one_div_mul_cancel (mul_pos hp0 hs0).ne', Real.rpow_one]
      _ ≤ R ^ (p * s) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (mul_pos hp0 hs0).le
  have hbig : max C 1 * E₀.toReal + 1 ≤ R ^ (p * s) * I₀.toReal :=
    (div_le_iff₀ (ENNReal.toReal_pos hI₀_pos.ne' hI₀_top)).mp hR_big
  nlinarith [le_max_left C 1, ENNReal.toReal_nonneg (a := E₀)]

/-- **Negative sharpness witness (compactness fails without bounded support):** dropping the
bounded-support condition breaks total boundedness of `W^{s,p}(E)` sublevels in `L^p(E)`, as
witnessed by the sequence of unit-step translates `u_k(x) = u(x - k • e)` of a compactly
supported bump. -/
theorem not_totallyBounded_lp_of_gagliardoEnergy_univ (p : ℝ) {s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ M : ℝ, 0 < M ∧ ¬ TotallyBounded {u : Lp ℝ (ENNReal.ofReal p) (volume : Measure E) |
      gagliardoEnergy p s Set.univ u ≤ ENNReal.ofReal M ∧ ‖u‖ ≤ M} := by
  have hp : 1 ≤ p := one_le_of_one_le_ofReal Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨u, hu_cont, hu_tsupp, hu_mem, hpos_int⟩ :=
    exists_smooth_bump_memWspZero_ball (E := E) (r := 1 / 3) (by norm_num) hp hs0 hs1
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, norm_ne_zero_iff.mpr hv]
  let uk : ℕ → E → ℝ := fun k x ↦ u (x - (k : ℝ) • e)
  have huk_lp : ∀ k, ∫⁻ x : E, ‖uk k x‖ₑ ^ p ∂volume = ∫⁻ x : E, ‖u x‖ₑ ^ p ∂volume := fun k ↦ by
    simpa [uk, sub_eq_add_neg] using
      lintegral_add_right_eq_self (fun x : E ↦ ‖u x‖ₑ ^ p) (-(k : ℝ) • e)
  have huk_memLp : ∀ k, MemLp (uk k) (ENNReal.ofReal p) volume := fun k ↦ by
    have huk_asm : AEStronglyMeasurable (uk k) volume :=
      (hu_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    refine memLp_iff.mpr ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0 ENNReal.ofReal_ne_top huk_asm,
      ENNReal.toReal_ofReal hp0.le, huk_lp k]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (lintegral_enorm_rpow_ne_top_of_memLp hp0
      (by simpa [Measure.restrict_univ] using hu_mem.memWsp_univ.memLp))
  let Uk : ℕ → Lp ℝ (ENNReal.ofReal p) volume := fun k ↦ (huk_memLp k).toLp (uk k)
  let M : ℝ := max ‖Uk 0‖ (gagliardoEnergy p s Set.univ u).toReal + 1
  refine ⟨M, by positivity, fun hTB ↦ ?_⟩
  have hnorm_eq : ∀ k, ‖Uk k‖ = ‖Uk 0‖ := fun k ↦ by
    simp only [Uk, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0
      ENNReal.ofReal_ne_top (huk_memLp _).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, huk_lp]
  have hUk_mem : ∀ k, Uk k ∈ {f : Lp ℝ (ENNReal.ofReal p) volume |
      gagliardoEnergy p s Set.univ f ≤ ENNReal.ofReal M ∧ ‖f‖ ≤ M} := fun k ↦ by
    refine ⟨?_, by
      rw [hnorm_eq]; linarith [le_max_left ‖Uk 0‖ (gagliardoEnergy p s Set.univ u).toReal]⟩
    rw [gagliardoEnergy_congr_ae (by simpa using (huk_memLp k).coeFn_toLp),
      gagliardoEnergy_univ_comp_sub p s ((k : ℝ) • e) u,
      ← ENNReal.ofReal_toReal hu_mem.memWsp_univ.gagliardoEnergy_ne_top]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [le_max_right ‖Uk 0‖ (gagliardoEnergy p s Set.univ u).toReal])
  have hU0_pos : 0 < ‖Uk 0‖ := by
    have hI0 : 0 < ∫⁻ x : E, ‖uk 0 x‖ₑ ^ p ∂volume := by
      rw [huk_lp 0]; exact hpos_int.trans_le (setLIntegral_le_lintegral _ _)
    simp only [Uk, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn0
      ENNReal.ofReal_ne_top (huk_memLp 0).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.toReal_rpow]
    exact Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hI0.ne' (lintegral_enorm_rpow_ne_top_of_memLp hp0 (huk_memLp 0))) _
  have hsep : ∀ j k : ℕ, j ≠ k → ‖Uk 0‖ ≤ dist (Uk j) (Uk k) := fun j k hjk ↦ by
    have hpt : ∀ x : E, ‖uk j x‖ₑ ≤ ‖(uk j - uk k) x‖ₑ := fun x ↦ by
      by_cases hxj : x - (j : ℝ) • e ∈ ball (0 : E) (1 / 3)
      · have hxk : x - (k : ℝ) • e ∉ ball (0 : E) (1 / 3) := fun hxk ↦ by
          rw [mem_ball_zero_iff] at hxj hxk
          have hjk_real : (1 : ℝ) ≤ |(j : ℝ) - k| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hjk))
          have hdiff : ‖(j : ℝ) • e - (k : ℝ) • e‖ = |(j : ℝ) - k| := by
            rw [← sub_smul, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          have htri : ‖(j : ℝ) • e - (k : ℝ) • e‖ ≤ ‖x - (k : ℝ) • e‖ + ‖x - (j : ℝ) • e‖ := by
            rw [show (j : ℝ) • e - (k : ℝ) • e = (x - (k : ℝ) • e) - (x - (j : ℝ) • e) by abel]
            exact norm_sub_le _ _
          linarith
        have huk0 : uk k x = 0 := by
          change u (x - (k : ℝ) • e) = 0
          exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxk (hu_tsupp hmem)
        simp [Pi.sub_apply, huk0]
      · have huj0 : uk j x = 0 := by
          change u (x - (j : ℝ) • e) = 0
          exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxj (hu_tsupp hmem)
        simp [huj0]
    have heLp_le :=
      eLpNorm_mono_eNorm (p := ENNReal.ofReal p) (huk_memLp j).aestronglyMeasurable hpt
    rw [show ‖Uk 0‖ = (eLpNorm (uk j) (ENNReal.ofReal p) volume).toReal by
        rw [← hnorm_eq j, Lp.norm_toLp],
      show dist (Uk j) (Uk k) = (eLpNorm (uk j - uk k) (ENNReal.ofReal p) volume).toReal by
        rw [Lp.dist_def, eLpNorm_congr_ae ((huk_memLp j).coeFn_toLp.sub (huk_memLp k).coeFn_toLp)]]
    exact ENNReal.toReal_mono ((huk_memLp j).sub (huk_memLp k)).eLpNorm_lt_top.ne heLp_le
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp hTB) (‖Uk 0‖ / 2) (half_pos hU0_pos)
  choose c hct hcb using fun k : ℕ ↦ show ∃ c ∈ t, Uk k ∈ ball c (‖Uk 0‖ / 2) by
    simpa only [mem_iUnion₂, exists_prop] using ht_cov (hUk_mem k)
  have hfin_t : Finite t := ht_fin.to_subtype
  obtain ⟨j, k, hjk, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨c k, hct k⟩ : t))
  have hc_eq : c j = c k := congrArg Subtype.val heq
  have h1 := mem_ball.mp (hcb j); have h2 := mem_ball.mp (hcb k); rw [hc_eq] at h1
  linarith [hsep j k hjk, dist_triangle_right (Uk j) (Uk k) (c k)]

end Witnesses

end MeasureTheory
