/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Critical Stein–Zygmund `L^{n / α} → BMO` Endpoint

This module proves the critical Stein–Zygmund `L^{n / α} → BMO` endpoint theorem for vector-valued
Bochner Riesz potentials on finite-dimensional real normed spaces equipped with an additive Haar
measure, together with concrete examples on `ℝ`.

## Main results

* `PaperLib.MeasureTheory.exists_bmoSeminorm_rieszPotential_le`: quantitative `TauCeti.bmoSeminorm`
  bound for the Bochner Riesz potential of bounded-support functions in `L^{n / α}(μ)`.
* `PaperLib.MeasureTheory.memBMO_rieszPotential_of_memLp`: `TauCeti.MemBMO` membership of the
  Bochner Riesz potential for bounded-support functions in `L^{n / α}(μ)`.
* `PaperLib.MeasureTheory.fractionalMaximalFunction_indicator_ball_real_pos_lt_top`,
  `PaperLib.MeasureTheory.fractionalMaximalFunction_const_one_real_eq_top`,
  `PaperLib.MeasureTheory.exists_memBMO_rieszPotential_real`: concrete examples on `ℝ` illustrating
  finiteness, necessity of the integrability hypothesis, and nontrivial `BMO` Riesz potentials.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970, Chapter V.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter IV.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer, 2014, Sections 1.2 and 3.1.
* [J. Heinonen, *Lectures on Analysis on Metric Spaces*][heinonen2001] (2001), Springer-Verlag,
  New York, Ch. 1–2, doi:10.1007/978-1-4613-0131-8, ISBN 0-387-95104-0, MR1800917.
* [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of
  Functions*][lawrenceronald2025] (2025), 2nd ed., CRC Press, Boca Raton, FL, Ch. 1 & Ch. 4,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill, New York,
  Ch. 7–8, ISBN 0-07-100276-6.

## Tags

Stein–Zygmund, Riesz potential, bounded mean oscillation, BMO, fractional maximal operator
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Critical Stein–Zygmund `L^{n / α} → BMO` Endpoint -/

section SteinZygmund

private lemma abs_rpow_sub_rpow_le {V : Type*} [SeminormedAddCommGroup V] {β : ℝ} (hβ : β < 0)
    {c x y : V} {r : ℝ} (hx : x ∈ ball c r) (hy : y ∉ ball c (2 * r)) :
    |‖x - y‖ ^ β - ‖c - y‖ ^ β| ≤ (-β) * 2 ^ (1 - β) * r * ‖c - y‖ ^ (β - 1) := by
  have hr : 0 < r := pos_of_mem_ball hx
  have hxc : ‖x - c‖ < r := by simpa [dist_eq_norm] using hx
  have hcy : 2 * r ≤ ‖c - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hy
  have hnegβ : 0 < -β := neg_pos.mpr hβ
  have hxy : ‖c - y‖ / 2 ≤ ‖x - y‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub c x y; rw [norm_sub_rev c x] at h; linarith
  let a := min ‖x - y‖ ‖c - y‖; let b := max ‖x - y‖ ‖c - y‖
  have ha_ge : ‖c - y‖ / 2 ≤ a := le_min hxy (by linarith)
  have ha_pos : 0 < a := by linarith
  rcases eq_or_lt_of_le (min_le_max : a ≤ b) with hab | hab
  · have : ‖x - y‖ = ‖c - y‖ := by
      linarith [min_le_left ‖x - y‖ ‖c - y‖, le_max_left ‖x - y‖ ‖c - y‖,
        min_le_right ‖x - y‖ ‖c - y‖, le_max_right ‖x - y‖ ‖c - y‖]
    rw [this, sub_self, abs_zero]; positivity
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (· ^ β) (fun t ↦ β * t ^ (β - 1)) hab
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ .inl (ha_pos.trans_le ht.1).ne')
    fun _ ht ↦ Real.hasDerivAt_rpow_const (.inl (ha_pos.trans ht.1).ne')
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hdiff_eq : |‖x - y‖ ^ β - ‖c - y‖ ^ β| = |b ^ β - a ^ β| := by
    rcases le_total ‖x - y‖ ‖c - y‖ with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h, abs_sub_comm]
    · simp only [a, b, min_eq_right h, max_eq_left h]
  have hba_eq : b - a = |‖x - y‖ - ‖c - y‖| := by
    rcases le_total ‖x - y‖ ‖c - y‖ with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp only [a, b, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hba_r : b - a ≤ r := hba_eq.trans_le <|
    (abs_norm_sub_norm_le _ _).trans (by rw [sub_sub_sub_cancel_right]; exact hxc.le)
  have hξ_pow : ξ ^ (β - 1) ≤ (‖c - y‖ / 2) ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (ha_ge.trans hξ.1.le) (by linarith)
  calc |‖x - y‖ ^ β - ‖c - y‖ ^ β|
    _ = (-β) * ξ ^ (β - 1) * (b - a) := by
        rw [hdiff_eq, ((eq_div_iff hba_pos.ne').mp hslope).symm, abs_mul, abs_mul, abs_of_neg hβ,
          abs_of_pos (Real.rpow_pos_of_pos (ha_pos.trans hξ.1) _), abs_of_pos hba_pos]
    _ ≤ (-β) * (‖c - y‖ / 2) ^ (β - 1) * r :=
        mul_le_mul (mul_le_mul_of_nonneg_left hξ_pow hnegβ.le) hba_r hba_pos.le (by positivity)
    _ = (-β) * 2 ^ (1 - β) * r * ‖c - y‖ ^ (β - 1) := by
        rw [Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two, neg_sub]; ring

private lemma integrable_of_memLp_of_isBounded_support {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup G] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → G}
    (hf : MemLp f p μ) (hsupp : Bornology.IsBounded (Function.support f)) : Integrable f μ := by
  obtain ⟨R, hR⟩ := hsupp.subset_ball (0 : E)
  have : IsFiniteMeasure (μ.restrict (ball (0 : E) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact (integrableOn_iff_integrable_of_support_subset hR).mp ((hf.restrict _).integrable hp)

private lemma integrable_far_kernel_smul {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : ℝ} (hαn : α ≤ finrank ℝ E) {g : E → G} (hg_int : Integrable g μ) {z : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hsupp : Disjoint (Function.support g) (ball z ρ)) :
    Integrable (fun y ↦ ‖z - y‖ ^ (α - finrank ℝ E) • g y) μ := by
  refine Integrable.mono' (hg_int.norm.const_mul (ρ ^ (α - finrank ℝ E)))
    ((by fun_prop : Measurable fun y : E ↦ ‖z - y‖ ^ (α - finrank ℝ E))
      |>.aestronglyMeasurable.smul hg_int.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  by_cases hy : g y = 0; · simp [hy]
  · have hzy : ρ ≤ ‖z - y‖ := by
      simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using fun h ↦ hsupp.le_bot ⟨hy, h⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hρ hzy (sub_nonpos.mpr hαn)) (norm_nonneg _)

private lemma setLIntegral_rieszPotential_ball_le {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup G] {α : ℝ} (hα : 0 < α) {g : E → G}
    (hg : Integrable g μ) {c₀ : E} {R₀ : ℝ} (hsupp : Function.support g ⊆ ball c₀ R₀) (c : E)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x in ball c r, TauCeti.rieszPotential μ α g x ∂μ ≤
      ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) *
        ((r + dist c c₀ + max R₀ 0) ^ α / α)) * ∫⁻ y in ball c₀ R₀, ‖g y‖ₑ ∂μ := by
  set M : ℝ := r + dist c c₀ + max R₀ 0
  have hM : 0 ≤ M := by positivity
  have hk_meas : Measurable fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  have heq_pot (x : E) : TauCeti.rieszPotential μ α g x =
      ∫⁻ y in ball c₀ R₀, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖g y‖ₑ ∂μ := by
    rw [TauCeti.rieszPotential_def, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ ball c₀ R₀
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, Function.notMem_support.mp (hy <| hsupp ·), eNorm_zero, mul_zero]
  have hrad (y : E) (hy : y ∈ ball c₀ R₀) :
      ∫⁻ x in ball c r, ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ ≤
        ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) * (M ^ α / α)) := by
    have hsub : ball c r ⊆ closedBall y M := fun x hx ↦ by
      rw [mem_ball] at hx hy; rw [mem_closedBall]; dsimp [M]
      have : dist c₀ y < max R₀ 0 := by rw [dist_comm]; exact hy.trans_le (le_max_left _ _)
      linarith [dist_triangle x c y, dist_triangle c c₀ y]
    have hsymm : ∀ x, ‖x - y‖ₑ = ‖y - x‖ₑ := fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
    have h1 : ∫⁻ x in ball c r, ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ ≤
        ∫⁻ x in closedBall y M, ‖y - x‖ₑ ^ (α - finrank ℝ E) ∂μ := by
      simp_rw [hsymm]; exact lintegral_mono_set hsub
    refine h1.trans_eq ?_
    rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by linarith) hM y,
      show (finrank ℝ E : ℝ) + (α - finrank ℝ E) = α by ring]
  calc ∫⁻ x in ball c r, TauCeti.rieszPotential μ α g x ∂μ
    _ = ∫⁻ y in ball c₀ R₀, ∫⁻ x in ball c r,
          ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖g y‖ₑ ∂μ ∂μ := by
        simp_rw [heq_pot]
        exact lintegral_lintegral_swap
          (hk_meas.aemeasurable.mul hg.aestronglyMeasurable.eNorm.restrict.comp_snd)
    _ = ∫⁻ y in ball c₀ R₀, (∫⁻ x in ball c r, ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ) * ‖g y‖ₑ ∂μ :=
        lintegral_congr fun _ ↦ lintegral_mul_const'' _ (by fun_prop)
    _ ≤ ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) *
          (M ^ α / α)) * ∫⁻ y in ball c₀ R₀, ‖g y‖ₑ ∂μ :=
        (setLIntegral_mono' measurableSet_ball fun y hy ↦ mul_le_mul_left (hrad y hy) _).trans_eq
          (lintegral_const_mul'' _ hg.aestronglyMeasurable.eNorm.restrict)

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]

section MeasureVariable

variable {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma ae_integrable_kernel_smul_and_locallyIntegrable {α : ℝ} (hα : 0 < α)
    (hαn : α < finrank ℝ E) {f : E → G} (hf : Integrable f μ)
    (hsupp : Bornology.IsBounded (Function.support f)) :
    (∀ᵐ x ∂μ, Integrable (fun y ↦ ‖x - y‖ ^ (α - finrank ℝ E) • f y) μ) ∧
      LocallyIntegrable (fun x ↦ ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) μ := by
  obtain ⟨R₀, hR₀⟩ := hsupp.subset_ball (0 : E)
  have htonelli (c : E) (r : ℝ) (hr : 0 ≤ r) :
      ∫⁻ x in ball c r, TauCeti.rieszPotential μ α f x ∂μ < ∞ :=
    (setLIntegral_rieszPotential_ball_le hα hf hR₀ c hr).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt hf.2))
  have hpot_meas := TauCeti.aemeasurable_rieszPotential (α := α) hf.aestronglyMeasurable.eNorm
  have hae_fin : ∀ᵐ x ∂μ, TauCeti.rieszPotential μ α f x < ∞ := by
    have h := (ae_restrict_iUnion_iff (fun N : ℕ ↦ ball (0 : E) (N + 1))
      (fun x ↦ TauCeti.rieszPotential μ α f x < ∞)).mpr fun N ↦
      ae_lt_top' hpot_meas.restrict (htonelli 0 (N + 1) (by positivity)).ne
    rwa [iUnion_ball_nat_succ, Measure.restrict_univ] at h
  refine ⟨?_, locallyIntegrable_iff.mpr fun K hK ↦ ?_⟩
  · filter_upwards [hae_fin] with x hx
    refine ⟨(by fun_prop : Measurable fun y : E ↦ ‖x - y‖ ^ (α - finrank ℝ E))
      |>.aestronglyMeasurable.smul hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]; rw [TauCeti.rieszPotential_def] at hx
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hx
    rw [eNorm_smul]; refine mul_le_mul_left ?_ _
    rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (sub_neg.mpr hαn).ne, eNorm_zero]; exact zero_le
    · rw [Real.eNorm_of_nonneg (by positivity), ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
  · obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : E)
    have hk_prod : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ ^ (α - finrank ℝ E) := by fun_prop
    refine IntegrableOn.mono_set ⟨(AEStronglyMeasurable.integral_prod_right'
      (hk_prod.aestronglyMeasurable.smul hf.aestronglyMeasurable.comp_snd)).restrict, ?_⟩ hKR
    rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_mono fun x ↦
      TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ α f x).trans_lt
      (lt_of_le_of_lt (lintegral_mono_set (ball_subset_ball (le_max_left R 0)))
        (htonelli 0 (max R 0) (le_max_right R 0)))

private lemma near_field_laverage_le {α : ℝ} (hα : 0 < α) (hαn : α < finrank ℝ E)
    {g : E → G} (hg_int : Integrable g μ) {c : E} {r : ℝ} (hr : 0 < r)
    (hsupp_near : Function.support g ⊆ ball c (2 * r)) :
    ⨍⁻ x in ball c r, ‖∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • g y ∂μ‖ₑ ∂μ ≤
      ENNReal.ofReal ((finrank ℝ E : ℝ) * 3 ^ α / α *
        2 ^ ((finrank ℝ E : ℝ) * (1 - ((finrank ℝ E : ℝ) / α)⁻¹))) *
          μ (ball (0 : E) 1) ^ (1 - ((finrank ℝ E : ℝ) / α)⁻¹) *
            eLpNorm g (ENNReal.ofReal ((finrank ℝ E : ℝ) / α)) μ := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := hα.trans hαn
  let p : ℝ := n / α
  have hp1 : 1 < p := (one_lt_div hα).mpr hαn
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_enn1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hω_top : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  -- Step 1: Apply Tonelli's Riesz-potential estimate on `ball c r` with `M = 3 * r`.
  have hton := setLIntegral_rieszPotential_ball_le hα hg_int hsupp_near c hr.le
  rw [dist_self, add_zero, max_eq_left (by positivity : 0 ≤ 2 * r),
    show r + 2 * r = 3 * r by ring] at hton
  -- Step 2: Bound `∫_{B(c, 2r)} ‖g‖ₑ` by `‖g‖_{L^p} * μ(B(c, 2r))^{1 - p⁻¹}` via Hölder.
  have hHolder : ∫⁻ y in ball c (2 * r), ‖g y‖ₑ ∂μ ≤
      eLpNorm g (ENNReal.ofReal p) μ * μ (ball c (2 * r)) ^ (1 - p⁻¹) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict (ball c (2 * r)))
      (f := g) (p := 1) (q := ENNReal.ofReal p) hp_enn1 hg_int.aestronglyMeasurable.restrict
    rw [eLpNorm_one_eq_lintegral_eNorm hg_int.aestronglyMeasurable.restrict,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_one, div_one, one_div,
      Measure.restrict_apply_univ] at h1
    exact h1.trans (mul_le_mul_left (eLpNorm_restrict_le _ _ _ _) _)
  -- Step 3: Cancel the scaling powers of `r` against `μ (ball c r)`.
  rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos μ c hr).ne' measure_ball_lt_top.ne]
  calc ∫⁻ x in ball c r, ‖∫ y, ‖x - y‖ ^ (α - n) • g y ∂μ‖ₑ ∂μ
    _ ≤ ENNReal.ofReal (n * μ.real (ball (0 : E) 1) * ((3 * r) ^ α / α)) *
          (eLpNorm g (ENNReal.ofReal p) μ * μ (ball c (2 * r)) ^ (1 - p⁻¹)) :=
        (lintegral_mono fun x ↦
          TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential μ α g x).trans
          (hton.trans (mul_le_mul_right hHolder _))
    _ = ENNReal.ofReal (n * 3 ^ α / α * 2 ^ (n * (1 - p⁻¹))) * μ (ball (0 : E) 1) ^ (1 - p⁻¹) *
          eLpNorm g (ENNReal.ofReal p) μ * μ (ball c r) := by
        have hs : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1.le)
        have hr_exp : r ^ α * ((2 * r) ^ n) ^ (1 - p⁻¹) = 2 ^ (n * (1 - p⁻¹)) * r ^ n := by
          rw [Real.mul_rpow zero_le_two hr.le, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hr.le, mul_left_comm, ← Real.rpow_add hr]
          congr 2; dsimp only [p]; field_simp [hn.ne', hα.ne']; ring
        have h2rn : ENNReal.ofReal ((2 * r) ^ finrank ℝ E) ^ (1 - p⁻¹) =
            ENNReal.ofReal (((2 * r) ^ n) ^ (1 - p⁻¹)) := by
          rw [← Real.rpow_natCast (2 * r),
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 2 * r) n)]
        rw [Measure.addHaar_ball_of_pos μ c (by positivity : 0 < 2 * r),
          Measure.addHaar_ball_of_pos μ c hr, ENNReal.mul_rpow_of_nonneg _ _ hs, h2rn,
          ← Real.rpow_natCast r]
        have hreal_part : ENNReal.ofReal (n * μ.real (ball (0 : E) 1) * ((3 * r) ^ α / α)) *
            ENNReal.ofReal (((2 * r) ^ n) ^ (1 - p⁻¹)) =
              ENNReal.ofReal (n * 3 ^ α / α * 2 ^ (n * (1 - p⁻¹))) *
                ENNReal.ofReal (r ^ n) * μ (ball (0 : E) 1) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            show n * μ.real (ball (0 : E) 1) * ((3 * r) ^ α / α) * ((2 * r) ^ n) ^ (1 - p⁻¹) =
              (n * 3 ^ α / α * (r ^ α * ((2 * r) ^ n) ^ (1 - p⁻¹))) * μ.real (ball (0 : E) 1) by
                rw [Real.mul_rpow (by norm_num) hr.le]; ring,
            hr_exp,
            show (n * 3 ^ α / α * (2 ^ (n * (1 - p⁻¹)) * r ^ n)) =
              (n * 3 ^ α / α * 2 ^ (n * (1 - p⁻¹))) * r ^ n by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ofReal_measureReal hω_top]
        calc ENNReal.ofReal (n * μ.real (ball (0 : E) 1) * ((3 * r) ^ α / α)) *
              (eLpNorm g (ENNReal.ofReal p) μ *
                (ENNReal.ofReal (((2 * r) ^ n) ^ (1 - p⁻¹)) * μ (ball (0 : E) 1) ^ (1 - p⁻¹)))
          _ = (ENNReal.ofReal (n * μ.real (ball (0 : E) 1) * ((3 * r) ^ α / α)) *
                ENNReal.ofReal (((2 * r) ^ n) ^ (1 - p⁻¹))) *
                  μ (ball (0 : E) 1) ^ (1 - p⁻¹) * eLpNorm g (ENNReal.ofReal p) μ := by ring
          _ = ENNReal.ofReal (n * 3 ^ α / α * 2 ^ (n * (1 - p⁻¹))) * μ (ball (0 : E) 1) ^ (1 - p⁻¹)
                * eLpNorm g (ENNReal.ofReal p) μ * (ENNReal.ofReal (r ^ n) * μ (ball (0 : E) 1)) :=
              by rw [hreal_part]; ring

private lemma far_field_enorm_sub_le [Nontrivial E] {α : ℝ} (hα : 0 < α) (hαn : α < finrank ℝ E)
    {g : E → G} (hg : MemLp g (ENNReal.ofReal ((finrank ℝ E : ℝ) / α)) μ) (hg_int : Integrable g μ)
    {c x : E} {r : ℝ} (hx : x ∈ ball c r)
    (hsupp_far : Disjoint (Function.support g) (ball c (2 * r))) :
    ‖(∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • g y ∂μ) -
        ∫ y, ‖c - y‖ ^ (α - finrank ℝ E) • g y ∂μ‖ₑ ≤
      ENNReal.ofReal (((finrank ℝ E : ℝ) - α) * 2 ^ (1 + (finrank ℝ E : ℝ) - α)) *
        (μ (ball (0 : E) 1) * ENNReal.ofReal
          (2 ^ (finrank ℝ E : ℝ) / (1 - 2 ^ (-((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α)))) *
            2 ^ (-((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - α))))) ^
              (((finrank ℝ E : ℝ) - α) / (finrank ℝ E : ℝ)) *
          eLpNorm g (ENNReal.ofReal ((finrank ℝ E : ℝ) / α)) μ := by
  have hr : 0 < r := pos_of_mem_ball hx
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := hα.trans hαn
  let p : ℝ := n / α; let p' : ℝ := n / (n - α)
  have hp0 : 0 < p := zero_lt_one.trans ((one_lt_div hα).mpr hαn)
  have hp'1 : 1 < p' := (one_lt_div (sub_pos.mpr hαn)).mpr (sub_lt_self n hα)
  have hp'0 : 0 < p' := zero_lt_one.trans hp'1
  have hpq : p'.HolderConjugate p := Real.holderConjugate_iff.mpr
    ⟨hp'1, by dsimp only [p, p']; field_simp [hn.ne']; ring⟩
  -- Step 1: Establish integrability of the two kernel integrals and pointwise MVT difference bound.
  have hint_x : Integrable (fun y ↦ ‖x - y‖ ^ (α - n) • g y) μ :=
    integrable_far_kernel_smul hαn.le hg_int hr
      (hsupp_far.mono_right fun y hy ↦ by rw [mem_ball] at hx hy ⊢; linarith [dist_triangle y x c])
  have hint_c : Integrable (fun y ↦ ‖c - y‖ ^ (α - n) • g y) μ :=
    integrable_far_kernel_smul hαn.le hg_int (by positivity) hsupp_far
  let K : E → ℝ≥0∞ := (ball c (2 * r))ᶜ.indicator fun y ↦ ENNReal.ofReal (‖c - y‖ ^ (α - n - 1))
  have hK_meas : Measurable K :=
    (by fun_prop : Measurable fun y : E ↦ ENNReal.ofReal (‖c - y‖ ^ (α - n - 1))).indicator
      measurableSet_ball.compl
  have hpt (y : E) : ‖(‖x - y‖ ^ (α - n) - ‖c - y‖ ^ (α - n)) • g y‖ₑ ≤
      ENNReal.ofReal ((n - α) * 2 ^ (1 + n - α) * r) * (K y * ‖g y‖ₑ) := by
    by_cases hy : g y = 0
    · simp [hy]
    · have hy_out : y ∉ ball c (2 * r) := fun h ↦ hsupp_far.le_bot ⟨hy, h⟩
      have hmvt := abs_rpow_sub_rpow_le (sub_neg.mpr hαn) hx hy_out
      rw [show -(α - n) = n - α by ring, show 1 - (α - n) = 1 + n - α by ring] at hmvt
      have hK_eq : K y = ENNReal.ofReal (‖c - y‖ ^ (α - n - 1)) := indicator_of_mem hy_out _
      rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, hK_eq, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hmvt) _
  -- Step 2: Estimate the `L^{p'}` norm of the difference kernel `K` via dyadic shell summation.
  have htail : (∫⁻ y, K y ^ p' ∂μ) ^ (1 / p') ≤
      ENNReal.ofReal r⁻¹ * (μ (ball (0 : E) 1) * ENNReal.ofReal
        (2 ^ n / (1 - 2 ^ (-p')) * 2 ^ (-p'))) ^ ((n - α) / n) := by
    have hK_pow (y : E) : K y ^ p' = (ball c (2 * r))ᶜ.indicator
        (fun z ↦ ENNReal.ofReal (dist z c ^ (-(n + p')))) y := by
      by_cases hy : y ∈ (ball c (2 * r))ᶜ
      · have hK_eq : K y = ENNReal.ofReal (‖c - y‖ ^ (α - n - 1)) := indicator_of_mem hy _
        rw [hK_eq, indicator_of_mem hy,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp'0.le,
          ← Real.rpow_mul (norm_nonneg _), dist_eq_norm, norm_sub_rev c y]
        congr 2; have hna : n - α ≠ 0 := (sub_pos.mpr hαn).ne'
        dsimp only [p']; field_simp [hna]; ring
      · simp [K, hy, ENNReal.zero_rpow_of_pos hp'0]
    have hae_compl : ((ball c (2 * r))ᶜ : Set E) =ᵐ[μ] {z : E | 2 * r < dist z c} := by
      filter_upwards [μ.addHaar_closedBall_ae_eq_ball c (2 * r)] with z hz
      exact ⟨fun hz_out ↦ not_le.mp fun hle ↦ hz_out (hz.mp (mem_closedBall.mpr hle)),
        fun hgt hz_in ↦ hgt.not_ge (mem_closedBall.mp (hz.mpr hz_in))⟩
    have hdist_le := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (y := c) (μ := μ)
      (A := μ (ball (0 : E) 1)) (n := n) (s := n + p') (R := 2 * r)
      (fun ρ hρ ↦ by
        rw [Measure.addHaar_ball_of_pos μ c ((by positivity : 0 < 2 * r).trans hρ),
          mul_comm, Real.rpow_natCast]) (by linarith) (by positivity)
    rw [show n - (n + p') = -p' by ring] at hdist_le
    simp_rw [hK_pow]
    rw [lintegral_indicator measurableSet_ball.compl, setLIntegral_congr hae_compl]
    refine (ENNReal.rpow_le_rpow hdist_le (by positivity)).trans_eq ?_
    have h12 : 0 < 1 - (2 : ℝ) ^ (-p') :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hp'0))
    have hr_rpow : ENNReal.ofReal (r ^ (-p')) ^ (1 / p') = ENNReal.ofReal r⁻¹ := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr (-p')),
        ← Real.rpow_mul hr.le, show -p' * (1 / p') = -1 by field_simp [hp'0.ne'], Real.rpow_neg_one]
    rw [Real.mul_rpow zero_le_two hr.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
      ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hr_rpow,
      show 1 / p' = (n - α) / n by dsimp only [p']; field_simp [hn.ne'], mul_comm]
  -- Step 3: Apply Hölder's inequality and cancel `r` against `r⁻¹`.
  have hLp_g : (∫⁻ y, ‖g y‖ₑ ^ p ∂μ) ^ (1 / p) = eLpNorm g (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  calc ‖(∫ y, ‖x - y‖ ^ (α - n) • g y ∂μ) - ∫ y, ‖c - y‖ ^ (α - n) • g y ∂μ‖ₑ
    _ ≤ ∫⁻ y, ‖(‖x - y‖ ^ (α - n) - ‖c - y‖ ^ (α - n)) • g y‖ₑ ∂μ := by
        rw [← integral_sub hint_x hint_c,
          integral_congr_ae (.of_forall fun y ↦ (sub_smul _ _ _).symm)]
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ENNReal.ofReal ((n - α) * 2 ^ (1 + n - α) * r) * ∫⁻ y, (K * fun z ↦ ‖g z‖ₑ) y ∂μ :=
        (lintegral_mono hpt).trans_eq
          (lintegral_const_mul'' _ (hK_meas.aemeasurable.mul hg.aestronglyMeasurable.eNorm))
    _ ≤ ENNReal.ofReal ((n - α) * 2 ^ (1 + n - α) * r) *
          ((ENNReal.ofReal r⁻¹ * (μ (ball (0 : E) 1) * ENNReal.ofReal
            (2 ^ n / (1 - 2 ^ (-p')) * 2 ^ (-p'))) ^ ((n - α) / n)) *
              eLpNorm g (ENNReal.ofReal p) μ) := by
        refine mul_le_mul_right ((ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hK_meas.aemeasurable
          hg.aestronglyMeasurable.eNorm).trans ?_) _
        rw [← hLp_g]; exact mul_le_mul_left htail _
    _ = ENNReal.ofReal ((n - α) * 2 ^ (1 + n - α)) *
          (μ (ball (0 : E) 1) * ENNReal.ofReal
            (2 ^ n / (1 - 2 ^ (-p')) * 2 ^ (-p'))) ^ ((n - α) / n) *
              eLpNorm g (ENNReal.ofReal p) μ := by
        have hcr : ENNReal.ofReal ((n - α) * 2 ^ (1 + n - α) * r) * ENNReal.ofReal r⁻¹ =
            ENNReal.ofReal ((n - α) * 2 ^ (1 + n - α)) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
        rw [← mul_assoc, ← mul_assoc, hcr]

end MeasureVariable

section CompleteSpaceTarget

variable [CompleteSpace G]

/-- **Stein–Zygmund critical `L^{n / α} → BMO` theorem (`bmoSeminorm` bound)**: for `0 < α < n` on a
finite-dimensional real normed space `E` with additive Haar measure `μ` and any real Banach space
`G`, there exists `C : ℝ≥0` with `0 < C` depending only on `μ` and `α` such that for every
`f : E → G` in `L^{n / α}(μ)` of bounded support, `u x = ∫ y, ‖x - y‖ ^ (α - n) • f y ∂μ` satisfies
`TauCeti.bmoSeminorm u μ ≤ C * eLpNorm f (ENNReal.ofReal (n / α)) μ`. -/
theorem exists_bmoSeminorm_rieszPotential_le (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hαn : α < finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : E → G}, MemLp f (ENNReal.ofReal ((finrank ℝ E : ℝ) / α)) μ →
      Bornology.IsBounded (Function.support f) →
        TauCeti.bmoSeminorm (fun x ↦ ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) μ ≤
          C * eLpNorm f (ENNReal.ofReal ((finrank ℝ E : ℝ) / α)) μ := by
  -- Step 1: Assemble the finite near-field and far-field constants `C₁, C₂` into `C : ℝ≥0`.
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := hα.trans hαn
  have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.cast_pos.mp hn)
  let p : ℝ := n / α; let p' : ℝ := n / (n - α)
  have hp1 : 1 < p := (one_lt_div hα).mpr hαn
  have hp_enn1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hω₀ : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hω_top : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  let C₁ : ℝ≥0∞ :=
    ENNReal.ofReal (n * 3 ^ α / α * 2 ^ (n * (1 - p⁻¹))) * μ (ball (0 : E) 1) ^ (1 - p⁻¹)
  let C₂ : ℝ≥0∞ := ENNReal.ofReal ((n - α) * 2 ^ (1 + n - α)) *
    (μ (ball (0 : E) 1) * ENNReal.ofReal (2 ^ n / (1 - 2 ^ (-p')) * 2 ^ (-p'))) ^ ((n - α) / n)
  have hK_top : 2 * (C₁ + C₂) + 1 ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) <| ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_ne_zero hω₀ hω_top),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top
         (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (sub_pos.mpr hαn).le hn.le)
           (ENNReal.mul_ne_top hω_top ENNReal.ofReal_ne_top))⟩, ENNReal.one_ne_top⟩
  refine ⟨(2 * (C₁ + C₂) + 1).toNNReal,
    ENNReal.toNNReal_pos (zero_lt_one.trans_le le_add_self).ne' hK_top, fun {f} hf hsupp ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK_top]
  refine (?_ : TauCeti.bmoSeminorm _ μ ≤ 2 * (C₁ + C₂) * _).trans
    (mul_le_mul_left le_self_add _)
  -- Step 2: Obtain local integrability of `u` and decompose `f = f₁ + f₂` relative to `B(c, 2r)`.
  have hf_int : Integrable f μ := integrable_of_memLp_of_isBounded_support hp_enn1 hf hsupp
  obtain ⟨-, hu_loc⟩ := ae_integrable_kernel_smul_and_locallyIntegrable hα hαn hf_int hsupp
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.mpr hr]
  let f₁ : E → G := (ball c (2 * r)).indicator f
  let f₂ : E → G := (ball c (2 * r))ᶜ.indicator f
  have hf₁_int : Integrable f₁ μ := hf_int.indicator measurableSet_ball
  have hf₂_int : Integrable f₂ μ := hf_int.indicator measurableSet_ball.compl
  have h_compl_meas : MeasurableSet ((ball c (2 * r))ᶜ : Set E) := measurableSet_ball.compl
  have hf₂_lp : MemLp f₂ (ENNReal.ofReal p) μ :=
    memLp_iff.mpr ((eLpNorm_mono_eNorm (hf.aestronglyMeasurable.indicator h_compl_meas) fun y ↦ by
      by_cases hy : y ∈ (ball c (2 * r))ᶜ <;> simp [hy]).trans_lt hf.eLpNorm_lt_top)
  have hf₁_supp : Function.support f₁ ⊆ ball c (2 * r) := support_indicator_subset
  have hf₂_disj : Disjoint (Function.support f₂) (ball c (2 * r)) :=
    disjoint_left.mpr fun _ hy hmem ↦ (support_indicator_subset hy) hmem
  let u : E → G := fun x ↦ ∫ y, ‖x - y‖ ^ (α - n) • f y ∂μ
  let u₁ : E → G := fun x ↦ ∫ y, ‖x - y‖ ^ (α - n) • f₁ y ∂μ
  let u₂ : E → G := fun x ↦ ∫ y, ‖x - y‖ ^ (α - n) • f₂ y ∂μ
  let a_B : G := ∫ y, ‖c - y‖ ^ (α - n) • f₂ y ∂μ
  obtain ⟨hae_int₁, hu₁_loc⟩ := ae_integrable_kernel_smul_and_locallyIntegrable hα hαn hf₁_int
    ((Metric.isBounded_ball (x := c) (r := 2 * r)).subset hf₁_supp)
  have hae_split : ∀ᵐ x ∂μ.restrict (ball c r), u x = u₁ x + u₂ x := by
    filter_upwards [ae_restrict_of_ae hae_int₁, ae_restrict_mem measurableSet_ball] with x hx₁ hxB
    have hx₂ : Integrable (fun y ↦ ‖x - y‖ ^ (α - n) • f₂ y) μ :=
      integrable_far_kernel_smul hαn.le hf₂_int hr
        (hf₂_disj.mono_right fun y hy ↦ by
          rw [mem_ball] at hxB hy ⊢; linarith [dist_triangle y x c])
    dsimp only [u, u₁, u₂]; rw [← integral_add hx₁ hx₂]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    have hf_sum : f y = f₁ y + f₂ y := by by_cases hy : y ∈ ball c (2 * r) <;> simp [f₁, f₂, hy]
    rw [hf_sum, smul_add]
  -- Step 3: Bound the near-field average of `u₁` and the far-field oscillation of `u₂`.
  have hnear_avg : ⨍⁻ x in ball c r, ‖u₁ x‖ₑ ∂μ ≤ C₁ * eLpNorm f (ENNReal.ofReal p) μ := by
    dsimp only [C₁, p, n, u₁]
    exact (near_field_laverage_le hα hαn hf₁_int hr hf₁_supp).trans <|
      mul_le_mul_right (eLpNorm_mono_eNorm hf₁_int.aestronglyMeasurable fun y ↦ by
        by_cases hy : y ∈ ball c (2 * r) <;> simp [f₁, hy]) _
  have hfar_avg : ⨍⁻ x in ball c r, ‖u₂ x - a_B‖ₑ ∂μ ≤ C₂ * eLpNorm f (ENNReal.ofReal p) μ := by
    refine (laverage_le_essSup _).trans (essSup_le_of_ae_le _ ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    refine (far_field_enorm_sub_le hα hαn hf₂_lp hf₂_int hx hf₂_disj).trans
      (mul_le_mul_right (eLpNorm_mono_eNorm hf₂_int.aestronglyMeasurable fun y ↦ by
        by_cases hy : y ∈ (ball c (2 * r))ᶜ <;> simp [f₂, hy]) _)
  -- Step 4: Center the mean oscillation of `u` at `a_B` and combine the near- and far-field bounds.
  have hu_on : IntegrableOn u (ball c r) μ :=
    (hu_loc.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  calc ⨍⁻ x in ball c r, ‖u x - ⨍ z in ball c r, u z ∂μ‖ₑ ∂μ
    _ ≤ 2 * ⨍⁻ x in ball c r, ‖u x - a_B‖ₑ ∂μ :=
        TauCeti.setLAverage_enorm_sub_setAverage_le hu_on a_B
    _ ≤ 2 * ⨍⁻ x in ball c r, (‖u₁ x‖ₑ + ‖u₂ x - a_B‖ₑ) ∂μ := by
        refine mul_le_mul_right (laverage_mono_ae ?_) 2
        filter_upwards [hae_split] with x hx; rw [hx, add_sub_assoc]; exact eNorm_add_le _ _
    _ = 2 * (⨍⁻ x in ball c r, ‖u₁ x‖ₑ ∂μ + ⨍⁻ x in ball c r, ‖u₂ x - a_B‖ₑ ∂μ) := by
        rw [setLAverage_eq, setLAverage_eq, setLAverage_eq,
          lintegral_add_left' hu₁_loc.aestronglyMeasurable.eNorm.restrict, ENNReal.add_div]
    _ ≤ 2 * (C₁ + C₂) * eLpNorm f (ENNReal.ofReal p) μ :=
        (mul_le_mul_right (add_le_add hnear_avg hfar_avg) 2).trans_eq (by ring)

/-- **Stein–Zygmund critical `L^{n / α} → BMO` membership theorem**: under the hypotheses of
`PaperLib.MeasureTheory.exists_bmoSeminorm_rieszPotential_le`, the Bochner Riesz potential
`x ↦ ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ` belongs to `TauCeti.MemBMO · μ`. -/
theorem memBMO_rieszPotential_of_memLp {μ : Measure E} [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α)
    (hαn : α < finrank ℝ E) {f : E → G}
    (hf : MemLp f (ENNReal.ofReal ((finrank ℝ E : ℝ) / α)) μ)
    (hsupp : Bornology.IsBounded (Function.support f)) :
    TauCeti.MemBMO (fun x ↦ ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f y ∂μ) μ := by
  have hf_int : Integrable f μ := integrable_of_memLp_of_isBounded_support
    (ENNReal.one_le_ofReal.mpr ((one_lt_div hα).mpr hαn).le) hf hsupp
  obtain ⟨-, hu_loc⟩ := ae_integrable_kernel_smul_and_locallyIntegrable hα hαn hf_int hsupp
  obtain ⟨C, -, hC⟩ := exists_bmoSeminorm_rieszPotential_le (G := G) μ hα hαn
  exact TauCeti.memBMO_iff.mpr ⟨hu_loc,
    (hC hf hsupp).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)⟩

end CompleteSpaceTarget

end SteinZygmund

/-! ### 2. Examples on `ℝ` -/

section Examples

/-- For order `α = 2⁻¹` on `ℝ`, `f = (ball 0 1).indicator 1` has strictly positive finite centered
fractional maximal value at the origin (`0 < M_{volume, 1/2} f 0 < ∞`). -/
theorem fractionalMaximalFunction_indicator_ball_real_pos_lt_top :
    0 < fractionalMaximalFunction volume (2⁻¹ : ℝ) ((ball 0 1).indicator (1 : ℝ → ℝ)) 0 ∧
      fractionalMaximalFunction volume (2⁻¹ : ℝ) ((ball 0 1).indicator (1 : ℝ → ℝ)) 0 < ∞ := by
  let f : ℝ → ℝ := (ball (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  refine ⟨?_, (fractionalMaximalFunction_le_rieszPotential volume
    (by simp only [Module.finrank_self, Nat.cast_one]; norm_num) f 0).trans_lt ?_⟩
  · have havg : ⨍⁻ y in ball (0 : ℝ) 1, ‖f y‖ₑ ∂volume = 1 := by
      have hcongr : ∀ y ∈ ball (0 : ℝ) 1, ‖f y‖ₑ = 1 := fun y hy ↦ by simp [f, hy]
      rw [setLAverage_congr_fun measurableSet_ball hcongr,
        setLAverage_const (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne]
    exact lt_of_lt_of_le (by simp [havg])
      (mul_setLAverage_le_fractionalMaximalFunction volume (2⁻¹ : ℝ) f 0 one_pos)
  · refine ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (measure_ball_pos volume 0 one_pos)) ?_
    have hpot_le : TauCeti.rieszPotential volume (2⁻¹ : ℝ) f 0 ≤
        ∫⁻ y in closedBall (0 : ℝ) 1, ‖(0 : ℝ) - y‖ₑ ^ ((2⁻¹ : ℝ) - finrank ℝ ℝ) ∂volume := by
      rw [TauCeti.rieszPotential_def, ← lintegral_indicator measurableSet_closedBall]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ ball (0 : ℝ) 1
      · simp [f, hy, ball_subset_closedBall hy]
      · simp [f, hy]
    exact hpot_le.trans_lt <| by
      rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow
        (by simp only [Module.finrank_self, Nat.cast_one]; norm_num) zero_le_one 0]
      exact ENNReal.ofReal_lt_top

/-- For order `α = 2⁻¹` on `ℝ`, the bounded constant function `1` has infinite fractional maximal
function everywhere (`M_{volume, 1/2} 1 x = ∞`), showing the necessity of `α * p < finrank ℝ E`. -/
theorem fractionalMaximalFunction_const_one_real_eq_top (x : ℝ) :
    fractionalMaximalFunction volume (2⁻¹ : ℝ) (fun _ : ℝ ↦ (1 : ℝ)) x = ∞ := by
  refine eq_top_iff.mpr (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨c, hlt_c, hc_top⟩ := exists_between hlt
  let R : ℝ := (c.toReal + 1) ^ (2 : ℝ)
  have hR_pos : 0 < R := by positivity
  have havg : ⨍⁻ _ in ball x R, ‖(1 : ℝ)‖ₑ ∂volume = 1 := by
    simpa using setLAverage_const (measure_ball_pos volume x hR_pos).ne'
      measure_ball_lt_top.ne (1 : ℝ≥0∞)
  have hval : ENNReal.ofReal (R ^ (2⁻¹ : ℝ)) * ⨍⁻ _ in ball x R, ‖(1 : ℝ)‖ₑ ∂volume =
      ENNReal.ofReal (c.toReal + 1) := by
    rw [havg, mul_one]; congr 1; dsimp only [R]
    rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * 2⁻¹ = 1 by norm_num, Real.rpow_one]
  have hle : ENNReal.ofReal (c.toReal + 1) ≤ c := hval ▸
    (mul_setLAverage_le_fractionalMaximalFunction volume (2⁻¹ : ℝ)
      (fun _ : ℝ ↦ (1 : ℝ)) x hR_pos).trans hlt_c.le
  have hgt : c < ENNReal.ofReal (c.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hc_top.ne,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hc_top.ne one_ne_zero
  exact hgt.not_ge hle

/-- For `α = 2⁻¹` on `ℝ`, there exists a nonzero bounded-support function `f ∈ L^2(ℝ)` whose
Bochner Riesz potential belongs to `TauCeti.MemBMO · volume`. -/
theorem exists_memBMO_rieszPotential_real :
    ∃ f : ℝ → ℝ, MemLp f (ENNReal.ofReal ((finrank ℝ ℝ : ℝ) / (2⁻¹ : ℝ))) volume ∧
      Bornology.IsBounded (Function.support f) ∧ ¬(f =ᵐ[volume] 0) ∧
      TauCeti.MemBMO (fun x ↦ ∫ y, ‖x - y‖ ^ ((2⁻¹ : ℝ) - finrank ℝ ℝ) • f y ∂volume) volume := by
  let B : Set ℝ := ball 0 1
  have hB_meas : MeasurableSet B := measurableSet_ball
  let f : ℝ → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  have hf_lp : MemLp f (ENNReal.ofReal ((finrank ℝ ℝ : ℝ) / (2⁻¹ : ℝ))) volume :=
    memLp_indicator_const _ hB_meas.nullMeasurableSet (1 : ℝ) (.inr (by simp [B]))
  have hf_supp : Bornology.IsBounded (Function.support f) :=
    (Metric.isBounded_ball (x := (0 : ℝ)) (r := 1)).subset support_indicator_subset
  have hf_ne0 : ¬(f =ᵐ[volume] 0) := fun hae ↦
    (measure_ball_pos volume (0 : ℝ) one_pos).ne' <|
      measure_mono_null (fun x (hx : x ∈ B) ↦ by simp [f, hx]) (ae_iff.mp hae)
  exact ⟨f, hf_lp, hf_supp, hf_ne0, memBMO_rieszPotential_of_memLp (by norm_num)
    (by simp only [Module.finrank_self, Nat.cast_one]; norm_num) hf_lp hf_supp⟩

end Examples

end PaperLib.MeasureTheory
