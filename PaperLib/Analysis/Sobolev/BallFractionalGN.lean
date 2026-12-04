/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Fractional Gagliardo--Nirenberg Inequality on Balls

This module establishes the uniform interior-ball geometry of two-ball intersections and the
scale-invariant spatial fractional Gagliardo--Nirenberg inequality on open balls `B_ρ(x₀)` over any
finite-dimensional nontrivial real normed space `E` equipped with an additive Haar measure `μ`.

All results hold under standard Lean axioms uniformly across every spatial dimension
`d = Module.finrank ℝ E ≥ 1`, every fractional order `s > 0`, and every integrability exponent
`1 ≤ p < ∞` — covering the subcritical (`s * p < d`), critical (`s * p = d`), and supercritical
(`s * p > d`) regimes simultaneously. The spatial inequality is proved by optimizing a pointwise
ball-average oscillation bound over the intersection radius `r ∈ (0, ρ]`, using an explicit
interior-ball inclusion for `B_r(x) ∩ B_ρ(x₀)` (Strömqvist 2019; Ding--Zhang--Zhou 2021).

## Main declarations

* `MeasureTheory.ball_subset_ball_inter_ball`: interior ball of radius `r / 2` contained in
  `B_r(x) ∩ B_ρ(x₀)` for `x ∈ B_ρ(x₀)` and `0 < r ≤ ρ`.
* `MeasureTheory.measure_ball_inter_ball_ge`: uniform Haar measure lower bound
  `((r / (2 * ρ)) ^ d) * μ (B_ρ(x₀)) ≤ μ (B_r(x) ∩ B_ρ(x₀))`.
* `MeasureTheory.exists_ball_fractionalGagliardoNirenberg_lintegral`: extended-nonnegative
  spatial fractional Gagliardo--Nirenberg inequality on `B_ρ(x₀)` for any `AEMeasurable`
  function `v`.
* `MeasureTheory.exists_ball_fractionalGagliardoNirenberg`: real-valued spatial fractional
  Gagliardo--Nirenberg inequality on `B_ρ(x₀)`, yielding both `IntegrableOn` at exponent
  `p * (1 + 2 * s / d)` and the scale-invariant `setAverage` estimate.
* `MeasureTheory.exists_ball_fractionalGagliardoNirenberg_const_witness`: concrete non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)` confirming joint hypothesis satisfiability and strict
  positivity of the boosted `L^q` average.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set
open scoped ENNReal NNReal

/-! ### Section 1: Ball-Intersection Geometry -/

section BallGeometry

/-- For any `x ∈ B_ρ(x₀)` and `0 < r ≤ ρ`, the open ball of radius `r / 2` centered at
`(1 - r / (2 * ρ)) • (x - x₀) + x₀` lies inside `B_r(x) ∩ B_ρ(x₀)`. -/
theorem ball_subset_ball_inter_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ x : E} {ρ r : ℝ} (hx : x ∈ Metric.ball x₀ ρ) (hr : 0 < r) (hrρ : r ≤ ρ) :
    Metric.ball ((1 - r / (2 * ρ)) • (x - x₀) + x₀) (r / 2) ⊆
      Metric.ball x r ∩ Metric.ball x₀ ρ := by
  have hx_lt : ‖x - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hρ : 0 < ρ := (norm_nonneg (x - x₀)).trans_lt hx_lt
  set c : E := (1 - r / (2 * ρ)) • (x - x₀) + x₀
  have hfrac_pos : 0 < r / (2 * ρ) := div_pos hr (by positivity)
  have hcoef_pos : 0 < 1 - r / (2 * ρ) := by
    have hle : r / (2 * ρ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hcx : ‖c - x‖ < r / 2 := by
    have hsub : c - x = -(r / (2 * ρ)) • (x - x₀) := by
      simp only [c, sub_smul, one_smul, neg_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hfrac_pos]
    exact (mul_lt_mul_of_pos_left hx_lt hfrac_pos).trans_eq (by field_simp [hρ.ne'])
  have hcx₀ : ‖c - x₀‖ < ρ - r / 2 := by
    have hsub : c - x₀ = (1 - r / (2 * ρ)) • (x - x₀) := by simp only [c, add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hcoef_pos]
    exact (mul_lt_mul_of_pos_left hx_lt hcoef_pos).trans_eq (by field_simp [hρ.ne'])
  intro y hy
  have hyc : ‖y - c‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    linarith [show ‖y - x‖ ≤ ‖y - c‖ + ‖c - x‖ by
      simpa [sub_add_sub_cancel] using norm_add_le (y - c) (c - x)]
  · rw [Metric.mem_ball, dist_eq_norm]
    linarith [show ‖y - x₀‖ ≤ ‖y - c‖ + ‖c - x₀‖ by
      simpa [sub_add_sub_cancel] using norm_add_le (y - c) (c - x₀)]

/-- Uniform additive Haar measure lower bound for the intersection of two balls
`B_r(x) ∩ B_ρ(x₀)` when `x ∈ B_ρ(x₀)` and `0 < r ≤ ρ`. -/
theorem measure_ball_inter_ball_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {x₀ x : E} {ρ r : ℝ} (hx : x ∈ Metric.ball x₀ ρ) (hr : 0 < r) (hrρ : r ≤ ρ) :
    ENNReal.ofReal ((r / (2 * ρ)) ^ Module.finrank ℝ E) * μ (Metric.ball x₀ ρ) ≤
      μ (Metric.ball x r ∩ Metric.ball x₀ ρ) := by
  have hx_lt : ‖x - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hρ : 0 < ρ := (norm_nonneg (x - x₀)).trans_lt hx_lt
  refine le_trans ?_ (measure_mono (ball_subset_ball_inter_ball hx hr hrρ))
  rw [μ.addHaar_ball_of_pos _ (half_pos hr), μ.addHaar_ball_of_pos x₀ hρ, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have hmul : (r / (2 * ρ)) ^ Module.finrank ℝ E * ρ ^ Module.finrank ℝ E =
      (r / 2) ^ Module.finrank ℝ E := by rw [← mul_pow]; congr 1; field_simp [hρ.ne']
  rw [hmul]

end BallGeometry

/-! ### Section 2: Spatial Fractional Gagliardo--Nirenberg Inequality on Balls -/

section SpatialGagliardoNirenberg

private lemma setAverage_nonneg' {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} {s : Set α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ ⨍ x in s, f x ∂μ₀ := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hf)

private lemma laverage_le_laverage_rpow_of_one_le {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} {s : Set α} (hs0 : μ₀ s ≠ 0) (hs_top : μ₀ s ≠ ⊤)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ₀.restrict s)) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ y in s, f y ∂μ₀) / μ₀ s ≤ ((∫⁻ y in s, f y ^ q ∂μ₀) / μ₀ s) ^ (1 / q) := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  · set q' : ℝ := q / (q - 1)
    have hqq' : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq1).mpr rfl
    have h1 : (∫⁻ y in s, f y ∂μ₀) ≤ (∫⁻ y in s, f y ^ q ∂μ₀) ^ (1 / q) * (μ₀ s) ^ (1 / q') := by
      simpa only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
        Measure.restrict_apply_univ] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq (μ₀.restrict s) hqq' hf aemeasurable_const
          (g := fun _ ↦ (1 : ℝ≥0∞))
    have hpow : (μ₀ s) ^ (1 / q') / μ₀ s = ((μ₀ s)⁻¹) ^ (1 / q) := by
      have hexp : 1 / q' + (-1 : ℝ) = -(1 / q) := by
        have h := hqq'.inv_add_inv_eq_one; simp only [one_div]; linarith
      rw [ENNReal.div_eq_inv_mul, mul_comm, ← ENNReal.rpow_neg_one,
        ← ENNReal.rpow_add _ _ hs0 hs_top, hexp, ← ENNReal.rpow_mul]; simp
    calc
      (∫⁻ y in s, f y ∂μ₀) / μ₀ s ≤
          ((∫⁻ y in s, f y ^ q ∂μ₀) ^ (1 / q) * (μ₀ s) ^ (1 / q')) / μ₀ s :=
        ENNReal.div_le_div_right h1 _
      _ = (∫⁻ y in s, f y ^ q ∂μ₀) ^ (1 / q) * ((μ₀ s) ^ (1 / q') / μ₀ s) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ = ((∫⁻ y in s, f y ^ q ∂μ₀) / μ₀ s) ^ (1 / q) := by
        rw [hpow, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.div_eq_inv_mul,
          mul_comm]

private lemma ball_inter_laverage_l2_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {x₀ x : E} (hx : x ∈ Metric.ball x₀ ρ)
    {v : E → ℝ} (hv : AEMeasurable v (μ.restrict (Metric.ball x₀ ρ))) :
    let d : ℕ := Module.finrank ℝ E
    let B : Set E := Metric.ball x₀ ρ
    let S : Set E := Metric.ball x (θ * ρ) ∩ B
    (∫⁻ y in S, ENNReal.ofReal |v y| ∂μ) / μ S ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ENNReal.ofReal (θ ^ (-(d : ℝ) / 2)) *
        ((∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ B) ^ ((1 : ℝ) / 2) := by
  intro d B S
  have hB0 : μ B ≠ 0 := (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)).ne'
  have hB_top : μ B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hS_ge : ENNReal.ofReal ((θ / 2) ^ d) * μ B ≤ μ S := by
    have hdiv : θ * ρ / (2 * ρ) = θ / 2 := by field_simp [hρ.ne']
    simpa only [hdiv] using measure_ball_inter_ball_ge (μ := μ) hx (mul_pos hθ0 hρ)
      (mul_le_of_le_one_left hρ.le hθ1)
  have hS0 : μ S ≠ 0 :=
    ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hB0).trans_le hS_ge).ne'
  have hS_top : μ S ≠ ⊤ := ne_top_of_le_ne_top hB_top (measure_mono Set.inter_subset_right)
  have hvS : AEMeasurable (fun y ↦ ENNReal.ofReal |v y|) (μ.restrict S) := by
    simpa only [Real.norm_eq_abs] using
      (hv.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)).norm.ennreal_ofReal
  have hL2 := laverage_le_laverage_rpow_of_one_le hS0 hS_top hvS (q := (2 : ℝ)) (by norm_num)
  have hsq : (fun y ↦ ENNReal.ofReal |v y| ^ (2 : ℝ)) = fun y ↦ ENNReal.ofReal (|v y| ^ 2) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two]
  rw [hsq] at hL2
  have hratio : μ B / μ S ≤ ENNReal.ofReal (2 ^ d * θ ^ (-(d : ℝ))) := by
    have h1 : μ B / μ S ≤ (ENNReal.ofReal ((θ / 2) ^ d))⁻¹ := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hS0) (Or.inl hS_top),
        ← ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal ((θ / 2) ^ d))
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
        ← mul_assoc, ENNReal.mul_inv_cancel
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_mul]
      exact hS_ge
    refine h1.trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; rw [div_pow, inv_div, div_eq_mul_inv, ← Real.rpow_natCast θ d, Real.rpow_neg hθ0.le]
  have hmono : (∫⁻ y in S, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ S ≤
      (μ B / μ S) * ((∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ B) := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    have hcancel : (μ S)⁻¹ * μ B * ((μ B)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ) =
        (μ S)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ := by
      rw [mul_assoc, ← mul_assoc (μ B), ENNReal.mul_inv_cancel hB0 hB_top, one_mul]
    rw [hcancel]; gcongr
    exact Set.inter_subset_right
  calc
    (∫⁻ y in S, ENNReal.ofReal |v y| ∂μ) / μ S
        ≤ ((∫⁻ y in S, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ S) ^ ((1 : ℝ) / 2) := hL2
    _ ≤ (ENNReal.ofReal (2 ^ d * θ ^ (-(d : ℝ))) *
          ((∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ B)) ^ ((1 : ℝ) / 2) := by
        gcongr; exact hmono.trans (by gcongr)
    _ = ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ENNReal.ofReal (θ ^ (-(d : ℝ) / 2)) *
          ((∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ B) ^ ((1 : ℝ) / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) d,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hθ0.le,
          ENNReal.ofReal_mul (by positivity)]
        congr 2 <;> ring_nf

private lemma ball_inter_laverage_lp_osc_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s p ρ θ : ℝ} (hs : 0 < s) (hp : 1 ≤ p) (hρ : 0 < ρ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {x₀ x : E} (hx : x ∈ Metric.ball x₀ ρ)
    {v : E → ℝ} (hv : AEMeasurable v (μ.restrict (Metric.ball x₀ ρ))) :
    let d : ℕ := Module.finrank ℝ E
    let B : Set E := Metric.ball x₀ ρ
    let S : Set E := Metric.ball x (θ * ρ) ∩ B
    (∫⁻ y in S, ENNReal.ofReal |v x - v y| ∂μ) / μ S ≤
      ENNReal.ofReal ((2 ^ d / μ.real (Metric.ball (0 : E) 1)) ^ (1 / p)) *
        ENNReal.ofReal (θ ^ s) *
        (ENNReal.ofReal (ρ ^ (s * p)) *
          ∫⁻ y in B, ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ) ^
          (1 / p) := by
  intro d B S
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hB0 : μ B ≠ 0 := (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)).ne'
  have hB_top : μ B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB1_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB1_real_pos : 0 < μ.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne' hB1_top
  set r : ℝ := θ * ρ
  have hr : 0 < r := mul_pos hθ0 hρ
  have hS_ge : ENNReal.ofReal ((θ / 2) ^ d) * μ B ≤ μ S := by
    have hdiv : r / (2 * ρ) = θ / 2 := by simp only [r]; field_simp [hρ.ne']
    simpa only [hdiv] using measure_ball_inter_ball_ge (μ := μ) hx hr
      (mul_le_of_le_one_left hρ.le hθ1)
  have hS0 : μ S ≠ 0 :=
    ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hB0).trans_le hS_ge).ne'
  have hS_top : μ S ≠ ⊤ := ne_top_of_le_ne_top hB_top (measure_mono Set.inter_subset_right)
  have hvS : AEMeasurable v (μ.restrict S) :=
    hv.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hvsub : AEMeasurable (fun y ↦ ENNReal.ofReal |v x - v y|) (μ.restrict S) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (aemeasurable_const.sub hvS).norm.ennreal_ofReal
  have hLp := laverage_le_laverage_rpow_of_one_le hS0 hS_top hvsub hp
  set G_int : ℝ≥0∞ :=
    ∫⁻ y in B, ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ
  have hint_S : ∫⁻ y in S, ENNReal.ofReal |v x - v y| ^ p ∂μ ≤
      ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) * G_int := by
    calc
      ∫⁻ y in S, ENNReal.ofReal |v x - v y| ^ p ∂μ
          ≤ ∫⁻ y in S, ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) *
              ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ := by
        refine setLIntegral_mono_ae' (measurableSet_ball.inter measurableSet_ball)
          (ae_of_all _ fun y hy ↦ ?_)
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hxy : y = x
        · subst hxy; simp [Real.zero_rpow hp_pos.ne']
        · have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
          have hdist_lt : ‖x - y‖ < r := by
            have := hy.1; rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at this
          have hpow_pos : 0 < ‖x - y‖ ^ ((d : ℝ) + s * p) := Real.rpow_pos_of_pos hdist_pos _
          have hpow_le : ‖x - y‖ ^ ((d : ℝ) + s * p) ≤ r ^ ((d : ℝ) + s * p) :=
            Real.rpow_le_rpow hdist_pos.le hdist_lt.le (by positivity)
          calc
            |v x - v y| ^ p = ‖x - y‖ ^ ((d : ℝ) + s * p) *
                (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) := by field_simp [hpow_pos.ne']
            _ ≤ r ^ ((d : ℝ) + s * p) * (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) := by
              gcongr
      _ = ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) *
            ∫⁻ y in S, ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) * G_int := by
        gcongr; exact lintegral_mono_set Set.inter_subset_right
  have hcoeff : ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) / μ S ≤
      ENNReal.ofReal (2 ^ d / μ.real (Metric.ball (0 : E) 1)) *
        ENNReal.ofReal (θ ^ (s * p)) * ENNReal.ofReal (ρ ^ (s * p)) := by
    have hS_lower : ENNReal.ofReal ((r / 2) ^ d * μ.real (Metric.ball (0 : E) 1)) ≤ μ S := by
      refine le_trans ?_ hS_ge
      rw [μ.addHaar_ball_of_pos x₀ hρ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), Measure.real, ENNReal.ofReal_toReal hB1_top]
      refine le_of_eq ?_; congr 2; rw [← mul_pow]; congr 1; simp only [r]; ring
    have hden_pos : 0 < (r / 2) ^ d * μ.real (Metric.ball (0 : E) 1) := by positivity
    calc
      ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) / μ S
          ≤ ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) /
              ENNReal.ofReal ((r / 2) ^ d * μ.real (Metric.ball (0 : E) 1)) :=
        ENNReal.div_le_div_left hS_lower _
      _ = ENNReal.ofReal (r ^ ((d : ℝ) + s * p) /
            ((r / 2) ^ d * μ.real (Metric.ball (0 : E) 1))) :=
        (ENNReal.ofReal_div_of_pos hden_pos).symm
      _ = ENNReal.ofReal (2 ^ d / μ.real (Metric.ball (0 : E) 1)) *
            ENNReal.ofReal (θ ^ (s * p)) * ENNReal.ofReal (ρ ^ (s * p)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_add hr, Real.rpow_natCast, div_pow,
          show r ^ (s * p) = θ ^ (s * p) * ρ ^ (s * p) from Real.mul_rpow hθ0.le hρ.le]
        field_simp [hr.ne', hB1_real_pos.ne']
  have hstep : (∫⁻ y in S, ENNReal.ofReal |v x - v y| ^ p ∂μ) / μ S ≤
      (ENNReal.ofReal (2 ^ d / μ.real (Metric.ball (0 : E) 1)) * ENNReal.ofReal (θ ^ (s * p))) *
        (ENNReal.ofReal (ρ ^ (s * p)) * G_int) := by
    calc
      (∫⁻ y in S, ENNReal.ofReal |v x - v y| ^ p ∂μ) / μ S
          ≤ (ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) * G_int) / μ S :=
        ENNReal.div_le_div_right hint_S _
      _ = (ENNReal.ofReal (r ^ ((d : ℝ) + s * p)) / μ S) * G_int := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ ≤ (ENNReal.ofReal (2 ^ d / μ.real (Metric.ball (0 : E) 1)) *
            ENNReal.ofReal (θ ^ (s * p)) * ENNReal.ofReal (ρ ^ (s * p))) * G_int := by gcongr
      _ = (ENNReal.ofReal (2 ^ d / μ.real (Metric.ball (0 : E) 1)) *
            ENNReal.ofReal (θ ^ (s * p))) * (ENNReal.ofReal (ρ ^ (s * p)) * G_int) := by ring
  calc
    (∫⁻ y in S, ENNReal.ofReal |v x - v y| ∂μ) / μ S
        ≤ ((∫⁻ y in S, ENNReal.ofReal |v x - v y| ^ p ∂μ) / μ S) ^ (1 / p) := hLp
    _ ≤ ((ENNReal.ofReal (2 ^ d / μ.real (Metric.ball (0 : E) 1)) *
          ENNReal.ofReal (θ ^ (s * p))) *
          (ENNReal.ofReal (ρ ^ (s * p)) * G_int)) ^ (1 / p) := by gcongr
    _ = ENNReal.ofReal ((2 ^ d / μ.real (Metric.ball (0 : E) 1)) ^ (1 / p)) *
          ENNReal.ofReal (θ ^ s) * (ENNReal.ofReal (ρ ^ (s * p)) * G_int) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul hθ0.le]
        congr 2; field_simp [hp_pos.ne']

private lemma ofReal_abs_le_two_term_ball_average {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s p ρ θ : ℝ} (hs : 0 < s) (hp : 1 ≤ p) (hρ : 0 < ρ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {x₀ x : E} (hx : x ∈ Metric.ball x₀ ρ)
    {v : E → ℝ} (hv : AEMeasurable v (μ.restrict (Metric.ball x₀ ρ))) :
    let d : ℕ := Module.finrank ℝ E
    let B : Set E := Metric.ball x₀ ρ
    ENNReal.ofReal |v x| ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ENNReal.ofReal (θ ^ (-(d : ℝ) / 2)) *
        ((∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ B) ^ ((1 : ℝ) / 2) +
      ENNReal.ofReal ((2 ^ d / μ.real (Metric.ball (0 : E) 1)) ^ (1 / p)) *
        ENNReal.ofReal (θ ^ s) *
        (ENNReal.ofReal (ρ ^ (s * p)) *
          ∫⁻ y in B, ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ) ^
          (1 / p) := by
  intro d B
  set S : Set E := Metric.ball x (θ * ρ) ∩ B
  have hB0 : μ B ≠ 0 := (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)).ne'
  have hB_top : μ B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hS_ge := measure_ball_inter_ball_ge (μ := μ) hx (mul_pos hθ0 hρ)
    (mul_le_of_le_one_left hρ.le hθ1)
  have hS0 : μ S ≠ 0 :=
    ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hB0).trans_le hS_ge).ne'
  have hS_top : μ S ≠ ⊤ := ne_top_of_le_ne_top hB_top (measure_mono Set.inter_subset_right)
  have hvS_abs : AEMeasurable (fun y ↦ ENNReal.ofReal |v y|) (μ.restrict S) := by
    simpa only [Real.norm_eq_abs] using
      (hv.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)).norm.ennreal_ofReal
  have havg_tri : ENNReal.ofReal |v x| ≤
      (∫⁻ y in S, ENNReal.ofReal |v y| ∂μ) / μ S +
        (∫⁻ y in S, ENNReal.ofReal |v x - v y| ∂μ) / μ S := by
    have hconst : ENNReal.ofReal |v x| = (∫⁻ _ in S, ENNReal.ofReal |v x| ∂μ) / μ S := by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.mul_div_cancel_right hS0 hS_top]
    rw [hconst, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    calc
      ∫⁻ _ in S, ENNReal.ofReal |v x| ∂μ ≤
          ∫⁻ y in S, (ENNReal.ofReal |v y| + ENNReal.ofReal |v x - v y|) ∂μ :=
        lintegral_mono fun y ↦ by
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by
            simpa [sub_add_cancel, add_comm] using abs_add_le (v x - v y) (v y))
      _ = (∫⁻ y in S, ENNReal.ofReal |v y| ∂μ) +
            (∫⁻ y in S, ENNReal.ofReal |v x - v y| ∂μ) := lintegral_add_left' hvS_abs _
  exact havg_tri.trans (add_le_add
    (ball_inter_laverage_l2_bound (μ := μ) hρ hθ0 hθ1 hx hv)
    (ball_inter_laverage_lp_osc_bound (μ := μ) hs hp hρ hθ0 hθ1 hx hv))

private lemma ofReal_abs_rpow_gn_pointwise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s p ρ : ℝ} (hs : 0 < s) (hp : 1 ≤ p) (hρ : 0 < ρ)
    {x₀ x : E} (hx : x ∈ Metric.ball x₀ ρ)
    {v : E → ℝ} (hv : AEMeasurable v (μ.restrict (Metric.ball x₀ ρ)))
    (hA0 : ((∫⁻ y in Metric.ball x₀ ρ, ENNReal.ofReal (|v y| ^ 2) ∂μ) /
      μ (Metric.ball x₀ ρ)) ^ ((1 : ℝ) / 2) ≠ 0)
    (hA_top : ((∫⁻ y in Metric.ball x₀ ρ, ENNReal.ofReal (|v y| ^ 2) ∂μ) /
      μ (Metric.ball x₀ ρ)) ^ ((1 : ℝ) / 2) ≠ ⊤) :
    let d : ℕ := Module.finrank ℝ E
    let B : Set E := Metric.ball x₀ ρ
    let C₀ : ℝ := 2 ^ ((d : ℝ) / 2) + (2 ^ d / μ.real (Metric.ball (0 : E) 1)) ^ (1 / p)
    let q : ℝ := p * (1 + 2 * s / d)
    ENNReal.ofReal (|v x| ^ q) ≤
      ENNReal.ofReal (C₀ ^ q) *
        (ENNReal.ofReal (ρ ^ (s * p)) *
            ∫⁻ y in B, ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ +
          ENNReal.ofReal (|v x| ^ p)) *
        ((∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ B) ^ (s * p / d) := by
  intro d B C₀ q
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq_pos : 0 < q := by positivity
  have hB1_real_pos : 0 < μ.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  set C₁ : ℝ := 2 ^ ((d : ℝ) / 2)
  set C₂ : ℝ := (2 ^ d / μ.real (Metric.ball (0 : E) 1)) ^ (1 / p)
  have hC₁_gt : 1 < C₁ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num)
      (show (0 : ℝ) < (d : ℝ) / 2 by positivity)
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₀_gt : 1 < C₀ := by change 1 < C₁ + C₂; linarith
  set I₂ : ℝ≥0∞ := (∫⁻ y in B, ENNReal.ofReal (|v y| ^ 2) ∂μ) / μ B
  set A : ℝ≥0∞ := I₂ ^ ((1 : ℝ) / 2)
  set G : ℝ≥0∞ := ENNReal.ofReal (ρ ^ (s * p)) *
    ∫⁻ y in B, ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ
  set g : ℝ≥0∞ := G ^ (1 / p)
  have hA_rpow : A ^ (2 * s * p / d) = I₂ ^ (s * p / d) := by
    rw [← ENNReal.rpow_mul]; congr 1; ring
  rw [← hA_rpow]
  have hA_pow_pos : 0 < A ^ (2 * s * p / d) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hA_top
  by_cases hg_top : g = ⊤
  · have hG_top : G = ⊤ := by
      by_contra hG_ne; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hG_ne hg_top
    rw [hG_top, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
      ENNReal.top_mul hA_pow_pos.ne']
    exact le_top
  · rcases le_or_gt g A with hgA | hAg
    · have h1 := ofReal_abs_le_two_term_ball_average (μ := μ) hs hp hρ zero_lt_one le_rfl hx hv
      simp only [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h1
      have hv_le : ENNReal.ofReal |v x| ≤ ENNReal.ofReal C₀ * A := by
        calc
          ENNReal.ofReal |v x| ≤ ENNReal.ofReal C₁ * A + ENNReal.ofReal C₂ * g := h1
          _ ≤ ENNReal.ofReal C₁ * A + ENNReal.ofReal C₂ * A := by gcongr
          _ = ENNReal.ofReal C₀ * A := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hq_split : q = p + 2 * s * p / d := by simp only [q]; ring
      have hC_le : C₀ ^ (2 * s * p / d) ≤ C₀ ^ q :=
        Real.rpow_le_rpow_of_exponent_le hC₀_gt.le (by rw [hq_split]; linarith)
      have hv_split : ENNReal.ofReal (|v x| ^ q) =
          ENNReal.ofReal (|v x| ^ p) * (ENNReal.ofReal |v x|) ^ (2 * s * p / d) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rcases eq_or_lt_of_le (abs_nonneg (v x)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne', zero_mul]
        · rw [hq_split, Real.rpow_add hpos]
      calc
        ENNReal.ofReal (|v x| ^ q)
            = ENNReal.ofReal (|v x| ^ p) * (ENNReal.ofReal |v x|) ^ (2 * s * p / d) := hv_split
        _ ≤ ENNReal.ofReal (|v x| ^ p) * (ENNReal.ofReal C₀ * A) ^ (2 * s * p / d) := by gcongr
        _ = ENNReal.ofReal (C₀ ^ (2 * s * p / d)) * ENNReal.ofReal (|v x| ^ p) *
              A ^ (2 * s * p / d) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]; ring
        _ ≤ ENNReal.ofReal (C₀ ^ q) * (G + ENNReal.ofReal (|v x| ^ p)) * A ^ (2 * s * p / d) := by
          gcongr; exact le_add_self
    · have ha_pos : 0 < A.toReal := ENNReal.toReal_pos hA0 hA_top
      have hb_pos : 0 < g.toReal :=
        ENNReal.toReal_pos ((pos_iff_ne_zero.mpr hA0).trans hAg).ne' hg_top
      have hab : A.toReal < g.toReal := (ENNReal.toReal_lt_toReal hA_top hg_top).mpr hAg
      set a : ℝ := A.toReal
      set b : ℝ := g.toReal
      set θ : ℝ := (a / b) ^ (2 / ((d : ℝ) + 2 * s))
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ ≤ 1 :=
        Real.rpow_le_one (by positivity) ((div_le_one hb_pos).mpr hab.le) (by positivity)
      have hopt : ENNReal.ofReal |v x| ≤
          ENNReal.ofReal C₁ * ENNReal.ofReal (θ ^ (-(d : ℝ) / 2)) * A +
            ENNReal.ofReal C₂ * ENNReal.ofReal (θ ^ s) * g :=
        ofReal_abs_le_two_term_ball_average (μ := μ) hs hp hρ hθ0 hθ1 hx hv
      have hds_pos : 0 < (d : ℝ) + 2 * s := by positivity
      have hterm_eq1 : θ ^ (-(d : ℝ) / 2) * a =
          a ^ (2 * s / ((d : ℝ) + 2 * s)) * b ^ ((d : ℝ) / ((d : ℝ) + 2 * s)) := by
        simp only [θ]
        rw [← Real.rpow_mul (by positivity), Real.div_rpow ha_pos.le hb_pos.le,
          div_mul_eq_mul_div, ← Real.rpow_add_one ha_pos.ne', div_eq_mul_inv,
          ← Real.rpow_neg hb_pos.le]
        congr 2
        · field_simp [hds_pos.ne']; ring
        · field_simp [hds_pos.ne']
      have hterm_eq2 : θ ^ s * b =
          a ^ (2 * s / ((d : ℝ) + 2 * s)) * b ^ ((d : ℝ) / ((d : ℝ) + 2 * s)) := by
        simp only [θ]
        rw [← Real.rpow_mul (by positivity), Real.div_rpow ha_pos.le hb_pos.le,
          div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hb_pos.le,
          show b ^ (-(2 / ((d : ℝ) + 2 * s) * s)) * b =
            b ^ (-(2 / ((d : ℝ) + 2 * s) * s) + 1) from by
              simpa [Real.rpow_one] using (Real.rpow_add hb_pos _ 1).symm]
        congr 2
        · ring
        · field_simp [hds_pos.ne']; ring
      have hv_le : ENNReal.ofReal |v x| ≤
          ENNReal.ofReal C₀ *
            (A ^ (2 * s / ((d : ℝ) + 2 * s)) * g ^ ((d : ℝ) / ((d : ℝ) + 2 * s))) := by
        have hreal : C₁ * (θ ^ (-(d : ℝ) / 2) * a) + C₂ * (θ ^ s * b) =
            C₀ * (a ^ (2 * s / ((d : ℝ) + 2 * s)) * b ^ ((d : ℝ) / ((d : ℝ) + 2 * s))) := by
          rw [hterm_eq1, hterm_eq2]; change (C₁ * _ + C₂ * _) = (C₁ + C₂) * _; ring
        refine hopt.trans_eq ?_
        rw [← ENNReal.ofReal_toReal hA_top, ← ENNReal.ofReal_toReal hg_top]
        change ENNReal.ofReal C₁ * ENNReal.ofReal (θ ^ (-(d : ℝ) / 2)) * ENNReal.ofReal a +
          ENNReal.ofReal C₂ * ENNReal.ofReal (θ ^ s) * ENNReal.ofReal b = _
        rw [mul_assoc (ENNReal.ofReal C₁), mul_assoc (ENNReal.ofReal C₂),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hreal,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg ha_pos.le (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hb_pos.le (by positivity)]
      have hexp1 : 2 * s / ((d : ℝ) + 2 * s) * q = 2 * s * p / d := by
        simp only [q]; field_simp [hds_pos.ne', hd_pos.ne']
      have hexp2 : (d : ℝ) / ((d : ℝ) + 2 * s) * q = p := by
        simp only [q]; field_simp [hds_pos.ne', hd_pos.ne']
      have hgp : g ^ p = G := by
        simp only [g]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      calc
        ENNReal.ofReal (|v x| ^ q) = (ENNReal.ofReal |v x|) ^ q :=
          (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le).symm
        _ ≤ (ENNReal.ofReal C₀ *
              (A ^ (2 * s / ((d : ℝ) + 2 * s)) * g ^ ((d : ℝ) / ((d : ℝ) + 2 * s)))) ^ q := by
          gcongr
        _ = ENNReal.ofReal (C₀ ^ q) * G * A ^ (2 * s * p / d) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
            ← ENNReal.rpow_mul A, ← ENNReal.rpow_mul g, hexp1, hexp2, hgp]
          ring
        _ ≤ ENNReal.ofReal (C₀ ^ q) * (G + ENNReal.ofReal (|v x| ^ p)) * A ^ (2 * s * p / d) := by
          gcongr; exact le_self_add

/-- Extended-nonnegative spatial fractional Gagliardo--Nirenberg inequality on balls.
Holds uniformly for all spatial dimensions `d = Module.finrank ℝ E ≥ 1`, all `s > 0`, and all
`1 ≤ p`, with constant `C > 0` independent of center `x₀`, radius `ρ > 0`, and function `v`. -/
theorem exists_ball_fractionalGagliardoNirenberg_lintegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ (x₀ : E) (ρ : ℝ), 0 < ρ → ∀ (v : E → ℝ),
      AEMeasurable v (μ.restrict (Metric.ball x₀ ρ)) →
      (∫⁻ x in Metric.ball x₀ ρ,
          ENNReal.ofReal (|v x| ^ (p * (1 + 2 * s / Module.finrank ℝ E))) ∂μ) /
          μ (Metric.ball x₀ ρ) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (ρ ^ (s * p)) *
            ((∫⁻ x in Metric.ball x₀ ρ, ∫⁻ y in Metric.ball x₀ ρ,
                ENNReal.ofReal
                  (|v x - v y| ^ p / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) ∂μ ∂μ) /
              μ (Metric.ball x₀ ρ)) +
            (∫⁻ x in Metric.ball x₀ ρ, ENNReal.ofReal (|v x| ^ p) ∂μ) /
              μ (Metric.ball x₀ ρ)) *
          ((∫⁻ x in Metric.ball x₀ ρ, ENNReal.ofReal (|v x| ^ 2) ∂μ) /
            μ (Metric.ball x₀ ρ)) ^ (s * p / Module.finrank ℝ E) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set q : ℝ := p * (1 + 2 * s / d)
  have hq_pos : 0 < q := by positivity
  have hB1_real_pos : 0 < μ.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  set C₀ : ℝ := 2 ^ ((d : ℝ) / 2) + (2 ^ d / μ.real (Metric.ball (0 : E) 1)) ^ (1 / p)
  refine ⟨C₀ ^ q, by positivity, ?_⟩
  intro x₀ ρ hρ v hv
  set B : Set E := Metric.ball x₀ ρ
  have hB0 : μ B ≠ 0 := (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)).ne'
  have hB_top : μ B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  set I₂ : ℝ≥0∞ := (∫⁻ x in B, ENNReal.ofReal (|v x| ^ 2) ∂μ) / μ B
  by_cases hI₂0 : I₂ = 0
  · have hint0 : ∫⁻ x in B, ENNReal.ofReal (|v x| ^ 2) ∂μ = 0 := by
      rwa [ENNReal.div_eq_zero_iff, or_iff_left hB_top] at hI₂0
    have hae0 : ∀ᵐ x ∂μ.restrict B, v x = 0 := by
      have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (|v x| ^ 2)) (μ.restrict B) := by
        simpa only [Real.norm_eq_abs] using (hv.norm.pow_const 2).ennreal_ofReal
      filter_upwards [(lintegral_eq_zero_iff' hm).mp hint0] with x hx
      exact abs_eq_zero.mp (by nlinarith [sq_nonneg |v x|, ENNReal.ofReal_eq_zero.mp hx])
    have hlhs0 : ∫⁻ x in B, ENNReal.ofReal (|v x| ^ q) ∂μ = 0 :=
      (lintegral_congr_ae (by
        filter_upwards [hae0] with x hx; simp [hx, Real.zero_rpow hq_pos.ne'])).trans lintegral_zero
    rw [hlhs0, ENNReal.zero_div]; exact bot_le
  · by_cases hI₂_top : I₂ = ⊤
    · have hIp_ne : (∫⁻ x in B, ENNReal.ofReal (|v x| ^ p) ∂μ) / μ B ≠ 0 := by
        intro hzero
        have hint0 : ∫⁻ x in B, ENNReal.ofReal (|v x| ^ p) ∂μ = 0 := by
          rwa [ENNReal.div_eq_zero_iff, or_iff_left hB_top] at hzero
        have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (|v x| ^ p)) (μ.restrict B) := by
          simpa only [Real.norm_eq_abs] using (hv.norm.pow_const p).ennreal_ofReal
        have hae0 : ∀ᵐ x ∂μ.restrict B, v x = 0 := by
          filter_upwards [(lintegral_eq_zero_iff' hm).mp hint0] with x hx
          have hx' : |v x| ^ p = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (by positivity)
          exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp hx')
        have hI₂_zero : ∫⁻ x in B, ENNReal.ofReal (|v x| ^ 2) ∂μ = 0 :=
          (lintegral_congr_ae (by filter_upwards [hae0] with x hx; simp [hx])).trans lintegral_zero
        exact hI₂0 (show (∫⁻ x in B, ENNReal.ofReal (|v x| ^ 2) ∂μ) / μ B = 0 by
          rw [hI₂_zero, ENNReal.zero_div])
      have hpos1 : ENNReal.ofReal (C₀ ^ q) *
          (ENNReal.ofReal (ρ ^ (s * p)) *
            ((∫⁻ x in B, ∫⁻ y in B,
                ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ ∂μ) / μ B) +
            (∫⁻ x in B, ENNReal.ofReal (|v x| ^ p) ∂μ) / μ B) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' (add_ne_zero.mpr (Or.inr hIp_ne))
      rw [hI₂_top, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top hpos1]
      exact le_top
    · have hA0 : I₂ ^ ((1 : ℝ) / 2) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI₂0) hI₂_top).ne'
      have hA_top : I₂ ^ ((1 : ℝ) / 2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hI₂_top
      have hI₂_pow_top : I₂ ^ (s * p / d) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hI₂_top
      have hvp_m : AEMeasurable (fun x ↦ ENNReal.ofReal (|v x| ^ p)) (μ.restrict B) := by
        simpa only [Real.norm_eq_abs] using (hv.norm.pow_const p).ennreal_ofReal
      have hint_le : ∫⁻ x in B, ENNReal.ofReal (|v x| ^ q) ∂μ ≤
          ENNReal.ofReal (C₀ ^ q) *
            (ENNReal.ofReal (ρ ^ (s * p)) *
              ∫⁻ x in B, ∫⁻ y in B,
                ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ ∂μ +
              ∫⁻ x in B, ENNReal.ofReal (|v x| ^ p) ∂μ) * I₂ ^ (s * p / d) := by
        calc
          ∫⁻ x in B, ENNReal.ofReal (|v x| ^ q) ∂μ
              ≤ ∫⁻ x in B, ENNReal.ofReal (C₀ ^ q) *
                  (ENNReal.ofReal (ρ ^ (s * p)) *
                      ∫⁻ y in B, ENNReal.ofReal
                        (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ +
                    ENNReal.ofReal (|v x| ^ p)) * I₂ ^ (s * p / d) ∂μ :=
            setLIntegral_mono_ae' measurableSet_ball
              (ae_of_all _ fun x hx ↦ ofReal_abs_rpow_gn_pointwise hs hp hρ hx hv hA0 hA_top)
          _ = ENNReal.ofReal (C₀ ^ q) *
                (ENNReal.ofReal (ρ ^ (s * p)) *
                  ∫⁻ x in B, ∫⁻ y in B,
                    ENNReal.ofReal
                      (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ ∂μ +
                  ∫⁻ x in B, ENNReal.ofReal (|v x| ^ p) ∂μ) * I₂ ^ (s * p / d) := by
            rw [lintegral_mul_const' _ _ hI₂_pow_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_right' _ hvp_m, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc
        (∫⁻ x in B, ENNReal.ofReal (|v x| ^ q) ∂μ) / μ B
            ≤ (ENNReal.ofReal (C₀ ^ q) *
                (ENNReal.ofReal (ρ ^ (s * p)) *
                  ∫⁻ x in B, ∫⁻ y in B,
                    ENNReal.ofReal
                      (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ ∂μ +
                  ∫⁻ x in B, ENNReal.ofReal (|v x| ^ p) ∂μ) * I₂ ^ (s * p / d)) / μ B :=
          ENNReal.div_le_div_right hint_le _
        _ = ENNReal.ofReal (C₀ ^ q) *
              (ENNReal.ofReal (ρ ^ (s * p)) *
                ((∫⁻ x in B, ∫⁻ y in B,
                    ENNReal.ofReal
                      (|v x - v y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p)) ∂μ ∂μ) / μ B) +
                (∫⁻ x in B, ENNReal.ofReal (|v x| ^ p) ∂μ) / μ B) * I₂ ^ (s * p / d) := by
          simp only [ENNReal.div_eq_inv_mul]; ring

/-- Real-valued spatial fractional Gagliardo--Nirenberg inequality on balls.
Under `L²`, `L^p`, and fractional Gagliardo integrability on `B_ρ(x₀)`, returns both
`IntegrableOn` at the boosted exponent `p * (1 + 2 * s / d)` and the scale-invariant
`setAverage` inequality, uniformly across all `d ≥ 1`, `s > 0`, and `p ≥ 1`. -/
theorem exists_ball_fractionalGagliardoNirenberg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ (x₀ : E) (ρ : ℝ), 0 < ρ → ∀ (v : E → ℝ),
      AEMeasurable v (μ.restrict (Metric.ball x₀ ρ)) →
      IntegrableOn (fun x ↦ |v x| ^ 2) (Metric.ball x₀ ρ) μ →
      IntegrableOn (fun x ↦ |v x| ^ p) (Metric.ball x₀ ρ) μ →
      IntegrableOn
        (fun z : E × E ↦
          |v z.1 - v z.2| ^ p / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (μ.prod μ) →
      IntegrableOn
        (fun x ↦ |v x| ^ (p * (1 + 2 * s / Module.finrank ℝ E))) (Metric.ball x₀ ρ) μ ∧
      ⨍ x in Metric.ball x₀ ρ, |v x| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂μ ≤
        C * (ρ ^ (s * p) *
            (∫ x in Metric.ball x₀ ρ, ⨍ y in Metric.ball x₀ ρ,
              |v x - v y| ^ p / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂μ ∂μ) +
            ⨍ x in Metric.ball x₀ ρ, |v x| ^ p ∂μ) *
          (⨍ x in Metric.ball x₀ ρ, |v x| ^ 2 ∂μ) ^ (s * p / Module.finrank ℝ E) := by
  obtain ⟨C, hC, hGN⟩ := exists_ball_fractionalGagliardoNirenberg_lintegral (μ := μ) hs hp
  refine ⟨C, hC, ?_⟩
  intro x₀ ρ hρ v hv hv2 hvp hvgag
  set d : ℕ := Module.finrank ℝ E
  set B : Set E := Metric.ball x₀ ρ
  set q : ℝ := p * (1 + 2 * s / d)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hB0 : μ B ≠ 0 := (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)).ne'
  have hB_top : μ B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hB0 hB_top
  have h2_eq : (∫⁻ x in B, ENNReal.ofReal (|v x| ^ 2) ∂μ) / μ B =
      ENNReal.ofReal (⨍ x in B, |v x| ^ 2 ∂μ) :=
    (ofReal_setAverage hv2 (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hp_eq : (∫⁻ x in B, ENNReal.ofReal (|v x| ^ p) ∂μ) / μ B =
      ENNReal.ofReal (⨍ x in B, |v x| ^ p ∂μ) :=
    (ofReal_setAverage hvp (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  set K : E × E → ℝ := fun z ↦ |v z.1 - v z.2| ^ p / ‖z.1 - z.2‖ ^ ((d : ℝ) + s * p)
  have hK_nn : ∀ z : E × E, 0 ≤ K z := fun z ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hK_prod : Integrable K ((μ.restrict B).prod (μ.restrict B)) := by rwa [Measure.prod_restrict]
  have hgag_int_eq : ∫ x in B, ⨍ y in B, K (x, y) ∂μ ∂μ =
      (μ.real B)⁻¹ * ∫ z in B ×ˢ B, K z ∂(μ.prod μ) := by
    simp_rw [setAverage_eq, smul_eq_mul, integral_const_mul]
    rw [← integral_prod K hK_prod, Measure.prod_restrict]
  have hgag_eq : (∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (K (x, y)) ∂μ ∂μ) / μ B =
      ENNReal.ofReal (∫ x in B, ⨍ y in B, K (x, y) ∂μ ∂μ) := by
    rw [← lintegral_prod (fun z ↦ ENNReal.ofReal (K z)) (hK_prod.aemeasurable.ennreal_ofReal),
      ← ofReal_integral_eq_lintegral_ofReal hK_prod (ae_of_all _ hK_nn),
      Measure.prod_restrict, hgag_int_eq, ENNReal.ofReal_mul (inv_nonneg.mpr hB_real_pos.le),
      ENNReal.ofReal_inv_of_pos hB_real_pos, Measure.real, ENNReal.ofReal_toReal hB_top,
      ENNReal.div_eq_inv_mul]
  have hrhs_nn_gag : 0 ≤ ∫ x in B, ⨍ y in B, K (x, y) ∂μ ∂μ := by
    rw [hgag_int_eq]; exact mul_nonneg (inv_nonneg.mpr hB_real_pos.le) (integral_nonneg hK_nn)
  have hrhs_nn_p : 0 ≤ ⨍ x in B, |v x| ^ p ∂μ :=
    setAverage_nonneg' fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrhs_nn_2 : 0 ≤ ⨍ x in B, |v x| ^ 2 ∂μ := setAverage_nonneg' fun _ ↦ sq_nonneg _
  set R : ℝ := C * (ρ ^ (s * p) * (∫ x in B, ⨍ y in B, K (x, y) ∂μ ∂μ) +
    ⨍ x in B, |v x| ^ p ∂μ) * (⨍ x in B, |v x| ^ 2 ∂μ) ^ (s * p / d)
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg hC.le
    (add_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) hrhs_nn_gag) hrhs_nn_p))
    (Real.rpow_nonneg hrhs_nn_2 _)
  have hlhs_le : (∫⁻ x in B, ENNReal.ofReal (|v x| ^ q) ∂μ) / μ B ≤ ENNReal.ofReal R := by
    refine (hGN x₀ ρ hρ v hv).trans_eq ?_
    rw [h2_eq, hp_eq, hgag_eq, ENNReal.ofReal_rpow_of_nonneg hrhs_nn_2 (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hρ.le _) hrhs_nn_gag) hrhs_nn_p,
      ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le
        (add_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) hrhs_nn_gag) hrhs_nn_p))]
  have hvq_int : IntegrableOn (fun x ↦ |v x| ^ q) B μ := by
    refine ⟨(hv.norm.pow_const q).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show ∫⁻ x in B, ‖|v x| ^ q‖ₑ ∂μ =
      ∫⁻ x in B, ENNReal.ofReal (|v x| ^ q) ∂μ from
        lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
    have hmul_le : ∫⁻ x in B, ENNReal.ofReal (|v x| ^ q) ∂μ ≤ ENNReal.ofReal R * μ B := by
      rwa [ENNReal.div_le_iff_le_mul (Or.inl hB0) (Or.inl hB_top)] at hlhs_le
    exact hmul_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_top.lt_top)
  refine ⟨hvq_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hR_nn,
    ofReal_setAverage hvq_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact hlhs_le

end SpatialGagliardoNirenberg

/-! ### Section 3: Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Non-vacuity witness for `exists_ball_fractionalGagliardoNirenberg`: on `B_1(0) ⊂ ℝ²` with
arbitrary `s > 0` and `1 ≤ p`, the constant function `v ≡ 2` satisfies every hypothesis and has
strictly positive `L^{p(1 + 2s/d)}` average. -/
theorem exists_ball_fractionalGagliardoNirenberg_const_witness
    {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    let E := EuclideanSpace ℝ (Fin 2)
    let B : Set E := Metric.ball 0 1
    let v : E → ℝ := fun _ ↦ 2
    ∃ C > (0 : ℝ),
      AEMeasurable v (volume.restrict B) ∧
      IntegrableOn (fun x ↦ |v x| ^ 2) B volume ∧
      IntegrableOn (fun x ↦ |v x| ^ p) B volume ∧
      IntegrableOn
        (fun z : E × E ↦ |v z.1 - v z.2| ^ p / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (B ×ˢ B) (volume.prod volume) ∧
      0 < ⨍ x in B, |v x| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂volume ∧
      ⨍ x in B, |v x| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂volume ≤
        C * ((1 : ℝ) ^ (s * p) *
            (∫ x in B, ⨍ y in B,
              |v x - v y| ^ p / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂volume ∂volume) +
            ⨍ x in B, |v x| ^ p ∂volume) *
          (⨍ x in B, |v x| ^ 2 ∂volume) ^ (s * p / Module.finrank ℝ E) := by
  intro E B v
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hB0 : volume B ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hB_top : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hv_meas : AEMeasurable v (volume.restrict B) := aemeasurable_const
  have hv2 : IntegrableOn (fun x ↦ |v x| ^ 2) B volume :=
    integrableOn_const (C := |(2 : ℝ)| ^ 2) hB_top
  have hvp : IntegrableOn (fun x ↦ |v x| ^ p) B volume :=
    integrableOn_const (C := |(2 : ℝ)| ^ p) hB_top
  have hvgag : IntegrableOn
      (fun z : E × E ↦ |v z.1 - v z.2| ^ p / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (B ×ˢ B) (volume.prod volume) := by
    have hzero : (fun z : E × E ↦
        |v z.1 - v z.2| ^ p / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) = 0 := by
      ext z; simp [v, Real.zero_rpow hp_pos.ne']
    rw [hzero]; exact integrableOn_zero
  obtain ⟨C, hC, hGN⟩ := exists_ball_fractionalGagliardoNirenberg (E := E) (μ := volume) hs hp
  have ⟨_, hineq⟩ := hGN 0 1 zero_lt_one v hv_meas hv2 hvp hvgag
  have hpos : 0 < ⨍ x in B, |v x| ^ (p * (1 + 2 * s / Module.finrank ℝ E)) ∂volume := by
    dsimp only [v]; rw [setAverage_const hB0 hB_top]; positivity
  exact ⟨C, hC, hv_meas, hv2, hvp, hvgag, hpos, hineq⟩

end NonVacuityWitness

end MeasureTheory
