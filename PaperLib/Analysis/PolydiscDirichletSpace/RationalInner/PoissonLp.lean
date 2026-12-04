/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
public import Mathlib.Analysis.Complex.Poisson

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Dimensional Poisson Kernel $L^q(\mathbb{T})$ Comparability

This module proves the two-sided $L^q(\mathbb{T})$ comparability estimate for the unit-disc
Poisson kernel (`Complex.exists_const_integral_poissonKernel_rpow_bounds`), showing that for
every $1 < q < \infty$, $\int_{\mathbb{T}} P(a, e^{2\pi i\theta})^q\,d\theta$ is bounded
above and below by positive multiples of $(1 - |a|)^{1 - q}$ uniformly over $a \in \mathbb{D}$.

## Main declarations

* `Complex.exists_const_integral_poissonKernel_rpow_bounds`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### 1D Poisson Kernel $L^q(\mathbb{T})$ Two-Sided Comparability -/

section PoissonLq

private lemma norm_circleChar_sub_real_sq (r t : ℝ) :
    ‖PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)) - (r : ℂ)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
  have hchar : PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    rw [PolydiscHardyCore.circleChar_coe_real]; congr 1; push_cast; ring
  rw [hchar, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - (r : ℂ)).re =
      Real.cos (2 * Real.pi * t) - r := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  have him : (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - (r : ℂ)).im =
      Real.sin (2 * Real.pi * t) := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  have hsin2 := Real.sin_sq_eq_half_sub (Real.pi * t)
  rw [show 2 * (Real.pi * t) = 2 * Real.pi * t by ring] at hsin2
  have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by linarith
  rw [hre, him]
  calc (Real.cos (2 * Real.pi * t) - r) * (Real.cos (2 * Real.pi * t) - r) +
        Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)
      = (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) -
          2 * r * Real.cos (2 * Real.pi * t) + r ^ 2 := by ring
    _ = 1 - 2 * r * (1 - 2 * Real.sin (Real.pi * t) ^ 2) + r ^ 2 := by rw [hcs, hcos]
    _ = (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by ring

private lemma poissonKernel_eq_real_formula (r : ℝ) (θ₀ : AddCircle (1 : ℝ)) (t : ℝ) :
    poissonKernel 0 ((r : ℂ) * PolydiscHardyCore.circleChar θ₀)
        (PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ)))) =
      (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2) := by
  simp only [poissonKernel_def, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    PolydiscHardyCore.norm_circleChar, mul_one, one_pow, sq_abs, PolydiscHardyCore.circleChar_add]
  rw [mul_comm (PolydiscHardyCore.circleChar θ₀), ← sub_mul, norm_mul,
    PolydiscHardyCore.norm_circleChar, mul_one, norm_circleChar_sub_real_sq]

private lemma integral_poissonKernel_rpow_eq_interval {q : ℝ} (r : ℝ)
    (θ₀ : AddCircle (1 : ℝ)) :
    (∫ θ : AddCircle (1 : ℝ),
        poissonKernel 0 ((r : ℂ) * PolydiscHardyCore.circleChar θ₀)
          (PolydiscHardyCore.circleChar θ) ^ q ∂PolydiscHardyCore.unitCircleMeasure) =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)) ^ q := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def, ← MeasureTheory.integral_add_left_eq_self
    (fun θ : AddCircle (1 : ℝ) ↦
      poissonKernel 0 ((r : ℂ) * PolydiscHardyCore.circleChar θ₀)
        (PolydiscHardyCore.circleChar θ) ^ q) θ₀]
  have hvol1 : (volume : Measure (AddCircle (1 : ℝ))) =
      @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol1, ← AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2 : ℝ),
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [poissonKernel_eq_real_formula]

private lemma integrableOn_inv_one_add_eight_sq_rpow {q : ℝ} (hq : 1 < q) :
    IntegrableOn (fun s : ℝ ↦ (1 + 8 * s ^ 2) ^ (-q)) (Set.Ioi (0 : ℝ)) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hs ↦ by
      by_cases h1 : s ≤ 1
      · exact Or.inl ⟨hs, h1⟩
      · exact Or.inr (not_le.mp h1),
      by rintro (⟨hs, _⟩ | hs) <;> linarith⟩
  have hcont : Continuous (fun s : ℝ ↦ (1 + 8 * s ^ 2) ^ (-q)) :=
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).rpow_const
      fun _ ↦ Or.inl (by dsimp; positivity)
  rw [hsplit]
  refine IntegrableOn.union
    ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self) ?_
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -2 * q < -1) zero_lt_one).const_mul
    ((8 : ℝ) ^ (-q))).mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc (1 + 8 * s ^ 2) ^ (-q) ≤ (8 * s ^ 2) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = (8 : ℝ) ^ (-q) * (s ^ 2) ^ (-q) := Real.mul_rpow (by norm_num) (sq_nonneg s)
    _ = (8 : ℝ) ^ (-q) * s ^ (-2 * q) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le]; ring_nf

/-- For every `1 < q`, the 1D Poisson kernel `L^q(𝕋)` integral satisfies two-sided comparability
with `(1 - ‖a‖) ^ (1 - q)` uniformly over `a ∈ ball (0 : ℂ) 1`. -/
theorem exists_const_integral_poissonKernel_rpow_bounds {q : ℝ} (hq : 1 < q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ a ∈ Metric.ball (0 : ℂ) 1,
      c₁ * (1 - ‖a‖) ^ (1 - q) ≤
        (∫ θ : AddCircle (1 : ℝ),
          poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q
          ∂PolydiscHardyCore.unitCircleMeasure) ∧
      (∫ θ : AddCircle (1 : ℝ),
          poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q
          ∂PolydiscHardyCore.unitCircleMeasure) ≤
        c₂ * (1 - ‖a‖) ^ (1 - q) := by
  let I₀ : ℝ := ∫ s : ℝ in Set.Ioi (0 : ℝ), (1 + 8 * s ^ 2) ^ (-q)
  have hint0 := integrableOn_inv_one_add_eight_sq_rpow hq
  have hI₀_pos : 0 < I₀ := by
    have hlow : (9 : ℝ) ^ (-q) ≤ ∫ s in Set.Ioc (0 : ℝ) 1, (1 + 8 * s ^ 2) ^ (-q) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hint_iv := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hint0.mono_set Set.Ioc_subset_Ioi_self)
      calc (9 : ℝ) ^ (-q) = ∫ _ in (0 : ℝ)..1, (9 : ℝ) ^ (-q) := by simp
        _ ≤ ∫ s in (0 : ℝ)..1, (1 + 8 * s ^ 2) ^ (-q) :=
          intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_iv
            fun s hs ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
              (by nlinarith [hs.1, hs.2]) (by linarith)
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hlow.trans ?_)
    exact setIntegral_mono_set hint0
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  refine ⟨1 / (2 * (5 : ℝ) ^ q), max ((3 : ℝ) ^ q) ((2 : ℝ) ^ (q + 1) * I₀),
    by positivity, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun a ha ↦ ?_⟩
  obtain ⟨r_vec, hr_vec, θ_vec, hrad_eq⟩ := exists_polydiscRadialPoint_eq
    (d := 1) (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp ha)
  let r : ℝ := r_vec 0
  let θ₀ : AddCircle (1 : ℝ) := θ_vec 0
  have hr0 : 0 ≤ r := (hr_vec 0).1
  have hr1 : r < 1 := (hr_vec 0).2
  have ha_eq : a = (r : ℂ) * PolydiscHardyCore.circleChar θ₀ := by
    simpa [r, θ₀, polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def] using
      (congrFun hrad_eq 0).symm
  have ha_norm : ‖a‖ = r := by
    rw [ha_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      PolydiscHardyCore.norm_circleChar, mul_one]
  rw [ha_norm, ha_eq, integral_poissonKernel_rpow_eq_interval r θ₀]
  let δ : ℝ := 1 - r
  have hδ_pos : 0 < δ := sub_pos.mpr hr1
  have hδ_le1 : δ ≤ 1 := by linarith
  let f : ℝ → ℝ := fun t ↦
    ((1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)) ^ q
  have hnum_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hden_pos : ∀ t : ℝ, 0 < (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := fun _ ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ_pos) (mul_nonneg (by linarith) (sq_nonneg _))
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t ↦
    Real.rpow_nonneg (div_nonneg hnum_pos.le (hden_pos t).le) _
  have hf_cont : Continuous f :=
    (Continuous.div continuous_const
      (continuous_const.add (continuous_const.mul ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).pow 2))) fun t ↦ (hden_pos t).ne').rpow_const
      fun t ↦ Or.inl (div_pos hnum_pos (hden_pos t)).ne'
  have hf_int_iv (a₀ b₀ : ℝ) : IntervalIntegrable f volume a₀ b₀ :=
    hf_cont.intervalIntegrable a₀ b₀
  constructor
  · let ε : ℝ := δ / 4
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hε_le : ε ≤ 1 / 2 := by dsimp [ε]; linarith
    have h12 : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t) =
        (∫ t in (-1 / 2 : ℝ)..(-ε), f t) + (∫ t in (-ε)..ε, f t) +
          (∫ t in ε..(1 / 2 : ℝ), f t) := by
      have hA := (intervalIntegral.integral_add_adjacent_intervals (hf_int_iv (-1 / 2) (-ε))
        (hf_int_iv (-ε) ε)).symm
      have hB := (intervalIntegral.integral_add_adjacent_intervals (hf_int_iv (-1 / 2) ε)
        (hf_int_iv ε (1 / 2))).symm
      linarith
    have hi1 : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(-ε), f t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hf_nn t
    have hi3 : 0 ≤ ∫ t in ε..(1 / 2 : ℝ), f t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hf_nn t
    have hlow_pt : ∀ t ∈ Set.Icc (-ε) ε, (1 / (5 * δ)) ^ q ≤ f t := fun t ht ↦ by
      have hsin_le : |Real.sin (Real.pi * t)| ≤ δ := calc
        |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
        _ = Real.pi * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ 4 * ε := mul_le_mul Real.pi_lt_four.le (abs_le.mpr ht) (abs_nonneg _) (by norm_num)
        _ = δ := by dsimp [ε]; ring
      have hsin_sq : Real.sin (Real.pi * t) ^ 2 ≤ δ ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsin_le 2)
      have hden_le : (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 ≤ 5 * δ ^ 2 := by
        have : 4 * r * Real.sin (Real.pi * t) ^ 2 ≤ 4 * 1 * δ ^ 2 :=
          mul_le_mul (by linarith) hsin_sq (sq_nonneg _) (by norm_num)
        change δ ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 ≤ 5 * δ ^ 2; linarith
      have hnum_ge : δ ≤ 1 - r ^ 2 := by
        rw [show 1 - r ^ 2 = δ * (1 + r) by dsimp [δ]; ring]
        exact le_mul_of_one_le_right hδ_pos.le (by linarith)
      exact Real.rpow_le_rpow (by positivity) ((show 1 / (5 * δ) = δ / (5 * δ ^ 2) by
        field_simp [hδ_pos.ne']) ▸ div_le_div₀ hnum_pos.le hnum_ge (by positivity) hden_le)
        (by linarith)
    have hi2 : (1 / (2 * (5 : ℝ) ^ q)) * δ ^ (1 - q) ≤ ∫ t in (-ε)..ε, f t := by
      have hle := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hf_int_iv (-ε) ε) hlow_pt
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      have heq : (ε - -ε) * (1 / (5 * δ)) ^ q = (1 / (2 * (5 : ℝ) ^ q)) * δ ^ (1 - q) := by
        rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hδ_pos.le,
          mul_inv, ← Real.rpow_neg hδ_pos.le]
        have h1q : δ * δ ^ (-q) = δ ^ (1 - q) := by
          rw [sub_eq_add_neg, Real.rpow_add hδ_pos, Real.rpow_one]
        calc (ε - -ε) * ((5 ^ q)⁻¹ * δ ^ (-q))
            = (1 / 2 * (5 ^ q)⁻¹) * (δ * δ ^ (-q)) := by dsimp [ε]; ring
          _ = (1 / (2 * (5 : ℝ) ^ q)) * δ ^ (1 - q) := by rw [h1q]; ring
      exact heq ▸ hle
    change (1 / (2 * (5 : ℝ) ^ q)) * δ ^ (1 - q) ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t; linarith
  · by_cases hr_half : r ≤ 1 / 2
    · have hint_le : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t) ≤ (3 : ℝ) ^ q := by
        have hle_pt : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), f t ≤ (3 : ℝ) ^ q := fun t _ ↦ by
          have hden : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
            have := mul_nonneg (by linarith : 0 ≤ 4 * r) (sq_nonneg (Real.sin (Real.pi * t)))
            nlinarith
          have hratio : (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2) ≤ 3 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg (Real.sin (Real.pi * t)))]
          exact Real.rpow_le_rpow (div_nonneg (by nlinarith) (by linarith)) hratio (by linarith)
        calc (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t)
            ≤ ∫ _ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (3 : ℝ) ^ q :=
              intervalIntegral.integral_mono_on (by norm_num) (hf_int_iv _ _)
                intervalIntegrable_const hle_pt
          _ = (3 : ℝ) ^ q := by simp; ring
      exact hint_le.trans ((le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ_pos hδ_le1 (by linarith))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_pos.le _)))
    · push Not at hr_half
      have hsymm :
          (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t) = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (hf_int_iv (-1 / 2) 0)
          (hf_int_iv 0 (1 / 2))
        have hneg : ∫ t in (-1 / 2 : ℝ)..0, f t = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t := by
          have hcomp := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
          rw [show (fun t : ℝ ↦ f (-t)) = f from funext fun t ↦ by
            dsimp [f]; rw [mul_neg, Real.sin_neg, neg_sq], neg_zero] at hcomp
          simpa [neg_div] using hcomp.symm
        linarith
      have hupper_pt : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
          f t ≤ (2 * δ) ^ q * (δ ^ 2 + 8 * t ^ 2) ^ (-q) := fun t ht ↦ by
        have hjor : 2 * t ≤ Real.sin (Real.pi * t) := calc
          2 * t = (2 / Real.pi) * (Real.pi * t) := by field_simp [Real.pi_ne_zero]
          _ ≤ Real.sin (Real.pi * t) :=
            Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht.1) (by nlinarith [ht.2, Real.pi_pos])
        have hden_ge : δ ^ 2 + 8 * t ^ 2 ≤ (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
          have h2 : 4 * (1 / 2) * (2 * t) ^ 2 ≤ 4 * r * Real.sin (Real.pi * t) ^ 2 :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith [ht.1]) hjor 2) (sq_nonneg _)
              (by linarith)
          change δ ^ 2 + 8 * t ^ 2 ≤ δ ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2; linarith
        have hnum_le : 1 - r ^ 2 ≤ 2 * δ := by
          rw [show 1 - r ^ 2 = δ * (1 + r) by dsimp [δ]; ring]; nlinarith
        calc f t ≤ ((2 * δ) / (δ ^ 2 + 8 * t ^ 2)) ^ q :=
              Real.rpow_le_rpow (div_nonneg (by nlinarith) (hden_pos t).le)
                (div_le_div₀ (by linarith) hnum_le (by positivity) hden_ge) (by linarith)
          _ = (2 * δ) ^ q * (δ ^ 2 + 8 * t ^ 2) ^ (-q) := by
              rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
                div_eq_mul_inv]
      have hcomp_eq : (fun t : ℝ ↦ (δ ^ 2 + 8 * t ^ 2) ^ (-q)) =
          fun t : ℝ ↦ δ ^ (-2 * q) * (1 + 8 * (δ⁻¹ * t) ^ 2) ^ (-q) := funext fun t ↦ by
        rw [show δ ^ 2 + 8 * t ^ 2 = δ ^ 2 * (1 + 8 * (δ⁻¹ * t) ^ 2) by field_simp [hδ_pos.ne'],
          Real.mul_rpow (sq_nonneg δ) (by positivity), ← Real.rpow_natCast δ 2,
          ← Real.rpow_mul hδ_pos.le]; ring_nf
      have hinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
      have hnn_int : IntegrableOn (fun t : ℝ ↦ (1 + 8 * (δ⁻¹ * t) ^ 2) ^ (-q))
          (Set.Ioi (0 : ℝ)) := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine (((integrable_indicator_iff measurableSet_Ioi).mpr hint0).comp_mul_left'
          hinv_pos.ne').congr (Eventually.of_forall fun t ↦ ?_)
        by_cases ht0 : 0 < t
        · simp [Set.indicator_of_mem, ht0, mul_pos hinv_pos ht0]
        · have hnot : ¬ (0 < δ⁻¹ * t) := fun h ↦
            ht0 (by simpa [hδ_pos.ne'] using mul_pos hδ_pos h)
          simp [Set.indicator_of_notMem, ht0, hnot]
      have hIoi_g : IntegrableOn (fun t : ℝ ↦ (δ ^ 2 + 8 * t ^ 2) ^ (-q)) (Set.Ioi (0 : ℝ)) := by
        rw [hcomp_eq]; exact hnn_int.const_mul _
      have hIoi_val : (∫ t in Set.Ioi (0 : ℝ), (δ ^ 2 + 8 * t ^ 2) ^ (-q)) =
          δ ^ (1 - 2 * q) * I₀ := by
        rw [hcomp_eq, integral_const_mul,
          MeasureTheory.integral_comp_mul_left_Ioi (fun s : ℝ ↦ (1 + 8 * s ^ 2) ^ (-q)) 0
            hinv_pos, mul_zero, inv_inv, smul_eq_mul, ← mul_assoc]
        congr 1
        conv_lhs => rhs; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ_pos]; congr 1; ring
      have hIoc_le : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t) ≤
          (2 * δ) ^ q * (δ ^ (1 - 2 * q) * I₀) := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        have hmono_1 : ∫ t in Set.Ioc (0 : ℝ) (1 / 2 : ℝ), f t ≤
            ∫ t in Set.Ioc (0 : ℝ) (1 / 2 : ℝ), (2 * δ) ^ q * (δ ^ 2 + 8 * t ^ 2) ^ (-q) :=
          setIntegral_mono_ae_restrict
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
              (hf_int_iv 0 (1 / 2)))
            ((hIoi_g.mono_set Set.Ioc_subset_Ioi_self).const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hupper_pt t ⟨ht.1.le, ht.2⟩)
        have hmono_2 : ∫ t in Set.Ioc (0 : ℝ) (1 / 2 : ℝ), (δ ^ 2 + 8 * t ^ 2) ^ (-q) ≤
            ∫ t in Set.Ioi (0 : ℝ), (δ ^ 2 + 8 * t ^ 2) ^ (-q) :=
          setIntegral_mono_set hIoi_g
            (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
              Real.rpow_nonneg (by positivity) _)
            (Eventually.of_forall Set.Ioc_subset_Ioi_self)
        calc ∫ t in Set.Ioc (0 : ℝ) (1 / 2 : ℝ), f t
            ≤ (2 * δ) ^ q * ∫ t in Set.Ioc (0 : ℝ) (1 / 2 : ℝ), (δ ^ 2 + 8 * t ^ 2) ^ (-q) := by
              rw [← integral_const_mul]; exact hmono_1
          _ ≤ (2 * δ) ^ q * ∫ t in Set.Ioi (0 : ℝ), (δ ^ 2 + 8 * t ^ 2) ^ (-q) :=
              mul_le_mul_of_nonneg_left hmono_2 (Real.rpow_nonneg (by positivity) _)
          _ = (2 * δ) ^ q * (δ ^ (1 - 2 * q) * I₀) := by rw [hIoi_val]
      have hsimp : 2 * ((2 * δ) ^ q * (δ ^ (1 - 2 * q) * I₀)) =
          ((2 : ℝ) ^ (q + 1) * I₀) * δ ^ (1 - q) := by
        rw [Real.mul_rpow zero_le_two hδ_pos.le]
        have h2q : (2 : ℝ) ^ q * 2 = (2 : ℝ) ^ (q + 1) := by
          rw [Real.rpow_add two_pos, Real.rpow_one]
        have hpow : δ ^ q * δ ^ (1 - 2 * q) = δ ^ (1 - q) := by
          rw [← Real.rpow_add hδ_pos]; congr 1; ring
        calc 2 * ((2 : ℝ) ^ q * δ ^ q * (δ ^ (1 - 2 * q) * I₀))
            = (((2 : ℝ) ^ q * 2) * I₀) * (δ ^ q * δ ^ (1 - 2 * q)) := by ring
          _ = ((2 : ℝ) ^ (q + 1) * I₀) * δ ^ (1 - q) := by rw [h2q, hpow]
      change (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t) ≤ _
      calc (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f t)
          = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t := hsymm
        _ ≤ 2 * ((2 * δ) ^ q * (δ ^ (1 - 2 * q) * I₀)) := by gcongr
        _ = ((2 : ℝ) ^ (q + 1) * I₀) * δ ^ (1 - q) := hsimp
        _ ≤ max ((3 : ℝ) ^ q) ((2 : ℝ) ^ (q + 1) * I₀) * δ ^ (1 - q) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_pos.le _)

end PoissonLq

end Complex
