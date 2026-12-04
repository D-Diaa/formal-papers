module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closing Parameters for Abresch's Family of Wente Tori

Establishes the existence of doubly-periodic closing parameters `(A₀, ν, k, m)` for Abresch's
planar curvature-line family of constant-mean-curvature tori in `ℝ³` (Abresch 1987,
*J. Reine Angew. Math.* 374, 169–192; Wente 1986, *Pacific J. Math.* 121, 193–243):
1. Solves the scalar `x`-periodicity equation `I_x(A₀) = 0` for `A₀ ∈ (0, 100)` via the
   intermediate value theorem on `[0, 100]`, using `I_x(0) > 0` and an elementary logarithmic
   lower bound showing `I_x(100) < 0`.
2. For `ν > 0` with `a(ν) = A₀ √ν`, shows that the quarter-period rotation angle `Δφ(ν)` is
   strictly positive, continuous on `(0, ∞)`, and satisfies `Δφ(ν) → 0` as `ν → 0⁺`, hence takes
   a rational multiple `2π k / m` (`k, m ≥ 1`) at some `ν > 0`.

## Main declarations

* `PaperLib.MinimalSurface.exists_wente_closing_params`: existence of closing parameters
  `(A₀, ν, k, m)` with vanishing `2π`-integral for the `ζ₀` profile and rational `2π`-integral
  `2π k / m` for the azimuthal rotation angle `φ`.
-/

public section

namespace PaperLib.MinimalSurface

open MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Abresch's `x`-Periodicity Integral and Existence of `A₀` -/

private noncomputable def abreschM1 (A : ℝ) : ℝ := Real.sqrt (A ^ 2 + 4)

private noncomputable def abreschP0 (A : ℝ) : ℝ := (A + abreschM1 A) / 2

private noncomputable def abreschP1 (A : ℝ) : ℝ := (-A + abreschM1 A) / 2

private lemma abreschM1_pos (A : ℝ) : 0 < abreschM1 A :=
  Real.sqrt_pos.mpr (by positivity)

private lemma abreschM1_sq (A : ℝ) : abreschM1 A ^ 2 = A ^ 2 + 4 :=
  Real.sq_sqrt (by positivity)

private lemma abreschP0_pos (A : ℝ) : 0 < abreschP0 A := by
  have hlt : |A| < abreschM1 A := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hle := neg_abs_le A
  unfold abreschP0
  linarith

private lemma abreschP1_pos (A : ℝ) : 0 < abreschP1 A := by
  have hlt : |A| < abreschM1 A := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hle := le_abs_self A
  unfold abreschP1
  linarith

private lemma abreschP0_sub_P1 (A : ℝ) : abreschP0 A - abreschP1 A = A := by
  unfold abreschP0 abreschP1; ring

private lemma abreschP0_mul_P1 (A : ℝ) : abreschP0 A * abreschP1 A = 1 := by
  unfold abreschP0 abreschP1
  have hsq := abreschM1_sq A
  nlinarith

private lemma abreschDenom_pos (A τ : ℝ) :
    0 < abreschP0 A * Real.sin τ ^ 2 + abreschP1 A := by
  have h1 := abreschP0_pos A
  have h2 := abreschP1_pos A
  nlinarith [sq_nonneg (Real.sin τ)]

private noncomputable def abreschHx (A τ : ℝ) : ℝ :=
  (2 * abreschP0 A * Real.sin τ ^ 2 - A) / Real.sqrt (abreschP0 A * Real.sin τ ^ 2 + abreschP1 A)

private noncomputable def abreschIx (A : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(Real.pi / 2), abreschHx A τ

private lemma continuous_abreschM1 : Continuous abreschM1 :=
  ((continuous_id.pow 2).add continuous_const).sqrt

private lemma continuous_abreschP0 : Continuous abreschP0 :=
  (continuous_id.add continuous_abreschM1).div_const 2

private lemma continuous_abreschP1 : Continuous abreschP1 :=
  (continuous_id.neg.add continuous_abreschM1).div_const 2

private lemma continuous_abreschHx : Continuous (fun p : ℝ × ℝ ↦ abreschHx p.1 p.2) := by
  unfold abreschHx
  refine Continuous.div ?_ ?_ (fun p ↦ (Real.sqrt_pos.mpr (abreschDenom_pos p.1 p.2)).ne')
  · exact (((continuous_const.mul (continuous_abreschP0.comp continuous_fst)).mul
      ((Real.continuous_sin.comp continuous_snd).pow 2)).sub continuous_fst)
  · exact (((continuous_abreschP0.comp continuous_fst).mul
      ((Real.continuous_sin.comp continuous_snd).pow 2)).add
      (continuous_abreschP1.comp continuous_fst)).sqrt

private lemma continuous_abreschIx : Continuous abreschIx :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    continuous_abreschHx 0 (Real.pi / 2)

private lemma abreschIx_zero_pos : 0 < abreschIx 0 := by
  unfold abreschIx
  have hcont : ContinuousOn (abreschHx 0) (Set.Icc 0 (Real.pi / 2)) :=
    (continuous_abreschHx.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp0 : abreschP0 0 = 1 := by
    unfold abreschP0 abreschM1
    simp only [zero_pow two_ne_zero, zero_add, hsqrt4]
    norm_num
  have hp1 : abreschP1 0 = 1 := by
    unfold abreschP1 abreschM1
    simp only [zero_pow two_ne_zero, zero_add, hsqrt4]
    norm_num
  refine intervalIntegral.integral_pos (by positivity) hcont ?_ ?_
  · intro τ _
    unfold abreschHx
    rw [hp0, hp1]
    exact div_nonneg (by nlinarith [sq_nonneg (Real.sin τ)]) (Real.sqrt_nonneg _)
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    unfold abreschHx
    rw [hp0, hp1, Real.sin_pi_div_four]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnum : 0 < 2 * 1 * (Real.sqrt 2 / 2) ^ 2 - 0 := by
      rw [div_pow, hs2]; norm_num
    have hden : 0 < Real.sqrt (1 * (Real.sqrt 2 / 2) ^ 2 + 1) :=
      Real.sqrt_pos.mpr (by rw [div_pow, hs2]; norm_num)
    exact div_pos hnum hden

private lemma abreschIx_hundred_neg : abreschIx 100 < 0 := by
  set p0 : ℝ := abreschP0 100
  set p1 : ℝ := abreschP1 100
  have hp0_pos : 0 < p0 := abreschP0_pos 100
  have hp1_pos : 0 < p1 := abreschP1_pos 100
  have hp0_gt : 100 < p0 := by
    have hm : 100 < abreschM1 100 := by
      rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    change 100 < (100 + abreschM1 100) / 2
    linarith
  have hp0_lt : p0 < 101 := by
    have hm : abreschM1 100 < 102 := by
      rw [show (102 : ℝ) = Real.sqrt (102 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    change (100 + abreschM1 100) / 2 < 101
    linarith
  have hp01 : p0 * p1 = 1 := abreschP0_mul_P1 100
  let f1 : ℝ → ℝ := fun τ ↦
    2 * p0 * Real.sin τ ^ 2 / Real.sqrt (p0 * Real.sin τ ^ 2 + p1)
  let f2 : ℝ → ℝ := fun τ ↦
    100 / Real.sqrt (p0 * Real.sin τ ^ 2 + p1)
  have hf1_cont : Continuous f1 := by
    refine Continuous.div (continuous_const.mul (Real.continuous_sin.pow 2)) ?_ (fun τ ↦ ?_)
    · exact ((continuous_const.mul (Real.continuous_sin.pow 2)).add continuous_const).sqrt
    · exact (Real.sqrt_pos.mpr (abreschDenom_pos 100 τ)).ne'
  have hf2_cont : Continuous f2 := by
    refine Continuous.div continuous_const ?_ (fun τ ↦ ?_)
    · exact ((continuous_const.mul (Real.continuous_sin.pow 2)).add continuous_const).sqrt
    · exact (Real.sqrt_pos.mpr (abreschDenom_pos 100 τ)).ne'
  have hsplit : abreschIx 100 =
      (∫ τ in (0 : ℝ)..(Real.pi / 2), f1 τ) - (∫ τ in (0 : ℝ)..(Real.pi / 2), f2 τ) := by
    unfold abreschIx
    rw [← intervalIntegral.integral_sub (hf1_cont.intervalIntegrable _ _)
      (hf2_cont.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    unfold abreschHx f1 f2
    ring
  have hpos_ub : ∫ τ in (0 : ℝ)..(Real.pi / 2), f1 τ ≤ 2 * Real.sqrt p0 := by
    have hle : ∫ τ in (0 : ℝ)..(Real.pi / 2), f1 τ ≤
        ∫ τ in (0 : ℝ)..(Real.pi / 2), (2 * Real.sqrt p0) * Real.sin τ := by
      refine intervalIntegral.integral_mono_on (by positivity)
        (hf1_cont.intervalIntegrable _ _)
        ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _) fun τ hτ ↦ ?_
      have hsin_nn : 0 ≤ Real.sin τ := Real.sin_nonneg_of_nonneg_of_le_pi hτ.1
        (by linarith [hτ.2, Real.pi_pos])
      have hden_ge : Real.sqrt p0 * Real.sin τ ≤ Real.sqrt (p0 * Real.sin τ ^ 2 + p1) := by
        have hmul : Real.sqrt p0 * Real.sin τ = Real.sqrt (p0 * Real.sin τ ^ 2) := by
          rw [Real.sqrt_mul hp0_pos.le, Real.sqrt_sq hsin_nn]
        rw [hmul]
        exact Real.sqrt_le_sqrt (by linarith)
      have hden_pos : 0 < Real.sqrt (p0 * Real.sin τ ^ 2 + p1) :=
        Real.sqrt_pos.mpr (abreschDenom_pos 100 τ)
      rw [div_le_iff₀ hden_pos]
      have hsqp0 : Real.sqrt p0 * Real.sqrt p0 = p0 := Real.mul_self_sqrt hp0_pos.le
      calc 2 * p0 * Real.sin τ ^ 2
          = 2 * Real.sqrt p0 * Real.sin τ * (Real.sqrt p0 * Real.sin τ) := by
            linear_combination (2 * Real.sin τ ^ 2) * hsqp0.symm
        _ ≤ 2 * Real.sqrt p0 * Real.sin τ * Real.sqrt (p0 * Real.sin τ ^ 2 + p1) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hsin_int : ∫ τ in (0 : ℝ)..(Real.pi / 2), (2 * Real.sqrt p0) * Real.sin τ =
        2 * Real.sqrt p0 := by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t ↦ -(2 * Real.sqrt p0) * Real.cos t)
            ((2 * Real.sqrt p0) * Real.sin τ) τ := fun τ _ ↦ by
        simpa [neg_mul, neg_neg] using ((Real.hasDerivAt_cos τ).const_mul (-(2 * Real.sqrt p0)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _),
        Real.cos_pi_div_two, Real.cos_zero]
      ring
    linarith
  have h1_le_pi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hneg_lb : (100 / Real.sqrt p0) * Real.log (p0 + 1) ≤
      ∫ τ in (0 : ℝ)..(Real.pi / 2), f2 τ := by
    have hsplit2 : ∫ τ in (0 : ℝ)..(Real.pi / 2), f2 τ =
        (∫ τ in (0 : ℝ)..(1 : ℝ), f2 τ) + (∫ τ in (1 : ℝ)..(Real.pi / 2), f2 τ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf2_cont.intervalIntegrable 0 1)
        (hf2_cont.intervalIntegrable 1 (Real.pi / 2))).symm
    have htail_nn : 0 ≤ ∫ τ in (1 : ℝ)..(Real.pi / 2), f2 τ :=
      intervalIntegral.integral_nonneg h1_le_pi2 fun τ _ ↦
        div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    let g : ℝ → ℝ := fun τ ↦ 100 / (Real.sqrt p0 * τ + Real.sqrt p1)
    have hg_cont : ContinuousOn g (uIcc 0 1) := by
      refine continuousOn_const.div
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const) fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hτ
      have : 0 < Real.sqrt p0 * τ + Real.sqrt p1 := by
        have := Real.sqrt_pos.mpr hp1_pos
        nlinarith [hτ.1, Real.sqrt_nonneg p0]
      exact this.ne'
    have hcomp : ∫ τ in (0 : ℝ)..(1 : ℝ), g τ ≤ ∫ τ in (0 : ℝ)..(1 : ℝ), f2 τ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        hg_cont.intervalIntegrable (hf2_cont.intervalIntegrable _ _) fun τ hτ ↦ ?_
      have hden_pos : 0 < Real.sqrt (p0 * Real.sin τ ^ 2 + p1) :=
        Real.sqrt_pos.mpr (abreschDenom_pos 100 τ)
      have hsin_le : Real.sin τ ≤ τ := Real.sin_le hτ.1
      have hsin_nn : 0 ≤ Real.sin τ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 (by linarith [hτ.2, Real.two_le_pi])
      have hle_den : Real.sqrt (p0 * Real.sin τ ^ 2 + p1) ≤ Real.sqrt p0 * τ + Real.sqrt p1 := by
        have hrhs_nn : 0 ≤ Real.sqrt p0 * τ + Real.sqrt p1 := by
          nlinarith [hτ.1, Real.sqrt_nonneg p0, Real.sqrt_nonneg p1]
        rw [Real.sqrt_le_iff]
        refine ⟨hrhs_nn, ?_⟩
        have hsq0 : Real.sqrt p0 ^ 2 = p0 := Real.sq_sqrt hp0_pos.le
        have hsq1 : Real.sqrt p1 ^ 2 = p1 := Real.sq_sqrt hp1_pos.le
        have hsq_sin : Real.sin τ ^ 2 ≤ τ ^ 2 := by nlinarith
        have hcross : 0 ≤ 2 * Real.sqrt p0 * τ * Real.sqrt p1 := by
          have := Real.sqrt_nonneg p0
          have := Real.sqrt_nonneg p1
          have := hτ.1
          positivity
        have hexp : (Real.sqrt p0 * τ + Real.sqrt p1) ^ 2 =
            p0 * τ ^ 2 + 2 * Real.sqrt p0 * τ * Real.sqrt p1 + p1 := by
          linear_combination τ ^ 2 * hsq0 + hsq1
        have hp0_mul : p0 * Real.sin τ ^ 2 ≤ p0 * τ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_sin hp0_pos.le
        linarith
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos hle_den
    have hg_int : ∫ τ in (0 : ℝ)..(1 : ℝ), g τ = (100 / Real.sqrt p0) * Real.log (p0 + 1) := by
      let G : ℝ → ℝ := fun τ ↦ (100 / Real.sqrt p0) * Real.log (Real.sqrt p0 * τ + Real.sqrt p1)
      have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g τ) τ := fun τ hτ ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hlin : HasDerivAt (fun t ↦ Real.sqrt p0 * t + Real.sqrt p1) (Real.sqrt p0) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (Real.sqrt p0)).add_const (Real.sqrt p1)
        have hpos : 0 < Real.sqrt p0 * τ + Real.sqrt p1 := by
          have := Real.sqrt_pos.mpr hp1_pos
          nlinarith [hτ.1, Real.sqrt_nonneg p0]
        have hlog := (hlin.log hpos.ne').const_mul (100 / Real.sqrt p0)
        refine hlog.congr_deriv ?_
        have hsp0 : Real.sqrt p0 ≠ 0 := (Real.sqrt_pos.mpr hp0_pos).ne'
        unfold g
        field_simp [hsp0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable]
      have hsp0 : 0 < Real.sqrt p0 := Real.sqrt_pos.mpr hp0_pos
      have hsp1 : 0 < Real.sqrt p1 := Real.sqrt_pos.mpr hp1_pos
      have hratio : (Real.sqrt p0 + Real.sqrt p1) / Real.sqrt p1 = p0 + 1 := by
        have hprod : Real.sqrt p0 * Real.sqrt p1 = 1 := by
          rw [← Real.sqrt_mul hp0_pos.le, hp01, Real.sqrt_one]
        have hsq0 : Real.sqrt p0 * Real.sqrt p0 = p0 := Real.mul_self_sqrt hp0_pos.le
        field_simp [hsp1.ne']
        nlinarith
      dsimp only [G]
      rw [mul_one, mul_zero, zero_add, ← mul_sub, ← Real.log_div (by positivity) hsp1.ne', hratio]
    linarith
  have hlog_gt : (4 : ℝ) < Real.log (p0 + 1) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp4]
    have : (Real.exp 1) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
  have hsp0_pos : 0 < Real.sqrt p0 := Real.sqrt_pos.mpr hp0_pos
  have hsq0 : Real.sqrt p0 * Real.sqrt p0 = p0 := Real.mul_self_sqrt hp0_pos.le
  have hstrict : 2 * Real.sqrt p0 < (100 / Real.sqrt p0) * Real.log (p0 + 1) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hsp0_pos]
    nlinarith
  linarith

private lemma exists_abreschA0 : ∃ A₀ ∈ Set.Ioo (0 : ℝ) 100, abreschIx A₀ = 0 := by
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (abreschIx 100) (abreschIx 0) :=
    ⟨abreschIx_hundred_neg.le, abreschIx_zero_pos.le⟩
  obtain ⟨A₀, hA₀_mem, hA₀_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 100)
    continuous_abreschIx.continuousOn hzero_mem
  refine ⟨A₀, ⟨lt_of_le_of_ne hA₀_mem.1 ?_, lt_of_le_of_ne hA₀_mem.2 ?_⟩, hA₀_eq⟩
  · intro h; subst h; linarith [abreschIx_zero_pos]
  · intro h; subst h; linarith [abreschIx_hundred_neg]

private lemma abreschHx_periodic (A : ℝ) : Function.Periodic (abreschHx A) Real.pi := fun τ ↦ by
  unfold abreschHx
  rw [Real.sin_add_pi, neg_sq]

private lemma abreschHx_even (A τ : ℝ) : abreschHx A (-τ) = abreschHx A τ := by
  unfold abreschHx
  rw [Real.sin_neg, neg_sq]

private lemma integral_abreschHx_two_pi (A : ℝ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), abreschHx A τ = 4 * abreschIx A := by
  have hcont : Continuous (abreschHx A) :=
    continuous_abreschHx.comp (continuous_const.prodMk continuous_id)
  have hper := abreschHx_periodic A
  have hpi : ∫ τ in (0 : ℝ)..Real.pi, abreschHx A τ = 2 * abreschIx A := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
    have hsym : ∫ τ in (Real.pi / 2)..Real.pi, abreschHx A τ = abreschIx A := by
      have hsub := intervalIntegral.integral_comp_sub_left (abreschHx A) Real.pi
        (a := 0) (b := Real.pi / 2)
      have hcongr : ∫ x in (0 : ℝ)..(Real.pi / 2), abreschHx A (Real.pi - x) = abreschIx A := by
        unfold abreschIx
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        unfold abreschHx; rw [Real.sin_pi_sub]
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
      linarith
    unfold abreschIx at hsym ⊢
    linarith
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  have hshift : ∫ τ in Real.pi..(2 * Real.pi), abreschHx A τ =
      ∫ τ in (0 : ℝ)..Real.pi, abreschHx A τ := by
    have h := intervalIntegral.integral_comp_add_right (abreschHx A) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ ↦ hper x
  linarith

/-! ### Section 2: Rotation Angle `Δφ(ν)` and Rational Closing Parameter `ν_*` -/

section RotationAngle

variable (A₀ : ℝ)

private noncomputable def wenteA (ν : ℝ) : ℝ := A₀ * Real.sqrt ν

private noncomputable def wenteM (ν : ℝ) : ℝ := Real.sqrt (wenteA A₀ ν ^ 2 + 4 * ν)

private noncomputable def wenteM2 (ν : ℝ) : ℝ := Real.sqrt ((1 + wenteA A₀ ν) ^ 2 + 4 * ν)

private noncomputable def wenteG0Sq (ν : ℝ) : ℝ :=
  2 / ((1 + wenteA A₀ ν) + wenteM2 A₀ ν)

private noncomputable def wenteNuG1Sq (ν : ℝ) : ℝ :=
  ((1 + wenteA A₀ ν) + wenteM2 A₀ ν) / 2

private lemma wenteA_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : 0 < wenteA A₀ ν :=
  mul_pos hA₀ (Real.sqrt_pos.mpr hν)

private lemma wenteM_pos {A₀ ν : ℝ} (hν : 0 < ν) : 0 < wenteM A₀ ν :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (wenteA A₀ ν)])

private lemma wenteM2_pos {A₀ ν : ℝ} (hν : 0 < ν) : 0 < wenteM2 A₀ ν :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (1 + wenteA A₀ ν)])

private lemma wenteM2_gt {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    1 + wenteA A₀ ν < wenteM2 A₀ ν := by
  have ha : 0 < 1 + wenteA A₀ ν := by linarith [wenteA_pos hA₀ hν]
  rw [← Real.sqrt_sq ha.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

private lemma wenteG0Sq_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : 0 < wenteG0Sq A₀ ν := by
  unfold wenteG0Sq
  have ha : 0 < wenteA A₀ ν := wenteA_pos hA₀ hν
  have hm : 0 < wenteM2 A₀ ν := wenteM2_pos hν
  positivity

private lemma wenteG0Sq_le_one {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) : wenteG0Sq A₀ ν ≤ 1 := by
  unfold wenteG0Sq
  have ha : 0 < wenteA A₀ ν := wenteA_pos hA₀ hν
  have hm : 1 + wenteA A₀ ν < wenteM2 A₀ ν := wenteM2_gt hA₀ hν
  rw [div_le_one (by linarith)]
  linarith

private lemma wenteNuG1Sq_gt_one {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    1 < wenteNuG1Sq A₀ ν := by
  unfold wenteNuG1Sq
  have ha : 0 < wenteA A₀ ν := wenteA_pos hA₀ hν
  have hm : 1 + wenteA A₀ ν < wenteM2 A₀ ν := wenteM2_gt hA₀ hν
  linarith

private lemma wenteG0Sq_eq_alt {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    wenteG0Sq A₀ ν = (-(1 + wenteA A₀ ν) + wenteM2 A₀ ν) / (2 * ν) := by
  unfold wenteG0Sq
  have ha : 0 < wenteA A₀ ν := wenteA_pos hA₀ hν
  have hm : 0 < wenteM2 A₀ ν := wenteM2_pos hν
  have hsq : wenteM2 A₀ ν ^ 2 = (1 + wenteA A₀ ν) ^ 2 + 4 * ν :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (1 + wenteA A₀ ν)])
  have hden : (1 + wenteA A₀ ν) + wenteM2 A₀ ν ≠ 0 := by linarith
  field_simp [hden, hν.ne']
  nlinarith

private lemma wenteG0Sq_poly {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ν * wenteG0Sq A₀ ν ^ 2 + (1 + wenteA A₀ ν) * wenteG0Sq A₀ ν = 1 := by
  have hprod : wenteG0Sq A₀ ν * wenteNuG1Sq A₀ ν = 1 := by
    unfold wenteG0Sq wenteNuG1Sq
    have hden : (1 + wenteA A₀ ν) + wenteM2 A₀ ν ≠ 0 := by
      linarith [wenteA_pos hA₀ hν, wenteM2_pos (A₀ := A₀) hν]
    field_simp [hden]
  have hdiff : wenteNuG1Sq A₀ ν - ν * wenteG0Sq A₀ ν = 1 + wenteA A₀ ν := by
    rw [wenteG0Sq_eq_alt hA₀ hν]
    unfold wenteNuG1Sq
    field_simp [hν.ne']
    ring
  linear_combination hprod - wenteG0Sq A₀ ν * hdiff

private lemma wenteRhoSq_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) (τ : ℝ) :
    0 < 1 - wenteA A₀ ν * (wenteG0Sq A₀ ν * Real.sin τ ^ 2) -
      ν * (wenteG0Sq A₀ ν * Real.sin τ ^ 2) ^ 2 := by
  set g2 : ℝ := wenteG0Sq A₀ ν * Real.sin τ ^ 2
  have hg0_pos : 0 < wenteG0Sq A₀ ν := wenteG0Sq_pos hA₀ hν
  have hpoly := wenteG0Sq_poly hA₀ hν
  have hs2_le : Real.sin τ ^ 2 ≤ 1 := Real.sin_sq_le_one τ
  have hg2_nn : 0 ≤ g2 := by positivity
  have hg2_le : g2 ≤ wenteG0Sq A₀ ν := by nlinarith
  have hrem : 0 ≤ 1 - (1 + wenteA A₀ ν) * g2 - ν * g2 ^ 2 := by
    have ha : 0 < wenteA A₀ ν := wenteA_pos hA₀ hν
    have h1 : ν * g2 ^ 2 ≤ ν * wenteG0Sq A₀ ν ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hν.le
    have h2 : (1 + wenteA A₀ ν) * g2 ≤ (1 + wenteA A₀ ν) * wenteG0Sq A₀ ν :=
      mul_le_mul_of_nonneg_left hg2_le (by linarith)
    linarith
  by_cases hs0 : Real.sin τ = 0
  · have : g2 = 0 := by simp [g2, hs0]
    rw [this]; norm_num
  · have hg2_pos : 0 < g2 := mul_pos hg0_pos (sq_pos_of_ne_zero hs0)
    linarith

private noncomputable def abreschHphi (ν τ : ℝ) : ℝ :=
  let g2 := wenteG0Sq A₀ ν * Real.sin τ ^ 2
  wenteM A₀ ν * g2 /
    ((1 - wenteA A₀ ν * g2 - ν * g2 ^ 2) * Real.sqrt (ν * g2 + wenteNuG1Sq A₀ ν))

private noncomputable def abreschDeltaPhi (ν : ℝ) : ℝ :=
  4 * ∫ τ in (0 : ℝ)..(Real.pi / 2), abreschHphi A₀ ν τ

private lemma continuousOn_abreschHphi {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ abreschHphi A₀ p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hcA : Continuous (wenteA A₀) := continuous_const.mul Real.continuous_sqrt
  have hcM : Continuous (wenteM A₀) := ((hcA.pow 2).add (continuous_const.mul continuous_id)).sqrt
  have hcM2 : Continuous (wenteM2 A₀) :=
    (((continuous_const.add hcA).pow 2).add (continuous_const.mul continuous_id)).sqrt
  have hcG0 : ContinuousOn (wenteG0Sq A₀) (Set.Ioi 0) :=
    continuousOn_const.div ((continuous_const.add hcA).add hcM2).continuousOn fun ν hν ↦
      by linarith [wenteA_pos hA₀ hν, wenteM2_pos (A₀ := A₀) hν]
  have hcG1 : Continuous (wenteNuG1Sq A₀) := ((continuous_const.add hcA).add hcM2).div_const 2
  have hcG2 : ContinuousOn (fun p : ℝ × ℝ ↦ wenteG0Sq A₀ p.1 * Real.sin p.2 ^ 2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (hcG0.comp continuousOn_fst fun p hp ↦ (Set.mem_prod.mp hp).1).mul
      ((Real.continuous_sin.comp continuous_snd).pow 2).continuousOn
  unfold abreschHphi
  refine ((hcM.comp continuous_fst).continuousOn.mul hcG2).div ?_ fun p hp ↦ ?_
  · refine (((continuousOn_const.sub ((hcA.comp continuous_fst).continuousOn.mul hcG2)).sub
      (continuousOn_fst.mul (hcG2.pow 2)))).mul ?_
    exact ((continuousOn_fst.mul hcG2).add (hcG1.comp continuous_fst).continuousOn).sqrt
  · have hν : 0 < p.1 := (Set.mem_prod.mp hp).1
    have h1 := wenteRhoSq_pos hA₀ hν p.2
    have h2 : 0 < Real.sqrt (p.1 * (wenteG0Sq A₀ p.1 * Real.sin p.2 ^ 2) + wenteNuG1Sq A₀ p.1) := by
      refine Real.sqrt_pos.mpr ?_
      have hg1 := wenteNuG1Sq_gt_one hA₀ hν
      have hg0 := wenteG0Sq_pos hA₀ hν
      have hterm : 0 ≤ p.1 * (wenteG0Sq A₀ p.1 * Real.sin p.2 ^ 2) := by positivity
      linarith
    exact (mul_pos h1 h2).ne'

private lemma continuousOn_abreschDeltaPhi {A₀ : ℝ} (hA₀ : 0 < A₀) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (abreschDeltaPhi A₀) (Set.Icc a b) := by
  unfold abreschDeltaPhi
  refine continuousOn_const.mul ?_
  have hsub : Continuous (fun p : Set.Icc a b × ℝ ↦ abreschHphi A₀ p.1.1 p.2) := by
    refine (continuousOn_abreschHphi hA₀).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun p ↦ ?_
    exact ⟨lt_of_lt_of_le ha (Set.mem_Icc.mp p.1.2).1, trivial⟩
  have hint : Continuous (fun x : Set.Icc a b ↦
      ∫ τ in (0 : ℝ)..(Real.pi / 2), abreschHphi A₀ x.1 τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hsub 0 (Real.pi / 2)
  exact continuousOn_iff_continuous_domRestrict.mpr hint

private lemma abreschDeltaPhi_pos {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    0 < abreschDeltaPhi A₀ ν := by
  unfold abreschDeltaPhi
  refine mul_pos (by norm_num) ?_
  have hcont : ContinuousOn (abreschHphi A₀ ν) (Set.Icc 0 (Real.pi / 2)) :=
    (continuousOn_abreschHphi hA₀).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hν, trivial⟩
  refine intervalIntegral.integral_pos (by positivity) hcont ?_ ?_
  · intro τ _
    unfold abreschHphi
    have h1 := wenteM_pos (A₀ := A₀) hν
    have h2 := wenteG0Sq_pos hA₀ hν
    have h3 := wenteRhoSq_pos hA₀ hν τ
    positivity
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    unfold abreschHphi
    have h1 := wenteM_pos (A₀ := A₀) hν
    have h2 := wenteG0Sq_pos hA₀ hν
    have h3 := wenteRhoSq_pos hA₀ hν (Real.pi / 4)
    have h4 : 0 < Real.sqrt (ν * (wenteG0Sq A₀ ν * Real.sin (Real.pi / 4) ^ 2) +
        wenteNuG1Sq A₀ ν) := by
      refine Real.sqrt_pos.mpr ?_
      have hg1 := wenteNuG1Sq_gt_one hA₀ hν
      have hterm : 0 ≤ ν * (wenteG0Sq A₀ ν * Real.sin (Real.pi / 4) ^ 2) := by positivity
      linarith
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsin2 : 0 < Real.sin (Real.pi / 4) ^ 2 := by
      rw [Real.sin_pi_div_four, div_pow, hs2]; norm_num
    exact div_pos (mul_pos h1 (mul_pos h2 hsin2)) (mul_pos h3 h4)

private lemma abreschDeltaPhi_le_small {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν)
    (hsmall : A₀ * Real.sqrt ν + ν ≤ 1 / 2) :
    abreschDeltaPhi A₀ ν ≤ 4 * Real.pi * Real.sqrt (A₀ ^ 2 + 4) * Real.sqrt ν := by
  unfold abreschDeltaPhi
  have hcont : ContinuousOn (abreschHphi A₀ ν) (uIcc 0 (Real.pi / 2)) :=
    (continuousOn_abreschHphi hA₀).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hν, trivial⟩
  have hM : wenteM A₀ ν = Real.sqrt (A₀ ^ 2 + 4) * Real.sqrt ν := by
    unfold wenteM wenteA
    rw [mul_pow, Real.sq_sqrt hν.le, show A₀ ^ 2 * ν + 4 * ν = (A₀ ^ 2 + 4) * ν by ring,
      Real.sqrt_mul (by positivity)]
  have hbound : ∫ τ in (0 : ℝ)..(Real.pi / 2), abreschHphi A₀ ν τ ≤
      ∫ _τ in (0 : ℝ)..(Real.pi / 2), (2 * wenteM A₀ ν) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      hcont.intervalIntegrable continuousOn_const.intervalIntegrable fun τ _ ↦ ?_
    unfold abreschHphi
    set g2 := wenteG0Sq A₀ ν * Real.sin τ ^ 2
    have hg0_pos : 0 < wenteG0Sq A₀ ν := wenteG0Sq_pos hA₀ hν
    have hg0_le : wenteG0Sq A₀ ν ≤ 1 := wenteG0Sq_le_one hA₀ hν
    have hg2_nn : 0 ≤ g2 := by positivity
    have hg2_le : g2 ≤ 1 := by nlinarith [Real.sin_sq_le_one τ]
    have hrho_ge : (1 : ℝ) / 2 ≤ 1 - wenteA A₀ ν * g2 - ν * g2 ^ 2 := by
      have ha : 0 < wenteA A₀ ν := wenteA_pos hA₀ hν
      have hg2_sq : g2 ^ 2 ≤ 1 := by nlinarith
      have hterm1 : wenteA A₀ ν * g2 ≤ A₀ * Real.sqrt ν := by
        change (A₀ * Real.sqrt ν) * g2 ≤ A₀ * Real.sqrt ν
        nlinarith [mul_nonneg hA₀.le (Real.sqrt_nonneg ν)]
      have hterm2 : ν * g2 ^ 2 ≤ ν := by nlinarith
      linarith
    have hsqrt_ge : 1 ≤ Real.sqrt (ν * g2 + wenteNuG1Sq A₀ ν) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [wenteNuG1Sq_gt_one hA₀ hν, mul_nonneg hν.le hg2_nn])
    have hden_ge : (1 : ℝ) / 2 ≤ (1 - wenteA A₀ ν * g2 - ν * g2 ^ 2) *
        Real.sqrt (ν * g2 + wenteNuG1Sq A₀ ν) := by nlinarith
    have hM_nn : 0 ≤ wenteM A₀ ν := (wenteM_pos hν).le
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hbound
  rw [hM] at hbound
  nlinarith

private lemma exists_wente_closing_params_aux {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∃ (ν : ℝ) (k m : ℕ), 0 < ν ∧ 0 < k ∧ 0 < m ∧
      abreschDeltaPhi A₀ ν = 2 * Real.pi * (k : ℝ) / (m : ℝ) := by
  have h1_pos : 0 < abreschDeltaPhi A₀ 1 := abreschDeltaPhi_pos hA₀ zero_lt_one
  let C : ℝ := 4 * Real.pi * Real.sqrt (A₀ ^ 2 + 4)
  have hC_pos : 0 < C := by positivity
  let ν₀ : ℝ :=
    min (min (1 / 4) (1 / (16 * (A₀ + 1) ^ 2))) ((abreschDeltaPhi A₀ 1) ^ 2 / (4 * C ^ 2))
  have hν₀_pos : 0 < ν₀ := by
    refine lt_min (lt_min (by norm_num) ?_) ?_
    · positivity
    · positivity
  have hν₀_lt1 : ν₀ < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hν₀_small : A₀ * Real.sqrt ν₀ + ν₀ ≤ 1 / 2 := by
    have hle1 : ν₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hle2 : ν₀ ≤ 1 / (16 * (A₀ + 1) ^ 2) := (min_le_left _ _).trans (min_le_right _ _)
    have hsqrt_le : Real.sqrt ν₀ ≤ 1 / (4 * (A₀ + 1)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc ν₀ ≤ 1 / (16 * (A₀ + 1) ^ 2) := hle2
        _ = (1 / (4 * (A₀ + 1))) ^ 2 := by field_simp; ring
    have hA_mul : A₀ * Real.sqrt ν₀ ≤ 1 / 4 := by
      have h1 : A₀ * Real.sqrt ν₀ ≤ A₀ * (1 / (4 * (A₀ + 1))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hA₀.le
      have h2 : A₀ * (1 / (4 * (A₀ + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    linarith
  have hν₀_lt : abreschDeltaPhi A₀ ν₀ < abreschDeltaPhi A₀ 1 := by
    have hle := abreschDeltaPhi_le_small hA₀ hν₀_pos hν₀_small
    have hle3 : ν₀ ≤ (abreschDeltaPhi A₀ 1) ^ 2 / (4 * C ^ 2) := min_le_right _ _
    have hsqrt_le : Real.sqrt ν₀ ≤ abreschDeltaPhi A₀ 1 / (2 * C) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc ν₀ ≤ (abreschDeltaPhi A₀ 1) ^ 2 / (4 * C ^ 2) := hle3
        _ = (abreschDeltaPhi A₀ 1 / (2 * C)) ^ 2 := by field_simp; ring
    have hprod : C * Real.sqrt ν₀ ≤ abreschDeltaPhi A₀ 1 / 2 := by
      calc C * Real.sqrt ν₀ ≤ C * (abreschDeltaPhi A₀ 1 / (2 * C)) :=
            mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le
        _ = abreschDeltaPhi A₀ 1 / 2 := by field_simp [hC_pos.ne']
    change abreschDeltaPhi A₀ ν₀ ≤ C * Real.sqrt ν₀ at hle
    linarith
  have h0_lt : 0 < abreschDeltaPhi A₀ ν₀ := abreschDeltaPhi_pos hA₀ hν₀_pos
  have hlt_div : abreschDeltaPhi A₀ ν₀ / (2 * Real.pi) < abreschDeltaPhi A₀ 1 / (2 * Real.pi) :=
    div_lt_div_of_pos_right hν₀_lt (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_div
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (div_pos h0_lt (by positivity)) hq1
  have hq_pos' : (0 : ℚ) < q := by exact_mod_cast hq_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos'
  let k : ℕ := q.num.toNat
  let m : ℕ := q.den
  have hk_pos : 0 < k := by omega
  have hm_pos : 0 < m := q.pos
  have hq_eq : (q : ℝ) = (k : ℝ) / (m : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
  have htarget_mem : 2 * Real.pi * (k : ℝ) / (m : ℝ) ∈
      Set.Icc (abreschDeltaPhi A₀ ν₀) (abreschDeltaPhi A₀ 1) := by
    rw [mul_div_assoc, ← hq_eq]
    constructor
    · exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hq1).le.trans_eq
        (mul_comm _ _)
    · exact (mul_comm _ _).trans_le
        ((lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hq2).le
  obtain ⟨ν, hν_mem, hν_eq⟩ := intermediate_value_Icc hν₀_lt1.le
    (continuousOn_abreschDeltaPhi hA₀ hν₀_pos) htarget_mem
  exact ⟨ν, k, m, lt_of_lt_of_le hν₀_pos hν_mem.1, hk_pos, hm_pos, hν_eq⟩

private lemma abreschHphi_periodic (ν : ℝ) : Function.Periodic (abreschHphi A₀ ν) Real.pi :=
  fun τ ↦ by simp only [abreschHphi, Real.sin_add_pi, neg_sq]

private lemma integral_abreschHphi_two_pi {A₀ ν : ℝ} (hA₀ : 0 < A₀) (hν : 0 < ν) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), abreschHphi A₀ ν τ = abreschDeltaPhi A₀ ν := by
  have hcont : Continuous (abreschHphi A₀ ν) :=
    (continuousOn_abreschHphi hA₀).comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hν, trivial⟩
  have hper := abreschHphi_periodic A₀ ν
  have hpi : ∫ τ in (0 : ℝ)..Real.pi, abreschHphi A₀ ν τ =
      2 * ∫ τ in (0 : ℝ)..(Real.pi / 2), abreschHphi A₀ ν τ := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
    have hsym : ∫ τ in (Real.pi / 2)..Real.pi, abreschHphi A₀ ν τ =
        ∫ τ in (0 : ℝ)..(Real.pi / 2), abreschHphi A₀ ν τ := by
      have hsub := intervalIntegral.integral_comp_sub_left (abreschHphi A₀ ν) Real.pi
        (a := 0) (b := Real.pi / 2)
      have hcongr : ∫ x in (0 : ℝ)..(Real.pi / 2), abreschHphi A₀ ν (Real.pi - x) =
          ∫ x in (0 : ℝ)..(Real.pi / 2), abreschHphi A₀ ν x := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [abreschHphi, Real.sin_pi_sub]
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
      linarith
    linarith
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  have hshift : ∫ τ in Real.pi..(2 * Real.pi), abreschHphi A₀ ν τ =
      ∫ τ in (0 : ℝ)..Real.pi, abreschHphi A₀ ν τ := by
    have h := intervalIntegral.integral_comp_add_right (abreschHphi A₀ ν) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ ↦ hper x
  unfold abreschDeltaPhi
  linarith

end RotationAngle

/-- Existence of closing parameters `(A₀, ν, k, m)` for Abresch's planar curvature-line family of
Wente constant-mean-curvature tori: `A₀ > 0`, `ν > 0`, `k, m ≥ 1`, the `2π`-integral of the `x`-axis
profile integrand vanishes, and the `2π`-integral of the azimuthal rotation integrand equals
`2π k / m`. -/
theorem exists_wente_closing_params :
    ∃ (A₀ ν : ℝ) (k m : ℕ),
      0 < A₀ ∧ 0 < ν ∧ 0 < k ∧ 0 < m ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        (2 * ((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 - A₀) /
          Real.sqrt (((A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2) * Real.sin τ ^ 2 +
            ((-A₀ + Real.sqrt (A₀ ^ 2 + 4)) / 2))) = 0 ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        let a := A₀ * Real.sqrt ν
        let M := Real.sqrt (a ^ 2 + 4 * ν)
        let g0sq := 2 / ((1 + a) + Real.sqrt ((1 + a) ^ 2 + 4 * ν))
        let nuG1sq := ((1 + a) + Real.sqrt ((1 + a) ^ 2 + 4 * ν)) / 2
        let g2 := g0sq * Real.sin τ ^ 2
        M * g2 /
          ((1 - a * g2 - ν * g2 ^ 2) * Real.sqrt (ν * g2 + nuG1sq))) =
        2 * Real.pi * (k : ℝ) / (m : ℝ) := by
  obtain ⟨A₀, hA₀_mem, hIx⟩ := exists_abreschA0
  obtain ⟨ν, k, m, hν, hk, hm, hDelta⟩ := exists_wente_closing_params_aux hA₀_mem.1
  refine ⟨A₀, ν, k, m, hA₀_mem.1, hν, hk, hm, ?_, ?_⟩
  · have h := integral_abreschHx_two_pi A₀
    rw [hIx, mul_zero] at h
    exact h
  · have h := integral_abreschHphi_two_pi hA₀_mem.1 hν
    rw [hDelta] at h
    exact h

end PaperLib.MinimalSurface
