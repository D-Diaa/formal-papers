/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WholeSpaceSchrodinger.PrincipalEigenfunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SturmLiouville.SchrodingerKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sufficient Criteria and Exact Witnesses for 1D Whole-Line Principal Eigenpairs

Sufficient conditions on the potential `q : ℝ → ℝ` guaranteeing existence of a normalized positive
principal eigenpair `(principalEigenvalue1D q, φ)` with `principalEigenvalue1D q > q_inf`, together
with exact Pöschl–Teller positive witnesses and constant-potential non-existence:

1. **Pointwise excess criterion**: `exists_pos_principalEigenpair1D_of_ge` proves that if
   `q ∈ C(ℝ, ℝ)` tends to `q_inf` at `±∞`, satisfies `q(x) ≥ q_inf` everywhere, and strictly
   exceeds `q_inf` at some `x₀ ∈ ℝ`, then `principalEigenvalue1D q > q_inf` is attained by a
   normalized positive principal eigenfunction.
2. **Positive integral criterion**: `exists_pos_principalEigenpair1D_of_integral_pos` proves the
   classical Simon–Klaus weak-coupling criterion in 1D: if `q - q_inf ∈ L¹(ℝ)` has strictly
   positive integral `∫ (q(x) - q_inf) dx > 0`, then `principalEigenvalue1D q > q_inf` is attained.
3. **Exact Pöschl–Teller witnesses & constant-potential sharpness**:
   `poschlTellerPrincipalEigenpair1D` exhibits `(c + 1, x ↦ π⁻¹ sech x)` for
   `q(x) = c + 2 sech²(x)`, while `not_exists_pos_principalEigenpair1D_const` proves that no
   constant potential admits a normalized positive principal eigenpair.

## Main declarations

* `WholeSpaceSchrodinger.exists_pos_principalEigenpair1D_of_ge`,
  `WholeSpaceSchrodinger.exists_pos_principalEigenpair1D_of_integral_pos`,
  `WholeSpaceSchrodinger.poschlTellerPrincipalEigenpair1D`,
  `WholeSpaceSchrodinger.not_exists_pos_principalEigenpair1D_const`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Topology

namespace WholeSpaceSchrodinger

private lemma exists_abs_le_of_continuous_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let R : ℝ := max (max R₁ (-R₂)) 1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (-R) R))
  refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right M₀ 1), fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · simpa only [Real.norm_eq_abs] using (hM₀ x hx).trans (le_max_left M₀ 1)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · have hb := hR₂ x (by linarith [(le_max_right R₁ (-R₂)).trans (le_max_left _ 1)])
      rw [Real.dist_eq, sub_zero] at hb
      exact hb.le.trans (le_max_right M₀ 1)
    · have hb := hR₁ x (((le_max_left R₁ (-R₂)).trans (le_max_left _ 1)).trans hgt.le)
      rw [Real.dist_eq, sub_zero] at hb
      exact hb.le.trans (le_max_right M₀ 1)

private lemma deriv_eq_zero_of_monotone_tendsto_zero {f f' : ℝ → ℝ}
    (hf' : ∀ x : ℝ, HasDerivAt f (f' x) x) (hmono : Monotone f')
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0)) (x₀ : ℝ) :
    f' x₀ = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let c : ℝ := -f' x₀
    have hc : 0 < c := neg_pos.mpr hneg
    let x : ℝ := min R₂ (x₀ - (|f x₀| + 2) / c)
    have hx_le_x₀ : x ≤ x₀ := by
      have : 0 < (|f x₀| + 2) / c := div_pos (by positivity) hc
      linarith [min_le_right R₂ (x₀ - (|f x₀| + 2) / c)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := x₀)
      (fun t _ ↦ hf' t) (hmono.intervalIntegrable (a := x) (b := x₀))
    have hle_int := intervalIntegral.integral_mono_on (μ := volume) hx_le_x₀
      (hmono.intervalIntegrable (a := x) (b := x₀))
      (intervalIntegrable_const (a := x) (b := x₀)) fun t ht ↦ hmono ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle_int
    have hmul : |f x₀| + 2 ≤ f' x₀ * (x - x₀) := by
      have hsub := min_le_right R₂ (x₀ - (|f x₀| + 2) / c)
      have h1 : c * ((|f x₀| + 2) / c) ≤ (-f' x₀) * (-(x - x₀)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h1
      linarith
    have hb := hR₂ x (min_le_left _ _)
    rw [Real.dist_eq, sub_zero] at hb
    linarith [neg_abs_le (f x₀), le_abs_self (f x)]
  · obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let x : ℝ := max R₁ (x₀ + (|f x₀| + 2) / f' x₀)
    have hx₀_le_x : x₀ ≤ x := by
      have : 0 < (|f x₀| + 2) / f' x₀ := div_pos (by positivity) hpos
      linarith [le_max_right R₁ (x₀ + (|f x₀| + 2) / f' x₀)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₀) (b := x)
      (fun t _ ↦ hf' t) (hmono.intervalIntegrable (a := x₀) (b := x))
    have hge_int := intervalIntegral.integral_mono_on (μ := volume) hx₀_le_x
      (intervalIntegrable_const (a := x₀) (b := x))
      (hmono.intervalIntegrable (a := x₀) (b := x)) fun t ht ↦ hmono ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hge_int
    have hmul : |f x₀| + 2 ≤ f' x₀ * (x - x₀) := by
      have hsub := le_max_right R₁ (x₀ + (|f x₀| + 2) / f' x₀)
      have h1 : f' x₀ * ((|f x₀| + 2) / f' x₀) ≤ f' x₀ * (x - x₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at h1
    have hb := hR₁ x (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hb
    linarith [neg_abs_le (f x₀), le_abs_self (f x)]

private def gaussianTestFn (L : ℝ) (x : ℝ) : ℝ := Real.exp (-x ^ 2 / L ^ 2)

private lemma contDiff_gaussianTestFn (L : ℝ) : ContDiff ℝ 2 (gaussianTestFn L) :=
  Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const (L ^ 2))

private lemma hasDerivAt_gaussianTestFn {L : ℝ} (_hL : 0 < L) (x : ℝ) :
    HasDerivAt (gaussianTestFn L) ((-2 * x / L ^ 2) * gaussianTestFn L x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / L ^ 2) (-2 * x / L ^ 2) x := by
    have ha := ((hasDerivAt_pow 2 x).neg.div_const (L ^ 2))
    convert ha using 1; ring
  have h2 := (Real.hasDerivAt_exp (-x ^ 2 / L ^ 2)).comp x h1
  convert h2 using 1
  · ext t; rfl
  · dsimp only [gaussianTestFn]; ring

private lemma deriv_gaussianTestFn {L : ℝ} (hL : 0 < L) :
    deriv (gaussianTestFn L) = fun x : ℝ ↦ (-2 * x / L ^ 2) * gaussianTestFn L x :=
  funext fun x ↦ (hasDerivAt_gaussianTestFn hL x).deriv

private lemma hasDerivAt_deriv_gaussianTestFn {L : ℝ} (hL : 0 < L) (x : ℝ) :
    HasDerivAt (deriv (gaussianTestFn L))
      (((-2 / L ^ 2) + 4 * x ^ 2 / L ^ 4) * gaussianTestFn L x) x := by
  rw [deriv_gaussianTestFn hL]
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t / L ^ 2) (-2 / L ^ 2) x := by
    have ha := ((hasDerivAt_id x).const_mul (-2 : ℝ)).div_const (L ^ 2)
    convert ha using 1
    · ext t; rfl
    · ring
  have h2 := h1.mul (hasDerivAt_gaussianTestFn hL x)
  convert h2 using 1; ring

private lemma deriv_deriv_gaussianTestFn {L : ℝ} (hL : 0 < L) :
    deriv (deriv (gaussianTestFn L)) =
      fun x : ℝ ↦ ((-2 / L ^ 2) + 4 * x ^ 2 / L ^ 4) * gaussianTestFn L x :=
  funext fun x ↦ (hasDerivAt_deriv_gaussianTestFn hL x).deriv

private lemma exp_neg_mul_sq_le_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Real.exp (-b * x ^ 2) ≤ Real.exp b * Real.exp (-b * |x|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hsq : |x| ≤ x ^ 2 + 1 := by
    have h0 : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at h0
    linarith [abs_nonneg x]
  nlinarith

private lemma poly_mul_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (1 + |x| + x ^ 2) * Real.exp (-b * x ^ 2) ≤
      (2 + 4 / b) * Real.exp (b / 2) * Real.exp (-(b / 2) * |x|) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hexp_ge : 1 + (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
  have hx_le : |x| ≤ x ^ 2 + 1 := by
    have h0 : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at h0
    linarith [abs_nonneg x]
  have hx2_eq : (4 / b) * ((b / 2) * x ^ 2) = 2 * x ^ 2 := by field_simp [hb.ne']; ring
  have hpoly : 1 + |x| + x ^ 2 ≤ (2 + 4 / b) * Real.exp ((b / 2) * x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 2 + 4 / b)
    have hpos1 : 0 ≤ 4 / b := by positivity
    have hpos2 : 0 ≤ 2 * ((b / 2) * x ^ 2) := by positivity
    have hexpand : (2 + 4 / b) * (1 + (b / 2) * x ^ 2) =
        2 + 4 / b + 2 * ((b / 2) * x ^ 2) + (4 / b) * ((b / 2) * x ^ 2) := by ring
    linarith
  calc (1 + |x| + x ^ 2) * Real.exp (-b * x ^ 2)
      ≤ ((2 + 4 / b) * Real.exp ((b / 2) * x ^ 2)) * Real.exp (-b * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = (2 + 4 / b) * (Real.exp ((b / 2) * x ^ 2) * Real.exp (-b * x ^ 2)) := by ring
    _ = (2 + 4 / b) * Real.exp (-(b / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ (2 + 4 / b) * (Real.exp (b / 2) * Real.exp (-(b / 2) * |x|)) :=
        mul_le_mul_of_nonneg_left (exp_neg_mul_sq_le_exp_neg_mul_abs hb2 x) (by positivity)
    _ = (2 + 4 / b) * Real.exp (b / 2) * Real.exp (-(b / 2) * |x|) := by ring

private lemma memLp_of_abs_le_poly_mul_gaussian {f : ℝ → ℝ} (hf : Continuous f) {b K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |f x| ≤
      K * ((1 + |x| + x ^ 2) * Real.exp (-b * x ^ 2))) :
    MemLp f 2 volume := by
  let C : ℝ := K * ((2 + 4 / b) * Real.exp (b / 2))
  have hC : 0 ≤ C := by positivity
  have hexp_mem : MemLp (fun x : ℝ ↦ Real.exp (-(b / 2) * |x|)) 2 volume :=
    MeasureTheory.memLp_exp_neg_mul_abs (half_pos hb) (by norm_num)
  refine (hexp_mem.const_mul C).of_le hf.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)]
  exact (hbound x).trans ((mul_le_mul_of_nonneg_left (poly_mul_exp_neg_mul_sq_le hb x) hK).trans_eq
    (by dsimp only [C]; ring))

private lemma memLp_gaussianTestFn_all {L : ℝ} (hL : 0 < L) :
    MemLp (gaussianTestFn L) 2 volume ∧
    MemLp (deriv (gaussianTestFn L)) 2 volume ∧
    MemLp (deriv (deriv (gaussianTestFn L))) 2 volume := by
  let b : ℝ := 1 / L ^ 2
  have hb : 0 < b := div_pos zero_lt_one (sq_pos_of_pos hL)
  have hgc : Continuous (gaussianTestFn L) := (contDiff_gaussianTestFn L).continuous
  have hgauss_eq (x : ℝ) : gaussianTestFn L x = Real.exp (-b * x ^ 2) := by
    dsimp only [gaussianTestFn, b]; congr 1; ring
  refine ⟨memLp_of_abs_le_poly_mul_gaussian hgc hb zero_le_one fun x ↦ ?_, ?_, ?_⟩
  · rw [hgauss_eq, abs_of_pos (Real.exp_pos _), one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg x, sq_nonneg x])
  · rw [deriv_gaussianTestFn hL]
    refine memLp_of_abs_le_poly_mul_gaussian (by fun_prop)
      hb (by positivity : 0 ≤ 2 / L ^ 2) fun x ↦ ?_
    rw [hgauss_eq, abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (sq_pos_of_pos hL), abs_of_pos (Real.exp_pos _)]
    calc (2 * |x| / L ^ 2) * Real.exp (-b * x ^ 2)
        = (2 / L ^ 2) * (|x| * Real.exp (-b * x ^ 2)) := by ring
      _ ≤ (2 / L ^ 2) * ((1 + |x| + x ^ 2) * Real.exp (-b * x ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg x]) (Real.exp_pos _).le)
            (by positivity)
  · rw [deriv_deriv_gaussianTestFn hL]
    refine memLp_of_abs_le_poly_mul_gaussian (by fun_prop)
      hb (by positivity : 0 ≤ 2 / L ^ 2 + 4 / L ^ 4) fun x ↦ ?_
    rw [hgauss_eq, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have htri := abs_add_le (-2 / L ^ 2) (4 * x ^ 2 / L ^ 4)
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos hL),
      abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg x),
      abs_of_pos (pow_pos hL 4)] at htri
    have h1 : 0 ≤ 2 / L ^ 2 := by positivity
    have h2 : 0 ≤ 4 / L ^ 4 := by positivity
    have h3 : 4 * x ^ 2 / L ^ 4 = (4 / L ^ 4) * x ^ 2 := by ring
    nlinarith [abs_nonneg x, sq_nonneg x]

private lemma integral_deriv_gaussianTestFn_sq {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, deriv (gaussianTestFn L) x ^ 2 = L⁻¹ * Real.sqrt (Real.pi / 2) := by
  let b : ℝ := 2 / L ^ 2
  have hb : 0 < b := div_pos two_pos (sq_pos_of_pos hL)
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) volume := by
    have hdom := (memLp_one_iff_integrable.mp
      (MeasureTheory.memLp_exp_neg_mul_abs hb le_rfl)).const_mul (Real.exp b)
    refine hdom.mono'
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-b * x ^ 2)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_mul_sq_le_exp_neg_mul_abs hb x
  have hx2_int : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) volume := by
    let C : ℝ := (2 + 4 / b) * Real.exp (b / 2)
    have hdom := (memLp_one_iff_integrable.mp
      (MeasureTheory.memLp_exp_neg_mul_abs (half_pos hb) le_rfl)).const_mul C
    refine hdom.mono'
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x]) (Real.exp_pos _).le).trans
      (poly_mul_exp_neg_mul_sq_le hb x)
  let F : ℝ → ℝ := fun x ↦ -(x / (2 * b)) * Real.exp (-b * x ^ 2)
  have hF_deriv : ∀ x : ℝ,
      HasDerivAt F (-(1 / (2 * b)) * Real.exp (-b * x ^ 2) + x ^ 2 * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t / (2 * b))) (-(1 / (2 * b))) x := by
      have ha := ((hasDerivAt_id x).div_const (2 * b)).neg
      convert ha using 1
      ext t; simp
    have h2a : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-2 * b * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (-b)) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-b * t ^ 2))
      (-2 * b * x * Real.exp (-b * x ^ 2)) x := by
      simpa only [Function.comp_def, mul_comm (Real.exp _)] using
        (Real.hasDerivAt_exp (-b * x ^ 2)).comp x h2a
    have h3 := h1.mul h2
    convert h3 using 1
    field_simp [hb.ne']
  have hF_tendsto_zero : Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
    let C : ℝ := (1 / (2 * b)) * ((2 + 4 / b) * Real.exp (b / 2))
    have hbound : ∀ x : ℝ, |F x| ≤ C * Real.exp (-(b / 2) * |x|) := fun x ↦ by
      dsimp only [F, C]
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * b),
        abs_of_pos (Real.exp_pos _)]
      calc (|x| / (2 * b)) * Real.exp (-b * x ^ 2)
          = (1 / (2 * b)) * (|x| * Real.exp (-b * x ^ 2)) := by ring
        _ ≤ (1 / (2 * b)) * ((1 + |x| + x ^ 2) * Real.exp (-b * x ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg x]) (Real.exp_pos _).le)
              (by positivity)
        _ ≤ (1 / (2 * b)) * ((2 + 4 / b) * Real.exp (b / 2) * Real.exp (-(b / 2) * |x|)) :=
            mul_le_mul_of_nonneg_left (poly_mul_exp_neg_mul_sq_le hb x) (by positivity)
        _ = (1 / (2 * b)) * ((2 + 4 / b) * Real.exp (b / 2)) * Real.exp (-(b / 2) * |x|) := by ring
    have htop_rhs : Tendsto (fun x : ℝ ↦ C * Real.exp (-(b / 2) * |x|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ -(b / 2) * |x|) atTop atBot :=
        tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hb))
      simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    have hbot_rhs : Tendsto (fun x : ℝ ↦ C * Real.exp (-(b / 2) * |x|)) atBot (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ -(b / 2) * |x|) atBot atBot :=
        tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hb))
      simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun x ↦ by rw [Real.norm_eq_abs]; exact hbound x) htop_rhs),
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun x ↦ by rw [Real.norm_eq_abs]; exact hbound x) hbot_rhs)⟩
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hF_deriv
    ((hexp_int.const_mul (-(1 / (2 * b)))).add hx2_int) hF_tendsto_zero.2 hF_tendsto_zero.1
  rw [sub_self, integral_add (hexp_int.const_mul (-(1 / (2 * b)))) hx2_int,
    MeasureTheory.integral_const_mul, integral_gaussian b] at hftc
  have hx2_val : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
      (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by linarith
  have hrew : (fun x : ℝ ↦ deriv (gaussianTestFn L) x ^ 2) =
      fun x : ℝ ↦ (4 / L ^ 4) * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
    ext x
    rw [deriv_gaussianTestFn hL]
    dsimp only [gaussianTestFn, b]
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp_arg : (2 : ℕ) * (-x ^ 2 / L ^ 2) = -(2 / L ^ 2) * x ^ 2 := by push_cast; ring
    rw [hexp_arg]
    ring
  rw [hrew, MeasureTheory.integral_const_mul, hx2_val]
  dsimp only [b]
  have hsqrt : Real.sqrt (Real.pi / (2 / L ^ 2)) = Real.sqrt (Real.pi / 2) * L := by
    have heq : Real.pi / (2 / L ^ 2) = (Real.pi / 2) * L ^ 2 := by field_simp [hL.ne']
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
  rw [hsqrt]
  field_simp [hL.ne']
  ring

/-- Sufficient positivity criterion: if `q : ℝ → ℝ` is continuous with limit `q_inf` at `±∞`,
`q x ≥ q_inf` everywhere, and `q x₀ > q_inf` at some point `x₀`, then `principalEigenvalue1D q`
strictly exceeds `q_inf` and admits a normalized positive principal eigenfunction. -/
theorem exists_pos_principalEigenpair1D_of_ge {q : ℝ → ℝ} {q_inf : ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf))
    (hq_ge : ∀ x : ℝ, q_inf ≤ q x) (hq_peak : ∃ x₀ : ℝ, q_inf < q x₀) :
    ∃ φ : ℝ → ℝ, q_inf < principalEigenvalue1D q ∧
      IsPrincipalEigenpair1D q (principalEigenvalue1D q) φ := by
  obtain ⟨x₀, hx₀⟩ := hq_peak
  let V : ℝ → ℝ := fun x ↦ q x - q_inf
  have hV_cont : Continuous V := hq_cont.sub continuous_const
  have hV_nonneg : ∀ x : ℝ, 0 ≤ V x := fun x ↦ sub_nonneg.mpr (hq_ge x)
  have hVx₀ : 0 < V x₀ := sub_pos.mpr hx₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hV_cont.continuousAt (V x₀ / 2)
    (half_pos hVx₀)
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hV_Ioc : ∀ x ∈ Ioc (x₀ - r') (x₀ + r'), V x₀ / 2 ≤ V x := fun x hx ↦ by
    have hd : dist x x₀ < r := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, show r' = r / 2 from rfl]
    have hv := hr_ball hd
    rw [Real.dist_eq] at hv
    linarith [le_abs_self (V x₀ - V x), abs_sub_comm (V x) (V x₀)]
  let c₀ : ℝ := (2 * r') * ((V x₀ / 2) * Real.exp (-2 * (|x₀| + r') ^ 2))
  have hc₀_pos : 0 < c₀ := by positivity
  let L : ℝ := max 1 ((Real.sqrt (Real.pi / 2) + 1) / c₀)
  have hL_ge_one : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge_one
  refine exists_pos_principalEigenpair1D_of_rayleigh hq_cont hq_top hq_bot
    ⟨gaussianTestFn L, contDiff_gaussianTestFn L, (memLp_gaussianTestFn_all hL_pos).1,
      (memLp_gaussianTestFn_all hL_pos).2.1, (memLp_gaussianTestFn_all hL_pos).2.2,
      ⟨0, (Real.exp_pos _).ne'⟩, ?_⟩
  have hV_int : Integrable (fun x : ℝ ↦ V x * gaussianTestFn L x ^ 2) volume := by
    have hV_top : Tendsto V atTop (𝓝 0) := by simpa only [sub_self] using hq_top.sub_const q_inf
    have hV_bot : Tendsto V atBot (𝓝 0) := by simpa only [sub_self] using hq_bot.sub_const q_inf
    obtain ⟨MV, _, hMV⟩ := exists_abs_le_of_continuous_tendsto_zero hV_cont hV_top hV_bot
    have hsq_int : Integrable (fun x : ℝ ↦ gaussianTestFn L x ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm
          (memLp_gaussianTestFn_all hL_pos).1.aestronglyMeasurable).mp
          (memLp_gaussianTestFn_all hL_pos).1
    refine (hsq_int.const_mul MV).mono'
      (hV_cont.mul ((contDiff_gaussianTestFn L).continuous.pow 2)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (gaussianTestFn L x))]
    exact mul_le_mul_of_nonneg_right (hMV x) (sq_nonneg _)
  have hd_int : Integrable (fun x : ℝ ↦ deriv (gaussianTestFn L) x ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm
        (memLp_gaussianTestFn_all hL_pos).2.1.aestronglyMeasurable).mp
        (memLp_gaussianTestFn_all hL_pos).2.1
  rw [integral_sub hd_int hV_int, integral_deriv_gaussianTestFn_sq hL_pos]
  have hpot_ge : c₀ ≤ ∫ x : ℝ, V x * gaussianTestFn L x ^ 2 := by
    have h1 : ∫ x in Ioc (x₀ - r') (x₀ + r'), V x * gaussianTestFn L x ^ 2 ≤
        ∫ x : ℝ, V x * gaussianTestFn L x ^ 2 :=
      setIntegral_le_integral hV_int (Eventually.of_forall fun x ↦
        mul_nonneg (hV_nonneg x) (sq_nonneg _))
    have h2 : ∫ _x in Ioc (x₀ - r') (x₀ + r'),
        ((V x₀ / 2) * Real.exp (-2 * (|x₀| + r') ^ 2)) ≤
        ∫ x in Ioc (x₀ - r') (x₀ + r'), V x * gaussianTestFn L x ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hV_int.integrableOn
        measurableSet_Ioc fun x hx ↦ ?_
      have hx_abs : |x| ≤ |x₀| + r' := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, neg_abs_le x₀, le_abs_self x₀]
      have hx_sq : x ^ 2 ≤ (|x₀| + r') ^ 2 := by
        have h1' : -(|x₀| + r') ≤ x ∧ x ≤ |x₀| + r' := abs_le.mp hx_abs
        nlinarith [abs_nonneg x₀]
      have hL_sq : 1 ≤ L ^ 2 := by nlinarith
      have hexp_le : Real.exp (-2 * (|x₀| + r') ^ 2) ≤ gaussianTestFn L x ^ 2 := by
        dsimp only [gaussianTestFn]
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have harg : (2 : ℕ) * (-x ^ 2 / L ^ 2) = -(2 * x ^ 2) / L ^ 2 := by push_cast; ring
        rw [harg, le_div_iff₀ (sq_pos_of_pos hL_pos)]
        nlinarith [sq_nonneg x]
      exact mul_le_mul (hV_Ioc x hx) hexp_le (Real.exp_pos _).le (hV_nonneg x)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)] at h2
    have hlen : x₀ + r' - (x₀ - r') = 2 * r' := by ring
    rw [hlen] at h2
    exact h2.trans h1
  have hkin_lt : L⁻¹ * Real.sqrt (Real.pi / 2) < c₀ := by
    have hL_ge2 : (Real.sqrt (Real.pi / 2) + 1) / c₀ ≤ L := le_max_right _ _
    have hmul : Real.sqrt (Real.pi / 2) + 1 ≤ L * c₀ := (div_le_iff₀ hc₀_pos).mp hL_ge2
    have hlt : Real.sqrt (Real.pi / 2) < L * c₀ := by linarith
    rw [inv_mul_lt_iff₀ hL_pos]
    linarith
  linarith

/-- Sufficient integral criterion: if `q : ℝ → ℝ` is continuous with limit `q_inf` at `±∞` and
`q - q_inf` is integrable with strictly positive integral `∫ x, (q x - q_inf) > 0`, then
`principalEigenvalue1D q > q_inf` and admits a normalized positive principal eigenfunction. -/
theorem exists_pos_principalEigenpair1D_of_integral_pos {q : ℝ → ℝ} {q_inf : ℝ}
    (hq_cont : Continuous q) (hq_top : Tendsto q atTop (𝓝 q_inf))
    (hq_bot : Tendsto q atBot (𝓝 q_inf))
    (hq_int : Integrable (fun x : ℝ ↦ q x - q_inf) volume)
    (hq_pos : 0 < ∫ x : ℝ, (q x - q_inf)) :
    ∃ φ : ℝ → ℝ, q_inf < principalEigenvalue1D q ∧
      IsPrincipalEigenpair1D q (principalEigenvalue1D q) φ := by
  let V : ℝ → ℝ := fun x ↦ q x - q_inf
  have hV_cont : Continuous V := hq_cont.sub continuous_const
  let L : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hL_pos (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  let F : ℕ → ℝ → ℝ := fun n x ↦ V x * gaussianTestFn (L n) x ^ 2
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (hV_cont.mul ((contDiff_gaussianTestFn (L n)).continuous.pow 2)).aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ |V x| := by
    filter_upwards with x
    dsimp only [F, gaussianTestFn]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.exp _)), ← Real.exp_nat_mul]
    have hexp_le : Real.exp ((2 : ℕ) * (-x ^ 2 / L n ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (2 : ℕ) * (-x ^ 2 / L n ^ 2) = -(2 * x ^ 2 / L n ^ 2) := by push_cast; ring
      rw [this]
      exact neg_nonpos.mpr (div_nonneg (by positivity) (sq_nonneg _))
    exact mul_le_of_le_one_right (abs_nonneg _) hexp_le
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (V x)) := by
    filter_upwards with x
    have hL_top : Tendsto L atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have harg : Tendsto (fun n : ℕ ↦ (2 : ℕ) * (-x ^ 2 / L n ^ 2)) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun n : ℕ ↦ L n ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL_top
      have hdiv : Tendsto (fun n : ℕ ↦ -x ^ 2 / L n ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq_top
      simpa only [mul_zero] using tendsto_const_nhds.mul hdiv
    have hexp : Tendsto (fun n : ℕ ↦ gaussianTestFn (L n) x ^ 2) atTop (𝓝 1) := by
      have h1 : (fun n : ℕ ↦ gaussianTestFn (L n) x ^ 2) =
          fun n : ℕ ↦ Real.exp ((2 : ℕ) * (-x ^ 2 / L n ^ 2)) := by
        ext n; dsimp only [gaussianTestFn]; rw [← Real.exp_nat_mul]
      rw [h1]
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
    simpa only [F, mul_one] using tendsto_const_nhds.mul hexp
  have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ |V x|)
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hq_int.norm hF_lim
  have hkin_lim : Tendsto (fun n : ℕ ↦ ∫ x : ℝ,
    deriv (gaussianTestFn (L n)) x ^ 2) atTop (𝓝 0) := by
    have hL_top : Tendsto L atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ ↦ (L n)⁻¹ * Real.sqrt (Real.pi / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp hL_top).mul tendsto_const_nhds
    exact h1.congr fun n ↦ (integral_deriv_gaussianTestFn_sq (hL_pos n)).symm
  have hdiff_lim : Tendsto
      (fun n : ℕ ↦ (∫ x : ℝ, deriv (gaussianTestFn (L n)) x ^ 2) - ∫ x : ℝ, F n x)
      atTop (𝓝 (0 - ∫ x : ℝ, V x)) := hkin_lim.sub hdom
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff_lim.eventually (Iio_mem_nhds (sub_neg.mpr hq_pos)))
  have hN_neg : (∫ x : ℝ, deriv (gaussianTestFn (L N)) x ^ 2) - ∫ x : ℝ, F N x < 0 := hN N le_rfl
  have hd_int : Integrable (fun x : ℝ ↦ deriv (gaussianTestFn (L N)) x ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm
        (memLp_gaussianTestFn_all (hL_pos N)).2.1.aestronglyMeasurable).mp
        (memLp_gaussianTestFn_all (hL_pos N)).2.1
  have hFN_int : Integrable (F N) volume :=
    (hq_int.norm).mono' (hF_meas N) (hF_bound N)
  rw [← integral_sub hd_int hFN_int] at hN_neg
  exact exists_pos_principalEigenpair1D_of_rayleigh hq_cont hq_top hq_bot
    ⟨gaussianTestFn (L N), contDiff_gaussianTestFn (L N),
      (memLp_gaussianTestFn_all (hL_pos N)).1,
      (memLp_gaussianTestFn_all (hL_pos N)).2.1,
      (memLp_gaussianTestFn_all (hL_pos N)).2.2,
      ⟨0, (Real.exp_pos _).ne'⟩, hN_neg⟩

private lemma tendsto_sinh_atTop_local : Tendsto Real.sinh atTop atTop := by
  have hlow : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / 2) atTop atTop :=
    (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds).atTop_div_const two_pos
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma tendsto_sinh_atBot_local : Tendsto Real.sinh atBot atBot := by
  have hneg : Tendsto (fun x : ℝ ↦ -Real.sinh (-x)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_sinh_atTop_local.comp tendsto_neg_atBot_atTop)
  exact hneg.congr fun x ↦ by rw [Real.sinh_neg, neg_neg]

private lemma tendsto_cosh_atTop_local : Tendsto Real.cosh atTop atTop := by
  have hlow : Tendsto (fun x : ℝ ↦ Real.exp x / 2) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_div_const two_pos
  refine tendsto_atTop_mono (fun x ↦ ?_) hlow
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

private lemma tendsto_cosh_atBot_local : Tendsto Real.cosh atBot atTop := by
  have hlow : Tendsto (fun x : ℝ ↦ Real.exp (-x) / 2) atBot atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_div_const two_pos
  refine tendsto_atTop_mono (fun x ↦ ?_) hlow
  rw [Real.cosh_eq]
  linarith [Real.exp_pos x]

/-- Exact Pöschl–Teller principal eigenpair: for any `c : ℝ`, `(c + 1, x ↦ π⁻¹ sech x)` is a
normalized positive principal eigenpair of `q(x) = c + 2 sech²(x)`. -/
theorem poschlTellerPrincipalEigenpair1D (c : ℝ) :
    IsPrincipalEigenpair1D (fun x : ℝ ↦ c + 2 * (Real.cosh x)⁻¹ ^ 2) (c + 1)
      (fun x : ℝ ↦ Real.pi⁻¹ * (Real.cosh x)⁻¹) := by
  have hinv_cosh_int : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹) volume := by
    have hdom := (memLp_one_iff_integrable.mp
      (MeasureTheory.memLp_exp_neg_mul_abs zero_lt_one le_rfl)).const_mul 2
    have hcosh_meas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.cosh x)⁻¹) volume :=
      (Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').aestronglyMeasurable
    refine hdom.mono' hcosh_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos x))]
    have hcosh_ge : Real.exp |x| / 2 ≤ Real.cosh x := by
      rw [Real.cosh_eq]
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
    rw [inv_le_comm₀ (Real.cosh_pos x) (by positivity)]
    have hexp_inv : (2 * Real.exp (-1 * |x|))⁻¹ = Real.exp |x| / 2 := by
      rw [neg_one_mul, Real.exp_neg]
      field_simp [(Real.exp_pos |x|).ne']
    rw [hexp_inv]
    exact hcosh_ge
  have hinv_cosh_integral : ∫ x : ℝ, (Real.cosh x)⁻¹ = Real.pi := by
    have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.arctan (Real.sinh t)) ((Real.cosh x)⁻¹) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (Real.sinh t))
          (1 / (1 + Real.sinh x ^ 2) * Real.cosh x) x :=
        (Real.hasDerivAt_arctan (Real.sinh x)).comp x (Real.hasDerivAt_sinh x)
      have hsq : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq x]
      rw [hsq] at h1
      convert h1 using 1
      field_simp [(Real.cosh_pos x).ne']
    have htop : Tendsto (fun t : ℝ ↦ Real.arctan (Real.sinh t)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_sinh_atTop_local
    have hbot : Tendsto (fun t : ℝ ↦ Real.arctan (Real.sinh t)) atBot (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_sinh_atBot_local
    have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hinv_cosh_int hbot htop
    linarith
  refine
    { pos := fun x ↦ mul_pos (inv_pos.mpr Real.pi_pos) (inv_pos.mpr (Real.cosh_pos x))
      integrable := hinv_cosh_int.const_mul Real.pi⁻¹
      integral_eq_one := by
        rw [MeasureTheory.integral_const_mul, hinv_cosh_integral, inv_mul_cancel₀ Real.pi_pos.ne']
      tendsto_atTop := by
        simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp tendsto_cosh_atTop_local)
      tendsto_atBot := by
        simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp tendsto_cosh_atBot_local)
      ode := ⟨fun x ↦ -Real.pi⁻¹ * Real.sinh x * (Real.cosh x)⁻¹ ^ 2, fun x ↦ ?_⟩ }
  have hinv_deriv : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹)
      (-Real.sinh x * (Real.cosh x)⁻¹ ^ 2) x := by
    convert ((Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne') using 1; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi⁻¹ * (Real.cosh t)⁻¹)
      (-Real.pi⁻¹ * Real.sinh x * (Real.cosh x)⁻¹ ^ 2) x := by
    convert hinv_deriv.const_mul Real.pi⁻¹ using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ -Real.pi⁻¹ * Real.sinh t * (Real.cosh t)⁻¹ ^ 2)
      (-(Real.pi⁻¹ * (Real.cosh x)⁻¹) * (c + 2 * (Real.cosh x)⁻¹ ^ 2 - (c + 1))) x := by
    have ha := (((Real.hasDerivAt_sinh x).const_mul (-Real.pi⁻¹)).mul (hinv_deriv.pow 2))
    convert ha using 1
    have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hsq : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    dsimp only [Pi.pow_apply, Pi.mul_apply]
    norm_num
    field_simp [hcosh_ne]
    nlinarith [hsq]
  exact ⟨h1, h2⟩

/-- Non-existence of a normalized positive principal eigenpair for any constant potential `c`. -/
theorem not_exists_pos_principalEigenpair1D_const (c : ℝ) :
    ¬ ∃ lam : ℝ, ∃ φ : ℝ → ℝ, IsPrincipalEigenpair1D (fun _ ↦ c) lam φ := by
  rintro ⟨lam, φ, h⟩
  have hlt : lam < c := h.lt_of_le (fun _ ↦ le_rfl)
  obtain ⟨φ', hφ'⟩ := h.ode
  have hmono : Monotone (-φ') :=
    monotone_of_deriv_nonneg (fun x ↦ (hφ' x).2.neg.differentiableAt) fun x ↦ by
      rw [(hφ' x).2.neg.deriv]
      nlinarith [h.pos x]
  have hφ'0 : ∀ x : ℝ, φ' x = 0 := fun x ↦ neg_eq_zero.mp <|
    deriv_eq_zero_of_monotone_tendsto_zero (fun y ↦ (hφ' y).1.neg) hmono
      (by rw [Pi.neg_def]; simpa only [neg_zero] using h.tendsto_atTop.neg)
      (by rw [Pi.neg_def]; simpa only [neg_zero] using h.tendsto_atBot.neg) x
  have hconst : ∀ x : ℝ, φ x = φ 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hφ' y).1.differentiableAt)
      (fun y ↦ by rw [(hφ' y).1.deriv, hφ'0 y]) x 0
  have h0 : φ 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (h.tendsto_atTop.congr fun x ↦ hconst x)
  linarith [h.pos 0]

end WholeSpaceSchrodinger
