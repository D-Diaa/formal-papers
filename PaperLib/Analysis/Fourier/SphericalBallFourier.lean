/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalized in PaperLib
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Radial Profile and $L^1$ Lower Bound for the Ball Fourier Kernel

This module establishes the radial reduction and $L^1$ lower bound of order $R^{(n-1)/2}$ for the
Euclidean Fourier transform of the unit ball indicator in $\mathbb{R}^n$ ($n \ge 2$), proved
entirely under standard Lean axioms without Bessel asymptotics or stationary phase.

## Main Definitions and Theorems

* `PaperLib.Fourier.radialBallProfile`: the radial cosine transform
  $\varphi_n(t) = \int_{-1}^{1} (1 - s^2)^{(n-1)/2} \cos(ts)\,ds$.
* `PaperLib.Fourier.ballFourierKernel`: the Euclidean Fourier transform
  $\widehat{\mathbf{1}_{B_r}}(x)$ of the closed ball of radius $r$ in $\mathbb{R}^n$.
* `PaperLib.Fourier.exists_pos_le_integral_radialBallProfile`:
  Liouville-energy lower bound $\int_0^R t^{n-1} |\varphi_n(t)|\,dt \ge c R^{(n-1)/2}$ for large
  $R$.
* `PaperLib.Fourier.exists_pos_le_setIntegral_norm_ballFourierKernel`:
  $\int_{B(0, R)} |\widehat{\mathbf{1}_{B_1}}(x)|\,dx \ge c R^{(n-1)/2}$ for large $R$.
* `PaperLib.Fourier.ballFourierKernel_eq_scale`:
  scaling identity $\widehat{\mathbf{1}_{B_r}}(x) = r^n \widehat{\mathbf{1}_{B_1}}(rx)$ for
  $r > 0$.

## References

* K. I. Babenko, *On summability and convergence of eigenfunction expansions of a differential
  operator*, Mat. Sb. **91(133)** (1973), 147–201.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter IV, Section 3.
-/

public section

open MeasureTheory Real Set Filter
open scoped FourierTransform Pointwise RealInnerProductSpace Topology

namespace PaperLib.Fourier

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x := by
  have h2 : HasDerivAt (fun t ↦ f t ^ 2) ((2 : ℕ) * f x ^ (2 - 1) * f') x := h.pow 2
  rwa [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, pow_one] at h2

/-! ### 1. Radial Cosine Profile and Its Second-Order Differential Equation -/

/-- The one-dimensional radial cosine transform governing the Fourier transform of the Euclidean
unit ball in $\mathbb{R}^n$:
$\varphi_n(t) = \int_{-1}^1 (1 - s^2)^{(n-1)/2} \cos(ts)\,ds$. -/
noncomputable def radialBallProfile (n : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (((n : ℝ) - 1) / 2) * Real.cos (t * s)

private noncomputable def radialBallProfileDeriv (n : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, -((1 - s ^ 2) ^ (((n : ℝ) - 1) / 2) * s * Real.sin (t * s))

private noncomputable def radialBallProfileDeriv2 (n : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, -((1 - s ^ 2) ^ (((n : ℝ) - 1) / 2) * s ^ 2 * Real.cos (t * s))

private lemma one_sub_sq_nonneg_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 ≤ 1 - s ^ 2 := by
  nlinarith [hs.1, hs.2]

private lemma one_sub_sq_le_one (s : ℝ) : 1 - s ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg s]

private lemma rpow_one_sub_sq_le_one {s p : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hp : 0 ≤ p) :
    (1 - s ^ 2) ^ p ≤ 1 :=
  Real.rpow_le_one (one_sub_sq_nonneg_of_mem_Icc hs) (one_sub_sq_le_one s) hp

private lemma continuous_rpow_one_sub_sq {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ p :=
  Continuous.rpow_const (continuous_const.sub (continuous_pow 2)) fun _ ↦ Or.inr hp

private lemma radialBallProfile_zero_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < radialBallProfile n 0 := by
  unfold radialBallProfile
  simp only [zero_mul, Real.cos_zero, mul_one]
  set p : ℝ := ((n : ℝ) - 1) / 2
  have hp : 0 ≤ p := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [p]; linarith
  have hcont : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ p := continuous_rpow_one_sub_sq hp
  have hlow : (3 / 4 : ℝ) ^ p ≤
      ∫ s in (-1 / 2 : ℝ)..(1 / 2), (1 - s ^ 2) ^ p := by
    have hconst : ∫ _s in (-1 / 2 : ℝ)..(1 / 2), (3 / 4 : ℝ) ^ p = (3 / 4 : ℝ) ^ p := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const (μ := volume))
      (hcont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2)) fun s hs ↦ ?_
    refine Real.rpow_le_rpow (by norm_num) ?_ hp
    nlinarith [hs.1, hs.2]
  have hsplit : ∫ s in (-1 / 2 : ℝ)..(1 / 2), (1 - s ^ 2) ^ p ≤
      ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ p := by
    have h1 : 0 ≤ ∫ s in (-1 : ℝ)..(-1 / 2), (1 - s ^ 2) ^ p :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
        Real.rpow_nonneg (one_sub_sq_nonneg_of_mem_Icc ⟨hs.1, hs.2.trans (by norm_num)⟩) p
    have h2 : 0 ≤ ∫ s in (1 / 2 : ℝ)..1, (1 - s ^ 2) ^ p :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
        Real.rpow_nonneg (one_sub_sq_nonneg_of_mem_Icc ⟨(by norm_num : (-1 : ℝ) ≤ 1 / 2).trans hs.1,
          hs.2⟩) p
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1) (-1 / 2))
      (hcont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1) (1 / 2))
      (hcont.intervalIntegrable (μ := volume) (1 / 2) 1)
    linarith
  have hpos : (0 : ℝ) < (3 / 4 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  linarith

private lemma hasDerivAt_radialBallProfile {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (radialBallProfile n) (radialBallProfileDeriv n t) t := by
  set p : ℝ := ((n : ℝ) - 1) / 2
  have hp : 0 ≤ p := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [p]; linarith
  have hcont_p : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ p := continuous_rpow_one_sub_sq hp
  let μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun u s ↦ (1 - s ^ 2) ^ p * Real.cos (u * s)
  let F' : ℝ → ℝ → ℝ := fun u s ↦ -((1 - s ^ 2) ^ p * s * Real.sin (u * s))
  have hrew : radialBallProfile n = fun u ↦ ∫ s, F u s ∂μ := by
    ext u; exact intervalIntegral.integral_of_le (by norm_num)
  have hrew' : radialBallProfileDeriv n t = ∫ s, F' t s ∂μ :=
    intervalIntegral.integral_of_le (by norm_num)
  rw [hrew, hrew']
  have hF_cont : ∀ u : ℝ, Continuous (F u) := fun u ↦
    hcont_p.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hF'_cont : Continuous (F' t) :=
    ((hcont_p.mul continuous_id).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).neg
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun u ↦ (hF_cont u).aestronglyMeasurable)
    ((hF_cont t).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    hF'_cont.aestronglyMeasurable
    (bound := fun _ ↦ (1 : ℝ))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs u _
      have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hs
      have h1 : |(1 - s ^ 2) ^ p| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg (one_sub_sq_nonneg_of_mem_Icc hs') p)]
        exact rpow_one_sub_sq_le_one hs' hp
      have h2 : |s| ≤ 1 := abs_le.mpr hs'
      have h3 : |Real.sin (u * s)| ≤ 1 := Real.abs_sin_le_one _
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
      have h12 : |(1 - s ^ 2) ^ p| * |s| ≤ 1 := by
        nlinarith [abs_nonneg ((1 - s ^ 2) ^ p), abs_nonneg s]
      nlinarith [abs_nonneg (Real.sin (u * s)),
        mul_nonneg (abs_nonneg ((1 - s ^ 2) ^ p)) (abs_nonneg s)])
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun s u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * s) s u := by
        simpa using (hasDerivAt_id u).mul_const s
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (x * s)) (-Real.sin (u * s) * s) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (u * s)).comp u h1
      have h3 := h2.const_mul ((1 - s ^ 2) ^ p)
      convert h3 using 1
      dsimp only [F']; ring)
  exact hres.2

private lemma hasDerivAt_radialBallProfileDeriv {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (radialBallProfileDeriv n) (radialBallProfileDeriv2 n t) t := by
  set p : ℝ := ((n : ℝ) - 1) / 2
  have hp : 0 ≤ p := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [p]; linarith
  have hcont_p : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ p := continuous_rpow_one_sub_sq hp
  let μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun u s ↦ -((1 - s ^ 2) ^ p * s * Real.sin (u * s))
  let F' : ℝ → ℝ → ℝ := fun u s ↦ -((1 - s ^ 2) ^ p * s ^ 2 * Real.cos (u * s))
  have hrew : radialBallProfileDeriv n = fun u ↦ ∫ s, F u s ∂μ := by
    ext u; exact intervalIntegral.integral_of_le (by norm_num)
  have hrew' : radialBallProfileDeriv2 n t = ∫ s, F' t s ∂μ :=
    intervalIntegral.integral_of_le (by norm_num)
  rw [hrew, hrew']
  have hF_cont : ∀ u : ℝ, Continuous (F u) := fun u ↦
    ((hcont_p.mul continuous_id).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).neg
  have hF'_cont : Continuous (F' t) :=
    ((hcont_p.mul (continuous_pow 2)).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).neg
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun u ↦ (hF_cont u).aestronglyMeasurable)
    ((hF_cont t).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    hF'_cont.aestronglyMeasurable
    (bound := fun _ ↦ (1 : ℝ))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs u _
      have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hs
      have h1 : |(1 - s ^ 2) ^ p| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg (one_sub_sq_nonneg_of_mem_Icc hs') p)]
        exact rpow_one_sub_sq_le_one hs' hp
      have h2 : |s ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg s)]
        nlinarith [hs'.1, hs'.2]
      have h3 : |Real.cos (u * s)| ≤ 1 := Real.abs_cos_le_one _
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
      have h12 : |(1 - s ^ 2) ^ p| * |s ^ 2| ≤ 1 := by
        nlinarith [abs_nonneg ((1 - s ^ 2) ^ p), abs_nonneg (s ^ 2)]
      nlinarith [abs_nonneg (Real.cos (u * s)),
        mul_nonneg (abs_nonneg ((1 - s ^ 2) ^ p)) (abs_nonneg (s ^ 2))])
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun s u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * s) s u := by
        simpa using (hasDerivAt_id u).mul_const s
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (x * s)) (Real.cos (u * s) * s) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (u * s)).comp u h1
      have h3 : HasDerivAt (fun x : ℝ ↦ -((1 - s ^ 2) ^ p * s * Real.sin (x * s)))
          (-((1 - s ^ 2) ^ p * s * (Real.cos (u * s) * s))) u :=
        (h2.const_mul ((1 - s ^ 2) ^ p * s)).neg
      convert h3 using 1
      dsimp only [F']; ring)
  exact hres.2

/-- The radial profile $\varphi_n$ satisfies the Bessel-type ODE
$\varphi_n''(t) + \frac{n+1}{t}\varphi_n'(t) + \varphi_n(t) = 0$ for all $t \ne 0$. -/
private lemma radialBallProfile_ode {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    radialBallProfileDeriv2 n t + (((n : ℝ) + 1) / t) * radialBallProfileDeriv n t +
      radialBallProfile n t = 0 := by
  set p : ℝ := ((n : ℝ) - 1) / 2
  have hp_pos : 0 < p := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [p]; linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hcont_p : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ p := continuous_rpow_one_sub_sq hp_pos.le
  have hcont_p1 : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ (p + 1) :=
    continuous_rpow_one_sub_sq hp1_pos.le
  have hsum : radialBallProfileDeriv2 n t + radialBallProfile n t =
      ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (p + 1) * Real.cos (t * s) := by
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ -((1 - s ^ 2) ^ p * s ^ 2 * Real.cos (t * s))) volume (-1) 1 :=
      (((hcont_p.mul (continuous_pow 2)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).neg).intervalIntegrable
        (-1) 1
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s ^ 2) ^ p * Real.cos (t * s)) volume (-1) 1 :=
      (hcont_p.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable (-1) 1
    change (∫ s in (-1 : ℝ)..1, -((1 - s ^ 2) ^ p * s ^ 2 * Real.cos (t * s))) +
        (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ p * Real.cos (t * s)) = _
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hnn : 0 ≤ 1 - s ^ 2 := one_sub_sq_nonneg_of_mem_Icc hs
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, Real.zero_rpow hp_pos.ne', Real.zero_rpow hp1_pos.ne']
      ring
    · rw [Real.rpow_add hpos, Real.rpow_one]
      ring
  have hibp : ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (p + 1) * Real.cos (t * s) =
      -((((n : ℝ) + 1) / t) * radialBallProfileDeriv n t) := by
    let u : ℝ → ℝ := fun s ↦ (1 - s ^ 2) ^ (p + 1)
    let u' : ℝ → ℝ := fun s ↦ -(((n : ℝ) + 1) * (1 - s ^ 2) ^ p * s)
    let v : ℝ → ℝ := fun s ↦ Real.sin (t * s) / t
    let v' : ℝ → ℝ := fun s ↦ Real.cos (t * s)
    have hu_deriv : ∀ s ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt u (u' s) s := by
      intro s hs
      have hs1 : -1 < s := by simpa [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1)] using hs.1
      have hs2 : s < 1 := by simpa [max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] using hs.2
      have hpos : 0 < 1 - s ^ 2 := by nlinarith
      have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s := by
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
          have h := hasDerivAt_fun_sq (hasDerivAt_id s)
          rwa [mul_one] at h
        have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - 2 * s) s :=
          (hasDerivAt_const s (1 : ℝ)).sub hsq
        rwa [zero_sub, ← neg_mul] at hsub
      have houter : HasDerivAt (fun y : ℝ ↦ y ^ (p + 1)) ((p + 1) * (1 - s ^ 2) ^ (p + 1 - 1))
          (1 - s ^ 2) := Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      have hcomp : HasDerivAt u ((p + 1) * (1 - s ^ 2) ^ (p + 1 - 1) * (-2 * s)) s := by
        simpa [u, Function.comp_def] using houter.comp s hinner
      have heq : (p + 1) * (1 - s ^ 2) ^ (p + 1 - 1) * (-2 * s) = u' s := by
        rw [show p + 1 - 1 = p by ring]
        dsimp only [u', p]; ring
      rwa [heq] at hcomp
    have hv_deriv : ∀ s ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt v (v' s) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ t * x) t s := by
        simpa using (hasDerivAt_id s).const_mul t
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (t * x)) (Real.cos (t * s) * t) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (t * s)).comp s h1
      have h3 : HasDerivAt v (Real.cos (t * s) * t / t) s := h2.div_const t
      have heq : Real.cos (t * s) * t / t = v' s := by
        dsimp only [v']; field_simp [ht]
      rwa [heq] at h3
    have hu'_int : IntervalIntegrable u' volume (-1) 1 :=
      (((continuous_const.mul hcont_p).mul continuous_id).neg).intervalIntegrable _ _
    have hv'_int : IntervalIntegrable v' volume (-1) 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hformula := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := u) (v := v) (u' := u') (v' := v')
      hcont_p1.continuousOn
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const t).continuousOn
      hu_deriv hv_deriv hu'_int hv'_int
    have hu1 : u 1 = 0 := by simp [u, Real.zero_rpow hp1_pos.ne']
    have hum1 : u (-1) = 0 := by simp [u, Real.zero_rpow hp1_pos.ne']
    rw [hu1, hum1, zero_mul, zero_mul, sub_zero, zero_sub] at hformula
    change ∫ s in (-1 : ℝ)..1, u s * v' s = _
    rw [hformula]
    unfold radialBallProfileDeriv
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [u', v, p]
    ring
  linarith

/-! ### 2. Liouville Normal Form and Lower Bound for $\int_0^R t^{n-1} |\varphi_n(t)|\,dt$ -/

private noncomputable def liouvilleU (n : ℕ) (t : ℝ) : ℝ :=
  t ^ (((n : ℝ) + 1) / 2) * radialBallProfile n t

private noncomputable def liouvilleU' (n : ℕ) (t : ℝ) : ℝ :=
  (((n : ℝ) + 1) / 2) * t ^ ((((n : ℝ) + 1) / 2) - 1) * radialBallProfile n t +
    t ^ (((n : ℝ) + 1) / 2) * radialBallProfileDeriv n t

private noncomputable def liouvilleU'' (n : ℕ) (t : ℝ) : ℝ :=
  -(1 - (((n : ℝ) ^ 2 - 1) / 4) / t ^ 2) * liouvilleU n t

private lemma hasDerivAt_liouvilleU {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (liouvilleU n) (liouvilleU' n t) t := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (((n : ℝ) + 1) / 2))
      ((((n : ℝ) + 1) / 2) * t ^ ((((n : ℝ) + 1) / 2) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  exact hpow.mul (hasDerivAt_radialBallProfile hn t)

private lemma hasDerivAt_liouvilleU' {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (liouvilleU' n) (liouvilleU'' n t) t := by
  set α : ℝ := ((n : ℝ) + 1) / 2
  set c_ode : ℝ := ((n : ℝ) ^ 2 - 1) / 4
  have h2α : 2 * α = (n : ℝ) + 1 := by dsimp only [α]; ring
  have hα_prod : α * (α - 1) = c_ode := by dsimp only [α, c_ode]; ring
  have hpow1 : HasDerivAt (fun x : ℝ ↦ x ^ (α - 1)) ((α - 1) * t ^ (α - 1 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hpow0 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hφ := hasDerivAt_radialBallProfile hn t
  have hφ' := hasDerivAt_radialBallProfileDeriv hn t
  have hsum : HasDerivAt (liouvilleU' n)
      (α * ((α - 1) * t ^ (α - 1 - 1)) * radialBallProfile n t +
        α * t ^ (α - 1) * radialBallProfileDeriv n t +
        (α * t ^ (α - 1) * radialBallProfileDeriv n t +
          t ^ α * radialBallProfileDeriv2 n t)) t :=
    ((hpow1.const_mul α).mul hφ).add (hpow0.mul hφ')
  have hode := radialBallProfile_ode hn ht.ne'
  have hpow_m1 : t ^ (α - 1) = t ^ α / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  have hpow_m2 : t ^ (α - 1 - 1) = t ^ α / t ^ 2 := by
    rw [show α - 1 - 1 = α - 2 by ring, Real.rpow_sub ht, Real.rpow_two]
  have heq : α * ((α - 1) * t ^ (α - 1 - 1)) * radialBallProfile n t +
      α * t ^ (α - 1) * radialBallProfileDeriv n t +
      (α * t ^ (α - 1) * radialBallProfileDeriv n t +
        t ^ α * radialBallProfileDeriv2 n t) = liouvilleU'' n t := by
    unfold liouvilleU'' liouvilleU
    change α * ((α - 1) * t ^ (α - 1 - 1)) * radialBallProfile n t +
      α * t ^ (α - 1) * radialBallProfileDeriv n t +
      (α * t ^ (α - 1) * radialBallProfileDeriv n t +
        t ^ α * radialBallProfileDeriv2 n t) =
      -(1 - c_ode / t ^ 2) * (t ^ α * radialBallProfile n t)
    rw [hpow_m1, hpow_m2]
    have ht0 : t ≠ 0 := ht.ne'
    have hdiff : (α * ((α - 1) * (t ^ α / t ^ 2)) * radialBallProfile n t +
        α * (t ^ α / t) * radialBallProfileDeriv n t +
        (α * (t ^ α / t) * radialBallProfileDeriv n t +
          t ^ α * radialBallProfileDeriv2 n t)) -
        (-(1 - c_ode / t ^ 2) * (t ^ α * radialBallProfile n t)) =
        t ^ α * (radialBallProfileDeriv2 n t + (((n : ℝ) + 1) / t) * radialBallProfileDeriv n t +
          radialBallProfile n t) := by
      rw [← h2α, ← hα_prod]
      field_simp [ht0]
      ring
    rw [hode, mul_zero] at hdiff
    linarith
  rwa [heq] at hsum

private lemma liouvilleU_nondeg {n : ℕ} (hn : 2 ≤ n) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    0 < liouvilleU n T₀ ^ 2 + liouvilleU' n T₀ ^ 2 := by
  set c_ode : ℝ := ((n : ℝ) ^ 2 - 1) / 4
  have hc_pos : 0 < c_ode := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [c_ode]; nlinarith
  by_contra hle
  push Not at hle
  have hu0 : liouvilleU n T₀ = 0 := by
    nlinarith [sq_nonneg (liouvilleU n T₀), sq_nonneg (liouvilleU' n T₀)]
  have hu'0 : liouvilleU' n T₀ = 0 := by
    nlinarith [sq_nonneg (liouvilleU n T₀), sq_nonneg (liouvilleU' n T₀)]
  have hφ_vanish : ∀ a : ℝ, 0 < a → a ≤ T₀ → radialBallProfile n a = 0 := by
    intro a ha haT
    set M : ℝ := c_ode / a ^ 2
    let V : ℝ → ℝ := fun t ↦ Real.exp (M * t) * (liouvilleU n t ^ 2 + liouvilleU' n t ^ 2)
    have hV_deriv : ∀ t ∈ Icc a T₀,
        HasDerivAt V (Real.exp (M * t) *
          (M * (liouvilleU n t ^ 2 + liouvilleU' n t ^ 2) +
            2 * (c_ode / t ^ 2) * liouvilleU n t * liouvilleU' n t)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (M * x)) (Real.exp (M * t) * M) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ M * x) M t := by
          simpa using (hasDerivAt_id t).const_mul M
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (M * t)).comp t h1
      have h1 : HasDerivAt (fun x : ℝ ↦ liouvilleU n x ^ 2)
          (2 * liouvilleU n t * liouvilleU' n t) t :=
        hasDerivAt_fun_sq (hasDerivAt_liouvilleU hn ht_pos)
      have h2 : HasDerivAt (fun x : ℝ ↦ liouvilleU' n x ^ 2)
          (2 * liouvilleU' n t * liouvilleU'' n t) t :=
        hasDerivAt_fun_sq (hasDerivAt_liouvilleU' hn ht_pos)
      have hprod : HasDerivAt V
          (Real.exp (M * t) * M * (liouvilleU n t ^ 2 + liouvilleU' n t ^ 2) +
            Real.exp (M * t) *
              (2 * liouvilleU n t * liouvilleU' n t + 2 * liouvilleU' n t * liouvilleU'' n t)) t :=
        hexp.mul (h1.add h2)
      have heq : Real.exp (M * t) * M * (liouvilleU n t ^ 2 + liouvilleU' n t ^ 2) +
          Real.exp (M * t) *
            (2 * liouvilleU n t * liouvilleU' n t + 2 * liouvilleU' n t * liouvilleU'' n t) =
          Real.exp (M * t) *
            (M * (liouvilleU n t ^ 2 + liouvilleU' n t ^ 2) +
              2 * (c_ode / t ^ 2) * liouvilleU n t * liouvilleU' n t) := by
        unfold liouvilleU''
        change Real.exp (M * t) * M * (liouvilleU n t ^ 2 + liouvilleU' n t ^ 2) +
          Real.exp (M * t) *
            (2 * liouvilleU n t * liouvilleU' n t +
              2 * liouvilleU' n t * (-(1 - c_ode / t ^ 2) * liouvilleU n t)) = _
        ring
      rwa [heq] at hprod
    have hV_mono : MonotoneOn V (Icc a T₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a T₀)
        (fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hV_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht' : t ∈ Icc a T₀ := interior_subset ht
      rw [(hV_deriv t ht').deriv]
      have hct : c_ode / t ^ 2 ≤ M :=
        div_le_div_of_nonneg_left hc_pos.le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le ht'.1 2)
      have hct_nn : 0 ≤ c_ode / t ^ 2 := div_nonneg hc_pos.le (sq_nonneg t)
      have hquad : -(liouvilleU n t ^ 2 + liouvilleU' n t ^ 2) ≤
          2 * liouvilleU n t * liouvilleU' n t := by
        nlinarith [sq_nonneg (liouvilleU n t + liouvilleU' n t)]
      have hinner : 0 ≤ M * (liouvilleU n t ^ 2 + liouvilleU' n t ^ 2) +
          2 * (c_ode / t ^ 2) * liouvilleU n t * liouvilleU' n t := by
        nlinarith [sq_nonneg (liouvilleU n t), sq_nonneg (liouvilleU' n t)]
      exact mul_nonneg (Real.exp_pos _).le hinner
    have hVa_le : V a ≤ V T₀ := hV_mono ⟨le_rfl, haT⟩ ⟨haT, le_rfl⟩ haT
    have hVT₀ : V T₀ = 0 := by simp [V, hu0, hu'0]
    have hVa_nn : 0 ≤ V a :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hVa0 : V a = 0 := le_antisymm (hVa_le.trans_eq hVT₀) hVa_nn
    have hsq0 : liouvilleU n a ^ 2 + liouvilleU' n a ^ 2 = 0 :=
      (mul_eq_zero.mp hVa0).resolve_left (Real.exp_pos _).ne'
    have hua0 : liouvilleU n a = 0 := by
      nlinarith [sq_nonneg (liouvilleU n a), sq_nonneg (liouvilleU' n a)]
    unfold liouvilleU at hua0
    exact (mul_eq_zero.mp hua0).resolve_left (Real.rpow_pos_of_pos ha _).ne'
  have hφ0_pos : 0 < radialBallProfile n 0 := radialBallProfile_zero_pos hn
  have hφ_cont : ContinuousAt (radialBallProfile n) 0 :=
    (hasDerivAt_radialBallProfile hn 0).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont (radialBallProfile n 0) hφ0_pos
  let a : ℝ := min (δ / 2) T₀
  have ha_pos : 0 < a := lt_min (half_pos hδ_pos) hT₀
  have ha_le : a ≤ T₀ := min_le_right _ _
  have ha_lt : dist a 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hdist := hδ ha_lt
  rw [hφ_vanish a ha_pos ha_le, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hφ0_pos] at hdist
  exact lt_irrefl _ hdist

private lemma liouvilleU_energy_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ T₀ A B : ℝ, 0 < T₀ ∧ 0 < A ∧ A ≤ B ∧
      ∀ t : ℝ, T₀ ≤ t →
        A ≤ liouvilleU' n t ^ 2 + liouvilleU n t ^ 2 ∧
        liouvilleU' n t ^ 2 + liouvilleU n t ^ 2 ≤ B := by
  set c_ode : ℝ := ((n : ℝ) ^ 2 - 1) / 4
  have hc_pos : 0 < c_ode := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [c_ode]; nlinarith
  set T₀ : ℝ := 2 * Real.sqrt c_ode + 1
  have hT₀_pos : 0 < T₀ := by positivity
  have hw_ge : ∀ {t : ℝ}, T₀ ≤ t → (3 / 4 : ℝ) ≤ 1 - c_ode / t ^ 2 := fun {t} ht ↦ by
    have ht_gt : 2 * Real.sqrt c_ode < t := by linarith
    have ht_sq : 4 * c_ode < t ^ 2 := by
      have hsq : (2 * Real.sqrt c_ode) ^ 2 < t ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg c_ode]) ht_gt
      rw [mul_pow, Real.sq_sqrt hc_pos.le] at hsq
      linarith
    have hdiv : c_ode / t ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le hT₀_pos ht)) (by norm_num)]
      linarith
    linarith
  have hw_le : ∀ {t : ℝ}, 0 < t → 1 - c_ode / t ^ 2 ≤ 1 := fun {t} _ ↦ by
    have : 0 ≤ c_ode / t ^ 2 := div_nonneg hc_pos.le (sq_nonneg t)
    linarith
  have hw_deriv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun x : ℝ ↦ 1 - c_ode / x ^ 2) (2 * c_ode / t ^ 3) t := fun {t} ht ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      have h := hasDerivAt_fun_sq (hasDerivAt_id t)
      rwa [mul_one] at h
    have hdiv : HasDerivAt (fun x : ℝ ↦ c_ode / x ^ 2) (-(c_ode * (2 * t)) / (t ^ 2) ^ 2) t := by
      have h := (hasDerivAt_const t c_ode).div hsq (sq_pos_of_pos ht).ne'
      convert h using 1
      ring
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - c_ode / x ^ 2)
        (0 - -(c_ode * (2 * t)) / (t ^ 2) ^ 2) t := (hasDerivAt_const t (1 : ℝ)).sub hdiv
    have heq : 0 - -(c_ode * (2 * t)) / (t ^ 2) ^ 2 = 2 * c_ode / t ^ 3 := by
      have ht0 : t ≠ 0 := ht.ne'
      field_simp [ht0]; ring
    rwa [heq] at hsub
  let E : ℝ → ℝ := fun t ↦ liouvilleU' n t ^ 2 + (1 - c_ode / t ^ 2) * liouvilleU n t ^ 2
  let E_up : ℝ → ℝ := fun t ↦ liouvilleU' n t ^ 2 / (1 - c_ode / t ^ 2) + liouvilleU n t ^ 2
  have hE_deriv : ∀ t ∈ Ici T₀, HasDerivAt E ((2 * c_ode / t ^ 3) * liouvilleU n t ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
    have h1 : HasDerivAt (fun x : ℝ ↦ liouvilleU' n x ^ 2)
        (2 * liouvilleU' n t * liouvilleU'' n t) t :=
      hasDerivAt_fun_sq (hasDerivAt_liouvilleU' hn ht_pos)
    have h2 : HasDerivAt (fun x : ℝ ↦ liouvilleU n x ^ 2)
        (2 * liouvilleU n t * liouvilleU' n t) t :=
      hasDerivAt_fun_sq (hasDerivAt_liouvilleU hn ht_pos)
    have h3 : HasDerivAt E
        (2 * liouvilleU' n t * liouvilleU'' n t +
          ((2 * c_ode / t ^ 3) * liouvilleU n t ^ 2 +
            (1 - c_ode / t ^ 2) * (2 * liouvilleU n t * liouvilleU' n t))) t :=
      h1.add ((hw_deriv ht_pos).mul h2)
    have heq : 2 * liouvilleU' n t * liouvilleU'' n t +
        ((2 * c_ode / t ^ 3) * liouvilleU n t ^ 2 +
          (1 - c_ode / t ^ 2) * (2 * liouvilleU n t * liouvilleU' n t)) =
        (2 * c_ode / t ^ 3) * liouvilleU n t ^ 2 := by
      unfold liouvilleU''
      change 2 * liouvilleU' n t * (-(1 - c_ode / t ^ 2) * liouvilleU n t) +
        ((2 * c_ode / t ^ 3) * liouvilleU n t ^ 2 +
          (1 - c_ode / t ^ 2) * (2 * liouvilleU n t * liouvilleU' n t)) = _
      ring
    rwa [heq] at h3
  have hE_mono : MonotoneOn E (Ici T₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T₀)
      (fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' : t ∈ Ici T₀ := interior_subset ht
    rw [(hE_deriv t ht').deriv]
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht'
    positivity
  have hEup_deriv : ∀ t ∈ Ici T₀,
      HasDerivAt E_up (-((2 * c_ode / t ^ 3) * liouvilleU' n t ^ 2 /
        (1 - c_ode / t ^ 2) ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
    have hw_pos : 0 < 1 - c_ode / t ^ 2 := lt_of_lt_of_le (by norm_num) (hw_ge ht)
    have h1 : HasDerivAt (fun x : ℝ ↦ liouvilleU' n x ^ 2)
        (2 * liouvilleU' n t * liouvilleU'' n t) t :=
      hasDerivAt_fun_sq (hasDerivAt_liouvilleU' hn ht_pos)
    have h2 : HasDerivAt (fun x : ℝ ↦ liouvilleU n x ^ 2)
        (2 * liouvilleU n t * liouvilleU' n t) t :=
      hasDerivAt_fun_sq (hasDerivAt_liouvilleU hn ht_pos)
    have h3 : HasDerivAt E_up
        ((2 * liouvilleU' n t * liouvilleU'' n t * (1 - c_ode / t ^ 2) -
            liouvilleU' n t ^ 2 * (2 * c_ode / t ^ 3)) / (1 - c_ode / t ^ 2) ^ 2 +
          2 * liouvilleU n t * liouvilleU' n t) t :=
      (h1.div (hw_deriv ht_pos) hw_pos.ne').add h2
    have heq : (2 * liouvilleU' n t * liouvilleU'' n t * (1 - c_ode / t ^ 2) -
          liouvilleU' n t ^ 2 * (2 * c_ode / t ^ 3)) / (1 - c_ode / t ^ 2) ^ 2 +
        2 * liouvilleU n t * liouvilleU' n t =
        -((2 * c_ode / t ^ 3) * liouvilleU' n t ^ 2 / (1 - c_ode / t ^ 2) ^ 2) := by
      unfold liouvilleU''
      set w : ℝ := 1 - c_ode / t ^ 2
      have hwn : w ≠ 0 := hw_pos.ne'
      change (2 * liouvilleU' n t * (-w * liouvilleU n t) * w -
          liouvilleU' n t ^ 2 * (2 * c_ode / t ^ 3)) / w ^ 2 +
        2 * liouvilleU n t * liouvilleU' n t =
        -((2 * c_ode / t ^ 3) * liouvilleU' n t ^ 2 / w ^ 2)
      field_simp [hwn]
      ring
    rwa [heq] at h3
  have hEup_anti : AntitoneOn E_up (Ici T₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      (fun t ht ↦ (hEup_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hEup_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' : t ∈ Ici T₀ := interior_subset ht
    rw [(hEup_deriv t ht').deriv]
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht'
    have hnum : 0 ≤ (2 * c_ode / t ^ 3) * liouvilleU' n t ^ 2 / (1 - c_ode / t ^ 2) ^ 2 := by
      positivity
    linarith
  have hnondeg := liouvilleU_nondeg hn hT₀_pos
  refine ⟨T₀, E T₀, E_up T₀, hT₀_pos, ?_, ?_, ?_⟩
  · dsimp only [E]
    have hw0 := hw_ge (le_refl T₀)
    nlinarith [sq_nonneg (liouvilleU n T₀), sq_nonneg (liouvilleU' n T₀), hnondeg]
  · dsimp only [E, E_up]
    have hw0 := hw_ge (le_refl T₀)
    have hw1 := hw_le hT₀_pos
    have h1 : (1 - c_ode / T₀ ^ 2) * liouvilleU n T₀ ^ 2 ≤ liouvilleU n T₀ ^ 2 := by
      nlinarith [sq_nonneg (liouvilleU n T₀)]
    have h2 : liouvilleU' n T₀ ^ 2 ≤ liouvilleU' n T₀ ^ 2 / (1 - c_ode / T₀ ^ 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (liouvilleU' n T₀)]
    linarith
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
    have hw0 := hw_ge ht
    have hw1 := hw_le ht_pos
    have hlo : E T₀ ≤ E t := hE_mono (le_refl T₀) ht ht
    have hhi : E_up t ≤ E_up T₀ := hEup_anti (le_refl T₀) ht ht
    have hE_le : E t ≤ liouvilleU' n t ^ 2 + liouvilleU n t ^ 2 := by
      dsimp only [E]; nlinarith [sq_nonneg (liouvilleU n t)]
    have hle_Eup : liouvilleU' n t ^ 2 + liouvilleU n t ^ 2 ≤ E_up t := by
      dsimp only [E_up]
      have : liouvilleU' n t ^ 2 ≤ liouvilleU' n t ^ 2 / (1 - c_ode / t ^ 2) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg (liouvilleU' n t)]
      linarith
    exact ⟨hlo.trans hE_le, hle_Eup.trans hhi⟩

private lemma liouvilleU_abs_integral_lower {n : ℕ} (hn : 2 ≤ n)
    {T₀ A B a b : ℝ} (hT₀ : 0 < T₀) (hE : ∀ t : ℝ, T₀ ≤ t →
      A ≤ liouvilleU' n t ^ 2 + liouvilleU n t ^ 2 ∧
      liouvilleU' n t ^ 2 + liouvilleU n t ^ 2 ≤ B)
    (ha : T₀ ≤ a) (hab : a ≤ b) :
    A * (b - a) ≤ B + 2 * Real.sqrt B * ∫ t in a..b, |liouvilleU n t| := by
  set c_ode : ℝ := ((n : ℝ) ^ 2 - 1) / 4
  have hc_pos : 0 < c_ode := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [c_ode]; nlinarith
  have hu_cont : ContinuousOn (liouvilleU n) (uIcc a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    exact (hasDerivAt_liouvilleU hn
      (lt_of_lt_of_le hT₀ (ha.trans ht.1))).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn (liouvilleU' n) (uIcc a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    exact (hasDerivAt_liouvilleU' hn
      (lt_of_lt_of_le hT₀ (ha.trans ht.1))).continuousAt.continuousWithinAt
  have hu''_cont : ContinuousOn (liouvilleU'' n) (uIcc a b) := by
    refine ContinuousOn.mul ?_ hu_cont
    refine ContinuousOn.neg (continuousOn_const.sub ?_)
    refine continuousOn_const.div (continuous_pow 2).continuousOn fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    exact (sq_pos_of_pos (lt_of_lt_of_le hT₀ (ha.trans ht.1))).ne'
  have hibp : ∫ t in a..b, liouvilleU' n t * liouvilleU' n t =
      liouvilleU n b * liouvilleU' n b - liouvilleU n a * liouvilleU' n a -
        ∫ t in a..b, liouvilleU n t * liouvilleU'' n t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := liouvilleU' n) (v := liouvilleU n) (u' := liouvilleU'' n) (v' := liouvilleU' n)
      hu'_cont hu_cont
      (fun t ht ↦ by
        rw [min_eq_left hab, max_eq_right hab] at ht
        exact hasDerivAt_liouvilleU' hn (lt_of_lt_of_le hT₀ (ha.trans ht.1.le)))
      (fun t ht ↦ by
        rw [min_eq_left hab, max_eq_right hab] at ht
        exact hasDerivAt_liouvilleU hn (lt_of_lt_of_le hT₀ (ha.trans ht.1.le)))
      hu''_cont.intervalIntegrable hu'_cont.intervalIntegrable
    rw [mul_comm (liouvilleU' n b), mul_comm (liouvilleU' n a)] at h
    have hswap : ∫ t in a..b, liouvilleU'' n t * liouvilleU n t =
        ∫ t in a..b, liouvilleU n t * liouvilleU'' n t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    rw [← hswap]
    exact h
  have hsq_eq : ∫ t in a..b, (liouvilleU' n t ^ 2 + liouvilleU n t ^ 2) =
      liouvilleU n b * liouvilleU' n b - liouvilleU n a * liouvilleU' n a +
        ∫ t in a..b, (2 - c_ode / t ^ 2) * liouvilleU n t ^ 2 := by
    have h1 : ∫ t in a..b, liouvilleU' n t ^ 2 =
        liouvilleU n b * liouvilleU' n b - liouvilleU n a * liouvilleU' n a +
          ∫ t in a..b, (1 - c_ode / t ^ 2) * liouvilleU n t ^ 2 := by
      have hrew : ∫ t in a..b, liouvilleU' n t ^ 2 =
          ∫ t in a..b, liouvilleU' n t * liouvilleU' n t :=
        intervalIntegral.integral_congr fun t _ ↦ sq (liouvilleU' n t)
      have hrew2 : -(∫ t in a..b, liouvilleU n t * liouvilleU'' n t) =
          ∫ t in a..b, (1 - c_ode / t ^ 2) * liouvilleU n t ^ 2 := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        unfold liouvilleU''
        change -(liouvilleU n t * (-(1 - c_ode / t ^ 2) * liouvilleU n t)) = _
        ring
      rw [hrew, hibp, sub_eq_add_neg, hrew2]
    have h1_int : IntervalIntegrable (fun t ↦ liouvilleU' n t ^ 2) volume a b :=
      (hu'_cont.pow 2).intervalIntegrable
    have h2_int : IntervalIntegrable (fun t ↦ liouvilleU n t ^ 2) volume a b :=
      (hu_cont.pow 2).intervalIntegrable
    rw [intervalIntegral.integral_add h1_int h2_int, h1, add_assoc]
    congr 1
    have hmul_int : IntervalIntegrable
        (fun t ↦ (1 - c_ode / t ^ 2) * liouvilleU n t ^ 2) volume a b := by
      have hcont : ContinuousOn (fun t ↦ (1 - c_ode / t ^ 2) * liouvilleU n t ^ 2) (uIcc a b) := by
        refine ContinuousOn.mul (continuousOn_const.sub ?_) (hu_cont.pow 2)
        refine continuousOn_const.div (continuous_pow 2).continuousOn fun t ht ↦ ?_
        rw [Set.uIcc_of_le hab] at ht
        exact (sq_pos_of_pos (lt_of_lt_of_le hT₀ (ha.trans ht.1))).ne'
      exact hcont.intervalIntegrable
    rw [← intervalIntegral.integral_add hmul_int h2_int]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hlow : A * (b - a) ≤ ∫ t in a..b, (liouvilleU' n t ^ 2 + liouvilleU n t ^ 2) := by
    have hconst : ∫ _t in a..b, A = A * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
      ((hu'_cont.pow 2).add (hu_cont.pow 2)).intervalIntegrable fun t ht ↦ ?_
    exact (hE t (ha.trans ht.1)).1
  have hbdry : liouvilleU n b * liouvilleU' n b - liouvilleU n a * liouvilleU' n a ≤ B := by
    have h1 : liouvilleU n b * liouvilleU' n b ≤ B / 2 := by
      have hb := (hE b (ha.trans hab)).2
      nlinarith [sq_nonneg (liouvilleU n b - liouvilleU' n b)]
    have h2 : -(liouvilleU n a * liouvilleU' n a) ≤ B / 2 := by
      have ha' := (hE a ha).2
      nlinarith [sq_nonneg (liouvilleU n a + liouvilleU' n a)]
    linarith
  have htail : ∫ t in a..b, (2 - c_ode / t ^ 2) * liouvilleU n t ^ 2 ≤
      2 * Real.sqrt B * ∫ t in a..b, |liouvilleU n t| := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont_lhs : ContinuousOn
        (fun t ↦ (2 - c_ode / t ^ 2) * liouvilleU n t ^ 2) (uIcc a b) := by
      refine ContinuousOn.mul (continuousOn_const.sub ?_) (hu_cont.pow 2)
      refine continuousOn_const.div (continuous_pow 2).continuousOn fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      exact (sq_pos_of_pos (lt_of_lt_of_le hT₀ (ha.trans ht.1))).ne'
    refine intervalIntegral.integral_mono_on hab hcont_lhs.intervalIntegrable
      (continuousOn_const.mul hu_cont.abs).intervalIntegrable fun t ht ↦ ?_
    have ht_ge : T₀ ≤ t := ha.trans ht.1
    have hu_sq : liouvilleU n t ^ 2 ≤ B := by
      nlinarith [(hE t ht_ge).2, sq_nonneg (liouvilleU' n t)]
    have hu_abs : |liouvilleU n t| ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hu_sq
    have h2le : 2 - c_ode / t ^ 2 ≤ 2 := by
      have : 0 ≤ c_ode / t ^ 2 := div_nonneg hc_pos.le (sq_nonneg t)
      linarith
    have hrew_sq : liouvilleU n t ^ 2 = |liouvilleU n t| * |liouvilleU n t| := by
      rw [← sq, sq_abs]
    rw [hrew_sq]
    nlinarith [abs_nonneg (liouvilleU n t), Real.sqrt_nonneg B]
  linarith

/-- The radial profile satisfies the lower bound
$\int_0^R t^{n-1} |\varphi_n(t)|\,dt \ge c R^{(n-1)/2}$ for all sufficiently large $R$. -/
theorem exists_pos_le_integral_radialBallProfile {n : ℕ} (hn : 2 ≤ n) :
    ∃ c R₀ : ℝ, 0 < c ∧ 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      c * R ^ (((n : ℝ) - 1) / 2) ≤
        ∫ t in (0 : ℝ)..R, t ^ (n - 1) * |radialBallProfile n t| := by
  obtain ⟨T₀, A, B, hT₀_pos, hA_pos, hB_ge_A, hE⟩ := liouvilleU_energy_bounds hn
  have hB_pos : 0 < B := lt_of_lt_of_le hA_pos hB_ge_A
  refine ⟨(1 / 2 : ℝ) ^ n * (A / (8 * Real.sqrt B)), max (2 * T₀) (4 * B / A),
    by positivity, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro R hR
  have hR_T₀ : T₀ ≤ R / 2 := by
    have : 2 * T₀ ≤ R := (le_max_left _ _).trans hR
    linarith
  have hR_pos : 0 < R := by linarith
  have hR_BA : 4 * B / A ≤ R := (le_max_right _ _).trans hR
  have hAB : A * R / 4 ≤ A * (R / 2) - B := by
    rw [div_le_iff₀ hA_pos] at hR_BA
    linarith
  have hu_int : A * R / (8 * Real.sqrt B) ≤ ∫ t in (R / 2)..R, |liouvilleU n t| := by
    have h := liouvilleU_abs_integral_lower hn hT₀_pos hE hR_T₀ (by linarith : R / 2 ≤ R)
    have hsub : R - R / 2 = R / 2 := by ring
    rw [hsub] at h
    have h2 : A * R / 4 ≤ 2 * Real.sqrt B * ∫ t in (R / 2)..R, |liouvilleU n t| := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 8 * Real.sqrt B)]
    linarith
  have hφ_cont : Continuous (radialBallProfile n) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_radialBallProfile hn t).continuousAt
  have hmain_cont : Continuous fun t : ℝ ↦ t ^ (n - 1) * |radialBallProfile n t| :=
    (continuous_pow (n - 1)).mul hφ_cont.abs
  have hsplit_int : ∫ t in (R / 2)..R, t ^ (n - 1) * |radialBallProfile n t| ≤
      ∫ t in (0 : ℝ)..R, t ^ (n - 1) * |radialBallProfile n t| := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..(R / 2), t ^ (n - 1) * |radialBallProfile n t| :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        mul_nonneg (pow_nonneg ht.1 _) (abs_nonneg _)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hmain_cont.intervalIntegrable (μ := volume) 0 (R / 2))
      (hmain_cont.intervalIntegrable (μ := volume) (R / 2) R)
    linarith
  have hu_cont_half : ContinuousOn (fun t ↦ |liouvilleU n t|) (uIcc (R / 2) R) := by
    refine ContinuousOn.abs fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith : R / 2 ≤ R)] at ht
    exact (hasDerivAt_liouvilleU hn
      (lt_of_lt_of_le hT₀_pos (hR_T₀.trans ht.1))).continuousAt.continuousWithinAt
  have hcomp : (1 / 2 : ℝ) ^ n * R ^ (((n : ℝ) - 3) / 2) *
        ∫ t in (R / 2)..R, |liouvilleU n t| ≤
      ∫ t in (R / 2)..R, t ^ (n - 1) * |radialBallProfile n t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuousOn_const.mul hu_cont_half).intervalIntegrable
      (hmain_cont.intervalIntegrable _ _) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos (hR_T₀.trans ht.1)
    have hratio_lo : (1 / 2 : ℝ) ≤ t / R := by
      rw [le_div_iff₀ hR_pos]; linarith [ht.1]
    have hratio_hi : t / R ≤ 1 := by
      rw [div_le_one hR_pos]; exact ht.2
    have hratio_pow : (1 / 2 : ℝ) ^ n ≤ (t / R) ^ (((n : ℝ) - 3) / 2) := by
      by_cases hn2 : n = 2
      · subst hn2
        have hexp : (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2 : ℝ) := by norm_num
        rw [hexp]
        have h1 : (1 : ℝ) ≤ (t / R) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), one_le_inv₀ (by positivity)]
          exact Real.rpow_le_one (by positivity) hratio_hi (by norm_num)
        nlinarith
      · have hn3 : 3 ≤ n := by omega
        have hexp_nn : 0 ≤ ((n : ℝ) - 3) / 2 := by
          have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
          linarith
        have hexp_le : ((n : ℝ) - 3) / 2 ≤ (n : ℝ) := by linarith
        calc (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
          _ ≤ (1 / 2 : ℝ) ^ (((n : ℝ) - 3) / 2) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
          _ ≤ (t / R) ^ (((n : ℝ) - 3) / 2) :=
              Real.rpow_le_rpow (by norm_num) hratio_lo hexp_nn
    have ht_eq : t ^ (n - 1) =
        (t / R) ^ (((n : ℝ) - 3) / 2) * R ^ (((n : ℝ) - 3) / 2) * t ^ (((n : ℝ) + 1) / 2) := by
      rw [← Real.mul_rpow (by positivity) hR_pos.le, div_mul_cancel₀ _ hR_pos.ne',
        ← Real.rpow_add ht_pos]
      have hexp_eq : ((n : ℝ) - 3) / 2 + ((n : ℝ) + 1) / 2 = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
      rw [hexp_eq, Real.rpow_natCast]
    have hu_abs_eq : |liouvilleU n t| = t ^ (((n : ℝ) + 1) / 2) * |radialBallProfile n t| := by
      unfold liouvilleU
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    rw [ht_eq, hu_abs_eq]
    have hfactor : (1 / 2 : ℝ) ^ n * R ^ (((n : ℝ) - 3) / 2) ≤
        (t / R) ^ (((n : ℝ) - 3) / 2) * R ^ (((n : ℝ) - 3) / 2) :=
      mul_le_mul_of_nonneg_right hratio_pow (Real.rpow_nonneg hR_pos.le _)
    have hmul := mul_le_mul_of_nonneg_right hfactor
      (mul_nonneg (Real.rpow_nonneg ht_pos.le (((n : ℝ) + 1) / 2))
        (abs_nonneg (radialBallProfile n t)))
    linarith
  have hR_exp : R ^ (((n : ℝ) - 3) / 2) * R = R ^ (((n : ℝ) - 1) / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one R]
    rw [← Real.rpow_add hR_pos]
    congr 1; ring
  calc (1 / 2 : ℝ) ^ n * (A / (8 * Real.sqrt B)) * R ^ (((n : ℝ) - 1) / 2)
      = (1 / 2 : ℝ) ^ n * R ^ (((n : ℝ) - 3) / 2) * (A * R / (8 * Real.sqrt B)) := by
        rw [← hR_exp]; ring
    _ ≤ (1 / 2 : ℝ) ^ n * R ^ (((n : ℝ) - 3) / 2) * ∫ t in (R / 2)..R, |liouvilleU n t| := by
        gcongr
    _ ≤ ∫ t in (R / 2)..R, t ^ (n - 1) * |radialBallProfile n t| := hcomp
    _ ≤ ∫ t in (0 : ℝ)..R, t ^ (n - 1) * |radialBallProfile n t| := hsplit_int

/-! ### 3. Ball Fourier Kernel, Scaling, Rotation Invariance, and $L^1$ Lower Bound -/

/-- The Euclidean Fourier transform of the indicator of the closed ball of radius $r$ in
$\mathbb{R}^n$:
`ballFourierKernel n r x = 𝓕 ((Metric.closedBall 0 r).indicator 1) x`. -/
noncomputable def ballFourierKernel (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕 ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r).indicator fun _ ↦ (1 : ℂ)) x

/-- Definitional unfolding of `ballFourierKernel` for downstream modules. -/
theorem ballFourierKernel_def (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ballFourierKernel n r x =
      𝓕 ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r).indicator fun _ ↦ (1 : ℂ)) x := by
  rfl

/-- Scaling identity for the ball Fourier kernel:
`ballFourierKernel n r x = (r ^ n : ℝ) * ballFourierKernel n 1 (r • x)` for $r > 0$. -/
theorem ballFourierKernel_eq_scale {n : ℕ} {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballFourierKernel n r x = ((r ^ n : ℝ) : ℂ) * ballFourierKernel n 1 (r • x) := by
  have hrew_ball : ∀ (ρ : ℝ) (w : EuclideanSpace ℝ (Fin n)),
      ballFourierKernel n ρ w =
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
          Complex.exp (↑(-2 * π * ⟪v, w⟫) * Complex.I) := fun ρ w ↦ by
    unfold ballFourierKernel
    rw [Real.fourier_eq']
    have hfun : (fun v : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (↑(-2 * π * ⟪v, w⟫) * Complex.I) •
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator (fun _ ↦ (1 : ℂ)) v) =
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator
          (fun v ↦ Complex.exp (↑(-2 * π * ⟪v, w⟫) * Complex.I)) := by
      ext v
      by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ
      · simp [hv]
      · simp [hv]
    rw [hfun, integral_indicator measurableSet_closedBall]
  rw [hrew_ball r x, hrew_ball 1 (r • x)]
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
      r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [smul_closedBall' hr.ne' (0 : EuclideanSpace ℝ (Fin n)), abs_of_pos hr]
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := volume) hr
    (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f := fun v : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (↑(-2 * π * ⟪v, x⟫) * Complex.I))
  rw [finrank_euclideanSpace_fin, ← hball, Complex.real_smul] at hscale
  have hinner : ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (↑(-2 * π * ⟪r • v, x⟫) * Complex.I) =
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (↑(-2 * π * ⟪v, r • x⟫) * Complex.I) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun v _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    simp [mul_comm, mul_left_comm]
  rw [hinner] at hscale
  have hmul := congrArg (fun z : ℂ ↦ ((r ^ n : ℝ) : ℂ) * z) hscale
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hr n).ne',
    Complex.ofReal_one, one_mul] at hmul
  exact hmul.symm

private lemma ballFourierKernel_unit_radial {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ballFourierKernel n 1 y =
      ballFourierKernel n 1 (‖y‖ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖e₀.ofLp i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [e₀]
      · intro i _ hi
        simp [e₀, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  have hnorm_eq : ‖‖y‖ • e₀‖ = ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg y), he₀_norm, mul_one]
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (‖y‖ • e₀ - y))ᗮ
  have hT : T (‖y‖ • e₀) = y := Submodule.reflection_sub hnorm_eq
  unfold ballFourierKernel
  conv_lhs => rw [← hT, ← Real.fourier_comp_linearIsometry T]
  refine congrArg (fun f : EuclideanSpace ℝ (Fin n) → ℂ ↦ 𝓕 f (‖y‖ • e₀)) ?_
  ext v
  simp only [Function.comp_apply, Set.indicator, Metric.mem_closedBall, dist_zero_right,
    LinearIsometryEquiv.norm_map]

private lemma norm_ballFourierKernel_unit_ge_radialBallProfile {n : ℕ} (hn : 2 ≤ n)
    (y : EuclideanSpace ℝ (Fin n)) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) *
        |radialBallProfile n (2 * π * ‖y‖)| ≤
      ‖ballFourierKernel n 1 y‖ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  subst hk
  rw [ballFourierKernel_unit_radial (by omega : 1 ≤ k + 1)]
  set r : ℝ := ‖y‖
  set e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  set ω : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hω_nn : 0 ≤ ω := ENNReal.toReal_nonneg
  let e1 : (Fin (k + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)
  let e2 : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  let e3 : (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin k) :=
    MeasurableEquiv.toLp 2 (Fin k → ℝ)
  let e : ℝ × EuclideanSpace ℝ (Fin k) ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
    ((MeasurableEquiv.refl ℝ).prodCongr e3.symm).trans (e2.symm.trans e1)
  have he_mp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_toLp (Fin (k + 1))
    have h2 : MeasurePreserving e2.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have h3 : MeasurePreserving e3.symm volume volume := PiLp.volume_preserving_ofLp (Fin k)
    have hprod : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr e3.symm) volume volume :=
      (MeasurePreserving.id volume).prod h3
    exact h1.comp (h2.comp hprod)
  let g : EuclideanSpace ℝ (Fin (k + 1)) → ℂ := fun v ↦
    Complex.exp (↑(-2 * π * ⟪v, r • e₀⟫) * Complex.I) •
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).indicator (fun _ ↦ (1 : ℂ)) v
  have hker : ballFourierKernel (k + 1) 1 (r • e₀) =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin k), g (e p) := by
    unfold ballFourierKernel
    rw [Real.fourier_eq']
    exact (he_mp.integral_comp' g).symm
  have he_apply_zero : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin k)), (e (s, w)).ofLp 0 = s := by
    intro s w
    simp only [e, e1, e2, e3, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have he_apply_succ : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin k)) (j : Fin k),
      (e (s, w)).ofLp j.succ = w.ofLp j := by
    intro s w j
    simp only [e, e1, e2, e3, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have he_norm_sq : ∀ p : ℝ × EuclideanSpace ℝ (Fin k), ‖e p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
    intro ⟨s, w⟩
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
      he_apply_zero, Real.norm_eq_abs, sq_abs]
    rfl
  have he_inner : ∀ p : ℝ × EuclideanSpace ℝ (Fin k), ⟪e p, r • e₀⟫ = r * p.1 := by
    intro ⟨s, w⟩
    rw [inner_smul_right, EuclideanSpace.inner_single_right]
    simp [he_apply_zero]
  have hg_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ g (e p)) := by
    have hg0 : Integrable g := by
      have hmeas : AEStronglyMeasurable g volume := by
        have hc : Continuous fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦
            Complex.exp (↑(-2 * π * ⟪v, r • e₀⟫) * Complex.I) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
        change AEStronglyMeasurable
          ((fun v ↦ Complex.exp (↑(-2 * π * ⟪v, r • e₀⟫) * Complex.I)) •
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).indicator
              (fun _ ↦ (1 : ℂ))) volume
        exact hc.aestronglyMeasurable.smul
          (aestronglyMeasurable_const.indicator measurableSet_closedBall)
      have hdom : Integrable
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).indicator
            (fun _ ↦ (1 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (isCompact_closedBall
            (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).measure_lt_top.ne)
      refine hdom.mono' hmeas ?_
      filter_upwards with v
      dsimp only [g]
      by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
      · simp only [Set.indicator_of_mem hv, smul_eq_mul, mul_one,
          Complex.norm_exp_ofReal_mul_I, le_refl]
      · simp [hv]
    exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hg0
  have hfub : ballFourierKernel (k + 1) 1 (r • e₀) =
      ∫ s : ℝ, ∫ w : EuclideanSpace ℝ (Fin k), g (e (s, w)) := by
    rw [hker, Measure.volume_eq_prod, integral_prod _ hg_int]
  have hinner_eval : ∀ s : ℝ,
      ∫ w : EuclideanSpace ℝ (Fin k), g (e (s, w)) =
        (Icc (-1 : ℝ) 1).indicator (fun s ↦
          Complex.exp (↑(-2 * π * r * s) * Complex.I) *
            ((ω * (1 - s ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) s := by
    intro s
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have hnn : 0 ≤ 1 - s ^ 2 := one_sub_sq_nonneg_of_mem_Icc hs
      have hset : ∀ w : EuclideanSpace ℝ (Fin k),
          e (s, w) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↔
            w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt (1 - s ^ 2)) := by
        intro w
        simp only [Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro hle
          have hsq : s ^ 2 + ‖w‖ ^ 2 ≤ 1 := by
            rw [← he_norm_sq (s, w)]
            nlinarith [norm_nonneg (e (s, w))]
          exact Real.le_sqrt_of_sq_le (by linarith)
        · intro hle
          have hsq : ‖w‖ ^ 2 ≤ 1 - s ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg w) hle 2
            rwa [Real.sq_sqrt hnn] at this
          have htot : ‖e (s, w)‖ ^ 2 ≤ 1 := by
            rw [he_norm_sq (s, w)]; linarith
          nlinarith [norm_nonneg (e (s, w))]
      have hrew : (fun w : EuclideanSpace ℝ (Fin k) ↦ g (e (s, w))) =
          fun w ↦ Complex.exp (↑(-2 * π * r * s) * Complex.I) *
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt (1 - s ^ 2))).indicator
              (fun _ ↦ (1 : ℂ)) w := by
        ext w
        dsimp only [g]
        rw [he_inner (s, w), smul_eq_mul]
        have hmul : -2 * π * (r * s) = -2 * π * r * s := by ring
        rw [hmul]
        by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt (1 - s ^ 2))
        · simp [hw, (hset w).mpr hw]
        · simp [hw, mt (hset w).mp hw]
      rw [hrew, integral_const_mul, integral_indicator measurableSet_closedBall,
        setIntegral_const, Complex.real_smul, mul_one,
        Measure.addHaar_real_closedBall' _ _ (Real.sqrt_nonneg _),
        finrank_euclideanSpace_fin]
      congr 2
      have hpow : Real.sqrt (1 - s ^ 2) ^ k = (1 - s ^ 2) ^ ((k : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
        congr 1; ring
      rw [hpow, mul_comm]
    · rw [Set.indicator_of_notMem hs]
      have hgt : 1 < s ^ 2 := by
        rw [Set.mem_Icc] at hs
        push Not at hs
        by_cases h1 : -1 ≤ s
        · have := hs h1; nlinarith
        · push Not at h1; nlinarith
      have hzero : ∀ w : EuclideanSpace ℝ (Fin k), g (e (s, w)) = 0 := fun w ↦ by
        dsimp only [g]
        have hnot : e (s, w) ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          intro hle
          have hsq : s ^ 2 + ‖w‖ ^ 2 ≤ 1 := by
            rw [← he_norm_sq (s, w)]
            nlinarith [norm_nonneg (e (s, w))]
          nlinarith [sq_nonneg ‖w‖]
        simp [hnot]
      simp_rw [hzero, integral_zero]
  simp_rw [hinner_eval] at hfub
  rw [integral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hfub
  have hre : (ballFourierKernel (k + 1) 1 (r • e₀)).re =
      ω * radialBallProfile (k + 1) (2 * π * r) := by
    rw [hfub]
    have hint_c : IntervalIntegrable (fun s : ℝ ↦
        Complex.exp (↑(-2 * π * r * s) * Complex.I) *
          ((ω * (1 - s ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) volume (-1) 1 := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).mul ?_
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_rpow_one_sub_sq (by positivity)))
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_c]
    simp only [Complex.reCLM_apply]
    unfold radialBallProfile
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos (-2 * π * r * s) = Real.cos (2 * π * r * s) := by
      rw [show -2 * π * r * s = -(2 * π * r * s) by ring, Real.cos_neg]
    have hexp : (((k + 1 : ℕ) : ℝ) - 1) / 2 = (k : ℝ) / 2 := by push_cast; ring
    rw [hcos, hexp]
    ring
  calc ω * |radialBallProfile (k + 1) (2 * π * r)|
      = |ω * radialBallProfile (k + 1) (2 * π * r)| := by
        rw [abs_mul, abs_of_nonneg hω_nn]
    _ = |(ballFourierKernel (k + 1) 1 (r • e₀)).re| := by rw [hre]
    _ ≤ ‖ballFourierKernel (k + 1) 1 (r • e₀)‖ := Complex.abs_re_le_norm _

/-- Lower bound of order $R^{(n-1)/2}$ for the $L^1$ norm of the unit-ball Fourier kernel over
the ball of radius $R$ in $\mathbb{R}^n$ ($n \ge 2$). -/
theorem exists_pos_le_setIntegral_norm_ballFourierKernel {n : ℕ} (hn : 2 ≤ n) :
    ∃ c R₀ : ℝ, 0 < c ∧ 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      c * R ^ (((n : ℝ) - 1) / 2) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ballFourierKernel n 1 x‖ := by
  obtain ⟨c_rad, T₀, hc_rad_pos, hT₀_pos, hrad⟩ := exists_pos_le_integral_radialBallProfile hn
  set ω_n : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set ω_prev : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
  have hω_n_pos : 0 < ω_n :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
      (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top).ne
  have hω_prev_pos : 0 < ω_prev :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le
        (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n - 1))) zero_lt_one)
        (measure_mono Metric.ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1).measure_lt_top.ne
  set C_geom : ℝ := (n : ℝ) * ω_n * ω_prev / (2 * π) ^ n
  have hC_geom_pos : 0 < C_geom := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2pi_pos : 0 < 2 * π := Real.two_pi_pos
    positivity
  refine ⟨C_geom * c_rad * (2 * π) ^ (((n : ℝ) - 1) / 2), T₀ / (2 * π),
    by positivity, by positivity, ?_⟩
  intro R hR
  have h2pi_pos : 0 < 2 * π := Real.two_pi_pos
  have h2piR : T₀ ≤ 2 * π * R := by
    rwa [div_le_iff₀ h2pi_pos, mul_comm] at hR
  have hR_pos : 0 < R := by
    have : 0 < 2 * π * R := lt_of_lt_of_le hT₀_pos h2piR
    nlinarith
  have hφ_cont : Continuous (radialBallProfile n) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_radialBallProfile hn t).continuousAt
  have hker_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ‖ballFourierKernel n 1 x‖ := by
    have hint : Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator fun _ ↦ (1 : ℂ)) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hint).norm
  have hlow_pt : ∀ x : EuclideanSpace ℝ (Fin n),
      (Iio R).indicator (fun ρ ↦ ω_prev * |radialBallProfile n (2 * π * ρ)|) ‖x‖ ≤
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
          (fun x ↦ ‖ballFourierKernel n 1 x‖) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have hnorm : ‖x‖ ∈ Iio R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [Set.indicator_of_mem hnorm, Set.indicator_of_mem hx]
      exact norm_ballFourierKernel_unit_ge_radialBallProfile hn x
    · have hnorm : ‖x‖ ∉ Iio R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [Set.indicator_of_notMem hnorm, Set.indicator_of_notMem hx]
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Iio R).indicator (fun ρ ↦ ω_prev * |radialBallProfile n (2 * π * ρ)|) ‖x‖) := by
    have hrew : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (Iio R).indicator (fun ρ ↦ ω_prev * |radialBallProfile n (2 * π * ρ)|) ‖x‖) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
          (fun x ↦ ω_prev * |radialBallProfile n (2 * π * ‖x‖)|) := by
      ext x
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
      · have hnorm : ‖x‖ ∈ Iio R := by simpa [Metric.mem_ball, dist_zero_right] using hx
        rw [Set.indicator_of_mem hnorm, Set.indicator_of_mem hx]
      · have hnorm : ‖x‖ ∉ Iio R := by simpa [Metric.mem_ball, dist_zero_right] using hx
        rw [Set.indicator_of_notMem hnorm, Set.indicator_of_notMem hx]
    rw [hrew, integrable_indicator_iff measurableSet_ball]
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ω_prev * |radialBallProfile n (2 * π * ‖x‖)| :=
      continuous_const.mul (hφ_cont.comp (continuous_const.mul continuous_norm)).abs
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
      |>.mono_set Metric.ball_subset_closedBall
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
        (fun x ↦ ‖ballFourierKernel n 1 x‖) x) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact hker_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
      |>.mono_set Metric.ball_subset_closedBall
  have hineq : ∫ x : EuclideanSpace ℝ (Fin n),
        (Iio R).indicator (fun ρ ↦ ω_prev * |radialBallProfile n (2 * π * ρ)|) ‖x‖ ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ballFourierKernel n 1 x‖ := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_mono hint_lhs hint_rhs hlow_pt
  have hpolar : ∫ x : EuclideanSpace ℝ (Fin n),
        (Iio R).indicator (fun ρ ↦ ω_prev * |radialBallProfile n (2 * π * ρ)|) ‖x‖ =
      C_geom * ∫ t in (0 : ℝ)..(2 * π * R), t ^ (n - 1) * |radialBallProfile n t| := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, by omega⟩) h
        simp at h0⟩⟩
    rw [MeasureTheory.integral_fun_norm_addHaar (μ := volume)]
    rw [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
    have hset : ∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 1) •
        (Iio R).indicator (fun ρ ↦ ω_prev * |radialBallProfile n (2 * π * ρ)|) ρ =
        ω_prev * ∫ ρ in (0 : ℝ)..R, ρ ^ (n - 1) * |radialBallProfile n (2 * π * ρ)| := by
      have hrew : (fun ρ : ℝ ↦ ρ ^ (n - 1) •
          (Iio R).indicator (fun ρ ↦ ω_prev * |radialBallProfile n (2 * π * ρ)|) ρ) =
          (Iio R).indicator (fun ρ ↦
            ω_prev * (ρ ^ (n - 1) * |radialBallProfile n (2 * π * ρ)|)) := by
        ext ρ
        by_cases hρ : ρ ∈ Iio R
        · simp [hρ, smul_eq_mul]; ring
        · simp [hρ]
      rw [hrew, setIntegral_indicator measurableSet_Iio,
        show Ioi (0 : ℝ) ∩ Iio R = Ioo (0 : ℝ) R from rfl,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_const_mul]
    rw [hset]
    have hsub : ∫ ρ in (0 : ℝ)..R, ρ ^ (n - 1) * |radialBallProfile n (2 * π * ρ)| =
        ((2 * π) ^ n)⁻¹ * ∫ t in (0 : ℝ)..(2 * π * R), t ^ (n - 1) * |radialBallProfile n t| := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun t : ℝ ↦ t ^ (n - 1) * |radialBallProfile n t|)
        (a := 0) (b := R) h2pi_pos.ne'
      rw [mul_zero, smul_eq_mul] at hcomp
      have hpow_rew : ∀ ρ : ℝ,
          (2 * π * ρ) ^ (n - 1) * |radialBallProfile n (2 * π * ρ)| =
            (2 * π) ^ (n - 1) * (ρ ^ (n - 1) * |radialBallProfile n (2 * π * ρ)|) := fun ρ ↦ by
        rw [mul_pow]; ring
      simp_rw [hpow_rew] at hcomp
      rw [intervalIntegral.integral_const_mul] at hcomp
      have hpow_n : (2 * π) ^ (n - 1) * (2 * π) = (2 * π) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have hne : (2 * π) ^ (n - 1) ≠ 0 := pow_ne_zero _ h2pi_pos.ne'
      have hdiv := congrArg (fun z ↦ ((2 * π) ^ (n - 1))⁻¹ * z) hcomp
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, ← mul_assoc, ← mul_inv, hpow_n] at hdiv
      exact hdiv
    rw [hsub]
    dsimp only [C_geom, ω_n]
    ring
  calc C_geom * c_rad * (2 * π) ^ (((n : ℝ) - 1) / 2) * R ^ (((n : ℝ) - 1) / 2)
      = C_geom * (c_rad * (2 * π * R) ^ (((n : ℝ) - 1) / 2)) := by
        rw [Real.mul_rpow h2pi_pos.le hR_pos.le]; ring
    _ ≤ C_geom * ∫ t in (0 : ℝ)..(2 * π * R), t ^ (n - 1) * |radialBallProfile n t| :=
        mul_le_mul_of_nonneg_left (hrad (2 * π * R) h2piR) hC_geom_pos.le
    _ = ∫ x : EuclideanSpace ℝ (Fin n),
        (Iio R).indicator (fun ρ ↦ ω_prev * |radialBallProfile n (2 * π * ρ)|) ‖x‖ := hpolar.symm
    _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖ballFourierKernel n 1 x‖ := hineq

end PaperLib.Fourier
