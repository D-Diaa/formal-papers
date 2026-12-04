/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceRegularized
public import PaperLib.Analysis.NonlinearPotentialPDE.RadialEllipticWeight

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regularized Weight Bounds and Weak-Limit Passage for `p`-Harmonic Gradients

This helper module collects the structural second-derivative bounds and energy lower bounds for
`superquadWeight` and `subquadWeight`, together with power-mean and weak-convergence limit passage
lemmas used by `PHarmonicGradient`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Second-Derivative Structural Bounds and Energy Lower Bounds -/

section WeightBounds

/-- Uniform dimensionless second-derivative bound `s^2 * |μ''(s)| ≤ C₂(p) * μ(s)` for the
superquadratic regularization weight `superquadWeight` (`2 ≤ p`), independent of `ε, K`. -/
theorem superquadWeight_sq_abs_deriv_deriv_le {p ε K : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hK : 1 < K) (s : ℝ) (hs : 0 ≤ s) :
    s ^ 2 * |deriv (deriv (superquadWeight hp hε hε1 hK).μ) s| ≤
      ((p - 2) / 2 * (|(p - 2) / 2 - 1| + 2)) * (superquadWeight hp hε hε1 hK).μ s := by
  set a : ℝ := (p - 2) / 2
  set c : ℝ := 1 - K⁻¹ ^ 2 * ε ^ 2
  set q : ℝ → ℝ := fun t ↦ (ε ^ 2 + t) / (1 + K⁻¹ ^ 2 * t)
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have hKpos : 0 < K := zero_lt_one.trans hK
  have hεK : ε < K := hε1.trans_lt hK
  have hc_pos : 0 < c := by
    have h1 : K⁻¹ ^ 2 * ε ^ 2 < 1 := by
      rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hKpos), mul_one]
      exact sq_lt_sq' (by linarith) hεK
    dsimp only [c]; linarith
  have hden_pos : ∀ t ∈ Ioi (-(ε ^ 2)), 0 < 1 + K⁻¹ ^ 2 * t := fun t ht ↦ by
    have ht' : -(ε ^ 2) < t := ht
    have h1 : K⁻¹ ^ 2 * ε ^ 2 < 1 := by
      rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hKpos), mul_one]
      exact sq_lt_sq' (by linarith) hεK
    nlinarith [sq_pos_of_pos (inv_pos.mpr hKpos)]
  have hnum_pos : ∀ t ∈ Ioi (-(ε ^ 2)), 0 < ε ^ 2 + t := fun t ht ↦ by
    have ht' : -(ε ^ 2) < t := ht; linarith
  have hq_pos : ∀ t ∈ Ioi (-(ε ^ 2)), 0 < q t := fun t ht ↦
    div_pos (hnum_pos t ht) (hden_pos t ht)
  have hdq : ∀ t ∈ Ioi (-(ε ^ 2)),
      HasDerivAt q (c / (1 + K⁻¹ ^ 2 * t) ^ 2) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ε ^ 2 + x) 1 t := (hasDerivAt_id' t).const_add (ε ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + K⁻¹ ^ 2 * x) (K⁻¹ ^ 2) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (K⁻¹ ^ 2)).const_add (1 : ℝ)
    convert h1.fun_div h2 (hden_pos t ht).ne' using 1; dsimp only [c]; ring
  have hdμ : ∀ t ∈ Ioi (-(ε ^ 2)),
      HasDerivAt (superquadWeight hp hε hε1 hK).μ
        (a * (c / (1 + K⁻¹ ^ 2 * t) ^ 2) * q t ^ (a - 1)) t := fun t ht ↦ by
    rw [show (superquadWeight hp hε hε1 hK).μ = fun x ↦ q x ^ a from
      funext (superquadWeight_μ hp hε hε1 hK)]
    have h1 := (hdq t ht).rpow_const (p := a) (Or.inl (hq_pos t ht).ne')
    refine h1.congr_deriv ?_; ring
  have hs_mem : s ∈ Ioi (-(ε ^ 2)) := by change -(ε ^ 2) < s; linarith [sq_pos_of_pos hε]
  have hderiv_eq : deriv (superquadWeight hp hε hε1 hK).μ =ᶠ[𝓝 s]
      fun t ↦ a * (c / (1 + K⁻¹ ^ 2 * t) ^ 2) * q t ^ (a - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs_mem] with t ht
    exact (hdμ t ht).deriv
  have hd_frac : HasDerivAt (fun t : ℝ ↦ c / (1 + K⁻¹ ^ 2 * t) ^ 2)
      (-2 * c * K⁻¹ ^ 2 / (1 + K⁻¹ ^ 2 * s) ^ 3) s := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + K⁻¹ ^ 2 * t) (K⁻¹ ^ 2) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (K⁻¹ ^ 2)).const_add (1 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ (1 + K⁻¹ ^ 2 * t) ^ 2)
        (2 * (1 + K⁻¹ ^ 2 * s) * K⁻¹ ^ 2) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using h2.fun_pow 2
    have hdiv := (hasDerivAt_const s c).fun_div hsq (pow_ne_zero 2 (hden_pos s hs_mem).ne')
    refine hdiv.congr_deriv ?_
    have hds : 1 + K⁻¹ ^ 2 * s ≠ 0 := (hden_pos s hs_mem).ne'
    field_simp [hds]; ring
  have hd_qpow : HasDerivAt (fun t : ℝ ↦ q t ^ (a - 1))
      ((c / (1 + K⁻¹ ^ 2 * s) ^ 2) * (a - 1) * q s ^ (a - 2)) s := by
    have h1 := (hdq s hs_mem).rpow_const (p := a - 1) (Or.inl (hq_pos s hs_mem).ne')
    refine h1.congr_deriv ?_
    rw [show a - 1 - 1 = a - 2 by ring]
  have hd2 : HasDerivAt (fun t : ℝ ↦ a * (c / (1 + K⁻¹ ^ 2 * t) ^ 2) * q t ^ (a - 1))
      (a * ((-2 * c * K⁻¹ ^ 2 / (1 + K⁻¹ ^ 2 * s) ^ 3) * q s ^ (a - 1) +
        (c / (1 + K⁻¹ ^ 2 * s) ^ 2) *
          ((c / (1 + K⁻¹ ^ 2 * s) ^ 2) * (a - 1) * q s ^ (a - 2)))) s := by
    have hprod := hd_frac.fun_mul hd_qpow
    have hmul := hprod.const_mul a
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
    ring
  have hμ2 : deriv (deriv (superquadWeight hp hε hε1 hK).μ) s =
      a * ((-2 * c * K⁻¹ ^ 2 / (1 + K⁻¹ ^ 2 * s) ^ 3) * q s ^ (a - 1) +
        (c / (1 + K⁻¹ ^ 2 * s) ^ 2) *
          ((c / (1 + K⁻¹ ^ 2 * s) ^ 2) * (a - 1) * q s ^ (a - 2))) := by
    rw [hderiv_eq.deriv_eq, hd2.deriv]
  set u : ℝ := s * c / ((ε ^ 2 + s) * (1 + K⁻¹ ^ 2 * s))
  set v : ℝ := K⁻¹ ^ 2 * s / (1 + K⁻¹ ^ 2 * s)
  have hns : 0 < ε ^ 2 + s := hnum_pos s hs_mem
  have hds : 0 < 1 + K⁻¹ ^ 2 * s := hden_pos s hs_mem
  have hqs : 0 < q s := hq_pos s hs_mem
  have hqa1 : q s ^ (a - 1) = q s ^ a / q s := by
    rw [eq_div_iff hqs.ne', ← Real.rpow_add_one hqs.ne']; congr 1; ring
  have hqa2 : q s ^ (a - 2) = q s ^ a / q s ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hqs).ne', ← Real.rpow_natCast (q s) 2, ← Real.rpow_add hqs]
    congr 1; push_cast; ring
  have hrew : s ^ 2 * deriv (deriv (superquadWeight hp hε hε1 hK).μ) s =
      a * ((a - 1) * u ^ 2 - 2 * u * v) * q s ^ a := by
    rw [hμ2, hqa1, hqa2]
    dsimp only [u, v, q]
    field_simp [hns.ne', hds.ne']; ring
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hs hc_pos.le) (mul_pos hns hds).le
  have hu1 : u ≤ 1 := by
    rw [div_le_one (mul_pos hns hds)]
    have h1 : 0 ≤ (ε ^ 2 + s) * (K⁻¹ ^ 2 * s) := by positivity
    have h2 : 0 ≤ s * (K⁻¹ ^ 2 * ε ^ 2) := by positivity
    dsimp only [c]; nlinarith [sq_nonneg ε]
  have hv0 : 0 ≤ v := div_nonneg (by positivity) hds.le
  have hv1 : v ≤ 1 := (div_le_one hds).mpr (by linarith)
  have hqa_nn : 0 ≤ q s ^ a := Real.rpow_nonneg hqs.le a
  have habs_le : |(a - 1) * u ^ 2 - 2 * u * v| ≤ |a - 1| + 2 := by
    calc |(a - 1) * u ^ 2 - 2 * u * v|
        ≤ |(a - 1) * u ^ 2| + |2 * u * v| := abs_sub _ _
      _ = |a - 1| * u ^ 2 + 2 * u * v := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg u),
            abs_of_nonneg (by positivity : 0 ≤ 2 * u * v)]
      _ ≤ |a - 1| * 1 ^ 2 + 2 * 1 * 1 := by gcongr
      _ = |a - 1| + 2 := by ring
  have hsq_abs : s ^ 2 * |deriv (deriv (superquadWeight hp hε hε1 hK).μ) s| =
      |s ^ 2 * deriv (deriv (superquadWeight hp hε hε1 hK).μ) s| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
  rw [hsq_abs, hrew, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hqa_nn,
    superquadWeight_μ]
  change a * |(a - 1) * u ^ 2 - 2 * u * v| * q s ^ a ≤ a * (|a - 1| + 2) * q s ^ a
  gcongr

/-- Uniform dimensionless second-derivative bound `s^2 * |μ''(s)| ≤ C₂(p) * μ(s)` for the
subquadratic regularization weight `subquadWeight` (`1 < p ≤ 2`), independent of `ε, δ`. -/
theorem subquadWeight_sq_abs_deriv_deriv_le {p ε δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hε : 0 < ε) (hδ : 0 < δ) (s : ℝ) (hs : 0 ≤ s) :
    s ^ 2 * |deriv (deriv (subquadWeight hp1 hp2 hε hδ).μ) s| ≤
      ((p - 2) / 2 * ((p - 2) / 2 - 1)) * (subquadWeight hp1 hp2 hε hδ).μ s := by
  set a : ℝ := (p - 2) / 2
  have ha_nonpos : a ≤ 0 := by dsimp only [a]; linarith
  have ha1_neg : a - 1 < 0 := by dsimp only [a]; linarith
  have ha_prod_nn : 0 ≤ a * (a - 1) := mul_nonneg_of_nonpos_of_nonpos ha_nonpos ha1_neg.le
  have hpos : ∀ t ∈ Ioi (-(ε ^ 2)), 0 < ε ^ 2 + t := fun t ht ↦ by
    have ht' : -(ε ^ 2) < t := ht; linarith
  have hd1 : ∀ t ∈ Ioi (-(ε ^ 2)),
      HasDerivAt (subquadWeight hp1 hp2 hε hδ).μ (a * (ε ^ 2 + t) ^ (a - 1)) t := fun t ht ↦ by
    rw [show (subquadWeight hp1 hp2 hε hδ).μ = fun x ↦ (ε ^ 2 + x) ^ a + δ from
      funext (subquadWeight_μ hp1 hp2 hε hδ)]
    have h0 : HasDerivAt (fun x : ℝ ↦ ε ^ 2 + x) 1 t := (hasDerivAt_id' t).const_add (ε ^ 2)
    have h1 := (h0.rpow_const (p := a) (Or.inl (hpos t ht).ne')).fun_add (hasDerivAt_const t δ)
    refine h1.congr_deriv ?_; ring
  have hs_mem : s ∈ Ioi (-(ε ^ 2)) := by change -(ε ^ 2) < s; linarith [sq_pos_of_pos hε]
  have hderiv_eq : deriv (subquadWeight hp1 hp2 hε hδ).μ =ᶠ[𝓝 s]
      fun t ↦ a * (ε ^ 2 + t) ^ (a - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs_mem] with t ht
    exact (hd1 t ht).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ a * (ε ^ 2 + t) ^ (a - 1))
      (a * (a - 1) * (ε ^ 2 + s) ^ (a - 2)) s := by
    have h0 : HasDerivAt (fun x : ℝ ↦ ε ^ 2 + x) 1 s := (hasDerivAt_id' s).const_add (ε ^ 2)
    have h1 := (h0.rpow_const (p := a - 1) (Or.inl (hpos s hs_mem).ne')).const_mul a
    refine h1.congr_deriv ?_; rw [show a - 1 - 1 = a - 2 by ring]; ring
  have hμ2 : deriv (deriv (subquadWeight hp1 hp2 hε hδ).μ) s =
      a * (a - 1) * (ε ^ 2 + s) ^ (a - 2) := by
    rw [hderiv_eq.deriv_eq, hd2.deriv]
  have hps : 0 < ε ^ 2 + s := hpos s hs_mem
  have hpow : (ε ^ 2 + s) ^ (a - 2) = (ε ^ 2 + s) ^ a / (ε ^ 2 + s) ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hps).ne', ← Real.rpow_natCast (ε ^ 2 + s) 2,
      ← Real.rpow_add hps]
    congr 1; push_cast; ring
  have hfrac_le : (s / (ε ^ 2 + s)) ^ 2 ≤ 1 := by
    have h1 : s / (ε ^ 2 + s) ≤ 1 := (div_le_one hps).mpr (by linarith [sq_nonneg ε])
    have h0 : 0 ≤ s / (ε ^ 2 + s) := div_nonneg hs hps.le
    calc (s / (ε ^ 2 + s)) ^ 2 ≤ 1 ^ 2 := by gcongr
      _ = 1 := one_pow 2
  rw [hμ2, abs_of_nonneg (mul_nonneg ha_prod_nn (Real.rpow_nonneg hps.le _)), hpow,
    subquadWeight_μ]
  have hrew : s ^ 2 * (a * (a - 1) * ((ε ^ 2 + s) ^ a / (ε ^ 2 + s) ^ 2)) =
      a * (a - 1) * (s / (ε ^ 2 + s)) ^ 2 * (ε ^ 2 + s) ^ a := by
    rw [div_pow]; field_simp [hps.ne']
  rw [hrew]
  calc a * (a - 1) * (s / (ε ^ 2 + s)) ^ 2 * (ε ^ 2 + s) ^ a
      ≤ a * (a - 1) * 1 * (ε ^ 2 + s) ^ a := by
        have := Real.rpow_nonneg hps.le a; gcongr
    _ = a * (a - 1) * (ε ^ 2 + s) ^ a := by ring
    _ ≤ a * (a - 1) * ((ε ^ 2 + s) ^ a + δ) := by gcongr; linarith

/-- Energy lower bound for `superquadWeight`: for all `ξ`,
`2 ^ (-(p - 2) / 2) * (min ‖ξ‖ K) ^ p / p ≤ (superquadWeight hp hε hε1 hK).energy ξ`. -/
theorem superquadWeight_energy_ge_min_rpow {E : Type*} [NormedAddCommGroup E]
    {p ε K : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K) (ξ : E) :
    (2 : ℝ) ^ (-((p - 2) / 2)) * (min ‖ξ‖ K) ^ p / p ≤
      (superquadWeight hp hε hε1 hK).energy ξ := by
  set t : ℝ := min ‖ξ‖ K
  have ht0 : 0 ≤ t := le_min (norm_nonneg ξ) (by linarith)
  have ht_le_ξ : t ≤ ‖ξ‖ := min_le_left _ _
  have ht_le_K : t ≤ K := min_le_right _ _
  have htsq_le : t ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ ht0 ht_le_ξ 2
  have hp0 : 0 < p := by linarith
  have hKpos : 0 < K := zero_lt_one.trans hK
  have hw_int : IntervalIntegrable (superquadWeight hp hε hε1 hK).μ volume 0 (‖ξ‖ ^ 2) :=
    ((superquadWeight hp hε hε1 hK).continuousOn_μ_Ici.mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
  have hw_int_t : IntervalIntegrable (superquadWeight hp hε hε1 hK).μ volume 0 (t ^ 2) :=
    hw_int.mono_set (uIcc_subset_uIcc_left (by
      rw [uIcc_of_le (sq_nonneg _)]; exact ⟨sq_nonneg t, htsq_le⟩))
  have hw_int_hi : IntervalIntegrable (superquadWeight hp hε hε1 hK).μ volume (t ^ 2) (‖ξ‖ ^ 2) :=
    hw_int.mono_set (uIcc_subset_uIcc_right (by
      rw [uIcc_of_le (sq_nonneg _)]; exact ⟨sq_nonneg t, htsq_le⟩))
  have hlo_int : IntervalIntegrable
      (fun s : ℝ ↦ (2 : ℝ) ^ (-((p - 2) / 2)) * s ^ ((p - 2) / 2)) volume 0 (t ^ 2) := by
    refine IntervalIntegrable.const_mul ?_ _
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < (p - 2) / 2)
  have hpt : ∀ s ∈ Icc (0 : ℝ) (t ^ 2),
      (2 : ℝ) ^ (-((p - 2) / 2)) * s ^ ((p - 2) / 2) ≤ (superquadWeight hp hε hε1 hK).μ s := by
    intro s hs
    rw [superquadWeight_μ]
    have hden_pos : 0 < 1 + K⁻¹ ^ 2 * s := by linarith [mul_nonneg (sq_nonneg K⁻¹) hs.1]
    have hden_le : 1 + K⁻¹ ^ 2 * s ≤ 2 := by
      have hsK : s ≤ K ^ 2 := hs.2.trans (pow_le_pow_left₀ ht0 ht_le_K 2)
      have h1 : K⁻¹ ^ 2 * s ≤ K⁻¹ ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hsK (sq_nonneg _)
      have h2 : K⁻¹ ^ 2 * K ^ 2 = 1 := by field_simp [hKpos.ne']
      linarith
    have hfrac : s / 2 ≤ (ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s) := by
      rw [div_le_div_iff₀ zero_lt_two hden_pos]
      nlinarith [sq_pos_of_pos hε, hs.1]
    have hrew : (2 : ℝ) ^ (-((p - 2) / 2)) * s ^ ((p - 2) / 2) = (s / 2) ^ ((p - 2) / 2) := by
      rw [Real.div_rpow hs.1 zero_le_two, Real.rpow_neg zero_le_two, inv_mul_eq_div]
    rw [hrew]
    exact Real.rpow_le_rpow (div_nonneg hs.1 zero_le_two) hfrac (by linarith)
  have hge_t : ∫ s in (0 : ℝ)..t ^ 2, (2 : ℝ) ^ (-((p - 2) / 2)) * s ^ ((p - 2) / 2) ≤
      ∫ s in (0 : ℝ)..t ^ 2, (superquadWeight hp hε hε1 hK).μ s :=
    intervalIntegral.integral_mono_on (sq_nonneg t) hlo_int hw_int_t hpt
  have hge_rest : 0 ≤ ∫ s in t ^ 2..‖ξ‖ ^ 2, (superquadWeight hp hε hε1 hK).μ s :=
    intervalIntegral.integral_nonneg htsq_le fun s hs ↦
      ((superquadWeight hp hε hε1 hK).μ_pos (le_trans (sq_nonneg t) hs.1)).le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hw_int_t hw_int_hi
  have heval : ∫ s in (0 : ℝ)..t ^ 2, (2 : ℝ) ^ (-((p - 2) / 2)) * s ^ ((p - 2) / 2) =
      (2 : ℝ) ^ (-((p - 2) / 2)) * (2 / p * t ^ p) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (p - 2) / 2))]
    have hexp : (p - 2) / 2 + 1 = p / 2 := by ring
    rw [hexp, Real.zero_rpow (by linarith), sub_zero,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0,
      show (2 : ℕ) * (p / 2) = p by push_cast; ring]
    ring
  rw [RadialEllipticWeight.energy_def, ← hsplit]
  have h1 : (2 : ℝ) ^ (-((p - 2) / 2)) * (2 / p * t ^ p) ≤
      ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (superquadWeight hp hε hε1 hK).μ s := by
    rw [← hsplit]; linarith
  have h2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-((p - 2) / 2)) * (2 / p * t ^ p)) ≤
      (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..t ^ 2, (superquadWeight hp hε hε1 hK).μ s) +
        ∫ s in t ^ 2..‖ξ‖ ^ 2, (superquadWeight hp hε hε1 hK).μ s) := by
    linarith
  have h3 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-((p - 2) / 2)) * (2 / p * t ^ p)) =
      (2 : ℝ) ^ (-((p - 2) / 2)) * t ^ p / p := by field_simp [hp0.ne']
  linarith

/-- Energy lower bound for `subquadWeight`: `‖ξ‖ ^ p ≤ p * w.energy ξ + ε ^ p`. -/
theorem subquadWeight_norm_rpow_le {E : Type*} [NormedAddCommGroup E]
    {p ε δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hδ : 0 < δ) (ξ : E) :
    ‖ξ‖ ^ p ≤ p * (subquadWeight hp1 hp2 hε hδ).energy ξ + ε ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rw [subquadWeight_energy_eq]
  have h1 : ‖ξ‖ ^ p ≤ (ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) := by
    have heq : ‖ξ‖ ^ p = (‖ξ‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
      congr 1; push_cast; ring
    rw [heq]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ε]) (half_pos hp0).le
  have h2 : 0 ≤ p * ((δ / 2) * ‖ξ‖ ^ 2) := by positivity
  have h3 : p * (((ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) - ε ^ p) / p + δ / 2 * ‖ξ‖ ^ 2) + ε ^ p =
      (ε ^ 2 + ‖ξ‖ ^ 2) ^ (p / 2) + p * ((δ / 2) * ‖ξ‖ ^ 2) := by
    field_simp [hp0.ne']; ring
  linarith

end WeightBounds

/-! ### 2. Weak-Convergence Passage and Power-Mean Helpers -/

section WeakLimitPassage

variable {n : ℕ}

/-- Monotonicity of power-mean averages `⨍_U f^r ≤ (⨍_U f^s)^(r/s)` for `0 < r < s` via Young's
inequality. -/
theorem setAverage_rpow_le_rpow_setAverage
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU_pos : 0 < volume.real U)
    (hU_fin : volume U ≠ ∞) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict U))
    (hf_nn : ∀ᵐ x ∂volume.restrict U, 0 ≤ f x)
    (hf_int : IntegrableOn (fun x ↦ f x ^ s) U volume) :
    ⨍ x in U, f x ^ r ≤ (⨍ x in U, f x ^ s) ^ (r / s) := by
  have hs : 0 < s := hr.trans hrs
  set A : ℝ := ⨍ x in U, f x ^ s
  have hA_nn : 0 ≤ A := by
    rw [show A = (volume.real U)⁻¹ * ∫ x in U, f x ^ s by
      dsimp only [A]; rw [setAverage_eq, smul_eq_mul]]
    exact mul_nonneg (inv_nonneg.mpr hU_pos.le)
      (integral_nonneg_of_ae (hf_nn.mono fun x hx ↦ Real.rpow_nonneg hx s))
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hint0 : ∫ x in U, f x ^ s = 0 := by
      have h1 : (volume.real U)⁻¹ * ∫ x in U, f x ^ s = 0 := by
        rw [← smul_eq_mul, ← setAverage_eq]; exact hA0.symm
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hU_pos.ne')
    have hae0 : (fun x ↦ f x ^ s) =ᵐ[volume.restrict U] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (hf_nn.mono fun x hx ↦ Real.rpow_nonneg hx s) hf_int).mp hint0
    have hfr0 : (fun x ↦ f x ^ r) =ᵐ[volume.restrict U] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hf_nn, hae0] with x hx hxs
      have hfx : f x = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hne)) s).ne' hxs
      simp [hfx, Real.zero_rpow hr.ne']
    rw [← hA0, Real.zero_rpow (div_pos hr hs).ne', setAverage_eq,
      integral_congr_ae hfr0, integral_zero, smul_zero]
  · set p' : ℝ := s / r
    set q' : ℝ := s / (s - r)
    have hp'1 : 1 < p' := (one_lt_div hr).mpr hrs
    have hconj : Real.HolderConjugate p' q' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp'1, ?_⟩
      dsimp only [p', q']
      have hsr : s - r ≠ 0 := (sub_pos.mpr hrs).ne'
      field_simp [hs.ne', hr.ne', hsr]; ring
    set t : ℝ := A ^ (1 / s)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hA_pos _
    have hts : t ^ s = A := by
      dsimp only [t]; rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hs.ne', Real.rpow_one]
    have htr : t ^ r = A ^ (r / s) := by
      dsimp only [t]; rw [← Real.rpow_mul hA_pos.le, one_div_mul_eq_div]
    have hpt : ∀ᵐ x ∂volume.restrict U,
        f x ^ r ≤ A ^ (r / s) * ((r / s) * (f x ^ s / A) + (s - r) / s) := by
      filter_upwards [hf_nn] with x hx
      have hy := Real.young_inequality_of_nonneg
        (a := (f x / t) ^ r) (b := 1) (Real.rpow_nonneg (div_nonneg hx ht_pos.le) r) zero_le_one
        hconj
      rw [mul_one, Real.one_rpow, ← Real.rpow_mul (div_nonneg hx ht_pos.le),
        show r * p' = s by dsimp only [p']; field_simp [hr.ne'],
        Real.div_rpow hx ht_pos.le, Real.div_rpow hx ht_pos.le, hts] at hy
      have h1 : (f x ^ s / A) / p' = (r / s) * (f x ^ s / A) := by
        dsimp only [p']; field_simp [hs.ne', hr.ne']
      have h2 : 1 / q' = (s - r) / s := by
        dsimp only [q']; field_simp [hs.ne', (sub_pos.mpr hrs).ne']
      rw [h1, h2] at hy
      have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg ht_pos.le r)
      rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht_pos r).ne', htr] at hmul
      exact hmul
    have hint_rhs : IntegrableOn
        (fun x ↦ A ^ (r / s) * ((r / s) * (f x ^ s / A) + (s - r) / s)) U volume := by
      refine Integrable.const_mul ?_ _
      exact ((hf_int.div_const A).const_mul (r / s)).add (integrableOn_const (hs := hU_fin))
    have hint_lhs : IntegrableOn (fun x ↦ f x ^ r) U volume := by
      refine hint_rhs.mono'
        ((Real.continuous_rpow_const hr.le).comp_aestronglyMeasurable hf_meas) ?_
      filter_upwards [hf_nn, hpt] with x hx hle
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx r)]
      exact hle
    have hmono := integral_mono_ae hint_lhs hint_rhs hpt
    have havg := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hU_pos.le)
    rw [← smul_eq_mul, ← setAverage_eq] at havg
    have hrhs_eq : (volume.real U)⁻¹ *
          ∫ x in U, A ^ (r / s) * ((r / s) * (f x ^ s / A) + (s - r) / s) = A ^ (r / s) := by
      rw [integral_const_mul, integral_add ((hf_int.div_const A).const_mul (r / s))
          (integrableOn_const (hs := hU_fin)),
        integral_const_mul, integral_div, setIntegral_const, smul_eq_mul]
      have hInt_eq : ∫ x in U, f x ^ s = volume.real U * A := by
        rw [show A = (volume.real U)⁻¹ * ∫ x in U, f x ^ s by
          dsimp only [A]; rw [setAverage_eq, smul_eq_mul],
          mul_inv_cancel_left₀ hU_pos.ne']
      rw [hInt_eq]
      field_simp [hU_pos.ne', hA_pos.ne', hs.ne']; ring
    exact havg.trans_eq hrhs_eq

/-- Passing a uniform `L^∞` bound on a measurable subset `U ⊆ B` through weak convergence
`∫_B ⟪g_k, G⟫ → ∫_B ⟪g, G⟫` against all bounded `AEStronglyMeasurable` vector fields `G`. -/
theorem ae_norm_le_of_tendsto_integral_inner
    {B U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hUB : U ⊆ B) (hUm : MeasurableSet U)
    (hB_fin : volume B ≠ ∞)
    {gSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg_meas : AEStronglyMeasurable g (volume.restrict B))
    (hweak : ∀ G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      AEStronglyMeasurable G (volume.restrict B) →
      (∃ C, ∀ᵐ x ∂volume.restrict B, ‖G x‖ ≤ C) →
      Tendsto (fun k ↦ ∫ x in B, ⟪gSeq k x, G x⟫_ℝ) atTop (𝓝 (∫ x in B, ⟪g x, G x⟫_ℝ)))
    (hgSeq_meas : ∀ k, AEStronglyMeasurable (gSeq k) (volume.restrict U))
    {M : ℕ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM_lim : Tendsto M atTop (𝓝 M₀))
    (hM_bd : ∀ᶠ k in atTop, ∀ᵐ x ∂volume.restrict U, ‖gSeq k x‖ ≤ M k) :
    ∀ᵐ x ∂volume.restrict U, ‖g x‖ ≤ M₀ := by
  have hg_U : g =ᵐ[volume.restrict U] hg_meas.mk g :=
    ae_restrict_of_ae_restrict_of_subset hUB hg_meas.ae_eq_mk
  set g' := hg_meas.mk g
  have hg'_sm : StronglyMeasurable g' := hg_meas.stronglyMeasurable_mk
  have hstep : ∀ (m N : ℕ),
      volume.restrict U {x | M₀ + 1 / ((m : ℝ) + 1) ≤ ‖g' x‖ ∧ ‖g' x‖ ≤ (N : ℝ)} = 0 :=
    fun m N ↦ by
      set ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      set S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        U ∩ {x | M₀ + ε ≤ ‖g' x‖ ∧ ‖g' x‖ ≤ (N : ℝ)}
      have hSm : MeasurableSet S :=
        hUm.inter ((measurableSet_le measurable_const hg'_sm.measurable.norm).inter
          (measurableSet_le hg'_sm.measurable.norm measurable_const))
      have hSB : S ⊆ B := inter_subset_left.trans hUB
      have hSU : S ⊆ U := inter_subset_left
      have hS_fin : volume S ≠ ∞ := ne_top_of_le_ne_top hB_fin (measure_mono hSB)
      let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
        S.indicator fun x ↦ (‖g' x‖)⁻¹ • g' x
      have hG_sm : StronglyMeasurable G :=
        ((hg'_sm.measurable.norm.inv.stronglyMeasurable).smul hg'_sm).indicator hSm
      have hG_bd : ∀ x, ‖G x‖ ≤ 1 := fun x ↦ by
        by_cases hx : x ∈ S
        · simp only [G, indicator_of_mem hx, norm_smul, norm_inv, norm_norm]
          have hpos : 0 < ‖g' x‖ := lt_of_lt_of_le (by linarith) hx.2.1
          rw [inv_mul_cancel₀ hpos.ne']
        · simp [G, indicator_of_notMem hx]
      have hlim := hweak G hG_sm.aestronglyMeasurable ⟨1, Eventually.of_forall hG_bd⟩
      have h_ev : ∀ᶠ k in atTop, ∫ x in B, ⟪gSeq k x, G x⟫_ℝ ≤ M k * volume.real S := by
        filter_upwards [hM_bd] with k hk
        have hkS : ∀ᵐ x ∂volume.restrict S, ‖gSeq k x‖ ≤ M k :=
          ae_restrict_of_ae_restrict_of_subset hSU hk
        have heq : ∫ x in B, ⟪gSeq k x, G x⟫_ℝ = ∫ x in S, ⟪gSeq k x, (‖g' x‖)⁻¹ • g' x⟫_ℝ := by
          have hfun : (fun x ↦ ⟪gSeq k x, G x⟫_ℝ) = S.indicator fun x ↦
              ⟪gSeq k x, (‖g' x‖)⁻¹ • g' x⟫_ℝ := funext fun x ↦ by
            by_cases hx : x ∈ S <;> simp [G, hx]
          rw [hfun, setIntegral_indicator hSm, inter_eq_right.mpr hSB]
        rw [heq]
        have hint_const : IntegrableOn (fun _ ↦ M k) S volume := integrableOn_const (hs := hS_fin)
        have hint_lhs : IntegrableOn (fun x ↦ ⟪gSeq k x, (‖g' x‖)⁻¹ • g' x⟫_ℝ) S volume := by
          have hmeas : AEStronglyMeasurable (fun x ↦ ⟪gSeq k x, (‖g' x‖)⁻¹ • g' x⟫_ℝ)
              (volume.restrict S) :=
            ((hgSeq_meas k).mono_measure (Measure.restrict_mono hSU le_rfl)).inner
              (((hg'_sm.measurable.norm.inv.stronglyMeasurable).smul hg'_sm).aestronglyMeasurable)
          refine (integrableOn_const (C := max (M k) 0) (hs := hS_fin)).mono' hmeas ?_
          filter_upwards [hkS, ae_restrict_mem hSm] with x hxk hxS
          have hpos : 0 < ‖g' x‖ := lt_of_lt_of_le (by linarith) hxS.2.1
          calc ‖⟪gSeq k x, (‖g' x‖)⁻¹ • g' x⟫_ℝ‖
              ≤ ‖gSeq k x‖ * ‖(‖g' x‖)⁻¹ • g' x‖ := norm_inner_le_norm _ _
            _ = ‖gSeq k x‖ := by
                rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne', mul_one]
            _ ≤ M k := hxk
            _ ≤ max (M k) 0 := le_max_left _ _
        calc ∫ x in S, ⟪gSeq k x, (‖g' x‖)⁻¹ • g' x⟫_ℝ
            ≤ ∫ _ in S, M k := by
              refine integral_mono_ae hint_lhs hint_const ?_
              filter_upwards [hkS, ae_restrict_mem hSm] with x hxk hxS
              have hpos : 0 < ‖g' x‖ := lt_of_lt_of_le (by linarith) hxS.2.1
              calc ⟪gSeq k x, (‖g' x‖)⁻¹ • g' x⟫_ℝ
                  ≤ ‖gSeq k x‖ * ‖(‖g' x‖)⁻¹ • g' x‖ := real_inner_le_norm _ _
                _ = ‖gSeq k x‖ := by
                    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne', mul_one]
                _ ≤ M k := hxk
          _ = M k * volume.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hlim_le : ∫ x in B, ⟪g x, G x⟫_ℝ ≤ M₀ * volume.real S :=
        le_of_tendsto_of_tendsto hlim (hM_lim.mul_const (volume.real S)) h_ev
      have hlhs_ge : (M₀ + ε) * volume.real S ≤ ∫ x in B, ⟪g x, G x⟫_ℝ := by
        have heq1 : ∫ x in B, ⟪g x, G x⟫_ℝ = ∫ x in B, ⟪g' x, G x⟫_ℝ :=
          integral_congr_ae (hg_meas.ae_eq_mk.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
        have heq2 : ∫ x in B, ⟪g' x, G x⟫_ℝ = ∫ x in S, ‖g' x‖ := by
          have hfun : (fun x ↦ ⟪g' x, G x⟫_ℝ) = S.indicator (fun x ↦ ‖g' x‖) := funext fun x ↦ by
            by_cases hx : x ∈ S
            · simp only [G, indicator_of_mem hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
              have hpos : 0 < ‖g' x‖ := lt_of_lt_of_le (by linarith) hx.2.1
              field_simp [hpos.ne']
            · simp [G, indicator_of_notMem hx]
          rw [hfun, setIntegral_indicator hSm, inter_eq_right.mpr hSB]
        rw [heq1, heq2]
        have hint_g' : IntegrableOn (fun x ↦ ‖g' x‖) S volume := by
          refine (integrableOn_const (C := (N : ℝ)) (hs := hS_fin)).mono'
            hg'_sm.norm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem hSm] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact hx.2.2
        calc (M₀ + ε) * volume.real S
            = ∫ _ in S, (M₀ + ε) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in S, ‖g' x‖ := by
              refine integral_mono_ae (integrableOn_const (hs := hS_fin)) hint_g' ?_
              filter_upwards [ae_restrict_mem hSm] with x hx; exact hx.2.1
      have hvol0 : volume.real S = 0 := by nlinarith [measureReal_nonneg (μ := volume) (s := S)]
      have hS0 : volume S = 0 :=
        ((ENNReal.toReal_eq_zero_iff (volume S)).mp hvol0).resolve_right hS_fin
      have hset : MeasurableSet {x | M₀ + ε ≤ ‖g' x‖ ∧ ‖g' x‖ ≤ (N : ℝ)} :=
        (measurableSet_le measurable_const hg'_sm.measurable.norm).inter
          (measurableSet_le hg'_sm.measurable.norm measurable_const)
      rw [Measure.restrict_apply hset, inter_comm]
      exact hS0
  have hae_all : ∀ᵐ x ∂volume.restrict U, ∀ (m N : ℕ),
      ¬ (M₀ + 1 / ((m : ℝ) + 1) ≤ ‖g' x‖ ∧ ‖g' x‖ ≤ (N : ℝ)) := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro N
    exact measure_mono_null (fun x hx ↦ not_not.mp hx) (hstep m N)
  filter_upwards [hg_U, hae_all] with x hgx hno
  rw [hgx]
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  obtain ⟨N, hN⟩ := exists_nat_ge ‖g' x‖
  exact hno m N ⟨by linarith, hN⟩

/-- Passing an `L²` gradient excess bound on `U ⊆ B` through weak convergence
`∫_B ⟪g_k, G⟫ → ∫_B ⟪g, G⟫` against bounded `AEStronglyMeasurable` vector fields `G`. -/
theorem setAverage_norm_sub_sq_le_of_tendsto_integral_inner
    {B U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hUB : U ⊆ B) (hUm : MeasurableSet U)
    (hB_fin : volume B ≠ ∞) (hU_pos : 0 < volume.real U)
    {gSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg_meas : AEStronglyMeasurable g (volume.restrict B))
    (hweak : ∀ G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      AEStronglyMeasurable G (volume.restrict B) →
      (∃ C, ∀ᵐ x ∂volume.restrict B, ‖G x‖ ≤ C) →
      Tendsto (fun k ↦ ∫ x in B, ⟪gSeq k x, G x⟫_ℝ) atTop (𝓝 (∫ x in B, ⟪g x, G x⟫_ℝ)))
    (hgSeq_meas : ∀ k, AEStronglyMeasurable (gSeq k) (volume.restrict U))
    {M : ℕ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hM_bd : ∀ᶠ k in atTop, ∀ᵐ x ∂volume.restrict U, ‖gSeq k x‖ ≤ M k)
    (hg_bd : ∀ᵐ x ∂volume.restrict U, ‖g x‖ ≤ M₀)
    {L : ℕ → ℝ} {L₀ : ℝ} (hL_lim : Tendsto L atTop (𝓝 L₀))
    (hL_bd : ∀ᶠ k in atTop, ⨍ x in U, ‖gSeq k x - ⨍ z in U, gSeq k z‖ ^ 2 ≤ L k) :
    ⨍ x in U, ‖g x - ⨍ z in U, g z‖ ^ 2 ≤ L₀ := by
  have hU_fin : volume U ≠ ∞ := ne_top_of_le_ne_top hB_fin (measure_mono hUB)
  set g0 := hg_meas.mk g
  have hg0_sm : StronglyMeasurable g0 := hg_meas.stronglyMeasurable_mk
  have hg_ae_g0 : g =ᵐ[volume.restrict U] g0 :=
    ae_restrict_of_ae_restrict_of_subset hUB hg_meas.ae_eq_mk
  set S₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := U ∩ {x | ‖g0 x‖ ≤ M₀}
  have hS₀m : MeasurableSet S₀ :=
    hUm.inter (measurableSet_le hg0_sm.measurable.norm measurable_const)
  let g' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := S₀.indicator g0
  have hg'_sm : StronglyMeasurable g' := hg0_sm.indicator hS₀m
  have hg'_bd : ∀ x, ‖g' x‖ ≤ M₀ := fun x ↦ by
    by_cases hx : x ∈ S₀
    · simp only [g', indicator_of_mem hx]; exact hx.2
    · simp only [g', indicator_of_notMem hx, norm_zero]; exact hM₀
  have hg_ae_g' : g =ᵐ[volume.restrict U] g' := by
    filter_upwards [hg_ae_g0, hg_bd, ae_restrict_mem hUm] with x hxg hxb hxU
    have hxS₀ : x ∈ S₀ := ⟨hxU, show ‖g0 x‖ ≤ M₀ by rwa [← hxg]⟩
    simp only [g', indicator_of_mem hxS₀, hxg]
  set ξ : EuclideanSpace ℝ (Fin (n + 1)) := ⨍ z in U, g z
  have hξ_eq : ξ = ⨍ z in U, g' z := average_congr hg_ae_g'
  let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    U.indicator fun x ↦ g' x - ξ
  have hG_sm : StronglyMeasurable G := (hg'_sm.sub stronglyMeasurable_const).indicator hUm
  have hG_bd : ∀ x, ‖G x‖ ≤ M₀ + ‖ξ‖ := fun x ↦ by
    by_cases hx : x ∈ U
    · simp only [G, indicator_of_mem hx]
      linarith [norm_sub_le (g' x) ξ, hg'_bd x]
    · simp only [G, indicator_of_notMem hx, norm_zero]; positivity
  have hint_g' : IntegrableOn g' U volume :=
    (integrableOn_const (C := M₀) (hs := hU_fin)).mono' hg'_sm.aestronglyMeasurable
      (Eventually.of_forall hg'_bd)
  have hint_diff : IntegrableOn (fun x ↦ g' x - ξ) U volume :=
    hint_g'.sub (integrableOn_const (hs := hU_fin))
  have hint_diff_zero : ∫ x in U, (g' x - ξ) = 0 := by
    rw [integral_sub hint_g' (integrableOn_const (hs := hU_fin)), setIntegral_const,
      hξ_eq, setAverage_eq, smul_smul, mul_inv_cancel₀ hU_pos.ne', one_smul, sub_self]
  have hint_diff_sq : IntegrableOn (fun x ↦ ‖g' x - ξ‖ ^ 2) U volume :=
    (integrableOn_const (C := (M₀ + ‖ξ‖) ^ 2) (hs := hU_fin)).mono'
      ((hg'_sm.sub stronglyMeasurable_const).norm.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖g' x - ξ‖ ≤ M₀ + ‖ξ‖ := by linarith [norm_sub_le (g' x) ξ, hg'_bd x]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hlim := hweak G hG_sm.aestronglyMeasurable ⟨M₀ + ‖ξ‖, Eventually.of_forall hG_bd⟩
  have h_ev : ∀ᶠ k in atTop,
      2 * ((volume.real U)⁻¹ * ∫ x in B, ⟪gSeq k x, G x⟫_ℝ) ≤
        L k + ⨍ x in U, ‖g' x - ξ‖ ^ 2 := by
    filter_upwards [hM_bd, hL_bd] with k hMk hLk
    set ξk := ⨍ z in U, gSeq k z
    have hinner_zero : ∫ x in U, ⟪ξk, g' x - ξ⟫_ℝ = 0 := by
      rw [integral_inner hint_diff, hint_diff_zero, inner_zero_right]
    have hG_int : ∫ x in B, ⟪gSeq k x, G x⟫_ℝ = ∫ x in U, ⟪gSeq k x, g' x - ξ⟫_ℝ := by
      have hfun : (fun x ↦ ⟪gSeq k x, G x⟫_ℝ) = U.indicator fun x ↦ ⟪gSeq k x, g' x - ξ⟫_ℝ :=
        funext fun x ↦ by by_cases hx : x ∈ U <;> simp [G, hx]
      rw [hfun, setIntegral_indicator hUm, inter_eq_right.mpr hUB]
    have hint_gk_in : IntegrableOn (fun x ↦ ⟪gSeq k x, g' x - ξ⟫_ℝ) U volume := by
      refine (integrableOn_const (C := max (M k) 0 * (M₀ + ‖ξ‖)) (hs := hU_fin)).mono'
        ((hgSeq_meas k).inner (hg'_sm.sub stronglyMeasurable_const).aestronglyMeasurable) ?_
      filter_upwards [hMk] with x hxk
      calc ‖⟪gSeq k x, g' x - ξ⟫_ℝ‖
          ≤ ‖gSeq k x‖ * ‖g' x - ξ‖ := norm_inner_le_norm _ _
        _ ≤ max (M k) 0 * (M₀ + ‖ξ‖) :=
            mul_le_mul (hxk.trans (le_max_left _ _))
              (by linarith [norm_sub_le (g' x) ξ, hg'_bd x])
              (norm_nonneg _) (le_max_right _ _)
    have hint_ξk_in : IntegrableOn (fun x ↦ ⟪ξk, g' x - ξ⟫_ℝ) U volume :=
      (integrableOn_const (C := ‖ξk‖ * (M₀ + ‖ξ‖)) (hs := hU_fin)).mono'
        (aestronglyMeasurable_const.inner
          (hg'_sm.sub stronglyMeasurable_const).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (g' x) ξ, hg'_bd x])
            (norm_nonneg _)))
    have hint_gk_sq : IntegrableOn (fun x ↦ ‖gSeq k x - ξk‖ ^ 2) U volume := by
      refine (integrableOn_const (C := (max (M k) 0 + ‖ξk‖) ^ 2) (hs := hU_fin)).mono'
        (((hgSeq_meas k).sub aestronglyMeasurable_const).norm.pow 2) ?_
      filter_upwards [hMk] with x hxk
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖gSeq k x - ξk‖ ≤ max (M k) 0 + ‖ξk‖ := by
        linarith [norm_sub_le (gSeq k x) ξk, hxk, le_max_left (M k) 0]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hshift : ∫ x in U, ⟪gSeq k x, g' x - ξ⟫_ℝ = ∫ x in U, ⟪gSeq k x - ξk, g' x - ξ⟫_ℝ := by
      have hfun : (fun x ↦ ⟪gSeq k x - ξk, g' x - ξ⟫_ℝ) =
          fun x ↦ ⟪gSeq k x, g' x - ξ⟫_ℝ - ⟪ξk, g' x - ξ⟫_ℝ :=
        funext fun x ↦ inner_sub_left _ _ _
      rw [hfun, integral_sub hint_gk_in hint_ξk_in, hinner_zero, sub_zero]
    have h2in : 2 * ∫ x in U, ⟪gSeq k x - ξk, g' x - ξ⟫_ℝ ≤
        (∫ x in U, ‖gSeq k x - ξk‖ ^ 2) + ∫ x in U, ‖g' x - ξ‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_add hint_gk_sq hint_diff_sq]
      refine integral_mono_ae ((hint_gk_in.sub hint_ξk_in).congr
          (Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm) |>.const_mul 2)
        (hint_gk_sq.add hint_diff_sq) (Eventually.of_forall fun x ↦ ?_)
      have hsq := norm_sub_sq_real (gSeq k x - ξk) (g' x - ξ)
      linarith [sq_nonneg ‖(gSeq k x - ξk) - (g' x - ξ)‖]
    have hmul := mul_le_mul_of_nonneg_left h2in (inv_nonneg.mpr hU_pos.le)
    rw [hG_int, hshift]
    have hlhs : 2 * ((volume.real U)⁻¹ * ∫ x in U, ⟪gSeq k x - ξk, g' x - ξ⟫_ℝ) =
        (volume.real U)⁻¹ * (2 * ∫ x in U, ⟪gSeq k x - ξk, g' x - ξ⟫_ℝ) := by ring
    have hrhs : (volume.real U)⁻¹ *
          ((∫ x in U, ‖gSeq k x - ξk‖ ^ 2) + ∫ x in U, ‖g' x - ξ‖ ^ 2) =
        (⨍ x in U, ‖gSeq k x - ξk‖ ^ 2) + ⨍ x in U, ‖g' x - ξ‖ ^ 2 := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_add]
    rw [hlhs]; linarith [hmul, hrhs, hLk]
  have hlim_le := le_of_tendsto_of_tendsto
    ((hlim.const_mul (volume.real U)⁻¹).const_mul 2)
    (hL_lim.add_const (⨍ x in U, ‖g' x - ξ‖ ^ 2)) h_ev
  have hlhs_eq : ∫ x in B, ⟪g x, G x⟫_ℝ = ∫ x in U, ‖g' x - ξ‖ ^ 2 := by
    have hfun : (fun x ↦ ⟪g x, G x⟫_ℝ) = U.indicator fun x ↦ ⟪g x, g' x - ξ⟫_ℝ :=
      funext fun x ↦ by by_cases hx : x ∈ U <;> simp [G, hx]
    rw [hfun, setIntegral_indicator hUm, inter_eq_right.mpr hUB]
    have heq1 : ∫ x in U, ⟪g x, g' x - ξ⟫_ℝ = ∫ x in U, ⟪g' x, g' x - ξ⟫_ℝ :=
      integral_congr_ae (hg_ae_g'.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    have hint_g'_in : IntegrableOn (fun x ↦ ⟪g' x, g' x - ξ⟫_ℝ) U volume :=
      (integrableOn_const (C := M₀ * (M₀ + ‖ξ‖)) (hs := hU_fin)).mono'
        (hg'_sm.aestronglyMeasurable.inner
          (hg'_sm.sub stronglyMeasurable_const).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
          (mul_le_mul (hg'_bd x) (by linarith [norm_sub_le (g' x) ξ, hg'_bd x])
            (norm_nonneg _) hM₀))
    have hint_ξ_in : IntegrableOn (fun x ↦ ⟪ξ, g' x - ξ⟫_ℝ) U volume :=
      (integrableOn_const (C := ‖ξ‖ * (M₀ + ‖ξ‖)) (hs := hU_fin)).mono'
        (aestronglyMeasurable_const.inner
          (hg'_sm.sub stronglyMeasurable_const).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (g' x) ξ, hg'_bd x])
            (norm_nonneg _)))
    have h0 : ∫ x in U, ⟪ξ, g' x - ξ⟫_ℝ = 0 := by
      rw [integral_inner hint_diff, hint_diff_zero, inner_zero_right]
    rw [heq1]
    have hsub : ∫ x in U, ‖g' x - ξ‖ ^ 2 = ∫ x in U, ⟪g' x - ξ, g' x - ξ⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)
    rw [hsub]
    have hfun2 : (fun x ↦ ⟪g' x - ξ, g' x - ξ⟫_ℝ) =
        fun x ↦ ⟪g' x, g' x - ξ⟫_ℝ - ⟪ξ, g' x - ξ⟫_ℝ := funext fun x ↦ inner_sub_left _ _ _
    rw [hfun2, integral_sub hint_g'_in hint_ξ_in, h0, sub_zero]
  rw [hlhs_eq, show (volume.real U)⁻¹ * ∫ x in U, ‖g' x - ξ‖ ^ 2 = ⨍ x in U, ‖g' x - ξ‖ ^ 2 by
    rw [setAverage_eq, smul_eq_mul]] at hlim_le
  have havg_eq : ⨍ x in U, ‖g x - ξ‖ ^ 2 = ⨍ x in U, ‖g' x - ξ‖ ^ 2 :=
    average_congr (hg_ae_g'.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [havg_eq]; linarith

/-- Strong `L^p(B)` convergence (`1 < p`) implies weak convergence against all bounded
`AEStronglyMeasurable` vector fields on a finite-measure set `B` with positive measure. -/
theorem tendsto_integral_inner_of_tendsto_Lp
    {B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hB_pos : 0 < volume.real B)
    (hB_fin : volume B ≠ ∞) {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal p) (volume.restrict B)}
    {f : Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal p) (volume.restrict B)}
    (hf_lim : Tendsto fSeq atTop (𝓝 f))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hGm : AEStronglyMeasurable G (volume.restrict B))
    (hGC : ∃ C, ∀ᵐ x ∂volume.restrict B, ‖G x‖ ≤ C) :
    Tendsto (fun k ↦ ∫ x in B, ⟪fSeq k x, G x⟫_ℝ) atTop (𝓝 (∫ x in B, ⟪f x, G x⟫_ℝ)) := by
  obtain ⟨C, hC⟩ := hGC
  set C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hC' : ∀ᵐ x ∂volume.restrict B, ‖G x‖ ≤ C₀ := hC.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hint_in : ∀ g : Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal p) (volume.restrict B),
      IntegrableOn (fun x ↦ ⟪g x, G x⟫_ℝ) B volume := fun g ↦ by
    have h1 : IntegrableOn (fun x ↦ ‖g x‖) B volume := by
      have hg_int_p : IntegrableOn (fun x ↦ ‖g x‖ ^ p) B volume := by
        change Integrable (fun x ↦ ‖g x‖ ^ p) (volume.restrict B)
        simpa only [ENNReal.toReal_ofReal hp0.le] using
          (Lp.memLp g).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
      refine (hg_int_p.add (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin))).mono'
        (Lp.aestronglyMeasurable g).norm (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      dsimp only [Pi.add_apply]
      rcases le_total ‖g x‖ 1 with hle | hge
      · linarith [Real.rpow_nonneg (norm_nonneg (g x)) p]
      · have hpow : ‖g x‖ ≤ ‖g x‖ ^ p := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge hp.le
        linarith
    refine (h1.const_mul C₀).mono' ((Lp.aestronglyMeasurable g).inner hGm) ?_
    filter_upwards [hC'] with x hx
    calc ‖⟪g x, G x⟫_ℝ‖ ≤ ‖g x‖ * ‖G x‖ := norm_inner_le_norm _ _
      _ ≤ ‖g x‖ * C₀ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = C₀ * ‖g x‖ := mul_comm _ _
  have hbound : ∀ k, ‖(∫ x in B, ⟪fSeq k x, G x⟫_ℝ) - ∫ x in B, ⟪f x, G x⟫_ℝ‖ ≤
      C₀ * volume.real B * (volume.real B) ^ (-(1 / p)) * ‖fSeq k - f‖ := fun k ↦ by
    rw [← integral_sub (hint_in (fSeq k)) (hint_in f)]
    have hdiff_ae : (fun x ↦ ⟪fSeq k x, G x⟫_ℝ - ⟪f x, G x⟫_ℝ) =ᵐ[volume.restrict B]
        fun x ↦ ⟪(fSeq k - f : Lp _ _ _) x, G x⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub (fSeq k) f] with x hx
      rw [hx, Pi.sub_apply, inner_sub_left]
    rw [integral_congr_ae hdiff_ae]
    have hd_int_p : IntegrableOn (fun x ↦ ‖(fSeq k - f : Lp _ _ _) x‖ ^ p) B volume := by
      change Integrable (fun x ↦ ‖(fSeq k - f : Lp _ _ _) x‖ ^ p) (volume.restrict B)
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        (Lp.memLp (fSeq k - f)).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
    have hd_int1 : IntegrableOn (fun x ↦ ‖(fSeq k - f : Lp _ _ _) x‖) B volume := by
      refine (hd_int_p.add (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin))).mono'
        (Lp.aestronglyMeasurable (fSeq k - f)).norm (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      dsimp only [Pi.add_apply]
      rcases le_total ‖(fSeq k - f : Lp _ _ _) x‖ 1 with hle | hge
      · linarith [Real.rpow_nonneg (norm_nonneg ((fSeq k - f : Lp _ _ _) x)) p]
      · have hpow : ‖(fSeq k - f : Lp _ _ _) x‖ ≤ ‖(fSeq k - f : Lp _ _ _) x‖ ^ p := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge hp.le
        linarith
    have h1 : ‖∫ x in B, ⟪(fSeq k - f : Lp _ _ _) x, G x⟫_ℝ‖ ≤
        C₀ * ∫ x in B, ‖(fSeq k - f : Lp _ _ _) x‖ := by
      calc ‖∫ x in B, ⟪(fSeq k - f : Lp _ _ _) x, G x⟫_ℝ‖
          ≤ ∫ x in B, ‖⟪(fSeq k - f : Lp _ _ _) x, G x⟫_ℝ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in B, C₀ * ‖(fSeq k - f : Lp _ _ _) x‖ := by
            refine integral_mono_ae ((hint_in (fSeq k - f)).norm) (hd_int1.const_mul C₀) ?_
            filter_upwards [hC'] with x hx
            calc ‖⟪(fSeq k - f : Lp _ _ _) x, G x⟫_ℝ‖
                ≤ ‖(fSeq k - f : Lp _ _ _) x‖ * ‖G x‖ := norm_inner_le_norm _ _
              _ ≤ ‖(fSeq k - f : Lp _ _ _) x‖ * C₀ :=
                  mul_le_mul_of_nonneg_left hx (norm_nonneg _)
              _ = C₀ * ‖(fSeq k - f : Lp _ _ _) x‖ := mul_comm _ _
        _ = C₀ * ∫ x in B, ‖(fSeq k - f : Lp _ _ _) x‖ := integral_const_mul _ _
    have havg := setAverage_rpow_le_rpow_setAverage hB_pos hB_fin zero_lt_one hp
      (Lp.aestronglyMeasurable (fSeq k - f)).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hd_int_p
    simp only [Real.rpow_one] at havg
    have hnorm_p : ∫ x in B, ‖(fSeq k - f : Lp _ _ _) x‖ ^ p = ‖fSeq k - f‖ ^ p := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        Lp.integral_norm_rpow_eq_norm_rpow hp_ne ENNReal.ofReal_ne_top (fSeq k - f)
    have havg_rhs : (⨍ x in B, ‖(fSeq k - f : Lp _ _ _) x‖ ^ p) ^ (1 / p) =
        (volume.real B) ^ (-(1 / p)) * ‖fSeq k - f‖ := by
      rw [setAverage_eq, smul_eq_mul, hnorm_p,
        Real.mul_rpow (inv_nonneg.mpr hB_pos.le) (Real.rpow_nonneg (norm_nonneg _) p),
        Real.inv_rpow hB_pos.le, ← Real.rpow_neg hB_pos.le,
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hint_le : ∫ x in B, ‖(fSeq k - f : Lp _ _ _) x‖ ≤
        volume.real B * ((volume.real B) ^ (-(1 / p)) * ‖fSeq k - f‖) := by
      rw [havg_rhs, setAverage_eq, smul_eq_mul] at havg
      have hmul := mul_le_mul_of_nonneg_left havg hB_pos.le
      rwa [mul_inv_cancel_left₀ hB_pos.ne'] at hmul
    calc ‖∫ x in B, ⟪(fSeq k - f : Lp _ _ _) x, G x⟫_ℝ‖
        ≤ C₀ * ∫ x in B, ‖(fSeq k - f : Lp _ _ _) x‖ := h1
      _ ≤ C₀ * (volume.real B * ((volume.real B) ^ (-(1 / p)) * ‖fSeq k - f‖)) :=
          mul_le_mul_of_nonneg_left hint_le hC₀
      _ = C₀ * volume.real B * (volume.real B) ^ (-(1 / p)) * ‖fSeq k - f‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa only [mul_zero] using
    (tendsto_iff_norm_sub_tendsto_zero.mp hf_lim).const_mul
      (C₀ * volume.real B * (volume.real B) ^ (-(1 / p)))

/-- Helper transferring weak `w.IsWeakSol` on `W^{1,2}` to classical test-function orthogonality
against `∇ hcl` when `W1p.gradient hSeq =ᵐ ∇ hcl`. -/
theorem classical_weak_eq_of_isWeakSol {w : RadialEllipticWeight}
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {hSeq : W1p volume B 2} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hsol : w.IsWeakSol hSeq)
    (hgrad : (W1p.gradient hSeq : _ → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (B : Set _)] fun x ↦ ∇ hcl x) :
    ∀ φ : 𝓓(B, ℝ), ∫ x in (B : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := by
  intro φ
  have h0 := (w.isWeakSol_def hSeq).mp hsol
    ⟨W1p.ofTestFunctionₗ volume B 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [← h0]
  refine integral_congr_ae ?_
  have hφ_ae := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ
  filter_upwards [hgrad, hφ_ae] with x hgx hφx
  rw [W1p.gradient_ofTestFunctionₗ, hφx, hgx]

end WeakLimitPassage

end TauCeti.PDE

end
