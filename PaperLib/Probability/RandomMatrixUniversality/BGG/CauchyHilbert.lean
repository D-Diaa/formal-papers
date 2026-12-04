/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.RegularizedHilbert
public import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleHilbert
public import PaperLib.Probability.RandomMatrixUniversality.BGG.TricomiKernel
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WallPotential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 1D Cauchy/Hilbert/Tricomi Identities and Fractional Barriers

Master entry point collecting all 1D real-analysis identities needed for the zero-PDE fixed-energy
comparison proof of bulk gap universality:
* re-exports the smooth convex confinement wall (`wallPhi`, `wallExp`, ...) from `WallPotential`;
* re-exports the regularized Hilbert transform and its differentiation theorem (`regHilbert`,
  `quadDiffInt`, `regHilbertDeriv`, `hasDerivAt_regHilbert`, ...) from `RegularizedHilbert`;
* re-exports the exact semicircle Stieltjes, Hilbert, principal-value, and continuum-operator
  identities (`integral_sqrt_one_sub_sq_div_sub`, `regHilbert_unitSemicircle`,
  `tendsto_pv_unitSemicircle`, `regHilbert_stdSemicircleDensity`, `continuumOp`, ...) from
  `SemicircleHilbert`;
* re-exports the exact Tricomi kernel (`tricomiKernel`, `tricomiKernelDeriv`,
  `tricomiKernelDeriv2`, `regHilbert_tricomiKernel`, `regHilbertDeriv_tricomiKernel`,
  `tricomiKernel_deriv_bounds`, ...) from `TricomiKernel`;
* proves the **elementary `arctan` identity**
  `integral_rpow_neg_three_quarters_sub_neg_quarter`:
  `∫ s in (0 : ℝ)..1, (s ^ (-3 / 4) - s ^ (-1 / 4)) / (1 - s) = π`;
* defines and proves the **fractional barriers (`α = 1/4`)**:
  `fracBarrierL`, `fracBarrierLDeriv`, `fracBarrierR`, `fracBarrierRDeriv`,
  `regHilbert_fracBarrierL`, `hasDerivAt_regHilbert_fracBarrierL`,
  `regHilbertDeriv_fracBarrierL_ge`, `hasDerivAt_regHilbert_fracBarrierR`, and
  `regHilbertDeriv_fracBarrierR_ge`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology

namespace ProbabilityTheory

private lemma rpow_neg_three_quarters_sub_eq {s : ℝ} (hs : 0 < s) (h1 : s ≠ 1) :
    (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s) =
      s ^ (-(3 / 4 : ℝ)) / (1 + Real.sqrt s) := by
  have hsq : Real.sqrt s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
  have h1s : 1 - s = (1 - Real.sqrt s) * (1 + Real.sqrt s) := by
    have := Real.sq_sqrt hs.le; nlinarith
  have hnum : s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ)) =
      s ^ (-(3 / 4 : ℝ)) * (1 - Real.sqrt s) := by
    rw [hsq, mul_sub, mul_one, ← Real.rpow_add hs]
    norm_num
  have hne1 : 1 - Real.sqrt s ≠ 0 := by
    intro h0
    have hs1 : Real.sqrt s = 1 := by linarith
    have : s = 1 := by rw [← Real.sq_sqrt hs.le, hs1]; norm_num
    exact h1 this
  have hne2 : 1 + Real.sqrt s ≠ 0 := by linarith [Real.sqrt_nonneg s]
  rw [hnum, h1s]
  field_simp [hne1, hne2]

/-- Exact elementary `arctan` integral identity:
`∫ s in (0 : ℝ)..1, (s ^ (-3 / 4) - s ^ (-1 / 4)) / (1 - s) = π`. -/
theorem integral_rpow_neg_three_quarters_sub_neg_quarter :
    ∫ s in (0 : ℝ)..1, (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s) = Real.pi := by
  let g : ℝ → ℝ := fun s ↦ s ^ (-(3 / 4 : ℝ)) / (1 + Real.sqrt s)
  have hg_ae : ∀ a, 0 ≤ a → a ≤ 1 →
      (∫ s in a..1, (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s)) =
        ∫ s in a..1, g s := by
    intro a ha0 ha1
    refine intervalIntegral.integral_congr_ae ?_
    have hsing : ∀ᵐ s : ℝ ∂volume, s ≠ (1 : ℝ) := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (1 : ℝ)
    filter_upwards [hsing] with s hne hs
    rw [uIoc_of_le ha1] at hs
    exact rpow_neg_three_quarters_sub_eq (lt_of_le_of_lt ha0 hs.1) hne
  have hg_int : IntervalIntegrable g volume (0 : ℝ) 1 := by
    have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ))) volume (0 : ℝ) 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 + Real.sqrt s)⁻¹) (uIcc (0 : ℝ) 1) := by
      refine (continuousOn_const.add Real.continuous_sqrt.continuousOn).inv₀ fun s _ ↦ ?_
      dsimp; linarith [Real.sqrt_nonneg s]
    simpa [g, div_eq_mul_inv] using hrpow.mul_continuousOn hcont
  have hg_eval : ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∫ s in ε..1, g s = 4 * (Real.pi / 4 - Real.arctan (ε ^ (1 / 4 : ℝ))) := by
    intro ε hε
    set a := ε ^ (1 / 4 : ℝ) with ha_def
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hε.1 _
    have ha_lt : a < 1 := by
      calc a = ε ^ (1 / 4 : ℝ) := rfl
        _ < 1 ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow hε.1.le hε.2 (by norm_num)
        _ = 1 := Real.one_rpow _
    have ha4 : a ^ 4 = ε := by
      rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hε.1.le]
      norm_num
    have hc_g : ContinuousOn g ((fun u : ℝ ↦ u ^ 4) '' uIcc a 1) := by
      intro s hs
      rcases hs with ⟨u, hu, rfl⟩
      rw [uIcc_of_le ha_lt.le] at hu
      have hu4 : 0 < u ^ 4 := pow_pos (lt_of_lt_of_le ha_pos hu.1) 4
      have h1 : ContinuousAt (fun r : ℝ ↦ r ^ (-(3 / 4 : ℝ))) (u ^ 4) :=
        Real.continuousAt_rpow_const _ _ (Or.inl hu4.ne')
      have h2 : ContinuousAt (fun r : ℝ ↦ 1 + Real.sqrt r) (u ^ 4) := by fun_prop
      exact (h1.div h2 (by linarith [Real.sqrt_nonneg (u ^ 4)])).continuousWithinAt
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (a := a) (b := 1) (f := fun u : ℝ ↦ u ^ 4) (f' := fun u : ℝ ↦ 4 * u ^ 3) (g := g)
      (fun u _ ↦ (hasDerivAt_pow 4 u).congr_deriv (by norm_num))
      (by fun_prop : Continuous fun u : ℝ ↦ 4 * u ^ 3).continuousOn hc_g
    rw [ha4, one_pow] at hsub
    rw [← hsub]
    have hrew : (∫ u in a..1, (g ∘ fun u : ℝ ↦ u ^ 4) u * (4 * u ^ 3)) =
        ∫ u in a..1, 4 / (1 + u ^ 2) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ha_lt.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
      simp only [Function.comp_apply, g]
      have hr : (u ^ 4) ^ (-(3 / 4 : ℝ)) = (u ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu_pos.le]
        norm_num
      have hsq : Real.sqrt (u ^ 4) = u ^ 2 := by
        rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg u)]
      rw [hr, hsq]
      have hden : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp [pow_ne_zero 3 hu_pos.ne', hden]
    rw [hrew]
    have hd : ∀ u ∈ uIcc a 1,
        HasDerivAt (fun r : ℝ ↦ 4 * Real.arctan r) (4 / (1 + u ^ 2)) u :=
      fun u _ ↦ ((Real.hasDerivAt_arctan u).const_mul 4).congr_deriv (by ring)
    have hc4 : ContinuousOn (fun u : ℝ ↦ 4 / (1 + u ^ 2)) (uIcc a 1) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2))
        (fun u _ ↦ by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc4.intervalIntegrable, Real.arctan_one]
    ring
  have hion : IntegrableOn g (uIcc (0 : ℝ) 1) volume := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg_int
    rw [uIcc_of_le zero_le_one]
    exact h1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ s in ε..1, g s) (Icc (0 : ℝ) 1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left hion
    rwa [uIcc_of_le zero_le_one] at this
  have hflt : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact ⟨hε.1.le, hε.2.le⟩)
  have hlim1 : Tendsto (fun ε : ℝ ↦ ∫ s in ε..1, g s)
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..1, g s)) :=
    (hcont.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).mono_left hflt
  have hlim2 : Tendsto (fun ε : ℝ ↦ 4 * (Real.pi / 4 - Real.arctan (ε ^ (1 / 4 : ℝ))))
      (𝓝[>] 0) (𝓝 Real.pi) := by
    have hc : Continuous (fun ε : ℝ ↦ 4 * (Real.pi / 4 - Real.arctan (ε ^ (1 / 4 : ℝ)))) :=
      continuous_const.mul (continuous_const.sub
        (Real.continuous_arctan.comp (Real.continuous_rpow_const (by norm_num))))
    have h0 : 4 * (Real.pi / 4 - Real.arctan ((0 : ℝ) ^ (1 / 4 : ℝ))) = Real.pi := by
      rw [Real.zero_rpow (by norm_num), Real.arctan_zero]; ring
    have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hev : (fun ε : ℝ ↦ ∫ s in ε..1, g s) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ 4 * (Real.pi / 4 - Real.arctan (ε ^ (1 / 4 : ℝ)))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact hg_eval ε hε
  rw [hg_ae 0 le_rfl zero_le_one]
  exact tendsto_nhds_unique (hlim1.congr' hev) hlim2

/-- Left endpoint fractional barrier `(t - s_L) ^ (-1/4)`. -/
def fracBarrierL (s_L t : ℝ) : ℝ := (t - s_L) ^ (-(1 / 4 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.fracBarrierL`. -/
theorem fracBarrierL_def (s_L t : ℝ) : fracBarrierL s_L t = (t - s_L) ^ (-(1 / 4 : ℝ)) := (rfl)

/-- Derivative of `fracBarrierL s_L` on `(s_L, ∞)`. -/
def fracBarrierLDeriv (s_L t : ℝ) : ℝ := -(1 / 4 : ℝ) * (t - s_L) ^ (-(5 / 4 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.fracBarrierLDeriv`. -/
theorem fracBarrierLDeriv_def (s_L t : ℝ) :
    fracBarrierLDeriv s_L t = -(1 / 4 : ℝ) * (t - s_L) ^ (-(5 / 4 : ℝ)) := (rfl)

/-- Right endpoint fractional barrier `(s_R - t) ^ (-1/4)`. -/
def fracBarrierR (s_R t : ℝ) : ℝ := (s_R - t) ^ (-(1 / 4 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.fracBarrierR`. -/
theorem fracBarrierR_def (s_R t : ℝ) : fracBarrierR s_R t = (s_R - t) ^ (-(1 / 4 : ℝ)) := (rfl)

/-- Derivative of `fracBarrierR s_R` on `(-∞, s_R)`. -/
def fracBarrierRDeriv (s_R t : ℝ) : ℝ := (1 / 4 : ℝ) * (s_R - t) ^ (-(5 / 4 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.fracBarrierRDeriv`. -/
theorem fracBarrierRDeriv_def (s_R t : ℝ) :
    fracBarrierRDeriv s_R t = (1 / 4 : ℝ) * (s_R - t) ^ (-(5 / 4 : ℝ)) := (rfl)

@[simp] theorem fracBarrierL_self (s_L : ℝ) : fracBarrierL s_L s_L = 0 := by
  simp [fracBarrierL_def]

@[simp] theorem fracBarrierLDeriv_self (s_L : ℝ) : fracBarrierLDeriv s_L s_L = 0 := by
  simp [fracBarrierLDeriv_def]

@[simp] theorem fracBarrierR_self (s_R : ℝ) : fracBarrierR s_R s_R = 0 := by
  simp [fracBarrierR_def]

@[simp] theorem fracBarrierRDeriv_self (s_R : ℝ) : fracBarrierRDeriv s_R s_R = 0 := by
  simp [fracBarrierRDeriv_def]

/-- `fracBarrierL s_L` is positive on `(s_L, ∞)`. -/
theorem fracBarrierL_pos {s_L t : ℝ} (ht : s_L < t) : 0 < fracBarrierL s_L t :=
  Real.rpow_pos_of_pos (sub_pos.mpr ht) _

/-- `fracBarrierR s_R` is positive on `(-∞, s_R)`. -/
theorem fracBarrierR_pos {s_R t : ℝ} (ht : t < s_R) : 0 < fracBarrierR s_R t :=
  Real.rpow_pos_of_pos (sub_pos.mpr ht) _

/-- Reflection relation between `fracBarrierR` and `fracBarrierL`. -/
theorem fracBarrierR_eq_fracBarrierL_neg (s_R t : ℝ) :
    fracBarrierR s_R t = fracBarrierL (-s_R) (-t) := by
  rw [fracBarrierR_def, fracBarrierL_def]
  congr 1; ring

/-- First derivative of `fracBarrierL s_L` on `(s_L, ∞)`. -/
theorem hasDerivAt_fracBarrierL {s_L t : ℝ} (ht : s_L < t) :
    HasDerivAt (fracBarrierL s_L) (fracBarrierLDeriv s_L t) t := by
  have heq : fracBarrierL s_L = fun r ↦ (r - s_L) ^ (-(1 / 4 : ℝ)) :=
    funext (fracBarrierL_def s_L)
  rw [heq, fracBarrierLDeriv_def]
  have hlin : HasDerivAt (fun r : ℝ ↦ r - s_L) 1 t := (hasDerivAt_id t).sub_const s_L
  have hr := (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl (sub_pos.mpr ht).ne')).comp
    t hlin
  refine hr.congr_deriv ?_
  norm_num

/-- Second derivative of `fracBarrierL s_L` on `(s_L, ∞)`. -/
theorem hasDerivAt_fracBarrierLDeriv {s_L t : ℝ} (ht : s_L < t) :
    HasDerivAt (fracBarrierLDeriv s_L) ((5 / 16 : ℝ) * (t - s_L) ^ (-(9 / 4 : ℝ))) t := by
  have heq : fracBarrierLDeriv s_L = fun r ↦ -(1 / 4 : ℝ) * (r - s_L) ^ (-(5 / 4 : ℝ)) :=
    funext (fracBarrierLDeriv_def s_L)
  rw [heq]
  have hlin : HasDerivAt (fun r : ℝ ↦ r - s_L) 1 t := (hasDerivAt_id t).sub_const s_L
  have hr := (Real.hasDerivAt_rpow_const (p := -(5 / 4 : ℝ)) (Or.inl (sub_pos.mpr ht).ne')).comp
    t hlin
  refine (hr.const_mul (-(1 / 4 : ℝ))).congr_deriv ?_
  norm_num; ring

/-- First derivative of `fracBarrierR s_R` on `(-∞, s_R)`. -/
theorem hasDerivAt_fracBarrierR {s_R t : ℝ} (ht : t < s_R) :
    HasDerivAt (fracBarrierR s_R) (fracBarrierRDeriv s_R t) t := by
  have heq : fracBarrierR s_R = fun r ↦ (s_R - r) ^ (-(1 / 4 : ℝ)) :=
    funext (fracBarrierR_def s_R)
  rw [heq, fracBarrierRDeriv_def]
  have hlin : HasDerivAt (fun r : ℝ ↦ s_R - r) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub s_R
  have hr := (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl (sub_pos.mpr ht).ne')).comp
    t hlin
  refine hr.congr_deriv ?_
  norm_num

/-- Second derivative of `fracBarrierR s_R` on `(-∞, s_R)`. -/
theorem hasDerivAt_fracBarrierRDeriv {s_R t : ℝ} (ht : t < s_R) :
    HasDerivAt (fracBarrierRDeriv s_R) ((5 / 16 : ℝ) * (s_R - t) ^ (-(9 / 4 : ℝ))) t := by
  have heq : fracBarrierRDeriv s_R = fun r ↦ (1 / 4 : ℝ) * (s_R - r) ^ (-(5 / 4 : ℝ)) :=
    funext (fracBarrierRDeriv_def s_R)
  rw [heq]
  have hlin : HasDerivAt (fun r : ℝ ↦ s_R - r) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub s_R
  have hr := (Real.hasDerivAt_rpow_const (p := -(5 / 4 : ℝ)) (Or.inl (sub_pos.mpr ht).ne')).comp
    t hlin
  refine (hr.const_mul (1 / 4 : ℝ)).congr_deriv ?_
  norm_num; ring

private lemma intervalIntegrable_fracBarrierL (s_L a : ℝ) :
    IntervalIntegrable (fracBarrierL s_L) volume s_L a := by
  have heq : fracBarrierL s_L = fun t ↦ (t - s_L) ^ (-(1 / 4 : ℝ)) :=
    funext (fracBarrierL_def s_L)
  rw [heq]
  have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) volume 0 (a - s_L) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa [sub_self] using hr.comp_sub_right s_L

private lemma intervalIntegrable_fracBarrierR (s_R b : ℝ) :
    IntervalIntegrable (fracBarrierR s_R) volume b s_R := by
  have heq : fracBarrierR s_R = fun t ↦ (s_R - t) ^ (-(1 / 4 : ℝ)) :=
    funext (fracBarrierR_def s_R)
  rw [heq]
  have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) volume (s_R - b) 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa [sub_sub_cancel] using hr.comp_sub_left s_R

private lemma regHilbert_rpow_unit {M : ℝ} (hM : 1 < M) :
    regHilbert 0 M (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) 1 =
      -Real.pi + ∫ s in (0 : ℝ)..(1 / M), s ^ (-(3 / 4 : ℝ)) / (1 - s) := by
  have hM_pos : 0 < M := lt_trans zero_lt_one hM
  have hinv_pos : 0 < 1 / M := div_pos zero_lt_one hM_pos
  have hinv_lt : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
  let h : ℝ → ℝ := fun u ↦
    1 / (u ^ (1 / 4 : ℝ) * (1 + u ^ (1 / 4 : ℝ) + u ^ (1 / 2 : ℝ) + u ^ (3 / 4 : ℝ)))
  have hh_eq : ∀ {u : ℝ}, 0 < u → u ≠ 1 → (u ^ (-(1 / 4 : ℝ)) - 1) / (1 - u) = h u := by
    intro u hu hne
    set p := u ^ (1 / 4 : ℝ) with hp_def
    have hp_pos : 0 < p := Real.rpow_pos_of_pos hu _
    have hp2 : u ^ (1 / 2 : ℝ) = p ^ 2 := by
      rw [hp_def, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
    have hp3 : u ^ (3 / 4 : ℝ) = p ^ 3 := by
      rw [hp_def, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
    have hp4 : p ^ 4 = u := by
      rw [hp_def, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
    have hpinv : u ^ (-(1 / 4 : ℝ)) = p⁻¹ := by
      rw [hp_def, Real.rpow_neg hu.le]
    have hp_ne : 1 - p ≠ 0 := by
      intro h0; have hp1 : p = 1 := by linarith
      have : u = 1 := by rw [← hp4, hp1]; norm_num
      exact hne this
    have hsum_pos : 0 < 1 + p + p ^ 2 + p ^ 3 := by positivity
    dsimp only [h]
    rw [hp2, hp3, hpinv, ← hp_def, show u = p ^ 4 from hp4.symm]
    rw [show 1 - p ^ 4 = (1 - p) * (1 + p + p ^ 2 + p ^ 3) by ring]
    field_simp [hp_pos.ne', hp_ne, hsum_pos.ne']
  have hh_int_01 : IntervalIntegrable h volume (0 : ℝ) 1 := by
    have hrpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 4 : ℝ))) volume (0 : ℝ) 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcont : ContinuousOn (fun u : ℝ ↦
        (1 + u ^ (1 / 4 : ℝ) + u ^ (1 / 2 : ℝ) + u ^ (3 / 4 : ℝ))⁻¹)
        (uIcc (0 : ℝ) 1) := by
      have hc : Continuous fun u : ℝ ↦
          1 + u ^ (1 / 4 : ℝ) + u ^ (1 / 2 : ℝ) + u ^ (3 / 4 : ℝ) :=
        ((continuous_const.add (Real.continuous_rpow_const (by norm_num))).add
          (Real.continuous_rpow_const (by norm_num))).add (Real.continuous_rpow_const (by norm_num))
      refine hc.continuousOn.inv₀ fun u hu ↦ ?_
      rw [uIcc_of_le zero_le_one] at hu
      have h1 : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg hu.1 _
      have h2 : 0 ≤ u ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu.1 _
      have h3 : 0 ≤ u ^ (3 / 4 : ℝ) := Real.rpow_nonneg hu.1 _
      linarith
    have hmul := hrpow.mul_continuousOn hcont
    rw [intervalIntegrable_iff] at hmul ⊢
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le zero_le_one] at hu
    simp only [h, one_div, mul_inv]
    rw [Real.rpow_neg hu.1.le, mul_comm]
  have hh_cont_pos : ∀ c d, 0 < c → c ≤ d → ContinuousOn h (Icc c d) := by
    intro c d hc _
    have hden : ContinuousOn (fun u : ℝ ↦
        u ^ (1 / 4 : ℝ) * (1 + u ^ (1 / 4 : ℝ) + u ^ (1 / 2 : ℝ) + u ^ (3 / 4 : ℝ)))
        (Icc c d) :=
      ((Real.continuous_rpow_const (by norm_num)).mul
        (((continuous_const.add (Real.continuous_rpow_const (by norm_num))).add
          (Real.continuous_rpow_const (by norm_num))).add
          (Real.continuous_rpow_const (by norm_num)))).continuousOn
    refine continuousOn_const.div hden fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_lt_of_le hc hu.1
    have hp1 := Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ)
    have h1 := Real.rpow_nonneg hu_pos.le (1 / 4 : ℝ)
    have h2 := Real.rpow_nonneg hu_pos.le (1 / 2 : ℝ)
    have h3 := Real.rpow_nonneg hu_pos.le (3 / 4 : ℝ)
    positivity
  have hsplit : (∫ u in (0 : ℝ)..M, (u ^ (-(1 / 4 : ℝ)) - 1) / (1 - u)) =
      (∫ u in (0 : ℝ)..(1 / M), h u) + (∫ u in (1 / M)..1, h u) + (∫ u in 1..M, h u) := by
    have heq_M : (∫ u in (0 : ℝ)..M, (u ^ (-(1 / 4 : ℝ)) - 1) / (1 - u)) =
        ∫ u in (0 : ℝ)..M, h u := by
      refine intervalIntegral.integral_congr_ae ?_
      have hsing : ∀ᵐ u : ℝ ∂volume, u ≠ (1 : ℝ) := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton (1 : ℝ)
      filter_upwards [hsing] with u hne hu
      rw [uIoc_of_le hM_pos.le] at hu
      exact hh_eq hu.1 hne
    have hi_0m : IntervalIntegrable h volume (0 : ℝ) (1 / M) :=
      hh_int_01.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hinv_pos.le, hinv_lt.le⟩))
    have hi_m1 : IntervalIntegrable h volume (1 / M) 1 :=
      (hh_cont_pos (1 / M) 1 hinv_pos hinv_lt.le).intervalIntegrable_of_Icc hinv_lt.le
    have hi_1M : IntervalIntegrable h volume 1 M :=
      (hh_cont_pos 1 M zero_lt_one hM.le).intervalIntegrable_of_Icc hM.le
    rw [heq_M, intervalIntegral.integral_add_adjacent_intervals hi_0m hi_m1,
      intervalIntegral.integral_add_adjacent_intervals (hi_0m.trans hi_m1) hi_1M]
  have hinv_sub : (∫ u in (1 : ℝ)..M, h u) = ∫ s in (1 / M)..1, h s⁻¹ / s ^ 2 := by
    have hc_img : ContinuousOn h ((fun s : ℝ ↦ s⁻¹) '' uIcc (1 / M) 1) := by
      refine (hh_cont_pos 1 M zero_lt_one hM.le).mono ?_
      rintro u ⟨s, hs, rfl⟩
      rw [uIcc_of_le hinv_lt.le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hinv_pos hs.1
      refine ⟨(one_le_inv₀ hs_pos).mpr hs.2, ?_⟩
      calc s⁻¹ ≤ (1 / M)⁻¹ := inv_anti₀ hinv_pos hs.1
        _ = M := by simp
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (a := 1 / M) (b := 1) (f := fun s : ℝ ↦ s⁻¹)
      (f' := fun s : ℝ ↦ -s⁻¹ ^ 2) (g := h)
      (fun s hs ↦ by
        rw [uIcc_of_le hinv_lt.le] at hs
        have hpos : 0 < s := lt_of_lt_of_le hinv_pos hs.1
        simpa using hasDerivAt_inv hpos.ne')
      (by
        rw [uIcc_of_le hinv_lt.le]
        exact ((continuousOn_id.inv₀ fun s (hs : s ∈ Icc (1 / M) 1) ↦
          (lt_of_lt_of_le hinv_pos hs.1).ne').pow 2).neg)
      hc_img
    rw [inv_one, one_div, inv_inv, intervalIntegral.integral_symm 1 M] at hsub
    have hneg := congrArg Neg.neg hsub
    rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
    rw [← hneg, one_div]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Function.comp_apply, div_eq_mul_inv, inv_pow]; ring
  have hsum_mid : (∫ s in (1 / M)..1, h s) + (∫ s in (1 / M)..1, h s⁻¹ / s ^ 2) =
      Real.log M -
        ∫ s in (1 / M)..1, (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s) := by
    have hi_h : IntervalIntegrable h volume (1 / M) 1 :=
      (hh_cont_pos (1 / M) 1 hinv_pos hinv_lt.le).intervalIntegrable_of_Icc hinv_lt.le
    have hi_hinv : IntervalIntegrable (fun s : ℝ ↦ h s⁻¹ / s ^ 2) volume (1 / M) 1 := by
      have hc1 : ContinuousOn (fun s : ℝ ↦ h s⁻¹) (Icc (1 / M) 1) :=
        (hh_cont_pos 1 M zero_lt_one hM.le).comp
          (continuousOn_id.inv₀ fun s (hs : s ∈ Icc (1 / M) 1) ↦
            (lt_of_lt_of_le hinv_pos hs.1).ne')
          fun s hs ↦ ⟨(one_le_inv₀ (lt_of_lt_of_le hinv_pos hs.1)).mpr hs.2, by
            calc s⁻¹ ≤ (1 / M)⁻¹ := inv_anti₀ hinv_pos hs.1
              _ = M := by simp⟩
      exact (hc1.div (continuousOn_id.pow 2) fun s (hs : s ∈ Icc (1 / M) 1) ↦
        pow_ne_zero 2 (lt_of_lt_of_le hinv_pos hs.1).ne').intervalIntegrable_of_Icc hinv_lt.le
    rw [← intervalIntegral.integral_add hi_h hi_hinv]
    let g_atan : ℝ → ℝ := fun s ↦ s ^ (-(3 / 4 : ℝ)) / (1 + Real.sqrt s)
    have hcongr : (∫ s in (1 / M)..1, (h s + h s⁻¹ / s ^ 2)) =
        ∫ s in (1 / M)..1, (s⁻¹ - g_atan s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hsing : ∀ᵐ s : ℝ ∂volume, s ≠ (1 : ℝ) := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton (1 : ℝ)
      filter_upwards [hsing] with s hne hs
      rw [uIoc_of_le hinv_lt.le] at hs
      have hs_pos : 0 < s := lt_trans hinv_pos hs.1
      have hsinv_ne : s⁻¹ ≠ 1 := by intro h1; exact hne (inv_eq_one.mp h1)
      dsimp only [g_atan]
      rw [← hh_eq hs_pos hne, ← hh_eq (inv_pos.mpr hs_pos) hsinv_ne,
        ← rpow_neg_three_quarters_sub_eq hs_pos hne]
      rw [Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le, neg_neg]
      have hsr : s ^ (-(3 / 4 : ℝ)) = s ^ (1 / 4 : ℝ) * s⁻¹ := by
        rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]; norm_num
      have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr hne.symm
      have h1msi : 1 - s⁻¹ ≠ 0 := sub_ne_zero.mpr hsinv_ne.symm
      rw [hsr]
      field_simp [hs_pos.ne', h1ms, h1msi]; ring
    have hi_inv : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume (1 / M) 1 :=
      (continuousOn_id.inv₀ fun s (hs : s ∈ Icc (1 / M) 1) ↦
        (lt_of_lt_of_le hinv_pos hs.1).ne').intervalIntegrable_of_Icc hinv_lt.le
    have hi_g : IntervalIntegrable g_atan volume (1 / M) 1 := by
      have hc1 : ContinuousOn (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ))) (Icc (1 / M) 1) :=
        fun s hs ↦ (Real.continuousAt_rpow_const _ _
          (Or.inl (lt_of_lt_of_le hinv_pos hs.1).ne')).continuousWithinAt
      exact (hc1.div (continuousOn_const.add Real.continuous_sqrt.continuousOn) fun s _ ↦ by
        dsimp; linarith [Real.sqrt_nonneg s]).intervalIntegrable_of_Icc hinv_lt.le
    have hg_eq_mid : (∫ s in (1 / M)..1, g_atan s) =
        ∫ s in (1 / M)..1, (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hsing : ∀ᵐ s : ℝ ∂volume, s ≠ (1 : ℝ) := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton (1 : ℝ)
      filter_upwards [hsing] with s hne hs
      rw [uIoc_of_le hinv_lt.le] at hs
      exact (rpow_neg_three_quarters_sub_eq (lt_trans hinv_pos hs.1) hne).symm
    rw [hcongr, intervalIntegral.integral_sub hi_inv hi_g, hg_eq_mid,
      integral_inv_of_pos hinv_pos zero_lt_one]
    simp [div_inv_eq_mul]
  have hatan_split :
      (∫ s in (1 / M)..1, (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s)) =
      Real.pi - ∫ s in (0 : ℝ)..(1 / M),
        (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s) := by
    have hi_full : IntervalIntegrable
        (fun s : ℝ ↦ (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s))
        volume (0 : ℝ) 1 := by
      have hraw : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ)) / (1 + Real.sqrt s))
          volume (0 : ℝ) 1 := by
        have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ))) volume (0 : ℝ) 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hcont : ContinuousOn (fun s : ℝ ↦ (1 + Real.sqrt s)⁻¹) (uIcc (0 : ℝ) 1) :=
          (continuousOn_const.add Real.continuous_sqrt.continuousOn).inv₀ fun s _ ↦ by
            dsimp; linarith [Real.sqrt_nonneg s]
        simpa [div_eq_mul_inv] using hrpow.mul_continuousOn hcont
      rw [intervalIntegrable_iff] at hraw ⊢
      refine hraw.congr ?_
      have hsing : ∀ᵐ s : ℝ ∂volume, s ≠ (1 : ℝ) := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton (1 : ℝ)
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hsing] with s hs hne
      rw [uIoc_of_le zero_le_one] at hs
      exact (rpow_neg_three_quarters_sub_eq hs.1 hne).symm
    have hi1 := hi_full.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le zero_le_one]; exact ⟨hinv_pos.le, hinv_lt.le⟩))
    have hi2 := hi_full.mono_set (uIcc_subset_uIcc_right
      (by rw [uIcc_of_le zero_le_one]; exact ⟨hinv_pos.le, hinv_lt.le⟩))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [integral_rpow_neg_three_quarters_sub_neg_quarter] at hadj
    linarith
  have hlog_eq : Real.log M + Real.log ((1 - 0) / (M - 1)) =
      ∫ s in (0 : ℝ)..(1 / M), 1 / (1 - s) := by
    rw [integral_one_div_sub_left hinv_pos.le hinv_lt]
    rw [show (1 - 0 : ℝ) = 1 by ring, Real.log_div one_ne_zero (by linarith), Real.log_one,
      zero_sub, show Real.log M + -Real.log (M - 1) = Real.log M - Real.log (M - 1) by ring,
      ← Real.log_div hM_pos.ne' (by linarith)]
    congr 1; field_simp [hM_pos.ne', show M - 1 ≠ 0 by linarith]
  have hcomb_0m : (∫ s in (0 : ℝ)..(1 / M), h s) +
      (∫ s in (0 : ℝ)..(1 / M), (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s)) +
      (∫ s in (0 : ℝ)..(1 / M), 1 / (1 - s)) =
      ∫ s in (0 : ℝ)..(1 / M), s ^ (-(3 / 4 : ℝ)) / (1 - s) := by
    have hi1 : IntervalIntegrable h volume (0 : ℝ) (1 / M) :=
      hh_int_01.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hinv_pos.le, hinv_lt.le⟩))
    have hi2 : IntervalIntegrable
        (fun s : ℝ ↦ (s ^ (-(3 / 4 : ℝ)) - s ^ (-(1 / 4 : ℝ))) / (1 - s))
        volume (0 : ℝ) (1 / M) := by
      have hr1 :
          IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ))) volume (0 : ℝ) (1 / M) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hr2 :
          IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 4 : ℝ))) volume (0 : ℝ) (1 / M) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hcinv : ContinuousOn (fun s : ℝ ↦ (1 - s)⁻¹) (uIcc (0 : ℝ) (1 / M)) := by
        rw [uIcc_of_le hinv_pos.le]
        exact (continuousOn_const.sub continuousOn_id).inv₀ fun s hs ↦ by dsimp; linarith [hs.2]
      simpa [div_eq_mul_inv] using (hr1.sub hr2).mul_continuousOn hcinv
    have hi3 : IntervalIntegrable (fun s : ℝ ↦ 1 / (1 - s)) volume (0 : ℝ) (1 / M) :=
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun s hs ↦ by dsimp; linarith [hs.2])).intervalIntegrable_of_Icc hinv_pos.le
    rw [← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) hi3]
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le hinv_pos.le] at hs
    have hne : s ≠ 1 := by linarith [hs.2]
    rw [← hh_eq hs.1 hne]
    ring
  rw [regHilbert_def, Real.one_rpow, one_mul, hsplit, hinv_sub]
  linarith [hsum_mid, hatan_split, hlog_eq, hcomb_0m]

/-- Exact regularized Hilbert transform of the left fractional barrier `fracBarrierL s_L`:
`regHilbert s_L s_R (fracBarrierL s_L) x = (x - s_L)^(-1/4) * (-π + ∫_0^u s^(-3/4)/(1-s))`
where `u = (x - s_L) / (s_R - s_L)`. -/
theorem regHilbert_fracBarrierL {s_L s_R x : ℝ} (hL : s_L < x) (hR : x < s_R) :
    regHilbert s_L s_R (fracBarrierL s_L) x =
      (x - s_L) ^ (-(1 / 4 : ℝ)) *
        (-Real.pi + ∫ s in (0 : ℝ)..((x - s_L) / (s_R - s_L)),
          s ^ (-(3 / 4 : ℝ)) / (1 - s)) := by
  set h := x - s_L with hh_def
  have hh_pos : 0 < h := sub_pos.mpr hL
  set M := (s_R - s_L) / h with hM_def
  have hM : 1 < M := (one_lt_div hh_pos).mpr (by linarith)
  have haff := regHilbert_affine (m := s_L) (r := h) (a := 0) (b := M) (ξ := 1)
    hh_pos.ne' (fracBarrierL s_L)
  have he1 : s_L + h * 0 = s_L := by ring
  have he2 : s_L + h * M = s_R := by rw [hM_def, hh_def]; field_simp [hh_pos.ne']; ring
  have he3 : s_L + h * 1 = x := by rw [hh_def]; ring
  rw [he1, he2, he3] at haff
  rw [haff, regHilbert_def]
  have hcongr : (∫ u in (0 : ℝ)..M,
      (fracBarrierL s_L (s_L + h * u) - fracBarrierL s_L (s_L + h * 1)) / (1 - u)) =
      h ^ (-(1 / 4 : ℝ)) *
        ∫ u in (0 : ℝ)..M, (u ^ (-(1 / 4 : ℝ)) - 1 ^ (-(1 / 4 : ℝ))) / (1 - u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (lt_trans zero_lt_one hM).le] at hu
    rw [fracBarrierL_def, fracBarrierL_def, add_sub_cancel_left, add_sub_cancel_left, mul_one,
      Real.mul_rpow hh_pos.le hu.1, Real.one_rpow]
    ring
  have hval1 :
      fracBarrierL s_L (s_L + h * 1) = h ^ (-(1 / 4 : ℝ)) * (1 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [fracBarrierL_def, add_sub_cancel_left, mul_one, Real.one_rpow, mul_one]
  rw [hcongr, hval1, mul_assoc, ← mul_add, ← regHilbert_def, regHilbert_rpow_unit hM]
  have hinvM : 1 / M = (x - s_L) / (s_R - s_L) := by
    rw [hM_def, hh_def]; field_simp [hh_pos.ne', show s_R - s_L ≠ 0 by linarith]
  rw [hinvM]

/-- Exact derivative of `regHilbert s_L s_R (fracBarrierL s_L)` at `x ∈ (s_L, s_R)`. -/
theorem hasDerivAt_regHilbert_fracBarrierL {s_L s_R x : ℝ} (hL : s_L < x) (hR : x < s_R) :
    HasDerivAt (regHilbert s_L s_R (fracBarrierL s_L))
      ((Real.pi / 4) * (x - s_L) ^ (-(5 / 4 : ℝ)) +
        (1 / 4) * (x - s_L) ^ (-(5 / 4 : ℝ)) *
          ((4 * ((x - s_L) / (s_R - s_L)) ^ (1 / 4 : ℝ)) / (1 - (x - s_L) / (s_R - s_L)) -
            ∫ s in (0 : ℝ)..((x - s_L) / (s_R - s_L)), s ^ (-(3 / 4 : ℝ)) / (1 - s))) x := by
  set L := s_R - s_L with hL_def
  have hL_pos : 0 < L := by linarith
  set u₀ := (x - s_L) / L with hu₀_def
  have hu₀_pos : 0 < u₀ := div_pos (by linarith) hL_pos
  have hu₀_lt : u₀ < 1 := (div_lt_one hL_pos).mpr (by linarith)
  set c := u₀ / 2 with hc_def
  have hc_pos : 0 < c := by linarith
  let f : ℝ → ℝ := fun s ↦ s ^ (-(3 / 4 : ℝ)) / (1 - s)
  have hf_int_0 :
      ∀ v ∈ Ioo (0 : ℝ) 1, IntervalIntegrable f volume (0 : ℝ) v := fun v hv ↦ by
    have hr : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ))) volume (0 : ℝ) v :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcinv : ContinuousOn (fun s : ℝ ↦ (1 - s)⁻¹) (uIcc (0 : ℝ) v) := by
      rw [uIcc_of_le hv.1.le]
      exact (continuousOn_const.sub continuousOn_id).inv₀ fun s hs ↦ by
        dsimp; linarith [hs.2, hv.2]
    simpa [f, div_eq_mul_inv] using hr.mul_continuousOn hcinv
  have hf_cont_at : ContinuousAt f u₀ :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hu₀_pos.ne')).div
      (continuousAt_const.sub continuousAt_id) (by linarith)
  have hf_meas : StronglyMeasurableAtFilter f (𝓝 u₀) volume := by
    have hm : Measurable f :=
      (measurable_id.pow_const (-(3 / 4 : ℝ))).div (measurable_const.sub measurable_id)
    exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  have hd_int : HasDerivAt (fun v : ℝ ↦ ∫ s in (0 : ℝ)..v, f s) (f u₀) u₀ := by
    have hev : (fun v : ℝ ↦ ∫ s in (0 : ℝ)..v, f s) =ᶠ[𝓝 u₀]
        fun v ↦ (∫ s in (0 : ℝ)..c, f s) + (∫ s in c..v, f s) := by
      filter_upwards [Ioo_mem_nhds (by linarith : c < u₀) hu₀_lt] with v hv
      have h1 := hf_int_0 c ⟨hc_pos, by linarith⟩
      have h2 := (hf_int_0 v ⟨by linarith [hv.1], hv.2⟩).mono_set
        (uIcc_subset_uIcc_right (by
          rw [uIcc_of_le (by linarith [hv.1] : (0 : ℝ) ≤ v)]
          exact ⟨hc_pos.le, hv.1.le⟩))
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hd_right : HasDerivAt (fun v : ℝ ↦ ∫ s in c..v, f s) (f u₀) u₀ :=
      intervalIntegral.integral_hasDerivAt_right
        ((hf_int_0 u₀ ⟨hu₀_pos, hu₀_lt⟩).mono_set (uIcc_subset_uIcc_right
          (by rw [uIcc_of_le hu₀_pos.le]; exact ⟨hc_pos.le, by linarith⟩)))
        hf_meas hf_cont_at
    exact (hd_right.const_add _).congr_of_eventuallyEq hev
  have hu_lin : HasDerivAt (fun r : ℝ ↦ (r - s_L) / L) (1 / L) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const s_L).div_const L
  have hd_G := ((hd_int.comp x hu_lin).const_add (-Real.pi))
  have hd_pow : HasDerivAt (fun r : ℝ ↦ (r - s_L) ^ (-(1 / 4 : ℝ)))
      (-(1 / 4 : ℝ) * (x - s_L) ^ (-(5 / 4 : ℝ))) x := hasDerivAt_fracBarrierL hL
  have hprod := hd_pow.mul hd_G
  have hev_all : regHilbert s_L s_R (fracBarrierL s_L) =ᶠ[𝓝 x]
      fun r ↦ (r - s_L) ^ (-(1 / 4 : ℝ)) *
        (-Real.pi + ∫ s in (0 : ℝ)..((r - s_L) / L), f s) := by
    filter_upwards [Ioo_mem_nhds hL hR] with r hr
    exact regHilbert_fracBarrierL hr.1 hr.2
  refine (hprod.congr_of_eventuallyEq hev_all).congr_deriv ?_
  have hterm : (x - s_L) ^ (-(1 / 4 : ℝ)) * (f u₀ * (1 / L)) =
      (1 / 4) * (x - s_L) ^ (-(5 / 4 : ℝ)) * (4 * u₀ ^ (1 / 4 : ℝ) / (1 - u₀)) := by
    have hxm : 0 < x - s_L := sub_pos.mpr hL
    dsimp only [f]
    have h1 : (x - s_L) ^ (-(1 / 4 : ℝ)) * u₀ ^ (-(3 / 4 : ℝ)) =
        (x - s_L) ^ (-1 : ℝ) * L ^ (3 / 4 : ℝ) := by
      rw [hu₀_def, Real.div_rpow hxm.le hL_pos.le, ← mul_div_assoc, ← Real.rpow_add hxm]
      rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]; norm_num
    have h2 : (x - s_L) ^ (-(5 / 4 : ℝ)) * u₀ ^ (1 / 4 : ℝ) =
        (x - s_L) ^ (-1 : ℝ) * L ^ (-(1 / 4 : ℝ)) := by
      rw [hu₀_def, Real.div_rpow hxm.le hL_pos.le, ← mul_div_assoc, ← Real.rpow_add hxm]
      rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]; norm_num
    have hLmul : L ^ (3 / 4 : ℝ) * L⁻¹ = L ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one L, ← Real.rpow_add hL_pos]; norm_num
    calc (x - s_L) ^ (-(1 / 4 : ℝ)) * (u₀ ^ (-(3 / 4 : ℝ)) / (1 - u₀) * (1 / L))
        = ((x - s_L) ^ (-(1 / 4 : ℝ)) * u₀ ^ (-(3 / 4 : ℝ))) * L⁻¹ / (1 - u₀) := by ring
      _ = (x - s_L) ^ (-1 : ℝ) * (L ^ (3 / 4 : ℝ) * L⁻¹) / (1 - u₀) := by rw [h1]; ring
      _ = (x - s_L) ^ (-1 : ℝ) * L ^ (-(1 / 4 : ℝ)) / (1 - u₀) := by rw [hLmul]
      _ = ((x - s_L) ^ (-(5 / 4 : ℝ)) * u₀ ^ (1 / 4 : ℝ)) / (1 - u₀) := by rw [← h2]
      _ = (1 / 4) * (x - s_L) ^ (-(5 / 4 : ℝ)) *
          (4 * u₀ ^ (1 / 4 : ℝ) / (1 - u₀)) := by ring
  dsimp only [Function.comp_apply] at hterm ⊢
  linarith [hterm]

/-- **Left fractional barrier lower bound**: for all `x ∈ (s_L, s_R)`,
`regHilbertDeriv s_L s_R (fracBarrierL s_L) (fracBarrierLDeriv s_L) x` is at least
`(π / 4) * (x - s_L) ^ (-5 / 4)`. -/
theorem regHilbertDeriv_fracBarrierL_ge {s_L s_R x : ℝ} (hL : s_L < x) (hR : x < s_R) :
    (Real.pi / 4) * (x - s_L) ^ (-(5 / 4 : ℝ)) ≤
      regHilbertDeriv s_L s_R (fracBarrierL s_L) (fracBarrierLDeriv s_L) x := by
  set a := (s_L + x) / 2 with ha_eq
  set b := (x + s_R) / 2 with hb_eq
  have hcont2 :
      ContinuousOn (fun t : ℝ ↦ (5 / 16 : ℝ) * (t - s_L) ^ (-(9 / 4 : ℝ))) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.1]))
  have hd_reg := hasDerivAt_regHilbert (a := a) (b := b) (x := x)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (intervalIntegrable_fracBarrierL s_L a)
    ((intervalIntegrable_fracBarrierL s_L s_R).mono_set
      (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)))
    (fun t ht ↦ hasDerivAt_fracBarrierL (by linarith [ht.1]))
    (fun t ht ↦ hasDerivAt_fracBarrierLDeriv (by linarith [ht.1]))
    hcont2
  have heq := hd_reg.unique (hasDerivAt_regHilbert_fracBarrierL hL hR)
  rw [heq]
  set u := (x - s_L) / (s_R - s_L) with hu_def
  have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
  have hu_lt : u < 1 := (div_lt_one (by linarith : 0 < s_R - s_L)).mpr (by linarith)
  have hint_le : (∫ s in (0 : ℝ)..u, s ^ (-(3 / 4 : ℝ)) / (1 - s)) ≤
      4 * u ^ (1 / 4 : ℝ) / (1 - u) := by
    have hpow_int : ∫ s in (0 : ℝ)..u, s ^ (-(3 / 4 : ℝ)) = 4 * u ^ (1 / 4 : ℝ) := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ)))]
      rw [show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, Real.zero_rpow (by norm_num)]
      ring
    have hi1 :
        IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ)) / (1 - s)) volume (0 : ℝ) u := by
      have hr : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ))) volume (0 : ℝ) u :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hc : ContinuousOn (fun s : ℝ ↦ (1 - s)⁻¹) (uIcc (0 : ℝ) u) := by
        rw [uIcc_of_le hu_pos.le]
        exact (continuousOn_const.sub continuousOn_id).inv₀ fun s hs ↦ by dsimp; linarith [hs.2]
      simpa [div_eq_mul_inv] using hr.mul_continuousOn hc
    have hi2 :
        IntervalIntegrable (fun s : ℝ ↦ s ^ (-(3 / 4 : ℝ)) / (1 - u)) volume (0 : ℝ) u :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).div_const (1 - u)
    calc (∫ s in (0 : ℝ)..u, s ^ (-(3 / 4 : ℝ)) / (1 - s))
        ≤ ∫ s in (0 : ℝ)..u, s ^ (-(3 / 4 : ℝ)) / (1 - u) := by
          refine intervalIntegral.integral_mono_on hu_pos.le hi1 hi2 fun s hs ↦ ?_
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs.1 _) (by linarith)
            (by linarith [hs.2])
      _ = (∫ s in (0 : ℝ)..u, s ^ (-(3 / 4 : ℝ))) / (1 - u) :=
          intervalIntegral.integral_div _ _
      _ = 4 * u ^ (1 / 4 : ℝ) / (1 - u) := by rw [hpow_int]
  have hcoeff : 0 ≤ (1 / 4 : ℝ) * (x - s_L) ^ (-(5 / 4 : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * (x - s_L) ^ (-(5 / 4 : ℝ)) *
      (4 * u ^ (1 / 4 : ℝ) / (1 - u) - ∫ s in (0 : ℝ)..u, s ^ (-(3 / 4 : ℝ)) / (1 - s)) :=
    mul_nonneg hcoeff (sub_nonneg.mpr hint_le)
  linarith

/-- Exact derivative of `regHilbert s_L s_R (fracBarrierR s_R)` at `x ∈ (s_L, s_R)`, obtained by
reflection from `fracBarrierL`. -/
theorem hasDerivAt_regHilbert_fracBarrierR {s_L s_R x : ℝ} (hL : s_L < x) (hR : x < s_R) :
    HasDerivAt (regHilbert s_L s_R (fracBarrierR s_R))
      ((Real.pi / 4) * (s_R - x) ^ (-(5 / 4 : ℝ)) +
        (1 / 4) * (s_R - x) ^ (-(5 / 4 : ℝ)) *
          ((4 * ((s_R - x) / (s_R - s_L)) ^ (1 / 4 : ℝ)) / (1 - (s_R - x) / (s_R - s_L)) -
            ∫ s in (0 : ℝ)..((s_R - x) / (s_R - s_L)), s ^ (-(3 / 4 : ℝ)) / (1 - s))) x := by
  have heq_fn : regHilbert s_L s_R (fracBarrierR s_R) =
      fun r ↦ -regHilbert (-s_R) (-s_L) (fracBarrierL (-s_R)) (-r) := by
    ext r
    have h1 : fracBarrierR s_R = fun t ↦ fracBarrierL (-s_R) (-t) :=
      funext (fracBarrierR_eq_fracBarrierL_neg s_R)
    rw [h1, regHilbert_neg]
  rw [heq_fn]
  have hdL := hasDerivAt_regHilbert_fracBarrierL (s_L := -s_R) (s_R := -s_L) (x := -x)
    (by linarith) (by linarith)
  have hcomp := (hdL.comp x (hasDerivAt_neg x)).neg
  refine hcomp.congr_deriv ?_
  have h1 : (-x) - (-s_R) = s_R - x := by ring
  have h2 : (-s_L) - (-s_R) = s_R - s_L := by ring
  rw [h1, h2]; ring

/-- **Right fractional barrier lower bound**: for all `x ∈ (s_L, s_R)`,
`regHilbertDeriv s_L s_R (fracBarrierR s_R) (fracBarrierRDeriv s_R) x` is at least
`(π / 4) * (s_R - x) ^ (-5 / 4)`. -/
theorem regHilbertDeriv_fracBarrierR_ge {s_L s_R x : ℝ} (hL : s_L < x) (hR : x < s_R) :
    (Real.pi / 4) * (s_R - x) ^ (-(5 / 4 : ℝ)) ≤
      regHilbertDeriv s_L s_R (fracBarrierR s_R) (fracBarrierRDeriv s_R) x := by
  set a := (s_L + x) / 2 with ha_eq
  set b := (x + s_R) / 2 with hb_eq
  have hcontR :
      ContinuousOn (fun t : ℝ ↦ (5 / 16 : ℝ) * (s_R - t) ^ (-(9 / 4 : ℝ))) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.2]))
  have hd_reg := hasDerivAt_regHilbert (a := a) (b := b) (x := x)
    (by linarith) (by linarith) (by linarith) (by linarith)
    ((intervalIntegrable_fracBarrierR s_R s_L).mono_set
      (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)))
    (intervalIntegrable_fracBarrierR s_R b)
    (fun t ht ↦ hasDerivAt_fracBarrierR (by linarith [ht.2]))
    (fun t ht ↦ hasDerivAt_fracBarrierRDeriv (by linarith [ht.2]))
    hcontR
  have hd_comp : HasDerivAt (regHilbert s_L s_R (fracBarrierR s_R))
      (regHilbertDeriv (-s_R) (-s_L) (fracBarrierL (-s_R)) (fracBarrierLDeriv (-s_R)) (-x)) x := by
    have hcontL :
        ContinuousOn (fun t : ℝ ↦ (5 / 16 : ℝ) * (t - (-s_R)) ^ (-(9 / 4 : ℝ)))
          (Icc (-b) (-a)) :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun t ht ↦
        Or.inl (by dsimp; linarith [ht.1]))
    have hL' : HasDerivAt (regHilbert (-s_R) (-s_L) (fracBarrierL (-s_R)))
        (regHilbertDeriv (-s_R) (-s_L) (fracBarrierL (-s_R)) (fracBarrierLDeriv (-s_R)) (-x))
        (-x) :=
      hasDerivAt_regHilbert (a := -b) (b := -a) (x := -x)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (intervalIntegrable_fracBarrierL (-s_R) (-b))
        ((intervalIntegrable_fracBarrierL (-s_R) (-s_L)).mono_set
          (uIcc_subset_uIcc_right
            (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)))
        (fun t ht ↦ hasDerivAt_fracBarrierL (by linarith [ht.1]))
        (fun t ht ↦ hasDerivAt_fracBarrierLDeriv (by linarith [ht.1]))
        hcontL
    have heq_fn : regHilbert s_L s_R (fracBarrierR s_R) =
        fun r ↦ -regHilbert (-s_R) (-s_L) (fracBarrierL (-s_R)) (-r) := by
      ext r
      have h1 : fracBarrierR s_R = fun t ↦ fracBarrierL (-s_R) (-t) :=
        funext (fracBarrierR_eq_fracBarrierL_neg s_R)
      rw [h1, regHilbert_neg]
    rw [heq_fn]
    exact ((hL'.comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
  rw [hd_reg.unique hd_comp]
  have hge := regHilbertDeriv_fracBarrierL_ge (s_L := -s_R) (s_R := -s_L) (x := -x)
    (by linarith) (by linarith)
  simpa [show (-x) - (-s_R) = s_R - x by ring] using hge

end ProbabilityTheory
