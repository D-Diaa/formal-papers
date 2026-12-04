/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import PaperLib.Analysis.PDE.ParabolicBackstepping.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Explicit Modified Bessel Backstepping Kernel

Constructs the explicit modified Bessel kernel of Smyshlyaev and Krstic for constant-in-space
reaction coefficients,
`k(x, y) = (λ₀ x / 2) I₁(√(λ₀(x² - y²))) / √(λ₀(x² - y²))`,
via the entire power series `besselSeries1` and `besselSeries2`, establishes analyticity, the
Bessel ODE identity, positivity on `[0, ∞)`, `C^2(D)` regularity, and verification of the kernel
PDE `(IsKernelPDE lam0 0 0)` on the kernel triangle `D`.

## Main declarations

* `ParabolicBackstepping.besselSeries1`, `ParabolicBackstepping.besselSeries2`.
* `ParabolicBackstepping.analyticOnNhd_besselSeries1`,
  `ParabolicBackstepping.analyticOnNhd_besselSeries2`,
  `ParabolicBackstepping.contDiff_besselSeries1`,
  `ParabolicBackstepping.contDiff_besselSeries2`.
* `ParabolicBackstepping.besselI_one_div_eq_besselSeries1`,
  `ParabolicBackstepping.besselI_two_div_sq_eq_besselSeries2`,
  `ParabolicBackstepping.tendsto_besselI_one_div`,
  `ParabolicBackstepping.tendsto_besselI_two_div_sq`.
* `ParabolicBackstepping.hasDerivAt_besselSeries1`,
  `ParabolicBackstepping.besselSeries2_ode`,
  `ParabolicBackstepping.one_le_besselSeries1_of_nonneg`,
  `ParabolicBackstepping.half_le_besselSeries2_of_nonneg`.
* `ParabolicBackstepping.besselKernel`, `ParabolicBackstepping.inC2D_besselKernel`,
  `ParabolicBackstepping.partialKX_partialKY_besselKernel`,
  `ParabolicBackstepping.isKernelPDE_besselKernel`,
  `ParabolicBackstepping.partialKX_besselKernel_pos_on_boundary`.
-/

public section

noncomputable section

namespace ParabolicBackstepping

open Filter MeasureTheory Set TopologicalSpace Topology

/-! ### Modified Bessel Power Series and ODE Identities -/

section BesselSeries

private def besselCoeff1 (j : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))

private def besselCoeff2 (j : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ))

/-- Entire power series `∑_{j=0}^∞ (t / 4)^j / (j! (j + 1)!)` representing
`(2 / s) I₁(s)` for `t = s²`. -/
def besselSeries1 (t : ℝ) : ℝ :=
  ∑' j : ℕ, besselCoeff1 j * t ^ j

theorem besselSeries1_def (t : ℝ) :
    besselSeries1 t =
      ∑' j : ℕ,
        ((1 / 4 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) * t ^ j := by
  rw [besselSeries1]; rfl

/-- Entire power series `∑_{j=0}^∞ (t / 4)^j / (j! (j + 2)!)` representing
`(4 / s²) I₂(s)` for `t = s²`. -/
def besselSeries2 (t : ℝ) : ℝ :=
  ∑' j : ℕ, besselCoeff2 j * t ^ j

theorem besselSeries2_def (t : ℝ) :
    besselSeries2 t =
      ∑' j : ℕ,
        ((1 / 4 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ))) * t ^ j := by
  rw [besselSeries2]; rfl

private lemma besselCoeff1_pos (j : ℕ) : 0 < besselCoeff1 j := by
  unfold besselCoeff1; positivity

private lemma besselCoeff2_pos (j : ℕ) : 0 < besselCoeff2 j := by
  unfold besselCoeff2; positivity

private lemma besselSeries1_radius_top :
    (FormalMultilinearSeries.ofScalars ℝ besselCoeff1).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ besselCoeff1
    (Eventually.of_forall fun j ↦ (besselCoeff1_pos j).ne') ?_
  have hratio : (fun j : ℕ ↦ ‖besselCoeff1 (j + 1)‖ / ‖besselCoeff1 j‖) =
      fun j : ℕ ↦ (1 / 4 : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
    ext j
    rw [Real.norm_of_nonneg (besselCoeff1_pos _).le,
      Real.norm_of_nonneg (besselCoeff1_pos _).le]
    unfold besselCoeff1
    have hf1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hf2 : ((j + 2).factorial : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (j + 1)
    have hp : (1 / 4 : ℝ) ^ (j + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by ring
    have hne : (j.factorial : ℝ) ≠ 0 := by positivity
    have hne1 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hp, hf2, hf1]
    field_simp [hne, hne1, hne2, hne3]
  rw [hratio]
  have hden : Tendsto (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_atTop₀
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  simpa using tendsto_const_nhds.div_atTop hden

private lemma besselSeries2_radius_top :
    (FormalMultilinearSeries.ofScalars ℝ besselCoeff2).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ besselCoeff2
    (Eventually.of_forall fun j ↦ (besselCoeff2_pos j).ne') ?_
  have hratio : (fun j : ℕ ↦ ‖besselCoeff2 (j + 1)‖ / ‖besselCoeff2 j‖) =
      fun j : ℕ ↦ (1 / 4 : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) := by
    ext j
    rw [Real.norm_of_nonneg (besselCoeff2_pos _).le,
      Real.norm_of_nonneg (besselCoeff2_pos _).le]
    unfold besselCoeff2
    have hf1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hf2 : ((j + 3).factorial : ℝ) = ((j + 3 : ℕ) : ℝ) * ((j + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (j + 2)
    have hp : (1 / 4 : ℝ) ^ (j + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by ring
    have hne : (j.factorial : ℝ) ≠ 0 := by positivity
    have hne1 : ((j + 2).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hp, hf2, hf1]
    field_simp [hne, hne1, hne2, hne3]
  rw [hratio]
  have hden : Tendsto (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ))) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_atTop₀
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  simpa using tendsto_const_nhds.div_atTop hden

theorem analyticOnNhd_besselSeries1 : AnalyticOnNhd ℝ besselSeries1 univ := by
  have heq : besselSeries1 = (FormalMultilinearSeries.ofScalars ℝ besselCoeff1).sum := by
    ext t; exact (FormalMultilinearSeries.ofScalars_sum_eq besselCoeff1 t).symm
  rw [heq]
  have ha := ((FormalMultilinearSeries.ofScalars ℝ besselCoeff1).hasFPowerSeriesOnBall
    (by simp [besselSeries1_radius_top])).analyticOnNhd
  rw [besselSeries1_radius_top] at ha
  exact fun x _ ↦ ha x (by simp)

theorem analyticOnNhd_besselSeries2 : AnalyticOnNhd ℝ besselSeries2 univ := by
  have heq : besselSeries2 = (FormalMultilinearSeries.ofScalars ℝ besselCoeff2).sum := by
    ext t; exact (FormalMultilinearSeries.ofScalars_sum_eq besselCoeff2 t).symm
  rw [heq]
  have ha := ((FormalMultilinearSeries.ofScalars ℝ besselCoeff2).hasFPowerSeriesOnBall
    (by simp [besselSeries2_radius_top])).analyticOnNhd
  rw [besselSeries2_radius_top] at ha
  exact fun x _ ↦ ha x (by simp)

theorem contDiff_besselSeries1 : ContDiff ℝ ⊤ besselSeries1 :=
  analyticOnNhd_besselSeries1.contDiff

theorem contDiff_besselSeries2 : ContDiff ℝ ⊤ besselSeries2 :=
  analyticOnNhd_besselSeries2.contDiff

@[simp]
theorem besselSeries1_zero : besselSeries1 0 = 1 := by
  have heq : besselSeries1 0 = FormalMultilinearSeries.ofScalarsSum besselCoeff1 0 :=
    (FormalMultilinearSeries.ofScalars_sum_eq besselCoeff1 0).symm
  rw [heq, FormalMultilinearSeries.ofScalarsSum_zero]
  simp [besselCoeff1]

@[simp]
theorem besselSeries2_zero : besselSeries2 0 = 1 / 2 := by
  have heq : besselSeries2 0 = FormalMultilinearSeries.ofScalarsSum besselCoeff2 0 :=
    (FormalMultilinearSeries.ofScalars_sum_eq besselCoeff2 0).symm
  rw [heq, FormalMultilinearSeries.ofScalarsSum_zero]
  simp [besselCoeff2]

private lemma summable_besselSeries1 (t : ℝ) : Summable (fun j : ℕ ↦ besselCoeff1 j * t ^ j) := by
  have hb := (FormalMultilinearSeries.ofScalars ℝ besselCoeff1).hasFPowerSeriesOnBall
    (by simp [besselSeries1_radius_top] :
      (0 : ENNReal) < (FormalMultilinearSeries.ofScalars ℝ besselCoeff1).radius)
  have hmem : t ∈ Metric.eball (0 : ℝ)
      (FormalMultilinearSeries.ofScalars ℝ besselCoeff1).radius := by
    simp [besselSeries1_radius_top]
  simpa [FormalMultilinearSeries.ofScalars] using (hb.hasSum hmem).summable

private lemma summable_besselSeries2 (t : ℝ) : Summable (fun j : ℕ ↦ besselCoeff2 j * t ^ j) := by
  have hb := (FormalMultilinearSeries.ofScalars ℝ besselCoeff2).hasFPowerSeriesOnBall
    (by simp [besselSeries2_radius_top] :
      (0 : ENNReal) < (FormalMultilinearSeries.ofScalars ℝ besselCoeff2).radius)
  have hmem : t ∈ Metric.eball (0 : ℝ)
      (FormalMultilinearSeries.ofScalars ℝ besselCoeff2).radius := by
    simp [besselSeries2_radius_top]
  simpa [FormalMultilinearSeries.ofScalars] using (hb.hasSum hmem).summable

/-- Lower bound `1 ≤ besselSeries1 t` for all `t ≥ 0`. -/
theorem one_le_besselSeries1_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 1 ≤ besselSeries1 t := by
  rw [besselSeries1]
  have h0 : besselCoeff1 0 * t ^ 0 = 1 := by simp [besselCoeff1]
  rw [← h0]
  exact (summable_besselSeries1 t).le_tsum 0 fun j _ ↦
    mul_nonneg (besselCoeff1_pos j).le (pow_nonneg ht j)

/-- Lower bound `1 / 2 ≤ besselSeries2 t` for all `t ≥ 0`. -/
theorem half_le_besselSeries2_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 1 / 2 ≤ besselSeries2 t := by
  rw [besselSeries2]
  have h0 : besselCoeff2 0 * t ^ 0 = 1 / 2 := by simp [besselCoeff2]
  rw [← h0]
  exact (summable_besselSeries2 t).le_tsum 0 fun j _ ↦
    mul_nonneg (besselCoeff2_pos j).le (pow_nonneg ht j)

/-- Connection between `Real.besselI 1 s / s` and `besselSeries1 (s ^ 2)` for `s ≠ 0`. -/
theorem besselI_one_div_eq_besselSeries1 {s : ℝ} (hs : s ≠ 0) :
    Real.besselI 1 s / s = (1 / 2) * besselSeries1 (s ^ 2) := by
  have hsum : HasSum
      (fun j : ℕ ↦ (s / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * (j + 1).factorial))
      (Real.besselI 1 s) := by
    simpa using Real.hasSum_besselI_natCast 1 s
  have hterm :
      (fun j : ℕ ↦ (s / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * (j + 1).factorial)) =
      fun j : ℕ ↦ (s / 2) * (besselCoeff1 j * (s ^ 2) ^ j) := by
    ext j
    unfold besselCoeff1
    have hp : (s / 2) ^ (2 * j + 1) = (s / 2) * ((1 / 4 : ℝ) ^ j * (s ^ 2) ^ j) := by
      rw [pow_add, pow_one, pow_mul]
      have hsq : (s / 2) ^ 2 = (1 / 4 : ℝ) * s ^ 2 := by ring
      rw [hsq, mul_pow]; ring
    rw [hp]; ring
  rw [hterm] at hsum
  have hval : Real.besselI 1 s = (s / 2) * besselSeries1 (s ^ 2) := by
    rw [besselSeries1, ← tsum_mul_left]
    exact hsum.tsum_eq.symm
  rw [hval]
  field_simp [hs]

/-- Connection between `Real.besselI 2 s / s ^ 2` and `besselSeries2 (s ^ 2)` for `s ≠ 0`. -/
theorem besselI_two_div_sq_eq_besselSeries2 {s : ℝ} (hs : s ≠ 0) :
    Real.besselI 2 s / s ^ 2 = (1 / 4) * besselSeries2 (s ^ 2) := by
  have hsum : HasSum
      (fun j : ℕ ↦ (s / 2) ^ (2 * j + 2) / ((j.factorial : ℝ) * (j + 2).factorial))
      (Real.besselI 2 s) := by
    simpa using Real.hasSum_besselI_natCast 2 s
  have hterm :
      (fun j : ℕ ↦ (s / 2) ^ (2 * j + 2) / ((j.factorial : ℝ) * (j + 2).factorial)) =
      fun j : ℕ ↦ (s ^ 2 / 4) * (besselCoeff2 j * (s ^ 2) ^ j) := by
    ext j
    unfold besselCoeff2
    have hp : (s / 2) ^ (2 * j + 2) = (s ^ 2 / 4) * ((1 / 4 : ℝ) ^ j * (s ^ 2) ^ j) := by
      rw [pow_add, pow_mul]
      have hsq : (s / 2) ^ 2 = (1 / 4 : ℝ) * s ^ 2 := by ring
      rw [hsq, mul_pow]; ring
    rw [hp]; ring
  rw [hterm] at hsum
  have hval : Real.besselI 2 s = (s ^ 2 / 4) * besselSeries2 (s ^ 2) := by
    rw [besselSeries2, ← tsum_mul_left]
    exact hsum.tsum_eq.symm
  rw [hval]
  field_simp [hs]

/-- Limit at zero: `lim_{s → 0} I₁(s) / s = 1 / 2`. -/
theorem tendsto_besselI_one_div :
    Tendsto (fun s : ℝ ↦ Real.besselI 1 s / s) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ (1 / 2 : ℝ) * besselSeries1 (s ^ 2)) 0 :=
    (continuous_const.mul (contDiff_besselSeries1.continuous.comp (continuous_pow 2))).continuousAt
  have hlim : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * besselSeries1 (s ^ 2)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * besselSeries1 ((0 : ℝ) ^ 2))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval : (1 / 2 : ℝ) * besselSeries1 ((0 : ℝ) ^ 2) = 1 / 2 := by
    simp [besselSeries1_zero]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (besselI_one_div_eq_besselSeries1 hs).symm

/-- Limit at zero: `lim_{s → 0} I₂(s) / s² = 1 / 8`. -/
theorem tendsto_besselI_two_div_sq :
    Tendsto (fun s : ℝ ↦ Real.besselI 2 s / s ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 8)) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ (1 / 4 : ℝ) * besselSeries2 (s ^ 2)) 0 :=
    (continuous_const.mul (contDiff_besselSeries2.continuous.comp (continuous_pow 2))).continuousAt
  have hlim : Tendsto (fun s : ℝ ↦ (1 / 4 : ℝ) * besselSeries2 (s ^ 2)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((1 / 4 : ℝ) * besselSeries2 ((0 : ℝ) ^ 2))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval : (1 / 4 : ℝ) * besselSeries2 ((0 : ℝ) ^ 2) = 1 / 8 := by
    rw [sq, mul_zero, besselSeries2_zero]; norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (besselI_two_div_sq_eq_besselSeries2 hs).symm

/-- Entire derivative identity `besselSeries1'(t) = (1 / 4) * besselSeries2(t)` for `t : ℝ`. -/
theorem hasDerivAt_besselSeries1 (t : ℝ) :
    HasDerivAt besselSeries1 ((1 / 4) * besselSeries2 t) t := by
  have hpos : ∀ r : ℝ, 0 < r → deriv besselSeries1 r = (1 / 4) * besselSeries2 r := by
    intro r hr_pos
    have hdiff : DifferentiableAt ℝ besselSeries1 r :=
      contDiff_besselSeries1.differentiable (by simp) r
    let g (s : ℝ) : ℝ := besselSeries1 (s ^ 2)
    let s₀ : ℝ := Real.sqrt r
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.2 hr_pos
    have hs₀_ne : s₀ ≠ 0 := hs₀_pos.ne'
    have hs₀_sq : s₀ ^ 2 = r := Real.sq_sqrt hr_pos.le
    have hg1 : HasDerivAt g (deriv besselSeries1 r * (2 * s₀)) s₀ := by
      have hc := HasDerivAt.comp s₀ (hs₀_sq ▸ hdiff.hasDerivAt)
        ((hasDerivAt_pow 2 s₀).congr_deriv
          (by norm_num : ((2 : ℕ) : ℝ) * s₀ ^ (2 - 1) = 2 * s₀))
      simpa only [g, Function.comp_def, hs₀_sq] using hc
    have hg2 : HasDerivAt g ((s₀ / 2) * besselSeries2 (s₀ ^ 2)) s₀ := by
      have hb := Real.hasDerivAt_rpow_neg_mul_besselI 1 hs₀_ne
      have hcongr : (fun x : ℝ ↦ (x / 2) ^ (-(1 : ℝ)) * Real.besselI 1 x) =ᶠ[𝓝 s₀] g := by
        filter_upwards [isOpen_ne.mem_nhds hs₀_ne] with x hx
        have h1 : (x / 2) ^ (-(1 : ℝ)) = 2 / x := by rw [Real.rpow_neg_one, inv_div]
        rw [h1, div_mul_comm, besselI_one_div_eq_besselSeries1 hx]
        dsimp [g]; ring
      refine (hb.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
      have h1 : (s₀ / 2) ^ (-(1 : ℝ)) = 2 / s₀ := by rw [Real.rpow_neg_one, inv_div]
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      have hb2 : Real.besselI 2 s₀ = s₀ ^ 2 * ((1 / 4) * besselSeries2 (s₀ ^ 2)) := by
        rw [← besselI_two_div_sq_eq_besselSeries2 hs₀_ne]; field_simp [hs₀_ne]
      rw [h1, h11, hb2]
      field_simp [hs₀_ne]; ring
    have heq_d := hg1.unique hg2
    rw [hs₀_sq] at heq_d
    have h2s : 2 * s₀ ≠ 0 := by positivity
    calc deriv besselSeries1 r = (deriv besselSeries1 r * (2 * s₀)) / (2 * s₀) := by
          field_simp [h2s]
      _ = ((s₀ / 2) * besselSeries2 r) / (2 * s₀) := by rw [heq_d]
      _ = (1 / 4) * besselSeries2 r := by field_simp [h2s]; ring
  have h_all : EqOn (deriv besselSeries1) (fun r : ℝ ↦ (1 / 4) * besselSeries2 r) univ := by
    refine analyticOnNhd_besselSeries1.deriv.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const.mul analyticOnNhd_besselSeries2) isPreconnected_univ
      (mem_univ (1 : ℝ)) ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    exact hpos r hr
  have hd := (contDiff_besselSeries1.differentiable (by simp) t).hasDerivAt
  rw [h_all (mem_univ t)] at hd
  exact hd

/-- Entire Bessel ODE identity `t * besselSeries2'(t) + 2 * besselSeries2(t) = besselSeries1(t)`
for all `t : ℝ`. -/
theorem besselSeries2_ode (t : ℝ) :
    t * deriv besselSeries2 t + 2 * besselSeries2 t = besselSeries1 t := by
  have hpos : ∀ r : ℝ, 0 < r →
      r * deriv besselSeries2 r + 2 * besselSeries2 r = besselSeries1 r := by
    intro r hr_pos
    have hdiff : DifferentiableAt ℝ besselSeries2 r :=
      contDiff_besselSeries2.differentiable (by simp) r
    let g (s : ℝ) : ℝ := besselSeries2 (s ^ 2)
    let s₀ : ℝ := Real.sqrt r
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.2 hr_pos
    have hs₀_ne : s₀ ≠ 0 := hs₀_pos.ne'
    have hs₀_sq : s₀ ^ 2 = r := Real.sq_sqrt hr_pos.le
    have hg1 : HasDerivAt g (deriv besselSeries2 r * (2 * s₀)) s₀ := by
      have hc := HasDerivAt.comp s₀ (hs₀_sq ▸ hdiff.hasDerivAt)
        ((hasDerivAt_pow 2 s₀).congr_deriv
          (by norm_num : ((2 : ℕ) : ℝ) * s₀ ^ (2 - 1) = 2 * s₀))
      simpa only [g, Function.comp_def, hs₀_sq] using hc
    have hrec : Real.besselI 3 s₀ = Real.besselI 1 s₀ - (4 / s₀) * Real.besselI 2 s₀ := by
      have hr := Real.besselI_sub_besselI 2 hs₀_ne
      norm_num at hr
      linarith
    have hg2 : HasDerivAt g
        ((2 / s₀) * besselSeries1 (s₀ ^ 2) - (4 / s₀) * besselSeries2 (s₀ ^ 2)) s₀ := by
      have hb := Real.hasDerivAt_rpow_neg_mul_besselI 2 hs₀_ne
      have hcongr : (fun x : ℝ ↦ (x / 2) ^ (-(2 : ℝ)) * Real.besselI 2 x) =ᶠ[𝓝 s₀] g := by
        filter_upwards [isOpen_ne.mem_nhds hs₀_ne] with x hx
        have h1 : (x / 2) ^ (-(2 : ℝ)) = 4 / x ^ 2 := by
          rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
          field_simp [hx]; ring
        rw [h1, div_mul_comm, besselI_two_div_sq_eq_besselSeries2 hx]
        dsimp [g]; ring
      refine (hb.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
      have h1 : (s₀ / 2) ^ (-(2 : ℝ)) = 4 / s₀ ^ 2 := by
        rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
        field_simp [hs₀_ne]; ring
      have h21 : (2 : ℝ) + 1 = 3 := by norm_num
      rw [h1, h21, hrec]
      have hb1 : Real.besselI 1 s₀ = s₀ * ((1 / 2) * besselSeries1 (s₀ ^ 2)) := by
        rw [← besselI_one_div_eq_besselSeries1 hs₀_ne]; field_simp [hs₀_ne]
      have hb2 : Real.besselI 2 s₀ = s₀ ^ 2 * ((1 / 4) * besselSeries2 (s₀ ^ 2)) := by
        rw [← besselI_two_div_sq_eq_besselSeries2 hs₀_ne]; field_simp [hs₀_ne]
      rw [hb1, hb2]
      field_simp [hs₀_ne]; ring
    have heq_d := hg1.unique hg2
    rw [hs₀_sq] at heq_d
    have h2s : 2 * s₀ ≠ 0 := by positivity
    have hd : deriv besselSeries2 r =
        ((2 / s₀) * besselSeries1 r - (4 / s₀) * besselSeries2 r) / (2 * s₀) := by
      calc deriv besselSeries2 r = (deriv besselSeries2 r * (2 * s₀)) / (2 * s₀) := by
            field_simp [h2s]
        _ = ((2 / s₀) * besselSeries1 r - (4 / s₀) * besselSeries2 r) / (2 * s₀) := by
            rw [heq_d]
    rw [hd, ← hs₀_sq]
    field_simp [hs₀_ne]; ring
  have h_all : EqOn (fun r : ℝ ↦ r * deriv besselSeries2 r + 2 * besselSeries2 r)
      besselSeries1 univ := by
    refine ((analyticOnNhd_id.mul analyticOnNhd_besselSeries2.deriv).add
      (analyticOnNhd_const.mul analyticOnNhd_besselSeries2)).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_besselSeries1 isPreconnected_univ (mem_univ (1 : ℝ)) ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    exact hpos r hr
  exact h_all (mem_univ t)

end BesselSeries

/-! ### Explicit Modified Bessel Kernel and Kernel PDE Verification -/

section BesselKernel

/-- Explicit modified Bessel backstepping kernel
`k(x, y) = (λ₀ x / 2) I₁(√(λ₀(x² - y²))) / √(λ₀(x² - y²))`. -/
def besselKernel (lam0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  (lam0 / 2) * p.1 * besselSeries1 (lam0 * (p.1 ^ 2 - p.2 ^ 2))

theorem besselKernel_def (lam0 : ℝ) (p : ℝ × ℝ) :
    besselKernel lam0 p = (lam0 / 2) * p.1 * besselSeries1 (lam0 * (p.1 ^ 2 - p.2 ^ 2)) := by
  rfl

@[simp]
theorem besselKernel_diag (lam0 x : ℝ) : besselKernel lam0 (x, x) = (lam0 / 2) * x := by
  simp [besselKernel]

theorem contDiff_besselKernel (lam0 : ℝ) : ContDiff ℝ ⊤ (besselKernel lam0) := by
  unfold besselKernel
  refine ((contDiff_const.mul contDiff_fst).mul (contDiff_besselSeries1.comp ?_))
  exact contDiff_const.mul ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2))

theorem inC2D_besselKernel (lam0 : ℝ) : InC2D (besselKernel lam0) :=
  (inC2D_iff _).2 ((contDiff_besselKernel lam0).contDiffOn.of_le le_top)

/-- First-order partial derivatives of `besselKernel lam0` on `D`. -/
theorem partialKX_partialKY_besselKernel (lam0 : ℝ) {x y : ℝ} (hxy : (x, y) ∈ triangleD) :
    partialKX (besselKernel lam0) x y =
      (lam0 / 2) * besselSeries1 (lam0 * (x ^ 2 - y ^ 2)) +
        (lam0 ^ 2 * x ^ 2 / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) ∧
    partialKY (besselKernel lam0) x y =
      -(lam0 ^ 2 * x * y / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) := by
  have hds1 := hasDerivAt_besselSeries1 (lam0 * (x ^ 2 - y ^ 2))
  have h1 : HasDerivAt (fun u : ℝ ↦ besselKernel lam0 (u, y))
      ((lam0 / 2) * besselSeries1 (lam0 * (x ^ 2 - y ^ 2)) +
        (lam0 ^ 2 * x ^ 2 / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2))) x := by
    have harg : HasDerivAt (fun u : ℝ ↦ lam0 * (u ^ 2 - y ^ 2)) (lam0 * (2 * x)) x := by
      simpa using (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul lam0)
    have hcomp := hds1.comp x harg
    have hlin : HasDerivAt (fun u : ℝ ↦ (lam0 / 2) * u) (lam0 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (lam0 / 2)
    refine (hlin.mul hcomp).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have h2 : HasDerivAt (fun v : ℝ ↦ besselKernel lam0 (x, v))
      (-(lam0 ^ 2 * x * y / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2))) y := by
    have harg : HasDerivAt (fun v : ℝ ↦ lam0 * (x ^ 2 - v ^ 2)) (lam0 * (-(2 * y))) y := by
      have hv := ((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul lam0
      refine hv.congr_deriv ?_; simp
    have hcomp := hds1.comp y harg
    refine (hcomp.const_mul ((lam0 / 2) * x)).congr_deriv ?_
    ring
  have hfd : HasFDerivAt (besselKernel lam0)
      (fderivWithin ℝ (besselKernel lam0) triangleD (x, y)) (x, y) := by
    have hfw := ((contDiff_besselKernel lam0).differentiable (by simp) (x, y)).hasFDerivAt
    have hfw_eq : fderivWithin ℝ (besselKernel lam0) triangleD (x, y) =
        fderiv ℝ (besselKernel lam0) (x, y) :=
      fderivWithin_eq_fderiv (uniqueDiffOn_triangleD _ hxy) hfw.differentiableAt
    rwa [hfw_eq]
  refine ⟨?_, ?_⟩
  · have hpx : HasDerivAt (fun u : ℝ ↦ besselKernel lam0 (u, y))
        (partialKX (besselKernel lam0) x y) x := by
      have hc := (hfd.comp x (HasFDerivAt.prodMk (hasDerivAt_id x).hasFDerivAt
        (hasDerivAt_const x y).hasFDerivAt)).hasDerivAt
      exact hc.congr_deriv (by simp [partialKX_def])
    exact hpx.unique h1
  · have hpy : HasDerivAt (fun v : ℝ ↦ besselKernel lam0 (x, v))
        (partialKY (besselKernel lam0) x y) y := by
      have hp : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact (hfd.comp_hasDerivAt y hp).congr_deriv (by simp [partialKY_def])
    exact hpy.unique h2

/-- The explicit Bessel kernel solves `IsKernelPDE lam0 0 0` on `D`. -/
theorem isKernelPDE_besselKernel (lam0 : ℝ) :
    IsKernelPDE lam0 0 0 (besselKernel lam0) := by
  rw [isKernelPDE_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases p with ⟨x, y⟩
    have hd2 : HasDerivAt besselSeries2 (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)))
        (lam0 * (x ^ 2 - y ^ 2)) :=
      (contDiff_besselSeries2.differentiable (by simp) _).hasDerivAt
    have hds1 := hasDerivAt_besselSeries1 (lam0 * (x ^ 2 - y ^ 2))
    have hode := besselSeries2_ode (lam0 * (x ^ 2 - y ^ 2))
    have hfd_base : HasFDerivAt (fderiv ℝ (besselKernel lam0))
        (fderiv ℝ (fderiv ℝ (besselKernel lam0)) (x, y)) (x, y) :=
      (((contDiff_besselKernel lam0).fderiv_right (m := (1 : ℕ∞))
        (by norm_num)).differentiable one_ne_zero (x, y)).hasFDerivAt
    have hfd2_raw := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp (x, y) hfd_base
    have hfd2_y_raw := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (x, y) hfd_base
    have hcongr_u : (fun u : ℝ ↦ fderiv ℝ (besselKernel lam0) (u, y) (1, 0)) =
        fun u : ℝ ↦ (lam0 / 2) * besselSeries1 (lam0 * (u ^ 2 - y ^ 2)) +
          (lam0 ^ 2 * u ^ 2 / 4) * besselSeries2 (lam0 * (u ^ 2 - y ^ 2)) := by
      ext u
      have ha1 : HasDerivAt (fun w : ℝ ↦ lam0 * (w ^ 2 - y ^ 2)) (lam0 * (2 * u)) u := by
        simpa using (((hasDerivAt_pow 2 u).sub_const (y ^ 2)).const_mul lam0)
      have hdu : HasDerivAt (fun w : ℝ ↦ besselKernel lam0 (w, y))
          ((lam0 / 2) * besselSeries1 (lam0 * (u ^ 2 - y ^ 2)) +
            (lam0 ^ 2 * u ^ 2 / 4) * besselSeries2 (lam0 * (u ^ 2 - y ^ 2))) u := by
        have hlin : HasDerivAt (fun w : ℝ ↦ (lam0 / 2) * w) (lam0 / 2) u := by
          simpa using (hasDerivAt_id u).const_mul (lam0 / 2)
        refine (hlin.mul ((hasDerivAt_besselSeries1 _).comp u ha1)).congr_deriv ?_
        simp only [Function.comp_apply]
        ring
      have hfd_u := ((contDiff_besselKernel lam0).differentiable (by simp) (u, y)).hasFDerivAt
      have hdu' : HasDerivAt (fun w : ℝ ↦ besselKernel lam0 (w, y))
          (fderiv ℝ (besselKernel lam0) (u, y) (1, 0)) u := by
        have hc := (hfd_u.comp u (HasFDerivAt.prodMk (hasDerivAt_id u).hasFDerivAt
          (hasDerivAt_const u y).hasFDerivAt)).hasDerivAt
        exact hc.congr_deriv (by simp)
      exact hdu'.unique hdu
    have hcongr_v : (fun v : ℝ ↦ fderiv ℝ (besselKernel lam0) (x, v) (0, 1)) =
        fun v : ℝ ↦ -(lam0 ^ 2 * x * v / 4) * besselSeries2 (lam0 * (x ^ 2 - v ^ 2)) := by
      ext v
      have ha2 : HasDerivAt (fun w : ℝ ↦ lam0 * (x ^ 2 - w ^ 2)) (lam0 * (-(2 * v))) v := by
        have hv := ((hasDerivAt_pow 2 v).const_sub (x ^ 2)).const_mul lam0
        refine hv.congr_deriv ?_; simp
      have hdv : HasDerivAt (fun w : ℝ ↦ besselKernel lam0 (x, w))
          (-(lam0 ^ 2 * x * v / 4) * besselSeries2 (lam0 * (x ^ 2 - v ^ 2))) v := by
        refine (((hasDerivAt_besselSeries1 _).comp v ha2).const_mul
          ((lam0 / 2) * x)).congr_deriv ?_
        ring
      have hfd_v := ((contDiff_besselKernel lam0).differentiable (by simp) (x, v)).hasFDerivAt
      have hdv' : HasDerivAt (fun w : ℝ ↦ besselKernel lam0 (x, w))
          (fderiv ℝ (besselKernel lam0) (x, v) (0, 1)) v := by
        have hc := (hfd_v.comp v (HasFDerivAt.prodMk (hasDerivAt_const v x).hasFDerivAt
          (hasDerivAt_id v).hasFDerivAt)).hasDerivAt
        exact hc.congr_deriv (by simp)
      exact hdv'.unique hdv
    have hd_kxx : HasDerivAt
        (fun u : ℝ ↦ (lam0 / 2) * besselSeries1 (lam0 * (u ^ 2 - y ^ 2)) +
          (lam0 ^ 2 * u ^ 2 / 4) * besselSeries2 (lam0 * (u ^ 2 - y ^ 2)))
        ((lam0 / 2) * ((1 / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))) +
          ((lam0 ^ 2 * (2 * x) / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
            (lam0 ^ 2 * x ^ 2 / 4) *
              (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))))) x := by
      have ha1 : HasDerivAt (fun u : ℝ ↦ lam0 * (u ^ 2 - y ^ 2)) (lam0 * (2 * x)) x := by
        simpa using (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul lam0)
      have hp1 := (hds1.comp x ha1).const_mul (lam0 / 2)
      have hp2a : HasDerivAt (fun u : ℝ ↦ lam0 ^ 2 * u ^ 2 / 4) (lam0 ^ 2 * (2 * x) / 4) x := by
        simpa using (((hasDerivAt_pow 2 x).const_mul (lam0 ^ 2)).div_const 4)
      have hd2c : HasDerivAt (fun u : ℝ ↦ besselSeries2 (lam0 * (u ^ 2 - y ^ 2)))
          (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))) x := by
        simpa only [Function.comp_def] using hd2.comp x ha1
      exact hp1.add (hp2a.mul hd2c)
    have hd_kyy : HasDerivAt
        (fun v : ℝ ↦ -(lam0 ^ 2 * x * v / 4) * besselSeries2 (lam0 * (x ^ 2 - v ^ 2)))
        (-(lam0 ^ 2 * x / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
          -(lam0 ^ 2 * x * y / 4) *
            (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (-(2 * y))))) y := by
      have ha2 : HasDerivAt (fun v : ℝ ↦ lam0 * (x ^ 2 - v ^ 2)) (lam0 * (-(2 * y))) y := by
        have hv := ((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul lam0
        refine hv.congr_deriv ?_; simp
      have hp2a : HasDerivAt (fun v : ℝ ↦ -(lam0 ^ 2 * x * v / 4)) (-(lam0 ^ 2 * x / 4)) y := by
        have hv := (((hasDerivAt_id y).const_mul (lam0 ^ 2 * x)).div_const 4).neg
        refine hv.congr_deriv ?_; simp
      have hd2c : HasDerivAt (fun v : ℝ ↦ besselSeries2 (lam0 * (x ^ 2 - v ^ 2)))
          (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (-(2 * y)))) y := by
        simpa only [Function.comp_def] using hd2.comp y ha2
      exact hp2a.mul hd2c
    have hkxx_val : partialKXX (besselKernel lam0) x y =
        (lam0 / 2) * ((1 / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))) +
          ((lam0 ^ 2 * (2 * x) / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
            (lam0 ^ 2 * x ^ 2 / 4) *
              (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x)))) := by
      rw [partialKXX_def,
        iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_triangleD
          (((contDiff_besselKernel lam0).of_le le_top).contDiffAt (x := (x, y))) hp,
        iteratedFDeriv_two_apply]
      have hcomp_x : HasDerivAt (fun u : ℝ ↦ fderiv ℝ (besselKernel lam0) (u, y) (1, 0))
          (((fderiv ℝ (fderiv ℝ (besselKernel lam0)) (x, y)) (1, 0)) (1, 0)) x := by
        have hc := (hfd2_raw.comp x (HasFDerivAt.prodMk (hasDerivAt_id x).hasFDerivAt
          (hasDerivAt_const x y).hasFDerivAt)).hasDerivAt
        exact hc.congr_deriv (by simp)
      rw [hcongr_u] at hcomp_x
      exact hcomp_x.unique hd_kxx
    have hkyy_val : partialKYY (besselKernel lam0) x y =
        -(lam0 ^ 2 * x / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
          -(lam0 ^ 2 * x * y / 4) *
            (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (-(2 * y)))) := by
      rw [partialKYY_def,
        iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_triangleD
          (((contDiff_besselKernel lam0).of_le le_top).contDiffAt (x := (x, y))) hp,
        iteratedFDeriv_two_apply]
      have hcomp_y : HasDerivAt (fun v : ℝ ↦ fderiv ℝ (besselKernel lam0) (x, v) (0, 1))
          (((fderiv ℝ (fderiv ℝ (besselKernel lam0)) (x, y)) (0, 1)) (0, 1)) y := by
        have hc := (hfd2_y_raw.comp y (HasFDerivAt.prodMk (hasDerivAt_const y x).hasFDerivAt
          (hasDerivAt_id y).hasFDerivAt)).hasDerivAt
        exact hc.congr_deriv (by simp)
      rw [hcongr_v] at hcomp_y
      exact hcomp_y.unique hd_kyy
    rw [hkxx_val, hkyy_val, muCoeff_def, besselKernel_def]
    simp only [Pi.zero_apply, intervalIntegral.integral_const, smul_eq_mul, mul_zero,
      add_zero, sub_zero]
    have hlin :
        ((lam0 / 2) * ((1 / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))) +
          ((lam0 ^ 2 * (2 * x) / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
            (lam0 ^ 2 * x ^ 2 / 4) *
              (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (2 * x))))) -
        (-(lam0 ^ 2 * x / 4) * besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
          -(lam0 ^ 2 * x * y / 4) *
            (deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) * (lam0 * (-(2 * y))))) =
        (lam0 ^ 2 * x / 2) *
          ((lam0 * (x ^ 2 - y ^ 2)) * deriv besselSeries2 (lam0 * (x ^ 2 - y ^ 2)) +
            2 * besselSeries2 (lam0 * (x ^ 2 - y ^ 2))) := by ring
    have harg : lam0 * (x ^ 2 - y ^ 2) = lam0 * x ^ 2 - lam0 * y ^ 2 := by ring
    rw [hlin, hode, harg]
    ring
  · intro x hx
    have hxx : (x, x) ∈ triangleD := mem_triangleD_iff.2 ⟨hx.1, le_rfl, hx.2⟩
    obtain ⟨hkx, hky⟩ := partialKX_partialKY_besselKernel lam0 hxx
    rw [hkx, hky]
    simp [besselSeries1_zero]; ring
  · intro x hx
    have hx0 : (x, (0 : ℝ)) ∈ triangleD := mem_triangleD_iff.2 ⟨le_rfl, hx.1, hx.2⟩
    obtain ⟨_, hky⟩ := partialKX_partialKY_besselKernel lam0 hx0
    rw [hky]; ring
  · simp [besselKernel]

/-- Strict positivity of `partialKX (besselKernel lam0) 1 y` on `[0, 1]` when `lam0 > 0`. -/
theorem partialKX_besselKernel_pos_on_boundary {lam0 : ℝ} (hlam0 : 0 < lam0)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < partialKX (besselKernel lam0) 1 y := by
  have hmem : (1, y) ∈ triangleD := mem_triangleD_iff.2 ⟨hy.1, hy.2, le_rfl⟩
  rw [(partialKX_partialKY_besselKernel lam0 hmem).1]
  have harg : 0 ≤ lam0 * (1 ^ 2 - y ^ 2) := mul_nonneg hlam0.le (by nlinarith [hy.1, hy.2])
  have h1 := one_le_besselSeries1_of_nonneg harg
  have h2 := half_le_besselSeries2_of_nonneg harg
  have ha : 0 < (lam0 / 2) * besselSeries1 (lam0 * (1 ^ 2 - y ^ 2)) :=
    mul_pos (half_pos hlam0) (lt_of_lt_of_le zero_lt_one h1)
  have hb : 0 ≤ (lam0 ^ 2 * 1 ^ 2 / 4) * besselSeries2 (lam0 * (1 ^ 2 - y ^ 2)) :=
    mul_nonneg (by positivity) (le_trans (by norm_num) h2)
  linarith

end BesselKernel

end ParabolicBackstepping

end
