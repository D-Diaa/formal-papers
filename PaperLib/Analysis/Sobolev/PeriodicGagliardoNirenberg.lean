/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Period-Independent 1D Periodic Gagliardo–Nirenberg Inequalities and Barbalat Lemmas

Scale-invariant (`L`-independent) 1D periodic Sobolev embeddings, Gagliardo–Nirenberg
interpolation inequalities, multilinear Hölder–Gagliardo–Nirenberg–Young estimates, forward and
backward Barbalat asymptotic decay lemmas, and smooth convergence transfer along filters:

1. **Periodic calculus helpers**: vanishing period integral of `iteratedDeriv (j + 1) u`,
   zero-crossing on `[0, L]`, and periodic integration by parts (building on
   `Function.Periodic.iteratedDeriv` from `TauCeti.Analysis.Calculus.PeriodicDeriv`).
2. **Zero-mean `L^∞` and `L^m` periodic interpolation (constant `1`)**:
   `(u x)^2 ≤ √(∫ u^2) √(∫ (u')^2)`, `L^m` interpolation (`m ≥ 2`), and the `L^4` specialization.
3. **Higher-order `L^2` Landau–Kolmogorov log-convexity (constant `1`)**: `L`-independent `L^2`
   convexity for `L`-periodic `C^k` functions without zero-mean assumptions.
4. **Higher-order periodic Gagliardo–Nirenberg and `C^j` Sobolev embeddings**: `L^m` (`m ≥ 2`) and
   `L^∞` interpolation for `iteratedDeriv j u` (`j < k`) with constant `1` independent of `L > 0`.
5. **Multilinear Hölder–Gagliardo–Nirenberg–Young inequalities**: finite-product Hölder on
   `[0, L]`, general Young-interpolated multilinear derivative product estimates, and quartic and
   quadratic specializations.
6. **Barbalat's lemmas and smooth convergence transfer**: forward (`t → +∞`) and backward
   (`t → -∞`) criteria plus uniform `C^n` convergence under varying periods `L t > 0`.
7. **Non-vacuity and sharpness witnesses**: `periodicSinWave`, constant-`1` zero-mean sharpness,
   and exponential / constant-`1` Barbalat witnesses.

## Main declarations

* `PeriodicSobolev.integral_iteratedDeriv_succ_eq_zero`,
  `PeriodicSobolev.exists_eq_zero_of_integral_eq_zero`,
  `PeriodicSobolev.integral_mul_deriv_eq_neg_of_periodic`,
  `PeriodicSobolev.integral_deriv_sq_eq_neg_integral_mul_iteratedDeriv_two`
* `PeriodicSobolev.sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq`,
  `PeriodicSobolev.integral_abs_rpow_le_of_periodic_zeroMean`,
  `PeriodicSobolev.integral_pow_four_le_of_periodic_zeroMean`
* `PeriodicSobolev.integral_iteratedDeriv_sq_le_rpow`
* `PeriodicSobolev.gagliardoNirenberg_periodic_zeroMean`,
  `PeriodicSobolev.abs_iteratedDeriv_le_periodic_zeroMean`
* `PeriodicSobolev.integral_prod_abs_le_prod_integral_rpow`,
  `PeriodicSobolev.integral_prod_iteratedDeriv_le_young`,
  `PeriodicSobolev.integral_abs_mul_four_iteratedDeriv_le`,
  `PeriodicSobolev.integral_iteratedDeriv_sq_le_young`
* `PeriodicSobolev.tendsto_zero_atTop_of_uniformContinuousOn_of_integral_le`,
  `PeriodicSobolev.tendsto_zero_atTop_of_abs_deriv_le_of_integral_le`,
  `PeriodicSobolev.tendsto_zero_atBot_of_uniformContinuousOn_of_integral_le`,
  `PeriodicSobolev.tendsto_zero_atBot_of_abs_deriv_le_of_integral_le`,
  `PeriodicSobolev.tendsto_sup_abs_iteratedDeriv_zero_of_energy_tendsto_zero`,
  `PeriodicSobolev.eventually_forall_abs_iteratedDeriv_lt_of_energy_tendsto_zero`
* `PeriodicSobolev.periodicSinWave`, `PeriodicSobolev.periodicSinWave_apply`,
  `PeriodicSobolev.periodicSinWave_periodic`, `PeriodicSobolev.contDiff_periodicSinWave`,
  `PeriodicSobolev.integral_periodicSinWave_eq_zero`,
  `PeriodicSobolev.integral_periodicSinWave_sq_pos`,
  `PeriodicSobolev.not_sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq_const_one`,
  `PeriodicSobolev.tendsto_zero_atTop_exp_neg_via_barbalat`,
  `PeriodicSobolev.not_integral_le_const_one_Ici`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff ENNReal Interval NNReal Topology

namespace PeriodicSobolev

/-! ### 1. Basic periodic calculus helpers -/

section PeriodicCalculus

private lemma contDiff_iteratedDeriv_of_add_le {u : ℝ → ℝ} {j m k : ℕ}
    (hu : ContDiff ℝ k u) (hjm : j + m ≤ k) :
    ContDiff ℝ m (_root_.iteratedDeriv j u) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv' m j (hu.of_le (by exact_mod_cast (by omega : m + j ≤ k)))

/-- The integral of `iteratedDeriv (j + 1) u` over one full period `[0, L]` vanishes whenever `u`
is `L`-periodic and `C^{j+1}`. -/
theorem integral_iteratedDeriv_succ_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u : ℝ → E} {L : ℝ}
    (hu_per : Function.Periodic u L) {j : ℕ} (hu_cd : ContDiff ℝ (j + 1 : ℕ) u) :
    ∫ x in (0 : ℝ)..L, iteratedDeriv (j + 1) u x = 0 := by
  have hv_cd : ContDiff ℝ 1 (iteratedDeriv j u) := by
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv' 1 j (hu_cd.of_le (by exact_mod_cast (by omega : 1 + j ≤ j + 1)))
  have hftc := intervalIntegral.integral_deriv_of_contDiffOn_uIcc (a := (0 : ℝ)) (b := L)
    hv_cd.contDiffOn
  rw [iteratedDeriv_succ, hftc, (hu_per.iteratedDeriv j).eq, sub_self]

/-- A continuous function on `[0, L]` (`0 < L`) with vanishing integral vanishes at some point
`x₀ ∈ [0, L]`. -/
theorem exists_eq_zero_of_integral_eq_zero {u : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_cont : ContinuousOn u (Set.Icc 0 L)) (hu_int : ∫ x in (0 : ℝ)..L, u x = 0) :
    ∃ x₀ ∈ Set.Icc 0 L, u x₀ = 0 := by
  have hint : IntervalIntegrable u volume 0 L := hu_cont.intervalIntegrable_of_Icc hL.le
  by_contra hne
  push Not at hne
  have hpos_or_neg : (∃ x₁ ∈ Set.Icc 0 L, 0 < u x₁) → ∀ x ∈ Set.Icc 0 L, 0 < u x := by
    rintro ⟨x₁, hx₁, hux₁⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨x₂, hx₂, hux₂⟩ := hnot
    have hux₂_lt : u x₂ < 0 := lt_of_le_of_ne hux₂ (hne x₂ hx₂)
    rcases le_total x₁ x₂ with h12 | h21
    · obtain ⟨x₀, hx₀, hux₀⟩ := intermediate_value_Icc' h12
        (hu_cont.mono (Set.Icc_subset_Icc hx₁.1 hx₂.2)) ⟨hux₂_lt.le, hux₁.le⟩
      exact hne x₀ ⟨hx₁.1.trans hx₀.1, hx₀.2.trans hx₂.2⟩ hux₀
    · obtain ⟨x₀, hx₀, hux₀⟩ := intermediate_value_Icc h21
        (hu_cont.mono (Set.Icc_subset_Icc hx₂.1 hx₁.2)) ⟨hux₂_lt.le, hux₁.le⟩
      exact hne x₀ ⟨hx₂.1.trans hx₀.1, hx₀.2.trans hx₁.2⟩ hux₀
  by_cases hpos : ∃ x₁ ∈ Set.Icc 0 L, 0 < u x₁
  · have hIpos := intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun x hx ↦ hpos_or_neg hpos x (Set.Ioo_subset_Icc_self hx)) hL
    linarith
  · push Not at hpos
    have hneg : ∀ x ∈ Set.Icc 0 L, 0 < -u x := fun x hx ↦
      neg_pos.mpr (lt_of_le_of_ne (hpos x hx) (hne x hx))
    have hIpos := intervalIntegral.intervalIntegral_pos_of_pos_on hint.neg
      (fun x hx ↦ hneg x (Set.Ioo_subset_Icc_self hx)) hL
    rw [show (-u) = fun x ↦ -u x from rfl, intervalIntegral.integral_neg, hu_int, neg_zero]
      at hIpos
    exact lt_irrefl 0 hIpos

/-- First-order periodic integration by parts on `[0, L]`: for `L`-periodic `C¹` functions
`f, g : ℝ → ℝ`, `∫ x in 0..L, f x * deriv g x = -∫ x in 0..L, deriv f x * g x`. -/
theorem integral_mul_deriv_eq_neg_of_periodic {f g : ℝ → ℝ} {L : ℝ}
    (hf_per : Function.Periodic f L) (hf_cd : ContDiff ℝ 1 f)
    (hg_per : Function.Periodic g L) (hg_cd : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..L, f x * deriv g x = -∫ x in (0 : ℝ)..L, deriv f x * g x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := L)
    (fun x _ ↦ (hf_cd.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hg_cd.differentiable one_ne_zero x).hasDerivAt)
    ((hf_cd.continuous_deriv le_rfl).intervalIntegrable 0 L)
    ((hg_cd.continuous_deriv le_rfl).intervalIntegrable 0 L)
  rw [hf_per.eq, hg_per.eq, sub_self, zero_sub] at hibp
  exact hibp

/-- Second-order periodic integration by parts on `[0, L]`: for `L`-periodic `C²` `v : ℝ → ℝ`,
`∫ x in 0..L, (deriv v x)^2 = -∫ x in 0..L, v x * iteratedDeriv 2 v x`. -/
theorem integral_deriv_sq_eq_neg_integral_mul_iteratedDeriv_two {v : ℝ → ℝ} {L : ℝ}
    (hv_per : Function.Periodic v L) (hv_cd : ContDiff ℝ 2 v) :
    ∫ x in (0 : ℝ)..L, (deriv v x) ^ 2 = -∫ x in (0 : ℝ)..L, v x * iteratedDeriv 2 v x := by
  have hdv_cd : ContDiff ℝ 1 (deriv v) := by
    simpa [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_add_le (j := 1) (m := 1) hv_cd (by norm_num)
  have hdv_per : Function.Periodic (deriv v) L := by
    simpa [iteratedDeriv_one] using hv_per.iteratedDeriv 1
  have hibp := integral_mul_deriv_eq_neg_of_periodic hv_per (hv_cd.of_le one_le_two)
    hdv_per hdv_cd
  have h2 : deriv (deriv v) = iteratedDeriv 2 v := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2] at hibp
  have hsq : (fun x ↦ deriv v x ^ 2) = fun x ↦ deriv v x * deriv v x := funext fun x ↦ sq _
  rw [hsq]
  linarith

end PeriodicCalculus

/-! ### 2. Period-independent 1D zero-mean `L^∞` and `L^m` interpolation -/

section ZeroMeanInterpolation

private lemma memLp_two_restrict_Ioc_of_continuous {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact ((hf.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sq_integral_mul_le_interval {f g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..L, f x * g x) ^ 2 ≤
      (∫ x in (0 : ℝ)..L, f x ^ 2) * (∫ x in (0 : ℝ)..L, g x ^ 2) := by
  simp_rw [intervalIntegral.integral_of_le hL]
  exact sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_two_restrict_Ioc_of_continuous hf) (memLp_two_restrict_Ioc_of_continuous hg)

/-- **Period-independent 1D zero-mean Sobolev `L^∞` embedding (constant `1`)**: for `L > 0`,
`u ∈ C¹(ℝ, ℝ)` `L`-periodic with `∫₀^L u = 0`, and every `x ∈ ℝ`,
`u x ^ 2 ≤ √(∫₀^L u^2) * √(∫₀^L (u')^2)`. -/
theorem sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq {u : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_per : Function.Periodic u L) (hu_cd : ContDiff ℝ 1 u)
    (hu_mean : ∫ x in (0 : ℝ)..L, u x = 0) (x : ℝ) :
    u x ^ 2 ≤ Real.sqrt (∫ s in (0 : ℝ)..L, u s ^ 2) *
      Real.sqrt (∫ s in (0 : ℝ)..L, deriv u s ^ 2) := by
  obtain ⟨x₀, -, hux₀⟩ :=
    exists_eq_zero_of_integral_eq_zero hL hu_cd.continuous.continuousOn hu_mean
  obtain ⟨y, hy_mem, hxy⟩ := hu_per.exists_mem_Ico hL x x₀
  have hdu_cont : Continuous (deriv u) := hu_cd.continuous_deriv le_rfl
  have hux₀L : u (x₀ + L) = 0 := by rw [hu_per x₀, hux₀]
  have hf_deriv : ∀ s, HasDerivAt (fun t ↦ u t ^ 2) (2 * (u s * deriv u s)) s := fun s ↦ by
    simpa [mul_assoc] using ((hu_cd.differentiable one_ne_zero s).hasDerivAt).fun_pow 2
  have hleft : u y ^ 2 ≤ 2 * ∫ s in x₀..y, |u s * deriv u s| := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₀) (b := y)
      (fun s _ ↦ hf_deriv s) ((hu_cd.continuous.mul hdu_cont).const_mul 2 |>.intervalIntegrable _ _)
    rw [hux₀, zero_pow two_ne_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
    have hmono : ∫ s in x₀..y, u s * deriv u s ≤ ∫ s in x₀..y, |u s * deriv u s| :=
      intervalIntegral.integral_mono_on hy_mem.1
        ((hu_cd.continuous.mul hdu_cont).intervalIntegrable _ _)
        ((hu_cd.continuous.mul hdu_cont).abs.intervalIntegrable _ _) fun _ _ ↦ le_abs_self _
    linarith
  have hright : u y ^ 2 ≤ 2 * ∫ s in y..(x₀ + L), |u s * deriv u s| := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x₀ + L)
      (fun s _ ↦ hf_deriv s) ((hu_cd.continuous.mul hdu_cont).const_mul 2 |>.intervalIntegrable _ _)
    rw [hux₀L, zero_pow two_ne_zero, zero_sub, intervalIntegral.integral_const_mul] at hftc
    have hmono : -(∫ s in y..(x₀ + L), u s * deriv u s) ≤
        ∫ s in y..(x₀ + L), |u s * deriv u s| := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on hy_mem.2.le
        ((hu_cd.continuous.mul hdu_cont).neg.intervalIntegrable _ _)
        ((hu_cd.continuous.mul hdu_cont).abs.intervalIntegrable _ _) fun _ _ ↦ neg_le_abs _
    linarith
  have hadj : (∫ s in x₀..y, |u s * deriv u s|) + ∫ s in y..(x₀ + L), |u s * deriv u s| =
      ∫ s in x₀..(x₀ + L), |u s * deriv u s| :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hu_cd.continuous.mul hdu_cont).abs.intervalIntegrable _ _)
      ((hu_cd.continuous.mul hdu_cont).abs.intervalIntegrable _ _)
  have hdu_per : Function.Periodic (deriv u) L := by
    simpa [iteratedDeriv_one] using hu_per.iteratedDeriv 1
  have hper_abs : Function.Periodic (fun s ↦ |u s * deriv u s|) L := fun s ↦ by
    simp [hu_per s, hdu_per s]
  have hshift : ∫ s in x₀..(x₀ + L), |u s * deriv u s| =
      ∫ s in (0 : ℝ)..L, |u s| * |deriv u s| := by
    simpa [abs_mul, zero_add] using hper_abs.intervalIntegral_add_eq x₀ 0
  have hcs := sq_integral_mul_le_interval hL.le hu_cd.continuous.abs hdu_cont.abs
  have hcs_sqrt : ∫ s in (0 : ℝ)..L, |u s| * |deriv u s| ≤
      Real.sqrt (∫ s in (0 : ℝ)..L, u s ^ 2) * Real.sqrt (∫ s in (0 : ℝ)..L, deriv u s ^ 2) := by
    have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..L, |u s| * |deriv u s| :=
      intervalIntegral.integral_nonneg hL.le fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hnn_u : 0 ≤ ∫ s in (0 : ℝ)..L, u s ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
    have hsqrt := Real.sqrt_le_sqrt hcs
    simp_rw [sq_abs] at hsqrt
    rwa [Real.sqrt_sq hnn_int, Real.sqrt_mul hnn_u] at hsqrt
  rw [hxy]
  linarith

private lemma abs_rpow_eq_sub_two_mul_sq {r m : ℝ} (hr : 0 ≤ r) (hm : 2 ≤ m) :
    r ^ m = r ^ (m - 2) * r ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [Real.zero_rpow (by linarith), zero_pow two_ne_zero, mul_zero]
  · rw [← Real.rpow_two r, ← Real.rpow_add hr_pos, sub_add_cancel]

/-- **Period-independent 1D zero-mean `L^m` interpolation (constant `1`)**: for `L > 0`,
`m ≥ 2`, and `u ∈ C¹(ℝ, ℝ)` `L`-periodic with `∫₀^L u = 0`,
`(∫₀^L |u|^m)^{1/m} ≤ (∫₀^L u^2)^{1/4 + 1/(2m)} * (∫₀^L (u')^2)^{1/4 - 1/(2m)}`. -/
theorem integral_abs_rpow_le_of_periodic_zeroMean {u : ℝ → ℝ} {L m : ℝ} (hL : 0 < L) (hm : 2 ≤ m)
    (hu_per : Function.Periodic u L) (hu_cd : ContDiff ℝ 1 u)
    (hu_mean : ∫ x in (0 : ℝ)..L, u x = 0) :
    (∫ x in (0 : ℝ)..L, |u x| ^ m) ^ ((1 : ℝ) / m) ≤
      (∫ x in (0 : ℝ)..L, u x ^ 2) ^ ((1 : ℝ) / 4 + 1 / (2 * m)) *
        (∫ x in (0 : ℝ)..L, deriv u x ^ 2) ^ ((1 : ℝ) / 4 - 1 / (2 * m)) := by
  let E₀ : ℝ := ∫ x in (0 : ℝ)..L, u x ^ 2
  let E₁ : ℝ := ∫ x in (0 : ℝ)..L, deriv u x ^ 2
  have hE₀_nn : 0 ≤ E₀ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hE₁_nn : 0 ≤ E₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hm_pos : 0 < m := by linarith
  have hexp₀_pos : 0 < (1 : ℝ) / 4 + 1 / (2 * m) := by positivity
  let M : ℝ := Real.sqrt (Real.sqrt E₀ * Real.sqrt E₁)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hpt : ∀ x, |u x| ≤ M := fun x ↦ by
    have hsq := sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq hL hu_per hu_cd hu_mean x
    have hMsq : u x ^ 2 ≤ M ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact hsq
    have hs := Real.sqrt_le_sqrt hMsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hM_nn] at hs
  have hint_le : ∫ x in (0 : ℝ)..L, |u x| ^ m ≤ M ^ (m - 2) * E₀ := by
    calc ∫ x in (0 : ℝ)..L, |u x| ^ m
        ≤ ∫ x in (0 : ℝ)..L, M ^ (m - 2) * u x ^ 2 :=
          intervalIntegral.integral_mono_on hL.le
            ((hu_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hm_pos.le).intervalIntegrable 0 L)
            (((hu_cd.continuous.pow 2).const_mul (M ^ (m - 2))).intervalIntegrable 0 L)
            fun x _ ↦ by
              rw [abs_rpow_eq_sub_two_mul_sq (abs_nonneg _) hm, sq_abs]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (abs_nonneg _) (hpt x) (by linarith)) (sq_nonneg _)
      _ = M ^ (m - 2) * E₀ := intervalIntegral.integral_const_mul _ _
  have hpow_le : (∫ x in (0 : ℝ)..L, |u x| ^ m) ^ ((1 : ℝ) / m) ≤
      (M ^ (m - 2) * E₀) ^ ((1 : ℝ) / m) :=
    Real.rpow_le_rpow
      (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) m)
      hint_le (by positivity)
  by_cases hE₀ : E₀ = 0
  · rw [hE₀, mul_zero, Real.zero_rpow (by positivity)] at hpow_le
    change (∫ x in (0 : ℝ)..L, |u x| ^ m) ^ ((1 : ℝ) / m) ≤
      E₀ ^ ((1 : ℝ) / 4 + 1 / (2 * m)) * E₁ ^ ((1 : ℝ) / 4 - 1 / (2 * m))
    rw [hE₀, Real.zero_rpow hexp₀_pos.ne', zero_mul]
    exact hpow_le
  have hE₀_pos : 0 < E₀ := lt_of_le_of_ne hE₀_nn (Ne.symm hE₀)
  by_cases hE₁ : E₁ = 0
  · have hM0 : M = 0 := by simp [M, hE₁]
    change (∫ x in (0 : ℝ)..L, |u x| ^ m) ^ ((1 : ℝ) / m) ≤
      E₀ ^ ((1 : ℝ) / 4 + 1 / (2 * m)) * E₁ ^ ((1 : ℝ) / 4 - 1 / (2 * m))
    rcases hm.eq_or_lt with rfl | hm_gt
    · rw [hM0, sub_self, Real.rpow_zero, one_mul] at hpow_le
      rw [hE₁]; norm_num at hpow_le ⊢; exact hpow_le
    · rw [hM0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by positivity)] at hpow_le
      have hexp₁_pos : 0 < (1 : ℝ) / 4 - 1 / (2 * m) := by
        rw [sub_pos, one_div_lt_one_div (by positivity) (by norm_num)]; linarith
      rw [hE₁, Real.zero_rpow hexp₁_pos.ne', mul_zero]; exact hpow_le
  have hM_eq : M = E₀ ^ ((1 : ℝ) / 4) * E₁ ^ ((1 : ℝ) / 4) := by
    simp only [M, Real.sqrt_eq_rpow]
    rw [Real.mul_rpow (Real.rpow_nonneg hE₀_nn _) (Real.rpow_nonneg hE₁_nn _),
      ← Real.rpow_mul hE₀_nn, ← Real.rpow_mul hE₁_nn]
    norm_num
  refine hpow_le.trans_eq ?_
  rw [hM_eq, Real.mul_rpow (Real.rpow_nonneg hE₀_nn _) (Real.rpow_nonneg hE₁_nn _),
    ← Real.rpow_mul hE₀_nn, ← Real.rpow_mul hE₁_nn, mul_right_comm,
    ← Real.rpow_add_one hE₀_pos.ne',
    Real.mul_rpow (Real.rpow_nonneg hE₀_nn _) (Real.rpow_nonneg hE₁_nn _),
    ← Real.rpow_mul hE₀_nn, ← Real.rpow_mul hE₁_nn]
  congr 1 <;> congr 1 <;> [field_simp; field_simp] <;> ring

/-- **Period-independent 1D zero-mean `L^4` interpolation (constant `1`)**: for `L > 0` and
`u ∈ C¹(ℝ, ℝ)` `L`-periodic with `∫₀^L u = 0`,
`∫₀^L u^4 ≤ (∫₀^L u^2)^{3/2} * (∫₀^L (u')^2)^{1/2}`. -/
theorem integral_pow_four_le_of_periodic_zeroMean {u : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_per : Function.Periodic u L) (hu_cd : ContDiff ℝ 1 u)
    (hu_mean : ∫ x in (0 : ℝ)..L, u x = 0) :
    ∫ x in (0 : ℝ)..L, u x ^ 4 ≤
      (∫ x in (0 : ℝ)..L, u x ^ 2) ^ ((3 : ℝ) / 2) *
        (∫ x in (0 : ℝ)..L, deriv u x ^ 2) ^ ((1 : ℝ) / 2) := by
  have h4 := integral_abs_rpow_le_of_periodic_zeroMean (m := 4) hL (by norm_num)
    hu_per hu_cd hu_mean
  have hnn_int : 0 ≤ ∫ x in (0 : ℝ)..L, |u x| ^ (4 : ℝ) :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hE₀_nn : 0 ≤ ∫ x in (0 : ℝ)..L, u x ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hE₁_nn : 0 ≤ ∫ x in (0 : ℝ)..L, deriv u x ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn_int _) h4 (by norm_num : (0 : ℝ) ≤ 4)
  rw [← Real.rpow_mul hnn_int, show ((1 : ℝ) / 4) * 4 = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hE₀_nn _) (Real.rpow_nonneg hE₁_nn _),
    ← Real.rpow_mul hE₀_nn, ← Real.rpow_mul hE₁_nn] at hpow
  have hlhs : ∫ x in (0 : ℝ)..L, u x ^ 4 = ∫ x in (0 : ℝ)..L, |u x| ^ (4 : ℝ) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.rpow_ofNat, show u x ^ 4 = (u x ^ 2) ^ 2 by ring, ← sq_abs (u x)]; ring
  rw [hlhs]
  refine hpow.trans_eq ?_
  norm_num

end ZeroMeanInterpolation

/-! ### 3. Higher-order `L^2` Landau–Kolmogorov log-convexity (constant `1`) -/

section LogConvexity

private lemma discrete_log_convex_ineq {k j : ℕ} (hk : 0 < k) (hjk : j ≤ k) {a : ℕ → ℝ}
    (ha_pos : ∀ r ≤ k, 0 < a r)
    (hrec : ∀ r, 1 ≤ r → r < k → a r ^ 2 ≤ a (r - 1) * a (r + 1)) :
    a j ≤ a 0 ^ (1 - (j : ℝ) / k) * a k ^ ((j : ℝ) / k) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp
  rcases hjk.eq_or_lt with rfl | hj_lt
  · simp [Nat.cast_ne_zero.mpr hj_pos.ne']
  let b : ℕ → ℝ := fun r ↦ Real.log (a r)
  let d : ℕ → ℝ := fun r ↦ b (r + 1) - b r
  have hd_step : ∀ r, r + 1 < k → d r ≤ d (r + 1) := fun r hr ↦ by
    have hsq := hrec (r + 1) (by omega) hr
    rw [Nat.add_sub_cancel] at hsq
    have hlog := Real.log_le_log (sq_pos_of_pos (ha_pos (r + 1) (by omega))) hsq
    rw [Real.log_pow, Real.log_mul (ha_pos r (by omega)).ne'
      (ha_pos (r + 2) (by omega)).ne', Nat.cast_ofNat] at hlog
    dsimp [d, b]
    rw [show r + 1 + 1 = r + 2 by omega]
    linarith
  have hd_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < k → d r₁ ≤ d r₂ := fun r₁ r₂ h12 ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h12
    clear h12
    induction m with
    | zero => intro _; simp
    | succ m ih => intro hm; exact le_trans (ih (by omega)) (hd_step (r₁ + m) hm)
  have hsum_left : b j - b 0 = ∑ r ∈ Finset.range j, d r := by
    dsimp [d]; exact (Finset.sum_range_sub b j).symm
  have hsum_right : b k - b j = ∑ r ∈ Finset.Ico j k, d r := by
    have hfull : b k - b 0 = ∑ r ∈ Finset.range k, d r := by
      dsimp [d]; exact (Finset.sum_range_sub b k).symm
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive d (Nat.zero_le j) hjk,
      Nat.Ico_zero_eq_range, ← hsum_left] at hfull
    linarith
  have hleft_le : b j - b 0 ≤ (j : ℝ) * d j := by
    rw [hsum_left]
    calc ∑ r ∈ Finset.range j, d r
        ≤ ∑ _r ∈ Finset.range j, d j := Finset.sum_le_sum fun r hr ↦
          hd_mono r j (Finset.mem_range.mp hr).le hj_lt
      _ = (j : ℝ) * d j := by simp
  have hright_ge : ((k - j : ℕ) : ℝ) * d j ≤ b k - b j := by
    rw [hsum_right]
    calc ((k - j : ℕ) : ℝ) * d j
        = ∑ _r ∈ Finset.Ico j k, d j := by simp [Nat.card_Ico]
      _ ≤ ∑ r ∈ Finset.Ico j k, d r := Finset.sum_le_sum fun r hr ↦
          hd_mono j r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2
  have hcomb : ((k - j : ℕ) : ℝ) * (b j - b 0) ≤ (j : ℝ) * (b k - b j) :=
    calc ((k - j : ℕ) : ℝ) * (b j - b 0)
        ≤ ((k - j : ℕ) : ℝ) * ((j : ℝ) * d j) :=
          mul_le_mul_of_nonneg_left hleft_le (Nat.cast_nonneg _)
      _ = (j : ℝ) * (((k - j : ℕ) : ℝ) * d j) := by ring
      _ ≤ (j : ℝ) * (b k - b j) := mul_le_mul_of_nonneg_left hright_ge (Nat.cast_nonneg _)
  rw [Nat.cast_sub hjk] at hcomb
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog_le : b j ≤ (1 - (j : ℝ) / k) * b 0 + ((j : ℝ) / k) * b k := by
    rw [← mul_le_mul_iff_left₀ hk_pos]
    have hmul : ((1 - (j : ℝ) / k) * b 0 + ((j : ℝ) / k) * b k) * k =
        ((k : ℝ) - j) * b 0 + (j : ℝ) * b k := by field_simp [hk_pos.ne']
    rw [hmul]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_add, mul_comm (1 - (j : ℝ) / k), mul_comm ((j : ℝ) / k),
    ← Real.rpow_def_of_pos (ha_pos 0 (Nat.zero_le k)),
    ← Real.rpow_def_of_pos (ha_pos k le_rfl)] at hexp
  simpa [b, Real.exp_log (ha_pos j hjk)] using hexp

/-- **Period-independent higher-order `L^2` Landau–Kolmogorov log-convexity (constant `1`)**:
for `L > 0`, `k ≥ 1`, `0 ≤ j ≤ k`, and any `L`-periodic `u ∈ C^k(ℝ, ℝ)` (no zero-mean assumption
needed),
`∫₀^L (u^(j))^2 ≤ (∫₀^L u^2)^{1 - j/k} * (∫₀^L (u^(k))^2)^{j/k}`. -/
theorem integral_iteratedDeriv_sq_le_rpow {u : ℝ → ℝ} {L : ℝ} {j k : ℕ} (hL : 0 < L)
    (hk : 1 ≤ k) (hjk : j ≤ k) (hu_per : Function.Periodic u L) (hu_cd : ContDiff ℝ k u) :
    ∫ x in (0 : ℝ)..L, iteratedDeriv j u x ^ 2 ≤
      (∫ x in (0 : ℝ)..L, u x ^ 2) ^ (1 - (j : ℝ) / k) *
        (∫ x in (0 : ℝ)..L, iteratedDeriv k u x ^ 2) ^ ((j : ℝ) / k) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp [iteratedDeriv_zero]
  rcases hjk.eq_or_lt with rfl | hj_lt
  · simp [Nat.cast_ne_zero.mpr hj_pos.ne']
  let a : ℕ → ℝ := fun r ↦ ∫ x in (0 : ℝ)..L, iteratedDeriv r u x ^ 2
  have ha_nn : ∀ r, 0 ≤ a r := fun r ↦
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hrec : ∀ r, 1 ≤ r → r < k → a r ^ 2 ≤ a (r - 1) * a (r + 1) := fun r hr1 hrk ↦ by
    let v : ℝ → ℝ := iteratedDeriv (r - 1) u
    have hv_per : Function.Periodic v L := hu_per.iteratedDeriv (r - 1)
    have hv_cd : ContDiff ℝ 2 v :=
      contDiff_iteratedDeriv_of_add_le (j := r - 1) (m := 2) hu_cd (by omega)
    have hdv_eq : deriv v = iteratedDeriv r u := by
      rw [← iteratedDeriv_succ, Nat.sub_add_cancel hr1]
    have hddv_eq : iteratedDeriv 2 v = iteratedDeriv (r + 1) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdv_eq, ← iteratedDeriv_succ]
    have hibp := integral_deriv_sq_eq_neg_integral_mul_iteratedDeriv_two hv_per hv_cd
    rw [hdv_eq, hddv_eq] at hibp
    have hcs := sq_integral_mul_le_interval hL.le
      (hu_cd.continuous_iteratedDeriv (r - 1) (by exact_mod_cast (by omega : r - 1 ≤ k)))
      (hu_cd.continuous_iteratedDeriv (r + 1) (by exact_mod_cast (by omega : r + 1 ≤ k)))
    have hsq : a r ^ 2 = (∫ x in (0 : ℝ)..L, v x * iteratedDeriv (r + 1) u x) ^ 2 := by
      dsimp [a, v]; rw [hibp, neg_sq]
    simpa only [a, v] using hsq.trans_le hcs
  by_cases haj : a j = 0
  · change a j ≤ a 0 ^ (1 - (j : ℝ) / k) * a k ^ ((j : ℝ) / k)
    rw [haj]
    exact mul_nonneg (Real.rpow_nonneg (ha_nn 0) _) (Real.rpow_nonneg (ha_nn k) _)
  have ha_pos : ∀ r ≤ k, 0 < a r := fun r hrk ↦ by
    refine lt_of_le_of_ne (ha_nn r) (Ne.symm fun hr0 ↦ haj ?_)
    rcases lt_trichotomy r j with hlt | rfl | hgt
    · have hprop : ∀ d, r + d ≤ j → a (r + d) = 0 := fun d ↦ by
        induction d with
        | zero => intro _; simpa using hr0
        | succ d ih =>
          intro hd
          have hsq := hrec (r + d + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel, ih (by omega), zero_mul] at hsq
          exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      simpa [Nat.add_sub_of_le hlt.le] using hprop (j - r) (by omega)
    · exact hr0
    · have hprop : ∀ d, d ≤ r - j → a (r - d) = 0 := fun d ↦ by
        induction d with
        | zero => intro _; simpa using hr0
        | succ d ih =>
          intro hd
          have hsq := hrec (r - (d + 1)) (by omega) (by omega)
          rw [show r - (d + 1) + 1 = r - d by omega, ih (by omega), mul_zero] at hsq
          exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      simpa [Nat.sub_sub_self hgt.le] using hprop (r - j) le_rfl
  simpa only [a, iteratedDeriv_zero] using discrete_log_convex_ineq hk hjk ha_pos hrec

end LogConvexity

/-! ### 4. Full period-independent higher-order periodic Gagliardo–Nirenberg inequalities -/

section FullGagliardoNirenberg

private lemma zero_mean_iteratedDeriv {u : ℝ → ℝ} {L : ℝ} {j k : ℕ}
    (hjk : j < k) (hu_per : Function.Periodic u L) (hu_cd : ContDiff ℝ k u)
    (hu_mean : ∫ x in (0 : ℝ)..L, u x = 0) :
    ∫ x in (0 : ℝ)..L, iteratedDeriv j u x = 0 := by
  cases j with
  | zero => simpa [iteratedDeriv_zero] using hu_mean
  | succ j' =>
    exact integral_iteratedDeriv_succ_eq_zero hu_per
      (hu_cd.of_le (by exact_mod_cast (by omega : j' + 1 ≤ k)))

private lemma combine_logConvex_rpow {E K aj aj1 α β : ℝ} {j k : ℕ}
    (hE_nn : 0 ≤ E) (hK_nn : 0 ≤ K) (ha0 : 0 ≤ aj) (ha1 : 0 ≤ aj1) (hjk : j < k)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hj_le : aj ≤ E ^ (1 - (j : ℝ) / k) * K ^ ((j : ℝ) / k))
    (hjp1_le : aj1 ≤ E ^ (1 - ((j + 1 : ℕ) : ℝ) / k) * K ^ (((j + 1 : ℕ) : ℝ) / k))
    (hE_exp : 0 < α * (1 - (j : ℝ) / k) + β * (1 - ((j + 1 : ℕ) : ℝ) / k)) :
    aj ^ α * aj1 ^ β ≤
      E ^ (α * (1 - (j : ℝ) / k) + β * (1 - ((j + 1 : ℕ) : ℝ) / k)) *
        K ^ (α * ((j : ℝ) / k) + β * (((j + 1 : ℕ) : ℝ) / k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases hE0 : E = 0
  · have haj0 : aj = 0 := by
      have hexp : 0 < 1 - (j : ℝ) / k := sub_pos.mpr ((div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hjk))
      rw [hE0, Real.zero_rpow hexp.ne', zero_mul] at hj_le
      exact le_antisymm hj_le ha0
    rw [haj0, Real.zero_rpow hα.ne', zero_mul, hE0, Real.zero_rpow hE_exp.ne', zero_mul]
  by_cases hK0 : K = 0
  · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have h1 : aj ≤ E := by simpa using hj_le
        simpa [hK0] using Real.rpow_le_rpow ha0 h1 hα.le
      · have hexp : 0 < (j : ℝ) / k := div_pos (Nat.cast_pos.mpr hj_pos) hk_pos
        rw [hK0, Real.zero_rpow hexp.ne', mul_zero] at hj_le
        rw [le_antisymm hj_le ha0, Real.zero_rpow hα.ne', zero_mul]
        exact mul_nonneg (Real.rpow_nonneg hE_nn _) (Real.rpow_nonneg hK_nn _)
    · have hexp : 0 < ((j + 1 : ℕ) : ℝ) / k := by positivity
      rw [hK0, Real.zero_rpow hexp.ne', mul_zero] at hjp1_le
      rw [le_antisymm hjp1_le ha1, Real.zero_rpow hβ_pos.ne', mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hE_nn _) (Real.rpow_nonneg hK_nn _)
  have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
  have hK_pos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
  have h1 : aj ^ α ≤ (E ^ (1 - (j : ℝ) / k) * K ^ ((j : ℝ) / k)) ^ α :=
    Real.rpow_le_rpow ha0 hj_le hα.le
  have h2 : aj1 ^ β ≤
      (E ^ (1 - ((j + 1 : ℕ) : ℝ) / k) * K ^ (((j + 1 : ℕ) : ℝ) / k)) ^ β :=
    Real.rpow_le_rpow ha1 hjp1_le hβ
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg ha1 _) (Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg hE_nn _) (Real.rpow_nonneg hK_nn _)) _)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hE_nn _) (Real.rpow_nonneg hK_nn _),
    Real.mul_rpow (Real.rpow_nonneg hE_nn _) (Real.rpow_nonneg hK_nn _),
    ← Real.rpow_mul hE_nn, ← Real.rpow_mul hK_nn, ← Real.rpow_mul hE_nn, ← Real.rpow_mul hK_nn,
    mul_mul_mul_comm, ← Real.rpow_add hE_pos, ← Real.rpow_add hK_pos]
  congr 1 <;> congr 1 <;> ring

/-- **Full period-independent higher-order periodic Gagliardo–Nirenberg inequality
(constant `1`)**: for `L > 0`, `j < k`, `m ≥ 2`, and `L`-periodic `u ∈ C^k(ℝ, ℝ)` with
`∫₀^L u = 0`,
`(∫₀^L |u^(j)|^m)^{1/m} ≤ (∫₀^L u^2)^{(1 - j/k - 1/(2k) + 1/(mk))/2} *`
`(∫₀^L (u^(k))^2)^{(j/k + 1/(2k) - 1/(mk))/2}`. -/
theorem gagliardoNirenberg_periodic_zeroMean {u : ℝ → ℝ} {L m : ℝ} {j k : ℕ} (hL : 0 < L)
    (hjk : j < k) (hm : 2 ≤ m) (hu_per : Function.Periodic u L) (hu_cd : ContDiff ℝ k u)
    (hu_mean : ∫ x in (0 : ℝ)..L, u x = 0) :
    (∫ x in (0 : ℝ)..L, |iteratedDeriv j u x| ^ m) ^ ((1 : ℝ) / m) ≤
      (∫ x in (0 : ℝ)..L, u x ^ 2) ^
          ((1 : ℝ) / 2 * (1 - (j : ℝ) / k - 1 / (2 * k) + 1 / (m * k))) *
        (∫ x in (0 : ℝ)..L, iteratedDeriv k u x ^ 2) ^
          ((1 : ℝ) / 2 * ((j : ℝ) / k + 1 / (2 * k) - 1 / (m * k))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hbase := integral_abs_rpow_le_of_periodic_zeroMean hL hm
    (hu_per.iteratedDeriv j) (contDiff_iteratedDeriv_of_add_le hu_cd (by omega : j + 1 ≤ k))
    (zero_mean_iteratedDeriv hjk hu_per hu_cd hu_mean)
  rw [← iteratedDeriv_succ] at hbase
  let α : ℝ := (1 : ℝ) / 4 + 1 / (2 * m)
  let β : ℝ := (1 : ℝ) / 4 - 1 / (2 * m)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by
    dsimp [β]; rw [sub_nonneg, one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have hE_exp : 0 < α * (1 - (j : ℝ) / k) + β * (1 - ((j + 1 : ℕ) : ℝ) / k) := by
    have h1 : 0 < 1 - (j : ℝ) / k := sub_pos.mpr ((div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hjk))
    have h2 : 0 ≤ 1 - ((j + 1 : ℕ) : ℝ) / k :=
      sub_nonneg.mpr ((div_le_one hk_pos).mpr (by exact_mod_cast hjk))
    positivity
  have hcomb := combine_logConvex_rpow
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    hjk hα hβ (integral_iteratedDeriv_sq_le_rpow hL (by omega) hjk.le hu_per hu_cd)
    (integral_iteratedDeriv_sq_le_rpow hL (by omega) hjk hu_per hu_cd) hE_exp
  refine (hbase.trans hcomb).trans_eq ?_
  dsimp [α, β]; push_cast
  have hm_pos : 0 < m := by linarith
  congr 1 <;> congr 1 <;> [field_simp; field_simp] <;> ring

/-- **Period-independent higher-order periodic Sobolev `H^k ↪ C^j` embedding (constant `1`)**:
for `L > 0`, `j < k`, and `L`-periodic `u ∈ C^k(ℝ, ℝ)` with `∫₀^L u = 0`, every `x ∈ ℝ` satisfies
`|u^(j)(x)| ≤ (∫₀^L u^2)^{((1 - (j + 1/2)/k)/2)} * (∫₀^L (u^(k))^2)^{(((j + 1/2)/k)/2)}`. -/
theorem abs_iteratedDeriv_le_periodic_zeroMean {u : ℝ → ℝ} {L : ℝ} {j k : ℕ} (hL : 0 < L)
    (hjk : j < k) (hu_per : Function.Periodic u L) (hu_cd : ContDiff ℝ k u)
    (hu_mean : ∫ x in (0 : ℝ)..L, u x = 0) (x : ℝ) :
    |iteratedDeriv j u x| ≤
      (∫ s in (0 : ℝ)..L, u s ^ 2) ^ ((1 : ℝ) / 2 * (1 - ((j : ℝ) + 1 / 2) / k)) *
        (∫ s in (0 : ℝ)..L, iteratedDeriv k u s ^ 2) ^
          ((1 : ℝ) / 2 * (((j : ℝ) + 1 / 2) / k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsq := sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq hL (hu_per.iteratedDeriv j)
    (contDiff_iteratedDeriv_of_add_le hu_cd (by omega : j + 1 ≤ k))
    (zero_mean_iteratedDeriv hjk hu_per hu_cd hu_mean) x
  rw [← iteratedDeriv_succ] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Real.sqrt_nonneg _)] at hsqrt
  simp_rw [Real.sqrt_eq_rpow] at hsqrt
  rw [← Real.rpow_mul (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _),
    ← Real.rpow_mul (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)] at hsqrt
  norm_num at hsqrt
  have hE_exp : 0 < (1 : ℝ) / 4 * (1 - (j : ℝ) / k) +
      (1 : ℝ) / 4 * (1 - ((j + 1 : ℕ) : ℝ) / k) := by
    have h1 : 0 < 1 - (j : ℝ) / k := sub_pos.mpr ((div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hjk))
    have h2 : 0 ≤ 1 - ((j + 1 : ℕ) : ℝ) / k :=
      sub_nonneg.mpr ((div_le_one hk_pos).mpr (by exact_mod_cast hjk))
    positivity
  have hcomb := combine_logConvex_rpow
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    hjk (by norm_num) (by norm_num)
    (integral_iteratedDeriv_sq_le_rpow hL (by omega) hjk.le hu_per hu_cd)
    (integral_iteratedDeriv_sq_le_rpow hL (by omega) hjk hu_per hu_cd) hE_exp
  refine (hsqrt.trans hcomb).trans_eq ?_
  push_cast
  congr 1 <;> congr 1 <;> [field_simp; field_simp] <;> ring

end FullGagliardoNirenberg

/-! ### 5. Multilinear Hölder–Gagliardo–Nirenberg–Young inequalities -/

section MultilinearHolderYoung

private lemma rpow_mul_rpow_le_young {E K θ ε α : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hε : 0 < ε) :
    E ^ α * K ^ θ ≤
      ε * K + (1 - θ) * ((1 / θ) * ε) ^ (-θ / (1 - θ)) * E ^ (α / (1 - θ)) := by
  let p : ℝ := 1 / θ
  let q : ℝ := 1 / (1 - θ)
  have hp_gt : 1 < p := one_lt_one_div hθ0 hθ1
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hp_gt, by dsimp [p, q]; field_simp; ring⟩
  have hpε_pos : 0 < p * ε := mul_pos (by positivity) hε
  let aY : ℝ := (p * ε) ^ (1 / p) * K ^ θ
  let bY : ℝ := (p * ε) ^ (-1 / p) * E ^ α
  have hyoung := Real.young_inequality_of_nonneg (a := aY) (b := bY)
    (mul_nonneg (Real.rpow_nonneg hpε_pos.le _) (Real.rpow_nonneg hK _))
    (mul_nonneg (Real.rpow_nonneg hpε_pos.le _) (Real.rpow_nonneg hE _)) hpq
  have haYbY : aY * bY = E ^ α * K ^ θ := by
    dsimp [aY, bY]
    rw [mul_mul_mul_comm, ← Real.rpow_add hpε_pos, show (1 / p + -1 / p : ℝ) = 0 by ring,
      Real.rpow_zero, one_mul, mul_comm (K ^ θ)]
  have haYp : aY ^ p / p = ε * K := by
    dsimp [aY]
    rw [Real.mul_rpow (Real.rpow_nonneg hpε_pos.le _) (Real.rpow_nonneg hK _),
      ← Real.rpow_mul hpε_pos.le, ← Real.rpow_mul hK,
      one_div_mul_cancel hpq.ne_zero, Real.rpow_one,
      show θ * p = 1 by dsimp [p]; field_simp [hθ0.ne'], Real.rpow_one]
    field_simp [hpq.ne_zero]
  have hbYq : bY ^ q / q = (1 - θ) * ((1 / θ) * ε) ^ (-θ / (1 - θ)) * E ^ (α / (1 - θ)) := by
    dsimp [bY]
    rw [Real.mul_rpow (Real.rpow_nonneg hpε_pos.le _) (Real.rpow_nonneg hE _),
      ← Real.rpow_mul hpε_pos.le, ← Real.rpow_mul hE]
    have hq_inv : (1 : ℝ) / q = 1 - θ := by dsimp [q]; field_simp
    have hB : (-1 / p) * q = -θ / (1 - θ) := by dsimp [p, q]; field_simp
    have hD : α * q = α / (1 - θ) := by dsimp [q]; ring
    rw [div_eq_inv_mul, ← one_div, hq_inv, hB, hD, mul_assoc]
  rwa [haYbY, haYp, hbYq] at hyoung

/-- **Finite-product Hölder inequality on `[0, L]`**: for `m ≥ 1`, `L ≥ 0`, and functions
`f : Fin m → ℝ → ℝ` continuous on `[0, L]`,
`∫₀^L ∏ r, |f r x| ≤ ∏ r, (∫₀^L |f r x|^m)^{1/m}`. -/
theorem integral_prod_abs_le_prod_integral_rpow {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    {f : Fin m → ℝ → ℝ} (hf : ∀ r : Fin m, ContinuousOn (f r) (Set.Icc 0 L)) :
    ∫ x in (0 : ℝ)..L, ∏ r : Fin m, |f r x| ≤
      ∏ r : Fin m, (∫ x in (0 : ℝ)..L, |f r x| ^ (m : ℝ)) ^ ((1 : ℝ) / m) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let g : Fin m → ℝ → ℝ≥0∞ := fun r x ↦ ENNReal.ofReal (|f r x| ^ (m : ℝ))
  have hg_meas : ∀ r ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (g r) μ := fun r _ ↦ by
    have hc : ContinuousOn (fun x ↦ |f r x| ^ (m : ℝ)) (Set.Icc 0 L) :=
      (hf r).abs.rpow_const fun _ _ ↦ Or.inr hm_pos.le
    exact (hc.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).aemeasurable.ennreal_ofReal
  have hsum : ∑ _r : Fin m, ((1 : ℝ) / m) = 1 := by simp [hm_ne]
  have hlint := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ hg_meas hsum
    (fun _ _ ↦ by positivity)
  have hL_eq : (∫⁻ x, ∏ r : Fin m, g r x ^ ((1 : ℝ) / m) ∂μ) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..L, ∏ r : Fin m, |f r x|) := by
    have hprod_int : IntegrableOn (fun x ↦ ∏ r : Fin m, |f r x|) (Set.Ioc 0 L) volume := by
      have hprod_cont : ContinuousOn (fun x ↦ ∏ r : Fin m, |f r x|) (Set.Icc 0 L) := by
        fun_prop
      exact hprod_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hL, ofReal_integral_eq_lintegral_ofReal hprod_int
      (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    dsimp [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hm_ne, Real.rpow_one]
  have hR_eq : (∏ r : Fin m, (∫⁻ x, g r x ∂μ) ^ ((1 : ℝ) / m)) =
      ENNReal.ofReal (∏ r : Fin m, (∫ x in (0 : ℝ)..L, |f r x| ^ (m : ℝ)) ^ ((1 : ℝ) / m)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.rpow_nonneg
      (intervalIntegral.integral_nonneg hL fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr_int : IntegrableOn (fun x ↦ |f r x| ^ (m : ℝ)) (Set.Ioc 0 L) volume := by
      have hr_cont : ContinuousOn (fun x ↦ |f r x| ^ (m : ℝ)) (Set.Icc 0 L) :=
        (hf r).abs.rpow_const fun _ _ ↦ Or.inr hm_pos.le
      exact hr_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hg_eq : (∫⁻ x, g r x ∂μ) = ENNReal.ofReal (∫ x in (0 : ℝ)..L, |f r x| ^ (m : ℝ)) := by
      dsimp [g]
      rw [intervalIntegral.integral_of_le hL, ofReal_integral_eq_lintegral_ofReal hr_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hg_eq, ENNReal.ofReal_rpow_of_nonneg
      (intervalIntegral.integral_nonneg hL fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity)]
  rw [hL_eq, hR_eq] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg
    (intervalIntegral.integral_nonneg hL fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)).mp hlint

/-- **Multilinear Hölder–Gagliardo–Nirenberg–Young inequality (constant `1`)**: for `L > 0`,
`m ≥ 2`, `ε > 0`, `L`-periodic zero-mean `u ∈ C^k(ℝ, ℝ)`, and `idx : Fin m → ℕ` with
`∀ r, idx r < k`, letting `N := ∑ r, idx r` with `0 < 2 * N + m - 2 < 4 * k`,
`∫₀^L ∏ r, |u^(idx r)| ≤ ε ∫₀^L (u^(k))^2 + A * ((4k / (2N + m - 2)) * ε)^B * E^D`. -/
theorem integral_prod_iteratedDeriv_le_young {u : ℝ → ℝ} {L ε : ℝ} {m k : ℕ} (hL : 0 < L)
    (hm : 2 ≤ m) (hε : 0 < ε) (hu_per : Function.Periodic u L) (hu_cd : ContDiff ℝ k u)
    (hu_mean : ∫ x in (0 : ℝ)..L, u x = 0) (idx : Fin m → ℕ) (hidx : ∀ r : Fin m, idx r < k)
    (hN_pos : 0 < 2 * ((∑ r : Fin m, idx r : ℕ) : ℝ) + m - 2)
    (hN_lt : 2 * ((∑ r : Fin m, idx r : ℕ) : ℝ) + m - 2 < 4 * k) :
    let N : ℕ := ∑ r : Fin m, idx r
    let A : ℝ := (4 * (k : ℝ) - 2 * N - m + 2) / (4 * k)
    let B : ℝ := (2 - 2 * (N : ℝ) - m) / (4 * k - 2 * N - m + 2)
    let D : ℝ := (2 * (k : ℝ) * m - 2 * N - m + 2) / (4 * k - 2 * N - m + 2)
    let E : ℝ := ∫ x in (0 : ℝ)..L, u x ^ 2
    ∫ x in (0 : ℝ)..L, ∏ r : Fin m, |iteratedDeriv (idx r) u x| ≤
      ε * (∫ x in (0 : ℝ)..L, iteratedDeriv k u x ^ 2) +
        A * ((4 * (k : ℝ) / (2 * N + m - 2)) * ε) ^ B * E ^ D := by
  intro N A B D E
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hidx ⟨0, by omega⟩))
  have hm_real : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hden_pos : 0 < 4 * (k : ℝ) - 2 * N - m + 2 := by linarith
  have hA_pos : 0 < A := div_pos hden_pos (by positivity)
  have hD_pos : 0 < D := div_pos (by nlinarith) hden_pos
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  let K : ℝ := ∫ x in (0 : ℝ)..L, iteratedDeriv k u x ^ 2
  have hK_nn : 0 ≤ K := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hhold := integral_prod_abs_le_prod_integral_rpow (by omega : 1 ≤ m) hL.le
    (f := fun r x ↦ iteratedDeriv (idx r) u x)
    (fun r ↦ (hu_cd.continuous_iteratedDeriv (idx r)
      (by exact_mod_cast (hidx r).le)).continuousOn)
  let α : Fin m → ℝ := fun r ↦
    (1 : ℝ) / 2 * (1 - (idx r : ℝ) / k - 1 / (2 * k) + 1 / ((m : ℝ) * k))
  let β : Fin m → ℝ := fun r ↦
    (1 : ℝ) / 2 * ((idx r : ℝ) / k + 1 / (2 * k) - 1 / ((m : ℝ) * k))
  have hα_pos : ∀ r : Fin m, 0 < α r := fun r ↦ by
    dsimp [α]
    have h1 : (idx r : ℝ) + 1 ≤ k := by exact_mod_cast hidx r
    have h2 : 1 / (2 * (k : ℝ)) ≤ 1 - (idx r : ℝ) / k := by
      rw [le_sub_iff_add_le]
      calc 1 / (2 * (k : ℝ)) + (idx r : ℝ) / k ≤ 1 / (k : ℝ) + (idx r : ℝ) / k := by
            gcongr; linarith
        _ = ((idx r : ℝ) + 1) / k := by ring
        _ ≤ 1 := (div_le_one hk_pos).mpr h1
    linarith [show (0 : ℝ) < 1 / ((m : ℝ) * k) by positivity]
  have hgn_prod : ∏ r : Fin m,
      (∫ x in (0 : ℝ)..L, |iteratedDeriv (idx r) u x| ^ (m : ℝ)) ^ ((1 : ℝ) / m) ≤
      (∏ r : Fin m, E ^ α r) * (∏ r : Fin m, K ^ β r) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun r _ ↦ Real.rpow_nonneg
      (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      fun r _ ↦ gagliardoNirenberg_periodic_zeroMean hL (hidx r) hm_real hu_per hu_cd hu_mean
  have hlhs_le := hhold.trans hgn_prod
  have hrhs_nn : 0 ≤ A * ((4 * (k : ℝ) / (2 * N + m - 2)) * ε) ^ B * E ^ D :=
    mul_nonneg (mul_nonneg hA_pos.le (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg hE_nn _)
  by_cases hE0 : E = 0
  · have hEprod0 : ∏ r : Fin m, E ^ α r = 0 := by
      have r0 : Fin m := ⟨0, by omega⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hE0, (hα_pos r0).ne'])
    rw [hEprod0, zero_mul] at hlhs_le
    rw [hE0, Real.zero_rpow hD_pos.ne', mul_zero, add_zero]
    exact hlhs_le.trans (mul_nonneg hε.le hK_nn)
  have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
  have hsum_β : ∑ r : Fin m, β r = (2 * (N : ℝ) + m - 2) / (4 * k) := by
    dsimp [β, N]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, Nat.cast_sum]
    field_simp; ring
  have hsum_α : ∑ r : Fin m, α r = (2 * (k : ℝ) * m - 2 * N - m + 2) / (4 * k) := by
    dsimp [α, N]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, Nat.cast_sum]
    field_simp; ring
  by_cases hK0 : K = 0
  · have hr_pos : ∃ r : Fin m, 0 < β r := by
      by_contra hnot
      push Not at hnot
      have h0 : ∑ r : Fin m, β r ≤ 0 := Finset.sum_nonpos fun r _ ↦ hnot r
      have : 0 < ∑ r : Fin m, β r := by rw [hsum_β]; exact div_pos hN_pos (by positivity)
      linarith
    obtain ⟨r₀, hr₀⟩ := hr_pos
    have hKprod0 : ∏ r : Fin m, K ^ β r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hK0, hr₀.ne'])
    rw [hKprod0, mul_zero] at hlhs_le
    exact hlhs_le.trans (add_nonneg (mul_nonneg hε.le hK_nn) hrhs_nn)
  have hK_pos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
  rw [← Real.rpow_sum_of_pos hE_pos α Finset.univ, ← Real.rpow_sum_of_pos hK_pos β Finset.univ,
    hsum_α, hsum_β] at hlhs_le
  let θ : ℝ := (2 * (N : ℝ) + m - 2) / (4 * k)
  have hθ0 : 0 < θ := div_pos hN_pos (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr hN_lt
  have hy := rpow_mul_rpow_le_young (E := E) (K := K) (θ := θ) hE_nn hK_nn hθ0 hθ1 hε
    (α := (2 * (k : ℝ) * m - 2 * N - m + 2) / (4 * k))
  refine (hlhs_le.trans hy).trans_eq ?_
  have h4k_ne : (4 * (k : ℝ)) ≠ 0 := by positivity
  have hden_ne : 4 * (k : ℝ) - 2 * N - m + 2 ≠ 0 := hden_pos.ne'
  have h1θ_ne : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ1.ne'
  have h1 : 1 - θ = A := by dsimp [θ, A]; field_simp [h4k_ne]; ring
  have h2 : 1 / θ = 4 * (k : ℝ) / (2 * N + m - 2) := by dsimp [θ]; rw [one_div_div]
  have h3 : -θ / (1 - θ) = B := by
    rw [div_eq_div_iff h1θ_ne hden_ne]; dsimp [θ, B]; field_simp [h4k_ne]; ring
  have h4 : (2 * (k : ℝ) * m - 2 * N - m + 2) / (4 * k) / (1 - θ) = D := by
    rw [div_eq_div_iff h1θ_ne hden_ne]; dsimp [θ, D]; field_simp [h4k_ne]; ring
  rw [h4, h3, h2, h1]

/-- **Quartic Hölder–Gagliardo–Nirenberg–Young specialization** (`m = 4`, `k = n + 1`,
`i₁ + i₂ + i₃ = n`, `i₄ = n`, `N = 2n`):
`∫₀^L |u^(i₁) u^(i₂) u^(i₃) u^(n)| ≤ ε ∫₀^L (u^(n+1))^2 +`
`(1/(2n+2)) (((2n+2)/(2n+1)) ε)^{-(2n+1)} E^{2n+3}`. -/
theorem integral_abs_mul_four_iteratedDeriv_le {u : ℝ → ℝ} {L ε : ℝ} {i₁ i₂ i₃ n : ℕ}
    (hL : 0 < L) (hε : 0 < ε) (hu_per : Function.Periodic u L)
    (hu_cd : ContDiff ℝ (n + 1 : ℕ) u) (hu_mean : ∫ x in (0 : ℝ)..L, u x = 0)
    (hi : i₁ + i₂ + i₃ = n) :
    ∫ x in (0 : ℝ)..L,
        |iteratedDeriv i₁ u x * iteratedDeriv i₂ u x *
          iteratedDeriv i₃ u x * iteratedDeriv n u x| ≤
      ε * (∫ x in (0 : ℝ)..L, iteratedDeriv (n + 1) u x ^ 2) +
        (1 / (2 * (n : ℝ) + 2)) *
          (((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) * ε) ^ (-(2 * (n : ℝ) + 1)) *
          (∫ x in (0 : ℝ)..L, u x ^ 2) ^ (2 * n + 3) := by
  let idx : Fin 4 → ℕ := ![i₁, i₂, i₃, n]
  have hidx : ∀ r : Fin 4, idx r < n + 1 := fun r ↦ by fin_cases r <;> dsimp [idx] <;> omega
  have hN : ∑ r : Fin 4, idx r = 2 * n := by simp [idx, Fin.sum_univ_four]; omega
  have hgn := integral_prod_iteratedDeriv_le_young hL (m := 4) (k := n + 1) (by omega) hε
    hu_per hu_cd hu_mean idx hidx (by rw [hN]; push_cast; linarith)
    (by rw [hN]; push_cast; linarith)
  dsimp only at hgn; rw [hN] at hgn
  have hlhs : ∫ x in (0 : ℝ)..L,
      |iteratedDeriv i₁ u x * iteratedDeriv i₂ u x *
        iteratedDeriv i₃ u x * iteratedDeriv n u x| =
      ∫ x in (0 : ℝ)..L, ∏ r : Fin 4, |iteratedDeriv (idx r) u x| :=
    intervalIntegral.integral_congr fun x _ ↦ by
      simp [idx, Fin.prod_univ_four, abs_mul, mul_assoc]
  rw [hlhs]
  refine hgn.trans_eq ?_
  have hden : 4 * ((n + 1 : ℕ) : ℝ) - 2 * ((2 * n : ℕ) : ℝ) - (4 : ℕ) + 2 = 2 := by
    push_cast; ring
  have hA : (4 * ((n + 1 : ℕ) : ℝ) - 2 * ((2 * n : ℕ) : ℝ) - (4 : ℕ) + 2) /
      (4 * ((n + 1 : ℕ) : ℝ)) = 1 / (2 * (n : ℝ) + 2) := by
    rw [hden]; push_cast; field_simp; ring
  have hC : 4 * ((n + 1 : ℕ) : ℝ) / (2 * ((2 * n : ℕ) : ℝ) + (4 : ℕ) - 2) =
      (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) := by
    rw [show (2 * ((2 * n : ℕ) : ℝ) + (4 : ℕ) - 2) = 4 * (n : ℝ) + 2 by push_cast; ring]
    push_cast; field_simp; ring
  have hB : (2 - 2 * ((2 * n : ℕ) : ℝ) - (4 : ℕ)) /
      (4 * ((n + 1 : ℕ) : ℝ) - 2 * ((2 * n : ℕ) : ℝ) - (4 : ℕ) + 2) =
      -(2 * (n : ℝ) + 1) := by rw [hden]; push_cast; ring
  have hD : (2 * ((n + 1 : ℕ) : ℝ) * (4 : ℕ) - 2 * ((2 * n : ℕ) : ℝ) - (4 : ℕ) + 2) /
      (4 * ((n + 1 : ℕ) : ℝ) - 2 * ((2 * n : ℕ) : ℝ) - (4 : ℕ) + 2) =
      ((2 * n + 3 : ℕ) : ℝ) := by rw [hden]; push_cast; ring
  rw [hA, hC, hB, hD, Real.rpow_natCast]

/-- **Quadratic Hölder–Gagliardo–Nirenberg–Young specialization** (`m = 2`, `k = n + 1`,
`n ≥ 1`): without any zero-mean assumption on `u`,
`∫₀^L (u^(n))^2 ≤ ε ∫₀^L (u^(n+1))^2 + (1/(n+1)) (((n+1)/n) ε)^{-n} ∫₀^L u^2`. -/
theorem integral_iteratedDeriv_sq_le_young {u : ℝ → ℝ} {L ε : ℝ} {n : ℕ} (hL : 0 < L)
    (hn : 1 ≤ n) (hε : 0 < ε) (hu_per : Function.Periodic u L)
    (hu_cd : ContDiff ℝ (n + 1 : ℕ) u) :
    ∫ x in (0 : ℝ)..L, iteratedDeriv n u x ^ 2 ≤
      ε * (∫ x in (0 : ℝ)..L, iteratedDeriv (n + 1) u x ^ 2) +
        (1 / ((n : ℝ) + 1)) * ((((n : ℝ) + 1) / n) * ε) ^ (-(n : ℝ)) *
          (∫ x in (0 : ℝ)..L, u x ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  let E : ℝ := ∫ x in (0 : ℝ)..L, u x ^ 2
  let K : ℝ := ∫ x in (0 : ℝ)..L, iteratedDeriv (n + 1) u x ^ 2
  have hlk := integral_iteratedDeriv_sq_le_rpow hL (by omega : 1 ≤ n + 1) (by omega : n ≤ n + 1)
    hu_per hu_cd
  let θ : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hθ0 : 0 < θ := div_pos hn_pos hn1_pos
  have hθ1 : θ < 1 := (div_lt_one hn1_pos).mpr (by linarith)
  have hy := rpow_mul_rpow_le_young (E := E) (K := K) (θ := θ)
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _) hθ0 hθ1 hε (α := 1 - θ)
  have hlk' : ∫ x in (0 : ℝ)..L, iteratedDeriv n u x ^ 2 ≤ E ^ (1 - θ) * K ^ θ := by
    simpa [E, K, θ] using hlk
  refine (hlk'.trans hy).trans_eq ?_
  have h1 : 1 - θ = 1 / ((n : ℝ) + 1) := by dsimp [θ]; field_simp; ring
  have h2 : 1 / θ = ((n : ℝ) + 1) / n := by dsimp [θ]; field_simp
  have h3 : -θ / (1 - θ) = -(n : ℝ) := by dsimp [θ]; field_simp; ring
  have h4 : (1 - θ) / (1 - θ) = 1 := div_self (sub_ne_zero.mpr hθ1.ne')
  rw [h4, h3, h2, h1, Real.rpow_one]

end MultilinearHolderYoung

/-! ### 6. Barbalat's lemmas and smooth convergence transfer -/

section Barbalat

/-- **Barbalat's lemma (forward, uniform continuity form)**: if `f : ℝ → ℝ` is nonnegative and
uniformly continuous on `[a, ∞)` with uniformly bounded integrals `∫ τ in a..t, f τ ≤ B` for
`t ≥ a`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_atTop_of_uniformContinuousOn_of_integral_le {f : ℝ → ℝ} {a : ℝ}
    (hf_nn : ∀ t ≥ a, 0 ≤ f t) (hf_uc : UniformContinuousOn f (Set.Ici a))
    (hf_bd : ∃ B : ℝ, ∀ t ≥ a, ∫ τ in a..t, f τ ≤ B) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hf_bd
  let I : ℝ → ℝ := fun t ↦ ∫ τ in a..t, f τ
  have hI_bdd : BddAbove (I '' Set.Ici a) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
  have hI_ne : (I '' Set.Ici a).Nonempty := ⟨I a, a, le_rfl, rfl⟩
  let S : ℝ := sSup (I '' Set.Ici a)
  have hf_cont : ContinuousOn f (Set.Ici a) := hf_uc.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨T, hTa, rfl⟩, hTS⟩ := exists_lt_of_lt_csSup hI_ne
    (sub_lt_self S (by positivity : 0 < ε * δ / 4))
  refine ⟨T, fun t ht ↦ ?_⟩
  have hta : a ≤ t := hTa.trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn t hta)]
  by_contra hge
  push Not at hge
  have hsub_t : Set.Icc t (t + δ / 2) ⊆ Set.Ici a := fun _ hx ↦ hta.trans hx.1
  have hint_aT : IntervalIntegrable f volume a T :=
    (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hTa
  have hint_Tt : IntervalIntegrable f volume T t :=
    (hf_cont.mono (fun _ hx ↦ hTa.trans hx.1 : Set.Icc T t ⊆ Set.Ici a)).intervalIntegrable_of_Icc
      ht
  have hint_td : IntervalIntegrable f volume t (t + δ / 2) :=
    (hf_cont.mono hsub_t).intervalIntegrable_of_Icc (by linarith)
  have hI_split : I (t + δ / 2) = I T + (∫ τ in T..t, f τ) + ∫ τ in t..(t + δ / 2), f τ := by
    dsimp [I]
    rw [intervalIntegral.integral_add_adjacent_intervals hint_aT hint_Tt,
      intervalIntegral.integral_add_adjacent_intervals (hint_aT.trans hint_Tt) hint_td]
  have hTt_nn : 0 ≤ ∫ τ in T..t, f τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ hf_nn τ (hTa.trans hτ.1)
  have hlb : ε * δ / 4 ≤ ∫ τ in t..(t + δ / 2), f τ := by
    have hconst : ∫ _ in t..(t + δ / 2), (ε / 2 : ℝ) = ε * δ / 4 := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_td
      fun τ hτ ↦ ?_
    have hdist : dist τ t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]; linarith [hτ.2]
    have hdiff := huc τ (hsub_t hτ) t hta hdist
    rw [Real.dist_eq] at hdiff
    linarith [(abs_lt.mp hdiff).1]
  have hle_S : I (t + δ / 2) ≤ S :=
    le_csSup hI_bdd ⟨t + δ / 2, Set.mem_Ici.mpr (by linarith), rfl⟩
  linarith

/-- **Barbalat's lemma (forward, bounded-derivative form)**: if `f : ℝ → ℝ` is nonnegative,
differentiable on `[a, ∞)` with `|f' t| ≤ M`, and `∫ τ in a..t, f τ ≤ B` for `t ≥ a`, then
`f t → 0` as `t → +∞`. -/
theorem tendsto_zero_atTop_of_abs_deriv_le_of_integral_le {f : ℝ → ℝ} {a M : ℝ}
    (hf_nn : ∀ t ≥ a, 0 ≤ f t) (hf_diff : ∀ t ≥ a, DifferentiableAt ℝ f t)
    (hf_deriv : ∀ t ≥ a, |deriv f t| ≤ M)
    (hf_bd : ∃ B : ℝ, ∀ t ≥ a, ∫ τ in a..t, f τ ≤ B) :
    Tendsto f atTop (𝓝 0) := by
  have huc : UniformContinuousOn f (Set.Ici a) :=
    (Convex.lipschitzOnWith_of_nnNorm_deriv_le hf_diff (fun t ht ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right _ _), coe_nnNorm,
        Real.norm_eq_abs]
      exact (hf_deriv t ht).trans (le_max_left _ _)) (convex_Ici a)).uniformContinuousOn
  exact tendsto_zero_atTop_of_uniformContinuousOn_of_integral_le hf_nn huc hf_bd

/-- **Barbalat's lemma (backward, uniform continuity form)**: if `f : ℝ → ℝ` is nonnegative and
uniformly continuous on `(-∞, b]` with uniformly bounded integrals `∫ τ in t..b, f τ ≤ B` for
`t ≤ b`, then `f t → 0` as `t → -∞`. -/
theorem tendsto_zero_atBot_of_uniformContinuousOn_of_integral_le {f : ℝ → ℝ} {b : ℝ}
    (hf_nn : ∀ t ≤ b, 0 ≤ f t) (hf_uc : UniformContinuousOn f (Set.Iic b))
    (hf_bd : ∃ B : ℝ, ∀ t ≤ b, ∫ τ in t..b, f τ ≤ B) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨B, hB⟩ := hf_bd
  have huc_neg : UniformContinuousOn (fun t ↦ f (-t)) (Set.Ici (-b)) :=
    hf_uc.comp uniformContinuous_neg.uniformContinuousOn fun t ht ↦ by
      change -t ≤ b; linarith [Set.mem_Ici.mp ht]
  have hbd_neg : ∃ B : ℝ, ∀ t ≥ -b, ∫ τ in (-b)..t, f (-τ) ≤ B :=
    ⟨B, fun t ht ↦ by rw [intervalIntegral.integral_comp_neg]; simpa using hB (-t) (by linarith)⟩
  have htop := tendsto_zero_atTop_of_uniformContinuousOn_of_integral_le
    (fun t ht ↦ hf_nn (-t) (by linarith)) huc_neg hbd_neg
  simpa [Function.comp_def] using htop.comp tendsto_neg_atBot_atTop

/-- **Barbalat's lemma (backward, bounded-derivative form)**: if `f : ℝ → ℝ` is nonnegative,
differentiable on `(-∞, b]` with `|f' t| ≤ M`, and `∫ τ in t..b, f τ ≤ B` for `t ≤ b`, then
`f t → 0` as `t → -∞`. -/
theorem tendsto_zero_atBot_of_abs_deriv_le_of_integral_le {f : ℝ → ℝ} {b M : ℝ}
    (hf_nn : ∀ t ≤ b, 0 ≤ f t) (hf_diff : ∀ t ≤ b, DifferentiableAt ℝ f t)
    (hf_deriv : ∀ t ≤ b, |deriv f t| ≤ M)
    (hf_bd : ∃ B : ℝ, ∀ t ≤ b, ∫ τ in t..b, f τ ≤ B) :
    Tendsto f atBot (𝓝 0) := by
  have huc : UniformContinuousOn f (Set.Iic b) :=
    (Convex.lipschitzOnWith_of_nnNorm_deriv_le hf_diff (fun t ht ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right _ _), coe_nnNorm,
        Real.norm_eq_abs]
      exact (hf_deriv t ht).trans (le_max_left _ _)) (convex_Iic b)).uniformContinuousOn
  exact tendsto_zero_atBot_of_uniformContinuousOn_of_integral_le hf_nn huc hf_bd

/-- **Smooth convergence transfer with varying period**: if along a filter `l`, a family
`u t : ℝ → ℝ` is eventually `L t`-periodic (`0 < L t`), `C^{n+1}`, zero-mean, with uniformly
bounded `H^{n+1}` seminorm `∫₀^{L t} (u^(n+1))^2 ≤ M`, and `∫₀^{L t} (u t)^2 → 0`, then
`⨆ x, |iteratedDeriv n (u t) x| → 0`. -/
theorem tendsto_sup_abs_iteratedDeriv_zero_of_energy_tendsto_zero {ι : Type*} {u : ι → ℝ → ℝ}
    {L : ι → ℝ} {l : Filter ι} (n : ℕ) {M : ℝ} (hL : ∀ᶠ t in l, 0 < L t)
    (hu_per : ∀ᶠ t in l, Function.Periodic (u t) (L t))
    (hu_cd : ∀ᶠ t in l, ContDiff ℝ (n + 1 : ℕ) (u t))
    (hu_mean : ∀ᶠ t in l, ∫ x in (0 : ℝ)..L t, u t x = 0)
    (hu_bd : ∀ᶠ t in l, ∫ x in (0 : ℝ)..L t, iteratedDeriv (n + 1) (u t) x ^ 2 ≤ M)
    (hu_L2 : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..L t, u t x ^ 2) l (𝓝 0)) :
    Tendsto (fun t ↦ ⨆ x : ℝ, |iteratedDeriv n (u t) x|) l (𝓝 0) := by
  let θ₀ : ℝ := (1 : ℝ) / 2 * (1 - ((n : ℝ) + 1 / 2) / (n + 1 : ℕ))
  let θ₁ : ℝ := (1 : ℝ) / 2 * (((n : ℝ) + 1 / 2) / (n + 1 : ℕ))
  have hθ₀_pos : 0 < θ₀ := by
    dsimp [θ₀]; push_cast
    rw [mul_pos_iff_of_pos_left (by norm_num), sub_pos, div_lt_one (by positivity)]
    linarith
  have hθ₁_nn : 0 ≤ θ₁ := by dsimp [θ₁]; positivity
  let C : ℝ := (max M 0) ^ θ₁
  have hle_ev : ∀ᶠ t in l, 0 ≤ (⨆ x : ℝ, |iteratedDeriv n (u t) x|) ∧
      (⨆ x : ℝ, |iteratedDeriv n (u t) x|) ≤ (∫ x in (0 : ℝ)..L t, u t x ^ 2) ^ θ₀ * C := by
    filter_upwards [hL, hu_per, hu_cd, hu_mean, hu_bd] with t htL htper htcd htmean htbd
    have hpt : ∀ x : ℝ, |iteratedDeriv n (u t) x| ≤
        (∫ s in (0 : ℝ)..L t, u t s ^ 2) ^ θ₀ * C := fun x ↦ by
      have hgn := abs_iteratedDeriv_le_periodic_zeroMean htL (Nat.lt_succ_self n)
        htper htcd htmean x
      refine hgn.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
        (intervalIntegral.integral_nonneg htL.le fun _ _ ↦ sq_nonneg _) _))
      exact Real.rpow_le_rpow
        (intervalIntegral.integral_nonneg htL.le fun _ _ ↦ sq_nonneg _)
        (htbd.trans (le_max_left _ _)) hθ₁_nn
    have hbdd : BddAbove (Set.range fun x : ℝ ↦ |iteratedDeriv n (u t) x|) :=
      ⟨_, Set.forall_mem_range.mpr hpt⟩
    exact ⟨(abs_nonneg _).trans (le_ciSup hbdd 0), ciSup_le hpt⟩
  have hlim_rhs : Tendsto (fun t ↦ (∫ x in (0 : ℝ)..L t, u t x ^ 2) ^ θ₀ * C) l (𝓝 0) := by
    have hpow : Tendsto (fun t ↦ (∫ x in (0 : ℝ)..L t, u t x ^ 2) ^ θ₀) l (𝓝 ((0 : ℝ) ^ θ₀)) :=
      (Real.continuous_rpow_const hθ₀_pos.le).continuousAt.tendsto.comp hu_L2
    rw [Real.zero_rpow hθ₀_pos.ne'] at hpow
    simpa using hpow.mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)

/-- **Uniform pointwise `C^n` convergence transfer**: under the hypotheses of
`PeriodicSobolev.tendsto_sup_abs_iteratedDeriv_zero_of_energy_tendsto_zero`, for every `ε > 0`,
eventually `|iteratedDeriv n (u t) x| < ε` uniformly for all `x : ℝ`. -/
theorem eventually_forall_abs_iteratedDeriv_lt_of_energy_tendsto_zero {ι : Type*}
    {u : ι → ℝ → ℝ} {L : ι → ℝ} {l : Filter ι} (n : ℕ) {M : ℝ} (hL : ∀ᶠ t in l, 0 < L t)
    (hu_per : ∀ᶠ t in l, Function.Periodic (u t) (L t))
    (hu_cd : ∀ᶠ t in l, ContDiff ℝ (n + 1 : ℕ) (u t))
    (hu_mean : ∀ᶠ t in l, ∫ x in (0 : ℝ)..L t, u t x = 0)
    (hu_bd : ∀ᶠ t in l, ∫ x in (0 : ℝ)..L t, iteratedDeriv (n + 1) (u t) x ^ 2 ≤ M)
    (hu_L2 : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..L t, u t x ^ 2) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ x : ℝ, |iteratedDeriv n (u t) x| < ε := by
  have hsup := tendsto_sup_abs_iteratedDeriv_zero_of_energy_tendsto_zero n hL hu_per hu_cd
    hu_mean hu_bd hu_L2
  have hlt := hsup.eventually (gt_mem_nhds hε)
  filter_upwards [hL, hu_per, hu_cd, hu_mean, hlt] with t htL htper htcd htmean hsup_lt x
  have hbdd : BddAbove (Set.range fun y : ℝ ↦ |iteratedDeriv n (u t) y|) :=
    ⟨_, Set.forall_mem_range.mpr
      (abs_iteratedDeriv_le_periodic_zeroMean htL (Nat.lt_succ_self n) htper htcd htmean)⟩
  exact (le_ciSup hbdd x).trans_lt hsup_lt

end Barbalat

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Canonical zero-mean `L`-periodic sine wave `x ↦ Real.sin (2 * Real.pi * x / L)`. -/
def periodicSinWave (L x : ℝ) : ℝ := Real.sin (2 * Real.pi * x / L)

@[simp] theorem periodicSinWave_apply (L x : ℝ) :
    periodicSinWave L x = Real.sin (2 * Real.pi * x / L) := by rfl

/-- `periodicSinWave L` is `L`-periodic for `0 < L`. -/
theorem periodicSinWave_periodic {L : ℝ} (hL : 0 < L) :
    Function.Periodic (periodicSinWave L) L := fun x ↦ by
  rw [periodicSinWave_apply, periodicSinWave_apply,
    show 2 * Real.pi * (x + L) / L = 2 * Real.pi * x / L + 2 * Real.pi by field_simp [hL.ne'],
    Real.sin_add_two_pi]

/-- `periodicSinWave L` is `C^k` for every `k : ℕ`. -/
theorem contDiff_periodicSinWave (L : ℝ) (k : ℕ) : ContDiff ℝ k (periodicSinWave L) := by
  change ContDiff ℝ k fun x : ℝ ↦ Real.sin (2 * Real.pi * x / L)
  fun_prop

/-- `periodicSinWave L` has zero mean over `[0, L]` for `0 < L`. -/
theorem integral_periodicSinWave_eq_zero {L : ℝ} (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, periodicSinWave L x = 0 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
    (f := fun x ↦ -(L / (2 * Real.pi)) * Real.cos (2 * Real.pi * x / L))
    (fun x _ ↦ by
      have hlin : HasDerivAt (fun t ↦ 2 * Real.pi * t / L) (2 * Real.pi / L) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
      refine ((hlin.cos).const_mul (-(L / (2 * Real.pi)))).congr_deriv ?_
      rw [periodicSinWave_apply]
      field_simp [hL.ne', Real.pi_ne_zero])
    ((contDiff_periodicSinWave L 1).continuous.intervalIntegrable 0 L)
  rw [hftc]
  simp [mul_div_cancel_right₀ _ hL.ne', Real.cos_two_pi]

/-- `periodicSinWave L` has strictly positive `L^2` integral over `[0, L]` for `0 < L`. -/
theorem integral_periodicSinWave_sq_pos {L : ℝ} (hL : 0 < L) :
    0 < ∫ x in (0 : ℝ)..L, periodicSinWave L x ^ 2 := by
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (continuousOn_const (c := (0 : ℝ)))
    ((contDiff_periodicSinWave L 0).continuous.pow 2).continuousOn
    (fun x _ ↦ sq_nonneg _)
    ⟨L / 4, ⟨by linarith, by linarith⟩, by
      rw [Pi.pow_apply, periodicSinWave_apply, show 2 * Real.pi * (L / 4) / L = Real.pi / 2 by
        field_simp [hL.ne']; ring, Real.sin_pi_div_two]
      norm_num⟩
  simpa using hlt

/-- Sharpness witness showing necessity of the zero-mean hypothesis in
`PeriodicSobolev.sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq`: the constant function `1` is
`1`-periodic and `C¹`, yet violates `(u 0)^2 ≤ √(∫₀¹ u^2) √(∫₀¹ (u')^2)`. -/
theorem not_sq_le_sqrt_integral_sq_mul_sqrt_integral_deriv_sq_const_one :
    let u : ℝ → ℝ := fun _ ↦ 1
    Function.Periodic u 1 ∧ ContDiff ℝ 1 u ∧
      ¬ (u 0 ^ 2 ≤ Real.sqrt (∫ s in (0 : ℝ)..1, u s ^ 2) *
        Real.sqrt (∫ s in (0 : ℝ)..1, deriv u s ^ 2)) := by
  refine ⟨fun _ ↦ rfl, contDiff_const, ?_⟩
  simp

/-- Positive Barbalat witness: `t ↦ Real.exp (-t)` satisfies the hypotheses of
`PeriodicSobolev.tendsto_zero_atTop_of_abs_deriv_le_of_integral_le` on `[0, ∞)` with `M = 1`,
`B = 1` and converges to `0` at `+∞`. -/
theorem tendsto_zero_atTop_exp_neg_via_barbalat :
    Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) := by
  refine tendsto_zero_atTop_of_abs_deriv_le_of_integral_le (a := 0) (M := 1)
    (fun t _ ↦ (Real.exp_pos _).le)
    (fun t _ ↦ (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).differentiableAt))
    (fun t ht ↦ ?_) ⟨1, fun t ht ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    rw [hd.deriv, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hderiv : ∀ s, HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-s)) s := fun s ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      exact hd.neg.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ hderiv s) ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)
    rw [hftc, neg_zero, Real.exp_zero]
    linarith [Real.exp_pos (-t)]

/-- Negative Barbalat witness showing necessity of the uniform integral bound: the constant
function `1` is nonnegative and uniformly continuous on `[0, ∞)`, yet has unbounded integrals
and fails to vanish at `+∞`. -/
theorem not_integral_le_const_one_Ici :
    let f : ℝ → ℝ := fun _ ↦ 1
    (∀ t ≥ (0 : ℝ), 0 ≤ f t) ∧ UniformContinuousOn f (Set.Ici (0 : ℝ)) ∧
      (¬ ∃ B : ℝ, ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, f τ ≤ B) ∧
      ¬ Tendsto f atTop (𝓝 0) := by
  refine ⟨fun _ _ ↦ zero_le_one, uniformContinuous_const.uniformContinuousOn, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    have h := hB (max B 0 + 1) (by positivity)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
    linarith [le_max_left B 0]
  · intro hlim
    have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at h0

end Witnesses

end PeriodicSobolev
