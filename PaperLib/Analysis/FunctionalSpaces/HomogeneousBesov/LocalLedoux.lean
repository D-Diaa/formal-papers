/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Ledoux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Seregin–Zhou Local Improved Gagliardo–Nirenberg Inequality and Witnesses

Building on Ledoux's global inequality and Schwartz multiplier boundedness on `\dot{B}^{-1}_{∞,∞}`
from `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Ledoux`, this module establishes:

1. **Low-frequency `L^∞` control from vanishing realization:** any `u ∈ \dot{B}^{-1}_{∞,∞}(E; F)`
   whose low-frequency cutoffs `\dot{S}_{-k} u → 0` in `𝓢'(E, F)` as `k → ∞` satisfies
   `‖\dot{S}_N u‖_∞ ≤ 2 · 2^N · ‖u‖_{\dot{B}^{-1}_{∞,∞}}` for all `N : ℤ`, and this control is
   preserved uniformly under translation and critical dilation `u ↦ r • D_r (T_{x₀} u)`.
2. **Seregin–Zhou local improved Gagliardo–Nirenberg inequality** on arbitrary concentric balls
   `B_r(x₀) ⊆ B_{2r}(x₀)` with a scale- and translation-invariant constant `C > 0` depending only on
   `(E, φ)`, together with global `L²`, real scalar, and real Euclidean vector specializations.
3. **Non-vacuity and sharpness witnesses:** a Gaussian positive witness showing all factors in
   Ledoux's inequality are simultaneously strictly positive, and a nonzero constant counterexample
   showing the low-frequency realization hypothesis in the local inequality is essential.

## Main declarations

* `TemperedDistribution.tendsto_homLowFreqCutoff_neg_zero_of_norm_le`
* `TemperedDistribution.exists_homLowFreqCutoff_eq_and_norm_le_of_tendsto_zero`
* `TemperedDistribution.exists_local_ledoux_inequality`
* `TemperedDistribution.exists_local_ledoux_inequality_of_memLp_two`
* `TemperedDistribution.exists_local_ledoux_inequality_real`
* `TemperedDistribution.exists_local_ledoux_inequality_euclideanReal`
* `TemperedDistribution.exists_ledoux_positive_witness`
* `TemperedDistribution.exists_local_ledoux_sharpness_witness`
-/

@[expose] public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap LineDeriv

namespace TemperedDistribution

/-! ### Low-frequency `L^∞` control from vanishing realization and critical scaling -/

section LowFreqScaling

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_bump_zpow (φ : ContDiffBump (0 : E)) (m : ℤ) :
    (fun ξ : E ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
  ((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero m two_ne_zero))).comp_left
    Complex.ofReal_zero).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))

/-- Uniform dyadic `L^∞` bounds `‖\dot{S}_J u‖_∞ ≤ B · 2^J` imply the low-frequency vanishing
condition `\dot{S}_{-k} u → 0` in `𝓢'(E, F)` as `k → ∞`. -/
theorem tendsto_homLowFreqCutoff_neg_zero_of_norm_le [CompleteSpace F]
    {φ : ContDiffBump (0 : E)} {u : 𝓢'(E, F)} {B : ℝ}
    (hlow : ∀ J : ℤ, ∃ h : Lp F ∞ (volume : Measure E),
      homLowFreqCutoff F φ J u = h ∧ ‖h‖ ≤ B * (2 : ℝ) ^ J) :
    Tendsto (fun k : ℕ ↦ homLowFreqCutoff F φ (-(k : ℤ)) u) atTop (𝓝 0) := by
  choose h hh hhn using hlow
  have hnorm : Tendsto (fun k : ℕ ↦ ‖h (-(k : ℤ))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hhn (-(k : ℤ))).trans_eq ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul B)
    rw [zpow_neg, zpow_natCast]
  have hlp : Tendsto (fun k : ℕ ↦ h (-(k : ℤ))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  have hdist := ((Lp.toTemperedDistributionCLM F (volume : Measure E) ∞).continuous.tendsto 0).comp
    hlp
  rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_zero] at hdist
  exact hdist.congr fun k ↦ (hh (-(k : ℤ))).symm

/-- **Low-frequency `L^∞` bound from vanishing realization.**
If `u ∈ \dot{B}^{-1}_{∞,∞}(E; F)` and `\dot{S}_{-k} u → 0` in `𝓢'(E, F)` as `k → ∞`, then every
low-frequency cutoff `\dot{S}_N u` lies in `L^∞(E; F)` with
`‖\dot{S}_N u‖_∞ ≤ 2 · 2^N · ‖u‖_{\dot{B}^{-1}_{∞,∞}}`. -/
theorem exists_homLowFreqCutoff_eq_and_norm_le_of_tendsto_zero [CompleteSpace F]
    {φ : ContDiffBump (0 : E)} {u : 𝓢'(E, F)}
    (hu : u.MemHomBesov φ (-1) ∞ ∞)
    (hreal : Tendsto (fun k : ℕ ↦ homLowFreqCutoff F φ (-(k : ℤ)) u) atTop (𝓝 0)) (N : ℤ) :
    ∃ h : Lp F ∞ (volume : Measure E),
      homLowFreqCutoff F φ N u = h ∧
      ‖h‖ ≤ 2 * (2 : ℝ) ^ N * homBesovSeminorm φ (-1) ∞ ∞ u := by
  obtain ⟨b, hb, _⟩ := memHomBesov_iff.1 hu
  set M : ℝ := homBesovSeminorm φ (-1) ∞ ∞ u
  have hM_nn : 0 ≤ M := homBesovSeminorm_nonneg u
  have hb_le (j : ℤ) : ‖b j‖ ≤ (2 : ℝ) ^ j * M := by
    have h1 := rpow_mul_norm_block_le_homBesovSeminorm hu (hb j)
    rwa [neg_one_mul, Real.rpow_neg zero_le_two, Real.rpow_intCast,
      inv_mul_le_iff₀ (zpow_pos two_pos j)] at h1
  let a : ℕ → Lp F ∞ (volume : Measure E) := fun n ↦ b (N - n)
  have ha_le (n : ℕ) : ‖a n‖ ≤ (2 : ℝ) ^ N * M * (1 / 2 : ℝ) ^ n :=
    (hb_le (N - n)).trans_eq <| by
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, one_div, inv_pow]; ring
  have hsum : Summable a :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left ((2 : ℝ) ^ N * M)) ha_le
  set h : Lp F ∞ (volume : Measure E) := ∑' n : ℕ, a n
  have hlim_lp : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range k, a n) atTop (𝓝 h) :=
    hsum.hasSum.tendsto_sum_nat
  have heq : homLowFreqCutoff F φ N u = h := by
    have hd1 := ((Lp.toTemperedDistributionCLM F (volume : Measure E) ∞).continuous.tendsto h).comp
      hlim_lp
    have hidx : Tendsto (fun k : ℕ ↦ ((k : ℤ) - N).toNat) atTop atTop :=
      tendsto_atTop_atTop.2 fun m ↦ ⟨m + N.toNat, fun k hk ↦ by omega⟩
    have htail : Tendsto (fun k : ℕ ↦ homLowFreqCutoff F φ (N - k) u) atTop (𝓝 0) :=
      (hreal.comp hidx).congr' <| by
        filter_upwards [eventually_ge_atTop N.toNat] with k hk
        simp only [Function.comp_apply]
        have hle : N ≤ (k : ℤ) := by omega
        have hEq : -((((k : ℤ) - N).toNat : ℤ)) = N - (k : ℤ) := by
          rw [Int.toNat_of_nonneg (sub_nonneg.2 hle)]; omega
        rw [hEq]
    have hd2 : Tendsto (fun k : ℕ ↦ homLowFreqCutoff F φ N u - homLowFreqCutoff F φ (N - k) u)
        atTop (𝓝 (homLowFreqCutoff F φ N u)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub htail
    refine tendsto_nhds_unique hd2 (hd1.congr fun k ↦ ?_)
    simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_sum]
    have hbij : ∑ n ∈ Finset.range k, (a n : 𝓢'(E, F)) =
        ∑ j ∈ Finset.Ioc (N - k) N, homLittlewoodPaleyBlock F φ j u :=
      Finset.sum_bij (fun n _ ↦ N - (n : ℤ))
        (fun n hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨(N - j).toNat,
          by rw [Finset.mem_Ioc] at hj; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Ioc] at hj; omega⟩)
        (fun n _ ↦ (hb (N - n)).symm)
    rw [hbij, ← _root_.sum_apply, sum_homLittlewoodPaleyBlock_Ioc φ (by omega : N - (k : ℤ) ≤ N),
      sub_apply]
  refine ⟨h, heq, le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim_lp)
    (Filter.Eventually.of_forall fun k ↦ ?_)⟩
  have hgeom : ∑ n ∈ Finset.range k, (1 / 2 : ℝ) ^ n ≤ 2 :=
    (summable_geometric_two.sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity).trans_eq
      tsum_geometric_two
  calc ‖∑ n ∈ Finset.range k, a n‖
      ≤ ∑ n ∈ Finset.range k, ((2 : ℝ) ^ N * M * (1 / 2 : ℝ) ^ n) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ha_le n)
    _ = (2 : ℝ) ^ N * M * ∑ n ∈ Finset.range k, (1 / 2 : ℝ) ^ n := (Finset.mul_sum ..).symm
    _ ≤ 2 * (2 : ℝ) ^ N * M := by
        have := mul_le_mul_of_nonneg_left hgeom (mul_nonneg (zpow_nonneg zero_le_two N) hM_nn)
        linarith

/-- Uniform critical-scaling Besov and low-frequency `L^∞` control for
`u₁ = r • D_r (T_{x₀} u)` independently of `x₀ : E` and `r > 0`. -/
private theorem exists_scaled_besov_and_lowFreq_bound [CompleteSpace F] (φ : ContDiffBump (0 : E)) :
    ∃ C_dil C_low : ℝ, 0 < C_dil ∧ 0 < C_low ∧
      ∀ (x₀ : E) {r : ℝ} (hr : 0 < r) {u : 𝓢'(E, F)},
        u.MemHomBesov φ (-1) ∞ ∞ →
        Tendsto (fun k : ℕ ↦ homLowFreqCutoff F φ (-(k : ℤ)) u) atTop (𝓝 0) →
        let u₁ : 𝓢'(E, F) := (r : ℂ) • dilateCLM F hr (translateCLM F x₀ u)
        u₁.MemHomBesov φ (-1) ∞ ∞ ∧
          homBesovSeminorm φ (-1) ∞ ∞ u₁ ≤ C_dil * homBesovSeminorm φ (-1) ∞ ∞ u ∧
          ∀ J : ℤ, ∃ h : Lp F ∞ (volume : Measure E),
            homLowFreqCutoff F φ J u₁ = h ∧
            ‖h‖ ≤ C_low * (2 : ℝ) ^ J * homBesovSeminorm φ (-1) ∞ ∞ u₁ := by
  obtain ⟨C_dil, hC_dil, hscale⟩ :=
    exists_homBesovSeminorm_smul_dilateCLM_le_critical (F := F) φ ∞ ∞
  have hcrit : (-1 : ℝ) + (Module.finrank ℝ E : ℝ) * (∞ : ℝ≥0∞).toReal⁻¹ = -1 := by simp
  rw [hcrit] at hscale
  obtain ⟨C_S, hC_S, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  obtain ⟨L_b, hLb⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) one_lt_two
  have hLb_ineq : φ.rOut < (2 : ℝ) ^ L_b * φ.rIn := (div_lt_iff₀ φ.rIn_pos).1 hLb
  set C_low : ℝ := (C_S + 1) * 2 * (2 : ℝ) ^ (L_b + 1) * C_dil
  refine ⟨C_dil, C_low, hC_dil, by positivity, fun x₀ {r} hr {u} hu hreal ↦ ?_⟩
  set v : 𝓢'(E, F) := translateCLM F x₀ u
  set u₁ : 𝓢'(E, F) := (r : ℂ) • dilateCLM F hr v
  have hv_mem : v.MemHomBesov φ (-1) ∞ ∞ := (memHomBesov_translateCLM_iff x₀ u).2 hu
  have hv_norm : homBesovSeminorm φ (-1) ∞ ∞ v = homBesovSeminorm φ (-1) ∞ ∞ u :=
    homBesovSeminorm_translateCLM x₀ u
  obtain ⟨hu₁_mem, hu₁_le⟩ := hscale hr hv_mem
  rw [hv_norm] at hu₁_le
  have hv_eq : v = ((r⁻¹ : ℝ) : ℂ) • dilateCLM F (inv_pos.2 hr) u₁ := by
    have hmul : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
    simp only [u₁, map_smul, smul_smul, hmul, one_smul, dilateCLM_mul]
    ext ψ
    rw [dilateCLM_apply]
    simp only [inv_mul_cancel₀ hr.ne', one_pow, inv_one, Complex.ofReal_one, one_smul]
    congr 1; ext x; symm; change ψ ((1 : ℝ) • x) = ψ x; simp
  have hu_le_u₁ : homBesovSeminorm φ (-1) ∞ ∞ u ≤ C_dil * homBesovSeminorm φ (-1) ∞ ∞ u₁ := by
    obtain ⟨_, hback⟩ := hscale (inv_pos.2 hr) hu₁_mem
    rwa [← hv_eq, hv_norm] at hback
  refine ⟨hu₁_mem, hu₁_le, fun J ↦ ?_⟩
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_mem_Ioc_zpow hr one_lt_two
  set m : ℤ := J - k + (L_b : ℤ)
  obtain ⟨h_u, hh_u, hh_un⟩ :=
    exists_homLowFreqCutoff_eq_and_norm_le_of_tendsto_zero hu hreal m
  obtain ⟨h_v, hh_v, _, hh_vn⟩ := exists_translateCLM_lp_eq x₀ h_u
  obtain ⟨d_v, hd_v, _, hd_vn⟩ := exists_dilateCLM_lp_eq hr h_v
  have hd_vn' : ‖d_v‖ = ‖h_u‖ := by
    simpa only [ENNReal.toReal_top, inv_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul,
      hh_vn] using hd_vn
  obtain ⟨w, hw, hwn⟩ := hS (p := ∞) J ((r : ℂ) • d_v)
  have hS_factor : homLowFreqCutoff F φ J u₁ =
      homLowFreqCutoff F φ J (((r : ℂ) • d_v : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
    rw [Lp.toTemperedDistribution_smul, ← hd_v, ← hh_v, ← hh_u]
    simp only [u₁, v, map_smul]
    congr 1
    have htg_r : (fun ξ : E ↦ (φ (((2 : ℝ) ^ J)⁻¹ • (r • ξ)) : ℂ)).HasTemperateGrowth :=
      (hasTemperateGrowth_bump_zpow φ J).comp (ContinuousLinearMap.lsmul ℝ ℝ r).hasTemperateGrowth
    rw [homLowFreqCutoff_apply, homLowFreqCutoff_apply,
      fourierMultiplierCLM_dilateCLM (hasTemperateGrowth_bump_zpow φ J) hr,
      fourierMultiplierCLM_dilateCLM (hasTemperateGrowth_bump_zpow φ J) hr,
      homLowFreqCutoff_apply,
      ← fourierMultiplierCLM_translateCLM (hasTemperateGrowth_bump_zpow φ m) x₀ u,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_bump_zpow φ m) htg_r]
    congr 2; congr 1; funext ξ
    simp only [Pi.mul_apply, ← Complex.ofReal_mul]
    congr 1
    by_cases hξ : ‖((2 : ℝ) ^ J)⁻¹ • (r • ξ)‖ < φ.rOut
    · have hnorm_le : ‖((2 : ℝ) ^ m)⁻¹ • ξ‖ ≤ φ.rIn := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two J)),
          norm_smul, Real.norm_of_nonneg hr.le] at hξ
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two m)),
          inv_mul_le_iff₀ (zpow_pos two_pos m)]
        have h1 : r * ‖ξ‖ < (2 : ℝ) ^ J * φ.rOut := by
          rwa [inv_mul_lt_iff₀ (zpow_pos two_pos J)] at hξ
        have h2 : (2 : ℝ) ^ k * ‖ξ‖ ≤ r * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right hk_lo.le (norm_nonneg _)
        have h3 : (2 : ℝ) ^ k * ‖ξ‖ < (2 : ℝ) ^ J * ((2 : ℝ) ^ L_b * φ.rIn) :=
          (h2.trans_lt h1).trans (mul_lt_mul_of_pos_left hLb_ineq (zpow_pos two_pos J))
        have hpow : (2 : ℝ) ^ J * (2 : ℝ) ^ L_b = (2 : ℝ) ^ k * (2 : ℝ) ^ m := by
          rw [← zpow_natCast (2 : ℝ) L_b, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
          congr 1; simp only [m]; omega
        rw [← mul_assoc, hpow, mul_assoc] at h3
        exact (mul_lt_mul_iff_right₀ (zpow_pos two_pos k)).1 h3 |>.le
      rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hnorm_le), one_mul]
    · rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using not_lt.1 hξ), mul_zero]
  refine ⟨w, hS_factor.trans hw, ?_⟩
  have hpow_m : (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ m = (2 : ℝ) ^ (L_b + 1) * (2 : ℝ) ^ J := by
    rw [← zpow_natCast (2 : ℝ) (L_b + 1), ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 1; simp only [m]; push_cast; omega
  have hnorm_rd : ‖(r : ℂ) • d_v‖ ≤ (2 : ℝ) ^ (k + 1) * (2 * (2 : ℝ) ^ m *
      (C_dil * homBesovSeminorm φ (-1) ∞ ∞ u₁)) := by
    rw [norm_smul, Complex.norm_of_nonneg hr.le, hd_vn']
    exact mul_le_mul hk_hi
      (hh_un.trans (mul_le_mul_of_nonneg_left hu_le_u₁ (by positivity))) (norm_nonneg _)
      (zpow_nonneg zero_le_two _)
  have hCS_le : C_S ≤ C_S + 1 := by linarith
  calc ‖w‖ ≤ (C_S + 1) * ‖(r : ℂ) • d_v‖ :=
        hwn.trans (mul_le_mul_of_nonneg_right hCS_le (norm_nonneg _))
    _ ≤ (C_S + 1) * ((2 : ℝ) ^ (k + 1) * (2 * (2 : ℝ) ^ m *
          (C_dil * homBesovSeminorm φ (-1) ∞ ∞ u₁))) :=
        mul_le_mul_of_nonneg_left hnorm_rd (by positivity)
    _ = (C_S + 1) * 2 * ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ m) * C_dil *
          homBesovSeminorm φ (-1) ∞ ∞ u₁ := by ring
    _ = C_low * (2 : ℝ) ^ J * homBesovSeminorm φ (-1) ∞ ∞ u₁ := by
        rw [hpow_m]; simp only [C_low]; ring

end LowFreqScaling

/-! ### Affine ball rescaling helpers -/

section AffineRescaling

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mem_ball_affine_iff (x₀ : E) {r a : ℝ} (hr : 0 < r) (y : E) :
    x₀ + r • y ∈ ball x₀ (a * r) ↔ y ∈ ball (0 : E) a := by
  simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
    Real.norm_of_nonneg hr.le, mul_comm r ‖y‖, mul_lt_mul_iff_left₀ hr]

private theorem map_affine_volume (x₀ : E) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun y : E ↦ x₀ + r • y) (volume : Measure E) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • (volume : Measure E) := by
  have hcomp : (fun y : E ↦ x₀ + r • y) = (fun z : E ↦ x₀ + z) ∘ (fun y : E ↦ r • y) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr.ne', Measure.map_smul,
    map_add_left_eq_self volume x₀,
    abs_of_nonneg (inv_nonneg.2 (pow_nonneg hr.le _))]
  exact (measurable_const_add x₀).aemeasurable

private theorem setIntegral_ball_affine [NormedSpace ℝ F] (x₀ : E) {r a : ℝ} (hr : 0 < r)
    (h : E → F) :
    ∫ y in ball (0 : E) a, h (x₀ + r • y) =
      (r ^ Module.finrank ℝ E)⁻¹ • ∫ x in ball x₀ (a * r), h x := by
  rw [← integral_indicator isOpen_ball.measurableSet,
    ← integral_indicator isOpen_ball.measurableSet]
  have hind : (ball (0 : E) a).indicator (fun y : E ↦ h (x₀ + r • y)) =
      fun y : E ↦ (ball x₀ (a * r)).indicator h (x₀ + r • y) := by
    funext y; by_cases hy : y ∈ ball (0 : E) a
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((mem_ball_affine_iff x₀ hr y).2 hy)]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (mt (mem_ball_affine_iff x₀ hr y).1 hy)]
  rw [hind, show (∫ x : E, (ball x₀ (a * r)).indicator h (x₀ + r • x)) =
      (r ^ Module.finrank ℝ E)⁻¹ • ∫ z : E, (ball x₀ (a * r)).indicator h (x₀ + z) from
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun z ↦ (ball x₀ (a * r)).indicator h (x₀ + z)) r (hR := hr.le),
    integral_add_left_eq_self (fun x ↦ (ball x₀ (a * r)).indicator h x) x₀]

private theorem integrableOn_ball_affine_iff (x₀ : E) {r a : ℝ} (hr : 0 < r) (h : E → F) :
    IntegrableOn (fun y : E ↦ h (x₀ + r • y)) (ball (0 : E) a) volume ↔
      IntegrableOn h (ball x₀ (a * r)) volume := by
  rw [← integrable_indicator_iff isOpen_ball.measurableSet,
    ← integrable_indicator_iff isOpen_ball.measurableSet]
  have hind : (ball (0 : E) a).indicator (fun y : E ↦ h (x₀ + r • y)) =
      fun y : E ↦ (ball x₀ (a * r)).indicator h (x₀ + r • y) := by
    funext y; by_cases hy : y ∈ ball (0 : E) a
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((mem_ball_affine_iff x₀ hr y).2 hy)]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (mt (mem_ball_affine_iff x₀ hr y).1 hy)]
  let e : E ≃ᵐ E :=
    ((Homeomorph.smul (Units.mk0 r hr.ne')).trans (Homeomorph.addLeft x₀)).toMeasurableEquiv
  have he : (e : E → E) = fun y : E ↦ x₀ + r • y := rfl
  have h1 : Integrable ((ball x₀ (a * r)).indicator h ∘ e) volume ↔
      Integrable ((ball x₀ (a * r)).indicator h) (Measure.map e volume) :=
    (e.measurableEmbedding.integrable_map_iff (g := (ball x₀ (a * r)).indicator h)).symm
  rw [hind]
  change Integrable ((ball x₀ (a * r)).indicator h ∘ e) volume ↔ _
  rw [h1, he, map_affine_volume x₀ hr,
    integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos hr _))).ne'
      ENNReal.ofReal_ne_top]

private theorem map_restrict_affine_volume (x₀ : E) {r : ℝ} (hr : 0 < r) {s : Set E}
    (hs : MeasurableSet s) :
    let e : E ≃ᵐ E :=
      ((Homeomorph.smul (Units.mk0 r hr.ne')).trans (Homeomorph.addLeft x₀)).toMeasurableEquiv
    Measure.map e (volume.restrict (e ⁻¹' s)) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • volume.restrict s := by
  intro e
  have he : (e : E → E) = fun y : E ↦ x₀ + r • y := rfl
  rw [← Measure.restrict_map e.measurable hs, he, map_affine_volume x₀ hr, Measure.restrict_smul]

private theorem aestronglyMeasurable_ball_affine (x₀ : E) {r a : ℝ} (hr : 0 < r) {h : E → F}
    (hh : AEStronglyMeasurable h (volume.restrict (ball x₀ (a * r)))) :
    AEStronglyMeasurable (fun y : E ↦ h (x₀ + r • y)) (volume.restrict (ball (0 : E) a)) := by
  let e : E ≃ᵐ E :=
    ((Homeomorph.smul (Units.mk0 r hr.ne')).trans (Homeomorph.addLeft x₀)).toMeasurableEquiv
  have hpre : e ⁻¹' ball x₀ (a * r) = ball (0 : E) a := by
    ext y; exact mem_ball_affine_iff x₀ hr y
  have hmap : Measure.map e (volume.restrict (ball (0 : E) a)) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • volume.restrict (ball x₀ (a * r)) := by
    rw [← hpre]; exact map_restrict_affine_volume x₀ hr isOpen_ball.measurableSet
  have hqmp : QuasiMeasurePreserving e (volume.restrict (ball (0 : E) a))
      (volume.restrict (ball x₀ (a * r))) :=
    ⟨e.measurable.aemeasurable,
      hmap ▸ Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _⟩
  exact hh.comp_quasiMeasurePreserving hqmp

private theorem memLp_two_ball_affine (x₀ : E) {r a : ℝ} (hr : 0 < r) {h : E → F}
    (hh : MemLp h 2 (volume.restrict (ball x₀ (a * r)))) :
    MemLp (fun y : E ↦ h (x₀ + r • y)) 2 (volume.restrict (ball (0 : E) a)) :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_ball_affine x₀ hr
    hh.aestronglyMeasurable)).2 <|
    (integrableOn_ball_affine_iff x₀ hr (fun x ↦ ‖h x‖ ^ (2 : ℕ))).2
      ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh)

private theorem locallyIntegrableOn_ball_affine (x₀ : E) {r a : ℝ} (hr : 0 < r) {h : E → F}
    (hh : LocallyIntegrableOn h (ball x₀ (a * r)) volume) :
    LocallyIntegrableOn (fun y ↦ h (x₀ + r • y)) (ball (0 : E) a) volume := by
  intro y hy
  have hy' : x₀ + r • y ∈ ball x₀ (a * r) := (mem_ball_affine_iff x₀ hr y).2 hy
  obtain ⟨s, hs, hsi⟩ := hh (x₀ + r • y) hy'
  rw [nhdsWithin_eq_nhds.2 (isOpen_ball.mem_nhds hy')] at hs
  obtain ⟨u, hus, hu_open, hyu⟩ := _root_.mem_nhds_iff.1 hs
  let e : E ≃ₜ E := (Homeomorph.smul (Units.mk0 r hr.ne')).trans (Homeomorph.addLeft x₀)
  refine ⟨e ⁻¹' u, nhdsWithin_le_nhds (e.continuous.continuousAt.preimage_mem_nhds
    (hu_open.mem_nhds hyu)), ?_⟩
  have hmap : Measure.map e.toMeasurableEquiv (volume.restrict (e ⁻¹' u)) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • volume.restrict u :=
    map_restrict_affine_volume x₀ hr hu_open.measurableSet
  change Integrable (h ∘ e.toMeasurableEquiv) (volume.restrict (e ⁻¹' u))
  rw [← e.toMeasurableEquiv.measurableEmbedding.integrable_map_iff, hmap,
    integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos hr _))).ne'
      ENNReal.ofReal_ne_top]
  exact hsi.mono_set hus

private theorem hasWeakLineDerivOn_ball_affine [NormedSpace ℝ F] (x₀ : E) {r a : ℝ} (hr : 0 < r)
    {v : E} {f g : E → F}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (a * r), isOpen_ball⟩ f g v) :
    TauCeti.HasWeakLineDerivOn volume ⟨ball (0 : E) a, isOpen_ball⟩
      (fun y ↦ f (x₀ + r • y)) (fun y ↦ r • g (x₀ + r • y)) v := by
  have := h.completeSpace
  have hloc_f : LocallyIntegrableOn (fun y ↦ f (x₀ + r • y)) (ball (0 : E) a) volume :=
    locallyIntegrableOn_ball_affine x₀ hr h.locallyIntegrableOn
  have hloc_g : LocallyIntegrableOn (fun y ↦ r • g (x₀ + r • y)) (ball (0 : E) a) volume := by
    intro y hy
    obtain ⟨s, hs, hsi⟩ :=
      locallyIntegrableOn_ball_affine x₀ hr h.locallyIntegrableOn_deriv y hy
    exact ⟨s, hs, hsi.smul r⟩
  rw [TauCeti.hasWeakLineDerivOn_iff hloc_f hloc_g]
  intro ψ hψ hψc hψsub
  let ψ₀ : E → ℝ := fun x ↦ ψ (r⁻¹ • (x - x₀))
  have hψ₀_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₀ :=
    hψ.comp ((contDiff_const_smul r⁻¹).comp (contDiff_id.sub contDiff_const))
  have hψ₀_cs : HasCompactSupport ψ₀ := by
    let e_inv : E ≃ₜ E :=
      (Homeomorph.addLeft (-x₀)).trans (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
    have he_inv : (ψ₀ : E → ℝ) = ψ ∘ e_inv := by
      funext x; simp [ψ₀, e_inv, sub_eq_neg_add]
    rw [he_inv]
    exact hψc.comp_homeomorph e_inv
  have hψ₀_sub : tsupport ψ₀ ⊆ ball x₀ (a * r) := by
    let e : E ≃ₜ E := (Homeomorph.smul (Units.mk0 r hr.ne')).trans (Homeomorph.addLeft x₀)
    have he_apply (y : E) : e y = x₀ + r • y := rfl
    have hts : tsupport ψ₀ = e '' tsupport ψ := by
      have hpre : Function.support ψ₀ = e '' Function.support ψ := by
        ext x; simp only [Function.mem_support, Set.mem_image, he_apply, ψ₀]
        refine ⟨fun hx ↦ ⟨r⁻¹ • (x - x₀), hx, by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩,
          fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, add_sub_cancel_left, inv_smul_smul₀ hr.ne']; exact hy⟩
      rw [tsupport, tsupport, hpre, e.image_closure]
    rw [hts]; rintro _ ⟨y, hy, rfl⟩
    exact (mem_ball_affine_iff x₀ hr y).2 (hψsub hy)
  have hld (y : E) : lineDeriv ℝ ψ y v = r * lineDeriv ℝ ψ₀ (x₀ + r • y) v := by
    have hdiff : DifferentiableAt ℝ ψ y := (hψ.differentiable (by simp)) y
    have hdiff0 : DifferentiableAt ℝ ψ₀ (x₀ + r • y) := (hψ₀_cd.differentiable (by simp)) _
    have hcomp : HasFDerivAt ψ₀ ((fderiv ℝ ψ y).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ E)) (x₀ + r • y) := by
      have haff : HasFDerivAt (fun x : E ↦ r⁻¹ • (x - x₀))
          (r⁻¹ • ContinuousLinearMap.id ℝ E) (x₀ + r • y) :=
        ((hasFDerivAt_id (x₀ + r • y)).sub_const x₀).const_smul r⁻¹
      have hy : r⁻¹ • (x₀ + r • y - x₀) = y := by rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
      have hdiff' : HasFDerivAt ψ (fderiv ℝ ψ y) (r⁻¹ • (x₀ + r • y - x₀)) := by
        rw [hy]; exact hdiff.hasFDerivAt
      exact hdiff'.comp (x₀ + r • y) haff
    rw [hdiff.lineDeriv_eq_fderiv, hdiff0.lineDeriv_eq_fderiv, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne',
      one_mul]
  have hibp := (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv).1 h ψ₀ hψ₀_cd hψ₀_cs hψ₀_sub
  have hLHS : ∫ y : E, lineDeriv ℝ ψ y v • f (x₀ + r • y) =
      (r ^ Module.finrank ℝ E)⁻¹ • (r • ∫ x : E, lineDeriv ℝ ψ₀ x v • f x) := by
    rw [show (fun y : E ↦ lineDeriv ℝ ψ y v • f (x₀ + r • y)) =
        fun y : E ↦ r • (lineDeriv ℝ ψ₀ (x₀ + r • y) v • f (x₀ + r • y)) by
      funext y; rw [hld y, mul_smul],
      integral_smul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
        (fun z : E ↦ lineDeriv ℝ ψ₀ (x₀ + z) v • f (x₀ + z)) r (hR := hr.le),
      integral_add_left_eq_self (fun x : E ↦ lineDeriv ℝ ψ₀ x v • f x) x₀, smul_comm]
  have hRHS : ∫ y : E, ψ y • (r • g (x₀ + r • y)) =
      (r ^ Module.finrank ℝ E)⁻¹ • (r • ∫ x : E, ψ₀ x • g x) := by
    rw [show (fun y : E ↦ ψ y • (r • g (x₀ + r • y))) =
        fun y : E ↦ r • (ψ₀ (x₀ + r • y) • g (x₀ + r • y)) by
      funext y
      rw [show ψ₀ (x₀ + r • y) = ψ y by simp [ψ₀, inv_smul_smul₀ hr.ne'], smul_comm],
      integral_smul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
        (fun z : E ↦ ψ₀ (x₀ + z) • g (x₀ + z)) r (hR := hr.le),
      integral_add_left_eq_self (fun x : E ↦ ψ₀ x • g x) x₀, smul_comm]
  rw [hLHS, hRHS, hibp, smul_neg, smul_neg]

end AffineRescaling

/-! ### Seregin–Zhou local improved Gagliardo–Nirenberg inequality -/

section LocalLedoux

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private lemma local_ledoux_cutoff_dist_eq {x₀ : E} {r : ℝ} (hr : 0 < r)
    (η_bump : ContDiffBump (0 : E))
    (hη_zero : ∀ y : E, y ∉ closedBall (0 : E) (3 / 2) → η_bump y = 0)
    (η : 𝓢(E, ℂ)) (hη_coe : ∀ y : E, η y = (η_bump y : ℂ))
    {f : E → F} {u : 𝓢'(E, F)}
    (hu_loc : ∀ ψ : 𝓢(E, ℂ), tsupport (ψ : E → ℂ) ⊆ ball x₀ (2 * r) →
      u ψ = ∫ x in ball x₀ (2 * r), ψ x • f x)
    (hf_cut_lp : MemLp (fun y : E ↦ η_bump y • ((r : ℂ) • f (x₀ + r • y))) 2 (volume : Measure E)) :
    smulLeftCLM F (η : E → ℂ) ((r : ℂ) • dilateCLM F hr (translateCLM F x₀ u)) =
      ((hf_cut_lp.toLp (fun y : E ↦ η_bump y • ((r : ℂ) • f (x₀ + r • y))) :
          Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  set u₁ : 𝓢'(E, F) := (r : ℂ) • dilateCLM F hr (translateCLM F x₀ u)
  set f_cut : E → F := fun y ↦ η_bump y • ((r : ℂ) • f (x₀ + r • y))
  ext ψ
  rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  have hcongr_cut : ∫ y : E, ψ y • (hf_cut_lp.toLp f_cut) y = ∫ y : E, ψ y • f_cut y :=
    integral_congr_ae (hf_cut_lp.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hcongr_cut]
  set φ₁ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (η : E → ℂ) ψ
  set χ : 𝓢(E, ℂ) := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))) φ₁).compSubConstCLM ℂ x₀
  have hχ_apply (x : E) : χ x = η (r⁻¹ • (x - x₀)) * ψ (r⁻¹ • (x - x₀)) := by
    change φ₁ (r⁻¹ • (x - x₀)) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth, smul_eq_mul]
  have hχ_supp : tsupport (χ : E → ℂ) ⊆ ball x₀ (2 * r) := by
    refine (closure_minimal (t := closedBall x₀ (3 / 2 * r)) (fun x hx ↦ ?_)
      isClosed_closedBall).trans (fun x hx ↦ mem_ball.2 ((mem_closedBall.1 hx).trans_lt
        (by linarith)))
    by_contra hnot
    have hgt : 3 / 2 < ‖r⁻¹ • (x - x₀)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), lt_inv_mul_iff₀ hr]
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      linarith
    apply Function.mem_support.1 hx
    rw [hχ_apply, hη_coe, hη_zero _ (by simpa [mem_closedBall_zero_iff] using hgt),
      Complex.ofReal_zero, zero_mul]
  have hval : u₁ φ₁ = (r : ℂ) • (((r ^ Module.finrank ℝ E : ℝ)⁻¹ : ℂ) • u χ) := by
    simp only [u₁, smul_apply, dilateCLM_apply, translateCLM_apply, χ]
  rw [hval, hu_loc χ hχ_supp]
  have hcompl : ∀ x ∉ ball x₀ (2 * r), χ x • f x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hχ_supp h)), zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← integral_add_left_eq_self (fun x : E ↦ χ x • f x) x₀,
    ← Complex.ofReal_inv, Complex.coe_smul ((r ^ Module.finrank ℝ E : ℝ)⁻¹),
    ← Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun z : E ↦ χ (x₀ + z) • f (x₀ + z)) r (hR := hr.le),
    ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [f_cut]
  rw [hχ_apply, add_sub_cancel_left, inv_smul_smul₀ hr.ne', hη_coe,
    ← Complex.coe_smul (η_bump y), smul_smul, smul_smul, smul_smul]
  congr 1; ring

omit [CompleteSpace F] in
private lemma local_ledoux_cutoff_grad_sum_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (η_bump : ContDiffBump (0 : E)) {K : ℝ}
    (hfd_le : ∀ y : E, ‖fderiv ℝ η_bump y‖ ≤ K)
    {x₀ : E} {r : ℝ} (hr : 0 < r) {f : E → F} {g : ι → E → F}
    (hf2 : MemLp f 2 (volume.restrict (ball x₀ (2 * r))))
    (hg2 : ∀ i, MemLp (g i) 2 (volume.restrict (ball x₀ (2 * r))))
    (hg_cut_ind : ∀ i,
      (fun y : E ↦ η_bump y • ((r : ℂ) • (r • g i (x₀ + r • y))) +
        fderiv ℝ η_bump y (b i) • ((r : ℂ) • f (x₀ + r • y))) =
      (ball (0 : E) 2).indicator
        (fun y : E ↦ η_bump y • ((r : ℂ) • (r • g i (x₀ + r • y))) +
          fderiv ℝ η_bump y (b i) • ((r : ℂ) • f (x₀ + r • y))))
    (hg_cut_lp : ∀ i, MemLp
      (fun y : E ↦ η_bump y • ((r : ℂ) • (r • g i (x₀ + r • y))) +
        fderiv ℝ η_bump y (b i) • ((r : ℂ) • f (x₀ + r • y))) 2 (volume : Measure E)) :
    ∑ i, ‖(hg_cut_lp i).toLp _‖ ^ 2 ≤
      r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ * (2 * max 1 (K ^ 2)) *
        (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ)) +
          √(∑ i, ∫ x in ball x₀ (2 * r), ‖g i x‖ ^ (2 : ℕ))) ^ 2 := by
  let f₁ : E → F := fun y ↦ (r : ℂ) • f (x₀ + r • y)
  let g₁ : ι → E → F := fun i y ↦ (r : ℂ) • (r • g i (x₀ + r • y))
  let g_cut : ι → E → F := fun i y ↦ η_bump y • g₁ i y + fderiv ℝ η_bump y (b i) • f₁ y
  have hf₁_lp : MemLp f₁ 2 (volume.restrict (ball (0 : E) 2)) :=
    (memLp_two_ball_affine x₀ hr hf2).const_smul (r : ℂ)
  have hnorm_sq (i : ι) : ‖(hg_cut_lp i).toLp (g_cut i)‖ ^ 2 =
      ∫ y in ball (0 : E) 2, ‖g_cut i y‖ ^ (2 : ℕ) := by
    have hint : Integrable (fun y : E ↦ ‖g_cut i y‖ ^ (2 : ℕ)) volume :=
      (memLp_two_iff_integrable_sq_norm (hg_cut_lp i).aestronglyMeasurable).1 (hg_cut_lp i)
    have h0 : ‖(hg_cut_lp i).toLp (g_cut i)‖ ^ 2 = ∫ y : E, ‖g_cut i y‖ ^ (2 : ℕ) := by
      have h2 : eLpNorm (g_cut i) 2 volume = ENNReal.ofReal ‖(hg_cut_lp i).toLp (g_cut i)‖ := by
        rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hg_cut_lp i).eLpNorm_ne_top]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hg_cut_lp i).aestronglyMeasurable] at h2
      have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) h2
      rw [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
        ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)] at hpow
      have hlint : ∫⁻ y : E, ‖g_cut i y‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ y : E, ‖g_cut i y‖ ^ (2 : ℕ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact lintegral_congr fun y ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [hlint] at hpow
      exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)).1 hpow.symm
    rw [h0, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : E) 2)
      fun y hy ↦ by
        rw [show g_cut i y = ((ball (0 : E) 2).indicator (g_cut i)) y from
            congrFun (hg_cut_ind i) y,
          Set.indicator_of_notMem hy, norm_zero, zero_pow two_ne_zero]]
  have hpt (y : E) : ∑ i, ‖g_cut i y‖ ^ (2 : ℕ) ≤
      2 * (∑ i, ‖g₁ i y‖ ^ (2 : ℕ)) + 2 * K ^ 2 * ‖f₁ y‖ ^ (2 : ℕ) := by
    have hterm (i : ι) : ‖g_cut i y‖ ^ (2 : ℕ) ≤
        2 * ‖g₁ i y‖ ^ (2 : ℕ) + 2 * (fderiv ℝ η_bump y (b i)) ^ 2 * ‖f₁ y‖ ^ (2 : ℕ) := by
      have hsq : ‖g_cut i y‖ ^ 2 ≤
          2 * ‖η_bump y • g₁ i y‖ ^ 2 + 2 * ‖fderiv ℝ η_bump y (b i) • f₁ y‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (η_bump y • g₁ i y)
          (fderiv ℝ η_bump y (b i) • f₁ y)) 2
        nlinarith [sq_nonneg (‖η_bump y • g₁ i y‖ - ‖fderiv ℝ η_bump y (b i) • f₁ y‖)]
      have ha : ‖η_bump y • g₁ i y‖ ^ 2 ≤ ‖g₁ i y‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (η_bump.nonneg' y), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (η_bump.nonneg' y) η_bump.le_one)
      have hb : ‖fderiv ℝ η_bump y (b i) • f₁ y‖ ^ 2 =
          (fderiv ℝ η_bump y (b i)) ^ 2 * ‖f₁ y‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith
    have hgrad_sum_le : ∑ i, (fderiv ℝ η_bump y (b i)) ^ 2 ≤ K ^ 2 := by
      have hriesz : ∀ i, fderiv ℝ η_bump y (b i) = inner ℝ (b i) (gradient η_bump y) := fun i ↦ by
        rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
      simp_rw [hriesz]
      rw [b.sum_sq_inner_right, show ‖gradient η_bump y‖ = ‖fderiv ℝ η_bump y‖ by
        rw [gradient, LinearIsometryEquiv.norm_map]]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfd_le y) 2
    calc ∑ i, ‖g_cut i y‖ ^ (2 : ℕ)
        ≤ ∑ i, (2 * ‖g₁ i y‖ ^ (2 : ℕ) +
            2 * (fderiv ℝ η_bump y (b i)) ^ 2 * ‖f₁ y‖ ^ (2 : ℕ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * (∑ i, ‖g₁ i y‖ ^ (2 : ℕ)) +
            2 * (∑ i, (fderiv ℝ η_bump y (b i)) ^ 2) * ‖f₁ y‖ ^ (2 : ℕ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * (∑ i, ‖g₁ i y‖ ^ (2 : ℕ)) + 2 * K ^ 2 * ‖f₁ y‖ ^ (2 : ℕ) := by gcongr
  have hg_cut_int (i : ι) : IntegrableOn (fun y : E ↦ ‖g_cut i y‖ ^ (2 : ℕ))
      (ball (0 : E) 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (hg_cut_lp i).aestronglyMeasurable).1
      (hg_cut_lp i)).integrableOn
  have hg₁_int (i : ι) : IntegrableOn (fun y : E ↦ ‖g₁ i y‖ ^ (2 : ℕ))
      (ball (0 : E) 2) volume := by
    have hlp : MemLp (g₁ i) 2 (volume.restrict (ball (0 : E) 2)) :=
      ((memLp_two_ball_affine x₀ hr (hg2 i)).const_smul r).const_smul (r : ℂ)
    exact (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
  have hf₁_int : IntegrableOn (fun y : E ↦ ‖f₁ y‖ ^ (2 : ℕ)) (ball (0 : E) 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf₁_lp.aestronglyMeasurable).1 hf₁_lp
  have hI_f₁ : ∫ y in ball (0 : E) 2, ‖f₁ y‖ ^ (2 : ℕ) =
      r ^ 2 * (r ^ Module.finrank ℝ E)⁻¹ * ∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ) := by
    rw [show (fun y : E ↦ ‖f₁ y‖ ^ (2 : ℕ)) = fun y ↦ r ^ 2 * ‖f (x₀ + r • y)‖ ^ (2 : ℕ) by
        funext y; simp only [f₁, norm_smul, Complex.norm_of_nonneg hr.le, mul_pow],
      integral_const_mul, setIntegral_ball_affine x₀ hr (h := fun x ↦ ‖f x‖ ^ (2 : ℕ)),
      smul_eq_mul, mul_assoc]
  have hI_g₁ (i : ι) : ∫ y in ball (0 : E) 2, ‖g₁ i y‖ ^ (2 : ℕ) =
      r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ * ∫ x in ball x₀ (2 * r), ‖g i x‖ ^ (2 : ℕ) := by
    rw [show (fun y : E ↦ ‖g₁ i y‖ ^ (2 : ℕ)) = fun y ↦ r ^ 4 * ‖g i (x₀ + r • y)‖ ^ (2 : ℕ) by
        funext y; simp only [g₁, norm_smul, Complex.norm_of_nonneg hr.le,
          Real.norm_of_nonneg hr.le, mul_pow]; ring,
      integral_const_mul, setIntegral_ball_affine x₀ hr (h := fun x ↦ ‖g i x‖ ^ (2 : ℕ)),
      smul_eq_mul, mul_assoc]
  set A : ℝ := r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ))
  set B : ℝ := √(∑ i, ∫ x in ball x₀ (2 * r), ‖g i x‖ ^ (2 : ℕ))
  have hA_sq : A ^ 2 = r⁻¹ ^ 2 * ∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ) := by
    simp only [A, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hB_sq : B ^ 2 = ∑ i, ∫ x in ball x₀ (2 * r), ‖g i x‖ ^ (2 : ℕ) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_le : ∑ i, ‖(hg_cut_lp i).toLp (g_cut i)‖ ^ 2 ≤
      2 * (r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ * B ^ 2) +
        2 * K ^ 2 * (r ^ 2 * (r ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ)) := by
    simp_rw [hnorm_sq]
    rw [← integral_finsetSum _ fun i _ ↦ hg_cut_int i]
    refine (integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hg_cut_int i)
      (((integrable_finsetSum _ fun i _ ↦ hg₁_int i).const_mul 2).add
        (hf₁_int.const_mul (2 * K ^ 2)))
      (Filter.Eventually.of_forall hpt)).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add ((integrable_finsetSum _ fun i _ ↦ hg₁_int i).const_mul 2)
      (hf₁_int.const_mul (2 * K ^ 2)), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hg₁_int i, hI_f₁]
    simp_rw [hI_g₁, ← Finset.mul_sum, hB_sq]
  rw [show r ^ 2 * (r ^ Module.finrank ℝ E)⁻¹ * ∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ) =
      r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ * A ^ 2 by rw [hA_sq]; field_simp [hr.ne']] at hsum_le
  set sc : ℝ := r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹
  set M_K : ℝ := max 1 (K ^ 2)
  have h1M : (1 : ℝ) ≤ M_K := le_max_left _ _
  have hKM : K ^ 2 ≤ M_K := le_max_right _ _
  have hAB_sq : B ^ 2 + A ^ 2 ≤ (A + B) ^ 2 := by
    have : 0 ≤ A * B := by positivity
    linarith [show (A + B) ^ 2 = A ^ 2 + 2 * (A * B) + B ^ 2 by ring]
  calc ∑ i, ‖(hg_cut_lp i).toLp (g_cut i)‖ ^ 2
      ≤ 2 * (sc * B ^ 2) + 2 * K ^ 2 * (sc * A ^ 2) := hsum_le
    _ ≤ 2 * M_K * (sc * B ^ 2) + 2 * M_K * (sc * A ^ 2) := by
        gcongr
        · simpa only [mul_one] using
            mul_le_mul_of_nonneg_left h1M (show 0 ≤ (2 : ℝ) by norm_num)
    _ = sc * (2 * M_K) * (B ^ 2 + A ^ 2) := by ring
    _ ≤ sc * (2 * M_K) * (A + B) ^ 2 := by gcongr

private lemma local_ledoux_cutoff_deriv_lp_and_dist {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (η_bump : ContDiffBump (0 : E))
    (hη_zero : ∀ y : E, y ∉ closedBall (0 : E) (3 / 2) → η_bump y = 0)
    (hfd_cont : Continuous (fderiv ℝ η_bump))
    (hfd_zero : ∀ y : E, y ∉ closedBall (0 : E) (3 / 2) → fderiv ℝ η_bump y = 0)
    {K : ℝ} (hfd_le : ∀ y : E, ‖fderiv ℝ η_bump y‖ ≤ K)
    {x₀ : E} {r : ℝ} (hr : 0 < r) {f : E → F} {g : ι → E → F}
    (hf₁_lp : MemLp (fun y ↦ (r : ℂ) • f (x₀ + r • y)) 2 (volume.restrict (ball (0 : E) 2)))
    (hf_cut_ind : (fun y ↦ η_bump y • ((r : ℂ) • f (x₀ + r • y))) =
      (ball (0 : E) 2).indicator (fun y ↦ η_bump y • ((r : ℂ) • f (x₀ + r • y))))
    (hf_cut_lp : MemLp (fun y ↦ η_bump y • ((r : ℂ) • f (x₀ + r • y))) 2 (volume : Measure E))
    (hg : ∀ i, TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ f (g i) (b i) ∧
      MemLp (g i) 2 (volume.restrict (ball x₀ (2 * r)))) :
    let f₁ : E → F := fun y ↦ (r : ℂ) • f (x₀ + r • y)
    let g₁ : ι → E → F := fun i y ↦ (r : ℂ) • (r • g i (x₀ + r • y))
    let g_cut : ι → E → F := fun i y ↦ η_bump y • g₁ i y + fderiv ℝ η_bump y (b i) • f₁ y
    (∀ i, g_cut i = (ball (0 : E) 2).indicator (g_cut i)) ∧
    ∃ hg_cut_lp : ∀ i, MemLp (g_cut i) 2 (volume : Measure E),
      ∀ i, ∂_{b i} ((hf_cut_lp.toLp _ : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
        (((hg_cut_lp i).toLp (g_cut i) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  intro f₁ g₁ g_cut
  have hg_cut_ind (i : ι) : g_cut i = (ball (0 : E) 2).indicator (g_cut i) := by
    funext y; by_cases hy : y ∈ ball (0 : E) 2
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hy' : y ∉ closedBall (0 : E) (3 / 2) := fun h ↦
        hy (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h).trans_lt (by norm_num)))
      simp [g_cut, hη_zero y hy', hfd_zero y hy']
  have hg_cut_lp (i : ι) : MemLp (g_cut i) 2 (volume : Measure E) := by
    have hg₁_lp : MemLp (g₁ i) 2 (volume.restrict (ball (0 : E) 2)) :=
      ((memLp_two_ball_affine x₀ hr (hg i).2).const_smul r).const_smul (r : ℂ)
    have hterm1 : MemLp (fun y ↦ η_bump y • g₁ i y) 2 (volume.restrict (ball (0 : E) 2)) :=
      hg₁_lp.norm.mono'
        ((η_bump.contDiff (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable.smul
          hg₁_lp.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          simp only [norm_smul, Real.norm_of_nonneg (η_bump.nonneg' y)]
          exact mul_le_of_le_one_left (norm_nonneg _) η_bump.le_one)
    have hterm2 : MemLp (fun y ↦ fderiv ℝ η_bump y (b i) • f₁ y) 2
        (volume.restrict (ball (0 : E) 2)) :=
      (hf₁_lp.norm.const_mul K).mono'
        (((hfd_cont.clm_apply continuous_const).aestronglyMeasurable).smul
          hf₁_lp.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          change ‖fderiv ℝ η_bump y (b i) • f₁ y‖ ≤ K * ‖f₁ y‖
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right
            (((fderiv ℝ η_bump y).le_opNorm (b i)).trans (by
              rw [b.orthonormal.1 i, mul_one]; exact hfd_le y)) (norm_nonneg _))
    rw [hg_cut_ind i]
    exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2
      (hterm1.add hterm2)
  refine ⟨hg_cut_ind, hg_cut_lp, fun i ↦ ?_⟩
  have hw_aff : TauCeti.HasWeakLineDerivOn volume ⟨ball (0 : E) 2, isOpen_ball⟩ f₁ (g₁ i) (b i) :=
    (hasWeakLineDerivOn_ball_affine x₀ hr (hg i).1).clm_comp
      ((r : ℂ) • ContinuousLinearMap.id ℝ F)
  have hw_top : TauCeti.HasWeakLineDerivOn volume ⊤ (fun y ↦ η_bump y • f₁ y) (g_cut i) (b i) := by
    have hK_sub : closedBall (0 : E) (3 / 2) ⊆ ball (0 : E) 2 := fun y hy ↦
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).trans_lt (by norm_num))
    have hcomp := (hw_aff.contDiff_smul η_bump.contDiff).indicator_of_isCompact
      (isCompact_closedBall (0 : E) (3 / 2)) hK_sub
      (Filter.Eventually.of_forall fun y hy ↦ by simp [hη_zero y hy])
      (Filter.Eventually.of_forall fun y hy ↦ by simp [hη_zero y hy, hfd_zero y hy])
    change TauCeti.HasWeakLineDerivOn volume ⊤
      ((ball (0 : E) 2).indicator (fun y ↦ η_bump y • f₁ y))
      ((ball (0 : E) 2).indicator (g_cut i)) (b i) at hcomp
    rwa [← hf_cut_ind, ← hg_cut_ind i] at hcomp
  exact ((hw_top.congr_ae (by
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]; exact hf_cut_lp.coeFn_toLp.symm)
    ).congr_ae_deriv (by
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      exact (hg_cut_lp i).coeFn_toLp.symm)).lineDerivOp_toTemperedDistribution_eq

/-- **Seregin–Zhou local improved Gagliardo–Nirenberg inequality.**
On any nontrivial finite-dimensional real inner product space `E` with radial bump `φ`, orthonormal
basis `b`, and complex Hilbert space `F`, there exists a scale- and translation-invariant constant
`C > 0` (depending only on `E, φ`) such that for every `x₀ : E`, `r > 0`, function `f : E → F`,
weak directional derivatives `g i` on `B_{2r}(x₀)`, and tempered distribution
`u ∈ \dot{B}^{-1}_{∞,∞}` locally representing `f` on `B_{2r}(x₀)` with vanishing low-frequency
realization `\dot{S}_{-k} u → 0` in `𝓢'(E, F)`, we have `‖f‖⁴ ∈ L¹(B_r(x₀))` and
`∫_{B_r(x₀)} ‖f‖⁴ ≤ C · ‖u‖_{\dot{B}^{-1}_{∞,∞}}² · (r⁻¹ ‖f‖_{L²} + ‖∇f‖_{L²})²`
on `B_{2r}(x₀)`. -/
theorem exists_local_ledoux_inequality [Nontrivial E]
    (φ : ContDiffBump (0 : E)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : E} {r : ℝ}, 0 < r →
      ∀ {f : E → F} {u : 𝓢'(E, F)} {g : ι → E → F},
        (∀ ψ : 𝓢(E, ℂ), tsupport (ψ : E → ℂ) ⊆ ball x₀ (2 * r) →
          u ψ = ∫ x in ball x₀ (2 * r), ψ x • f x) →
        u.MemHomBesov φ (-1) ∞ ∞ →
        Tendsto (fun k : ℕ ↦ homLowFreqCutoff F φ (-(k : ℤ)) u) atTop (𝓝 0) →
        MemLp f 2 (volume.restrict (ball x₀ (2 * r))) →
        (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ f (g i) (b i) ∧
          MemLp (g i) 2 (volume.restrict (ball x₀ (2 * r)))) →
        IntegrableOn (fun x : E ↦ ‖f x‖ ^ (4 : ℕ)) (ball x₀ r) volume ∧
          ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ) ≤
            C * (homBesovSeminorm φ (-1) ∞ ∞ u) ^ 2 *
              (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ)) +
                √(∑ i, ∫ x in ball x₀ (2 * r), ‖g i x‖ ^ (2 : ℕ))) ^ 2 := by
  let η_bump : ContDiffBump (0 : E) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  let η : 𝓢(E, ℂ) := (η_bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp η_bump.contDiff)
  have hη_coe (y : E) : η y = (η_bump y : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hη_zero : ∀ y : E, y ∉ closedBall (0 : E) (3 / 2) → η_bump y = 0 := fun y hy ↦ by
    refine η_bump.zero_of_le_dist ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    simpa only [dist_zero_right] using hy.le
  have hfd_cont : Continuous (fderiv ℝ η_bump) :=
    (η_bump.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  obtain ⟨K_η, hK_η_le⟩ :=
    (isCompact_closedBall (0 : E) (3 / 2)).exists_bound_of_continuousOn hfd_cont.continuousOn
  set K : ℝ := max K_η 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hfd_zero : ∀ y : E, y ∉ closedBall (0 : E) (3 / 2) → fderiv ℝ η_bump y = 0 := fun y hy ↦ by
    have hev : η_bump =ᶠ[𝓝 y] (fun _ : E ↦ (0 : ℝ)) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      exact hη_zero z hz
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hfd_le (y : E) : ‖fderiv ℝ η_bump y‖ ≤ K := by
    by_cases hy : y ∈ closedBall (0 : E) (3 / 2)
    · exact (hK_η_le y hy).trans (le_max_left _ _)
    · rw [hfd_zero y hy, norm_zero]; exact hK_nn
  obtain ⟨C_dil, C_low, hC_dil, hC_low, hscaled⟩ :=
    exists_scaled_besov_and_lowFreq_bound (F := F) φ
  obtain ⟨C_mult, hC_mult, hmult⟩ := exists_homBesovSeminorm_smulLeftCLM_le (F := F) φ η
  set C_G : ℝ := 128 / (Real.pi * φ.rIn) ^ 2
  have hC_G_pos : 0 < C_G := div_pos (by norm_num) (pow_pos (mul_pos Real.pi_pos φ.rIn_pos) 2)
  set C_B : ℝ := C_mult * (1 + C_low) * C_dil
  set C_tot : ℝ := C_G * C_B ^ 2 * (2 * max 1 (K ^ 2))
  refine ⟨C_tot, by positivity, fun {x₀} {r} hr {f} {u} {g} hu_loc hu_B hreal hf2 hg ↦ ?_⟩
  set u₁ : 𝓢'(E, F) := (r : ℂ) • dilateCLM F hr (translateCLM F x₀ u)
  obtain ⟨hu₁_B, hu₁_le, hu₁_low⟩ := hscaled x₀ hr hu_B hreal
  obtain ⟨hηu₁_B, hηu₁_le⟩ := hmult hu₁_B hu₁_low
  set f₁ : E → F := fun y ↦ (r : ℂ) • f (x₀ + r • y)
  set f_cut : E → F := fun y ↦ η_bump y • f₁ y
  have hf₁_lp : MemLp f₁ 2 (volume.restrict (ball (0 : E) 2)) :=
    (memLp_two_ball_affine x₀ hr hf2).const_smul (r : ℂ)
  have hf_cut_ind : f_cut = (ball (0 : E) 2).indicator f_cut := by
    funext y; by_cases hy : y ∈ ball (0 : E) 2
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hy' : y ∉ closedBall (0 : E) (3 / 2) := fun h ↦
        hy (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h).trans_lt (by norm_num)))
      simp [f_cut, hη_zero y hy']
  have hf_cut_lp : MemLp f_cut 2 (volume : Measure E) := by
    have hmul : MemLp f_cut 2 (volume.restrict (ball (0 : E) 2)) :=
      hf₁_lp.norm.mono'
        ((η_bump.contDiff (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable.smul
          hf₁_lp.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          simp only [f_cut, norm_smul, Real.norm_of_nonneg (η_bump.nonneg' y)]
          exact mul_le_of_le_one_left (norm_nonneg _) η_bump.le_one)
    rw [hf_cut_ind]
    exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2 hmul
  have hdist_eq : smulLeftCLM F (η : E → ℂ) u₁ =
      ((hf_cut_lp.toLp f_cut : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
    local_ledoux_cutoff_dist_eq hr η_bump hη_zero η hη_coe hu_loc hf_cut_lp
  let g₁ : ι → E → F := fun i y ↦ (r : ℂ) • (r • g i (x₀ + r • y))
  let g_cut : ι → E → F := fun i y ↦ η_bump y • g₁ i y + fderiv ℝ η_bump y (b i) • f₁ y
  obtain ⟨hg_cut_ind, hg_cut_lp, hG_dist⟩ := local_ledoux_cutoff_deriv_lp_and_dist b η_bump hη_zero
    hfd_cont hfd_zero hfd_le hr hf₁_lp hf_cut_ind hf_cut_lp hg
  obtain ⟨hf_cut_4, hledoux⟩ :=
    memLp_four_and_integral_norm_pow_four_le_homBesovSeminorm_sq φ b hf_cut_lp hG_dist
      (hdist_eq ▸ hηu₁_B)
  have hf_cut_4_int : Integrable (fun y : E ↦ ‖f_cut y‖ ^ (4 : ℕ)) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hf_cut_4.integrable_norm_rpow (by norm_num) (by norm_num)
  have hball1_eq : ∀ y ∈ ball (0 : E) 1, ‖f_cut y‖ ^ (4 : ℕ) = r ^ 4 * ‖f (x₀ + r • y)‖ ^ (4 : ℕ) :=
    fun y hy ↦ by
      simp only [f_cut, f₁, η_bump.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul,
        norm_smul, Complex.norm_of_nonneg hr.le, mul_pow]
  have hf4_int : IntegrableOn (fun x : E ↦ ‖f x‖ ^ (4 : ℕ)) (ball x₀ r) volume := by
    have h1 := ((hf_cut_4_int.integrableOn (s := ball (0 : E) 1)).congr_fun hball1_eq
      isOpen_ball.measurableSet).const_mul (r ^ 4)⁻¹
    have h2 := (integrableOn_ball_affine_iff x₀ hr (a := 1) (fun x ↦ ‖f x‖ ^ (4 : ℕ))).1
      (h1.congr (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [inv_mul_cancel_left₀ (pow_pos hr 4).ne']))
    rwa [one_mul] at h2
  refine ⟨hf4_int, ?_⟩
  have hLHS : r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ * ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ) ≤
      ∫ y : E, ‖f_cut y‖ ^ (4 : ℕ) := by
    have hset : ∫ y in ball (0 : E) 1, ‖f_cut y‖ ^ (4 : ℕ) ≤ ∫ y : E, ‖f_cut y‖ ^ (4 : ℕ) :=
      setIntegral_le_integral hf_cut_4_int (Filter.Eventually.of_forall fun _ ↦ by positivity)
    have h1 : ∫ y in ball (0 : E) 1, ‖f_cut y‖ ^ (4 : ℕ) =
        r ^ 4 * ((r ^ Module.finrank ℝ E)⁻¹ * ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ)) := by
      rw [setIntegral_congr_fun isOpen_ball.measurableSet hball1_eq, integral_const_mul,
        setIntegral_ball_affine x₀ hr (a := 1) (h := fun x ↦ ‖f x‖ ^ (4 : ℕ)), one_mul, smul_eq_mul]
    linarith
  have hBesov_sq :
      (homBesovSeminorm φ (-1) ∞ ∞ ((hf_cut_lp.toLp f_cut : Lp F 2 volume) : 𝓢'(E, F))) ^ 2 ≤
        C_B ^ 2 * (homBesovSeminorm φ (-1) ∞ ∞ u) ^ 2 := by
    rw [← hdist_eq, ← mul_pow]
    exact pow_le_pow_left₀ (homBesovSeminorm_nonneg _)
      (hηu₁_le.trans ((mul_le_mul_of_nonneg_left hu₁_le (by positivity)).trans_eq
        (by simp only [C_B]; ring))) 2
  have hgrad_sum := local_ledoux_cutoff_grad_sum_le b η_bump hfd_le hr hf2
    (fun i ↦ (hg i).2) hg_cut_ind hg_cut_lp
  have hcombined :
      r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ * ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ) ≤
        r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ *
          (C_tot * (homBesovSeminorm φ (-1) ∞ ∞ u) ^ 2 *
            (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ)) +
              √(∑ i, ∫ x in ball x₀ (2 * r), ‖g i x‖ ^ (2 : ℕ))) ^ 2) :=
    calc r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ * ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ)
        ≤ ∫ y : E, ‖f_cut y‖ ^ (4 : ℕ) := hLHS
      _ ≤ C_G * (homBesovSeminorm φ (-1) ∞ ∞ ((hf_cut_lp.toLp f_cut : Lp F 2 volume) :
            𝓢'(E, F))) ^ 2 * ∑ i, ‖(hg_cut_lp i).toLp (g_cut i)‖ ^ 2 := hledoux
      _ ≤ C_G * (C_B ^ 2 * (homBesovSeminorm φ (-1) ∞ ∞ u) ^ 2) *
            (r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹ * (2 * max 1 (K ^ 2)) *
              (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ)) +
                √(∑ i, ∫ x in ball x₀ (2 * r), ‖g i x‖ ^ (2 : ℕ))) ^ 2) := by
          gcongr
      _ = _ := by simp only [C_tot]; ring
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < r ^ 4 * (r ^ Module.finrank ℝ E)⁻¹)).1
    hcombined

/-- **Seregin–Zhou local improved Gagliardo–Nirenberg inequality for global `L²` functions.**
When `f ∈ L²(E; F)` globally, the vanishing low-frequency realization hypothesis holds
automatically via `exists_homLowFreqCutoff_eq_and_norm_le_of_lp_two`. -/
theorem exists_local_ledoux_inequality_of_memLp_two [Nontrivial E]
    (φ : ContDiffBump (0 : E)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : E} {r : ℝ}, 0 < r →
      ∀ {f : E → F} {g : ι → E → F} (hf2 : MemLp f 2 (volume : Measure E)),
        ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ →
        (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ f (g i) (b i) ∧
          MemLp (g i) 2 (volume.restrict (ball x₀ (2 * r)))) →
        IntegrableOn (fun x : E ↦ ‖f x‖ ^ (4 : ℕ)) (ball x₀ r) volume ∧
          ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ) ≤
            C * (homBesovSeminorm φ (-1) ∞ ∞
              ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F))) ^ 2 *
              (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ)) +
                √(∑ i, ∫ x in ball x₀ (2 * r), ‖g i x‖ ^ (2 : ℕ))) ^ 2 := by
  obtain ⟨C, hC, hloc⟩ := exists_local_ledoux_inequality (F := F) φ b
  refine ⟨C, hC, fun {x₀} {r} hr {f} {g} hf2 hB hg ↦ ?_⟩
  refine hloc hr (u := (hf2.toLp f : 𝓢'(E, F))) (fun ψ hψ ↦ ?_) hB ?_
    (hf2.restrict (ball x₀ (2 * r))) hg
  · rw [Lp.toTemperedDistribution_apply]
    have hcongr : ∫ x : E, ψ x • (hf2.toLp f) x = ∫ x : E, ψ x • f x :=
      integral_congr_ae (hf2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x : E ↦ ψ x • f x)
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ hm), zero_smul]).symm
  · refine tendsto_homLowFreqCutoff_neg_zero_of_norm_le
      (B := 2 * homBesovSeminorm φ (-1) ∞ ∞ ((hf2.toLp f : Lp F 2 volume) : 𝓢'(E, F))) fun J ↦ ?_
    obtain ⟨h, hh, hhn⟩ := exists_homLowFreqCutoff_eq_and_norm_le_of_lp_two φ hB J
    exact ⟨h, hh, hhn.trans_eq (by ring)⟩

end LocalLedoux

/-! ### Real scalar and real Euclidean vector specializations -/

section RealSpecializations

/-- **Real scalar Seregin–Zhou local improved Gagliardo–Nirenberg inequality.**
Applies to real-valued `f ∈ L²(E; ℝ)` complexified via `Complex.ofRealCLM.compLp`. -/
theorem exists_local_ledoux_inequality_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (φ : ContDiffBump (0 : E)) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : E} {r : ℝ}, 0 < r →
      ∀ {f : E → ℝ} {g : ι → E → ℝ} (hf2 : MemLp f 2 (volume : Measure E)),
        ((Complex.ofRealCLM.compLp (hf2.toLp f) : Lp ℂ 2 (volume : Measure E)) :
          𝓢'(E, ℂ)).MemHomBesov φ (-1) ∞ ∞ →
        (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ f (g i) (b i) ∧
          MemLp (g i) 2 (volume.restrict (ball x₀ (2 * r)))) →
        IntegrableOn (fun x : E ↦ |f x| ^ (4 : ℕ)) (ball x₀ r) volume ∧
          ∫ x in ball x₀ r, |f x| ^ (4 : ℕ) ≤
            C * (homBesovSeminorm φ (-1) ∞ ∞
              ((Complex.ofRealCLM.compLp (hf2.toLp f) : Lp ℂ 2 (volume : Measure E)) :
                𝓢'(E, ℂ))) ^ 2 *
              (r⁻¹ * √(∫ x in ball x₀ (2 * r), |f x| ^ (2 : ℕ)) +
                √(∑ i, ∫ x in ball x₀ (2 * r), |g i x| ^ (2 : ℕ))) ^ 2 := by
  obtain ⟨C, hC, hloc⟩ := exists_local_ledoux_inequality_of_memLp_two (F := ℂ) φ b
  refine ⟨C, hC, fun {x₀} {r} hr {f} {g} hf2 hB hg ↦ ?_⟩
  have hfℂ : MemLp (fun x : E ↦ (f x : ℂ)) 2 (volume : Measure E) :=
    Complex.ofRealCLM.comp_memLp' hf2
  have hlp_eq : hfℂ.toLp (fun x : E ↦ (f x : ℂ)) = Complex.ofRealCLM.compLp (hf2.toLp f) := by
    apply Lp.ext
    filter_upwards [hfℂ.coeFn_toLp, Complex.ofRealCLM.coeFn_compLp (hf2.toLp f),
      hf2.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  have hres := hloc hr hfℂ (hlp_eq.symm ▸ hB) (g := fun i x ↦ (g i x : ℂ)) fun i ↦
    ⟨(hg i).1.clm_comp Complex.ofRealCLM, Complex.ofRealCLM.comp_memLp' (hg i).2⟩
  rw [hlp_eq] at hres
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hres

/-- **Real Euclidean Seregin–Zhou local improved Gagliardo–Nirenberg inequality.**
For any `d ≥ 1`, `m : ℕ`, radial bump `φ` on `ℝᵈ`, and `f : ℝᵈ → ℝᵐ` whose complexification
`fℂ ∈ L²(ℝᵈ; ℂᵐ)` lies in `\dot{B}^{-1}_{∞,∞}(ℝᵈ; ℂᵐ)` with componentwise weak derivatives `G` on
`B_{2r}(x₀)`, we have `‖f‖⁴ ∈ L¹(B_r(x₀))` and
`∫_{B_r(x₀)} ‖f‖⁴ ≤ (C · ‖fℂ‖_{\dot{B}^{-1}_{∞,∞}})² · (r⁻¹ ‖f‖_{L²(B_{2r})} + ‖G‖_{L²(B_{2r})})²`.
For `d = m = 3`, this matches `IncompressibleNavierStokes.HasLocalL4GagliardoBoundOn` directly. -/
theorem exists_local_ledoux_inequality_euclideanReal {d m : ℕ} [NeZero d]
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}, 0 < r →
      ∀ {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
        {fℂ : Lp (EuclideanSpace ℂ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
        {G : EuclideanSpace ℝ (Fin d) → Fin m → Fin d → ℝ},
        (fℂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m)) =ᵐ[volume]
          (fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ (f x i : ℂ))) →
        (fℂ : 𝓢'(EuclideanSpace ℝ (Fin d), EuclideanSpace ℂ (Fin m))).MemHomBesov φ (-1) ∞ ∞ →
        (∀ i j, TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩
          (fun x ↦ f x i) (fun x ↦ G x i j) (EuclideanSpace.single j (1 : ℝ))) →
        IntegrableOn (fun x ↦ ∑ i, ∑ j, G x i j ^ (2 : ℕ)) (ball x₀ (2 * r)) volume →
        IntegrableOn (fun x ↦ ‖f x‖ ^ (4 : ℕ)) (ball x₀ r) volume ∧
          ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ) ≤
            (C * homBesovSeminorm φ (-1) ∞ ∞
              (fℂ : 𝓢'(EuclideanSpace ℝ (Fin d), EuclideanSpace ℂ (Fin m)))) ^ 2 *
              (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ)) +
                √(∫ x in ball x₀ (2 * r), ∑ i, ∑ j, G x i j ^ (2 : ℕ))) ^ 2 := by
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨C₀, hC₀, hloc⟩ :=
    exists_local_ledoux_inequality_of_memLp_two (F := EuclideanSpace ℂ (Fin m)) φ b
  refine ⟨√C₀, Real.sqrt_pos.2 hC₀, fun {x₀} {r} hr {f} {fℂ} {G} hfℂ_ae hB hG hG2 ↦ ?_⟩
  let fℂ_fun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ (f x i : ℂ))
  have hfℂ_mem : MemLp fℂ_fun 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Lp.memLp fℂ).ae_eq hfℂ_ae
  have hfℂ_eq : hfℂ_mem.toLp fℂ_fun = fℂ := Lp.ext (hfℂ_mem.coeFn_toLp.trans hfℂ_ae.symm)
  let gℂ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin m) :=
    fun j x ↦ WithLp.toLp 2 (fun i ↦ (G x i j : ℂ))
  let L_coord : Fin m → (ℝ →L[ℝ] EuclideanSpace ℂ (Fin m)) :=
    fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℂ))
  have hL_coord (i : Fin m) (t : ℝ) : L_coord i t = EuclideanSpace.single i (t : ℂ) := by
    simp only [L_coord, ContinuousLinearMap.toSpanSingleton_apply]
    ext k; by_cases hk : k = i
    · subst hk; simp [Complex.real_smul]
    · simp [hk]
  have hgℂ_weak (j : Fin d) :
      TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ fℂ_fun (gℂ j) (b j) := by
    have hsum := TauCeti.HasWeakLineDerivOn.sum (s := Finset.univ)
      fun i _ ↦ (hG i j).clm_comp (L_coord i)
    have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by simp [b]
    rw [hbj]
    refine (hsum.congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · ext k; simp [hL_coord, fℂ_fun]
    · ext k; simp [hL_coord, gℂ]
  have hgℂ_norm_sq (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      ‖gℂ j x‖ ^ (2 : ℕ) = ∑ i : Fin m, G x i j ^ (2 : ℕ) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [gℂ]
  have hgℂ_lp (j : Fin d) : MemLp (gℂ j) 2 (volume.restrict (ball x₀ (2 * r))) := by
    have haesm : AEStronglyMeasurable (gℂ j) (volume.restrict (ball x₀ (2 * r))) := by
      have hsum_eq : gℂ j = fun x ↦ ∑ i : Fin m, L_coord i (G x i j) := by
        funext x; ext k; simp [hL_coord, gℂ]
      rw [hsum_eq]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (L_coord i).continuous.comp_aestronglyMeasurable
          ((hG i j).locallyIntegrableOn_deriv.aestronglyMeasurable)
    refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
    refine hG2.mono' (haesm.norm.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hgℂ_norm_sq j x]
    exact Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (G x i k)) (Finset.mem_univ j)
  obtain ⟨h4_int, h4_le⟩ :=
    hloc hr hfℂ_mem (hfℂ_eq.symm ▸ hB) (g := gℂ) fun j ↦ ⟨hgℂ_weak j, hgℂ_lp j⟩
  rw [hfℂ_eq] at h4_le
  have hnorm_f (x : EuclideanSpace ℝ (Fin d)) : ‖fℂ_fun x‖ = ‖f x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [fℂ_fun]
  have hG_int_eq : ∑ j : Fin d, ∫ x in ball x₀ (2 * r), ‖gℂ j x‖ ^ (2 : ℕ) =
      ∫ x in ball x₀ (2 * r), ∑ i : Fin m, ∑ j : Fin d, G x i j ^ (2 : ℕ) := by
    rw [← integral_finsetSum _ fun j _ ↦
      (memLp_two_iff_integrable_sq_norm (hgℂ_lp j).aestronglyMeasurable).1 (hgℂ_lp j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp_rw [hgℂ_norm_sq]
    exact Finset.sum_comm
  simp_rw [hnorm_f] at h4_int h4_le
  rw [hG_int_eq] at h4_le
  rw [mul_pow, Real.sq_sqrt hC₀.le]
  exact ⟨h4_int, h4_le⟩

end RealSpecializations

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Positive non-vacuity witness for Ledoux's inequality.**
For every nontrivial finite-dimensional real inner product space `E`, radial bump `φ`, orthonormal
basis `b`, and nontrivial complex Hilbert space `F`, the vector-valued Gaussian
`f(x) = exp(-‖x‖²) • v₀` satisfies all hypotheses of Ledoux's inequality with strictly positive
`L⁴` integral, strictly positive `\dot{B}^{-1}_{∞,∞}` seminorm, and strictly positive `H¹`
Dirichlet energy. -/
theorem exists_ledoux_positive_witness [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ (f : E → F) (hf2 : MemLp f 2 (volume : Measure E)) (G : ι → Lp F 2 (volume : Measure E)),
      (∀ i, ∂_{b i} ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) = (G i : 𝓢'(E, F))) ∧
      ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ ∧
      0 < ∫ x : E, ‖f x‖ ^ (4 : ℕ) ∧
      0 < homBesovSeminorm φ (-1) ∞ ∞ ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) ∧
      0 < ∑ i, ‖G i‖ ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  set g₀ : 𝓢(E, ℂ) := SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  set L : ℂ →L[ℂ] F := ContinuousLinearMap.toSpanSingleton ℂ v₀
  set g : 𝓢(E, F) := g₀.postcompCLM L
  have hf2 : MemLp (g : E → F) 2 (volume : Measure E) := g.memLp 2 volume
  let G : ι → Lp F 2 (volume : Measure E) := fun i ↦ (∂_{b i} g).toLp 2 volume
  have hG (i : ι) :
      ∂_{b i} ((hf2.toLp (g : E → F) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
        (G i : 𝓢'(E, F)) := by
    rw [show hf2.toLp (g : E → F) = g.toLp 2 volume from rfl, Lp.toTemperedDistribution_toLp_eq,
      Lp.toTemperedDistribution_toLp_eq, lineDerivOp_toTemperedDistributionCLM_eq]
  have hB : ((hf2.toLp (g : E → F) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)).MemHomBesov
      φ (-1) ∞ ∞ := by
    rw [show hf2.toLp (g : E → F) = g.toLp 2 volume from rfl, Lp.toTemperedDistribution_toLp_eq]
    obtain ⟨f_b, hf_b, hℓ⟩ := memHomBesov_iff.1 (memHomBesov_neg_one_top_top_of_schwartz φ g₀)
    obtain ⟨B_ℓ, hB_ℓ⟩ := memℓp_infty_iff.1 hℓ
    refine memHomBesov_iff.2 ⟨fun j ↦ L.compLp (f_b j), fun j ↦ ?_, ?_⟩
    · ext ψ
      set η : 𝓢(E, ℂ) :=
        𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕⁻ ψ))
      have hcomm : homLittlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) ψ =
          L (homLittlewoodPaleyBlock ℂ φ j (g₀ : 𝓢'(E, ℂ)) ψ) := by
        simp only [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply_apply]
        change ∫ x : E, η x • L (g₀ x) = L (∫ x : E, η x • g₀ x)
        have hint : Integrable (fun x : E ↦ η x • g₀ x) volume :=
          ((SchwartzMap.smulLeftCLM ℂ (η : E → ℂ) g₀).integrable (μ := volume)).congr
            (Filter.Eventually.of_forall fun x ↦
              SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth g₀ x)
        rw [← L.integral_comp_comm hint]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [map_smul])
      rw [hcomm, hf_b j, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      have hint_b : Integrable (fun x : E ↦ ψ x • f_b j x) volume := by
        have htop : ∀ᵐ x ∂(volume : Measure E), ‖f_b j x‖ ≤ ‖f_b j‖ := by
          have h1 : ∀ᵐ x ∂(volume : Measure E), ‖f_b j x‖ₑ ≤ ‖f_b j‖ₑ := by
            rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (f_b j))]
            exact ae_le_eLpNormEssSup
          filter_upwards [h1] with x hx
          exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1
            (by simpa only [ofReal_norm] using hx)
        refine ((ψ.integrable (μ := volume)).norm.const_mul ‖f_b j‖).mono'
          (ψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (f_b j)))
          (htop.mono fun x hx ↦ ?_)
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      rw [← L.integral_comp_comm hint_b]
      exact integral_congr_ae ((L.coeFn_compLp (f_b j)).mono fun x hx ↦ by
        dsimp only; rw [hx, map_smul])
    · refine memℓp_infty ⟨‖L‖ * B_ℓ, ?_⟩
      rintro _ ⟨j, rfl⟩
      have hjb : (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f_b j‖ ≤ B_ℓ := by
        simpa only [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (norm_nonneg _))] using hB_ℓ ⟨j, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _))]
      calc (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖L.compLp (f_b j)‖
          ≤ (2 : ℝ) ^ ((-1 : ℝ) * j) * (‖L‖ * ‖f_b j‖) :=
            mul_le_mul_of_nonneg_left (L.norm_compLp_le (f_b j)) (Real.rpow_nonneg zero_le_two _)
        _ = ‖L‖ * ((2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f_b j‖) := by ring
        _ ≤ ‖L‖ * B_ℓ := mul_le_mul_of_nonneg_left hjb (norm_nonneg L)
  obtain ⟨hf4, hledoux⟩ :=
    memLp_four_and_integral_norm_pow_four_le_homBesovSeminorm_sq φ b hf2 hG hB
  have hint4 : Integrable (fun x : E ↦ ‖(g : E → F) x‖ ^ (4 : ℕ)) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hf4.integrable_norm_rpow (by norm_num) (by norm_num)
  have hpos4 : 0 < ∫ x : E, ‖(g : E → F) x‖ ^ (4 : ℕ) := by
    have hcont : Continuous (fun x : E ↦ ‖(g : E → F) x‖ ^ (4 : ℕ)) :=
      g.continuous.norm.pow 4
    have hg0 : 0 < ‖(g : E → F) 0‖ ^ (4 : ℕ) := by
      simp only [g, SchwartzMap.postcompCLM_apply, L, ContinuousLinearMap.toSpanSingleton_apply,
        g₀, SchwartzMap.gaussian_apply, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, one_smul]
      exact pow_pos (norm_pos_iff.2 hv₀) 4
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint4
      (fun _ ↦ pow_nonneg (norm_nonneg _) 4) hg0.ne'
  have hM_pos : 0 < homBesovSeminorm φ (-1) ∞ ∞
      ((hf2.toLp (g : E → F) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
    refine lt_of_le_of_ne (homBesovSeminorm_nonneg _) fun h0 ↦ ?_
    rw [← h0, zero_pow two_ne_zero, mul_zero, zero_mul] at hledoux
    linarith
  have hG_pos : 0 < ∑ i, ‖G i‖ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ ?_
    rw [← h0, mul_zero] at hledoux
    linarith
  exact ⟨(g : E → F), hf2, G, hG, hB, hpos4, hM_pos, hG_pos⟩

/-- **Sharpness witness for the local Ledoux inequality:** without the vanishing low-frequency
realization hypothesis `\dot{S}_{-k} u → 0`, a nonzero constant function `f ≡ c` satisfies all
other hypotheses of `exists_local_ledoux_inequality` with `homBesovSeminorm φ (-1) ∞ ∞ u = 0`, yet
`∫_{B_r(x₀)} ‖f‖⁴ > 0`, so no constant `C` can make the local Ledoux inequality hold. -/
theorem exists_local_ledoux_sharpness_witness [Nontrivial F]
    (φ : ContDiffBump (0 : E)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ (f : E → F) (u : 𝓢'(E, F)),
      (∀ ψ : 𝓢(E, ℂ), tsupport (ψ : E → ℂ) ⊆ ball x₀ (2 * r) →
        u ψ = ∫ x in ball x₀ (2 * r), ψ x • f x) ∧
      u.MemHomBesov φ (-1) ∞ ∞ ∧
      homBesovSeminorm φ (-1) ∞ ∞ u = 0 ∧
      MemLp f 2 (volume.restrict (ball x₀ (2 * r))) ∧
      (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ f 0 (b i) ∧
        MemLp (0 : E → F) 2 (volume.restrict (ball x₀ (2 * r)))) ∧
      ∀ C : ℝ,
        C * (homBesovSeminorm φ (-1) ∞ ∞ u) ^ 2 *
          (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖f x‖ ^ (2 : ℕ)) +
            √(∑ _i : ι, ∫ x in ball x₀ (2 * r), ‖(0 : E → F) x‖ ^ (2 : ℕ))) ^ 2 <
        ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ) := by
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  set f : E → F := fun _ ↦ c
  set f_lp : Lp F ∞ (volume : Measure E) := (memLp_top_const c).toLp f
  set u : 𝓢'(E, F) := (f_lp : 𝓢'(E, F))
  have hB : u.MemHomBesov φ (-1) ∞ ∞ :=
    memHomBesov_iff.2 ⟨0, fun j ↦ by simp [u, f_lp, f, homLittlewoodPaleyBlock_const_eq_zero],
      by simp [memℓp_infty]⟩
  have hM0 : homBesovSeminorm φ (-1) ∞ ∞ u = 0 := by
    rw [homBesovSeminorm_eq_norm_of_forall (v := 0) fun j ↦ by
      simp [u, f_lp, f, homLittlewoodPaleyBlock_const_eq_zero], norm_zero]
  have hf_loc : ∀ ψ : 𝓢(E, ℂ), tsupport (ψ : E → ℂ) ⊆ ball x₀ (2 * r) →
      u ψ = ∫ x in ball x₀ (2 * r), ψ x • f x := fun ψ hψ ↦ by
    rw [Lp.toTemperedDistribution_apply]
    have hcongr : ∫ x : E, ψ x • f_lp x = ∫ x : E, ψ x • f x :=
      integral_congr_ae ((memLp_top_const c).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x : E ↦ ψ x • f x)
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ hm), zero_smul]).symm
  have hfin : volume (ball x₀ (2 * r)) < ∞ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (ball x₀ (2 * r))) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hf2 : MemLp f 2 (volume.restrict (ball x₀ (2 * r))) := memLp_const c
  have hweak (i : ι) : TauCeti.HasWeakLineDerivOn volume ⟨ball x₀ (2 * r), isOpen_ball⟩ f 0 (b i) :=
    TauCeti.hasWeakLineDerivOn_const c
  have hpos : 0 < ∫ x in ball x₀ r, ‖f x‖ ^ (4 : ℕ) := by
    dsimp only [f]
    rw [setIntegral_const, smul_eq_mul]
    have hvol : 0 < (volume (ball x₀ r)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
    exact mul_pos hvol (pow_pos (norm_pos_iff.2 hc) 4)
  refine ⟨f, u, hf_loc, hB, hM0, hf2, fun i ↦ ⟨hweak i, MemLp.zero⟩, fun C ↦ ?_⟩
  simpa only [hM0, zero_pow two_ne_zero, mul_zero, zero_mul] using hpos

end Witnesses

end TemperedDistribution
