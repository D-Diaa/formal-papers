/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.SpacetimeSobolev

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.ApproximateIdentity
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Exterior-Vanishing Spatial Sobolev Multiplication by Smooth Coefficients

This module establishes sharp localized bounds for multiplying exterior-vanishing spatial Sobolev
fields `w ∈ ker (Wkp.restrictL (extComplOpens_le ⊤ isClosed_closedBall) m)` by smooth functions
`g ∈ C^∞(ℝ³)`:

1. **Sharp Localized Estimate (`exists_wkp_smoothMul_of_ker`)**:
   via approximate-identity mollification of width `1/(n+1)` and splitting `F_i = S.indicator F_i
   + Sᶜ.indicator F_i` across `S = closedBall 0 R`, any global `C^m` bound on `closedBall 0 (R + 1)`
   vanishes in the limit, leaving the sharp interior estimate `‖g · w‖ ≤ 2^(m + 1) * M_g * ‖w‖`
   depending only on `M_g := sup_{x ∈ closedBall 0 R, j ≤ m} ‖D^j g(x)‖`.
2. **Canonical Multiplication Operator (`wkpKerSmoothMul`)**:
   packages `w ↦ g · w` on `ker (restrictL ...)` with exterior vanishing, almost-everywhere
   pointwise value identity, sharp `2^(m + 1) * M_g * ‖w‖` bound, linearity in `g` and `w`, and
   commutation with `Wkp.lowerOrderIter`.

## Main declarations

* `HyperbolicWave.exists_wkp_smoothMul_of_ker`
* `HyperbolicWave.wkpKerSmoothMul`
* `HyperbolicWave.wkpKerSmoothMul_spec`
* `HyperbolicWave.norm_wkpKerSmoothMul_le`
* `HyperbolicWave.wkpKerSmoothMul_sub_coeff`
* `HyperbolicWave.wkpKerSmoothMul_smul_coeff`
* `HyperbolicWave.wkpKerSmoothMul_add`
* `HyperbolicWave.wkpKerSmoothMul_sub`
* `HyperbolicWave.wkpKerSmoothMul_smul`
* `HyperbolicWave.lowerOrderIter_wkpKerSmoothMul`

## Source correspondence

* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), §6.3.
* M. E. Taylor, *Partial Differential Equations III* (Springer, 2011), Ch. 13, Prop. 3.7.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma geom_two_sum_le' (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), (2 : ℝ) ^ n ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : (2 : ℝ) ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    linarith

private lemma wkp_value_sub' {m : ℕ} (u v : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m) :
    TauCeti.Wkp.value m (u - v) = TauCeti.Wkp.value m u - TauCeti.Wkp.value m v := by
  rw [← TauCeti.Wkp.valueL_apply m (u - v), map_sub, TauCeti.Wkp.valueL_apply,
    TauCeti.Wkp.valueL_apply]

private lemma exists_closedBall_ck_bound_pos {R : ℝ} (m : ℕ) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ M_g : ℝ, 0 < M_g ∧
      ∀ j ≤ m, ∀ x ∈ closedBall (0 : E3) R, ‖iteratedFDeriv ℝ j g x‖ ≤ M_g := by
  rcases (closedBall (0 : E3) R).eq_empty_or_nonempty with h_empty | hKne
  · refine ⟨1, one_pos, fun _ _ x hx ↦ ?_⟩
    rw [h_empty] at hx
    exact False.elim hx
  · have hsum_cont : ∀ s : Finset ℕ,
        Continuous (fun x : E3 ↦ ∑ j ∈ s, ‖iteratedFDeriv ℝ j g x‖) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | cons j s _ ih =>
        have hterm : Continuous (fun x : E3 ↦ ‖iteratedFDeriv ℝ j g x‖) :=
          (hg.continuous_iteratedFDeriv (by simp)).norm
        have hadd : Continuous (fun x : E3 ↦
            ‖iteratedFDeriv ℝ j g x‖ + ∑ i ∈ s, ‖iteratedFDeriv ℝ i g x‖) := Continuous.add hterm ih
        simpa only [Finset.sum_cons] using hadd
    let Φ : E3 → ℝ := fun x ↦ 1 + ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j g x‖
    have hΦ_cont : Continuous Φ := continuous_const.add (hsum_cont (Finset.range (m + 1)))
    obtain ⟨x₀, _, hx₀_max⟩ := (isCompact_closedBall (0 : E3) R).exists_isMaxOn hKne
      hΦ_cont.continuousOn
    have hΦ_ge : ∀ x, 1 ≤ Φ x := fun x ↦ by
      have hs : 0 ≤ ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j g x‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp only [Φ]; linarith
    refine ⟨Φ x₀, lt_of_lt_of_le zero_lt_one (hΦ_ge x₀), fun j hj x hx ↦ ?_⟩
    have hle : ‖iteratedFDeriv ℝ j g x‖ ≤ Φ x := by
      have hs := Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i g x‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      dsimp only [Φ]; linarith
    exact hle.trans (isMaxOn_iff.mp hx₀_max x hx)

private lemma exists_smooth_mul_compact_bound {R : ℝ} {m : ℕ} {g q : E3 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) {M' : ℝ} (hM' : 0 ≤ M')
    (hM'_bnd : ∀ j ≤ m, ∀ x ∈ closedBall (0 : E3) (R + 1), ‖iteratedFDeriv ℝ j g x‖ ≤ M')
    (hq_supp : ∀ x : E3, R + 1 < ‖x‖ → q x = 0)
    (u : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m)
    (huq : (TauCeti.Wkp.value m u : E3 → ℝ) =ᵐ[volume] q) :
    ∃ z : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m,
      ‖z‖ ≤ 2 ^ (m + 1) * M' * ‖u‖ ∧
      (TauCeti.Wkp.value m z : E3 → ℝ) =ᵐ[volume] fun x ↦ g x * q x := by
  have hgq_smooth : ContDiff ℝ ∞ (fun x ↦ g x * q x) := hg.mul hq
  have hgq_hcpt : HasCompactSupport (fun x ↦ g x * q x) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + 1))
      fun x hx ↦ by
        by_contra hx_not
        rw [mem_closedBall, dist_zero_right, not_le] at hx_not
        exact hx (by dsimp only; rw [hq_supp x hx_not, mul_zero])
  have huq_nu : (TauCeti.Wkp.value m u : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
      ((⊤ : Opens E3) : Set E3)] q := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using huq
  have hmem_q := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u
    (hq.of_le (by simp)).contDiffOn huq_nu
  have hlp_q := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m u
    (hq.of_le (by simp)).contDiffOn huq_nu
  have hmem_gq : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i (fun x ↦ g x * q x)) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := fun i _ ↦
    ((hgq_smooth.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
      (hgq_hcpt.iteratedFDeriv i)).restrict _
  have hpt_gq : ∀ i ≤ m, ∀ x : E3,
      ‖iteratedFDeriv ℝ i (fun y ↦ g y * q y) x‖ ≤
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M' *
          ‖iteratedFDeriv ℝ (i - j) q x‖ := fun i hi x ↦ by
    by_cases hxK1 : x ∈ closedBall (0 : E3) (R + 1)
    · refine (norm_iteratedFDeriv_mul_le hg hq x (n := i) (by simp)).trans ?_
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_le : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM'_bnd j hj_le x hxK1) (Nat.cast_nonneg _))
        (norm_nonneg _)
    · have hev : (fun y ↦ g y * q y) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxK1] with y hy
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
        rw [hq_supp y hy, mul_zero]
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨z, hz_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume)
    (Omega := (⊤ : Opens E3)) (p := 2) m (hgq_smooth.of_le (by simp)).contDiffOn hmem_gq
  refine ⟨z, ?_, by simpa only [Opens.coe_top, Measure.restrict_univ] using hz_ae⟩
  have hnorm_sum := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m z
    (hgq_smooth.of_le (by simp)).contDiffOn hz_ae
  have hlp_i : ∀ i ≤ m, lpNorm (iteratedFDeriv ℝ i (fun y ↦ g y * q y)) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) ≤
      (2 : ℝ) ^ i * M' * ‖u‖ := fun i hi ↦ by
    let b : ℕ → E3 → ℝ := fun j x ↦ (i.choose j : ℝ) * M' * ‖iteratedFDeriv ℝ (i - j) q x‖
    have hbm : ∀ j ∈ Finset.range (i + 1), MemLp (b j) 2
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := fun j _ ↦
      (hmem_q (i - j) (by omega)).norm.const_mul ((i.choose j : ℝ) * M')
    have hsum_mem := memLp_finsetSum' (Finset.range (i + 1)) hbm
    refine (lpNorm_mono_real hsum_mem fun x ↦ by
      simpa only [Finset.sum_apply] using hpt_gq i hi x).trans ?_
    refine (lpNorm_sum_le hbm one_le_two).trans ?_
    calc ∑ j ∈ Finset.range (i + 1),
          lpNorm (b j) 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))
        = ∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℝ) * M' * lpNorm (iteratedFDeriv ℝ (i - j) q) 2
              ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcont_ij : Continuous (iteratedFDeriv ℝ (i - j) q) :=
            hq.continuous_iteratedFDeriv (by simp)
          have hc : 0 ≤ (i.choose j : ℝ) * M' := by positivity
          have hsmul : b j = ((i.choose j : ℝ) * M') • fun x ↦ ‖iteratedFDeriv ℝ (i - j) q x‖ :=
            rfl
          rw [hsmul, lpNorm_const_smul, lpNorm_norm hcont_ij.aestronglyMeasurable,
            Real.nnNorm_of_nonneg hc, NNReal.coe_mk]
      _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M' * ‖u‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hlp_q (i - j) (by omega))
            (by positivity)
      _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (M' * ‖u‖) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (2 : ℝ) ^ i * M' * ‖u‖ := by
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  calc ‖z‖
      ≤ ∑ i ∈ Finset.range (m + 1), lpNorm (iteratedFDeriv ℝ i (fun y ↦ g y * q y)) 2
          ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := hnorm_sum
    _ ≤ ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i * M' * ‖u‖ :=
        Finset.sum_le_sum fun i hi ↦ hlp_i i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i) * (M' * ‖u‖) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 2 ^ (m + 1) * (M' * ‖u‖) :=
        mul_le_mul_of_nonneg_right (geom_two_sum_le' m) (by positivity)
    _ = 2 ^ (m + 1) * M' * ‖u‖ := by ring

/-- Existence and sharp interior `C^m` norm bound for multiplying an exterior-vanishing `Wkp`
field by a smooth coefficient `g ∈ C^∞(ℝ³)`. -/
theorem exists_wkp_smoothMul_of_ker {R : ℝ} {m : ℕ} {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hbnd : ∀ j ≤ m, ∀ x ∈ closedBall (0 : E3) R, ‖iteratedFDeriv ℝ j g x‖ ≤ M_g)
    (w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m)
    (hw : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w = 0) :
    ∃ z : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m,
      ‖z‖ ≤ 2 ^ (m + 1) * M_g * ‖w‖ ∧
      TauCeti.Wkp.restrictL (mu := volume) (p := 2)
        (TauCeti.extComplOpens_le (⊤ : Opens E3)
          (isClosed_closedBall (x := (0 : E3)) (ε := R))) m z = 0 ∧
      (TauCeti.Wkp.value m z : E3 → ℝ) =ᵐ[volume]
        fun x ↦ g x * (TauCeti.Wkp.value m w : E3 → ℝ) x := by
  let W_op := TauCeti.extComplOpens (⊤ : Opens E3)
    (isClosed_closedBall (x := (0 : E3)) (ε := R))
  let hle := TauCeti.extComplOpens_le (⊤ : Opens E3)
    (isClosed_closedBall (x := (0 : E3)) (ε := R))
  let phi : ℕ → ContDiffBump (0 : E3) := fun n ↦
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hphi_tend : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let v : ℕ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 m := fun n ↦
    TauCeti.Wkp.normedBumpL (mu := volume) (p := 2) (by norm_num) (phi n) m w
  have hv_tend : Tendsto v atTop (𝓝 w) :=
    TauCeti.Wkp.tendsto_normedBumpL (by norm_num) hphi_tend m w
  let f : ℕ → E3 → ℝ := fun n ↦
    (phi n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (TauCeti.Wkp.value m w : E3 → ℝ)
  have hf_smooth : ∀ n, ContDiff ℝ ∞ (f n) := fun n ↦ by
    have hloc : LocallyIntegrable (TauCeti.Wkp.value m w : E3 → ℝ) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (TauCeti.Wkp.value m w)).locallyIntegrable (by norm_num)
    exact (phi n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (phi n).contDiff_normed hloc
  have hf_ae : ∀ n, (TauCeti.Wkp.value m (v n) : E3 → ℝ) =ᵐ[volume] f n := fun n ↦ by
    have h1 : TauCeti.Wkp.value m (v n) =
        TauCeti.normedBumpLp (by norm_num) (phi n)
          ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))
          (TauCeti.Wkp.value m w) :=
      TauCeti.Wkp.value_normedBumpL (by norm_num) (phi n) m w
    have h2 := TauCeti.normedBumpLp_ae_eq_convolution (by norm_num) (phi n)
      (Lp.memLp (TauCeti.Wkp.value m w))
    rw [Lp.toLp_coeFn, ← h1] at h2
    simpa only [Opens.coe_top, Measure.restrict_univ] using h2
  have hw_out : ∀ᵐ y : E3 ∂volume, R < ‖y‖ → (TauCeti.Wkp.value m w : E3 → ℝ) y = 0 := by
    have hval0 : TauCeti.Wkp.value m (TauCeti.Wkp.restrictL hle m w) = 0 := by
      rw [hw, ← TauCeti.Wkp.valueL_apply, map_zero]
    have haeW : ∀ᵐ y : E3 ∂volume.restrict (W_op : Set E3),
        (TauCeti.Wkp.value m w : E3 → ℝ) y = 0 := by
      filter_upwards [(TauCeti.Wkp.value_restrictL_ae hle m w).symm,
        Lp.coeFn_zero ℝ 2 (volume.restrict (W_op : Set E3))] with y hy h0
      rw [hy, hval0, h0, Pi.zero_apply]
    rw [ae_restrict_iff' W_op.isOpen.measurableSet] at haeW
    filter_upwards [haeW] with y hy hy_gt
    apply hy
    change y ∈ (TauCeti.extComplOpens (⊤ : Opens E3)
      (isClosed_closedBall (x := (0 : E3)) (ε := R)) : Set E3)
    rw [TauCeti.coe_extComplOpens]
    refine ⟨?_, trivial⟩
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    exact hy_gt
  have hf_supp : ∀ n x, R + 1 < ‖x‖ → f n x = 0 := fun n x hx_gt ↦ by
    dsimp only [f]
    rw [convolution_def]
    refine integral_eq_zero_of_ae ?_
    have hsub : ∀ᵐ t : E3 ∂volume,
        R < ‖x - t‖ → (TauCeti.Wkp.value m w : E3 → ℝ) (x - t) = 0 :=
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hw_out
    filter_upwards [hsub] with t ht
    rw [Pi.zero_apply]
    by_cases ht_ball : t ∈ ball (0 : E3) (phi n).rOut
    · have ht_le1 : ‖t‖ ≤ 1 := by
        have ht_r : ‖t‖ < (phi n).rOut := by
          simpa only [mem_ball, dist_zero_right] using ht_ball
        have hr_le : (phi n).rOut ≤ 1 := by
          change 1 / ((n : ℝ) + 1) ≤ 1
          exact div_le_one_of_le₀ (by linarith) (by positivity)
        exact ht_r.le.trans hr_le
      have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - t) t
      have hxt_gt : R < ‖x - t‖ := by linarith
      rw [ht hxt_gt, ContinuousLinearMap.lsmul_apply, smul_zero]
    · have hzero : (phi n).normed volume t = 0 := by
        rw [← Function.notMem_support, (phi n).support_normed_eq]
        exact ht_ball
      rw [hzero, ContinuousLinearMap.lsmul_apply, zero_smul]
  obtain ⟨M', hM'_pos, hM'_bnd⟩ := exists_closedBall_ck_bound_pos (R := R + 1) m hg
  have hstep : ∀ n : ℕ, ∃ z : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m,
      ‖z‖ ≤ 2 ^ (m + 1) * M' * ‖v n‖ ∧
      (TauCeti.Wkp.value m z : E3 → ℝ) =ᵐ[volume] fun x ↦ g x * f n x := fun n ↦
    exists_smooth_mul_compact_bound hg (hf_smooth n) hM'_pos.le hM'_bnd (hf_supp n)
      (v n) (hf_ae n)
  let z : ℕ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 m := fun n ↦ (hstep n).choose
  have hz_ae : ∀ n, (TauCeti.Wkp.value m (z n) : E3 → ℝ) =ᵐ[volume] fun x ↦ g x * f n x :=
    fun n ↦ (hstep n).choose_spec.2
  have hdiff_le : ∀ l n : ℕ, ‖z l - z n‖ ≤ 2 ^ (m + 1) * M' * ‖v l - v n‖ := by
    intro l n
    have hae_diff : (TauCeti.Wkp.value m (v l - v n) : E3 → ℝ) =ᵐ[volume] f l - f n := by
      rw [wkp_value_sub']
      have hcoe := Lp.coeFn_sub (TauCeti.Wkp.value m (v l)) (TauCeti.Wkp.value m (v n))
      simp only [Opens.coe_top, Measure.restrict_univ] at hcoe
      filter_upwards [hcoe, hf_ae l, hf_ae n] with x hx hxl hxn
      rw [hx, Pi.sub_apply, hxl, hxn]; rfl
    obtain ⟨zd, hzd_n, hzd_ae⟩ := exists_smooth_mul_compact_bound hg
      ((hf_smooth l).sub (hf_smooth n)) hM'_pos.le hM'_bnd
      (fun x hx ↦ by simp only [hf_supp l x hx, hf_supp n x hx, sub_self])
      (v l - v n) hae_diff
    have hzeq : z l - z n = zd := by
      refine TauCeti.Wkp.ext m (Lp.ext ?_)
      rw [wkp_value_sub']
      have h1 := Lp.coeFn_sub (TauCeti.Wkp.value m (z l)) (TauCeti.Wkp.value m (z n))
      simp only [Opens.coe_top, Measure.restrict_univ] at h1 ⊢
      filter_upwards [h1, hz_ae l, hz_ae n, hzd_ae] with x hx hzl hzn hzd
      rw [hx, Pi.sub_apply, hzl, hzn, hzd, mul_sub]
    exact hzeq ▸ hzd_n
  have hz_cauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv_tend.cauchySeq
      (ε / (2 ^ (m + 1) * M' + 1)) (by positivity)
    refine ⟨N, fun l hl n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hdv : ‖v l - v n‖ < ε / (2 ^ (m + 1) * M' + 1) := by
      rw [← dist_eq_norm]; exact hN l hl n hn
    have hmul : 2 ^ (m + 1) * M' * ‖v l - v n‖ < (2 ^ (m + 1) * M' + 1) *
        (ε / (2 ^ (m + 1) * M' + 1)) :=
      (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hdv (by positivity))
    exact (hdiff_le l n).trans_lt (hmul.trans_eq (mul_div_cancel₀ ε (by positivity)))
  obtain ⟨zlim, hz_tend⟩ := cauchySeq_tendsto_of_complete hz_cauchy
  have hgw_mem : MemLp (fun x ↦ g x * (TauCeti.Wkp.value m w : E3 → ℝ) x) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := by
    let gCut : E3 → ℝ := (closedBall (0 : E3) (R + 1)).indicator g
    have hgCut_meas : Measurable gCut :=
      hg.continuous.measurable.indicator isClosed_closedBall.measurableSet
    have hgCut_inf : MemLp gCut ∞
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
      memLp_top_of_bound hgCut_meas.aestronglyMeasurable M' (Eventually.of_forall fun x ↦ by
        dsimp only [gCut]
        by_cases hx : x ∈ closedBall (0 : E3) (R + 1)
        · rw [indicator_of_mem hx, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
          exact hM'_bnd 0 (Nat.zero_le m) x hx
        · rw [indicator_of_notMem hx, norm_zero]
          exact hM'_pos.le)
    refine (hgCut_inf.mul (Lp.memLp (TauCeti.Wkp.value m w))).ae_eq ?_
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hw_out] with x hx
    dsimp only [gCut, Pi.mul_apply]
    by_cases hxK : x ∈ closedBall (0 : E3) (R + 1)
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, zero_mul]
      rw [mem_closedBall, dist_zero_right, not_le] at hxK
      rw [hx (by linarith), mul_zero]
  let Glim : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := hgw_mem.toLp _
  have hval_tend1 : Tendsto (fun n ↦ TauCeti.Wkp.value m (z n)) atTop
      (𝓝 (TauCeti.Wkp.value m zlim)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL m).continuous.tendsto zlim).comp hz_tend
  have hval_tend2 : Tendsto (fun n ↦ TauCeti.Wkp.value m (z n)) atTop (𝓝 Glim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n, ‖TauCeti.Wkp.value m (z n) - Glim‖ ≤
        M' * ‖TauCeti.Wkp.value m (v n) - TauCeti.Wkp.value m w‖ := fun n ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      have hs1 := Lp.coeFn_sub (TauCeti.Wkp.value m (z n)) Glim
      have hs2 := Lp.coeFn_sub (TauCeti.Wkp.value m (v n)) (TauCeti.Wkp.value m w)
      have hzn' : (TauCeti.Wkp.value m (z n) : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
          ((⊤ : Opens E3) : Set E3)] fun x ↦ g x * f n x := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hz_ae n
      have hfn' : (TauCeti.Wkp.value m (v n) : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
          ((⊤ : Opens E3) : Set E3)] f n := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hf_ae n
      have hw_out' : ∀ᵐ y : E3 ∂(volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3),
          R < ‖y‖ → (TauCeti.Wkp.value m w : E3 → ℝ) y = 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hw_out
      filter_upwards [hs1, hs2, hzn', hfn', hgw_mem.coeFn_toLp, hw_out']
        with x h1 h2 hzn hfn hG hwo
      rw [h1, Pi.sub_apply, hzn, hG, h2, Pi.sub_apply, hfn]
      by_cases hxK : x ∈ closedBall (0 : E3) (R + 1)
      · rw [← mul_sub, norm_mul]
        have hg0 : ‖g x‖ ≤ M' := by
          rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
          exact hM'_bnd 0 (Nat.zero_le m) x hxK
        exact mul_le_mul_of_nonneg_right hg0 (norm_nonneg _)
      · rw [mem_closedBall, dist_zero_right, not_le] at hxK
        simp only [hf_supp n x hxK, hwo (by linarith), mul_zero, sub_self, norm_zero]
        positivity
    have hv_val : Tendsto (fun n ↦ TauCeti.Wkp.value m (v n)) atTop
        (𝓝 (TauCeti.Wkp.value m w)) := by
      simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
        ((TauCeti.Wkp.valueL m).continuous.tendsto w).comp hv_tend
    have hrhs : Tendsto (fun n ↦ M' * ‖TauCeti.Wkp.value m (v n) - TauCeti.Wkp.value m w‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv_val)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hrhs
  have heq_G : TauCeti.Wkp.value m zlim = Glim := tendsto_nhds_unique hval_tend1 hval_tend2
  have hzlim_ae : (TauCeti.Wkp.value m zlim : E3 → ℝ) =ᵐ[volume]
      fun x ↦ g x * (TauCeti.Wkp.value m w : E3 → ℝ) x := by
    have hG_ae : (Glim : E3 → ℝ) =ᵐ[volume]
        fun x ↦ g x * (TauCeti.Wkp.value m w : E3 → ℝ) x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hgw_mem.coeFn_toLp
    filter_upwards [hG_ae] with x hx
    rw [heq_G]; exact hx
  have hzlim_ker : TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m zlim = 0 := by
    apply TauCeti.Wkp.ext m
    rw [← TauCeti.Wkp.valueL_apply m 0, map_zero]
    apply Lp.ext
    have hw_val : TauCeti.Wkp.value m (TauCeti.Wkp.restrictL hle m w) = 0 := by
      rw [hw, ← TauCeti.Wkp.valueL_apply, map_zero]
    have hzeroW : ((0 : Lp ℝ 2 ((volume : Measure E3).restrict (W_op : Set E3))) : E3 → ℝ) =ᵐ[
        (volume : Measure E3).restrict (W_op : Set E3)] 0 :=
      Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W_op : Set E3))
    filter_upwards [TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) hle m zlim,
      ae_restrict_of_ae hzlim_ae, TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) hle m w,
      hzeroW] with x hx1 hx2 hx3 hx0
    rw [hx1, hx2, ← hx3, hw_val, hx0, Pi.zero_apply, mul_zero]
  have hz_sharp : ∀ n : ℕ, ‖z n‖ ≤ 2 ^ (m + 1) * M_g * ‖v n‖ +
      2 ^ (m + 1) * M' * ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖ := by
    intro n
    let S : Set E3 := closedBall (0 : E3) R
    have hS_meas : MeasurableSet S := isClosed_closedBall.measurableSet
    have hW_eq : (W_op : Set E3) = Sᶜ := by
      ext x
      simp [W_op, TauCeti.coe_extComplOpens, S]
    have hvn_nu : (TauCeti.Wkp.value m (v n) : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
        ((⊤ : Opens E3) : Set E3)] f n := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hf_ae n
    have hmem_fn := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m (v n)
      ((hf_smooth n).of_le (by simp)).contDiffOn hvn_nu
    have hlp_fn := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m (v n)
      ((hf_smooth n).of_le (by simp)).contDiffOn hvn_nu
    have hvW_ae : (TauCeti.Wkp.value m
        (TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)) : E3 → ℝ)
        =ᵐ[volume.restrict (W_op : Set E3)] f n :=
      (TauCeti.Wkp.value_restrictL_ae hle m (v n)).trans (ae_restrict_of_ae (hf_ae n))
    have hlp_fnW := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m
      (TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n))
      ((hf_smooth n).of_le (by simp)).contDiffOn hvW_ae
    have hzn_ae : (TauCeti.Wkp.value m (z n) : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
        ((⊤ : Opens E3) : Set E3)] fun x ↦ g x * f n x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hz_ae n
    have hsum_z := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m (z n)
      (((hg.mul (hf_smooth n)).of_le (by simp)).contDiffOn) hzn_ae
    have hlp_i : ∀ i ≤ m, lpNorm (iteratedFDeriv ℝ i (fun y ↦ g y * f n y)) 2
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) ≤
        (2 : ℝ) ^ i * M_g * ‖v n‖ +
          (2 : ℝ) ^ i * M' * ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖ := by
      intro i hi
      let F_i := iteratedFDeriv ℝ i (fun y ↦ g y * f n y)
      have hgf_hcpt : HasCompactSupport (fun y ↦ g y * f n y) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + 1))
          fun x hx ↦ by
            by_contra hx_not
            rw [mem_closedBall, dist_zero_right, not_le] at hx_not
            exact hx (by dsimp only; rw [hf_supp n x hx_not, mul_zero])
      have hF_mem : MemLp F_i 2 volume :=
        ((hg.mul (hf_smooth n)).continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
          (hgf_hcpt.iteratedFDeriv i)
      have hsplit : F_i = S.indicator F_i + Sᶜ.indicator F_i := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      have hS_ind : lpNorm (S.indicator F_i) 2 volume ≤ (2 : ℝ) ^ i * M_g * ‖v n‖ := by
        let bS : ℕ → E3 → ℝ := fun j x ↦ (i.choose j : ℝ) * M_g *
          ‖iteratedFDeriv ℝ (i - j) (f n) x‖
        have hbSm : ∀ j ∈ Finset.range (i + 1), MemLp (bS j) 2 volume := fun j _ ↦ by
          have hm1 : MemLp (iteratedFDeriv ℝ (i - j) (f n)) 2 volume := by
            simpa only [Opens.coe_top, Measure.restrict_univ] using hmem_fn (i - j) (by omega)
          exact hm1.norm.const_mul ((i.choose j : ℝ) * M_g)
        have hptS : ∀ x : E3, ‖S.indicator F_i x‖ ≤ (∑ j ∈ Finset.range (i + 1), bS j) x := by
          intro x
          by_cases hxS : x ∈ S
          · rw [indicator_of_mem hxS]
            refine (norm_iteratedFDeriv_mul_le hg (hf_smooth n) x (n := i) (by simp)).trans ?_
            simp only [Finset.sum_apply]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbnd j hj_le x hxS) (Nat.cast_nonneg _))
              (norm_nonneg _)
          · rw [indicator_of_notMem hxS, norm_zero]
            simp only [Finset.sum_apply]
            exact Finset.sum_nonneg fun j _ ↦ by dsimp only [bS]; positivity
        refine (lpNorm_mono_real (memLp_finsetSum' (Finset.range (i + 1)) hbSm) hptS).trans ?_
        refine (lpNorm_sum_le hbSm one_le_two).trans ?_
        calc ∑ j ∈ Finset.range (i + 1), lpNorm (bS j) 2 volume
            = ∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * M_g * lpNorm (iteratedFDeriv ℝ (i - j) (f n)) 2
                  ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hcont_ij : Continuous (iteratedFDeriv ℝ (i - j) (f n)) :=
                (hf_smooth n).continuous_iteratedFDeriv (by simp)
              have hc : 0 ≤ (i.choose j : ℝ) * M_g := by positivity
              have hsmul : bS j = ((i.choose j : ℝ) * M_g) •
                  fun x ↦ ‖iteratedFDeriv ℝ (i - j) (f n) x‖ := rfl
              rw [hsmul, lpNorm_const_smul, lpNorm_norm hcont_ij.aestronglyMeasurable,
                Real.nnNorm_of_nonneg hc, NNReal.coe_mk, Opens.coe_top, Measure.restrict_univ]
          _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_g * ‖v n‖ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (hlp_fn (i - j) (by omega)) (by positivity)
          _ = (2 : ℝ) ^ i * M_g * ‖v n‖ := by
              rw [← Finset.sum_mul]
              have hsm : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M_g =
                  (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * M_g := (Finset.sum_mul ..).symm
              rw [hsm, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      have hW_ind : lpNorm (Sᶜ.indicator F_i) 2 volume ≤
          (2 : ℝ) ^ i * M' * ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖ := by
        have hind_eq : lpNorm (Sᶜ.indicator F_i) 2 volume =
            lpNorm F_i 2 (volume.restrict (W_op : Set E3)) := by
          rw [hW_eq, ← toReal_eLpNorm, ← toReal_eLpNorm]
          exact congrArg ENNReal.toReal
            (eLpNorm_indicator_eq_eLpNorm_restrict hS_meas.compl.nullMeasurableSet)
        rw [hind_eq]
        have hmem_fnW := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m
          (TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n))
          ((hf_smooth n).of_le (by simp)).contDiffOn hvW_ae
        let bW : ℕ → E3 → ℝ := fun j x ↦ (i.choose j : ℝ) * M' *
          ‖iteratedFDeriv ℝ (i - j) (f n) x‖
        have hbWm : ∀ j ∈ Finset.range (i + 1), MemLp (bW j) 2
            (volume.restrict (W_op : Set E3)) := fun j _ ↦
          (hmem_fnW (i - j) (by omega)).norm.const_mul ((i.choose j : ℝ) * M')
        have hptW : ∀ x : E3, ‖F_i x‖ ≤ (∑ j ∈ Finset.range (i + 1), bW j) x := fun x ↦ by
          by_cases hxK1 : x ∈ closedBall (0 : E3) (R + 1)
          · refine (norm_iteratedFDeriv_mul_le hg (hf_smooth n) x (n := i) (by simp)).trans ?_
            simp only [Finset.sum_apply]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hM'_bnd j hj_le x hxK1) (Nat.cast_nonneg _))
              (norm_nonneg _)
          · have hev : (fun y ↦ g y * f n y) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
              filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxK1] with y hy
              rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
              rw [hf_supp n y hy, mul_zero]
            change ‖iteratedFDeriv ℝ i (fun y ↦ g y * f n y) x‖ ≤ _
            rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
              norm_zero, Finset.sum_apply]
            exact Finset.sum_nonneg fun _ _ ↦ by dsimp only [bW]; positivity
        refine (lpNorm_mono_real (memLp_finsetSum' (Finset.range (i + 1)) hbWm) hptW).trans ?_
        refine (lpNorm_sum_le hbWm one_le_two).trans ?_
        calc ∑ j ∈ Finset.range (i + 1), lpNorm (bW j) 2 (volume.restrict (W_op : Set E3))
            = ∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * M' *
                  lpNorm (iteratedFDeriv ℝ (i - j) (f n)) 2 (volume.restrict (W_op : Set E3)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hcont_ij : Continuous (iteratedFDeriv ℝ (i - j) (f n)) :=
                (hf_smooth n).continuous_iteratedFDeriv (by simp)
              have hc : 0 ≤ (i.choose j : ℝ) * M' := by positivity
              have hsmul : bW j = ((i.choose j : ℝ) * M') •
                  fun x ↦ ‖iteratedFDeriv ℝ (i - j) (f n) x‖ := rfl
              rw [hsmul, lpNorm_const_smul, lpNorm_norm hcont_ij.aestronglyMeasurable,
                Real.nnNorm_of_nonneg hc, NNReal.coe_mk]
          _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M' *
                ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (hlp_fnW (i - j) (by omega)) (by positivity)
          _ = (2 : ℝ) ^ i * M' *
                ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖ := by
              rw [← Finset.sum_mul]
              have hsm : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M' =
                  (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * M' := (Finset.sum_mul ..).symm
              rw [hsm, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
      have htot : lpNorm F_i 2 volume ≤
          lpNorm (S.indicator F_i) 2 volume + lpNorm (Sᶜ.indicator F_i) 2 volume := by
        nth_rw 1 [hsplit]
        exact lpNorm_add_le (hF_mem.indicator hS_meas.nullMeasurableSet) one_le_two
      simpa only [Opens.coe_top, Measure.restrict_univ] using htot.trans (add_le_add hS_ind hW_ind)
    calc ‖z n‖
        ≤ ∑ i ∈ Finset.range (m + 1), lpNorm (iteratedFDeriv ℝ i (fun y ↦ g y * f n y)) 2
            ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := hsum_z
      _ ≤ ∑ i ∈ Finset.range (m + 1), ((2 : ℝ) ^ i * M_g * ‖v n‖ +
            (2 : ℝ) ^ i * M' * ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖) :=
          Finset.sum_le_sum fun i hi ↦ hlp_i i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = (∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i) * (M_g * ‖v n‖) +
            (∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i) *
              (M' * ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ 2 ^ (m + 1) * (M_g * ‖v n‖) +
            2 ^ (m + 1) * (M' * ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (geom_two_sum_le' m) (by positivity))
            (mul_le_mul_of_nonneg_right (geom_two_sum_le' m) (by positivity))
      _ = 2 ^ (m + 1) * M_g * ‖v n‖ +
            2 ^ (m + 1) * M' * ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖ := by
          ring
  have hres_tend : Tendsto (fun n ↦
      ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖) atTop (𝓝 0) := by
    have ht := ((TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m).continuous.tendsto w).comp
      hv_tend
    rw [hw] at ht
    simpa only [Function.comp_def, norm_zero] using ht.norm
  have hrhs_tend : Tendsto (fun n ↦ 2 ^ (m + 1) * M_g * ‖v n‖ +
      2 ^ (m + 1) * M' * ‖TauCeti.Wkp.restrictL (mu := volume) (p := 2) hle m (v n)‖)
      atTop (𝓝 (2 ^ (m + 1) * M_g * ‖w‖)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul hv_tend.norm).add (tendsto_const_nhds.mul hres_tend)
  exact ⟨zlim, le_of_tendsto_of_tendsto hz_tend.norm hrhs_tend (Eventually.of_forall hz_sharp),
    hzlim_ker, hzlim_ae⟩

/-- Canonical multiplication by a smooth scalar coefficient `g` on exterior-vanishing `W^{m,2}(ℝ³)`
elements (defaulting to `0` when the product does not exist in the kernel). -/
def wkpKerSmoothMul (R : ℝ) (m : ℕ) (g : E3 → ℝ)
    (w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 m :=
  @dite _ (∃ z : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m,
      TauCeti.Wkp.restrictL (mu := volume) (p := 2)
        (TauCeti.extComplOpens_le (⊤ : Opens E3)
          (isClosed_closedBall (x := (0 : E3)) (ε := R))) m z = 0 ∧
      (TauCeti.Wkp.value m z : E3 → ℝ) =ᵐ[volume]
        fun x ↦ g x * (TauCeti.Wkp.value m w : E3 → ℝ) x)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `HyperbolicWave.wkpKerSmoothMul`. -/
theorem wkpKerSmoothMul_def (R : ℝ) (m : ℕ) (g : E3 → ℝ)
    (w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m) :
    wkpKerSmoothMul R m g w =
      @dite _ (∃ z : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m,
          TauCeti.Wkp.restrictL (mu := volume) (p := 2)
            (TauCeti.extComplOpens_le (⊤ : Opens E3)
              (isClosed_closedBall (x := (0 : E3)) (ε := R))) m z = 0 ∧
          (TauCeti.Wkp.value m z : E3 → ℝ) =ᵐ[volume]
            fun x ↦ g x * (TauCeti.Wkp.value m w : E3 → ℝ) x)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)

/-- Exterior vanishing and pointwise `a.e.` value characterization of `wkpKerSmoothMul`. -/
theorem wkpKerSmoothMul_spec {R : ℝ} {m : ℕ} {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    {w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hw : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w = 0) :
    TauCeti.Wkp.restrictL (mu := volume) (p := 2)
        (TauCeti.extComplOpens_le (⊤ : Opens E3)
          (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (wkpKerSmoothMul R m g w) = 0 ∧
      (TauCeti.Wkp.value m (wkpKerSmoothMul R m g w) : E3 → ℝ) =ᵐ[volume]
        fun x ↦ g x * (TauCeti.Wkp.value m w : E3 → ℝ) x := by
  obtain ⟨M_g, hMg, hbnd⟩ := exists_closedBall_ck_bound_pos (R := R) m hg
  have hex := exists_wkp_smoothMul_of_ker hg hMg.le hbnd w hw
  rw [wkpKerSmoothMul_def]
  split_ifs with h
  · exact h.choose_spec
  · exact absurd ⟨hex.choose, hex.choose_spec.2⟩ h

/-- Sharp operator norm bound `‖wkpKerSmoothMul R m g w‖ ≤ 2^(m + 1) * M_g * ‖w‖` depending only
on `C^m` bounds of `g` on `closedBall 0 R`. -/
theorem norm_wkpKerSmoothMul_le {R : ℝ} {m : ℕ} {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hbnd : ∀ j ≤ m, ∀ x ∈ closedBall (0 : E3) R, ‖iteratedFDeriv ℝ j g x‖ ≤ M_g)
    {w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hw : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w = 0) :
    ‖wkpKerSmoothMul R m g w‖ ≤ 2 ^ (m + 1) * M_g * ‖w‖ := by
  obtain ⟨z, hz_n, _, hz_ae⟩ := exists_wkp_smoothMul_of_ker hg hMg hbnd w hw
  obtain ⟨_, hspec_ae⟩ := wkpKerSmoothMul_spec hg hw
  have heq : wkpKerSmoothMul R m g w = z := by
    apply TauCeti.Wkp.ext m
    apply Lp.ext
    simpa only [Opens.coe_top, Measure.restrict_univ] using hspec_ae.trans hz_ae.symm
  rwa [heq]

/-- Subtraction of `wkpKerSmoothMul` in the smooth coefficient. -/
theorem wkpKerSmoothMul_sub_coeff {R : ℝ} {m : ℕ} {g₁ g₂ : E3 → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    {w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hw : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w = 0) :
    wkpKerSmoothMul R m (g₁ - g₂) w =
      wkpKerSmoothMul R m g₁ w - wkpKerSmoothMul R m g₂ w := by
  apply TauCeti.Wkp.ext m; rw [wkp_value_sub']; apply Lp.ext
  have hs := Lp.coeFn_sub (TauCeti.Wkp.value m (wkpKerSmoothMul R m g₁ w))
    (TauCeti.Wkp.value m (wkpKerSmoothMul R m g₂ w))
  simp only [Opens.coe_top, Measure.restrict_univ] at hs ⊢
  filter_upwards [(wkpKerSmoothMul_spec (g := g₁ - g₂) (hg₁.sub hg₂) hw).2,
    (wkpKerSmoothMul_spec hg₁ hw).2, (wkpKerSmoothMul_spec hg₂ hw).2, hs] with x h0 h1 h2 hsub
  rw [h0, hsub]
  simp only [Pi.sub_apply]
  rw [h1, h2, sub_mul]

/-- Scalar homogeneity of `wkpKerSmoothMul` in the smooth coefficient. -/
theorem wkpKerSmoothMul_smul_coeff {R : ℝ} {m : ℕ} (c : ℝ) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    {w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hw : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w = 0) :
    wkpKerSmoothMul R m (c • g) w = c • wkpKerSmoothMul R m g w := by
  apply TauCeti.Wkp.ext m; rw [TauCeti.Wkp.value_smul]; apply Lp.ext
  have hs := Lp.coeFn_smul c (TauCeti.Wkp.value m (wkpKerSmoothMul R m g w))
  simp only [Opens.coe_top, Measure.restrict_univ] at hs ⊢
  filter_upwards [(wkpKerSmoothMul_spec (g := c • g) (hg.const_smul c) hw).2,
    (wkpKerSmoothMul_spec hg hw).2, hs] with x h0 h1 hsm
  rw [h0, hsm]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h1, mul_assoc]

/-- Additivity of `wkpKerSmoothMul` in the `Wkp` factor. -/
theorem wkpKerSmoothMul_add {R : ℝ} {m : ℕ} {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    {w₁ w₂ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hw₁ : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w₁ = 0)
    (hw₂ : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w₂ = 0) :
    wkpKerSmoothMul R m g (w₁ + w₂) = wkpKerSmoothMul R m g w₁ + wkpKerSmoothMul R m g w₂ := by
  have hw₁₂ : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (w₁ + w₂) = 0 := by
    rw [map_add, hw₁, hw₂, add_zero]
  apply TauCeti.Wkp.ext m; rw [TauCeti.Wkp.value_add]; apply Lp.ext
  have ha := Lp.coeFn_add (TauCeti.Wkp.value m (wkpKerSmoothMul R m g w₁))
    (TauCeti.Wkp.value m (wkpKerSmoothMul R m g w₂))
  have haw := Lp.coeFn_add (TauCeti.Wkp.value m w₁) (TauCeti.Wkp.value m w₂)
  simp only [Opens.coe_top, Measure.restrict_univ] at ha haw ⊢
  filter_upwards [(wkpKerSmoothMul_spec hg hw₁₂).2, (wkpKerSmoothMul_spec hg hw₁).2,
    (wkpKerSmoothMul_spec hg hw₂).2, ha, haw] with x h0 h1 h2 ha1 haw1
  rw [h0, ha1, Pi.add_apply, h1, h2, TauCeti.Wkp.value_add, haw1, Pi.add_apply, mul_add]

/-- Subtraction of `wkpKerSmoothMul` in the `Wkp` factor. -/
theorem wkpKerSmoothMul_sub {R : ℝ} {m : ℕ} {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    {w₁ w₂ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hw₁ : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w₁ = 0)
    (hw₂ : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w₂ = 0) :
    wkpKerSmoothMul R m g (w₁ - w₂) = wkpKerSmoothMul R m g w₁ - wkpKerSmoothMul R m g w₂ := by
  have hw₁₂ : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (w₁ - w₂) = 0 := by
    rw [map_sub, hw₁, hw₂, sub_zero]
  apply TauCeti.Wkp.ext m; rw [wkp_value_sub']; apply Lp.ext
  have hs := Lp.coeFn_sub (TauCeti.Wkp.value m (wkpKerSmoothMul R m g w₁))
    (TauCeti.Wkp.value m (wkpKerSmoothMul R m g w₂))
  have hsw := Lp.coeFn_sub (TauCeti.Wkp.value m w₁) (TauCeti.Wkp.value m w₂)
  simp only [Opens.coe_top, Measure.restrict_univ] at hs hsw ⊢
  filter_upwards [(wkpKerSmoothMul_spec hg hw₁₂).2, (wkpKerSmoothMul_spec hg hw₁).2,
    (wkpKerSmoothMul_spec hg hw₂).2, hs, hsw] with x h0 h1 h2 hs1 hsw1
  rw [h0, hs1, Pi.sub_apply, h1, h2, wkp_value_sub', hsw1, Pi.sub_apply, mul_sub]

/-- Scalar homogeneity of `wkpKerSmoothMul` in the `Wkp` factor. -/
theorem wkpKerSmoothMul_smul {R : ℝ} {m : ℕ} {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ)
    {w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hw : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w = 0) :
    wkpKerSmoothMul R m g (c • w) = c • wkpKerSmoothMul R m g w := by
  have hcw : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m (c • w) = 0 := by
    rw [map_smul, hw, smul_zero]
  apply TauCeti.Wkp.ext m
  rw [TauCeti.Wkp.value_smul]
  apply Lp.ext
  have hs := Lp.coeFn_smul c (TauCeti.Wkp.value m (wkpKerSmoothMul R m g w))
  have hsw := Lp.coeFn_smul c (TauCeti.Wkp.value m w)
  simp only [Opens.coe_top, Measure.restrict_univ] at hs hsw ⊢
  filter_upwards [(wkpKerSmoothMul_spec hg hcw).2, (wkpKerSmoothMul_spec hg hw).2, hs, hsw]
    with x h0 h1 hs1 hsw1
  rw [h0, hs1, Pi.smul_apply, smul_eq_mul, h1, TauCeti.Wkp.value_smul, hsw1, Pi.smul_apply,
    smul_eq_mul, mul_left_comm]

/-- `Wkp.lowerOrderIter` commutes with `wkpKerSmoothMul`. -/
theorem lowerOrderIter_wkpKerSmoothMul {R : ℝ} {m m' : ℕ} (hm : m' ≤ m) {g : E3 → ℝ}
    (hg : ContDiff ℝ ∞ g) {w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m}
    (hw : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m w = 0) :
    TauCeti.Wkp.lowerOrderIter hm (wkpKerSmoothMul R m g w) =
      wkpKerSmoothMul R m' g (TauCeti.Wkp.lowerOrderIter hm w) := by
  have hw' : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m'
      (TauCeti.Wkp.lowerOrderIter hm w) = 0 := by
    rw [TauCeti.Wkp.restrictL_lowerOrderIter, hw, TauCeti.Wkp.lowerOrderIter_zero]
  apply TauCeti.Wkp.ext m'
  apply Lp.ext
  have h1 := (wkpKerSmoothMul_spec hg hw).2
  have h2 := (wkpKerSmoothMul_spec hg hw').2
  rw [TauCeti.Wkp.value_lowerOrderIter] at h2 ⊢
  simpa only [Opens.coe_top, Measure.restrict_univ] using h1.trans h2.symm

end HyperbolicWave

end
