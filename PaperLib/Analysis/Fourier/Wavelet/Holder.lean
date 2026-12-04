/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Wavelet.Leader

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Integral

/-!
# Jaffard's Wavelet-Leader Characterization of Pointwise Hölder Regularity

Converse estimate and `liminf` exponent formula for Jaffard's wavelet-leader characterization of
pointwise Hölder regularity on `ℝ`, complementing `PaperLib.Analysis.Fourier.Wavelet.Leader`.

## Main declarations

* `PaperLib.MeasureTheory.waveletLeaderLogRatio`: the scale-`j` logarithmic wavelet-leader ratio
  $\log(d_j(x_0)) / \log(2^{-j})$ in `ℝ≥0∞`, guarded to take the value `⊤` whenever
  $d_j(x_0) \le 0$.
* `PaperLib.MeasureTheory.abs_waveletCoeff_le_of_pointwiseWaveletLeader_le`: single-scale
  spatial-decay bound $|c_{j,k}| \le C_1 2^{-h j} (1 + |2^j x_0 - k|)^h$ for all scales `j` and
  shifts `k`.
* `PaperLib.MeasureTheory.isPointwiseHolderAt_of_pointwiseWaveletLeader_le`,
  `PaperLib.MeasureTheory.le_pointwiseHolderExponent_of_pointwiseWaveletLeader_le`: converse part of
  Jaffard's wavelet-leader theorem for bounded globally Hölder functions.
* `PaperLib.MeasureTheory.min_pointwiseHolderExponent_eq_min_liminf`,
  `PaperLib.MeasureTheory.pointwiseHolderExponent_eq_liminf_of_lt`,
  `PaperLib.MeasureTheory.pointwiseHolderExponent_le_iff_liminf_le`,
  `PaperLib.MeasureTheory.pointwiseHolderExponent_eq_liminf`: `liminf` characterization of the
  pointwise Hölder exponent via wavelet leaders.
* `PaperLib.MeasureTheory.liminf_waveletLeaderLogRatio_const`,
  `PaperLib.MeasureTheory.pointwiseWaveletLeader_indicator_singleton_zero`: constant-function and
  singleton-indicator sharpness witnesses showing that the global Hölder hypothesis cannot be
  dropped.

* `\label{thm:wavelet-leader-converse}`:
  `PaperLib.MeasureTheory.isPointwiseHolderAt_of_pointwiseWaveletLeader_le`,
  `PaperLib.MeasureTheory.le_pointwiseHolderExponent_of_pointwiseWaveletLeader_le`.
* `\label{thm:wavelet-leader-liminf}`:
  `PaperLib.MeasureTheory.waveletLeaderLogRatio`,
  `PaperLib.MeasureTheory.min_pointwiseHolderExponent_eq_min_liminf`,
  `PaperLib.MeasureTheory.pointwiseHolderExponent_eq_liminf_of_lt`,
  `PaperLib.MeasureTheory.pointwiseHolderExponent_le_iff_liminf_le`,
  `PaperLib.MeasureTheory.pointwiseHolderExponent_eq_liminf`.
* `\label{ex:wavelet-leader-sharpness}`:
  `PaperLib.MeasureTheory.liminf_waveletLeaderLogRatio_const`,
  `PaperLib.MeasureTheory.pointwiseWaveletLeader_indicator_singleton_zero`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff

namespace PaperLib.MeasureTheory

open Wavelet

noncomputable section

/-! ### 1. Logarithmic Wavelet-Leader Ratio -/

/-- The scale-`j` logarithmic wavelet-leader ratio $\log(d_j(x_0)) / \log(2^{-j})$ in `ℝ≥0∞`,
taking the value `⊤` whenever `pointwiseWaveletLeader ψ f j x₀ ≤ 0` to guard against the totalized
Mathlib default `Real.log 0 = 0`. -/
@[expose] def waveletLeaderLogRatio (ψ f : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) : ℝ≥0∞ :=
  if pointwiseWaveletLeader ψ f j x₀ ≤ 0 then ⊤
  else ENNReal.ofReal
    (Real.log (pointwiseWaveletLeader ψ f j x₀) / Real.log ((2 : ℝ) ^ (-(j : ℤ))))

/-- Definitional unfolding of `waveletLeaderLogRatio`. -/
theorem waveletLeaderLogRatio_def (ψ f : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) :
    waveletLeaderLogRatio ψ f j x₀ =
      if pointwiseWaveletLeader ψ f j x₀ ≤ 0 then ⊤
      else ENNReal.ofReal
        (Real.log (pointwiseWaveletLeader ψ f j x₀) / Real.log ((2 : ℝ) ^ (-(j : ℤ)))) :=
  rfl

@[simp]
theorem waveletLeaderLogRatio_of_nonpos {ψ f : ℝ → ℝ} {j : ℕ} {x₀ : ℝ}
    (hd : pointwiseWaveletLeader ψ f j x₀ ≤ 0) :
    waveletLeaderLogRatio ψ f j x₀ = ⊤ := by
  simp [waveletLeaderLogRatio_def, hd]

theorem waveletLeaderLogRatio_of_pos {ψ f : ℝ → ℝ} {j : ℕ} {x₀ : ℝ}
    (hd : 0 < pointwiseWaveletLeader ψ f j x₀) :
    waveletLeaderLogRatio ψ f j x₀ =
      ENNReal.ofReal
        (Real.log (pointwiseWaveletLeader ψ f j x₀) / Real.log ((2 : ℝ) ^ (-(j : ℤ)))) := by
  simp [waveletLeaderLogRatio_def, not_le_of_gt hd]

theorem waveletLeaderLogRatio_eq_neg_div {ψ f : ℝ → ℝ} {j : ℕ} {x₀ : ℝ}
    (hd : 0 < pointwiseWaveletLeader ψ f j x₀) :
    waveletLeaderLogRatio ψ f j x₀ =
      ENNReal.ofReal
        (-Real.log (pointwiseWaveletLeader ψ f j x₀) / ((j : ℝ) * Real.log 2)) := by
  rw [waveletLeaderLogRatio_of_pos hd]
  have hlog : Real.log ((2 : ℝ) ^ (-(j : ℤ))) = -((j : ℝ) * Real.log 2) := by
    rw [Real.log_zpow]; simp
  rw [hlog, div_neg, neg_div]

theorem waveletLeaderLogRatio_zero_right (ψ : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) :
    waveletLeaderLogRatio ψ 0 j x₀ = ⊤ :=
  waveletLeaderLogRatio_of_nonpos (by simp)

theorem waveletLeaderLogRatio_zero_left (f : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) :
    waveletLeaderLogRatio 0 f j x₀ = ⊤ :=
  waveletLeaderLogRatio_of_nonpos (by simp)

theorem waveletLeaderLogRatio_const {φ ψ : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) (c : ℝ) (j : ℕ) (x₀ : ℝ) :
    waveletLeaderLogRatio ψ (fun _ ↦ c) j x₀ = ⊤ :=
  waveletLeaderLogRatio_of_nonpos (by rw [pointwiseWaveletLeader_const_eq_zero hψ c j x₀])

/-! ### 2. Coefficient Bounds and Single-Scale Leader Estimates -/

/-- Uniform bound on scaling coefficients of a bounded function against an integrable scaling
function. -/
theorem abs_waveletPhiCoeff_le_of_bounded {φ f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ B) (hφ : Integrable φ volume) (k : ℤ) :
    |waveletPhiCoeff φ f k| ≤ B * ∫ u : ℝ, |φ u| := by
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hf 0)
  have hshift : waveletPhiCoeff φ f k = ∫ u : ℝ, f (u + k) * φ u := by
    rw [waveletPhiCoeff_def]
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦ f y * φ (y - k)) (k : ℝ)).symm
  rw [hshift]
  by_cases hint : Integrable (fun u : ℝ ↦ f (u + k) * φ u) volume
  · refine abs_integral_le_integral_abs.trans ?_
    calc ∫ u : ℝ, |f (u + k) * φ u|
        ≤ ∫ u : ℝ, B * |φ u| :=
          integral_mono hint.abs (hφ.abs.const_mul B) fun u ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
      _ = B * ∫ u : ℝ, |φ u| := integral_const_mul B _
  · rw [integral_undef hint, abs_zero]
    exact mul_nonneg hB0 (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Decay of unnormalized wavelet coefficients for a bounded globally `ε`-Hölder function against
an `r`-smooth orthonormal wavelet basis. -/
theorem abs_waveletCoeff_le_of_holderWith {φ ψ f : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) {B : ℝ} (hf_bdd : ∀ x : ℝ, |f x| ≤ B)
    {Cε ε : ℝ≥0} (hε : 0 < ε) (hf_holder : HolderWith Cε ε f) (j : ℕ) (k : ℤ) :
    |waveletCoeff ψ f j k| ≤
      (Cε : ℝ) * (∫ u : ℝ, |u| ^ (ε : ℝ) * |ψ u|) * (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ)) := by
  have hm0 : ∫ u : ℝ, ψ u = 0 := by simpa using integral_pow_mul_psi_eq_zero hψ (Nat.zero_le r)
  have hint1 : Integrable (fun u : ℝ ↦ f ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) * ψ u) volume :=
    (hψ.isRapidDecay_psi.integrable.abs.const_mul B).mono'
      (((hf_holder.continuous hε).comp (continuous_const.mul
        (continuous_id.add continuous_const))).aestronglyMeasurable.mul
          hψ.isRapidDecay_psi.continuous.aestronglyMeasurable)
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _))
  have hsub : waveletCoeff ψ f j k = ∫ u : ℝ,
      (f ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) - f ((2 : ℝ) ^ (-(j : ℤ)) * k)) * ψ u := by
    rw [waveletCoeff_eq_integral_shift]; simp_rw [sub_mul]
    rw [integral_sub hint1 (hψ.isRapidDecay_psi.integrable.const_mul _), integral_const_mul, hm0,
      mul_zero, sub_zero]
  rw [hsub]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _)
    ((hψ.isRapidDecay_psi.integrable_abs_rpow_mul (ε : ℝ) (NNReal.coe_nonneg ε)).const_mul
      ((Cε : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ))))
    (.of_forall fun u ↦ ?_)).trans_eq (by rw [integral_const_mul]; ring))
  dsimp only; rw [abs_mul]
  have hhol := hf_holder.dist_le ((2 : ℝ) ^ (-(j : ℤ)) * (u + k)) ((2 : ℝ) ^ (-(j : ℤ)) * k)
  rw [Real.dist_eq, Real.dist_eq] at hhol
  have hpow : |(2 : ℝ) ^ (-(j : ℤ)) * u| ^ (ε : ℝ) =
      (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ)) * |u| ^ (ε : ℝ) := by
    rw [abs_mul, abs_of_nonneg (zpow_nonneg zero_le_two _),
      Real.mul_rpow (zpow_nonneg zero_le_two _) (abs_nonneg u),
      ← Real.rpow_intCast (2 : ℝ) (-(j : ℤ)), ← Real.rpow_mul zero_le_two]
    congr 2; simp only [Int.cast_neg, Int.cast_natCast]; ring
  rw [show (2 : ℝ) ^ (-(j : ℤ)) * (u + k) - (2 : ℝ) ^ (-(j : ℤ)) * k =
    (2 : ℝ) ^ (-(j : ℤ)) * u by ring, hpow] at hhol
  exact (mul_le_mul_of_nonneg_right hhol (abs_nonneg _)).trans_eq (by ring)

/-- Geometric containment criterion: if `(1 + |2^j x₀ - k|) * 2^{-j} ≤ 2^{-n}`, then
`dyadicCube j k` is contained in `threeDyadicCube n (dyadicIndex n x₀)`. -/
theorem dyadicCube_subset_threeDyadicCube_dyadicIndex_of_le {j n : ℕ} {k : ℤ} {x₀ : ℝ}
    (hle : (1 + |(2 : ℝ) ^ j * x₀ - k|) * (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ))) :
    dyadicCube j k ⊆ threeDyadicCube n (dyadicIndex n x₀) := by
  rw [dyadicCube_subset_threeDyadicCube_iff]
  have hx₀ := mem_dyadicCube_iff.mp (mem_dyadicCube_dyadicIndex n x₀)
  have h2jpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos zero_lt_two _
  have hsub_eq : x₀ - (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) =
      ((2 : ℝ) ^ j * x₀ - k) * (2 : ℝ) ^ (-(j : ℤ)) := by
    rw [sub_mul, mul_right_comm ((2 : ℝ) ^ j) x₀, ← zpow_natCast (2 : ℝ) j,
      ← zpow_add₀ two_ne_zero]
    simp
  have habs : |x₀ - (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))| + (2 : ℝ) ^ (-(j : ℤ)) ≤
      (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [hsub_eq, abs_mul, abs_of_pos h2jpos]; linarith
  have h1 : x₀ - (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
    (le_abs_self _).trans (by linarith)
  have h2 : (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) - x₀ + (2 : ℝ) ^ (-(j : ℤ)) ≤
      (2 : ℝ) ^ (-(n : ℤ)) := by
    linarith [neg_le_abs (x₀ - (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)))]
  constructor <;> linarith [hx₀.1, hx₀.2]

/-- Key single-scale bound on wavelet coefficients from pointwise wavelet-leader decay:
for all scales `j : ℕ` and shifts `k : ℤ`,
`|waveletCoeff ψ f j k| ≤ C₁ * 2^{-h j} * (1 + |2^j x₀ - k|)^h`. -/
theorem abs_waveletCoeff_le_of_pointwiseWaveletLeader_le {ψ f : ℝ → ℝ} {B h C x₀ : ℝ}
    (hψ : Integrable ψ volume) (hf_bdd : ∀ x : ℝ, |f x| ≤ B) (hh : 0 < h) (hC : 0 < C)
    (hlead : ∀ n : ℕ, pointwiseWaveletLeader ψ f n x₀ ≤ C * (2 : ℝ) ^ (-h * (n : ℝ)))
    (j : ℕ) (k : ℤ) :
    |waveletCoeff ψ f j k| ≤
      max (C * (2 : ℝ) ^ h) (B * ∫ u : ℝ, |ψ u|) *
        (2 : ℝ) ^ (-h * (j : ℝ)) * (1 + |(2 : ℝ) ^ j * x₀ - k|) ^ h := by
  let D : ℝ := 1 + |(2 : ℝ) ^ j * x₀ - k|
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (abs_nonneg _)
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hint0 : 0 ≤ ∫ u : ℝ, |ψ u| := integral_nonneg fun _ ↦ abs_nonneg _
  rcases le_or_gt D ((2 : ℝ) ^ j) with hle | hgt
  · let md : ℕ := Nat.ceil D
    have hmd_le : md ≤ 2 ^ j := Nat.ceil_le.mpr (by exact_mod_cast hle)
    let q : ℕ := Nat.clog 2 md
    have hq_le_j : q ≤ j := (Nat.clog_le_iff_le_pow one_lt_two).mpr hmd_le
    have hD_le_2q : D ≤ (2 : ℝ) ^ q :=
      (Nat.le_ceil D).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two md)
    have h2q_le_2D : (2 : ℝ) ^ q ≤ 2 * D := by
      rcases le_or_gt md 1 with hmd1 | hmd1
      · dsimp only [q]
        rw [Nat.clog_of_right_le_one hmd1 2, pow_zero]
        linarith
      · have hq_pos : 0 < q := Nat.clog_pos one_lt_two hmd1
        have hlt_D : ((2 ^ (q - 1) : ℕ) : ℝ) < D :=
          Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self 2 hmd1)
        have hpow_q : (2 : ℝ) ^ q = 2 * ((2 ^ (q - 1) : ℕ) : ℝ) := by
          push_cast; conv_lhs => rw [← Nat.sub_add_cancel hq_pos, pow_succ']
        linarith
    let n : ℕ := j - q
    have hnj : n + q = j := Nat.sub_add_cancel hq_le_j
    have hz_eq : (2 : ℝ) ^ q * (2 : ℝ) ^ (-(j : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) q, ← zpow_add₀ two_ne_zero]; congr 1; omega
    have hsub : dyadicCube j k ⊆ threeDyadicCube n (dyadicIndex n x₀) :=
      dyadicCube_subset_threeDyadicCube_dyadicIndex_of_le
        ((mul_le_mul_of_nonneg_right hD_le_2q (zpow_nonneg zero_le_two _)).trans_eq hz_eq)
    have h2n_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ 2 * D * (2 : ℝ) ^ (-(j : ℤ)) :=
      hz_eq ▸ mul_le_mul_of_nonneg_right h2q_le_2D (zpow_nonneg zero_le_two _)
    have hrpow_n : (2 : ℝ) ^ (-h * (n : ℝ)) ≤
        (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)) * D ^ h := by
      have hl : (2 : ℝ) ^ (-h * (n : ℝ)) = ((2 : ℝ) ^ (-(n : ℤ))) ^ h := by
        rw [← Real.rpow_intCast (2 : ℝ) (-(n : ℤ)), ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; ring
      have hr : (2 * D * (2 : ℝ) ^ (-(j : ℤ))) ^ h =
          (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)) * D ^ h := by
        rw [Real.mul_rpow (by positivity) (zpow_nonneg zero_le_two _),
          Real.mul_rpow zero_le_two (by positivity),
          ← Real.rpow_intCast (2 : ℝ) (-(j : ℤ)), ← Real.rpow_mul zero_le_two]
        rw [show ((-(j : ℤ) : ℤ) : ℝ) * h = -h * (j : ℝ) by push_cast; ring]; ring
      rw [hl, ← hr]; exact Real.rpow_le_rpow (zpow_nonneg zero_le_two _) h2n_le hh.le
    calc |waveletCoeff ψ f j k|
        ≤ C * (2 : ℝ) ^ (-h * (n : ℝ)) :=
          (abs_waveletCoeff_le_pointwiseWaveletLeader hf_bdd hψ hsub).trans (hlead n)
      _ ≤ (C * (2 : ℝ) ^ h) * (2 : ℝ) ^ (-h * (j : ℝ)) * D ^ h :=
          (mul_le_mul_of_nonneg_left hrpow_n hC.le).trans_eq (by ring)
      _ ≤ max (C * (2 : ℝ) ^ h) (B * ∫ u : ℝ, |ψ u|) * (2 : ℝ) ^ (-h * (j : ℝ)) * D ^ h := by
          gcongr; exact le_max_left _ _
  · have h1 : 1 ≤ (2 : ℝ) ^ (-h * (j : ℝ)) * D ^ h := by
      have hmul : (2 : ℝ) ^ (-h * (j : ℝ)) * ((2 : ℝ) ^ j) ^ h = 1 := by
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add zero_lt_two, show -h * (j : ℝ) + (j : ℝ) * h = 0 by ring, Real.rpow_zero]
      exact hmul.symm.trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (pow_nonneg zero_le_two j) hgt.le hh.le) (by positivity))
    calc |waveletCoeff ψ f j k|
        ≤ B * ∫ u : ℝ, |ψ u| := abs_waveletCoeff_le_of_bounded hf_bdd hψ j k
      _ ≤ (B * ∫ u : ℝ, |ψ u|) * ((2 : ℝ) ^ (-h * (j : ℝ)) * D ^ h) :=
          le_mul_of_one_le_right (mul_nonneg hB0 hint0) h1
      _ ≤ max (C * (2 : ℝ) ^ h) (B * ∫ u : ℝ, |ψ u|) * (2 : ℝ) ^ (-h * (j : ℝ)) * D ^ h := by
          rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-! ### 3. Smoothness, Summability Helpers, and Termwise Derivatives -/

private lemma abs_tsum_le_mul_of_bound {ι : Type*} {f g : ι → ℝ} (C : ℝ) {M : ℝ}
    (hC : 0 ≤ C) (hg : Summable g) (hg_le : ∑' i, g i ≤ M) (hf : ∀ i, |f i| ≤ C * g i) :
    |∑' i, f i| ≤ C * M := by
  have hsum : Summable f := (hg.mul_left C).of_norm_bounded fun i ↦ by
    simpa only [Real.norm_eq_abs] using hf i
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  simp only [Real.norm_eq_abs]
  exact ((hsum.abs.tsum_le_tsum hf (hg.mul_left C)).trans_eq tsum_mul_left).trans
    (mul_le_mul_of_nonneg_left hg_le hC)

private lemma tsum_two_rpow_neg' {α : ℝ} (hα : 0 < α) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-α * (j : ℝ))) ∧
      ∑' j : ℕ, (2 : ℝ) ^ (-α * (j : ℝ)) = (1 - (2 : ℝ) ^ (-α))⁻¹ := by
  have hhas : HasSum (fun j : ℕ ↦ (2 : ℝ) ^ (-α * (j : ℝ))) (1 - (2 : ℝ) ^ (-α))⁻¹ := by
    rw [show (fun j : ℕ ↦ (2 : ℝ) ^ (-α * (j : ℝ))) = fun j : ℕ ↦ ((2 : ℝ) ^ (-α)) ^ j from
      funext fun j ↦ by rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul zero_le_two]]
    exact hasSum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα))
  exact ⟨hhas.summable, hhas.tsum_eq⟩

private lemma summable_max_one_abs_int_inv_sq' :
    Summable (fun m : ℤ ↦ ((max (1 : ℝ) |(m : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((max (1 : ℝ) (n : ℝ)) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr (by
      simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n ↦ by
        rw [max_eq_right (by exact_mod_cast Nat.succ_pos n)]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (n : ℕ))],
    hnat.congr fun n ↦ by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n : ℕ))]⟩

private lemma peetre_inv_sq_bound {g : ℝ → ℝ} {Cg Bd : ℝ}
    (hg_dec : ∀ y : ℝ, (1 + |y|) ^ 2 * |g y| ≤ Cg) {d : ℤ → ℝ} (hd : ∀ k : ℤ, |d k| ≤ Bd)
    (a x₀ : ℝ) {x : ℝ} (hx : x ∈ Metric.ball x₀ 1) (k : ℤ) :
    |d k * g (a * x - k)| ≤
      Bd * Cg * (1 + |a| * (|x₀| + 1)) ^ 2 * ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := by
  have hCg0 : 0 ≤ Cg := (mul_nonneg (by positivity) (abs_nonneg (g 0))).trans (hg_dec 0)
  have hBd0 : 0 ≤ Bd := (abs_nonneg (d 0)).trans (hd 0)
  let R : ℝ := |a| * (|x₀| + 1)
  have hR0 : 0 ≤ R := by positivity
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hax : |a * x| ≤ R := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith [abs_sub_abs_le_abs_sub x x₀])
      (abs_nonneg a)
  have hpeetre : max (1 : ℝ) |(k : ℝ)| ≤ (1 + R) * (1 + |a * x - k|) := max_le
    (by nlinarith [abs_nonneg (a * x - k), hR0]) (by
      have h1 : |(k : ℝ)| ≤ |a * x| + |a * x - k| := by
        rw [show |(k : ℝ)| = |a * x - (a * x - k)| by ring_nf]; exact abs_sub _ _
      nlinarith [abs_nonneg (a * x - k), hR0])
  have hinv_le : ((1 + |a * x - k|) ^ 2)⁻¹ ≤ (1 + R) ^ 2 * ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm (((1 + |a * x - k|) ^ 2)⁻¹),
      ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hpeetre 2
  have hdec : |g (a * x - k)| ≤ Cg * ((1 + |a * x - k|) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact hg_dec (a * x - k)
  rw [abs_mul]
  calc |d k| * |g (a * x - k)|
      ≤ Bd * (Cg * ((1 + |a * x - k|) ^ 2)⁻¹) := mul_le_mul (hd k) hdec (abs_nonneg _) hBd0
    _ ≤ Bd * (Cg * ((1 + R) ^ 2 * ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹)) := by gcongr
    _ = Bd * Cg * (1 + R) ^ 2 * ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := by ring

private lemma continuous_affineSeries {g : ℝ → ℝ} (hg : IsRapidDecay g 0)
    {d : ℤ → ℝ} {Bd : ℝ} (hd : ∀ k : ℤ, |d k| ≤ Bd) (a : ℝ) :
    Continuous (fun x : ℝ ↦ ∑' k : ℤ, d k * g (a * x - k)) := by
  obtain ⟨Cg, _, hCg⟩ := hg.decay_zero 2
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑' k : ℤ, d k * g (a * x - k)) (Metric.ball x₀ 1) :=
    continuousOn_tsum
      (fun k ↦ (continuous_const.mul
        (hg.continuous.comp
          ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn)
      (summable_max_one_abs_int_inv_sq'.mul_left (Bd * Cg * (1 + |a| * (|x₀| + 1)) ^ 2))
      fun k x hx ↦ by rw [Real.norm_eq_abs]; exact peetre_inv_sq_bound hCg hd a x₀ hx k
  exact hcont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

private lemma hasDerivAt_affineSeries {g : ℝ → ℝ} (hg : IsRapidDecay g 1)
    {d : ℤ → ℝ} {Bd : ℝ} (hd : ∀ k : ℤ, |d k| ≤ Bd) (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∑' k : ℤ, d k * g (a * y - k))
      (∑' k : ℤ, (a * d k) * _root_.deriv g (a * x - k)) x := by
  obtain ⟨Cg, _, hCg⟩ := hg.decay_zero 2
  obtain ⟨Cg', _, hCg'⟩ := (hg.deriv le_rfl).decay_zero 2
  have hdiff : Differentiable ℝ g := hg.contDiff.differentiable one_ne_zero
  have hsum0 : Summable (fun k : ℤ ↦ d k * g (a * x - k)) :=
    (summable_max_one_abs_int_inv_sq'.mul_left
      (Bd * Cg * (1 + |a| * (|x| + 1)) ^ 2)).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs]
        exact peetre_inv_sq_bound hCg hd a x (Metric.mem_ball_self one_pos) k
  have hderiv_k : ∀ (k : ℤ) (y : ℝ), y ∈ Metric.ball x 1 →
      HasDerivAt (fun z : ℝ ↦ d k * g (a * z - k)) ((a * d k) * _root_.deriv g (a * y - k)) y :=
    fun k y _ ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ a * z - (k : ℝ)) a y := by
        simpa using ((hasDerivAt_id y).const_mul a).sub_const (k : ℝ)
      exact ((hdiff.differentiableAt.hasDerivAt.comp y hlin).const_mul (d k)).congr_deriv (by ring)
  have hbound : ∀ (k : ℤ) (y : ℝ), y ∈ Metric.ball x 1 →
      ‖(a * d k) * _root_.deriv g (a * y - k)‖ ≤
        (|a| * Bd) * Cg' * (1 + |a| * (|x| + 1)) ^ 2 * ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ :=
    fun k y hy ↦ by
      rw [Real.norm_eq_abs]
      exact peetre_inv_sq_bound hCg' (d := fun j ↦ a * d j)
        (fun j ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd j) (abs_nonneg a)) a x hy k
  exact hasDerivAt_tsum_of_isPreconnected
    (summable_max_one_abs_int_inv_sq'.mul_left ((|a| * Bd) * Cg' * (1 + |a| * (|x| + 1)) ^ 2))
    Metric.isOpen_ball (convex_ball x 1).isPreconnected hderiv_k hbound
    (Metric.mem_ball_self one_pos) hsum0 (Metric.mem_ball_self one_pos)

private lemma contDiff_and_iteratedDeriv_affineSeries :
    ∀ (n : ℕ) (g : ℝ → ℝ) (d : ℤ → ℝ) (Bd a : ℝ),
      IsRapidDecay g n → (∀ k : ℤ, |d k| ≤ Bd) →
      ContDiff ℝ n (fun x : ℝ ↦ ∑' k : ℤ, d k * g (a * x - k)) ∧
        ∀ i ≤ n, ∀ x : ℝ,
          iteratedDeriv i (fun y : ℝ ↦ ∑' k : ℤ, d k * g (a * y - k)) x =
            a ^ i * ∑' k : ℤ, d k * iteratedDeriv i g (a * x - k)
  | 0, g, d, Bd, a, hg, hd => by
    refine ⟨contDiff_zero.mpr (continuous_affineSeries hg hd a), fun i hi x ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi; simp
  | n + 1, g, d, Bd, a, hg, hd => by
    have hderiv_at : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ∑' k : ℤ, d k * g (a * y - k))
        (∑' k : ℤ, (a * d k) * _root_.deriv g (a * x - k)) x :=
      fun x ↦ hasDerivAt_affineSeries (hg.of_le (by omega)) hd a x
    have hderiv_eq : _root_.deriv (fun y : ℝ ↦ ∑' k : ℤ, d k * g (a * y - k)) =
        fun x : ℝ ↦ ∑' k : ℤ, (a * d k) * _root_.deriv g (a * x - k) :=
      funext fun x ↦ (hderiv_at x).deriv
    have hd' : ∀ k : ℤ, |a * d k| ≤ |a| * Bd :=
      fun k ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd k) (abs_nonneg a)
    obtain ⟨hcd_d, hiter_d⟩ :=
      contDiff_and_iteratedDeriv_affineSeries n (_root_.deriv g) (fun k ↦ a * d k) (|a| * Bd) a
        (by simpa using hg.deriv (Nat.succ_pos n)) hd'
    refine ⟨?_, fun i hi x ↦ ?_⟩
    · rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by simp, contDiff_succ_iff_deriv]
      exact ⟨fun x ↦ (hderiv_at x).differentiableAt, fun hω ↦ absurd hω (by simp),
        by rwa [hderiv_eq]⟩
    · cases i with
      | zero => simp
      | succ i =>
        rw [iteratedDeriv_succ', hderiv_eq, hiter_d i (Nat.le_of_succ_le_succ hi)]
        have hpull : ∑' k : ℤ, (a * d k) * iteratedDeriv i (_root_.deriv g) (a * x - k) =
            a * ∑' k : ℤ, d k * iteratedDeriv (i + 1) g (a * x - k) := by
          simp_rw [← iteratedDeriv_succ', mul_assoc]; exact tsum_mul_left
        rw [hpull, pow_succ']; ring

/-! ### 4. Converse Part of Jaffard's Wavelet-Leader Theorem -/

private lemma isPointwiseHolderAt_waveletPhi_series {φ f : ℝ → ℝ} {m : ℕ} {B h' x₀ : ℝ}
    (hφ : IsRapidDecay φ (m + 1)) (hf_bdd : ∀ x : ℝ, |f x| ≤ B)
    (hh'0 : 0 < h') (hm : h' < ((m + 1 : ℕ) : ℝ)) :
    IsPointwiseHolderAt (fun x : ℝ ↦ ∑' k : ℤ, waveletPhiCoeff φ f k * φ (x - k)) h' x₀ := by
  have hC_bdd : ∀ k : ℤ, |waveletPhiCoeff φ f k| ≤ B * ∫ u : ℝ, |φ u| :=
    fun k ↦ abs_waveletPhiCoeff_le_of_bounded hf_bdd hφ.integrable k
  have hcd : ContDiff ℝ (m + 1 : ℕ)
      (fun x : ℝ ↦ ∑' k : ℤ, waveletPhiCoeff φ f k * φ (1 * x - k)) :=
    (contDiff_and_iteratedDeriv_affineSeries (m + 1) φ (waveletPhiCoeff φ f)
      (B * ∫ u : ℝ, |φ u|) 1 hφ hC_bdd).1
  simp only [one_mul] at hcd
  exact ((hcd.contDiffOn (s := Metric.ball x₀ 1)).isPointwiseHolderAt one_pos
    (Nat.succ_pos m)).antitone hh'0 hm.le

private lemma abs_iteratedDeriv_waveletLevel_le {φ ψ f : ℝ → ℝ} {r m : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) (hr : m + 1 ≤ r)
    {B h C x₀ : ℝ} (hf_bdd : ∀ x : ℝ, |f x| ≤ B) (hh : 0 < h) (hC : 0 < C)
    (hlead : ∀ n : ℕ, pointwiseWaveletLeader ψ f n x₀ ≤ C * (2 : ℝ) ^ (-h * (n : ℝ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ℕ), i ≤ m + 1 → ∀ (j : ℕ) (y : ℝ),
      (2 : ℝ) ^ j * |y - x₀| ≤ 1 →
      |iteratedDeriv i (fun z : ℝ ↦ ∑' k : ℤ, waveletCoeff ψ f j k * ψ ((2 : ℝ) ^ j * z - k)) y| ≤
        K * (2 : ℝ) ^ (((i : ℝ) - h) * (j : ℝ)) := by
  let p : ℕ := Nat.ceil h
  let C₁ : ℝ := max (C * (2 : ℝ) ^ h) (B * ∫ u : ℝ, |ψ u|)
  have _hC₁0 : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
  have hψm : IsRapidDecay ψ (m + 1) := hψ.isRapidDecay_psi.of_le hr
  have hM_all : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (i ≤ m + 1 → ∀ (j : ℕ) (y : ℝ),
      Summable (fun k : ℤ ↦
        (1 + |(2 : ℝ) ^ j * y - k|) ^ p * |iteratedDeriv i ψ ((2 : ℝ) ^ j * y - k)|) ∧
      (∑' k : ℤ, (1 + |(2 : ℝ) ^ j * y - k|) ^ p * |iteratedDeriv i ψ ((2 : ℝ) ^ j * y - k)|) ≤
        M) := by
    intro i
    by_cases him : i ≤ m + 1
    · obtain ⟨M, hM0, hM⟩ := exists_uniform_tsum_lattice_decay (g := iteratedDeriv i ψ)
        (fun N ↦ hψm.decay him N) p
      exact ⟨M, hM0, fun _ ↦ hM⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h him⟩
  choose M hM0 hM using hM_all
  let Mmax : ℝ := ∑ i ∈ Finset.range (m + 2), M i
  have hMmax0 : 0 ≤ Mmax := Finset.sum_nonneg fun i _ ↦ hM0 i
  refine ⟨C₁ * (2 : ℝ) ^ h * Mmax, by positivity, fun i hi j y hy ↦ ?_⟩
  have hiter := (contDiff_and_iteratedDeriv_affineSeries (m + 1) ψ (waveletCoeff ψ f j)
    (B * ∫ u : ℝ, |ψ u|) ((2 : ℝ) ^ j) hψm
    (fun k ↦ abs_waveletCoeff_le_of_bounded hf_bdd hψ.isRapidDecay_psi.integrable j k)).2 i hi y
  rw [hiter, abs_mul, abs_pow, abs_of_nonneg (pow_nonneg zero_le_two j)]
  have hMi_le : M i ≤ Mmax := Finset.single_le_sum (fun t _ ↦ hM0 t)
    (Finset.mem_range.mpr (by omega))
  have hsum_bd := hM i hi j y
  have htsum_abs : |∑' k : ℤ, waveletCoeff ψ f j k * iteratedDeriv i ψ ((2 : ℝ) ^ j * y - k)| ≤
      (C₁ * (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ))) * Mmax := by
    refine abs_tsum_le_mul_of_bound (C₁ * (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ)))
      (by positivity) hsum_bd.1 (hsum_bd.2.trans hMi_le) fun k ↦ ?_
    have hc := abs_waveletCoeff_le_of_pointwiseWaveletLeader_le hψ.isRapidDecay_psi.integrable
      hf_bdd hh hC hlead j k
    have hpeetre : 1 + |(2 : ℝ) ^ j * x₀ - k| ≤ 2 * (1 + |(2 : ℝ) ^ j * y - k|) := by
      have htri : |(2 : ℝ) ^ j * x₀ - k| ≤ (2 : ℝ) ^ j * |y - x₀| + |(2 : ℝ) ^ j * y - k| := by
        rw [show (2 : ℝ) ^ j * x₀ - k = (2 : ℝ) ^ j * (x₀ - y) + ((2 : ℝ) ^ j * y - k) by ring]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg zero_le_two j), abs_sub_comm x₀ y]
      linarith [abs_nonneg ((2 : ℝ) ^ j * y - k)]
    have hrpow : (1 + |(2 : ℝ) ^ j * x₀ - k|) ^ h ≤
        (2 : ℝ) ^ h * (1 + |(2 : ℝ) ^ j * y - k|) ^ p := by
      have h1 : (1 + |(2 : ℝ) ^ j * x₀ - k|) ^ h ≤
          (2 : ℝ) ^ h * (1 + |(2 : ℝ) ^ j * y - k|) ^ h :=
        (Real.rpow_le_rpow (by positivity) hpeetre hh.le).trans_eq
          (Real.mul_rpow zero_le_two (by positivity))
      have h2 : (1 + |(2 : ℝ) ^ j * y - k|) ^ h ≤ (1 + |(2 : ℝ) ^ j * y - k|) ^ p := by
        rw [← Real.rpow_natCast (1 + |(2 : ℝ) ^ j * y - k|) p]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ((2 : ℝ) ^ j * y - k)])
          (Nat.le_ceil h)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [abs_mul]
    calc |waveletCoeff ψ f j k| * |iteratedDeriv i ψ ((2 : ℝ) ^ j * y - k)|
        ≤ (C₁ * (2 : ℝ) ^ (-h * (j : ℝ)) * (1 + |(2 : ℝ) ^ j * x₀ - k|) ^ h) *
            |iteratedDeriv i ψ ((2 : ℝ) ^ j * y - k)| := by gcongr
      _ ≤ (C₁ * (2 : ℝ) ^ (-h * (j : ℝ)) * ((2 : ℝ) ^ h * (1 + |(2 : ℝ) ^ j * y - k|) ^ p)) *
            |iteratedDeriv i ψ ((2 : ℝ) ^ j * y - k)| := by gcongr
      _ = (C₁ * (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ))) *
            ((1 + |(2 : ℝ) ^ j * y - k|) ^ p * |iteratedDeriv i ψ ((2 : ℝ) ^ j * y - k)|) := by
          ring
  have hpow_mul : ((2 : ℝ) ^ j) ^ i * (2 : ℝ) ^ (-h * (j : ℝ)) =
      (2 : ℝ) ^ (((i : ℝ) - h) * (j : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (j * i), ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  calc ((2 : ℝ) ^ j) ^ i *
        |∑' k : ℤ, waveletCoeff ψ f j k * iteratedDeriv i ψ ((2 : ℝ) ^ j * y - k)|
      ≤ ((2 : ℝ) ^ j) ^ i * ((C₁ * (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (j : ℝ))) * Mmax) :=
        mul_le_mul_of_nonneg_left htsum_abs (by positivity)
    _ = (C₁ * (2 : ℝ) ^ h * Mmax) * (((2 : ℝ) ^ j) ^ i * (2 : ℝ) ^ (-h * (j : ℝ))) := by ring
    _ = (C₁ * (2 : ℝ) ^ h * Mmax) * (2 : ℝ) ^ (((i : ℝ) - h) * (j : ℝ)) := by rw [hpow_mul]

private lemma taylor_remainder_waveletLevel_le {m : ℕ} {h h' K x₀ x : ℝ}
    (hm : h' < ((m + 1 : ℕ) : ℝ)) (hK : 0 ≤ K) (hxne : x ≠ x₀) {J : ℕ}
    (hx_le : |x - x₀| ≤ (2 : ℝ) ^ (-(J + 2 : ℤ)))
    {S : ℕ → ℝ → ℝ} (hS_cd : ∀ j : ℕ, ContDiff ℝ (m + 1 : ℕ) (S j))
    (hS_bd : ∀ j : ℕ, ∀ y : ℝ, (2 : ℝ) ^ j * |y - x₀| ≤ 1 →
      |iteratedDeriv (m + 1) (S j) y| ≤ K * (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - h) * (j : ℝ)))
    {j : ℕ} (hj : j ≤ J + 1) :
    |S j x - ∑ i ∈ Finset.range (m + 1),
        (iteratedDeriv i (S j) x₀ / (i.factorial : ℝ)) * (x - x₀) ^ i| ≤
      K * |x - x₀| ^ h' * (2 : ℝ) ^ ((h' - h) * (j : ℝ)) := by
  let Pj : Polynomial ℝ := ∑ i ∈ Finset.range (m + 1),
    Polynomial.C (iteratedDeriv i (S j) x₀ / (i.factorial : ℝ)) *
      (Polynomial.X - Polynomial.C x₀) ^ i
  have hPj_eval : Pj.eval x = ∑ i ∈ Finset.range (m + 1),
      (iteratedDeriv i (S j) x₀ / (i.factorial : ℝ)) * (x - x₀) ^ i := by
    dsimp only [Pj]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
  have hPj_taylor : Pj.eval x = taylorWithinEval (S j) m (Set.uIcc x₀ x) x₀ x := by
    rw [taylor_within_apply, hPj_eval]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (Nat.le_succ m)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxne.symm)
      ((hS_cd j).contDiffAt.of_le (mod_cast hi_le)) Set.left_mem_uIcc, smul_eq_mul]
    ring
  have hS_uIcc : ContDiffOn ℝ (↑m + 1) (S j) (Set.uIcc x₀ x) := by
    simpa [Nat.cast_add, Nat.cast_one] using (hS_cd j).contDiffOn (s := Set.uIcc x₀ x)
  obtain ⟨y', hy'mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxne.symm hS_uIcc
  have hy'_dist : |y' - x₀| ≤ |x - x₀| := by
    have hy'_uIcc := Set.uIoo_subset_uIcc_self hy'mem
    rw [Set.mem_uIcc] at hy'_uIcc
    rcases hy'_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (x - x₀), neg_le_abs (x - x₀)]
  have h2j_y' : (2 : ℝ) ^ j * |y' - x₀| ≤ 1 := by
    have h2j_x : (2 : ℝ) ^ j * |x - x₀| ≤ 1 := calc
      (2 : ℝ) ^ j * |x - x₀| ≤ (2 : ℝ) ^ (J + 1) * (2 : ℝ) ^ (-(J + 2 : ℤ)) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two hj) hx_le (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by
        rw [← zpow_natCast (2 : ℝ) (J + 1), ← zpow_add₀ two_ne_zero,
          show ((J + 1 : ℕ) : ℤ) + -(J + 2 : ℤ) = -1 by omega]
        norm_num
      _ ≤ 1 := by norm_num
    exact (mul_le_mul_of_nonneg_left hy'_dist (by positivity)).trans h2j_x
  have hrem_bd : |S j x - Pj.eval x| ≤
      K * (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - h) * (j : ℝ)) * |x - x₀| ^ (m + 1) := by
    rw [hPj_taylor, hrem, abs_div, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))]
    have hfac1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    exact (div_le_self (by positivity) hfac1).trans
      (mul_le_mul_of_nonneg_right (hS_bd j y' h2j_y') (by positivity))
  have hd_pos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hxne)
  have hx_le' : |x - x₀| ≤ (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ)) := by
    refine hx_le.trans ?_
    rw [← Real.rpow_intCast (2 : ℝ) (-(J + 2 : ℤ))]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  have hpow_split : |x - x₀| ^ (m + 1) =
      |x - x₀| ^ (((m + 1 : ℕ) : ℝ) - h') * |x - x₀| ^ h' := by
    rw [← Real.rpow_natCast |x - x₀| (m + 1), ← Real.rpow_add hd_pos]; congr 1; ring
  have hpow_rem : |x - x₀| ^ (((m + 1 : ℕ) : ℝ) - h') ≤
      (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - h')) := by
    rw [Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow hd_pos.le hx_le' (sub_pos.mpr hm).le
  have hpow_2 : (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - h) * (j : ℝ)) *
        (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - h')) ≤
      (2 : ℝ) ^ ((h' - h) * (j : ℝ)) := by
    rw [← Real.rpow_add zero_lt_two]
    have hj_le : (j : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast hj
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [sub_pos.mpr hm])
  rw [← hPj_eval]
  calc |S j x - Pj.eval x|
      ≤ K * (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - h) * (j : ℝ)) *
          (|x - x₀| ^ (((m + 1 : ℕ) : ℝ) - h') * |x - x₀| ^ h') := by rwa [← hpow_split]
    _ ≤ K * (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - h) * (j : ℝ)) *
          ((2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - h')) * |x - x₀| ^ h') := by
        gcongr
    _ = K * |x - x₀| ^ h' *
          ((2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - h) * (j : ℝ)) *
            (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - h'))) := by ring
    _ ≤ K * |x - x₀| ^ h' * (2 : ℝ) ^ ((h' - h) * (j : ℝ)) := by gcongr

private lemma tail_poly_waveletLevel_le {m : ℕ} {h h' K x₀ x : ℝ}
    (hh' : h' < h) (hm_le : (m : ℝ) ≤ h') (hK : 0 ≤ K) (hxne : x ≠ x₀) {J : ℕ}
    (hx_gt : (2 : ℝ) ^ (-(J + 3 : ℤ)) < |x - x₀|)
    {S : ℕ → ℝ → ℝ}
    (hS_x₀ : ∀ i ≤ m, ∀ j : ℕ,
      |iteratedDeriv i (S j) x₀| ≤ K * (2 : ℝ) ^ (((i : ℝ) - h) * (j : ℝ))) :
    let Pj := fun j z ↦ ∑ i ∈ Finset.range (m + 1),
      (iteratedDeriv i (S j) x₀ / (i.factorial : ℝ)) * (z - x₀) ^ i
    Summable (fun j : ℕ ↦ Pj j x) ∧
      |∑' j : ℕ, Pj (j + (J + 2)) x| ≤
        ((m + 1 : ℝ) * K * (2 : ℝ) ^ h' * (1 - (2 : ℝ) ^ (h' - h))⁻¹) * |x - x₀| ^ h' := by
  intro Pj
  have hδ : 0 < h - h' := sub_pos.mpr hh'
  have hgeom := tsum_two_rpow_neg' hδ
  have hd_pos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hxne)
  have hsum_P : Summable (fun j : ℕ ↦ Pj j x) := by
    refine summable_sum fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hih : 0 < h - (i : ℝ) := by
      have : (i : ℝ) ≤ m := by exact_mod_cast him
      linarith [hm_le]
    refine (((tsum_two_rpow_neg' hih).1).mul_left (K * |x - x₀| ^ i)).of_norm_bounded fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (i.factorial : ℝ))]
    have hfac : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    calc |iteratedDeriv i (S j) x₀| / (i.factorial : ℝ) * |x - x₀| ^ i
        ≤ |iteratedDeriv i (S j) x₀| * |x - x₀| ^ i :=
          mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hfac) (by positivity)
      _ ≤ (K * (2 : ℝ) ^ (((i : ℝ) - h) * (j : ℝ))) * |x - x₀| ^ i :=
          mul_le_mul_of_nonneg_right (hS_x₀ i him j) (by positivity)
      _ = K * |x - x₀| ^ i * (2 : ℝ) ^ (-(h - (i : ℝ)) * (j : ℝ)) := by
          rw [mul_right_comm K]; congr 2; ring
  have _hshift_sum : Summable (fun j : ℕ ↦ Pj (j + (J + 2)) x) :=
    (summable_nat_add_iff (J + 2)).mpr hsum_P
  refine ⟨hsum_P, ?_⟩
  have hterm_j : ∀ j : ℕ, |Pj (j + (J + 2)) x| ≤
      ((m + 1 : ℝ) * K * (2 : ℝ) ^ h' * |x - x₀| ^ h') * (2 : ℝ) ^ (-(h - h') * (j : ℝ)) := by
    intro j
    let j' := j + (J + 2)
    have hitem : ∀ i ∈ Finset.range (m + 1),
        |(iteratedDeriv i (S j') x₀ / (i.factorial : ℝ)) * (x - x₀) ^ i| ≤
          (K * (2 : ℝ) ^ h' * |x - x₀| ^ h') * (2 : ℝ) ^ (-(h - h') * (j' : ℝ)) := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi_le_h' : (i : ℝ) ≤ h' := (Nat.cast_le.mpr him).trans hm_le
      have hpow_split : |x - x₀| ^ i = |x - x₀| ^ ((i : ℝ) - h') * |x - x₀| ^ h' := by
        rw [← Real.rpow_natCast |x - x₀| i, ← Real.rpow_add hd_pos]; congr 1; ring
      have hgt_r : (2 : ℝ) ^ (-((J + 3 : ℕ) : ℝ)) ≤ |x - x₀| := by
        refine le_of_lt (lt_of_eq_of_lt ?_ hx_gt)
        rw [← Real.rpow_intCast (2 : ℝ) (-(J + 3 : ℤ))]; congr 1; simp
      have hpow_x : |x - x₀| ^ ((i : ℝ) - h') ≤
          (2 : ℝ) ^ (((J + 3 : ℕ) : ℝ) * (h' - (i : ℝ))) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hgt_r (sub_nonpos.mpr hi_le_h')).trans_eq
          (by rw [← Real.rpow_mul zero_le_two]; congr 1; ring)
      have hpow_2 : (2 : ℝ) ^ (((i : ℝ) - h) * (j' : ℝ)) *
            (2 : ℝ) ^ (((J + 3 : ℕ) : ℝ) * (h' - (i : ℝ))) ≤
          (2 : ℝ) ^ h' * (2 : ℝ) ^ (-(h - h') * (j' : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hJ3 : ((J + 3 : ℕ) : ℝ) ≤ (j' : ℝ) + 1 := by exact_mod_cast (by omega : J + 3 ≤ j' + 1)
        have hmul_le : ((J + 3 : ℕ) : ℝ) * (h' - (i : ℝ)) ≤ ((j' : ℝ) + 1) * (h' - (i : ℝ)) :=
          mul_le_mul_of_nonneg_right hJ3 (sub_nonneg.mpr hi_le_h')
        linarith [Nat.cast_nonneg (α := ℝ) i]
      rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (i.factorial : ℝ))]
      have hfac : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
      calc |iteratedDeriv i (S j') x₀| / (i.factorial : ℝ) * |x - x₀| ^ i
          ≤ |iteratedDeriv i (S j') x₀| * |x - x₀| ^ i :=
            mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hfac) (by positivity)
        _ ≤ (K * (2 : ℝ) ^ (((i : ℝ) - h) * (j' : ℝ))) *
              (|x - x₀| ^ ((i : ℝ) - h') * |x - x₀| ^ h') := by
            rw [hpow_split]; exact mul_le_mul_of_nonneg_right (hS_x₀ i him j') (by positivity)
        _ ≤ (K * (2 : ℝ) ^ (((i : ℝ) - h) * (j' : ℝ))) *
              ((2 : ℝ) ^ (((J + 3 : ℕ) : ℝ) * (h' - (i : ℝ))) * |x - x₀| ^ h') := by gcongr
        _ = K * |x - x₀| ^ h' * ((2 : ℝ) ^ (((i : ℝ) - h) * (j' : ℝ)) *
              (2 : ℝ) ^ (((J + 3 : ℕ) : ℝ) * (h' - (i : ℝ)))) := by ring
        _ ≤ K * |x - x₀| ^ h' * ((2 : ℝ) ^ h' * (2 : ℝ) ^ (-(h - h') * (j' : ℝ))) := by gcongr
        _ = (K * (2 : ℝ) ^ h' * |x - x₀| ^ h') * (2 : ℝ) ^ (-(h - h') * (j' : ℝ)) := by ring
    have hsum_j' : |Pj j' x| ≤ ((m + 1 : ℝ) * K * (2 : ℝ) ^ h' * |x - x₀| ^ h') *
        (2 : ℝ) ^ (-(h - h') * (j' : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hitem).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    refine hsum_j'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity))
    have hj_le : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast Nat.le_add_right j (J + 2)
    nlinarith [hδ]
  refine (abs_tsum_le_mul_of_bound ((m + 1 : ℝ) * K * (2 : ℝ) ^ h' * |x - x₀| ^ h')
    (by positivity) hgeom.1 hgeom.2.le hterm_j).trans_eq ?_
  rw [show -(h - h') = h' - h by ring]; ring

private lemma add_three_mul_two_rpow_neg_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (ht : 0 ≤ t) :
    (t + 3) * (2 : ℝ) ^ (-δ * t) ≤ 1 / (Real.log 2 * δ) + 3 := by
  have _hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : Real.log 2 * (δ * t) ≤ Real.exp (Real.log 2 * (δ * t)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hpow_pos : 0 < (2 : ℝ) ^ (δ * t) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow_eq : (2 : ℝ) ^ (δ * t) = Real.exp (Real.log 2 * (δ * t)) := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have hpow_neg : (2 : ℝ) ^ (-δ * t) = ((2 : ℝ) ^ (δ * t))⁻¹ := by
    rw [show -δ * t = -(δ * t) by ring, Real.rpow_neg zero_le_two]
  have ht_bd : t * (2 : ℝ) ^ (-δ * t) ≤ 1 / (Real.log 2 * δ) := by
    rw [hpow_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpow_pos (by positivity)]
    have hlin : t * (Real.log 2 * δ) = Real.log 2 * (δ * t) := by ring
    linarith [hexp, hpow_eq, hlin]
  have h1 : (2 : ℝ) ^ (-δ * t) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith)
  calc (t + 3) * (2 : ℝ) ^ (-δ * t) = t * (2 : ℝ) ^ (-δ * t) + 3 * (2 : ℝ) ^ (-δ * t) := by ring
    _ ≤ 1 / (Real.log 2 * δ) + 3 * 1 := by gcongr
    _ = 1 / (Real.log 2 * δ) + 3 := by ring

private lemma summable_and_abs_waveletLevel_of_holder {φ ψ f : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) {B : ℝ} (hf_bdd : ∀ x : ℝ, |f x| ≤ B)
    {Cε ε : ℝ≥0} (hε : 0 < ε) (hf_holder : HolderWith Cε ε f) {M₀ : ℝ}
    (hM₀ : ∀ (j : ℕ) (z : ℝ), Summable (fun k : ℤ ↦ |ψ ((2 : ℝ) ^ j * z - k)|) ∧
      (∑' k : ℤ, |ψ ((2 : ℝ) ^ j * z - k)|) ≤ M₀) (x : ℝ) :
    let K_hol : ℝ := (Cε : ℝ) * ∫ u : ℝ, |u| ^ (ε : ℝ) * |ψ u|
    let S : ℕ → ℝ → ℝ := fun j z ↦ ∑' k : ℤ, waveletCoeff ψ f j k * ψ ((2 : ℝ) ^ j * z - k)
    (∀ j : ℕ, |S j x| ≤ K_hol * M₀ * (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ))) ∧
      Summable (fun j : ℕ ↦ S j x) := by
  intro K_hol S
  have _hM₀0 : 0 ≤ M₀ := (tsum_nonneg fun _ ↦ abs_nonneg _).trans (hM₀ 0 0).2
  have _hK_hol0 : 0 ≤ K_hol := mul_nonneg Cε.coe_nonneg (integral_nonneg fun _ ↦ by positivity)
  have hS_bd : ∀ j : ℕ, |S j x| ≤ K_hol * M₀ * (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ)) := fun j ↦ by
    refine (abs_tsum_le_mul_of_bound (K_hol * (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ))) (by positivity)
      (hM₀ j x).1 (hM₀ j x).2 fun k ↦ ?_).trans_eq (by ring)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_waveletCoeff_le_of_holderWith hψ hf_bdd hε hf_holder j k) (abs_nonneg _)
  have hS_sum : Summable (fun j : ℕ ↦ S j x) :=
    ((tsum_two_rpow_neg' (show (0 : ℝ) < (ε : ℝ) from hε)).1.mul_left
      (K_hol * M₀)).of_norm_bounded fun j ↦ by simpa [Real.norm_eq_abs] using hS_bd j
  exact ⟨hS_bd, hS_sum⟩

private lemma intermediate_and_high_waveletLevel_le {φ ψ f : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) {B h h' x₀ : ℝ} (hf_bdd : ∀ x : ℝ, |f x| ≤ B)
    (hh'0 : 0 < h') (hh' : h' < h) {C : ℝ} (hC : 0 < C)
    (hlead : ∀ n : ℕ, pointwiseWaveletLeader ψ f n x₀ ≤ C * (2 : ℝ) ^ (-h * (n : ℝ)))
    {Cε ε : ℝ≥0} (hε : 0 < ε) (hf_holder : HolderWith Cε ε f)
    {M₀ M_h : ℝ}
    (hM₀ : ∀ (j : ℕ) (z : ℝ), Summable (fun k : ℤ ↦ |ψ ((2 : ℝ) ^ j * z - k)|) ∧
      (∑' k : ℤ, |ψ ((2 : ℝ) ^ j * z - k)|) ≤ M₀)
    (hM_h : ∀ (j : ℕ) (z : ℝ), Summable (fun k : ℤ ↦
        (1 + |(2 : ℝ) ^ j * z - k|) ^ (Nat.ceil h) * |ψ ((2 : ℝ) ^ j * z - k)|) ∧
      (∑' k : ℤ, (1 + |(2 : ℝ) ^ j * z - k|) ^ (Nat.ceil h) * |ψ ((2 : ℝ) ^ j * z - k)|) ≤ M_h) :
    ∃ K_hi : ℝ, 0 ≤ K_hi ∧ ∀ (x : ℝ) (J : ℕ),
      (2 : ℝ) ^ (-(J + 3 : ℤ)) < |x - x₀| → |x - x₀| ≤ (2 : ℝ) ^ (-(J + 2 : ℤ)) →
      let S := fun j z ↦ ∑' k : ℤ, waveletCoeff ψ f j k * ψ ((2 : ℝ) ^ j * z - k)
      let j_cut := max (J + 2) (Nat.ceil (h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ)))
      |(∑ j ∈ Finset.Ico (J + 2) j_cut, S j x) + ∑' j : ℕ, S (j + j_cut) x| ≤
        K_hi * |x - x₀| ^ h' := by
  have hh : 0 < h := hh'0.trans hh'
  have hM₀0 : 0 ≤ M₀ := (tsum_nonneg fun _ ↦ abs_nonneg _).trans (hM₀ 0 0).2
  have hM_h0 : 0 ≤ M_h := (tsum_nonneg fun _ ↦ by positivity).trans (hM_h 0 0).2
  let C₁ : ℝ := max (C * (2 : ℝ) ^ h) (B * ∫ u : ℝ, |ψ u|)
  have _hC₁0 : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
  let K_hol : ℝ := (Cε : ℝ) * ∫ u : ℝ, |u| ^ (ε : ℝ) * |ψ u|
  have _hK_hol0 : 0 ≤ K_hol := mul_nonneg Cε.coe_nonneg (integral_nonneg fun _ ↦ by positivity)
  have hgeom_e := tsum_two_rpow_neg' (show (0 : ℝ) < (ε : ℝ) from hε)
  have h1_e : 0 ≤ (1 - (2 : ℝ) ^ (-(ε : ℝ)))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [NNReal.coe_pos.mpr hε])))
  let K_mid : ℝ := C₁ * (2 : ℝ) ^ h * M_h
  let K_poly : ℝ := K_mid * (h' / (ε : ℝ) + 1) * (2 : ℝ) ^ (3 * h') *
    (1 / (Real.log 2 * (h - h')) + 3)
  let K_tail : ℝ := K_hol * M₀ * (1 - (2 : ℝ) ^ (-(ε : ℝ)))⁻¹
  have hK_poly0 : 0 ≤ K_poly := mul_nonneg (by positivity) (by positivity)
  have hK_tail0 : 0 ≤ K_tail := mul_nonneg (by positivity) h1_e
  refine ⟨K_poly + K_tail, add_nonneg hK_poly0 hK_tail0, fun x J hx_gt hx_le ↦ ?_⟩
  dsimp only
  let S : ℕ → ℝ → ℝ := fun j z ↦ ∑' k : ℤ, waveletCoeff ψ f j k * ψ ((2 : ℝ) ^ j * z - k)
  let j_cut : ℕ := max (J + 2) (Nat.ceil (h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ)))
  have hS_hol := (summable_and_abs_waveletLevel_of_holder hψ hf_bdd hε hf_holder hM₀ x).1
  have hS_mid : ∀ j : ℕ, J ≤ j → |S j x| ≤ K_mid * (2 : ℝ) ^ (-h * (J : ℝ)) := fun j hj ↦ by
    have hx_J : |x - x₀| ≤ (2 : ℝ) ^ (-(J : ℤ)) :=
      hx_le.trans (zpow_le_zpow_right₀ one_le_two (by omega))
    refine (abs_tsum_le_mul_of_bound (C₁ * (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (J : ℝ)))
      (by positivity) (hM_h j x).1 (hM_h j x).2 fun k ↦ ?_).trans_eq
      (by dsimp only [K_mid]; ring)
    have hc := abs_waveletCoeff_le_of_pointwiseWaveletLeader_le hψ.isRapidDecay_psi.integrable
      hf_bdd hh hC hlead j k
    have hpeetre : 1 + |(2 : ℝ) ^ j * x₀ - k| ≤
        (2 * (2 : ℝ) ^ (j - J)) * (1 + |(2 : ℝ) ^ j * x - k|) := by
      have htri : |(2 : ℝ) ^ j * x₀ - k| ≤ (2 : ℝ) ^ j * |x - x₀| + |(2 : ℝ) ^ j * x - k| := by
        rw [show (2 : ℝ) ^ j * x₀ - k = (2 : ℝ) ^ j * (x₀ - x) + ((2 : ℝ) ^ j * x - k) by ring]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg zero_le_two j), abs_sub_comm x₀ x]
      have h2jJ : (2 : ℝ) ^ j * |x - x₀| ≤ (2 : ℝ) ^ (j - J) := calc
        (2 : ℝ) ^ j * |x - x₀| ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (-(J : ℤ)) :=
          mul_le_mul_of_nonneg_left hx_J (by positivity)
        _ = (2 : ℝ) ^ (j - J) := by
          rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ) (j - J)]
          congr 1; omega
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (j - J) := one_le_pow₀ one_le_two
      nlinarith [abs_nonneg ((2 : ℝ) ^ j * x - k)]
    have hrpow1 : (1 + |(2 : ℝ) ^ j * x₀ - k|) ^ h ≤
        (2 : ℝ) ^ h * (2 : ℝ) ^ (h * ((j - J : ℕ) : ℝ)) * (1 + |(2 : ℝ) ^ j * x - k|) ^ h := by
      calc (1 + |(2 : ℝ) ^ j * x₀ - k|) ^ h
          ≤ ((2 * (2 : ℝ) ^ (j - J)) * (1 + |(2 : ℝ) ^ j * x - k|)) ^ h :=
            Real.rpow_le_rpow (by positivity) hpeetre hh.le
        _ = (2 : ℝ) ^ h * ((2 : ℝ) ^ (j - J)) ^ h * (1 + |(2 : ℝ) ^ j * x - k|) ^ h := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow zero_le_two (by positivity)]
        _ = (2 : ℝ) ^ h * (2 : ℝ) ^ (h * ((j - J : ℕ) : ℝ)) *
              (1 + |(2 : ℝ) ^ j * x - k|) ^ h := by
            rw [← Real.rpow_natCast (2 : ℝ) (j - J), ← Real.rpow_mul zero_le_two, mul_comm _ h]
    have hrpow2 : (1 + |(2 : ℝ) ^ j * x - k|) ^ h ≤
        (1 + |(2 : ℝ) ^ j * x - k|) ^ (Nat.ceil h) := by
      rw [← Real.rpow_natCast (1 + |(2 : ℝ) ^ j * x - k|) (Nat.ceil h)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ((2 : ℝ) ^ j * x - k)])
        (Nat.le_ceil h)
    have hpow_comb : (2 : ℝ) ^ (-h * (j : ℝ)) * (2 : ℝ) ^ (h * ((j - J : ℕ) : ℝ)) =
        (2 : ℝ) ^ (-h * (J : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; rw [Nat.cast_sub hj]; ring
    rw [abs_mul]
    calc |waveletCoeff ψ f j k| * |ψ ((2 : ℝ) ^ j * x - k)|
        ≤ (C₁ * (2 : ℝ) ^ (-h * (j : ℝ)) * (1 + |(2 : ℝ) ^ j * x₀ - k|) ^ h) *
            |ψ ((2 : ℝ) ^ j * x - k)| := by gcongr
      _ ≤ (C₁ * (2 : ℝ) ^ (-h * (j : ℝ)) *
            ((2 : ℝ) ^ h * (2 : ℝ) ^ (h * ((j - J : ℕ) : ℝ)) *
              (1 + |(2 : ℝ) ^ j * x - k|) ^ (Nat.ceil h))) * |ψ ((2 : ℝ) ^ j * x - k)| := by
          gcongr; exact hrpow1.trans (mul_le_mul_of_nonneg_left hrpow2 (by positivity))
      _ = (C₁ * (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (J : ℝ))) *
            ((1 + |(2 : ℝ) ^ j * x - k|) ^ (Nat.ceil h) * |ψ ((2 : ℝ) ^ j * x - k)|) := by
          rw [← hpow_comb]; ring
  have hx_rpow : (2 : ℝ) ^ (-h' * ((J + 3 : ℕ) : ℝ)) ≤ |x - x₀| ^ h' := by
    have hgt_r : (2 : ℝ) ^ (-((J + 3 : ℕ) : ℝ)) ≤ |x - x₀| := by
      refine le_of_lt (lt_of_eq_of_lt ?_ hx_gt)
      rw [← Real.rpow_intCast (2 : ℝ) (-(J + 3 : ℤ))]; congr 1; simp
    exact (by rw [← Real.rpow_mul zero_le_two]; congr 1; ring :
      (2 : ℝ) ^ (-h' * ((J + 3 : ℕ) : ℝ)) = ((2 : ℝ) ^ (-((J + 3 : ℕ) : ℝ))) ^ h').symm ▸
      Real.rpow_le_rpow (by positivity) hgt_r hh'0.le
  have hmid_bd : |∑ j ∈ Finset.Ico (J + 2) j_cut, S j x| ≤ K_poly * |x - x₀| ^ h' := by
    rcases le_or_gt j_cut (J + 2) with hle | hgt
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty, abs_zero]; positivity
    · have hj_cut_eq : j_cut = Nat.ceil (h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ)) :=
        max_eq_right (le_of_not_ge fun hle_m ↦ by simp [j_cut, max_eq_left hle_m] at hgt)
      have hcard_le : ((Finset.Ico (J + 2) j_cut).card : ℝ) ≤
          (h' / (ε : ℝ) + 1) * ((J : ℝ) + 3) := by
        rw [Nat.card_Ico, hj_cut_eq]
        have h1 : ((Nat.ceil (h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ)) - (J + 2) : ℕ) : ℝ) ≤
            (Nat.ceil (h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ)) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        have h2 : (Nat.ceil (h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ)) : ℝ) ≤
            h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have _h3 : (1 : ℝ) ≤ ((J : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) J]
        push_cast at h1 h2 ⊢; nlinarith
      have hsplit : (2 : ℝ) ^ (-h * (J : ℝ)) =
          (2 : ℝ) ^ (3 * h') * (2 : ℝ) ^ (-(h - h') * (J : ℝ)) *
            (2 : ℝ) ^ (-h' * ((J + 3 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
      have hexp_bd := add_three_mul_two_rpow_neg_le (sub_pos.mpr hh') (J : ℝ) (Nat.cast_nonneg J)
      calc |∑ j ∈ Finset.Ico (J + 2) j_cut, S j x|
          ≤ ∑ j ∈ Finset.Ico (J + 2) j_cut, |S j x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Ico (J + 2) j_cut, K_mid * (2 : ℝ) ^ (-h * (J : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ hS_mid j (by rw [Finset.mem_Ico] at hj; omega)
        _ = ((Finset.Ico (J + 2) j_cut).card : ℝ) * (K_mid * (2 : ℝ) ^ (-h * (J : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((h' / (ε : ℝ) + 1) * ((J : ℝ) + 3)) * (K_mid * (2 : ℝ) ^ (-h * (J : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = K_mid * (h' / (ε : ℝ) + 1) * (2 : ℝ) ^ (3 * h') *
              (((J : ℝ) + 3) * (2 : ℝ) ^ (-(h - h') * (J : ℝ))) *
              (2 : ℝ) ^ (-h' * ((J + 3 : ℕ) : ℝ)) := by rw [hsplit]; ring
        _ ≤ K_mid * (h' / (ε : ℝ) + 1) * (2 : ℝ) ^ (3 * h') *
              (1 / (Real.log 2 * (h - h')) + 3) * |x - x₀| ^ h' := by gcongr
  have htail_bd : |∑' j : ℕ, S (j + j_cut) x| ≤ K_tail * |x - x₀| ^ h' := by
    have hcut_pow : (2 : ℝ) ^ (-(ε : ℝ) * (j_cut : ℝ)) ≤ |x - x₀| ^ h' := by
      have hceil_le : h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ) ≤ (j_cut : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (J + 2) _)
      have hε_pos : (0 : ℝ) < (ε : ℝ) := hε
      have h1 := mul_le_mul_of_nonneg_left hceil_le hε_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hε_pos.ne'] at h1
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans hx_rpow
    refine (abs_tsum_le_mul_of_bound (K_hol * M₀ * |x - x₀| ^ h') (by positivity)
      hgeom_e.1 hgeom_e.2.le fun j ↦ ?_).trans_eq (by dsimp only [K_tail]; ring)
    have hsplit : (2 : ℝ) ^ (-(ε : ℝ) * ((j + j_cut : ℕ) : ℝ)) =
        (2 : ℝ) ^ (-(ε : ℝ) * (j_cut : ℝ)) * (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
    calc |S (j + j_cut) x|
        ≤ K_hol * M₀ * (2 : ℝ) ^ (-(ε : ℝ) * ((j + j_cut : ℕ) : ℝ)) := hS_hol (j + j_cut)
      _ = K_hol * M₀ * (2 : ℝ) ^ (-(ε : ℝ) * (j_cut : ℝ)) * (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ)) := by
          rw [hsplit]; ring
      _ ≤ (K_hol * M₀ * |x - x₀| ^ h') * (2 : ℝ) ^ (-(ε : ℝ) * (j : ℝ)) := by gcongr
  exact (abs_add_le _ _).trans ((add_le_add hmid_bd htail_bd).trans_eq (by ring))

private lemma exists_dyadic_scale_of_lt {d : ℝ} (hd0 : 0 < d) (hd8 : d < 1 / 8) :
    ∃ J : ℕ, (2 : ℝ) ^ (-(J + 3 : ℤ)) < d ∧ d ≤ (2 : ℝ) ^ (-(J + 2 : ℤ)) := by
  have hex : ∃ n : ℕ, d⁻¹ < (2 : ℝ) ^ n := pow_unbounded_of_one_lt d⁻¹ one_lt_two
  classical
  let n : ℕ := Nat.find hex
  have hn_spec : d⁻¹ < (2 : ℝ) ^ n := Nat.find_spec hex
  have h8 : (2 : ℝ) ^ 3 < d⁻¹ := by
    have h8' : (8 : ℝ) < d⁻¹ := (lt_inv_comm₀ hd0 (by norm_num)).mp (by simpa [one_div] using hd8)
    exact h8'.trans_eq' (by norm_num)
  have hn4 : 4 ≤ n := by
    by_contra hlt; push Not at hlt
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n ≤ 3)]
  let J : ℕ := n - 3
  have hn_prev : (2 : ℝ) ^ (J + 2) ≤ d⁻¹ := by
    rw [show J + 2 = n - 1 by omega]
    exact not_lt.mp (Nat.find_min hex (by omega : n - 1 < n))
  refine ⟨J, ?_, ?_⟩
  · rw [show -(J + 3 : ℤ) = -((J + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      show J + 3 = n by omega]
    exact (inv_lt_comm₀ hd0 (by positivity)).mp hn_spec
  · rw [show -(J + 2 : ℤ) = -((J + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    exact (le_inv_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (J + 2)) hd0).mp hn_prev

private lemma isPointwiseHolderAt_waveletPsi_series {φ ψ f : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) {B h h' x₀ : ℝ} (hf_bdd : ∀ x : ℝ, |f x| ≤ B)
    {Cε ε : ℝ≥0} (hε : 0 < ε) (hf_holder : HolderWith Cε ε f)
    (hh'0 : 0 < h') (hh' : h' < h) (hr : Nat.floor h' + 1 ≤ r)
    {C : ℝ} (hC : 0 < C)
    (hlead : ∀ n : ℕ, pointwiseWaveletLeader ψ f n x₀ ≤ C * (2 : ℝ) ^ (-h * (n : ℝ))) :
    IsPointwiseHolderAt
      (fun x : ℝ ↦ ∑' j : ℕ, ∑' k : ℤ, waveletCoeff ψ f j k * ψ ((2 : ℝ) ^ j * x - k))
      h' x₀ := by
  let m : ℕ := Nat.floor h'
  have hh : 0 < h := hh'0.trans hh'
  have hψm : IsRapidDecay ψ (m + 1) := hψ.isRapidDecay_psi.of_le hr
  let S : ℕ → ℝ → ℝ := fun j x ↦ ∑' k : ℤ, waveletCoeff ψ f j k * ψ ((2 : ℝ) ^ j * x - k)
  let Pj : ℕ → ℝ → ℝ := fun j x ↦ ∑ i ∈ Finset.range (m + 1),
    (iteratedDeriv i (S j) x₀ / (i.factorial : ℝ)) * (x - x₀) ^ i
  obtain ⟨K_deriv, hKd0, hKd⟩ := abs_iteratedDeriv_waveletLevel_le hψ hr hf_bdd hh hC hlead
  have hS_x₀ : ∀ i ≤ m, ∀ j : ℕ,
      |iteratedDeriv i (S j) x₀| ≤ K_deriv * (2 : ℝ) ^ (((i : ℝ) - h) * (j : ℝ)) :=
    fun i him j ↦ hKd i (him.trans (Nat.le_succ m)) j x₀ (by simp)
  have hS_cd : ∀ j : ℕ, ContDiff ℝ (m + 1 : ℕ) (S j) := fun j ↦
    (contDiff_and_iteratedDeriv_affineSeries (m + 1) ψ (waveletCoeff ψ f j)
      (B * ∫ u : ℝ, |ψ u|) ((2 : ℝ) ^ j) hψm
      (fun k ↦ abs_waveletCoeff_le_of_bounded hf_bdd hψ.isRapidDecay_psi.integrable j k)).1
  obtain ⟨M₀, _, hM₀⟩ := exists_uniform_tsum_lattice_decay (g := ψ)
    (fun N ↦ hψ.isRapidDecay_psi.decay_zero N) 0
  simp only [pow_zero, one_mul] at hM₀
  obtain ⟨M_h, _, hM_h⟩ := exists_uniform_tsum_lattice_decay (g := ψ)
    (fun N ↦ hψ.isRapidDecay_psi.decay_zero N) (Nat.ceil h)
  obtain ⟨K_hi, hK_hi0, hhi_bd⟩ := intermediate_and_high_waveletLevel_le hψ hf_bdd hh'0 hh' hC hlead
    hε hf_holder hM₀ hM_h
  have hS_sum : ∀ x : ℝ, Summable (fun j : ℕ ↦ S j x) :=
    fun x ↦ (summable_and_abs_waveletLevel_of_holder hψ hf_bdd hε hf_holder hM₀ x).2
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (m + 1),
    Polynomial.C ((∑' j : ℕ, iteratedDeriv i (S j) x₀) / (i.factorial : ℝ)) *
      (Polynomial.X - Polynomial.C x₀) ^ i
  have hP_deg : P.natDegree ≤ m := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le.trans (by simp)).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hsum_coeff : ∀ i ∈ Finset.range (m + 1),
      Summable (fun j : ℕ ↦ iteratedDeriv i (S j) x₀) := fun i hi ↦ by
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hih : 0 < h - (i : ℝ) := by
      have hi_le : (i : ℝ) ≤ m := by exact_mod_cast him
      linarith [Nat.floor_le hh'0.le]
    refine ((tsum_two_rpow_neg' hih).1.mul_left K_deriv).of_norm_bounded fun j ↦ ?_
    rw [Real.norm_eq_abs]; exact (hS_x₀ i him j).trans_eq (by rw [show -(h - (i : ℝ)) * (j : ℝ) =
      ((i : ℝ) - h) * (j : ℝ) by ring])
  have hP_eval : ∀ x : ℝ, P.eval x = ∑' j : ℕ, Pj j x := fun x ↦ by
    have hP_sum : P.eval x = ∑ i ∈ Finset.range (m + 1),
        ((∑' j : ℕ, iteratedDeriv i (S j) x₀) / (i.factorial : ℝ)) * (x - x₀) ^ i := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hP_sum]
    have htsum_term : ∀ i ∈ Finset.range (m + 1),
        ((∑' j : ℕ, iteratedDeriv i (S j) x₀) / (i.factorial : ℝ)) * (x - x₀) ^ i =
          ∑' j : ℕ, (iteratedDeriv i (S j) x₀ / (i.factorial : ℝ)) * (x - x₀) ^ i := fun i _ ↦ by
      simpa [div_eq_mul_inv, mul_assoc] using (tsum_mul_right (f := fun j : ℕ ↦
        iteratedDeriv i (S j) x₀) (a := (i.factorial : ℝ)⁻¹ * (x - x₀) ^ i)).symm
    rw [Finset.sum_congr rfl htsum_term]
    exact (Summable.tsum_finsetSum fun i hi ↦ ((hsum_coeff i hi).div_const _).mul_right _).symm
  have hgeom_hh' := tsum_two_rpow_neg' (sub_pos.mpr hh')
  have h1_sub : 0 ≤ (1 - (2 : ℝ) ^ (h' - h))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
  let C_low : ℝ := K_deriv * (1 - (2 : ℝ) ^ (h' - h))⁻¹
  let C_poly : ℝ := (m + 1 : ℝ) * K_deriv * (2 : ℝ) ^ h' * (1 - (2 : ℝ) ^ (h' - h))⁻¹
  have hC_tot0 : 0 ≤ C_low + K_hi + C_poly :=
    add_nonneg (add_nonneg (mul_nonneg hKd0 h1_sub) hK_hi0) (mul_nonneg (by positivity) h1_sub)
  refine IsPointwiseHolderAt.of_nonneg (C := C_low + K_hi + C_poly) (P := P)
    hh'0 hC_tot0 (by norm_num : (0 : ℝ) < 1 / 8) hP_deg fun x hx ↦ ?_
  rcases eq_or_ne x x₀ with hxx₀ | hxne
  · subst hxx₀
    have hP_x₀ : P.eval x = ∑' j : ℕ, S j x := by
      rw [hP_eval x]
      refine tsum_congr fun j ↦ ?_
      dsimp only [Pj]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0; simp [zero_pow hi0]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hmem
    change |∑' j : ℕ, S j x - P.eval x| ≤ _
    rw [hP_x₀, sub_self, abs_zero]
    positivity
  · have hd_pos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hxne)
    obtain ⟨J, hx_gt, hx_le⟩ := exists_dyadic_scale_of_lt hd_pos hx
    let j_cut : ℕ := max (J + 2) (Nat.ceil (h' / (ε : ℝ) * ((J + 3 : ℕ) : ℝ)))
    obtain ⟨hP_sum, htail_poly⟩ := tail_poly_waveletLevel_le hh' (Nat.floor_le hh'0.le) hKd0
      hxne hx_gt hS_x₀
    have hdiff_eq : (∑' j : ℕ, S j x) - P.eval x =
        (∑ j ∈ Finset.range (J + 2), (S j x - Pj j x)) +
        ((∑ j ∈ Finset.Ico (J + 2) j_cut, S j x) + ∑' j : ℕ, S (j + j_cut) x) -
        ∑' j : ℕ, Pj (j + (J + 2)) x := by
      have hS_split : ∑' j : ℕ, S j x = (∑ j ∈ Finset.range (J + 2), S j x) +
          (∑ j ∈ Finset.Ico (J + 2) j_cut, S j x) + ∑' j : ℕ, S (j + j_cut) x := by
        rw [← (hS_sum x).sum_add_tsum_nat_add j_cut,
          ← Finset.sum_range_add_sum_Ico (fun j ↦ S j x) (le_max_left _ _)]
      rw [hP_eval x, hS_split, ((hP_sum).sum_add_tsum_nat_add (J + 2)).symm,
        Finset.sum_sub_distrib]; ring
    have hlow_bd : |∑ j ∈ Finset.range (J + 2), (S j x - Pj j x)| ≤ C_low * |x - x₀| ^ h' := by
      have hterm : ∀ j ∈ Finset.range (J + 2),
          |S j x - Pj j x| ≤ K_deriv * |x - x₀| ^ h' * (2 : ℝ) ^ ((h' - h) * (j : ℝ)) :=
        fun j hj ↦ taylor_remainder_waveletLevel_le (by exact_mod_cast Nat.lt_floor_add_one h')
          hKd0 hxne hx_le hS_cd (fun j y hy ↦ hKd (m + 1) le_rfl j y hy)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hsum_fin : ∑ j ∈ Finset.range (J + 2), (2 : ℝ) ^ ((h' - h) * (j : ℝ)) ≤
          (1 - (2 : ℝ) ^ (h' - h))⁻¹ := by
        have hpos_sum := (hgeom_hh'.1.sum_le_tsum (Finset.range (J + 2)) fun _ _ ↦ by positivity)
        have htsum := hgeom_hh'.2
        have hcongr : (fun j : ℕ ↦ (2 : ℝ) ^ (-(h - h') * (j : ℝ))) =
            fun j : ℕ ↦ (2 : ℝ) ^ ((h' - h) * (j : ℝ)) := funext fun j ↦ by ring_nf
        rw [hcongr] at hpos_sum htsum
        rw [show -(h - h') = h' - h by ring] at htsum
        exact hpos_sum.trans_eq htsum
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_fin (by positivity)).trans_eq
        (by dsimp only [C_low]; ring)
    have hhi_term := hhi_bd x J hx_gt hx_le
    dsimp only at hhi_term
    change |(∑' j : ℕ, S j x) - P.eval x| ≤ (C_low + K_hi + C_poly) * |x - x₀| ^ h'
    rw [hdiff_eq]
    exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hlow_bd hhi_term)) htail_poly).trans_eq (by ring))

/-- **Converse part of Jaffard's wavelet-leader theorem**: if `(\varphi, \psi)` is an `r`-smooth
orthonormal wavelet basis, `f : ℝ → ℝ` is bounded and globally `ε`-Hölder (`0 < ε`), and
`pointwiseWaveletLeader ψ f j x₀ ≤ C * 2^{-h j}` for all `j : ℕ`, then `IsPointwiseHolderAt f h' x₀`
holds for every `0 < h' < h` satisfying `⌊h'⌋₊ + 1 ≤ r`. -/
theorem isPointwiseHolderAt_of_pointwiseWaveletLeader_le {φ ψ f : ℝ → ℝ} {r : ℕ}
    {h h' x₀ : ℝ} {Cε ε : ℝ≥0} (hψ : IsSmoothWaveletBasis φ ψ r)
    (hf_bdd : ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B) (hε : 0 < ε) (hf_holder : HolderWith Cε ε f)
    (hh'0 : 0 < h') (hh' : h' < h) (hr : Nat.floor h' + 1 ≤ r)
    (hlead : ∃ C > 0, ∀ j : ℕ, pointwiseWaveletLeader ψ f j x₀ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ))) :
    IsPointwiseHolderAt f h' x₀ := by
  obtain ⟨B, hfB⟩ := hf_bdd
  obtain ⟨C, hC, hClead⟩ := hlead
  let fPhi : ℝ → ℝ := fun x ↦ ∑' k : ℤ, waveletPhiCoeff φ f k * φ (x - k)
  let fPsi : ℝ → ℝ := fun x ↦ ∑' j : ℕ, ∑' k : ℤ, waveletCoeff ψ f j k * ψ ((2 : ℝ) ^ j * x - k)
  have hf_eq : f = fPhi + fPsi := funext fun x ↦ by
    have hrec := waveletSeries_eq_of_holderWith hψ hfB hε hf_holder x
    rw [waveletSeries_def] at hrec; exact hrec.symm
  have hphi_pt : IsPointwiseHolderAt fPhi h' x₀ :=
    isPointwiseHolderAt_waveletPhi_series (hψ.isRapidDecay_phi.of_le hr) hfB hh'0
      (by exact_mod_cast Nat.lt_floor_add_one h')
  have hpsi_pt : IsPointwiseHolderAt fPsi h' x₀ :=
    isPointwiseHolderAt_waveletPsi_series hψ hfB hε hf_holder hh'0 hh' hr hC hClead
  rw [hf_eq]
  exact hphi_pt.add hpsi_pt

private lemma exists_between_toReal {α : ℝ≥0∞} {b : ℝ} (hb : 0 < b) (hα : α < ENNReal.ofReal b) :
    ∃ h' : ℝ, 0 < h' ∧ h' < b ∧ α < ENNReal.ofReal h' := by
  have hne : α ≠ ⊤ := (hα.trans_le le_top).ne_top
  have ha_lt : α.toReal < b := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hb, ENNReal.ofReal_toReal hne]; exact hα
  have ha0 : 0 ≤ α.toReal := ENNReal.toReal_nonneg
  have hlt_ofReal : ENNReal.ofReal α.toReal < ENNReal.ofReal ((α.toReal + b) / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  rw [ENNReal.ofReal_toReal hne] at hlt_ofReal
  exact ⟨(α.toReal + b) / 2, by linarith, by linarith, hlt_ofReal⟩

/-- Under the hypotheses of Jaffard's converse, `ENNReal.ofReal h ≤ pointwiseHolderExponent f x₀`
for every `0 < h ≤ r`. -/
theorem le_pointwiseHolderExponent_of_pointwiseWaveletLeader_le {φ ψ f : ℝ → ℝ} {r : ℕ}
    {h x₀ : ℝ} {Cε ε : ℝ≥0} (hψ : IsSmoothWaveletBasis φ ψ r)
    (hf_bdd : ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B) (hε : 0 < ε) (hf_holder : HolderWith Cε ε f)
    (hh : 0 < h) (hr : h ≤ (r : ℝ))
    (hlead : ∃ C > 0, ∀ j : ℕ, pointwiseWaveletLeader ψ f j x₀ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ))) :
    ENNReal.ofReal h ≤ pointwiseHolderExponent f x₀ := by
  by_contra! hlt
  obtain ⟨h', hh'0, hh'_lt, hlt_h'⟩ := exists_between_toReal hh hlt
  have hr' : Nat.floor h' + 1 ≤ r :=
    Nat.succ_le_of_lt ((Nat.floor_lt hh'0.le).mpr (hh'_lt.trans_le hr))
  have hpt : IsPointwiseHolderAt f h' x₀ :=
    isPointwiseHolderAt_of_pointwiseWaveletLeader_le hψ hf_bdd hε hf_holder hh'0 hh'_lt hr' hlead
  exact absurd ((le_pointwiseHolderExponent hpt).trans_lt' hlt_h') (lt_irrefl _)

/-! ### 5. Liminf Characterization of the Pointwise Hölder Exponent -/

/-- Power-law leader decay `pointwiseWaveletLeader ψ f j x₀ ≤ C * 2^{-h j}` implies
`ENNReal.ofReal h ≤ liminf_{j → ∞} waveletLeaderLogRatio ψ f j x₀`. -/
theorem le_liminf_waveletLeaderLogRatio_of_leader_le {ψ f : ℝ → ℝ} {h C x₀ : ℝ}
    (hh : 0 < h)
    (hlead : ∀ j : ℕ, pointwiseWaveletLeader ψ f j x₀ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ))) :
    ENNReal.ofReal h ≤ Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop := by
  refine le_of_forall_lt fun α hα ↦ ?_
  obtain ⟨h', _hh'0, hh'_lt, hα_lt⟩ := exists_between_toReal hh hα
  have hδ : 0 < h - h' := sub_pos.mpr hh'_lt
  have htend : Tendsto (fun j : ℕ ↦ C * (2 : ℝ) ^ (-(h - h') * (j : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ (-(h - h'))) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ))
    simpa only [mul_zero, ← Real.rpow_natCast ((2 : ℝ) ^ (-(h - h'))),
      ← Real.rpow_mul zero_le_two] using hpow.const_mul C
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds zero_lt_one))
  have hev : ∀ᶠ j : ℕ in atTop, ENNReal.ofReal h' ≤ waveletLeaderLogRatio ψ f j x₀ := by
    refine eventually_atTop.mpr ⟨max J₀ 1, fun j hj ↦ ?_⟩
    have hjJ : J₀ ≤ j := (le_max_left _ _).trans hj
    have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
    rcases le_or_gt (pointwiseWaveletLeader ψ f j x₀) 0 with hd0 | hd0
    · rw [waveletLeaderLogRatio_of_nonpos hd0]; exact le_top
    · rw [waveletLeaderLogRatio_eq_neg_div hd0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdj_le : pointwiseWaveletLeader ψ f j x₀ ≤ (2 : ℝ) ^ (-h' * (j : ℝ)) := calc
        pointwiseWaveletLeader ψ f j x₀ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ)) := hlead j
        _ = (C * (2 : ℝ) ^ (-(h - h') * (j : ℝ))) * (2 : ℝ) ^ (-h' * (j : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add zero_lt_two]; congr 2; ring
        _ ≤ 1 * (2 : ℝ) ^ (-h' * (j : ℝ)) := mul_le_mul_of_nonneg_right (hJ₀ j hjJ) (by positivity)
        _ = (2 : ℝ) ^ (-h' * (j : ℝ)) := one_mul _
      have hlog_le := Real.log_le_log hd0 hdj_le
      rw [Real.log_rpow zero_lt_two] at hlog_le
      have hden : 0 < (j : ℝ) * Real.log 2 :=
        mul_pos (by exact_mod_cast hj1) (Real.log_pos one_lt_two)
      rw [le_div_iff₀ hden]; linarith
  exact hα_lt.trans_le (le_liminf_of_le (by isBoundedDefault) hev)

/-- If `ENNReal.ofReal h < liminf_{j → ∞} waveletLeaderLogRatio ψ f j x₀`, bounded `f`, and
integrable `ψ`, then `pointwiseWaveletLeader ψ f j x₀ ≤ C * 2^{-h j}` for all `j : ℕ`. -/
theorem exists_pointwiseWaveletLeader_le_of_lt_liminf {ψ f : ℝ → ℝ} {B h x₀ : ℝ}
    (hψ : Integrable ψ volume) (hf_bdd : ∀ x : ℝ, |f x| ≤ B) (hh : 0 < h)
    (hlt : ENNReal.ofReal h < Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop) :
    ∃ C > 0, ∀ j : ℕ, pointwiseWaveletLeader ψ f j x₀ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ)) := by
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hlt)
  let J₁ : ℕ := max J₀ 1
  let d0 : ℝ := pointwiseWaveletLeader ψ f 0 x₀
  have hd0_nn : 0 ≤ d0 := pointwiseWaveletLeader_nonneg ψ f 0 x₀
  let C : ℝ := max 1 ((d0 + 1) * (2 : ℝ) ^ (h * (J₁ : ℝ)))
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, fun j ↦ ?_⟩
  rcases le_or_gt J₁ j with hj_ge | hj_lt
  · have hjJ : J₀ ≤ j := (le_max_left _ _).trans hj_ge
    have hj1 : 1 ≤ j := (le_max_right _ _).trans hj_ge
    have hlt_j : ENNReal.ofReal h < waveletLeaderLogRatio ψ f j x₀ := hJ₀ j hjJ
    have hd_le_1 : pointwiseWaveletLeader ψ f j x₀ ≤ (2 : ℝ) ^ (-h * (j : ℝ)) := by
      rcases le_or_gt (pointwiseWaveletLeader ψ f j x₀) 0 with hd0 | hd0
      · exact hd0.trans (by positivity)
      · rw [waveletLeaderLogRatio_eq_neg_div hd0] at hlt_j
        have hrat := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hh.le).mp hlt_j
        have hden : 0 < (j : ℝ) * Real.log 2 :=
          mul_pos (by exact_mod_cast hj1) (Real.log_pos one_lt_two)
        have hlog_lt : Real.log (pointwiseWaveletLeader ψ f j x₀) <
            Real.log ((2 : ℝ) ^ (-h * (j : ℝ))) := by
          rw [Real.log_rpow zero_lt_two]; linarith [(lt_div_iff₀ hden).mp hrat]
        exact ((Real.log_lt_log_iff hd0 (by positivity)).mp hlog_lt).le
    exact hd_le_1.trans (by simpa using mul_le_mul_of_nonneg_right hC1 (by positivity))
  · have hd_ant : pointwiseWaveletLeader ψ f j x₀ ≤ d0 :=
      pointwiseWaveletLeader_antitone hf_bdd hψ x₀ (Nat.zero_le j)
    have hpow_le : (2 : ℝ) ^ (h * (j : ℝ)) ≤ (2 : ℝ) ^ (h * (J₁ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hj_lt.le) hh.le)
    have h1_le : 1 ≤ (2 : ℝ) ^ (h * (J₁ : ℝ)) * (2 : ℝ) ^ (-h * (j : ℝ)) := by
      have hmul : (2 : ℝ) ^ (h * (j : ℝ)) * (2 : ℝ) ^ (-h * (j : ℝ)) = 1 := by
        rw [← Real.rpow_add zero_lt_two, show h * (j : ℝ) + -h * (j : ℝ) = 0 by ring,
          Real.rpow_zero]
      exact hmul.symm.trans_le (mul_le_mul_of_nonneg_right hpow_le (by positivity))
    calc pointwiseWaveletLeader ψ f j x₀
        ≤ d0 + 1 := by linarith
      _ ≤ ((d0 + 1) * (2 : ℝ) ^ (h * (J₁ : ℝ))) * (2 : ℝ) ^ (-h * (j : ℝ)) :=
          (le_mul_of_one_le_right (by linarith) h1_le).trans_eq (by ring)
      _ ≤ C * (2 : ℝ) ^ (-h * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Truncated Jaffard `liminf` identity**: for any `r`-smooth orthonormal wavelet basis
`(\varphi, \psi)`, bounded `f : ℝ → ℝ`, and `HolderWith Cε ε f` (`0 < ε`),
`min (pointwiseHolderExponent f x₀) (r : ℝ≥0∞) =
  min (Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop) (r : ℝ≥0∞)`. -/
theorem min_pointwiseHolderExponent_eq_min_liminf {φ ψ f : ℝ → ℝ} {r : ℕ} {x₀ : ℝ}
    {Cε ε : ℝ≥0} (hψ : IsSmoothWaveletBasis φ ψ r) (hf_bdd : ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B)
    (hε : 0 < ε) (hf_holder : HolderWith Cε ε f) :
    min (pointwiseHolderExponent f x₀) (r : ℝ≥0∞) =
      min (Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop) (r : ℝ≥0∞) := by
  let L : ℝ≥0∞ := Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop
  refine le_antisymm ?_ ?_
  · refine le_min (le_of_forall_lt fun α hα ↦ ?_) (min_le_right _ _)
    have hα_pt : α < pointwiseHolderExponent f x₀ := hα.trans_le (min_le_left _ _)
    have hα_r : α < (r : ℝ≥0∞) := hα.trans_le (min_le_right _ _)
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun hr ↦ by simp [hr] at hα_r
    obtain ⟨h_ex, hα_ex, hf_ex⟩ := exists_isPointwiseHolderAt_of_lt_pointwiseHolderExponent hα_pt
    have hα_lt_min : α < ENNReal.ofReal (min h_ex (r : ℝ)) := by
      rcases le_total h_ex (r : ℝ) with hle | hle
      · rw [min_eq_left hle]; exact hα_ex
      · rw [min_eq_right hle, ENNReal.ofReal_natCast]; exact hα_r
    have hmin_pos : 0 < min h_ex (r : ℝ) := lt_min hf_ex.pos (Nat.cast_pos.mpr hr0)
    obtain ⟨h, hh0, hh_lt, hα_lt_h⟩ := exists_between_toReal hmin_pos hα_lt_min
    have hfloor : Nat.floor h ≤ r :=
      (Nat.floor_lt hh0.le).mpr (hh_lt.trans_le (min_le_right _ _)) |>.le
    obtain ⟨C, _, hlead⟩ := exists_pointwiseWaveletLeader_le_of_isPointwiseHolderAt hψ hfloor hf_bdd
      (hf_ex.antitone hh0 (hh_lt.trans_le (min_le_left _ _)).le)
    exact hα_lt_h.trans_le (le_liminf_waveletLeaderLogRatio_of_leader_le hh0 hlead)
  · refine le_min (le_of_forall_lt fun α hα ↦ ?_) (min_le_right _ _)
    have hα_ne : α ≠ ⊤ := (hα.trans_le (min_le_right _ _)).ne_top
    let b : ℝ := (min L (r : ℝ≥0∞)).toReal
    have hb_eq : ENNReal.ofReal b = min L (r : ℝ≥0∞) :=
      ENNReal.ofReal_toReal (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top r)).ne
    have hb_pos : 0 < b := by
      by_contra! hb0
      have hb_eq0 : b = 0 := le_antisymm hb0 ENNReal.toReal_nonneg
      rw [hb_eq0, ENNReal.ofReal_zero] at hb_eq
      exact (bot_le.trans_lt hα).ne' hb_eq.symm
    have hab : α.toReal < b := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hb_pos, ENNReal.ofReal_toReal hα_ne, hb_eq]; exact hα
    have hb_le_r : b ≤ (r : ℝ) := by
      have hle := min_le_right L (r : ℝ≥0∞)
      rwa [← hb_eq, ← ENNReal.ofReal_natCast r, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg r)]
        at hle
    let h' : ℝ := α.toReal + (b - α.toReal) / 3
    let h : ℝ := α.toReal + 2 * (b - α.toReal) / 3
    have hh'0 : 0 < h' := by dsimp only [h']; linarith [ENNReal.toReal_nonneg (a := α)]
    have hh'_lt : h' < h := by dsimp only [h', h]; linarith
    have hh_lt_b : h < b := by dsimp only [h]; linarith
    have hr' : Nat.floor h' + 1 ≤ r :=
      Nat.succ_le_of_lt ((Nat.floor_lt hh'0.le).mpr (by linarith))
    have hh_lt_L : ENNReal.ofReal h < L :=
      ((ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hh_lt_b).trans_le
        (hb_eq.symm ▸ min_le_left _ _)
    rcases hf_bdd with ⟨B, hfB⟩
    obtain ⟨C, hC, hlead⟩ := exists_pointwiseWaveletLeader_le_of_lt_liminf
      hψ.isRapidDecay_psi.integrable hfB (hh'0.trans hh'_lt) hh_lt_L
    have hpt := isPointwiseHolderAt_of_pointwiseWaveletLeader_le hψ ⟨B, hfB⟩ hε hf_holder hh'0
      hh'_lt hr' ⟨C, hC, hlead⟩
    have hα_lt_h' : α < ENNReal.ofReal h' := by
      rw [← ENNReal.ofReal_toReal hα_ne, ENNReal.ofReal_lt_ofReal_iff hh'0]
      dsimp only [h']; linarith
    exact hα_lt_h'.trans_le (le_pointwiseHolderExponent hpt)

/-- Under `pointwiseHolderExponent f x₀ < (r : ℝ≥0∞)`, the pointwise Hölder exponent equals the
wavelet-leader `liminf` formula. -/
theorem pointwiseHolderExponent_eq_liminf_of_lt {φ ψ f : ℝ → ℝ} {r : ℕ} {x₀ : ℝ}
    {Cε ε : ℝ≥0} (hψ : IsSmoothWaveletBasis φ ψ r) (hf_bdd : ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B)
    (hε : 0 < ε) (hf_holder : HolderWith Cε ε f) (hlt : pointwiseHolderExponent f x₀ < (r : ℝ≥0∞)) :
    pointwiseHolderExponent f x₀ =
      Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop := by
  have heq := min_pointwiseHolderExponent_eq_min_liminf (x₀ := x₀) hψ hf_bdd hε hf_holder
  rw [min_eq_left hlt.le] at heq
  have hL_lt : Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop < (r : ℝ≥0∞) := by
    by_contra! hge; rw [min_eq_right hge] at heq; exact hlt.ne heq
  rwa [min_eq_left hL_lt.le] at heq

/-- Sublevel equivalence `pointwiseHolderExponent f x₀ ≤ α ↔ liminf ... ≤ α` for `α < r`. -/
theorem pointwiseHolderExponent_le_iff_liminf_le {φ ψ f : ℝ → ℝ} {r : ℕ} {x₀ : ℝ} {α : ℝ≥0∞}
    {Cε ε : ℝ≥0} (hψ : IsSmoothWaveletBasis φ ψ r) (hf_bdd : ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B)
    (hε : 0 < ε) (hf_holder : HolderWith Cε ε f) (hα : α < (r : ℝ≥0∞)) :
    pointwiseHolderExponent f x₀ ≤ α ↔
      Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop ≤ α := by
  have heq := min_pointwiseHolderExponent_eq_min_liminf (x₀ := x₀) hψ hf_bdd hε hf_holder
  constructor
  · intro hle
    rwa [← pointwiseHolderExponent_eq_liminf_of_lt hψ hf_bdd hε hf_holder (hle.trans_lt hα)]
  · intro hle
    have hL_lt := hle.trans_lt hα
    rw [min_eq_left hL_lt.le] at heq
    have hpt_lt : pointwiseHolderExponent f x₀ < (r : ℝ≥0∞) := by
      by_contra! hge; rw [min_eq_right hge] at heq; exact hL_lt.ne heq.symm
    rwa [pointwiseHolderExponent_eq_liminf_of_lt hψ hf_bdd hε hf_holder hpt_lt]

/-- **Unrestricted Jaffard `liminf` formula**: for an infinitely smooth orthonormal wavelet basis
(`∀ r : ℕ, IsSmoothWaveletBasis φ ψ r`), bounded `f`, and `HolderWith Cε ε f` (`0 < ε`),
`pointwiseHolderExponent f x₀ = Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop`
on `[0, ∞]`. -/
theorem pointwiseHolderExponent_eq_liminf {φ ψ f : ℝ → ℝ} {x₀ : ℝ} {Cε ε : ℝ≥0}
    (hψ : ∀ r : ℕ, IsSmoothWaveletBasis φ ψ r) (hf_bdd : ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B)
    (hε : 0 < ε) (hf_holder : HolderWith Cε ε f) :
    pointwiseHolderExponent f x₀ =
      Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop := by
  set a := pointwiseHolderExponent f x₀
  set L := Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ f j x₀) atTop
  have hmin : ∀ r : ℕ, min a (r : ℝ≥0∞) = min L (r : ℝ≥0∞) :=
    fun r ↦ min_pointwiseHolderExponent_eq_min_liminf (hψ r) hf_bdd hε hf_holder
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · let r : ℕ := Nat.floor a.toReal + 1
    have har : a < (r : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hab.ne_top, ← ENNReal.ofReal_natCast r,
        ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _))]
      push_cast [r]; exact Nat.lt_floor_add_one a.toReal
    have hr := hmin r; rw [min_eq_left har.le] at hr; exact (lt_min hab har).ne hr
  · let r : ℕ := Nat.floor L.toReal + 1
    have hLr : L < (r : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hba.ne_top, ← ENNReal.ofReal_natCast r,
        ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _))]
      push_cast [r]; exact Nat.lt_floor_add_one L.toReal
    have hr := hmin r; rw [min_eq_left hLr.le] at hr; exact (lt_min hba hLr).ne hr.symm

/-! ### 6. Constant-Function and Sharpness Witnesses -/

/-- Constant-function witness: every constant function has wavelet-leader `liminf` equal to `⊤`,
matching its pointwise Hölder exponent `⊤`. -/
theorem liminf_waveletLeaderLogRatio_const {φ ψ : ℝ → ℝ} {r : ℕ}
    (hψ : IsSmoothWaveletBasis φ ψ r) (c x₀ : ℝ) :
    Filter.liminf (fun j : ℕ ↦ waveletLeaderLogRatio ψ (fun _ ↦ c) j x₀) atTop = ⊤ ∧
      pointwiseHolderExponent (fun _ ↦ c) x₀ = ⊤ := by
  simp_rw [waveletLeaderLogRatio_const hψ c]
  exact ⟨liminf_const ⊤, pointwiseHolderExponent_const c x₀⟩

/-- Sharpness witness for the global Hölder hypothesis: the singleton indicator
`Set.indicator {0} (fun _ ↦ 1)` is bounded and has vanishing wavelet coefficients and leaders at
every scale (`pointwiseWaveletLeader ψ f j 0 = 0 ≤ 1 * 2^{-j}`), yet fails
`IsPointwiseHolderAt f (1 / 2) 0` and has `pointwiseHolderExponent f 0 = 0`. -/
theorem pointwiseWaveletLeader_indicator_singleton_zero (ψ : ℝ → ℝ) (j : ℕ) (x₀ : ℝ) :
    let f : ℝ → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ))
    (∀ x : ℝ, |f x| ≤ 1) ∧
      pointwiseWaveletLeader ψ f j x₀ = 0 ∧
      waveletLeaderLogRatio ψ f j x₀ = ⊤ ∧
      ¬ IsPointwiseHolderAt f (1 / 2) 0 ∧
      pointwiseHolderExponent f 0 = 0 := by
  let f : ℝ → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ))
  have hae : f =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0)
    by_contra hnot
    exact hx (Set.indicator_of_notMem hnot _)
  have hc0 : ∀ (j' : ℕ) (k' : ℤ), waveletCoeff ψ f j' k' = 0 := fun j' k' ↦ by
    rw [waveletCoeff_def]
    have hcongr : (fun x : ℝ ↦ f x * ψ ((2 : ℝ) ^ j' * x - k')) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with x hx; simp [hx]
    rw [integral_congr_ae hcongr, integral_zero, mul_zero]
  have hlead0 : pointwiseWaveletLeader ψ f j x₀ = 0 := by
    rw [pointwiseWaveletLeader_def, waveletLeader_def]
    have hset : {s : ℝ | ∃ (j' : ℕ) (k' : ℤ),
        dyadicCube j' k' ⊆ threeDyadicCube j (dyadicIndex j x₀) ∧
          s = |waveletCoeff ψ f j' k'|} = {0} := by
      ext s
      simp only [Set.mem_ofPred_eq, hc0, abs_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, hs⟩ ↦ hs,
        fun hs ↦ ⟨j, dyadicIndex j x₀, dyadicCube_subset_threeDyadicCube j (dyadicIndex j x₀), hs⟩⟩
    rw [hset, csSup_singleton]
  refine ⟨fun x ↦ ?_, hlead0, waveletLeaderLogRatio_of_nonpos hlead0.le,
    not_isPointwiseHolderAt_indicator_singleton_zero (1 / 2),
    pointwiseHolderExponent_indicator_singleton_zero⟩
  by_cases hx : x ∈ ({0} : Set ℝ)
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

end

end PaperLib.MeasureTheory
