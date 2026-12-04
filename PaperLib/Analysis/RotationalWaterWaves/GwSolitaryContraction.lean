/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.GwSolitaryBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Balanced Banach Contraction for Small-Amplitude Rotational Solitary Water Waves

This module establishes the uniform Banach contraction theorem on the closed invariant symmetry
ball `solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv` for the coupled KdV--strip fixed-point
operator constructed in `SolitaryWaveMaps.lean`, using the parameter-only bounds in
`GwSolitaryBounds.lean`.

## Main declarations

- `WaterWave.GwFixedPoint`: a bundled fixed point of the coupled KdV--strip operator satisfying
  exact weighted-Fourier equations, reality, even/odd parity, and exponential weight consistency.
- `WaterWave.StripBackground.exists_gwFixedPoint`: Banach fixed-point existence whenever
  `S.lam ≤ S.bounds.lamFp`.
-/

public section

open Set MeasureTheory Filter Topology ContinuousLinearMap
open scoped ComplexConjugate Real NNReal
open PaperLib.Analysis.RotationalWaterWaves

namespace WaterWave

namespace StripBackground

variable (S : StripBackground)

/-! ### Factored Nonlinearity Norm and Difference Bounds -/

private lemma norm_nlN_body_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    {u₀ u v : WeightedFourier StripSlice 3}
    (hu₀ : ‖u₀‖ ≤ S.bounds.MU) (hu : ‖u‖ ≤ S.bounds.MU) (hv : ‖v‖ ≤ S.bounds.MU) :
    ‖(3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) (wfMul u u) +
      ((2 * S.lam ^ 2 : ℝ) : ℂ) •
        wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) (wfMul u₀ (wfMul u u)) +
      ((S.lam ^ 2 : ℝ) : ℂ) • wfMul v v‖ ≤ S.bounds.MNInner ∧
    ‖(1 / 2 : ℂ) • divDenomSq S x
      ((3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) (wfMul u u) +
        ((2 * S.lam ^ 2 : ℝ) : ℂ) •
          wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) (wfMul u₀ (wfMul u u)) +
        ((S.lam ^ 2 : ℝ) : ℂ) • wfMul v v)‖ ≤ S.bounds.MN := by
  have hM := S.bounds.hMU_pos.le
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlam2 : S.lam ^ 2 ≤ 1 := by nlinarith [S.hlam_pos]
  have hu2 : ‖wfMul u u‖ ≤ S.bounds.MU ^ 2 :=
    (norm_wfMul_le u u).trans (by simpa only [sq] using mul_le_mul hu hu (norm_nonneg u) hM)
  have hu3 : ‖wfMul u₀ (wfMul u u)‖ ≤ S.bounds.MU ^ 3 :=
    (norm_wfMul_le _ _).trans <|
      (mul_le_mul hu₀ hu2 (norm_nonneg _) hM).trans (by ring_nf; rfl)
  have hv2 : ‖wfMul v v‖ ≤ S.bounds.MU ^ 2 :=
    (norm_wfMul_le v v).trans (by simpa only [sq] using mul_le_mul hv hv (norm_nonneg v) hM)
  have ht1 : ‖(3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S))
      (wfMul u u)‖ ≤ 3 * (S.m₀ ^ 2)⁻¹ * S.bounds.MU ^ 2 := by
    rw [norm_smul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    calc 3 * ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) (wfMul u u)‖
        ≤ 3 * (‖aInv2Slice S‖ * ‖wfMul u u‖) :=
          mul_le_mul_of_nonneg_left (norm_mulLeft_le _ _) (by norm_num)
      _ ≤ 3 * ((S.m₀ ^ 2)⁻¹ * S.bounds.MU ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (norm_aInv2Slice_le S) hu2 (norm_nonneg _)
            (by positivity)) (by norm_num)
      _ = 3 * (S.m₀ ^ 2)⁻¹ * S.bounds.MU ^ 2 := by ring
  have ht2 : ‖((2 * S.lam ^ 2 : ℝ) : ℂ) •
      wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
        (wfMul u₀ (wfMul u u))‖ ≤ 2 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 3 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (by have := S.hlam_pos; positivity)]
    calc (2 * S.lam ^ 2) *
          ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) (wfMul u₀ (wfMul u u))‖
        ≤ (2 * 1) * ((S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 3) :=
          mul_le_mul (by linarith) ((norm_mulLeft_le _ _).trans
            (mul_le_mul S.norm_aInv3Slice_le hu3 (norm_nonneg _) (by have := S.hm₀; positivity)))
            (norm_nonneg _) (by norm_num)
      _ = 2 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 3 := by ring
  have ht3 : ‖((S.lam ^ 2 : ℝ) : ℂ) • wfMul v v‖ ≤ S.bounds.MU ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos S.hlam_pos 2)]
    calc S.lam ^ 2 * ‖wfMul v v‖ ≤ 1 * S.bounds.MU ^ 2 :=
          mul_le_mul hlam2 hv2 (norm_nonneg _) zero_le_one
      _ = S.bounds.MU ^ 2 := one_mul _
  have hinner : ‖(3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S))
      (wfMul u u) + ((2 * S.lam ^ 2 : ℝ) : ℂ) •
        wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) (wfMul u₀ (wfMul u u)) +
      ((S.lam ^ 2 : ℝ) : ℂ) • wfMul v v‖ ≤ S.bounds.MNInner :=
    (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3
  refine ⟨hinner, ?_⟩
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc (1 / 2) * ‖divDenomSq S x _‖
      ≤ (1 / 2) * (4 * (S.m₀ ^ 2)⁻¹ * S.bounds.MNInner) :=
        mul_le_mul_of_nonneg_left ((S.norm_divDenomSq_le hlam hx _).trans
          (mul_le_mul_of_nonneg_left hinner
          (by have := S.hm₀; positivity))) (by norm_num)
    _ = S.bounds.MN := by
      rw [GwBounds.MN_def]
      simp only [S.bounds_m₀]
      ring

private lemma norm_nlN_body_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    {u₀₁ u₀₂ u₁ u₂ v₁ v₂ : WeightedFourier StripSlice 3}
    (hu₀₁ : ‖u₀₁‖ ≤ S.bounds.MU) (hu₀₂ : ‖u₀₂‖ ≤ S.bounds.MU)
    (hu₁ : ‖u₁‖ ≤ S.bounds.MU) (hu₂ : ‖u₂‖ ≤ S.bounds.MU)
    (hv₁ : ‖v₁‖ ≤ S.bounds.MU) (hv₂ : ‖v₂‖ ≤ S.bounds.MU)
    (hdu₀ : ‖u₀₁ - u₀₂‖ ≤ S.lam * S.bounds.LU * ‖x - y‖)
    (hdu : ‖u₁ - u₂‖ ≤ S.lam * S.bounds.LU * ‖x - y‖)
    (hdv : ‖v₁ - v₂‖ ≤ S.lam * S.bounds.LU * ‖x - y‖) :
    ‖(1 / 2 : ℂ) • divDenomSq S x
        ((3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) (wfMul u₁ u₁) +
          ((2 * S.lam ^ 2 : ℝ) : ℂ) •
            wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
              (wfMul u₀₁ (wfMul u₁ u₁)) +
          ((S.lam ^ 2 : ℝ) : ℂ) • wfMul v₁ v₁) -
      (1 / 2 : ℂ) • divDenomSq S y
        ((3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) (wfMul u₂ u₂) +
          ((2 * S.lam ^ 2 : ℝ) : ℂ) •
            wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
              (wfMul u₀₂ (wfMul u₂ u₂)) +
          ((S.lam ^ 2 : ℝ) : ℂ) • wfMul v₂ v₂)‖ ≤ S.lam * S.bounds.LN * ‖x - y‖ := by
  set D := S.lam * S.bounds.LU * ‖x - y‖
  set f := (3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) (wfMul u₁ u₁) +
    ((2 * S.lam ^ 2 : ℝ) : ℂ) •
      wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) (wfMul u₀₁ (wfMul u₁ u₁)) +
    ((S.lam ^ 2 : ℝ) : ℂ) • wfMul v₁ v₁
  set g := (3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) (wfMul u₂ u₂) +
    ((2 * S.lam ^ 2 : ℝ) : ℂ) •
      wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) (wfMul u₀₂ (wfMul u₂ u₂)) +
    ((S.lam ^ 2 : ℝ) : ℂ) • wfMul v₂ v₂
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlam2 : S.lam ^ 2 ≤ 1 := by nlinarith [S.hlam_pos]
  have hD_nn : 0 ≤ D := by have hL := S.bounds.hLU_pos; have hl := S.hlam_pos; positivity
  have hg_bd : ‖g‖ ≤ S.bounds.MNInner := (S.norm_nlN_body_le hlam hy hu₀₂ hu₂ hv₂).1
  have hfg : ‖f - g‖ ≤
      (6 * (S.m₀ ^ 2)⁻¹ * S.bounds.MU + 6 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 2 + 2 * S.bounds.MU) *
        D := by
    have hsp : f - g =
        (3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S))
          (wfMul u₁ u₁ - wfMul u₂ u₂) +
        ((2 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul u₀₁ (wfMul u₁ u₁) - wfMul u₀₂ (wfMul u₂ u₂)) +
        ((S.lam ^ 2 : ℝ) : ℂ) • (wfMul v₁ v₁ - wfMul v₂ v₂) := by
      dsimp only [f, g]; rw [map_sub, map_sub, smul_sub, smul_sub, smul_sub]; abel
    rw [hsp]
    have h1 : ‖(3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S))
        (wfMul u₁ u₁ - wfMul u₂ u₂)‖ ≤ 6 * (S.m₀ ^ 2)⁻¹ * S.bounds.MU * D := by
      rw [norm_smul, show ‖(3 : ℂ)‖ = 3 by norm_num]
      calc 3 * ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S))
            (wfMul u₁ u₁ - wfMul u₂ u₂)‖
          ≤ 3 * ((S.m₀ ^ 2)⁻¹ * (2 * S.bounds.MU * D)) :=
            mul_le_mul_of_nonneg_left ((norm_mulLeft_le _ _).trans
              (mul_le_mul (norm_aInv2Slice_le S) (norm_wfMul_pair_sub_le hu₁ hu₂ hdu hdu)
                (norm_nonneg _)
              (by have := S.hm₀; positivity))) (by norm_num)
        _ = 6 * (S.m₀ ^ 2)⁻¹ * S.bounds.MU * D := by ring
    have h2 : ‖((2 * S.lam ^ 2 : ℝ) : ℂ) •
        wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul u₀₁ (wfMul u₁ u₁) - wfMul u₀₂ (wfMul u₂ u₂))‖ ≤
        6 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 2 * D := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (by have := S.hlam_pos; positivity)]
      calc (2 * S.lam ^ 2) * ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
            (wfMul u₀₁ (wfMul u₁ u₁) - wfMul u₀₂ (wfMul u₂ u₂))‖
          ≤ 2 * ((S.m₀ ^ 3)⁻¹ * (3 * S.bounds.MU ^ 2 * D)) :=
            mul_le_mul (by linarith) ((norm_mulLeft_le _ _).trans
              (mul_le_mul S.norm_aInv3Slice_le
                (norm_wfMul_triple_sub_le hu₀₁ hu₁ hu₂ hdu₀ hdu)
                (norm_nonneg _) (by have := S.hm₀; positivity))) (norm_nonneg _)
              (by norm_num)
        _ = 6 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 2 * D := by ring
    have h3 : ‖((S.lam ^ 2 : ℝ) : ℂ) • (wfMul v₁ v₁ - wfMul v₂ v₂)‖ ≤
        2 * S.bounds.MU * D := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos S.hlam_pos 2)]
      calc S.lam ^ 2 * ‖wfMul v₁ v₁ - wfMul v₂ v₂‖
          ≤ 1 * (2 * S.bounds.MU * D) :=
            mul_le_mul hlam2 (norm_wfMul_pair_sub_le hv₁ hv₂ hdv hdv) (norm_nonneg _) zero_le_one
        _ = 2 * S.bounds.MU * D := one_mul _
    exact (norm_add_le _ _).trans <|
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans (by ring_nf; rfl)
  rw [← smul_sub, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hsq := S.norm_divDenomSq_sub_le hlam hx hy f g
  calc (1 / 2) * ‖divDenomSq S x f - divDenomSq S y g‖
      ≤ (1 / 2) * (4 * (S.m₀ ^ 2)⁻¹ *
            ((6 * (S.m₀ ^ 2)⁻¹ * S.bounds.MU + 6 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 2 +
              2 * S.bounds.MU) * D) +
            16 * (S.m₀ ^ 3)⁻¹ * D * S.bounds.MNInner) :=
        mul_le_mul_of_nonneg_left (hsq.trans (add_le_add
          (mul_le_mul_of_nonneg_left hfg (by positivity))
          (mul_le_mul_of_nonneg_left hg_bd (by have := S.hm₀; positivity)))) (by norm_num)
    _ = S.lam * S.bounds.LN * ‖x - y‖ := by
      dsimp only [D]
      rw [GwBounds.LN_def]
      simp only [S.bounds_m₀]
      ring

private lemma norm_nlM_body_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    {u v : WeightedFourier StripSlice 3}
    (hu : ‖u‖ ≤ S.bounds.MU) (hv : ‖v‖ ≤ S.bounds.MU) :
    ‖divDenom S x (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u v))‖ ≤
      S.bounds.MM := by
  have hM := S.bounds.hMU_pos.le
  have huv : ‖wfMul u v‖ ≤ S.bounds.MU ^ 2 :=
    (norm_wfMul_le u v).trans (by simpa only [sq] using mul_le_mul hu hv (norm_nonneg v) hM)
  have hinner : ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u v)‖ ≤
      S.m₀⁻¹ * S.bounds.MU ^ 2 :=
    (norm_mulLeft_le _ _).trans
      (mul_le_mul S.norm_aInvSlice_le huv (norm_nonneg _) (inv_nonneg.mpr S.hm₀.le))
  calc ‖divDenom S x (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u v))‖
      ≤ 2 * S.m₀⁻¹ * (S.m₀⁻¹ * S.bounds.MU ^ 2) :=
        (S.norm_divDenom_le hlam hx _).trans (mul_le_mul_of_nonneg_left hinner
          (by have := S.hm₀; positivity))
    _ = S.bounds.MM := by
      rw [GwBounds.MM_def]
      simp only [S.bounds_m₀]
      have hm := S.hm₀.ne'; field_simp [hm]

private lemma norm_nlM_body_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    {u₁ u₂ v₁ v₂ : WeightedFourier StripSlice 3}
    (hu₁ : ‖u₁‖ ≤ S.bounds.MU) (hu₂ : ‖u₂‖ ≤ S.bounds.MU)
    (hv₂ : ‖v₂‖ ≤ S.bounds.MU)
    (hdu : ‖u₁ - u₂‖ ≤ S.lam * S.bounds.LU * ‖x - y‖)
    (hdv : ‖v₁ - v₂‖ ≤ S.lam * S.bounds.LU * ‖x - y‖) :
    ‖divDenom S x (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u₁ v₁)) -
      divDenom S y (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u₂ v₂))‖ ≤
      S.lam * S.bounds.LM * ‖x - y‖ := by
  set D := S.lam * S.bounds.LU * ‖x - y‖
  have hM := S.bounds.hMU_pos.le
  have hg : ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u₂ v₂)‖ ≤
      S.m₀⁻¹ * S.bounds.MU ^ 2 :=
    (norm_mulLeft_le _ _).trans (mul_le_mul S.norm_aInvSlice_le
      ((norm_wfMul_le u₂ v₂).trans
        (by simpa only [sq] using mul_le_mul hu₂ hv₂ (norm_nonneg v₂) hM))
      (norm_nonneg _) (inv_nonneg.mpr S.hm₀.le))
  have hfg : ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u₁ v₁) -
      wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u₂ v₂)‖ ≤
      S.m₀⁻¹ * (2 * S.bounds.MU * D) := by
    rw [← map_sub]
    exact (norm_mulLeft_le _ _).trans (mul_le_mul S.norm_aInvSlice_le
      (norm_wfMul_pair_sub_le hu₁ hv₂ hdu hdv) (norm_nonneg _) (inv_nonneg.mpr S.hm₀.le))
  have hsub := S.norm_divDenom_sub_le hlam hx hy
    (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u₁ v₁))
    (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice) (wfMul u₂ v₂))
  have hm := S.hm₀
  have hD_nn : 0 ≤ D := by have hL := S.bounds.hLU_pos; have hl := S.hlam_pos; positivity
  calc ‖divDenom S x _ - divDenom S y _‖
      ≤ 2 * S.m₀⁻¹ * (S.m₀⁻¹ * (2 * S.bounds.MU * D)) +
          4 * (S.m₀ ^ 2)⁻¹ * D * (S.m₀⁻¹ * S.bounds.MU ^ 2) :=
        hsub.trans (add_le_add (mul_le_mul_of_nonneg_left hfg (by positivity))
          (mul_le_mul_of_nonneg_left hg (by positivity)))
    _ = S.lam * S.bounds.LM * ‖x - y‖ := by
      dsimp only [D]
      rw [GwBounds.LM_def]
      simp only [S.bounds_m₀]
      field_simp [hm.ne']; ring

private lemma norm_nlNrem_body_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    {u₀ u v : WeightedFourier StripSlice 3}
    (hu₀ : ‖u₀‖ ≤ S.bounds.MU) (hu : ‖u‖ ≤ S.bounds.MU) (hv : ‖v‖ ≤ S.bounds.MU) :
    ‖-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
        (wfMul u₀ (wfMul u u)) -
      ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
        (wfMul (wfMul u₀ u₀) (wfMul u u)) +
      wfMul v v‖ ≤ S.bounds.MNremInner ∧
    ‖(1 / 2 : ℂ) • divDenomSq S x
      (-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul u₀ (wfMul u u)) -
        ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
          (wfMul (wfMul u₀ u₀) (wfMul u u)) +
        wfMul v v)‖ ≤ S.bounds.MNrem := by
  have hM := S.bounds.hMU_pos.le
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlam2 : S.lam ^ 2 ≤ 1 := by nlinarith [S.hlam_pos]
  have hu2 : ‖wfMul u u‖ ≤ S.bounds.MU ^ 2 :=
    (norm_wfMul_le u u).trans (by simpa only [sq] using mul_le_mul hu hu (norm_nonneg u) hM)
  have hu02 : ‖wfMul u₀ u₀‖ ≤ S.bounds.MU ^ 2 :=
    (norm_wfMul_le u₀ u₀).trans (by simpa only [sq] using mul_le_mul hu₀ hu₀ (norm_nonneg u₀) hM)
  have hu3 : ‖wfMul u₀ (wfMul u u)‖ ≤ S.bounds.MU ^ 3 :=
    (norm_wfMul_le _ _).trans <|
      (mul_le_mul hu₀ hu2 (norm_nonneg _) hM).trans (by ring_nf; rfl)
  have hu4 : ‖wfMul (wfMul u₀ u₀) (wfMul u u)‖ ≤ S.bounds.MU ^ 4 :=
    (norm_wfMul_le _ _).trans <|
      (mul_le_mul hu02 hu2 (norm_nonneg _) (sq_nonneg _)).trans (by ring_nf; rfl)
  have hv2 : ‖wfMul v v‖ ≤ S.bounds.MU ^ 2 :=
    (norm_wfMul_le v v).trans (by simpa only [sq] using mul_le_mul hv hv (norm_nonneg v) hM)
  have ht1 : ‖-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
      (wfMul u₀ (wfMul u u))‖ ≤ 4 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 3 := by
    rw [norm_smul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc 4 * ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul u₀ (wfMul u u))‖
        ≤ 4 * ((S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 3) :=
          mul_le_mul_of_nonneg_left ((norm_mulLeft_le _ _).trans
            (mul_le_mul S.norm_aInv3Slice_le hu3 (norm_nonneg _)
              (by have := S.hm₀; positivity))) (by norm_num)
      _ = 4 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 3 := by ring
  have ht2 : ‖((3 * S.lam ^ 2 : ℝ) : ℂ) •
      wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
        (wfMul (wfMul u₀ u₀) (wfMul u u))‖ ≤ 3 * (S.m₀ ^ 4)⁻¹ * S.bounds.MU ^ 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (by have := S.hlam_pos; positivity)]
    calc (3 * S.lam ^ 2) * ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
          (wfMul (wfMul u₀ u₀) (wfMul u u))‖
        ≤ 3 * ((S.m₀ ^ 4)⁻¹ * S.bounds.MU ^ 4) :=
          mul_le_mul (by linarith) ((norm_mulLeft_le _ _).trans
            (mul_le_mul S.norm_aInv4Slice_le hu4 (norm_nonneg _)
              (by have := S.hm₀; positivity)))
            (norm_nonneg _) (by norm_num)
      _ = 3 * (S.m₀ ^ 4)⁻¹ * S.bounds.MU ^ 4 := by ring
  have hinner : ‖-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
      (wfMul u₀ (wfMul u u)) -
      ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
        (wfMul (wfMul u₀ u₀) (wfMul u u)) +
      wfMul v v‖ ≤ S.bounds.MNremInner :=
    (norm_add_le _ _).trans <| add_le_add ((norm_sub_le _ _).trans (add_le_add ht1 ht2)) hv2
  refine ⟨hinner, ?_⟩
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc (1 / 2) * ‖divDenomSq S x _‖
      ≤ (1 / 2) * (4 * (S.m₀ ^ 2)⁻¹ * S.bounds.MNremInner) :=
        mul_le_mul_of_nonneg_left ((S.norm_divDenomSq_le hlam hx _).trans
          (mul_le_mul_of_nonneg_left hinner
          (by have := S.hm₀; positivity))) (by norm_num)
    _ = S.bounds.MNrem := by
      rw [GwBounds.MNrem_def]
      simp only [S.bounds_m₀]
      ring

private lemma norm_nlNrem_body_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    {u₀₁ u₀₂ u₁ u₂ v₁ v₂ : WeightedFourier StripSlice 3}
    (hu₀₁ : ‖u₀₁‖ ≤ S.bounds.MU) (hu₀₂ : ‖u₀₂‖ ≤ S.bounds.MU)
    (hu₁ : ‖u₁‖ ≤ S.bounds.MU) (hu₂ : ‖u₂‖ ≤ S.bounds.MU)
    (hv₁ : ‖v₁‖ ≤ S.bounds.MU) (hv₂ : ‖v₂‖ ≤ S.bounds.MU)
    (hdu₀ : ‖u₀₁ - u₀₂‖ ≤ S.lam * S.bounds.LU * ‖x - y‖)
    (hdu : ‖u₁ - u₂‖ ≤ S.lam * S.bounds.LU * ‖x - y‖)
    (hdv : ‖v₁ - v₂‖ ≤ S.lam * S.bounds.LU * ‖x - y‖) :
    ‖(1 / 2 : ℂ) • divDenomSq S x
        (-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
            (wfMul u₀₁ (wfMul u₁ u₁)) -
          ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
            (wfMul (wfMul u₀₁ u₀₁) (wfMul u₁ u₁)) +
          wfMul v₁ v₁) -
      (1 / 2 : ℂ) • divDenomSq S y
        (-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
            (wfMul u₀₂ (wfMul u₂ u₂)) -
          ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
            (wfMul (wfMul u₀₂ u₀₂) (wfMul u₂ u₂)) +
          wfMul v₂ v₂)‖ ≤ S.bounds.LNrem * ‖x - y‖ := by
  set D := S.lam * S.bounds.LU * ‖x - y‖
  set f := -(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
      (wfMul u₀₁ (wfMul u₁ u₁)) -
    ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
      (wfMul (wfMul u₀₁ u₀₁) (wfMul u₁ u₁)) +
    wfMul v₁ v₁
  set g := -(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
      (wfMul u₀₂ (wfMul u₂ u₂)) -
    ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
      (wfMul (wfMul u₀₂ u₀₂) (wfMul u₂ u₂)) +
    wfMul v₂ v₂
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlam2 : S.lam ^ 2 ≤ 1 := by nlinarith [S.hlam_pos]
  have hD_nn : 0 ≤ D := by have hL := S.bounds.hLU_pos; have hl := S.hlam_pos; positivity
  have hg_bd : ‖g‖ ≤ S.bounds.MNremInner := (S.norm_nlNrem_body_le hlam hy hu₀₂ hu₂ hv₂).1
  have hfg : ‖f - g‖ ≤
      (12 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 2 + 12 * (S.m₀ ^ 4)⁻¹ * S.bounds.MU ^ 3 +
        2 * S.bounds.MU) * D := by
    have hsp : f - g =
        -(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul u₀₁ (wfMul u₁ u₁) - wfMul u₀₂ (wfMul u₂ u₂)) -
        ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
          (wfMul (wfMul u₀₁ u₀₁) (wfMul u₁ u₁) - wfMul (wfMul u₀₂ u₀₂) (wfMul u₂ u₂)) +
        (wfMul v₁ v₁ - wfMul v₂ v₂) := by
      dsimp only [f, g]; rw [map_sub, map_sub, smul_sub, smul_sub]; abel
    rw [hsp]
    have h1 : ‖-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
        (wfMul u₀₁ (wfMul u₁ u₁) - wfMul u₀₂ (wfMul u₂ u₂))‖ ≤
        12 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 2 * D := by
      rw [norm_smul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
      calc 4 * ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
            (wfMul u₀₁ (wfMul u₁ u₁) - wfMul u₀₂ (wfMul u₂ u₂))‖
          ≤ 4 * ((S.m₀ ^ 3)⁻¹ * (3 * S.bounds.MU ^ 2 * D)) :=
            mul_le_mul_of_nonneg_left ((norm_mulLeft_le _ _).trans
              (mul_le_mul S.norm_aInv3Slice_le
                (norm_wfMul_triple_sub_le hu₀₁ hu₁ hu₂ hdu₀ hdu)
                (norm_nonneg _)
              (by have := S.hm₀; positivity))) (by norm_num)
        _ = 12 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 2 * D := by ring
    have h2 : ‖((3 * S.lam ^ 2 : ℝ) : ℂ) •
        wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
          (wfMul (wfMul u₀₁ u₀₁) (wfMul u₁ u₁) - wfMul (wfMul u₀₂ u₀₂) (wfMul u₂ u₂))‖ ≤
        12 * (S.m₀ ^ 4)⁻¹ * S.bounds.MU ^ 3 * D := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (by have := S.hlam_pos; positivity)]
      calc (3 * S.lam ^ 2) * ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
            (wfMul (wfMul u₀₁ u₀₁) (wfMul u₁ u₁) - wfMul (wfMul u₀₂ u₀₂) (wfMul u₂ u₂))‖
          ≤ 3 * ((S.m₀ ^ 4)⁻¹ * (4 * S.bounds.MU ^ 3 * D)) :=
            mul_le_mul (by linarith) ((norm_mulLeft_le _ _).trans
              (mul_le_mul S.norm_aInv4Slice_le
                (norm_wfMul_quart_sub_le hu₀₁ hu₀₂ hu₁ hu₂ hdu₀ hdu)
                (norm_nonneg _) (by have := S.hm₀; positivity))) (norm_nonneg _)
              (by norm_num)
        _ = 12 * (S.m₀ ^ 4)⁻¹ * S.bounds.MU ^ 3 * D := by ring
    have h3 : ‖wfMul v₁ v₁ - wfMul v₂ v₂‖ ≤ 2 * S.bounds.MU * D :=
      norm_wfMul_pair_sub_le hv₁ hv₂ hdv hdv
    exact (norm_add_le _ _).trans <|
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3).trans (by ring_nf; rfl)
  rw [← smul_sub, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hsq := S.norm_divDenomSq_sub_le hlam hx hy f g
  calc (1 / 2) * ‖divDenomSq S x f - divDenomSq S y g‖
      ≤ (1 / 2) * (4 * (S.m₀ ^ 2)⁻¹ *
            ((12 * (S.m₀ ^ 3)⁻¹ * S.bounds.MU ^ 2 + 12 * (S.m₀ ^ 4)⁻¹ * S.bounds.MU ^ 3 +
              2 * S.bounds.MU) * D) +
            16 * (S.m₀ ^ 3)⁻¹ * D * S.bounds.MNremInner) :=
        mul_le_mul_of_nonneg_left (hsq.trans (add_le_add
          (mul_le_mul_of_nonneg_left hfg (by positivity))
          (mul_le_mul_of_nonneg_left hg_bd (by have := S.hm₀; positivity)))) (by norm_num)
    _ = S.lam * (S.bounds.LNrem * ‖x - y‖) := by
      dsimp only [D]
      rw [GwBounds.LNrem_def]
      simp only [S.bounds_m₀]
      ring
    _ ≤ 1 * (S.bounds.LNrem * ‖x - y‖) :=
        mul_le_mul_of_nonneg_right hlam1 (mul_nonneg S.bounds.hLNrem_pos.le (norm_nonneg _))
    _ = S.bounds.LNrem * ‖x - y‖ := one_mul _

private lemma norm_nlQuad_body_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    {w₁ w₂ : WeightedFourier StripSlice 3}
    (hw₁ : ‖w₁‖ ≤ S.bounds.Rv) (hw₂ : ‖w₂‖ ≤ S.bounds.Rv) :
    ‖wfMapCLM S.intPhiDerivCLM (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
      ((2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂ +
        ((S.lam ^ 2 : ℝ) : ℂ) • wfMul w₁ w₂))‖ ≤ S.bounds.MQuad := by
  have hamp := (S.norm_amp_le hlam hx).1
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlam2 : S.lam ^ 2 ≤ 1 := by nlinarith [S.hlam_pos]
  have hs : ‖wfLiftScalar 3 S.phiDerivSlice (amp0 S x)‖ ≤ S.Cφ * S.bounds.Mamp :=
    (norm_wfLiftScalar_le _ _).trans
      (mul_le_mul S.norm_phiDerivSlice_le hamp (norm_nonneg _) S.hCφ_pos.le)
  have ht1 : ‖(2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂‖ ≤
      2 * S.Cφ * S.bounds.Mamp * S.bounds.Rv := by
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂‖
        ≤ 2 * ((S.Cφ * S.bounds.Mamp) * S.bounds.Rv) :=
          mul_le_mul_of_nonneg_left ((norm_wfMul_le _ _).trans
            (mul_le_mul hs hw₂ (norm_nonneg _)
              (by have := S.hCφ_pos; have := S.bounds.hMamp_pos; positivity))) (by norm_num)
      _ = 2 * S.Cφ * S.bounds.Mamp * S.bounds.Rv := by ring
  have ht2 : ‖((S.lam ^ 2 : ℝ) : ℂ) • wfMul w₁ w₂‖ ≤ S.bounds.Rv ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos S.hlam_pos 2)]
    calc S.lam ^ 2 * ‖wfMul w₁ w₂‖
        ≤ 1 * (S.bounds.Rv * S.bounds.Rv) :=
          mul_le_mul hlam2 ((norm_wfMul_le _ _).trans
            (mul_le_mul hw₁ hw₂ (norm_nonneg _) S.bounds.hRv_pos.le)) (norm_nonneg _) zero_le_one
      _ = S.bounds.Rv ^ 2 := by ring
  have hsum : ‖(2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂ +
      ((S.lam ^ 2 : ℝ) : ℂ) • wfMul w₁ w₂‖ ≤ 2 * S.Cφ * S.bounds.Mamp * S.bounds.Rv +
        S.bounds.Rv ^ 2 :=
    (norm_add_le _ _).trans (add_le_add ht1 ht2)
  calc ‖wfMapCLM S.intPhiDerivCLM _‖
      ≤ S.Cφ * ((S.m₀ ^ 4)⁻¹ * (2 * S.Cφ * S.bounds.Mamp * S.bounds.Rv + S.bounds.Rv ^ 2)) :=
        (norm_wfMapCLM_le _ _).trans <|
          mul_le_mul S.norm_intPhiDerivCLM_le ((norm_mulLeft_le _ _).trans
            (mul_le_mul S.norm_aInv4Slice_le hsum (norm_nonneg _)
              (by have := S.hm₀; positivity)))
            (norm_nonneg _) S.hCφ_pos.le
    _ = S.bounds.MQuad := by
      rw [GwBounds.MQuad_def]
      simp only [S.bounds_m₀, S.bounds_Cφ]
      ring

private lemma norm_nlQuad_body_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    {w₁₁ w₁₂ w₂₁ w₂₂ : WeightedFourier StripSlice 3}
    (hw₁₁ : ‖w₁₁‖ ≤ S.bounds.Rv) (hw₂₂ : ‖w₂₂‖ ≤ S.bounds.Rv)
    (hdw₁ : ‖w₁₁ - w₁₂‖ ≤ ‖x - y‖) (hdw₂ : ‖w₂₁ - w₂₂‖ ≤ ‖x - y‖) :
    ‖wfMapCLM S.intPhiDerivCLM (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
        ((2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂₁ +
          ((S.lam ^ 2 : ℝ) : ℂ) • wfMul w₁₁ w₂₁)) -
      wfMapCLM S.intPhiDerivCLM (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
        ((2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S y)) w₂₂ +
          ((S.lam ^ 2 : ℝ) : ℂ) • wfMul w₁₂ w₂₂))‖ ≤ S.bounds.LQuad * ‖x - y‖ := by
  set d := ‖x - y‖
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlam2 : S.lam ^ 2 ≤ 1 := by nlinarith [S.hlam_pos]
  have hamp := (S.norm_amp_le hlam hx).1
  have hamp_sub : ‖amp0 S x - amp0 S y‖ ≤ d := by
    rw [amp0_eq, amp0_eq]
    have hs : A0W0 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.amp0 -
        (A0W0 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) y.amp0) =
        (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) (x.amp0 - y.amp0) := by
      rw [map_sub, smul_sub]; abel
    rw [hs, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.hlam_pos]
    calc S.lam * ‖wfEmbed (by omega : 3 ≤ 4) (x.amp0 - y.amp0)‖
        ≤ 1 * d := mul_le_mul hlam1 ((norm_wfEmbed_le _ _).trans
            (by simpa only [WeightedCoupledState.sub_amp0] using (x - y).norm_amp0_le))
            (norm_nonneg _) zero_le_one
      _ = d := one_mul d
  have hsx : ‖wfLiftScalar 3 S.phiDerivSlice (amp0 S x)‖ ≤ S.Cφ * S.bounds.Mamp :=
    (norm_wfLiftScalar_le _ _).trans
      (mul_le_mul S.norm_phiDerivSlice_le hamp (norm_nonneg _) S.hCφ_pos.le)
  have hds : ‖wfLiftScalar 3 S.phiDerivSlice (amp0 S x) -
      wfLiftScalar 3 S.phiDerivSlice (amp0 S y)‖ ≤ S.Cφ * d := by
    rw [← map_sub]
    exact (norm_wfLiftScalar_le _ _).trans
      (mul_le_mul S.norm_phiDerivSlice_le hamp_sub (norm_nonneg _) S.hCφ_pos.le)
  rw [← map_sub, ← map_sub]
  have hsp : (2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂₁ +
      ((S.lam ^ 2 : ℝ) : ℂ) • wfMul w₁₁ w₂₁ -
      ((2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S y)) w₂₂ +
        ((S.lam ^ 2 : ℝ) : ℂ) • wfMul w₁₂ w₂₂) =
      (2 : ℂ) • (wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂₁ -
        wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S y)) w₂₂) +
      ((S.lam ^ 2 : ℝ) : ℂ) • (wfMul w₁₁ w₂₁ - wfMul w₁₂ w₂₂) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsp]
  have ht1 : ‖(2 : ℂ) • (wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂₁ -
      wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S y)) w₂₂)‖ ≤
      2 * S.Cφ * (S.bounds.Mamp + S.bounds.Rv) * d := by
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) w₂₁ -
          wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S y)) w₂₂‖
        ≤ 2 * ((S.Cφ * S.bounds.Mamp) * d + (S.Cφ * d) * S.bounds.Rv) :=
          mul_le_mul_of_nonneg_left ((norm_wfMul_sub_le _ _ _ _).trans
            (add_le_add (mul_le_mul hsx hdw₂ (norm_nonneg _)
              (by have := S.hCφ_pos; have := S.bounds.hMamp_pos; positivity))
              (mul_le_mul hds hw₂₂ (norm_nonneg _)
                (by have := S.hCφ_pos; positivity)))) (by norm_num)
      _ = 2 * S.Cφ * (S.bounds.Mamp + S.bounds.Rv) * d := by ring
  have ht2 : ‖((S.lam ^ 2 : ℝ) : ℂ) • (wfMul w₁₁ w₂₁ - wfMul w₁₂ w₂₂)‖ ≤
      2 * S.bounds.Rv * d := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos S.hlam_pos 2)]
    calc S.lam ^ 2 * ‖wfMul w₁₁ w₂₁ - wfMul w₁₂ w₂₂‖
        ≤ 1 * (2 * S.bounds.Rv * d) :=
          mul_le_mul hlam2 (norm_wfMul_pair_sub_le hw₁₁ hw₂₂ hdw₁ hdw₂)
            (norm_nonneg _) zero_le_one
      _ = 2 * S.bounds.Rv * d := one_mul _
  have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
  calc ‖wfMapCLM S.intPhiDerivCLM _‖
      ≤ S.Cφ * ((S.m₀ ^ 4)⁻¹ *
          (2 * S.Cφ * (S.bounds.Mamp + S.bounds.Rv) * d + 2 * S.bounds.Rv * d)) :=
        (norm_wfMapCLM_le _ _).trans <|
          mul_le_mul S.norm_intPhiDerivCLM_le ((norm_mulLeft_le _ _).trans
            (mul_le_mul S.norm_aInv4Slice_le hsum (norm_nonneg _)
              (by have := S.hm₀; positivity)))
            (norm_nonneg _) S.hCφ_pos.le
    _ = S.bounds.LQuad * d := by
      rw [GwBounds.LQuad_def]
      simp only [S.bounds_m₀, S.bounds_Cφ]
      ring

/-! ### Componentwise Norm and Lipschitz Bounds for `nlN1`, `nlM2`, `nlRKdVScaled` -/

lemma norm_nlNOne0_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlNOne0 S x‖ ≤ S.bounds.MN := by
  have hu := S.norm_u_le hlam hx
  rw [nlNOne0_eq, norm_neg, nlNtilde0_eq]
  exact (S.norm_nlN_body_le hlam hx hu.1 hu.1 hu.2.2.1).2

lemma norm_nlNOne32_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlNOne32 S x‖ ≤ S.bounds.MN := by
  have hu := S.norm_u_le hlam hx
  rw [nlNOne32_eq, norm_neg, nlNtilde32_eq]
  exact (S.norm_nlN_body_le hlam hx hu.1 hu.2.1 hu.2.2.2).2

lemma norm_nlMtilde0_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlMtilde0 S x‖ ≤ S.bounds.MM := by
  have hu := S.norm_u_le hlam hx
  rw [nlMtilde0_eq]
  exact S.norm_nlM_body_le hlam hx hu.1 hu.2.2.1

lemma norm_nlMtilde32_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlMtilde32 S x‖ ≤ S.bounds.MM := by
  have hu := S.norm_u_le hlam hx
  rw [nlMtilde32_eq]
  exact S.norm_nlM_body_le hlam hx hu.2.1 hu.2.2.2

lemma norm_nlMTwo0_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlMTwo0 S x‖ ≤ S.bounds.MM := by
  rw [nlMTwo0_eq, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos S.hlam_pos]
  calc S.lam * ‖nlMtilde0 S x‖ ≤ 1 * S.bounds.MM :=
        mul_le_mul (S.lam_le_one_of_le_lamFp hlam) (S.norm_nlMtilde0_le hlam hx)
          (norm_nonneg _) zero_le_one
    _ = S.bounds.MM := one_mul _

lemma norm_nlMTwo32_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlMTwo32 S x‖ ≤ S.bounds.MM := by
  rw [nlMTwo32_eq, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos S.hlam_pos]
  calc S.lam * ‖nlMtilde32 S x‖ ≤ 1 * S.bounds.MM :=
        mul_le_mul (S.lam_le_one_of_le_lamFp hlam) (S.norm_nlMtilde32_le hlam hx)
          (norm_nonneg _) zero_le_one
    _ = S.bounds.MM := one_mul _

lemma norm_nlRKdVScaled0_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlRKdVScaled0 S x‖ ≤ S.bounds.MR := by
  have hu := S.norm_u_le hlam hx
  have hNrem : ‖nlNrem0 S x‖ ≤ S.bounds.MNrem := by
    rw [nlNrem0_eq]; exact (S.norm_nlNrem_body_le hlam hx hu.1 hu.1 hu.2.2.1).2
  have hM := S.norm_nlMtilde0_le hlam hx
  have hQ : ‖nlQuadRem0 S x‖ ≤ S.bounds.MQuad := by
    rw [nlQuadRem0_eq]; exact S.norm_nlQuad_body_le hlam hx hx.2.2.1 hx.2.2.1
  have hb1 : ‖wfEmbed (by omega : 2 ≤ 4) x.amp0‖ ≤ 1 :=
    (norm_wfEmbed_le _ _).trans (hx.1.trans (S.Cb_mul_lam_le_one hlam))
  rw [nlRKdVScaled0_eq]
  have ht1 : ‖-((3 / 2 * S.K1Val : ℝ) : ℂ) •
      wfMul (wfEmbed (by omega : 2 ≤ 4) x.amp0) (wfEmbed (by omega : 2 ≤ 4) x.amp0)‖ ≤
      (3 / 2) * S.K₁ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) S.hK1Val_pos)]
    calc (3 / 2 * S.K1Val) * ‖wfMul _ _‖
        ≤ (3 / 2 * S.K₁) * (1 * 1) :=
          mul_le_mul (by linarith [S.hK1Val_hi])
            ((norm_wfMul_le _ _).trans (mul_le_mul hb1 hb1 (norm_nonneg _) zero_le_one))
            (norm_nonneg _) (by have : 0 < S.K₁ := S.hk₁.trans_le S.hK₁; positivity)
      _ = (3 / 2) * S.K₁ := by ring
  have ht2 : ‖wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem0 S x))‖ ≤
      S.Cφ * S.bounds.MNrem :=
    (norm_wfEmbed_le _ _).trans <| (norm_wfMapCLM_le _ _).trans <|
      mul_le_mul S.norm_intPhiDerivCLM_le hNrem (norm_nonneg _) S.hCφ_pos.le
  have ht3 : ‖(3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x)‖ ≤
      (3 / 2) * S.bounds.MQuad := by
    rw [norm_smul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left ((norm_wfEmbed_le _ _).trans hQ) (by norm_num)
  have ht4 : ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x))‖ ≤
      10 * S.Cφ * S.bounds.MM := by
    calc ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x))‖
        ≤ (2 * Real.pi) * (S.Cφ * S.bounds.MM) :=
          (norm_wfMulFreq_le _).trans <| mul_le_mul_of_nonneg_left
            ((norm_wfMapCLM_le _ _).trans
              (mul_le_mul S.norm_intPhiCLM_le hM (norm_nonneg _) S.hCφ_pos.le)) (by positivity)
      _ ≤ 10 * S.Cφ * S.bounds.MM := by
          have hnn : 0 ≤ S.Cφ * S.bounds.MM := mul_nonneg S.hCφ_pos.le S.bounds.hMM_pos.le
          nlinarith [Real.pi_lt_d2]
  calc ‖_‖ ≤ ‖-((3 / 2 * S.K1Val : ℝ) : ℂ) •
          wfMul (wfEmbed (by omega : 2 ≤ 4) x.amp0) (wfEmbed (by omega : 2 ≤ 4) x.amp0)‖ +
        ‖wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem0 S x))‖ +
        ‖(3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x)‖ +
        ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x))‖ :=
      (norm_add_le _ _).trans <| add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl
    _ ≤ S.bounds.MR := by
      rw [GwBounds.MR_def]
      simp only [S.bounds_Cφ, S.bounds_K₁]
      linarith

lemma norm_nlRKdVScaled32_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlRKdVScaled32 S x‖ ≤ S.bounds.MR := by
  have hu := S.norm_u_le hlam hx
  have hNrem : ‖nlNrem32 S x‖ ≤ S.bounds.MNrem := by
    rw [nlNrem32_eq]; exact (S.norm_nlNrem_body_le hlam hx hu.1 hu.2.1 hu.2.2.2).2
  have hM := S.norm_nlMtilde32_le hlam hx
  have hQ : ‖nlQuadRem32 S x‖ ≤ S.bounds.MQuad := by
    rw [nlQuadRem32_eq]; exact S.norm_nlQuad_body_le hlam hx hx.2.2.1 hx.2.2.2.1
  have hb1 : ‖wfEmbed (by omega : 2 ≤ 4) x.ampW‖ ≤ 1 :=
    (norm_wfEmbed_le _ _).trans (hx.2.1.trans (S.Cb_mul_lam_le_one hlam))
  rw [nlRKdVScaled32_eq]
  have ht1 : ‖-((3 / 2 * S.K1Val : ℝ) : ℂ) •
      wfMul (wfEmbed (by omega : 2 ≤ 4) x.ampW) (wfEmbed (by omega : 2 ≤ 4) x.ampW)‖ ≤
      (3 / 2) * S.K₁ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) S.hK1Val_pos)]
    calc (3 / 2 * S.K1Val) * ‖wfMul _ _‖
        ≤ (3 / 2 * S.K₁) * (1 * 1) :=
          mul_le_mul (by linarith [S.hK1Val_hi])
            ((norm_wfMul_le _ _).trans (mul_le_mul hb1 hb1 (norm_nonneg _) zero_le_one))
            (norm_nonneg _) (by have : 0 < S.K₁ := S.hk₁.trans_le S.hK₁; positivity)
      _ = (3 / 2) * S.K₁ := by ring
  have ht2 : ‖wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem32 S x))‖ ≤
      S.Cφ * S.bounds.MNrem :=
    (norm_wfEmbed_le _ _).trans <| (norm_wfMapCLM_le _ _).trans <|
      mul_le_mul S.norm_intPhiDerivCLM_le hNrem (norm_nonneg _) S.hCφ_pos.le
  have ht3 : ‖(3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x)‖ ≤
      (3 / 2) * S.bounds.MQuad := by
    rw [norm_smul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left ((norm_wfEmbed_le _ _).trans hQ) (by norm_num)
  have hphiM : ‖wfMapCLM S.intPhiCLM (nlMtilde32 S x)‖ ≤ S.Cφ * S.bounds.MM :=
    (norm_wfMapCLM_le _ _).trans
      (mul_le_mul S.norm_intPhiCLM_le hM (norm_nonneg _) S.hCφ_pos.le)
  have ht4 : ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x)) -
      (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiCLM (nlMtilde32 S x))‖ ≤
      10 * S.Cφ * S.bounds.MM := by
    calc ‖_‖ ≤ ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x))‖ +
          ‖(3 / 2 : ℂ)‖ * ‖wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiCLM (nlMtilde32 S x))‖ := by
          rw [← norm_smul]; exact norm_sub_le _ _
      _ ≤ (2 * Real.pi) * (S.Cφ * S.bounds.MM) + (3 / 2) * (S.Cφ * S.bounds.MM) :=
          add_le_add ((norm_wfMulFreq_le _).trans
              (mul_le_mul_of_nonneg_left hphiM (by positivity)))
            (by rw [show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
                exact mul_le_mul_of_nonneg_left ((norm_wfEmbed_le _ _).trans hphiM) (by norm_num))
      _ ≤ 10 * S.Cφ * S.bounds.MM := by
          have hnn : 0 ≤ S.Cφ * S.bounds.MM := mul_nonneg S.hCφ_pos.le S.bounds.hMM_pos.le
          nlinarith [Real.pi_lt_d2]
  calc ‖_‖ ≤ ‖-((3 / 2 * S.K1Val : ℝ) : ℂ) •
          wfMul (wfEmbed (by omega : 2 ≤ 4) x.ampW) (wfEmbed (by omega : 2 ≤ 4) x.ampW)‖ +
        ‖wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem32 S x))‖ +
        ‖(3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x)‖ +
        ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x)) -
          (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiCLM (nlMtilde32 S x))‖ :=
      (norm_add_le _ _).trans <| add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl
    _ ≤ S.bounds.MR := by
      rw [GwBounds.MR_def]
      simp only [S.bounds_Cφ, S.bounds_K₁]
      linarith

private lemma norm_nlNOne0_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlNOne0 S x - nlNOne0 S y‖ ≤ S.lam * S.bounds.LN * ‖x - y‖ := by
  have hux := S.norm_u_le hlam hx; have huy := S.norm_u_le hlam hy
  have hdu := S.norm_u_sub_le hlam x y
  rw [nlNOne0_eq, nlNOne0_eq, show -nlNtilde0 S x - -nlNtilde0 S y =
    -(nlNtilde0 S x - nlNtilde0 S y) by abel, norm_neg, nlNtilde0_eq, nlNtilde0_eq]
  exact S.norm_nlN_body_sub_le hlam hx hy hux.1 huy.1 hux.1 huy.1 hux.2.2.1 huy.2.2.1
    hdu.1 hdu.1 hdu.2.2.1

private lemma norm_nlNOne32_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlNOne32 S x - nlNOne32 S y‖ ≤ S.lam * S.bounds.LN * ‖x - y‖ := by
  have hux := S.norm_u_le hlam hx; have huy := S.norm_u_le hlam hy
  have hdu := S.norm_u_sub_le hlam x y
  rw [nlNOne32_eq, nlNOne32_eq, show -nlNtilde32 S x - -nlNtilde32 S y =
    -(nlNtilde32 S x - nlNtilde32 S y) by abel, norm_neg, nlNtilde32_eq, nlNtilde32_eq]
  exact S.norm_nlN_body_sub_le hlam hx hy hux.1 huy.1 hux.2.1 huy.2.1 hux.2.2.2 huy.2.2.2
    hdu.1 hdu.2.1 hdu.2.2.2

private lemma norm_nlMtilde0_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlMtilde0 S x - nlMtilde0 S y‖ ≤ S.lam * S.bounds.LM * ‖x - y‖ := by
  have hux := S.norm_u_le hlam hx; have huy := S.norm_u_le hlam hy
  have hdu := S.norm_u_sub_le hlam x y
  rw [nlMtilde0_eq, nlMtilde0_eq]
  exact S.norm_nlM_body_sub_le hlam hx hy hux.1 huy.1 huy.2.2.1 hdu.1 hdu.2.2.1

private lemma norm_nlMtilde32_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlMtilde32 S x - nlMtilde32 S y‖ ≤ S.lam * S.bounds.LM * ‖x - y‖ := by
  have hux := S.norm_u_le hlam hx; have huy := S.norm_u_le hlam hy
  have hdu := S.norm_u_sub_le hlam x y
  rw [nlMtilde32_eq, nlMtilde32_eq]
  exact S.norm_nlM_body_sub_le hlam hx hy hux.2.1 huy.2.1 huy.2.2.2 hdu.2.1 hdu.2.2.2

private lemma norm_nlMTwo0_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlMTwo0 S x - nlMTwo0 S y‖ ≤ S.lam * S.bounds.LM * ‖x - y‖ := by
  rw [nlMTwo0_eq, nlMTwo0_eq, ← smul_sub, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos S.hlam_pos]
  calc S.lam * ‖nlMtilde0 S x - nlMtilde0 S y‖
      ≤ 1 * (S.lam * S.bounds.LM * ‖x - y‖) :=
        mul_le_mul (S.lam_le_one_of_le_lamFp hlam) (S.norm_nlMtilde0_sub_le hlam hx hy)
          (norm_nonneg _) zero_le_one
    _ = S.lam * S.bounds.LM * ‖x - y‖ := one_mul _

private lemma norm_nlMTwo32_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlMTwo32 S x - nlMTwo32 S y‖ ≤ S.lam * S.bounds.LM * ‖x - y‖ := by
  rw [nlMTwo32_eq, nlMTwo32_eq, ← smul_sub, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos S.hlam_pos]
  calc S.lam * ‖nlMtilde32 S x - nlMtilde32 S y‖
      ≤ 1 * (S.lam * S.bounds.LM * ‖x - y‖) :=
        mul_le_mul (S.lam_le_one_of_le_lamFp hlam) (S.norm_nlMtilde32_sub_le hlam hx hy)
          (norm_nonneg _) zero_le_one
    _ = S.lam * S.bounds.LM * ‖x - y‖ := one_mul _

private lemma norm_nlRKdVScaled0_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlRKdVScaled0 S x - nlRKdVScaled0 S y‖ ≤ S.bounds.LR * ‖x - y‖ := by
  set d := ‖x - y‖
  have hux := S.norm_u_le hlam hx; have huy := S.norm_u_le hlam hy
  have hdu := S.norm_u_sub_le hlam x y
  have hRb := S.Cb_mul_lam_le_one hlam
  have hlam1 := S.lam_le_one_of_le_lamFp hlam
  have hNrem : ‖nlNrem0 S x - nlNrem0 S y‖ ≤ S.bounds.LNrem * d := by
    rw [nlNrem0_eq, nlNrem0_eq]
    exact S.norm_nlNrem_body_sub_le hlam hx hy hux.1 huy.1 hux.1 huy.1 hux.2.2.1 huy.2.2.1
      hdu.1 hdu.1 hdu.2.2.1
  have hQuad : ‖nlQuadRem0 S x - nlQuadRem0 S y‖ ≤ S.bounds.LQuad * d := by
    rw [nlQuadRem0_eq, nlQuadRem0_eq]
    exact S.norm_nlQuad_body_sub_le hlam hx hx.2.2.1 hy.2.2.1
      (by simpa only [WeightedCoupledState.sub_fluxP0] using (x - y).norm_fluxP0_le)
      (by simpa only [WeightedCoupledState.sub_fluxP0] using (x - y).norm_fluxP0_le)
  have hM : ‖nlMtilde0 S x - nlMtilde0 S y‖ ≤ S.bounds.LM * d := by
    calc ‖nlMtilde0 S x - nlMtilde0 S y‖
        ≤ S.lam * (S.bounds.LM * d) := by
          have := S.norm_nlMtilde0_sub_le hlam hx hy; linarith
      _ ≤ 1 * (S.bounds.LM * d) :=
          mul_le_mul_of_nonneg_right hlam1 (mul_nonneg S.bounds.hLM_pos.le (norm_nonneg _))
      _ = S.bounds.LM * d := one_mul _
  rw [nlRKdVScaled0_eq, nlRKdVScaled0_eq]
  have hsp :
      (-((3 / 2 * S.K1Val : ℝ) : ℂ) •
          wfMul (wfEmbed (by omega : 2 ≤ 4) x.amp0) (wfEmbed (by omega : 2 ≤ 4) x.amp0) -
        wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem0 S x)) -
        (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x) +
        wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x))) -
      (-((3 / 2 * S.K1Val : ℝ) : ℂ) •
          wfMul (wfEmbed (by omega : 2 ≤ 4) y.amp0) (wfEmbed (by omega : 2 ≤ 4) y.amp0) -
        wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem0 S y)) -
        (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S y) +
        wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S y))) =
      -((3 / 2 * S.K1Val : ℝ) : ℂ) •
          (wfMul (wfEmbed (by omega : 2 ≤ 4) x.amp0) (wfEmbed (by omega : 2 ≤ 4) x.amp0) -
            wfMul (wfEmbed (by omega : 2 ≤ 4) y.amp0) (wfEmbed (by omega : 2 ≤ 4) y.amp0)) -
        wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem0 S x - nlNrem0 S y)) -
        (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x - nlQuadRem0 S y) +
        wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x - nlMtilde0 S y)) := by
    simp only [map_sub, smul_sub]; abel
  rw [hsp]
  have ht1 : ‖-((3 / 2 * S.K1Val : ℝ) : ℂ) •
      (wfMul (wfEmbed (by omega : 2 ≤ 4) x.amp0) (wfEmbed (by omega : 2 ≤ 4) x.amp0) -
        wfMul (wfEmbed (by omega : 2 ≤ 4) y.amp0) (wfEmbed (by omega : 2 ≤ 4) y.amp0))‖ ≤
      3 * S.K₁ * d := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) S.hK1Val_pos)]
    have hd2 : ‖wfEmbed (by omega : 2 ≤ 4) x.amp0 - wfEmbed (by omega : 2 ≤ 4) y.amp0‖ ≤ d := by
      rw [← map_sub]
      exact (norm_wfEmbed_le _ _).trans
        (by simpa only [WeightedCoupledState.sub_amp0] using (x - y).norm_amp0_le)
    have hmul := norm_wfMul_pair_sub_le ((norm_wfEmbed_le _ _).trans (hx.1.trans hRb))
      ((norm_wfEmbed_le _ _).trans (hy.1.trans hRb)) hd2 hd2
    calc (3 / 2 * S.K1Val) * ‖wfMul _ _ - wfMul _ _‖
        ≤ (3 / 2 * S.K₁) * (2 * 1 * d) :=
          mul_le_mul (by linarith [S.hK1Val_hi]) hmul (norm_nonneg _)
            (by have : 0 < S.K₁ := S.hk₁.trans_le S.hK₁; positivity)
      _ = 3 * S.K₁ * d := by ring
  have ht2 : ‖wfEmbed (by omega : 2 ≤ 3)
      (wfMapCLM S.intPhiDerivCLM (nlNrem0 S x - nlNrem0 S y))‖ ≤ S.Cφ * S.bounds.LNrem * d := by
    calc ‖_‖ ≤ S.Cφ * (S.bounds.LNrem * d) :=
          (norm_wfEmbed_le _ _).trans <| (norm_wfMapCLM_le _ _).trans <|
            mul_le_mul S.norm_intPhiDerivCLM_le hNrem (norm_nonneg _) S.hCφ_pos.le
      _ = S.Cφ * S.bounds.LNrem * d := by ring
  have ht3 : ‖(3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x - nlQuadRem0 S y)‖ ≤
      (3 / 2) * S.bounds.LQuad * d := by
    rw [norm_smul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
    calc (3 / 2) * ‖wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x - nlQuadRem0 S y)‖
        ≤ (3 / 2) * (S.bounds.LQuad * d) :=
          mul_le_mul_of_nonneg_left ((norm_wfEmbed_le _ _).trans hQuad) (by norm_num)
      _ = (3 / 2) * S.bounds.LQuad * d := by ring
  have ht4 : ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x - nlMtilde0 S y))‖ ≤
      10 * S.Cφ * S.bounds.LM * d := by
    have hphi : ‖wfMapCLM S.intPhiCLM (nlMtilde0 S x - nlMtilde0 S y)‖ ≤
        S.Cφ * S.bounds.LM * d := by
      calc ‖_‖ ≤ S.Cφ * (S.bounds.LM * d) :=
            (norm_wfMapCLM_le _ _).trans
              (mul_le_mul S.norm_intPhiCLM_le hM (norm_nonneg _) S.hCφ_pos.le)
        _ = S.Cφ * S.bounds.LM * d := by ring
    calc ‖_‖ ≤ (2 * Real.pi) * (S.Cφ * S.bounds.LM * d) :=
          (norm_wfMulFreq_le _).trans (mul_le_mul_of_nonneg_left hphi (by positivity))
      _ ≤ 10 * S.Cφ * S.bounds.LM * d := by
          have hnn : 0 ≤ S.Cφ * S.bounds.LM * d := by
            have hc := S.hCφ_pos; have hm := S.bounds.hLM_pos; positivity
          nlinarith [Real.pi_lt_d2]
  calc ‖_‖ ≤ ‖-((3 / 2 * S.K1Val : ℝ) : ℂ) • _‖ +
        ‖wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem0 S x - nlNrem0 S y))‖ +
        ‖(3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x - nlQuadRem0 S y)‖ +
        ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x - nlMtilde0 S y))‖ :=
      (norm_add_le _ _).trans <| add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl
    _ ≤ S.bounds.LR * d := by
      rw [GwBounds.LR_def]
      simp only [S.bounds_Cφ, S.bounds_K₁]
      linarith

private lemma norm_nlRKdVScaled32_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖nlRKdVScaled32 S x - nlRKdVScaled32 S y‖ ≤ S.bounds.LR * ‖x - y‖ := by
  set d := ‖x - y‖
  have hux := S.norm_u_le hlam hx; have huy := S.norm_u_le hlam hy
  have hdu := S.norm_u_sub_le hlam x y
  have hRb := S.Cb_mul_lam_le_one hlam
  have hlam1 := S.lam_le_one_of_le_lamFp hlam
  have hNrem : ‖nlNrem32 S x - nlNrem32 S y‖ ≤ S.bounds.LNrem * d := by
    rw [nlNrem32_eq, nlNrem32_eq]
    exact S.norm_nlNrem_body_sub_le hlam hx hy hux.1 huy.1 hux.2.1 huy.2.1 hux.2.2.2 huy.2.2.2
      hdu.1 hdu.2.1 hdu.2.2.2
  have hQuad : ‖nlQuadRem32 S x - nlQuadRem32 S y‖ ≤ S.bounds.LQuad * d := by
    rw [nlQuadRem32_eq, nlQuadRem32_eq]
    exact S.norm_nlQuad_body_sub_le hlam hx hx.2.2.1 hy.2.2.2.1
      (by simpa only [WeightedCoupledState.sub_fluxP0] using (x - y).norm_fluxP0_le)
      (by simpa only [WeightedCoupledState.sub_fluxPW] using (x - y).norm_fluxPW_le)
  have hM : ‖nlMtilde32 S x - nlMtilde32 S y‖ ≤ S.bounds.LM * d := by
    calc ‖nlMtilde32 S x - nlMtilde32 S y‖
        ≤ S.lam * (S.bounds.LM * d) := by
          have := S.norm_nlMtilde32_sub_le hlam hx hy; linarith
      _ ≤ 1 * (S.bounds.LM * d) :=
          mul_le_mul_of_nonneg_right hlam1 (mul_nonneg S.bounds.hLM_pos.le (norm_nonneg _))
      _ = S.bounds.LM * d := one_mul _
  rw [nlRKdVScaled32_eq, nlRKdVScaled32_eq]
  have hsp :
      (-((3 / 2 * S.K1Val : ℝ) : ℂ) •
          wfMul (wfEmbed (by omega : 2 ≤ 4) x.ampW) (wfEmbed (by omega : 2 ≤ 4) x.ampW) -
        wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem32 S x)) -
        (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x) +
        (wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x)) -
          (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiCLM (nlMtilde32 S x)))) -
      (-((3 / 2 * S.K1Val : ℝ) : ℂ) •
          wfMul (wfEmbed (by omega : 2 ≤ 4) y.ampW) (wfEmbed (by omega : 2 ≤ 4) y.ampW) -
        wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem32 S y)) -
        (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S y) +
        (wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S y)) -
          (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiCLM (nlMtilde32 S y)))) =
      -((3 / 2 * S.K1Val : ℝ) : ℂ) •
          (wfMul (wfEmbed (by omega : 2 ≤ 4) x.ampW) (wfEmbed (by omega : 2 ≤ 4) x.ampW) -
            wfMul (wfEmbed (by omega : 2 ≤ 4) y.ampW) (wfEmbed (by omega : 2 ≤ 4) y.ampW)) -
        wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem32 S x - nlNrem32 S y)) -
        (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x - nlQuadRem32 S y) +
        (wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y)) -
          (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3)
            (wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y))) := by
    simp only [map_sub, smul_sub]; abel
  rw [hsp]
  have ht1 : ‖-((3 / 2 * S.K1Val : ℝ) : ℂ) •
      (wfMul (wfEmbed (by omega : 2 ≤ 4) x.ampW) (wfEmbed (by omega : 2 ≤ 4) x.ampW) -
        wfMul (wfEmbed (by omega : 2 ≤ 4) y.ampW) (wfEmbed (by omega : 2 ≤ 4) y.ampW))‖ ≤
      3 * S.K₁ * d := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) S.hK1Val_pos)]
    have hd2 : ‖wfEmbed (by omega : 2 ≤ 4) x.ampW - wfEmbed (by omega : 2 ≤ 4) y.ampW‖ ≤ d := by
      rw [← map_sub]
      exact (norm_wfEmbed_le _ _).trans
        (by simpa only [WeightedCoupledState.sub_ampW] using (x - y).norm_ampW_le)
    have hmul := norm_wfMul_pair_sub_le ((norm_wfEmbed_le _ _).trans (hx.2.1.trans hRb))
      ((norm_wfEmbed_le _ _).trans (hy.2.1.trans hRb)) hd2 hd2
    calc (3 / 2 * S.K1Val) * ‖wfMul _ _ - wfMul _ _‖
        ≤ (3 / 2 * S.K₁) * (2 * 1 * d) :=
          mul_le_mul (by linarith [S.hK1Val_hi]) hmul (norm_nonneg _)
            (by have : 0 < S.K₁ := S.hk₁.trans_le S.hK₁; positivity)
      _ = 3 * S.K₁ * d := by ring
  have ht2 : ‖wfEmbed (by omega : 2 ≤ 3)
      (wfMapCLM S.intPhiDerivCLM (nlNrem32 S x - nlNrem32 S y))‖ ≤ S.Cφ * S.bounds.LNrem * d := by
    calc ‖_‖ ≤ S.Cφ * (S.bounds.LNrem * d) :=
          (norm_wfEmbed_le _ _).trans <| (norm_wfMapCLM_le _ _).trans <|
            mul_le_mul S.norm_intPhiDerivCLM_le hNrem (norm_nonneg _) S.hCφ_pos.le
      _ = S.Cφ * S.bounds.LNrem * d := by ring
  have ht3 : ‖(3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x - nlQuadRem32 S y)‖ ≤
      (3 / 2) * S.bounds.LQuad * d := by
    rw [norm_smul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
    calc (3 / 2) * ‖wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x - nlQuadRem32 S y)‖
        ≤ (3 / 2) * (S.bounds.LQuad * d) :=
          mul_le_mul_of_nonneg_left ((norm_wfEmbed_le _ _).trans hQuad) (by norm_num)
      _ = (3 / 2) * S.bounds.LQuad * d := by ring
  have hphi : ‖wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y)‖ ≤
      S.Cφ * S.bounds.LM * d := by
    calc ‖_‖ ≤ S.Cφ * (S.bounds.LM * d) :=
          (norm_wfMapCLM_le _ _).trans
            (mul_le_mul S.norm_intPhiCLM_le hM (norm_nonneg _) S.hCφ_pos.le)
      _ = S.Cφ * S.bounds.LM * d := by ring
  have ht4 : ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y)) -
      (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3)
        (wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y))‖ ≤
      10 * S.Cφ * S.bounds.LM * d := by
    calc ‖_‖ ≤ ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y))‖ +
          ‖(3 / 2 : ℂ)‖ * ‖wfEmbed (by omega : 2 ≤ 3)
            (wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y))‖ := by
          rw [← norm_smul]; exact norm_sub_le _ _
      _ ≤ (2 * Real.pi) * (S.Cφ * S.bounds.LM * d) + (3 / 2) * (S.Cφ * S.bounds.LM * d) :=
          add_le_add ((norm_wfMulFreq_le _).trans (mul_le_mul_of_nonneg_left hphi (by positivity)))
            (by rw [show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
                exact mul_le_mul_of_nonneg_left ((norm_wfEmbed_le _ _).trans hphi) (by norm_num))
      _ ≤ 10 * S.Cφ * S.bounds.LM * d := by
          have hnn : 0 ≤ S.Cφ * S.bounds.LM * d := by
            have hc := S.hCφ_pos; have hm := S.bounds.hLM_pos; positivity
          nlinarith [Real.pi_lt_d2]
  calc ‖_‖ ≤ ‖-((3 / 2 * S.K1Val : ℝ) : ℂ) • _‖ +
        ‖wfEmbed (by omega : 2 ≤ 3)
          (wfMapCLM S.intPhiDerivCLM (nlNrem32 S x - nlNrem32 S y))‖ +
        ‖(3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x - nlQuadRem32 S y)‖ +
        ‖wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y)) -
          (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3)
            (wfMapCLM S.intPhiCLM (nlMtilde32 S x - nlMtilde32 S y))‖ :=
      (norm_add_le _ _).trans <| add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl
    _ ≤ S.bounds.LR * d := by
      rw [GwBounds.LR_def]
      simp only [S.bounds_Cφ, S.bounds_K₁]
      linarith

/-! ### Coupled Contraction Operator and Banach Fixed-Point Theorem -/

private lemma heven_M1_nlRKdVScaled0 (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    wfReflect (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x) =
      ((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x := by
  have hsm : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1 :=
    (S.denom_small_of_mem hlam hx).trans_lt (by norm_num)
  rw [map_smul, wfReflect_nlRKdVScaled0 S hx.2.2.2.2.2.2 hsm]

private lemma hcons_M1_nlRKdVScaled {x : SolitaryState} (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S x) X =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) *
        wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x) X := by
  rw [wfInv_smul, wfInv_smul, nlRKdVScaled_weight_consistent S hx X, smul_eq_mul, smul_eq_mul]
  ring

private lemma mem_Icc_zero_three_halves : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) :=
  ⟨le_rfl, by norm_num⟩

private lemma mem_Icc_three_halves : (3 / 2 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) :=
  ⟨by norm_num, le_rfl⟩

private lemma three_halves_ne_one : (3 / 2 : ℝ) ≠ 1 := by norm_num

/-- Raw coupled KdV--strip iteration map sending
`x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv` to the updated state in `SolitaryState`. -/
noncomputable def gwStepFun (hlam : S.lam ≤ S.bounds.lamFp)
    (x : ↥(solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)) : SolitaryState :=
  let hev := S.heven_M1_nlRKdVScaled0 hlam x.2
  let hcons := S.hcons_M1_nlRKdVScaled x.2.2.2.2.2.2.2
  { amp0 := (S.lam : ℂ) • kdvGreenW0 hev hcons
    ampW := (S.lam : ℂ) • kdvGreenW34 hev hcons
    fluxP0 := S.fluxVp mem_Icc_zero_three_halves zero_ne_one (nlNOne0 S x.1) (nlMTwo0 S x.1)
    fluxPW :=
      S.fluxVp mem_Icc_three_halves three_halves_ne_one (nlNOne32 S x.1) (nlMTwo32 S x.1)
    fluxX0 := S.fluxLamVX mem_Icc_zero_three_halves zero_ne_one (nlNOne0 S x.1) (nlMTwo0 S x.1)
    fluxXW :=
      S.fluxLamVX mem_Icc_three_halves three_halves_ne_one (nlNOne32 S x.1) (nlMTwo32 S x.1) }

private lemma gwStepFun_mem (hlam : S.lam ≤ S.bounds.lamFp)
    (x : ↥(solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)) :
    S.gwStepFun hlam x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv := by
  set hev := S.heven_M1_nlRKdVScaled0 hlam x.2
  set hcons := S.hcons_M1_nlRKdVScaled x.2.2.2.2.2.2.2
  have hsym : IsSolitarySymm x.1 := x.2.2.2.2.2.2.2
  have hsm : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x.1‖ < 1 :=
    (S.denom_small_of_mem hlam x.2).trans_lt (by norm_num)
  have hM1inv : ‖((S.M1Val : ℝ) : ℂ)⁻¹‖ ≤ S.m₁⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.hM1Val_pos]
    exact inv_anti₀ S.hm₁ S.hM1Val_lo
  have hR0 : ‖((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x.1‖ ≤ S.m₁⁻¹ * S.bounds.MR := by
    rw [norm_smul]
    exact mul_le_mul hM1inv (S.norm_nlRKdVScaled0_le hlam x.2) (norm_nonneg _)
      (inv_nonneg.mpr S.hm₁.le)
  have hR32 : ‖((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S x.1‖ ≤ S.m₁⁻¹ * S.bounds.MR := by
    rw [norm_smul]
    exact mul_le_mul hM1inv (S.norm_nlRKdVScaled32_le hlam x.2) (norm_nonneg _)
      (inv_nonneg.mpr S.hm₁.le)
  have hkdv := norm_kdvGreenW_le hev hcons
  have hkdv_le : ‖kdvGreenW0 hev hcons‖ + ‖kdvGreenW34 hev hcons‖ ≤ S.bounds.Cb := by
    calc ‖kdvGreenW0 hev hcons‖ + ‖kdvGreenW34 hev hcons‖
        ≤ kdvGreenConst * (S.m₁⁻¹ * S.bounds.MR + S.m₁⁻¹ * S.bounds.MR) :=
          hkdv.trans (mul_le_mul_of_nonneg_left (add_le_add hR0 hR32) kdvGreenConst_pos.le)
      _ = 2 * kdvGreenConst * S.m₁⁻¹ * S.bounds.MR := by ring
      _ ≤ S.bounds.Cb := by rw [GwBounds.Cb_def]; exact le_max_right _ _
  have hlamN : ‖(S.lam : ℂ)‖ = S.lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.hlam_pos]
  have hb0 : ‖(S.lam : ℂ) • kdvGreenW0 hev hcons‖ ≤ S.bounds.Cb * S.lam := by
    rw [norm_smul, hlamN, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hkdv_le) S.hlam_pos.le
  have hb34 : ‖(S.lam : ℂ) • kdvGreenW34 hev hcons‖ ≤ S.bounds.Cb * S.lam := by
    rw [norm_smul, hlamN, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hkdv_le) S.hlam_pos.le
  have hRv_ge : S.Cflux * (S.bounds.MN + S.bounds.MM) ≤ S.bounds.Rv := by
    rw [GwBounds.Rv_def, S.bounds_Cflux]; exact le_max_right _ _
  have hfl0 : S.Cflux * (‖nlNOne0 S x.1‖ + ‖nlMTwo0 S x.1‖) ≤ S.bounds.Rv :=
    (mul_le_mul_of_nonneg_left (add_le_add (S.norm_nlNOne0_le hlam x.2)
      (S.norm_nlMTwo0_le hlam x.2)) S.hCflux_pos.le).trans hRv_ge
  have hfl32 : S.Cflux * (‖nlNOne32 S x.1‖ + ‖nlMTwo32 S x.1‖) ≤ S.bounds.Rv :=
    (mul_le_mul_of_nonneg_left (add_le_add (S.norm_nlNOne32_le hlam x.2)
      (S.norm_nlMTwo32_le hlam x.2)) S.hCflux_pos.le).trans hRv_ge
  have hM1conj : starRingEnd ℂ (((S.M1Val : ℝ) : ℂ)⁻¹) = ((S.M1Val : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hR0_conj : wfConjReflect complexConjSLM norm_complexConjSLM
      (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x.1) =
      ((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x.1 := by
    rw [wfConjReflect_smul, hM1conj, wfConjReflect_nlRKdVScaled0 S hsym hsm]
  have hR32_conj : wfConjReflect complexConjSLM norm_complexConjSLM
      (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S x.1) =
      ((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S x.1 := by
    rw [wfConjReflect_smul, hM1conj, wfConjReflect_nlRKdVScaled32 S hsym hsm]
  have hwc :=
    S.res_weight_consistent (nlN1_weight_consistent S hsym) (nlM2_weight_consistent S hsym)
  dsimp only [gwStepFun]
  refine ⟨hb0, hb34,
    (S.norm_fluxVp_le _ _ _ _).trans hfl0, (S.norm_fluxVp_le _ _ _ _).trans hfl32,
    (S.norm_fluxLamVX_le _ _ _ _).trans hfl0, (S.norm_fluxLamVX_le _ _ _ _).trans hfl32,
    { conj_amp0 := ?_
      conj_ampW := ?_
      conj_fluxP0 := ?_
      conj_fluxPW := ?_
      conj_fluxX0 := ?_
      conj_fluxXW := ?_
      even_amp0 := ?_
      even_fluxP0 := ?_
      odd_fluxX0 := ?_
      weight_amp := ?_
      weight_fluxP := ?_
      weight_fluxX := ?_ }⟩
  · rw [wfConjReflect_smul, Complex.conj_ofReal, wfConjReflect_kdvGreenW0 hev hcons hR0_conj]
  · rw [wfConjReflect_smul, Complex.conj_ofReal,
      wfConjReflect_kdvGreenW34 hev hcons hR0_conj hR32_conj]
  · exact S.wfConjReflect_fluxVp _ _ (wfConjReflect_nlNOne0 S hsym hsm)
      (wfConjReflect_nlMTwo0 S hsym hsm)
  · exact S.wfConjReflect_fluxVp _ _ (wfConjReflect_nlNOne32 S hsym hsm)
      (wfConjReflect_nlMTwo32 S hsym hsm)
  · exact S.wfConjReflect_fluxLamVX _ _ (wfConjReflect_nlNOne0 S hsym hsm)
      (wfConjReflect_nlMTwo0 S hsym hsm)
  · exact S.wfConjReflect_fluxLamVX _ _ (wfConjReflect_nlNOne32 S hsym hsm)
      (wfConjReflect_nlMTwo32 S hsym hsm)
  · rw [map_smul, wfReflect_kdvGreenW0 hev hcons]
  · exact S.wfReflect_fluxVp_zero (wfReflect_nlNOne0 S hsym hsm) (wfReflect_nlMTwo0 S hsym hsm)
  · exact S.wfReflect_fluxLamVX_zero (wfReflect_nlNOne0 S hsym hsm) (wfReflect_nlMTwo0 S hsym hsm)
  · intro X
    rw [wfInv_smul, wfInv_smul, wfInv_kdvGreenW34 hev hcons X, wfInv_kdvGreenW0 hev hcons X,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  · exact hwc.2.2.1
  · exact hwc.2.2.2

/-- Self-map on the closed invariant symmetry ball
`solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv`. -/
noncomputable def gwStep (hlam : S.lam ≤ S.bounds.lamFp) :
    ↥(solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) →
      ↥(solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :=
  fun x ↦ ⟨S.gwStepFun hlam x, S.gwStepFun_mem hlam x⟩

@[simp]
lemma gwStep_coe (hlam : S.lam ≤ S.bounds.lamFp)
    (x : ↥(solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)) :
    (S.gwStep hlam x : SolitaryState) = S.gwStepFun hlam x := by rfl

/-- The coupled KdV--strip self-map is a `(1 / 2)`-contraction whenever `S.lam ≤ S.bounds.lamFp`.
-/
theorem contractingWith_gwStep (hlam : S.lam ≤ S.bounds.lamFp) :
    ContractingWith (1 / 2 : ℝ≥0) (S.gwStep hlam) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  change ‖S.gwStepFun hlam x - S.gwStepFun hlam y‖ ≤ (1 / 2 : ℝ) * ‖x.1 - y.1‖
  have h12 : S.lam * S.bounds.Ltot ≤ 1 / 2 := S.lam_mul_Ltot_le_half hlam
  suffices hcomp : ‖S.gwStepFun hlam x - S.gwStepFun hlam y‖ ≤
      S.lam * S.bounds.Ltot * ‖x.1 - y.1‖ by
    exact hcomp.trans (mul_le_mul_of_nonneg_right h12 (norm_nonneg _))
  set d := ‖x.1 - y.1‖
  set hevx := S.heven_M1_nlRKdVScaled0 hlam x.2
  set hconsx := S.hcons_M1_nlRKdVScaled x.2.2.2.2.2.2.2
  set hevy := S.heven_M1_nlRKdVScaled0 hlam y.2
  set hconsy := S.hcons_M1_nlRKdVScaled y.2.2.2.2.2.2.2
  have hM1inv : ‖((S.M1Val : ℝ) : ℂ)⁻¹‖ ≤ S.m₁⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.hM1Val_pos]
    exact inv_anti₀ S.hm₁ S.hM1Val_lo
  have hR0d : ‖((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x.1 -
      ((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S y.1‖ ≤ S.m₁⁻¹ * (S.bounds.LR * d) := by
    rw [← smul_sub, norm_smul]
    exact mul_le_mul hM1inv (S.norm_nlRKdVScaled0_sub_le hlam x.2 y.2) (norm_nonneg _)
      (inv_nonneg.mpr S.hm₁.le)
  have hR32d : ‖((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S x.1 -
      ((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S y.1‖ ≤ S.m₁⁻¹ * (S.bounds.LR * d) := by
    rw [← smul_sub, norm_smul]
    exact mul_le_mul hM1inv (S.norm_nlRKdVScaled32_sub_le hlam x.2 y.2) (norm_nonneg _)
      (inv_nonneg.mpr S.hm₁.le)
  have hkdv_sub := norm_kdvGreenW_sub_le hevx hconsx hevy hconsy
  have hkdv_le : ‖kdvGreenW0 hevx hconsx - kdvGreenW0 hevy hconsy‖ +
      ‖kdvGreenW34 hevx hconsx - kdvGreenW34 hevy hconsy‖ ≤ S.bounds.Ltot * d := by
    calc ‖kdvGreenW0 hevx hconsx - kdvGreenW0 hevy hconsy‖ +
          ‖kdvGreenW34 hevx hconsx - kdvGreenW34 hevy hconsy‖
        ≤ kdvGreenConst * (S.m₁⁻¹ * (S.bounds.LR * d) + S.m₁⁻¹ * (S.bounds.LR * d)) :=
          hkdv_sub.trans (mul_le_mul_of_nonneg_left (add_le_add hR0d hR32d) kdvGreenConst_pos.le)
      _ = (2 * kdvGreenConst * S.m₁⁻¹ * S.bounds.LR) * d := by ring
      _ ≤ S.bounds.Ltot * d := by
        rw [GwBounds.Ltot_def]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hlamN : ‖(S.lam : ℂ)‖ = S.lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.hlam_pos]
  have hb0 : ‖(S.lam : ℂ) • kdvGreenW0 hevx hconsx - (S.lam : ℂ) • kdvGreenW0 hevy hconsy‖ ≤
      S.lam * S.bounds.Ltot * d := by
    rw [← smul_sub, norm_smul, hlamN, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hkdv_le) S.hlam_pos.le
  have hb34 : ‖(S.lam : ℂ) • kdvGreenW34 hevx hconsx - (S.lam : ℂ) • kdvGreenW34 hevy hconsy‖ ≤
      S.lam * S.bounds.Ltot * d := by
    rw [← smul_sub, norm_smul, hlamN, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hkdv_le) S.hlam_pos.le
  have hfl0 : S.Cflux * (‖nlNOne0 S x.1 - nlNOne0 S y.1‖ + ‖nlMTwo0 S x.1 - nlMTwo0 S y.1‖) ≤
      S.lam * S.bounds.Ltot * d := by
    calc S.Cflux * (‖nlNOne0 S x.1 - nlNOne0 S y.1‖ + ‖nlMTwo0 S x.1 - nlMTwo0 S y.1‖)
        ≤ S.Cflux * (S.lam * S.bounds.LN * d + S.lam * S.bounds.LM * d) :=
          mul_le_mul_of_nonneg_left (add_le_add (S.norm_nlNOne0_sub_le hlam x.2 y.2)
            (S.norm_nlMTwo0_sub_le hlam x.2 y.2)) S.hCflux_pos.le
      _ = S.lam * (S.Cflux * (S.bounds.LN + S.bounds.LM)) * d := by ring
      _ ≤ S.lam * S.bounds.Ltot * d := by
          rw [GwBounds.Ltot_def, S.bounds_Cflux]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) S.hlam_pos.le) (norm_nonneg _)
  have hfl32 :
      S.Cflux * (‖nlNOne32 S x.1 - nlNOne32 S y.1‖ + ‖nlMTwo32 S x.1 - nlMTwo32 S y.1‖) ≤
      S.lam * S.bounds.Ltot * d := by
    calc S.Cflux * (‖nlNOne32 S x.1 - nlNOne32 S y.1‖ + ‖nlMTwo32 S x.1 - nlMTwo32 S y.1‖)
        ≤ S.Cflux * (S.lam * S.bounds.LN * d + S.lam * S.bounds.LM * d) :=
          mul_le_mul_of_nonneg_left (add_le_add (S.norm_nlNOne32_sub_le hlam x.2 y.2)
            (S.norm_nlMTwo32_sub_le hlam x.2 y.2)) S.hCflux_pos.le
      _ = S.lam * (S.Cflux * (S.bounds.LN + S.bounds.LM)) * d := by ring
      _ ≤ S.lam * S.bounds.Ltot * d := by
          rw [GwBounds.Ltot_def, S.bounds_Cflux]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) S.hlam_pos.le) (norm_nonneg _)
  dsimp only [gwStepFun]
  refine max_le (max_le hb0 hb34) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · change ‖S.fluxVp _ _ _ _ - S.fluxVp _ _ _ _‖ ≤ _
    rw [S.fluxVp_sub]; exact (S.norm_fluxVp_le _ _ _ _).trans hfl0
  · change ‖S.fluxVp _ _ _ _ - S.fluxVp _ _ _ _‖ ≤ _
    rw [S.fluxVp_sub]; exact (S.norm_fluxVp_le _ _ _ _).trans hfl32
  · change ‖S.fluxLamVX _ _ _ _ - S.fluxLamVX _ _ _ _‖ ≤ _
    rw [S.fluxLamVX_sub]; exact (S.norm_fluxLamVX_le _ _ _ _).trans hfl0
  · change ‖S.fluxLamVX _ _ _ _ - S.fluxLamVX _ _ _ _‖ ≤ _
    rw [S.fluxLamVX_sub]; exact (S.norm_fluxLamVX_le _ _ _ _).trans hfl32

end StripBackground

/-- Bundled Banach fixed point of the coupled KdV--strip operator on `S : StripBackground`. -/
structure GwFixedPoint (S : StripBackground) where
  /-- Fixed-point state `(b₀, b₃₄, V_p₀, V_p₃₂, λ V_X₀, λ V_X₃₂)` in `SolitaryState`. -/
  x : SolitaryState
  hx_mem : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv
  hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ ≤ 1 / 2
  hevenR : wfReflect (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x) =
    ((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x
  hconsR : ∀ X : ℝ, wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled32 S x) X =
    ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) *
      wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S x) X
  hb0_eq : x.amp0 = (S.lam : ℂ) • kdvGreenW0 hevenR hconsR
  hb34_eq : x.ampW = (S.lam : ℂ) • kdvGreenW34 hevenR hconsR
  hVp0_eq : x.fluxP0 =
    S.fluxVp ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S x) (nlMTwo0 S x)
  hVp32_eq : x.fluxPW =
    S.fluxVp ⟨by norm_num, le_rfl⟩ (by norm_num) (nlNOne32 S x) (nlMTwo32 S x)
  hVX0_eq : x.fluxX0 =
    S.fluxLamVX ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S x) (nlMTwo0 S x)
  hVX32_eq : x.fluxXW =
    S.fluxLamVX ⟨by norm_num, le_rfl⟩ (by norm_num) (nlNOne32 S x) (nlMTwo32 S x)

namespace StripBackground

/-- **Main Banach Fixed-Point Theorem**: for any near-critical background `S` with
`S.lam ≤ S.bounds.lamFp`, the coupled KdV--strip operator admits a fixed point in the invariant
symmetry ball `solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv`. -/
theorem exists_gwFixedPoint (S : StripBackground) (hlam : S.lam ≤ S.bounds.lamFp) :
    Nonempty (GwFixedPoint S) := by
  have h0 : (0 : SolitaryState) ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv :=
    zero_mem_solitaryBall (mul_nonneg S.bounds.hCb_pos.le S.hlam_pos.le) S.bounds.hRv_pos.le
  obtain ⟨y, hfix, _, _⟩ :=
    @ContractingWith.exists_fixedPoint
      ↥(solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) _
      (1 / 2 : ℝ≥0) (S.gwStep hlam)
      ((isClosed_solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv).completeSpace_coe)
      (S.contractingWith_gwStep hlam)
      ⟨0, h0⟩ (edist_ne_top _ _)
  have hy_eq : S.gwStepFun hlam y = y.1 := congrArg Subtype.val hfix
  have hb0 := (congrArg (fun z : SolitaryState ↦ z.amp0) hy_eq).symm
  have hb34 := (congrArg (fun z : SolitaryState ↦ z.ampW) hy_eq).symm
  have hVp0 := (congrArg (fun z : SolitaryState ↦ z.fluxP0) hy_eq).symm
  have hVp32 := (congrArg (fun z : SolitaryState ↦ z.fluxPW) hy_eq).symm
  have hVX0 := (congrArg (fun z : SolitaryState ↦ z.fluxX0) hy_eq).symm
  have hVX32 := (congrArg (fun z : SolitaryState ↦ z.fluxXW) hy_eq).symm
  exact ⟨{
    x := y.1
    hx_mem := y.2
    hsmall := S.denom_small_of_mem hlam y.2
    hevenR := S.heven_M1_nlRKdVScaled0 hlam y.2
    hconsR := S.hcons_M1_nlRKdVScaled y.2.2.2.2.2.2.2
    hb0_eq := hb0
    hb34_eq := hb34
    hVp0_eq := hVp0
    hVp32_eq := hVp32
    hVX0_eq := hVX0
    hVX32_eq := hVX32 }⟩

end StripBackground

end WaterWave
