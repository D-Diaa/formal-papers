/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot
public import TauCeti.Analysis.Bochner.Operations

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kazhdan Property `(T)` and First-Cohomology Vanishing for `SL(N, ℝ)` and `SL(N, ℂ)`

This module establishes (under standard Lean axioms) the explicit five-element quantitative
Kazhdan spectral gap, Banach property `(T)` on real Hilbert spaces, and continuous
first-cohomology vanishing for `Matrix.SpecialLinearGroup (Fin N) 𝕜` uniformly over `[RCLike 𝕜]`
(`𝕜 = ℝ` and `𝕜 = ℂ`), building on `MautnerBlockRoot` and `TauCeti.bochnerMeasure`.

## Main declarations

- `kazhdan_set_gap`: explicit five-element Kazhdan spectral gap `‖v‖ ≤ 60 * M` (`3 ≤ N`) via
  `TauCeti.bochnerMeasure` and a three-cone slope partition on `EuclideanSpace ℝ (Fin 2)`.
- `banach_prop_sl`: `BanachPropertyT.HasBanachPropertyT (SL(N, 𝕜)) W` on real Hilbert spaces
  (`3 ≤ N`).
- `first_vanish_sl`: full `firstVanish` component of `HasFactorVanish (SL(N, 𝕜))` (`5 ≤ N`),
  combining `kazhdan_set_gap` with the de Laat–Mimura–de la Salle shift theorem.
- `ground_kazhdan_gap`: concrete `[Nontrivial]` witness on `SL(3, ℝ)` and `SL(3, ℂ)`.
-/

public noncomputable section

open ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixGroups

namespace PaperLib.Algebra.KTheory.GarlandSiegel.KazhdanFactorGap

open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology
open PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot

/-! ### 3. Bochner Spectral Measure and Five-Element Quantitative Kazhdan Gap -/

private def planeCoeff {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) (v : W)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) v) v : ℂ)

private theorem continuous_planeCoeff {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous) (v : W) :
    Continuous (planeCoeff hN ρ v) :=
  Complex.continuous_ofReal.comp
    (((hsc.continuous_apply v).comp (continuous_transVec hN)).inner continuous_const)

private theorem pd_planeCoeff {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (v : W) :
    TauCeti.IsPositiveDefiniteSub (planeCoeff hN ρ v) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c a
  let u : Fin n → W := fun i ↦ ρ (transVec (𝕜 := 𝕜) hN (-a i)) v
  have hinner : ∀ i j : Fin n,
      inner ℝ (ρ (transVec (𝕜 := 𝕜) hN (a i - a j)) v) v = inner ℝ (u j) (u i) := fun i j ↦ by
    have hmul : transVec (𝕜 := 𝕜) hN (a i - a j) =
        (transVec (𝕜 := 𝕜) hN (-a i))⁻¹ * transVec (𝕜 := 𝕜) hN (-a j) := by
      rw [← transVec_neg, neg_neg, ← transVec_add, sub_eq_add_neg]
    rw [hmul, rep_mul_apply, hunit.inner_map_left]
    simp [u]
  let S : ℂ := ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * planeCoeff hN ρ v (a i - a j)
  have hS_re : S.re =
      ‖∑ i : Fin n, (c i).re • u i‖ ^ 2 + ‖∑ i : Fin n, (c i).im • u i‖ ^ 2 := by
    have hre_term : ∀ i j : Fin n,
        (c i * conj (c j) * planeCoeff hN ρ v (a i - a j)).re =
          ((c i).re * (c j).re + (c i).im * (c j).im) * inner ℝ (u j) (u i) := fun i j ↦ by
      dsimp only [planeCoeff]
      rw [hinner i j]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hnorm_sum : ∀ f : Fin n → ℝ,
        ‖∑ i : Fin n, f i • u i‖ ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, f i * f j * inner ℝ (u j) (u i) := fun f ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, real_inner_comm]
      simp only [conj_trivial]
      ring
    rw [hnorm_sum (fun i ↦ (c i).re), hnorm_sum (fun i ↦ (c i).im)]
    simp only [S, Complex.re_sum, hre_term]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hS_im : S.im = 0 := by
    have him_term : ∀ i j : Fin n,
        (c i * conj (c j) * planeCoeff hN ρ v (a i - a j)).im =
          ((c i).im * (c j).re - (c i).re * (c j).im) * inner ℝ (u j) (u i) := fun i j ↦ by
      dsimp only [planeCoeff]
      rw [hinner i j]
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    simp only [S, Complex.im_sum, him_term]
    have hswap : ∑ i : Fin n, ∑ j : Fin n,
        ((c i).im * (c j).re - (c i).re * (c j).im) * inner ℝ (u j) (u i) =
        -(∑ i : Fin n, ∑ j : Fin n,
          ((c i).im * (c j).re - (c i).re * (c j).im) * inner ℝ (u j) (u i)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (u i) (u j)]
      ring
    linarith
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · rw [Complex.zero_re, hS_re]
    positivity
  · rw [Complex.zero_im, hS_im]

private theorem planeCoeff_conj_blockSL {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : W)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planeCoeff hN ρ (ρ (blockSL (𝕜 := 𝕜) hN g) v) x =
      planeCoeff hN ρ v (matAct g⁻¹.1 x) := by
  dsimp only [planeCoeff]
  congr 1
  rw [real_inner_comm, hunit.inner_map_left, real_inner_comm,
    ← rep_mul_apply, ← rep_mul_apply, block_conj_trans]

private theorem box_shift_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : ℝ → ℝ → W) (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    {C : ℝ} (hg_le : ∀ s t : ℝ, ‖g s t‖ ≤ C) (a b R : ℝ) (hR : 0 < R) :
    ‖(∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g (s + a) (t + b)) -
      (∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g s t)‖ ≤ R * (2 * (|a| + |b|) * C) := by
  have h1d_diff : ∀ (f : ℝ → W), Continuous f → (∀ u : ℝ, ‖f u‖ ≤ C) → ∀ δ : ℝ,
      ‖(∫ u in (0 : ℝ)..R, f (u + δ)) - ∫ u in (0 : ℝ)..R, f u‖ ≤ 2 * |δ| * C :=
    fun f hf_cont hf_le δ ↦ by
      rw [intervalIntegral.integral_comp_add_right (f := f) (d := δ)]
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := 0) (b := δ) (c := R + δ)
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := 0) (b := R) (c := R + δ)
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
      have hdiff : (∫ u in (0 + δ)..(R + δ), f u) - ∫ u in (0 : ℝ)..R, f u =
          (∫ u in R..(R + δ), f u) - ∫ u in (0 : ℝ)..δ, f u := by
        rw [zero_add]
        have heq : (∫ u in (0 : ℝ)..δ, f u) + ∫ u in δ..(R + δ), f u =
            (∫ u in (0 : ℝ)..R, f u) + ∫ u in R..(R + δ), f u := h1.trans h2.symm
        calc (∫ u in δ..(R + δ), f u) - ∫ u in (0 : ℝ)..R, f u
            = ((∫ u in (0 : ℝ)..δ, f u) + ∫ u in δ..(R + δ), f u) -
                (∫ u in (0 : ℝ)..δ, f u) - ∫ u in (0 : ℝ)..R, f u := by abel
          _ = ((∫ u in (0 : ℝ)..R, f u) + ∫ u in R..(R + δ), f u) -
                (∫ u in (0 : ℝ)..δ, f u) - ∫ u in (0 : ℝ)..R, f u := by rw [heq]
          _ = (∫ u in R..(R + δ), f u) - ∫ u in (0 : ℝ)..δ, f u := by abel
      rw [hdiff]
      have hA : ‖∫ u in R..(R + δ), f u‖ ≤ C * |δ| := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := R) (b := R + δ)
          (f := f) (C := C) (fun u _ ↦ hf_le u)
        simpa [add_sub_cancel_left] using this
      have hB : ‖∫ u in (0 : ℝ)..δ, f u‖ ≤ C * |δ| := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ)
          (f := f) (C := C) (fun u _ ↦ hf_le u)
        simpa using this
      calc ‖(∫ u in R..(R + δ), f u) - ∫ u in (0 : ℝ)..δ, f u‖
          ≤ ‖∫ u in R..(R + δ), f u‖ + ‖∫ u in (0 : ℝ)..δ, f u‖ := norm_sub_le _ _
        _ ≤ C * |δ| + C * |δ| := add_le_add hA hB
        _ = 2 * |δ| * C := by ring
  let I1 : W := ∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g (s + a) (t + b)
  let I2 : W := ∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g (s + a) t
  let I3 : W := ∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g s t
  have hI12 : ‖I1 - I2‖ ≤ R * (2 * |b| * C) := by
    have hg_ab : Continuous (Function.uncurry (fun s t : ℝ ↦ g (s + a) (t + b))) :=
      hg_cont.comp ((continuous_fst.add continuous_const).prodMk
        (continuous_snd.add continuous_const))
    have hg_a : Continuous (Function.uncurry (fun s t : ℝ ↦ g (s + a) t)) :=
      hg_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    have hint1 : IntervalIntegrable (fun s ↦ ∫ t in (0 : ℝ)..R, g (s + a) (t + b)) volume 0 R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hg_ab 0 R).intervalIntegrable 0 R
    have hint2 : IntervalIntegrable (fun s ↦ ∫ t in (0 : ℝ)..R, g (s + a) t) volume 0 R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hg_a 0 R).intervalIntegrable 0 R
    have hsub : I1 - I2 = ∫ s in (0 : ℝ)..R,
        ((∫ t in (0 : ℝ)..R, g (s + a) (t + b)) - ∫ t in (0 : ℝ)..R, g (s + a) t) :=
      (intervalIntegral.integral_sub hint1 hint2).symm
    rw [hsub]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
      (C := 2 * |b| * C) fun s _ ↦
        h1d_diff (fun t ↦ g (s + a) t)
          (hg_cont.comp (continuous_const.prodMk continuous_id))
          (fun t ↦ hg_le (s + a) t) b
    calc ‖∫ s in (0 : ℝ)..R,
          ((∫ t in (0 : ℝ)..R, g (s + a) (t + b)) - ∫ t in (0 : ℝ)..R, g (s + a) t)‖
        ≤ (2 * |b| * C) * |R - 0| := hle
      _ = R * (2 * |b| * C) := by rw [sub_zero, abs_of_pos hR, mul_comm]
  have hI23 : ‖I2 - I3‖ ≤ R * (2 * |a| * C) := by
    have hFub1 : I2 = ∫ t in (0 : ℝ)..R, ∫ s in (0 : ℝ)..R, g (s + a) t := by
      simp_rw [I2, intervalIntegral.integral_of_le hR.le]
      refine integral_integral_swap ?_
      exact Integrable.of_bound
        (hg_cont.comp ((continuous_fst.add continuous_const).prodMk
          continuous_snd)).aestronglyMeasurable C (Eventually.of_forall fun p ↦ hg_le _ _)
    have hFub2 : I3 = ∫ t in (0 : ℝ)..R, ∫ s in (0 : ℝ)..R, g s t := by
      simp_rw [I3, intervalIntegral.integral_of_le hR.le]
      refine integral_integral_swap ?_
      exact Integrable.of_bound hg_cont.aestronglyMeasurable C
        (Eventually.of_forall fun p ↦ hg_le _ _)
    rw [hFub1, hFub2]
    have hg_aswap : Continuous (Function.uncurry (fun t s : ℝ ↦ g (s + a) t)) :=
      hg_cont.comp ((continuous_snd.add continuous_const).prodMk continuous_fst)
    have hg_swap : Continuous (Function.uncurry (fun t s : ℝ ↦ g s t)) :=
      hg_cont.comp (continuous_snd.prodMk continuous_fst)
    have hint1 : IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..R, g (s + a) t) volume 0 R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hg_aswap 0 R).intervalIntegrable 0 R
    have hint2 : IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..R, g s t) volume 0 R :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hg_swap 0 R).intervalIntegrable 0 R
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
      (C := 2 * |a| * C) fun t _ ↦
        h1d_diff (fun s ↦ g s t)
          (hg_cont.comp (continuous_id.prodMk continuous_const))
          (fun s ↦ hg_le s t) a
    calc ‖∫ t in (0 : ℝ)..R,
          ((∫ s in (0 : ℝ)..R, g (s + a) t) - ∫ s in (0 : ℝ)..R, g s t)‖
        ≤ (2 * |a| * C) * |R - 0| := hle
      _ = R * (2 * |a| * C) := by rw [sub_zero, abs_of_pos hR, mul_comm]
  calc ‖I1 - I3‖ = ‖(I1 - I2) + (I2 - I3)‖ := by abel_nf
    _ ≤ ‖I1 - I2‖ + ‖I2 - I3‖ := norm_add_le _ _
    _ ≤ R * (2 * |b| * C) + R * (2 * |a| * C) := add_le_add hI12 hI23
    _ = R * (2 * (|a| + |b|) * C) := by ring

private theorem bochner_zero_atom {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hbot : ∀ w : W, (∀ x : EuclideanSpace ℝ (Fin 2), ρ (transVec (𝕜 := 𝕜) hN x) w = w) → w = 0)
    (v : W) :
    TauCeti.bochnerMeasure (planeCoeff hN ρ v) ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  let μ := TauCeti.bochnerMeasure (planeCoeff hN ρ v)
  have hcont := continuous_planeCoeff hN hsc v
  have hpd := pd_planeCoeff hN hunit v
  let mkPt (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then s else t)
  have hmkPt_cont : Continuous (fun p : ℝ × ℝ ↦ mkPt p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
    fin_cases k
    · simpa using continuous_fst
    · simpa using continuous_snd
  let wAvg (R : ℝ) : W :=
    (R ^ 2)⁻¹ • ∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v
  have horb_cont : Continuous (fun p : ℝ × ℝ ↦ ρ (transVec (𝕜 := 𝕜) hN (mkPt p.1 p.2)) v) :=
    (hsc.continuous_apply v).comp ((continuous_transVec hN).comp hmkPt_cont)
  have hwAvg_norm : ∀ R : ℝ, 0 < R → ‖wAvg R‖ ≤ ‖v‖ := fun R hR ↦ by
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    dsimp only [wAvg]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR2.le)]
    have hinner_le : ∀ s : ℝ,
        ‖∫ t in (0 : ℝ)..R, ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v‖ ≤ R * ‖v‖ := fun s ↦ by
      calc ‖∫ t in (0 : ℝ)..R, ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v‖
          ≤ ‖v‖ * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [hunit.norm_map]
        _ = R * ‖v‖ := by
            rw [sub_zero, abs_of_pos hR, mul_comm]
    have houter_le :
        ‖∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v‖ ≤
          R ^ 2 * ‖v‖ := by
      calc ‖∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v‖
          ≤ (R * ‖v‖) * |R - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hinner_le s
        _ = R ^ 2 * ‖v‖ := by
            rw [sub_zero, abs_of_pos hR]
            ring
    calc (R ^ 2)⁻¹ *
          ‖∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v‖
        ≤ (R ^ 2)⁻¹ * (R ^ 2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left houter_le (inv_nonneg.mpr hR2.le)
      _ = ‖v‖ := inv_mul_cancel_left₀ hR2.ne' ‖v‖
  have hwAvg_shift : ∀ (a b : ℝ),
      Tendsto (fun R : ℝ ↦ ‖ρ (transVec (𝕜 := 𝕜) hN (mkPt a b)) (wAvg R) - wAvg R‖)
        atTop (𝓝 0) := fun a b ↦ by
    have hshift_bound : ∀ R : ℝ, 0 < R →
        ‖ρ (transVec (𝕜 := 𝕜) hN (mkPt a b)) (wAvg R) - wAvg R‖ ≤
          (2 * (|a| + |b|) * ‖v‖) / R := fun R hR ↦ by
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
      let g (s t : ℝ) : W := ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v
      have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) := horb_cont
      have hg_norm : ∀ s t : ℝ, ‖g s t‖ = ‖v‖ := fun s t ↦ hunit.norm_map _ v
      have hmk_add : ∀ s t : ℝ, mkPt a b + mkPt s t = mkPt (a + s) (b + t) := fun s t ↦ by
        ext k
        fin_cases k
        · simp [mkPt]
        · simp [mkPt]
      have hpull : ρ (transVec (𝕜 := 𝕜) hN (mkPt a b)) (wAvg R) =
          (R ^ 2)⁻¹ • ∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g (s + a) (t + b) := by
        dsimp only [wAvg]
        rw [map_smul]
        congr 1
        have hint_outer : IntervalIntegrable (fun s ↦ ∫ t in (0 : ℝ)..R, g s t) volume 0 R := by
          refine Continuous.intervalIntegrable ?_ 0 R
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 R
        rw [← (ρ (transVec (𝕜 := 𝕜) hN (mkPt a b))).intervalIntegral_comp_comm hint_outer]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hint_inner : IntervalIntegrable (fun t ↦ g s t) volume 0 R :=
          (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 R
        rw [← (ρ (transVec (𝕜 := 𝕜) hN (mkPt a b))).intervalIntegral_comp_comm hint_inner]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [g]
        rw [← rep_mul_apply, ← transVec_add, hmk_add, add_comm a s, add_comm b t]
      rw [hpull]
      dsimp only [wAvg]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR2.le)]
      have htri : ‖(∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g (s + a) (t + b)) -
            (∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g s t)‖ ≤
          R * (2 * (|a| + |b|) * ‖v‖) :=
        box_shift_bound g hg_cont (fun s t ↦ (hg_norm s t).le) a b R hR
      calc (R ^ 2)⁻¹ * ‖(∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g (s + a) (t + b)) -
            (∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, g s t)‖
          ≤ (R ^ 2)⁻¹ * (R * (2 * (|a| + |b|) * ‖v‖)) :=
            mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hR2.le)
        _ = (2 * (|a| + |b|) * ‖v‖) / R := by
            field_simp [hR.ne']
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_gt_atTop 0 |>.mono fun R hR ↦ hshift_bound R hR) ?_
    have ht := tendsto_const_nhds (x := 2 * (|a| + |b|) * ‖v‖) |>.div_atTop tendsto_id
    exact ht
  have hwAvg_inner_zero : Tendsto (fun R : ℝ ↦ inner ℝ (wAvg R) v) atTop (𝓝 0) := by
    let S : Submodule ℝ W :=
      Submodule.span ℝ { z : W | ∃ (x : EuclideanSpace ℝ (Fin 2)) (u : W),
        z = ρ (transVec (𝕜 := 𝕜) hN x) u - u }
    have hS_dense : S.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot]
      refine hbot z fun x ↦ ?_
      have horth : ∀ u : W, inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) u - u) z = 0 := fun u ↦ by
        have hmem : ρ (transVec (𝕜 := 𝕜) hN x) u - u ∈ S.topologicalClosure :=
          Submodule.le_topologicalClosure S (Submodule.subset_span ⟨x, u, rfl⟩)
        exact real_inner_comm z _ ▸ (Submodule.mem_orthogonal _ _).mp hz _ hmem
      have hsq : ‖ρ (transVec (𝕜 := 𝕜) hN (-x)) z - z‖ ^ 2 = 0 := by
        have h2 : inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) z - z) z = 0 := horth z
        have h3 : inner ℝ (ρ (transVec (𝕜 := 𝕜) hN (-x)) z) z =
            inner ℝ z (ρ (transVec (𝕜 := 𝕜) hN x) z) := by
          rw [transVec_neg, hunit.inner_map_left, inv_inv]
        rw [inner_sub_left, real_inner_comm z (ρ (transVec (𝕜 := 𝕜) hN x) z)] at h2
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          hunit.inner_map_map, real_inner_comm (ρ (transVec (𝕜 := 𝕜) hN (-x)) z) z, h3]
        linarith
      have hneg := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hstep := congrArg (ρ (transVec (𝕜 := 𝕜) hN x)) hneg
      rw [← rep_mul_apply, ← transVec_add, add_neg_cancel, transVec_zero, rep_one_apply] at hstep
      exact hstep.symm
    have hS_tend : ∀ y ∈ S, Tendsto (fun R : ℝ ↦ inner ℝ (wAvg R) y) atTop (𝓝 0) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨x, u, rfl⟩
        have hshift := hwAvg_shift (-x 0) (-x 1)
        have hmk_neg : mkPt (-x 0) (-x 1) = -x := by
          ext k
          fin_cases k
          · simp [mkPt]
          · simp [mkPt]
        rw [hmk_neg] at hshift
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun R ↦ ?_) (by simpa using hshift.mul_const ‖u‖))
        have heq : inner ℝ (wAvg R) (ρ (transVec (𝕜 := 𝕜) hN x) u - u) =
            inner ℝ (ρ (transVec (𝕜 := 𝕜) hN (-x)) (wAvg R) - wAvg R) u := by
          rw [inner_sub_right, inner_sub_left, transVec_neg, hunit.inner_map_left, inv_inv]
        rw [heq, Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
      · simp
      · intro y₁ y₂ _ _ h1 h2
        simpa only [inner_add_right, add_zero] using h1.add h2
      · intro c y₁ _ h1
        simpa only [inner_smul_right, mul_zero] using h1.const_mul c
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hv_pos : 0 < ‖v‖ + 1 := by positivity
    have hmem_cl : v ∈ closure (S : Set W) := by
      rw [← Submodule.topologicalClosure_coe, hS_dense]
      trivial
    obtain ⟨y, hyS, hy_dist⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / (2 * (‖v‖ + 1)))
      (by positivity)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (Metric.tendsto_nhds.mp (hS_tend y hyS)) (ε / 2) (half_pos hε)] with R hR hRy
    rw [Real.dist_eq, sub_zero] at hRy ⊢
    rw [dist_eq_norm] at hy_dist
    have hdiff : |inner ℝ (wAvg R) (v - y)| ≤ ‖v‖ * (ε / (2 * (‖v‖ + 1))) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hwAvg_norm R hR) hy_dist.le (norm_nonneg _) (norm_nonneg _))
    have hsmall : ‖v‖ * (ε / (2 * (‖v‖ + 1))) < ε / 2 := by
      have h1 : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one hv_pos).mpr (lt_add_one ‖v‖)
      calc ‖v‖ * (ε / (2 * (‖v‖ + 1)))
          = (‖v‖ / (‖v‖ + 1)) * (ε / 2) := by
              field_simp [hv_pos.ne']
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right h1 (half_pos hε)
        _ = ε / 2 := one_mul _
    calc |inner ℝ (wAvg R) v|
        = |inner ℝ (wAvg R) (v - y) + inner ℝ (wAvg R) y| := by
            rw [← inner_add_right, sub_add_cancel]
      _ ≤ |inner ℝ (wAvg R) (v - y)| + |inner ℝ (wAvg R) y| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hdiff.trans_lt hsmall) hRy
      _ = ε := add_halves ε
  have hwAvg_inner_atom : Tendsto (fun R : ℝ ↦ inner ℝ (wAvg R) v) atTop
      (𝓝 (μ ({0} : Set (EuclideanSpace ℝ (Fin 2)))).toReal) := by
    let K1 (R : ℝ) (r : ℝ) : ℂ :=
      (R : ℂ)⁻¹ * ∫ u in (0 : ℝ)..R, Complex.exp (-2 * Real.pi * Complex.I * ((u * r : ℝ) : ℂ))
    have hK1_le : ∀ (R r : ℝ), 0 < R → ‖K1 R r‖ ≤ 1 := fun R r hR ↦ by
      dsimp only [K1]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have h1 : ‖∫ u in (0 : ℝ)..R,
          Complex.exp (-2 * Real.pi * Complex.I * ((u * r : ℝ) : ℂ))‖ ≤ 1 * |R - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
          have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((u * r : ℝ) : ℂ) =
              ((-2 * Real.pi * (u * r) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [hexp, Complex.norm_exp_ofReal_mul_I]
      rw [one_mul, sub_zero, abs_of_pos hR] at h1
      calc R⁻¹ * ‖∫ u in (0 : ℝ)..R,
            Complex.exp (-2 * Real.pi * Complex.I * ((u * r : ℝ) : ℂ))‖
          ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have hK1_zero : ∀ R : ℝ, 0 < R → K1 R 0 = 1 := fun R hR ↦ by
      dsimp only [K1]
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
        sub_zero, Complex.real_smul, mul_one]
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      exact inv_mul_cancel₀ hRc
    have hK1_ne : ∀ r : ℝ, r ≠ 0 → Tendsto (fun R : ℝ ↦ K1 R r) atTop (𝓝 0) := fun r hr ↦ by
      let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)
      have hc_ne : c ≠ 0 := by
        dsimp only [c]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hrc
      have hbound : ∀ R : ℝ, 0 < R → ‖K1 R r‖ ≤ (2 / ‖c‖) / R := fun R hR ↦ by
        have hint : ∫ u in (0 : ℝ)..R,
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((u * r : ℝ) : ℂ)) =
            (Complex.exp (c * (R : ℂ)) - 1) / c := by
          have heq : (fun u : ℝ ↦
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((u * r : ℝ) : ℂ))) =
              fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) := funext fun u ↦ by
            congr 1
            dsimp only [c]
            push_cast
            ring
          rw [heq, integral_exp_mul_complex hc_ne]
          simp
        dsimp only [K1]
        rw [hint, norm_mul, norm_inv, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
        have hexp_norm : ‖Complex.exp (c * (R : ℂ))‖ = 1 := by
          have heq : c * (R : ℂ) = ((-2 * Real.pi * r * R : ℝ) : ℂ) * Complex.I := by
            dsimp only [c]
            push_cast
            ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        have hnum : ‖Complex.exp (c * (R : ℂ)) - 1‖ ≤ 2 := by
          calc ‖Complex.exp (c * (R : ℂ)) - 1‖
              ≤ ‖Complex.exp (c * (R : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by
                rw [hexp_norm, norm_one]
                norm_num
        calc R⁻¹ * (‖Complex.exp (c * (R : ℂ)) - 1‖ / ‖c‖)
            ≤ R⁻¹ * (2 / ‖c‖) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hnum (norm_nonneg c)) (inv_nonneg.mpr hR.le)
          _ = (2 / ‖c‖) / R := by ring
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_gt_atTop 0 |>.mono fun R hR ↦ hbound R hR) ?_)
      exact tendsto_const_nhds (x := 2 / ‖c‖) |>.div_atTop tendsto_id
    have hrepr : ∀ R : ℝ, 0 < R →
        (inner ℝ (wAvg R) v : ℂ) = ∫ q, K1 R (q 0) * K1 R (q 1) ∂μ := fun R hR ↦ by
      have hinner_pull : (inner ℝ (wAvg R) v : ℂ) =
          ((R ^ 2)⁻¹ : ℂ) * ∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R,
            planeCoeff hN ρ v (mkPt s t) := by
        have h1 : inner ℝ (wAvg R) v =
            (R ^ 2)⁻¹ * ∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R,
              inner ℝ (ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v) v := by
          dsimp only [wAvg]
          rw [inner_smul_left]
          simp only [conj_trivial]
          congr 1
          let L : W →L[ℝ] ℝ := innerSL ℝ v
          have hL_eq : ∀ w : W, L w = inner ℝ v w := fun _ ↦ rfl
          have houter : IntervalIntegrable
              (fun s ↦ ∫ t in (0 : ℝ)..R, ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v) volume 0 R :=
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              horb_cont 0 R).intervalIntegrable 0 R
          rw [real_inner_comm, ← hL_eq, ← L.intervalIntegral_comp_comm houter]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hinner_int : IntervalIntegrable
              (fun t ↦ ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v) volume 0 R :=
            (horb_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 R
          rw [← L.intervalIntegral_comp_comm hinner_int]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [hL_eq, real_inner_comm]
        rw [h1, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
        congr 1
        have hinner_cont : Continuous (Function.uncurry fun s t : ℝ ↦
            inner ℝ (ρ (transVec (𝕜 := 𝕜) hN (mkPt s t)) v) v) :=
          horb_cont.inner continuous_const
        rw [← Complex.ofRealCLM_apply,
          ← Complex.ofRealCLM.intervalIntegral_comp_comm
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              hinner_cont 0 R).intervalIntegrable 0 R)]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        exact (Complex.ofRealCLM.intervalIntegral_comp_comm
          ((hinner_cont.comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable 0 R)).symm
      rw [hinner_pull]
      have hatom_prod : ∀ (s t : ℝ) (q : EuclideanSpace ℝ (Fin 2)),
          TauCeti.fourierAtom (mkPt s t) q =
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s * q 0 : ℝ) : ℂ)) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * q 1 : ℝ) : ℂ)) := fun s t q ↦ by
        rw [TauCeti.fourierAtom_apply, ← Complex.exp_add]
        congr 1
        have hdot : inner ℝ q (mkPt s t) = s * q 0 + t * q 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          simp [mkPt]
        rw [hdot]
        push_cast
        ring
      have hstep1 : ∀ s : ℝ, ∫ t in (0 : ℝ)..R, planeCoeff hN ρ v (mkPt s t) =
          ∫ q, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s * q 0 : ℝ) : ℂ)) *
            (∫ t in (0 : ℝ)..R,
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * q 1 : ℝ) : ℂ))) ∂μ := fun s ↦ by
        have hrep : (fun t ↦ planeCoeff hN ρ v (mkPt s t)) =
            fun t ↦ ∫ q, TauCeti.fourierAtom (mkPt s t) q ∂μ := funext fun t ↦
          (TauCeti.integral_fourierAtom_bochnerMeasure hcont hpd (mkPt s t)).symm
        rw [hrep]
        have hint : Integrable (Function.uncurry fun (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) ↦
            TauCeti.fourierAtom (mkPt s t) q) ((volume.restrict (Set.Ioc 0 R)).prod μ) := by
          have hmeas : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
              TauCeti.fourierAtom (mkPt s p.1) p.2) := by
            simp only [TauCeti.fourierAtom_apply]
            exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_snd.inner (hmkPt_cont.comp (continuous_const.prodMk continuous_fst)))))
          refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
          dsimp only [Function.uncurry]
          rw [TauCeti.norm_fourierAtom]
        rw [intervalIntegral.integral_of_le hR.le, integral_integral_swap hint]
        refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        simp_rw [hatom_prod]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hR.le]
      simp_rw [hstep1]
      have hint2 : Integrable (Function.uncurry fun (s : ℝ) (q : EuclideanSpace ℝ (Fin 2)) ↦
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((s * q 0 : ℝ) : ℂ)) *
            ∫ t in (0 : ℝ)..R,
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * q 1 : ℝ) : ℂ)))
          ((volume.restrict (Set.Ioc 0 R)).prod μ) := by
        have hcont_t_aux : Continuous (Function.uncurry fun (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * q 1 : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_snd.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
              continuous_fst))))
        have hcont_t : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦
            ∫ t in (0 : ℝ)..R,
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * q 1 : ℝ) : ℂ)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_t_aux 0 R
        have hcont_all : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((p.1 * p.2 0 : ℝ) : ℂ)) *
              ∫ t in (0 : ℝ)..R,
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * p.2 1 : ℝ) : ℂ)) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
              continuous_snd))))).mul (hcont_t.comp continuous_snd)
        refine Integrable.of_bound hcont_all.aestronglyMeasurable R
          (Eventually.of_forall fun p ↦ ?_)
        dsimp only [Function.uncurry]
        rw [norm_mul]
        have h1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((p.1 * p.2 0 : ℝ) : ℂ))‖ = 1 := by
          have heq : -2 * (Real.pi : ℂ) * Complex.I * ((p.1 * p.2 0 : ℝ) : ℂ) =
              ((-2 * Real.pi * (p.1 * p.2 0) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        have h2 : ‖∫ t in (0 : ℝ)..R,
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * p.2 1 : ℝ) : ℂ))‖ ≤ R := by
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R) (C := 1)
            (f := fun t : ℝ ↦
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t * p.2 1 : ℝ) : ℂ)))
            fun t _ ↦ by
              have heq : -2 * (Real.pi : ℂ) * Complex.I * ((t * p.2 1 : ℝ) : ℂ) =
                  ((-2 * Real.pi * (t * p.2 1) : ℝ) : ℂ) * Complex.I := by
                push_cast
                ring
              rw [heq, Complex.norm_exp_ofReal_mul_I]
          simpa [abs_of_pos hR] using this
        rw [h1, one_mul]
        exact h2
      rw [intervalIntegral.integral_of_le hR.le, integral_integral_swap hint2,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      dsimp only [Function.uncurry]
      rw [integral_mul_const, ← intervalIntegral.integral_of_le hR.le]
      dsimp only [K1]
      ring
    have hdct : Tendsto (fun R : ℝ ↦ ∫ q, K1 R (q 0) * K1 R (q 1) ∂μ) atTop
        (𝓝 (∫ q, Set.indicator ({0} : Set (EuclideanSpace ℝ (Fin 2)))
          (fun _ ↦ (1 : ℂ)) q ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
        (integrable_const 1) ?_
      · refine Eventually.of_forall fun R ↦ ?_
        have hc0_aux : Continuous (Function.uncurry fun (q : EuclideanSpace ℝ (Fin 2)) (u : ℝ) ↦
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((u * q 0 : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_snd.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
              continuous_fst))))
        have hc1_aux : Continuous (Function.uncurry fun (q : EuclideanSpace ℝ (Fin 2)) (u : ℝ) ↦
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((u * q 1 : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_snd.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
              continuous_fst))))
        have hc0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ K1 R (q 0) :=
          continuous_const.mul
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc0_aux 0 R)
        have hc1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ K1 R (q 1) :=
          continuous_const.mul
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1_aux 0 R)
        exact (hc0.mul hc1).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        refine Eventually.of_forall fun q ↦ ?_
        rw [norm_mul]
        exact (mul_le_mul (hK1_le R (q 0) hR) (hK1_le R (q 1) hR)
          (norm_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      · refine Eventually.of_forall fun q ↦ ?_
        by_cases hq : q = 0
        · subst hq
          rw [Set.indicator_of_mem (Set.mem_singleton 0)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          change (1 : ℂ) = K1 R 0 * K1 R 0
          rw [hK1_zero R hR, mul_one]
        · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hq)]
          have hne : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
            by_contra hall
            push Not at hall
            refine hq ?_
            ext k
            fin_cases k
            · exact hall.1
            · exact hall.2
          rcases hne with hq0 | hq1
          · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ by
                rw [norm_mul]
                exact (mul_le_mul_of_nonneg_left (hK1_le R (q 1) hR) (norm_nonneg _)).trans_eq
                  (mul_one _))
              (tendsto_zero_iff_norm_tendsto_zero.mp (hK1_ne (q 0) hq0)))
          · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ by
                rw [norm_mul]
                exact (mul_le_mul_of_nonneg_right (hK1_le R (q 0) hR) (norm_nonneg _)).trans_eq
                  (one_mul _))
              (tendsto_zero_iff_norm_tendsto_zero.mp (hK1_ne (q 1) hq1)))
    have hind : ∫ q, Set.indicator ({0} : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (1 : ℂ)) q ∂μ =
        ((μ ({0} : Set (EuclideanSpace ℝ (Fin 2)))).toReal : ℂ) := by
      rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, Complex.real_smul,
        mul_one, Measure.real]
    rw [hind] at hdct
    have hre := Complex.continuous_re.tendsto _ |>.comp hdct
    simp only [Function.comp_def, Complex.ofReal_re] at hre
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [← hrepr R hR, Complex.ofReal_re]
  have htoReal_zero : (μ ({0} : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 0 :=
    tendsto_nhds_unique hwAvg_inner_atom hwAvg_inner_zero
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right (measure_ne_top μ _)

private theorem bochner_tv_bound {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v w : W} {ε : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ ≤ ε) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (E : Set (EuclideanSpace ℝ (Fin 2))) :
    |(TauCeti.bochnerMeasure (planeCoeff hN ρ (v + w)) E).toReal -
      (TauCeti.bochnerMeasure (planeCoeff hN ρ v) E).toReal| ≤ 3 * ε := by
  let t : ℝ := Real.sqrt ε
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hε
  have ht_sq : t ^ 2 = ε := Real.sq_sqrt hε.le
  let μvw := TauCeti.bochnerMeasure (planeCoeff hN ρ (v + w))
  let μv := TauCeti.bochnerMeasure (planeCoeff hN ρ v)
  let μw := TauCeti.bochnerMeasure (planeCoeff hN ρ w)
  let uP : W := t • v + t⁻¹ • w
  let uM : W := t • v - t⁻¹ • w
  let μP := TauCeti.bochnerMeasure (planeCoeff hN ρ uP)
  let μM := TauCeti.bochnerMeasure (planeCoeff hN ρ uM)
  have hhalf_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hpar_fun : (fun x ↦ planeCoeff hN ρ uP x + planeCoeff hN ρ uM x) =
      fun x ↦ ((2 * t ^ 2 : ℝ) : ℂ) * planeCoeff hN ρ v x +
        ((2 * (t ^ 2)⁻¹ : ℝ) : ℂ) * planeCoeff hN ρ w x := funext fun x ↦ by
    dsimp only [planeCoeff, uP, uM]
    have hr : inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) (t • v + t⁻¹ • w)) (t • v + t⁻¹ • w) +
        inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) (t • v - t⁻¹ • w)) (t • v - t⁻¹ • w) =
        2 * t ^ 2 * inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) v) v +
          2 * (t ^ 2)⁻¹ * inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) w) w := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    exact_mod_cast hr
  have hid_fun : (fun x ↦ planeCoeff hN ρ (v + w) x + ((1 / 2 : ℝ) : ℂ) * planeCoeff hN ρ uM x) =
      fun x ↦ (planeCoeff hN ρ v x + planeCoeff hN ρ w x) +
        ((1 / 2 : ℝ) : ℂ) * planeCoeff hN ρ uP x := funext fun x ↦ by
    dsimp only [planeCoeff, uP, uM]
    have hr : inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) (v + w)) (v + w) +
        (1 / 2 : ℝ) * inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) (t • v - t⁻¹ • w)) (t • v - t⁻¹ • w) =
        (inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) v) v +
          inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) w) w) +
        (1 / 2 : ℝ) * inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) (t • v + t⁻¹ • w)) (t • v + t⁻¹ • w) := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
      have ht_cancel : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
      linear_combination -(inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) v) w +
        inner ℝ (ρ (transVec (𝕜 := 𝕜) hN x) w) v) * ht_cancel
    exact_mod_cast hr
  have h2t_nn : (0 : ℝ) ≤ 2 * t ^ 2 := by positivity
  have h2ti_nn : (0 : ℝ) ≤ 2 * (t ^ 2)⁻¹ := by positivity
  have hpar_meas : μP + μM = ENNReal.ofReal (2 * t ^ 2) • μv +
      ENNReal.ofReal (2 * (t ^ 2)⁻¹) • μw := by
    have hpar_eq := congrArg TauCeti.bochnerMeasure hpar_fun
    have hv_sc_cont : Continuous (fun x ↦ ((2 * t ^ 2 : ℝ) : ℂ) * planeCoeff hN ρ v x) :=
      continuous_const.mul (continuous_planeCoeff hN hsc v)
    have hv_sc_pd : TauCeti.IsPositiveDefiniteSub
        (fun x ↦ ((2 * t ^ 2 : ℝ) : ℂ) * planeCoeff hN ρ v x) :=
      (pd_planeCoeff hN hunit v).const_mul ((RCLike.ofReal_nonneg (K := ℂ)).mpr h2t_nn)
    have hw_sc_cont : Continuous (fun x ↦ ((2 * (t ^ 2)⁻¹ : ℝ) : ℂ) * planeCoeff hN ρ w x) :=
      continuous_const.mul (continuous_planeCoeff hN hsc w)
    have hw_sc_pd : TauCeti.IsPositiveDefiniteSub
        (fun x ↦ ((2 * (t ^ 2)⁻¹ : ℝ) : ℂ) * planeCoeff hN ρ w x) :=
      (pd_planeCoeff hN hunit w).const_mul ((RCLike.ofReal_nonneg (K := ℂ)).mpr h2ti_nn)
    rw [TauCeti.bochnerMeasure_add (continuous_planeCoeff hN hsc uP)
          (pd_planeCoeff hN hunit uP) (continuous_planeCoeff hN hsc uM) (pd_planeCoeff hN hunit uM),
        TauCeti.bochnerMeasure_add hv_sc_cont hv_sc_pd hw_sc_cont hw_sc_pd,
        TauCeti.bochnerMeasure_const_mul _ h2t_nn,
        TauCeti.bochnerMeasure_const_mul _ h2ti_nn] at hpar_eq
    exact hpar_eq
  have hid_meas : μvw + ENNReal.ofReal (1 / 2 : ℝ) • μM =
      (μv + μw) + ENNReal.ofReal (1 / 2 : ℝ) • μP := by
    have hid_eq := congrArg TauCeti.bochnerMeasure hid_fun
    have hvw_cont : Continuous (fun x ↦ planeCoeff hN ρ v x + planeCoeff hN ρ w x) :=
      (continuous_planeCoeff hN hsc v).add (continuous_planeCoeff hN hsc w)
    have hvw_pd : TauCeti.IsPositiveDefiniteSub
        (fun x ↦ planeCoeff hN ρ v x + planeCoeff hN ρ w x) :=
      (pd_planeCoeff hN hunit v).add (pd_planeCoeff hN hunit w)
    have huM_sc_cont : Continuous (fun x ↦ ((1 / 2 : ℝ) : ℂ) * planeCoeff hN ρ uM x) :=
      continuous_const.mul (continuous_planeCoeff hN hsc uM)
    have huM_sc_pd : TauCeti.IsPositiveDefiniteSub
        (fun x ↦ ((1 / 2 : ℝ) : ℂ) * planeCoeff hN ρ uM x) :=
      (pd_planeCoeff hN hunit uM).const_mul ((RCLike.ofReal_nonneg (K := ℂ)).mpr hhalf_nn)
    have huP_sc_cont : Continuous (fun x ↦ ((1 / 2 : ℝ) : ℂ) * planeCoeff hN ρ uP x) :=
      continuous_const.mul (continuous_planeCoeff hN hsc uP)
    have huP_sc_pd : TauCeti.IsPositiveDefiniteSub
        (fun x ↦ ((1 / 2 : ℝ) : ℂ) * planeCoeff hN ρ uP x) :=
      (pd_planeCoeff hN hunit uP).const_mul ((RCLike.ofReal_nonneg (K := ℂ)).mpr hhalf_nn)
    rw [TauCeti.bochnerMeasure_add (continuous_planeCoeff hN hsc (v + w))
          (pd_planeCoeff hN hunit (v + w)) huM_sc_cont huM_sc_pd,
        TauCeti.bochnerMeasure_add hvw_cont hvw_pd huP_sc_cont huP_sc_pd,
        TauCeti.bochnerMeasure_const_mul _ hhalf_nn,
        TauCeti.bochnerMeasure_const_mul _ hhalf_nn,
        TauCeti.bochnerMeasure_add (continuous_planeCoeff hN hsc v) (pd_planeCoeff hN hunit v)
          (continuous_planeCoeff hN hsc w) (pd_planeCoeff hN hunit w)] at hid_eq
    exact hid_eq
  have hpar_E : (μP E).toReal + (μM E).toReal =
      2 * ε * (μv E).toReal + 2 * ε⁻¹ * (μw E).toReal := by
    have h := congrArg (fun m : Measure _ ↦ (m E).toReal) hpar_meas
    have h2e_nn : (0 : ℝ) ≤ 2 * ε := by positivity
    have h2ei_nn : (0 : ℝ) ≤ 2 * ε⁻¹ := by positivity
    rw [ht_sq] at h
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal h2e_nn, ENNReal.toReal_ofReal h2ei_nn] at h
    exact h
  have hid_E : (μvw E).toReal + (1 / 2 : ℝ) * (μM E).toReal =
      (μv E).toReal + (μw E).toReal + (1 / 2 : ℝ) * (μP E).toReal := by
    have h := congrArg (fun m : Measure _ ↦ (m E).toReal) hid_meas
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.toReal_add (measure_ne_top _ _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hhalf_nn] at h
    exact h
  have hμv_le : (μv E).toReal ≤ 1 := by
    have h1 : (μv E).toReal ≤ μv.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top μv Set.univ) (measure_mono (Set.subset_univ E))
    rw [TauCeti.bochnerMeasure_real_univ (continuous_planeCoeff hN hsc v)
      (pd_planeCoeff hN hunit v)] at h1
    dsimp only [planeCoeff] at h1
    rw [transVec_zero, rep_one_apply, Complex.ofReal_re, real_inner_self_eq_norm_sq, hv,
      one_pow] at h1
    exact h1
  have hμw_le : (μw E).toReal ≤ ε ^ 2 := by
    have h1 : (μw E).toReal ≤ μw.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top μw Set.univ) (measure_mono (Set.subset_univ E))
    rw [TauCeti.bochnerMeasure_real_univ (continuous_planeCoeff hN hsc w)
      (pd_planeCoeff hN hunit w)] at h1
    dsimp only [planeCoeff] at h1
    rw [transVec_zero, rep_one_apply, Complex.ofReal_re, real_inner_self_eq_norm_sq] at h1
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg w) hw 2)
  have hsum_le : (1 / 2 : ℝ) * ((μP E).toReal + (μM E).toReal) ≤ 2 * ε := by
    rw [hpar_E]
    have h1 : ε * (μv E).toReal ≤ ε := by nlinarith
    have h2 : ε⁻¹ * (μw E).toReal ≤ ε := by
      calc ε⁻¹ * (μw E).toReal ≤ ε⁻¹ * ε ^ 2 :=
            mul_le_mul_of_nonneg_left hμw_le (inv_nonneg.mpr hε.le)
        _ = ε := by field_simp [hε.ne']
    linarith
  have hP_nn : 0 ≤ (μP E).toReal := ENNReal.toReal_nonneg
  have hM_nn : 0 ≤ (μM E).toReal := ENNReal.toReal_nonneg
  have hw_nn : 0 ≤ (μw E).toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor
  · linarith
  · have hε2 : ε ^ 2 ≤ ε := by nlinarith
    linarith

/-- **Five-element quantitative Kazhdan spectral gap for `SL(N, 𝕜)` (`3 ≤ N`)**: for any unitary
jointly continuous representation `ρ` of `SL(N, 𝕜)` (`𝕜 = ℝ` or `ℂ`) on a real Hilbert space with
`ρ.invariants = ⊥`, `‖v‖ ≤ 60 * M` whenever `‖ρ g v - v‖ ≤ M` for all `g ∈ kazhdanSet hN`
(`\label{thm:gs-kfg-gap}`). -/
theorem kazhdan_set_gap {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    (v : W) (M : ℝ) (hM : 0 ≤ M)
    (hdisp : ∀ g ∈ kazhdanSet (𝕜 := 𝕜) hN, ‖ρ g v - v‖ ≤ M) :
    ‖v‖ ≤ 60 * M := by
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero]
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let v1 : W := ‖v‖⁻¹ • v
  have hv1_norm : ‖v1‖ = 1 := by
    dsimp only [v1]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  let ε : ℝ := M / ‖v‖
  by_cases hε_big : (1 / 60 : ℝ) ≤ ε
  · exact (le_div_iff₀ hv_pos).mp hε_big |> fun h ↦ by linarith
  push Not at hε_big
  exfalso
  let ε' : ℝ := max ε (1 / 120 : ℝ)
  have hε'_pos : 0 < ε' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hε'_lt : ε' < (1 / 60 : ℝ) := max_lt hε_big (by norm_num)
  have hε'_le1 : ε' ≤ 1 := by linarith
  have hdisp1 : ∀ g ∈ kazhdanSet (𝕜 := 𝕜) hN, ‖ρ g v1 - v1‖ ≤ ε' := fun g hg ↦ by
    have h1 : ρ g v1 - v1 = ‖v‖⁻¹ • (ρ g v - v) := by
      dsimp only [v1]
      rw [map_smul, smul_sub]
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
    have h2 : ‖v‖⁻¹ * ‖ρ g v - v‖ ≤ ε := by
      dsimp only [ε]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hdisp g hg) (inv_nonneg.mpr hv_pos.le)
    exact h2.trans (le_max_left _ _)
  let μ := TauCeti.bochnerMeasure (planeCoeff hN ρ v1)
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [TauCeti.bochnerMeasure_real_univ (continuous_planeCoeff hN hsc v1)
      (pd_planeCoeff hN hunit v1)]
    dsimp only [planeCoeff]
    rw [transVec_zero, rep_one_apply, Complex.ofReal_re, real_inner_self_eq_norm_sq, hv1_norm,
      one_pow]
  have hμ_zero : μ ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    bochner_zero_atom hN hunit hsc (fun _ hw ↦ mautner_root_bot hN hunit hsc hinv hw) v1
  have htv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      blockSL (𝕜 := 𝕜) hN g ∈ kazhdanSet (𝕜 := 𝕜) hN →
      ∀ E : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet E →
        |(μ ((matAct g⁻¹.1ᵀ) ⁻¹' E)).toReal - (μ E).toReal| ≤ 3 * ε' := fun g hg E hE ↦ by
    have hmap : TauCeti.bochnerMeasure (planeCoeff hN ρ (ρ (blockSL (𝕜 := 𝕜) hN g) v1)) =
        μ.map (matAct g⁻¹.1ᵀ) := by
      have hfun : planeCoeff hN ρ (ρ (blockSL (𝕜 := 𝕜) hN g) v1) =
          fun x ↦ planeCoeff hN ρ v1 (matAct g⁻¹.1 x) :=
        funext fun x ↦ planeCoeff_conj_blockSL hN hunit g v1 x
      rw [hfun, ContinuousLinearMap.bochnerMeasure_comp_continuousLinearMap (matAct g⁻¹.1)
        (continuous_planeCoeff hN hsc v1) (pd_planeCoeff hN hunit v1), matAct_adjoint]
    have hpre : (TauCeti.bochnerMeasure (planeCoeff hN ρ (ρ (blockSL (𝕜 := 𝕜) hN g) v1)) E).toReal =
        (μ ((matAct g⁻¹.1ᵀ) ⁻¹' E)).toReal := by
      rw [hmap, Measure.map_apply (matAct g⁻¹.1ᵀ).continuous.measurable hE]
    rw [← hpre]
    have hsplit : ρ (blockSL (𝕜 := 𝕜) hN g) v1 = v1 + (ρ (blockSL (𝕜 := 𝕜) hN g) v1 - v1) := by
      abel
    rw [hsplit]
    exact bochner_tv_bound hN hunit hsc hv1_norm (hdisp1 _ hg) hε'_pos hε'_le1 E
  let Mset : Set (EuclideanSpace ℝ (Fin 2)) :=
    { q | q ≠ 0 ∧ |q 1| ≤ 2 * |q 0| ∧ |q 0| ≤ 2 * |q 1| }
  let Cpos : Set (EuclideanSpace ℝ (Fin 2)) := { q | 2 * |q 1| < |q 0| }
  let Cneg : Set (EuclideanSpace ℝ (Fin 2)) := { q | 2 * |q 0| < |q 1| }
  have hM_meas : MeasurableSet Mset := by
    have hc0 : Measurable fun q : EuclideanSpace ℝ (Fin 2) ↦ |q 0| :=
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.abs).measurable
    have hc1 : Measurable fun q : EuclideanSpace ℝ (Fin 2) ↦ |q 1| :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.abs).measurable
    exact (measurableSet_singleton 0).compl.inter
      ((measurableSet_le hc1 (measurable_const.mul hc0)).inter
        (measurableSet_le hc0 (measurable_const.mul hc1)))
  have hcover : Set.univ ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∪ Cpos ∪ Mset ∪ Cneg := by
    intro q _
    by_cases hq0 : q = 0
    · exact Or.inl (Or.inl (Or.inl hq0))
    · by_cases h1 : 2 * |q 1| < |q 0|
      · exact Or.inl (Or.inl (Or.inr h1))
      · by_cases h2 : 2 * |q 0| < |q 1|
        · exact Or.inr h2
        · push Not at h1 h2
          exact Or.inl (Or.inr ⟨hq0, h2, h1⟩)
  have hU_sub : Cpos ⊆ (matAct slTwoU⁻¹.1ᵀ) ⁻¹' Mset := by
    intro q hq
    have hq_gt : 2 * |q 1| < |q 0| := hq
    obtain ⟨h0, h1⟩ := act_u_inv q
    refine ⟨?_, ?_, ?_⟩
    · intro hzero
      have hz0 := congrFun (congrArg WithLp.ofLp hzero) 0
      change matAct slTwoU⁻¹.1ᵀ q 0 = 0 at hz0
      rw [h0] at hz0
      have hpos : 0 < |q 0| := lt_of_le_of_lt (by positivity) hq_gt
      rw [hz0, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    · rw [h0, h1]
      have hab : |-q 0 + q 1| ≤ |q 0| + |q 1| := by
        simpa [abs_neg] using abs_add_le (-q 0) (q 1)
      linarith [abs_nonneg (q 1)]
    · rw [h0, h1]
      have hab : |q 0| - |q 1| ≤ |-q 0 + q 1| := by
        have := abs_sub_abs_le_abs_sub (q 0) (q 1)
        have heq : q 0 - q 1 = -(-q 0 + q 1) := by ring
        rw [heq, abs_neg] at this
        exact this
      linarith
  have hV_sub : Cneg ⊆ (matAct slTwoV⁻¹.1ᵀ) ⁻¹' Mset := by
    intro q hq
    have hq_gt : 2 * |q 0| < |q 1| := hq
    obtain ⟨h0, h1⟩ := act_v_inv q
    refine ⟨?_, ?_, ?_⟩
    · intro hzero
      have hz1 := congrFun (congrArg WithLp.ofLp hzero) 1
      change matAct slTwoV⁻¹.1ᵀ q 1 = 0 at hz1
      rw [h1] at hz1
      have hpos : 0 < |q 1| := lt_of_le_of_lt (by positivity) hq_gt
      rw [hz1, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    · rw [h0, h1]
      have hab : |q 1| - |q 0| ≤ |q 0 - q 1| := by
        have := abs_sub_abs_le_abs_sub (q 1) (q 0)
        rw [abs_sub_comm] at this
        exact this
      linarith
    · rw [h0, h1]
      have hab : |q 0 - q 1| ≤ |q 0| + |q 1| := abs_sub _ _
      linarith [abs_nonneg (q 0)]
  have hCpos_le : (μ Cpos).toReal ≤ (μ Mset).toReal + 3 * ε' := by
    have h1 : (μ Cpos).toReal ≤ (μ ((matAct slTwoU⁻¹.1ᵀ) ⁻¹' Mset)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hU_sub)
    have h2 := (abs_le.mp (htv slTwoU (by simp) Mset hM_meas)).2
    linarith
  have hCneg_le : (μ Cneg).toReal ≤ (μ Mset).toReal + 3 * ε' := by
    have h1 : (μ Cneg).toReal ≤ (μ ((matAct slTwoV⁻¹.1ᵀ) ⁻¹' Mset)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hV_sub)
    have h2 := (abs_le.mp (htv slTwoV (by simp) Mset hM_meas)).2
    linarith
  have hM_lower : 1 ≤ 3 * (μ Mset).toReal + 6 * ε' := by
    have hsub1 : μ Set.univ ≤ μ ({0} : Set _) + μ Cpos + μ Mset + μ Cneg := by
      calc μ Set.univ ≤ μ (({0} ∪ Cpos ∪ Mset) ∪ Cneg) := measure_mono hcover
        _ ≤ μ ({0} ∪ Cpos ∪ Mset) + μ Cneg := measure_union_le _ _
        _ ≤ (μ ({0} ∪ Cpos) + μ Mset) + μ Cneg := by
            gcongr
            exact measure_union_le _ _
        _ ≤ ((μ ({0} : Set _) + μ Cpos) + μ Mset) + μ Cneg := by
            gcongr
            exact measure_union_le _ _
    rw [hμ_zero, zero_add] at hsub1
    have hsub2 : μ.real Set.univ ≤ (μ Cpos).toReal + (μ Mset).toReal + (μ Cneg).toReal := by
      have hne1 : μ Cpos + μ Mset ≠ ⊤ := ENNReal.add_ne_top.mpr
        ⟨measure_ne_top _ _, measure_ne_top _ _⟩
      have hne2 : μ Cpos + μ Mset + μ Cneg ≠ ⊤ := ENNReal.add_ne_top.mpr
        ⟨hne1, measure_ne_top _ _⟩
      have h := ENNReal.toReal_mono hne2 hsub1
      rw [ENNReal.toReal_add hne1 (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
      exact h
    rw [hμ_univ] at hsub2
    linarith
  let Sk (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
    (matAct (slTwoDiag k)⁻¹.1ᵀ) ⁻¹' Mset
  have hSk_char : ∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2)),
      q ∈ Sk k → 0 < |q 1| ∧ (16 : ℝ) ^ k * |q 1| ≤ 2 * |q 0| ∧
        |q 0| ≤ 2 * (16 : ℝ) ^ k * |q 1| := fun k q hq ↦ by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    obtain ⟨h0, h1⟩ := act_diag_inv k q
    rcases hq with ⟨hne, hle1, hle2⟩
    rw [h0, h1, abs_mul, abs_mul, abs_of_pos h4pos, abs_of_pos (inv_pos.mpr h4pos)] at hle1 hle2
    have h16 : (4 : ℝ) ^ k * (4 : ℝ) ^ k = (16 : ℝ) ^ k := by
      rw [← mul_pow]
      norm_num
    have hA : (16 : ℝ) ^ k * |q 1| ≤ 2 * |q 0| := by
      have hm := mul_le_mul_of_nonneg_left hle1 h4pos.le
      calc (16 : ℝ) ^ k * |q 1| = (4 : ℝ) ^ k * ((4 : ℝ) ^ k * |q 1|) := by
            rw [← mul_assoc, h16]
        _ ≤ (4 : ℝ) ^ k * (2 * (((4 : ℝ) ^ k)⁻¹ * |q 0|)) := hm
        _ = 2 * |q 0| := by field_simp [h4pos.ne']
    have hB : |q 0| ≤ 2 * (16 : ℝ) ^ k * |q 1| := by
      have hm := mul_le_mul_of_nonneg_left hle2 h4pos.le
      calc |q 0| = (4 : ℝ) ^ k * (((4 : ℝ) ^ k)⁻¹ * |q 0|) := by field_simp [h4pos.ne']
        _ ≤ (4 : ℝ) ^ k * (2 * ((4 : ℝ) ^ k * |q 1|)) := hm
        _ = 2 * (16 : ℝ) ^ k * |q 1| := by
            rw [← h16]
            ring
    have hq1_pos : 0 < |q 1| := by
      by_contra hle0
      have hq1z : q 1 = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp hle0) (abs_nonneg _))
      rw [hq1z, abs_zero, mul_zero] at hB
      have hq0z : q 0 = 0 := abs_eq_zero.mp (le_antisymm hB (abs_nonneg _))
      apply hne
      ext i
      fin_cases i
      · change matAct (slTwoDiag k)⁻¹.1ᵀ q 0 = 0
        rw [h0, hq0z, mul_zero]
      · change matAct (slTwoDiag k)⁻¹.1ᵀ q 1 = 0
        rw [h1, hq1z, mul_zero]
    exact ⟨hq1_pos, hA, hB⟩
  have hSk_disj : ∀ {a b : ℕ}, a < b → Disjoint (Sk a) (Sk b) := fun {a b} hab ↦ by
    rw [Set.disjoint_left]
    intro q ha hb
    obtain ⟨hq1, _, hUa⟩ := hSk_char a q ha
    obtain ⟨_, hLb, _⟩ := hSk_char b q hb
    have hpow : (16 : ℝ) ^ (a + 1) ≤ (16 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) hab
    have hstep : 16 * (16 : ℝ) ^ a * |q 1| ≤ (16 : ℝ) ^ b * |q 1| := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_right hpow hq1.le
    have h16pos : (0 : ℝ) < (16 : ℝ) ^ a * |q 1| := by positivity
    linarith
  have hSk_meas : ∀ k : ℕ, MeasurableSet (Sk k) := fun k ↦
    hM_meas.preimage (matAct (slTwoDiag k)⁻¹.1ᵀ).continuous.measurable
  have hS0_eq : Sk 0 = Mset := by
    ext q
    change matAct (slTwoDiag 0)⁻¹.1ᵀ q ∈ Mset ↔ q ∈ Mset
    rw [act_diag_zero]
  have hSk_sum : μ (Sk 0) + μ (Sk 1) + μ (Sk 2) + μ (Sk 3) ≤ μ Set.univ := by
    have hd01 : Disjoint (Sk 0) (Sk 1) := hSk_disj (by norm_num)
    have hd012 : Disjoint (Sk 0 ∪ Sk 1) (Sk 2) :=
      Set.disjoint_union_left.mpr ⟨hSk_disj (by norm_num), hSk_disj (by norm_num)⟩
    have hd0123 : Disjoint ((Sk 0 ∪ Sk 1) ∪ Sk 2) (Sk 3) :=
      Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨hSk_disj (by norm_num), hSk_disj (by norm_num)⟩,
          hSk_disj (by norm_num)⟩
    rw [← measure_union hd01 (hSk_meas 1),
      ← measure_union hd012 (hSk_meas 2),
      ← measure_union hd0123 (hSk_meas 3)]
    exact measure_mono (Set.subset_univ _)
  have hSk_real : (μ (Sk 0)).toReal + (μ (Sk 1)).toReal +
      (μ (Sk 2)).toReal + (μ (Sk 3)).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hSk_sum
    have hne1 : μ (Sk 0) + μ (Sk 1) ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have hne2 : μ (Sk 0) + μ (Sk 1) + μ (Sk 2) ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨hne1, measure_ne_top _ _⟩
    rw [ENNReal.toReal_add hne2 (measure_ne_top _ _),
      ENNReal.toReal_add hne1 (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    exact h.trans_eq hμ_univ
  have hS1_ge := (abs_le.mp (htv (slTwoDiag 1) (by simp) Mset hM_meas)).1
  have hS2_ge := (abs_le.mp (htv (slTwoDiag 2) (by simp) Mset hM_meas)).1
  have hS3_ge := (abs_le.mp (htv (slTwoDiag 3) (by simp) Mset hM_meas)).1
  rw [hS0_eq] at hSk_real
  linarith

/-! ### 4. Banach Property `(T)` and First-Cohomology Vanishing (`5 ≤ N`) -/

private def toContRep {G W : Type} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (π : G →* (W ≃ₗᵢ[ℝ] W)) : ContRepresentation ℝ G W :=
  ⟨{ toFun := fun g ↦ (π g).toLinearIsometry.toContinuousLinearMap
     map_one' := by
       ext v
       change π 1 v = v
       rw [map_one]
       rfl
     map_mul' := fun g h ↦ by
       ext v
       change π (g * h) v = π g (π h v)
       rw [map_mul]
       rfl }⟩

private theorem toContRep_apply {G W : Type} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (π : G →* (W ≃ₗᵢ[ℝ] W)) (g : G) (v : W) :
    toContRep π g v = π g v :=
  rfl

private theorem isUnitary_toContRep {G W : Type} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (π : G →* (W ≃ₗᵢ[ℝ] W)) : (toContRep π).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
    rw [toContRep_apply]
    exact (π g).norm_map v

private theorem isJointlyContinuous_toContRep {G W : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {π : G →* (W ≃ₗᵢ[ℝ] W)} (hπ : BanachPropertyT.IsStronglyContinuous π) :
    (toContRep π).IsJointlyContinuous := by
  rw [ContRepresentation.isJointlyContinuous_iff, continuous_iff_continuousAt]
  rintro ⟨g₀, v₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hg_cont : ContinuousAt (fun g : G ↦ π g v₀) g₀ :=
    ((BanachPropertyT.isStronglyContinuous_iff π).mp hπ v₀).continuousAt
  have hU : ∀ᶠ g in 𝓝 g₀, dist (π g v₀) (π g₀ v₀) < ε / 2 :=
    (Metric.tendsto_nhds.mp hg_cont) (ε / 2) (half_pos hε)
  have hV : ∀ᶠ v in 𝓝 v₀, dist v v₀ < ε / 2 :=
    Metric.ball_mem_nhds v₀ (half_pos hε)
  have hUV : ∀ᶠ p : G × W in 𝓝 (g₀, v₀),
      dist (π p.1 v₀) (π g₀ v₀) < ε / 2 ∧ dist p.2 v₀ < ε / 2 := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU hV
  filter_upwards [hUV] with p hp
  rcases p with ⟨g, v⟩
  rcases hp with ⟨hg, hv⟩
  change dist (toContRep π g v) (toContRep π g₀ v₀) < ε
  rw [toContRep_apply, toContRep_apply]
  rw [dist_eq_norm] at hg hv ⊢
  calc ‖π g v - π g₀ v₀‖
      = ‖π g (v - v₀) + (π g v₀ - π g₀ v₀)‖ := by
          rw [map_sub]
          abel_nf
    _ ≤ ‖π g (v - v₀)‖ + ‖π g v₀ - π g₀ v₀‖ := norm_add_le _ _
    _ = ‖v - v₀‖ + ‖π g v₀ - π g₀ v₀‖ := by rw [(π g).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hv hg
    _ = ε := add_halves ε

/-- **Banach property `(T)` on real Hilbert spaces for `SL(N, 𝕜)` (`3 ≤ N`)**: every real Hilbert
space `W` satisfies `BanachPropertyT.HasBanachPropertyT (SL(N, 𝕜)) W`
(`\label{thm:gs-kfg-propt}`). -/
theorem banach_prop_sl {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] :
    BanachPropertyT.HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin N) 𝕜) W := by
  rw [BanachPropertyT.hasBanachPropertyT_iff]
  intro π hπ hAIV
  let ρ := toContRep π
  have hunit : ρ.IsUnitary := isUnitary_toContRep π
  have hsc : ρ.IsJointlyContinuous := isJointlyContinuous_toContRep hπ
  have hinv_eq : NormedSpace.invariantSubmodule π = ρ.invariants := by
    ext v
    rw [NormedSpace.mem_invariantSubmodule_iff, ContRepresentation.mem_invariants]
    rfl
  let I := ρ.invariants
  have _ : CompleteSpace ↥Iᗮ := (Submodule.isClosed_orthogonal I).completeSpace_coe
  let ρ0 := hunit.invariantsOrthogonal
  have hsc0 : ρ0.IsJointlyContinuous := by
    rw [ContRepresentation.isJointlyContinuous_iff,
      Topology.IsInducing.subtypeVal.continuous_iff]
    change Continuous fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × ↥Iᗮ ↦ (ρ0 p.1 p.2).1
    have hfun : (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × ↥Iᗮ ↦ (ρ0 p.1 p.2).1) =
        fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × ↥Iᗮ ↦ ρ p.1 p.2.1 :=
      funext fun ⟨g, v⟩ ↦ ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply hunit g v
    rw [hfun]
    exact (ContRepresentation.isJointlyContinuous_iff.mp hsc).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hinv0 : ρ0.invariants = ⊥ := hunit.invariants_invariantsOrthogonal
  obtain ⟨q, hq_norm, hq_disp⟩ :=
    (BanachPropertyT.hasAlmostInvariantVectors_iff _).mp hAIV
      (kazhdanSet (𝕜 := 𝕜) hN : Set _) (kazhdanSet (𝕜 := 𝕜) hN).finite_toSet.isCompact
      (1 / 120 : ℝ) (by norm_num)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hclosedI : IsClosed (I : Set W) := by
    dsimp only [I]
    rw [← hinv_eq]
    exact NormedSpace.isClosed_invariantSubmodule π
  have _ : CompleteSpace ↥I := hclosedI.completeSpace_coe
  let P := I.starProjection
  let w : ↥Iᗮ := ⟨v - P v, I.sub_starProjection_mem_orthogonal v⟩
  have hP_comm : ∀ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, ∀ u : W, P (ρ g u) = ρ g (P u) :=
    fun g u ↦ hunit.starProjection_apply_comm (fun g' x hx g'' ↦ by
      rw [← rep_mul_apply, hx (g'' * g'), hx g']) g u
  have hq_norm_orth : ∀ x : W,
      ‖(Submodule.Quotient.mk x : W ⧸ NormedSpace.invariantSubmodule π)‖ = ‖x - P x‖ := fun x ↦ by
    refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    · have hmk : (Submodule.Quotient.mk x : W ⧸ NormedSpace.invariantSubmodule π) =
          Submodule.Quotient.mk (x - P x) := by
        rw [Submodule.Quotient.eq, hinv_eq]
        have heq : x - (x - P x) = P x := by abel
        rw [heq]
        exact I.starProjection_apply_mem x
      rw [hmk]
      exact Submodule.Quotient.norm_mk_le _ (x - P x)
    · obtain ⟨u, hu_eq, hu_lt⟩ := Submodule.Quotient.norm_mk_lt
        (Submodule.Quotient.mk x : W ⧸ NormedSpace.invariantSubmodule π) hδ
      have hdiff_I : u - x ∈ I := by
        dsimp only [I]
        rw [← hinv_eq, ← Submodule.Quotient.eq]
        exact hu_eq
      have horth : inner ℝ (x - P x) (P x + (u - x)) = 0 := by
        have hmem : P x + (u - x) ∈ I := I.add_mem (I.starProjection_apply_mem x) hdiff_I
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal I (x - P x)).mp
          (I.sub_starProjection_mem_orthogonal x) _ hmem
      have hpyth : ‖u‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P x + (u - x)‖ ^ 2 := by
        have hsp : u = (x - P x) + (P x + (u - x)) := by abel
        conv_lhs => rw [hsp]
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      have hle : ‖x - P x‖ ≤ ‖u‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖P x + (u - x)‖])
      exact hle.trans hu_lt.le
  have hq_eq_w : ‖(Submodule.Quotient.mk v : W ⧸ NormedSpace.invariantSubmodule π)‖ = ‖w‖ :=
    hq_norm_orth v
  have hw_norm : ‖w‖ = 1 := hq_eq_w.symm.trans hq_norm
  have hw_disp : ∀ g ∈ kazhdanSet (𝕜 := 𝕜) hN, ‖ρ0 g w - w‖ ≤ (1 / 120 : ℝ) := fun g hg ↦ by
    have h1 := hq_disp g hg
    have hq_norm_eq : ‖BanachPropertyT.quotientRep π g (Submodule.Quotient.mk v) -
        Submodule.Quotient.mk v‖ = ‖ρ0 g w - w‖ := by
      rw [BanachPropertyT.quotientRep_mk, ← Submodule.Quotient.mk_sub, hq_norm_orth]
      have hdiff : ((ρ0 g w - w : ↥Iᗮ) : W) = (π g v - v) - P (π g v - v) := by
        rw [Submodule.coe_sub, ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply]
        change ρ g (v - P v) - (v - P v) = ρ g v - v - P (ρ g v - v)
        rw [map_sub, map_sub, hP_comm]
        abel
      rw [← hdiff]
      rfl
    rw [hq_norm_eq] at h1
    exact h1.le
  have hgap := kazhdan_set_gap hN (hunit.isUnitary_invariantsOrthogonal) hsc0 hinv0 w
    (1 / 120 : ℝ) (by norm_num) hw_disp
  rw [hw_norm] at hgap
  norm_num at hgap

/-- **First-cohomology vanishing and Kazhdan gap for `SL(N, 𝕜)` (`5 ≤ N`)**: proves the complete
`firstVanish` field of `HasFactorVanish (SL(N, 𝕜))` (`\label{thm:gs-kfg-first}`). -/
theorem first_vanish_sl {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 5 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥) :
    (∃ (K : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜)) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
        ∀ (w : W) (M : ℝ), 0 ≤ M → (∀ g ∈ K, ‖ρ g w - w‖ ≤ M) → ‖w‖ ≤ C * M) ∧
      ∀ (u : Matrix.SpecialLinearGroup (Fin N) 𝕜 → W),
        Continuous u → IsCrossedHom ρ u → ∃ w : W, ∀ g, u g = ρ g w - w := by
  have hN3 : 3 ≤ N := by omega
  refine ⟨⟨(kazhdanSet (𝕜 := 𝕜) hN3 : Set _), 60,
    (kazhdanSet (𝕜 := 𝕜) hN3).finite_toSet.isCompact, by norm_num,
    fun w M hM hdisp ↦ kazhdan_set_gap hN3 hunit hsc hinv w M hM hdisp⟩, ?_⟩
  intro u hu_cont hu_coc
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  have hm3 : 3 ≤ m := by omega
  have hT : BanachPropertyT.HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin m) 𝕜) W :=
    banach_prop_sl hm3 W
  have hBG :=
    BanachPropertyT.isBoundedlyGeneratedBy_elementarySubgroupRing_of_field (m + 2) (K := 𝕜)
  have hFF : BanachPropertyT.HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (m + 2)) 𝕜) W :=
    BanachPropertyT.hasBanachPropertyFF_sln_add_two_of_isBoundedlyGeneratedBy hm3 hBG hT
  have hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ W) :=
    (NormedSpace.isSuperReflexive_of_uniformConvexSpace W).surjective_inclusionInDoubleDual
  have hF : BanachPropertyT.HasBanachPropertyF (Matrix.SpecialLinearGroup (Fin (m + 2)) 𝕜) W :=
    hFF.hasBanachPropertyF hRefl
  let π : Matrix.SpecialLinearGroup (Fin (m + 2)) 𝕜 →* (W ≃ₗᵢ[ℝ] W) :=
    { toFun := fun g ↦
        { toLinearMap := (ρ g).toLinearMap
          invFun := ρ g⁻¹
          left_inv := fun v ↦ by
            change ρ g⁻¹ (ρ g v) = v
            rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply]
          right_inv := fun v ↦ by
            change ρ g (ρ g⁻¹ v) = v
            rw [← rep_mul_apply, mul_inv_cancel, rep_one_apply]
          norm_map' := fun v ↦ hunit.norm_map g v }
      map_one' := LinearIsometryEquiv.ext fun v ↦ by
        change ρ 1 v = v
        rw [rep_one_apply]
      map_mul' := fun g h ↦ LinearIsometryEquiv.ext fun v ↦ by
        change ρ (g * h) v = ρ g (ρ h v)
        rw [rep_mul_apply] }
  let aff := AffineIsometryEquiv.ofLinearCocycle π u (fun g h ↦ (hu_coc g h).trans (add_comm _ _))
  have haff_cont : BanachPropertyT.IsStronglyContinuousAffine aff :=
    (BanachPropertyT.isStronglyContinuousAffine_iff_linearPart_cocycle aff).mpr
      ⟨by
        rw [AffineIsometryEquiv.linearPart_ofLinearCocycle,
          BanachPropertyT.isStronglyContinuous_iff]
        intro v
        exact hsc.continuous_apply v,
       by
        rw [AffineIsometryEquiv.cocycle_ofLinearCocycle]
        exact hu_cont⟩
  obtain ⟨x, hx⟩ := BanachPropertyT.hasBanachPropertyF_iff.mp hF aff haff_cont
  refine ⟨-x, fun g ↦ ?_⟩
  have hgx := hx g
  rw [AffineIsometryEquiv.apply_eq, AffineIsometryEquiv.linearPart_ofLinearCocycle,
    AffineIsometryEquiv.cocycle_ofLinearCocycle] at hgx
  change ρ g x + u g = x at hgx
  rw [map_neg]
  calc u g = x - ρ g x := eq_sub_of_add_eq' hgx
    _ = -ρ g x - -x := by abel

/-! ### 5. Concrete Ground Realization -/

/-- Ground witness exercising `hom_trivial_sl` and `banach_prop_sl` on `SL(3, ℝ)` and `SL(3, ℂ)`
(`\label{prop:gs-kfg-ground}`). -/
theorem ground_kazhdan_gap :
    BanachPropertyT.HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ ∧
      BanachPropertyT.HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin 3) ℂ) ℝ :=
  ⟨banach_prop_sl (by norm_num) ℝ, banach_prop_sl (by norm_num) ℝ⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.KazhdanFactorGap
