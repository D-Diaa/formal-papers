/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.TakagiFunction
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Decay

/-!
# Bluhm Smooth Bump-Convolution Generators, Periodization, and Non-Negative Fourier Duals

This module develops the reusable Fourier-analytic infrastructure for Bluhm-type smooth positive
kernels localized near the integers, extending `Real.distToInt` from
`PaperLib.Analysis.Convex.TakagiFunction`:

1. **Nearest-integer distance extensions (`Real.distToInt`)**: variational characterization
   `Real.distToInt x = ⨅ m : ℤ, |x - m|` (`Real.distToInt_eq_iInf`), existence of an integer
   minimizer (`Real.exists_abs_sub_eq_distToInt_le`), pointwise bound `Real.distToInt_le_abs_sub`,
   equivalences `Real.distToInt_le_iff` and `Real.lt_distToInt_iff`, and exact identification
   `Real.distToInt x = |x - m|` whenever `|x - m| ≤ 1 / 2`.
2. **Smooth even unit-mass bump and autoconvolution**: a canonical smooth, even, non-negative,
   unit-integral bump `Fourier.bluhmBump` supported in `[-1 / 8, 1 / 8]`, and its autoconvolution
   `Fourier.bluhmGenerator = bluhmBump ⋆ bluhmBump`, which is smooth (`ContDiff ℝ ∞`), even,
   non-negative, strictly positive at `0`, unit-integral (`∫ bluhmGenerator = 1`), and supported in
   `[-1 / 4, 1 / 4]`, with real non-negative Fourier transform `𝓕 bluhmGenerator = (𝓕 bluhmBump)^2`.
3. **Non-negative Schwartz Fourier dual**: `Fourier.bluhmGeneratorFourier`, defined as the real
   part of `𝓕 bluhmGenerator`, satisfying `bluhmGeneratorFourier 0 = 1`, non-negativity, evenness,
   `ContDiff ℝ ∞`, rapid Schwartz decay `(1 + |ξ|) ^ k * |bluhmGeneratorFourier ξ| ≤ C`, weighted
   `L¹(ℝ)` integrability and `ℓ¹(ℤ)` summability, and Fourier inversion back to `bluhmGenerator`
   supported in `[-1 / 4, 1 / 4]`.
4. **1-periodization and Poisson summation**: `Fourier.bluhmGeneratorPeriodization x =
   ∑' m : ℤ, bluhmGenerator (x + m)`, proved equal to `bluhmGenerator (x - round x)` everywhere,
   hence smooth (`ContDiff ℝ ∞`), `1`-periodic, even, non-negative, strictly positive at integers,
   supported in `{x : ℝ | Real.distToInt x ≤ 1 / 4}`, of unit period integral, with Fourier
   coefficients equal to `bluhmGeneratorFourier n ≥ 0`, exact Poisson cosine/exponential series, and
   general-radius (`0 < δ` / `0 < δ < 1 / 2`) existential packages plus concrete sharpness
   witnesses.

## Main declarations

* `Real.distToInt_le_abs_sub`, `Real.distToInt_le_iff`, `Real.lt_distToInt_iff`,
  `Real.distToInt_eq_iInf`, `Real.exists_abs_sub_eq_distToInt_le`,
  `Real.distToInt_eq_abs_sub_of_abs_sub_le_half`, `Real.distToInt_eq_abs_of_abs_le_half`:
  variational and local characterizations of `Real.distToInt`.
* `Fourier.bluhmBump`, `Fourier.bluhmGenerator`, `Fourier.bluhmGeneratorFourier`,
  `Fourier.bluhmGeneratorPeriodization`: canonical Bluhm bump, autoconvolution, Fourier dual, and
  `1`-periodization.
* `Fourier.bluhmGeneratorFourier_decay`, `Fourier.fourier_bluhmGeneratorFourier_eq`,
  `Fourier.bluhmGeneratorPeriodization_eq_sub_round`,
  `Fourier.tsupport_bluhmGeneratorPeriodization_subset`,
  `Fourier.fourierCoeff_lift_bluhmGeneratorPeriodization`,
  `Fourier.hasSum_bluhmGeneratorPeriodization_fourier`,
  `Fourier.bluhmGeneratorPeriodization_eq_tsum_cos`: rapid decay, Fourier inversion, localization
  to `{x | Real.distToInt x ≤ 1 / 4}`, and Poisson summation.
* `Fourier.exists_bluhm_fourier_pair`, `Fourier.exists_bluhm_periodic_generator`: general-radius
  Bluhm Fourier-pair and periodic-generator existence theorems.
* `Fourier.bluhmGeneratorPeriodization_half_eq_zero`,
  `Fourier.bluhmGeneratorPeriodization_third_eq_zero`,
  `Fourier.exists_pos_lower_bound_bluhmGeneratorPeriodization`,
  `Fourier.exists_ne_zero_bluhmGeneratorFourier_pos`: positive and sharpness witnesses.
-/

public section

noncomputable section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff Convolution FourierTransform SchwartzMap Topology

/-! ### 1. Variational and Local Properties of `Real.distToInt` -/

namespace Real

/-- The nearest-integer distance `Real.distToInt x` is bounded above by `|x - m|` for every
integer `m`. -/
theorem distToInt_le_abs_sub (x : ℝ) (m : ℤ) : distToInt x ≤ |x - (m : ℝ)| := by
  rw [distToInt_def]
  exact round_le x m

/-- `Real.distToInt x ≤ r` holds if and only if some integer `m` satisfies `|x - m| ≤ r`. -/
theorem distToInt_le_iff {x r : ℝ} : distToInt x ≤ r ↔ ∃ m : ℤ, |x - (m : ℝ)| ≤ r := by
  refine ⟨fun h ↦ ⟨round x, ?_⟩, fun ⟨m, hm⟩ ↦ (distToInt_le_abs_sub x m).trans hm⟩
  rwa [← distToInt_def]

/-- `r < Real.distToInt x` holds if and only if every integer `m` satisfies `r < |x - m|`. -/
theorem lt_distToInt_iff {x r : ℝ} : r < distToInt x ↔ ∀ m : ℤ, r < |x - (m : ℝ)| := by
  rw [← not_le, distToInt_le_iff]
  simp only [not_exists, not_le]

/-- Variational characterization of the nearest-integer distance as an infimum over `ℤ`. -/
theorem distToInt_eq_iInf (x : ℝ) : distToInt x = ⨅ m : ℤ, |x - (m : ℝ)| := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun m ↦ distToInt_le_abs_sub x m
  · have hbdd : BddBelow (Set.range fun m : ℤ ↦ |x - (m : ℝ)|) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
    simpa only [← distToInt_def] using ciInf_le hbdd (round x)

/-- Every real number `x` admits an integer minimizer `m` attaining `|x - m| = Real.distToInt x`. -/
theorem exists_abs_sub_eq_distToInt_le (x : ℝ) :
    ∃ m : ℤ, |x - (m : ℝ)| = distToInt x ∧ ∀ n : ℤ, |x - (m : ℝ)| ≤ |x - (n : ℝ)| := by
  refine ⟨round x, (distToInt_def x).symm, fun n ↦ ?_⟩
  rw [← distToInt_def]
  exact distToInt_le_abs_sub x n

/-- Whenever `|x - m| ≤ 1 / 2` for an integer `m`, the nearest-integer distance equals
`|x - m|`. -/
theorem distToInt_eq_abs_sub_of_abs_sub_le_half {x : ℝ} {m : ℤ} (hx : |x - (m : ℝ)| ≤ 1 / 2) :
    distToInt x = |x - (m : ℝ)| := by
  refine le_antisymm (distToInt_le_abs_sub x m) ?_
  rw [distToInt_def]
  by_cases h : round x = m
  · rw [h]
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - m| := by
      have hint : (1 : ℤ) ≤ |round x - m| := Int.one_le_abs (sub_ne_zero.mpr h)
      exact_mod_cast hint
    have htri : |(round x : ℝ) - m| ≤ |x - (round x : ℝ)| + |x - (m : ℝ)| := by
      calc |(round x : ℝ) - m| = |(x - m) - (x - round x)| := by ring_nf
        _ ≤ |x - m| + |x - round x| := abs_sub _ _
        _ = |x - round x| + |x - m| := add_comm _ _
    linarith

/-- Whenever `|x| ≤ 1 / 2`, the nearest-integer distance `Real.distToInt x` equals `|x|`. -/
theorem distToInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distToInt x = |x| := by
  simpa using distToInt_eq_abs_sub_of_abs_sub_le_half (x := x) (m := 0) (by simpa using hx)

end Real

/-! ### 2. Private Decay, Integrability, Summability, and Periodization Helpers -/

namespace Fourier

private lemma fourier_ofReal_zero_eq (f : ℝ → ℝ) :
    𝓕 (fun x : ℝ ↦ (f x : ℂ)) 0 = ((∫ x : ℝ, f x : ℝ) : ℂ) := by
  simp only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  exact integral_ofReal

private lemma integrable_of_decay_sq {f : ℝ → ℝ} (hf_cont : Continuous f)
    {C : ℝ} (hC : ∀ x : ℝ, (1 + |x|) ^ 2 * |f x| ≤ C) :
    Integrable f := by
  have hC0 : 0 ≤ C := (mul_nonneg (by positivity) (abs_nonneg (f 0))).trans (hC 0)
  refine (integrable_inv_one_add_sq.const_mul (2 * C)).mono'
    hf_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hden : 1 + x ^ 2 ≤ 2 * (1 + |x|) ^ 2 := by
    have hsq : (1 + |x|) ^ 2 = 1 + 2 * |x| + x ^ 2 := by rw [add_sq, sq_abs]; ring
    nlinarith [abs_nonneg x]
  have h1 : 0 < (1 + |x|) ^ 2 := sq_pos_of_pos (by linarith [abs_nonneg x])
  have h2 : 0 < 1 + x ^ 2 := by positivity
  calc |f x| = ((1 + |x|) ^ 2 * |f x|) * ((1 + |x|) ^ 2)⁻¹ := by field_simp [h1.ne']
    _ ≤ C * ((1 + |x|) ^ 2)⁻¹ := by gcongr; exact hC x
    _ ≤ C * (2 * (1 + x ^ 2)⁻¹) := by
        gcongr
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ h1 h2]
        linarith
    _ = 2 * C * (1 + x ^ 2)⁻¹ := by ring

private lemma summable_int_of_decay_sq {f : ℤ → ℝ} (hf_nn : ∀ n : ℤ, 0 ≤ f n)
    {C : ℝ} (hCpos : 0 ≤ C) (hC : ∀ n : ℤ, (1 + |(n : ℝ)|) ^ 2 * f n ≤ C) :
    Summable f := by
  let δ₀ : ℤ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hδ₀ : Summable δ₀ :=
    (hasSum_single (0 : ℤ) (fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn)).summable
  have hmaj : Summable (fun n : ℤ ↦ C * (|(n : ℝ)| ^ (-2 : ℝ) + δ₀ n)) :=
    ((Real.summable_abs_int_rpow one_lt_two).add hδ₀).mul_left C
  refine hmaj.of_nonneg_of_le hf_nn fun n ↦ ?_
  have h1 : 0 < (1 + |(n : ℝ)|) ^ 2 := sq_pos_of_pos (by linarith [abs_nonneg (n : ℝ)])
  have hterm : f n ≤ C * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
    calc f n = ((1 + |(n : ℝ)|) ^ 2 * f n) * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by field_simp [h1.ne']
      _ ≤ C * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by gcongr; exact hC n
  refine hterm.trans (mul_le_mul_of_nonneg_left ?_ hCpos)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [δ₀]
  · have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hsq : |(n : ℝ)| ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (n : ℝ)]
    have hinv : ((1 + |(n : ℝ)|) ^ 2)⁻¹ ≤ (|(n : ℝ)| ^ 2)⁻¹ :=
      (inv_le_inv₀ h1 (sq_pos_of_pos hn_pos)).mpr hsq
    simpa [δ₀, hn, Real.rpow_neg (abs_nonneg _), Real.rpow_two] using hinv

private lemma contDiff_periodization_of_tsupport {g : ℝ → ℝ} (hg_sm : ContDiff ℝ ∞ g)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∑' m : ℤ, g (x + m)) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  let S : Finset ℤ := Finset.Icc ⌊-x₀ - 1⌋ ⌈-x₀ + 1⌉
  have hagree : ∀ x ∈ Metric.ball x₀ (1 / 4 : ℝ),
      (∑' m : ℤ, g (x + m)) = ∑ m ∈ S, g (x + m) := by
    intro x hx
    refine tsum_eq_sum fun m hm ↦ hg_zero _ ?_
    have hnot : m < ⌊-x₀ - 1⌋ ∨ ⌈-x₀ + 1⌉ < m := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      exact hm
    have hdx : |x - x₀| < 1 / 4 := by simpa [Real.dist_eq] using hx
    have hxm : 1 < |x₀ + m| := by
      rcases hnot with hlt | hgt
      · have hm_le : (m : ℝ) ≤ (⌊-x₀ - 1⌋ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have hfl : (⌊-x₀ - 1⌋ : ℝ) ≤ -x₀ - 1 := Int.floor_le _
        rw [abs_of_neg (by linarith)]; linarith
      · have hm_ge : (⌈-x₀ + 1⌉ : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
        have hcl : -x₀ + 1 ≤ (⌈-x₀ + 1⌉ : ℝ) := Int.le_ceil _
        rw [abs_of_pos (by linarith)]; linarith
    have htri := abs_sub_abs_le_abs_sub (x₀ + m) (x₀ - x)
    rw [show (x₀ + m) - (x₀ - x) = x + m by ring, abs_sub_comm] at htri
    linarith
  have hsum_sm : ContDiff ℝ ∞ (fun x : ℝ ↦ ∑ m ∈ S, g (x + m)) :=
    ContDiff.sum fun m _ ↦ hg_sm.comp (contDiff_id.add contDiff_const)
  exact (hsum_sm.contDiffAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x₀ (by norm_num)) hagree)

private lemma periodize_add_eq_zero_of_ne_neg_round {g : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0) {x : ℝ} {m : ℤ} (hm : m ≠ -round x) :
    g (x + m) = 0 := by
  refine hg_zero _ ?_
  have hne : m + round x ≠ 0 := by omega
  have hge1 : (1 : ℝ) ≤ |((m + round x : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hr : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have htri := abs_sub_abs_le_abs_sub ((m + round x : ℤ) : ℝ) (-(x - (round x : ℝ)))
  have heq : ((m + round x : ℤ) : ℝ) - (-(x - (round x : ℝ))) = x + (m : ℝ) := by
    push_cast; ring
  rw [heq, abs_neg] at htri
  linarith

private lemma periodize_eq_sub_round {g : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0) (x : ℝ) :
    (∑' m : ℤ, g (x + m)) = g (x - round x) := by
  rw [tsum_eq_single (-round x) fun m hm ↦ periodize_add_eq_zero_of_ne_neg_round hδ1 hg_zero hm]
  congr 1; push_cast; ring

private lemma periodize_eq_of_abs_sub_le_half {g : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0) {x : ℝ} {m : ℤ} (hx : |x - (m : ℝ)| ≤ 1 / 2) :
    (∑' k : ℤ, g (x + k)) = g (x - m) := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · rw [tsum_eq_single (-m)]
    · congr 1; push_cast; ring
    · intro k hk
      refine hg_zero _ ?_
      have hne : k + m ≠ 0 := by omega
      have hge1 : (1 : ℝ) ≤ |((k + m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have htri := abs_sub_abs_le_abs_sub ((k + m : ℤ) : ℝ) (-(x - (m : ℝ)))
      have heq' : ((k + m : ℤ) : ℝ) - (-(x - (m : ℝ))) = x + (k : ℝ) := by push_cast; ring
      rw [heq', abs_neg] at htri
      linarith
  · have hdist : Real.distToInt x = 1 / 2 := by
      rw [Real.distToInt_eq_abs_sub_of_abs_sub_le_half hx, heq]
    rw [periodize_eq_sub_round hδ1 hg_zero,
      hg_zero _ (by rw [← Real.distToInt_def, hdist]; linarith),
      hg_zero _ (by rw [heq]; linarith)]

private lemma periodize_hasSum {g : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0) (x : ℝ) :
    HasSum (fun m : ℤ ↦ g (x + m)) (∑' m : ℤ, g (x + m)) := by
  rw [periodize_eq_sub_round hδ1 hg_zero]
  have hsingle : g (x - round x) = g (x + ((-round x : ℤ) : ℝ)) := by congr 1; push_cast; ring
  rw [hsingle]
  exact hasSum_single (-round x) fun m hm ↦ periodize_add_eq_zero_of_ne_neg_round hδ1 hg_zero hm

private lemma periodize_periodic {g : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0) :
    Function.Periodic (fun x : ℝ ↦ ∑' m : ℤ, g (x + m)) 1 := by
  intro x
  dsimp only
  rw [periodize_eq_sub_round hδ1 hg_zero, periodize_eq_sub_round hδ1 hg_zero,
    show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, round_add_intCast]
  congr 1; push_cast; ring

private lemma periodize_neg {g : ℝ → ℝ} (hg_ev : ∀ x : ℝ, g (-x) = g x) (x : ℝ) :
    (∑' m : ℤ, g (-x + m)) = ∑' m : ℤ, g (x + m) := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [← hg_ev]
  congr 1; ring

private lemma periodize_intervalIntegral {g : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0) (hg_int : ∫ x : ℝ, g x = 1) (a : ℝ) :
    ∫ x in a..(a + 1), (∑' m : ℤ, g (x + m)) = 1 := by
  have hshift := (periodize_periodic hδ1 hg_zero).intervalIntegral_add_eq a (-1 / 2)
  rw [hshift, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2), (∑' m : ℤ, g (x + m)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), g x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), Set.mem_Icc] at hx
    simpa using periodize_eq_of_abs_sub_le_half hδ1 hg_zero (m := 0)
      (by simpa using abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  rw [hcongr, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hg_int
  · intro x hx
    refine hg_zero _ ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

private lemma periodize_hasSum_fourier {g h : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hg_sm : ContDiff ℝ ∞ g) (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0)
    (hFg : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ = (h ξ : ℂ))
    (hh_nn : ∀ n : ℤ, 0 ≤ h n) (hh_sum : Summable fun n : ℤ ↦ h n) (x : ℝ) :
    HasSum (fun n : ℤ ↦ (h n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x))
      ((∑' m : ℤ, g (x + m) : ℝ) : ℂ) := by
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ))
      fun y hy ↦ abs_le.mp (le_of_not_gt fun hgt ↦ hy (hg_zero y hgt.le))
  let gS : 𝓢(ℝ, ℂ) :=
    (hg_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_sm)
  have hpois := SchwartzMap.tsum_eq_tsum_fourier gS x
  have hlhs : (∑' n : ℤ, gS (x + n)) = ((∑' m : ℤ, g (x + m) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasSum (periodize_hasSum hδ1 hg_zero x)).tsum_eq
  have hrhs : ∀ n : ℤ,
      𝓕 gS n * fourier n (x : UnitAddCircle) =
        (h n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x) := fun n ↦ by
    rw [SchwartzMap.fourier_coe]
    change 𝓕 (fun y : ℝ ↦ (g y : ℂ)) n * fourier n (x : UnitAddCircle) = _
    rw [hFg n, fourier_coe_apply, Complex.ofReal_one, div_one]
  simp_rw [hlhs, hrhs] at hpois
  have hsum : Summable (fun n : ℤ ↦
      (h n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x)) := by
    refine Summable.of_norm ?_
    have hnorm : ∀ n : ℤ, ‖Complex.exp (2 * Real.pi * Complex.I * n * x)‖ = 1 := fun n ↦ by
      rw [show (2 * Real.pi * Complex.I * n * x : ℂ) =
          ((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp_rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh_nn _)]
    exact hh_sum
  rw [hpois]
  exact hsum.hasSum

private lemma periodize_eq_tsum_cos {g h : ℝ → ℝ} {δ : ℝ} (hδ1 : δ < 1 / 2)
    (hg_sm : ContDiff ℝ ∞ g) (hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0)
    (hFg : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ = (h ξ : ℂ))
    (hh_nn : ∀ n : ℤ, 0 ≤ h n) (hh_sum : Summable fun n : ℤ ↦ h n) (x : ℝ) :
    (∑' m : ℤ, g (x + m)) = ∑' n : ℤ, h n * Real.cos (2 * Real.pi * n * x) := by
  have hsum := Complex.reCLM.hasSum
    (periodize_hasSum_fourier hδ1 hg_sm hg_zero hFg hh_nn hh_sum x)
  have hterm : ∀ n : ℤ,
      Complex.reCLM ((h n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x)) =
        h n * Real.cos (2 * Real.pi * n * x) := fun n ↦ by
    rw [Complex.reCLM_apply, show (2 * Real.pi * Complex.I * n * x : ℂ) =
      ((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp_rw [hterm] at hsum
  exact hsum.tsum_eq.symm

/-! ### 3. Canonical Smooth Even Bump `Fourier.bluhmBump` -/

section BluhmBump

private def bluhmRawBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Canonical smooth, even, non-negative, unit-integral bump function on `ℝ` supported on
`(-1 / 8, 1 / 8)`. -/
def bluhmBump : ℝ → ℝ := bluhmRawBump.normed volume

/-- `Fourier.bluhmBump` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_bluhmBump : ContDiff ℝ ∞ bluhmBump :=
  bluhmRawBump.contDiff_normed

/-- `Fourier.bluhmBump` is continuous on `ℝ`. -/
theorem continuous_bluhmBump : Continuous bluhmBump :=
  bluhmRawBump.continuous_normed

/-- `Fourier.bluhmBump` is everywhere non-negative. -/
theorem bluhmBump_nonneg (x : ℝ) : 0 ≤ bluhmBump x :=
  bluhmRawBump.nonneg_normed x

/-- `Fourier.bluhmBump` is even. -/
@[simp, grind =]
theorem bluhmBump_neg (x : ℝ) : bluhmBump (-x) = bluhmBump x :=
  bluhmRawBump.normed_neg x

/-- `Fourier.bluhmBump` is strictly positive at `0`. -/
theorem bluhmBump_zero_pos : 0 < bluhmBump 0 := by
  change 0 < bluhmRawBump.normed volume 0
  rw [bluhmRawBump.normed_def,
    bluhmRawBump.one_of_mem_closedBall (Metric.mem_closedBall_self bluhmRawBump.rIn_pos.le)]
  exact div_pos zero_lt_one (bluhmRawBump.integral_pos (μ := volume))

/-- The open support of `Fourier.bluhmBump` is `(-1 / 8, 1 / 8)`. -/
theorem support_bluhmBump :
    Function.support bluhmBump = Set.Ioo (-(1 / 8 : ℝ)) (1 / 8) := by
  change Function.support (bluhmRawBump.normed volume) = _
  rw [bluhmRawBump.support_normed_eq (μ := volume), Real.ball_eq_Ioo, zero_sub, zero_add]
  rfl

/-- The topological support of `Fourier.bluhmBump` is `[-1 / 8, 1 / 8]`. -/
theorem tsupport_bluhmBump :
    tsupport bluhmBump = Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
  change tsupport (bluhmRawBump.normed volume) = _
  rw [bluhmRawBump.tsupport_normed_eq (μ := volume), Real.closedBall_eq_Icc, zero_sub, zero_add]
  rfl

/-- `Fourier.bluhmBump` vanishes for `1 / 8 ≤ |x|`. -/
theorem bluhmBump_eq_zero_of_le_abs {x : ℝ} (hx : 1 / 8 ≤ |x|) : bluhmBump x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support bluhmBump := hne
  rw [support_bluhmBump, Set.mem_Ioo] at hmem
  have habs : |x| < 1 / 8 := abs_lt.mpr hmem
  linarith

/-- `Fourier.bluhmBump` has compact support. -/
theorem hasCompactSupport_bluhmBump : HasCompactSupport bluhmBump :=
  bluhmRawBump.hasCompactSupport_normed

/-- `Fourier.bluhmBump` is integrable on `ℝ`. -/
theorem integrable_bluhmBump : Integrable bluhmBump :=
  bluhmRawBump.integrable_normed

/-- `Fourier.bluhmBump` has total integral `1` on `ℝ`. -/
@[simp]
theorem integral_bluhmBump : ∫ x : ℝ, bluhmBump x = 1 :=
  bluhmRawBump.integral_normed

/-- The Fourier transform of `(bluhmBump : ℝ → ℂ)` is real-valued. -/
theorem fourier_bluhmBump_im_eq_zero (ξ : ℝ) :
    (𝓕 (fun x : ℝ ↦ (bluhmBump x : ℂ)) ξ).im = 0 :=
  TauCeti.fourier_im_eq_zero_of_map_neg_eq_conj (fun x : ℝ ↦ (bluhmBump x : ℂ))
    (fun x ↦ by simp [bluhmBump_neg]) ξ

/-- The Fourier transform of `(bluhmBump : ℝ → ℂ)` equals its real part coerced to `ℂ`. -/
theorem fourier_bluhmBump_eq_re (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (bluhmBump x : ℂ)) ξ =
      ((𝓕 (fun x : ℝ ↦ (bluhmBump x : ℂ)) ξ).re : ℂ) :=
  TauCeti.fourier_eq_re_of_map_neg_eq_conj (fun x : ℝ ↦ (bluhmBump x : ℂ))
    (fun x ↦ by simp [bluhmBump_neg]) ξ

end BluhmBump

/-! ### 4. Autoconvolution `Fourier.bluhmGenerator` -/

section BluhmGenerator

/-- The Bluhm generator: the autoconvolution `bluhmBump ⋆ bluhmBump`, which is smooth, even,
non-negative, unit-integral, strictly positive at `0`, supported in `[-1 / 4, 1 / 4]`, and has
non-negative Fourier transform. -/
@[expose] def bluhmGenerator : ℝ → ℝ :=
  bluhmBump ⋆[ContinuousLinearMap.mul ℝ ℝ] bluhmBump

/-- Autoconvolution formula for `Fourier.bluhmGenerator`. -/
theorem bluhmGenerator_eq_convolution :
    bluhmGenerator = bluhmBump ⋆[ContinuousLinearMap.mul ℝ ℝ] bluhmBump := rfl

/-- Integral definition of `Fourier.bluhmGenerator x`. -/
theorem bluhmGenerator_def (x : ℝ) :
    bluhmGenerator x = ∫ t : ℝ, bluhmBump t * bluhmBump (x - t) := rfl

/-- `Fourier.bluhmGenerator` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_bluhmGenerator : ContDiff ℝ ∞ bluhmGenerator :=
  hasCompactSupport_bluhmBump.contDiff_convolution_left _ contDiff_bluhmBump
    integrable_bluhmBump.locallyIntegrable

/-- `Fourier.bluhmGenerator` is continuous on `ℝ`. -/
theorem continuous_bluhmGenerator : Continuous bluhmGenerator :=
  contDiff_bluhmGenerator.continuous

/-- `Fourier.bluhmGenerator` is even. -/
@[simp, grind =]
theorem bluhmGenerator_neg (x : ℝ) : bluhmGenerator (-x) = bluhmGenerator x := by
  simp only [bluhmGenerator_def]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [bluhmBump_neg, show -x - -t = -(x - t) by ring, bluhmBump_neg]

/-- `Fourier.bluhmGenerator` is everywhere non-negative. -/
theorem bluhmGenerator_nonneg (x : ℝ) : 0 ≤ bluhmGenerator x :=
  integral_nonneg fun t ↦ mul_nonneg (bluhmBump_nonneg t) (bluhmBump_nonneg (x - t))

/-- `Fourier.bluhmGenerator` is strictly positive at `0`. -/
theorem bluhmGenerator_zero_pos : 0 < bluhmGenerator 0 := by
  have hpt : (fun t : ℝ ↦ bluhmBump t * bluhmBump (0 - t)) =
      fun t : ℝ ↦ bluhmBump t * bluhmBump t := by
    ext t; rw [zero_sub, bluhmBump_neg]
  rw [bluhmGenerator_def, hpt]
  have hint : Integrable (fun t : ℝ ↦ bluhmBump t * bluhmBump t) :=
    (continuous_bluhmBump.mul continuous_bluhmBump).integrable_of_hasCompactSupport
      hasCompactSupport_bluhmBump.mul_right
  rw [integral_pos_iff_support_of_nonneg (fun t ↦ mul_self_nonneg (bluhmBump t)) hint]
  refine (continuous_bluhmBump.mul continuous_bluhmBump).isOpen_support.measure_pos volume ?_
  refine ⟨0, ?_⟩
  simp only [Function.mem_support, Pi.mul_apply, ne_eq]
  exact mul_ne_zero bluhmBump_zero_pos.ne' bluhmBump_zero_pos.ne'

/-- `Fourier.bluhmGenerator` vanishes for `1 / 4 ≤ |x|`. -/
theorem bluhmGenerator_eq_zero_of_le_abs {x : ℝ} (hx : 1 / 4 ≤ |x|) : bluhmGenerator x = 0 := by
  rw [bluhmGenerator_def]
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  change bluhmBump t * bluhmBump (x - t) = 0
  by_cases ht : |t| < 1 / 8
  · have hsub : 1 / 8 ≤ |x - t| := by
      have htri := abs_sub_abs_le_abs_sub x t
      linarith
    rw [bluhmBump_eq_zero_of_le_abs hsub, mul_zero]
  · push Not at ht
    rw [bluhmBump_eq_zero_of_le_abs ht, zero_mul]

/-- The open support of `Fourier.bluhmGenerator` is contained in `(-1 / 4, 1 / 4)`. -/
theorem support_bluhmGenerator_subset :
    Function.support bluhmGenerator ⊆ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := by
  intro x hx
  have hlt : |x| < 1 / 4 := by
    by_contra hge
    push Not at hge
    exact hx (bluhmGenerator_eq_zero_of_le_abs hge)
  exact abs_lt.mp hlt

/-- The topological support of `Fourier.bluhmGenerator` is contained in `[-1 / 4, 1 / 4]`. -/
theorem tsupport_bluhmGenerator_subset :
    tsupport bluhmGenerator ⊆ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) :=
  closure_minimal (support_bluhmGenerator_subset.trans Set.Ioo_subset_Icc_self) isClosed_Icc

/-- `Fourier.bluhmGenerator` has compact support. -/
theorem hasCompactSupport_bluhmGenerator : HasCompactSupport bluhmGenerator :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_bluhmGenerator_subset.trans Set.Ioo_subset_Icc_self)

/-- `Fourier.bluhmGenerator` is integrable on `ℝ`. -/
theorem integrable_bluhmGenerator : Integrable bluhmGenerator :=
  continuous_bluhmGenerator.integrable_of_hasCompactSupport hasCompactSupport_bluhmGenerator

/-- `Fourier.bluhmGenerator` has total integral `1` on `ℝ`. -/
@[simp]
theorem integral_bluhmGenerator : ∫ x : ℝ, bluhmGenerator x = 1 := by
  rw [bluhmGenerator_eq_convolution,
    MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
      integrable_bluhmBump integrable_bluhmBump]
  simp [ContinuousLinearMap.mul_apply', integral_bluhmBump]

private lemma bluhmGenerator_ofReal_eq_convolution :
    (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) =
      (fun x : ℝ ↦ (bluhmBump x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : ℝ ↦ (bluhmBump x : ℂ)) := by
  ext x
  simp only [bluhmGenerator_def, convolution_def, ContinuousLinearMap.mul_apply']
  exact (integral_ofReal (𝕜 := ℂ) (f := fun t ↦ bluhmBump t * bluhmBump (x - t))).symm.trans
    (integral_congr_ae (.of_forall fun t ↦ Complex.ofReal_mul _ _))

/-- The Fourier transform of `bluhmGenerator` is the square of the Fourier transform of
`bluhmBump`. -/
theorem fourier_bluhmGenerator_eq_sq (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) ξ =
      (𝓕 (fun x : ℝ ↦ (bluhmBump x : ℂ)) ξ) ^ 2 := by
  rw [bluhmGenerator_ofReal_eq_convolution]
  exact (Real.fourier_mul_convolution_eq (R := ℂ)
    integrable_bluhmBump.ofReal integrable_bluhmBump.ofReal ξ).trans (sq _).symm

/-- The Fourier transform of `bluhmGenerator` has vanishing imaginary part everywhere. -/
theorem fourier_bluhmGenerator_im_eq_zero (ξ : ℝ) :
    (𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) ξ).im = 0 := by
  rw [fourier_bluhmGenerator_eq_sq, fourier_bluhmBump_eq_re]
  simp [← Complex.ofReal_pow]

/-- The Fourier transform of `bluhmGenerator` has non-negative real part everywhere. -/
theorem fourier_bluhmGenerator_re_nonneg (ξ : ℝ) :
    0 ≤ (𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) ξ).re := by
  rw [fourier_bluhmGenerator_eq_sq, fourier_bluhmBump_eq_re, ← Complex.ofReal_pow,
    Complex.ofReal_re]
  exact sq_nonneg _

/-- At `0`, the Fourier transform of `bluhmGenerator` equals `1`. -/
theorem fourier_bluhmGenerator_zero :
    𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) 0 = 1 := by
  rw [fourier_ofReal_zero_eq, integral_bluhmGenerator, Complex.ofReal_one]

end BluhmGenerator

/-! ### 5. Non-Negative Schwartz Fourier Dual `Fourier.bluhmGeneratorFourier` -/

section BluhmGeneratorFourier

/-- The real-valued Fourier transform `bluhmGeneratorFourier ξ = (𝓕 bluhmGenerator ξ).re`, which
is smooth, even, non-negative, normalized by `bluhmGeneratorFourier 0 = 1`, rapidly decaying, and
has compactly supported Fourier transform `bluhmGenerator` in `[-1 / 4, 1 / 4]`. -/
@[expose] def bluhmGeneratorFourier (ξ : ℝ) : ℝ :=
  (𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) ξ).re

/-- Definitional formula for `Fourier.bluhmGeneratorFourier`. -/
theorem bluhmGeneratorFourier_def (ξ : ℝ) :
    bluhmGeneratorFourier ξ = (𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) ξ).re := rfl

/-- Coercion of `bluhmGeneratorFourier ξ` to `ℂ` recovers `𝓕 (bluhmGenerator : ℝ → ℂ) ξ`. -/
theorem ofReal_bluhmGeneratorFourier (ξ : ℝ) :
    (bluhmGeneratorFourier ξ : ℂ) = 𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) ξ := by
  apply Complex.ext
  · simp [bluhmGeneratorFourier_def]
  · simp [fourier_bluhmGenerator_im_eq_zero]

/-- `bluhmGeneratorFourier ξ` equals the square of `(𝓕 bluhmBump ξ).re`. -/
theorem bluhmGeneratorFourier_eq_sq (ξ : ℝ) :
    bluhmGeneratorFourier ξ = (𝓕 (fun x : ℝ ↦ (bluhmBump x : ℂ)) ξ).re ^ 2 := by
  rw [bluhmGeneratorFourier_def, fourier_bluhmGenerator_eq_sq, fourier_bluhmBump_eq_re]
  norm_cast

/-- `Fourier.bluhmGeneratorFourier` is everywhere non-negative. -/
theorem bluhmGeneratorFourier_nonneg (ξ : ℝ) : 0 ≤ bluhmGeneratorFourier ξ :=
  fourier_bluhmGenerator_re_nonneg ξ

/-- `Fourier.bluhmGeneratorFourier 0 = 1`. -/
@[simp, grind =]
theorem bluhmGeneratorFourier_zero : bluhmGeneratorFourier 0 = 1 := by
  rw [bluhmGeneratorFourier_def, fourier_bluhmGenerator_zero, Complex.one_re]

/-- `Fourier.bluhmGeneratorFourier` is strictly positive at `0`. -/
theorem bluhmGeneratorFourier_zero_pos : 0 < bluhmGeneratorFourier 0 := by
  rw [bluhmGeneratorFourier_zero]; exact zero_lt_one

/-- `Fourier.bluhmGeneratorFourier` is even. -/
@[simp, grind =]
theorem bluhmGeneratorFourier_neg (ξ : ℝ) :
    bluhmGeneratorFourier (-ξ) = bluhmGeneratorFourier ξ := by
  have h : 𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) (-ξ) =
      𝓕 (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [bluhmGenerator_neg, Circle.smul_def, Real.fourierChar_apply, inner_neg_left,
      inner_neg_right, neg_neg]
  rw [bluhmGeneratorFourier_def, bluhmGeneratorFourier_def, h]

private def bluhmGeneratorSchwartz : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_bluhmGenerator.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp contDiff_bluhmGenerator)

private lemma coe_bluhmGeneratorSchwartz :
    (bluhmGeneratorSchwartz : ℝ → ℂ) = fun x : ℝ ↦ (bluhmGenerator x : ℂ) := rfl

/-- `Fourier.bluhmGeneratorFourier` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_bluhmGeneratorFourier : ContDiff ℝ ∞ bluhmGeneratorFourier := by
  have hfun : bluhmGeneratorFourier =
      fun ξ : ℝ ↦ Complex.reCLM ((𝓕 bluhmGeneratorSchwartz : 𝓢(ℝ, ℂ)) ξ) := by
    ext ξ
    rw [bluhmGeneratorFourier_def, Complex.reCLM_apply, SchwartzMap.fourier_coe,
      coe_bluhmGeneratorSchwartz]
  rw [hfun]
  exact Complex.reCLM.contDiff.comp ((𝓕 bluhmGeneratorSchwartz : 𝓢(ℝ, ℂ)).smooth ⊤)

/-- `Fourier.bluhmGeneratorFourier` is continuous on `ℝ`. -/
theorem continuous_bluhmGeneratorFourier : Continuous bluhmGeneratorFourier :=
  contDiff_bluhmGeneratorFourier.continuous

/-- **Rapid Schwartz decay** of `Fourier.bluhmGeneratorFourier`: for every `k : ℕ`, there exists
`C > 0` such that `(1 + |ξ|) ^ k * |bluhmGeneratorFourier ξ| ≤ C` for all `ξ : ℝ`. -/
theorem bluhmGeneratorFourier_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, (1 + |ξ|) ^ k * |bluhmGeneratorFourier ξ| ≤ C := by
  have hsm : ContDiff ℝ ∞ (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_bluhmGenerator
  have hcs : HasCompactSupport (fun x : ℝ ↦ (bluhmGenerator x : ℂ)) :=
    hasCompactSupport_bluhmGenerator.comp_left Complex.ofReal_zero
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hsm hcs k
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun ξ ↦ ?_⟩
  have hle := hC ξ
  rw [Real.norm_eq_abs, ← ofReal_bluhmGeneratorFourier ξ, Complex.norm_real,
    Real.norm_eq_abs] at hle
  exact hle.trans (le_max_left C 1)

/-- Every polynomial weight `(1 + |ξ|) ^ k * bluhmGeneratorFourier ξ` is integrable on `ℝ`. -/
theorem integrable_pow_mul_bluhmGeneratorFourier (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ k * bluhmGeneratorFourier ξ) := by
  obtain ⟨C, _, hC⟩ := bluhmGeneratorFourier_decay (k + 2)
  have hcont : Continuous (fun ξ : ℝ ↦ (1 + |ξ|) ^ k * bluhmGeneratorFourier ξ) :=
    ((continuous_const.add continuous_abs).pow k).mul continuous_bluhmGeneratorFourier
  refine integrable_of_decay_sq hcont (C := C) fun ξ ↦ ?_
  have hnn : 0 ≤ (1 + |ξ|) ^ k * bluhmGeneratorFourier ξ :=
    mul_nonneg (pow_nonneg (by linarith [abs_nonneg ξ]) k) (bluhmGeneratorFourier_nonneg ξ)
  rw [abs_of_nonneg hnn]
  have hbd := hC ξ
  rw [abs_of_nonneg (bluhmGeneratorFourier_nonneg ξ), add_comm k 2, pow_add] at hbd
  simpa only [← mul_assoc] using hbd

/-- `Fourier.bluhmGeneratorFourier` is integrable on `ℝ`. -/
theorem integrable_bluhmGeneratorFourier : Integrable bluhmGeneratorFourier := by
  simpa using integrable_pow_mul_bluhmGeneratorFourier 0

/-- Every polynomial weight `(1 + |n|) ^ k * bluhmGeneratorFourier n` is summable over `ℤ`. -/
theorem summable_pow_mul_bluhmGeneratorFourier_int (k : ℕ) :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ k * bluhmGeneratorFourier n) := by
  obtain ⟨C, hCpos, hC⟩ := bluhmGeneratorFourier_decay (k + 2)
  refine summable_int_of_decay_sq (f := fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ k * bluhmGeneratorFourier n)
    (fun n ↦ mul_nonneg (pow_nonneg (by linarith [abs_nonneg (n : ℝ)]) k)
      (bluhmGeneratorFourier_nonneg n))
    hCpos.le fun n ↦ ?_
  have hbd := hC n
  rw [abs_of_nonneg (bluhmGeneratorFourier_nonneg n), add_comm k 2, pow_add] at hbd
  simpa only [← mul_assoc] using hbd

/-- `bluhmGeneratorFourier` restricted to `ℤ` is summable. -/
theorem summable_bluhmGeneratorFourier_int :
    Summable (fun n : ℤ ↦ bluhmGeneratorFourier n) := by
  simpa using summable_pow_mul_bluhmGeneratorFourier_int 0

/-- Inverse Fourier transform of `bluhmGeneratorFourier` recovers `bluhmGenerator`. -/
theorem fourierInv_bluhmGeneratorFourier_eq (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ (bluhmGeneratorFourier ξ : ℂ)) x = (bluhmGenerator x : ℂ) := by
  have hf_cont : Continuous (fun y : ℝ ↦ (bluhmGenerator y : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_bluhmGenerator
  have hf_int : Integrable (fun y : ℝ ↦ (bluhmGenerator y : ℂ)) :=
    integrable_bluhmGenerator.ofReal
  have hF_int : Integrable (𝓕 (fun y : ℝ ↦ (bluhmGenerator y : ℂ))) := by
    have hfun : 𝓕 (fun y : ℝ ↦ (bluhmGenerator y : ℂ)) =
        fun ξ : ℝ ↦ (bluhmGeneratorFourier ξ : ℂ) :=
      funext fun ξ ↦ (ofReal_bluhmGeneratorFourier ξ).symm
    rw [hfun]
    exact integrable_bluhmGeneratorFourier.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) x
  have hfun : 𝓕 (fun y : ℝ ↦ (bluhmGenerator y : ℂ)) =
      fun ξ : ℝ ↦ (bluhmGeneratorFourier ξ : ℂ) :=
    funext fun ξ ↦ (ofReal_bluhmGeneratorFourier ξ).symm
  rw [hfun] at hinv
  exact hinv

/-- Forward Fourier transform of `bluhmGeneratorFourier` recovers `bluhmGenerator`. -/
theorem fourier_bluhmGeneratorFourier_eq (x : ℝ) :
    𝓕 (fun ξ : ℝ ↦ (bluhmGeneratorFourier ξ : ℂ)) x = (bluhmGenerator x : ℂ) := by
  have heq : 𝓕 (fun ξ : ℝ ↦ (bluhmGeneratorFourier ξ : ℂ)) x =
      𝓕⁻ (fun ξ : ℝ ↦ (bluhmGeneratorFourier ξ : ℂ)) x := by
    rw [Real.fourier_eq, Real.fourierInv_eq, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [bluhmGeneratorFourier_neg, Circle.smul_def, Real.fourierChar_apply, inner_neg_left,
      neg_neg]
  rw [heq, fourierInv_bluhmGeneratorFourier_eq]

/-- The total integral of `bluhmGeneratorFourier` on `ℝ` equals `bluhmGenerator 0`. -/
@[simp]
theorem integral_bluhmGeneratorFourier :
    ∫ ξ : ℝ, bluhmGeneratorFourier ξ = bluhmGenerator 0 := by
  have h0 := fourier_bluhmGeneratorFourier_eq 0
  rw [fourier_ofReal_zero_eq] at h0
  exact_mod_cast h0

/-- The Fourier transform of `bluhmGeneratorFourier` is compactly supported in `[-1 / 4, 1 / 4]`. -/
theorem tsupport_fourier_bluhmGeneratorFourier_subset :
    tsupport (𝓕 (fun ξ : ℝ ↦ (bluhmGeneratorFourier ξ : ℂ))) ⊆ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := by
  have hfun : 𝓕 (fun ξ : ℝ ↦ (bluhmGeneratorFourier ξ : ℂ)) =
      fun x : ℝ ↦ (bluhmGenerator x : ℂ) := funext fourier_bluhmGeneratorFourier_eq
  rw [hfun]
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  exact Set.Ioo_subset_Icc_self (support_bluhmGenerator_subset (by simpa using hx))

end BluhmGeneratorFourier

/-! ### 6. `1`-Periodization `Fourier.bluhmGeneratorPeriodization` and Poisson Summation -/

section BluhmGeneratorPeriodization

/-- The `1`-periodization of `Fourier.bluhmGenerator` over integer translates:
`bluhmGeneratorPeriodization x = ∑' m : ℤ, bluhmGenerator (x + m)`. -/
@[expose] def bluhmGeneratorPeriodization (x : ℝ) : ℝ :=
  ∑' m : ℤ, bluhmGenerator (x + m)

/-- Definitional series formula for `Fourier.bluhmGeneratorPeriodization`. -/
theorem bluhmGeneratorPeriodization_def (x : ℝ) :
    bluhmGeneratorPeriodization x = ∑' m : ℤ, bluhmGenerator (x + m) := rfl

/-- For every `x : ℝ`, `bluhmGeneratorPeriodization x` collapses to the single term
`bluhmGenerator (x - round x)`. -/
theorem bluhmGeneratorPeriodization_eq_sub_round (x : ℝ) :
    bluhmGeneratorPeriodization x = bluhmGenerator (x - round x) :=
  periodize_eq_sub_round (by norm_num) (fun _ hy ↦ bluhmGenerator_eq_zero_of_le_abs hy) x

/-- Whenever `|x - m| ≤ 1 / 2` for an integer `m`, `bluhmGeneratorPeriodization x` equals
`bluhmGenerator (x - m)`. -/
theorem bluhmGeneratorPeriodization_eq_of_abs_sub_le_half {x : ℝ} {m : ℤ}
    (hx : |x - (m : ℝ)| ≤ 1 / 2) :
    bluhmGeneratorPeriodization x = bluhmGenerator (x - m) :=
  periodize_eq_of_abs_sub_le_half (by norm_num) (fun _ hy ↦ bluhmGenerator_eq_zero_of_le_abs hy) hx

/-- On `[-1 / 2, 1 / 2]`, `bluhmGeneratorPeriodization` agrees with `bluhmGenerator`. -/
theorem bluhmGeneratorPeriodization_eq_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    bluhmGeneratorPeriodization x = bluhmGenerator x := by
  have h := bluhmGeneratorPeriodization_eq_of_abs_sub_le_half (x := x) (m := 0)
  simpa using h (by simpa using hx)

/-- The periodization sum `∑' m : ℤ, bluhmGenerator (x + m)` converges at every `x : ℝ`. -/
theorem hasSum_bluhmGenerator_add_int (x : ℝ) :
    HasSum (fun m : ℤ ↦ bluhmGenerator (x + m)) (bluhmGeneratorPeriodization x) :=
  periodize_hasSum (by norm_num) (fun _ hy ↦ bluhmGenerator_eq_zero_of_le_abs hy) x

/-- `Fourier.bluhmGeneratorPeriodization` is `1`-periodic on `ℝ`. -/
theorem bluhmGeneratorPeriodization_periodic :
    Function.Periodic bluhmGeneratorPeriodization 1 :=
  periodize_periodic (by norm_num) fun _ hy ↦ bluhmGenerator_eq_zero_of_le_abs hy

/-- Adding an integer leaves `bluhmGeneratorPeriodization` invariant. -/
@[simp, grind =]
theorem bluhmGeneratorPeriodization_add_intCast (x : ℝ) (n : ℤ) :
    bluhmGeneratorPeriodization (x + n) = bluhmGeneratorPeriodization x := by
  simpa only [zsmul_eq_mul, mul_one] using bluhmGeneratorPeriodization_periodic.zsmul n x

/-- Subtracting an integer leaves `bluhmGeneratorPeriodization` invariant. -/
@[simp, grind =]
theorem bluhmGeneratorPeriodization_sub_intCast (x : ℝ) (n : ℤ) :
    bluhmGeneratorPeriodization (x - n) = bluhmGeneratorPeriodization x := by
  simpa only [zsmul_eq_mul, mul_one] using
    bluhmGeneratorPeriodization_periodic.sub_zsmul_eq (x := x) n

/-- `Fourier.bluhmGeneratorPeriodization` is even. -/
@[simp, grind =]
theorem bluhmGeneratorPeriodization_neg (x : ℝ) :
    bluhmGeneratorPeriodization (-x) = bluhmGeneratorPeriodization x :=
  periodize_neg bluhmGenerator_neg x

/-- `Fourier.bluhmGeneratorPeriodization` is everywhere non-negative. -/
theorem bluhmGeneratorPeriodization_nonneg (x : ℝ) : 0 ≤ bluhmGeneratorPeriodization x := by
  rw [bluhmGeneratorPeriodization_eq_sub_round]
  exact bluhmGenerator_nonneg _

/-- `Fourier.bluhmGeneratorPeriodization` is strictly positive at `0`. -/
theorem bluhmGeneratorPeriodization_zero_pos : 0 < bluhmGeneratorPeriodization 0 := by
  rw [bluhmGeneratorPeriodization_eq_of_abs_le_half (by norm_num)]
  exact bluhmGenerator_zero_pos

/-- `Fourier.bluhmGeneratorPeriodization` is strictly positive at every integer. -/
theorem bluhmGeneratorPeriodization_intCast_pos (m : ℤ) :
    0 < bluhmGeneratorPeriodization (m : ℝ) := by
  have h := bluhmGeneratorPeriodization_add_intCast 0 m
  rw [zero_add] at h
  rw [h]
  exact bluhmGeneratorPeriodization_zero_pos

/-- `Fourier.bluhmGeneratorPeriodization x` vanishes whenever `1 / 4 ≤ Real.distToInt x`. -/
theorem bluhmGeneratorPeriodization_eq_zero_of_le_distToInt {x : ℝ}
    (hx : 1 / 4 ≤ Real.distToInt x) : bluhmGeneratorPeriodization x = 0 := by
  rw [bluhmGeneratorPeriodization_eq_sub_round]
  rw [Real.distToInt_def] at hx
  exact bluhmGenerator_eq_zero_of_le_abs hx

/-- The open support of `bluhmGeneratorPeriodization` is contained in
`{x : ℝ | Real.distToInt x < 1 / 4}`. -/
theorem support_bluhmGeneratorPeriodization_subset :
    Function.support bluhmGeneratorPeriodization ⊆ {x : ℝ | Real.distToInt x < 1 / 4} := by
  intro x hx
  rw [Set.mem_ofPred_eq]
  by_contra hle
  push Not at hle
  exact hx (bluhmGeneratorPeriodization_eq_zero_of_le_distToInt hle)

/-- The topological support of `bluhmGeneratorPeriodization` is contained in
`{x : ℝ | Real.distToInt x ≤ 1 / 4}`. -/
theorem tsupport_bluhmGeneratorPeriodization_subset :
    tsupport bluhmGeneratorPeriodization ⊆ {x : ℝ | Real.distToInt x ≤ 1 / 4} := by
  have hclosed : IsClosed {x : ℝ | Real.distToInt x ≤ 1 / 4} :=
    isClosed_Iic.preimage Real.continuous_distToInt
  refine closure_minimal (support_bluhmGeneratorPeriodization_subset.trans fun x hx ↦ ?_) hclosed
  exact le_of_lt (Set.mem_ofPred_eq.mp hx)

/-- `Fourier.bluhmGeneratorPeriodization` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_bluhmGeneratorPeriodization : ContDiff ℝ ∞ bluhmGeneratorPeriodization :=
  contDiff_periodization_of_tsupport contDiff_bluhmGenerator (by norm_num)
    fun _ hy ↦ bluhmGenerator_eq_zero_of_le_abs hy

/-- `Fourier.bluhmGeneratorPeriodization` is continuous on `ℝ`. -/
theorem continuous_bluhmGeneratorPeriodization : Continuous bluhmGeneratorPeriodization :=
  contDiff_bluhmGeneratorPeriodization.continuous

/-- The integral of `bluhmGeneratorPeriodization` over any unit interval `[a, a + 1]` is `1`. -/
@[simp]
theorem integral_bluhmGeneratorPeriodization (a : ℝ) :
    ∫ x in a..(a + 1), bluhmGeneratorPeriodization x = 1 :=
  periodize_intervalIntegral (by norm_num) (fun _ hy ↦ bluhmGenerator_eq_zero_of_le_abs hy)
    integral_bluhmGenerator a

/-- The `n`-th interval Fourier coefficient of `bluhmGeneratorPeriodization` on `[a, a + 1]` equals
`bluhmGeneratorFourier n`. -/
theorem fourierCoeffOn_bluhmGeneratorPeriodization (a : ℝ) (n : ℤ) :
    fourierCoeffOn (lt_add_one a) (fun x : ℝ ↦ (bluhmGeneratorPeriodization x : ℂ)) n =
      (bluhmGeneratorFourier n : ℂ) := by
  rw [fourierCoeffOn_eq_integral, add_sub_cancel_left, one_div_one, one_smul]
  let F : ℝ → ℂ := fun x ↦
    fourier (-n) (x : AddCircle (1 : ℝ)) • (bluhmGeneratorPeriodization x : ℂ)
  have hper : Function.Periodic F 1 := fun x ↦ by
    simp only [F]
    have hadd : ((x + 1 : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by simp
    rw [hadd, bluhmGeneratorPeriodization_periodic x]
  change ∫ x in a..(a + 1), F x = (bluhmGeneratorFourier n : ℂ)
  rw [hper.intervalIntegral_add_eq a (-1 / 2), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2), F x =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (-2 * Real.pi * Complex.I * n * x) * (bluhmGenerator x : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), Set.mem_Icc] at hx
    have hG : bluhmGeneratorPeriodization x = bluhmGenerator x :=
      bluhmGeneratorPeriodization_eq_of_abs_le_half (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
    simp only [F, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, hG]
    congr 2; push_cast; ring
  rw [hcongr, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [ofReal_bluhmGeneratorFourier, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul]
    congr 2; push_cast; ring
  · intro x hx
    have hzero : bluhmGenerator x = 0 := by
      refine bluhmGenerator_eq_zero_of_le_abs ?_
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hzero]

/-- The `n`-th circle Fourier coefficient of the `AddCircle 1` lift of
`bluhmGeneratorPeriodization` equals `bluhmGeneratorFourier n`. -/
theorem fourierCoeff_lift_bluhmGeneratorPeriodization (n : ℤ) :
    fourierCoeff
        (Function.Periodic.lift (show Function.Periodic
          (fun x : ℝ ↦ (bluhmGeneratorPeriodization x : ℂ)) 1 from
            fun x ↦ congrArg Complex.ofReal (bluhmGeneratorPeriodization_periodic x)))
        n = (bluhmGeneratorFourier n : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, one_div_one, one_smul]
  have heq : ∫ x in (0 : ℝ)..1,
      fourier (-n) (x : AddCircle (1 : ℝ)) •
        Function.Periodic.lift (show Function.Periodic
          (fun x : ℝ ↦ (bluhmGeneratorPeriodization x : ℂ)) 1 from
            fun x ↦ congrArg Complex.ofReal (bluhmGeneratorPeriodization_periodic x))
          (x : AddCircle (1 : ℝ)) =
      fourierCoeffOn (lt_add_one (0 : ℝ))
        (fun x : ℝ ↦ (bluhmGeneratorPeriodization x : ℂ)) n := by
    rw [fourierCoeffOn_eq_integral, zero_add, sub_zero, one_div_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Function.Periodic.lift_coe]
  rw [heq, fourierCoeffOn_bluhmGeneratorPeriodization]

/-- **Poisson summation for `bluhmGenerator`** (complex `HasSum` form). -/
theorem hasSum_bluhmGeneratorPeriodization_fourier (x : ℝ) :
    HasSum
      (fun n : ℤ ↦ (bluhmGeneratorFourier n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * x))
      (bluhmGeneratorPeriodization x : ℂ) :=
  periodize_hasSum_fourier (by norm_num) contDiff_bluhmGenerator
    (fun _ hy ↦ bluhmGenerator_eq_zero_of_le_abs hy)
    (fun ξ ↦ (ofReal_bluhmGeneratorFourier ξ).symm)
    (fun n ↦ bluhmGeneratorFourier_nonneg n) summable_bluhmGeneratorFourier_int x

/-- **Poisson summation for `bluhmGenerator`** (complex `tsum` identity). -/
theorem bluhmGeneratorPeriodization_eq_tsum_fourier (x : ℝ) :
    (bluhmGeneratorPeriodization x : ℂ) =
      ∑' n : ℤ, (bluhmGeneratorFourier n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * x) :=
  (hasSum_bluhmGeneratorPeriodization_fourier x).tsum_eq.symm

/-- **Poisson cosine series** for `bluhmGeneratorPeriodization`: every term has real,
non-negative, rapidly decaying coefficient `bluhmGeneratorFourier n`. -/
theorem bluhmGeneratorPeriodization_eq_tsum_cos (x : ℝ) :
    bluhmGeneratorPeriodization x =
      ∑' n : ℤ, bluhmGeneratorFourier n * Real.cos (2 * Real.pi * n * x) :=
  periodize_eq_tsum_cos (by norm_num) contDiff_bluhmGenerator
    (fun _ hy ↦ bluhmGenerator_eq_zero_of_le_abs hy)
    (fun ξ ↦ (ofReal_bluhmGeneratorFourier ξ).symm)
    (fun n ↦ bluhmGeneratorFourier_nonneg n) summable_bluhmGeneratorFourier_int x

end BluhmGeneratorPeriodization

/-! ### 7. General-Radius Bluhm Generator Existence Theorems -/

section GeneralRadius

/-- **General-radius Bluhm Fourier pair**: for every `δ > 0`, there exist smooth, even,
non-negative functions `g, h : ℝ → ℝ` such that `g` is supported in `[-δ, δ]` with `0 < g 0` and
`∫ g = 1`, `h 0 = 1`, `h` has rapid Schwartz decay, `𝓕 g = h`, and `𝓕 h = g`. -/
theorem exists_bluhm_fourier_pair {δ : ℝ} (hδ : 0 < δ) :
    ∃ g h : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧
      ContDiff ℝ ∞ h ∧
      (∀ x : ℝ, g (-x) = g x) ∧
      (∀ ξ : ℝ, h (-ξ) = h ξ) ∧
      (∀ x : ℝ, 0 ≤ g x) ∧
      (∀ ξ : ℝ, 0 ≤ h ξ) ∧
      0 < g 0 ∧
      h 0 = 1 ∧
      ∫ x : ℝ, g x = 1 ∧
      ∫ ξ : ℝ, h ξ = g 0 ∧
      Function.support g ⊆ Set.Ioo (-δ) δ ∧
      tsupport g ⊆ Set.Icc (-δ) δ ∧
      (∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ = (h ξ : ℂ)) ∧
      (∀ x : ℝ, 𝓕 (fun ξ : ℝ ↦ (h ξ : ℂ)) x = (g x : ℂ)) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, (1 + |ξ|) ^ k * |h ξ| ≤ C) := by
  let a : ℝ := 4 * δ
  have ha : 0 < a := by positivity
  let g : ℝ → ℝ := fun x ↦ a⁻¹ * bluhmGenerator (x / a)
  let h : ℝ → ℝ := fun ξ ↦ bluhmGeneratorFourier (a * ξ)
  have hg_sm : ContDiff ℝ ∞ g :=
    contDiff_const.mul (contDiff_bluhmGenerator.comp (contDiff_id.div_const a))
  have hh_sm : ContDiff ℝ ∞ h :=
    contDiff_bluhmGeneratorFourier.comp (contDiff_const.mul contDiff_id)
  have hg_ev : ∀ x : ℝ, g (-x) = g x := fun x ↦ by simp only [g, neg_div, bluhmGenerator_neg]
  have hh_ev : ∀ ξ : ℝ, h (-ξ) = h ξ := fun ξ ↦ by simp only [h, mul_neg, bluhmGeneratorFourier_neg]
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦
    mul_nonneg (inv_nonneg.mpr ha.le) (bluhmGenerator_nonneg _)
  have hh_nn : ∀ ξ : ℝ, 0 ≤ h ξ := fun ξ ↦ bluhmGeneratorFourier_nonneg _
  have hg_0pos : 0 < g 0 := by
    simp only [g, zero_div]
    exact mul_pos (inv_pos.mpr ha) bluhmGenerator_zero_pos
  have hh_0 : h 0 = 1 := by simp only [h, mul_zero, bluhmGeneratorFourier_zero]
  have hg_int : ∫ x : ℝ, g x = 1 := by
    have hmul : (fun x : ℝ ↦ a⁻¹ * bluhmGenerator (x / a)) =
        fun x : ℝ ↦ a⁻¹ * bluhmGenerator (a⁻¹ * x) := by
      ext x; rw [div_eq_inv_mul]
    change ∫ x : ℝ, a⁻¹ * bluhmGenerator (x / a) = 1
    rw [hmul, integral_const_mul, Measure.integral_comp_mul_left bluhmGenerator a⁻¹,
      smul_eq_mul, inv_inv, abs_of_pos ha, integral_bluhmGenerator, mul_one,
      inv_mul_cancel₀ ha.ne']
  have hg_supp : Function.support g ⊆ Set.Ioo (-δ) δ := by
    intro x hx
    have hx' : bluhmGenerator (x / a) ≠ 0 := fun h0 ↦ hx (by simp [g, h0])
    have hmem := support_bluhmGenerator_subset hx'
    rw [Set.mem_Ioo] at hmem ⊢
    rw [lt_div_iff₀ ha, div_lt_iff₀ ha] at hmem
    have hquarter : (1 / 4 : ℝ) * a = δ := by dsimp only [a]; ring
    have hnquarter : -(1 / 4 : ℝ) * a = -δ := by dsimp only [a]; ring
    exact ⟨by linarith, by linarith⟩
  have hg_tsupp : tsupport g ⊆ Set.Icc (-δ) δ :=
    closure_minimal (hg_supp.trans Set.Ioo_subset_Icc_self) isClosed_Icc
  have hFg : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ = (h ξ : ℂ) := by
    intro ξ
    rw [Real.fourier_eq]
    have hsub : (fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • ((g x : ℝ) : ℂ)) =
        fun x : ℝ ↦ ((a⁻¹ : ℝ) : ℂ) *
          (𝐞 (-inner ℝ (a⁻¹ * x) (a * ξ)) • (bluhmGenerator (a⁻¹ * x) : ℂ)) := by
      ext x
      simp only [g, div_eq_inv_mul, Complex.ofReal_mul, Circle.smul_def, Real.fourierChar_apply,
        RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have harg : (a⁻¹ * x) * (a * ξ) = x * ξ := by field_simp [ha.ne']
      rw [show (a * ξ) * (a⁻¹ * x) = x * ξ by linarith, show ξ * x = x * ξ by ring]
      ring
    rw [hsub, integral_const_mul,
      Measure.integral_comp_mul_left (fun u : ℝ ↦
        𝐞 (-inner ℝ u (a * ξ)) • (bluhmGenerator u : ℂ)) a⁻¹,
      Complex.real_smul, inv_inv, abs_of_pos ha, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul, ← Real.fourier_eq,
      ← ofReal_bluhmGeneratorFourier (a * ξ)]
  have hh_decay : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, (1 + |ξ|) ^ k * |h ξ| ≤ C := by
    intro k
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := bluhmGeneratorFourier_decay k
    let M : ℝ := max 1 a⁻¹
    have hM : 1 ≤ M := le_max_left 1 a⁻¹
    refine ⟨M ^ k * C₀, mul_pos (pow_pos (by linarith) k) hC₀_pos, fun ξ ↦ ?_⟩
    have hlin : 1 + |ξ| ≤ M * (1 + |a * ξ|) := by
      have h1 : 1 ≤ M * 1 := by linarith
      have h2 : |ξ| ≤ M * |a * ξ| := by
        rw [abs_mul, abs_of_pos ha]
        calc |ξ| = a⁻¹ * (a * |ξ|) := by field_simp [ha.ne']
          _ ≤ M * (a * |ξ|) := mul_le_mul_of_nonneg_right (le_max_right 1 a⁻¹) (by positivity)
      linarith
    calc (1 + |ξ|) ^ k * |h ξ|
        ≤ (M * (1 + |a * ξ|)) ^ k * |bluhmGeneratorFourier (a * ξ)| := by gcongr
      _ = M ^ k * ((1 + |a * ξ|) ^ k * |bluhmGeneratorFourier (a * ξ)|) := by
          rw [mul_pow]; ring
      _ ≤ M ^ k * C₀ := by gcongr; exact hC₀ (a * ξ)
  have hh_int : Integrable h := by
    obtain ⟨C, _, hC⟩ := hh_decay 2
    exact integrable_of_decay_sq hh_sm.continuous (C := C) hC
  have hFh : ∀ x : ℝ, 𝓕 (fun ξ : ℝ ↦ (h ξ : ℂ)) x = (g x : ℂ) := by
    intro x
    have hg_cont : Continuous (fun y : ℝ ↦ (g y : ℂ)) :=
      Complex.continuous_ofReal.comp hg_sm.continuous
    have hg_cs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (hg_supp.trans Set.Ioo_subset_Icc_self)
    have hg_int' : Integrable (fun y : ℝ ↦ (g y : ℂ)) :=
      (hg_sm.continuous.integrable_of_hasCompactSupport hg_cs).ofReal
    have hFg_int : Integrable (𝓕 (fun y : ℝ ↦ (g y : ℂ))) := by
      have hfun : 𝓕 (fun y : ℝ ↦ (g y : ℂ)) = fun ξ : ℝ ↦ (h ξ : ℂ) := funext hFg
      rw [hfun]
      exact hh_int.ofReal
    have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int' hFg_int) x
    have hfun : 𝓕 (fun y : ℝ ↦ (g y : ℂ)) = fun ξ : ℝ ↦ (h ξ : ℂ) := funext hFg
    rw [hfun] at hinv
    have hsym : 𝓕 (fun ξ : ℝ ↦ (h ξ : ℂ)) x = 𝓕⁻ (fun ξ : ℝ ↦ (h ξ : ℂ)) x := by
      rw [Real.fourier_eq, Real.fourierInv_eq, ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [hh_ev, Circle.smul_def, Real.fourierChar_apply, inner_neg_left, neg_neg]
    rw [hsym, hinv]
  have hint_h : ∫ ξ : ℝ, h ξ = g 0 := by
    have h0 := hFh 0
    rw [fourier_ofReal_zero_eq] at h0
    exact_mod_cast h0
  exact ⟨g, h, hg_sm, hh_sm, hg_ev, hh_ev, hg_nn, hh_nn, hg_0pos, hh_0, hg_int, hint_h,
    hg_supp, hg_tsupp, hFg, hFh, hh_decay⟩

/-- **General-radius Bluhm periodic generator**: for every `δ ∈ (0, 1 / 2)`, there exist a smooth
`1`-periodic even non-negative function `G : ℝ → ℝ` supported on `{x | Real.distToInt x ≤ δ}` with
`0 < G 0` and unit period integral `∫₀¹ G = 1`, together with real non-negative rapidly decaying
Fourier coefficients `c : ℤ → ℝ` (`c 0 = 1`, `c (-n) = c n`) satisfying the exact Poisson
exponential and cosine series expansions. -/
theorem exists_bluhm_periodic_generator {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ G : ℝ → ℝ, ∃ c : ℤ → ℝ,
      ContDiff ℝ ∞ G ∧
      Function.Periodic G 1 ∧
      (∀ x : ℝ, G (-x) = G x) ∧
      (∀ x : ℝ, 0 ≤ G x) ∧
      0 < G 0 ∧
      Function.support G ⊆ {x : ℝ | Real.distToInt x < δ} ∧
      tsupport G ⊆ {x : ℝ | Real.distToInt x ≤ δ} ∧
      ∫ x in (0 : ℝ)..1, G x = 1 ∧
      (∀ n : ℤ, 0 ≤ c n) ∧
      c 0 = 1 ∧
      (∀ n : ℤ, c (-n) = c n) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, (1 + |(n : ℝ)|) ^ k * |c n| ≤ C) ∧
      (∀ x : ℝ, HasSum (fun n : ℤ ↦ (c n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * x)) (G x : ℂ)) ∧
      (∀ x : ℝ, G x = ∑' n : ℤ, c n * Real.cos (2 * Real.pi * n * x)) := by
  obtain ⟨g, h, hg_sm, _, hg_ev, hh_ev, hg_nn, hh_nn, hg_0pos, hh_0, hg_int, _,
    hg_supp, _, hFg, _, hh_decay⟩ := exists_bluhm_fourier_pair hδ0
  let G : ℝ → ℝ := fun x ↦ ∑' m : ℤ, g (x + m)
  let c : ℤ → ℝ := fun n ↦ h n
  have hg_zero : ∀ y : ℝ, δ ≤ |y| → g y = 0 := fun y hy ↦ by
    by_contra hne
    have hlt : |y| < δ := abs_lt.mpr (hg_supp hne)
    linarith
  have hG_round : ∀ x : ℝ, G x = g (x - round x) :=
    periodize_eq_sub_round hδ1 hg_zero
  have hG_per : Function.Periodic G 1 := periodize_periodic hδ1 hg_zero
  have hG_ev : ∀ x : ℝ, G (-x) = G x := periodize_neg hg_ev
  have hG_nn : ∀ x : ℝ, 0 ≤ G x := fun x ↦ by rw [hG_round]; exact hg_nn _
  have hG_0pos : 0 < G 0 := by
    have h0 := periodize_eq_of_abs_sub_le_half hδ1 hg_zero (x := 0) (m := 0) (by norm_num)
    simp only [Int.cast_zero, sub_zero] at h0
    change 0 < ∑' m : ℤ, g (0 + m)
    rw [h0]
    exact hg_0pos
  have hG_supp : Function.support G ⊆ {x : ℝ | Real.distToInt x < δ} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq]
    by_contra hle
    push Not at hle
    apply hx
    rw [hG_round]
    exact hg_zero _ (by rwa [← Real.distToInt_def])
  have hG_tsupp : tsupport G ⊆ {x : ℝ | Real.distToInt x ≤ δ} :=
    closure_minimal (hG_supp.trans fun x hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx))
      (isClosed_Iic.preimage Real.continuous_distToInt)
  have hG_sm : ContDiff ℝ ∞ G := contDiff_periodization_of_tsupport hg_sm hδ1.le hg_zero
  have hG_int : ∫ x in (0 : ℝ)..1, G x = 1 := by
    simpa only [zero_add] using periodize_intervalIntegral hδ1 hg_zero hg_int 0
  have hc_nn : ∀ n : ℤ, 0 ≤ c n := fun n ↦ hh_nn n
  have hc_decay : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, (1 + |(n : ℝ)|) ^ k * |c n| ≤ C := by
    intro k
    obtain ⟨C, hCpos, hC⟩ := hh_decay k
    exact ⟨C, hCpos, fun n ↦ hC n⟩
  have hc_sum : Summable (fun n : ℤ ↦ c n) := by
    obtain ⟨C, hCpos, hC⟩ := hc_decay 2
    refine summable_int_of_decay_sq hc_nn hCpos.le fun n ↦ ?_
    simpa only [abs_of_nonneg (hc_nn n)] using hC n
  have hG_hasSum_fourier : ∀ x : ℝ, HasSum (fun n : ℤ ↦
      (c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x)) (G x : ℂ) :=
    periodize_hasSum_fourier hδ1 hg_sm hg_zero hFg hc_nn hc_sum
  have hG_cos : ∀ x : ℝ, G x = ∑' n : ℤ, c n * Real.cos (2 * Real.pi * n * x) :=
    periodize_eq_tsum_cos hδ1 hg_sm hg_zero hFg hc_nn hc_sum
  exact ⟨G, c, hG_sm, hG_per, hG_ev, hG_nn, hG_0pos, hG_supp, hG_tsupp, hG_int,
    hc_nn, by simpa [c] using hh_0, fun n ↦ by simpa [c, Int.cast_neg] using hh_ev (n : ℝ),
    hc_decay, hG_hasSum_fourier, hG_cos⟩

end GeneralRadius

/-! ### 8. Positive and Sharpness Witnesses -/

section Witnesses

/-- Sharpness witness: `bluhmGeneratorPeriodization` vanishes at `1 / 2` (midpoint between
consecutive integers, where `Real.distToInt (1 / 2) = 1 / 2 ≥ 1 / 4`). -/
theorem bluhmGeneratorPeriodization_half_eq_zero :
    bluhmGeneratorPeriodization (1 / 2) = 0 :=
  bluhmGeneratorPeriodization_eq_zero_of_le_distToInt
    (by rw [Real.distToInt_half]; norm_num)

/-- Sharpness witness: `bluhmGeneratorPeriodization` vanishes at `1 / 3`
(`Real.distToInt (1 / 3) = 1 / 3 ≥ 1 / 4`). -/
theorem bluhmGeneratorPeriodization_third_eq_zero :
    bluhmGeneratorPeriodization (1 / 3) = 0 :=
  bluhmGeneratorPeriodization_eq_zero_of_le_distToInt
    (by rw [Real.distToInt_eq_of_mem_Icc_zero_half ⟨by norm_num, by norm_num⟩]; norm_num)

/-- Positive localization witness: `bluhmGeneratorPeriodization` stays uniformly bounded below by a
strictly positive constant `c > 0` on a neighborhood `{x | Real.distToInt x ≤ η}` of `ℤ`. -/
theorem exists_pos_lower_bound_bluhmGeneratorPeriodization :
    ∃ c > 0, ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ x : ℝ, Real.distToInt x ≤ η → c ≤ bluhmGeneratorPeriodization x := by
  have hcont : ContinuousAt bluhmGenerator 0 := continuous_bluhmGenerator.continuousAt
  have hnhds : ∀ᶠ y in 𝓝 (0 : ℝ), bluhmGenerator 0 / 2 ≤ bluhmGenerator y :=
    hcont.eventually (le_mem_nhds (half_lt_self bluhmGenerator_zero_pos))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hnhds
  let η : ℝ := min (r / 2) (1 / 8)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (by norm_num)
  have hη_lt : η < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨bluhmGenerator 0 / 2, half_pos bluhmGenerator_zero_pos, η, ⟨hη_pos, hη_lt⟩, fun x hx ↦ ?_⟩
  rw [bluhmGeneratorPeriodization_eq_sub_round]
  apply hr
  rw [Real.dist_eq, sub_zero]
  rw [Real.distToInt_def] at hx
  exact hx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))

/-- Nontriviality witness: `bluhmGeneratorFourier` is strictly positive at some nonzero integer
frequency `n ≠ 0` (if all nonzero Fourier coefficients vanished, the constant-`1` cosine series
could not vanish at `1 / 2`). -/
theorem exists_ne_zero_bluhmGeneratorFourier_pos :
    ∃ n : ℤ, n ≠ 0 ∧ 0 < bluhmGeneratorFourier n := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ n : ℤ, n ≠ 0 → bluhmGeneratorFourier n = 0 := fun n hn ↦
    le_antisymm (hnone n hn) (bluhmGeneratorFourier_nonneg n)
  have hcos := bluhmGeneratorPeriodization_eq_tsum_cos (1 / 2)
  rw [tsum_eq_single (0 : ℤ)] at hcos
  · simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one,
      bluhmGeneratorFourier_zero, bluhmGeneratorPeriodization_half_eq_zero] at hcos
    norm_num at hcos
  · intro n hn
    simp [hzero n hn]

end Witnesses

end Fourier
