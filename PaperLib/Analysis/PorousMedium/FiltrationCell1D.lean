/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PorousMedium.FiltrationDistributional1D
public import PaperLib.Analysis.PorousMedium.FiltrationGrid1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.PorousMedium.CrandallLiggett
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cell Reconstruction, Uniform Bounds, and Compactness Helpers

Piecewise-constant cell reconstruction `stepCell1D` and `uScheme` for the coupled
finite-difference scheme `FiltrationGrid1D`, together with uniform `L¹`, `BV`, time-continuity,
and tightness bounds, a diagonal Kolmogorov–Riesz `L¹(ℝ)` compactness helper, finite-difference
approximation lemmas, and discrete summation by parts for `uGrid`.

## Main declarations

- `PorousMedium.stepCell1D`, `PorousMedium.integral_Iic_stepCell1D_sub`,
  `PorousMedium.integral_abs_stepCell1D_sub_shift`, `PorousMedium.integral_tail_stepCell1D_le`:
  piecewise-constant cell reconstruction and exact `L¹`, antiderivative, shift, and tail bounds.
- `PorousMedium.uScheme`, `PorousMedium.uScheme_uniform_bounds`: piecewise-constant cell density
  associated to `uGrid` and uniform `L¹`, `BV`, time-continuity, tightness, and antiderivative
  bounds.
- `PorousMedium.exists_diag_subseq_L1_of_kolmogorovRiesz`, `PorousMedium.second_diff_approx_c2`,
  `PorousMedium.discrete_ibp_uGrid`: diagonal `L¹(ℝ)` compactness, second-difference
  approximation, and discrete summation-by-parts helpers.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Piecewise-Constant Cell Reconstruction `stepCell1D` -/

section StepCell

/-- Piecewise-constant cell reconstruction of a grid sequence `f : ℤ → ℝ` with mesh size `dx`. -/
def stepCell1D (dx : ℝ) (f : ℤ → ℝ) (x : ℝ) : ℝ := f ⌊x / dx⌋

@[simp]
theorem stepCell1D_apply (dx : ℝ) (f : ℤ → ℝ) (x : ℝ) : stepCell1D dx f x = f ⌊x / dx⌋ := rfl

theorem stepCell1D_eq_sum {dx : ℝ} (hdx : 0 < dx) {f : ℤ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) (x : ℝ) :
    stepCell1D dx f x = ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
      Set.indicator (Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx)) (fun _ ↦ f k) x := by
  have hmem : ∀ k : ℤ, x ∈ Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) ↔ k = ⌊x / dx⌋ :=
    fun k ↦ by
      rw [Set.mem_Ico, ← le_div_iff₀ hdx, ← div_lt_iff₀ hdx, Int.floor_eq_iff.symm, eq_comm]
  by_cases hB : (B : ℤ) ≤ |⌊x / dx⌋|
  · rw [stepCell1D_apply, hf _ hB]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hx : x ∈ Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx)
    · have hk : k = ⌊x / dx⌋ := (hmem k).mp hx
      rw [Set.indicator_of_mem hx, hf k (hk ▸ hB)]
    · exact Set.indicator_of_notMem hx _
  · have hmem_B : ⌊x / dx⌋ ∈ Finset.Icc (-(B : ℤ)) B := by
      rw [Finset.mem_Icc]; push Not at hB; exact (abs_lt.mp hB).imp le_of_lt le_of_lt
    rw [Finset.sum_eq_single ⌊x / dx⌋
        (fun k _ hne ↦ Set.indicator_of_notMem ((hmem k).not.mpr hne) _)
        (fun habs ↦ (habs hmem_B).elim),
      Set.indicator_of_mem ((hmem _).mpr rfl), stepCell1D_apply]

theorem integrable_stepCell1D {dx : ℝ} (hdx : 0 < dx) {f : ℤ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) : Integrable (stepCell1D dx f) := by
  have heq : stepCell1D dx f = fun x ↦ ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
      Set.indicator (Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx)) (fun _ ↦ f k) x :=
    funext (stepCell1D_eq_sum hdx hf)
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦
    (integrableOn_const (C := f k) (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico

theorem integral_stepCell1D {dx : ℝ} (hdx : 0 < dx) {f : ℤ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) :
    ∫ x, stepCell1D dx f x = dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, f k := by
  have heq : stepCell1D dx f = fun x ↦ ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
      Set.indicator (Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx)) (fun _ ↦ f k) x :=
    funext (stepCell1D_eq_sum hdx hf)
  rw [heq, MeasureTheory.integral_finsetSum _ fun k _ ↦
      (integrableOn_const (C := f k) (hs := measure_Ico_lt_top.ne)).integrable_indicator
        measurableSet_Ico,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const,
    Real.volume_real_Ico_of_le (by linarith : (k : ℝ) * dx ≤ ((k : ℝ) + 1) * dx), smul_eq_mul]
  ring

private lemma sum_Ico_sub_int (F : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (F (k + 1) - F k) = F b - F a := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + m := by omega
  rw [hb]; clear hm hb hab b
  induction m with
  | zero => simp
  | succ m ih =>
      have hs : Finset.Ico a (a + ((m + 1 : ℕ) : ℤ)) =
          Finset.Ico a (a + (m : ℤ)) ∪ {a + (m : ℤ)} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hs, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
        Finset.sum_singleton, ih, Nat.cast_add, Nat.cast_one]
      ring_nf

theorem integral_Iic_stepCell1D_sub {dx : ℝ} (hdx : 0 < dx) {f : ℤ → ℝ} {g : ℝ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0)
    (hg_floor : ∀ x : ℝ, g x = g ((⌊x / dx⌋ : ℝ) * dx))
    (hg_lo : ∀ k : ℤ, k ≤ -(B : ℤ) → g ((k : ℝ) * dx) = 0)
    (hg_step : ∀ k : ℤ, g (((k + 1 : ℤ) : ℝ) * dx) - g ((k : ℝ) * dx) = dx * f k) (x : ℝ) :
    |g x - ∫ y in Set.Iic x, stepCell1D dx f y| ≤ dx * |f ⌊x / dx⌋| := by
  set k₀ : ℤ := ⌊x / dx⌋
  set A : ℕ := B + Int.natAbs k₀ + 1
  have hfA : ∀ k : ℤ, (A : ℤ) ≤ |k| → f k = 0 := fun k hk ↦ hf k (by omega)
  have hk0_lo : -(A : ℤ) ≤ k₀ := by dsimp [A]; omega
  have hgx : g x = dx * ∑ k ∈ Finset.Ico (-(A : ℤ)) k₀, f k := by
    have hsum := sum_Ico_sub_int (fun k : ℤ ↦ g ((k : ℝ) * dx)) hk0_lo
    have hcongr : ∑ k ∈ Finset.Ico (-(A : ℤ)) k₀,
          (g (((k + 1 : ℤ) : ℝ) * dx) - g ((k : ℝ) * dx)) =
        dx * ∑ k ∈ Finset.Ico (-(A : ℤ)) k₀, f k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hg_step k
    rw [← hcongr, hsum, hg_lo (-(A : ℤ)) (by dsimp [A]; omega), sub_zero, hg_floor x]
  have hk0_le : (k₀ : ℝ) * dx ≤ x := (le_div_iff₀ hdx).mp (Int.floor_le (x / dx))
  have hk0_lt : x < ((k₀ : ℝ) + 1) * dx := (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one (x / dx))
  have heq : (Set.Iic x).indicator (stepCell1D dx f) = fun y ↦
      ∑ k ∈ Finset.Icc (-(A : ℤ)) A, Set.indicator
        (Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) ∩ Set.Iic x) (fun _ ↦ f k) y := by
    ext y
    rw [Set.indicator_apply, stepCell1D_eq_sum hdx hfA y]
    split_ifs with hy
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hky : y ∈ Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx)
      · simp [hky, hy]
      · simp [hky]
    · symm
      exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem
        (fun (h : y ∈ Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) ∩ Set.Iic x) ↦ hy h.2) _
  have hint_eq : ∫ y in Set.Iic x, stepCell1D dx f y =
      dx * ∑ k ∈ Finset.Ico (-(A : ℤ)) k₀, f k + (x - (k₀ : ℝ) * dx) * f k₀ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iic, heq,
      MeasureTheory.integral_finsetSum _ fun k _ ↦
        (integrableOn_const (C := f k) (hs := ((measure_Ico_lt_top.trans_le'
          (measure_mono Set.inter_subset_left)).ne))).integrable_indicator
          (measurableSet_Ico.inter measurableSet_Iic)]
    have hk0_mem : k₀ ∈ Finset.Icc (-(A : ℤ)) A := by rw [Finset.mem_Icc]; dsimp [A]; omega
    rw [← Finset.add_sum_erase _ _ hk0_mem]
    have hsplit : (Finset.Icc (-(A : ℤ)) A).erase k₀ =
        Finset.Ico (-(A : ℤ)) k₀ ∪ Finset.Ioc k₀ A := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
        Finset.mem_Ico, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ico (-(A : ℤ)) k₀) (Finset.Ioc k₀ A) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hterm0 : ∫ y, Set.indicator (Set.Ico ((k₀ : ℝ) * dx) (((k₀ : ℝ) + 1) * dx) ∩ Set.Iic x)
        (fun _ ↦ f k₀) y = (x - (k₀ : ℝ) * dx) * f k₀ := by
      have hinter : Set.Ico ((k₀ : ℝ) * dx) (((k₀ : ℝ) + 1) * dx) ∩ Set.Iic x =
          Set.Icc ((k₀ : ℝ) * dx) x := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans_lt hk0_lt⟩, h3⟩⟩
      rw [hinter, MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le hk0_le, smul_eq_mul]
    have hlo_sum : ∑ k ∈ Finset.Ico (-(A : ℤ)) k₀, ∫ y, Set.indicator
        (Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) ∩ Set.Iic x) (fun _ ↦ f k) y =
        dx * ∑ k ∈ Finset.Ico (-(A : ℤ)) k₀, f k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < k₀ := (Finset.mem_Ico.mp hk).2
      have hle : ((k : ℝ) + 1) * dx ≤ x :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ k₀)) hdx.le).trans
          hk0_le
      have hinter : Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) ∩ Set.Iic x =
          Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) :=
        Set.inter_eq_left.mpr fun _ hy ↦ hy.2.le.trans hle
      rw [hinter, MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const,
        Real.volume_real_Ico_of_le (by linarith : (k : ℝ) * dx ≤ ((k : ℝ) + 1) * dx),
        smul_eq_mul]; ring
    have hhi_sum : ∑ k ∈ Finset.Ioc k₀ A, ∫ y, Set.indicator
        (Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) ∩ Set.Iic x) (fun _ ↦ f k) y = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_gt : k₀ < k := (Finset.mem_Ioc.mp hk).1
      have hge : x < (k : ℝ) * dx := hk0_lt.trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k₀ + 1 ≤ k)) hdx.le)
      have hinter : Set.Ico ((k : ℝ) * dx) (((k : ℝ) + 1) * dx) ∩ Set.Iic x = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_and, not_le]; intro hy; linarith [hy.1]
      simp [hinter]
    rw [hterm0, hlo_sum, hhi_sum, add_zero, add_comm]
  rw [hgx, hint_eq, sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hk0_le)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private lemma stepCell1D_shift_small {dx : ℝ} (hdx : 0 < dx) {f : ℤ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : s < dx) :
    ∫ x, |stepCell1D dx f (x + s) - stepCell1D dx f x| ≤
      s * ∑ k ∈ Finset.Icc (-(B : ℤ) - 1) B, |f (k + 1) - f k| := by
  have hint_f : Integrable (stepCell1D dx f) := integrable_stepCell1D hdx hf
  let rhs : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.Icc (-(B : ℤ) - 1) B,
    Set.indicator (Set.Ico (((k : ℝ) + 1) * dx - s) (((k : ℝ) + 1) * dx))
      (fun _ ↦ |f (k + 1) - f k|) x
  have hrhs_int : Integrable rhs := integrable_finsetSum _ fun k _ ↦
    (integrableOn_const (C := |f (k + 1) - f k|)
      (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  have hpt : ∀ x : ℝ, |stepCell1D dx f (x + s) - stepCell1D dx f x| ≤ rhs x := fun x ↦ by
    set k := ⌊x / dx⌋
    have hk_le : (k : ℝ) * dx ≤ x := (le_div_iff₀ hdx).mp (Int.floor_le (x / dx))
    have hk_lt : x < ((k : ℝ) + 1) * dx := (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one (x / dx))
    have hnn_sum : ∀ j ∈ Finset.Icc (-(B : ℤ) - 1) B,
        0 ≤ Set.indicator (Set.Ico (((j : ℝ) + 1) * dx - s) (((j : ℝ) + 1) * dx))
          (fun _ ↦ |f (j + 1) - f j|) x := fun j _ ↦ by
      rw [Set.indicator_apply]; split_ifs <;> positivity
    by_cases hx : x < ((k : ℝ) + 1) * dx - s
    · have hfl : ⌊(x + s) / dx⌋ = k := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ hdx).mpr (by linarith), (div_lt_iff₀ hdx).mpr (by linarith)⟩
      rw [stepCell1D_apply, stepCell1D_apply, hfl, sub_self, abs_zero]
      exact Finset.sum_nonneg hnn_sum
    · push Not at hx
      have hfl : ⌊(x + s) / dx⌋ = k + 1 := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ hdx).mpr (by push_cast; linarith),
         (div_lt_iff₀ hdx).mpr (by push_cast; linarith)⟩
      simp only [stepCell1D_apply, hfl]
      by_cases hk_mem : k ∈ Finset.Icc (-(B : ℤ) - 1) B
      · have hk_ind : x ∈ Set.Ico (((k : ℝ) + 1) * dx - s) (((k : ℝ) + 1) * dx) := ⟨hx, hk_lt⟩
        have hsum := Finset.single_le_sum hnn_sum hk_mem
        rwa [Set.indicator_of_mem hk_ind] at hsum
      · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_mem
        have h0 : f (k + 1) - f k = 0 := by
          rcases hk_mem with h1 | h2
          · rw [hf (k + 1) (by rw [abs_of_neg (by omega)]; omega),
              hf k (by rw [abs_of_neg (by omega)]; omega), sub_self]
          · rw [hf (k + 1) (by rw [abs_of_nonneg (by omega)]; omega),
              hf k (by rw [abs_of_nonneg (by omega)]; omega), sub_self]
        rw [h0, abs_zero]
        exact Finset.sum_nonneg hnn_sum
  refine (integral_mono (((hint_f.comp_add_right s).sub hint_f).abs) hrhs_int hpt).trans_eq ?_
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
      (integrableOn_const (C := |f (k + 1) - f k|)
        (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const,
    Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]; ring

private lemma stepCell1D_shift_dx {dx : ℝ} (hdx : 0 < dx) {f : ℤ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) :
    ∫ x, |stepCell1D dx f (x + dx) - stepCell1D dx f x| =
      dx * ∑ k ∈ Finset.Icc (-(B : ℤ) - 1) B, |f (k + 1) - f k| := by
  let g : ℤ → ℝ := fun k ↦ |f (k + 1) - f k|
  have hg_supp : ∀ k : ℤ, ((B + 1 : ℕ) : ℤ) ≤ |k| → g k = 0 := fun k hk ↦ by
    dsimp only [g]
    rcases le_or_gt 0 k with hk0 | hk0
    · rw [abs_of_nonneg hk0] at hk
      rw [hf (k + 1) (by rw [abs_of_nonneg (by omega)]; omega),
        hf k (by rw [abs_of_nonneg hk0]; omega), sub_self, abs_zero]
    · rw [abs_of_neg hk0] at hk
      rw [hf (k + 1) (by rw [abs_of_nonpos (by omega)]; omega),
        hf k (by rw [abs_of_neg hk0]; omega), sub_self, abs_zero]
  have hfl : ∀ x : ℝ, ⌊(x + dx) / dx⌋ = ⌊x / dx⌋ + 1 := fun x ↦ by
    rw [add_div, div_self hdx.ne', Int.floor_add_one]
  have heq : (fun x ↦ |stepCell1D dx f (x + dx) - stepCell1D dx f x|) = stepCell1D dx g := by
    ext x; simp [stepCell1D_apply, hfl, g]
  rw [heq, integral_stepCell1D hdx hg_supp]
  congr 1
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k hk hnot ↦ ?_).symm
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk hnot
  rcases hnot with h1 | h2
  · omega
  · dsimp only [g]; rw [hf (k + 1) (by rw [abs_of_nonneg (by omega)]; omega),
      hf k (by rw [abs_of_nonneg (by omega)]; omega), sub_self, abs_zero]

private lemma integral_abs_stepCell1D_shift_add {dx : ℝ} {f : ℤ → ℝ}
    (hf : Integrable (stepCell1D dx f)) (a b : ℝ) :
    ∫ x, |stepCell1D dx f (x + (a + b)) - stepCell1D dx f x| ≤
      (∫ x, |stepCell1D dx f (x + b) - stepCell1D dx f x|) +
        ∫ x, |stepCell1D dx f (x + a) - stepCell1D dx f x| := by
  have hint0 : Integrable (fun x ↦ |stepCell1D dx f (x + (a + b)) - stepCell1D dx f x|) :=
    ((hf.comp_add_right (a + b)).sub hf).abs
  have hint1 : Integrable (fun x ↦
      |stepCell1D dx f (x + a + b) - stepCell1D dx f (x + a)|) :=
    ((hf.comp_add_right (a + b)).sub (hf.comp_add_right a)).abs.congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, add_assoc])
  have hint2 : Integrable (fun x ↦ |stepCell1D dx f (x + a) - stepCell1D dx f x|) :=
    ((hf.comp_add_right a).sub hf).abs
  have htri : ∀ x : ℝ, |stepCell1D dx f (x + (a + b)) - stepCell1D dx f x| ≤
      |stepCell1D dx f (x + a + b) - stepCell1D dx f (x + a)| +
      |stepCell1D dx f (x + a) - stepCell1D dx f x| := fun x ↦ by
    rw [add_assoc]; exact abs_sub_le _ _ _
  have hshift : ∫ x, |stepCell1D dx f (x + a + b) - stepCell1D dx f (x + a)| =
      ∫ x, |stepCell1D dx f (x + b) - stepCell1D dx f x| := by
    let F : ℝ → ℝ := fun y ↦ |stepCell1D dx f (y + b) - stepCell1D dx f y|
    have hrew : (fun x ↦ |stepCell1D dx f (x + a + b) - stepCell1D dx f (x + a)|) =
        fun x ↦ F (x + a) := by
      ext x; simp [F, add_assoc]
    rw [hrew]
    exact integral_add_right_eq_self F a
  calc ∫ x, |stepCell1D dx f (x + (a + b)) - stepCell1D dx f x|
      ≤ ∫ x, (|stepCell1D dx f (x + a + b) - stepCell1D dx f (x + a)| +
          |stepCell1D dx f (x + a) - stepCell1D dx f x|) :=
        integral_mono hint0 (hint1.add hint2) htri
    _ = (∫ x, |stepCell1D dx f (x + a + b) - stepCell1D dx f (x + a)|) +
        ∫ x, |stepCell1D dx f (x + a) - stepCell1D dx f x| := integral_add hint1 hint2
    _ = (∫ x, |stepCell1D dx f (x + b) - stepCell1D dx f x|) +
        ∫ x, |stepCell1D dx f (x + a) - stepCell1D dx f x| := by rw [hshift]

private lemma stepCell1D_shift_nat {dx : ℝ} (hdx : 0 < dx) {f : ℤ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) (m : ℕ) :
    ∫ x, |stepCell1D dx f (x + (m : ℝ) * dx) - stepCell1D dx f x| ≤
      (m : ℝ) * dx * ∑ k ∈ Finset.Icc (-(B : ℤ) - 1) B, |f (k + 1) - f k| := by
  have hint_f : Integrable (stepCell1D dx f) := integrable_stepCell1D hdx hf
  induction m with
  | zero => simp
  | succ m ih =>
      have hrew : ((m + 1 : ℕ) : ℝ) * dx = (m : ℝ) * dx + dx := by push_cast; ring
      rw [hrew]
      refine (integral_abs_stepCell1D_shift_add hint_f ((m : ℝ) * dx) dx).trans ?_
      rw [stepCell1D_shift_dx hdx hf]
      linarith

theorem integral_abs_stepCell1D_sub_shift {dx : ℝ} (hdx : 0 < dx) {f : ℤ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) (h : ℝ) :
    ∫ x, |stepCell1D dx f (x + h) - stepCell1D dx f x| ≤
      |h| * ∑ k ∈ Finset.Icc (-(B : ℤ) - 1) B, |f (k + 1) - f k| := by
  have hint_f : Integrable (stepCell1D dx f) := integrable_stepCell1D hdx hf
  set S := ∑ k ∈ Finset.Icc (-(B : ℤ) - 1) B, |f (k + 1) - f k|
  have hnonneg : ∀ r : ℝ, 0 ≤ r →
      ∫ x, |stepCell1D dx f (x + r) - stepCell1D dx f x| ≤ r * S := fun r hr ↦ by
    set m : ℕ := ⌊r / dx⌋₊
    set s : ℝ := r - (m : ℝ) * dx
    have hs0 : 0 ≤ s := by
      have := (le_div_iff₀ hdx).mp (Nat.floor_le (div_nonneg hr hdx.le))
      dsimp [s]; linarith
    have hs_lt : s < dx := by
      have := (div_lt_iff₀ hdx).mp (Nat.lt_floor_add_one (r / dx))
      dsimp [s]; linarith
    have hr_eq : r = (m : ℝ) * dx + s := by dsimp [s]; ring
    rw [hr_eq]
    refine (integral_abs_stepCell1D_shift_add hint_f ((m : ℝ) * dx) s).trans ?_
    have h1 : ∫ x, |stepCell1D dx f (x + s) - stepCell1D dx f x| ≤ s * S :=
      stepCell1D_shift_small hdx hf hs0 hs_lt
    have h2 : ∫ x, |stepCell1D dx f (x + (m : ℝ) * dx) - stepCell1D dx f x| ≤
        (m : ℝ) * dx * S := stepCell1D_shift_nat hdx hf m
    calc (∫ x, |stepCell1D dx f (x + s) - stepCell1D dx f x|) +
          ∫ x, |stepCell1D dx f (x + (m : ℝ) * dx) - stepCell1D dx f x|
        ≤ s * S + (m : ℝ) * dx * S := add_le_add h1 h2
      _ = ((m : ℝ) * dx + s) * S := by ring
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]; exact hnonneg h hh
  · have heq : ∫ x, |stepCell1D dx f (x + h) - stepCell1D dx f x| =
        ∫ x, |stepCell1D dx f (x + (-h)) - stepCell1D dx f x| := by
      rw [← integral_add_right_eq_self (fun x ↦ |stepCell1D dx f (x + h) - stepCell1D dx f x|)
        (-h)]
      congr 1; ext x; rw [neg_add_cancel_right, abs_sub_comm]
    rw [heq, abs_of_nonpos hh]; exact hnonneg (-h) (neg_nonneg.mpr hh)

theorem integral_tail_stepCell1D_le {dx : ℝ} (hdx : 0 < dx) (hdx1 : dx ≤ 1) {f : ℤ → ℝ} {B : ℕ}
    (hf : ∀ k : ℤ, (B : ℤ) ≤ |k| → f k = 0) {R : ℝ} (hR : 1 < R) :
    ∫ x in {x : ℝ | R < |x|}, |stepCell1D dx f x| ≤
      ((R - 1) ^ 2)⁻¹ * (dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, ((k : ℝ) * dx) ^ 2 * |f k|) := by
  have hR1 : 0 < R - 1 := sub_pos.mpr hR
  let g : ℤ → ℝ := fun k ↦ ((k : ℝ) * dx) ^ 2 * |f k|
  have hg_supp : ∀ k : ℤ, (B : ℤ) ≤ |k| → g k = 0 := fun k hk ↦ by
    dsimp only [g]; rw [hf k hk, abs_zero, mul_zero]
  have hind_le : ∀ x : ℝ, ({x : ℝ | R < |x|}.indicator (fun x ↦ |stepCell1D dx f x|)) x ≤
      ((R - 1) ^ 2)⁻¹ * stepCell1D dx g x := fun x ↦ by
    by_cases hx : R < |x|
    · rw [Set.indicator_of_mem hx]
      have hk_bd : R - 1 ≤ |(⌊x / dx⌋ : ℝ) * dx| := by
        rcases lt_or_ge 0 x with hx0 | hx0
        · rw [abs_of_pos hx0] at hx
          have h1 : R - dx < (⌊x / dx⌋ : ℝ) * dx := by
            have := (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one (x / dx)); linarith
          rw [abs_of_pos (by linarith)]; linarith
        · have hnx : R < -x := by rwa [abs_of_nonpos hx0] at hx
          have h1 : (⌊x / dx⌋ : ℝ) * dx ≤ x := (le_div_iff₀ hdx).mp (Int.floor_le (x / dx))
          rw [abs_of_neg (by linarith)]; linarith
      have hsq : (R - 1) ^ 2 ≤ ((⌊x / dx⌋ : ℝ) * dx) ^ 2 := by
        have h := pow_le_pow_left₀ hR1.le hk_bd 2; rwa [sq_abs] at h
      have hfin := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsq (abs_nonneg (stepCell1D dx f x)))
        (inv_nonneg.mpr (sq_nonneg (R - 1)))
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hR1.ne'), one_mul] at hfin
      simpa [stepCell1D_apply, g, mul_assoc] using hfin
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hmeas : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [← MeasureTheory.integral_indicator hmeas]
  refine (integral_mono ((integrable_stepCell1D hdx hf).abs.indicator hmeas)
    ((integrable_stepCell1D hdx hg_supp).const_mul _) hind_le).trans_eq ?_
  rw [MeasureTheory.integral_const_mul, integral_stepCell1D hdx hg_supp]

end StepCell

/-! ### 2. Coupled Cell Density `uScheme` and Uniform `L¹` / `BV` / Tightness Bounds -/

section UScheme

/-- Piecewise-constant cell density reconstruction associated to `uGrid`. -/
def uScheme (modΨ : ℝ → ℝ) (L : ℝ) (v₀ : ℝ → ℝ) (N : ℕ) (x t : ℝ) : ℝ :=
  stepCell1D (schemeDx N) (uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊) x

@[simp]
theorem uScheme_apply (modΨ : ℝ → ℝ) (L : ℝ) (v₀ : ℝ → ℝ) (N : ℕ) (x t : ℝ) :
    uScheme modΨ L v₀ N x t =
      stepCell1D (schemeDx N)
        (uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊) x := rfl

private lemma stepCell1D_uGrid_bounds {modΨ u₀ : ℝ → ℝ} (hmod0 : modΨ 0 = 0)
    {L M R₀ : ℝ} (hL : 1 ≤ L)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    (hu₀_int : Integrable u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ M)
    (hu₀_supp : ∀ x, R₀ ≤ |x| → u₀ x = 0) (N : ℕ) (n : ℕ) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let dx := schemeDx N
    let dt := schemeDt L N
    let K₀ := ⌈R₀ / dx⌉₊ + 1
    (∀ k : ℤ, 0 ≤ uGrid modΨ dt dx v₀ n k ∧ uGrid modΨ dt dx v₀ n k ≤ M) ∧
    (∀ k : ℤ, ((K₀ + n : ℕ) : ℤ) ≤ |k| → uGrid modΨ dt dx v₀ n k = 0) ∧
    (∀ k : ℤ, k ≤ -((K₀ + n : ℕ) : ℤ) → vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) = 0) ∧
    (∀ k : ℤ, ((K₀ + n : ℕ) : ℤ) ≤ k → vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) = ∫ y, u₀ y) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hdx := schemeDx_pos N
  have hdt := schemeDt_pos hL_pos N
  have hcfl : 2 * L * schemeDt L N ≤ (schemeDx N) ^ 2 := by
    rw [schemeDt_def]; field_simp [hL_pos.ne']; rfl
  have hz := uGrid_zero_bounds modΨ (schemeDt L N) hdx hu₀_int hu₀_nn hu₀_le hu₀_supp
  exact uGrid_prop_ind modΨ hmod0 hdx hdt.le hcfl hmod hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 n

lemma uScheme_uniform_bounds {modΨ u₀ : ℝ → ℝ} (hmod0 : modΨ 0 = 0)
    (hmod_cd : ContDiff ℝ 2 modΨ) {L M R₀ T : ℝ} (hL : 1 ≤ L) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hmod : ∀ a b : ℝ, a ≤ b → 0 ≤ modΨ b - modΨ a ∧ modΨ b - modΨ a ≤ L * (b - a))
    (hu₀_cd : ContDiff ℝ ∞ u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ M)
    (hu₀_supp : ∀ x, R₀ ≤ |x| → u₀ x = 0) :
    let v₀ : ℝ → ℝ := fun x ↦ ∫ y in Set.Iic x, u₀ y
    let uN : ℕ → ℝ → ℝ → ℝ := uScheme modΨ L v₀
    ∃ C_TV C_t C_m2 : ℝ, 0 ≤ C_TV ∧ 0 ≤ C_t ∧ 0 ≤ C_m2 ∧
      (∀ N x, ∀ t ∈ Set.Icc 0 T, 0 ≤ uN N x t ∧ uN N x t ≤ M) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ uN N x t) ∧
        ∫ x, |uN N x t| ≤ ∫ y, u₀ y) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, ∀ h : ℝ,
        ∫ x, |uN N (x + h) t - uN N x t| ≤ C_TV * |h|) ∧
      (∀ N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
        ∫ x, |uN N x t₁ - uN N x t₂| ≤ C_t * (|t₁ - t₂| + schemeDt L N)) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, ∀ R : ℝ, 1 < R →
        ∫ x in {x : ℝ | R < |x|}, |uN N x t| ≤ ((R - 1) ^ 2)⁻¹ * C_m2) ∧
      (∀ N x, ∀ t ∈ Set.Icc 0 T,
        |vGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊ x -
          ∫ y in Set.Iic x, uN N y t| ≤ M * schemeDx N) := by
  intro v₀ uN
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hu₀_int : Integrable u₀ := integrable_of_bounded_supp hu₀_cd.continuous hu₀_supp
  have hMtot_nn : 0 ≤ ∫ y, u₀ y := integral_nonneg hu₀_nn
  obtain ⟨C_TV, C_t, hCTV0, hCt0, htv⟩ := uGrid_tv_and_time_bounds hmod0 hmod_cd hL_pos.le hR₀
    hmod hu₀_cd hu₀_nn hu₀_le hu₀_supp
  let C_m2 : ℝ := ((R₀ + 2) ^ 2 + 2 * T * L) * ∫ y, u₀ y
  have hCm20 : 0 ≤ C_m2 := mul_nonneg (by positivity) hMtot_nn
  have hcfl : ∀ N, 2 * L * schemeDt L N ≤ (schemeDx N) ^ 2 := fun N ↦ by
    rw [schemeDt_def]; field_simp [hL_pos.ne']; rfl
  have hprop : ∀ N n,
      (∀ k : ℤ, 0 ≤ uGrid modΨ (schemeDt L N) (schemeDx N) v₀ n k ∧
        uGrid modΨ (schemeDt L N) (schemeDx N) v₀ n k ≤ M) ∧
      (∀ k : ℤ, (((⌈R₀ / schemeDx N⌉₊ + 1 + n : ℕ)) : ℤ) ≤ |k| →
        uGrid modΨ (schemeDt L N) (schemeDx N) v₀ n k = 0) ∧
      (∀ k : ℤ, k ≤ -(((⌈R₀ / schemeDx N⌉₊ + 1 + n : ℕ)) : ℤ) →
        vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n ((k : ℝ) * schemeDx N) = 0) ∧
      (∀ k : ℤ, (((⌈R₀ / schemeDx N⌉₊ + 1 + n : ℕ)) : ℤ) ≤ k →
        vGrid modΨ (schemeDt L N) (schemeDx N) v₀ n ((k : ℝ) * schemeDx N) = ∫ y, u₀ y) :=
    fun N n ↦ stepCell1D_uGrid_bounds hmod0 hL hmod hu₀_int hu₀_nn hu₀_le hu₀_supp N n
  refine ⟨C_TV, C_t, C_m2, hCTV0, hCt0, hCm20, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N x t _
    exact (hprop N ⌊t / schemeDt L N⌋₊).1 ⌊x / schemeDx N⌋
  · intro N t _
    have hdx := schemeDx_pos N
    have hsupp : ∀ k : ℤ, ((⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊ : ℕ) : ℤ) ≤ |k| →
        uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊ k = 0 :=
      (hprop N ⌊t / schemeDt L N⌋₊).2.1
    refine ⟨integrable_stepCell1D hdx hsupp, ?_⟩
    have heq : (fun x ↦ |uN N x t|) = stepCell1D (schemeDx N)
        (uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊) := by
      ext x; exact abs_of_nonneg ((hprop N ⌊t / schemeDt L N⌋₊).1 _).1
    rw [heq, integral_stepCell1D hdx hsupp]
    set B := ⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊
    have hIcc : Finset.Icc (-(B : ℤ)) B = Finset.Ico (-(B : ℤ)) ((B : ℤ) + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, sum_Ico_uGrid_eq modΨ hdx v₀ ⌊t / schemeDt L N⌋₊ (by omega),
      (hprop N ⌊t / schemeDt L N⌋₊).2.2.1 _ le_rfl,
      (hprop N ⌊t / schemeDt L N⌋₊).2.2.2 _ (by omega), sub_zero]
  · intro N t _ h
    have hdx := schemeDx_pos N
    have hdt := schemeDt_pos hL_pos N
    have hsupp : ∀ k : ℤ, ((⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊ : ℕ) : ℤ) ≤ |k| →
        uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊ k = 0 :=
      (hprop N ⌊t / schemeDt L N⌋₊).2.1
    have hsh := integral_abs_stepCell1D_sub_shift hdx hsupp h
    have hsub : Finset.Icc (-((⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊ : ℕ) : ℤ) - 1)
          (⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊ : ℕ) ⊆
        Finset.Icc (-((⌈R₀ / schemeDx N⌉₊ + 1 + 1 + ⌊t / schemeDt L N⌋₊ : ℕ) : ℤ))
          (⌈R₀ / schemeDx N⌉₊ + 1 + 1 + ⌊t / schemeDt L N⌋₊ : ℕ) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    have htv1 := (htv hdx (schemeDx_le_one N) hdt.le (hcfl N) ⌊t / schemeDt L N⌋₊).1
    have hle : ∑ k ∈ Finset.Icc (-((⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊ : ℕ) : ℤ) - 1)
          (⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊ : ℕ),
        |uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊ (k + 1) -
          uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊ k| ≤ C_TV :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans htv1
    calc ∫ x, |uN N (x + h) t - uN N x t|
        ≤ |h| * ∑ k ∈ Finset.Icc (-((⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊ : ℕ) : ℤ) - 1)
              (⌈R₀ / schemeDx N⌉₊ + 1 + ⌊t / schemeDt L N⌋₊ : ℕ),
            |uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊ (k + 1) -
              uGrid modΨ (schemeDt L N) (schemeDx N) v₀ ⌊t / schemeDt L N⌋₊ k| := hsh
      _ ≤ |h| * C_TV := mul_le_mul_of_nonneg_left hle (abs_nonneg h)
      _ = C_TV * |h| := mul_comm _ _
  · intro N t₁ ht₁ t₂ ht₂
    let dx := schemeDx N
    let dt := schemeDt L N
    have hdx := schemeDx_pos N
    have hdt := schemeDt_pos hL_pos N
    have hstep_int : ∀ m : ℕ,
        ∫ x, |stepCell1D dx (uGrid modΨ dt dx v₀ (m + 1)) x -
            stepCell1D dx (uGrid modΨ dt dx v₀ m) x| ≤ C_t * dt := fun m ↦ by
      let f : ℤ → ℝ := fun k ↦ |uGrid modΨ dt dx v₀ (m + 1) k - uGrid modΨ dt dx v₀ m k|
      have hf_supp : ∀ k : ℤ, ((⌈R₀ / schemeDx N⌉₊ + 1 + 1 + m : ℕ) : ℤ) ≤ |k| → f k = 0 := by
        intro k hk
        dsimp only [f]
        have h1 := (hprop N (m + 1)).2.1 k (by push_cast at hk ⊢; omega)
        have h0 := (hprop N m).2.1 k (by push_cast at hk ⊢; omega)
        rw [h1, h0, sub_self, abs_zero]
      have heq : (fun x ↦ |stepCell1D dx (uGrid modΨ dt dx v₀ (m + 1)) x -
          stepCell1D dx (uGrid modΨ dt dx v₀ m) x|) = stepCell1D dx f := rfl
      rw [heq, integral_stepCell1D hdx hf_supp]
      exact (htv hdx (schemeDx_le_one N) hdt.le (hcfl N) m).2
    have hdiff_nat : ∀ a b : ℕ, a ≤ b →
        ∫ x, |stepCell1D dx (uGrid modΨ dt dx v₀ b) x -
            stepCell1D dx (uGrid modΨ dt dx v₀ a) x| ≤ C_t * ((b : ℝ) - a) * dt := fun a b hab ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
          have hia := integrable_stepCell1D hdx (hprop N a).2.1
          have hid := integrable_stepCell1D hdx (hprop N (a + d)).2.1
          have his := integrable_stepCell1D hdx (hprop N (a + d + 1)).2.1
          have his' := integrable_stepCell1D hdx (hprop N (a + (d + 1))).2.1
          have htri : ∀ x : ℝ,
              |stepCell1D dx (uGrid modΨ dt dx v₀ (a + (d + 1))) x -
                  stepCell1D dx (uGrid modΨ dt dx v₀ a) x| ≤
                |stepCell1D dx (uGrid modΨ dt dx v₀ (a + d + 1)) x -
                    stepCell1D dx (uGrid modΨ dt dx v₀ (a + d)) x| +
                  |stepCell1D dx (uGrid modΨ dt dx v₀ (a + d)) x -
                    stepCell1D dx (uGrid modΨ dt dx v₀ a) x| := fun x ↦ by
            rw [← Nat.add_assoc]; exact abs_sub_le _ _ _
          have hint_lhs : Integrable (fun x ↦
              |stepCell1D dx (uGrid modΨ dt dx v₀ (a + (d + 1))) x -
                stepCell1D dx (uGrid modΨ dt dx v₀ a) x|) := (his'.sub hia).abs
          have hint_r1 : Integrable (fun x ↦
              |stepCell1D dx (uGrid modΨ dt dx v₀ (a + d + 1)) x -
                stepCell1D dx (uGrid modΨ dt dx v₀ (a + d)) x|) := (his.sub hid).abs
          have hint_r2 : Integrable (fun x ↦
              |stepCell1D dx (uGrid modΨ dt dx v₀ (a + d)) x -
                stepCell1D dx (uGrid modΨ dt dx v₀ a) x|) := (hid.sub hia).abs
          have hmono := (integral_mono hint_lhs (hint_r1.add hint_r2) htri).trans_eq
            (integral_add hint_r1 hint_r2)
          have h1 := hstep_int (a + d)
          have h2 := ih (Nat.le_add_right a d)
          push_cast at h1 h2 ⊢
          nlinarith
    set n₁ := ⌊t₁ / dt⌋₊
    set n₂ := ⌊t₂ / dt⌋₊
    have hndiff : |(n₁ : ℝ) - n₂| * dt ≤ |t₁ - t₂| + dt := by
      have hn1_lo : t₁ - dt < (n₁ : ℝ) * dt := by
        have := Nat.lt_floor_add_one (t₁ / dt); linarith [(div_lt_iff₀ hdt).mp this]
      have hn1_hi : (n₁ : ℝ) * dt ≤ t₁ :=
        (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht₁.1 hdt.le))
      have hn2_lo : t₂ - dt < (n₂ : ℝ) * dt := by
        have := Nat.lt_floor_add_one (t₂ / dt); linarith [(div_lt_iff₀ hdt).mp this]
      have hn2_hi : (n₂ : ℝ) * dt ≤ t₂ :=
        (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht₂.1 hdt.le))
      have hpos : |(n₁ : ℝ) * dt - n₂ * dt| ≤ |t₁ - t₂| + dt := by
        rw [abs_le]
        rcases le_total t₁ t₂ with h12 | h12
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]; constructor <;> linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h12)]; constructor <;> linarith
      rwa [← sub_mul, abs_mul, abs_of_pos hdt] at hpos
    have hbound : ∫ x, |uN N x t₁ - uN N x t₂| ≤ C_t * |(n₁ : ℝ) - n₂| * dt := by
      dsimp only [uN, uScheme]
      rcases le_total n₁ n₂ with h | h
      · have hn : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast h
        rw [abs_sub_comm (n₁ : ℝ), abs_of_nonneg (sub_nonneg.mpr hn)]
        simpa only [abs_sub_comm] using hdiff_nat n₁ n₂ h
      · have hn : (n₂ : ℝ) ≤ n₁ := by exact_mod_cast h
        rw [abs_of_nonneg (sub_nonneg.mpr hn)]
        exact hdiff_nat n₂ n₁ h
    calc ∫ x, |uN N x t₁ - uN N x t₂|
        ≤ C_t * |(n₁ : ℝ) - n₂| * dt := hbound
      _ = C_t * (|(n₁ : ℝ) - n₂| * dt) := by ring
      _ ≤ C_t * (|t₁ - t₂| + dt) := mul_le_mul_of_nonneg_left hndiff hCt0
  · intro N t ht R hR
    let dx := schemeDx N
    let dt := schemeDt L N
    let n := ⌊t / dt⌋₊
    let K₀ := ⌈R₀ / schemeDx N⌉₊ + 1
    have hdx := schemeDx_pos N
    have hdx1 := schemeDx_le_one N
    have hdt := schemeDt_pos hL_pos N
    have htail := integral_tail_stepCell1D_le hdx hdx1 (hprop N n).2.1 hR
    have hm2 := discrete_second_moment_bound modΨ hmod0 hdx hdt.le hmod
      (fun m k ↦ (hprop N m).1 k) (fun m k ↦ (hprop N m).2.1 k)
      (fun m k ↦ (hprop N m).2.2.1 k) (fun m k ↦ (hprop N m).2.2.2 k) n
    have h0_bd : dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀,
        ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ 0 k ≤ (R₀ + 2) ^ 2 * ∫ y, u₀ y := by
      have hK0_bd : (K₀ : ℝ) * dx ≤ R₀ + 2 := by
        have h1 : (⌈R₀ / dx⌉₊ : ℝ) < R₀ / dx + 1 := Nat.ceil_lt_add_one (div_nonneg hR₀.le hdx.le)
        calc (K₀ : ℝ) * dx = ((⌈R₀ / dx⌉₊ : ℝ) + 1) * dx := by dsimp [K₀, dx]; push_cast; ring
          _ ≤ (R₀ / dx + 2) * dx := mul_le_mul_of_nonneg_right (by linarith) hdx.le
          _ = R₀ + 2 * dx := by rw [add_mul, div_mul_cancel₀ _ hdx.ne']
          _ ≤ R₀ + 2 := by linarith
      have hterm : ∀ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀,
          ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ 0 k ≤
            (R₀ + 2) ^ 2 * uGrid modΨ dt dx v₀ 0 k := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have habs : |(k : ℝ) * dx| ≤ R₀ + 2 := by
          rw [abs_mul, abs_of_pos hdx]
          have hk' : |(k : ℝ)| ≤ (K₀ : ℝ) := abs_le.mpr
            ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
          exact (mul_le_mul_of_nonneg_right hk' hdx.le).trans hK0_bd
        have hsq : ((k : ℝ) * dx) ^ 2 ≤ (R₀ + 2) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
        exact mul_le_mul_of_nonneg_right hsq ((hprop N 0).1 k).1
      have hmass0 : dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, uGrid modΨ dt dx v₀ 0 k = ∫ y, u₀ y := by
        have hIcc : Finset.Icc (-(K₀ : ℤ)) K₀ = Finset.Ico (-(K₀ : ℤ)) ((K₀ : ℤ) + 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc, sum_Ico_uGrid_eq modΨ hdx v₀ 0 (by omega),
          (hprop N 0).2.2.1 _ le_rfl, (hprop N 0).2.2.2 _ (by omega), sub_zero]
      calc dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ 0 k
          ≤ dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, (R₀ + 2) ^ 2 * uGrid modΨ dt dx v₀ 0 k :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hdx.le
        _ = (R₀ + 2) ^ 2 * (dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, uGrid modΨ dt dx v₀ 0 k) := by
            rw [← Finset.mul_sum]; ring
        _ = (R₀ + 2) ^ 2 * ∫ y, u₀ y := by rw [hmass0]
    have ht_le : (n : ℝ) * dt ≤ T :=
      ((le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht.1 hdt.le))).trans ht.2
    have hm2_abs : dx * ∑ k ∈ Finset.Icc (-((K₀ + n : ℕ) : ℤ)) (K₀ + n : ℕ),
        ((k : ℝ) * dx) ^ 2 * |uGrid modΨ dt dx v₀ n k| ≤ C_m2 := by
      have hcongr : ∑ k ∈ Finset.Icc (-((K₀ + n : ℕ) : ℤ)) (K₀ + n : ℕ),
          ((k : ℝ) * dx) ^ 2 * |uGrid modΨ dt dx v₀ n k| =
          ∑ k ∈ Finset.Icc (-((K₀ + n : ℕ) : ℤ)) (K₀ + n : ℕ),
            ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ n k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_nonneg ((hprop N n).1 k).1]
      rw [hcongr]
      refine hm2.trans ?_
      have h1 : 2 * ((n : ℝ) * dt) * L * (∫ y, u₀ y) ≤ 2 * T * L * (∫ y, u₀ y) := by gcongr
      calc (dx * ∑ k ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ((k : ℝ) * dx) ^ 2 * uGrid modΨ dt dx v₀ 0 k) +
            2 * ((n : ℝ) * dt) * L * (∫ y, u₀ y)
          ≤ (R₀ + 2) ^ 2 * (∫ y, u₀ y) + 2 * T * L * (∫ y, u₀ y) := add_le_add h0_bd h1
        _ = C_m2 := by dsimp [C_m2]; ring
    exact htail.trans (mul_le_mul_of_nonneg_left hm2_abs (inv_nonneg.mpr (sq_nonneg _)))
  · intro N x t _
    let dx := schemeDx N
    let dt := schemeDt L N
    let n := ⌊t / dt⌋₊
    have hdx := schemeDx_pos N
    have hstep : ∀ k : ℤ,
        vGrid modΨ dt dx v₀ n (((k + 1 : ℤ) : ℝ) * dx) - vGrid modΨ dt dx v₀ n ((k : ℝ) * dx) =
          dx * uGrid modΨ dt dx v₀ n k := fun k ↦ by
      simp only [uGrid_def, Int.cast_add, Int.cast_one]
      exact (mul_div_cancel₀ _ hdx.ne').symm
    have hsub := integral_Iic_stepCell1D_sub hdx (hprop N n).2.1 (vGrid_floor modΨ hdx v₀ n)
      (hprop N n).2.2.1 hstep x
    have hbd : dx * |uGrid modΨ dt dx v₀ n ⌊x / dx⌋| ≤ M * dx := by
      have hk := (hprop N n).1 ⌊x / dx⌋
      rw [abs_of_nonneg hk.1]
      calc dx * uGrid modΨ dt dx v₀ n ⌊x / dx⌋ ≤ dx * M := mul_le_mul_of_nonneg_left hk.2 hdx.le
        _ = M * dx := mul_comm _ _
    exact hsub.trans hbd

end UScheme

/-! ### 3. Diagonal Kolmogorov–Riesz, Approximation, and Discrete Summation by Parts Helpers -/

section CompactnessHelpers

lemma exists_diag_subseq_L1_of_kolmogorovRiesz (F : ℕ → ℕ → ℝ → ℝ)
    (hf : ∀ m N, Integrable (F m N))
    (hbdd : ∃ C : ℝ, ∀ m N, ∫ x, |F m N x| ≤ C)
    (htrans : ∀ ε > 0, ∃ δ > 0, ∀ m N (h : ℝ), |h| < δ → ∫ x, |F m N (x + h) - F m N x| < ε)
    (htight : ∀ ε > 0, ∃ R > 0, ∀ m N, ∫ x in {x : ℝ | R < |x|}, |F m N x| < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℕ → ℝ → ℝ, (∀ m, Integrable (G m)) ∧
      ∀ m, Tendsto (fun n ↦ ∫ x, |F m (φ n) x - G m x|) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ g : ℝ → ℝ, Integrable g ∧
        Tendsto (fun n ↦ ∫ x, |F m (ψ (χ n)) x - g x|) atTop (𝓝 0) := by
    intro m ψ _
    obtain ⟨g, hg, χ, hχ, htend⟩ := exists_subseq_tendsto_L1_of_kolmogorovRiesz
      (fun n ↦ F m (ψ n)) (fun n ↦ hf m (ψ n)) ⟨C, fun n ↦ hC m (ψ n)⟩
      (fun ε hε ↦ by
        obtain ⟨δ, hδ, h⟩ := htrans ε hε
        exact ⟨δ, hδ, fun n r hr ↦ h m (ψ n) r hr⟩)
      (fun ε hε ↦ by
        obtain ⟨R, hR, h⟩ := htight ε hε
        exact ⟨R, hR, fun n ↦ h m (ψ n)⟩)
    exact ⟨χ, hχ, g, hg, htend⟩
  let next : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } → { ψ : ℕ → ℕ // StrictMono ψ } :=
    fun m ⟨ψ, hψ⟩ ↦
      ⟨ψ ∘ (hstep m ψ hψ).choose, hψ.comp (hstep m ψ hψ).choose_spec.1⟩
  let chain : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec ⟨id, strictMono_id⟩ next
  let G : ℕ → ℝ → ℝ := fun m ↦
    (hstep m (chain m).1 (chain m).2).choose_spec.2.choose
  have hG_int : ∀ m, Integrable (G m) := fun m ↦
    (hstep m (chain m).1 (chain m).2).choose_spec.2.choose_spec.1
  have hG_tend : ∀ m, Tendsto (fun n ↦ ∫ x, |F m ((chain (m + 1)).1 n) x - G m x|)
      atTop (𝓝 0) := fun m ↦
    (hstep m (chain m).1 (chain m).2).choose_spec.2.choose_spec.2
  have htail : ∀ m d : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      (chain (m + d)).1 = (chain m).1 ∘ ρ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
        obtain ⟨ρ, hρ, hcomp⟩ := ih
        let χ := (hstep (m + d) (chain (m + d)).1 (chain (m + d)).2).choose
        have hχ : StrictMono χ :=
          (hstep (m + d) (chain (m + d)).1 (chain (m + d)).2).choose_spec.1
        refine ⟨ρ ∘ χ, hρ.comp hχ, ?_⟩
        change (chain (m + d)).1 ∘ χ = (chain m).1 ∘ (ρ ∘ χ)
        rw [hcomp]; rfl
  let φ : ℕ → ℕ := fun n ↦ (chain (n + 1)).1 n
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    let χ := (hstep (n + 1) (chain (n + 1)).1 (chain (n + 1)).2).choose
    have hχ : StrictMono χ :=
      (hstep (n + 1) (chain (n + 1)).1 (chain (n + 1)).2).choose_spec.1
    have hle : n < χ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hχ.id_le (n + 1))
    exact (chain (n + 1)).2 hle
  refine ⟨φ, hφ, G, hG_int, fun m ↦ ?_⟩
  let idx : ℕ → ℕ := fun n ↦ if h : m ≤ n then (htail (m + 1) (n - m)).choose n else 0
  have hidx_tend : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨max m N, fun n hn ↦ ?_⟩
    have hm : m ≤ n := (le_max_left m N).trans hn
    have hN : N ≤ n := (le_max_right m N).trans hn
    simp only [idx, hm, ↓reduceDIte]
    exact hN.trans ((htail (m + 1) (n - m)).choose_spec.1.id_le n)
  refine ((hG_tend m).comp hidx_tend).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have hadd : n + 1 = (m + 1) + (n - m) := by omega
  have hcomp := congrArg (fun f ↦ f n) (htail (m + 1) (n - m)).choose_spec.2
  have hφ_eq : φ n = (chain (m + 1)).1 (idx n) := by
    dsimp only [φ, idx]
    simp only [hn, ↓reduceDIte]
    have h1 : (chain (n + 1)).1 n = (chain ((m + 1) + (n - m))).1 n := by rw [hadd]
    exact h1.trans hcomp
  simp only [Function.comp_apply, hφ_eq]

lemma dist_toL1_eq_integral_abs {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ x, |f x - g x| := by
  rw [dist_eq_norm, Lp.norm_def]
  have hae : ((hf.toL1 f - hg.toL1 g : Lp ℝ 1 volume) : ℝ → ℝ) =ᵐ[volume] fun x ↦ f x - g x :=
    (Lp.coeFn_sub (hf.toL1 f) (hg.toL1 g)).trans (hf.coeFn_toL1.sub hg.coeFn_toL1)
  have hsub : Integrable (fun x ↦ f x - g x) volume := hf.sub hg
  rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hsub]
  simp only [Real.norm_eq_abs]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)

lemma second_diff_approx_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {y h X₀ ε : ℝ}
    (h0 : 0 < h) (hε : 0 ≤ ε)
    (hbd : ∀ z ∈ Set.Icc (y - h) (y + h), |deriv (deriv f) z - X₀| ≤ ε) :
    |(f (y + h) - 2 * f y + f (y - h)) / h ^ 2 - X₀| ≤ 2 * ε := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  let g : ℝ → ℝ := fun s ↦ f (y + s * h) + f (y - s * h) - 2 * f y - s ^ 2 * h ^ 2 * X₀
  have hg_der : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((deriv f (y + s * h) - deriv f (y - s * h) - 2 * s * h * X₀) * h) s := by
    intro s _
    have h1 : HasDerivAt (fun τ : ℝ ↦ f (y + τ * h)) (deriv f (y + s * h) * h) s :=
      (hf.differentiable (by norm_num) _).hasDerivAt.comp s
        (by simpa using ((hasDerivAt_id' s).mul_const h).const_add y)
    have h2 : HasDerivAt (fun τ : ℝ ↦ f (y - τ * h)) (deriv f (y - s * h) * (-h)) s :=
      (hf.differentiable (by norm_num) _).hasDerivAt.comp s
        (((hasDerivAt_const s y).sub ((hasDerivAt_id' s).mul_const h)).congr_deriv (by ring) :
          HasDerivAt (fun τ : ℝ ↦ y - τ * h) (-h) s)
    have h3 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 * h ^ 2 * X₀) (2 * s * h ^ 2 * X₀) s := by
      have hp := (hasDerivAt_pow 2 s).mul_const (h ^ 2 * X₀)
      simpa [mul_assoc] using hp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by ring)
    exact (((h1.add h2).sub_const (2 * f y)).sub h3).congr_deriv (by ring)
  have hg_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(deriv f (y + s * h) - deriv f (y - s * h) - 2 * s * h * X₀) * h‖ ≤ 2 * ε * h ^ 2 := by
    intro s hs
    let ψ : ℝ → ℝ := fun z ↦ deriv f z - X₀ * z
    have hψ_der : ∀ z ∈ Set.Icc (y - s * h) (y + s * h),
        HasDerivWithinAt ψ (deriv (deriv f) z - X₀) (Set.Icc (y - s * h) (y + s * h)) z := by
      intro z _
      have ha := (hf1.differentiable one_ne_zero z).hasDerivAt
      have hb := ((hasDerivAt_id' z).const_mul X₀).congr_deriv (by ring)
      exact (ha.sub hb).hasDerivWithinAt
    have hψ_bd : ∀ z ∈ Set.Icc (y - s * h) (y + s * h), ‖deriv (deriv f) z - X₀‖ ≤ ε := by
      intro z hz
      have hmem : z ∈ Set.Icc (y - h) (y + h) :=
        ⟨by nlinarith [hs.2, h0.le, hz.1], by nlinarith [hs.2, h0.le, hz.2]⟩
      simpa [Real.norm_eq_abs] using hbd z hmem
    have hle_ab : y - s * h ≤ y + s * h := by nlinarith [hs.1, h0.le]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_der hψ_bd
      (convex_Icc _ _) (Set.left_mem_Icc.mpr hle_ab) (Set.right_mem_Icc.mpr hle_ab)
    have hψ_diff : ψ (y + s * h) - ψ (y - s * h) =
        deriv f (y + s * h) - deriv f (y - s * h) - 2 * s * h * X₀ := by
      dsimp only [ψ]; ring
    rw [hψ_diff, Real.norm_eq_abs, Real.norm_eq_abs,
      show (y + s * h) - (y - s * h) = 2 * s * h by ring] at hmvt
    rw [abs_of_nonneg (a := 2 * s * h) (by nlinarith [hs.1, h0.le])] at hmvt
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    calc |deriv f (y + s * h) - deriv f (y - s * h) - 2 * s * h * X₀| * h
        ≤ (ε * (2 * s * h)) * h := mul_le_mul_of_nonneg_right hmvt h0.le
      _ ≤ (ε * (2 * 1 * h)) * h := by gcongr; exact hs.2
      _ = 2 * ε * h ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hg_der s hs).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = f (y + h) - 2 * f y + f (y - h) - h ^ 2 * X₀ := by
    dsimp only [g]; rw [one_mul, one_pow, one_mul]; ring
  rw [hg0, hg1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  have hdiv : (f (y + h) - 2 * f y + f (y - h)) / h ^ 2 - X₀ =
      (f (y + h) - 2 * f y + f (y - h) - h ^ 2 * X₀) / h ^ 2 := by
    field_simp [h0.ne']
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos h0), div_le_iff₀ (sq_pos_of_pos h0)]
  exact hmvt.trans_eq (by ring)

lemma testFun_partials_cont {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2) ∧
    Continuous (fun q : ℝ × ℝ ↦ deriv (deriv (fun z ↦ φ z q.2)) q.1) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry φ) := hφ.of_le (by simp)
  have hf1 : Continuous (fderiv ℝ (Function.uncurry φ)) := h2.continuous_fderiv (by norm_num)
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    (h2.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have ht : (fun q : ℝ × ℝ ↦ deriv (fun s ↦ φ q.1 s) q.2) =
      fun q ↦ fderiv ℝ (Function.uncurry φ) q (0, 1) := funext fun ⟨x, t⟩ ↦
    (by simpa [Function.comp_def] using
      ((h2.differentiable (by norm_num) (x, t)).hasFDerivAt.comp t
        ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))).hasDerivAt :
      HasDerivAt (fun s ↦ φ x s) (fderiv ℝ (Function.uncurry φ) (x, t) (0, 1)) t).deriv
  have hxx : (fun q : ℝ × ℝ ↦ deriv (deriv (fun z ↦ φ z q.2)) q.1) =
      fun q ↦ fderiv ℝ (fderiv ℝ (Function.uncurry φ)) q (1, 0) (1, 0) := funext fun ⟨x, t⟩ ↦ by
    change deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x = _
    have h1' : (fun y ↦ deriv (fun z ↦ φ z t) y) =
        fun y ↦ fderiv ℝ (Function.uncurry φ) (y, t) (1, 0) := funext fun y ↦
      (by simpa [Function.comp_def] using
        ((h2.differentiable (by norm_num) (y, t)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))).hasDerivAt :
        HasDerivAt (fun z ↦ φ z t) (fderiv ℝ (Function.uncurry φ) (y, t) (1, 0)) y).deriv
    rw [h1']
    have hd := (by simpa [Function.comp_def] using
      (((h2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, t)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).hasDerivAt :
      HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry φ) (y, t))
        (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, t) (1, 0)) x)
    simpa using (hd.clm_apply (hasDerivAt_const x (1, 0))).deriv
  exact ⟨ht ▸ (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp hf1,
    hxx ▸ ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (1, 0)).continuous.comp hf2))⟩

lemma discrete_ibp_uGrid (modΨ : ℝ → ℝ) {dt dx : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (v₀ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (K_T B : ℕ)
    (hφ_top : ∀ k : ℤ, φ ((k : ℝ) * dx) ((K_T : ℝ) * dt) = 0)
    (hφ_bdry : ∀ n : ℕ, ∀ k : ℤ, (B : ℤ) - 1 ≤ |k| → φ ((k : ℝ) * dx) ((n : ℝ) * dt) = 0) :
    (∑ n ∈ Finset.range K_T, dt * dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
      (uGrid modΨ dt dx v₀ n k *
          ((φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) - φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt) +
        modΨ (uGrid modΨ dt dx v₀ n k) *
          ((φ (((k + 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
              2 * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) +
              φ (((k - 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt)) / dx ^ 2))) +
      dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, uGrid modΨ dt dx v₀ 0 k * φ ((k : ℝ) * dx) 0 = 0 := by
  have hstep_sum : ∀ n : ℕ,
      dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
          (uGrid modΨ dt dx v₀ (n + 1) k * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
            uGrid modΨ dt dx v₀ n k * φ ((k : ℝ) * dx) ((n : ℝ) * dt)) =
        dt * dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
          (uGrid modΨ dt dx v₀ n k *
              ((φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
                  φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt) +
            modΨ (uGrid modΨ dt dx v₀ n k) *
              ((φ (((k + 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
                  2 * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) +
                  φ (((k - 1 : ℤ) : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt)) / dx ^ 2)) := by
    intro n
    let u := fun k : ℤ ↦ modΨ (uGrid modΨ dt dx v₀ n k)
    let w := fun k : ℤ ↦ φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt)
    have hw0 : ∀ k : ℤ, (B : ℤ) - 1 ≤ |k| → w k = 0 := fun k hk ↦ hφ_bdry (n + 1) k hk
    have hsplit : ∀ k : ℤ,
        uGrid modΨ dt dx v₀ (n + 1) k * w k -
          uGrid modΨ dt dx v₀ n k * φ ((k : ℝ) * dx) ((n : ℝ) * dt) =
          dt * (uGrid modΨ dt dx v₀ n k *
            ((w k - φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt)) +
          (dt / dx ^ 2) * ((u (k + 1) - 2 * u k + u (k - 1)) * w k) := by
      intro k
      rw [uGrid_succ modΨ hdx v₀ n k, schemeStepU_def]
      field_simp [hdt.ne', hdx.ne']
      dsimp only [u]; ring
    have hibp : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, (u (k + 1) - 2 * u k + u (k - 1)) * w k =
        ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * (w (k + 1) - 2 * w k + w (k - 1)) := by
      have hid1 : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u (k + 1) * w k =
          ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * w (k - 1) := by
        have hL : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u (k + 1) * w k =
            ∑ k ∈ Finset.Icc (-(B : ℤ)) ((B : ℤ) - 1), u (k + 1) * w k := by
          rw [show Finset.Icc (-(B : ℤ)) B =
                insert (B : ℤ) (Finset.Icc (-(B : ℤ)) ((B : ℤ) - 1)) from by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), hw0 B (by rw [abs_of_nonneg (by omega)]; omega),
            mul_zero, zero_add]
        have hR : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * w (k - 1) =
            ∑ k ∈ Finset.Icc (-(B : ℤ) + 1) B, u k * w (k - 1) := by
          rw [show Finset.Icc (-(B : ℤ)) B =
                insert (-(B : ℤ)) (Finset.Icc (-(B : ℤ) + 1) B) from by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp),
            hw0 (-(B : ℤ) - 1) (by rw [abs_of_neg (by omega)]; omega), mul_zero, zero_add]
        rw [hL, hR]
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun k _ ↦ by simp)
      have hid2 : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u (k - 1) * w k =
          ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * w (k + 1) := by
        have hL : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u (k - 1) * w k =
            ∑ k ∈ Finset.Icc (-(B : ℤ) + 1) B, u (k - 1) * w k := by
          rw [show Finset.Icc (-(B : ℤ)) B =
                insert (-(B : ℤ)) (Finset.Icc (-(B : ℤ) + 1) B) from by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp),
            hw0 (-(B : ℤ)) (by rw [abs_of_nonpos (by omega)]; omega), mul_zero, zero_add]
        have hR : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * w (k + 1) =
            ∑ k ∈ Finset.Icc (-(B : ℤ)) ((B : ℤ) - 1), u k * w (k + 1) := by
          rw [show Finset.Icc (-(B : ℤ)) B =
                insert (B : ℤ) (Finset.Icc (-(B : ℤ)) ((B : ℤ) - 1)) from by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp),
            hw0 ((B : ℤ) + 1) (by rw [abs_of_nonneg (by omega)]; omega), mul_zero, zero_add]
        rw [hL, hR]
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun k _ ↦ by simp)
      have hterm1 : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, (u (k + 1) - 2 * u k + u (k - 1)) * w k =
          (∑ k ∈ Finset.Icc (-(B : ℤ)) B, u (k + 1) * w k) -
          2 * (∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * w k) +
          ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u (k - 1) * w k := by
        simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_assoc, ← Finset.mul_sum]
      have hterm2 : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * (w (k + 1) - 2 * w k + w (k - 1)) =
          (∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * w (k + 1)) -
          2 * (∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * w k) +
          ∑ k ∈ Finset.Icc (-(B : ℤ)) B, u k * w (k - 1) := by
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_left_comm (u _), ← Finset.mul_sum]
      rw [hterm1, hterm2, hid1, hid2]; ring
    dsimp only [u, w] at hsplit hibp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hibp]
    have hmul : dx * (dt * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
          uGrid modΨ dt dx v₀ n k * ((w k - φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt) +
        (dt / dx ^ 2) * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
          u k * (w (k + 1) - 2 * w k + w (k - 1))) =
        dt * dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
          (uGrid modΨ dt dx v₀ n k * ((w k - φ ((k : ℝ) * dx) ((n : ℝ) * dt)) / dt) +
            u k * ((w (k + 1) - 2 * w k + w (k - 1)) / dx ^ 2)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      have hsub : ∀ k : ℤ, u k * ((w (k + 1) - 2 * w k + w (k - 1)) / dx ^ 2) =
          (dx ^ 2)⁻¹ * (u k * (w (k + 1) - 2 * w k + w (k - 1))) := fun k ↦ by ring
      simp_rw [hsub, ← Finset.mul_sum]
      field_simp [hdx.ne', hdt.ne']
    exact hmul
  have htele : ∑ n ∈ Finset.range K_T,
      dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
        (uGrid modΨ dt dx v₀ (n + 1) k * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
          uGrid modΨ dt dx v₀ n k * φ ((k : ℝ) * dx) ((n : ℝ) * dt)) =
      -(dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, uGrid modΨ dt dx v₀ 0 k * φ ((k : ℝ) * dx) 0) := by
    let S : ℕ → ℝ := fun n ↦
      dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B, uGrid modΨ dt dx v₀ n k * φ ((k : ℝ) * dx) ((n : ℝ) * dt)
    have hdiff : ∀ n, S (n + 1) - S n =
        dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
          (uGrid modΨ dt dx v₀ (n + 1) k * φ ((k : ℝ) * dx) (((n + 1 : ℕ) : ℝ) * dt) -
            uGrid modΨ dt dx v₀ n k * φ ((k : ℝ) * dx) ((n : ℝ) * dt)) := fun n ↦ by
      dsimp only [S]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← hdiff, Finset.sum_range_sub S K_T]
    have hKT : S K_T = 0 := by
      dsimp only [S]
      rw [Finset.sum_eq_zero (fun k _ ↦ by rw [hφ_top k, mul_zero]), mul_zero]
    have h0 : S 0 = dx * ∑ k ∈ Finset.Icc (-(B : ℤ)) B,
        uGrid modΨ dt dx v₀ 0 k * φ ((k : ℝ) * dx) 0 := by
      dsimp only [S]; simp
    rw [hKT, h0, zero_sub]
  simp_rw [← hstep_sum]
  rw [htele, neg_add_cancel]

lemma intervalIntegral_sum_range_mul (f : ℝ → ℝ)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) (h : ℝ) (K : ℕ) :
    ∫ t in (0 : ℝ)..((K : ℝ) * h), f t =
      ∑ n ∈ Finset.range K, ∫ t in ((n : ℝ) * h)..(((n + 1 : ℕ) : ℝ) * h), f t := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ← ih,
        intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)]

lemma intervalIntegral_sum_Icc_mul (f : ℝ → ℝ)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) (h : ℝ) (B : ℕ) :
    ∫ x in (-(B : ℝ) * h)..(((B : ℝ) + 1) * h), f x =
      ∑ k ∈ Finset.Icc (-(B : ℤ)) B, ∫ x in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), f x := by
  have hind : ∀ M : ℕ, ∫ x in (-(B : ℝ) * h)..(((-(B : ℤ) + M : ℤ) : ℝ) * h), f x =
      ∑ m ∈ Finset.range M,
        ∫ x in (((-(B : ℤ) + m : ℤ) : ℝ) * h)..((((-(B : ℤ) + m : ℤ) + 1 : ℝ)) * h), f x := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, ← ih,
          intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)]
        congr 1; push_cast; ring
  have h1 := hind (2 * B + 1)
  have htop : (((-(B : ℤ) + (2 * B + 1 : ℕ) : ℤ) : ℝ) * h) = ((B : ℝ) + 1) * h := by
    push_cast; ring
  rw [htop] at h1
  rw [h1]
  refine Finset.sum_bij (fun m _ ↦ -(B : ℤ) + m)
    (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨(k + B).toNat, by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun m _ ↦ by simp)

end CompactnessHelpers

end PorousMedium

