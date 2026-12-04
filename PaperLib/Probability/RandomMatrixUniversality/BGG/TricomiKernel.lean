/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.RegularizedHilbert
public import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleHilbert
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Tricomi Kernel on Compact Intervals

Defines the positive Tricomi inversion kernel on `[s_L, s_R]` for an exterior pole
`y ∉ [s_L, s_R]`, together with its first two derivatives, smoothness, exact regularized Hilbert
transform, exact Hilbert derivative `1 / (y - x)²`, and pointwise / compact-subinterval `C²`
bounds:
* `tricomiKernel`, `tricomiKernelDeriv`, `tricomiKernelDeriv2` (with `*_def` lemmas);
* `tricomiKernel_eq_abs`, `tricomiKernel_nonneg`, `tricomiKernel_pos`,
  `continuousOn_tricomiKernel`, `contDiffOn_tricomiKernel`;
* `hasDerivAt_tricomiKernel`, `hasDerivAt_tricomiKernelDeriv`, `continuousOn_tricomiKernelDeriv2`;
* `regHilbert_tricomiKernel`, `hasDerivAt_regHilbert_tricomiKernel`,
  `regHilbertDeriv_tricomiKernel`;
* `tricomiKernel_le`, `tricomiKernel_deriv_bounds`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace ProbabilityTheory

/-- The Tricomi kernel on `[s_L, s_R]` with exterior pole `y ∉ [s_L, s_R]`, positive on
`(s_L, s_R)` and vanishing at the endpoints `s_L, s_R`:
`sgn * (√((t - s_L) * (s_R - t)) / π) / (√((y - s_L) * (y - s_R)) * (y - t))`
where `sgn = 1` if `s_R < y` and `-1` otherwise. -/
def tricomiKernel (s_L s_R y t : ℝ) : ℝ :=
  (if s_R < y then (1 : ℝ) else -1) *
    (Real.sqrt ((t - s_L) * (s_R - t)) / Real.pi) /
    (Real.sqrt ((y - s_L) * (y - s_R)) * (y - t))

/-- Definitional expansion of `ProbabilityTheory.tricomiKernel`. -/
theorem tricomiKernel_def (s_L s_R y t : ℝ) :
    tricomiKernel s_L s_R y t =
      (if s_R < y then (1 : ℝ) else -1) *
        (Real.sqrt ((t - s_L) * (s_R - t)) / Real.pi) /
        (Real.sqrt ((y - s_L) * (y - s_R)) * (y - t)) := (rfl)

/-- First derivative in `t` of `tricomiKernel s_L s_R y t` on `(s_L, s_R)`. -/
def tricomiKernelDeriv (s_L s_R y t : ℝ) : ℝ :=
  ((if s_R < y then (1 : ℝ) else -1) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
    (((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) +
      Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 2)

/-- Definitional expansion of `ProbabilityTheory.tricomiKernelDeriv`. -/
theorem tricomiKernelDeriv_def (s_L s_R y t : ℝ) :
    tricomiKernelDeriv s_L s_R y t =
      ((if s_R < y then (1 : ℝ) else -1) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
        (((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) +
          Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 2) := (rfl)

/-- Second derivative in `t` of `tricomiKernel s_L s_R y t` on `(s_L, s_R)`. -/
def tricomiKernelDeriv2 (s_L s_R y t : ℝ) : ℝ :=
  ((if s_R < y then (1 : ℝ) else -1) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
    ((-(s_R - s_L) ^ 2 / (4 * ((t - s_L) * (s_R - t)) * Real.sqrt ((t - s_L) * (s_R - t)))) /
        (y - t) +
      2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) ^ 2 +
      2 * Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 3)

/-- Definitional expansion of `ProbabilityTheory.tricomiKernelDeriv2`. -/
theorem tricomiKernelDeriv2_def (s_L s_R y t : ℝ) :
    tricomiKernelDeriv2 s_L s_R y t =
      ((if s_R < y then (1 : ℝ) else -1) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
        ((-(s_R - s_L) ^ 2 / (4 * ((t - s_L) * (s_R - t)) * Real.sqrt ((t - s_L) * (s_R - t)))) /
            (y - t) +
          2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) ^ 2 +
          2 * Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 3) := (rfl)

@[simp] theorem tricomiKernel_left (s_L s_R y : ℝ) : tricomiKernel s_L s_R y s_L = 0 := by
  simp [tricomiKernel_def]

@[simp] theorem tricomiKernel_right (s_L s_R y : ℝ) : tricomiKernel s_L s_R y s_R = 0 := by
  simp [tricomiKernel_def]

/-- Unsigned form of `tricomiKernel` for `y ∉ [s_L, s_R]` and `t ∈ [s_L, s_R]`. -/
theorem tricomiKernel_eq_abs {s_L s_R y t : ℝ} (hs : s_L < s_R) (hy : y < s_L ∨ s_R < y)
    (ht : t ∈ Icc s_L s_R) :
    tricomiKernel s_L s_R y t =
      Real.sqrt ((t - s_L) * (s_R - t)) /
        (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)) * |y - t|) := by
  rw [tricomiKernel_def]
  rcases hy with hL | hR
  · have hn : ¬ s_R < y := by linarith
    have habs : |y - t| = -(y - t) := abs_of_neg (by linarith [ht.1])
    simp only [hn, ↓reduceIte, habs]
    have hne : y - t ≠ 0 := by linarith [ht.1]
    have hpos : 0 < (y - s_L) * (y - s_R) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hpos).ne', hne]
  · have habs : |y - t| = y - t := abs_of_pos (by linarith [ht.2])
    simp only [hR, ↓reduceIte, habs]
    have hne : y - t ≠ 0 := by linarith [ht.2]
    have hpos : 0 < (y - s_L) * (y - s_R) := mul_pos (by linarith) (by linarith)
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hpos).ne', hne]

/-- Nonnegativity of `tricomiKernel` on `[s_L, s_R]` for `y ∉ [s_L, s_R]`. -/
theorem tricomiKernel_nonneg {s_L s_R y t : ℝ} (hs : s_L < s_R) (hy : y < s_L ∨ s_R < y)
    (ht : t ∈ Icc s_L s_R) :
    0 ≤ tricomiKernel s_L s_R y t := by
  rw [tricomiKernel_eq_abs hs hy ht]; positivity

/-- Strict positivity of `tricomiKernel` on `(s_L, s_R)` for `y ∉ [s_L, s_R]`. -/
theorem tricomiKernel_pos {s_L s_R y t : ℝ} (hs : s_L < s_R) (hy : y < s_L ∨ s_R < y)
    (ht : t ∈ Ioo s_L s_R) :
    0 < tricomiKernel s_L s_R y t := by
  rw [tricomiKernel_eq_abs hs hy ⟨ht.1.le, ht.2.le⟩]
  have hq : 0 < (t - s_L) * (s_R - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
  have hqy : 0 < (y - s_L) * (y - s_R) := by
    rcases hy with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  have hne : y - t ≠ 0 := by rcases hy with h | h <;> linarith [ht.1, ht.2]
  exact div_pos (Real.sqrt_pos.mpr hq)
    (mul_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hqy)) (abs_pos.mpr hne))

/-- Continuity of `tricomiKernel s_L s_R y` on `[s_L, s_R]` for `y ∉ [s_L, s_R]`. -/
theorem continuousOn_tricomiKernel {s_L s_R y : ℝ} (hy : y < s_L ∨ s_R < y) :
    ContinuousOn (tricomiKernel s_L s_R y) (Icc s_L s_R) := by
  have heq : tricomiKernel s_L s_R y = fun t ↦
      (if s_R < y then (1 : ℝ) else -1) *
        (Real.sqrt ((t - s_L) * (s_R - t)) / Real.pi) /
        (Real.sqrt ((y - s_L) * (y - s_R)) * (y - t)) :=
    funext (tricomiKernel_def s_L s_R y)
  rw [heq]
  have hnum : Continuous fun t : ℝ ↦
      (if s_R < y then (1 : ℝ) else -1) * (Real.sqrt ((t - s_L) * (s_R - t)) / Real.pi) := by
    fun_prop
  have hden : Continuous fun t : ℝ ↦ Real.sqrt ((y - s_L) * (y - s_R)) * (y - t) := by fun_prop
  refine hnum.continuousOn.div hden.continuousOn fun t ht ↦ ?_
  have hs : s_L ≤ s_R := ht.1.trans ht.2
  have hqy : 0 < (y - s_L) * (y - s_R) := by
    rcases hy with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  have hne : y - t ≠ 0 := by rcases hy with h | h <;> linarith [ht.1, ht.2]
  exact mul_ne_zero (Real.sqrt_pos.mpr hqy).ne' hne

/-- `tricomiKernel s_L s_R y` is smooth (`C^∞`) on `(s_L, s_R)` for `y ∉ [s_L, s_R]`. -/
theorem contDiffOn_tricomiKernel {s_L s_R y : ℝ} (hy : y < s_L ∨ s_R < y) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (tricomiKernel s_L s_R y) (Ioo s_L s_R) := by
  have heq : tricomiKernel s_L s_R y = fun t ↦
      (if s_R < y then (1 : ℝ) else -1) *
        (Real.sqrt ((t - s_L) * (s_R - t)) / Real.pi) /
        (Real.sqrt ((y - s_L) * (y - s_R)) * (y - t)) :=
    funext (tricomiKernel_def s_L s_R y)
  rw [heq]
  have hq_cd : ContDiffOn ℝ n (fun t : ℝ ↦ (t - s_L) * (s_R - t)) (Ioo s_L s_R) :=
    (contDiffOn_id.sub contDiffOn_const).mul (contDiffOn_const.sub contDiffOn_id)
  have hsq_cd :
      ContDiffOn ℝ n (fun t : ℝ ↦ Real.sqrt ((t - s_L) * (s_R - t))) (Ioo s_L s_R) :=
    hq_cd.sqrt fun t ht ↦ (mul_pos (by linarith [ht.1]) (by linarith [ht.2])).ne'
  refine (contDiffOn_const.mul (hsq_cd.div_const Real.pi)).div
    (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)) fun t ht ↦ ?_
  have hs : s_L < s_R := ht.1.trans ht.2
  have hqy : 0 < (y - s_L) * (y - s_R) := by
    rcases hy with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  have hne : y - t ≠ 0 := by rcases hy with h | h <;> linarith [ht.1, ht.2]
  exact mul_ne_zero (Real.sqrt_pos.mpr hqy).ne' hne

private lemma hasDerivAt_quad_sqrt {s_L s_R t : ℝ} (ht : t ∈ Ioo s_L s_R) :
    HasDerivAt (fun r : ℝ ↦ Real.sqrt ((r - s_L) * (s_R - r)))
      ((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) t := by
  have hpos : 0 < (t - s_L) * (s_R - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
  have hq : HasDerivAt (fun r : ℝ ↦ (r - s_L) * (s_R - r)) (s_L + s_R - 2 * t) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - s_L) 1 t := (hasDerivAt_id t).sub_const s_L
    have h2 : HasDerivAt (fun r : ℝ ↦ s_R - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub s_R
    exact (h1.mul h2).congr_deriv (by ring)
  exact hq.sqrt hpos.ne'

private lemma hasDerivAt_quad_sqrt_deriv {s_L s_R t : ℝ} (ht : t ∈ Ioo s_L s_R) :
    HasDerivAt (fun r : ℝ ↦ (s_L + s_R - 2 * r) / (2 * Real.sqrt ((r - s_L) * (s_R - r))))
      (-(s_R - s_L) ^ 2 /
        (4 * ((t - s_L) * (s_R - t)) * Real.sqrt ((t - s_L) * (s_R - t)))) t := by
  have hpos : 0 < (t - s_L) * (s_R - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
  have hsq_pos : 0 < Real.sqrt ((t - s_L) * (s_R - t)) := Real.sqrt_pos.mpr hpos
  have hnum : HasDerivAt (fun r : ℝ ↦ s_L + s_R - 2 * r) (-2) t := by
    have := ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (s_L + s_R)
    exact this.congr_deriv (by ring)
  have hden := (hasDerivAt_quad_sqrt ht).const_mul 2
  have hq := hnum.div hden (by positivity)
  refine hq.congr_deriv ?_
  have hsq2 : Real.sqrt ((t - s_L) * (s_R - t)) ^ 2 = (t - s_L) * (s_R - t) := Real.sq_sqrt hpos.le
  set S := Real.sqrt ((t - s_L) * (s_R - t))
  have hS : (-2 * (2 * S) - (s_L + s_R - 2 * t) * (2 * ((s_L + s_R - 2 * t) / (2 * S)))) /
      (2 * S) ^ 2 = -(4 * S ^ 2 + (s_L + s_R - 2 * t) ^ 2) / (4 * S ^ 2 * S) := by
    field_simp [hsq_pos.ne']; ring
  rw [hS, hsq2]
  have hid : 4 * ((t - s_L) * (s_R - t)) + (s_L + s_R - 2 * t) ^ 2 = (s_R - s_L) ^ 2 := by ring
  rw [hid]

/-- First derivative of `tricomiKernel s_L s_R y` on `(s_L, s_R)`. -/
theorem hasDerivAt_tricomiKernel {s_L s_R y t : ℝ} (hy : y < s_L ∨ s_R < y)
    (ht : t ∈ Ioo s_L s_R) :
    HasDerivAt (tricomiKernel s_L s_R y) (tricomiKernelDeriv s_L s_R y t) t := by
  have hne : y - t ≠ 0 := by rcases hy with h | h <;> linarith [ht.1, ht.2]
  set C := (if s_R < y then (1 : ℝ) else -1) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))
  have hrew : tricomiKernel s_L s_R y =
      fun r ↦ C * (Real.sqrt ((r - s_L) * (s_R - r)) / (y - r)) := by
    ext r; rw [tricomiKernel_def]; dsimp only [C]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hrew, tricomiKernelDeriv_def]
  have h1 := hasDerivAt_quad_sqrt ht
  have h2 : HasDerivAt (fun r : ℝ ↦ y - r) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub y
  refine ((h1.div h2 hne).const_mul C).congr_deriv ?_
  dsimp only [C]
  have hpos : 0 < (t - s_L) * (s_R - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
  have hsq := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne, hsq]; ring

/-- Second derivative of `tricomiKernel s_L s_R y` on `(s_L, s_R)`. -/
theorem hasDerivAt_tricomiKernelDeriv {s_L s_R y t : ℝ} (hy : y < s_L ∨ s_R < y)
    (ht : t ∈ Ioo s_L s_R) :
    HasDerivAt (tricomiKernelDeriv s_L s_R y) (tricomiKernelDeriv2 s_L s_R y t) t := by
  have hne : y - t ≠ 0 := by rcases hy with h | h <;> linarith [ht.1, ht.2]
  set C := (if s_R < y then (1 : ℝ) else -1) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))
  have hrew : tricomiKernelDeriv s_L s_R y = fun r ↦
      C * (((s_L + s_R - 2 * r) / (2 * Real.sqrt ((r - s_L) * (s_R - r)))) / (y - r) +
        Real.sqrt ((r - s_L) * (s_R - r)) / (y - r) ^ 2) :=
    funext (tricomiKernelDeriv_def s_L s_R y)
  rw [hrew, tricomiKernelDeriv2_def]
  have hsub : HasDerivAt (fun r : ℝ ↦ y - r) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub y
  have hsub2 : HasDerivAt (fun r : ℝ ↦ (y - r) ^ 2) (-2 * (y - t)) t := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (y - t)) (y - t) := by
      simpa using hasDerivAt_pow 2 (y - t)
    exact (hp.comp t hsub).congr_deriv (by ring)
  have hd1 := (hasDerivAt_quad_sqrt_deriv ht).div hsub hne
  have hd2 := (hasDerivAt_quad_sqrt ht).div hsub2 (pow_ne_zero 2 hne)
  refine ((hd1.add hd2).const_mul C).congr_deriv ?_
  dsimp only [C]
  have hpos : 0 < (t - s_L) * (s_R - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
  have hsq := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne, hpos.ne', hsq]; ring

/-- Continuity of `tricomiKernelDeriv2 s_L s_R y` on `(s_L, s_R)`. -/
theorem continuousOn_tricomiKernelDeriv2 {s_L s_R y : ℝ} (hy : y < s_L ∨ s_R < y) :
    ContinuousOn (tricomiKernelDeriv2 s_L s_R y) (Ioo s_L s_R) := by
  have heq : tricomiKernelDeriv2 s_L s_R y = fun t ↦
      ((if s_R < y then (1 : ℝ) else -1) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
        ((-(s_R - s_L) ^ 2 /
            (4 * ((t - s_L) * (s_R - t)) * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) +
          2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) ^ 2 +
          2 * Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 3) :=
    funext (tricomiKernelDeriv2_def s_L s_R y)
  rw [heq]
  have hne : ∀ t ∈ Ioo s_L s_R, y - t ≠ 0 := fun t ht ↦ by
    rcases hy with h | h <;> linarith [ht.1, ht.2]
  have hq : ∀ t ∈ Ioo s_L s_R, 0 < (t - s_L) * (s_R - t) := fun t ht ↦
    mul_pos (by linarith [ht.1]) (by linarith [ht.2])
  have hsq : Continuous fun t : ℝ ↦ Real.sqrt ((t - s_L) * (s_R - t)) := by fun_prop
  have h1 : ContinuousOn (fun t : ℝ ↦
      (-(s_R - s_L) ^ 2 / (4 * ((t - s_L) * (s_R - t)) * Real.sqrt ((t - s_L) * (s_R - t)))) /
        (y - t)) (Ioo s_L s_R) := by
    refine (continuousOn_const.div ?_ fun t ht ↦ ?_).div
      (continuousOn_const.sub continuousOn_id) (fun t ht ↦ hne t ht)
    · have : Continuous fun t : ℝ ↦ 4 * ((t - s_L) * (s_R - t)) *
          Real.sqrt ((t - s_L) * (s_R - t)) := by fun_prop
      exact this.continuousOn
    · have hp := hq t ht; have hs := Real.sqrt_pos.mpr hp; positivity
  have h2 : ContinuousOn (fun t : ℝ ↦
      2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) ^ 2)
      (Ioo s_L s_R) := by
    have hlin : Continuous fun t : ℝ ↦ s_L + s_R - 2 * t := by fun_prop
    refine (continuousOn_const.mul (hlin.continuousOn.div
      (continuousOn_const.mul hsq.continuousOn) fun t ht ↦ ?_)).div
      ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun t ht ↦ pow_ne_zero 2 (hne t ht))
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hq t ht)).ne'
  have h3 : ContinuousOn (fun t : ℝ ↦ 2 * Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 3)
      (Ioo s_L s_R) :=
    (continuousOn_const.mul hsq.continuousOn).div ((continuousOn_const.sub continuousOn_id).pow 3)
      (fun t ht ↦ pow_ne_zero 3 (hne t ht))
  exact continuousOn_const.mul ((h1.add h2).add h3)

/-- Exact regularized Hilbert transform of the Tricomi kernel on `[s_L, s_R]`:
`regHilbert s_L s_R (tricomiKernel s_L s_R y) x = 1 / (y - x) - sgn / √((y - s_L) * (y - s_R))`.
-/
theorem regHilbert_tricomiKernel {s_L s_R y x : ℝ} (hy : y < s_L ∨ s_R < y)
    (hx : x ∈ Ioo s_L s_R) :
    regHilbert s_L s_R (tricomiKernel s_L s_R y) x =
      1 / (y - x) -
        (if s_R < y then (1 : ℝ) else -1) / Real.sqrt ((y - s_L) * (y - s_R)) := by
  have hs : s_L < s_R := hx.1.trans hx.2
  set m := (s_L + s_R) / 2 with hm_def
  set r := (s_R - s_L) / 2 with hr_def
  have hr : 0 < r := by linarith
  set ξ := (x - m) / r with hξ_def
  set w := (y - m) / r with hw_def
  have hξ : ξ ∈ Ioo (-1 : ℝ) 1 := by
    rw [hξ_def]; constructor
    · rw [lt_div_iff₀ hr]; linarith [hx.1]
    · rw [div_lt_iff₀ hr]; linarith [hx.2]
  have hw_abs : 1 < |w| := by
    rw [hw_def, abs_div, abs_of_pos hr, one_lt_div hr]
    rcases hy with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hw_abs; norm_num at hw_abs
  have hw_sgn : (if s_R < y then (1 : ℝ) else -1) = (if 0 < w then (1 : ℝ) else -1) := by
    have hiff : s_R < y ↔ 0 < w := by
      rw [hw_def, div_pos_iff_of_pos_right hr]
      rcases hy with h | h <;> constructor <;> intro h' <;> linarith
    by_cases h : s_R < y <;> simp [h, hiff.mp, mt hiff.mpr]
  have hqy : (y - s_L) * (y - s_R) = r ^ 2 * (w ^ 2 - 1) := by
    rw [hw_def]; field_simp [hr.ne']
    linarith [show (y - s_L) * (y - s_R) = (y - m) ^ 2 - r ^ 2 by rw [hm_def, hr_def]; ring]
  have hw2 : 0 < w ^ 2 - 1 := by
    have h1 : 1 < |w| ^ 2 := by nlinarith
    rw [sq_abs] at h1
    linarith
  have hsqy : Real.sqrt ((y - s_L) * (y - s_R)) = r * Real.sqrt (w ^ 2 - 1) := by
    rw [hqy, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have haff := regHilbert_affine (m := m) (r := r) (a := -1) (b := 1) (ξ := ξ)
    hr.ne' (tricomiKernel s_L s_R y)
  have he1 : m + r * (-1) = s_L := by rw [hm_def, hr_def]; ring
  have he2 : m + r * 1 = s_R := by rw [hm_def, hr_def]; ring
  have he3 : m + r * ξ = x := by rw [hξ_def]; field_simp [hr.ne']; ring
  rw [he1, he2, he3] at haff
  rw [haff]
  set σ : ℝ := if s_R < y then (1 : ℝ) else -1
  set C : ℝ := σ / (Real.pi * r * Real.sqrt (w ^ 2 - 1))
  have hfn : (fun u : ℝ ↦ tricomiKernel s_L s_R y (m + r * u)) =
      fun u ↦ C * (Real.sqrt (1 - u ^ 2) / (w - u)) := by
    ext u
    rw [tricomiKernel_def, hsqy]
    have hqu : (m + r * u - s_L) * (s_R - (m + r * u)) = r ^ 2 * (1 - u ^ 2) := by
      rw [hm_def, hr_def]; ring
    have hsq_u : Real.sqrt ((m + r * u - s_L) * (s_R - (m + r * u))) =
        r * Real.sqrt (1 - u ^ 2) := by
      rw [hqu, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have hyu : y - (m + r * u) = r * (w - u) := by
      rw [hw_def]; field_simp [hr.ne']; ring
    rw [hsq_u, hyu]
    dsimp only [C, σ]
    by_cases hwu : w - u = 0
    · simp [hwu]
    · have hsw : Real.sqrt (w ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
      field_simp [Real.pi_pos.ne', hr.ne', hsw, hwu]
  rw [hfn, regHilbert_def]
  have hpull : (∫ u in (-1 : ℝ)..1,
      (C * (Real.sqrt (1 - u ^ 2) / (w - u)) - C * (Real.sqrt (1 - ξ ^ 2) / (w - ξ))) /
        (ξ - u)) =
      C * ∫ u in (-1 : ℝ)..1,
        (Real.sqrt (1 - u ^ 2) / (w - u) - Real.sqrt (1 - ξ ^ 2) / (w - ξ)) / (ξ - u) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
  have hwξ : w - ξ ≠ 0 := by
    rcases lt_or_gt_of_ne hw_ne with hn | hp
    · rw [abs_of_neg hn] at hw_abs; linarith [hξ.1]
    · rw [abs_of_pos hp] at hw_abs; linarith [hξ.2]
  have hsplit_int :
      (∫ u in (-1 : ℝ)..1,
        (Real.sqrt (1 - u ^ 2) / (w - u) - Real.sqrt (1 - ξ ^ 2) / (w - ξ)) / (ξ - u)) =
      (w - ξ)⁻¹ *
        ((∫ u in (-1 : ℝ)..1, (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - ξ ^ 2)) / (ξ - u)) -
          (∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) / (w - u))) := by
    have hcongr : (∫ u in (-1 : ℝ)..1,
        (Real.sqrt (1 - u ^ 2) / (w - u) - Real.sqrt (1 - ξ ^ 2) / (w - ξ)) / (ξ - u)) =
        ∫ u in (-1 : ℝ)..1, (w - ξ)⁻¹ *
          ((Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - ξ ^ 2)) / (ξ - u) -
            Real.sqrt (1 - u ^ 2) / (w - u)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hsing : ∀ᵐ u ∂volume, u ≠ ξ := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton ξ
      filter_upwards [hsing] with u hne hu
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have hwu : w - u ≠ 0 := by
        rcases lt_or_gt_of_ne hw_ne with hn | hp
        · rw [abs_of_neg hn] at hw_abs; linarith [hu.1]
        · rw [abs_of_pos hp] at hw_abs; linarith [hu.2]
      have hξu : ξ - u ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp [hwξ, hwu, hξu]; ring
    have hi1 : IntervalIntegrable
        (fun u ↦ (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - ξ ^ 2)) / (ξ - u)) volume (-1) 1 := by
      have hsqξ : 0 < Real.sqrt (1 - ξ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hξ.1, hξ.2])
      let h : ℝ → ℝ := fun u ↦ (ξ + u) / (Real.sqrt (1 - u ^ 2) + Real.sqrt (1 - ξ ^ 2))
      have hc : ContinuousOn h (Icc (-1 : ℝ) 1) :=
        (continuousOn_const.add continuousOn_id).div
          ((by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)).continuousOn.add
            continuousOn_const) fun u _ ↦ by dsimp; linarith [Real.sqrt_nonneg (1 - u ^ 2)]
      have hi_h : IntervalIntegrable h volume (-1) 1 := hc.intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegrable_iff] at hi_h ⊢
      refine hi_h.congr ?_
      have hsing : ∀ᵐ u ∂volume, u ≠ ξ := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton ξ
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hsing] with u hu hne
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h1ξ : 0 ≤ 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
      have hden : Real.sqrt (1 - u ^ 2) + Real.sqrt (1 - ξ ^ 2) ≠ 0 := by
        linarith [Real.sqrt_nonneg (1 - u ^ 2)]
      have hdiff : Real.sqrt (1 - u ^ 2) ^ 2 - Real.sqrt (1 - ξ ^ 2) ^ 2 =
          (ξ - u) * (ξ + u) := by
        rw [Real.sq_sqrt h1u, Real.sq_sqrt h1ξ]; ring
      dsimp only [h]
      field_simp [sub_ne_zero.mpr hne.symm, hden]; nlinarith [hdiff]
    have hi2 : IntervalIntegrable (fun u ↦ Real.sqrt (1 - u ^ 2) / (w - u)) volume (-1) 1 := by
      have hdisj : w < -1 ∨ 1 < w := by
        rcases lt_or_gt_of_ne hw_ne with hn | hp
        · rw [abs_of_neg hn] at hw_abs; exact Or.inl (by linarith)
        · rw [abs_of_pos hp] at hw_abs; exact Or.inr (by linarith)
      exact intervalIntegrable_div_sub_of_ne (by norm_num) hdisj
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)).intervalIntegrable _ _)
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2]
  rw [hpull, hsplit_int]
  have hreg := regHilbert_unitSemicircle hξ
  rw [regHilbert_def] at hreg
  have hst := integral_sqrt_one_sub_sq_div_sub hw_abs
  rw [← hw_sgn] at hst
  have hcombine :
      C * ((w - ξ)⁻¹ *
          ((∫ u in (-1 : ℝ)..1, (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - ξ ^ 2)) / (ξ - u)) -
            (∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) / (w - u)))) +
        C * (Real.sqrt (1 - ξ ^ 2) / (w - ξ)) * Real.log ((ξ - -1) / (1 - ξ)) =
      C * (w - ξ)⁻¹ *
        (regHilbert (-1) 1 (fun t ↦ Real.sqrt (1 - t ^ 2)) ξ -
          ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) / (w - u)) := by
    rw [regHilbert_def]; ring
  rw [hcombine, regHilbert_unitSemicircle hξ, hst]
  have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hyx : y - x = r * (w - ξ) := by rw [hw_def, hξ_def]; field_simp [hr.ne']; ring
  rw [hsqy, hyx]
  dsimp only [C]
  have hsw : Real.sqrt (w ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hw2).ne'
  field_simp [Real.pi_pos.ne', hr.ne', hsw, hwξ]
  linear_combination Real.sqrt (w ^ 2 - 1) * hσ2

/-- Differentiating `regHilbert s_L s_R (tricomiKernel s_L s_R y)` at `x ∈ (s_L, s_R)` gives
`1 / (y - x) ^ 2`. -/
theorem hasDerivAt_regHilbert_tricomiKernel {s_L s_R y x : ℝ} (hy : y < s_L ∨ s_R < y)
    (hx : x ∈ Ioo s_L s_R) :
    HasDerivAt (regHilbert s_L s_R (tricomiKernel s_L s_R y)) (1 / (y - x) ^ 2) x := by
  have hev : regHilbert s_L s_R (tricomiKernel s_L s_R y) =ᶠ[𝓝 x]
      fun u ↦ 1 / (y - u) -
        (if s_R < y then (1 : ℝ) else -1) / Real.sqrt ((y - s_L) * (y - s_R)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    exact regHilbert_tricomiKernel hy hu
  have hne : y - x ≠ 0 := by rcases hy with h | h <;> linarith [hx.1, hx.2]
  have hd : HasDerivAt (fun u : ℝ ↦ 1 / (y - u) -
      (if s_R < y then (1 : ℝ) else -1) / Real.sqrt ((y - s_L) * (y - s_R)))
      (1 / (y - x) ^ 2) x := by
    have hsub : HasDerivAt (fun u : ℝ ↦ y - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub y
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 / (y - u)) (1 / (y - x) ^ 2) x :=
      ((hasDerivAt_const x (1 : ℝ)).div hsub hne).congr_deriv (by ring)
    exact h1.sub_const _
  exact hd.congr_of_eventuallyEq hev

/-- Exact regularized Hilbert derivative of `tricomiKernel s_L s_R y`:
`regHilbertDeriv s_L s_R (tricomiKernel s_L s_R y) (tricomiKernelDeriv s_L s_R y) x`
equals `1 / (y - x)²`. -/
theorem regHilbertDeriv_tricomiKernel {s_L s_R y x : ℝ} (hy : y < s_L ∨ s_R < y)
    (hx : x ∈ Ioo s_L s_R) :
    regHilbertDeriv s_L s_R (tricomiKernel s_L s_R y) (tricomiKernelDeriv s_L s_R y) x =
      1 / (y - x) ^ 2 := by
  set a := (s_L + x) / 2 with ha_eq
  set b := (x + s_R) / 2 with hb_eq
  have hsub : Icc a b ⊆ Ioo s_L s_R := fun t ht ↦
    ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
  have hc := continuousOn_tricomiKernel (s_L := s_L) (s_R := s_R) hy
  have hd1 := hasDerivAt_regHilbert (a := a) (b := b) (x := x)
    (by linarith [hx.1]) (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.2])
    ((hc.mono (Icc_subset_Icc_right (by linarith [hx.1, hx.2]))).intervalIntegrable_of_Icc
      (by linarith [hx.1]))
    ((hc.mono (Icc_subset_Icc_left (by linarith [hx.1, hx.2]))).intervalIntegrable_of_Icc
      (by linarith [hx.2]))
    (fun t ht ↦ hasDerivAt_tricomiKernel hy (hsub ht))
    (fun t ht ↦ hasDerivAt_tricomiKernelDeriv hy (hsub ht))
    ((continuousOn_tricomiKernelDeriv2 hy).mono hsub)
  exact hd1.unique (hasDerivAt_regHilbert_tricomiKernel hy hx)

/-- Pointwise upper bound on `tricomiKernel` over `[s_L, s_R]`. -/
theorem tricomiKernel_le {s_L s_R y t : ℝ} (hs : s_L < s_R) (hy : y < s_L ∨ s_R < y)
    (ht : t ∈ Icc s_L s_R) :
    tricomiKernel s_L s_R y t ≤
      (s_R - s_L) / (2 * Real.pi * Real.sqrt ((y - s_L) * (y - s_R)) * |y - t|) := by
  rw [tricomiKernel_eq_abs hs hy ht]
  have hq : (t - s_L) * (s_R - t) ≤ ((s_R - s_L) / 2) ^ 2 := by
    nlinarith [sq_nonneg (t - (s_L + s_R) / 2)]
  have hsq : Real.sqrt ((t - s_L) * (s_R - t)) ≤ (s_R - s_L) / 2 := by
    calc Real.sqrt ((t - s_L) * (s_R - t))
        ≤ Real.sqrt (((s_R - s_L) / 2) ^ 2) := Real.sqrt_le_sqrt hq
      _ = (s_R - s_L) / 2 := Real.sqrt_sq (by linarith)
  have hden : 0 < Real.pi * Real.sqrt ((y - s_L) * (y - s_R)) * |y - t| := by
    have hqy : 0 < (y - s_L) * (y - s_R) := by
      rcases hy with h | h
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith)
    have hne : y - t ≠ 0 := by rcases hy with h | h <;> linarith [ht.1, ht.2]
    exact mul_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hqy)) (abs_pos.mpr hne)
  calc Real.sqrt ((t - s_L) * (s_R - t)) /
        (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)) * |y - t|)
      ≤ ((s_R - s_L) / 2) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)) * |y - t|) :=
        div_le_div_of_nonneg_right hsq hden.le
    _ = (s_R - s_L) / (2 * Real.pi * Real.sqrt ((y - s_L) * (y - s_R)) * |y - t|) := by ring

/-- Compact-subinterval `C²` bounds for `tricomiKernel`, `tricomiKernelDeriv`, and
`tricomiKernelDeriv2` uniformly over `y ∉ [s_L, s_R]` and `t ∈ [a, b] ⊂ (s_L, s_R)`. -/
theorem tricomiKernel_deriv_bounds {s_L s_R a b : ℝ} (ha : s_L < a) (hab : a ≤ b)
    (hb : b < s_R) :
    ∃ C > 0, ∀ {y : ℝ}, (y < s_L ∨ s_R < y) → ∀ t ∈ Icc a b,
      let W := Real.sqrt ((y - s_L) * (y - s_R)) * |y - t|
      |tricomiKernel s_L s_R y t| ≤ C / W ∧
      |tricomiKernelDeriv s_L s_R y t| ≤ C / W ∧
      |tricomiKernelDeriv2 s_L s_R y t| ≤ C / W := by
  set δ := min (a - s_L) (s_R - b) with hδ_def
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  set L := s_R - s_L with hL_def
  have hL : 0 < L := by linarith
  refine ⟨max (L / (2 * Real.pi))
      (max (L / Real.pi * (1 / (2 * δ) + 1 / (2 * δ)))
        ((1 / Real.pi) * (L ^ 2 / (4 * δ ^ 3) + L / δ ^ 2 + L / δ ^ 2))), ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  · intro y hy t ht
    have ht_ioo : t ∈ Ioo s_L s_R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htL : δ ≤ t - s_L := (min_le_left _ _).trans (by linarith [ht.1])
    have htR : δ ≤ s_R - t := (min_le_right _ _).trans (by linarith [ht.2])
    have hqt_ge : δ ^ 2 ≤ (t - s_L) * (s_R - t) := by nlinarith
    have hqt_pos : 0 < (t - s_L) * (s_R - t) := lt_of_lt_of_le (sq_pos_of_pos hδ) hqt_ge
    have hsq_ge : δ ≤ Real.sqrt ((t - s_L) * (s_R - t)) := by
      calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
        _ ≤ Real.sqrt ((t - s_L) * (s_R - t)) := Real.sqrt_le_sqrt hqt_ge
    have hsq_le : Real.sqrt ((t - s_L) * (s_R - t)) ≤ L / 2 := by
      have : (t - s_L) * (s_R - t) ≤ (L / 2) ^ 2 := by
        rw [hL_def]; nlinarith [sq_nonneg (t - (s_L + s_R) / 2)]
      calc Real.sqrt ((t - s_L) * (s_R - t))
          ≤ Real.sqrt ((L / 2) ^ 2) := Real.sqrt_le_sqrt this
        _ = L / 2 := Real.sqrt_sq (by positivity)
    have hyt_ge : δ ≤ |y - t| := by
      rcases hy with h | h
      · rw [abs_of_neg (by linarith [ht.1])]; linarith [htL]
      · rw [abs_of_pos (by linarith [ht.2])]; linarith [htR]
    have hyt_pos : 0 < |y - t| := lt_of_lt_of_le hδ hyt_ge
    have hqy_pos : 0 < (y - s_L) * (y - s_R) := by
      rcases hy with h | h
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith)
    set D := Real.sqrt ((y - s_L) * (y - s_R)) with hD_def
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hqy_pos
    have hsgn : |if s_R < y then (1 : ℝ) else -1| = 1 := by
      by_cases h : s_R < y <;> simp [h]
    have hmid_abs : |s_L + s_R - 2 * t| ≤ L := by
      rw [abs_le, hL_def]; constructor <;> linarith [ht.1, ht.2]
    have hW_pos : 0 < D * |y - t| := mul_pos hD_pos hyt_pos
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (tricomiKernel_nonneg (by linarith) hy ⟨ht_ioo.1.le, ht_ioo.2.le⟩)]
      refine (tricomiKernel_le (by linarith) hy ⟨ht_ioo.1.le, ht_ioo.2.le⟩).trans ?_
      rw [show L / (2 * Real.pi * D * |y - t|) = (L / (2 * Real.pi)) / (D * |y - t|) by ring]
      exact div_le_div_of_nonneg_right (le_max_left _ _) hW_pos.le
    · rw [tricomiKernelDeriv_def, abs_mul, abs_div, hsgn,
        abs_of_pos (mul_pos Real.pi_pos hD_pos)]
      have ht1 : |((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t)| ≤
          L / (2 * δ * |y - t|) := by
        rw [abs_div, abs_div,
          abs_of_pos (by positivity : 0 < 2 * Real.sqrt ((t - s_L) * (s_R - t)))]
        have hnum : |s_L + s_R - 2 * t| / (2 * Real.sqrt ((t - s_L) * (s_R - t))) ≤
            L / (2 * δ) :=
          div_le_div₀ hL.le hmid_abs (by positivity) (by linarith)
        calc |s_L + s_R - 2 * t| / (2 * Real.sqrt ((t - s_L) * (s_R - t))) / |y - t|
            ≤ (L / (2 * δ)) / |y - t| := div_le_div_of_nonneg_right hnum hyt_pos.le
          _ = L / (2 * δ * |y - t|) := by ring
      have ht2 : |Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 2| ≤ L / (2 * δ * |y - t|) := by
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
        have hden : 2 * δ * |y - t| ≤ 2 * |y - t| ^ 2 := by nlinarith
        calc Real.sqrt ((t - s_L) * (s_R - t)) / |y - t| ^ 2
            ≤ (L / 2) / |y - t| ^ 2 := div_le_div_of_nonneg_right hsq_le (sq_nonneg _)
          _ = L / (2 * |y - t| ^ 2) := by ring
          _ ≤ L / (2 * δ * |y - t|) :=
              div_le_div_of_nonneg_left hL.le (by positivity) hden
      have hsum : |((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) +
          Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 2| ≤
          L * (1 / (2 * δ) + 1 / (2 * δ)) / |y - t| := by
        calc _ ≤ |((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t)| +
              |Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 2| := abs_add_le _ _
          _ ≤ L / (2 * δ * |y - t|) + L / (2 * δ * |y - t|) := add_le_add ht1 ht2
          _ = L * (1 / (2 * δ) + 1 / (2 * δ)) / |y - t| := by ring
      calc 1 / (Real.pi * D) *
            |((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) +
              Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 2|
          ≤ 1 / (Real.pi * D) * (L * (1 / (2 * δ) + 1 / (2 * δ)) / |y - t|) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (L / Real.pi * (1 / (2 * δ) + 1 / (2 * δ))) / (D * |y - t|) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hW_pos.le
    · rw [tricomiKernelDeriv2_def, abs_mul, abs_div, hsgn,
        abs_of_pos (mul_pos Real.pi_pos hD_pos)]
      set Q := (t - s_L) * (s_R - t)
      have hQ_ge : δ ^ 3 ≤ Q * Real.sqrt Q := by
        calc δ ^ 3 = δ ^ 2 * δ := by ring
          _ ≤ Q * Real.sqrt Q := mul_le_mul hqt_ge hsq_ge hδ.le hqt_pos.le
      have ht1 : |(-L ^ 2 / (4 * Q * Real.sqrt Q)) / (y - t)| ≤
          L ^ 2 / (4 * δ ^ 3) / |y - t| := by
        rw [abs_div, abs_div, abs_neg, abs_of_nonneg (sq_nonneg L),
          abs_of_pos (by positivity : 0 < 4 * Q * Real.sqrt Q)]
        refine div_le_div_of_nonneg_right ?_ hyt_pos.le
        rw [show 4 * Q * Real.sqrt Q = 4 * (Q * Real.sqrt Q) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith)
      have ht2 : |2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt Q)) / (y - t) ^ 2| ≤
          L / δ ^ 2 / |y - t| := by
        rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_div,
          abs_of_pos (by positivity : 0 < 2 * Real.sqrt Q), abs_pow]
        have hnum : 2 * (|s_L + s_R - 2 * t| / (2 * Real.sqrt Q)) ≤ L / δ := by
          have : 2 * (|s_L + s_R - 2 * t| / (2 * Real.sqrt Q)) =
              |s_L + s_R - 2 * t| / Real.sqrt Q := by ring
          rw [this]; exact div_le_div₀ hL.le hmid_abs hδ hsq_ge
        calc 2 * (|s_L + s_R - 2 * t| / (2 * Real.sqrt Q)) / |y - t| ^ 2
            ≤ (L / δ) / |y - t| ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
          _ = (L / δ) / (|y - t| * |y - t|) := by ring
          _ ≤ (L / δ) / (δ * |y - t|) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          _ = L / δ ^ 2 / |y - t| := by ring
      have ht3 : |2 * Real.sqrt Q / (y - t) ^ 3| ≤ L / δ ^ 2 / |y - t| := by
        rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
        have hden : δ ^ 2 * |y - t| ≤ |y - t| ^ 3 := by
          have h2 : δ ^ 2 ≤ |y - t| ^ 2 := by nlinarith
          calc δ ^ 2 * |y - t| ≤ |y - t| ^ 2 * |y - t| :=
                mul_le_mul_of_nonneg_right h2 hyt_pos.le
            _ = |y - t| ^ 3 := by ring
        calc 2 * Real.sqrt Q / |y - t| ^ 3
            ≤ L / |y - t| ^ 3 :=
              div_le_div_of_nonneg_right (by linarith) (pow_nonneg hyt_pos.le 3)
          _ ≤ L / (δ ^ 2 * |y - t|) := div_le_div_of_nonneg_left hL.le (by positivity) hden
          _ = L / δ ^ 2 / |y - t| := by ring
      have htri : |(-L ^ 2 / (4 * Q * Real.sqrt Q)) / (y - t) +
          2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt Q)) / (y - t) ^ 2 +
          2 * Real.sqrt Q / (y - t) ^ 3| ≤
          (L ^ 2 / (4 * δ ^ 3) + L / δ ^ 2 + L / δ ^ 2) / |y - t| := by
        calc _ ≤ |(-L ^ 2 / (4 * Q * Real.sqrt Q)) / (y - t) +
                2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt Q)) / (y - t) ^ 2| +
              |2 * Real.sqrt Q / (y - t) ^ 3| := abs_add_le _ _
          _ ≤ (|(-L ^ 2 / (4 * Q * Real.sqrt Q)) / (y - t)| +
                |2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt Q)) / (y - t) ^ 2|) +
              |2 * Real.sqrt Q / (y - t) ^ 3| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (L ^ 2 / (4 * δ ^ 3) / |y - t| + L / δ ^ 2 / |y - t|) + L / δ ^ 2 / |y - t| :=
              add_le_add (add_le_add ht1 ht2) ht3
          _ = (L ^ 2 / (4 * δ ^ 3) + L / δ ^ 2 + L / δ ^ 2) / |y - t| := by ring
      calc 1 / (Real.pi * D) * _
          ≤ 1 / (Real.pi * D) *
              ((L ^ 2 / (4 * δ ^ 3) + L / δ ^ 2 + L / δ ^ 2) / |y - t|) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = ((1 / Real.pi) * (L ^ 2 / (4 * δ ^ 3) + L / δ ^ 2 + L / δ ^ 2)) / (D * |y - t|) := by
            ring
        _ ≤ _ :=
            div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hW_pos.le

end ProbabilityTheory
