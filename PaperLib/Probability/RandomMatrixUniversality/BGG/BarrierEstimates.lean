/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.CauchyHilbert
public import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleCells
public import PaperLib.Probability.RandomMatrixUniversality.BGG.TricomiKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tricomi Kernel Derivative Bounds, Far-Field Profile, and Fractional Barrier

Constructs the two analytic ingredients for the block-comparison argument on `[s_L, s_R]`:
1. Third derivative `tricomiKernelDeriv3` of `tricomiKernel` and the sharp logarithmic ratio
   bounds `|k'| ≤ 2k/d`, `|k''| ≤ 5k/d²`, `|k'''| ≤ 18k/d³`, `d = min(t-w_L, w_R-t)`.
2. The `arctan` integral lemma `integral_sqrt_div_sqrt_mul_add_le` (`≤ π`) and the exact
   window-shift identity `regHilbertDeriv_sub_of_subset` for `regHilbertDeriv`.
3. General `C³` quotient-by-`stdSemicircleDensity` derivative formulas and bounds.
4. The far-field Tricomi profile `farG` / `farPhi`, its uniform `C³` derivative estimates, and
   its exact `continuumOp` identity via `regHilbertDeriv_tricomiKernel`.
5. The fractional barrier `barrG` / `barrierFn`, its `C³` derivative estimates, positivity,
   `Δ₀ * |b'| ≤ (1/2) * b`, center upper bound, and exact `continuumOp` lower bound
   `≥ c_b * (π / 4) * ((x - y_*)^(-5/4) + (y^* - x)^(-5/4))`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 1. Third derivative and logarithmic ratio bounds for `tricomiKernel` -/

/-- Third derivative in `t` of `tricomiKernel s_L s_R y t` on `(s_L, s_R)`. -/
def tricomiKernelDeriv3 (s_L s_R y t : ℝ) : ℝ :=
  let Q := (t - s_L) * (s_R - t)
  let Q' := s_L + s_R - 2 * t
  let sq := Real.sqrt Q
  let L := s_R - s_L
  let h' := Q' / (2 * sq)
  let h'' := -L ^ 2 / (4 * Q * sq)
  let h''' := 3 * L ^ 2 * Q' / (8 * Q ^ 2 * sq)
  ((if s_R < y then (1 : ℝ) else -1) /
      (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
    (h''' / (y - t) + 3 * h'' / (y - t) ^ 2 + 6 * h' / (y - t) ^ 3 +
      6 * sq / (y - t) ^ 4)

/-- Definitional expansion of `ProbabilityTheory.tricomiKernelDeriv3`. -/
theorem tricomiKernelDeriv3_def (s_L s_R y t : ℝ) :
    tricomiKernelDeriv3 s_L s_R y t =
      ((if s_R < y then (1 : ℝ) else -1) /
          (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
        ((3 * (s_R - s_L) ^ 2 * (s_L + s_R - 2 * t) /
            (8 * ((t - s_L) * (s_R - t)) ^ 2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) +
          3 * (-(s_R - s_L) ^ 2 /
            (4 * ((t - s_L) * (s_R - t)) * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) ^ 2 +
          6 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) / (y - t) ^ 3 +
          6 * Real.sqrt ((t - s_L) * (s_R - t)) / (y - t) ^ 4) := (rfl)

/-- Derivative of `tricomiKernelDeriv2 s_L s_R y` at `t ∈ (s_L, s_R)`. -/
theorem hasDerivAt_tricomiKernelDeriv2 {s_L s_R y t : ℝ} (hy : y < s_L ∨ s_R < y)
    (ht : t ∈ Ioo s_L s_R) :
    HasDerivAt (tricomiKernelDeriv2 s_L s_R y) (tricomiKernelDeriv3 s_L s_R y t) t := by
  have hQ_pos : 0 < (t - s_L) * (s_R - t) := mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hsq_pos : 0 < Real.sqrt ((t - s_L) * (s_R - t)) := Real.sqrt_pos.mpr hQ_pos
  have hsq2 : Real.sqrt ((t - s_L) * (s_R - t)) ^ 2 = (t - s_L) * (s_R - t) :=
    Real.sq_sqrt hQ_pos.le
  have hyt : y - t ≠ 0 := by rcases hy with h | h <;> linarith only [h, ht.1, ht.2]
  have hQ : HasDerivAt (fun r : ℝ ↦ (r - s_L) * (s_R - r)) (s_L + s_R - 2 * t) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - s_L) 1 t := (hasDerivAt_id t).sub_const s_L
    have h2 : HasDerivAt (fun r : ℝ ↦ s_R - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub s_R
    exact (h1.mul h2).congr_deriv (by ring)
  have hsq : HasDerivAt (fun r : ℝ ↦ Real.sqrt ((r - s_L) * (s_R - r)))
      ((s_L + s_R - 2 * t) / (2 * Real.sqrt ((t - s_L) * (s_R - t)))) t := by
    have h1 := hQ.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hQ_pos.ne')
    have heq : (fun r : ℝ ↦ ((r - s_L) * (s_R - r)) ^ (1 / 2 : ℝ)) =
        fun r : ℝ ↦ Real.sqrt ((r - s_L) * (s_R - r)) :=
      funext fun r ↦ (Real.sqrt_eq_rpow _).symm
    rw [heq] at h1
    refine h1.congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hQ_pos.le,
      ← Real.sqrt_eq_rpow]
    ring
  have hQ' : HasDerivAt (fun r : ℝ ↦ s_L + s_R - 2 * r) (-2) t := by
    have := ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (s_L + s_R)
    exact this.congr_deriv (by ring)
  have hsub : HasDerivAt (fun r : ℝ ↦ y - r) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub y
  -- Derivatives of `h'`, `h''`:
  have hh' : HasDerivAt
      (fun r : ℝ ↦ (s_L + s_R - 2 * r) / (2 * Real.sqrt ((r - s_L) * (s_R - r))))
      (-(s_R - s_L) ^ 2 /
        (4 * ((t - s_L) * (s_R - t)) * Real.sqrt ((t - s_L) * (s_R - t)))) t := by
    refine (hQ'.div (hsq.const_mul 2) (by positivity)).congr_deriv ?_
    have hLne : t - s_L ≠ 0 := (sub_pos.mpr ht.1).ne'
    have hRne : s_R - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    field_simp [hsq_pos.ne', hLne, hRne]
    rw [hsq2]; ring
  have hh'' : HasDerivAt
      (fun r : ℝ ↦ -(s_R - s_L) ^ 2 /
        (4 * ((r - s_L) * (s_R - r)) * Real.sqrt ((r - s_L) * (s_R - r))))
      (3 * (s_R - s_L) ^ 2 * (s_L + s_R - 2 * t) /
        (8 * ((t - s_L) * (s_R - t)) ^ 2 * Real.sqrt ((t - s_L) * (s_R - t)))) t := by
    have hden := (hQ.const_mul 4).mul hsq
    have hden_ne : (4 * ((t - s_L) * (s_R - t))) * Real.sqrt ((t - s_L) * (s_R - t)) ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) hQ_pos) hsq_pos).ne'
    refine ((hasDerivAt_const t (-(s_R - s_L) ^ 2)).div hden hden_ne).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    field_simp [hQ_pos.ne', hsq_pos.ne']
    rw [hsq2]; ring
  have hg1 : HasDerivAt (fun r : ℝ ↦ y - r) (-1) t := hsub
  have hg2 : HasDerivAt (fun r : ℝ ↦ (y - r) ^ 2) (-2 * (y - t)) t :=
    (hsub.fun_pow 2).congr_deriv (by ring)
  have hg3 : HasDerivAt (fun r : ℝ ↦ (y - r) ^ 3) (-3 * (y - t) ^ 2) t :=
    (hsub.fun_pow 3).congr_deriv (by ring)
  have ht1 := hh''.div hg1 hyt
  have ht2 := (hh'.const_mul 2).div hg2 (pow_ne_zero 2 hyt)
  have ht3 := (hsq.const_mul 2).div hg3 (pow_ne_zero 3 hyt)
  have hsum := ((ht1.add ht2).add ht3).const_mul
    ((if s_R < y then (1 : ℝ) else -1) /
      (Real.pi * Real.sqrt ((y - s_L) * (y - s_R))))
  have heq : tricomiKernelDeriv2 s_L s_R y = fun r : ℝ ↦
      ((if s_R < y then (1 : ℝ) else -1) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
        ((-(s_R - s_L) ^ 2 /
            (4 * ((r - s_L) * (s_R - r)) * Real.sqrt ((r - s_L) * (s_R - r)))) / (y - r) +
          2 * ((s_L + s_R - 2 * r) / (2 * Real.sqrt ((r - s_L) * (s_R - r)))) / (y - r) ^ 2 +
          2 * Real.sqrt ((r - s_L) * (s_R - r)) / (y - r) ^ 3) :=
    funext (tricomiKernelDeriv2_def s_L s_R y)
  rw [heq, tricomiKernelDeriv3_def]
  refine hsum.congr_deriv ?_
  have hLne : t - s_L ≠ 0 := (sub_pos.mpr ht.1).ne'
  have hRne : s_R - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  congr 1
  field_simp [hLne, hRne, hsq_pos.ne', hyt]
  ring

/-- Golden logarithmic ratio bounds for `tricomiKernel`: for `y ∉ [s_L, s_R]` and
`t ∈ (s_L, s_R)`, with `d = min (t - s_L) (s_R - t) > 0`:
* `|k'(t)| ≤ (2 / d) * k(t)`
* `|k''(t)| ≤ (5 / d²) * k(t)`
* `|k'''(t)| ≤ (18 / d³) * k(t)`. -/
theorem tricomiKernel_log_ratio_bounds {s_L s_R y t : ℝ} (hy : y < s_L ∨ s_R < y)
    (ht : t ∈ Ioo s_L s_R) :
    let d := min (t - s_L) (s_R - t)
    |tricomiKernelDeriv s_L s_R y t| ≤ (2 / d) * tricomiKernel s_L s_R y t ∧
    |tricomiKernelDeriv2 s_L s_R y t| ≤ (5 / d ^ 2) * tricomiKernel s_L s_R y t ∧
    |tricomiKernelDeriv3 s_L s_R y t| ≤ (18 / d ^ 3) * tricomiKernel s_L s_R y t := by
  intro d
  have hs : s_L < s_R := lt_trans ht.1 ht.2
  set u := t - s_L
  set v := s_R - t
  have hu : 0 < u := sub_pos.mpr ht.1
  have hv : 0 < v := sub_pos.mpr ht.2
  have hd : 0 < d := lt_min hu hv
  have hdu : d ≤ u := min_le_left _ _
  have hdv : d ≤ v := min_le_right _ _
  have huv_eq : u + v = s_R - s_L := by ring
  have hvu_eq : v - u = s_L + s_R - 2 * t := by ring
  have hQ_pos : 0 < u * v := mul_pos hu hv
  have hsq_pos : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr hQ_pos
  have hsq2 : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt hQ_pos.le
  have hqy_pos : 0 < (y - s_L) * (y - s_R) := by
    rcases hy with h | h
    · exact mul_pos_of_neg_of_neg (by linarith only [h]) (by linarith only [h, hs])
    · exact mul_pos (by linarith only [h, hs]) (by linarith only [h])
  have hsqy_pos : 0 < Real.sqrt ((y - s_L) * (y - s_R)) := Real.sqrt_pos.mpr hqy_pos
  have hyt_ge : d ≤ |y - t| := by
    rcases hy with h | h
    · rw [abs_of_neg (by linarith only [h, ht.1])]; exact hdu.trans (by linarith only [h])
    · rw [abs_of_pos (by linarith only [h, ht.2])]; exact hdv.trans (by linarith only [h])
  have hyt_pos : 0 < |y - t| := lt_of_lt_of_le hd hyt_ge
  have hyt_ne : y - t ≠ 0 := abs_pos.mp hyt_pos
  have hsum_inv : (u + v) / (u * v) ≤ 2 / d := by
    rw [show (u + v) / (u * v) = 1 / v + 1 / u by field_simp [hu.ne', hv.ne']]
    have h1 : 1 / v ≤ 1 / d := div_le_div_of_nonneg_left zero_le_one hd hdv
    have h2 : 1 / u ≤ 1 / d := div_le_div_of_nonneg_left zero_le_one hd hdu
    have hadd := add_le_add h1 h2
    calc 1 / v + 1 / u ≤ 1 / d + 1 / d := hadd
      _ = 2 / d := by ring
  have hratio_g1 : 1 / |y - t| ≤ 1 / d := div_le_div_of_nonneg_left zero_le_one hd hyt_ge
  have hratio_h1 : |v - u| / (2 * (u * v)) ≤ 1 / d := by
    have habs : |v - u| ≤ u + v :=
      abs_le.mpr ⟨by linarith only [hu, hv], by linarith only [hu, hv]⟩
    calc |v - u| / (2 * (u * v)) ≤ (u + v) / (2 * (u * v)) :=
          div_le_div_of_nonneg_right habs (by positivity)
      _ = ((u + v) / (u * v)) / 2 := by ring_nf
      _ ≤ (2 / d) / 2 := div_le_div_of_nonneg_right hsum_inv zero_le_two
      _ = 1 / d := by ring
  have hratio_h2 : (u + v) ^ 2 / (4 * (u * v) ^ 2) ≤ 1 / d ^ 2 := by
    have h1 : ((u + v) / (u * v)) ^ 2 ≤ (2 / d) ^ 2 := by
      have hnn : 0 ≤ (u + v) / (u * v) := by positivity
      nlinarith only [hsum_inv, hnn, hd]
    calc (u + v) ^ 2 / (4 * (u * v) ^ 2) = ((u + v) / (u * v)) ^ 2 / 4 := by ring_nf
      _ ≤ (2 / d) ^ 2 / 4 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ = 1 / d ^ 2 := by ring
  have hratio_h3 : 3 * (u + v) ^ 2 * |v - u| / (8 * (u * v) ^ 3) ≤ 3 / d ^ 3 := by
    have habs : |v - u| ≤ u + v :=
      abs_le.mpr ⟨by linarith only [hu, hv], by linarith only [hu, hv]⟩
    have hcube : ((u + v) / (u * v)) ^ 3 ≤ (2 / d) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsum_inv 3
    calc 3 * (u + v) ^ 2 * |v - u| / (8 * (u * v) ^ 3)
        ≤ 3 * (u + v) ^ 2 * (u + v) / (8 * (u * v) ^ 3) := by
          gcongr
      _ = (3 / 8) * ((u + v) / (u * v)) ^ 3 := by ring_nf
      _ ≤ (3 / 8) * (2 / d) ^ 3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ = 3 / d ^ 3 := by ring
  have hk_eq : tricomiKernel s_L s_R y t =
      Real.sqrt (u * v) / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)) * |y - t|) :=
    tricomiKernel_eq_abs hs hy ⟨ht.1.le, ht.2.le⟩
  have hden_pos : 0 < Real.pi * Real.sqrt ((y - s_L) * (y - s_R)) :=
    mul_pos Real.pi_pos hsqy_pos
  have hsgn_abs : |(if s_R < y then (1 : ℝ) else -1) /
      (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))| =
      1 / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R))) := by
    rw [abs_div, abs_of_pos hden_pos]
    split_ifs <;> norm_num
  have hfactor : Real.sqrt (u * v) / |y - t| *
      (1 / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) = tricomiKernel s_L s_R y t := by
    rw [hk_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- First derivative bound: `≤ (2 / d) * k`
    rw [tricomiKernelDeriv_def, abs_mul, hsgn_abs]
    have hinner : ((s_L + s_R - 2 * t) / (2 * Real.sqrt (u * v))) / (y - t) +
        Real.sqrt (u * v) / (y - t) ^ 2 =
        (Real.sqrt (u * v) / (y - t)) * ((v - u) / (2 * (u * v)) + 1 / (y - t)) := by
      rw [← hvu_eq]
      field_simp [hsq_pos.ne', hQ_pos.ne', hyt_ne]
      rw [show v * u = u * v from mul_comm v u, hsq2]; ring
    change _ * |_ / (y - t) + Real.sqrt (u * v) / (y - t) ^ 2| ≤ _
    rw [hinner, abs_mul, abs_div, abs_of_pos hsq_pos]
    have h2uv : 0 < 2 * (u * v) := mul_pos two_pos hQ_pos
    have hbr : |(v - u) / (2 * (u * v)) + 1 / (y - t)| ≤ 2 / d := by
      calc |(v - u) / (2 * (u * v)) + 1 / (y - t)|
          ≤ |(v - u) / (2 * (u * v))| + |1 / (y - t)| := abs_add_le _ _
        _ = |v - u| / (2 * (u * v)) + 1 / |y - t| := by
            rw [abs_div, abs_of_pos h2uv, abs_div, abs_one]
        _ ≤ 1 / d + 1 / d := add_le_add hratio_h1 hratio_g1
        _ = 2 / d := by ring
    calc (1 / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
          (Real.sqrt (u * v) / |y - t| * |(v - u) / (2 * (u * v)) + 1 / (y - t)|)
        = (Real.sqrt (u * v) / |y - t| *
            (1 / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R))))) *
            |(v - u) / (2 * (u * v)) + 1 / (y - t)| := by ring
      _ = tricomiKernel s_L s_R y t * |(v - u) / (2 * (u * v)) + 1 / (y - t)| := by rw [hfactor]
      _ ≤ tricomiKernel s_L s_R y t * (2 / d) :=
          mul_le_mul_of_nonneg_left hbr (tricomiKernel_nonneg hs hy ⟨ht.1.le, ht.2.le⟩)
      _ = (2 / d) * tricomiKernel s_L s_R y t := mul_comm _ _
  · -- Second derivative bound: `≤ (5 / d²) * k`
    rw [tricomiKernelDeriv2_def, abs_mul, hsgn_abs]
    have hinner : (-(s_R - s_L) ^ 2 / (4 * (u * v) * Real.sqrt (u * v))) / (y - t) +
        2 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt (u * v))) / (y - t) ^ 2 +
        2 * Real.sqrt (u * v) / (y - t) ^ 3 =
        (Real.sqrt (u * v) / (y - t)) *
          (-(u + v) ^ 2 / (4 * (u * v) ^ 2) +
            2 * ((v - u) / (2 * (u * v))) / (y - t) + 2 / (y - t) ^ 2) := by
      rw [← huv_eq, ← hvu_eq]
      field_simp [hsq_pos.ne', hQ_pos.ne', hyt_ne]
      rw [hsq2]; ring
    change _ * |_ / (y - t) + _ / (y - t) ^ 2 + 2 * Real.sqrt (u * v) / (y - t) ^ 3| ≤ _
    rw [hinner, abs_mul, abs_div, abs_of_pos hsq_pos]
    have h2uv : 0 < 2 * (u * v) := mul_pos two_pos hQ_pos
    have hbr : |-(u + v) ^ 2 / (4 * (u * v) ^ 2) +
        2 * ((v - u) / (2 * (u * v))) / (y - t) + 2 / (y - t) ^ 2| ≤ 5 / d ^ 2 := by
      have h1 : |-(u + v) ^ 2 / (4 * (u * v) ^ 2)| ≤ 1 / d ^ 2 := by
        rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]; exact hratio_h2
      have h2 : |2 * ((v - u) / (2 * (u * v))) / (y - t)| ≤ 2 / d ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos two_pos, abs_div, abs_of_pos h2uv]
        calc 2 * (|v - u| / (2 * (u * v))) / |y - t|
            = 2 * ((|v - u| / (2 * (u * v))) * (1 / |y - t|)) := by ring
          _ ≤ 2 * ((1 / d) * (1 / d)) := mul_le_mul_of_nonneg_left
              (mul_le_mul hratio_h1 hratio_g1 (by positivity) (by positivity)) zero_le_two
          _ = 2 / d ^ 2 := by ring
      have h3 : |2 / (y - t) ^ 2| ≤ 2 / d ^ 2 := by
        rw [abs_div, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg _), ← sq_abs (y - t)]
        exact div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hd)
          (by nlinarith only [hyt_ge, hd])
      have ha1 := abs_add_le
        (-(u + v) ^ 2 / (4 * (u * v) ^ 2) + 2 * ((v - u) / (2 * (u * v))) / (y - t))
        (2 / (y - t) ^ 2)
      have ha2 := abs_add_le
        (-(u + v) ^ 2 / (4 * (u * v) ^ 2)) (2 * ((v - u) / (2 * (u * v))) / (y - t))
      calc _ ≤ _ := ha1
        _ ≤ _ := add_le_add ha2 le_rfl
        _ ≤ 1 / d ^ 2 + 2 / d ^ 2 + 2 / d ^ 2 := add_le_add (add_le_add h1 h2) h3
        _ = 5 / d ^ 2 := by ring
    calc (1 / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
          (Real.sqrt (u * v) / |y - t| * _)
        = tricomiKernel s_L s_R y t * _ := by rw [← hfactor]; ring
      _ ≤ tricomiKernel s_L s_R y t * (5 / d ^ 2) :=
          mul_le_mul_of_nonneg_left hbr (tricomiKernel_nonneg hs hy ⟨ht.1.le, ht.2.le⟩)
      _ = (5 / d ^ 2) * tricomiKernel s_L s_R y t := mul_comm _ _
  · -- Third derivative bound: `≤ (18 / d³) * k`
    rw [tricomiKernelDeriv3_def, abs_mul, hsgn_abs]
    have hinner : (3 * (s_R - s_L) ^ 2 * (s_L + s_R - 2 * t) /
          (8 * (u * v) ^ 2 * Real.sqrt (u * v))) / (y - t) +
        3 * (-(s_R - s_L) ^ 2 / (4 * (u * v) * Real.sqrt (u * v))) / (y - t) ^ 2 +
        6 * ((s_L + s_R - 2 * t) / (2 * Real.sqrt (u * v))) / (y - t) ^ 3 +
        6 * Real.sqrt (u * v) / (y - t) ^ 4 =
        (Real.sqrt (u * v) / (y - t)) *
          (3 * (u + v) ^ 2 * (v - u) / (8 * (u * v) ^ 3) +
            3 * (-(u + v) ^ 2 / (4 * (u * v) ^ 2)) / (y - t) +
            6 * ((v - u) / (2 * (u * v))) / (y - t) ^ 2 +
            6 / (y - t) ^ 3) := by
      rw [← huv_eq, ← hvu_eq]
      field_simp [hsq_pos.ne', hQ_pos.ne', hyt_ne]
      rw [hsq2]; ring
    change _ * |_ / (y - t) + _ / (y - t) ^ 2 + _ / (y - t) ^ 3 +
      6 * Real.sqrt (u * v) / (y - t) ^ 4| ≤ _
    rw [hinner, abs_mul, abs_div, abs_of_pos hsq_pos]
    have h2uv : 0 < 2 * (u * v) := mul_pos two_pos hQ_pos
    have hbr : |3 * (u + v) ^ 2 * (v - u) / (8 * (u * v) ^ 3) +
        3 * (-(u + v) ^ 2 / (4 * (u * v) ^ 2)) / (y - t) +
        6 * ((v - u) / (2 * (u * v))) / (y - t) ^ 2 +
        6 / (y - t) ^ 3| ≤ 18 / d ^ 3 := by
      have h1 : |3 * (u + v) ^ 2 * (v - u) / (8 * (u * v) ^ 3)| ≤ 3 / d ^ 3 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 3 * (u + v) ^ 2),
          abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 8) (pow_pos hQ_pos 3))]
        exact hratio_h3
      have h2 : |3 * (-(u + v) ^ 2 / (4 * (u * v) ^ 2)) / (y - t)| ≤ 3 / d ^ 3 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), neg_div, abs_neg,
          abs_of_nonneg (by positivity)]
        calc 3 * ((u + v) ^ 2 / (4 * (u * v) ^ 2)) / |y - t|
            = 3 * (((u + v) ^ 2 / (4 * (u * v) ^ 2)) * (1 / |y - t|)) := by ring
          _ ≤ 3 * ((1 / d ^ 2) * (1 / d)) := mul_le_mul_of_nonneg_left
              (mul_le_mul hratio_h2 hratio_g1 (by positivity) (by positivity)) (by norm_num)
          _ = 3 / d ^ 3 := by ring
      have h3 : |6 * ((v - u) / (2 * (u * v))) / (y - t) ^ 2| ≤ 6 / d ^ 3 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_div,
          abs_of_pos h2uv, abs_of_nonneg (sq_nonneg (y - t)), ← sq_abs (y - t)]
        have hsq_inv : 1 / |y - t| ^ 2 ≤ 1 / d ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hd)
            (by nlinarith only [hyt_ge, hd])
        calc 6 * (|v - u| / (2 * (u * v))) / |y - t| ^ 2
            = 6 * ((|v - u| / (2 * (u * v))) * (1 / |y - t| ^ 2)) := by ring
          _ ≤ 6 * ((1 / d) * (1 / d ^ 2)) := mul_le_mul_of_nonneg_left
              (mul_le_mul hratio_h1 hsq_inv (by positivity) (by positivity)) (by norm_num)
          _ = 6 / d ^ 3 := by ring
      have h4 : |6 / (y - t) ^ 3| ≤ 6 / d ^ 3 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hd 3)
          (pow_le_pow_left₀ hd.le hyt_ge 3)
      have htri : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
        have l1 := abs_add_le (a + b + c) e
        have l2 := abs_add_le (a + b) c
        have l3 := abs_add_le a b
        linarith only [l1, l2, l3]
      calc _ ≤ _ := htri _ _ _ _
        _ ≤ 3 / d ^ 3 + 3 / d ^ 3 + 6 / d ^ 3 + 6 / d ^ 3 := by
            linarith only [h1, h2, h3, h4]
        _ = 18 / d ^ 3 := by ring
    calc (1 / (Real.pi * Real.sqrt ((y - s_L) * (y - s_R)))) *
          (Real.sqrt (u * v) / |y - t| * _)
        = tricomiKernel s_L s_R y t * _ := by rw [← hfactor]; ring
      _ ≤ tricomiKernel s_L s_R y t * (18 / d ^ 3) :=
          mul_le_mul_of_nonneg_left hbr (tricomiKernel_nonneg hs hy ⟨ht.1.le, ht.2.le⟩)
      _ = (18 / d ^ 3) * tricomiKernel s_L s_R y t := mul_comm _ _

/-! ### 2. Arctan integral bound and `regHilbertDeriv` window-shift identity -/

/-- Elementary `arctan` integral bound: for `0 < ε ≤ B` and `0 < a`,
`∫ s in ε..B, √a / (√s * (s + a)) ≤ π`. -/
theorem integral_sqrt_div_sqrt_mul_add_le {ε B a : ℝ} (hε : 0 < ε) (hεB : ε ≤ B)
    (ha : 0 < a) :
    ∫ s in ε..B, Real.sqrt a / (Real.sqrt s * (s + a)) ≤ Real.pi := by
  have hd : ∀ s ∈ uIcc ε B,
      HasDerivAt (fun r : ℝ ↦ 2 * Real.arctan (Real.sqrt (r / a)))
        (Real.sqrt a / (Real.sqrt s * (s + a))) s := fun s hs ↦ by
    rw [uIcc_of_le hεB] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
    have hdiv : HasDerivAt (fun r : ℝ ↦ r / a) (1 / a) s :=
      ((hasDerivAt_id s).div_const a).congr_deriv (by ring)
    have hsq : HasDerivAt (fun r : ℝ ↦ Real.sqrt (r / a))
        ((1 / a) / (2 * Real.sqrt (s / a))) s := by
      have hs_a : 0 < s / a := div_pos hs_pos ha
      have h1 := hdiv.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs_a.ne')
      have heq : (fun r : ℝ ↦ (r / a) ^ (1 / 2 : ℝ)) = fun r : ℝ ↦ Real.sqrt (r / a) :=
        funext fun r ↦ (Real.sqrt_eq_rpow _).symm
      rw [heq] at h1
      refine h1.congr_deriv ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs_a.le,
        ← Real.sqrt_eq_rpow]
      ring
    have hat : HasDerivAt (fun r : ℝ ↦ Real.arctan (Real.sqrt (r / a)))
        ((1 / (1 + (Real.sqrt (s / a)) ^ 2)) * ((1 / a) / (2 * Real.sqrt (s / a)))) s := by
      have h1 := (Real.hasDerivAt_arctan (Real.sqrt (s / a))).comp s hsq
      exact h1.congr_deriv (by ring)
    refine (hat.const_mul 2).congr_deriv ?_
    have hsq_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsq_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hsq_eq : Real.sqrt (s / a) = Real.sqrt s / Real.sqrt a := Real.sqrt_div hs_pos.le a
    have hsq2 : (Real.sqrt (s / a)) ^ 2 = s / a := Real.sq_sqrt (div_nonneg hs_pos.le ha.le)
    rw [hsq2, hsq_eq]
    have hden : 1 + s / a = (s + a) / a := by field_simp [ha.ne']; ring
    rw [hden]
    field_simp [ha.ne', hsq_a.ne', hsq_s.ne', (add_pos hs_pos ha).ne']
  have hc : ContinuousOn (fun s : ℝ ↦ Real.sqrt a / (Real.sqrt s * (s + a))) (uIcc ε B) := by
    rw [uIcc_of_le hεB]
    refine continuousOn_const.div ?_ fun s hs ↦ ?_
    · exact (Real.continuous_sqrt.continuousOn).mul (continuousOn_id.add continuousOn_const)
    · have hs_pos : 0 < s := lt_of_lt_of_le hε hs.1
      have := Real.sqrt_pos.mpr hs_pos; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have h1 : Real.arctan (Real.sqrt (B / a)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h2 : 0 ≤ Real.arctan (Real.sqrt (ε / a)) :=
    Real.arctan_nonneg.mpr (Real.sqrt_nonneg _)
  linarith only [h1, h2]

/-- Exact window-shift identity for `regHilbertDeriv`: for `w_L < s_L < x < s_R < w_R`, if `g` is
integrable on `[w_L, s_L]` and `[s_R, w_R]` and `(g x - g t - g' x * (x - t)) / (x - t)²` is
integrable on `[s_L, s_R]`, then
`regHilbertDeriv w_L w_R g g' x = regHilbertDeriv s_L s_R g g' x` minus the left and right
tail integrals `∫_{w_L}^{s_L} g(t)/(x-t)²` and `∫_{s_R}^{w_R} g(t)/(x-t)²`. -/
theorem regHilbertDeriv_window_shift {w_L s_L x s_R w_R : ℝ}
    (hwL : w_L < s_L) (hxL : s_L < x) (hxR : x < s_R) (hwR : s_R < w_R)
    {g g' : ℝ → ℝ}
    (hgL : IntervalIntegrable g volume w_L s_L)
    (hgR : IntervalIntegrable g volume s_R w_R)
    (hqM : IntervalIntegrable (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2)
      volume s_L s_R) :
    regHilbertDeriv w_L w_R g g' x =
      regHilbertDeriv s_L s_R g g' x -
        (∫ t in w_L..s_L, g t / (x - t) ^ 2) -
        (∫ t in s_R..w_R, g t / (x - t) ^ 2) := by
  have hc_invL : ContinuousOn (fun t : ℝ ↦ (x - t)⁻¹) (uIcc w_L s_L) := by
    rw [uIcc_of_le hwL.le]
    exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ by
      dsimp; linarith only [ht.2, hxL]
  have hc_inv2L : ContinuousOn (fun t : ℝ ↦ ((x - t) ^ 2)⁻¹) (uIcc w_L s_L) := by
    rw [uIcc_of_le hwL.le]
    exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht ↦
      pow_ne_zero 2 (by dsimp; linarith only [ht.2, hxL])
  have hc_invR : ContinuousOn (fun t : ℝ ↦ (x - t)⁻¹) (uIcc s_R w_R) := by
    rw [uIcc_of_le hwR.le]
    exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ by
      dsimp; linarith only [ht.1, hxR]
  have hc_inv2R : ContinuousOn (fun t : ℝ ↦ ((x - t) ^ 2)⁻¹) (uIcc s_R w_R) := by
    rw [uIcc_of_le hwR.le]
    exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht ↦
      pow_ne_zero 2 (by dsimp; linarith only [ht.1, hxR])
  have hg2L : IntervalIntegrable (fun t ↦ g t / (x - t) ^ 2) volume w_L s_L := by
    simpa [div_eq_mul_inv] using hgL.mul_continuousOn hc_inv2L
  have hg2R : IntervalIntegrable (fun t ↦ g t / (x - t) ^ 2) volume s_R w_R := by
    simpa [div_eq_mul_inv] using hgR.mul_continuousOn hc_inv2R
  have hi_invL : IntervalIntegrable (fun t : ℝ ↦ 1 / (x - t)) volume w_L s_L :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
      dsimp; linarith only [ht.2, hxL]).intervalIntegrable_of_Icc hwL.le
  have hi_inv2L : IntervalIntegrable (fun t : ℝ ↦ 1 / (x - t) ^ 2) volume w_L s_L :=
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun t ht ↦
      pow_ne_zero 2 (by dsimp; linarith only [ht.2, hxL])).intervalIntegrable_of_Icc hwL.le
  have hi_invR : IntervalIntegrable (fun t : ℝ ↦ 1 / (x - t)) volume s_R w_R :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
      dsimp; linarith only [ht.1, hxR]).intervalIntegrable_of_Icc hwR.le
  have hi_inv2R : IntervalIntegrable (fun t : ℝ ↦ 1 / (x - t) ^ 2) volume s_R w_R :=
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun t ht ↦
      pow_ne_zero 2 (by dsimp; linarith only [ht.1, hxR])).intervalIntegrable_of_Icc hwR.le
  have h1L : ∫ t in w_L..s_L, 1 / (x - t) ^ 2 = 1 / (x - s_L) - 1 / (x - w_L) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ 1 / (x - r)) ?_ hi_inv2L
    intro t ht; rw [uIcc_of_le hwL.le] at ht
    have hne : x - t ≠ 0 := by linarith only [ht.2, hxL]
    exact ((hasDerivAt_const t (1 : ℝ)).div
      (by simpa using (hasDerivAt_id t).const_sub x) hne).congr_deriv (by ring)
  have h1R : ∫ t in s_R..w_R, 1 / (x - t) ^ 2 = 1 / (s_R - x) - 1 / (w_R - x) := by
    have heq : ∫ t in s_R..w_R, 1 / (x - t) ^ 2 = 1 / (x - w_R) - 1 / (x - s_R) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ 1 / (x - r)) ?_ hi_inv2R
      intro t ht; rw [uIcc_of_le hwR.le] at ht
      have hne : x - t ≠ 0 := by linarith only [ht.1, hxR]
      exact ((hasDerivAt_const t (1 : ℝ)).div
        (by simpa using (hasDerivAt_id t).const_sub x) hne).congr_deriv (by ring)
    rw [heq]
    rw [show x - s_R = -(s_R - x) by ring, show x - w_R = -(w_R - x) by ring, div_neg, div_neg]
    ring
  have hlogL : ∫ t in w_L..s_L, 1 / (x - t) = Real.log (x - w_L) - Real.log (x - s_L) := by
    have heq : ∫ t in w_L..s_L, 1 / (x - t) = (-Real.log (x - s_L)) - (-Real.log (x - w_L)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ -Real.log (x - r)) ?_ hi_invL
      intro t ht; rw [uIcc_of_le hwL.le] at ht
      have hne : x - t ≠ 0 := by linarith only [ht.2, hxL]
      have hd : HasDerivAt (fun r : ℝ ↦ x - r) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      exact (hd.log hne).neg.congr_deriv (by field_simp [hne])
    linarith only [heq]
  have hlogR : ∫ t in s_R..w_R, 1 / (x - t) = Real.log (s_R - x) - Real.log (w_R - x) := by
    have heq : ∫ t in s_R..w_R, 1 / (x - t) = (-Real.log (w_R - x)) - (-Real.log (s_R - x)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ -Real.log (r - x)) ?_ hi_invR
      intro t ht; rw [uIcc_of_le hwR.le] at ht
      have hpos : 0 < t - x := by linarith only [ht.1, hxR]
      have hd : HasDerivAt (fun r : ℝ ↦ r - x) 1 t := (hasDerivAt_id t).sub_const x
      exact (hd.log hpos.ne').neg.congr_deriv (by rw [show x - t = -(t - x) by ring, div_neg])
    linarith only [heq]
  have hqL_eq : (∫ t in w_L..s_L, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) =
      g x * (1 / (x - s_L) - 1 / (x - w_L)) - (∫ t in w_L..s_L, g t / (x - t) ^ 2) -
        g' x * (Real.log (x - w_L) - Real.log (x - s_L)) := by
    have hi1 : IntervalIntegrable (fun t ↦ g x * (1 / (x - t) ^ 2)) volume w_L s_L :=
      hi_inv2L.const_mul (g x)
    have hi3 : IntervalIntegrable (fun t ↦ g' x * (1 / (x - t))) volume w_L s_L :=
      hi_invL.const_mul (g' x)
    have hcongr : ∫ t in w_L..s_L, (g x - g t - g' x * (x - t)) / (x - t) ^ 2 =
        ∫ t in w_L..s_L,
          (g x * (1 / (x - t) ^ 2) - g t / (x - t) ^ 2 - g' x * (1 / (x - t))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hwL.le] at ht
      have hne : x - t ≠ 0 := by linarith only [ht.2, hxL]
      field_simp [hne]
    rw [hcongr, intervalIntegral.integral_sub (hi1.sub hg2L) hi3,
      intervalIntegral.integral_sub hi1 hg2L, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h1L, hlogL]
  have hqR_eq : (∫ t in s_R..w_R, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) =
      g x * (1 / (s_R - x) - 1 / (w_R - x)) - (∫ t in s_R..w_R, g t / (x - t) ^ 2) -
        g' x * (Real.log (s_R - x) - Real.log (w_R - x)) := by
    have hi1 : IntervalIntegrable (fun t ↦ g x * (1 / (x - t) ^ 2)) volume s_R w_R :=
      hi_inv2R.const_mul (g x)
    have hi3 : IntervalIntegrable (fun t ↦ g' x * (1 / (x - t))) volume s_R w_R :=
      hi_invR.const_mul (g' x)
    have hcongr : ∫ t in s_R..w_R, (g x - g t - g' x * (x - t)) / (x - t) ^ 2 =
        ∫ t in s_R..w_R,
          (g x * (1 / (x - t) ^ 2) - g t / (x - t) ^ 2 - g' x * (1 / (x - t))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hwR.le] at ht
      have hne : x - t ≠ 0 := by linarith only [ht.1, hxR]
      field_simp [hne]
    rw [hcongr, intervalIntegral.integral_sub (hi1.sub hg2R) hi3,
      intervalIntegral.integral_sub hi1 hg2R, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h1R, hlogR]
  have hqL_int : IntervalIntegrable
      (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2) volume w_L s_L := by
    have hi := ((hi_inv2L.const_mul (g x)).sub hg2L).sub (hi_invL.const_mul (g' x))
    refine ⟨hi.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc,
      hi.2.congr_fun (fun t ht ↦ by linarith only [ht.1, ht.2, hwL]) measurableSet_Ioc⟩
    have hne : x - t ≠ 0 := by linarith only [ht.2, hxL]
    dsimp; field_simp [hne]
  have hqR_int : IntervalIntegrable
      (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2) volume s_R w_R := by
    have hi := ((hi_inv2R.const_mul (g x)).sub hg2R).sub (hi_invR.const_mul (g' x))
    refine ⟨hi.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc,
      hi.2.congr_fun (fun t ht ↦ by linarith only [ht.1, ht.2, hwR]) measurableSet_Ioc⟩
    have hne : x - t ≠ 0 := by linarith only [ht.1, hxR]
    dsimp; field_simp [hne]
  have hq_split : quadDiffInt w_L w_R x g g' =
      (∫ t in w_L..s_L, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) +
      quadDiffInt s_L s_R x g g' +
      (∫ t in s_R..w_R, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) := by
    rw [quadDiffInt_def, quadDiffInt_def]
    have h1 := intervalIntegral.integral_add_adjacent_intervals hqL_int hqM
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hqL_int.trans hqM) hqR_int
    linarith only [h1, h2]
  rw [regHilbertDeriv_def, regHilbertDeriv_def, hq_split, hqL_eq, hqR_eq]
  have hL1 : 0 < x - w_L := by linarith only [hwL, hxL]
  have hL2 : 0 < x - s_L := sub_pos.mpr hxL
  have hR1 : 0 < s_R - x := sub_pos.mpr hxR
  have hR2 : 0 < w_R - x := by linarith only [hxR, hwR]
  rw [Real.log_div hL1.ne' hR2.ne', Real.log_div hL2.ne' hR1.ne']
  ring

/-! ### 3. General `C³` quotient-by-`stdSemicircleDensity` formulas -/

/-- First derivative of `g / stdSemicircleDensity`. -/
def divRhoDeriv (g g' : ℝ → ℝ) (t : ℝ) : ℝ :=
  let ρ := stdSemicircleDensity t
  let ρ' := stdSemicircleDensityDeriv t
  (g' t * ρ - g t * ρ') / ρ ^ 2

/-- Definitional expansion of `ProbabilityTheory.divRhoDeriv`. -/
theorem divRhoDeriv_def (g g' : ℝ → ℝ) (t : ℝ) :
    divRhoDeriv g g' t =
      (g' t * stdSemicircleDensity t - g t * stdSemicircleDensityDeriv t) /
        stdSemicircleDensity t ^ 2 := (rfl)

/-- Second derivative of `g / stdSemicircleDensity`. -/
def divRhoDeriv2 (g g' g'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  let ρ := stdSemicircleDensity t
  let ρ' := stdSemicircleDensityDeriv t
  let ρ'' := stdSemicircleDensityDeriv2 t
  g'' t / ρ - 2 * g' t * ρ' / ρ ^ 2 - g t * ρ'' / ρ ^ 2 + 2 * g t * ρ' ^ 2 / ρ ^ 3

/-- Definitional expansion of `ProbabilityTheory.divRhoDeriv2`. -/
theorem divRhoDeriv2_def (g g' g'' : ℝ → ℝ) (t : ℝ) :
    divRhoDeriv2 g g' g'' t =
      g'' t / stdSemicircleDensity t -
        2 * g' t * stdSemicircleDensityDeriv t / stdSemicircleDensity t ^ 2 -
        g t * stdSemicircleDensityDeriv2 t / stdSemicircleDensity t ^ 2 +
        2 * g t * stdSemicircleDensityDeriv t ^ 2 / stdSemicircleDensity t ^ 3 := (rfl)

/-- Third derivative of `g / stdSemicircleDensity`. -/
def divRhoDeriv3 (g g' g'' g''' : ℝ → ℝ) (t : ℝ) : ℝ :=
  let ρ := stdSemicircleDensity t
  let ρ' := stdSemicircleDensityDeriv t
  let ρ'' := stdSemicircleDensityDeriv2 t
  let ρ''' := stdSemicircleDensityDeriv3 t
  g''' t / ρ - 3 * g'' t * ρ' / ρ ^ 2 - 3 * g' t * ρ'' / ρ ^ 2 +
    6 * g' t * ρ' ^ 2 / ρ ^ 3 - g t * ρ''' / ρ ^ 2 +
    6 * g t * ρ' * ρ'' / ρ ^ 3 - 6 * g t * ρ' ^ 3 / ρ ^ 4

/-- Definitional expansion of `ProbabilityTheory.divRhoDeriv3`. -/
theorem divRhoDeriv3_def (g g' g'' g''' : ℝ → ℝ) (t : ℝ) :
    divRhoDeriv3 g g' g'' g''' t =
      g''' t / stdSemicircleDensity t -
        3 * g'' t * stdSemicircleDensityDeriv t / stdSemicircleDensity t ^ 2 -
        3 * g' t * stdSemicircleDensityDeriv2 t / stdSemicircleDensity t ^ 2 +
        6 * g' t * stdSemicircleDensityDeriv t ^ 2 / stdSemicircleDensity t ^ 3 -
        g t * stdSemicircleDensityDeriv3 t / stdSemicircleDensity t ^ 2 +
        6 * g t * stdSemicircleDensityDeriv t * stdSemicircleDensityDeriv2 t /
          stdSemicircleDensity t ^ 3 -
        6 * g t * stdSemicircleDensityDeriv t ^ 3 / stdSemicircleDensity t ^ 4 := (rfl)

/-- `C³` derivative chain for `t ↦ g t / stdSemicircleDensity t` on `(-2, 2)`. -/
theorem hasDerivAt_divRho_chain {g g' g'' g''' : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (-2 : ℝ) 2)
    (hg : HasDerivAt g (g' t) t) (hg' : HasDerivAt g' (g'' t) t)
    (hg'' : HasDerivAt g'' (g''' t) t) :
    HasDerivAt (fun r ↦ g r / stdSemicircleDensity r) (divRhoDeriv g g' t) t ∧
    HasDerivAt (divRhoDeriv g g') (divRhoDeriv2 g g' g'' t) t ∧
    HasDerivAt (divRhoDeriv2 g g' g'') (divRhoDeriv3 g g' g'' g''' t) t := by
  have hρ_pos : 0 < stdSemicircleDensity t := stdSemicircleDensity_pos_iff.mpr ht
  have hρ_ne : stdSemicircleDensity t ≠ 0 := hρ_pos.ne'
  have hd0 := hasDerivAt_stdSemicircleDensity ht
  have hd1 := hasDerivAt_stdSemicircleDensityDeriv_eq ht
  have hd2 := hasDerivAt_stdSemicircleDensityDeriv2 ht
  refine ⟨?_, ?_, ?_⟩
  · rw [divRhoDeriv_def]
    exact hg.div hd0 hρ_ne
  · have heq : divRhoDeriv g g' = fun r ↦
        (g' r * stdSemicircleDensity r - g r * stdSemicircleDensityDeriv r) /
          stdSemicircleDensity r ^ 2 := funext (divRhoDeriv_def g g')
    rw [heq, divRhoDeriv2_def]
    have hnum := (hg'.mul hd0).sub (hg.mul hd1)
    have hden := hd0.fun_pow 2
    refine (hnum.div hden (pow_ne_zero 2 hρ_ne)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    field_simp [hρ_ne]; ring
  · have heq : divRhoDeriv2 g g' g'' = fun r ↦
        g'' r / stdSemicircleDensity r -
          2 * g' r * stdSemicircleDensityDeriv r / stdSemicircleDensity r ^ 2 -
          g r * stdSemicircleDensityDeriv2 r / stdSemicircleDensity r ^ 2 +
          2 * g r * stdSemicircleDensityDeriv r ^ 2 / stdSemicircleDensity r ^ 3 :=
      funext (divRhoDeriv2_def g g' g'')
    rw [heq, divRhoDeriv3_def]
    have hd_ρ2 := hd0.fun_pow 2
    have hd_ρ3 := hd0.fun_pow 3
    have hd_ρ'2 := hd1.fun_pow 2
    have h1 := hg''.div hd0 hρ_ne
    have h2 := ((hg'.const_mul 2).mul hd1).div hd_ρ2 (pow_ne_zero 2 hρ_ne)
    have h3 := (hg.mul hd2).div hd_ρ2 (pow_ne_zero 2 hρ_ne)
    have h4 := ((hg.const_mul 2).mul hd_ρ'2).div hd_ρ3 (pow_ne_zero 3 hρ_ne)
    refine (((h1.sub h2).sub h3).add h4).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp [hρ_ne]; ring

/-- Product-rule cancellation: `(g / ρ)' * ρ + (g / ρ) * ρ' = g'`. -/
theorem divRho_product_deriv {g g' : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    divRhoDeriv g g' t * stdSemicircleDensity t +
      (g t / stdSemicircleDensity t) * stdSemicircleDensityDeriv t = g' t := by
  have hρ_ne : stdSemicircleDensity t ≠ 0 := (stdSemicircleDensity_pos_iff.mpr ht).ne'
  rw [divRhoDeriv_def]; field_simp [hρ_ne]; ring

/-- Uniform `C³` bounds for `g / ρ` given margin `c > 0` (`t ∈ [-2 + c, 2 - c]`) and
`0 < d ≤ 4`, assuming `|g| ≤ M`, `|g'| ≤ A₁*M/d`, `|g''| ≤ A₂*M/d²`,
`|g'''| ≤ A₃*M/d³`. -/
theorem divRho_deriv_bounds {g g' g'' g''' : ℝ → ℝ} {c t d M A₁ A₂ A₃ : ℝ}
    (hc : 0 < c) (ht : t ∈ Icc (-2 + c) (2 - c))
    (hd : 0 < d) (hd4 : d ≤ 4) (hM : 0 ≤ M)
    (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂) (hA3 : 0 ≤ A₃)
    (hg0 : |g t| ≤ M) (hg1 : |g' t| ≤ A₁ * M / d)
    (hg2 : |g'' t| ≤ A₂ * M / d ^ 2) (hg3 : |g''' t| ≤ A₃ * M / d ^ 3) :
    let ρ₀ := Real.sqrt (2 * c) / (2 * Real.pi)
    let r₁ := 1 / (Real.pi * Real.sqrt (2 * c))
    let r₂ := 1 / (Real.pi * c * Real.sqrt (2 * c))
    let r₃ := 3 / (Real.pi * c ^ 2 * Real.sqrt (2 * c))
    |g t / stdSemicircleDensity t| ≤ (1 / ρ₀) * M ∧
    |divRhoDeriv g g' t| ≤ (A₁ / ρ₀ + 4 * r₁ / ρ₀ ^ 2) * M / d ∧
    |divRhoDeriv2 g g' g'' t| ≤
      (A₂ / ρ₀ + 8 * A₁ * r₁ / ρ₀ ^ 2 +
        16 * r₂ / ρ₀ ^ 2 + 32 * r₁ ^ 2 / ρ₀ ^ 3) * M / d ^ 2 ∧
    |divRhoDeriv3 g g' g'' g''' t| ≤
      (A₃ / ρ₀ + 12 * A₂ * r₁ / ρ₀ ^ 2 + 48 * A₁ * r₂ / ρ₀ ^ 2 +
        96 * A₁ * r₁ ^ 2 / ρ₀ ^ 3 + 64 * r₃ / ρ₀ ^ 2 +
        384 * r₁ * r₂ / ρ₀ ^ 3 + 384 * r₁ ^ 3 / ρ₀ ^ 4) * M / d ^ 3 := by
  intro ρ₀ r₁ r₂ r₃
  have hρ_b := stdSemicircleDensity_deriv_bounds_of_margin hc t ht
  have hsq : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.mpr (by positivity)
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  have hr1 : 0 < r₁ := by dsimp only [r₁]; positivity
  have hr2 : 0 < r₂ := by dsimp only [r₂]; positivity
  have hr3 : 0 < r₃ := by dsimp only [r₃]; positivity
  set ρ := stdSemicircleDensity t
  set ρ' := stdSemicircleDensityDeriv t
  set ρ'' := stdSemicircleDensityDeriv2 t
  set ρ''' := stdSemicircleDensityDeriv3 t
  have hρ_ge : ρ₀ ≤ ρ := hρ_b.1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ₀ hρ_ge
  have hd_inv : 1 ≤ 4 / d := (one_le_div hd).mpr hd4
  have hd_inv2 : 1 ≤ 16 / d ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hd)]; nlinarith only [hd, hd4]
  have hd_inv3 : 1 ≤ 64 / d ^ 3 := by
    rw [one_le_div (pow_pos hd 3)]
    calc d ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ hd.le hd4 3
      _ = 64 := by norm_num
  have hρ1 : |ρ'| ≤ r₁ := hρ_b.2.2.1
  have hρ2 : |ρ''| ≤ r₂ := hρ_b.2.2.2.1
  have hρ3 : |ρ'''| ≤ r₃ := hρ_b.2.2.2.2
  have hinv_ρ : 1 / ρ ≤ 1 / ρ₀ := div_le_div_of_nonneg_left zero_le_one hρ₀ hρ_ge
  have hinv_ρ2 : 1 / ρ ^ 2 ≤ 1 / ρ₀ ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hρ₀)
      (by nlinarith only [hρ₀, hρ_ge])
  have hinv_ρ3 : 1 / ρ ^ 3 ≤ 1 / ρ₀ ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hρ₀ 3) (pow_le_pow_left₀ hρ₀.le hρ_ge 3)
  have hinv_ρ4 : 1 / ρ ^ 4 ≤ 1 / ρ₀ ^ 4 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hρ₀ 4) (pow_le_pow_left₀ hρ₀.le hρ_ge 4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hρ_pos]
    calc |g t| / ρ ≤ M / ρ := div_le_div_of_nonneg_right hg0 hρ_pos.le
      _ ≤ M / ρ₀ := div_le_div_of_nonneg_left hM hρ₀ hρ_ge
      _ = (1 / ρ₀) * M := by ring
  · rw [divRhoDeriv_def, show (g' t * ρ - g t * ρ') / ρ ^ 2 =
        g' t / ρ - g t * ρ' / ρ ^ 2 by field_simp [hρ_pos.ne']]
    have ht1 : |g' t / ρ| ≤ (A₁ / ρ₀) * M / d := by
      rw [abs_div, abs_of_pos hρ_pos]
      calc |g' t| / ρ = |g' t| * (1 / ρ) := by ring
        _ ≤ (A₁ * M / d) * (1 / ρ₀) := mul_le_mul hg1 hinv_ρ (by positivity) (by positivity)
        _ = (A₁ / ρ₀) * M / d := by ring
    have ht2 : |g t * ρ' / ρ ^ 2| ≤ (4 * r₁ / ρ₀ ^ 2) * M / d := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hρ_pos)]
      calc |g t| * |ρ'| / ρ ^ 2 = (|g t| * |ρ'|) * (1 / ρ ^ 2) := by ring
        _ ≤ (M * r₁) * (1 / ρ₀ ^ 2) := mul_le_mul
            (mul_le_mul hg0 hρ1 (abs_nonneg _) hM) hinv_ρ2 (by positivity) (by positivity)
        _ ≤ (M * r₁) * (1 / ρ₀ ^ 2) * (4 / d) :=
            le_mul_of_one_le_right (by positivity) hd_inv
        _ = (4 * r₁ / ρ₀ ^ 2) * M / d := by ring
    calc |g' t / ρ - g t * ρ' / ρ ^ 2| ≤ |g' t / ρ| + |g t * ρ' / ρ ^ 2| := abs_sub _ _
      _ ≤ (A₁ / ρ₀) * M / d + (4 * r₁ / ρ₀ ^ 2) * M / d := add_le_add ht1 ht2
      _ = (A₁ / ρ₀ + 4 * r₁ / ρ₀ ^ 2) * M / d := by ring
  · rw [divRhoDeriv2_def]
    have ht1 : |g'' t / ρ| ≤ (A₂ / ρ₀) * M / d ^ 2 := by
      rw [abs_div, abs_of_pos hρ_pos]
      calc |g'' t| / ρ = |g'' t| * (1 / ρ) := by ring
        _ ≤ (A₂ * M / d ^ 2) * (1 / ρ₀) :=
            mul_le_mul hg2 hinv_ρ (by positivity) (by positivity)
        _ = (A₂ / ρ₀) * M / d ^ 2 := by ring
    have ht2 : |2 * g' t * ρ' / ρ ^ 2| ≤ (8 * A₁ * r₁ / ρ₀ ^ 2) * M / d ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hρ_pos)]
      calc 2 * |g' t| * |ρ'| / ρ ^ 2 = 2 * ((|g' t| * |ρ'|) * (1 / ρ ^ 2)) := by ring
        _ ≤ 2 * (((A₁ * M / d) * r₁) * (1 / ρ₀ ^ 2)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hg1 hρ1 (abs_nonneg _) (by positivity)) hinv_ρ2
              (by positivity) (by positivity)) zero_le_two
        _ ≤ 2 * (((A₁ * M / d) * r₁) * (1 / ρ₀ ^ 2)) * (4 / d) :=
            le_mul_of_one_le_right (by positivity) hd_inv
        _ = (8 * A₁ * r₁ / ρ₀ ^ 2) * M / d ^ 2 := by ring
    have ht3 : |g t * ρ'' / ρ ^ 2| ≤ (16 * r₂ / ρ₀ ^ 2) * M / d ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hρ_pos)]
      calc |g t| * |ρ''| / ρ ^ 2 = (|g t| * |ρ''|) * (1 / ρ ^ 2) := by ring
        _ ≤ (M * r₂) * (1 / ρ₀ ^ 2) := mul_le_mul
            (mul_le_mul hg0 hρ2 (abs_nonneg _) hM) hinv_ρ2 (by positivity) (by positivity)
        _ ≤ (M * r₂) * (1 / ρ₀ ^ 2) * (16 / d ^ 2) :=
            le_mul_of_one_le_right (by positivity) hd_inv2
        _ = (16 * r₂ / ρ₀ ^ 2) * M / d ^ 2 := by ring
    have ht4 : |2 * g t * ρ' ^ 2 / ρ ^ 3| ≤ (32 * r₁ ^ 2 / ρ₀ ^ 3) * M / d ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, abs_of_pos (pow_pos hρ_pos 3)]
      have hρ1_sq : |ρ'| ^ 2 ≤ r₁ ^ 2 := by nlinarith only [hρ1, hr1, abs_nonneg ρ']
      calc 2 * |g t| * |ρ'| ^ 2 / ρ ^ 3 = 2 * ((|g t| * |ρ'| ^ 2) * (1 / ρ ^ 3)) := by ring
        _ ≤ 2 * ((M * r₁ ^ 2) * (1 / ρ₀ ^ 3)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hg0 hρ1_sq (sq_nonneg _) hM) hinv_ρ3
              (by positivity) (by positivity)) zero_le_two
        _ ≤ 2 * ((M * r₁ ^ 2) * (1 / ρ₀ ^ 3)) * (16 / d ^ 2) :=
            le_mul_of_one_le_right (by positivity) hd_inv2
        _ = (32 * r₁ ^ 2 / ρ₀ ^ 3) * M / d ^ 2 := by ring
    have htri : ∀ a b c e : ℝ, |a - b - c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
      have l1 := abs_add_le (a - b - c) e
      have l2 := abs_sub (a - b) c
      have l3 := abs_sub a b
      linarith only [l1, l2, l3]
    refine (htri _ _ _ _).trans ?_
    have := add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    have hsum_eq : (A₂ / ρ₀) * M / d ^ 2 + (8 * A₁ * r₁ / ρ₀ ^ 2) * M / d ^ 2 +
        (16 * r₂ / ρ₀ ^ 2) * M / d ^ 2 + (32 * r₁ ^ 2 / ρ₀ ^ 3) * M / d ^ 2 =
        (A₂ / ρ₀ + 8 * A₁ * r₁ / ρ₀ ^ 2 +
          16 * r₂ / ρ₀ ^ 2 + 32 * r₁ ^ 2 / ρ₀ ^ 3) * M / d ^ 2 := by ring
    linarith only [this, hsum_eq]
  · rw [divRhoDeriv3_def]
    have hρ1_sq : |ρ'| ^ 2 ≤ r₁ ^ 2 := by nlinarith only [hρ1, hr1, abs_nonneg ρ']
    have hρ1_cu : |ρ'| ^ 3 ≤ r₁ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hρ1 3
    have ht1 : |g''' t / ρ| ≤ (A₃ / ρ₀) * M / d ^ 3 := by
      rw [abs_div, abs_of_pos hρ_pos]
      calc |g''' t| / ρ = |g''' t| * (1 / ρ) := by ring
        _ ≤ (A₃ * M / d ^ 3) * (1 / ρ₀) :=
            mul_le_mul hg3 hinv_ρ (by positivity) (by positivity)
        _ = (A₃ / ρ₀) * M / d ^ 3 := by ring
    have ht2 : |3 * g'' t * ρ' / ρ ^ 2| ≤ (12 * A₂ * r₁ / ρ₀ ^ 2) * M / d ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (sq_pos_of_pos hρ_pos)]
      calc 3 * |g'' t| * |ρ'| / ρ ^ 2 = 3 * ((|g'' t| * |ρ'|) * (1 / ρ ^ 2)) := by ring
        _ ≤ 3 * (((A₂ * M / d ^ 2) * r₁) * (1 / ρ₀ ^ 2)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hg2 hρ1 (abs_nonneg _) (by positivity)) hinv_ρ2
              (by positivity) (by positivity)) (by norm_num)
        _ ≤ 3 * (((A₂ * M / d ^ 2) * r₁) * (1 / ρ₀ ^ 2)) * (4 / d) :=
            le_mul_of_one_le_right (by positivity) hd_inv
        _ = (12 * A₂ * r₁ / ρ₀ ^ 2) * M / d ^ 3 := by ring
    have ht3 : |3 * g' t * ρ'' / ρ ^ 2| ≤ (48 * A₁ * r₂ / ρ₀ ^ 2) * M / d ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (sq_pos_of_pos hρ_pos)]
      calc 3 * |g' t| * |ρ''| / ρ ^ 2 = 3 * ((|g' t| * |ρ''|) * (1 / ρ ^ 2)) := by ring
        _ ≤ 3 * (((A₁ * M / d) * r₂) * (1 / ρ₀ ^ 2)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hg1 hρ2 (abs_nonneg _) (by positivity)) hinv_ρ2
              (by positivity) (by positivity)) (by norm_num)
        _ ≤ 3 * (((A₁ * M / d) * r₂) * (1 / ρ₀ ^ 2)) * (16 / d ^ 2) :=
            le_mul_of_one_le_right (by positivity) hd_inv2
        _ = (48 * A₁ * r₂ / ρ₀ ^ 2) * M / d ^ 3 := by ring
    have ht4 : |6 * g' t * ρ' ^ 2 / ρ ^ 3| ≤
        (96 * A₁ * r₁ ^ 2 / ρ₀ ^ 3) * M / d ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow,
        abs_of_pos (pow_pos hρ_pos 3)]
      calc 6 * |g' t| * |ρ'| ^ 2 / ρ ^ 3 = 6 * ((|g' t| * |ρ'| ^ 2) * (1 / ρ ^ 3)) := by ring
        _ ≤ 6 * (((A₁ * M / d) * r₁ ^ 2) * (1 / ρ₀ ^ 3)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hg1 hρ1_sq (sq_nonneg _) (by positivity)) hinv_ρ3
              (by positivity) (by positivity)) (by norm_num)
        _ ≤ 6 * (((A₁ * M / d) * r₁ ^ 2) * (1 / ρ₀ ^ 3)) * (16 / d ^ 2) :=
            le_mul_of_one_le_right (by positivity) hd_inv2
        _ = (96 * A₁ * r₁ ^ 2 / ρ₀ ^ 3) * M / d ^ 3 := by ring
    have ht5 : |g t * ρ''' / ρ ^ 2| ≤ (64 * r₃ / ρ₀ ^ 2) * M / d ^ 3 := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hρ_pos)]
      calc |g t| * |ρ'''| / ρ ^ 2 = (|g t| * |ρ'''|) * (1 / ρ ^ 2) := by ring
        _ ≤ (M * r₃) * (1 / ρ₀ ^ 2) := mul_le_mul
            (mul_le_mul hg0 hρ3 (abs_nonneg _) hM) hinv_ρ2 (by positivity) (by positivity)
        _ ≤ (M * r₃) * (1 / ρ₀ ^ 2) * (64 / d ^ 3) :=
            le_mul_of_one_le_right (by positivity) hd_inv3
        _ = (64 * r₃ / ρ₀ ^ 2) * M / d ^ 3 := by ring
    have ht6 : |6 * g t * ρ' * ρ'' / ρ ^ 3| ≤ (384 * r₁ * r₂ / ρ₀ ^ 3) * M / d ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos (pow_pos hρ_pos 3)]
      calc 6 * |g t| * |ρ'| * |ρ''| / ρ ^ 3 =
            6 * (((|g t| * |ρ'|) * |ρ''|) * (1 / ρ ^ 3)) := by ring
        _ ≤ 6 * (((M * r₁) * r₂) * (1 / ρ₀ ^ 3)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul (mul_le_mul hg0 hρ1 (abs_nonneg _) hM) hρ2
              (abs_nonneg _) (by positivity)) hinv_ρ3 (by positivity) (by positivity))
            (by norm_num)
        _ ≤ 6 * (((M * r₁) * r₂) * (1 / ρ₀ ^ 3)) * (64 / d ^ 3) :=
            le_mul_of_one_le_right (by positivity) hd_inv3
        _ = (384 * r₁ * r₂ / ρ₀ ^ 3) * M / d ^ 3 := by ring
    have ht7 : |6 * g t * ρ' ^ 3 / ρ ^ 4| ≤ (384 * r₁ ^ 3 / ρ₀ ^ 4) * M / d ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow,
        abs_of_pos (pow_pos hρ_pos 4)]
      calc 6 * |g t| * |ρ'| ^ 3 / ρ ^ 4 = 6 * ((|g t| * |ρ'| ^ 3) * (1 / ρ ^ 4)) := by ring
        _ ≤ 6 * ((M * r₁ ^ 3) * (1 / ρ₀ ^ 4)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hg0 hρ1_cu (by positivity) hM) hinv_ρ4
              (by positivity) (by positivity)) (by norm_num)
        _ ≤ 6 * ((M * r₁ ^ 3) * (1 / ρ₀ ^ 4)) * (64 / d ^ 3) :=
            le_mul_of_one_le_right (by positivity) hd_inv3
        _ = (384 * r₁ ^ 3 / ρ₀ ^ 4) * M / d ^ 3 := by ring
    have htri : ∀ a b c e f g h : ℝ,
        |a - b - c + e - f + g - h| ≤ |a| + |b| + |c| + |e| + |f| + |g| + |h| := by
      intro a b c e f g h
      have l1 := abs_sub (a - b - c + e - f + g) h
      have l2 := abs_add_le (a - b - c + e - f) g
      have l3 := abs_sub (a - b - c + e) f
      have l4 := abs_add_le (a - b - c) e
      have l5 := abs_sub (a - b) c
      have l6 := abs_sub a b
      linarith only [l1, l2, l3, l4, l5, l6]
    refine (htri _ _ _ _ _ _ _).trans ?_
    have hsum_eq : (A₃ / ρ₀) * M / d ^ 3 + (12 * A₂ * r₁ / ρ₀ ^ 2) * M / d ^ 3 +
        (48 * A₁ * r₂ / ρ₀ ^ 2) * M / d ^ 3 +
        (96 * A₁ * r₁ ^ 2 / ρ₀ ^ 3) * M / d ^ 3 +
        (64 * r₃ / ρ₀ ^ 2) * M / d ^ 3 + (384 * r₁ * r₂ / ρ₀ ^ 3) * M / d ^ 3 +
        (384 * r₁ ^ 3 / ρ₀ ^ 4) * M / d ^ 3 =
        (A₃ / ρ₀ + 12 * A₂ * r₁ / ρ₀ ^ 2 + 48 * A₁ * r₂ / ρ₀ ^ 2 +
          96 * A₁ * r₁ ^ 2 / ρ₀ ^ 3 + 64 * r₃ / ρ₀ ^ 2 +
          384 * r₁ * r₂ / ρ₀ ^ 3 + 384 * r₁ ^ 3 / ρ₀ ^ 4) * M / d ^ 3 := by ring
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, hsum_eq]

@[simp] theorem divRhoDeriv_zero (t : ℝ) :
    divRhoDeriv (fun _ ↦ 0) (fun _ ↦ 0) t = 0 := by
  simp [divRhoDeriv_def]

@[simp] theorem divRhoDeriv2_zero (t : ℝ) :
    divRhoDeriv2 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t = 0 := by
  simp [divRhoDeriv2_def]

@[simp] theorem divRhoDeriv3_zero (t : ℝ) :
    divRhoDeriv3 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t = 0 := by
  simp [divRhoDeriv3_def]

end ProbabilityTheory
