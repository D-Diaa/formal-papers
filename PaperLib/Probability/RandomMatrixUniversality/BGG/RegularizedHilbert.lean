/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularized Hilbert Transform and Differentiation Identity

Develops the singularity-free 1D regularized Hilbert transform on compact intervals `[s_L, s_R]`
and its exact differentiation identity without principal-value limits:
* `regHilbert`, `quadDiffInt`, `regHilbertDeriv` (with `*_def` lemmas and zero `@[simp]` rules);
* `regHilbert_neg` and `regHilbert_affine` (reflection and affine invariance);
* `regHilbert_eq_add_outer` and `regHilbertDeriv_eq_add_outer` (exact localization to
  subintervals);
* `hasDerivAt_regHilbert`: differentiation of `regHilbert s_L s_R g` assuming only
  `IntervalIntegrable g` on `[s_L, s_R]` and local `C²` regularity near `x`;
* `integral_one_div_sub_left`, `integral_one_div_sub_right`, `intervalIntegrable_div_sub_of_ne`,
  `hasDerivAt_integral_div_sub`, `hasDerivAt_integral_diff_quot_local`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology

namespace ProbabilityTheory

/-- Regularized Hilbert transform of `g` on `[s_L, s_R]` at `x ∈ (s_L, s_R)`, avoiding
principal-value notation:
`(∫ t in s_L..s_R, (g t - g x) / (x - t)) + g x * Real.log ((x - s_L) / (s_R - x))`. -/
def regHilbert (s_L s_R : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in s_L..s_R, (g t - g x) / (x - t)) + g x * Real.log ((x - s_L) / (s_R - x))

/-- Definitional expansion of `ProbabilityTheory.regHilbert`. -/
theorem regHilbert_def (s_L s_R : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    regHilbert s_L s_R g x =
      (∫ t in s_L..s_R, (g t - g x) / (x - t)) + g x * Real.log ((x - s_L) / (s_R - x)) := (rfl)

/-- Regular second-order difference-quotient integral
`∫ t in s_L..s_R, (g x - g t - g' x * (x - t)) / (x - t) ^ 2`. -/
def quadDiffInt (s_L s_R x : ℝ) (g g' : ℝ → ℝ) : ℝ :=
  ∫ t in s_L..s_R, (g x - g t - g' x * (x - t)) / (x - t) ^ 2

/-- Definitional expansion of `ProbabilityTheory.quadDiffInt`. -/
theorem quadDiffInt_def (s_L s_R x : ℝ) (g g' : ℝ → ℝ) :
    quadDiffInt s_L s_R x g g' =
      ∫ t in s_L..s_R, (g x - g t - g' x * (x - t)) / (x - t) ^ 2 := (rfl)

/-- Exact derivative expression for `regHilbert s_L s_R g` at `x ∈ (s_L, s_R)`. -/
def regHilbertDeriv (s_L s_R : ℝ) (g g' : ℝ → ℝ) (x : ℝ) : ℝ :=
  quadDiffInt s_L s_R x g g' + g' x * Real.log ((x - s_L) / (s_R - x)) +
    g x * (1 / (x - s_L) + 1 / (s_R - x))

/-- Definitional expansion of `ProbabilityTheory.regHilbertDeriv`. -/
theorem regHilbertDeriv_def (s_L s_R : ℝ) (g g' : ℝ → ℝ) (x : ℝ) :
    regHilbertDeriv s_L s_R g g' x =
      quadDiffInt s_L s_R x g g' + g' x * Real.log ((x - s_L) / (s_R - x)) +
        g x * (1 / (x - s_L) + 1 / (s_R - x)) := (rfl)

@[simp] theorem regHilbert_zero (s_L s_R x : ℝ) : regHilbert s_L s_R (fun _ ↦ 0) x = 0 := by
  simp [regHilbert_def]

@[simp] theorem quadDiffInt_zero (s_L s_R x : ℝ) :
    quadDiffInt s_L s_R x (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  simp [quadDiffInt_def]

@[simp] theorem regHilbertDeriv_zero (s_L s_R x : ℝ) :
    regHilbertDeriv s_L s_R (fun _ ↦ 0) (fun _ ↦ 0) x = 0 := by
  simp [regHilbertDeriv_def]

/-- Reflection identity for `regHilbert`:
`regHilbert s_L s_R (fun t ↦ g (-t)) x = -regHilbert (-s_R) (-s_L) g (-x)`. -/
theorem regHilbert_neg (s_L s_R : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    regHilbert s_L s_R (fun t ↦ g (-t)) x = -regHilbert (-s_R) (-s_L) g (-x) := by
  rw [regHilbert_def, regHilbert_def]
  have hint : (∫ t in s_L..s_R, (g (-t) - g (-x)) / (x - t)) =
      -(∫ u in (-s_R)..(-s_L), (g u - g (-x)) / ((-x) - u)) := by
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun u ↦ (g u - g (-x)) / (x + u)) (a := s_L) (b := s_R)
    have h2 : (∫ t in s_L..s_R, (g (-t) - g (-x)) / (x - t)) =
        ∫ t in s_L..s_R, (g (-t) - g (-x)) / (x + (-t)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show x - t = x + (-t) by ring]
    rw [h2, h1, ← intervalIntegral.integral_neg]
    congr 1; ext u
    have : x + u = -((-x) - u) := by ring
    rw [this, div_neg]
  have hlog : Real.log ((x - s_L) / (s_R - x)) =
      -Real.log (((-x) - (-s_R)) / ((-s_L) - (-x))) := by
    rw [← Real.log_inv]
    congr 1
    have h1 : (-x) - (-s_R) = s_R - x := by ring
    have h2 : (-s_L) - (-x) = x - s_L := by ring
    rw [h1, h2, inv_div]
  rw [hint, hlog]; ring

/-- Affine invariance of `regHilbert` under `t = m + r * u` (`r ≠ 0`). -/
theorem regHilbert_affine {m r a b ξ : ℝ} (hr : r ≠ 0) (g : ℝ → ℝ) :
    regHilbert (m + r * a) (m + r * b) g (m + r * ξ) =
      regHilbert a b (fun u ↦ g (m + r * u)) ξ := by
  rw [regHilbert_def, regHilbert_def]
  have hint : (∫ t in (m + r * a)..(m + r * b), (g t - g (m + r * ξ)) / (m + r * ξ - t)) =
      ∫ u in a..b, (g (m + r * u) - g (m + r * ξ)) / (ξ - u) := by
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun t ↦ (g t - g (m + r * ξ)) / (m + r * ξ - t))
      (a := r * a) (b := r * b) m
    have hrew1 : (∫ t in (m + r * a)..(m + r * b), (g t - g (m + r * ξ)) / (m + r * ξ - t)) =
        ∫ v in (r * a)..(r * b), (g (m + v) - g (m + r * ξ)) / (r * ξ - v) := by
      have h1 : r * a + m = m + r * a := by ring
      have h2 : r * b + m = m + r * b := by ring
      rw [← h1, ← h2, ← hshift]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [add_comm v m]; ring_nf
    rw [hrew1]
    have hsmul := intervalIntegral.smul_integral_comp_mul_left
      (f := fun v ↦ (g (m + v) - g (m + r * ξ)) / (r * ξ - v)) (a := a) (b := b) r
    rw [← hsmul, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    by_cases hu : ξ = u
    · subst hu; simp
    · have : r * ξ - r * u = r * (ξ - u) := by ring
      rw [this]; field_simp [hr, sub_ne_zero.mpr hu]
  have hlog : ((m + r * ξ - (m + r * a)) / (m + r * b - (m + r * ξ))) =
      (ξ - a) / (b - ξ) := by
    have hn1 : m + r * b - (m + r * ξ) = r * (b - ξ) := by ring
    have hn2 : m + r * ξ - (m + r * a) = r * (ξ - a) := by ring
    rw [hn1, hn2, mul_div_mul_left _ _ hr]
  rw [hint, hlog]

/-- Exact integral `∫ t in a..b, 1 / (x - t) = log ((x - a) / (x - b))` for `a ≤ b < x`. -/
theorem integral_one_div_sub_left {a b x : ℝ} (hab : a ≤ b) (hbx : b < x) :
    ∫ t in a..b, 1 / (x - t) = Real.log ((x - a) / (x - b)) := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ -Real.log (x - s)) (1 / (x - t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hpos : 0 < x - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    exact ((h1.log hpos.ne').neg).congr_deriv (by field_simp [hpos.ne'])
  have hc : ContinuousOn (fun t ↦ 1 / (x - t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
    dsimp; linarith [ht.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  rw [show -Real.log (x - b) - -Real.log (x - a) = Real.log (x - a) - Real.log (x - b) by ring,
    ← Real.log_div (by linarith) (by linarith)]

/-- Exact integral `∫ t in a..b, 1 / (x - t) = -log ((b - x) / (a - x))` for `x < a ≤ b`. -/
theorem integral_one_div_sub_right {a b x : ℝ} (hxa : x < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (x - t) = -Real.log ((b - x) / (a - x)) := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ -Real.log (s - x)) (1 / (x - t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hpos : 0 < t - x := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ s - x) 1 t := (hasDerivAt_id t).sub_const x
    have hne : x - t ≠ 0 := by linarith
    exact ((h1.log hpos.ne').neg).congr_deriv (by field_simp [hpos.ne', hne]; ring)
  have hc : ContinuousOn (fun t ↦ 1 / (x - t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
    dsimp; linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  rw [show -Real.log (b - x) - -Real.log (a - x) = -(Real.log (b - x) - Real.log (a - x)) by ring,
    ← Real.log_div (by linarith) (by linarith)]

private lemma integral_one_div_sub_sq {a b x : ℝ} (hab : a ≤ b) (hx : x < a ∨ b < x) :
    ∫ t in a..b, 1 / (x - t) ^ 2 = 1 / (x - b) - 1 / (x - a) := by
  have hne : ∀ t ∈ uIcc a b, x - t ≠ 0 := by
    intro t ht; rw [uIcc_of_le hab] at ht
    rcases hx with h | h <;> linarith [ht.1, ht.2]
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ 1 / (x - s)) (1 / (x - t) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    exact ((hasDerivAt_const t (1 : ℝ)).div h1 (hne t ht)).congr_deriv (by ring)
  have hc : ContinuousOn (fun t ↦ 1 / (x - t) ^ 2) (uIcc a b) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun t ht ↦ pow_ne_zero 2 (hne t ht))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

/-- Multiplying an interval-integrable function by `1 / (x - t)` away from `x` preserves
interval integrability. -/
theorem intervalIntegrable_div_sub_of_ne {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hx : x < a ∨ b < x) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ g t / (x - t)) volume a b := by
  have hc : ContinuousOn (fun t ↦ (x - t)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ by
      dsimp; rcases hx with h | h <;> linarith [ht.1, ht.2]
  simpa [div_eq_mul_inv] using hg.mul_continuousOn hc

private lemma intervalIntegrable_div_sub_sq_of_ne {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hx : x < a ∨ b < x) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ g t / (x - t) ^ 2) volume a b := by
  have hc : ContinuousOn (fun t ↦ ((x - t) ^ 2)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun t ht ↦ by
      dsimp; refine pow_ne_zero 2 ?_
      rcases hx with h | h <;> linarith [ht.1, ht.2]
  simpa [div_eq_mul_inv] using hg.mul_continuousOn hc

/-- Localization of `regHilbert`: expanding `[s_L, s_R]` to `[a, b]` adds the two outer
nonsingular Cauchy integrals. -/
theorem regHilbert_eq_add_outer {a s_L s_R b x : ℝ} (ha : a ≤ s_L) (hL : s_L < x)
    (hR : x < s_R) (hb : s_R ≤ b) {g : ℝ → ℝ}
    (hgL : IntervalIntegrable g volume a s_L)
    (hgR : IntervalIntegrable g volume s_R b)
    (hgMid : IntervalIntegrable (fun t ↦ (g t - g x) / (x - t)) volume s_L s_R) :
    regHilbert a b g x =
      regHilbert s_L s_R g x + (∫ t in a..s_L, g t / (x - t)) +
        (∫ t in s_R..b, g t / (x - t)) := by
  have h1L : IntervalIntegrable (fun t ↦ g t / (x - t)) volume a s_L :=
    intervalIntegrable_div_sub_of_ne ha (Or.inr hL) hgL
  have h2L : IntervalIntegrable (fun t ↦ g x / (x - t)) volume a s_L := by
    simpa using (intervalIntegrable_div_sub_of_ne ha (Or.inr hL)
      (intervalIntegrable_const (c := g x)))
  have h1R : IntervalIntegrable (fun t ↦ g t / (x - t)) volume s_R b :=
    intervalIntegrable_div_sub_of_ne hb (Or.inl hR) hgR
  have h2R : IntervalIntegrable (fun t ↦ g x / (x - t)) volume s_R b := by
    simpa using (intervalIntegrable_div_sub_of_ne hb (Or.inl hR)
      (intervalIntegrable_const (c := g x)))
  have hsubL : IntervalIntegrable (fun t ↦ (g t - g x) / (x - t)) volume a s_L := by
    simpa [sub_div] using h1L.sub h2L
  have hsubR : IntervalIntegrable (fun t ↦ (g t - g x) / (x - t)) volume s_R b := by
    simpa [sub_div] using h1R.sub h2R
  have hsplit : (∫ t in a..b, (g t - g x) / (x - t)) =
      (∫ t in a..s_L, (g t - g x) / (x - t)) + (∫ t in s_L..s_R, (g t - g x) / (x - t)) +
        (∫ t in s_R..b, (g t - g x) / (x - t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hsubL hgMid,
      intervalIntegral.integral_add_adjacent_intervals (hsubL.trans hgMid) hsubR]
  have hL_eval : (∫ t in a..s_L, (g t - g x) / (x - t)) =
      (∫ t in a..s_L, g t / (x - t)) - g x * Real.log ((x - a) / (x - s_L)) := by
    have hrew : (∫ t in a..s_L, (g t - g x) / (x - t)) =
        (∫ t in a..s_L, g t / (x - t)) - (∫ t in a..s_L, g x / (x - t)) := by
      simp_rw [sub_div]; exact intervalIntegral.integral_sub h1L h2L
    rw [hrew]
    have hc : (∫ t in a..s_L, g x / (x - t)) = g x * ∫ t in a..s_L, 1 / (x - t) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    rw [hc, integral_one_div_sub_left ha hL]
  have hR_eval : (∫ t in s_R..b, (g t - g x) / (x - t)) =
      (∫ t in s_R..b, g t / (x - t)) + g x * Real.log ((b - x) / (s_R - x)) := by
    have hrew : (∫ t in s_R..b, (g t - g x) / (x - t)) =
        (∫ t in s_R..b, g t / (x - t)) - (∫ t in s_R..b, g x / (x - t)) := by
      simp_rw [sub_div]; exact intervalIntegral.integral_sub h1R h2R
    rw [hrew]
    have hc : (∫ t in s_R..b, g x / (x - t)) = g x * ∫ t in s_R..b, 1 / (x - t) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    rw [hc, integral_one_div_sub_right hR hb]; ring
  have hlog : Real.log ((x - a) / (b - x)) - Real.log ((x - a) / (x - s_L)) +
      Real.log ((b - x) / (s_R - x)) = Real.log ((x - s_L) / (s_R - x)) := by
    have p1 : 0 < x - a := by linarith
    have p2 : 0 < b - x := by linarith
    have p3 : 0 < x - s_L := by linarith
    have p4 : 0 < s_R - x := by linarith
    rw [Real.log_div p1.ne' p2.ne', Real.log_div p1.ne' p3.ne', Real.log_div p2.ne' p4.ne',
      Real.log_div p3.ne' p4.ne']
    ring
  rw [regHilbert_def, regHilbert_def, hsplit, hL_eval, hR_eval]
  linarith [congrArg (fun z ↦ g x * z) hlog]

/-- Localization of `regHilbertDeriv`: shrinking `[a, b]` to `[s_L, s_R]` adds the two outer
squared Cauchy integrals. -/
theorem regHilbertDeriv_eq_add_outer {a s_L s_R b x : ℝ} (ha : a ≤ s_L) (hL : s_L < x)
    (hR : x < s_R) (hb : s_R ≤ b) {g g' : ℝ → ℝ}
    (hgL : IntervalIntegrable g volume a s_L)
    (hgR : IntervalIntegrable g volume s_R b)
    (hgMid : IntervalIntegrable (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2)
      volume s_L s_R) :
    regHilbertDeriv s_L s_R g g' x =
      regHilbertDeriv a b g g' x + (∫ t in a..s_L, g t / (x - t) ^ 2) +
        (∫ t in s_R..b, g t / (x - t) ^ 2) := by
  have hint_out (c d : ℝ) (hcd : c ≤ d) (hdisj : x < c ∨ d < x)
      (hgi : IntervalIntegrable g volume c d) :
      IntervalIntegrable (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2) volume c d ∧
      (∫ t in c..d, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) =
        g x * (1 / (x - d) - 1 / (x - c)) - (∫ t in c..d, g t / (x - t) ^ 2) -
          g' x * (∫ t in c..d, 1 / (x - t)) := by
    have h1 : IntervalIntegrable (fun t ↦ g x / (x - t) ^ 2) volume c d :=
      intervalIntegrable_div_sub_sq_of_ne hcd hdisj intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t ↦ g t / (x - t) ^ 2) volume c d :=
      intervalIntegrable_div_sub_sq_of_ne hcd hdisj hgi
    have h3 : IntervalIntegrable (fun t ↦ g' x / (x - t)) volume c d :=
      intervalIntegrable_div_sub_of_ne hcd hdisj intervalIntegrable_const
    have heq : ∀ t ∈ uIcc c d,
        (g x - g t - g' x * (x - t)) / (x - t) ^ 2 =
          (g x / (x - t) ^ 2 - g t / (x - t) ^ 2) - g' x / (x - t) := by
      intro t ht; rw [uIcc_of_le hcd] at ht
      have hne : x - t ≠ 0 := by rcases hdisj with h | h <;> linarith [ht.1, ht.2]
      field_simp [hne]
    have hi : IntervalIntegrable (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2)
        volume c d :=
      ((h1.sub h2).sub h3).congr fun t ht ↦ by
        rw [uIoc_of_le hcd] at ht
        exact (heq t (by rw [uIcc_of_le hcd]; exact Ioc_subset_Icc_self ht)).symm
    refine ⟨hi, ?_⟩
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2]
    have hc1 : (∫ t in c..d, g x / (x - t) ^ 2) = g x * ∫ t in c..d, 1 / (x - t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    have hc3 : (∫ t in c..d, g' x / (x - t)) = g' x * ∫ t in c..d, 1 / (x - t) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    rw [hc1, hc3, integral_one_div_sub_sq hcd hdisj]
  obtain ⟨hiL, hvalL⟩ := hint_out a s_L ha (Or.inr hL) hgL
  obtain ⟨hiR, hvalR⟩ := hint_out s_R b hb (Or.inl hR) hgR
  have hsplit : quadDiffInt a b x g g' =
      (∫ t in a..s_L, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) +
        quadDiffInt s_L s_R x g g' +
        (∫ t in s_R..b, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) := by
    rw [quadDiffInt_def, quadDiffInt_def]
    rw [intervalIntegral.integral_add_adjacent_intervals hiL hgMid,
      intervalIntegral.integral_add_adjacent_intervals (hiL.trans hgMid) hiR]
  rw [regHilbertDeriv_def, regHilbertDeriv_def, hsplit, hvalL, hvalR,
    integral_one_div_sub_left ha hL, integral_one_div_sub_right hR hb]
  have hlog : Real.log ((x - a) / (b - x)) - Real.log ((x - a) / (x - s_L)) +
      Real.log ((b - x) / (s_R - x)) = Real.log ((x - s_L) / (s_R - x)) := by
    have p1 : 0 < x - a := by linarith
    have p2 : 0 < b - x := by linarith
    have p3 : 0 < x - s_L := by linarith
    have p4 : 0 < s_R - x := by linarith
    rw [Real.log_div p1.ne' p2.ne', Real.log_div p1.ne' p3.ne', Real.log_div p2.ne' p4.ne',
      Real.log_div p3.ne' p4.ne']
    ring
  have hbdry : (1 / (x - s_L) - 1 / (x - a)) + (1 / (x - b) - 1 / (x - s_R)) +
      (1 / (x - a) + 1 / (b - x)) = 1 / (x - s_L) + 1 / (s_R - x) := by
    have h1 : 1 / (x - b) = -(1 / (b - x)) := by
      have : x - b = -(b - x) := by ring
      rw [this, div_neg]
    have h2 : 1 / (x - s_R) = -(1 / (s_R - x)) := by
      have : x - s_R = -(s_R - x) := by ring
      rw [this, div_neg]
    rw [h1, h2]; ring
  linarith [congrArg (fun z ↦ g' x * z) hlog, congrArg (fun z ↦ g x * z) hbdry]

/-- Differentiation under the integral sign for `u ↦ ∫ t in c..d, g t / (u - t)` away from
`[c, d]`. -/
theorem hasDerivAt_integral_div_sub {c d x : ℝ} (hcd : c ≤ d) (hx : x < c ∨ d < x)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume c d) :
    HasDerivAt (fun u ↦ ∫ t in c..d, g t / (u - t))
      (∫ t in c..d, -g t / (x - t) ^ 2) x := by
  have hδ : 0 < (if x < c then c - x else x - d) / 2 := by
    split_ifs with h
    · linarith
    · rcases hx with h' | h'
      · exact absurd h' h
      · linarith
  set δ := (if x < c then c - x else x - d) / 2 with hδ_eq
  have hsep : ∀ u ∈ Ioo (x - δ) (x + δ), ∀ t ∈ Icc c d, δ ≤ |u - t| := by
    intro u hu t ht
    rcases hx with hxc | hdx
    · have hδ' : δ = (c - x) / 2 := by simp [hδ_eq, hxc]
      rw [abs_of_neg (by linarith [hu.2, ht.1])]; linarith [hu.2, ht.1]
    · have hnc : ¬ x < c := by linarith
      have hδ' : δ = (x - d) / 2 := by simp [hδ_eq, hnc]
      rw [abs_of_pos (by linarith [hu.1, ht.2])]; linarith [hu.1, ht.2]
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := c) (b := d) (x₀ := x) (s := Ioo (x - δ) (x + δ))
    (F := fun u t ↦ g t / (u - t)) (F' := fun u t ↦ -g t / (u - t) ^ 2)
    (bound := fun t ↦ |g t| / δ ^ 2)
    (Ioo_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hres.2
  · filter_upwards [Ioo_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ)] with u hu
    have hne : u < c ∨ d < u := by
      rcases hx with hxc | hdx
      · have : δ = (c - x) / 2 := by simp [hδ_eq, hxc]
        exact Or.inl (by linarith [hu.2])
      · have hnc : ¬ x < c := by linarith
        have : δ = (x - d) / 2 := by simp [hδ_eq, hnc]
        exact Or.inr (by linarith [hu.1])
    exact (intervalIntegrable_div_sub_of_ne hcd hne hg).1.aestronglyMeasurable.mono_set
      (by rw [uIoc_of_le hcd])
  · exact intervalIntegrable_div_sub_of_ne hcd hx hg
  · exact (intervalIntegrable_div_sub_sq_of_ne hcd hx hg.neg).1.aestronglyMeasurable.mono_set
      (by rw [uIoc_of_le hcd])
  · refine ae_of_all _ fun t ht u hu ↦ ?_
    rw [uIoc_of_le hcd] at ht
    have hsub := hsep u hu t (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow]
    have hsq : δ ^ 2 ≤ |u - t| ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) hsq
  · exact hg.abs.div_const (δ ^ 2)
  · refine ae_of_all _ fun t ht u hu ↦ ?_
    rw [uIoc_of_le hcd] at ht
    have hsub := hsep u hu t (Ioc_subset_Icc_self ht)
    have hne : u - t ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hsub)
    have hd1 : HasDerivAt (fun v : ℝ ↦ v - t) 1 u := (hasDerivAt_id u).sub_const t
    exact ((hasDerivAt_const u (g t)).div hd1 hne).congr_deriv (by ring)

/-- Local `C²` differentiation of the difference-quotient integral
`u ↦ ∫ t in a..b, (g t - g u) / (u - t)`, together with interval integrability of the first- and
second-order difference quotients. -/
theorem hasDerivAt_integral_diff_quot_local {a b x : ℝ} (ha : a < x) (hb : x < b)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivAt g' (g'' t) t)
    (hg'' : ContinuousOn g'' (Icc a b)) :
    IntervalIntegrable (fun t ↦ (g t - g x) / (x - t)) volume a b ∧
    IntervalIntegrable (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2) volume a b ∧
    HasDerivAt (fun u ↦ ∫ t in a..b, (g t - g u) / (u - t))
      (∫ t in a..b, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) x := by
  have hab : a ≤ b := by linarith
  have hg_cont : ContinuousOn g (Icc a b) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    fun t ht ↦ (hg' t ht).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg''
  let q : ℝ → ℝ → ℝ := fun u t ↦ -∫ s in (0 : ℝ)..1, g' (t + s * (u - t))
  let q' : ℝ → ℝ → ℝ := fun u t ↦ -∫ s in (0 : ℝ)..1, s * g'' (t + s * (u - t))
  have hcvx : ∀ {u t s : ℝ}, u ∈ Icc a b → t ∈ Icc a b → s ∈ Icc (0 : ℝ) 1 →
      t + s * (u - t) ∈ Icc a b := by
    intro u t s hu ht hs
    rw [show t + s * (u - t) = (1 - s) * t + s * u by ring]
    exact ⟨by nlinarith [ht.1, hu.1, hs.1, hs.2], by nlinarith [ht.2, hu.2, hs.1, hs.2]⟩
  have hq_eq : ∀ {u t : ℝ}, u ∈ Icc a b → t ∈ Icc a b → t ≠ u →
      q u t = (g t - g u) / (u - t) := by
    intro u t hu ht hne
    have hftc : ∫ s in (0 : ℝ)..1, (u - t) * g' (t + s * (u - t)) = g u - g t := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun r ↦ g (t + r * (u - t))) ((u - t) * g' (t + s * (u - t))) s := by
        intro s hs; rw [uIcc_of_le zero_le_one] at hs
        have hlin : HasDerivAt (fun r ↦ t + r * (u - t)) (u - t) s := by
          simpa using ((hasDerivAt_id s).mul_const (u - t)).const_add t
        exact ((hg _ (hcvx hu ht hs)).comp s hlin).congr_deriv (by ring)
      have hc : ContinuousOn (fun s ↦ (u - t) * g' (t + s * (u - t))) (Icc (0 : ℝ) 1) :=
        continuousOn_const.mul (hg'_cont.comp (by fun_prop) fun s hs ↦ hcvx hu ht hs)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable_of_Icc zero_le_one)
    have hmul : (u - t) * (∫ s in (0 : ℝ)..1, g' (t + s * (u - t))) = g u - g t := by
      rw [← intervalIntegral.integral_const_mul]; exact hftc
    have hne' : u - t ≠ 0 := sub_ne_zero.mpr hne.symm
    dsimp only [q]
    field_simp [hne']; linarith
  have hq'_eq : ∀ {u t : ℝ}, u ∈ Icc a b → t ∈ Icc a b → t ≠ u →
      q' u t = (g u - g t - g' u * (u - t)) / (u - t) ^ 2 := by
    intro u t hu ht hne
    have hne' : u - t ≠ 0 := sub_ne_zero.mpr hne.symm
    let F : ℝ → ℝ := fun s ↦ s * g' (t + s * (u - t)) - g (t + s * (u - t)) / (u - t)
    have hftc : ∫ s in (0 : ℝ)..1, s * (u - t) * g'' (t + s * (u - t)) =
        (g' u - g u / (u - t)) - (0 - g t / (u - t)) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt F (s * (u - t) * g'' (t + s * (u - t))) s := by
        intro s hs; rw [uIcc_of_le zero_le_one] at hs
        have hlin : HasDerivAt (fun r ↦ t + r * (u - t)) (u - t) s := by
          simpa using ((hasDerivAt_id s).mul_const (u - t)).const_add t
        have h1 : HasDerivAt (fun r ↦ r * g' (t + r * (u - t)))
            (1 * g' (t + s * (u - t)) + s * (g'' (t + s * (u - t)) * (u - t))) s :=
          (hasDerivAt_id s).mul ((hg' _ (hcvx hu ht hs)).comp s hlin)
        have h2 : HasDerivAt (fun r ↦ g (t + r * (u - t)) / (u - t))
            (g' (t + s * (u - t)) * (u - t) / (u - t)) s :=
          ((hg _ (hcvx hu ht hs)).comp s hlin).div_const (u - t)
        exact (h1.sub h2).congr_deriv (by field_simp [hne']; ring)
      have hc : ContinuousOn (fun s ↦ s * (u - t) * g'' (t + s * (u - t))) (Icc (0 : ℝ) 1) :=
        (continuousOn_id.mul continuousOn_const).mul
          (hg''.comp (by fun_prop) fun s hs ↦ hcvx hu ht hs)
      simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable_of_Icc zero_le_one)
    have hmul : (u - t) * (∫ s in (0 : ℝ)..1, s * g'' (t + s * (u - t))) =
        (g' u - g u / (u - t)) + g t / (u - t) := by
      rw [← intervalIntegral.integral_const_mul]
      have : (∫ s in (0 : ℝ)..1, (u - t) * (s * g'' (t + s * (u - t)))) =
          ∫ s in (0 : ℝ)..1, s * (u - t) * g'' (t + s * (u - t)) := by
        congr 1; ext s; ring
      rw [this, hftc]; ring
    dsimp only [q']
    have hval : (∫ s in (0 : ℝ)..1, s * g'' (t + s * (u - t))) =
        (g' u * (u - t) - g u + g t) / (u - t) ^ 2 := by
      field_simp [hne'] at hmul ⊢; linarith
    rw [hval]; field_simp [hne']; ring
  have hq_deriv :
      ∀ t ∈ Icc a b, ∀ u ∈ Ioo a b, HasDerivAt (fun v ↦ q v t) (q' u t) u := by
    intro t ht u hu
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := 1) (x₀ := u) (s := Ioo a b)
      (F := fun v s ↦ g' (t + s * (v - t)))
      (F' := fun v s ↦ s * g'' (t + s * (v - t)))
      (bound := fun _ ↦ M₂)
      (Ioo_mem_nhds hu.1 hu.2) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
    · exact hres.2.neg
    · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      have hc : ContinuousOn (fun s ↦ g' (t + s * (v - t))) (Icc (0 : ℝ) 1) :=
        hg'_cont.comp (by fun_prop) fun s hs ↦ hcvx ⟨hv.1.le, hv.2.le⟩ ht hs
      exact (hc.intervalIntegrable_of_Icc zero_le_one).1.aestronglyMeasurable.mono_set
        (by rw [uIoc_of_le zero_le_one])
    · have hc : ContinuousOn (fun s ↦ g' (t + s * (u - t))) (Icc (0 : ℝ) 1) :=
        hg'_cont.comp (by fun_prop) fun s hs ↦ hcvx ⟨hu.1.le, hu.2.le⟩ ht hs
      exact hc.intervalIntegrable_of_Icc zero_le_one
    · have hc : ContinuousOn (fun s ↦ s * g'' (t + s * (u - t))) (Icc (0 : ℝ) 1) :=
        continuousOn_id.mul (hg''.comp (by fun_prop) fun s hs ↦ hcvx ⟨hu.1.le, hu.2.le⟩ ht hs)
      exact (hc.intervalIntegrable_of_Icc zero_le_one).1.aestronglyMeasurable.mono_set
        (by rw [uIoc_of_le zero_le_one])
    · refine ae_of_all _ fun s hs v hv ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      have hss : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hbnd := hM₂ _ (hcvx ⟨hv.1.le, hv.2.le⟩ ht hss)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hss.1]
      calc s * |g'' (t + s * (v - t))| ≤ 1 * M₂ :=
            mul_le_mul hss.2 (by simpa [Real.norm_eq_abs] using hbnd) (abs_nonneg _) zero_le_one
        _ = M₂ := one_mul _
    · refine ae_of_all _ fun s hs v hv ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      have hss : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hlin : HasDerivAt (fun w ↦ t + s * (w - t)) s v := by
        simpa [mul_one] using (((hasDerivAt_id v).sub_const t).const_mul s).const_add t
      exact ((hg' _ (hcvx ⟨hv.1.le, hv.2.le⟩ ht hss)).comp v hlin).congr_deriv (by ring)
  have hq_ae : ∀ u ∈ Icc a b,
      (fun t ↦ q u t) =ᵐ[volume.restrict (uIoc a b)] (fun t ↦ (g t - g u) / (u - t)) := by
    intro u hu
    have hsing : ∀ᵐ t ∂volume, t ≠ u := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton u
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae hsing] with t ht hne
    rw [uIoc_of_le hab] at ht
    exact hq_eq hu (Ioc_subset_Icc_self ht) hne
  have hq'_ae :
      (fun t ↦ q' x t) =ᵐ[volume.restrict (uIoc a b)]
        (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2) := by
    have hsing : ∀ᵐ t ∂volume, t ≠ x := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton x
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae hsing] with t ht hne
    rw [uIoc_of_le hab] at ht
    exact hq'_eq ⟨ha.le, hb.le⟩ (Ioc_subset_Icc_self ht) hne
  have hg_meas : AEStronglyMeasurable g (volume.restrict (uIoc a b)) :=
    (hg_cont.intervalIntegrable_of_Icc hab).1.aestronglyMeasurable.mono_set (by rw [uIoc_of_le hab])
  have hq_meas : ∀ u ∈ Icc a b,
      AEStronglyMeasurable (fun t ↦ q u t) (volume.restrict (uIoc a b)) := by
    intro u hu
    have hm : AEStronglyMeasurable (fun t ↦ (g t - g u) / (u - t))
        (volume.restrict (uIoc a b)) :=
      ((hg_meas.aemeasurable.sub_const (g u)).div
        (aemeasurable_const.sub measurable_id.aemeasurable)).aestronglyMeasurable
    exact hm.congr (hq_ae u hu).symm
  have hq'_meas : AEStronglyMeasurable (fun t ↦ q' x t) (volume.restrict (uIoc a b)) := by
    have hm_num : AEMeasurable (fun t ↦ g x - g t - g' x * (x - t))
        (volume.restrict (uIoc a b)) :=
      (aemeasurable_const.sub hg_meas.aemeasurable).sub
        (aemeasurable_const.mul (aemeasurable_const.sub measurable_id.aemeasurable))
    have hm_den : AEMeasurable (fun t : ℝ ↦ (x - t) ^ 2) (volume.restrict (uIoc a b)) :=
      (aemeasurable_const.sub measurable_id.aemeasurable).pow_const 2
    have hm : AEStronglyMeasurable
        (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2) (volume.restrict (uIoc a b)) :=
      (hm_num.div hm_den).aestronglyMeasurable
    exact hm.congr hq'_ae.symm
  have hq_bdd : ∀ t ∈ Icc a b, ‖q x t‖ ≤ M₁ := by
    intro t ht
    rw [norm_neg]
    calc ‖∫ s in (0 : ℝ)..1, g' (t + s * (x - t))‖
        ≤ M₁ * |1 - (0 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
            rw [uIoc_of_le zero_le_one] at hs
            exact hM₁ _ (hcvx ⟨ha.le, hb.le⟩ ht (Ioc_subset_Icc_self hs))
      _ = M₁ := by norm_num
  have hq_int : IntervalIntegrable (fun t ↦ q x t) volume a b := by
    rw [intervalIntegrable_iff]
    have hconst : Integrable (fun _ : ℝ ↦ M₁) (volume.restrict (uIoc a b)) :=
      intervalIntegrable_iff.mp (intervalIntegrable_const (c := M₁))
    refine hconst.mono' (hq_meas x ⟨ha.le, hb.le⟩) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hab] at ht
    exact hq_bdd t (Ioc_subset_Icc_self ht)
  have hq'_bdd : ∀ u ∈ Ioo a b, ∀ t ∈ Icc a b, ‖q' u t‖ ≤ M₂ := by
    intro u hu t ht
    rw [norm_neg]
    calc ‖∫ s in (0 : ℝ)..1, s * g'' (t + s * (u - t))‖
        ≤ M₂ * |1 - (0 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
            rw [uIoc_of_le zero_le_one] at hs
            have hss := Ioc_subset_Icc_self hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hss.1]
            calc s * |g'' (t + s * (u - t))| ≤ 1 * M₂ :=
                  mul_le_mul hss.2
                    (by simpa [Real.norm_eq_abs] using hM₂ _ (hcvx ⟨hu.1.le, hu.2.le⟩ ht hss))
                    (abs_nonneg _) zero_le_one
              _ = M₂ := one_mul _
      _ = M₂ := by norm_num
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (x₀ := x) (s := Ioo a b)
    (F := q) (F' := q') (bound := fun _ ↦ M₂)
    (Ioo_mem_nhds ha hb)
    (by
      filter_upwards [Ioo_mem_nhds ha hb] with u hu
      exact hq_meas u ⟨hu.1.le, hu.2.le⟩)
    hq_int hq'_meas
    (ae_of_all _ fun t ht u hu ↦ by
      rw [uIoc_of_le hab] at ht; exact hq'_bdd u hu t (Ioc_subset_Icc_self ht))
    intervalIntegrable_const
    (ae_of_all _ fun t ht u hu ↦ by
      rw [uIoc_of_le hab] at ht; exact hq_deriv t (Ioc_subset_Icc_self ht) u hu)
  have hint_q : IntervalIntegrable (fun t ↦ (g t - g x) / (x - t)) volume a b := by
    rw [intervalIntegrable_iff] at hq_int ⊢
    exact hq_int.congr (hq_ae x ⟨ha.le, hb.le⟩)
  have hint_q' : IntervalIntegrable (fun t ↦ (g x - g t - g' x * (x - t)) / (x - t) ^ 2)
      volume a b := by
    have h1 := hmain.1
    rw [intervalIntegrable_iff] at h1 ⊢
    exact h1.congr hq'_ae
  have hev_fn : (fun u ↦ ∫ t in a..b, (g t - g u) / (u - t)) =ᶠ[𝓝 x]
      (fun u ↦ ∫ t in a..b, q u t) := by
    filter_upwards [Ioo_mem_nhds ha hb] with u hu
    have hq_u : ∀ᵐ t ∂volume, t ∈ uIoc a b → q u t = (g t - g u) / (u - t) :=
      (ae_restrict_iff' measurableSet_uIoc).mp (hq_ae u ⟨hu.1.le, hu.2.le⟩)
    exact (intervalIntegral.integral_congr_ae hq_u).symm
  have heq_deriv : (∫ t in a..b, q' x t) =
      ∫ t in a..b, (g x - g t - g' x * (x - t)) / (x - t) ^ 2 := by
    have hq'_u : ∀ᵐ t ∂volume, t ∈ uIoc a b →
        q' x t = (g x - g t - g' x * (x - t)) / (x - t) ^ 2 :=
      (ae_restrict_iff' measurableSet_uIoc).mp hq'_ae
    exact intervalIntegral.integral_congr_ae hq'_u
  refine ⟨hint_q, hint_q', ?_⟩
  rw [← heq_deriv]
  exact hmain.2.congr_of_eventuallyEq hev_fn

/-- **Differentiation of the regularized Hilbert transform**: for any `IntervalIntegrable` `g` on
`[s_L, s_R]` that is `C²` on some subinterval `[a, b] ⊆ [s_L, s_R]` with `x ∈ (a, b)`,
`regHilbert s_L s_R g` has derivative `regHilbertDeriv s_L s_R g g' x` at `x`. -/
theorem hasDerivAt_regHilbert {s_L s_R a b x : ℝ} (hLa : s_L ≤ a) (hax : a < x) (hxb : x < b)
    (hbR : b ≤ s_R) {g g' g'' : ℝ → ℝ}
    (hgL : IntervalIntegrable g volume s_L a)
    (hgR : IntervalIntegrable g volume b s_R)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivAt g' (g'' t) t)
    (hg'' : ContinuousOn g'' (Icc a b)) :
    HasDerivAt (regHilbert s_L s_R g) (regHilbertDeriv s_L s_R g g' x) x := by
  obtain ⟨hmid_int, hmid_q_int, hd_mid⟩ :=
    hasDerivAt_integral_diff_quot_local hax hxb hg hg' hg''
  have hgx : HasDerivAt g (g' x) x := hg x ⟨hax.le, hxb.le⟩
  have hlog : HasDerivAt (fun u ↦ Real.log ((u - a) / (b - u)))
      (1 / (x - a) + 1 / (b - x)) x := by
    have h1 : HasDerivAt (fun u ↦ u - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun u ↦ b - u) (-1) x := by simpa using (hasDerivAt_id x).const_sub b
    have hne1 : x - a ≠ 0 := by linarith
    have hne2 : b - x ≠ 0 := by linarith
    have hq : HasDerivAt (fun u ↦ (u - a) / (b - u))
        ((1 * (b - x) - (x - a) * (-1)) / (b - x) ^ 2) x := h1.div h2 hne2
    have hpos : (x - a) / (b - x) ≠ 0 := div_ne_zero hne1 hne2
    exact (hq.log hpos).congr_deriv (by field_simp [hne1, hne2]; ring)
  have hd_log := hgx.mul hlog
  have hd_L := hasDerivAt_integral_div_sub hLa (Or.inr hax) hgL
  have hd_R := hasDerivAt_integral_div_sub hbR (Or.inl hxb) hgR
  have hd_loc : HasDerivAt (fun u ↦ regHilbert a b g u +
      (∫ t in s_L..a, g t / (u - t)) + (∫ t in b..s_R, g t / (u - t)))
      ((∫ t in a..b, (g x - g t - g' x * (x - t)) / (x - t) ^ 2) +
        (g' x * Real.log ((x - a) / (b - x)) + g x * (1 / (x - a) + 1 / (b - x))) +
        (∫ t in s_L..a, -g t / (x - t) ^ 2) + (∫ t in b..s_R, -g t / (x - t) ^ 2)) x :=
    ((hd_mid.add hd_log).add hd_L).add hd_R
  have hev : regHilbert s_L s_R g =ᶠ[𝓝 x] fun u ↦ regHilbert a b g u +
      (∫ t in s_L..a, g t / (u - t)) + (∫ t in b..s_R, g t / (u - t)) := by
    filter_upwards [Ioo_mem_nhds hax hxb] with u hu
    obtain ⟨hmid_u, _, _⟩ := hasDerivAt_integral_diff_quot_local hu.1 hu.2 hg hg' hg''
    exact regHilbert_eq_add_outer hLa hu.1 hu.2 hbR hgL hgR hmid_u
  have hval := regHilbertDeriv_eq_add_outer (a := s_L) (s_L := a) (s_R := b) (b := s_R)
    hLa hax hxb hbR hgL hgR hmid_q_int
  have hnegL : (∫ t in s_L..a, -g t / (x - t) ^ 2) = -(∫ t in s_L..a, g t / (x - t) ^ 2) := by
    simp_rw [neg_div]; exact intervalIntegral.integral_neg
  have hnegR : (∫ t in b..s_R, -g t / (x - t) ^ 2) = -(∫ t in b..s_R, g t / (x - t) ^ 2) := by
    simp_rw [neg_div]; exact intervalIntegral.integral_neg
  refine (hd_loc.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [regHilbertDeriv_def, quadDiffInt_def] at hval
  rw [hnegL, hnegR]
  linarith

end ProbabilityTheory
