/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Minkowski and Stretched Minkowski Dimensions of Measures

Extended-real logarithm helpers without totalization artifacts, minimal ball measure
`PaperLib.MeasureTheory.minBallMeasure`, upper and lower Minkowski and stretched Minkowski
dimensions of measures on pseudometric spaces (Falconer--Fraser--Käenmäki 2023; Zhao 2024),
subsequence discretization and radial scale invariance, doubling finiteness, and benchmark
evaluations.

## Main declarations and TeX correspondence

* `\label{def:extended-log-ratios}`, `\label{prop:extended-log-properties}`:
  `PaperLib.MeasureTheory.elog`, `PaperLib.MeasureTheory.absElog`,
  `PaperLib.MeasureTheory.posElog`, `PaperLib.MeasureTheory.logRatio`,
  `PaperLib.MeasureTheory.negLogRatio`, `PaperLib.MeasureTheory.doubleLogRatio`,
  `PaperLib.MeasureTheory.stretchedLogRatio`, `PaperLib.MeasureTheory.elog_strictMono`,
  `PaperLib.MeasureTheory.elog_mul`, `PaperLib.MeasureTheory.elog_pow`,
  `PaperLib.MeasureTheory.absElog_antitone_of_le_one`, `PaperLib.MeasureTheory.posElog_mono`,
  `PaperLib.MeasureTheory.negLogRatio_anti`,
  `PaperLib.MeasureTheory.stretchedLogRatio_anti_of_le_one`.
* `\label{def:minkowski-dim}`, `\label{prop:minkowski-dim-basic}`:
  `PaperLib.MeasureTheory.minBallMeasure`, `PaperLib.MeasureTheory.upperMinkowskiDim`,
  `PaperLib.MeasureTheory.lowerMinkowskiDim`, `PaperLib.MeasureTheory.HasMinkowskiDim`,
  `PaperLib.MeasureTheory.minkowskiDim`, `PaperLib.MeasureTheory.upperStretchedMinkowskiDim`,
  `PaperLib.MeasureTheory.lowerStretchedMinkowskiDim`,
  `PaperLib.MeasureTheory.HasStretchedMinkowskiDim`,
  `PaperLib.MeasureTheory.stretchedMinkowskiDim`,
  `PaperLib.MeasureTheory.zero_le_lowerMinkowskiDim`,
  `PaperLib.MeasureTheory.tendsto_negLogRatio_of_hasMinkowskiDim`,
  `PaperLib.MeasureTheory.hasMinkowskiDim_of_tendsto`,
  `PaperLib.MeasureTheory.eventually_ofReal_rpow_le_minBallMeasure_of_upperMinkowskiDim_lt`,
  `PaperLib.MeasureTheory.upperMinkowskiDim_le_of_eventually_ofReal_rpow_le`,
`PaperLib.MeasureTheory.eventually_exp_neg_rpow_le_minBallMeasure_of_upperStretchedMinkowskiDim_lt`,
  `PaperLib.MeasureTheory.upperStretchedMinkowskiDim_le_of_eventually_exp_neg_rpow_le`,
  `PaperLib.MeasureTheory.stretchedMinkowskiDim_eq_zero_of_pos_of_lt_top`.
* `\label{thm:discretization-and-scale-invariance}`:
  `PaperLib.MeasureTheory.limsup_div_negLog_eq_seq`,
  `PaperLib.MeasureTheory.liminf_div_negLog_eq_seq`,
  `PaperLib.MeasureTheory.tendsto_log_ratio_inv_two_pow`,
  `PaperLib.MeasureTheory.tendsto_log_ratio_inv_succ`,
  `PaperLib.MeasureTheory.limsup_comp_mul_div_negLog`,
  `PaperLib.MeasureTheory.liminf_comp_mul_div_negLog`,
  `PaperLib.MeasureTheory.limsup_negLogRatio_minBallMeasure_mul`,
  `PaperLib.MeasureTheory.liminf_negLogRatio_minBallMeasure_mul`,
  `PaperLib.MeasureTheory.limsup_stretchedLogRatio_minBallMeasure_mul`,
  `PaperLib.MeasureTheory.liminf_stretchedLogRatio_minBallMeasure_mul`.
* `\label{thm:doubling-minkowski-finite}`:
  `PaperLib.MeasureTheory.minBallMeasure_pos_of_isBounded`,
  `PaperLib.MeasureTheory.minBallMeasure_pos_of_totallyBounded`,
  `PaperLib.MeasureTheory.upperMinkowskiDim_le_log_div_log_two_of_eventually_doubling`,
  `PaperLib.MeasureTheory.upperMinkowskiDim_le_log_div_log_two_of_doubling`,
  `PaperLib.MeasureTheory.upperMinkowskiDim_lt_top_of_doubling`,
  `PaperLib.MeasureTheory.upperMinkowskiDim_lt_top_of_isUnifLocDoublingMeasure`,
  `PaperLib.MeasureTheory.upperMinkowskiDim_lt_top_of_isUnifLocDoublingMeasure_of_isBounded`.
* `\label{prop:minkowski-benchmarks}`:
  `PaperLib.MeasureTheory.minBallMeasure_volume_Icc_zero_one`,
  `PaperLib.MeasureTheory.hasMinkowskiDim_volume_Icc_zero_one`,
  `PaperLib.MeasureTheory.minkowskiDim_volume_Icc_zero_one`,
  `PaperLib.MeasureTheory.hasMinkowskiDim_haarAddCircle`,
  `PaperLib.MeasureTheory.minkowskiDim_haarAddCircle`,
  `PaperLib.MeasureTheory.hasMinkowskiDim_haarAddCircle_one`,
  `PaperLib.MeasureTheory.minkowskiDim_haarAddCircle_one`,
  `PaperLib.MeasureTheory.minBallMeasure_dirac`, `PaperLib.MeasureTheory.hasMinkowskiDim_dirac`,
  `PaperLib.MeasureTheory.minkowskiDim_dirac`.
-/

public noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section ExtendedLog

/-- Extended real logarithm $\log : [0, \infty] \to [-\infty, \infty]$, mapping $0 \mapsto -\infty$,
$\infty \mapsto +\infty$, and finite positive $x \in (0, \infty)$ to $\log(x) \in \mathbb{R}$. -/
def elog (x : ℝ≥0∞) : EReal :=
  if x = 0 then ⊥ else if x = ⊤ then ⊤ else (Real.log x.toReal : EReal)
theorem elog_def (x : ℝ≥0∞) :
    elog x = if x = 0 then ⊥ else if x = ⊤ then ⊤ else (Real.log x.toReal : EReal) := by rfl
@[simp, grind =] theorem elog_zero : elog 0 = ⊥ := by simp [elog]
@[simp, grind =] theorem elog_top : elog ⊤ = ⊤ := by simp [elog]
@[simp, grind =] theorem elog_one : elog 1 = 0 := by simp [elog]
theorem elog_of_pos_of_ne_top {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) :
    elog x = (Real.log x.toReal : EReal) := by simp [elog, hx0, hxt]
@[simp] theorem elog_ofReal {r : ℝ} (hr : 0 < r) :
    elog (ENNReal.ofReal r) = (Real.log r : EReal) := by
  rw [elog_of_pos_of_ne_top (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
@[simp, grind =] theorem elog_eq_bot_iff {x : ℝ≥0∞} : elog x = ⊥ ↔ x = 0 := by
  by_cases hx0 : x = 0; · simp [hx0]
  by_cases hxt : x = ⊤; · simp [hxt]
  simp [elog_of_pos_of_ne_top hx0 hxt, hx0]
@[simp, grind =] theorem elog_eq_top_iff {x : ℝ≥0∞} : elog x = ⊤ ↔ x = ⊤ := by
  by_cases hx0 : x = 0; · simp [hx0]
  by_cases hxt : x = ⊤; · simp [hxt]
  simp [elog_of_pos_of_ne_top hx0 hxt, hxt]

/-- `PaperLib.MeasureTheory.elog` is strictly increasing on $[0, \infty]$. -/
theorem elog_strictMono : StrictMono elog := fun x y hxy ↦ by
  by_cases hx0 : x = 0
  · subst hx0; rw [elog_zero, bot_lt_iff_ne_bot]; exact mt elog_eq_bot_iff.mp hxy.ne'
  by_cases hyt : y = ⊤
  · subst hyt; rw [elog_top, lt_top_iff_ne_top]; exact mt elog_eq_top_iff.mp hxy.ne
  have hxt : x ≠ ⊤ := (hxy.trans_le le_top).ne
  have hy0 : y ≠ 0 := (pos_iff_ne_zero.mpr hx0 |>.trans hxy).ne'
  rw [elog_of_pos_of_ne_top hx0 hxt, elog_of_pos_of_ne_top hy0 hyt, EReal.coe_lt_coe_iff]
  exact Real.log_lt_log (ENNReal.toReal_pos hx0 hxt) ((ENNReal.toReal_lt_toReal hxt hyt).mpr hxy)
theorem elog_mono : Monotone elog := elog_strictMono.monotone
@[gcongr] theorem elog_le_elog {x y : ℝ≥0∞} (h : x ≤ y) : elog x ≤ elog y := elog_mono h

/-- Multiplicativity of `PaperLib.MeasureTheory.elog` away from $0 \cdot \infty$ and
$\infty \cdot 0$. -/
theorem elog_mul {x y : ℝ≥0∞} (_h₁ : ¬(x = 0 ∧ y = ⊤)) (_h₂ : ¬(x = ⊤ ∧ y = 0)) :
    elog (x * y) = elog x + elog y := by
  by_cases hx0 : x = 0; · simp [hx0]
  by_cases hy0 : y = 0; · simp [hy0]
  by_cases hxt : x = ⊤
  · rw [hxt, ENNReal.top_mul hy0, elog_top, EReal.top_add_of_ne_bot (mt elog_eq_bot_iff.mp hy0)]
  by_cases hyt : y = ⊤
  · rw [hyt, ENNReal.mul_top hx0, elog_top, EReal.add_top_of_ne_bot (mt elog_eq_bot_iff.mp hx0)]
  rw [elog_of_pos_of_ne_top (mul_ne_zero hx0 hy0) (ENNReal.mul_ne_top hxt hyt),
    elog_of_pos_of_ne_top hx0 hxt, elog_of_pos_of_ne_top hy0 hyt, ← EReal.coe_add,
    ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos hx0 hxt).ne'
      (ENNReal.toReal_pos hy0 hyt).ne']

/-- Power law $\log(x^n) = n \log(x)$ for `PaperLib.MeasureTheory.elog`. -/
theorem elog_pow (x : ℝ≥0∞) (n : ℕ) : elog (x ^ n) = (n : EReal) * elog x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  by_cases hx0 : x = 0
  · rw [hx0, zero_pow hn.ne', elog_zero, EReal.mul_bot_of_pos (by exact_mod_cast hn)]
  by_cases hxt : x = ⊤
  · rw [hxt, ENNReal.top_pow hn.ne', elog_top, EReal.mul_top_of_pos (by exact_mod_cast hn)]
  rw [elog_of_pos_of_ne_top (pow_ne_zero n hx0) (ENNReal.pow_ne_top hxt),
    elog_of_pos_of_ne_top hx0 hxt, ENNReal.toReal_pow, Real.log_pow, EReal.coe_mul,
    EReal.coe_natCast]
theorem elog_le_zero_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) : elog x ≤ 0 := by simpa using elog_mono hx
theorem zero_le_elog_of_one_le {x : ℝ≥0∞} (hx : 1 ≤ x) : 0 ≤ elog x := by simpa using elog_mono hx
private lemma coe_eq_elog_exp (r : ℝ) : (r : EReal) = elog (ENNReal.ofReal (Real.exp r)) := by
  rw [elog_ofReal (Real.exp_pos r), Real.log_exp]
@[simp] theorem elog_le_coe_iff {x : ℝ≥0∞} {r : ℝ} :
    elog x ≤ (r : EReal) ↔ x ≤ ENNReal.ofReal (Real.exp r) := by
  rw [coe_eq_elog_exp, elog_strictMono.le_iff_le]
@[simp] theorem coe_le_elog_iff {x : ℝ≥0∞} {r : ℝ} :
    (r : EReal) ≤ elog x ↔ ENNReal.ofReal (Real.exp r) ≤ x := by
  rw [coe_eq_elog_exp, elog_strictMono.le_iff_le]
@[simp] theorem elog_lt_coe_iff {x : ℝ≥0∞} {r : ℝ} :
    elog x < (r : EReal) ↔ x < ENNReal.ofReal (Real.exp r) := by
  rw [coe_eq_elog_exp, elog_strictMono.lt_iff_lt]
@[simp] theorem coe_lt_elog_iff {x : ℝ≥0∞} {r : ℝ} :
    (r : EReal) < elog x ↔ ENNReal.ofReal (Real.exp r) < x := by
  rw [coe_eq_elog_exp, elog_strictMono.lt_iff_lt]

/-- Extended absolute logarithm $|\log x| \in [0, \infty]$ for $x \in [0, \infty]$. -/
def absElog (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = 0 ∨ x = ⊤ then ⊤ else ENNReal.ofReal |Real.log x.toReal|
theorem absElog_def (x : ℝ≥0∞) :
    absElog x = if x = 0 ∨ x = ⊤ then ⊤ else ENNReal.ofReal |Real.log x.toReal| := by rfl
@[simp, grind =] theorem absElog_zero : absElog 0 = ⊤ := by simp [absElog]
@[simp, grind =] theorem absElog_top : absElog ⊤ = ⊤ := by simp [absElog]
@[simp, grind =] theorem absElog_one : absElog 1 = 0 := by simp [absElog]
@[simp] theorem absElog_ofReal {r : ℝ} (hr : 0 < r) :
    absElog (ENNReal.ofReal r) = ENNReal.ofReal |Real.log r| := by
  rw [absElog_def, ite_eq_right (by simp [hr, ENNReal.ofReal_ne_top]), ENNReal.toReal_ofReal hr.le]
theorem absElog_of_pos_of_le_one {x : ℝ≥0∞} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    absElog x = ENNReal.ofReal (-Real.log x.toReal) := by
  have hxt : x ≠ ⊤ := (hx1.trans_lt ENNReal.one_lt_top).ne
  rw [absElog_def, ite_eq_right (by push Not; exact ⟨hx0.ne', hxt⟩),
    abs_of_nonpos (Real.log_nonpos (ENNReal.toReal_pos hx0.ne' hxt).le
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx1)))]

/-- `PaperLib.MeasureTheory.absElog` is antitone on $[0, 1]$. -/
theorem absElog_antitone_of_le_one {x y : ℝ≥0∞} (hxy : x ≤ y) (hy : y ≤ 1) :
    absElog y ≤ absElog x := by
  by_cases hx0 : x = 0; · simp [hx0]
  have hxpos : 0 < x := pos_iff_ne_zero.mpr hx0
  have hxt : x ≠ ⊤ := ((hxy.trans hy).trans_lt ENNReal.one_lt_top).ne
  have hyt : y ≠ ⊤ := (hy.trans_lt ENNReal.one_lt_top).ne
  rw [absElog_of_pos_of_le_one (hxpos.trans_le hxy) hy,
    absElog_of_pos_of_le_one hxpos (hxy.trans hy)]
  exact ENNReal.ofReal_le_ofReal (neg_le_neg
    (Real.log_le_log (ENNReal.toReal_pos hx0 hxt) ((ENNReal.toReal_le_toReal hxt hyt).mpr hxy)))
theorem absElog_le_ofReal_iff {x : ℝ≥0∞} {s : ℝ} (hx1 : x ≤ 1) (hs : 0 ≤ s) :
    absElog x ≤ ENNReal.ofReal s ↔ ENNReal.ofReal (Real.exp (-s)) ≤ x := by
  by_cases hx0 : x = 0; · subst hx0; simp [(ENNReal.ofReal_pos.mpr (Real.exp_pos (-s))).ne']
  have hxt : x ≠ ⊤ := (hx1.trans_lt ENNReal.one_lt_top).ne
  rw [absElog_of_pos_of_le_one (pos_iff_ne_zero.mpr hx0) hx1, ENNReal.ofReal_le_ofReal_iff hs,
    neg_le, Real.le_log_iff_exp_le (ENNReal.toReal_pos hx0 hxt),
    ← ENNReal.ofReal_le_iff_le_toReal hxt]
theorem ofReal_le_absElog_iff {x : ℝ≥0∞} {s : ℝ} (hx1 : x ≤ 1) :
    ENNReal.ofReal s ≤ absElog x ↔ x ≤ ENNReal.ofReal (Real.exp (-s)) := by
  by_cases hx0 : x = 0; · subst hx0; simp
  have hxt : x ≠ ⊤ := (hx1.trans_lt ENNReal.one_lt_top).ne
  have hnonneg : 0 ≤ -Real.log x.toReal :=
    neg_nonneg.mpr (Real.log_nonpos (ENNReal.toReal_pos hx0 hxt).le
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx1)))
  rw [absElog_of_pos_of_le_one (pos_iff_ne_zero.mpr hx0) hx1,
    ENNReal.ofReal_le_ofReal_iff hnonneg, le_neg,
    Real.log_le_iff_le_exp (ENNReal.toReal_pos hx0 hxt),
    ← ENNReal.toReal_le_toReal hxt ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos (-s)).le]

/-- Positive part of the extended logarithm $\log_+ x = \max(\log x, 0) \in [0, \infty]$. -/
def posElog (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else if x ≤ 1 then 0 else ENNReal.ofReal (Real.log x.toReal)
theorem posElog_def (x : ℝ≥0∞) :
    posElog x = if x = ⊤ then ⊤ else if x ≤ 1 then 0 else ENNReal.ofReal (Real.log x.toReal) := by
  rfl
@[simp, grind =] theorem posElog_top : posElog ⊤ = ⊤ := by simp [posElog]
theorem posElog_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) : posElog x = 0 := by
  rw [posElog_def, ite_eq_right (hx.trans_lt ENNReal.one_lt_top).ne, ite_eq_left hx]
@[simp, grind =] theorem posElog_zero : posElog 0 = 0 := posElog_of_le_one zero_le_one
@[simp, grind =] theorem posElog_one : posElog 1 = 0 := posElog_of_le_one le_rfl
theorem posElog_of_one_lt_of_lt_top {x : ℝ≥0∞} (hx1 : 1 < x) (hxt : x < ⊤) :
    posElog x = ENNReal.ofReal (Real.log x.toReal) := by
  rw [posElog_def, ite_eq_right hxt.ne, ite_eq_right (not_le_of_gt hx1)]

/-- `PaperLib.MeasureTheory.posElog` is monotone on $[0, \infty]$. -/
theorem posElog_mono : Monotone posElog := fun x y hxy ↦ by
  by_cases hyt : y = ⊤; · simp [hyt]
  by_cases hx1 : x ≤ 1; · simp [posElog_of_le_one hx1]
  push Not at hx1
  have hxt : x < ⊤ := hxy.trans_lt (lt_top_iff_ne_top.mpr hyt)
  rw [posElog_of_one_lt_of_lt_top hx1 hxt,
    posElog_of_one_lt_of_lt_top (hx1.trans_le hxy) (lt_top_iff_ne_top.mpr hyt)]
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log
    (ENNReal.toReal_pos (zero_lt_one.trans hx1).ne' hxt.ne)
    ((ENNReal.toReal_le_toReal hxt.ne hyt).mpr hxy))

/-- Extended logarithmic ratio $\frac{\log x}{-\log r}$ in $[-\infty, \infty]$. -/
def logRatio (x : ℝ≥0∞) (r : ℝ) : EReal := elog x / ((-Real.log r : ℝ) : EReal)
theorem logRatio_def (x : ℝ≥0∞) (r : ℝ) :
    logRatio x r = elog x / ((-Real.log r : ℝ) : EReal) := by rfl

/-- Negated extended logarithmic ratio $\frac{-\log x}{-\log r}$ in $[-\infty, \infty]$. -/
def negLogRatio (x : ℝ≥0∞) (r : ℝ) : EReal := (-elog x) / ((-Real.log r : ℝ) : EReal)
theorem negLogRatio_def (x : ℝ≥0∞) (r : ℝ) :
    negLogRatio x r = (-elog x) / ((-Real.log r : ℝ) : EReal) := by rfl

/-- Iterated positive logarithmic ratio $\frac{\log(\log_+ x)}{-\log r}$ in $[-\infty, \infty]$. -/
def doubleLogRatio (x : ℝ≥0∞) (r : ℝ) : EReal := elog (posElog x) / ((-Real.log r : ℝ) : EReal)
theorem doubleLogRatio_def (x : ℝ≥0∞) (r : ℝ) :
    doubleLogRatio x r = elog (posElog x) / ((-Real.log r : ℝ) : EReal) := by rfl

/-- Stretched logarithmic ratio $\frac{\log |\log x|}{-\log r}$ in $[-\infty, \infty]$. -/
def stretchedLogRatio (x : ℝ≥0∞) (r : ℝ) : EReal := elog (absElog x) / ((-Real.log r : ℝ) : EReal)
theorem stretchedLogRatio_def (x : ℝ≥0∞) (r : ℝ) :
    stretchedLogRatio x r = elog (absElog x) / ((-Real.log r : ℝ) : EReal) := by rfl
private lemma neg_log_pos_of_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < -Real.log r :=
  neg_pos.mpr (Real.log_neg hr0 hr1)
theorem logRatio_of_pos_of_ne_top {x : ℝ≥0∞} {r : ℝ} (hx0 : x ≠ 0) (hxt : x ≠ ⊤)
    (_hr0 : 0 < r) (_hr1 : r < 1) :
    logRatio x r = ((Real.log x.toReal / (-Real.log r) : ℝ) : EReal) := by
  rw [logRatio_def, elog_of_pos_of_ne_top hx0 hxt, ← EReal.coe_div]
theorem negLogRatio_of_pos_of_ne_top {x : ℝ≥0∞} {r : ℝ} (hx0 : x ≠ 0) (hxt : x ≠ ⊤)
    (_hr0 : 0 < r) (_hr1 : r < 1) :
    negLogRatio x r = ((Real.log x.toReal / Real.log r : ℝ) : EReal) := by
  rw [negLogRatio_def, elog_of_pos_of_ne_top hx0 hxt, ← EReal.coe_neg, ← EReal.coe_div,
    neg_div_neg_eq]
theorem negLogRatio_ofReal {y r : ℝ} (hy : 0 < y) (hr0 : 0 < r) (hr1 : r < 1) :
    negLogRatio (ENNReal.ofReal y) r = ((Real.log y / Real.log r : ℝ) : EReal) := by
  rw [negLogRatio_of_pos_of_ne_top (ENNReal.ofReal_pos.mpr hy).ne' ENNReal.ofReal_ne_top hr0 hr1,
    ENNReal.toReal_ofReal hy.le]
theorem doubleLogRatio_of_one_lt_of_lt_top {x : ℝ≥0∞} {r : ℝ} (hx1 : 1 < x) (hxt : x < ⊤)
    (_hr0 : 0 < r) (_hr1 : r < 1) :
    doubleLogRatio x r = ((Real.log (Real.log x.toReal) / (-Real.log r) : ℝ) : EReal) := by
  have hlog : 0 < Real.log x.toReal :=
    Real.log_pos (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hxt.ne).mpr hx1)
  rw [doubleLogRatio_def, posElog_of_one_lt_of_lt_top hx1 hxt, elog_ofReal hlog, ← EReal.coe_div]
theorem stretchedLogRatio_of_pos_of_lt_one {x : ℝ≥0∞} {r : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (_hr0 : 0 < r) (_hr1 : r < 1) :
    stretchedLogRatio x r = ((Real.log (-Real.log x.toReal) / (-Real.log r) : ℝ) : EReal) := by
  have hxt : x ≠ ⊤ := (hx1.trans ENNReal.one_lt_top).ne
  have hxr : x.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).mpr hx1
  rw [stretchedLogRatio_def, absElog_of_pos_of_le_one hx0 hx1.le,
    elog_ofReal (neg_pos.mpr (Real.log_neg (ENNReal.toReal_pos hx0.ne' hxt) hxr)), ← EReal.coe_div]
theorem stretchedLogRatio_ofReal {y r : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    stretchedLogRatio (ENNReal.ofReal y) r =
      ((Real.log (-Real.log y) / (-Real.log r) : ℝ) : EReal) := by
  rw [stretchedLogRatio_of_pos_of_lt_one (ENNReal.ofReal_pos.mpr hy0)
    (ENNReal.ofReal_lt_one.mpr hy1) hr0 hr1, ENNReal.toReal_ofReal hy0.le]
theorem negLogRatio_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : negLogRatio 0 r = ⊤ := by
  rw [negLogRatio_def, elog_zero, EReal.neg_bot,
    EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr (neg_log_pos_of_Ioo hr0 hr1))
      (EReal.coe_ne_top _)]
@[simp] theorem negLogRatio_one (r : ℝ) : negLogRatio 1 r = 0 := by
  simp [negLogRatio_def, EReal.zero_div]
theorem stretchedLogRatio_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : stretchedLogRatio 0 r = ⊤ := by
  rw [stretchedLogRatio_def, absElog_zero, elog_top,
    EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr (neg_log_pos_of_Ioo hr0 hr1))
      (EReal.coe_ne_top _)]
theorem stretchedLogRatio_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : stretchedLogRatio 1 r = ⊥ := by
  rw [stretchedLogRatio_def, absElog_one, elog_zero,
    EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (neg_log_pos_of_Ioo hr0 hr1))
      (EReal.coe_ne_top _)]
theorem logRatio_mono {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Monotone (fun x ↦ logRatio x r) :=
  fun _ _ hxy ↦ EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (neg_log_pos_of_Ioo hr0 hr1).le) (elog_mono hxy)

/-- For $0 < r < 1$, `PaperLib.MeasureTheory.negLogRatio · r` is antitone. -/
theorem negLogRatio_anti {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Antitone (fun x ↦ negLogRatio x r) :=
  fun _ _ hxy ↦ EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (neg_log_pos_of_Ioo hr0 hr1).le)
    (EReal.neg_le_neg_iff.mpr (elog_mono hxy))
theorem doubleLogRatio_mono {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Monotone (fun x ↦ doubleLogRatio x r) := fun _ _ hxy ↦
  EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (neg_log_pos_of_Ioo hr0 hr1).le)
    (elog_mono (posElog_mono hxy))

/-- For $0 < r < 1$, `PaperLib.MeasureTheory.stretchedLogRatio · r` is antitone on $[0, 1]$. -/
theorem stretchedLogRatio_anti_of_le_one {x y : ℝ≥0∞} {r : ℝ} (hxy : x ≤ y) (hy : y ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) : stretchedLogRatio y r ≤ stretchedLogRatio x r :=
  EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (neg_log_pos_of_Ioo hr0 hr1).le)
    (elog_mono (absElog_antitone_of_le_one hxy hy))
theorem negLogRatio_nonneg_of_le_one {x : ℝ≥0∞} {r : ℝ} (hx : x ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ negLogRatio x r := by simpa [negLogRatio_one r] using negLogRatio_anti hr0 hr1 hx
theorem negLogRatio_le_coe_iff {x : ℝ≥0∞} {r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    negLogRatio x r ≤ (α : EReal) ↔ ENNReal.ofReal (r ^ α) ≤ x := by
  have hpos : (0 : EReal) < ((-Real.log r : ℝ) : EReal) :=
    EReal.coe_pos.mpr (neg_log_pos_of_Ioo hr0 hr1)
  rw [negLogRatio_def, EReal.div_le_iff_le_mul hpos (EReal.coe_ne_top _), ← EReal.coe_mul,
    EReal.neg_le, ← EReal.coe_neg, coe_le_elog_iff, Real.rpow_def_of_pos hr0,
    show -(-Real.log r * α) = Real.log r * α by ring]
theorem coe_le_negLogRatio_iff {x : ℝ≥0∞} {r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (α : EReal) ≤ negLogRatio x r ↔ x ≤ ENNReal.ofReal (r ^ α) := by
  have hpos : (0 : EReal) < ((-Real.log r : ℝ) : EReal) :=
    EReal.coe_pos.mpr (neg_log_pos_of_Ioo hr0 hr1)
  rw [negLogRatio_def, EReal.le_div_iff_mul_le hpos (EReal.coe_ne_top _), ← EReal.coe_mul,
    EReal.le_neg, ← EReal.coe_neg, elog_le_coe_iff, Real.rpow_def_of_pos hr0,
    show -(α * -Real.log r) = Real.log r * α by ring]
theorem stretchedLogRatio_le_coe_iff {x : ℝ≥0∞} {r α : ℝ} (hx1 : x ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    stretchedLogRatio x r ≤ (α : EReal) ↔ ENNReal.ofReal (Real.exp (-(r ^ (-α)))) ≤ x := by
  have hpos : (0 : EReal) < ((-Real.log r : ℝ) : EReal) :=
    EReal.coe_pos.mpr (neg_log_pos_of_Ioo hr0 hr1)
  rw [stretchedLogRatio_def, EReal.div_le_iff_le_mul hpos (EReal.coe_ne_top _), ← EReal.coe_mul,
    elog_le_coe_iff, absElog_le_ofReal_iff hx1 (Real.exp_pos _).le, Real.rpow_def_of_pos hr0,
    show -Real.log r * α = Real.log r * -α by ring]
theorem coe_le_stretchedLogRatio_iff {x : ℝ≥0∞} {r α : ℝ} (hx1 : x ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    (α : EReal) ≤ stretchedLogRatio x r ↔ x ≤ ENNReal.ofReal (Real.exp (-(r ^ (-α)))) := by
  have hpos : (0 : EReal) < ((-Real.log r : ℝ) : EReal) :=
    EReal.coe_pos.mpr (neg_log_pos_of_Ioo hr0 hr1)
  rw [stretchedLogRatio_def, EReal.le_div_iff_mul_le hpos (EReal.coe_ne_top _), ← EReal.coe_mul,
    coe_le_elog_iff, ofReal_le_absElog_iff hx1, Real.rpow_def_of_pos hr0,
    show α * -Real.log r = Real.log r * -α by ring]

end ExtendedLog

section Dimensions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Minimal ball measure $M_\mu(r) = \inf_{x \in \mathrm{supp}(\mu)} \mu(B(x, r))$. -/
def minBallMeasure (μ : Measure X) (r : ℝ) : ℝ≥0∞ := ⨅ x ∈ μ.support, μ (Metric.ball x r)
theorem minBallMeasure_def (μ : Measure X) (r : ℝ) :
    minBallMeasure μ r = ⨅ x ∈ μ.support, μ (Metric.ball x r) := by rfl
theorem minBallMeasure_le {μ : Measure X} {x : X} (hx : x ∈ μ.support) (r : ℝ) :
    minBallMeasure μ r ≤ μ (Metric.ball x r) := iInf₂_le x hx
theorem le_minBallMeasure {μ : Measure X} {r : ℝ} {c : ℝ≥0∞}
    (h : ∀ x ∈ μ.support, c ≤ μ (Metric.ball x r)) : c ≤ minBallMeasure μ r := le_iInf₂ h
theorem minBallMeasure_mono (μ : Measure X) : Monotone (minBallMeasure μ) :=
  fun _ _ h ↦ le_minBallMeasure fun _ hx ↦
    (minBallMeasure_le hx _).trans (measure_mono (Metric.ball_subset_ball h))
theorem minBallMeasure_le_measure_univ {μ : Measure X} (hsupp : μ.support.Nonempty) (r : ℝ) :
    minBallMeasure μ r ≤ μ Set.univ := by
  obtain ⟨x, hx⟩ := hsupp; exact (minBallMeasure_le hx r).trans (measure_mono (Set.subset_univ _))
theorem minBallMeasure_le_one (μ : Measure X) [IsProbabilityMeasure μ]
    (hsupp : μ.support.Nonempty) (r : ℝ) : minBallMeasure μ r ≤ 1 := by
  simpa [measure_univ] using minBallMeasure_le_measure_univ hsupp r

/-- Upper Minkowski dimension $\overline{\dim}_{\mathrm{M}}(\mu)$ of a measure $\mu$. -/
def upperMinkowskiDim (μ : Measure X) : EReal :=
  Filter.limsup (fun r ↦ negLogRatio (minBallMeasure μ r) r) (𝓝[>] 0)
theorem upperMinkowskiDim_def (μ : Measure X) :
    upperMinkowskiDim μ = Filter.limsup (fun r ↦ negLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) := by
  rfl

/-- Lower Minkowski dimension $\underline{\dim}_{\mathrm{M}}(\mu)$ of a measure $\mu$. -/
def lowerMinkowskiDim (μ : Measure X) : EReal :=
  Filter.liminf (fun r ↦ negLogRatio (minBallMeasure μ r) r) (𝓝[>] 0)
theorem lowerMinkowskiDim_def (μ : Measure X) :
    lowerMinkowskiDim μ = Filter.liminf (fun r ↦ negLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) := by
  rfl

/-- A measure $\mu$ has an exact Minkowski dimension when lower and upper dimensions coincide. -/
def HasMinkowskiDim (μ : Measure X) : Prop := lowerMinkowskiDim μ = upperMinkowskiDim μ
theorem hasMinkowskiDim_def (μ : Measure X) :
    HasMinkowskiDim μ = (lowerMinkowskiDim μ = upperMinkowskiDim μ) := by rfl
@[simp, grind =] theorem hasMinkowskiDim_iff (μ : Measure X) :
    HasMinkowskiDim μ ↔ lowerMinkowskiDim μ = upperMinkowskiDim μ := Iff.rfl

/-- The Minkowski dimension of $\mu$, defined as `PaperLib.MeasureTheory.upperMinkowskiDim μ`. -/
def minkowskiDim (μ : Measure X) : EReal := upperMinkowskiDim μ
theorem minkowskiDim_def (μ : Measure X) : minkowskiDim μ = upperMinkowskiDim μ := by rfl

/-- Upper stretched Minkowski dimension $\overline{\dim}_{\mathrm{M}}^{\mathrm{s}}(\mu)$. -/
def upperStretchedMinkowskiDim (μ : Measure X) : EReal :=
  Filter.limsup (fun r ↦ stretchedLogRatio (minBallMeasure μ r) r) (𝓝[>] 0)
theorem upperStretchedMinkowskiDim_def (μ : Measure X) :
    upperStretchedMinkowskiDim μ =
      Filter.limsup (fun r ↦ stretchedLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) := by rfl

/-- Lower stretched Minkowski dimension $\underline{\dim}_{\mathrm{M}}^{\mathrm{s}}(\mu)$. -/
def lowerStretchedMinkowskiDim (μ : Measure X) : EReal :=
  Filter.liminf (fun r ↦ stretchedLogRatio (minBallMeasure μ r) r) (𝓝[>] 0)
theorem lowerStretchedMinkowskiDim_def (μ : Measure X) :
    lowerStretchedMinkowskiDim μ =
      Filter.liminf (fun r ↦ stretchedLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) := by rfl

/-- A measure $\mu$ has an exact stretched Minkowski dimension when lower and upper stretched
Minkowski dimensions coincide. -/
def HasStretchedMinkowskiDim (μ : Measure X) : Prop :=
  lowerStretchedMinkowskiDim μ = upperStretchedMinkowskiDim μ
theorem hasStretchedMinkowskiDim_def (μ : Measure X) :
    HasStretchedMinkowskiDim μ = (lowerStretchedMinkowskiDim μ = upperStretchedMinkowskiDim μ) := by
  rfl
@[simp, grind =] theorem hasStretchedMinkowskiDim_iff (μ : Measure X) :
    HasStretchedMinkowskiDim μ ↔ lowerStretchedMinkowskiDim μ = upperStretchedMinkowskiDim μ :=
  Iff.rfl

/-- Stretched Minkowski dimension of $\mu$, defined via `upperStretchedMinkowskiDim μ`. -/
def stretchedMinkowskiDim (μ : Measure X) : EReal := upperStretchedMinkowskiDim μ
theorem stretchedMinkowskiDim_def (μ : Measure X) :
    stretchedMinkowskiDim μ = upperStretchedMinkowskiDim μ := by rfl
theorem lowerMinkowskiDim_le_upperMinkowskiDim (μ : Measure X) :
    lowerMinkowskiDim μ ≤ upperMinkowskiDim μ := Filter.liminf_le_limsup
theorem lowerStretchedMinkowskiDim_le_upperStretchedMinkowskiDim (μ : Measure X) :
    lowerStretchedMinkowskiDim μ ≤ upperStretchedMinkowskiDim μ := Filter.liminf_le_limsup

/-- For a probability measure with nonempty support, $\underline{\dim}_{\mathrm{M}}(\mu) \ge 0$. -/
theorem zero_le_lowerMinkowskiDim (μ : Measure X) [IsProbabilityMeasure μ]
    (hsupp : μ.support.Nonempty) : 0 ≤ lowerMinkowskiDim μ := by
  rw [lowerMinkowskiDim_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact negLogRatio_nonneg_of_le_one (minBallMeasure_le_one μ hsupp r) hr.1 hr.2
theorem zero_le_upperMinkowskiDim (μ : Measure X) [IsProbabilityMeasure μ]
    (hsupp : μ.support.Nonempty) : 0 ≤ upperMinkowskiDim μ :=
  (zero_le_lowerMinkowskiDim μ hsupp).trans (lowerMinkowskiDim_le_upperMinkowskiDim μ)

/-- If $\mu$ has an exact Minkowski dimension, the ratios converge to `minkowskiDim μ`. -/
theorem tendsto_negLogRatio_of_hasMinkowskiDim {μ : Measure X} (h : HasMinkowskiDim μ) :
    Filter.Tendsto (fun r ↦ negLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) (𝓝 (minkowskiDim μ)) :=
  tendsto_of_liminf_eq_limsup h rfl

/-- If the logarithmic ratios converge to $d$, then $\mu$ has exact Minkowski dimension. -/
theorem hasMinkowskiDim_of_tendsto {μ : Measure X} {d : EReal}
    (h : Filter.Tendsto (fun r ↦ negLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) (𝓝 d)) :
    HasMinkowskiDim μ := by
  rw [hasMinkowskiDim_iff, lowerMinkowskiDim_def, upperMinkowskiDim_def, h.liminf_eq, h.limsup_eq]
theorem minkowskiDim_eq_of_tendsto {μ : Measure X} {d : EReal}
    (h : Filter.Tendsto (fun r ↦ negLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) (𝓝 d)) :
    minkowskiDim μ = d := by rw [minkowskiDim_def, upperMinkowskiDim_def, h.limsup_eq]
theorem tendsto_stretchedLogRatio_of_hasStretchedMinkowskiDim {μ : Measure X}
    (h : HasStretchedMinkowskiDim μ) :
    Filter.Tendsto (fun r ↦ stretchedLogRatio (minBallMeasure μ r) r) (𝓝[>] 0)
      (𝓝 (stretchedMinkowskiDim μ)) := tendsto_of_liminf_eq_limsup h rfl
theorem hasStretchedMinkowskiDim_of_tendsto {μ : Measure X} {d : EReal}
    (h : Filter.Tendsto (fun r ↦ stretchedLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) (𝓝 d)) :
    HasStretchedMinkowskiDim μ := by
  rw [hasStretchedMinkowskiDim_iff, lowerStretchedMinkowskiDim_def,
    upperStretchedMinkowskiDim_def, h.liminf_eq, h.limsup_eq]
theorem stretchedMinkowskiDim_eq_of_tendsto {μ : Measure X} {d : EReal}
    (h : Filter.Tendsto (fun r ↦ stretchedLogRatio (minBallMeasure μ r) r) (𝓝[>] 0) (𝓝 d)) :
    stretchedMinkowskiDim μ = d := by
  rw [stretchedMinkowskiDim_def, upperStretchedMinkowskiDim_def, h.limsup_eq]

/-- If $\overline{\dim}_{\mathrm{M}}(\mu) < \alpha$, then eventually $M_\mu(r) \ge r^\alpha$. -/
theorem eventually_ofReal_rpow_le_minBallMeasure_of_upperMinkowskiDim_lt {μ : Measure X} {α : ℝ}
    (h : upperMinkowskiDim μ < (α : EReal)) :
    ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ α) ≤ minBallMeasure μ r := by
  filter_upwards [Filter.eventually_lt_of_limsup_lt h, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact (negLogRatio_le_coe_iff hIoo.1 hIoo.2).mp hr.le

/-- If eventually $M_\mu(r) \ge r^\alpha$, then $\overline{\dim}_{\mathrm{M}}(\mu) \le \alpha$. -/
theorem upperMinkowskiDim_le_of_eventually_ofReal_rpow_le {μ : Measure X} {α : ℝ}
    (h : ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ α) ≤ minBallMeasure μ r) :
    upperMinkowskiDim μ ≤ (α : EReal) := by
  rw [upperMinkowskiDim_def]; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact (negLogRatio_le_coe_iff hIoo.1 hIoo.2).mpr hr
theorem frequently_minBallMeasure_le_ofReal_rpow_of_lt_upperMinkowskiDim {μ : Measure X} {α : ℝ}
    (h : (α : EReal) < upperMinkowskiDim μ) :
    ∃ᶠ r in 𝓝[>] 0, minBallMeasure μ r ≤ ENNReal.ofReal (r ^ α) :=
  ((Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) h).and_eventually
    (Ioo_mem_nhdsGT zero_lt_one)).mono fun _ ⟨hr, hIoo⟩ ↦
    (coe_le_negLogRatio_iff hIoo.1 hIoo.2).mp hr.le
theorem le_upperMinkowskiDim_of_frequently_minBallMeasure_le {μ : Measure X} {α : ℝ}
    (h : ∃ᶠ r in 𝓝[>] 0, minBallMeasure μ r ≤ ENNReal.ofReal (r ^ α)) :
    (α : EReal) ≤ upperMinkowskiDim μ :=
  Filter.le_limsup_of_frequently_le ((h.and_eventually (Ioo_mem_nhdsGT zero_lt_one)).mono
    fun _ ⟨hr, hIoo⟩ ↦ (coe_le_negLogRatio_iff hIoo.1 hIoo.2).mpr hr) (by isBoundedDefault)
theorem eventually_minBallMeasure_le_ofReal_rpow_of_lt_lowerMinkowskiDim {μ : Measure X} {α : ℝ}
    (h : (α : EReal) < lowerMinkowskiDim μ) :
    ∀ᶠ r in 𝓝[>] 0, minBallMeasure μ r ≤ ENNReal.ofReal (r ^ α) := by
  filter_upwards [Filter.eventually_lt_of_lt_liminf h, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact (coe_le_negLogRatio_iff hIoo.1 hIoo.2).mp hr.le
theorem le_lowerMinkowskiDim_of_eventually_minBallMeasure_le {μ : Measure X} {α : ℝ}
    (h : ∀ᶠ r in 𝓝[>] 0, minBallMeasure μ r ≤ ENNReal.ofReal (r ^ α)) :
    (α : EReal) ≤ lowerMinkowskiDim μ := by
  rw [lowerMinkowskiDim_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact (coe_le_negLogRatio_iff hIoo.1 hIoo.2).mpr hr
theorem frequently_ofReal_rpow_le_minBallMeasure_of_lowerMinkowskiDim_lt {μ : Measure X} {α : ℝ}
    (h : lowerMinkowskiDim μ < (α : EReal)) :
    ∃ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ α) ≤ minBallMeasure μ r :=
  ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) h).and_eventually
    (Ioo_mem_nhdsGT zero_lt_one)).mono fun _ ⟨hr, hIoo⟩ ↦
    (negLogRatio_le_coe_iff hIoo.1 hIoo.2).mp hr.le
theorem lowerMinkowskiDim_le_of_frequently_ofReal_rpow_le {μ : Measure X} {α : ℝ}
    (h : ∃ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ α) ≤ minBallMeasure μ r) :
    lowerMinkowskiDim μ ≤ (α : EReal) :=
  Filter.liminf_le_of_frequently_le ((h.and_eventually (Ioo_mem_nhdsGT zero_lt_one)).mono
    fun _ ⟨hr, hIoo⟩ ↦ (negLogRatio_le_coe_iff hIoo.1 hIoo.2).mpr hr) (by isBoundedDefault)

/-- If $\overline{\dim}_{\mathrm{M}}^{\mathrm{s}}(\mu) < \alpha$, then eventually
$M_\mu(r) \ge \exp(-r^{-\alpha})$. -/
theorem eventually_exp_neg_rpow_le_minBallMeasure_of_upperStretchedMinkowskiDim_lt
    {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : μ.support.Nonempty) {α : ℝ}
    (h : upperStretchedMinkowskiDim μ < (α : EReal)) :
    ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (Real.exp (-(r ^ (-α)))) ≤ minBallMeasure μ r := by
  filter_upwards [Filter.eventually_lt_of_limsup_lt h, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact (stretchedLogRatio_le_coe_iff (minBallMeasure_le_one μ hsupp r) hIoo.1 hIoo.2).mp hr.le

/-- If eventually $M_\mu(r) \ge \exp(-r^{-\alpha})$, then
$\overline{\dim}_{\mathrm{M}}^{\mathrm{s}}(\mu) \le \alpha$. -/
theorem upperStretchedMinkowskiDim_le_of_eventually_exp_neg_rpow_le
    {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : μ.support.Nonempty) {α : ℝ}
    (h : ∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (Real.exp (-(r ^ (-α)))) ≤ minBallMeasure μ r) :
    upperStretchedMinkowskiDim μ ≤ (α : EReal) := by
  rw [upperStretchedMinkowskiDim_def]; refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact (stretchedLogRatio_le_coe_iff (minBallMeasure_le_one μ hsupp r) hIoo.1 hIoo.2).mpr hr
theorem eventually_minBallMeasure_le_exp_neg_rpow_of_lt_lowerStretchedMinkowskiDim
    {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : μ.support.Nonempty) {α : ℝ}
    (h : (α : EReal) < lowerStretchedMinkowskiDim μ) :
    ∀ᶠ r in 𝓝[>] 0, minBallMeasure μ r ≤ ENNReal.ofReal (Real.exp (-(r ^ (-α)))) := by
  filter_upwards [Filter.eventually_lt_of_lt_liminf h, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact (coe_le_stretchedLogRatio_iff (minBallMeasure_le_one μ hsupp r) hIoo.1 hIoo.2).mp hr.le
theorem le_lowerStretchedMinkowskiDim_of_eventually_minBallMeasure_le_exp_neg_rpow
    {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : μ.support.Nonempty) {α : ℝ}
    (h : ∀ᶠ r in 𝓝[>] 0, minBallMeasure μ r ≤ ENNReal.ofReal (Real.exp (-(r ^ (-α))))) :
    (α : EReal) ≤ lowerStretchedMinkowskiDim μ := by
  rw [lowerStretchedMinkowskiDim_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact (coe_le_stretchedLogRatio_iff (minBallMeasure_le_one μ hsupp r) hIoo.1 hIoo.2).mpr hr
private lemma tendsto_stretchedLogRatio_rpow_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun r ↦ stretchedLogRatio (ENNReal.ofReal (r ^ α)) r) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Filter.Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[>] 0) Filter.atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have h1 : Filter.Tendsto (fun r : ℝ ↦ Real.log α / (-Real.log r)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hneg
  have h2 : Filter.Tendsto (fun r : ℝ ↦ Real.log (-Real.log r) / (-Real.log r)) (𝓝[>] 0) (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hneg
  have hreal : Filter.Tendsto
      (fun r : ℝ ↦ Real.log α / (-Real.log r) + Real.log (-Real.log r) / (-Real.log r))
      (𝓝[>] 0) (𝓝 0) := by have := h1.add h2; rwa [add_zero] at this
  refine (EReal.tendsto_coe.mpr hreal).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [stretchedLogRatio_ofReal (Real.rpow_pos_of_pos hr.1 α) (Real.rpow_lt_one hr.1.le hr.2 hα)
    hr.1 hr.2, Real.log_rpow hr.1, show -(α * Real.log r) = α * (-Real.log r) by ring,
    Real.log_mul hα.ne' (neg_log_pos_of_Ioo hr.1 hr.2).ne', add_div]
theorem upperStretchedMinkowskiDim_le_zero_of_upperMinkowskiDim_lt_top
    {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : μ.support.Nonempty)
    (hfin : upperMinkowskiDim μ < ⊤) : upperStretchedMinkowskiDim μ ≤ 0 := by
  have h0 : 0 ≤ upperMinkowskiDim μ := zero_le_upperMinkowskiDim μ hsupp
  let α : ℝ := (upperMinkowskiDim μ).toReal + 1
  have hα_pos : 0 < α := by dsimp [α]; linarith [EReal.toReal_nonneg h0]
  have hlt : upperMinkowskiDim μ < (α : EReal) := by
    rw [← EReal.coe_toReal hfin.ne (ne_bot_of_le_ne_bot EReal.zero_ne_bot h0)]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
  rw [upperStretchedMinkowskiDim_def, ← (tendsto_stretchedLogRatio_rpow_zero hα_pos).limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_ofReal_rpow_le_minBallMeasure_of_upperMinkowskiDim_lt hlt,
    Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact stretchedLogRatio_anti_of_le_one hr (minBallMeasure_le_one μ hsupp r) hIoo.1 hIoo.2
theorem zero_le_lowerStretchedMinkowskiDim_of_pos_lowerMinkowskiDim
    {μ : Measure X} (hpos : 0 < lowerMinkowskiDim μ) : 0 ≤ lowerStretchedMinkowskiDim μ := by
  obtain ⟨α, hα0, hα⟩ := EReal.exists_between_coe_real hpos
  have hα_pos : 0 < α := EReal.coe_pos.mp hα0
  rw [lowerStretchedMinkowskiDim_def, ← (tendsto_stretchedLogRatio_rpow_zero hα_pos).liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_minBallMeasure_le_ofReal_rpow_of_lt_lowerMinkowskiDim hα,
    Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  exact stretchedLogRatio_anti_of_le_one hr
    (ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one hIoo.1.le hIoo.2 hα_pos)).le hIoo.1 hIoo.2

/-- Any probability measure with nonempty support, $0 < \underline{\dim}_{\mathrm{M}}(\mu)$, and
$\overline{\dim}_{\mathrm{M}}(\mu) < \infty$ has exact stretched Minkowski dimension $0$. -/
theorem stretchedMinkowskiDim_eq_zero_of_pos_of_lt_top
    {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : μ.support.Nonempty)
    (hpos : 0 < lowerMinkowskiDim μ) (hfin : upperMinkowskiDim μ < ⊤) :
    HasStretchedMinkowskiDim μ ∧ stretchedMinkowskiDim μ = 0 := by
  have hle := upperStretchedMinkowskiDim_le_zero_of_upperMinkowskiDim_lt_top hsupp hfin
  have hge := zero_le_lowerStretchedMinkowskiDim_of_pos_lowerMinkowskiDim hpos
  have hmid := lowerStretchedMinkowskiDim_le_upperStretchedMinkowskiDim μ
  have hup : upperStretchedMinkowskiDim μ = 0 := le_antisymm hle (hge.trans hmid)
  have hlo : lowerStretchedMinkowskiDim μ = 0 := le_antisymm (hmid.trans hle) hge
  exact ⟨by rw [hasStretchedMinkowskiDim_iff, hlo, hup], by rw [stretchedMinkowskiDim_def, hup]⟩

end Dimensions

section DiscretizationAndScaling

private lemma ereal_le_of_forall_coe_gt {x y : EReal}
    (h : ∀ b : ℝ, y < (b : EReal) → x ≤ (b : EReal)) : x ≤ y := by
  induction y with
  | bot =>
    by_contra hne
    obtain ⟨b, _, hbx⟩ := EReal.exists_between_coe_real
      (bot_lt_iff_ne_bot.mpr fun hx ↦ hne (hx ▸ le_rfl))
    exact (h b (EReal.bot_lt_coe b)).not_gt hbx
  | top => exact le_top
  | coe r =>
    by_contra hlt; push Not at hlt
    obtain ⟨b, hrb, hbx⟩ := EReal.exists_between_coe_real hlt; exact (h b hrb).not_gt hbx
private lemma ereal_le_of_forall_coe_lt {x y : EReal}
    (h : ∀ a : ℝ, (a : EReal) < x → (a : EReal) ≤ y) : x ≤ y := by
  rw [← EReal.neg_le_neg_iff]; refine ereal_le_of_forall_coe_gt fun b hb ↦ ?_
  rw [EReal.neg_lt_comm, ← EReal.coe_neg] at hb
  have h1 := h (-b) hb; rwa [← EReal.neg_le_neg_iff, EReal.coe_neg, neg_neg] at h1
private lemma ereal_div_eq_mul_ratio (x : EReal) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x / (a : EReal) = (x / (b : EReal)) * ((b / a : ℝ) : EReal) := by
  have hba : 0 < b / a := div_pos hb ha
  induction x with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top _),
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _),
      EReal.bot_mul_of_pos (EReal.coe_pos.mpr hba)]
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top _),
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _),
      EReal.top_mul_of_pos (EReal.coe_pos.mpr hba)]
  | coe y =>
    rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul]; congr 1; field_simp [ha.ne', hb.ne']
private lemma ereal_add_coe_div (x : EReal) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    (x + (c : EReal)) / (d : EReal) = x / (d : EReal) + ((c / d : ℝ) : EReal) := by
  induction x with
  | bot =>
    rw [EReal.bot_add, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hd) (EReal.coe_ne_top _),
      EReal.bot_add]
  | top =>
    rw [EReal.top_add_coe, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hd) (EReal.coe_ne_top _),
      EReal.top_add_coe]
  | coe y => rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add, add_div]
private lemma limsup_add_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot]
    {u v : α → EReal} (hv : Filter.Tendsto v l (𝓝 0)) :
    Filter.limsup (fun x ↦ u x + v x) l = Filter.limsup u l := by
  have h1 : Filter.limsup (u + v) l ≤ Filter.limsup u l := by
    have hsup := EReal.limsup_add_le (u := u) (v := v) (f := l)
      (.inr (by rw [hv.limsup_eq]; exact EReal.zero_ne_top))
      (.inr (by rw [hv.limsup_eq]; exact EReal.zero_ne_bot))
    simpa [hv.limsup_eq] using hsup
  have h2 : Filter.limsup u l ≤ Filter.limsup (u + v) l := by
    simpa [hv.liminf_eq] using EReal.le_limsup_add (u := u) (v := v) (f := l)
  exact le_antisymm h1 h2
private lemma liminf_add_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot]
    {u v : α → EReal} (hv : Filter.Tendsto v l (𝓝 0)) :
    Filter.liminf (fun x ↦ u x + v x) l = Filter.liminf u l := by
  have h1 : Filter.liminf u l ≤ Filter.liminf (u + v) l := by
    simpa [hv.liminf_eq] using EReal.le_liminf_add (u := u) (v := v) (f := l)
  have h2 : Filter.liminf (u + v) l ≤ Filter.liminf u l := by
    have hle := EReal.liminf_add_le (u := v) (v := u) (f := l)
      (.inl (by rw [hv.limsup_eq]; exact EReal.zero_ne_bot))
      (.inl (by rw [hv.limsup_eq]; exact EReal.zero_ne_top))
    simpa [hv.limsup_eq, add_comm] using hle
  exact le_antisymm h2 h1
private lemma limsup_mul_tendsto_one_le {α : Type*} {l : Filter α}
    {u : α → EReal} {v : α → ℝ} (hv : Filter.Tendsto v l (𝓝 1)) :
    Filter.limsup (fun x ↦ u x * (v x : EReal)) l ≤ Filter.limsup u l := by
  refine ereal_le_of_forall_coe_gt fun β hβ ↦ ?_
  obtain ⟨β', hβ'u, hβ'lt⟩ := EReal.exists_between_coe_real hβ
  rw [EReal.coe_lt_coe_iff] at hβ'lt
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  rcases lt_trichotomy β' 0 with hneg | rfl | hpos
  · by_cases hβpos : 0 ≤ β
    · filter_upwards [Filter.eventually_lt_of_limsup_lt hβ'u,
        hv.eventually (Ioi_mem_nhds zero_lt_one)] with x hxu hxv
      exact (EReal.mul_nonpos_iff.mpr
        (.inr ⟨hxu.le.trans (EReal.coe_nonpos.mpr hneg.le), EReal.coe_nonneg.mpr hxv.le⟩)).trans
        (EReal.coe_nonneg.mpr hβpos)
    · push Not at hβpos
      filter_upwards [Filter.eventually_lt_of_limsup_lt hβ'u,
        hv.eventually (Ioi_mem_nhds ((div_lt_one_of_neg hneg).mpr hβ'lt))] with x hxu hxv
      calc u x * (v x : EReal)
          ≤ (β' : EReal) * (v x : EReal) := mul_le_mul_of_nonneg_right hxu.le
            (EReal.coe_nonneg.mpr ((div_pos_of_neg_of_neg hβpos hneg).trans hxv).le)
        _ ≤ (β' : EReal) * ((β / β' : ℝ) : EReal) := by
            rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            exact mul_le_mul_of_nonpos_left hxv.le hneg.le
        _ = (β : EReal) := by rw [← EReal.coe_mul, mul_div_cancel₀ β hneg.ne]
  · filter_upwards [Filter.eventually_lt_of_limsup_lt hβ'u,
      hv.eventually (Ioi_mem_nhds zero_lt_one)] with x hxu hxv
    exact (EReal.mul_nonpos_iff.mpr (.inr ⟨hxu.le, EReal.coe_nonneg.mpr hxv.le⟩)).trans
      (EReal.coe_nonneg.mpr hβ'lt.le)
  · filter_upwards [Filter.eventually_lt_of_limsup_lt hβ'u,
      hv.eventually (Ioo_mem_nhds zero_lt_one ((one_lt_div hpos).mpr hβ'lt))] with x hxu hxv
    calc u x * (v x : EReal)
        ≤ (β' : EReal) * (v x : EReal) :=
          mul_le_mul_of_nonneg_right hxu.le (EReal.coe_nonneg.mpr hxv.1.le)
      _ ≤ (β' : EReal) * ((β / β' : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
          exact mul_le_mul_of_nonneg_left hxv.2.le hpos.le
      _ = (β : EReal) := by rw [← EReal.coe_mul, mul_div_cancel₀ β hpos.ne']
private lemma limsup_mul_tendsto_one {α : Type*} {l : Filter α}
    {u : α → EReal} {v : α → ℝ} (hv : Filter.Tendsto v l (𝓝 1)) :
    Filter.limsup (fun x ↦ u x * (v x : EReal)) l = Filter.limsup u l := by
  refine le_antisymm (limsup_mul_tendsto_one_le hv) ?_
  have hcongr : (fun x ↦ u x * (v x : EReal) * (((v x)⁻¹ : ℝ) : EReal)) =ᶠ[l] u := by
    filter_upwards [hv.eventually (Ioi_mem_nhds zero_lt_one)] with x hxv
    rw [mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hxv.ne', EReal.coe_one, mul_one]
  exact (Filter.limsup_congr hcongr.symm).trans_le
    (limsup_mul_tendsto_one_le (by simpa using hv.inv₀ one_ne_zero))
private lemma liminf_mul_tendsto_one {α : Type*} {l : Filter α}
    {u : α → EReal} {v : α → ℝ} (hv : Filter.Tendsto v l (𝓝 1)) :
    Filter.liminf (fun x ↦ u x * (v x : EReal)) l = Filter.liminf u l := by
  have hneg : Filter.limsup (fun x ↦ (-u x) * (v x : EReal)) l =
      Filter.limsup (fun x ↦ -u x) l := limsup_mul_tendsto_one hv
  have h1 : (fun x ↦ (-u x) * (v x : EReal)) = -(fun x ↦ u x * (v x : EReal)) := by ext x; simp
  rw [h1, EReal.limsup_neg, show (fun x ↦ -u x) = -u from rfl, EReal.limsup_neg] at hneg
  exact neg_inj.mp hneg
private lemma exists_bracket_seq {r : ℕ → ℝ} (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    {M : ℕ} {t : ℝ} (ht0 : 0 < t) (htM : t < r M) : ∃ n ≥ M, r (n + 1) ≤ t ∧ t < r n := by
  classical
  have hex : ∃ k : ℕ, r (M + k) ≤ t := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hr_zero.eventually (gt_mem_nhds ht0))
    exact ⟨N, (hN (M + N) (Nat.le_add_left N M)).le⟩
  have hk_spec : r (M + Nat.find hex) ≤ t := Nat.find_spec hex
  have hk_ne : Nat.find hex ≠ 0 := fun hk0 ↦ htM.not_ge (by simpa [hk0] using hk_spec)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  exact ⟨M + m, Nat.le_add_right M m, by simpa [hm, Nat.add_assoc] using hk_spec,
    lt_of_not_ge (Nat.find_min hex (by omega))⟩
private lemma bracket_div_negLog_bounds {g : ℝ → EReal} {δ : ℝ} (hδ1 : δ ≤ 1)
    (hg : AntitoneOn g (Set.Ioo 0 δ)) (hg0 : ∀ t ∈ Set.Ioo 0 δ, 0 ≤ g t)
    {a t b : ℝ} (ha0 : 0 < a) (hat : a ≤ t) (htb : t < b) (hbδ : b < δ) :
    (g b / ((-Real.log b : ℝ) : EReal)) * (((-Real.log b) / (-Real.log a) : ℝ) : EReal) ≤
        g t / ((-Real.log t : ℝ) : EReal) ∧
      g t / ((-Real.log t : ℝ) : EReal) ≤
        (g a / ((-Real.log a : ℝ) : EReal)) * ((Real.log a / Real.log b : ℝ) : EReal) := by
  have ht0 : 0 < t := ha0.trans_le hat
  have hb0 : 0 < b := ht0.trans htb
  have haδ : a < δ := (hat.trans_lt htb).trans hbδ
  have htδ : t < δ := htb.trans hbδ
  have hlog_a : 0 < -Real.log a := neg_log_pos_of_Ioo ha0 (haδ.trans_le hδ1)
  have hlog_t : 0 < -Real.log t := neg_log_pos_of_Ioo ht0 (htδ.trans_le hδ1)
  have hlog_b : 0 < -Real.log b := neg_log_pos_of_Ioo hb0 (hbδ.trans_le hδ1)
  constructor
  · rw [← ereal_div_eq_mul_ratio (g b) hlog_a hlog_b]
    calc g b / ((-Real.log a : ℝ) : EReal)
        ≤ g b / ((-Real.log t : ℝ) : EReal) := by
          rw [EReal.div_eq_inv_mul, EReal.div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right
            (EReal.inv_strictAntiOn.antitoneOn (EReal.coe_pos.mpr hlog_t) (EReal.coe_pos.mpr hlog_a)
              (EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log ha0 hat)))) (hg0 _ ⟨hb0, hbδ⟩)
      _ ≤ g t / ((-Real.log t : ℝ) : EReal) :=
          EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hlog_t.le)
            (hg ⟨ht0, htδ⟩ ⟨hb0, hbδ⟩ htb.le)
  · rw [← neg_div_neg_eq (Real.log a) (Real.log b), ← ereal_div_eq_mul_ratio (g a) hlog_b hlog_a]
    calc g t / ((-Real.log t : ℝ) : EReal)
        ≤ g a / ((-Real.log t : ℝ) : EReal) :=
          EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hlog_t.le)
            (hg ⟨ha0, haδ⟩ ⟨ht0, htδ⟩ hat)
      _ ≤ g a / ((-Real.log b : ℝ) : EReal) := by
          rw [EReal.div_eq_inv_mul, EReal.div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right
            (EReal.inv_strictAntiOn.antitoneOn (EReal.coe_pos.mpr hlog_b) (EReal.coe_pos.mpr hlog_t)
              (EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log ht0 htb.le))))
            (hg0 _ ⟨ha0, haδ⟩)
private lemma div_negLog_eq_seq_of_nonneg {g : ℝ → EReal} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hg : AntitoneOn g (Set.Ioo 0 δ)) (hg0 : ∀ t ∈ Set.Ioo 0 δ, 0 ≤ g t)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_log : Filter.Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) Filter.atTop (𝓝 1)) :
    (Filter.limsup (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) =
        Filter.limsup (fun n ↦ g (r n) / ((-Real.log (r n) : ℝ) : EReal)) Filter.atTop) ∧
      (Filter.liminf (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) =
        Filter.liminf (fun n ↦ g (r n) / ((-Real.log (r n) : ℝ) : EReal)) Filter.atTop) := by
  let F : ℝ → EReal := fun t ↦ g t / ((-Real.log t : ℝ) : EReal)
  have hr_gt : Filter.Tendsto r Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_zero
      (Filter.Eventually.of_forall hr_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hr_zero.eventually (gt_mem_nhds hδ))
  constructor
  · refine le_antisymm ?_ (hr_gt.limsup_comp_le_limsup (u := F))
    have hF_nonneg : ∀ᶠ n in Filter.atTop, 0 ≤ F (r n) :=
      Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ EReal.div_nonneg (hg0 _ ⟨hr_pos n, hN₀ n hn⟩)
        (EReal.coe_nonneg.mpr (neg_log_pos_of_Ioo (hr_pos n) ((hN₀ n hn).trans_le hδ1)).le)⟩
    have hL_nonneg : 0 ≤ Filter.limsup (fun n ↦ F (r n)) Filter.atTop :=
      Filter.le_limsup_of_frequently_le hF_nonneg.frequently (by isBoundedDefault)
    refine ereal_le_of_forall_coe_gt fun β hβ ↦ ?_
    obtain ⟨β', hβ'L, hβ'lt⟩ := EReal.exists_between_coe_real hβ
    rw [EReal.coe_lt_coe_iff] at hβ'lt
    have hβ'pos : 0 < β' := EReal.coe_pos.mp (hL_nonneg.trans_lt hβ'L)
    obtain ⟨M₁, hM₁⟩ :=
      Filter.eventually_atTop.mp (hr_log.eventually (gt_mem_nhds ((one_lt_div hβ'pos).mpr hβ'lt)))
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hβ'L)
    let M := max N₀ (max M₁ M₂)
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (hr_pos M)] with t ht
    obtain ⟨n, hnM, hle, hlt⟩ := exists_bracket_seq hr_zero ht.1 ht.2
    have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hnM
    have hM₁n : Real.log (r (n + 1)) / Real.log (r n) < β / β' :=
      hM₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hnM)
    have hM₂n : F (r (n + 1)) < (β' : EReal) :=
      hM₂ (n + 1) ((((le_max_right _ _).trans (le_max_right _ _)).trans hnM).trans (Nat.le_succ n))
    have hrn1_lt : r (n + 1) < δ := hN₀ (n + 1) (hnN₀.trans (Nat.le_succ n))
    have hrat_pos : 0 ≤ Real.log (r (n + 1)) / Real.log (r n) := by
      rw [← neg_div_neg_eq]
      exact div_nonneg (neg_log_pos_of_Ioo (hr_pos (n + 1)) (hrn1_lt.trans_le hδ1)).le
        (neg_log_pos_of_Ioo (hr_pos n) ((hN₀ n hnN₀).trans_le hδ1)).le
    calc F t
        ≤ F (r (n + 1)) * ((Real.log (r (n + 1)) / Real.log (r n) : ℝ) : EReal) :=
          (bracket_div_negLog_bounds hδ1 hg hg0 (hr_pos (n + 1)) hle hlt (hN₀ n hnN₀)).2
      _ ≤ (β' : EReal) * ((Real.log (r (n + 1)) / Real.log (r n) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_right hM₂n.le (EReal.coe_nonneg.mpr hrat_pos)
      _ ≤ (β' : EReal) * ((β / β' : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mpr hM₁n.le)
            (EReal.coe_nonneg.mpr hβ'pos.le)
      _ = (β : EReal) := by rw [← EReal.coe_mul, mul_div_cancel₀ β hβ'pos.ne']
  · refine le_antisymm (hr_gt.liminf_le_liminf_comp (u := F)) ?_
    have hL_nonneg : 0 ≤ Filter.liminf F (𝓝[>] 0) :=
      Filter.le_liminf_of_le (by isBoundedDefault) <| by
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        exact EReal.div_nonneg (hg0 t ht)
          (EReal.coe_nonneg.mpr (neg_log_pos_of_Ioo ht.1 (ht.2.trans_le hδ1)).le)
    refine ereal_le_of_forall_coe_lt fun α hα ↦ ?_
    by_cases hα0 : α ≤ 0; · exact (EReal.coe_nonpos.mpr hα0).trans hL_nonneg
    push Not at hα0
    obtain ⟨α', hαlt, hα'L⟩ := EReal.exists_between_coe_real hα
    rw [EReal.coe_lt_coe_iff] at hαlt
    have hα'pos : 0 < α' := hα0.trans hαlt
    obtain ⟨M₁, hM₁⟩ :=
      Filter.eventually_atTop.mp (hr_log.eventually (gt_mem_nhds ((one_lt_div hα0).mpr hαlt)))
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hα'L)
    let M := max N₀ (max M₁ M₂)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (hr_pos M)] with t ht
    obtain ⟨n, hnM, hle, hlt⟩ := exists_bracket_seq hr_zero ht.1 ht.2
    have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hnM
    have hM₁n : Real.log (r (n + 1)) / Real.log (r n) < α' / α :=
      hM₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hnM)
    have hM₂n : (α' : EReal) < F (r n) :=
      hM₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hnM)
    have hlog_n : 0 < -Real.log (r n) := neg_log_pos_of_Ioo (hr_pos n) ((hN₀ n hnN₀).trans_le hδ1)
    have hlog_n1 : 0 < -Real.log (r (n + 1)) :=
      neg_log_pos_of_Ioo (hr_pos (n + 1)) ((hN₀ (n + 1) (hnN₀.trans (Nat.le_succ n))).trans_le hδ1)
    have hinv_le : α / α' ≤ (-Real.log (r n)) / (-Real.log (r (n + 1))) := by
      rw [neg_div_neg_eq]
      have h1 := inv_strictAnti₀ (by rw [← neg_div_neg_eq]; exact div_pos hlog_n1 hlog_n) hM₁n
      rw [inv_div, inv_div] at h1; exact h1.le
    calc (α : EReal)
        = (α' : EReal) * ((α / α' : ℝ) : EReal) := by
          rw [← EReal.coe_mul, mul_div_cancel₀ α hα'pos.ne']
      _ ≤ F (r n) * ((α / α' : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_right hM₂n.le (EReal.coe_nonneg.mpr (div_nonneg hα0.le hα'pos.le))
      _ ≤ F (r n) * (((-Real.log (r n)) / (-Real.log (r (n + 1))) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mpr hinv_le)
            ((EReal.coe_nonneg.mpr hα'pos.le).trans hM₂n.le)
      _ ≤ F t := (bracket_div_negLog_bounds hδ1 hg hg0 (hr_pos (n + 1)) hle hlt (hN₀ n hnN₀)).1
private lemma antitone_shift_discretization {g : ℝ → EReal} {δ : ℝ} (hδ : 0 < δ)
    (hg : AntitoneOn g (Set.Ioo 0 δ)) {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_log : Filter.Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) Filter.atTop (𝓝 1)) :
    (Filter.limsup (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) =
        Filter.limsup (fun n ↦ g (r n) / ((-Real.log (r n) : ℝ) : EReal)) Filter.atTop) ∧
      (Filter.liminf (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) =
        Filter.liminf (fun n ↦ g (r n) / ((-Real.log (r n) : ℝ) : EReal)) Filter.atTop) := by
  have hr_gt : Filter.Tendsto r Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_zero
      (Filter.Eventually.of_forall hr_pos)
  by_cases hall : ∀ t ∈ Set.Ioo 0 δ, g t = ⊥
  · have h1 : (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) =ᶠ[𝓝[>] 0] fun _ ↦ ⊥ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)] with t ht
      rw [hall t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (neg_log_pos_of_Ioo ht.1 (ht.2.trans_le (min_le_right _ _))))
        (EReal.coe_ne_top _)]
    have h2 := hr_gt.eventually h1
    exact ⟨by rw [Filter.limsup_congr h1, Filter.limsup_congr h2, Filter.limsup_const,
        Filter.limsup_const],
      by rw [Filter.liminf_congr h1, Filter.liminf_congr h2, Filter.liminf_const,
        Filter.liminf_const]⟩
  push Not at hall; obtain ⟨t₀, ht₀, hgt₀⟩ := hall
  by_cases htop : g t₀ = ⊤
  · have h1 : (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) =ᶠ[𝓝[>] 0] fun _ ↦ ⊤ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min ht₀.1 zero_lt_one)] with t ht
      have htt₀ : t < t₀ := ht.2.trans_le (min_le_left _ _)
      have hgt : g t = ⊤ := top_unique (htop ▸ hg ⟨ht.1, htt₀.trans ht₀.2⟩ ht₀ htt₀.le)
      rw [hgt, EReal.top_div_of_pos_ne_top
        (EReal.coe_pos.mpr (neg_log_pos_of_Ioo ht.1 (ht.2.trans_le (min_le_right _ _))))
        (EReal.coe_ne_top _)]
    have h2 := hr_gt.eventually h1
    exact ⟨by rw [Filter.limsup_congr h1, Filter.limsup_congr h2, Filter.limsup_const,
        Filter.limsup_const],
      by rw [Filter.liminf_congr h1, Filter.liminf_congr h2, Filter.liminf_const,
        Filter.liminf_const]⟩
  let c : ℝ := -(g t₀).toReal
  let h : ℝ → EReal := fun t ↦ g t + (c : EReal)
  have hgt₀_eq : g t₀ = ((g t₀).toReal : EReal) := (EReal.coe_toReal htop hgt₀).symm
  have hh_anti : AntitoneOn h (Set.Ioo 0 (min t₀ 1)) := fun a ha b hb hab ↦
    add_le_add_left (hg ⟨ha.1, ha.2.trans_le ((min_le_left _ _).trans ht₀.2.le)⟩
      ⟨hb.1, hb.2.trans_le ((min_le_left _ _).trans ht₀.2.le)⟩ hab) _
  have hh_nonneg : ∀ t ∈ Set.Ioo 0 (min t₀ 1), 0 ≤ h t := fun t ht ↦ by
    have hle := hg ⟨ht.1, (ht.2.trans_le (min_le_left _ _)).trans ht₀.2⟩ ht₀
      (ht.2.trans_le (min_le_left _ _)).le
    exact (show g t₀ + (c : EReal) = 0 by rw [hgt₀_eq, ← EReal.coe_add]; simp [c]) ▸
      add_le_add_left hle _
  have hv_nhds : Filter.Tendsto (fun t : ℝ ↦ ((c / (-Real.log t) : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) :=
    EReal.tendsto_coe.mpr
      (tendsto_const_nhds.div_atTop (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero))
  have hv_seq : Filter.Tendsto (fun n : ℕ ↦ ((c / (-Real.log (r n)) : ℝ) : EReal))
      Filter.atTop (𝓝 0) := hv_nhds.comp hr_gt
  have hcongr : (fun t ↦ h t / ((-Real.log t : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
      fun t ↦ g t / ((-Real.log t : ℝ) : EReal) + ((c / (-Real.log t) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact ereal_add_coe_div (g t) c (neg_log_pos_of_Ioo ht.1 ht.2)
  have hcongr_seq : (fun n ↦ h (r n) / ((-Real.log (r n) : ℝ) : EReal)) =ᶠ[Filter.atTop]
      fun n ↦ g (r n) / ((-Real.log (r n) : ℝ) : EReal) + ((c / (-Real.log (r n)) : ℝ) : EReal) :=
    hr_gt.eventually hcongr
  have hmain := div_negLog_eq_seq_of_nonneg (lt_min ht₀.1 zero_lt_one) (min_le_right _ _)
    hh_anti hh_nonneg hr_pos hr_zero hr_log
  exact ⟨by rw [← limsup_add_tendsto_zero hv_nhds, ← Filter.limsup_congr hcongr,
      ← limsup_add_tendsto_zero hv_seq, ← Filter.limsup_congr hcongr_seq, hmain.1],
    by rw [← liminf_add_tendsto_zero hv_nhds, ← Filter.liminf_congr hcongr,
      ← liminf_add_tendsto_zero hv_seq, ← Filter.liminf_congr hcongr_seq, hmain.2]⟩

/-- Subsequence discretization for `Filter.limsup`: for $g : \mathbb{R} \to [-\infty, \infty]$
antitone on $(0, \delta)$ and $r_n > 0$ with $r_n \to 0$ and $\log r_{n+1} / \log r_n \to 1$,
$\limsup_{t \to 0^+} g(t) / (-\log t) = \limsup_{n \to \infty} g(r_n) / (-\log r_n)$. -/
theorem limsup_div_negLog_eq_seq {g : ℝ → EReal} {δ : ℝ} (hδ : 0 < δ)
    (hg : AntitoneOn g (Set.Ioo 0 δ)) {r : ℕ → ℝ} (_hr_anti : Antitone r)
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_log : Filter.Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) Filter.atTop (𝓝 1)) :
    Filter.limsup (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) =
      Filter.limsup (fun n ↦ g (r n) / ((-Real.log (r n) : ℝ) : EReal)) Filter.atTop :=
  (antitone_shift_discretization hδ hg hr_pos hr_zero hr_log).1

/-- Subsequence discretization for `Filter.liminf`: for $g : \mathbb{R} \to [-\infty, \infty]$
antitone on $(0, \delta)$ and $r_n > 0$ with $r_n \to 0$ and $\log r_{n+1} / \log r_n \to 1$,
$\liminf_{t \to 0^+} g(t) / (-\log t) = \liminf_{n \to \infty} g(r_n) / (-\log r_n)$. -/
theorem liminf_div_negLog_eq_seq {g : ℝ → EReal} {δ : ℝ} (hδ : 0 < δ)
    (hg : AntitoneOn g (Set.Ioo 0 δ)) {r : ℕ → ℝ} (_hr_anti : Antitone r)
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_log : Filter.Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) Filter.atTop (𝓝 1)) :
    Filter.liminf (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) =
      Filter.liminf (fun n ↦ g (r n) / ((-Real.log (r n) : ℝ) : EReal)) Filter.atTop :=
  (antitone_shift_discretization hδ hg hr_pos hr_zero hr_log).2

/-- The dyadic sequence $r_n = 2^{-n}$ satisfies $\log(r_{n+1}) / \log(r_n) \to 1$. -/
theorem tendsto_log_ratio_inv_two_pow :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((2 : ℝ)⁻¹ ^ (n + 1)) / Real.log ((2 : ℝ)⁻¹ ^ n))
      Filter.atTop (𝓝 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine (show Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) Filter.atTop (𝓝 1) by
    simpa using tendsto_const_nhds.add hinv).congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hlog : Real.log (2 : ℝ)⁻¹ ≠ 0 := by
    rw [Real.log_inv]; exact neg_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]; field_simp [hn', hlog]

/-- The harmonic sequence $r_n = (n + 1)^{-1}$ satisfies $\log(r_{n+1}) / \log(r_n) \to 1$. -/
theorem tendsto_log_ratio_inv_succ :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (((n + 1 + 1 : ℕ) : ℝ)⁻¹) / Real.log (((n + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (𝓝 1) := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹) / Real.log ((n + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n : ℕ ↦ (1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (tendsto_const_nhds.div_atTop hlog_top)
    · have hn1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hn
      exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
        (inv_nonneg.mpr (zero_lt_one.trans hn1).le))) (Real.log_pos hn1).le
    · have hn1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hn
      exact div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos (by positivity)).trans
        ((add_sub_cancel_left 1 _).le.trans (inv_le_one_of_one_le₀ hn1.le))) (Real.log_pos hn1).le
  refine (show Filter.Tendsto
      (fun n : ℕ ↦ 1 + Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹) / Real.log ((n + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 1) by simpa using tendsto_const_nhds.add hzero).congr'
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  have hn1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hn
  have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans hn1
  have hrew : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (1 + ((n + 1 : ℕ) : ℝ)⁻¹) := by
    push_cast; field_simp [hpos1.ne']
  rw [Real.log_inv, Real.log_inv, neg_div_neg_eq, hrew,
    Real.log_mul hpos1.ne' (by positivity), add_div, div_self (Real.log_pos hn1).ne']
private lemma map_mul_left_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.map (fun t : ℝ ↦ c * t) (𝓝[>] 0) = 𝓝[>] 0 := by
  have hcomp : (fun t : ℝ ↦ c * t) ∘ (fun t : ℝ ↦ c⁻¹ * t) = id := by
    ext t; simp [mul_inv_cancel_left₀ hc.ne']
  refine le_antisymm (Filter.map_le_iff_le_comap.mpr (comap_mulLeft_nhdsGT_zero hc).ge) ?_
  calc 𝓝[>] (0 : ℝ)
      = Filter.map ((fun t ↦ c * t) ∘ (fun t ↦ c⁻¹ * t)) (𝓝[>] 0) := by rw [hcomp, Filter.map_id]
    _ = Filter.map (fun t ↦ c * t) (Filter.map (fun t ↦ c⁻¹ * t) (𝓝[>] 0)) := Filter.map_map.symm
    _ ≤ Filter.map (fun t ↦ c * t) (𝓝[>] 0) := Filter.map_mono
        (Filter.map_le_iff_le_comap.mpr (comap_mulLeft_nhdsGT_zero (inv_pos.mpr hc)).ge)
private lemma tendsto_negLog_mul_div_negLog {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ (-Real.log (c * t)) / (-Real.log t)) (𝓝[>] 0) (𝓝 1) := by
  have hneg : Filter.Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) Filter.atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have hlim : Filter.Tendsto (fun t : ℝ ↦ (-Real.log c) / (-Real.log t) + 1) (𝓝[>] 0) (𝓝 1) := by
    have := (tendsto_const_nhds (x := -Real.log c) |>.div_atTop hneg).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [zero_add] at this
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [Real.log_mul hc.ne' ht.1.ne', neg_add, add_div, div_self (neg_log_pos_of_Ioo ht.1 ht.2).ne']
private lemma eventually_div_negLog_mul_eq (g : ℝ → EReal) {c : ℝ} (hc : 0 < c) :
    (fun t ↦ g (c * t) / ((-Real.log t : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
      fun t ↦ (g (c * t) / ((-Real.log (c * t) : ℝ) : EReal)) *
        (((-Real.log (c * t)) / (-Real.log t) : ℝ) : EReal) := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr hc))] with t ht
  have hct1 : c * t < 1 := by
    have := mul_lt_mul_of_pos_left (ht.2.trans_le (min_le_right _ _)) hc
    rwa [mul_inv_cancel₀ hc.ne'] at this
  exact ereal_div_eq_mul_ratio (g (c * t))
    (neg_log_pos_of_Ioo ht.1 (ht.2.trans_le (min_le_left _ _)))
    (neg_log_pos_of_Ioo (mul_pos hc ht.1) hct1)

/-- General scale invariance for `Filter.limsup`: replacing $g(t)$ by $g(c t)$ ($c > 0$) preserves
$\limsup_{t \to 0^+} g(t) / (-\log t)$. -/
theorem limsup_comp_mul_div_negLog {g : ℝ → EReal} {c : ℝ} (hc : 0 < c) :
    Filter.limsup (fun t ↦ g (c * t) / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) =
      Filter.limsup (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) := by
  rw [Filter.limsup_congr (eventually_div_negLog_mul_eq g hc),
    limsup_mul_tendsto_one (tendsto_negLog_mul_div_negLog hc)]
  change Filter.limsup ((fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) ∘ (fun t ↦ c * t)) (𝓝[>] 0) = _
  rw [Filter.limsup_comp, map_mul_left_nhdsGT_zero hc]

/-- General scale invariance for `Filter.liminf`: replacing $g(t)$ by $g(c t)$ ($c > 0$) preserves
$\liminf_{t \to 0^+} g(t) / (-\log t)$. -/
theorem liminf_comp_mul_div_negLog {g : ℝ → EReal} {c : ℝ} (hc : 0 < c) :
    Filter.liminf (fun t ↦ g (c * t) / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) =
      Filter.liminf (fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) (𝓝[>] 0) := by
  rw [Filter.liminf_congr (eventually_div_negLog_mul_eq g hc),
    liminf_mul_tendsto_one (tendsto_negLog_mul_div_negLog hc)]
  change Filter.liminf ((fun t ↦ g t / ((-Real.log t : ℝ) : EReal)) ∘ (fun t ↦ c * t)) (𝓝[>] 0) = _
  rw [Filter.liminf_comp, map_mul_left_nhdsGT_zero hc]

section MeasureSpecializations

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem upperMinkowskiDim_eq_limsup_seq (μ : Measure X) {r : ℕ → ℝ} (hr_anti : Antitone r)
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_log : Filter.Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) Filter.atTop (𝓝 1)) :
    upperMinkowskiDim μ =
      Filter.limsup (fun n ↦ negLogRatio (minBallMeasure μ (r n)) (r n)) Filter.atTop :=
  limsup_div_negLog_eq_seq zero_lt_one
    (fun _ _ _ _ h ↦ EReal.neg_le_neg_iff.mpr (elog_mono (minBallMeasure_mono μ h)))
    hr_anti hr_pos hr_zero hr_log
theorem lowerMinkowskiDim_eq_liminf_seq (μ : Measure X) {r : ℕ → ℝ} (hr_anti : Antitone r)
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_log : Filter.Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) Filter.atTop (𝓝 1)) :
    lowerMinkowskiDim μ =
      Filter.liminf (fun n ↦ negLogRatio (minBallMeasure μ (r n)) (r n)) Filter.atTop :=
  liminf_div_negLog_eq_seq zero_lt_one
    (fun _ _ _ _ h ↦ EReal.neg_le_neg_iff.mpr (elog_mono (minBallMeasure_mono μ h)))
    hr_anti hr_pos hr_zero hr_log
theorem upperStretchedMinkowskiDim_eq_limsup_seq (μ : Measure X) [IsProbabilityMeasure μ]
    (hsupp : μ.support.Nonempty) {r : ℕ → ℝ} (hr_anti : Antitone r)
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_log : Filter.Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) Filter.atTop (𝓝 1)) :
    upperStretchedMinkowskiDim μ =
      Filter.limsup (fun n ↦ stretchedLogRatio (minBallMeasure μ (r n)) (r n)) Filter.atTop :=
  limsup_div_negLog_eq_seq zero_lt_one
    (fun _ _ _ _ h ↦ elog_mono (absElog_antitone_of_le_one (minBallMeasure_mono μ h)
      (minBallMeasure_le_one μ hsupp _))) hr_anti hr_pos hr_zero hr_log
theorem lowerStretchedMinkowskiDim_eq_liminf_seq (μ : Measure X) [IsProbabilityMeasure μ]
    (hsupp : μ.support.Nonempty) {r : ℕ → ℝ} (hr_anti : Antitone r)
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hr_log : Filter.Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) Filter.atTop (𝓝 1)) :
    lowerStretchedMinkowskiDim μ =
      Filter.liminf (fun n ↦ stretchedLogRatio (minBallMeasure μ (r n)) (r n)) Filter.atTop :=
  liminf_div_negLog_eq_seq zero_lt_one
    (fun _ _ _ _ h ↦ elog_mono (absElog_antitone_of_le_one (minBallMeasure_mono μ h)
      (minBallMeasure_le_one μ hsupp _))) hr_anti hr_pos hr_zero hr_log
theorem upperMinkowskiDim_eq_limsup_dyadic (μ : Measure X) :
    upperMinkowskiDim μ = Filter.limsup
      (fun n : ℕ ↦ negLogRatio (minBallMeasure μ ((2 : ℝ)⁻¹ ^ n)) ((2 : ℝ)⁻¹ ^ n)) Filter.atTop :=
  upperMinkowskiDim_eq_limsup_seq μ (pow_right_anti₀ (by norm_num) (by norm_num))
    (fun n ↦ pow_pos (by norm_num) n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_ratio_inv_two_pow
theorem lowerMinkowskiDim_eq_liminf_dyadic (μ : Measure X) :
    lowerMinkowskiDim μ = Filter.liminf
      (fun n : ℕ ↦ negLogRatio (minBallMeasure μ ((2 : ℝ)⁻¹ ^ n)) ((2 : ℝ)⁻¹ ^ n)) Filter.atTop :=
  lowerMinkowskiDim_eq_liminf_seq μ (pow_right_anti₀ (by norm_num) (by norm_num))
    (fun n ↦ pow_pos (by norm_num) n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    tendsto_log_ratio_inv_two_pow

/-- Scale invariance of `PaperLib.MeasureTheory.upperMinkowskiDim` under replacing $r$ by $c r$
($c > 0$). -/
theorem limsup_negLogRatio_minBallMeasure_mul (μ : Measure X) {c : ℝ} (hc : 0 < c) :
    Filter.limsup (fun r ↦ negLogRatio (minBallMeasure μ (c * r)) r) (𝓝[>] 0) =
      upperMinkowskiDim μ :=
  limsup_comp_mul_div_negLog (g := fun t ↦ -elog (minBallMeasure μ t)) hc

/-- Scale invariance of `PaperLib.MeasureTheory.lowerMinkowskiDim` under replacing $r$ by $c r$
($c > 0$). -/
theorem liminf_negLogRatio_minBallMeasure_mul (μ : Measure X) {c : ℝ} (hc : 0 < c) :
    Filter.liminf (fun r ↦ negLogRatio (minBallMeasure μ (c * r)) r) (𝓝[>] 0) =
      lowerMinkowskiDim μ :=
  liminf_comp_mul_div_negLog (g := fun t ↦ -elog (minBallMeasure μ t)) hc

/-- Scale invariance of `PaperLib.MeasureTheory.upperStretchedMinkowskiDim`. -/
theorem limsup_stretchedLogRatio_minBallMeasure_mul (μ : Measure X) {c : ℝ} (hc : 0 < c) :
    Filter.limsup (fun r ↦ stretchedLogRatio (minBallMeasure μ (c * r)) r) (𝓝[>] 0) =
      upperStretchedMinkowskiDim μ :=
  limsup_comp_mul_div_negLog (g := fun t ↦ elog (absElog (minBallMeasure μ t))) hc

/-- Scale invariance of `PaperLib.MeasureTheory.lowerStretchedMinkowskiDim`. -/
theorem liminf_stretchedLogRatio_minBallMeasure_mul (μ : Measure X) {c : ℝ} (hc : 0 < c) :
    Filter.liminf (fun r ↦ stretchedLogRatio (minBallMeasure μ (c * r)) r) (𝓝[>] 0) =
      lowerStretchedMinkowskiDim μ :=
  liminf_comp_mul_div_negLog (g := fun t ↦ elog (absElog (minBallMeasure μ t))) hc

end MeasureSpecializations

end DiscretizationAndScaling

section Doubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- If $\mathrm{supp}(\mu)$ is nonempty and bounded, then $M_\mu(R) > 0$ at some scale $R > 0$. -/
theorem minBallMeasure_pos_of_isBounded {μ : Measure X} (hsupp : μ.support.Nonempty)
    (hbdd : Bornology.IsBounded μ.support) : ∃ R > 0, 0 < minBallMeasure μ R := by
  obtain ⟨x₀, hx₀⟩ := hsupp; obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  let r₀ : ℝ := max C 0 + 1
  have hr₀ : 0 < r₀ := by positivity
  have hpos := (Measure.mem_support_iff_forall x₀).mp hx₀ _ (Metric.ball_mem_nhds x₀ hr₀)
  refine ⟨2 * r₀, by positivity,
    hpos.trans_le (le_minBallMeasure fun x hx ↦ measure_mono fun y hy ↦ ?_)⟩
  have hyx₀ : dist y x₀ < r₀ := Metric.mem_ball.mp hy
  have hx₀x : dist x₀ x < r₀ :=
    (hC hx₀ hx).trans_lt (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
  exact Metric.mem_ball.mpr ((dist_triangle y x₀ x).trans_lt (by linarith))

/-- If $\mathrm{supp}(\mu)$ is nonempty and totally bounded, then $M_\mu(r) > 0$ for all $r > 0$. -/
theorem minBallMeasure_pos_of_totallyBounded {μ : Measure X} (hsupp : μ.support.Nonempty)
    (htb : TotallyBounded μ.support) {r : ℝ} (hr : 0 < r) : 0 < minBallMeasure μ r := by
  obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
    Metric.finite_approx_of_totallyBounded htb (r / 2) (half_pos hr)
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hsupp; obtain ⟨y, hyF, _⟩ := Set.mem_iUnion₂.mp (hFcov hx); exact ⟨y, hyF⟩
  obtain ⟨y₀, hy₀F, hy₀min⟩ := Set.exists_min_image F (fun y ↦ μ (Metric.ball y (r / 2))) hFfin hFne
  have hc_pos : 0 < ⨅ y ∈ F, μ (Metric.ball y (r / 2)) :=
    ((Measure.mem_support_iff_forall y₀).mp (hFsub hy₀F) _
      (Metric.ball_mem_nhds y₀ (half_pos hr))).trans_le (le_iInf₂ fun z hz ↦ hy₀min z hz)
  refine hc_pos.trans_le (le_minBallMeasure fun x hx ↦ ?_)
  obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFcov hx)
  refine (iInf₂_le y hyF).trans (measure_mono fun z hz ↦ ?_)
  have hzy : dist z y < r / 2 := Metric.mem_ball.mp hz
  have hyx : dist y x < r / 2 := dist_comm x y ▸ Metric.mem_ball.mp hxy
  exact Metric.mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith))

/-- Core doubling upper bound: if $\mu$ is a finite measure with $M_\mu(r_0) > 0$ at some scale
$r_0 > 0$ and satisfies the doubling inequality with constant $D > 0$ at all radii
$r \in (0, r_0 / 2]$, then $\overline{\dim}_{\mathrm{M}}(\mu) \le \log D / \log 2$. -/
theorem upperMinkowskiDim_le_log_div_log_two_of_eventually_doubling {μ : Measure X}
    [IsFiniteMeasure μ] (hsupp : μ.support.Nonempty) {D : ℝ≥0} (hD : 0 < D) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hm₀ : 0 < minBallMeasure μ r₀)
    (hdbl : ∀ x ∈ μ.support, ∀ r, 0 < r → 2 * r ≤ r₀ →
      μ (Metric.ball x (2 * r)) ≤ (D : ℝ≥0∞) * μ (Metric.ball x r)) :
    upperMinkowskiDim μ ≤ ((Real.log D / Real.log 2 : ℝ) : EReal) := by
  have hstep : ∀ s, 0 < s → 2 * s ≤ r₀ →
      (D : ℝ≥0∞)⁻¹ * minBallMeasure μ (2 * s) ≤ minBallMeasure μ s := fun s hs h2s ↦
    le_minBallMeasure fun x hx ↦ calc
      (D : ℝ≥0∞)⁻¹ * minBallMeasure μ (2 * s)
          ≤ (D : ℝ≥0∞)⁻¹ * μ (Metric.ball x (2 * s)) := by gcongr; exact minBallMeasure_le hx _
        _ ≤ (D : ℝ≥0∞)⁻¹ * ((D : ℝ≥0∞) * μ (Metric.ball x s)) := by gcongr; exact hdbl x hx s hs h2s
        _ = μ (Metric.ball x s) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hD.ne')
              ENNReal.coe_ne_top, one_mul]
  have hiter : ∀ n : ℕ, ((D : ℝ≥0∞)⁻¹) ^ n * minBallMeasure μ r₀ ≤
      minBallMeasure μ (r₀ * (2 : ℝ)⁻¹ ^ n) := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      have h2s_eq : 2 * (r₀ * (2 : ℝ)⁻¹ ^ (n + 1)) = r₀ * (2 : ℝ)⁻¹ ^ n := by rw [pow_succ]; ring
      have h2s_le : 2 * (r₀ * (2 : ℝ)⁻¹ ^ (n + 1)) ≤ r₀ := by
        rw [h2s_eq]; exact mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by norm_num) (by norm_num))
      calc ((D : ℝ≥0∞)⁻¹) ^ (n + 1) * minBallMeasure μ r₀
          = (D : ℝ≥0∞)⁻¹ * (((D : ℝ≥0∞)⁻¹) ^ n * minBallMeasure μ r₀) := by rw [pow_succ']; ring
        _ ≤ (D : ℝ≥0∞)⁻¹ * minBallMeasure μ (r₀ * (2 : ℝ)⁻¹ ^ n) := by gcongr
        _ = (D : ℝ≥0∞)⁻¹ * minBallMeasure μ (2 * (r₀ * (2 : ℝ)⁻¹ ^ (n + 1))) := by rw [h2s_eq]
        _ ≤ minBallMeasure μ (r₀ * (2 : ℝ)⁻¹ ^ (n + 1)) := hstep _ (by positivity) h2s_le
  have hm₀_top : minBallMeasure μ r₀ ≠ ⊤ :=
    ((minBallMeasure_le_measure_univ hsupp r₀).trans_lt (measure_lt_top μ Set.univ)).ne
  have hm₀_real : 0 < (minBallMeasure μ r₀).toReal := ENNReal.toReal_pos hm₀.ne' hm₀_top
  have hscale : upperMinkowskiDim μ = Filter.limsup (fun n : ℕ ↦
      negLogRatio (minBallMeasure μ (r₀ * (2 : ℝ)⁻¹ ^ n)) ((2 : ℝ)⁻¹ ^ n)) Filter.atTop := by
    rw [← limsup_negLogRatio_minBallMeasure_mul μ hr₀]
    exact limsup_div_negLog_eq_seq zero_lt_one
      (fun _ _ _ _ h ↦ EReal.neg_le_neg_iff.mpr
        (elog_mono (minBallMeasure_mono μ (mul_le_mul_of_nonneg_left h hr₀.le))))
      (pow_right_anti₀ (by norm_num) (by norm_num)) (fun n ↦ pow_pos (by norm_num) n)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      tendsto_log_ratio_inv_two_pow
  have hu_lim : Filter.Tendsto (fun n : ℕ ↦
      ((Real.log D / Real.log 2 - Real.log (minBallMeasure μ r₀).toReal / (n * Real.log 2) : ℝ) :
        EReal)) Filter.atTop (𝓝 ((Real.log D / Real.log 2 : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))))
  rw [hscale, ← hu_lim.limsup_eq]
  refine Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have h2n_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := pow_pos (by norm_num) n
  have h2n_lt1 : (2 : ℝ)⁻¹ ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h1 : negLogRatio (minBallMeasure μ (r₀ * (2 : ℝ)⁻¹ ^ n)) ((2 : ℝ)⁻¹ ^ n) ≤
      negLogRatio (((D : ℝ≥0∞)⁻¹) ^ n * minBallMeasure μ r₀) ((2 : ℝ)⁻¹ ^ n) :=
    negLogRatio_anti h2n_pos h2n_lt1 (hiter n)
  refine h1.trans_eq ?_
  rw [negLogRatio_of_pos_of_ne_top
    (mul_ne_zero (pow_ne_zero n (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)) hm₀.ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr
      (ENNReal.coe_ne_zero.mpr hD.ne'))) hm₀_top) h2n_pos h2n_lt1]
  congr 1
  have htoReal : (((D : ℝ≥0∞)⁻¹) ^ n * minBallMeasure μ r₀).toReal =
      (D : ℝ)⁻¹ ^ n * (minBallMeasure μ r₀).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.coe_toReal]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [htoReal, Real.log_mul (pow_pos (inv_pos.mpr (show (0 : ℝ) < D from hD)) n).ne' hm₀_real.ne',
    Real.log_pow, Real.log_inv, Real.log_pow, Real.log_inv]
  field_simp [hn_ne, hlog2_ne]; ring

/-- Global doubling bound (Zhao 2024, Remark 1.2): a finite measure with nonempty bounded support
and global doubling constant $D > 0$ on $\mathrm{supp}(\mu)$ satisfies
$\overline{\dim}_{\mathrm{M}}(\mu) \le \log D / \log 2$. -/
theorem upperMinkowskiDim_le_log_div_log_two_of_doubling {μ : Measure X} [IsFiniteMeasure μ]
    (hsupp : μ.support.Nonempty) (hbdd : Bornology.IsBounded μ.support) {D : ℝ≥0} (hD : 0 < D)
    (hdbl : ∀ x ∈ μ.support, ∀ r > 0,
      μ (Metric.ball x (2 * r)) ≤ (D : ℝ≥0∞) * μ (Metric.ball x r)) :
    upperMinkowskiDim μ ≤ ((Real.log D / Real.log 2 : ℝ) : EReal) := by
  obtain ⟨r₀, hr₀, hm₀⟩ := minBallMeasure_pos_of_isBounded hsupp hbdd
  exact upperMinkowskiDim_le_log_div_log_two_of_eventually_doubling hsupp hD hr₀ hm₀
    fun x hx r hr _ ↦ hdbl x hx r hr

/-- A globally doubling finite measure with nonempty bounded support has
$\overline{\dim}_{\mathrm{M}}(\mu) < \infty$. -/
theorem upperMinkowskiDim_lt_top_of_doubling {μ : Measure X} [IsFiniteMeasure μ]
    (hsupp : μ.support.Nonempty) (hbdd : Bornology.IsBounded μ.support) {D : ℝ≥0} (hD : 0 < D)
    (hdbl : ∀ x ∈ μ.support, ∀ r > 0,
      μ (Metric.ball x (2 * r)) ≤ (D : ℝ≥0∞) * μ (Metric.ball x r)) :
    upperMinkowskiDim μ < ⊤ :=
  (upperMinkowskiDim_le_log_div_log_two_of_doubling hsupp hbdd hD hdbl).trans_lt
    (EReal.coe_lt_top _)

/-- A uniformly locally doubling finite measure (`IsUnifLocDoublingMeasure`) with nonempty totally
bounded support has finite upper Minkowski dimension. -/
theorem upperMinkowskiDim_lt_top_of_isUnifLocDoublingMeasure {μ : Measure X} [IsFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] (hsupp : μ.support.Nonempty) (htb : TotallyBounded μ.support) :
    upperMinkowskiDim μ < ⊤ := by
  let D : ℝ≥0 := IsUnifLocDoublingMeasure.scalingConstantOf μ 4
  have hD : 0 < D :=
    lt_of_lt_of_le zero_lt_one (IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ 4)
  let r₀ : ℝ := 4 * IsUnifLocDoublingMeasure.scalingScaleOf μ 4
  have hr₀ : 0 < r₀ := mul_pos (by norm_num) (IsUnifLocDoublingMeasure.scalingScaleOf_pos μ 4)
  refine (upperMinkowskiDim_le_log_div_log_two_of_eventually_doubling hsupp hD hr₀
    (minBallMeasure_pos_of_totallyBounded hsupp htb hr₀) fun x _ r hr h2r ↦ ?_).trans_lt
    (EReal.coe_lt_top _)
  have hhalf_le : r / 2 ≤ IsUnifLocDoublingMeasure.scalingScaleOf μ 4 := by
    dsimp [r₀] at h2r; linarith
  calc μ (Metric.ball x (2 * r))
      ≤ μ (Metric.closedBall x (4 * (r / 2))) := by
        rw [show (4 : ℝ) * (r / 2) = 2 * r by ring]
        exact measure_mono Metric.ball_subset_closedBall
    _ ≤ (D : ℝ≥0∞) * μ (Metric.closedBall x (r / 2)) :=
        IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul μ (K := 4)
          ⟨by norm_num, le_rfl⟩ hhalf_le
    _ ≤ (D : ℝ≥0∞) * μ (Metric.ball x r) :=
        mul_le_mul_right (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr))) _

/-- On a proper pseudometric space, a uniformly locally doubling finite measure with nonempty
bounded support has finite upper Minkowski dimension. -/
theorem upperMinkowskiDim_lt_top_of_isUnifLocDoublingMeasure_of_isBounded [ProperSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hsupp : μ.support.Nonempty) (hbdd : Bornology.IsBounded μ.support) :
    upperMinkowskiDim μ < ⊤ :=
  upperMinkowskiDim_lt_top_of_isUnifLocDoublingMeasure hsupp
    (hbdd.isCompact_closure.totallyBounded.subset subset_closure)

end Doubling

section Benchmarks

private lemma volume_ball_inter_Icc_ge {x r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 2) : ENNReal.ofReal r ≤ volume (Metric.ball x r ∩ Set.Icc (0 : ℝ) 1) := by
  by_cases hx_half : x ≤ 1 / 2
  · have hsub : Set.Ioo x (x + r) ⊆ Metric.ball x r ∩ Set.Icc 0 1 := fun y hy ↦ by
      rw [Real.ball_eq_Ioo]
      exact ⟨⟨by linarith [hy.1], hy.2⟩, ⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩⟩
    simpa using (measure_mono hsub : volume (Set.Ioo x (x + r)) ≤ _)
  · push Not at hx_half
    have hsub : Set.Ioo (x - r) x ⊆ Metric.ball x r ∩ Set.Icc 0 1 := fun y hy ↦ by
      rw [Real.ball_eq_Ioo]
      exact ⟨⟨hy.1, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hx.2, hy.2]⟩⟩
    simpa using (measure_mono hsub : volume (Set.Ioo (x - r) x) ≤ _)
private lemma support_volume_restrict_Icc_zero_one :
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).support = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Measure.support_restrict_subset.trans
    (Set.inter_subset_left.trans isClosed_Icc.closure_eq.subset)) fun x hx ↦ ?_
  rw [Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hr : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr)
    ((volume_ball_inter_Icc_ge hx hr (min_le_right _ _)).trans ?_)
  rw [← Measure.restrict_apply measurableSet_ball]
  exact measure_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hball)

/-- Exact minimal ball measure of Lebesgue measure restricted to $[0, 1]$ for $0 < r \le 1/2$. -/
theorem minBallMeasure_volume_Icc_zero_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    minBallMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) r = ENNReal.ofReal r := by
  refine le_antisymm ?_ (le_minBallMeasure fun x hx ↦ ?_)
  · have h0 : (0 : ℝ) ∈ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).support := by
      rw [support_volume_restrict_Icc_zero_one]; exact ⟨le_rfl, zero_le_one⟩
    refine (minBallMeasure_le h0 r).trans_eq ?_
    rw [Measure.restrict_apply measurableSet_ball, Real.ball_eq_Ioo]
    have hset : Set.Ioo ((0 : ℝ) - r) (0 + r) ∩ Set.Icc 0 1 = Set.Ico 0 r := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨⟨_, _⟩, ⟨hy3, _⟩⟩ ↦ ⟨hy3, by linarith⟩,
        fun ⟨hy1, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨hy1, by linarith⟩⟩⟩
    rw [hset, Real.volume_Ico, sub_zero]
  · rw [support_volume_restrict_Icc_zero_one] at hx
    rw [Measure.restrict_apply measurableSet_ball]; exact volume_ball_inter_Icc_ge hx hr0 hr1
private lemma tendsto_negLogRatio_volume_Icc_zero_one :
    Filter.Tendsto
      (fun r ↦ negLogRatio (minBallMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) r) r)
      (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
  have hr1 : r < 1 := hr.2.trans (by norm_num)
  rw [minBallMeasure_volume_Icc_zero_one hr.1 hr.2.le, negLogRatio_ofReal hr.1 hr.1 hr1,
    div_self (Real.log_neg hr.1 hr1).ne, EReal.coe_one]

/-- Lebesgue measure restricted to $[0, 1]$ has an exact Minkowski dimension. -/
theorem hasMinkowskiDim_volume_Icc_zero_one :
    HasMinkowskiDim ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  hasMinkowskiDim_of_tendsto tendsto_negLogRatio_volume_Icc_zero_one

/-- Lebesgue measure restricted to $[0, 1]$ has Minkowski dimension $1$. -/
theorem minkowskiDim_volume_Icc_zero_one :
    minkowskiDim ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) = 1 :=
  minkowskiDim_eq_of_tendsto tendsto_negLogRatio_volume_Icc_zero_one
private lemma haarAddCircle_closedBall_eq {T : ℝ} [hT : Fact (0 < T)] (x : AddCircle T) {ε : ℝ}
    (hε : 2 * ε ≤ T) :
    (AddCircle.haarAddCircle (T := T)) (Metric.closedBall x ε) = ENNReal.ofReal (2 * ε / T) := by
  have hTpos : 0 < T := hT.out
  have hvol := AddCircle.volume_closedBall (T := T) (x := x) ε
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, min_eq_right hε] at hvol
  have heq : (AddCircle.haarAddCircle (T := T)) (Metric.closedBall x ε) =
      (ENNReal.ofReal T)⁻¹ * ENNReal.ofReal (2 * ε) := by
    rw [← hvol, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hTpos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [heq, ← ENNReal.ofReal_inv_of_pos hTpos, ← ENNReal.ofReal_mul (inv_pos.mpr hTpos).le]
  exact congrArg ENNReal.ofReal (by ring)
private lemma tendsto_negLogRatio_haarAddCircle (T : ℝ) [hT : Fact (0 < T)] :
    Filter.Tendsto
      (fun r ↦ negLogRatio (minBallMeasure (AddCircle.haarAddCircle (T := T)) r) r)
      (𝓝[>] 0) (𝓝 1) := by
  have hTpos : 0 < T := hT.out
  have hsupp : (AddCircle.haarAddCircle (T := T)).support = Set.univ := Measure.support_eq_univ
  have hmul_lim : ∀ c : ℝ, 0 < c → Filter.Tendsto
      (fun r : ℝ ↦ ((Real.log (c * r) / Real.log r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 1) := fun c hc ↦ by
    have hreal : Filter.Tendsto (fun r : ℝ ↦ Real.log c / Real.log r + 1) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero).add tendsto_const_nhds
    refine EReal.tendsto_coe.mpr (hreal.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [Real.log_mul hc.ne' hr.1.ne', add_div, div_self (Real.log_neg hr.1 hr.2).ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hmul_lim (2 / T) (by positivity))
    (hmul_lim (1 / T) (by positivity)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos hTpos))] with r hr
    have hr1 : r < 1 := hr.2.trans_le (min_le_left _ _)
    have hrT : r < T / 2 := hr.2.trans_le (min_le_right _ _)
    have h0 : (0 : AddCircle T) ∈ (AddCircle.haarAddCircle (T := T)).support := by
      rw [hsupp]; trivial
    have hupper : minBallMeasure (AddCircle.haarAddCircle (T := T)) r ≤
        ENNReal.ofReal ((2 / T) * r) := by
      refine (minBallMeasure_le h0 r).trans ((measure_mono Metric.ball_subset_closedBall).trans ?_)
      rw [haarAddCircle_closedBall_eq (0 : AddCircle T) (by linarith)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have hstep : negLogRatio (ENNReal.ofReal ((2 / T) * r)) r ≤
        negLogRatio (minBallMeasure (AddCircle.haarAddCircle (T := T)) r) r :=
      negLogRatio_anti hr.1 hr1 hupper
    rwa [negLogRatio_ofReal (mul_pos (by positivity : (0 : ℝ) < 2 / T) hr.1) hr.1 hr1] at hstep
  · filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos hTpos))] with r hr
    have hr1 : r < 1 := hr.2.trans_le (min_le_left _ _)
    have hrT : r < T / 2 := hr.2.trans_le (min_le_right _ _)
    have hlower : ENNReal.ofReal ((1 / T) * r) ≤
        minBallMeasure (AddCircle.haarAddCircle (T := T)) r := by
      refine le_minBallMeasure fun x _ ↦
        le_trans ?_ (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr.1)))
      rw [haarAddCircle_closedBall_eq x (by linarith)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have hstep : negLogRatio (minBallMeasure (AddCircle.haarAddCircle (T := T)) r) r ≤
        negLogRatio (ENNReal.ofReal ((1 / T) * r)) r :=
      negLogRatio_anti hr.1 hr1 hlower
    rwa [negLogRatio_ofReal (mul_pos (by positivity : (0 : ℝ) < 1 / T) hr.1) hr.1 hr1] at hstep

/-- Normalized Haar measure on `AddCircle T` ($T > 0$) has an exact Minkowski dimension. -/
theorem hasMinkowskiDim_haarAddCircle (T : ℝ) [Fact (0 < T)] :
    HasMinkowskiDim (AddCircle.haarAddCircle (T := T)) :=
  hasMinkowskiDim_of_tendsto (tendsto_negLogRatio_haarAddCircle T)

/-- Normalized Haar measure on `AddCircle T` ($T > 0$) has Minkowski dimension $1$. -/
theorem minkowskiDim_haarAddCircle (T : ℝ) [Fact (0 < T)] :
    minkowskiDim (AddCircle.haarAddCircle (T := T)) = 1 :=
  minkowskiDim_eq_of_tendsto (tendsto_negLogRatio_haarAddCircle T)

/-- Normalized Haar measure on `AddCircle 1` (`UnitAddCircle`) has an exact Minkowski dimension. -/
theorem hasMinkowskiDim_haarAddCircle_one :
    HasMinkowskiDim (AddCircle.haarAddCircle (T := (1 : ℝ))) := hasMinkowskiDim_haarAddCircle 1

/-- Normalized Haar measure on `AddCircle 1` (`UnitAddCircle`) has Minkowski dimension $1$. -/
theorem minkowskiDim_haarAddCircle_one :
    minkowskiDim (AddCircle.haarAddCircle (T := (1 : ℝ))) = 1 := minkowskiDim_haarAddCircle 1

/-- Minimal ball measure of a Dirac measure on a pseudometric space with measurable open sets is
identically $1$ at every positive radius. -/
theorem minBallMeasure_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) {r : ℝ} (hr : 0 < r) :
    minBallMeasure (Measure.dirac x₀) r = 1 := by
  have hx₀ : x₀ ∈ (Measure.dirac x₀).support := by
    rw [Measure.mem_support_iff_forall]
    exact fun _ hU ↦ by rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact zero_lt_one
  refine le_antisymm
    ((minBallMeasure_le hx₀ r).trans (by rw [Measure.dirac_apply_of_mem (Metric.mem_ball_self hr)]))
    (le_minBallMeasure fun x hx ↦ ?_)
  have hpos : 0 < (Measure.dirac x₀) (Metric.ball x r) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)
  rw [Measure.dirac_apply' x₀ Metric.isOpen_ball.measurableSet] at hpos ⊢
  by_cases hmem : x₀ ∈ Metric.ball x r
  · simp [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem] at hpos
private lemma tendsto_negLogRatio_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) :
    Filter.Tendsto (fun r ↦ negLogRatio (minBallMeasure (Measure.dirac x₀) r) r)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [minBallMeasure_dirac x₀ hr.1, negLogRatio_one r]

/-- Every Dirac measure on a pseudometric space with measurable open sets has an exact Minkowski
dimension. -/
theorem hasMinkowskiDim_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) : HasMinkowskiDim (Measure.dirac x₀) :=
  hasMinkowskiDim_of_tendsto (tendsto_negLogRatio_dirac x₀)

/-- Every Dirac measure on a pseudometric space with measurable open sets has Minkowski
dimension $0$. -/
theorem minkowskiDim_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) : minkowskiDim (Measure.dirac x₀) = 0 :=
  minkowskiDim_eq_of_tendsto (tendsto_negLogRatio_dirac x₀)

end Benchmarks

end PaperLib.MeasureTheory
