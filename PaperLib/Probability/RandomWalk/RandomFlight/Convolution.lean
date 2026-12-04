module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# One-Dimensional Rectangle-Kernel Convolution, Smoothing, and Extremum Principle

This module develops one-dimensional Lebesgue convolution with centered rectangular kernels,
piecewise-linear primitives, closed-interval indicators, exact trapezoid convolution formulas,
support additivity, higher-order smoothing, and the probability-density convolution extremum
principle.

## Main definitions

- `PaperLib.ProbabilityTheory.centeredRectKernel`: centered uniform probability kernel on
  `[-w / 2, w / 2]`, returning `0` when `w ≤ 0`.
- `PaperLib.ProbabilityTheory.rectPrimitive`: continuous piecewise-linear primitive of
  `PaperLib.ProbabilityTheory.centeredRectKernel`.
- `PaperLib.ProbabilityTheory.restrInterval`: closed-interval indicator function `1_{[a, b]}`.
- `PaperLib.ProbabilityTheory.realConv`: one-dimensional Lebesgue convolution
  `(f * g)(x) = ∫ y, f y * g (x - y)`.

## Main results

- `PaperLib.ProbabilityTheory.integrable_centeredRectKernel`,
  `PaperLib.ProbabilityTheory.integral_centeredRectKernel`: Lebesgue integrability and unit total
  mass of `PaperLib.ProbabilityTheory.centeredRectKernel`.
- `PaperLib.ProbabilityTheory.continuous_rectPrimitive`,
  `PaperLib.ProbabilityTheory.integral_centeredRectKernel_eq_rectPrimitive`: continuity and
  fundamental-theorem evaluation of `PaperLib.ProbabilityTheory.rectPrimitive`.
- `PaperLib.ProbabilityTheory.realConv_centeredRectKernel_eq_intervalIntegral`,
  `PaperLib.ProbabilityTheory.realConv_centeredRectKernel_eq_primitive`,
  `PaperLib.ProbabilityTheory.realConv_restrInterval_restrInterval`,
  `PaperLib.ProbabilityTheory.realConv_centeredRectKernel_centeredRectKernel`,
  `PaperLib.ProbabilityTheory.realConv_centeredRectKernel_self`: interval-integral, primitive,
  five-branch trapezoid, and symmetric tent convolution identities.
- `PaperLib.ProbabilityTheory.support_realConv_subset`,
  `PaperLib.ProbabilityTheory.continuous_realConv_centeredRectKernel_centeredRectKernel`,
  `PaperLib.ProbabilityTheory.contDiff_realConv_centeredRectKernel`: support additivity, $C^0$
  regularity of rectangular self-convolution, and $C^{r+1}$ smoothing.
- `PaperLib.ProbabilityTheory.integral_mul_sub_mem_Icc_of_nonneg_integral_one_measure`,
  `PaperLib.ProbabilityTheory.realConv_mem_Icc_of_pdf`: preservation of closed-interval bounds
  under convolution with a nonnegative unit-integral probability density.

## References

- Barry D. Hughes, *Random Walks and Random Environments*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198537885.001.0001`.
- Olav Kallenberg, *Foundations of Modern Probability*, Springer, Cham, 2021,
  DOI `10.1007/978-3-030-61871-1`.
- Wolfgang Stadje, *The exact probability distribution of a two-dimensional random walk*,
  Journal of Statistical Physics, 1987, DOI `10.1007/bf01010341`.
- Enzo Orsingher and Alessandro De Gregorio, *Random Flights in Higher Spaces*, Journal of
  Theoretical Probability, 2007, DOI `10.1007/s10959-007-0093-y`.
- Alexander D. Kolesnik, *Random Motions at Finite Speed in Higher Dimensions*, Journal of
  Statistical Physics, 2008, DOI `10.1007/s10955-008-9532-0`.
- Richard Barakat, *Isotropic random flights*, Journal of Physics A: Mathematical, Nuclear and
  General, 1973, DOI `10.1088/0305-4470/6/6/008`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Centered Rectangular Kernel -/

/-- Centered one-dimensional rectangular probability density of width `w > 0` supported on
`[-w / 2, w / 2]`, returning `0` when `w ≤ 0`. -/
def centeredRectKernel (w x : ℝ) : ℝ :=
  if 0 < w ∧ -(w / 2) ≤ x ∧ x ≤ w / 2 then 1 / w else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.centeredRectKernel`. -/
@[grind =]
theorem centeredRectKernel_def (w x : ℝ) :
    centeredRectKernel w x = if 0 < w ∧ -(w / 2) ≤ x ∧ x ≤ w / 2 then 1 / w else 0 := by
  rw [centeredRectKernel]

/-- Evaluation of `PaperLib.ProbabilityTheory.centeredRectKernel` inside `[-w / 2, w / 2]` for
`w > 0`. -/
@[simp]
theorem centeredRectKernel_of_mem {w x : ℝ} (hw : 0 < w) (hx : x ∈ Set.Icc (-(w / 2)) (w / 2)) :
    centeredRectKernel w x = 1 / w := by
  rw [centeredRectKernel_def, ite_eq_left ⟨hw, hx.1, hx.2⟩]

/-- Vanishing of `PaperLib.ProbabilityTheory.centeredRectKernel` strictly to the left of
`-w / 2`. -/
@[simp]
theorem centeredRectKernel_of_lt {w x : ℝ} (hx : x < -(w / 2)) : centeredRectKernel w x = 0 := by
  rw [centeredRectKernel_def, ite_eq_right (fun h ↦ hx.not_ge h.2.1)]

/-- Vanishing of `PaperLib.ProbabilityTheory.centeredRectKernel` strictly to the right of
`w / 2`. -/
@[simp]
theorem centeredRectKernel_of_gt {w x : ℝ} (hx : w / 2 < x) : centeredRectKernel w x = 0 := by
  rw [centeredRectKernel_def, ite_eq_right (fun h ↦ hx.not_ge h.2.2)]

/-- Vanishing of `PaperLib.ProbabilityTheory.centeredRectKernel` for nonpositive widths `w ≤ 0`. -/
@[simp]
theorem centeredRectKernel_of_nonpos {w : ℝ} (hw : w ≤ 0) (x : ℝ) : centeredRectKernel w x = 0 := by
  rw [centeredRectKernel_def, ite_eq_right (fun h ↦ hw.not_gt h.1)]

/-- Vanishing of `PaperLib.ProbabilityTheory.centeredRectKernel` outside `[-w / 2, w / 2]`. -/
theorem centeredRectKernel_of_notMem {w x : ℝ} (hx : x ∉ Set.Icc (-(w / 2)) (w / 2)) :
    centeredRectKernel w x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact centeredRectKernel_of_lt h
  · exact centeredRectKernel_of_gt h

/-- Evenness `centeredRectKernel w (-x) = centeredRectKernel w x` of the centered rectangular
  kernel. -/
theorem centeredRectKernel_even (w x : ℝ) : centeredRectKernel w (-x) = centeredRectKernel w x := by
  simp only [centeredRectKernel_def]
  congr 1
  ext
  constructor <;> intro ⟨hw, h1, h2⟩ <;> exact ⟨hw, by linarith, by linarith⟩

/-- Pointwise nonnegativity of `PaperLib.ProbabilityTheory.centeredRectKernel`. -/
theorem centeredRectKernel_nonneg (w x : ℝ) : 0 ≤ centeredRectKernel w x := by
  rw [centeredRectKernel_def]
  split_ifs with h
  · exact one_div_nonneg.mpr h.1.le
  · exact le_rfl

/-- Indicator representation of `PaperLib.ProbabilityTheory.centeredRectKernel` for `w > 0`. -/
theorem centeredRectKernel_eq_indicator {w : ℝ} (hw : 0 < w) :
    centeredRectKernel w = (Set.Icc (-(w / 2)) (w / 2)).indicator (fun _ ↦ 1 / w) := by
  ext x
  by_cases hx : x ∈ Set.Icc (-(w / 2)) (w / 2)
  · simp [hw, hx]
  · simp [centeredRectKernel_of_notMem hx, hx]

/-- Lebesgue integrability of `PaperLib.ProbabilityTheory.centeredRectKernel` for every real width
`w`. -/
theorem integrable_centeredRectKernel (w : ℝ) : Integrable (centeredRectKernel w) := by
  rcases le_or_gt w 0 with hw | hw
  · have hzero : centeredRectKernel w = 0 := funext (centeredRectKernel_of_nonpos hw)
    rw [hzero]
    exact integrable_zero _ _ _
  · rw [centeredRectKernel_eq_indicator hw]
    have hconst : IntegrableOn (fun _ : ℝ ↦ 1 / w) (Set.Icc (-(w / 2)) (w / 2)) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    exact (integrable_indicator_iff measurableSet_Icc).mpr hconst

/-- Unit total mass `∫ x, centeredRectKernel w x = 1` for every width `w > 0`. -/
theorem integral_centeredRectKernel {w : ℝ} (hw : 0 < w) : ∫ x : ℝ, centeredRectKernel w x = 1 := by
  rw [centeredRectKernel_eq_indicator hw, integral_indicator measurableSet_Icc, setIntegral_const,
    Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  have hsub : w / 2 - -(w / 2) = w := by ring
  rw [hsub, mul_one_div_cancel hw.ne']

/-! ### Continuous Piecewise-Linear Primitive -/

/-- Continuous piecewise-linear primitive of `PaperLib.ProbabilityTheory.centeredRectKernel`,
taking `-1 / 2` below `-w / 2`, `x / w` on `[-w / 2, w / 2]`, and `1 / 2` above `w / 2`. -/
def rectPrimitive (w x : ℝ) : ℝ :=
  if x < -(w / 2) then -(1 / 2) else if x ≤ w / 2 then x / w else 1 / 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rectPrimitive`. -/
@[grind =]
theorem rectPrimitive_def (w x : ℝ) :
    rectPrimitive w x =
      if x < -(w / 2) then -(1 / 2) else if x ≤ w / 2 then x / w else 1 / 2 := by
  rw [rectPrimitive]

/-- Left-tail constant branch of `PaperLib.ProbabilityTheory.rectPrimitive` for `x < -w / 2`. -/
@[simp]
theorem rectPrimitive_of_lt {w x : ℝ} (hx : x < -(w / 2)) :
    rectPrimitive w x = -(1 / 2) := by
  rw [rectPrimitive_def, ite_eq_left hx]

/-- Linear middle branch of `PaperLib.ProbabilityTheory.rectPrimitive` on `[-w / 2, w / 2]`. -/
@[simp]
theorem rectPrimitive_of_mem {w x : ℝ} (hx : x ∈ Set.Icc (-(w / 2)) (w / 2)) :
    rectPrimitive w x = x / w := by
  rw [rectPrimitive_def, ite_eq_right hx.1.not_gt, ite_eq_left hx.2]

/-- Right-tail constant branch of `PaperLib.ProbabilityTheory.rectPrimitive` for `w / 2 < x` when
`0 ≤ w`. -/
@[simp]
theorem rectPrimitive_of_gt {w x : ℝ} (hw : 0 ≤ w) (hx : w / 2 < x) :
    rectPrimitive w x = 1 / 2 := by
  have h1 : ¬ (x < -(w / 2)) := by linarith
  rw [rectPrimitive_def, ite_eq_right h1, ite_eq_right hx.not_ge]

/-- Clamped `max`/`min` formula for `PaperLib.ProbabilityTheory.rectPrimitive` when `w > 0`. -/
theorem rectPrimitive_eq_max_min {w : ℝ} (hw : 0 < w) (x : ℝ) :
    rectPrimitive w x = max (-(1 / 2)) (min (x / w) (1 / 2)) := by
  rcases lt_or_ge x (-(w / 2)) with hlt | hge
  · have hdiv : x / w < -(1 / 2) := (div_lt_iff₀ hw).mpr (by linarith)
    rw [rectPrimitive_of_lt hlt, min_eq_left (by linarith), max_eq_left hdiv.le]
  · rcases le_or_gt x (w / 2) with hle | hgt
    · have hdiv1 : -(1 / 2) ≤ x / w := (le_div_iff₀ hw).mpr (by linarith)
      have hdiv2 : x / w ≤ 1 / 2 := (div_le_iff₀ hw).mpr (by linarith)
      rw [rectPrimitive_of_mem ⟨hge, hle⟩, min_eq_left hdiv2, max_eq_right hdiv1]
    · have hdiv : 1 / 2 < x / w := (lt_div_iff₀ hw).mpr (by linarith)
      rw [rectPrimitive_of_gt hw.le hgt, min_eq_right hdiv.le, max_eq_right (by linarith)]

/-- Range containment `rectPrimitive w x ∈ [-1 / 2, 1 / 2]` for `w > 0`. -/
theorem rectPrimitive_mem_Icc {w : ℝ} (hw : 0 < w) (x : ℝ) :
    rectPrimitive w x ∈ Set.Icc (-(1 / 2)) (1 / 2) := by
  rw [rectPrimitive_eq_max_min hw]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- Global continuity of `PaperLib.ProbabilityTheory.rectPrimitive` for `w > 0`. -/
theorem continuous_rectPrimitive {w : ℝ} (hw : 0 < w) : Continuous (rectPrimitive w) := by
  have h : rectPrimitive w = fun x : ℝ ↦ max (-(1 / 2)) (min (x / w) (1 / 2)) :=
    funext (rectPrimitive_eq_max_min hw)
  rw [h]
  fun_prop

/-- Interior derivative `(rectPrimitive w)'(x) = 1 / w` on `(-w / 2, w / 2)`. -/
theorem hasDerivAt_rectPrimitive_of_mem {w x : ℝ} (hx : x ∈ Set.Ioo (-(w / 2)) (w / 2)) :
    HasDerivAt (rectPrimitive w) (1 / w) x := by
  have hderiv : HasDerivAt (fun y : ℝ ↦ y * (1 / w)) (1 * (1 / w)) x :=
    HasDerivAt.mul_const (hasDerivAt_id x) (1 / w)
  rw [one_mul] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [rectPrimitive_of_mem ⟨hy.1.le, hy.2.le⟩, div_eq_mul_one_div]

/-- Left-tail derivative `(rectPrimitive w)'(x) = 0` for `x < -w / 2`. -/
theorem hasDerivAt_rectPrimitive_of_lt {w x : ℝ} (hx : x < -(w / 2)) :
    HasDerivAt (rectPrimitive w) 0 x := by
  refine (hasDerivAt_const x (-(1 / 2))).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact rectPrimitive_of_lt hy

/-- Right-tail derivative `(rectPrimitive w)'(x) = 0` for `w / 2 < x` when `0 ≤ w`. -/
theorem hasDerivAt_rectPrimitive_of_gt {w x : ℝ} (hw : 0 ≤ w) (hx : w / 2 < x) :
    HasDerivAt (rectPrimitive w) 0 x := by
  refine (hasDerivAt_const x (1 / 2)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact rectPrimitive_of_gt hw hy

private lemma integral_centeredRectKernel_eq_rectPrimitive_of_disjoint
    {w : ℝ} (hw : 0 < w) {u v : ℝ}
    (h1 : -(w / 2) ∉ Set.Ioo (min u v) (max u v))
    (h2 : w / 2 ∉ Set.Ioo (min u v) (max u v)) :
    ∫ t in u..v, centeredRectKernel w t = rectPrimitive w v - rectPrimitive w u := by
  suffices hle : ∀ a b : ℝ, a ≤ b → -(w / 2) ∉ Set.Ioo a b → w / 2 ∉ Set.Ioo a b →
      ∫ t in a..b, centeredRectKernel w t = rectPrimitive w b - rectPrimitive w a by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv] at h1 h2
      exact hle u v huv h1 h2
    · rw [min_eq_right hvu, max_eq_left hvu] at h1 h2
      rw [intervalIntegral.integral_symm, hle v u hvu h1 h2, neg_sub]
  intro a b hab ha hb
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuous_rectPrimitive hw).continuousOn (fun x hx ↦ ?_)
    (integrable_centeredRectKernel w).intervalIntegrable
  rcases lt_trichotomy x (-(w / 2)) with hx1 | rfl | hx1
  · rw [centeredRectKernel_of_lt hx1]
    exact hasDerivAt_rectPrimitive_of_lt hx1
  · exact False.elim (ha hx)
  · rcases lt_trichotomy x (w / 2) with hx2 | rfl | hx2
    · rw [centeredRectKernel_of_mem hw ⟨hx1.le, hx2.le⟩]
      exact hasDerivAt_rectPrimitive_of_mem ⟨hx1, hx2⟩
    · exact False.elim (hb hx)
    · rw [centeredRectKernel_of_gt hx2]
      exact hasDerivAt_rectPrimitive_of_gt hw.le hx2

private lemma notMem_Ioo_clamp_left {a p q : ℝ} (hpq : p ≤ q) :
    p ∉ Set.Ioo (min a (min (max a p) q)) (max a (min (max a p) q)) ∧
      q ∉ Set.Ioo (min a (min (max a p) q)) (max a (min (max a p) q)) := by
  simp only [Set.mem_Ioo, not_and, not_lt]
  rcases le_total a p with hap | hpa
  · have hc : min (max a p) q = p := by rw [max_eq_right hap, min_eq_left hpq]
    rw [hc, min_eq_left hap, max_eq_right hap]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ hpq⟩
  · rcases le_total a q with haq | hqa
    · have hc : min (max a p) q = a := by rw [max_eq_left hpa, min_eq_left haq]
      rw [hc, min_self, max_self]
      exact ⟨fun h ↦ h.le, fun h ↦ h.le⟩
    · have hc : min (max a p) q = q := by rw [max_eq_left hpa, min_eq_right hqa]
      rw [hc, min_eq_right hqa, max_eq_left hqa]
      exact ⟨fun h ↦ absurd h hpq.not_gt, fun h ↦ absurd h (lt_irrefl q)⟩

private lemma notMem_Ioo_clamp_mid {a b p q : ℝ} (hpq : p ≤ q) :
    let c₁ := min (max a p) q
    let c₂ := min (max b p) q
    p ∉ Set.Ioo (min c₁ c₂) (max c₁ c₂) ∧ q ∉ Set.Ioo (min c₁ c₂) (max c₁ c₂) := by
  intro c₁ c₂
  have hc₁ : p ≤ c₁ ∧ c₁ ≤ q := ⟨le_min (le_max_right a p) hpq, min_le_right _ _⟩
  have hc₂ : p ≤ c₂ ∧ c₂ ≤ q := ⟨le_min (le_max_right b p) hpq, min_le_right _ _⟩
  simp only [Set.mem_Ioo, not_and, not_lt]
  exact ⟨fun h ↦ absurd (h.trans_le (le_min hc₁.1 hc₂.1)) (lt_irrefl _),
    fun _ ↦ max_le hc₁.2 hc₂.2⟩

/-- Fundamental theorem evaluation of `PaperLib.ProbabilityTheory.centeredRectKernel` on any
interval `[a, b]` for `w > 0`. -/
theorem integral_centeredRectKernel_eq_rectPrimitive {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    ∫ t in a..b, centeredRectKernel w t = rectPrimitive w b - rectPrimitive w a := by
  let p : ℝ := -(w / 2)
  let q : ℝ := w / 2
  have hpq : p ≤ q := by dsimp only [p, q]; linarith
  let c₁ : ℝ := min (max a p) q
  let c₂ : ℝ := min (max b p) q
  have hint : ∀ u v : ℝ, IntervalIntegrable (centeredRectKernel w) volume u v :=
    fun u v ↦ (integrable_centeredRectKernel w).intervalIntegrable
  have hsplit : ∫ t in a..b, centeredRectKernel w t =
      (∫ t in a..c₁, centeredRectKernel w t) + (∫ t in c₁..c₂, centeredRectKernel w t) +
        (∫ t in c₂..b, centeredRectKernel w t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint a c₁) (hint c₁ c₂),
      intervalIntegral.integral_add_adjacent_intervals (hint a c₂) (hint c₂ b)]
  obtain ⟨ha1, ha2⟩ := notMem_Ioo_clamp_left (a := a) hpq
  obtain ⟨hm1, hm2⟩ := notMem_Ioo_clamp_mid (a := a) (b := b) hpq
  obtain ⟨hb1, hb2⟩ := notMem_Ioo_clamp_left (a := b) hpq
  have h_ac1 := integral_centeredRectKernel_eq_rectPrimitive_of_disjoint hw ha1 ha2
  have h_c1c2 := integral_centeredRectKernel_eq_rectPrimitive_of_disjoint hw hm1 hm2
  have h_c2b : ∫ t in c₂..b, centeredRectKernel w t = rectPrimitive w b - rectPrimitive w c₂ := by
    rw [min_comm b c₂, max_comm b c₂] at hb1 hb2
    exact integral_centeredRectKernel_eq_rectPrimitive_of_disjoint hw hb1 hb2
  rw [hsplit, h_ac1, h_c1c2, h_c2b]
  ring

/-! ### Closed-Interval Indicator -/

/-- Closed-interval indicator function `1_{[a, b]}(x)` on `ℝ`. -/
def restrInterval (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then 1 else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.restrInterval`. -/
@[grind =]
theorem restrInterval_def (a b x : ℝ) :
    restrInterval a b x = if a ≤ x ∧ x ≤ b then 1 else 0 := by
  rw [restrInterval]

/-- Evaluation of `PaperLib.ProbabilityTheory.restrInterval` inside `[a, b]`. -/
@[simp]
theorem restrInterval_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    restrInterval a b x = 1 := by
  rw [restrInterval_def, ite_eq_left ⟨hx.1, hx.2⟩]

/-- Vanishing of `PaperLib.ProbabilityTheory.restrInterval` strictly below `a`. -/
@[simp]
theorem restrInterval_of_lt {a b x : ℝ} (hx : x < a) :
    restrInterval a b x = 0 := by
  rw [restrInterval_def, ite_eq_right (fun h ↦ hx.not_ge h.1)]

/-- Vanishing of `PaperLib.ProbabilityTheory.restrInterval` strictly above `b`. -/
@[simp]
theorem restrInterval_of_gt {a b x : ℝ} (hx : b < x) :
    restrInterval a b x = 0 := by
  rw [restrInterval_def, ite_eq_right (fun h ↦ hx.not_ge h.2)]

/-- Pointwise nonnegativity of `PaperLib.ProbabilityTheory.restrInterval`. -/
theorem restrInterval_nonneg (a b x : ℝ) : 0 ≤ restrInterval a b x := by
  rw [restrInterval_def]
  split_ifs <;> norm_num

/-- Pointwise upper bound `restrInterval a b x ≤ 1`. -/
theorem restrInterval_le_one (a b x : ℝ) : restrInterval a b x ≤ 1 := by
  rw [restrInterval_def]
  split_ifs <;> norm_num

/-- Lebesgue integrability of `PaperLib.ProbabilityTheory.restrInterval` for any real endpoints
`a, b`. -/
theorem integrable_restrInterval (a b : ℝ) : Integrable (restrInterval a b) := by
  have hind : restrInterval a b = (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ Set.Icc a b
    · rw [restrInterval_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, restrInterval_def, ite_eq_right (fun h ↦ hx ⟨h.1, h.2⟩)]
  rw [hind]
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  exact (integrable_indicator_iff measurableSet_Icc).mpr hconst

/-- Scaling relation expressing `PaperLib.ProbabilityTheory.centeredRectKernel` in terms of
`PaperLib.ProbabilityTheory.restrInterval`. -/
theorem centeredRectKernel_eq_restrInterval (w x : ℝ) :
    centeredRectKernel w x = (1 / w) * restrInterval (-(w / 2)) (w / 2) x := by
  rcases le_or_gt w 0 with hw | hw
  · rw [centeredRectKernel_of_nonpos hw]
    rcases eq_or_lt_of_le hw with rfl | hlt
    · simp
    · have hlt' : w / 2 < -(w / 2) := by linarith
      rw [restrInterval_def, ite_eq_right (fun h ↦ hlt'.not_ge (h.1.trans h.2)), mul_zero]
  · by_cases hx : x ∈ Set.Icc (-(w / 2)) (w / 2)
    · rw [centeredRectKernel_of_mem hw hx, restrInterval_of_mem hx, mul_one]
    · rw [centeredRectKernel_of_notMem hx]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [restrInterval_of_lt h, mul_zero]
      · rw [restrInterval_of_gt h, mul_zero]

/-! ### One-Dimensional Convolution and Trapezoid Formulas -/

/-- One-dimensional Lebesgue convolution `(f * g)(x) = ∫ y, f y * g (x - y)`. -/
def realConv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f y * g (x - y)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.realConv`. -/
@[grind =]
theorem realConv_def (f g : ℝ → ℝ) (x : ℝ) :
    realConv f g x = ∫ y : ℝ, f y * g (x - y) := by
  rw [realConv]

/-- Commutativity of one-dimensional Lebesgue convolution. -/
theorem realConv_comm (f g : ℝ → ℝ) (x : ℝ) :
    realConv f g x = realConv g f x := by
  rw [realConv_def, realConv_def,
    ← integral_sub_left_eq_self (fun y ↦ g y * f (x - y)) volume x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [mul_comm]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.realConv` for pointwise nonnegative factors. -/
theorem realConv_nonneg {f g : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (hg : ∀ z, 0 ≤ g z) (x : ℝ) :
    0 ≤ realConv f g x :=
  integral_nonneg fun y ↦ mul_nonneg (hf y) (hg (x - y))

/-- Evenness of `PaperLib.ProbabilityTheory.realConv` for two even factors. -/
theorem realConv_even_of_even {f g : ℝ → ℝ} (hf : ∀ y, f (-y) = f y)
    (hg : ∀ z, g (-z) = g z) (x : ℝ) :
    realConv f g (-x) = realConv f g x := by
  rw [realConv_def, realConv_def,
    ← integral_neg_eq_self (fun y ↦ f y * g (-x - y)) volume]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hsub : -x - -y = -(x - y) := by ring
  rw [hf y, hsub, hg (x - y)]

/-- Left scalar homogeneity of `PaperLib.ProbabilityTheory.realConv`. -/
theorem realConv_const_mul_left (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    realConv (fun y ↦ c * f y) g x = c * realConv f g x := by
  simp only [realConv_def, mul_assoc, integral_const_mul]

/-- Right scalar homogeneity of `PaperLib.ProbabilityTheory.realConv`. -/
theorem realConv_const_mul_right (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    realConv f (fun z ↦ c * g z) x = c * realConv f g x := by
  rw [realConv_comm, realConv_const_mul_left, realConv_comm]

/-- Right convolution with `PaperLib.ProbabilityTheory.centeredRectKernel` expressed as an interval
average. -/
theorem realConv_centeredRectKernel_eq_intervalIntegral {w : ℝ} (hw : 0 < w) (f : ℝ → ℝ) (x : ℝ) :
    realConv f (centeredRectKernel w) x = (1 / w) * ∫ y in (x - w / 2)..(x + w / 2), f y := by
  have hind : (fun y : ℝ ↦ f y * centeredRectKernel w (x - y)) =
      (Set.Icc (x - w / 2) (x + w / 2)).indicator (fun y ↦ (1 / w) * f y) := by
    ext y
    by_cases hy : y ∈ Set.Icc (x - w / 2) (x + w / 2)
    · have hmem : x - y ∈ Set.Icc (-(w / 2)) (w / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [Set.indicator_of_mem hy, centeredRectKernel_of_mem hw hmem, mul_comm]
    · have hnmem : x - y ∉ Set.Icc (-(w / 2)) (w / 2) := by
        intro hmem
        exact hy ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      rw [Set.indicator_of_notMem hy, centeredRectKernel_of_notMem hnmem, mul_zero]
  rw [realConv_def, hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]

/-- Left convolution with `PaperLib.ProbabilityTheory.centeredRectKernel` expressed as an interval
average. -/
theorem centeredRectKernel_realConv_eq_intervalIntegral {w : ℝ} (hw : 0 < w) (f : ℝ → ℝ) (x : ℝ) :
    realConv (centeredRectKernel w) f x = (1 / w) * ∫ y in (x - w / 2)..(x + w / 2), f y := by
  rw [realConv_comm, realConv_centeredRectKernel_eq_intervalIntegral hw]

/-- Evaluation of left convolution with `PaperLib.ProbabilityTheory.centeredRectKernel` via a
global primitive `F` of an integrable function `f`. -/
theorem realConv_centeredRectKernel_eq_primitive {w : ℝ} (hw : 0 < w) {f F : ℝ → ℝ}
    (hf : Integrable f) (hF : ∀ y, HasDerivAt F (f y) y) (x : ℝ) :
    realConv (centeredRectKernel w) f x = (1 / w) * (F (x + w / 2) - F (x - w / 2)) := by
  rw [centeredRectKernel_realConv_eq_intervalIntegral hw,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y) hf.intervalIntegrable]

/-- Evaluation of right convolution with `PaperLib.ProbabilityTheory.centeredRectKernel` via a
global primitive `F` of an integrable function `f`. -/
theorem realConv_centeredRectKernel_right_eq_primitive {w : ℝ} (hw : 0 < w) {f F : ℝ → ℝ}
    (hf : Integrable f) (hF : ∀ y, HasDerivAt F (f y) y) (x : ℝ) :
    realConv f (centeredRectKernel w) x = (1 / w) * (F (x + w / 2) - F (x - w / 2)) := by
  rw [realConv_comm, realConv_centeredRectKernel_eq_primitive hw hf hF]

/-- Closed-form `max`/`min` formula for the convolution of two closed-interval indicators. -/
theorem realConv_restrInterval_restrInterval_eq_max (x₁ x₂ x₃ x₄ x : ℝ) :
    realConv (restrInterval x₁ x₂) (restrInterval x₃ x₄) x =
      max 0 (min x₂ (x - x₃) - max x₁ (x - x₄)) := by
  set a : ℝ := max x₁ (x - x₄)
  set b : ℝ := min x₂ (x - x₃)
  have hmem_iff : ∀ y : ℝ, (x₁ ≤ y ∧ y ≤ x₂) ∧ (x₃ ≤ x - y ∧ x - y ≤ x₄) ↔ a ≤ y ∧ y ≤ b := by
    intro y
    simp only [a, b, max_le_iff, le_min_iff]
    constructor <;> intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  rcases le_or_gt a b with hab | hba
  · have hind : (fun y : ℝ ↦ restrInterval x₁ x₂ y * restrInterval x₃ x₄ (x - y)) =
        (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y
      rw [restrInterval_def, restrInterval_def]
      by_cases hy : y ∈ Set.Icc a b
      · obtain ⟨h1, h2⟩ := (hmem_iff y).mpr hy
        rw [Set.indicator_of_mem hy, ite_eq_left h1, ite_eq_left h2, mul_one]
      · rw [Set.indicator_of_notMem hy]
        have hnot : ¬ ((x₁ ≤ y ∧ y ≤ x₂) ∧ (x₃ ≤ x - y ∧ x - y ≤ x₄)) :=
          fun h ↦ hy ((hmem_iff y).mp h)
        rw [not_and_or] at hnot
        rcases hnot with h1 | h2
        · rw [ite_eq_right h1, zero_mul]
        · rw [ite_eq_right h2, mul_zero]
    rw [realConv_def, hind, integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul,
      mul_one, max_eq_right (sub_nonneg.mpr hab)]
  · have hzero : (fun y : ℝ ↦ restrInterval x₁ x₂ y * restrInterval x₃ x₄ (x - y)) = 0 := by
      ext y
      rw [Pi.zero_apply, restrInterval_def, restrInterval_def]
      have hnot : ¬ ((x₁ ≤ y ∧ y ≤ x₂) ∧ (x₃ ≤ x - y ∧ x - y ≤ x₄)) := by
        intro h
        have hy := (hmem_iff y).mp h
        exact hba.not_ge (hy.1.trans hy.2)
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · rw [ite_eq_right h1, zero_mul]
      · rw [ite_eq_right h2, mul_zero]
    rw [realConv_def, hzero, Pi.zero_def, integral_zero, max_eq_left (sub_neg.mpr hba).le]

/-- Five-branch trapezoid formula for the convolution of two closed-interval indicators
`1_{[x₁, x₂]}` and `1_{[x₃, x₄]}` when `x₁ ≤ x₂` and `x₂ - x₁ ≤ x₄ - x₃`. -/
theorem realConv_restrInterval_restrInterval {x₁ x₂ x₃ x₄ : ℝ}
    (hx₁₂ : x₁ ≤ x₂) (hle : x₂ - x₁ ≤ x₄ - x₃) (x : ℝ) :
    realConv (restrInterval x₁ x₂) (restrInterval x₃ x₄) x =
      if x ≤ x₁ + x₃ then 0
      else if x ≤ x₂ + x₃ then x - x₁ - x₃
      else if x ≤ x₁ + x₄ then x₂ - x₁
      else if x ≤ x₂ + x₄ then x₂ + x₄ - x
      else 0 := by
  rw [realConv_restrInterval_restrInterval_eq_max]
  by_cases h1 : x ≤ x₁ + x₃
  · have hmin : min x₂ (x - x₃) = x - x₃ := min_eq_right (by linarith)
    have hmax : max x₁ (x - x₄) = x₁ := max_eq_left (by linarith)
    rw [ite_eq_left h1, hmin, hmax, max_eq_left (by linarith)]
  · rw [ite_eq_right h1]
    by_cases h2 : x ≤ x₂ + x₃
    · have hmin : min x₂ (x - x₃) = x - x₃ := min_eq_right (by linarith)
      have hmax : max x₁ (x - x₄) = x₁ := max_eq_left (by linarith)
      rw [ite_eq_left h2, hmin, hmax, max_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h2]
      by_cases h3 : x ≤ x₁ + x₄
      · have hmin : min x₂ (x - x₃) = x₂ := min_eq_left (by linarith)
        have hmax : max x₁ (x - x₄) = x₁ := max_eq_left (by linarith)
        rw [ite_eq_left h3, hmin, hmax, max_eq_right (by linarith)]
      · rw [ite_eq_right h3]
        by_cases h4 : x ≤ x₂ + x₄
        · have hmin : min x₂ (x - x₃) = x₂ := min_eq_left (by linarith)
          have hmax : max x₁ (x - x₄) = x - x₄ := max_eq_right (by linarith)
          rw [ite_eq_left h4, hmin, hmax, max_eq_right (by linarith)]
          ring
        · have hmin : min x₂ (x - x₃) = x₂ := min_eq_left (by linarith)
          have hmax : max x₁ (x - x₄) = x - x₄ := max_eq_right (by linarith)
          rw [ite_eq_right h4, hmin, hmax, max_eq_left (by linarith)]

/-- Five-branch trapezoid formula for `realConv (centeredRectKernel w₁) (centeredRectKernel w₂)`
  when
`0 < w₁ ≤ w₂`. -/
theorem realConv_centeredRectKernel_centeredRectKernel
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₁₂ : w₁ ≤ w₂) (x : ℝ) :
    realConv (centeredRectKernel w₁) (centeredRectKernel w₂) x =
      if x ≤ -(w₁ + w₂) / 2 then 0
      else if x ≤ -(w₂ - w₁) / 2 then (2 * x + w₁ + w₂) / (2 * w₁ * w₂)
      else if x ≤ (w₂ - w₁) / 2 then 1 / w₂
      else if x ≤ (w₁ + w₂) / 2 then (w₁ + w₂ - 2 * x) / (2 * w₁ * w₂)
      else 0 := by
  have hk₁ : centeredRectKernel w₁ = fun y ↦ (1 / w₁) * restrInterval (-(w₁ / 2)) (w₁ / 2) y :=
    funext (centeredRectKernel_eq_restrInterval w₁)
  have hk₂ : centeredRectKernel w₂ = fun y ↦ (1 / w₂) * restrInterval (-(w₂ / 2)) (w₂ / 2) y :=
    funext (centeredRectKernel_eq_restrInterval w₂)
  have hconv : realConv (centeredRectKernel w₁) (centeredRectKernel w₂) x =
      (1 / w₁) * ((1 / w₂) *
        realConv (restrInterval (-(w₁ / 2)) (w₁ / 2)) (restrInterval (-(w₂ / 2)) (w₂ / 2)) x) := by
    rw [hk₁, hk₂, realConv_const_mul_left, realConv_const_mul_right]
  have htrap := realConv_restrInterval_restrInterval
    (x₁ := -(w₁ / 2)) (x₂ := w₁ / 2) (x₃ := -(w₂ / 2)) (x₄ := w₂ / 2)
    (by linarith) (by linarith) x
  have hp1 : -(w₁ / 2) + -(w₂ / 2) = -(w₁ + w₂) / 2 := by ring
  have hp2 : w₁ / 2 + -(w₂ / 2) = -(w₂ - w₁) / 2 := by ring
  have hp3 : -(w₁ / 2) + w₂ / 2 = (w₂ - w₁) / 2 := by ring
  have hp4 : w₁ / 2 + w₂ / 2 = (w₁ + w₂) / 2 := by ring
  rw [hp1, hp2, hp3, hp4] at htrap
  rw [hconv, htrap]
  have hw₂ : 0 < w₂ := hw₁.trans_le hw₁₂
  split_ifs <;> field_simp <;> ring

private lemma leftRamp_eq_zero_of_le {w₁ w₂ x : ℝ} (hx : -(w₂ - w₁) / 2 ≤ x) :
    (2 * x + w₂ - w₁) / (2 * w₁ * w₂) *
      restrInterval (-(w₁ + w₂) / 2) (-(w₂ - w₁) / 2) x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have hnum : 2 * (-(w₂ - w₁) / 2) + w₂ - w₁ = 0 := by ring
    rw [hnum, zero_div, zero_mul]
  · rw [restrInterval_of_gt hlt, mul_zero]

private lemma rightRamp_eq_zero_of_le {w₁ w₂ x : ℝ} (hx : x ≤ (w₂ - w₁) / 2) :
    (w₂ - w₁ - 2 * x) / (2 * w₁ * w₂) *
      restrInterval ((w₂ - w₁) / 2) ((w₁ + w₂) / 2) x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have hnum : w₂ - w₁ - 2 * ((w₂ - w₁) / 2) = 0 := by ring
    rw [hnum, zero_div, zero_mul]
  · rw [restrInterval_of_lt hlt, mul_zero]

/-- Closed-interval indicator representation of `realConv (centeredRectKernel w₁)
  (centeredRectKernel w₂)` when
`0 < w₁ ≤ w₂`. -/
theorem realConv_centeredRectKernel_centeredRectKernel_restr {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₁₂ : w₁ ≤ w₂) (x : ℝ) :
    realConv (centeredRectKernel w₁) (centeredRectKernel w₂) x =
      (1 / w₂) * restrInterval (-(w₁ + w₂) / 2) ((w₁ + w₂) / 2) x +
        (2 * x + w₂ - w₁) / (2 * w₁ * w₂) *
          restrInterval (-(w₁ + w₂) / 2) (-(w₂ - w₁) / 2) x +
        (w₂ - w₁ - 2 * x) / (2 * w₁ * w₂) *
          restrInterval ((w₂ - w₁) / 2) ((w₁ + w₂) / 2) x := by
  rw [realConv_centeredRectKernel_centeredRectKernel hw₁ hw₁₂ x]
  have hw₂ : 0 < w₂ := hw₁.trans_le hw₁₂
  split_ifs with h1 h2 h3 h4
  · rw [rightRamp_eq_zero_of_le (by linarith)]
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rw [restrInterval_of_mem ⟨le_rfl, by linarith⟩,
        restrInterval_of_mem ⟨le_rfl, by linarith⟩]
      field_simp; ring
    · rw [restrInterval_of_lt hlt, restrInterval_of_lt hlt]
      ring
  · rw [rightRamp_eq_zero_of_le (by linarith),
      restrInterval_of_mem ⟨by linarith, by linarith⟩,
      restrInterval_of_mem ⟨by linarith, h2⟩]
    field_simp; ring
  · rw [leftRamp_eq_zero_of_le (by linarith), rightRamp_eq_zero_of_le h3,
      restrInterval_of_mem ⟨by linarith, by linarith⟩]
    ring
  · rw [leftRamp_eq_zero_of_le (by linarith),
      restrInterval_of_mem ⟨by linarith, h4⟩,
      restrInterval_of_mem ⟨by linarith, h4⟩]
    field_simp; ring
  · have hgt : (w₁ + w₂) / 2 < x := lt_of_not_ge h4
    rw [restrInterval_of_gt hgt, restrInterval_of_gt (by linarith), restrInterval_of_gt hgt]
    ring

/-- Symmetric tent formula for the self-convolution of
`PaperLib.ProbabilityTheory.centeredRectKernel`. -/
theorem realConv_centeredRectKernel_self (w x : ℝ) :
    realConv (centeredRectKernel w) (centeredRectKernel w) x =
      if |x| ≤ w then (w - |x|) / w ^ 2 else 0 := by
  rcases le_or_gt w 0 with hw | _
  · have hzero : centeredRectKernel w = 0 := funext (centeredRectKernel_of_nonpos hw)
    rw [realConv_def, hzero]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    by_cases hle : |x| ≤ w
    · have hw0 : w = 0 := le_antisymm hw ((abs_nonneg x).trans hle)
      have hx0 : |x| = 0 := le_antisymm (hle.trans hw) (abs_nonneg x)
      rw [ite_eq_left hle, hw0, hx0]
      norm_num
    · rw [ite_eq_right hle]
  · have hk : centeredRectKernel w = fun y ↦ (1 / w) * restrInterval (-(w / 2)) (w / 2) y :=
      funext (centeredRectKernel_eq_restrInterval w)
    have hconv : realConv (centeredRectKernel w) (centeredRectKernel w) x =
        (1 / w) * ((1 / w) *
          realConv (restrInterval (-(w / 2)) (w / 2)) (restrInterval (-(w / 2)) (w / 2)) x) := by
      rw [hk, realConv_const_mul_left, realConv_const_mul_right]
    rw [hconv, realConv_restrInterval_restrInterval_eq_max]
    have hdiff : min (w / 2) (x - -(w / 2)) - max (-(w / 2)) (x - w / 2) = w - |x| := by
      rcases le_total x 0 with hx0 | hx0
      · rw [abs_of_nonpos hx0, min_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [abs_of_nonneg hx0, min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    rw [hdiff]
    by_cases hle : |x| ≤ w
    · rw [ite_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
      ring
    · rw [ite_eq_right hle, max_eq_left (by linarith)]
      ring

/-! ### Support Additivity and Smoothing -/

/-- Support additivity for one-dimensional convolution: if `f` vanishes outside `[a, b]` and `g`
vanishes outside `[c, d]`, then `realConv f g` vanishes outside `[a + c, b + d]`. -/
theorem support_realConv_subset {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : ∀ y ∉ Set.Icc a b, f y = 0) (hg : ∀ z ∉ Set.Icc c d, g z = 0) :
    ∀ x ∉ Set.Icc (a + c) (b + d), realConv f g x = 0 := by
  intro x hx
  have hzero : ∀ y : ℝ, f y * g (x - y) = 0 := by
    intro y
    by_cases hy : y ∈ Set.Icc a b
    · have hsub : x - y ∉ Set.Icc c d := by
        intro hmem
        exact hx ⟨by linarith [hy.1, hmem.1], by linarith [hy.2, hmem.2]⟩
      rw [hg (x - y) hsub, mul_zero]
    · rw [hf y hy, zero_mul]
  simp_rw [realConv_def, hzero, integral_zero]

/-- Support containment for convolution with `PaperLib.ProbabilityTheory.centeredRectKernel`. -/
theorem support_realConv_centeredRectKernel_subset {f : ℝ → ℝ} {a b w : ℝ}
    (hf : ∀ y ∉ Set.Icc a b, f y = 0) :
    ∀ x ∉ Set.Icc (a - w / 2) (b + w / 2), realConv f (centeredRectKernel w) x = 0 := by
  intro x hx
  refine support_realConv_subset hf (fun z hz ↦ centeredRectKernel_of_notMem hz) x ?_
  simpa [sub_eq_add_neg] using hx

private lemma continuous_realConv_centeredRectKernel_centeredRectKernel_of_le {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₁₂ : w₁ ≤ w₂) :
    Continuous (realConv (centeredRectKernel w₁) (centeredRectKernel w₂)) := by
  have hw₂ : 0 < w₂ := hw₁.trans_le hw₁₂
  have hfun : realConv (centeredRectKernel w₁) (centeredRectKernel w₂) = fun x : ℝ ↦
      if x ≤ -(w₁ + w₂) / 2 then 0
      else if x ≤ -(w₂ - w₁) / 2 then (2 * x + w₁ + w₂) / (2 * w₁ * w₂)
      else if x ≤ (w₂ - w₁) / 2 then 1 / w₂
      else if x ≤ (w₁ + w₂) / 2 then (w₁ + w₂ - 2 * x) / (2 * w₁ * w₂)
      else 0 := funext (realConv_centeredRectKernel_centeredRectKernel hw₁ hw₁₂)
  rw [hfun]
  refine continuous_if_le continuous_id' continuous_const continuousOn_const ?_ (fun x hx ↦ ?_)
  · refine (continuous_if_le continuous_id' continuous_const
      (by fun_prop : Continuous fun x : ℝ ↦ (2 * x + w₁ + w₂) / (2 * w₁ * w₂)).continuousOn
      ?_ (fun x hx ↦ ?_)).continuousOn
    · refine (continuous_if_le continuous_id' continuous_const continuousOn_const
        ?_ (fun x hx ↦ ?_)).continuousOn
      · refine (continuous_if_le continuous_id' continuous_const
          (by fun_prop : Continuous fun x : ℝ ↦ (w₁ + w₂ - 2 * x) / (2 * w₁ * w₂)).continuousOn
          continuousOn_const (fun x hx ↦ ?_)).continuousOn
        rw [hx]
        field_simp; ring
      · rw [hx, ite_eq_left (by linarith)]
        field_simp; ring
    · rw [hx, ite_eq_left (by linarith)]
      field_simp; ring
  · rw [hx, ite_eq_left (by linarith)]
    field_simp; ring

/-- Global continuity of the convolution of two positive-width rectangular kernels. -/
theorem continuous_realConv_centeredRectKernel_centeredRectKernel
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    Continuous (realConv (centeredRectKernel w₁) (centeredRectKernel w₂)) := by
  rcases le_total w₁ w₂ with hw₁₂ | hw₂₁
  · exact continuous_realConv_centeredRectKernel_centeredRectKernel_of_le hw₁ hw₁₂
  · have hcomm : realConv (centeredRectKernel w₁) (centeredRectKernel w₂) =
        realConv (centeredRectKernel w₂) (centeredRectKernel w₁) :=
      funext (realConv_comm (centeredRectKernel w₁) (centeredRectKernel w₂))
    rw [hcomm]
    exact continuous_realConv_centeredRectKernel_centeredRectKernel_of_le hw₂ hw₂₁

/-- Smoothing of order one: convolving a $C^r$ function `f` with `centeredRectKernel w` (`w > 0`)
  yields a
$C^{r+1}$ function on `ℝ`. -/
theorem contDiff_realConv_centeredRectKernel {w : ℝ} (hw : 0 < w) {r : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ r f) :
    ContDiff ℝ (r + 1) (realConv (centeredRectKernel w) f) := by
  let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (f x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 x)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have hG_contDiff : ContDiff ℝ (r + 1) G := by
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨_, ?_, fun x ↦ (hG_deriv x).hasFDerivAt⟩
    exact (contDiff_const (c := (1 : ℝ →L[ℝ] ℝ))).smulRight hf
  have hconv : realConv (centeredRectKernel w) f =
      fun x : ℝ ↦ (1 / w) * (G (x + w / 2) - G (x - w / 2)) := by
    ext x
    rw [centeredRectKernel_realConv_eq_intervalIntegral hw]
    have hint1 : IntervalIntegrable f volume 0 (x - w / 2) :=
      hf.continuous.intervalIntegrable 0 (x - w / 2)
    have hint2 : IntervalIntegrable f volume (x - w / 2) (x + w / 2) :=
      hf.continuous.intervalIntegrable (x - w / 2) (x + w / 2)
    have hsub : ∫ t in (x - w / 2)..(x + w / 2), f t = G (x + w / 2) - G (x - w / 2) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      dsimp only [G]
      linarith
    rw [hsub]
  rw [hconv]
  exact ContDiff.mul contDiff_const
    ((hG_contDiff.comp (contDiff_id.add contDiff_const)).sub
      (hG_contDiff.comp (contDiff_id.sub contDiff_const)))

/-- Right-handed smoothing of order one under convolution with
  `PaperLib.ProbabilityTheory.centeredRectKernel`. -/
theorem contDiff_realConv_centeredRectKernel_right {w : ℝ} (hw : 0 < w) {r : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ r f) :
    ContDiff ℝ (r + 1) (realConv f (centeredRectKernel w)) := by
  have hcomm : realConv f (centeredRectKernel w) = realConv (centeredRectKernel w) f :=
    funext (realConv_comm f (centeredRectKernel w))
  rw [hcomm]
  exact contDiff_realConv_centeredRectKernel hw hf

/-! ### Probability-Density Convolution Extremum Principle -/

private lemma isNegInvariant_of_isAddHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    Measure.IsNegInvariant μ := by
  refine ⟨?_⟩
  have hsmul := Measure.map_addHaar_smul μ (by norm_num : (-1 : ℝ) ≠ 0)
  have heq : (fun x : E ↦ (-1 : ℝ) • x) = Neg.neg := by ext x; simp
  rw [heq] at hsmul
  have hcoe : ENNReal.ofReal |((-1 : ℝ) ^ Module.finrank ℝ E)⁻¹| = 1 := by
    simp
  rw [hcoe, one_smul] at hsmul
  exact hsmul

/-- Probability-density convolution extremum principle on a finite-dimensional real normed space
equipped with an explicit additive Haar measure `μ`: if `f` takes values in `[m, M]` and `g ≥ 0`
integrates to `1` against `μ`, then `∫ y, f y * g (x - y) ∂μ ∈ [m, M]`. -/
theorem integral_mul_sub_mem_Icc_of_nonneg_integral_one_measure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {f g : E → ℝ} {m M : ℝ} (x : E)
    (hf : ∀ y, f y ∈ Set.Icc m M) (hg : ∀ z, 0 ≤ g z) (hg_int : ∫ z, g z ∂μ = 1)
    (hint : Integrable (fun y ↦ f y * g (x - y)) μ) :
    (∫ y, f y * g (x - y) ∂μ) ∈ Set.Icc m M := by
  have hneg : Measure.IsNegInvariant μ := isNegInvariant_of_isAddHaarMeasure μ
  have hg_integrable : Integrable g μ := integrable_of_integral_eq_one hg_int
  have hg_sub_integrable : Integrable (fun y ↦ g (x - y)) μ :=
    hg_integrable.comp_sub_left x
  have hg_sub_int : ∫ y, g (x - y) ∂μ = 1 := by
    rw [integral_sub_left_eq_self g μ x, hg_int]
  refine ⟨?_, ?_⟩
  · have hle : ∫ y, m * g (x - y) ∂μ ≤ ∫ y, f y * g (x - y) ∂μ :=
      integral_mono (hg_sub_integrable.const_mul m) hint
        (fun y ↦ mul_le_mul_of_nonneg_right (hf y).1 (hg (x - y)))
    rwa [integral_const_mul, hg_sub_int, mul_one] at hle
  · have hle : ∫ y, f y * g (x - y) ∂μ ≤ ∫ y, M * g (x - y) ∂μ :=
      integral_mono hint (hg_sub_integrable.const_mul M)
        (fun y ↦ mul_le_mul_of_nonneg_right (hf y).2 (hg (x - y)))
    rwa [integral_const_mul, hg_sub_int, mul_one] at hle

/-- Probability-density convolution extremum principle on a finite-dimensional real normed space:
if `f` takes values in `[m, M]` and `g ≥ 0` integrates to `1` against Haar measure, then
`∫ y, f y * g (x - y)` lies in `[m, M]`. -/
theorem integral_mul_sub_mem_Icc_of_nonneg_integral_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {f g : E → ℝ} {m M : ℝ} (x : E)
    (hf : ∀ y, f y ∈ Set.Icc m M) (hg : ∀ z, 0 ≤ g z) (hg_int : ∫ z, g z = 1)
    (hint : Integrable (fun y ↦ f y * g (x - y))) :
    (∫ y, f y * g (x - y)) ∈ Set.Icc m M :=
  integral_mul_sub_mem_Icc_of_nonneg_integral_one_measure volume x hf hg hg_int hint

/-- One-dimensional probability-density convolution extremum principle: if `f` takes values in
`[m, M]` and `g ≥ 0` has Lebesgue integral `1`, then `realConv f g x ∈ [m, M]`. -/
theorem realConv_mem_Icc_of_pdf {f g : ℝ → ℝ} {m M : ℝ} (x : ℝ)
    (hf : ∀ y, f y ∈ Set.Icc m M) (hg : ∀ z, 0 ≤ g z) (hg_int : ∫ z : ℝ, g z = 1)
    (hint : Integrable (fun y ↦ f y * g (x - y))) :
    realConv f g x ∈ Set.Icc m M :=
  integral_mul_sub_mem_Icc_of_nonneg_integral_one x hf hg hg_int hint

/-- One-dimensional probability-density convolution extremum principle under `AEStronglyMeasurable`
regularity of `f`, automatically discharging integrability of the convolution integrand. -/
theorem realConv_mem_Icc_of_pdf_of_aestronglyMeasurable {f g : ℝ → ℝ} {m M : ℝ} (x : ℝ)
    (hf : ∀ y, f y ∈ Set.Icc m M) (hf_meas : AEStronglyMeasurable f volume)
    (hg : ∀ z, 0 ≤ g z) (hg_int : ∫ z : ℝ, g z = 1) :
    realConv f g x ∈ Set.Icc m M := by
  have hg_sub : Integrable (fun y : ℝ ↦ g (x - y)) :=
    (integrable_of_integral_eq_one hg_int).comp_sub_left x
  have hbound : ∀ᵐ y : ℝ, ‖f y‖ ≤ max |m| |M| := ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le m, le_max_left |m| |M|, (hf y).1],
      by linarith [le_abs_self M, le_max_right |m| |M|, (hf y).2]⟩
  exact realConv_mem_Icc_of_pdf x hf hg hg_int (hg_sub.bdd_mul hf_meas hbound)

end PaperLib.ProbabilityTheory
