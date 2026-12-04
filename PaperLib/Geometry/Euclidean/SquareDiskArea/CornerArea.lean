module

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Corner-Disk Area Profile and Continuous Inverse on the Unit Square

This module develops the exact corner-disk area function
$\lambda(s) = \mathrm{vol}(B(c_0, s) \cap [-1/2, 1/2]^2)$ for $0 \le s \le \sqrt{2}$, its
subtended arc angle $\psi(s)$, the threshold $\alpha_0 = \pi/9 + 1/\sqrt{3}$, and the continuous
inverse radius function $\lambda^{-1} : [0, 1] \to [0, \sqrt{2}]$.

## Main declarations

* `EuclideanGeometry.cornerDiskAngle`, `EuclideanGeometry.cornerDiskArea`,
  `EuclideanGeometry.cornerDiskThreshold`, `EuclideanGeometry.cornerDiskRadius`.
* `EuclideanGeometry.cornerDiskArea_eq_volume_real`,
  `EuclideanGeometry.diskSquareArea_squareCorner_one`: exact planar Lebesgue volume agreement on
  $[0, \sqrt{2}]$.
* `EuclideanGeometry.hasDerivAt_cornerDiskArea`, `EuclideanGeometry.continuousOn_cornerDiskArea`,
  `EuclideanGeometry.strictMonoOn_cornerDiskArea`: regularity, derivative $s \psi(s)$ on
  $(0, 1) \cup (1, \sqrt{2})$, and strict monotonicity on $[0, \sqrt{2}]$.
* `EuclideanGeometry.cornerDiskArea_one`, `EuclideanGeometry.cornerDiskArea_two_div_sqrt_three`,
  `EuclideanGeometry.cornerDiskArea_sqrt_five_div_two`, `EuclideanGeometry.cornerDiskArea_sqrt_two`.
* `EuclideanGeometry.cornerDiskArea_cornerDiskRadius`,
  `EuclideanGeometry.cornerDiskRadius_cornerDiskArea`,
  `EuclideanGeometry.strictMonoOn_cornerDiskRadius`,
  `EuclideanGeometry.continuousOn_cornerDiskRadius`.

## Source correspondence

* Subsection `\label{subsec:eucl-square-disk-area}`:
  - Theorem `\label{thm:eucl-corner-disk-area}`:
    `EuclideanGeometry.cornerDiskAngle`, `EuclideanGeometry.cornerDiskArea`,
    `EuclideanGeometry.cornerDiskThreshold`, `EuclideanGeometry.cornerDiskRadius`,
    `EuclideanGeometry.cornerDiskArea_eq_volume_real`,
    `EuclideanGeometry.hasDerivAt_cornerDiskArea`,
    `EuclideanGeometry.strictMonoOn_cornerDiskArea`,
    `EuclideanGeometry.continuousOn_cornerDiskArea`,
    `EuclideanGeometry.continuousOn_cornerDiskRadius`.
-/

public section

namespace EuclideanGeometry

open MeasureTheory Metric Real Set Topology

/-! ### Corner-disk arc angle, area profile, and threshold constant -/

private lemma arcsin_half_eq : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- Arc angle $\psi(s)$ subtended at a unit-square corner by the circular arc of radius $s$ lying
inside the unit square: $\pi/2$ for $s \le 1$ and $\arcsin(2/s^2 - 1)$ for $s > 1$. -/
noncomputable def cornerDiskAngle (s : ℝ) : ℝ :=
  if s ≤ 1 then Real.pi / 2 else Real.arcsin (2 / s ^ 2 - 1)

/-- Definitional unfolding of `EuclideanGeometry.cornerDiskAngle`. -/
lemma cornerDiskAngle_def (s : ℝ) :
    cornerDiskAngle s = if s ≤ 1 then Real.pi / 2 else Real.arcsin (2 / s ^ 2 - 1) := by
  rfl

/-- On $(-\infty, 1]$, `cornerDiskAngle s` equals $\pi / 2$. -/
lemma cornerDiskAngle_of_le_one {s : ℝ} (hs : s ≤ 1) :
    cornerDiskAngle s = Real.pi / 2 := by
  rw [cornerDiskAngle_def]
  exact ite_eq_left hs

/-- On $[1, \infty)$, `cornerDiskAngle s` equals $\arcsin(2 / s^2 - 1)$. -/
lemma cornerDiskAngle_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    cornerDiskAngle s = Real.arcsin (2 / s ^ 2 - 1) := by
  rw [cornerDiskAngle_def]
  split_ifs with h
  · have hs1 : s = 1 := le_antisymm h hs
    subst hs1
    norm_num [Real.arcsin_one]
  · rfl

/-- Exact value of `cornerDiskAngle` at $s = 1$. -/
@[simp, grind =]
lemma cornerDiskAngle_one : cornerDiskAngle 1 = Real.pi / 2 :=
  cornerDiskAngle_of_le_one le_rfl

/-- Exact value of `cornerDiskAngle` at $s = 2 / \sqrt{3}$. -/
lemma cornerDiskAngle_two_div_sqrt_three :
    cornerDiskAngle (2 / Real.sqrt 3) = Real.pi / 6 := by
  have hsq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hgt : 1 ≤ 2 / Real.sqrt 3 := by
    have hpos : 0 < 2 / Real.sqrt 3 := by positivity
    nlinarith [hsq]
  rw [cornerDiskAngle_of_one_le hgt, hsq]
  have harg : 2 / (4 / 3 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [harg, arcsin_half_eq]

/-- Exact value of `cornerDiskAngle` at $s = \sqrt{2}$. -/
@[simp, grind =]
lemma cornerDiskAngle_sqrt_two : cornerDiskAngle (Real.sqrt 2) = 0 := by
  have hgt : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [cornerDiskAngle_of_one_le hgt, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Positivity of `cornerDiskAngle s` for $s < \sqrt{2}$. -/
lemma cornerDiskAngle_pos {s : ℝ} (hs : s < Real.sqrt 2) : 0 < cornerDiskAngle s := by
  by_cases h1 : s ≤ 1
  · rw [cornerDiskAngle_of_le_one h1]
    positivity
  · push Not at h1
    rw [cornerDiskAngle_of_one_le h1.le]
    have hsq : s ^ 2 < 2 := by
      calc s ^ 2 < (Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ hs (by linarith) (by norm_num)
        _ = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < 2 / s ^ 2 - 1 := by
      rw [sub_pos, one_lt_div (by positivity)]
      exact hsq
    exact Real.arcsin_pos.mpr hpos

/-- Corner-disk area function $\lambda(s)$ on $[0, \sqrt{2}]$:
$\frac{\pi}{4} s^2$ for $s \le 1$, and $\frac{1}{2} s^2 \arcsin(2/s^2 - 1) + \sqrt{s^2 - 1}$ for
$s > 1$. -/
noncomputable def cornerDiskArea (s : ℝ) : ℝ :=
  if s ≤ 1 then Real.pi / 4 * s ^ 2
  else s ^ 2 / 2 * Real.arcsin (2 / s ^ 2 - 1) + Real.sqrt (s ^ 2 - 1)

/-- Definitional unfolding of `EuclideanGeometry.cornerDiskArea`. -/
lemma cornerDiskArea_def (s : ℝ) :
    cornerDiskArea s =
      if s ≤ 1 then Real.pi / 4 * s ^ 2
      else s ^ 2 / 2 * Real.arcsin (2 / s ^ 2 - 1) + Real.sqrt (s ^ 2 - 1) := by
  rfl

/-- Closed form of `cornerDiskArea` on $(-\infty, 1]$. -/
lemma cornerDiskArea_of_le_one {s : ℝ} (hs : s ≤ 1) :
    cornerDiskArea s = Real.pi / 4 * s ^ 2 := by
  rw [cornerDiskArea_def]
  exact ite_eq_left hs

/-- Closed form of `cornerDiskArea` on $[1, \infty)$. -/
lemma cornerDiskArea_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    cornerDiskArea s = s ^ 2 / 2 * Real.arcsin (2 / s ^ 2 - 1) + Real.sqrt (s ^ 2 - 1) := by
  rw [cornerDiskArea_def]
  split_ifs with h
  · have hs1 : s = 1 := le_antisymm h hs
    subst hs1
    norm_num [Real.arcsin_one]
    ring
  · rfl

/-- Critical corner-disk area threshold $\alpha_0 = \frac{\pi}{9} + \frac{1}{\sqrt{3}}$. -/
noncomputable def cornerDiskThreshold : ℝ :=
  Real.pi / 9 + 1 / Real.sqrt 3

/-- Definitional unfolding of `EuclideanGeometry.cornerDiskThreshold`. -/
lemma cornerDiskThreshold_def :
    cornerDiskThreshold = Real.pi / 9 + 1 / Real.sqrt 3 := by
  rfl

/-- Exact value `cornerDiskArea 0 = 0`. -/
@[simp, grind =]
lemma cornerDiskArea_zero : cornerDiskArea 0 = 0 := by
  rw [cornerDiskArea_of_le_one (by norm_num)]
  ring

/-- Exact value `cornerDiskArea 1 = π / 4`. -/
@[simp, grind =]
lemma cornerDiskArea_one : cornerDiskArea 1 = Real.pi / 4 := by
  rw [cornerDiskArea_of_le_one le_rfl]
  ring

/-- Exact value `cornerDiskArea (2 / √3) = cornerDiskThreshold = π / 9 + 1 / √3`. -/
theorem cornerDiskArea_two_div_sqrt_three :
    cornerDiskArea (2 / Real.sqrt 3) = cornerDiskThreshold := by
  have hsq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hge : 1 ≤ 2 / Real.sqrt 3 := by
    have hpos : 0 < 2 / Real.sqrt 3 := by positivity
    nlinarith [hsq]
  rw [cornerDiskArea_of_one_le hge, hsq, cornerDiskThreshold_def]
  have hsqrt : Real.sqrt (4 / 3 - 1 : ℝ) = 1 / Real.sqrt 3 := by
    have h1 : (4 / 3 - 1 : ℝ) = (1 / Real.sqrt 3) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h1, Real.sqrt_sq (by positivity)]
  have harg : 2 / (4 / 3 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [hsqrt, harg, arcsin_half_eq]
  ring

/-- Exact value `cornerDiskArea (√5 / 2) = 5 / 8 * arcsin (3 / 5) + 1 / 2`. -/
theorem cornerDiskArea_sqrt_five_div_two :
    cornerDiskArea (Real.sqrt 5 / 2) = 5 / 8 * Real.arcsin (3 / 5) + 1 / 2 := by
  have hsq : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hge : 1 ≤ Real.sqrt 5 / 2 := by
    have hpos : 0 < Real.sqrt 5 / 2 := by positivity
    nlinarith [hsq]
  rw [cornerDiskArea_of_one_le hge, hsq]
  have hsqrt : Real.sqrt (5 / 4 - 1 : ℝ) = 1 / 2 := by
    have h1 : (5 / 4 - 1 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Exact value `cornerDiskArea √2 = 1`. -/
@[simp, grind =]
theorem cornerDiskArea_sqrt_two : cornerDiskArea (Real.sqrt 2) = 1 := by
  have hge : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [cornerDiskArea_of_one_le hge, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Derivative, continuity, and strict monotonicity -/

/-- Exact derivative of `cornerDiskArea` on $(0, 1) \cup (1, \sqrt{2})$:
$\lambda'(s) = s \cdot \psi(s)$. -/
theorem hasDerivAt_cornerDiskArea {s : ℝ} (hs : s ∈ Ioo 0 1 ∪ Ioo 1 (Real.sqrt 2)) :
    HasDerivAt cornerDiskArea (s * cornerDiskAngle s) s := by
  rcases hs with ⟨hs0, hs1⟩ | ⟨hs1, hs2⟩
  · have hev : cornerDiskArea =ᶠ[nhds s] fun t ↦ Real.pi / 4 * t ^ 2 := by
      filter_upwards [eventually_lt_nhds hs1] with t ht
      exact cornerDiskArea_of_le_one ht.le
    rw [cornerDiskAngle_of_le_one hs1.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h := (hasDerivAt_pow 2 s).const_mul (Real.pi / 4)
    convert h using 1
    ring
  · have hs0 : 0 < s := by linarith
    have hs_sq_gt : 1 < s ^ 2 := by nlinarith
    have hs_sq_lt : s ^ 2 < 2 := by
      calc s ^ 2 < (Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ hs2 hs0.le (by norm_num)
        _ = 2 := Real.sq_sqrt (by norm_num)
    have hev : cornerDiskArea =ᶠ[nhds s]
        fun t ↦ t ^ 2 / 2 * Real.arcsin (2 / t ^ 2 - 1) + Real.sqrt (t ^ 2 - 1) := by
      filter_upwards [eventually_gt_nhds hs1] with t ht
      exact cornerDiskArea_of_one_le ht.le
    rw [cornerDiskAngle_of_one_le hs1.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hu_lt : 2 / s ^ 2 - 1 < 1 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      linarith
    have hu_gt : -1 < 2 / s ^ 2 - 1 := by
      have : 0 < 2 / s ^ 2 := by positivity
      linarith
    have h_inner : HasDerivAt (fun t : ℝ ↦ 2 / t ^ 2 - 1) (-4 / s ^ 3) s := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s :=
        hpow.inv (by positivity)
      have hmul : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * (t ^ 2)⁻¹)
          (2 * (-(2 * s) / (s ^ 2) ^ 2)) s :=
        hinv.const_mul 2
      have hsub := hmul.sub_const 1
      convert hsub using 1
      · ext t
        simp [div_eq_mul_inv]
      · field_simp
        ring
    have h_arcsin : HasDerivAt (fun t : ℝ ↦ Real.arcsin (2 / t ^ 2 - 1))
        ((1 / Real.sqrt (1 - (2 / s ^ 2 - 1) ^ 2)) * (-4 / s ^ 3)) s :=
      HasDerivAt.comp s (Real.hasDerivAt_arcsin hu_gt.ne' hu_lt.ne) h_inner
    have h_halfsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
      simpa using (hasDerivAt_pow 2 s).div_const 2
    have h_term1 := h_halfsq.mul h_arcsin
    have h_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1))
        (s / Real.sqrt (s ^ 2 - 1)) s := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).sub_const 1
      have hcomp := hsub.sqrt (by linarith)
      convert hcomp using 1
      field_simp
    have h_rad : Real.sqrt (1 - (2 / s ^ 2 - 1) ^ 2) = 2 * Real.sqrt (s ^ 2 - 1) / s ^ 2 := by
      have hpos_rhs : 0 ≤ 2 * Real.sqrt (s ^ 2 - 1) / s ^ 2 := by positivity
      rw [← Real.sqrt_sq hpos_rhs]
      congr 1
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
      field_simp
      ring
    convert h_term1.add h_sqrt using 1
    rw [h_rad]
    have hsq_pos : 0 < Real.sqrt (s ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
    field_simp
    ring

/-- Continuity of `EuclideanGeometry.cornerDiskArea` on $[0, \sqrt{2}]$. -/
theorem continuousOn_cornerDiskArea :
    ContinuousOn cornerDiskArea (Icc 0 (Real.sqrt 2)) := by
  have hc1 : ContinuousOn cornerDiskArea (Icc 0 1) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn.congr fun s hs ↦
      cornerDiskArea_of_le_one hs.2
  have hc2 : ContinuousOn cornerDiskArea (Icc 1 (Real.sqrt 2)) := by
    have hcont : ContinuousOn
        (fun s : ℝ ↦ s ^ 2 / 2 * Real.arcsin (2 / s ^ 2 - 1) + Real.sqrt (s ^ 2 - 1))
        (Icc 1 (Real.sqrt 2)) := by
      refine ContinuousOn.add ?_ ?_
      · refine ((continuous_pow 2).div_const 2).continuousOn.mul ?_
        refine Real.continuous_arcsin.comp_continuousOn ?_
        exact (continuousOn_const.div (continuous_pow 2).continuousOn
          fun s hs ↦ by have : 0 < s := lt_of_lt_of_le zero_lt_one hs.1; positivity).sub
          continuousOn_const
      · exact Real.continuous_sqrt.comp_continuousOn
          ((continuous_pow 2).sub continuous_const).continuousOn
    exact hcont.congr fun s hs ↦ cornerDiskArea_of_one_le hs.1
  have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hunion : Icc (0 : ℝ) (Real.sqrt 2) = Icc 0 1 ∪ Icc 1 (Real.sqrt 2) :=
    (Icc_union_Icc_eq_Icc zero_le_one h1_le).symm
  rw [hunion]
  exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc

/-- Strict monotonicity of `EuclideanGeometry.cornerDiskArea` on $[0, \sqrt{2}]$. -/
theorem strictMonoOn_cornerDiskArea :
    StrictMonoOn cornerDiskArea (Icc 0 (Real.sqrt 2)) := by
  have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmono1 : StrictMonoOn cornerDiskArea (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (continuousOn_cornerDiskArea.mono (Icc_subset_Icc_right h1_le)) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_cornerDiskArea (Or.inl hs)).deriv]
    exact mul_pos hs.1 (cornerDiskAngle_pos (hs.2.trans_le h1_le))
  have hmono2 : StrictMonoOn cornerDiskArea (Icc 1 (Real.sqrt 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 (Real.sqrt 2))
      (continuousOn_cornerDiskArea.mono (Icc_subset_Icc_left zero_le_one)) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_cornerDiskArea (Or.inr hs)).deriv]
    exact mul_pos (by linarith [hs.1]) (cornerDiskAngle_pos hs.2)
  intro x hx y hy hxy
  by_cases hx1 : x ≤ 1
  · by_cases hy1 : y ≤ 1
    · exact hmono1 ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy
    · push Not at hy1
      rcases eq_or_lt_of_le hx1 with rfl | hxlt
      · exact hmono2 ⟨le_rfl, h1_le⟩ ⟨hy1.le, hy.2⟩ hy1
      · exact (hmono1 ⟨hx.1, hx1⟩ ⟨zero_le_one, le_rfl⟩ hxlt).trans
          (hmono2 ⟨le_rfl, h1_le⟩ ⟨hy1.le, hy.2⟩ hy1)
  · push Not at hx1
    exact hmono2 ⟨hx1.le, hx.2⟩ ⟨(hx1.trans hxy).le, hy.2⟩ hxy

/-! ### Exact planar Lebesgue volume agreement -/

private lemma arcsin_sub_arcsin_sqrt_eq {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ Real.sqrt 2) :
    Real.arcsin (1 / s) - Real.arcsin (Real.sqrt (s ^ 2 - 1) / s) =
      Real.arcsin (2 / s ^ 2 - 1) := by
  have hs0 : 0 < s := by linarith
  have hs_sq_le : s ^ 2 ≤ 2 := by
    calc s ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hs0.le hs2 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  set α := Real.arcsin (1 / s)
  have h1s_le : 1 / s ≤ 1 := (div_le_one hs0).mpr hs1.le
  have h1s_ge : -1 ≤ 1 / s := by linarith [div_nonneg zero_le_one hs0.le]
  have hsinα : Real.sin α = 1 / s := Real.sin_arcsin h1s_ge h1s_le
  have hcosα : Real.cos α = Real.sqrt (s ^ 2 - 1) / s := by
    rw [Real.cos_arcsin, div_pow, one_pow]
    have h1 : 1 - 1 / s ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hs0.le]
  have hβ : Real.arcsin (Real.sqrt (s ^ 2 - 1) / s) = Real.pi / 2 - α := by
    rw [← hcosα, ← Real.sin_pi_div_two_sub, Real.arcsin_sin]
    · linarith [Real.arcsin_le_pi_div_two (1 / s), Real.pi_pos]
    · linarith [Real.arcsin_nonneg.mpr (div_nonneg zero_le_one hs0.le)]
  rw [hβ]
  have hα_hi : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hα_lo : Real.pi / 4 ≤ α := by
    have hsin_pi4 : Real.sin (Real.pi / 4) ≤ 1 / s := by
      rw [Real.sin_pi_div_four]
      have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (1 / s) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num), div_pow, one_pow]
        have : 2 / (2 : ℝ) ^ 2 = 1 / 2 := by norm_num
        rw [this, one_div_le_one_div (by norm_num) (by positivity)]
        exact hs_sq_le
      nlinarith [Real.sqrt_nonneg 2, div_nonneg zero_le_one hs0.le]
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4)
      (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 2)]
    exact Real.arcsin_le_arcsin hsin_pi4
  have hdiff : α - (Real.pi / 2 - α) = 2 * α - Real.pi / 2 := by ring
  rw [hdiff]
  have hsin_eq : Real.sin (2 * α - Real.pi / 2) = 2 / s ^ 2 - 1 := by
    rw [Real.sin_sub_pi_div_two, Real.cos_two_mul', Real.cos_sq', hsinα]
    ring
  rw [← hsin_eq, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- Exact volume identity: for $0 \le s \le \sqrt{2}$, `cornerDiskArea s` equals the planar
Lebesgue area of $B(c_0, s) \cap [-1/2, 1/2]^2$. -/
theorem cornerDiskArea_eq_volume_real {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ Real.sqrt 2) :
    cornerDiskArea s = volume.real (closedBall (squareCorner 1 0) s ∩ centeredSquare 1) := by
  have htr : volume (closedBall (squareCorner 1 0) s ∩ centeredSquare 1) =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) s ∩ unitCoordSquare) := by
    have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + squareCorner 1 0) ⁻¹'
        (closedBall (squareCorner 1 0) s ∩ centeredSquare 1) =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) s ∩ unitCoordSquare := by
      ext p
      have hd : dist (p + squareCorner 1 0) (squareCorner 1 0) = dist p 0 := by
        rw [dist_eq_norm, add_sub_cancel_right, dist_zero_right]
      simp only [mem_preimage, mem_inter_iff, mem_closedBall]
      rw [hd]
      simp only [mem_centeredSquare_iff, mem_unitCoordSquare_iff, mem_Icc, PiLp.add_apply,
        squareCorner_zero, planarPoint_apply_zero, planarPoint_apply_one]
      constructor <;> rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ <;>
        exact ⟨h1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hm : MeasurableSet (closedBall (squareCorner 1 0) s ∩ centeredSquare 1) :=
      isClosed_closedBall.measurableSet.inter (measurableSet_centeredSquare 1)
    rw [← hpre, (measurePreserving_add_right volume (squareCorner 1 0)).measure_preimage
      hm.nullMeasurableSet]
  rw [measureReal_def, htr, ← measureReal_def]
  by_cases hs1 : s ≤ 1
  · rw [cornerDiskArea_of_le_one hs1]
    have hset : closedBall (0 : EuclideanSpace ℝ (Fin 2)) s ∩ unitCoordSquare =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) s ∩ {p | 0 ≤ p 0 ∧ 0 ≤ p 1} := by
      ext p
      simp only [mem_inter_iff, mem_closedBall, mem_unitCoordSquare_iff, mem_Icc, mem_ofPred_eq]
      constructor
      · rintro ⟨hp, ⟨h0l, _⟩, ⟨h1l, _⟩⟩
        exact ⟨hp, h0l, h1l⟩
      · rintro ⟨hp, h0l, h1l⟩
        have hsq := dist_sq_eq p 0
        have hle : dist p 0 ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
        simp only [PiLp.zero_apply, sub_zero] at hsq
        have h0u : p 0 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
        have h1u : p 1 ≤ 1 := by nlinarith [sq_nonneg (p 0)]
        exact ⟨hp, ⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    rw [hset]
    have hq := volume_real_closedBall_inter_quadrant_ne (0 : EuclideanSpace ℝ (Fin 2)) hs0
    simp only [PiLp.zero_apply] at hq
    rw [hq]
    ring
  · push Not at hs1
    rw [cornerDiskArea_of_one_le hs1.le]
    let T : Set (ℝ × ℝ) := {q | q.1 ∈ Icc 0 1 ∧ q.2 ∈ Icc 0 1 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ s ^ 2}
    have hT_meas : MeasurableSet T :=
      (measurableSet_Icc.preimage measurable_fst).inter
        ((measurableSet_Icc.preimage measurable_snd).inter
          (measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
            measurable_const))
    have hpre : planarMeasurableEquiv ⁻¹' T =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) s ∩ unitCoordSquare := by
      ext p
      simp only [T, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_closedBall,
        mem_unitCoordSquare_iff, planarMeasurableEquiv_apply]
      have hsq : dist p 0 ≤ s ↔ p 0 ^ 2 + p 1 ^ 2 ≤ s ^ 2 := by
        rw [← sq_le_sq₀ dist_nonneg hs0, dist_sq_eq]
        simp
      rw [hsq]
      tauto
    set a := Real.sqrt (s ^ 2 - 1) with ha_def
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
    have ha_sq : a ^ 2 = s ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hs_sq_le : s ^ 2 ≤ 2 := by
      calc s ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hs0 hs2 2
        _ = 2 := Real.sq_sqrt (by norm_num)
    have ha_le_one : a ≤ 1 := by nlinarith
    have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
        (Icc 0 1).indicator (fun x ↦ ENNReal.ofReal (min 1 (Real.sqrt (s ^ 2 - x ^ 2)))) x := by
      intro x
      by_cases hx : x ∈ Icc 0 1
      · rw [Set.indicator_of_mem hx]
        have hsub_nn : 0 ≤ s ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have heq : Prod.mk x ⁻¹' T = Icc 0 (min 1 (Real.sqrt (s ^ 2 - x ^ 2))) := by
          ext y
          simp only [mem_preimage, T, mem_ofPred_eq, hx, true_and]
          simp only [mem_Icc, le_min_iff]
          constructor
          · rintro ⟨⟨hy0, hy1⟩, hsq⟩
            refine ⟨hy0, hy1, ?_⟩
            rw [Real.le_sqrt hy0 hsub_nn]
            linarith
          · rintro ⟨hy0, hy1, hys⟩
            rw [Real.le_sqrt hy0 hsub_nn] at hys
            exact ⟨⟨hy0, hy1⟩, by linarith⟩
        rw [heq, Real.volume_Icc, sub_zero]
      · rw [Set.indicator_of_notMem hx]
        have heq : Prod.mk x ⁻¹' T = ∅ := by
          ext y
          simp only [mem_preimage, T, mem_ofPred_eq, hx, false_and, mem_empty_iff_false]
        rw [heq, measure_empty]
    have hf_cont : Continuous (fun x : ℝ ↦ min 1 (Real.sqrt (s ^ 2 - x ^ 2))) :=
      continuous_const.min (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
    have hf_nn : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
        0 ≤ min 1 (Real.sqrt (s ^ 2 - x ^ 2)) :=
      Filter.Eventually.of_forall fun _ ↦ le_min zero_le_one (Real.sqrt_nonneg _)
    have hvol_eq : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) s ∩ unitCoordSquare) =
        ∫ x in (0 : ℝ)..1, min 1 (Real.sqrt (s ^ 2 - x ^ 2)) := by
      rw [measureReal_def, ← hpre,
        volume_preserving_planarMeasurableEquiv.measure_preimage hT_meas.nullMeasurableSet,
        Measure.prod_apply hT_meas]
      simp_rw [hsec]
      rw [lintegral_indicator measurableSet_Icc,
        ← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc hf_nn,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
          fun _ _ ↦ le_min zero_le_one (Real.sqrt_nonneg _)),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    rw [hvol_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a 1)]
    have hint1 : ∫ x in (0 : ℝ)..a, min 1 (Real.sqrt (s ^ 2 - x ^ 2)) = a := by
      have hcongr : EqOn (fun x ↦ min 1 (Real.sqrt (s ^ 2 - x ^ 2))) (fun _ ↦ (1 : ℝ))
          (uIcc 0 a) := by
        intro x hx
        rw [uIcc_of_le ha_pos.le] at hx
        have hge : 1 ≤ Real.sqrt (s ^ 2 - x ^ 2) := by
          rw [Real.le_sqrt zero_le_one (by nlinarith [hx.1, hx.2])]
          nlinarith [hx.1, hx.2]
        exact min_eq_left hge
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hint2 : ∫ x in a..1, min 1 (Real.sqrt (s ^ 2 - x ^ 2)) =
        s ^ 2 / 2 * (Real.arcsin (1 / s) - Real.arcsin (a / s)) := by
      have hcongr : EqOn (fun x ↦ min 1 (Real.sqrt (s ^ 2 - x ^ 2)))
          (fun x ↦ Real.sqrt (s ^ 2 - x ^ 2)) (uIcc a 1) := by
        intro x hx
        rw [uIcc_of_le ha_le_one] at hx
        have hle : Real.sqrt (s ^ 2 - x ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_left zero_le_one]
          nlinarith [hx.1, hx.2]
        exact min_eq_right hle
      rw [intervalIntegral.integral_congr hcongr]
      let F : ℝ → ℝ := fun x ↦ x * Real.sqrt (s ^ 2 - x ^ 2) / 2 + s ^ 2 / 2 * Real.arcsin (x / s)
      have hderiv : ∀ x ∈ uIcc a 1, HasDerivAt F (Real.sqrt (s ^ 2 - x ^ 2)) x := by
        intro x hx
        rw [uIcc_of_le ha_le_one] at hx
        have hpos_rad : 0 < s ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hx_div_lt : x / s < 1 := (div_lt_one (by linarith)).mpr (by linarith [hx.2])
        have hx_div_gt : -1 < x / s := by
          have : 0 ≤ x / s := div_nonneg (by linarith [hx.1]) (by linarith)
          linarith
        have h1 : HasDerivAt (fun t ↦ Real.sqrt (s ^ 2 - t ^ 2))
            (-x / Real.sqrt (s ^ 2 - x ^ 2)) x := by
          have hsub : HasDerivAt (fun t ↦ s ^ 2 - t ^ 2) (-2 * x) x := by
            have := (hasDerivAt_const x (s ^ 2)).sub (hasDerivAt_pow 2 x)
            convert this using 1
            ring
          have hcomp := hsub.sqrt hpos_rad.ne'
          convert hcomp using 1
          field_simp
        have h2 : HasDerivAt (fun t ↦ t * Real.sqrt (s ^ 2 - t ^ 2) / 2)
            ((Real.sqrt (s ^ 2 - x ^ 2) + x * (-x / Real.sqrt (s ^ 2 - x ^ 2))) / 2) x := by
          simpa using ((hasDerivAt_id x).mul h1).div_const 2
        have h3 : HasDerivAt (fun t ↦ s ^ 2 / 2 * Real.arcsin (t / s))
            (s ^ 2 / 2 * (1 / Real.sqrt (1 - (x / s) ^ 2) * (1 / s))) x := by
          have hdiv : HasDerivAt (fun t ↦ t / s) (1 / s) x := by
            simpa using (hasDerivAt_id x).div_const s
          exact (HasDerivAt.comp x (Real.hasDerivAt_arcsin hx_div_gt.ne' hx_div_lt.ne)
            hdiv).const_mul (s ^ 2 / 2)
        have hrad : Real.sqrt (1 - (x / s) ^ 2) = Real.sqrt (s ^ 2 - x ^ 2) / s := by
          rw [div_pow]
          have heq : 1 - x ^ 2 / s ^ 2 = (s ^ 2 - x ^ 2) / s ^ 2 := by field_simp
          rw [heq, Real.sqrt_div hpos_rad.le, Real.sqrt_sq hs0]
        convert h2.add h3 using 1
        rw [hrad]
        have hsq_pos : 0 < Real.sqrt (s ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hpos_rad
        have hsq_sq : Real.sqrt (s ^ 2 - x ^ 2) ^ 2 = s ^ 2 - x ^ 2 := Real.sq_sqrt hpos_rad.le
        field_simp
        nlinarith [hsq_sq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).intervalIntegrable
          a 1)]
      simp only [F, one_pow, one_mul, ha_sq]
      have h1 : s ^ 2 - (s ^ 2 - 1) = 1 := by ring
      rw [h1, Real.sqrt_one, mul_one, ← ha_def]
      ring
    rw [hint1, hint2, arcsin_sub_arcsin_sqrt_eq hs1 hs2]
    ring

/-- For any corner $i \in \mathrm{Fin}\,4$ of the unit square and $0 \le s \le \sqrt{2}$,
`diskSquareArea 1 s (squareCorner 1 i) = cornerDiskArea s`. -/
theorem diskSquareArea_squareCorner_one {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ Real.sqrt 2)
    (i : Fin 4) :
    diskSquareArea 1 s (squareCorner 1 i) = cornerDiskArea s := by
  obtain ⟨k, hk⟩ := exists_squareCornerPerm_eq i 0
  rw [← diskSquareArea_squareSymmetry k 1 s (squareCorner 1 i), squareSymmetry_squareCorner, hk,
    diskSquareArea_def, cornerDiskArea_eq_volume_real hs0 hs2]

/-! ### Continuous inverse `cornerDiskRadius` on $[0, 1]$ -/

/-- Image of $[0, \sqrt{2}]$ under `EuclideanGeometry.cornerDiskArea` is $[0, 1]$. -/
theorem cornerDiskArea_image_Icc :
    cornerDiskArea '' Icc 0 (Real.sqrt 2) = Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← cornerDiskArea_zero]
      exact strictMonoOn_cornerDiskArea.monotoneOn ⟨le_rfl, Real.sqrt_nonneg 2⟩ hs hs.1
    · rw [← cornerDiskArea_sqrt_two]
      exact strictMonoOn_cornerDiskArea.monotoneOn hs ⟨Real.sqrt_nonneg 2, le_rfl⟩ hs.2
  · intro t ht
    rw [← cornerDiskArea_zero, ← cornerDiskArea_sqrt_two] at ht
    exact intermediate_value_Icc (Real.sqrt_nonneg 2) continuousOn_cornerDiskArea ht

/-- Inverse corner-disk radius function $\lambda^{-1} : [0, 1] \to [0, \sqrt{2}]$ such that
`cornerDiskArea (cornerDiskRadius t) = t` for all $t \in [0, 1]$. -/
noncomputable def cornerDiskRadius (t : ℝ) : ℝ :=
  Function.invFunOn cornerDiskArea (Icc 0 (Real.sqrt 2)) t

/-- Definitional unfolding of `EuclideanGeometry.cornerDiskRadius`. -/
lemma cornerDiskRadius_def (t : ℝ) :
    cornerDiskRadius t = Function.invFunOn cornerDiskArea (Icc 0 (Real.sqrt 2)) t := by
  rfl

/-- For every $t \in [0, 1]$, `cornerDiskRadius t ∈ [0, √2]`. -/
lemma cornerDiskRadius_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 1) :
    cornerDiskRadius t ∈ Icc 0 (Real.sqrt 2) := by
  rw [← cornerDiskArea_image_Icc] at ht
  exact Function.invFunOn_mem ht

/-- Right-inverse identity: `cornerDiskArea (cornerDiskRadius t) = t` for $t \in [0, 1]$. -/
@[simp, grind =]
theorem cornerDiskArea_cornerDiskRadius {t : ℝ} (ht : t ∈ Icc 0 1) :
    cornerDiskArea (cornerDiskRadius t) = t := by
  rw [← cornerDiskArea_image_Icc] at ht
  exact Function.invFunOn_eq ht

/-- Left-inverse identity: `cornerDiskRadius (cornerDiskArea s) = s` for $s \in [0, \sqrt{2}]$. -/
@[simp, grind =]
theorem cornerDiskRadius_cornerDiskArea {s : ℝ} (hs : s ∈ Icc 0 (Real.sqrt 2)) :
    cornerDiskRadius (cornerDiskArea s) = s := by
  have hmem : cornerDiskArea s ∈ Icc 0 1 := by
    rw [← cornerDiskArea_image_Icc]
    exact ⟨s, hs, rfl⟩
  exact strictMonoOn_cornerDiskArea.injOn (cornerDiskRadius_mem_Icc hmem) hs
    (cornerDiskArea_cornerDiskRadius hmem)

/-- Strict monotonicity of `EuclideanGeometry.cornerDiskRadius` on $[0, 1]$. -/
theorem strictMonoOn_cornerDiskRadius :
    StrictMonoOn cornerDiskRadius (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hge
  push Not at hge
  have hle : cornerDiskArea (cornerDiskRadius t₂) ≤ cornerDiskArea (cornerDiskRadius t₁) :=
    strictMonoOn_cornerDiskArea.monotoneOn
      (cornerDiskRadius_mem_Icc ht₂) (cornerDiskRadius_mem_Icc ht₁) hge
  rw [cornerDiskArea_cornerDiskRadius ht₁, cornerDiskArea_cornerDiskRadius ht₂] at hle
  linarith

/-- Continuity of `EuclideanGeometry.cornerDiskRadius` on $[0, 1]$. -/
theorem continuousOn_cornerDiskRadius :
    ContinuousOn cornerDiskRadius (Icc 0 1) := by
  let f : Icc (0 : ℝ) (Real.sqrt 2) ≃ Icc (0 : ℝ) 1 :=
    { toFun := fun s ↦ ⟨cornerDiskArea s.1, cornerDiskArea_image_Icc ▸ ⟨s.1, s.2, rfl⟩⟩
      invFun := fun t ↦ ⟨cornerDiskRadius t.1, cornerDiskRadius_mem_Icc t.2⟩
      left_inv := fun s ↦ Subtype.ext (cornerDiskRadius_cornerDiskArea s.2)
      right_inv := fun t ↦ Subtype.ext (cornerDiskArea_cornerDiskRadius t.2) }
  have hf_cont : Continuous f :=
    continuous_induced_rng.mpr (continuousOn_cornerDiskArea.comp_continuous continuous_subtype_val
      fun s ↦ s.2)
  let hhomeo : Icc (0 : ℝ) (Real.sqrt 2) ≃ₜ Icc (0 : ℝ) 1 :=
    hf_cont.homeoOfEquivCompactToT2
  have hcont : Continuous ((Icc (0 : ℝ) 1).domRestrict cornerDiskRadius) := by
    convert continuous_subtype_val.comp hhomeo.continuous_symm using 1
    ext t
    rfl
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

/-- Exact value `cornerDiskRadius 0 = 0`. -/
@[simp, grind =]
lemma cornerDiskRadius_zero : cornerDiskRadius 0 = 0 := by
  simpa using cornerDiskRadius_cornerDiskArea ⟨le_rfl, Real.sqrt_nonneg 2⟩

/-- Exact value `cornerDiskRadius (π / 4) = 1`. -/
lemma cornerDiskRadius_pi_div_four : cornerDiskRadius (Real.pi / 4) = 1 := by
  have h1 : (1 : ℝ) ∈ Icc 0 (Real.sqrt 2) :=
    ⟨zero_le_one, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)⟩
  simpa [cornerDiskArea_one] using cornerDiskRadius_cornerDiskArea h1

/-- Exact value `cornerDiskRadius cornerDiskThreshold = 2 / √3`. -/
lemma cornerDiskRadius_cornerDiskThreshold :
    cornerDiskRadius cornerDiskThreshold = 2 / Real.sqrt 3 := by
  have hmem : 2 / Real.sqrt 3 ∈ Icc 0 (Real.sqrt 2) := by
    refine ⟨by positivity, ?_⟩
    have hsq : (2 / Real.sqrt 3) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 3)]
  simpa [cornerDiskArea_two_div_sqrt_three] using cornerDiskRadius_cornerDiskArea hmem

/-- Exact value `cornerDiskRadius 1 = √2`. -/
@[simp, grind =]
lemma cornerDiskRadius_one : cornerDiskRadius 1 = Real.sqrt 2 := by
  simpa using cornerDiskRadius_cornerDiskArea ⟨Real.sqrt_nonneg 2, le_rfl⟩

end EuclideanGeometry
