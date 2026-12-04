/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth Cutoffs, Integration by Parts, and Heat Kernel Moments

This module provides the Euclidean cutoff, integration-by-parts, and Gaussian heat-kernel
foundations used for the Dahlberg–Kenig–Stein pullback Carleson estimate on Lipschitz graphs:

1. **Smooth Hermite cutoff (`hermiteCut`, `radCut`)**: a $C^1$ radial cutoff on
   $\mathbb{R}^n$ equal to $1$ on $\overline{B}(0, R)$ and $0$ outside $B(0, \sqrt{2}\,R)$,
   with explicit partial derivative and Lipschitz bounds.
2. **Multi-dimensional integration by parts (`integral_partial_eq_zero`,
   `integral_mul_partial_eq_neg`)**: Fubini + 1D improper FTC on `EuclideanSpace ℝ (Fin n)`.
3. **Heat kernel moments and semigroup (`heatKernel`, `integral_heatKernel`,
   `integral_norm_sq_mul_heatKernel`, `integral_norm_mul_heatKernel_le`,
   `integral_heatKernel_conv`)**: exact normalization, second-moment identity, first-moment
   bound, and Gaussian convolution semigroup.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

namespace MeasureTheory

/-! ## 1. Smooth Cubic Hermite Cutoff and Radial Cutoff -/

section HermiteCutoff

/-- Smooth $C^1$ cubic Hermite cutoff equal to $1$ on $(-\infty, 1]$ and $0$ on $[2, \infty)$. -/
noncomputable def hermiteCut (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else if t ≤ 2 then 2 * (t - 1) ^ 3 - 3 * (t - 1) ^ 2 + 1 else 0

/-- Derivative of `hermiteCut`. -/
noncomputable def hermiteCutDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then 6 * (t - 1) ^ 2 - 6 * (t - 1) else 0

theorem hermiteCut_of_le_one {t : ℝ} (ht : t ≤ 1) : hermiteCut t = 1 := by
  simp [hermiteCut, ht]

theorem hermiteCut_of_two_le {t : ℝ} (ht : 2 ≤ t) : hermiteCut t = 0 := by
  unfold hermiteCut
  split_ifs with h1 h2
  · linarith
  · have hEq : t = 2 := le_antisymm h2 ht
    subst hEq; norm_num
  · rfl

theorem hermiteCut_nonneg (t : ℝ) : 0 ≤ hermiteCut t := by
  unfold hermiteCut
  split_ifs with h1 h2
  · norm_num
  · have hfac : 2 * (t - 1) ^ 3 - 3 * (t - 1) ^ 2 + 1 = (2 - t) ^ 2 * (2 * t - 1) := by ring
    rw [hfac]; nlinarith [sq_nonneg (2 - t)]
  · norm_num

theorem hermiteCut_le_one (t : ℝ) : hermiteCut t ≤ 1 := by
  unfold hermiteCut
  split_ifs with h1 h2
  · norm_num
  · have hfac : 2 * (t - 1) ^ 3 - 3 * (t - 1) ^ 2 = (t - 1) ^ 2 * (2 * t - 5) := by ring
    nlinarith [sq_nonneg (t - 1)]
  · norm_num

theorem hermiteCutDeriv_of_le_one {t : ℝ} (ht : t ≤ 1) : hermiteCutDeriv t = 0 := by
  simp [hermiteCutDeriv, ht]

theorem hermiteCutDeriv_of_two_le {t : ℝ} (ht : 2 ≤ t) : hermiteCutDeriv t = 0 := by
  unfold hermiteCutDeriv
  split_ifs with h1 h2
  · linarith
  · have hEq : t = 2 := le_antisymm h2 ht
    subst hEq; norm_num
  · rfl

theorem abs_hermiteCutDeriv_le (t : ℝ) : |hermiteCutDeriv t| ≤ 3 / 2 := by
  unfold hermiteCutDeriv
  split_ifs with h1 h2
  · norm_num
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t - 3 / 2)]
  · norm_num

theorem hasDerivAt_hermiteCut (t : ℝ) : HasDerivAt hermiteCut (hermiteCutDeriv t) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * (s - 1) ^ 3 - 3 * (s - 1) ^ 2 + 1)
      (6 * (x - 1) ^ 2 - 6 * (x - 1)) x := fun x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1) ^ 3) (2 * (3 * (x - 1) ^ 2 * 1)) x :=
      (h1.fun_pow 3).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ ↦ 3 * (s - 1) ^ 2) (3 * (2 * (x - 1) ^ 1 * 1)) x :=
      (h1.fun_pow 2).const_mul 3
    convert (h3.sub h2).add_const 1 using 1; ring
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · rw [hermiteCutDeriv_of_le_one ht1.le]
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht1] with s hs
    exact hermiteCut_of_le_one (le_of_lt hs)
  · rw [hermiteCutDeriv_of_le_one le_rfl, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε / 4)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    simp only [Real.dist_eq, sub_zero, smul_eq_mul]
    rw [hermiteCut_of_le_one le_rfl]
    by_cases hle : h ≤ 0
    · rw [hermiteCut_of_le_one (by linarith), sub_self, mul_zero, abs_zero]; exact hε
    · push Not at hle
      have habs : |h| < 1 / 2 := lt_of_lt_of_le hh (min_le_left _ _)
      have habs2 : |h| < ε / 4 := lt_of_lt_of_le hh (min_le_right _ _)
      have h1 : ¬ (1 + h ≤ 1) := by linarith
      have h2 : 1 + h ≤ 2 := by linarith [le_abs_self h]
      have hval : hermiteCut (1 + h) = 2 * h ^ 3 - 3 * h ^ 2 + 1 := by
        simp only [hermiteCut, h1, h2, ↓reduceIte]; ring
      rw [hval]
      have hsimp : h⁻¹ * (2 * h ^ 3 - 3 * h ^ 2 + 1 - 1) = h * (2 * h - 3) := by
        field_simp [hle.ne']; ring
      rw [hsimp, abs_mul]
      have hbd : |2 * h - 3| ≤ 4 := by
        rw [abs_le]; constructor <;> linarith [le_abs_self h, neg_abs_le h]
      calc |h| * |2 * h - 3| ≤ |h| * 4 := by gcongr
        _ < (ε / 4) * 4 := by nlinarith
        _ = ε := by ring
  · rcases lt_trichotomy t 2 with ht2 | rfl | ht2
    · have hder : hermiteCutDeriv t = 6 * (t - 1) ^ 2 - 6 * (t - 1) := by
        simp only [hermiteCutDeriv, not_le.mpr ht1, ht2.le, ↓reduceIte]
      rw [hder]
      refine (hpoly t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
      simp only [hermiteCut, not_le.mpr hs.1, hs.2.le, ↓reduceIte]
    · rw [hermiteCutDeriv_of_two_le le_rfl, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      intro ε hε
      set δ : ℝ := min (1 / 2) (ε / 4)
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      simp only [Real.dist_eq, sub_zero, smul_eq_mul]
      rw [hermiteCut_of_two_le le_rfl, sub_zero]
      by_cases hge : 0 ≤ h
      · rw [hermiteCut_of_two_le (by linarith), mul_zero, abs_zero]; exact hε
      · push Not at hge
        have habs : |h| < 1 / 2 := lt_of_lt_of_le hh (min_le_left _ _)
        have habs2 : |h| < ε / 4 := lt_of_lt_of_le hh (min_le_right _ _)
        have h1 : ¬ (2 + h ≤ 1) := by linarith [neg_abs_le h]
        have h2 : 2 + h ≤ 2 := by linarith
        have hval : hermiteCut (2 + h) = 2 * h ^ 3 + 3 * h ^ 2 := by
          simp only [hermiteCut, h1, h2, ↓reduceIte]; ring
        rw [hval]
        have hsimp : h⁻¹ * (2 * h ^ 3 + 3 * h ^ 2) = h * (2 * h + 3) := by
          field_simp [hge.ne]
        rw [hsimp, abs_mul]
        have hbd : |2 * h + 3| ≤ 4 := by
          rw [abs_le]; constructor <;> linarith [le_abs_self h, neg_abs_le h]
        calc |h| * |2 * h + 3| ≤ |h| * 4 := by gcongr
          _ < (ε / 4) * 4 := by nlinarith
          _ = ε := by ring
    · rw [hermiteCutDeriv_of_two_le ht2.le]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht2] with s hs
      exact hermiteCut_of_two_le (le_of_lt hs)

theorem continuous_hermiteCut : Continuous hermiteCut :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_hermiteCut t).continuousAt

theorem continuous_hermiteCutDeriv : Continuous hermiteCutDeriv := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hpoly : Continuous (fun s : ℝ ↦ 6 * (s - 1) ^ 2 - 6 * (s - 1)) := by fun_prop
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht1] with s hs
    exact (hermiteCutDeriv_of_le_one hs.le).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 12), lt_min (by norm_num) (by positivity), fun s hs ↦ ?_⟩
    rw [Real.dist_eq] at hs ⊢
    rw [hermiteCutDeriv_of_le_one le_rfl, sub_zero]
    by_cases hle : s ≤ 1
    · rw [hermiteCutDeriv_of_le_one hle, abs_zero]; exact hε
    · push Not at hle
      have hs1 : |s - 1| < 1 / 2 := lt_of_lt_of_le hs (min_le_left _ _)
      have hs2 : |s - 1| < ε / 12 := lt_of_lt_of_le hs (min_le_right _ _)
      have h2 : s ≤ 2 := by linarith [le_abs_self (s - 1)]
      have hval : hermiteCutDeriv s = (s - 1) * (6 * (s - 1) - 6) := by
        simp only [hermiteCutDeriv, not_le.mpr hle, h2, ↓reduceIte]; ring
      rw [hval, abs_mul]
      have hbd : |6 * (s - 1) - 6| ≤ 12 := by
        rw [abs_le]; constructor <;> linarith [le_abs_self (s - 1), neg_abs_le (s - 1)]
      calc |s - 1| * |6 * (s - 1) - 6| ≤ |s - 1| * 12 := by gcongr
        _ < (ε / 12) * 12 := by nlinarith
        _ = ε := by ring
  · rcases lt_trichotomy t 2 with ht2 | rfl | ht2
    · refine hpoly.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
      simp only [hermiteCutDeriv, not_le.mpr hs.1, hs.2.le, ↓reduceIte]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 12), lt_min (by norm_num) (by positivity), fun s hs ↦ ?_⟩
      rw [Real.dist_eq] at hs ⊢
      rw [hermiteCutDeriv_of_two_le le_rfl, sub_zero]
      by_cases hge : 2 ≤ s
      · rw [hermiteCutDeriv_of_two_le hge, abs_zero]; exact hε
      · push Not at hge
        have hs1 : |s - 2| < 1 / 2 := lt_of_lt_of_le hs (min_le_left _ _)
        have hs2 : |s - 2| < ε / 12 := lt_of_lt_of_le hs (min_le_right _ _)
        have h1 : ¬ (s ≤ 1) := by linarith [neg_abs_le (s - 2)]
        have hval : hermiteCutDeriv s = (s - 2) * (6 * (s - 2) + 6) := by
          simp only [hermiteCutDeriv, h1, hge.le, ↓reduceIte]; ring
        rw [hval, abs_mul]
        have hbd : |6 * (s - 2) + 6| ≤ 12 := by
          rw [abs_le]; constructor <;> linarith [le_abs_self (s - 2), neg_abs_le (s - 2)]
        calc |s - 2| * |6 * (s - 2) + 6| ≤ |s - 2| * 12 := by gcongr
          _ < (ε / 12) * 12 := by nlinarith
          _ = ε := by ring
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds ht2] with s hs
      exact (hermiteCutDeriv_of_two_le hs.le).symm

/-- Smooth radial cutoff on `EuclideanSpace ℝ (Fin n)`: equal to `1` on `closedBall 0 R` and `0`
outside `ball 0 (√2 * R)`. -/
noncomputable def radCut {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hermiteCut (‖x‖ ^ 2 / R ^ 2)

/-- Coordinate partial derivative of `radCut`. -/
noncomputable def radCutPartial {n : ℕ} (R : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hermiteCutDeriv (‖x‖ ^ 2 / R ^ 2) * (2 * x i / R ^ 2)

theorem radCut_nonneg {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ radCut R x :=
  hermiteCut_nonneg _

theorem radCut_le_one {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : radCut R x ≤ 1 :=
  hermiteCut_le_one _

theorem radCut_of_norm_le {n : ℕ} {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ R) : radCut R x = 1 := by
  apply hermiteCut_of_le_one
  rw [div_le_one (sq_pos_of_pos hR)]
  nlinarith [norm_nonneg x]

theorem radCut_of_sq_ge {n : ℕ} {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : 2 * R ^ 2 ≤ ‖x‖ ^ 2) : radCut R x = 0 := by
  apply hermiteCut_of_two_le
  rw [le_div_iff₀ (sq_pos_of_pos hR)]
  linarith

theorem radCut_of_norm_ge {n : ℕ} {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : (3 / 2 : ℝ) * R ≤ ‖x‖) : radCut R x = 0 :=
  radCut_of_sq_ge hR (by nlinarith [norm_nonneg x])

@[simp] theorem hermiteCut_zero : hermiteCut 0 = 1 :=
  hermiteCut_of_le_one (by norm_num)

@[simp] theorem hermiteCutDeriv_zero : hermiteCutDeriv 0 = 0 := by
  simp [hermiteCutDeriv]

@[simp] theorem radCut_zero {n : ℕ} (R : ℝ) :
    radCut R (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  simp [radCut]

@[simp] theorem radCutPartial_zero {n : ℕ} (R : ℝ) (i : Fin n) :
    radCutPartial R i (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [radCutPartial]

/-- Coordinate evaluation of the standard basis vector `EuclideanSpace.single i (1 : ℝ)`. -/
private lemma single_one_apply {n : ℕ} (i j : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Norm of the standard basis vector `EuclideanSpace.single i (1 : ℝ)`. -/
theorem norm_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

theorem norm_sq_add_single {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (h : ℝ) :
    ‖x + h • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * h * x i + h ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_single_one, mul_one,
    sq_abs, inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [one_mul, RCLike.conj_to_real]
  ring

theorem hasDerivAt_norm_sq_coord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun h : ℝ ↦ ‖x + h • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) (2 * x i) 0 := by
  have hfn : (fun h : ℝ ↦ ‖x + h • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) =
      fun h : ℝ ↦ ‖x‖ ^ 2 + 2 * h * x i + h ^ 2 := funext (norm_sq_add_single x i)
  rw [hfn]
  have h1 : HasDerivAt (fun h : ℝ ↦ 2 * h * x i) (2 * 1 * x i) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x i)
  have h2 : HasDerivAt (fun h : ℝ ↦ h ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 (0 : ℝ)
  convert ((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add h1).add h2 using 1; ring

theorem hasDerivAt_radCut_coord {n : ℕ} {R : ℝ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun h : ℝ ↦ radCut R (x + h • EuclideanSpace.single i (1 : ℝ)))
      (radCutPartial R i x) 0 := by
  have hinner : HasDerivAt (fun h : ℝ ↦ ‖x + h • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2)
      (2 * x i / R ^ 2) 0 := (hasDerivAt_norm_sq_coord x i).div_const (R ^ 2)
  have houter : HasDerivAt hermiteCut
      (hermiteCutDeriv (‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2))
      (‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2) :=
    hasDerivAt_hermiteCut _
  simpa only [radCut, radCutPartial, Function.comp_def, zero_smul, add_zero] using
    houter.comp (0 : ℝ) hinner

theorem abs_radCutPartial_le {n : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : |radCutPartial R i x| ≤ 6 / R := by
  unfold radCutPartial
  by_cases hgt : 2 ≤ ‖x‖ ^ 2 / R ^ 2
  · rw [hermiteCutDeriv_of_two_le hgt, zero_mul, abs_zero]; positivity
  · push Not at hgt
    have hsq : ‖x‖ ^ 2 < 2 * R ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hR)).mp hgt
    have hxi : |x i| ≤ 2 * R := by
      have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
      have h2 : ‖x‖ ≤ 2 * R := by nlinarith [norm_nonneg x]
      exact h1.trans h2
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (sq_pos_of_pos hR)]
    have h1 : |hermiteCutDeriv (‖x‖ ^ 2 / R ^ 2)| ≤ 3 / 2 := abs_hermiteCutDeriv_le _
    have h2 : 2 * |x i| / R ^ 2 ≤ 4 / R := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hR) hR]; nlinarith
    calc |hermiteCutDeriv (‖x‖ ^ 2 / R ^ 2)| * (2 * |x i| / R ^ 2)
        ≤ (3 / 2) * (4 / R) := by gcongr
      _ = 6 / R := by ring

theorem continuous_radCut {n : ℕ} (R : ℝ) : Continuous (radCut (n := n) R) :=
  continuous_hermiteCut.comp ((continuous_norm.pow 2).div_const (R ^ 2))

theorem continuous_radCutPartial {n : ℕ} (R : ℝ) (i : Fin n) :
    Continuous (radCutPartial (n := n) R i) := by
  unfold radCutPartial
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ hermiteCutDeriv (‖x‖ ^ 2 / R ^ 2)) :=
    continuous_hermiteCutDeriv.comp ((continuous_norm.pow 2).div_const (R ^ 2))
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * x i / R ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).const_mul 2).div_const (R ^ 2)
  exact h1.mul h2

theorem lipschitz_radCut {n : ℕ} {R : ℝ} (hR : 0 < R) (x y : EuclideanSpace ℝ (Fin n)) :
    |radCut R x - radCut R y| ≤ (5 / R) * ‖x - y‖ := by
  let g : ℝ → ℝ := fun r ↦ hermiteCut (r ^ 2)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (hermiteCutDeriv (r ^ 2) * (2 * r)) r := fun r ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      convert hasDerivAt_pow 2 r using 1; ring
    simpa only [g, Function.comp_def] using (hasDerivAt_hermiteCut (r ^ 2)).comp r hsq
  have hg_bd : ∀ r : ℝ, ‖hermiteCutDeriv (r ^ 2) * (2 * r)‖ ≤ 5 := fun r ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    by_cases h2 : 2 ≤ r ^ 2
    · rw [hermiteCutDeriv_of_two_le h2, abs_zero, zero_mul]; norm_num
    · push Not at h2
      have hr : |r| ≤ 3 / 2 := by
        rw [abs_le]; constructor <;> nlinarith
      calc |hermiteCutDeriv (r ^ 2)| * (2 * |r|)
          ≤ (3 / 2) * (2 * (3 / 2)) := by gcongr; exact abs_hermiteCutDeriv_le _
        _ ≤ 5 := by norm_num
  have hg_lip := convex_univ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f := g)
    (f' := fun r ↦ hermiteCutDeriv (r ^ 2) * (2 * r)) (C := 5)
    (fun r _ ↦ (hg_deriv r).hasDerivWithinAt)
    (fun r _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hg_bd r)
  have hgx : radCut R x = g (‖x‖ / R) := by simp [radCut, g, div_pow]
  have hgy : radCut R y = g (‖y‖ / R) := by simp [radCut, g, div_pow]
  rw [hgx, hgy]
  have hdist := hg_lip.dist_le_mul (‖x‖ / R) (mem_univ _) (‖y‖ / R) (mem_univ _)
  simp only [Real.dist_eq, NNReal.coe_ofNat] at hdist
  have htri : |‖x‖ / R - ‖y‖ / R| ≤ ‖x - y‖ / R := by
    rw [← sub_div, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hR.le
  calc |g (‖x‖ / R) - g (‖y‖ / R)| ≤ 5 * |‖x‖ / R - ‖y‖ / R| := hdist
    _ ≤ 5 * (‖x - y‖ / R) := by gcongr
    _ = (5 / R) * ‖x - y‖ := by ring

end HermiteCutoff

/-! ## 2. Multi-Dimensional Integration by Parts on `EuclideanSpace ℝ (Fin n)` -/

section MultiDimIBP

/-- Volume preservation of `MeasurableEquiv.toLp 2 (Fin n → ℝ)`. -/
theorem volume_preserving_toLp (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin n)).symm (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm

/-- Fubini + 1D improper FTC on `EuclideanSpace ℝ (Fin n)`: if `f` and its `i`-th partial
derivative `g` are both integrable on `ℝ^n`, then `∫ g = 0`. -/
theorem integral_partial_eq_zero {n : ℕ} (i : Fin n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i (1 : ℝ))) (g x) 0) :
    ∫ x, g x = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let ePi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have hePi : MeasurePreserving ePi volume volume :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i
    let eTot : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans ePi
    have hmp_tot : MeasurePreserving eTot volume volume :=
      hePi.comp (PiLp.volume_preserving_ofLp (Fin (m + 1)))
    have hmp_symm : MeasurePreserving eTot.symm volume volume := hmp_tot.symm eTot
    let lift : ℝ × (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) := fun p ↦ eTot.symm p
    have hf_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ f (lift p)) :=
      (hmp_symm.integrable_comp_emb eTot.symm.measurableEmbedding).mpr hf
    have hg_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ g (lift p)) :=
      (hmp_symm.integrable_comp_emb eTot.symm.measurableEmbedding).mpr hg
    have hshift : ∀ (y : Fin m → ℝ) (t h : ℝ),
        lift (t + h, y) = lift (t, y) + h • EuclideanSpace.single i (1 : ℝ) := by
      intro y t h
      ext j
      change (i.insertNth (α := fun _ ↦ ℝ) (t + h) y) j =
        (i.insertNth (α := fun _ ↦ ℝ) t y) j + h * (EuclideanSpace.single i (1 : ℝ)) j
      rw [single_one_apply]
      refine Fin.succAboveCases i ?_ ?_ j
      · simp
      · intro k
        simp [(i.succAbove_ne k)]
    have hslice_deriv : ∀ (y : Fin m → ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ f (lift (s, y))) (g (lift (t, y))) t := by
      intro y t
      have h0 : HasDerivAt (fun u : ℝ ↦ f (lift (t, y) + u • EuclideanSpace.single i (1 : ℝ)))
          (g (lift (t, y))) ((fun s : ℝ ↦ s - t) t) := by
        simpa [sub_self] using hderiv (lift (t, y))
      have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
      have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t h0 hsub
      simpa only [Function.comp_def, mul_one] using hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          have := hshift y t (s - t)
          simpa [add_sub_cancel] using congrArg f this)
    rw [← hmp_symm.integral_comp']
    change ∫ p : ℝ × (Fin m → ℝ), g (lift p) ∂volume = 0
    rw [Measure.volume_eq_prod] at hf_prod hg_prod ⊢
    rw [integral_prod_symm _ hg_prod]
    have hae : ∀ᵐ y : Fin m → ℝ, ∫ t : ℝ, g (lift (t, y)) = 0 := by
      filter_upwards [hf_prod.prod_left_ae, hg_prod.prod_left_ae] with y hfy hgy
      exact integral_eq_zero_of_hasDerivAt_of_integrable (hslice_deriv y) hgy hfy
    rw [integral_congr_ae hae, integral_zero]

/-- Integration by parts on `EuclideanSpace ℝ (Fin n)` along coordinate `i`. -/
theorem integral_mul_partial_eq_neg {n : ℕ} (i : Fin n)
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h12 : Integrable (fun x ↦ f₁ x * f₂ x))
    (hg12 : Integrable (fun x ↦ g₁ x * f₂ x))
    (hf1g2 : Integrable (fun x ↦ f₁ x * g₂ x))
    (hd1 : ∀ x, HasDerivAt (fun t : ℝ ↦ f₁ (x + t • EuclideanSpace.single i (1 : ℝ))) (g₁ x) 0)
    (hd2 : ∀ x, HasDerivAt (fun t : ℝ ↦ f₂ (x + t • EuclideanSpace.single i (1 : ℝ))) (g₂ x) 0) :
    ∫ x, f₁ x * g₂ x = - ∫ x, g₁ x * f₂ x := by
  have hzero : ∫ x, (g₁ x * f₂ x + f₁ x * g₂ x) = 0 := by
    refine integral_partial_eq_zero i h12 (hg12.add hf1g2) fun x ↦ ?_
    simpa [zero_smul, add_zero] using (hd1 x).fun_mul (hd2 x)
  rw [integral_add hg12 hf1g2] at hzero
  linarith

end MultiDimIBP

/-! ## 3. Polynomial-Gaussian Bounds, Heat Kernel, Moments, and Semigroup -/

section HeatKernelBase

/-- Elementary polynomial-exponential bound: $u^m e^{-u} \le m!$ for $u \ge 0$. -/
theorem exp_poly_bound (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ m * Real.exp (-u) ≤ (m.factorial : ℝ) := by
  have h1 : u ^ m / (m.factorial : ℝ) ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu m
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [Real.exp_neg]
  calc u ^ m * (Real.exp u)⁻¹
      ≤ ((m.factorial : ℝ) * Real.exp u) * (Real.exp u)⁻¹ := by
        gcongr
        exact (div_le_iff₀ hfac).mp h1 |> fun h ↦ by linarith
    _ = (m.factorial : ℝ) := by field_simp [(Real.exp_pos u).ne']

/-- Factoring $\exp(-b \|z\|^2)$ on `EuclideanSpace ℝ (Fin n)` into 1D Gaussians. -/
theorem exp_neg_mul_norm_sq_eq_prod {n : ℕ} (b : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-b * ‖z‖ ^ 2) = ∏ i : Fin n, Real.exp (-b * (z i) ^ 2) := by
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Integrability of $z \mapsto \exp(-b \|z\|^2)$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_exp_neg_mul_norm_sq {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖z‖ ^ 2)) := by
  rw [← (volume_preserving_toLp n).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖z‖ ^ 2)) ∘
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
      fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-b * (y i) ^ 2) := by
    ext y; exact exp_neg_mul_norm_sq_eq_prod b (WithLp.toLp 2 y)
  rw [hfun]
  exact Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_sq hb)

/-- Exact integral of $z \mapsto \exp(-b \|z\|^2)$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_exp_neg_mul_norm_sq {n : ℕ} (b : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin n), Real.exp (-b * ‖z‖ ^ 2) = (√(Real.pi / b)) ^ n := by
  rw [← (volume_preserving_toLp n).integral_comp']
  have hfun : (fun y : Fin n → ℝ ↦ Real.exp (-b * ‖WithLp.toLp 2 y‖ ^ 2)) =
      fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-b * (y i) ^ 2) := by
    ext y; exact exp_neg_mul_norm_sq_eq_prod b (WithLp.toLp 2 y)
  change ∫ y : Fin n → ℝ, Real.exp (-b * ‖WithLp.toLp 2 y‖ ^ 2) = _
  rw [hfun, integral_fintype_prod_volume_eq_pow (f := fun x : ℝ ↦ Real.exp (-b * x ^ 2)),
    Fintype.card_fin, integral_gaussian b]

/-- Integrability of $z \mapsto \|z\|^m \exp(-b \|z\|^2)$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_norm_pow_mul_exp_neg_mul_sq {n : ℕ} (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ m * Real.exp (-b * ‖z‖ ^ 2)) := by
  have hb2 : 0 < b / 2 := half_pos hb
  set C : ℝ := 1 + (m.factorial : ℝ) / (b / 2) ^ m
  refine ((integrable_exp_neg_mul_norm_sq (n := n) hb2).const_mul C).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsplit : Real.exp (-b * ‖z‖ ^ 2) =
      Real.exp (-(b / 2 * ‖z‖ ^ 2)) * Real.exp (-(b / 2) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  have hpow : ‖z‖ ^ m ≤ 1 + (‖z‖ ^ 2) ^ m := by
    by_cases h1 : ‖z‖ ≤ 1
    · have : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) h1
      linarith [pow_nonneg (sq_nonneg ‖z‖) m]
    · push Not at h1
      have : ‖z‖ ^ m ≤ (‖z‖ ^ 2) ^ m := by
        gcongr; nlinarith
      linarith
  have hbd1 : ‖z‖ ^ m * Real.exp (-(b / 2 * ‖z‖ ^ 2)) ≤ C := by
    have hexp1 : Real.exp (-(b / 2 * ‖z‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
    have hpoly := exp_poly_bound m (u := b / 2 * ‖z‖ ^ 2) (by positivity)
    rw [mul_pow] at hpoly
    have h2 : (‖z‖ ^ 2) ^ m * Real.exp (-(b / 2 * ‖z‖ ^ 2)) ≤ (m.factorial : ℝ) / (b / 2) ^ m := by
      rw [le_div_iff₀ (pow_pos hb2 m)]
      linarith
    calc ‖z‖ ^ m * Real.exp (-(b / 2 * ‖z‖ ^ 2))
        ≤ (1 + (‖z‖ ^ 2) ^ m) * Real.exp (-(b / 2 * ‖z‖ ^ 2)) := by gcongr
      _ = Real.exp (-(b / 2 * ‖z‖ ^ 2)) + (‖z‖ ^ 2) ^ m * Real.exp (-(b / 2 * ‖z‖ ^ 2)) := by ring
      _ ≤ 1 + (m.factorial : ℝ) / (b / 2) ^ m := add_le_add hexp1 h2
  gcongr

/-- The Euclidean heat kernel $K_t(z) = (4 \pi t)^{-n/2} \exp(-\|z\|^2 / (4 t))$. -/
noncomputable def heatKernel (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (√(4 * Real.pi * t))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (4 * t))

theorem heatKernel_def (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t z = (√(4 * Real.pi * t))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (4 * t)) := rfl

theorem integrable_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ heatKernel n t z) := by
  have h := (integrable_exp_neg_mul_norm_sq (n := n) (b := 1 / (4 * t))
    (by positivity)).const_mul ((√(4 * Real.pi * t))⁻¹ ^ n)
  convert h using 1; ext z; rw [heatKernel_def]; congr 2; ring

@[simp] theorem heatKernel_neg {n : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t (-z) = heatKernel n t z := by
  simp [heatKernel]

theorem heatKernel_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    0 < heatKernel n t z := by
  unfold heatKernel
  have h4 : 0 < √(4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem heatKernel_nonneg {n : ℕ} {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatKernel n t z := (heatKernel_pos ht z).le

theorem heatKernel_eq_prod {n : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernel n t z =
      ∏ i : Fin n, ((√(4 * Real.pi * t))⁻¹ * Real.exp (-(1 / (4 * t)) * (z i) ^ 2)) := by
  unfold heatKernel
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1
  have h : -(‖z‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖z‖ ^ 2 := by ring
  rw [h, exp_neg_mul_norm_sq_eq_prod]

/-- Normalization of the Euclidean heat kernel: $\int_{\mathbb{R}^n} K_t(z)\,dz = 1$. -/
theorem integral_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ z : EuclideanSpace ℝ (Fin n), heatKernel n t z = 1 := by
  unfold heatKernel
  rw [integral_const_mul]
  have hfn : (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖z‖ ^ 2) / (4 * t))) =
      fun z ↦ Real.exp (-(1 / (4 * t)) * ‖z‖ ^ 2) := by
    ext z; congr 1; ring
  rw [hfn, integral_exp_neg_mul_norm_sq (1 / (4 * t)), ← mul_pow]
  have h1 : (√(4 * Real.pi * t))⁻¹ * √(Real.pi / (1 / (4 * t))) = 1 := by
    have hdiv : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
    rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  rw [h1, one_pow]

/-- 1D second-moment Gaussian integral via integration by parts. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * √(Real.pi / b) := by
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hb2 : 0 < b / 2 := half_pos hb
  have hint_x2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
    refine ((integrable_exp_neg_mul_sq hb2).const_mul (1 / (b / 2))).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsplit : Real.exp (-b * x ^ 2) =
        Real.exp (-(b / 2 * x ^ 2)) * Real.exp (-(b / 2) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    have hpoly := exp_poly_bound 1 (u := b / 2 * x ^ 2) (by positivity)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpoly
    have h1 : x ^ 2 * Real.exp (-(b / 2 * x ^ 2)) ≤ 1 / (b / 2) := by
      rw [le_div_iff₀ hb2]; linarith
    gcongr
  have hint_x : Integrable (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) := by
    refine (hint_exp.add hint_x2).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    change |x| * Real.exp (-b * x ^ 2) ≤ Real.exp (-b * x ^ 2) + x ^ 2 * Real.exp (-b * x ^ 2)
    have hab : |x| ≤ 1 + x ^ 2 := by
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (|x| - 1)]
    have hexp : 0 ≤ Real.exp (-b * x ^ 2) := (Real.exp_pos _).le
    nlinarith
  have hderiv : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ s * Real.exp (-b * s ^ 2))
      (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) x := fun x ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
      convert hasDerivAt_pow 2 x using 1; ring
    have h1 : HasDerivAt (fun s : ℝ ↦ -b * s ^ 2) (-2 * b * x) x := by
      convert hsq.const_mul (-b) using 1; ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-b * s ^ 2))
        (Real.exp (-b * x ^ 2) * (-2 * b * x)) x := h1.exp
    convert (hasDerivAt_id' x).fun_mul hexp using 1; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hint_exp.sub (hint_x2.const_mul (2 * b))) hint_x
  rw [integral_sub hint_exp (hint_x2.const_mul (2 * b)), integral_const_mul,
    integral_gaussian b] at hzero
  have hbne : (2 * b : ℝ) ≠ 0 := by positivity
  field_simp [hbne] at hzero ⊢
  linarith

/-- Second moment of the Euclidean heat kernel: $\int \|z\|^2 K_t(z)\,dz = 2 n t$. -/
theorem integral_norm_sq_mul_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 2 * heatKernel n t z = 2 * (n : ℝ) * t := by
  let g1 : ℝ → ℝ := fun x ↦ (√(4 * Real.pi * t))⁻¹ * Real.exp (-(1 / (4 * t)) * x ^ 2)
  have hg1_int : ∫ x : ℝ, g1 x = 1 := by
    simp only [g1, integral_const_mul, integral_gaussian (1 / (4 * t))]
    have hdiv : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
    rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  have hg1_sq : ∫ x : ℝ, x ^ 2 * g1 x = 2 * t := by
    have hfn : (fun x : ℝ ↦ x ^ 2 * g1 x) =
        fun x ↦ (√(4 * Real.pi * t))⁻¹ * (x ^ 2 * Real.exp (-(1 / (4 * t)) * x ^ 2)) := by
      ext x; simp only [g1]; ring
    rw [hfn, integral_const_mul, integral_sq_mul_exp_neg_mul_sq (by positivity)]
    have hdiv : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
    rw [hdiv]
    have hsq : √(4 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have htne : t ≠ 0 := ht.ne'
    field_simp [hsq, htne]; ring
  have hsum_fn : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 * heatKernel n t z) =
      fun z ↦ ∑ i : Fin n, (z i) ^ 2 * heatKernel n t z := by
    ext z
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsum_fn, integral_finsetSum]
  · calc ∑ i : Fin n, ∫ z : EuclideanSpace ℝ (Fin n), (z i) ^ 2 * heatKernel n t z
        = ∑ _i : Fin n, (2 * t) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← (volume_preserving_toLp n).integral_comp']
          change ∫ y : Fin n → ℝ, (y i) ^ 2 * heatKernel n t (WithLp.toLp 2 y) = 2 * t
          have hprod : (fun y : Fin n → ℝ ↦ (y i) ^ 2 * heatKernel n t (WithLp.toLp 2 y)) =
              fun y ↦ ∏ j : Fin n, (if j = i then (y j) ^ 2 * g1 (y j) else g1 (y j)) := by
            ext y
            rw [heatKernel_eq_prod]
            change (y i) ^ 2 * ∏ j : Fin n, g1 (y j) = _
            rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g1 (y j)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ
                (fun j ↦ if j = i then (y j) ^ 2 * g1 (y j) else g1 (y j)) (Finset.mem_univ i)]
            simp only [ite_true, mul_assoc]
            congr 2
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [Finset.ne_of_mem_erase hj]
          rw [hprod, integral_fintype_prod_volume_eq_prod
            (f := fun j (x : ℝ) ↦ if j = i then x ^ 2 * g1 x else g1 x)]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j ↦ ∫ x : ℝ, if j = i then x ^ 2 * g1 x else g1 x) (Finset.mem_univ i)]
          simp only [ite_true, hg1_sq]
          have hrest : ∏ j ∈ Finset.univ.erase i,
              ∫ x : ℝ, (if j = i then x ^ 2 * g1 x else g1 x) = 1 := by
            refine Finset.prod_eq_one fun j hj ↦ ?_
            simp [Finset.ne_of_mem_erase hj, hg1_int]
          rw [hrest, mul_one]
      _ = 2 * (n : ℝ) * t := by simp [Finset.sum_const]; ring
  · intro i _
    have hdom := integrable_norm_pow_mul_exp_neg_mul_sq (n := n) 2 (b := 1 / (4 * t))
      (by positivity)
    have haesm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 2 * heatKernel n t z) volume := by
      unfold heatKernel; fun_prop
    refine (hdom.const_mul ((√(4 * Real.pi * t))⁻¹ ^ n)).mono' haesm
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (heatKernel_nonneg ht z))]
    unfold heatKernel
    have hxi : (z i) ^ 2 ≤ ‖z‖ ^ 2 := by
      have h : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
      have hsq : |z i| ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [abs_nonneg (z i)]
      simpa [sq_abs] using hsq
    have harg : -(‖z‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖z‖ ^ 2 := by ring
    rw [harg]
    have hpos1 : 0 ≤ (√(4 * Real.pi * t))⁻¹ ^ n := by positivity
    have hpos2 : 0 ≤ Real.exp (-(1 / (4 * t)) * ‖z‖ ^ 2) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hxi (mul_nonneg hpos1 hpos2)]

/-- First moment bound of the Euclidean heat kernel: $\int \|z\| K_t(z)\,dz \le \sqrt{2 n t}$. -/
theorem integral_norm_mul_heatKernel_le {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ * heatKernel n t z ≤ √(2 * (n : ℝ) * t) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : (fun z : EuclideanSpace ℝ (Fin 0) ↦ ‖z‖ * heatKernel 0 t z) = 0 := by
      ext z; simp [Subsingleton.elim z 0]
    simp [hzero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set a : ℝ := √(2 * (n : ℝ) * t)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha_sq : a ^ 2 = 2 * (n : ℝ) * t := Real.sq_sqrt (by positivity)
    have hint0 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ heatKernel n t z) := by
      unfold heatKernel
      have h := (integrable_exp_neg_mul_norm_sq (n := n) (b := 1 / (4 * t))
        (by positivity)).const_mul ((√(4 * Real.pi * t))⁻¹ ^ n)
      convert h using 1; ext z; congr 2; ring
    have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ * heatKernel n t z) := by
      unfold heatKernel
      have h := (integrable_norm_pow_mul_exp_neg_mul_sq (n := n) 1 (b := 1 / (4 * t))
        (by positivity)).const_mul ((√(4 * Real.pi * t))⁻¹ ^ n)
      convert h using 1; ext z; simp only [pow_one]; ring_nf
    have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 * heatKernel n t z) := by
      unfold heatKernel
      have h := (integrable_norm_pow_mul_exp_neg_mul_sq (n := n) 2 (b := 1 / (4 * t))
        (by positivity)).const_mul ((√(4 * Real.pi * t))⁻¹ ^ n)
      convert h using 1; ext z; ring_nf
    have hineq : ∫ z : EuclideanSpace ℝ (Fin n), (2 * a) * (‖z‖ * heatKernel n t z) ≤
        ∫ z : EuclideanSpace ℝ (Fin n),
          (‖z‖ ^ 2 * heatKernel n t z + a ^ 2 * heatKernel n t z) := by
      refine integral_mono (hint1.const_mul (2 * a))
        (hint2.add (hint0.const_mul (a ^ 2))) fun z ↦ ?_
      have hK := heatKernel_nonneg ht z
      nlinarith [sq_nonneg (‖z‖ - a)]
    rw [integral_const_mul, integral_add hint2 (hint0.const_mul (a ^ 2)), integral_const_mul,
      integral_norm_sq_mul_heatKernel ht, integral_heatKernel ht, mul_one, ha_sq] at hineq
    nlinarith [ha_sq]

/-- 1D Gaussian convolution semigroup. -/
theorem integral_gaussian_1d_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, ((√(4 * Real.pi * s))⁻¹ * Real.exp (-(1 / (4 * s)) * (x - y) ^ 2)) *
        ((√(4 * Real.pi * t))⁻¹ * Real.exp (-(1 / (4 * t)) * y ^ 2)) =
      (√(4 * Real.pi * (s + t)))⁻¹ * Real.exp (-(1 / (4 * (s + t))) * x ^ 2) := by
  have hst : 0 < s + t := by linarith
  set b : ℝ := (s + t) / (4 * s * t)
  have hb : 0 < b := by positivity
  set c : ℝ := t * x / (s + t)
  have halg : ∀ y : ℝ,
      -(1 / (4 * s)) * (x - y) ^ 2 + -(1 / (4 * t)) * y ^ 2 =
        -(1 / (4 * (s + t))) * x ^ 2 + (-b * (y - c) ^ 2) := fun y ↦ by
    dsimp only [b, c]
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  have hfn : (fun y : ℝ ↦
      ((√(4 * Real.pi * s))⁻¹ * Real.exp (-(1 / (4 * s)) * (x - y) ^ 2)) *
        ((√(4 * Real.pi * t))⁻¹ * Real.exp (-(1 / (4 * t)) * y ^ 2))) =
      fun y ↦ ((√(4 * Real.pi * s))⁻¹ * (√(4 * Real.pi * t))⁻¹ *
        Real.exp (-(1 / (4 * (s + t))) * x ^ 2)) * Real.exp (-b * (y - c) ^ 2) := by
    ext y
    calc ((√(4 * Real.pi * s))⁻¹ * Real.exp (-(1 / (4 * s)) * (x - y) ^ 2)) *
          ((√(4 * Real.pi * t))⁻¹ * Real.exp (-(1 / (4 * t)) * y ^ 2))
        = (√(4 * Real.pi * s))⁻¹ * (√(4 * Real.pi * t))⁻¹ *
            (Real.exp (-(1 / (4 * s)) * (x - y) ^ 2) * Real.exp (-(1 / (4 * t)) * y ^ 2)) := by
          ring
      _ = (√(4 * Real.pi * s))⁻¹ * (√(4 * Real.pi * t))⁻¹ *
            Real.exp (-(1 / (4 * s)) * (x - y) ^ 2 + -(1 / (4 * t)) * y ^ 2) := by
          rw [Real.exp_add]
      _ = (√(4 * Real.pi * s))⁻¹ * (√(4 * Real.pi * t))⁻¹ *
            (Real.exp (-(1 / (4 * (s + t))) * x ^ 2) * Real.exp (-b * (y - c) ^ 2)) := by
          rw [halg y, Real.exp_add]
      _ = _ := by ring
  rw [hfn, integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) c,
    integral_gaussian b]
  have hconst : (√(4 * Real.pi * s))⁻¹ * (√(4 * Real.pi * t))⁻¹ * √(Real.pi / b) =
      (√(4 * Real.pi * (s + t)))⁻¹ := by
    have hpi : Real.pi / b = (4 * Real.pi * s) * (4 * Real.pi * t) / (4 * Real.pi * (s + t)) := by
      dsimp only [b]; field_simp [hs.ne', ht.ne', hst.ne', Real.pi_pos.ne']
    rw [hpi, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi * s)]
    have h1 : √(4 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : √(4 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h3 : √(4 * Real.pi * (s + t)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [h1, h2, h3]
  calc (√(4 * Real.pi * s))⁻¹ * (√(4 * Real.pi * t))⁻¹ *
        Real.exp (-(1 / (4 * (s + t))) * x ^ 2) * √(Real.pi / b)
      = ((√(4 * Real.pi * s))⁻¹ * (√(4 * Real.pi * t))⁻¹ * √(Real.pi / b)) *
          Real.exp (-(1 / (4 * (s + t))) * x ^ 2) := by ring
    _ = _ := by rw [hconst]

/-- $n$-dimensional Gaussian convolution semigroup: $K_s * K_t = K_{s + t}$. -/
theorem integral_heatKernel_conv {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n s (x - y) * heatKernel n t y =
      heatKernel n (s + t) x := by
  rw [← (volume_preserving_toLp n).integral_comp']
  change ∫ y : Fin n → ℝ,
    heatKernel n s (x - WithLp.toLp 2 y) * heatKernel n t (WithLp.toLp 2 y) = _
  have hprod : (fun y : Fin n → ℝ ↦
      heatKernel n s (x - WithLp.toLp 2 y) * heatKernel n t (WithLp.toLp 2 y)) =
      fun y ↦ ∏ i : Fin n,
        (((√(4 * Real.pi * s))⁻¹ * Real.exp (-(1 / (4 * s)) * (x i - y i) ^ 2)) *
          ((√(4 * Real.pi * t))⁻¹ * Real.exp (-(1 / (4 * t)) * (y i) ^ 2))) := by
    ext y
    rw [heatKernel_eq_prod, heatKernel_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hprod, integral_fintype_prod_volume_eq_prod (f := fun i (yi : ℝ) ↦
    ((√(4 * Real.pi * s))⁻¹ * Real.exp (-(1 / (4 * s)) * (x i - yi) ^ 2)) *
      ((√(4 * Real.pi * t))⁻¹ * Real.exp (-(1 / (4 * t)) * yi ^ 2))), heatKernel_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ integral_gaussian_1d_conv hs ht (x i)

end HeatKernelBase

end MeasureTheory
