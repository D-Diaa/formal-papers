module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quintic Hermite Step Function and Product-Bump Cubic Taylor Remainders

This module defines the explicit $C^2$ quintic Hermite step function
`ProbabilityTheory.quinticStep`, its rescaled smooth indicator
`ProbabilityTheory.quinticStepScaled`, and the multivariate product bump
`ProbabilityTheory.quinticProduct`, and establishes their derivative bounds, global
Lipschitz regularity of the second derivative, and second-order Taylor remainders with
explicit cubic bounds.

## Main declarations

- `ProbabilityTheory.quinticStep`, `ProbabilityTheory.quinticStep_def`,
  `ProbabilityTheory.quinticStep_of_nonpos`, `ProbabilityTheory.quinticStep_of_one_le`,
  `ProbabilityTheory.quinticStep_of_mem_Icc`, `ProbabilityTheory.quinticStep_nonneg`,
  `ProbabilityTheory.quinticStep_le_one`, `ProbabilityTheory.monotone_quinticStep`.
- `ProbabilityTheory.contDiff_quinticStep`, `ProbabilityTheory.abs_deriv_quinticStep_le`,
  `ProbabilityTheory.abs_iteratedDeriv_two_quinticStep_le`,
  `ProbabilityTheory.lipschitzWith_iteratedDeriv_two_quinticStep`,
  `ProbabilityTheory.abs_quinticStep_sub_quadratic_le`.
- `ProbabilityTheory.quinticStepScaled`, `ProbabilityTheory.quinticStepScaled_def`,
  `ProbabilityTheory.quinticStepScaled_of_ge`, `ProbabilityTheory.quinticStepScaled_of_le_sub`,
  `ProbabilityTheory.quinticStepScaled_nonneg`, `ProbabilityTheory.quinticStepScaled_le_one`,
  `ProbabilityTheory.contDiff_quinticStepScaled`,
  `ProbabilityTheory.abs_deriv_quinticStepScaled_le`,
  `ProbabilityTheory.abs_iteratedDeriv_two_quinticStepScaled_le`,
  `ProbabilityTheory.lipschitzWith_iteratedDeriv_two_quinticStepScaled`,
  `ProbabilityTheory.abs_quinticStepScaled_sub_quadratic_le`.
- `ProbabilityTheory.quinticProduct`, `ProbabilityTheory.quinticProduct_def`,
  `ProbabilityTheory.quinticProduct_nonneg`, `ProbabilityTheory.quinticProduct_le_one`,
  `ProbabilityTheory.continuous_quinticProduct`,
  `ProbabilityTheory.quinticProductPartial`, `ProbabilityTheory.quinticProductPartial2`,
  `ProbabilityTheory.abs_quinticProductPartial_le`,
  `ProbabilityTheory.abs_quinticProductPartial2_le`,
  `ProbabilityTheory.abs_quinticProduct_sub_quadratic_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Quintic Hermite Step Function and Scalar Cubic Taylor Remainder -/

section QuinticStep

/-- Explicit $C^2$ quintic Hermite step function equal to `0` on `(-∞, 0]`,
`10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5` on `[0, 1]`, and `1` on `[1, ∞)`. -/
def quinticStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 else 1

/-- Definitional formula for `ProbabilityTheory.quinticStep`. -/
theorem quinticStep_def (t : ℝ) :
    quinticStep t =
      if t ≤ 0 then 0 else if t < 1 then 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 else 1 := rfl

private def quinticStepDeriv (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 30 * t ^ 2 * (1 - t) ^ 2 else 0

private def quinticStepDeriv2 (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 60 * t * (1 - t) * (1 - 2 * t) else 0

@[simp, grind =]
theorem quinticStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : quinticStep t = 0 := by
  simp [quinticStep_def, ht]

@[simp, grind =]
theorem quinticStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticStep t = 1 := by
  have h1 : ¬ t ≤ 0 := by linarith
  have h2 : ¬ t < 1 := by linarith
  simp [quinticStep_def, h1, h2]

theorem quinticStep_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    quinticStep t = 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rw [quinticStep_of_one_le le_rfl]; norm_num
  · simp [quinticStep_def, not_le.mpr ht0', ht1']

private lemma quinticStepDeriv_of_nonpos {t : ℝ} (ht : t ≤ 0) : quinticStepDeriv t = 0 := by
  have h : ¬ (0 < t ∧ t < 1) := fun h ↦ by linarith [h.1]
  simp [quinticStepDeriv, h]

private lemma quinticStepDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticStepDeriv t = 0 := by
  have h : ¬ (0 < t ∧ t < 1) := fun h ↦ by linarith [h.2]
  simp [quinticStepDeriv, h]

private lemma quinticStepDeriv2_of_nonpos {t : ℝ} (ht : t ≤ 0) : quinticStepDeriv2 t = 0 := by
  have h : ¬ (0 < t ∧ t < 1) := fun h ↦ by linarith [h.1]
  simp [quinticStepDeriv2, h]

private lemma quinticStepDeriv2_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticStepDeriv2 t = 0 := by
  have h : ¬ (0 < t ∧ t < 1) := fun h ↦ by linarith [h.2]
  simp [quinticStepDeriv2, h]

/-- `quinticStep t` is nonnegative for all `t : ℝ`. -/
theorem quinticStep_nonneg (t : ℝ) : 0 ≤ quinticStep t := by
  rw [quinticStep_def]
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    have hq : 0 ≤ 10 - 15 * t + 6 * t ^ 2 := by nlinarith [sq_nonneg (t - 5 / 4)]
    have hfac : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 = t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := by ring
    rw [hfac]; positivity
  · exact zero_le_one

/-- `quinticStep t` is at most `1` for all `t : ℝ`. -/
theorem quinticStep_le_one (t : ℝ) : quinticStep t ≤ 1 := by
  rw [quinticStep_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · push Not at h1
    have h1mt : 0 ≤ 1 - t := by linarith
    have hfac : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) =
        (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by ring
    have hnn : 0 ≤ (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by positivity
    linarith
  · exact le_rfl

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {d a : ℝ}
    (hl : HasDerivWithinAt f d (Iic a) a) (hr : HasDerivWithinAt f d (Ici a) a) :
    HasDerivAt f d a := by
  have hu := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

private lemma hasDerivAt_quinticStep (t : ℝ) :
    HasDerivAt quinticStep (quinticStepDeriv t) t := by
  let p : ℝ → ℝ := fun x ↦ 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5
  have hp_deriv (x : ℝ) : HasDerivAt p (30 * x ^ 2 * (1 - x) ^ 2) x := by
    have h1 : HasDerivAt p (10 * (3 * x ^ 2) - 15 * (4 * x ^ 3) + 6 * (5 * x ^ 4)) x := by
      have hx3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      have hx4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
      have hx5 : HasDerivAt (fun s : ℝ ↦ s ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
      exact ((hx3.const_mul 10).sub (hx4.const_mul 15)).add (hx5.const_mul 6)
    exact h1.congr_deriv (by ring)
  rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
  · rw [quinticStepDeriv_of_nonpos hlt0.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hlt0] with x hx using quinticStep_of_nonpos hx.le
  · rw [quinticStepDeriv_of_nonpos le_rfl]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ quinticStep_of_nonpos hx)
        (quinticStep_of_nonpos le_rfl)
    · have hev : quinticStep =ᶠ[𝓝[Ici 0] 0] p := by
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with x ⟨hx0, hx1⟩
        exact quinticStep_of_mem_Icc hx0 (mem_Iio.mp hx1).le
      exact (by simpa using hp_deriv 0 : HasDerivAt p 0 0).hasDerivWithinAt.congr_of_eventuallyEq
        hev (by simp [p])
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · have hev : quinticStep =ᶠ[𝓝 t] p := by
        filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
        exact quinticStep_of_mem_Icc hx.1.le hx.2.le
      have hmem : 0 < t ∧ t < 1 := ⟨hgt0, hlt1⟩
      simp only [quinticStepDeriv, hmem, and_self, ↓reduceIte]
      exact (hp_deriv t).congr_of_eventuallyEq hev
    · rw [quinticStepDeriv_of_one_le le_rfl]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hev : quinticStep =ᶠ[𝓝[Iic 1] 1] p := by
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))] with x ⟨hx1, hx0⟩
          exact quinticStep_of_mem_Icc (mem_Ioi.mp hx0).le hx1
        exact (by simpa using hp_deriv 1 : HasDerivAt p 0 1).hasDerivWithinAt.congr_of_eventuallyEq
          hev (by rw [quinticStep_of_one_le le_rfl]; dsimp [p]; norm_num)
      · exact (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ quinticStep_of_one_le hx)
          (quinticStep_of_one_le le_rfl)
    · rw [quinticStepDeriv_of_one_le hgt1.le]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx using quinticStep_of_one_le hx.le

private lemma hasDerivAt_quinticStepDeriv (t : ℝ) :
    HasDerivAt quinticStepDeriv (quinticStepDeriv2 t) t := by
  let q : ℝ → ℝ := fun x ↦ 30 * x ^ 2 * (1 - x) ^ 2
  have hq_deriv (x : ℝ) : HasDerivAt q (60 * x * (1 - x) * (1 - 2 * x)) x := by
    have hq_eq : q = fun s ↦ 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4 :=
      funext fun s ↦ by dsimp [q]; ring
    rw [hq_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4)
        (30 * (2 * x) - 60 * (3 * x ^ 2) + 30 * (4 * x ^ 3)) x := by
      have hx2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hx3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      have hx4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
      exact ((hx2.const_mul 30).sub (hx3.const_mul 60)).add (hx4.const_mul 30)
    exact h1.congr_deriv (by ring)
  rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
  · rw [quinticStepDeriv2_of_nonpos hlt0.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hlt0] with x hx using quinticStepDeriv_of_nonpos hx.le
  · rw [quinticStepDeriv2_of_nonpos le_rfl]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ quinticStepDeriv_of_nonpos hx)
        (quinticStepDeriv_of_nonpos le_rfl)
    · have hev : quinticStepDeriv =ᶠ[𝓝[Ici 0] 0] q := by
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with x ⟨hx0, hx1⟩
        rcases eq_or_lt_of_le hx0 with rfl | hx0'
        · simp [quinticStepDeriv, q]
        · have hmem : 0 < x ∧ x < 1 := ⟨hx0', mem_Iio.mp hx1⟩
          simp [quinticStepDeriv, hmem, q]
      exact (by simpa using hq_deriv 0 : HasDerivAt q 0 0).hasDerivWithinAt.congr_of_eventuallyEq
        hev (by simp [quinticStepDeriv, q])
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · have hev : quinticStepDeriv =ᶠ[𝓝 t] q := by
        filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
        simp [quinticStepDeriv, hx.1, hx.2, q]
      have hmem : 0 < t ∧ t < 1 := ⟨hgt0, hlt1⟩
      simp only [quinticStepDeriv2, hmem, and_self, ↓reduceIte]
      exact (hq_deriv t).congr_of_eventuallyEq hev
    · rw [quinticStepDeriv2_of_one_le le_rfl]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hev : quinticStepDeriv =ᶠ[𝓝[Iic 1] 1] q := by
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))] with x ⟨hx1, hx0⟩
          rcases eq_or_lt_of_le hx1 with rfl | hx1'
          · simp [quinticStepDeriv, q]
          · have hmem : 0 < x ∧ x < 1 := ⟨mem_Ioi.mp hx0, hx1'⟩
            simp [quinticStepDeriv, hmem, q]
        exact (by simpa using hq_deriv 1 : HasDerivAt q 0 1).hasDerivWithinAt.congr_of_eventuallyEq
          hev (by simp [quinticStepDeriv, q])
      · exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ quinticStepDeriv_of_one_le hx)
          (quinticStepDeriv_of_one_le le_rfl)
    · rw [quinticStepDeriv2_of_one_le hgt1.le]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx using quinticStepDeriv_of_one_le hx.le

private lemma deriv_quinticStep_eq : deriv quinticStep = quinticStepDeriv :=
  funext fun t ↦ (hasDerivAt_quinticStep t).deriv

private lemma iteratedDeriv_two_quinticStep_eq :
    iteratedDeriv 2 quinticStep = quinticStepDeriv2 := by
  ext t
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_quinticStep_eq]
  exact (hasDerivAt_quinticStepDeriv t).deriv

private lemma lipschitzWith_quinticStepDeriv2 : LipschitzWith 60 quinticStepDeriv2 := by
  rw [lipschitzWith_iff_dist_le_mul]
  let r : ℝ → ℝ := fun x ↦ 60 * x * (1 - x) * (1 - 2 * x)
  have hr_deriv (x : ℝ) : HasDerivAt r (60 * (1 - 6 * x + 6 * x ^ 2)) x := by
    have hr_eq : r = fun s ↦ 60 * s - 180 * s ^ 2 + 120 * s ^ 3 :=
      funext fun s ↦ by dsimp [r]; ring
    rw [hr_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ 60 * s - 180 * s ^ 2 + 120 * s ^ 3)
        (60 * 1 - 180 * (2 * x) + 120 * (3 * x ^ 2)) x := by
      have hx1 : HasDerivAt (fun s : ℝ ↦ s) 1 x := hasDerivAt_id x
      have hx2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hx3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      exact ((hx1.const_mul 60).sub (hx2.const_mul 180)).add (hx3.const_mul 120)
    exact h1.congr_deriv (by ring)
  have hr_bound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖60 * (1 - 6 * x + 6 * x ^ 2)‖ ≤ 60 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
    have hpoly : |1 - 6 * x + 6 * x ^ 2| ≤ 1 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (x - 1 / 2)], by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]⟩
    linarith
  have hr_lip (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      |r a - r b| ≤ 60 * |a - b| := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hr_deriv x).differentiableAt)
      (fun x hx ↦ by rw [(hr_deriv x).deriv]; exact hr_bound x hx) hb ha
    simpa [Real.norm_eq_abs] using h
  have hclamp (x : ℝ) : quinticStepDeriv2 x = r (max 0 (min 1 x)) := by
    dsimp only [quinticStepDeriv2, r]
    split_ifs with h
    · rw [min_eq_right h.2.le, max_eq_right h.1.le]
    · rcases le_or_gt x 0 with hx0 | hx0
      · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0]; ring
      · have hx1 : 1 ≤ x := not_lt.mp fun hlt ↦ h ⟨hx0, hlt⟩
        rw [min_eq_left hx1, max_eq_right zero_le_one]; ring
  intro x y
  rw [Real.dist_eq, Real.dist_eq, hclamp x, hclamp y]
  have hmem (z : ℝ) : max 0 (min 1 z) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcontr : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
    rw [max_comm 0 (min 1 x), max_comm 0 (min 1 y)]
    refine (abs_max_sub_max_le_abs (min 1 x) (min 1 y) 0).trans ?_
    rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · simp [min_eq_right hx, min_eq_right hy]
  exact (hr_lip _ _ (hmem x) (hmem y)).trans (mul_le_mul_of_nonneg_left hcontr (by norm_num))

/-- `quinticStep` is `C^2` on `ℝ`. -/
@[fun_prop]
theorem contDiff_quinticStep : ContDiff ℝ 2 quinticStep := by
  have h1 : ContDiff ℝ 1 quinticStepDeriv := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_quinticStepDeriv t).differentiableAt, ?_⟩
    have heq : deriv quinticStepDeriv = quinticStepDeriv2 :=
      funext fun t ↦ (hasDerivAt_quinticStepDeriv t).deriv
    rw [heq]
    exact lipschitzWith_quinticStepDeriv2.continuous
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_quinticStep t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [deriv_quinticStep_eq]
  exact h1

/-- `quinticStep` is monotone increasing on `ℝ`. -/
theorem monotone_quinticStep : Monotone quinticStep := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_quinticStep t).differentiableAt) fun t ↦ ?_
  rw [deriv_quinticStep_eq]
  dsimp only [quinticStepDeriv]
  split_ifs with h
  · positivity
  · exact le_rfl

/-- Uniform first-derivative bound `|deriv quinticStep t| ≤ 2`. -/
theorem abs_deriv_quinticStep_le (t : ℝ) : |deriv quinticStep t| ≤ 2 := by
  rw [deriv_quinticStep_eq]
  dsimp only [quinticStepDeriv]
  split_ifs with h
  · have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hnn : 0 ≤ t * (1 - t) := mul_nonneg h.1.le (by linarith [h.2])
    rw [show 30 * t ^ 2 * (1 - t) ^ 2 = 30 * (t * (1 - t)) ^ 2 by ring,
      abs_of_nonneg (by positivity)]
    nlinarith
  · norm_num

/-- Sharp uniform second-derivative bound `|iteratedDeriv 2 quinticStep t| ≤ 6`
(since `max_{[0,1]} |60 t (1 - t) (1 - 2t)| = 10 / √3 < 6`). -/
theorem abs_iteratedDeriv_two_quinticStep_le (t : ℝ) : |iteratedDeriv 2 quinticStep t| ≤ 6 := by
  rw [iteratedDeriv_two_quinticStep_eq]
  dsimp only [quinticStepDeriv2]
  split_ifs with h
  · set u : ℝ := 2 * t - 1
    have hrew : 60 * t * (1 - t) * (1 - 2 * t) = -(15 * u * (1 - u ^ 2)) := by
      dsimp only [u]; ring
    rw [hrew, abs_neg]
    have hsq : (15 * u * (1 - u ^ 2)) ^ 2 ≤ 6 ^ 2 := by
      have hfactor : (6 : ℝ) ^ 2 - (15 * u * (1 - u ^ 2)) ^ 2 =
          225 * (u ^ 2 - 1 / 3) ^ 2 * (4 / 3 - u ^ 2) + 8 / 3 := by ring
      have hu2 : u ^ 2 ≤ 1 := by
        dsimp only [u]; nlinarith [h.1, h.2]
      have hnn : 0 ≤ 225 * (u ^ 2 - 1 / 3) ^ 2 * (4 / 3 - u ^ 2) + 8 / 3 := by
        have : 0 ≤ 4 / 3 - u ^ 2 := by linarith
        positivity
      linarith
    nlinarith [sq_abs (15 * u * (1 - u ^ 2)), abs_nonneg (15 * u * (1 - u ^ 2))]
  · norm_num

/-- `iteratedDeriv 2 quinticStep` is globally Lipschitz with constant `60`. -/
theorem lipschitzWith_iteratedDeriv_two_quinticStep :
    LipschitzWith 60 (iteratedDeriv 2 quinticStep) := by
  rw [iteratedDeriv_two_quinticStep_eq]
  exact lipschitzWith_quinticStepDeriv2

private lemma integral_taylor_remainder_two {r r' r'' : ℝ → ℝ}
    (hr1 : ∀ s, HasDerivAt r (r' s) s) (hr2 : ∀ s, HasDerivAt r' (r'' s) s)
    (hcont : Continuous r'') :
    r 1 - r 0 - r' 0 - r'' 0 / 2 = ∫ s in (0 : ℝ)..1, (1 - s) * (r'' s - r'' 0) := by
  let F : ℝ → ℝ := fun s ↦ r s + (1 - s) * r' s + (1 - s) ^ 2 / 2 * r'' 0
  have hF (s : ℝ) : HasDerivAt F ((1 - s) * (r'' s - r'' 0)) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) * r' u) ((-1) * r' s + (1 - s) * r'' s) s :=
      h1.mul (hr2 s)
    have h3 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2 / 2 * r'' 0)
        ((2 * (1 - s) * (-1) / 2) * r'' 0) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (2 * (1 - s) * (-1)) s := by
        have h := h1.mul h1
        have heq : (fun u : ℝ ↦ (1 - u) ^ 2) = fun u ↦ (1 - u) * (1 - u) :=
          funext fun u ↦ sq (1 - u)
        rw [heq]
        exact h.congr_deriv (by ring)
      exact (hsq.div_const 2).mul_const (r'' 0)
    exact (((hr1 s).add h2).add h3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * (r'' s - r'' 0)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * (r'' s - r'' 0)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s) hint]
  dsimp only [F]; ring

private lemma integral_s_mul_one_sub_s : ∫ s in (0 : ℝ)..1, (s * (1 - s)) = 1 / 6 := by
  have hF (s : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - u ^ 3 / 3) (s * (1 - s)) s := by
    have hx2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hx3 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    exact ((hx2.div_const 2).sub (hx3.div_const 3)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
    ((by fun_prop : Continuous fun s : ℝ ↦ s * (1 - s)).intervalIntegrable 0 1)]
  norm_num

/-- **Cubic Taylor remainder for `quinticStep`**: for all `x, h : ℝ`,
`|quinticStep (x + h) - quinticStep x - deriv quinticStep x * h -
  iteratedDeriv 2 quinticStep x * h ^ 2 / 2| ≤ 10 * |h| ^ 3`. -/
theorem abs_quinticStep_sub_quadratic_le (x h : ℝ) :
    |quinticStep (x + h) - quinticStep x - deriv quinticStep x * h -
        iteratedDeriv 2 quinticStep x * h ^ 2 / 2| ≤ 10 * |h| ^ 3 := by
  let r : ℝ → ℝ := fun s ↦ quinticStep (x + s * h)
  let r' : ℝ → ℝ := fun s ↦ deriv quinticStep (x + s * h) * h
  let r'' : ℝ → ℝ := fun s ↦ iteratedDeriv 2 quinticStep (x + s * h) * h ^ 2
  have hr1 (s : ℝ) : HasDerivAt r (r' s) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ x + u * h) h s := by
      simpa using ((hasDerivAt_id s).mul_const h).const_add x
    have hd : HasDerivAt quinticStep (deriv quinticStep (x + s * h)) (x + s * h) := by
      rw [deriv_quinticStep_eq]; exact hasDerivAt_quinticStep (x + s * h)
    exact hd.comp s hlin
  have hr2 (s : ℝ) : HasDerivAt r' (r'' s) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ x + u * h) h s := by
      simpa using ((hasDerivAt_id s).mul_const h).const_add x
    have hd : HasDerivAt (deriv quinticStep) (iteratedDeriv 2 quinticStep (x + s * h))
        (x + s * h) := by
      rw [deriv_quinticStep_eq, iteratedDeriv_two_quinticStep_eq]
      exact hasDerivAt_quinticStepDeriv (x + s * h)
    exact ((hd.comp s hlin).mul_const h).congr_deriv (show _ = r'' s by dsimp only [r'']; ring)
  have hc2 : Continuous (iteratedDeriv 2 quinticStep) :=
    lipschitzWith_iteratedDeriv_two_quinticStep.continuous
  have hEq : quinticStep (x + h) - quinticStep x - deriv quinticStep x * h -
      iteratedDeriv 2 quinticStep x * h ^ 2 / 2 = r 1 - r 0 - r' 0 - r'' 0 / 2 := by
    simp [r, r', r'']
  rw [hEq, integral_taylor_remainder_two hr1 hr2 (by dsimp only [r'']; fun_prop)]
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |(1 - s) * (r'' s - r'' 0)| ≤ 60 * |h| ^ 3 * (s * (1 - s)) := by
    have hlip := lipschitzWith_iteratedDeriv_two_quinticStep.dist_le_mul (x + s * h) x
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hlip
    have hdiff : |r'' s - r'' 0| ≤ 60 * s * |h| ^ 3 := by
      dsimp only [r'']
      rw [← sub_mul, abs_mul, abs_pow,
        show (60 : ℝ) * s * |h| ^ 3 = 60 * |s * h| * |h| ^ 2 by
          rw [abs_mul, abs_of_nonneg hs.1]; ring]
      exact mul_le_mul_of_nonneg_right (by simpa [NNReal.coe_ofNat] using hlip) (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    calc (1 - s) * |r'' s - r'' 0|
        ≤ (1 - s) * (60 * s * |h| ^ 3) :=
          mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hs.2)
      _ = 60 * |h| ^ 3 * (s * (1 - s)) := by ring
  have hnorm : |∫ s in (0 : ℝ)..1, (1 - s) * (r'' s - r'' 0)| ≤
      ∫ s in (0 : ℝ)..1, 60 * |h| ^ 3 * (s * (1 - s)) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun s hs ↦ ?_
    · exact (by dsimp only [r'']; fun_prop :
        Continuous fun s : ℝ ↦ ‖(1 - s) * (r'' s - r'' 0)‖).intervalIntegrable 0 1
    · exact (by fun_prop :
        Continuous fun s : ℝ ↦ 60 * |h| ^ 3 * (s * (1 - s))).intervalIntegrable 0 1
    · simpa [Real.norm_eq_abs] using hbound s hs
  refine hnorm.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_s_mul_one_sub_s]; ring

/-- Rescaled smooth indicator `φ_{η, t}(x) = quinticStep ((t - x) / η)` equal to `1` on
`(-∞, t - η]` and `0` on `[t, ∞)` when `0 < η`. -/
def quinticStepScaled (η t x : ℝ) : ℝ :=
  quinticStep ((t - x) / η)

/-- Definitional formula for `ProbabilityTheory.quinticStepScaled`. -/
theorem quinticStepScaled_def (η t x : ℝ) :
    quinticStepScaled η t x = quinticStep ((t - x) / η) := rfl

@[simp, grind =]
theorem quinticStepScaled_of_ge {η t x : ℝ} (hη : 0 < η) (hx : t ≤ x) :
    quinticStepScaled η t x = 0 :=
  quinticStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hη.le)

@[simp, grind =]
theorem quinticStepScaled_of_le_sub {η t x : ℝ} (hη : 0 < η) (hx : x ≤ t - η) :
    quinticStepScaled η t x = 1 :=
  quinticStep_of_one_le ((one_le_div hη).mpr (by linarith))

/-- `quinticStepScaled η t x` lies in `[0, 1]`. -/
theorem quinticStepScaled_nonneg (η t x : ℝ) : 0 ≤ quinticStepScaled η t x :=
  quinticStep_nonneg _

/-- `quinticStepScaled η t x` is at most `1`. -/
theorem quinticStepScaled_le_one (η t x : ℝ) : quinticStepScaled η t x ≤ 1 :=
  quinticStep_le_one _

/-- `quinticStepScaled η t` is `C^2` on `ℝ`. -/
@[fun_prop]
theorem contDiff_quinticStepScaled (η t : ℝ) : ContDiff ℝ 2 (quinticStepScaled η t) := by
  have hlin : ContDiff ℝ 2 (fun x : ℝ ↦ (t - x) / η) :=
    (contDiff_const.sub contDiff_id).div_const η
  exact contDiff_quinticStep.comp hlin

private lemma hasDerivAt_quinticStepScaled (η t x : ℝ) :
    HasDerivAt (quinticStepScaled η t) (-η⁻¹ * deriv quinticStep ((t - x) / η)) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ (t - u) / η) (-η⁻¹) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ t - u) (-1) x := (hasDerivAt_id x).const_sub t
    exact (h1.div_const η).congr_deriv (by ring)
  have hd : HasDerivAt quinticStep (deriv quinticStep ((t - x) / η)) ((t - x) / η) := by
    rw [deriv_quinticStep_eq]; exact hasDerivAt_quinticStep _
  exact (hd.comp x hlin).congr_deriv (by ring)

private lemma deriv_quinticStepScaled_eq (η t x : ℝ) :
    deriv (quinticStepScaled η t) x = -η⁻¹ * deriv quinticStep ((t - x) / η) :=
  (hasDerivAt_quinticStepScaled η t x).deriv

private lemma hasDerivAt_deriv_quinticStepScaled (η t x : ℝ) :
    HasDerivAt (deriv (quinticStepScaled η t))
      (η⁻¹ ^ 2 * iteratedDeriv 2 quinticStep ((t - x) / η)) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ (t - u) / η) (-η⁻¹) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ t - u) (-1) x := (hasDerivAt_id x).const_sub t
    exact (h1.div_const η).congr_deriv (by ring)
  have hd : HasDerivAt (deriv quinticStep) (iteratedDeriv 2 quinticStep ((t - x) / η))
      ((t - x) / η) := by
    rw [deriv_quinticStep_eq, iteratedDeriv_two_quinticStep_eq]
    exact hasDerivAt_quinticStepDeriv _
  have hfun : deriv (quinticStepScaled η t) =
      fun u ↦ -η⁻¹ * deriv quinticStep ((t - u) / η) :=
    funext fun u ↦ deriv_quinticStepScaled_eq η t u
  rw [hfun]
  exact ((hd.comp x hlin).const_mul (-η⁻¹)).congr_deriv (by ring)

private lemma iteratedDeriv_two_quinticStepScaled_eq (η t x : ℝ) :
    iteratedDeriv 2 (quinticStepScaled η t) x =
      η⁻¹ ^ 2 * iteratedDeriv 2 quinticStep ((t - x) / η) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_quinticStepScaled η t x).deriv

/-- First-derivative bound `|deriv (quinticStepScaled η t) x| ≤ 2 * η⁻¹` for `0 < η`. -/
theorem abs_deriv_quinticStepScaled_le {η : ℝ} (hη : 0 < η) (t x : ℝ) :
    |deriv (quinticStepScaled η t) x| ≤ 2 * η⁻¹ := by
  rw [deriv_quinticStepScaled_eq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hη)]
  linarith [mul_le_mul_of_nonneg_left (abs_deriv_quinticStep_le ((t - x) / η))
    (inv_pos.mpr hη).le]

/-- Second-derivative bound `|iteratedDeriv 2 (quinticStepScaled η t) x| ≤ 6 * η⁻¹ ^ 2`. -/
theorem abs_iteratedDeriv_two_quinticStepScaled_le (η t x : ℝ) :
    |iteratedDeriv 2 (quinticStepScaled η t) x| ≤ 6 * η⁻¹ ^ 2 := by
  rw [iteratedDeriv_two_quinticStepScaled_eq, abs_mul, abs_of_nonneg (sq_nonneg η⁻¹)]
  linarith [mul_le_mul_of_nonneg_left
    (abs_iteratedDeriv_two_quinticStep_le ((t - x) / η)) (sq_nonneg η⁻¹)]

/-- Global Lipschitz bound for `iteratedDeriv 2 (quinticStepScaled η t)` with constant
`60 * η⁻¹ ^ 3` when `0 < η`. -/
theorem abs_iteratedDeriv_two_quinticStepScaled_sub_le {η : ℝ} (hη : 0 < η) (t x y : ℝ) :
    |iteratedDeriv 2 (quinticStepScaled η t) x - iteratedDeriv 2 (quinticStepScaled η t) y| ≤
      60 * η⁻¹ ^ 3 * |x - y| := by
  rw [iteratedDeriv_two_quinticStepScaled_eq, iteratedDeriv_two_quinticStepScaled_eq, ← mul_sub,
    abs_mul, abs_of_nonneg (sq_nonneg η⁻¹)]
  have hlip := lipschitzWith_iteratedDeriv_two_quinticStep.dist_le_mul ((t - x) / η) ((t - y) / η)
  rw [Real.dist_eq, Real.dist_eq, show (t - x) / η - (t - y) / η = -(x - y) / η by ring,
    abs_div, abs_neg, abs_of_pos hη] at hlip
  calc η⁻¹ ^ 2 * |iteratedDeriv 2 quinticStep ((t - x) / η) -
        iteratedDeriv 2 quinticStep ((t - y) / η)|
      ≤ η⁻¹ ^ 2 * (60 * (|x - y| / η)) :=
        mul_le_mul_of_nonneg_left (by simpa [NNReal.coe_ofNat] using hlip) (sq_nonneg η⁻¹)
    _ = 60 * η⁻¹ ^ 3 * |x - y| := by rw [div_eq_mul_inv]; ring

/-- **Rescaled cubic Taylor remainder**: for `0 < η` and all `t, x, h : ℝ`,
`|φ_{η, t}(x + h) - φ_{η, t}(x) - φ'_{η, t}(x) * h - φ''_{η, t}(x) * h^2 / 2|
  ≤ 10 * η⁻¹ ^ 3 * |h| ^ 3`. -/
theorem abs_quinticStepScaled_sub_quadratic_le {η : ℝ} (hη : 0 < η) (t x h : ℝ) :
    |quinticStepScaled η t (x + h) - quinticStepScaled η t x -
        deriv (quinticStepScaled η t) x * h -
        iteratedDeriv 2 (quinticStepScaled η t) x * h ^ 2 / 2| ≤
      10 * η⁻¹ ^ 3 * |h| ^ 3 := by
  have h1 := abs_quinticStep_sub_quadratic_le ((t - x) / η) (-h / η)
  have harg : (t - x) / η + -h / η = (t - (x + h)) / η := by ring
  rw [harg] at h1
  have hlhs : quinticStepScaled η t (x + h) - quinticStepScaled η t x -
      deriv (quinticStepScaled η t) x * h -
      iteratedDeriv 2 (quinticStepScaled η t) x * h ^ 2 / 2 =
      quinticStep ((t - (x + h)) / η) - quinticStep ((t - x) / η) -
        deriv quinticStep ((t - x) / η) * (-h / η) -
        iteratedDeriv 2 quinticStep ((t - x) / η) * (-h / η) ^ 2 / 2 := by
    rw [quinticStepScaled_def, quinticStepScaled_def, deriv_quinticStepScaled_eq,
      iteratedDeriv_two_quinticStepScaled_eq]
    ring
  rw [hlhs]
  refine h1.trans_eq ?_
  rw [abs_div, abs_neg, abs_of_pos hη, div_eq_mul_inv, mul_pow]
  ring

end QuinticStep

/-! ### 2. Multivariate Product Bump, Partial Derivatives, and Cubic Remainder -/

section QuinticProduct

/-- Multivariate product bump `Φ_{η, t}(x) = ∏ r : Fin k, quinticStepScaled η (t r) (x r)`. -/
def quinticProduct {k : ℕ} (η : ℝ) (t x : Fin k → ℝ) : ℝ :=
  ∏ r : Fin k, quinticStepScaled η (t r) (x r)

/-- Definitional formula for `ProbabilityTheory.quinticProduct`. -/
theorem quinticProduct_def {k : ℕ} (η : ℝ) (t x : Fin k → ℝ) :
    quinticProduct η t x = ∏ r : Fin k, quinticStepScaled η (t r) (x r) := rfl

/-- `quinticProduct η t x` is nonnegative. -/
theorem quinticProduct_nonneg {k : ℕ} (η : ℝ) (t x : Fin k → ℝ) :
    0 ≤ quinticProduct η t x :=
  Finset.prod_nonneg fun _ _ ↦ quinticStepScaled_nonneg _ _ _

/-- `quinticProduct η t x` is at most `1`. -/
theorem quinticProduct_le_one {k : ℕ} (η : ℝ) (t x : Fin k → ℝ) :
    quinticProduct η t x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ quinticStepScaled_nonneg _ _ _)
    (fun _ _ ↦ quinticStepScaled_le_one _ _ _)

/-- `quinticProduct η t` is continuous on `Fin k → ℝ`. -/
@[fun_prop]
theorem continuous_quinticProduct {k : ℕ} (η : ℝ) (t : Fin k → ℝ) :
    Continuous (quinticProduct η t) := by
  rw [show quinticProduct η t = fun x ↦ ∏ r : Fin k, quinticStepScaled η (t r) (x r) from
    funext fun x ↦ quinticProduct_def η t x]
  exact continuous_finsetProd _ fun r _ ↦
    (contDiff_quinticStepScaled η (t r)).continuous.comp (continuous_apply r)

/-- First partial derivative `∂_r Φ_{η, t}(x)` of `quinticProduct η t` along coordinate `r`. -/
def quinticProductPartial {k : ℕ} (η : ℝ) (t : Fin k → ℝ) (r : Fin k) (x : Fin k → ℝ) : ℝ :=
  deriv (quinticStepScaled η (t r)) (x r) *
    ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a)

/-- Definitional formula for `ProbabilityTheory.quinticProductPartial`. -/
theorem quinticProductPartial_def {k : ℕ} (η : ℝ) (t : Fin k → ℝ) (r : Fin k) (x : Fin k → ℝ) :
    quinticProductPartial η t r x =
      deriv (quinticStepScaled η (t r)) (x r) *
        ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a) := rfl

/-- Second partial derivative `∂_{r, q}^2 Φ_{η, t}(x)` of `quinticProduct η t` along
coordinates `r, q : Fin k`. -/
def quinticProductPartial2 {k : ℕ} (η : ℝ) (t : Fin k → ℝ) (r q : Fin k) (x : Fin k → ℝ) : ℝ :=
  if r = q then
    iteratedDeriv 2 (quinticStepScaled η (t r)) (x r) *
      ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a)
  else
    deriv (quinticStepScaled η (t r)) (x r) * deriv (quinticStepScaled η (t q)) (x q) *
      ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (x a)

/-- Definitional formula for `ProbabilityTheory.quinticProductPartial2`. -/
theorem quinticProductPartial2_def {k : ℕ} (η : ℝ) (t : Fin k → ℝ) (r q : Fin k)
    (x : Fin k → ℝ) :
    quinticProductPartial2 η t r q x =
      if r = q then
        iteratedDeriv 2 (quinticStepScaled η (t r)) (x r) *
          ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a)
      else
        deriv (quinticStepScaled η (t r)) (x r) * deriv (quinticStepScaled η (t q)) (x q) *
          ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (x a) := rfl

/-- Uniform first-partial bound `|∂_r Φ_{η, t}(x)| ≤ 2 * η⁻¹` for `0 < η`. -/
theorem abs_quinticProductPartial_le {k : ℕ} {η : ℝ} (hη : 0 < η) (t : Fin k → ℝ) (r : Fin k)
    (x : Fin k → ℝ) : |quinticProductPartial η t r x| ≤ 2 * η⁻¹ := by
  rw [quinticProductPartial_def, abs_mul]
  have hprod_nn : 0 ≤ ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a) :=
    Finset.prod_nonneg fun _ _ ↦ quinticStepScaled_nonneg _ _ _
  have hprod_le : ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ quinticStepScaled_nonneg _ _ _)
      (fun _ _ ↦ quinticStepScaled_le_one _ _ _)
  rw [abs_of_nonneg hprod_nn]
  calc |deriv (quinticStepScaled η (t r)) (x r)| *
        ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a)
      ≤ (2 * η⁻¹) * 1 := mul_le_mul (abs_deriv_quinticStepScaled_le hη _ _) hprod_le hprod_nn
        (by positivity)
    _ = 2 * η⁻¹ := mul_one _

/-- Uniform second-partial bound `|∂_{r, q}^2 Φ_{η, t}(x)| ≤ 6 * η⁻¹ ^ 2` for `0 < η`. -/
theorem abs_quinticProductPartial2_le {k : ℕ} {η : ℝ} (hη : 0 < η) (t : Fin k → ℝ) (r q : Fin k)
    (x : Fin k → ℝ) : |quinticProductPartial2 η t r q x| ≤ 6 * η⁻¹ ^ 2 := by
  rw [quinticProductPartial2_def]
  split_ifs with hrq
  · rw [abs_mul]
    have hprod_nn : 0 ≤ ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a) :=
      Finset.prod_nonneg fun _ _ ↦ quinticStepScaled_nonneg _ _ _
    have hprod_le : ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ quinticStepScaled_nonneg _ _ _)
        (fun _ _ ↦ quinticStepScaled_le_one _ _ _)
    rw [abs_of_nonneg hprod_nn]
    calc |iteratedDeriv 2 (quinticStepScaled η (t r)) (x r)| *
          ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a)
        ≤ (6 * η⁻¹ ^ 2) * 1 := mul_le_mul (abs_iteratedDeriv_two_quinticStepScaled_le η _ _)
          hprod_le hprod_nn (by positivity)
      _ = 6 * η⁻¹ ^ 2 := mul_one _
  · rw [abs_mul, abs_mul]
    have hprod_nn : 0 ≤ ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (x a) :=
      Finset.prod_nonneg fun _ _ ↦ quinticStepScaled_nonneg _ _ _
    have hprod_le : ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (x a) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ quinticStepScaled_nonneg _ _ _)
        (fun _ _ ↦ quinticStepScaled_le_one _ _ _)
    rw [abs_of_nonneg hprod_nn]
    have h12 : |deriv (quinticStepScaled η (t r)) (x r)| *
        |deriv (quinticStepScaled η (t q)) (x q)| ≤ (2 * η⁻¹) * (2 * η⁻¹) :=
      mul_le_mul (abs_deriv_quinticStepScaled_le hη _ _) (abs_deriv_quinticStepScaled_le hη _ _)
        (abs_nonneg _) (by positivity)
    calc |deriv (quinticStepScaled η (t r)) (x r)| *
          |deriv (quinticStepScaled η (t q)) (x q)| *
          ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (x a)
        ≤ ((2 * η⁻¹) * (2 * η⁻¹)) * 1 := mul_le_mul h12 hprod_le hprod_nn (by positivity)
      _ = 4 * η⁻¹ ^ 2 := by ring
      _ ≤ 6 * η⁻¹ ^ 2 := by nlinarith [sq_nonneg η⁻¹]

/-- Continuity of `quinticProductPartial η t r`. -/
@[fun_prop]
theorem continuous_quinticProductPartial {k : ℕ} (η : ℝ) (t : Fin k → ℝ) (r : Fin k) :
    Continuous (quinticProductPartial η t r) := by
  have hfun : quinticProductPartial η t r = fun x ↦
      deriv (quinticStepScaled η (t r)) (x r) *
        ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a) :=
    funext fun x ↦ quinticProductPartial_def η t r x
  rw [hfun]
  have hd_cont : Continuous (deriv (quinticStepScaled η (t r))) :=
    (contDiff_quinticStepScaled η (t r)).continuous_deriv (by decide)
  exact (hd_cont.comp (continuous_apply r)).mul
    (continuous_finsetProd _ fun a _ ↦
      (contDiff_quinticStepScaled η (t a)).continuous.comp (continuous_apply a))

/-- Continuity of `quinticProductPartial2 η t r q`. -/
@[fun_prop]
theorem continuous_quinticProductPartial2 {k : ℕ} (η : ℝ) (t : Fin k → ℝ) (r q : Fin k) :
    Continuous (quinticProductPartial2 η t r q) := by
  have hfun : quinticProductPartial2 η t r q = fun x ↦
      if r = q then
        iteratedDeriv 2 (quinticStepScaled η (t r)) (x r) *
          ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a)
      else
        deriv (quinticStepScaled η (t r)) (x r) * deriv (quinticStepScaled η (t q)) (x q) *
          ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (x a) :=
    funext fun x ↦ quinticProductPartial2_def η t r q x
  rw [hfun]
  by_cases hrq : r = q
  · simp only [hrq, ↓reduceIte]
    have hd2_cont : Continuous (iteratedDeriv 2 (quinticStepScaled η (t q))) :=
      (contDiff_quinticStepScaled η (t q)).continuous_iteratedDeriv 2 le_rfl
    exact (hd2_cont.comp (continuous_apply q)).mul
      (continuous_finsetProd _ fun a _ ↦
        (contDiff_quinticStepScaled η (t a)).continuous.comp (continuous_apply a))
  · simp only [hrq, ↓reduceIte]
    have hdr_cont : Continuous (deriv (quinticStepScaled η (t r))) :=
      (contDiff_quinticStepScaled η (t r)).continuous_deriv (by decide)
    have hdq_cont : Continuous (deriv (quinticStepScaled η (t q))) :=
      (contDiff_quinticStepScaled η (t q)).continuous_deriv (by decide)
    exact ((hdr_cont.comp (continuous_apply r)).mul (hdq_cont.comp (continuous_apply q))).mul
      (continuous_finsetProd _ fun a _ ↦
        (contDiff_quinticStepScaled η (t a)).continuous.comp (continuous_apply a))

/-- Directional derivative of `quinticProduct η t` along any `C^1` curve `γ : ℝ → Fin k → ℝ`. -/
theorem hasDerivAt_quinticProduct_comp {k : ℕ} (η : ℝ) (t : Fin k → ℝ)
    {γ γ' : ℝ → Fin k → ℝ} {s : ℝ} (hγ : ∀ r, HasDerivAt (fun u ↦ γ u r) (γ' s r) s) :
    HasDerivAt (fun u ↦ quinticProduct η t (γ u))
      (∑ r : Fin k, quinticProductPartial η t r (γ s) * γ' s r) s := by
  have hfun : (fun u ↦ quinticProduct η t (γ u)) =
      fun u ↦ ∏ r : Fin k, quinticStepScaled η (t r) (γ u r) :=
    funext fun u ↦ quinticProduct_def η t (γ u)
  rw [hfun]
  have hfactor (r : Fin k) :
      HasDerivAt (fun u ↦ quinticStepScaled η (t r) (γ u r))
        (deriv (quinticStepScaled η (t r)) (γ s r) * γ' s r) s := by
    have hd : HasDerivAt (quinticStepScaled η (t r))
        (deriv (quinticStepScaled η (t r)) (γ s r)) (γ s r) :=
      ((contDiff_quinticStepScaled η (t r)).differentiable (by decide) (γ s r)).hasDerivAt
    exact HasDerivAt.comp (h₂ := quinticStepScaled η (t r)) (h := fun u ↦ γ u r) s hd (hγ r)
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun r _ ↦ hfactor r)).congr_deriv ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [quinticProductPartial_def, smul_eq_mul]
  ring

/-- Directional derivative of `quinticProductPartial η t r` along any `C^1` curve
`γ : ℝ → Fin k → ℝ`. -/
theorem hasDerivAt_quinticProductPartial_comp {k : ℕ} (η : ℝ) (t : Fin k → ℝ) (r : Fin k)
    {γ γ' : ℝ → Fin k → ℝ} {s : ℝ} (hγ : ∀ a, HasDerivAt (fun u ↦ γ u a) (γ' s a) s) :
    HasDerivAt (fun u ↦ quinticProductPartial η t r (γ u))
      (∑ q : Fin k, quinticProductPartial2 η t r q (γ s) * γ' s q) s := by
  have hfun : (fun u ↦ quinticProductPartial η t r (γ u)) =
      fun u ↦ deriv (quinticStepScaled η (t r)) (γ u r) *
        ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (γ u a) :=
    funext fun u ↦ quinticProductPartial_def η t r (γ u)
  rw [hfun]
  have hd_left : HasDerivAt (fun u ↦ deriv (quinticStepScaled η (t r)) (γ u r))
      (iteratedDeriv 2 (quinticStepScaled η (t r)) (γ s r) * γ' s r) s := by
    have hd : HasDerivAt (deriv (quinticStepScaled η (t r)))
        (iteratedDeriv 2 (quinticStepScaled η (t r)) (γ s r)) (γ s r) := by
      rw [iteratedDeriv_two_quinticStepScaled_eq]
      exact hasDerivAt_deriv_quinticStepScaled η (t r) (γ s r)
    exact HasDerivAt.comp (h₂ := deriv (quinticStepScaled η (t r))) (h := fun u ↦ γ u r) s hd
      (hγ r)
  have hd_right : HasDerivAt (fun u ↦ ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (γ u a))
      (∑ q ∈ Finset.univ.erase r,
        (∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (γ s a)) •
          (deriv (quinticStepScaled η (t q)) (γ s q) * γ' s q)) s := by
    refine HasDerivAt.fun_finsetProd fun a _ ↦ ?_
    have hd : HasDerivAt (quinticStepScaled η (t a))
        (deriv (quinticStepScaled η (t a)) (γ s a)) (γ s a) :=
      ((contDiff_quinticStepScaled η (t a)).differentiable (by decide) (γ s a)).hasDerivAt
    exact HasDerivAt.comp (h₂ := quinticStepScaled η (t a)) (h := fun u ↦ γ u a) s hd (hγ a)
  refine (hd_left.mul hd_right).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  congr 1
  · simp [quinticProductPartial2_def]; ring
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hrq : r ≠ q := (Finset.mem_erase.mp hq).1.symm
    simp only [quinticProductPartial2_def, hrq, ↓reduceIte, smul_eq_mul]
    ring

/-- Telescoping bound for finite products in `[0, 1]`:
`|∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i|`. -/
private lemma abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hsplit : a i * ∏ j ∈ t, a j - b i * ∏ j ∈ t, b j =
        (a i - b i) * ∏ j ∈ t, a j + b i * (∏ j ∈ t, a j - ∏ j ∈ t, b j) := by ring
    rw [hsplit]
    have hpa_nn : 0 ≤ ∏ j ∈ t, a j :=
      Finset.prod_nonneg fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have hpa_le : ∏ j ∈ t, a j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
    have hbi_nn : 0 ≤ b i := hb0 i (Finset.mem_insert_self i t)
    have hbi_le : b i ≤ 1 := hb1 i (Finset.mem_insert_self i t)
    have h1 : |(a i - b i) * ∏ j ∈ t, a j| ≤ |a i - b i| := by
      rw [abs_mul, abs_of_nonneg hpa_nn]
      exact mul_le_of_le_one_right (abs_nonneg _) hpa_le
    have h2 : |b i * (∏ j ∈ t, a j - ∏ j ∈ t, b j)| ≤ ∑ j ∈ t, |a j - b j| := by
      rw [abs_mul, abs_of_nonneg hbi_nn]
      refine (mul_le_of_le_one_left (abs_nonneg _) hbi_le).trans ?_
      exact ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hb0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hb1 j (Finset.mem_insert_of_mem hj))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Lipschitz bound for `quinticStepScaled η t` with constant `2 * η⁻¹` (`0 < η`). -/
private lemma abs_quinticStepScaled_sub_le {η : ℝ} (hη : 0 < η) (t x y : ℝ) :
    |quinticStepScaled η t x - quinticStepScaled η t y| ≤ 2 * η⁻¹ * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ ((contDiff_quinticStepScaled η t).differentiable (by decide) z))
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using abs_deriv_quinticStepScaled_le hη t z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- Lipschitz bound for `deriv (quinticStepScaled η t)` with constant `6 * η⁻¹ ^ 2`. -/
private lemma abs_deriv_quinticStepScaled_sub_le (η t x y : ℝ) :
    |deriv (quinticStepScaled η t) x - deriv (quinticStepScaled η t) y| ≤
      6 * η⁻¹ ^ 2 * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hasDerivAt_deriv_quinticStepScaled η t z).differentiableAt)
    (fun z _ ↦ by
      rw [Real.norm_eq_abs, show deriv (deriv (quinticStepScaled η t)) z =
        iteratedDeriv 2 (quinticStepScaled η t) z by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact abs_iteratedDeriv_two_quinticStepScaled_le η t z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- **Multivariate cubic Taylor remainder for `quinticProduct`**: for `0 < η` and all
`t, x, h : Fin k → ℝ`,
`|Φ_{η, t}(x + h) - Φ_{η, t}(x) - ∑ r, ∂_r Φ_{η, t}(x) h_r -
  (1 / 2) ∑ r, ∑ q, ∂_{r, q}^2 Φ_{η, t}(x) h_r h_q| ≤ 10 * η⁻¹ ^ 3 * (∑ r, |h r|) ^ 3`. -/
theorem abs_quinticProduct_sub_quadratic_le {k : ℕ} {η : ℝ} (hη : 0 < η) (t x h : Fin k → ℝ) :
    |quinticProduct η t (x + h) - quinticProduct η t x -
        (∑ r : Fin k, quinticProductPartial η t r x * h r) -
        (∑ r : Fin k, ∑ q : Fin k, quinticProductPartial2 η t r q x * h r * h q) / 2| ≤
      10 * η⁻¹ ^ 3 * (∑ r : Fin k, |h r|) ^ 3 := by
  let γ : ℝ → Fin k → ℝ := fun s r ↦ x r + s * h r
  let g : ℝ → ℝ := fun s ↦ quinticProduct η t (γ s)
  let g' : ℝ → ℝ := fun s ↦ ∑ r : Fin k, quinticProductPartial η t r (γ s) * h r
  let g'' : ℝ → ℝ := fun s ↦
    ∑ r : Fin k, ∑ q : Fin k, quinticProductPartial2 η t r q (γ s) * h r * h q
  have hγ (s : ℝ) (r : Fin k) : HasDerivAt (fun u ↦ γ u r) (h r) s := by
    simpa [γ] using ((hasDerivAt_id s).mul_const (h r)).const_add (x r)
  have hg1 (s : ℝ) : HasDerivAt g (g' s) s :=
    hasDerivAt_quinticProduct_comp η t (γ := γ) (γ' := fun _ ↦ h) (hγ s)
  have hg2 (s : ℝ) : HasDerivAt g' (g'' s) s := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
      (hasDerivAt_quinticProductPartial_comp η t r (γ := γ) (γ' := fun _ ↦ h) (hγ s)).mul_const
        (h r)).congr_deriv ?_
    dsimp only [g'']
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hγ_cont : Continuous γ :=
    continuous_pi fun r ↦ continuous_const.add (continuous_id.mul continuous_const)
  have hg2_cont : Continuous g'' := by
    dsimp only [g'']
    refine continuous_finsetSum _ fun r _ ↦ continuous_finsetSum _ fun q _ ↦ ?_
    exact (((continuous_quinticProductPartial2 η t r q).comp hγ_cont).mul continuous_const).mul
      continuous_const
  have hEq : quinticProduct η t (x + h) - quinticProduct η t x -
      (∑ r : Fin k, quinticProductPartial η t r x * h r) -
      (∑ r : Fin k, ∑ q : Fin k, quinticProductPartial2 η t r q x * h r * h q) / 2 =
      g 1 - g 0 - g' 0 - g'' 0 / 2 := by
    have hγ1 : γ 1 = x + h := funext fun r ↦ by simp [γ]
    have hγ0 : γ 0 = x := funext fun r ↦ by simp [γ]
    simp [g, g', g'', hγ1, hγ0]
  rw [hEq, integral_taylor_remainder_two hg1 hg2 hg2_cont]
  set L : ℝ := ∑ r : Fin k, |h r|
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |g'' s - g'' 0| ≤ 60 * η⁻¹ ^ 3 * s * L ^ 3 := by
    have hs0 : 0 ≤ s := hs.1
    have hγ0 : γ 0 = x := funext fun r ↦ by simp [γ]
    have hprod_sub (S : Finset (Fin k)) :
        |∏ a ∈ S, quinticStepScaled η (t a) (γ s a) -
          ∏ a ∈ S, quinticStepScaled η (t a) (x a)| ≤ 2 * η⁻¹ * s * L := by
      refine (abs_prod_sub_prod_le_sum S
        (fun _ _ ↦ quinticStepScaled_nonneg _ _ _) (fun _ _ ↦ quinticStepScaled_le_one _ _ _)
        (fun _ _ ↦ quinticStepScaled_nonneg _ _ _)
        (fun _ _ ↦ quinticStepScaled_le_one _ _ _)).trans ?_
      calc ∑ a ∈ S, |quinticStepScaled η (t a) (γ s a) - quinticStepScaled η (t a) (x a)|
          ≤ ∑ a ∈ S, 2 * η⁻¹ * |γ s a - x a| :=
            Finset.sum_le_sum fun a _ ↦ abs_quinticStepScaled_sub_le hη (t a) (γ s a) (x a)
        _ = ∑ a ∈ S, 2 * η⁻¹ * s * |h a| := Finset.sum_congr rfl fun a _ ↦ by
            simp only [γ, add_sub_cancel_left, abs_mul, abs_of_nonneg hs0]; ring
        _ ≤ ∑ a : Fin k, 2 * η⁻¹ * s * |h a| :=
            Finset.sum_le_univ_sum_of_nonneg fun a ↦ by positivity
        _ = 2 * η⁻¹ * s * L := by rw [← Finset.mul_sum]
    have hterm (r q : Fin k) :
        |(quinticProductPartial2 η t r q (γ s) - quinticProductPartial2 η t r q x) *
          h r * h q| ≤ 60 * η⁻¹ ^ 3 * s * (L * |h r| * |h q|) := by
      rw [abs_mul, abs_mul]
      suffices hpart :
          |quinticProductPartial2 η t r q (γ s) - quinticProductPartial2 η t r q x| ≤
            60 * η⁻¹ ^ 3 * s * L by
        calc |quinticProductPartial2 η t r q (γ s) - quinticProductPartial2 η t r q x| *
              |h r| * |h q|
            ≤ (60 * η⁻¹ ^ 3 * s * L) * |h r| * |h q| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpart (abs_nonneg _))
                (abs_nonneg _)
          _ = 60 * η⁻¹ ^ 3 * s * (L * |h r| * |h q|) := by ring
      rw [quinticProductPartial2_def, quinticProductPartial2_def]
      split_ifs with hrq
      · set A := iteratedDeriv 2 (quinticStepScaled η (t r)) (γ s r)
        set B := iteratedDeriv 2 (quinticStepScaled η (t r)) (x r)
        set P := ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (γ s a)
        set Q := ∏ a ∈ Finset.univ.erase r, quinticStepScaled η (t a) (x a)
        have hsplit : A * P - B * Q = (A - B) * P + B * (P - Q) := by ring
        rw [hsplit]
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ quinticStepScaled_nonneg _ _ _
        have hP_le : P ≤ 1 := Finset.prod_le_one₀
          (fun _ _ ↦ quinticStepScaled_nonneg _ _ _) (fun _ _ ↦ quinticStepScaled_le_one _ _ _)
        have hAB : |A - B| ≤ 60 * η⁻¹ ^ 3 * s * |h r| := by
          have h1 := abs_iteratedDeriv_two_quinticStepScaled_sub_le hη (t r) (γ s r) (x r)
          simpa [A, B, γ, abs_mul, abs_of_nonneg hs0, mul_assoc] using h1
        have hhr_le : |h r| ≤ L :=
          Finset.single_le_sum (fun a _ ↦ abs_nonneg (h a)) (Finset.mem_univ r)
        have h1 : |(A - B) * P| ≤ 60 * η⁻¹ ^ 3 * s * |h r| := by
          rw [abs_mul, abs_of_nonneg hP_nn]
          exact (mul_le_of_le_one_right (abs_nonneg _) hP_le).trans hAB
        have hPQ_tight : |P - Q| ≤ 2 * η⁻¹ * s * (L - |h r|) := by
          refine (abs_prod_sub_prod_le_sum (Finset.univ.erase r)
            (fun _ _ ↦ quinticStepScaled_nonneg _ _ _) (fun _ _ ↦ quinticStepScaled_le_one _ _ _)
            (fun _ _ ↦ quinticStepScaled_nonneg _ _ _)
            (fun _ _ ↦ quinticStepScaled_le_one _ _ _)).trans ?_
          calc ∑ a ∈ Finset.univ.erase r,
                |quinticStepScaled η (t a) (γ s a) - quinticStepScaled η (t a) (x a)|
              ≤ ∑ a ∈ Finset.univ.erase r, 2 * η⁻¹ * |γ s a - x a| :=
                Finset.sum_le_sum fun a _ ↦ abs_quinticStepScaled_sub_le hη (t a) (γ s a) (x a)
            _ = ∑ a ∈ Finset.univ.erase r, 2 * η⁻¹ * s * |h a| := Finset.sum_congr rfl fun a _ ↦ by
                simp only [γ, add_sub_cancel_left, abs_mul, abs_of_nonneg hs0]; ring
            _ = 2 * η⁻¹ * s * ∑ a ∈ Finset.univ.erase r, |h a| := by rw [← Finset.mul_sum]
            _ = 2 * η⁻¹ * s * (L - |h r|) := by
                rw [Finset.sum_erase_eq_sub (Finset.mem_univ r)]
        have h2_tight : |B * (P - Q)| ≤ 12 * η⁻¹ ^ 3 * s * (L - |h r|) := by
          rw [abs_mul]
          calc |B| * |P - Q|
              ≤ (6 * η⁻¹ ^ 2) * (2 * η⁻¹ * s * (L - |h r|)) :=
                mul_le_mul (abs_iteratedDeriv_two_quinticStepScaled_le η _ _)
                  hPQ_tight (abs_nonneg _) (by positivity)
            _ = 12 * η⁻¹ ^ 3 * s * (L - |h r|) := by ring
        have hsum_le : 60 * η⁻¹ ^ 3 * s * |h r| + 12 * η⁻¹ ^ 3 * s * (L - |h r|) ≤
            60 * η⁻¹ ^ 3 * s * L := by
          have hnn : 0 ≤ η⁻¹ ^ 3 * s := by positivity
          nlinarith [hhr_le, hnn]
        exact (abs_add_le _ _).trans ((add_le_add h1 h2_tight).trans hsum_le)
      · set A1 := deriv (quinticStepScaled η (t r)) (γ s r)
        set B1 := deriv (quinticStepScaled η (t r)) (x r)
        set A2 := deriv (quinticStepScaled η (t q)) (γ s q)
        set B2 := deriv (quinticStepScaled η (t q)) (x q)
        set P := ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (γ s a)
        set Q := ∏ a ∈ (Finset.univ.erase r).erase q, quinticStepScaled η (t a) (x a)
        have hsplit : A1 * A2 * P - B1 * B2 * Q =
            (A1 - B1) * A2 * P + B1 * (A2 - B2) * P + B1 * B2 * (P - Q) := by ring
        rw [hsplit]
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ quinticStepScaled_nonneg _ _ _
        have hP_le : P ≤ 1 := Finset.prod_le_one₀
          (fun _ _ ↦ quinticStepScaled_nonneg _ _ _) (fun _ _ ↦ quinticStepScaled_le_one _ _ _)
        have hA1B1 : |A1 - B1| ≤ 6 * η⁻¹ ^ 2 * s * |h r| := by
          have h1 := abs_deriv_quinticStepScaled_sub_le η (t r) (γ s r) (x r)
          simpa [A1, B1, γ, abs_mul, abs_of_nonneg hs0, mul_assoc] using h1
        have hA2B2 : |A2 - B2| ≤ 6 * η⁻¹ ^ 2 * s * |h q| := by
          have h1 := abs_deriv_quinticStepScaled_sub_le η (t q) (γ s q) (x q)
          simpa [A2, B2, γ, abs_mul, abs_of_nonneg hs0, mul_assoc] using h1
        have h1 : |(A1 - B1) * A2 * P| ≤ 12 * η⁻¹ ^ 3 * s * |h r| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hP_nn]
          refine (mul_le_of_le_one_right (by positivity) hP_le).trans ?_
          calc |A1 - B1| * |A2|
              ≤ (6 * η⁻¹ ^ 2 * s * |h r|) * (2 * η⁻¹) :=
                mul_le_mul hA1B1 (abs_deriv_quinticStepScaled_le hη _ _) (abs_nonneg _)
                  (by positivity)
            _ = 12 * η⁻¹ ^ 3 * s * |h r| := by ring
        have h2 : |B1 * (A2 - B2) * P| ≤ 12 * η⁻¹ ^ 3 * s * |h q| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hP_nn]
          refine (mul_le_of_le_one_right (by positivity) hP_le).trans ?_
          calc |B1| * |A2 - B2|
              ≤ (2 * η⁻¹) * (6 * η⁻¹ ^ 2 * s * |h q|) :=
                mul_le_mul (abs_deriv_quinticStepScaled_le hη _ _) hA2B2 (abs_nonneg _)
                  (by positivity)
            _ = 12 * η⁻¹ ^ 3 * s * |h q| := by ring
        have h3 : |B1 * B2 * (P - Q)| ≤ 8 * η⁻¹ ^ 3 * s * L := by
          rw [abs_mul, abs_mul]
          have hB12 : |B1| * |B2| ≤ 4 * η⁻¹ ^ 2 := by
            calc |B1| * |B2|
                ≤ (2 * η⁻¹) * (2 * η⁻¹) :=
                  mul_le_mul (abs_deriv_quinticStepScaled_le hη _ _)
                    (abs_deriv_quinticStepScaled_le hη _ _) (abs_nonneg _) (by positivity)
              _ = 4 * η⁻¹ ^ 2 := by ring
          calc |B1| * |B2| * |P - Q|
              ≤ (4 * η⁻¹ ^ 2) * (2 * η⁻¹ * s * L) :=
                mul_le_mul hB12 (hprod_sub _) (abs_nonneg _) (by positivity)
            _ = 8 * η⁻¹ ^ 3 * s * L := by ring
        have hhr_le : |h r| ≤ L :=
          Finset.single_le_sum (fun a _ ↦ abs_nonneg (h a)) (Finset.mem_univ r)
        have hhq_le : |h q| ≤ L :=
          Finset.single_le_sum (fun a _ ↦ abs_nonneg (h a)) (Finset.mem_univ q)
        have hsum_le : 12 * η⁻¹ ^ 3 * s * |h r| + 12 * η⁻¹ ^ 3 * s * |h q| +
            8 * η⁻¹ ^ 3 * s * L ≤ 60 * η⁻¹ ^ 3 * s * L := by
          have hnn : 0 ≤ η⁻¹ ^ 3 * s := by positivity
          nlinarith [hhr_le, hhq_le, hL_nn, hnn]
        exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
          ((add_le_add (add_le_add h1 h2) h3).trans hsum_le)
    have hg_sub : g'' s - g'' 0 = ∑ r : Fin k, ∑ q : Fin k,
        (quinticProductPartial2 η t r q (γ s) - quinticProductPartial2 η t r q x) *
          h r * h q := by
      dsimp only [g'']
      rw [hγ0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hg_sub]
    calc |∑ r : Fin k, ∑ q : Fin k,
            (quinticProductPartial2 η t r q (γ s) - quinticProductPartial2 η t r q x) *
              h r * h q|
        ≤ ∑ r : Fin k, |∑ q : Fin k,
            (quinticProductPartial2 η t r q (γ s) - quinticProductPartial2 η t r q x) *
              h r * h q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin k, ∑ q : Fin k,
            |(quinticProductPartial2 η t r q (γ s) - quinticProductPartial2 η t r q x) *
              h r * h q| := Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin k, ∑ q : Fin k, 60 * η⁻¹ ^ 3 * s * (L * |h r| * |h q|) :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun q _ ↦ hterm r q
      _ = 60 * η⁻¹ ^ 3 * s * L ^ 3 := by
            have hinner (r : Fin k) :
                ∑ q : Fin k, 60 * η⁻¹ ^ 3 * s * (L * |h r| * |h q|) =
                  (60 * η⁻¹ ^ 3 * s * L ^ 2) * |h r| := by
              rw [show (fun q : Fin k ↦ 60 * η⁻¹ ^ 3 * s * (L * |h r| * |h q|)) =
                  fun q ↦ (60 * η⁻¹ ^ 3 * s * L * |h r|) * |h q| from
                  funext fun q ↦ by ring, ← Finset.mul_sum]
              ring
            simp_rw [hinner, ← Finset.mul_sum]
            ring
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |(1 - s) * (g'' s - g'' 0)| ≤ 60 * η⁻¹ ^ 3 * L ^ 3 * (s * (1 - s)) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    calc (1 - s) * |g'' s - g'' 0|
        ≤ (1 - s) * (60 * η⁻¹ ^ 3 * s * L ^ 3) :=
          mul_le_mul_of_nonneg_left (hdiff s hs) (sub_nonneg.mpr hs.2)
      _ = 60 * η⁻¹ ^ 3 * L ^ 3 * (s * (1 - s)) := by ring
  have hnorm : |∫ s in (0 : ℝ)..1, (1 - s) * (g'' s - g'' 0)| ≤
      ∫ s in (0 : ℝ)..1, 60 * η⁻¹ ^ 3 * L ^ 3 * (s * (1 - s)) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun s hs ↦ ?_
    · exact (by fun_prop :
        Continuous fun s : ℝ ↦ ‖(1 - s) * (g'' s - g'' 0)‖).intervalIntegrable 0 1
    · exact (by fun_prop :
        Continuous fun s : ℝ ↦ 60 * η⁻¹ ^ 3 * L ^ 3 * (s * (1 - s))).intervalIntegrable 0 1
    · simpa [Real.norm_eq_abs] using hbound s hs
  refine hnorm.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_s_mul_one_sub_s]; ring

end QuinticProduct

end ProbabilityTheory
