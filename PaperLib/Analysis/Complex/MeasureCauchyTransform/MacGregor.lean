module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# MacGregor's Univalence Theorem

This module proves MacGregor's sharp radius of univalence theorem for holomorphic functions on
`Metric.ball (0 : ℂ) 1` (and rescaled discs `Metric.ball (0 : ℂ) r`, `0 < r`) satisfying
`f 0 = 0`, `0 < (deriv f 0).re`, and `0 ≤ (f z / z).re`. Every normalized analytic function
`f ∈ 𝒜` with `0 ≤ (dslope f 0 z).re` on `Metric.ball (0 : ℂ) 1` satisfies `0 < (deriv f z).re`
throughout `Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)` and is therefore injective on
`Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)` by the Noshiro–Warschawski criterion. The radius
`Real.sqrt 2 - 1` is sharp, as witnessed by `z ↦ z * ((1 + z) / (1 - z))`.

## Main declarations

- `Complex.IsNormalizedAnalytic.isNormalizedCaratheodory_dslope_iff`,
  `Complex.IsNormalizedAnalytic.isNormalizedCaratheodory_dslope_of_re_nonneg`,
  `Complex.IsNormalizedAnalytic.re_div_pos_of_re_div_nonneg`: bridge between `IsNormalizedAnalytic`
  functions with `0 ≤ (f z / z).re` and the normalized Carathéodory class on `dslope f 0`.
- `Complex.IsNormalizedAnalytic.re_dslope_mul_le_re_deriv_of_re_dslope_nonneg`: quantitative
  derivative lower bound `(dslope f 0 z).re * ((1 - 2 * ‖z‖ - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ≤
  (deriv f z).re` on `Metric.ball (0 : ℂ) 1`.
- `Complex.IsNormalizedAnalytic.re_deriv_pos_on_ball_sqrt_two_sub_one_of_re_dslope_nonneg`,
  `Complex.IsNormalizedAnalytic.re_deriv_pos_on_ball_sqrt_two_sub_one_of_re_div_nonneg`,
  `Complex.IsNormalizedAnalytic.injOn_ball_sqrt_two_sub_one_of_re_dslope_nonneg`,
  `Complex.IsNormalizedAnalytic.injOn_ball_sqrt_two_sub_one_of_re_div_nonneg`: MacGregor's
  derivative positivity and univalence theorems on `Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)`.
- `Complex.re_deriv_pos_on_ball_sqrt_two_sub_one_mul_of_re_div_nonneg`,
  `Complex.injOn_ball_sqrt_two_sub_one_mul_of_re_div_nonneg`: rescaled MacGregor theorems on
  `Metric.ball (0 : ℂ) ((Real.sqrt 2 - 1) * r)` for arbitrary `0 < r`.
- `Complex.isNormalizedAnalytic_div_one_sub`, `Complex.re_div_one_sub_div_pos`,
  `Complex.injOn_div_one_sub_ball_sqrt_two_sub_one`: positive witness `z ↦ z / (1 - z)`.
- `Complex.isNormalizedAnalytic_mul_cayleyCaratheodory`,
  `Complex.re_dslope_mul_cayleyCaratheodory_pos`,
  `Complex.not_injOn_mul_cayleyCaratheodory_ball_of_sqrt_two_sub_one_lt`,
  `Complex.exists_isNormalizedAnalytic_re_dslope_pos_not_injOn_ball`: sharpness witness
  `z ↦ z * ((1 + z) / (1 - z))` showing failure of injectivity on `Metric.ball (0 : ℂ) r` for
  every `r > Real.sqrt 2 - 1`.
-/

public section

open Metric Set Topology

namespace Complex

/-! ### Carathéodory derivative lower bound and MacGregor's theorem on the unit disc -/

section UnitDisc

private lemma sqrt_two_sub_one_pos : (0 : ℝ) < Real.sqrt 2 - 1 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

private lemma sqrt_two_sub_one_lt_one : Real.sqrt 2 - 1 < 1 := by
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma one_sub_two_mul_sub_sq_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x < Real.sqrt 2 - 1) :
    0 < 1 - 2 * x - x ^ 2 := by
  have h1 : x + 1 < Real.sqrt 2 := by linarith
  have hsq : (x + 1) ^ 2 < 2 := by
    calc (x + 1) ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith
      _ = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma re_dslope_mul_le_re_deriv_of_isCaratheodoryOnDisc {f : ℂ → ℂ} (hf0 : f 0 = 0)
    (hp : IsCaratheodoryOnDisc (dslope f 0)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (dslope f 0 z).re * ((1 - 2 * ‖z‖ - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ≤ (deriv f z).re := by
  have hp_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp hp).1
  have hf_eq : f = fun w ↦ w * dslope f 0 w := funext fun w ↦ by
    have h := sub_smul_dslope f 0 w
    rw [sub_zero, smul_eq_mul, hf0, sub_zero] at h
    exact h.symm
  have hpz : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
    (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hfz : HasDerivAt f (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
    ((hasDerivAt_id' z).fun_mul hpz).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hf_eq)
  have hderiv : deriv f z = dslope f 0 z + z * deriv (dslope f 0) z := by
    simpa [one_mul] using hfz.deriv
  have hre_deriv : (deriv f z).re = (dslope f 0 z).re + (z * deriv (dslope f 0) z).re := by
    rw [hderiv, add_re]
  have hneg_re : -(‖z‖ * ‖deriv (dslope f 0) z‖) ≤ (z * deriv (dslope f 0) z).re := by
    have h1 : (-(z * deriv (dslope f 0) z)).re ≤ ‖-(z * deriv (dslope f 0) z)‖ := re_le_norm _
    rw [neg_re, norm_neg, norm_mul] at h1
    linarith
  have hcar := hp.norm_deriv_le_two_mul_re_div_one_sub_norm_sq hz
  have hmul : ‖z‖ * ‖deriv (dslope f 0) z‖ ≤
      ‖z‖ * (2 * (dslope f 0 z).re / (1 - ‖z‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hcar (norm_nonneg z)
  have h1z2_ne : 1 - ‖z‖ ^ 2 ≠ 0 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have halg : (dslope f 0 z).re - ‖z‖ * (2 * (dslope f 0 z).re / (1 - ‖z‖ ^ 2)) =
      (dslope f 0 z).re * ((1 - 2 * ‖z‖ - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2)) := by
    field_simp [h1z2_ne]
    ring
  linarith

private lemma re_deriv_pos_on_ball_sqrt_two_sub_one_of_isCaratheodoryOnDisc {f : ℂ → ℂ}
    (hf0 : f 0 = 0) (hd0 : 0 < (deriv f 0).re) (hp : IsCaratheodoryOnDisc (dslope f 0)) :
    ∀ z ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1), 0 < (deriv f z).re := by
  intro z hz
  have hz_lt : ‖z‖ < Real.sqrt 2 - 1 := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hz_lt.trans sqrt_two_sub_one_lt_one)
  have hre_pos : 0 < (dslope f 0 z).re := by
    rcases hp.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
    · exact hpos z hz1
    · have h0 := congrArg re (hb 0 (mem_ball_self one_pos))
      rw [dslope_same] at h0
      simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self] at h0
      linarith
  have hnum_pos : 0 < 1 - 2 * ‖z‖ - ‖z‖ ^ 2 :=
    one_sub_two_mul_sub_sq_pos (norm_nonneg z) hz_lt
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz1
    nlinarith [norm_nonneg z]
  exact lt_of_lt_of_le (mul_pos hre_pos (div_pos hnum_pos hden_pos))
    (re_dslope_mul_le_re_deriv_of_isCaratheodoryOnDisc hf0 hp hz1)

private lemma injOn_ball_of_re_deriv_pos {f : ℂ → ℂ} {R : ℝ}
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) R, 0 < (deriv f z).re) :
    Set.InjOn f (Metric.ball 0 R) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  by_contra hne
  have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) R) hderiv hz₁ hz₂ hne
  rw [hEq, sub_self, zero_div, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `IsNormalizedAnalytic f`, the difference quotient `dslope f 0` belongs to the normalized
Carathéodory class if and only if `0 ≤ (f z / z).re` for all nonzero `z ∈ Metric.ball (0 : ℂ) 1`.
-/
theorem IsNormalizedAnalytic.isNormalizedCaratheodory_dslope_iff {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    IsNormalizedCaratheodory (dslope f 0) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 ≤ (f z / z).re := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨fun ⟨⟨_, hre⟩, _⟩ z hz hz0 ↦ ?_, fun hre ↦ ⟨⟨hf.differentiableOn_dslope, fun z hz ↦ ?_⟩,
    hf.dslope_zero⟩⟩
  · rw [← hf.dslope_eq_div hz0]
    exact hre z hz
  · by_cases hz0 : z = 0
    · subst hz0
      rw [hf.dslope_zero, one_re]
      exact zero_le_one
    · rw [hf.dslope_eq_div hz0]
      exact hre z hz hz0

/-- If `IsNormalizedAnalytic f` and `0 ≤ (dslope f 0 z).re` throughout `Metric.ball (0 : ℂ) 1`,
then `dslope f 0` belongs to the normalized Carathéodory class. -/
theorem IsNormalizedAnalytic.isNormalizedCaratheodory_dslope_of_re_nonneg {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (dslope f 0 z).re) :
    IsNormalizedCaratheodory (dslope f 0) :=
  hf.isNormalizedCaratheodory_dslope_iff.mpr fun z hz hz0 ↦ by
    rw [← hf.dslope_eq_div hz0]
    exact hre z hz

/-- Strict positivity of `Re (f z / z)`: if `IsNormalizedAnalytic f` and `0 ≤ (f z / z).re` for
all nonzero `z ∈ Metric.ball (0 : ℂ) 1`, then `0 < (f z / z).re` for all nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedAnalytic.re_div_pos_of_re_div_nonneg {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 ≤ (f z / z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    0 < (f z / z).re := by
  rw [← hf.dslope_eq_div hz0]
  exact (hf.isNormalizedCaratheodory_dslope_iff.mpr hre).re_pos hz

/-- Quantitative derivative lower bound underlying MacGregor's theorem: for `IsNormalizedAnalytic f`
with `0 ≤ (dslope f 0 z).re` on `Metric.ball (0 : ℂ) 1`, every `z ∈ Metric.ball (0 : ℂ) 1`
satisfies `(dslope f 0 z).re * ((1 - 2 * ‖z‖ - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ≤ (deriv f z).re`. -/
theorem IsNormalizedAnalytic.re_dslope_mul_le_re_deriv_of_re_dslope_nonneg {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (dslope f 0 z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (dslope f 0 z).re * ((1 - 2 * ‖z‖ - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ≤ (deriv f z).re :=
  re_dslope_mul_le_re_deriv_of_isCaratheodoryOnDisc hf.map_zero
    (isNormalizedCaratheodory_iff.mp (hf.isNormalizedCaratheodory_dslope_of_re_nonneg hre)).1 hz

/-- **MacGregor's derivative positivity theorem (`dslope` form).** If `IsNormalizedAnalytic f` and
`0 ≤ (dslope f 0 z).re` on `Metric.ball (0 : ℂ) 1`, then `0 < (deriv f z).re` for every
`z ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)`. -/
theorem IsNormalizedAnalytic.re_deriv_pos_on_ball_sqrt_two_sub_one_of_re_dslope_nonneg
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (dslope f 0 z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1), 0 < (deriv f z).re :=
  re_deriv_pos_on_ball_sqrt_two_sub_one_of_isCaratheodoryOnDisc hf.map_zero
    (by rw [hf.deriv_zero, one_re]; exact zero_lt_one)
    (isNormalizedCaratheodory_iff.mp (hf.isNormalizedCaratheodory_dslope_of_re_nonneg hre)).1

/-- **MacGregor's derivative positivity theorem (`f z / z` form).** If `IsNormalizedAnalytic f` and
`0 ≤ (f z / z).re` for all nonzero `z ∈ Metric.ball (0 : ℂ) 1`, then `0 < (deriv f z).re` for
every `z ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)`. -/
theorem IsNormalizedAnalytic.re_deriv_pos_on_ball_sqrt_two_sub_one_of_re_div_nonneg
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 ≤ (f z / z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1), 0 < (deriv f z).re :=
  re_deriv_pos_on_ball_sqrt_two_sub_one_of_isCaratheodoryOnDisc hf.map_zero
    (by rw [hf.deriv_zero, one_re]; exact zero_lt_one)
    (isNormalizedCaratheodory_iff.mp (hf.isNormalizedCaratheodory_dslope_iff.mpr hre)).1

/-- **MacGregor's univalence theorem (`dslope` form).** If `IsNormalizedAnalytic f` and
`0 ≤ (dslope f 0 z).re` on `Metric.ball (0 : ℂ) 1`, then `f` is injective on
`Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)`. -/
theorem IsNormalizedAnalytic.injOn_ball_sqrt_two_sub_one_of_re_dslope_nonneg
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (dslope f 0 z).re) :
    Set.InjOn f (Metric.ball 0 (Real.sqrt 2 - 1)) :=
  injOn_ball_of_re_deriv_pos (hf.re_deriv_pos_on_ball_sqrt_two_sub_one_of_re_dslope_nonneg hre)

/-- **MacGregor's univalence theorem (`f z / z` form).** If `IsNormalizedAnalytic f` and
`0 ≤ (f z / z).re` for all nonzero `z ∈ Metric.ball (0 : ℂ) 1`, then `f` is injective on
`Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)`. -/
theorem IsNormalizedAnalytic.injOn_ball_sqrt_two_sub_one_of_re_div_nonneg
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 ≤ (f z / z).re) :
    Set.InjOn f (Metric.ball 0 (Real.sqrt 2 - 1)) :=
  injOn_ball_of_re_deriv_pos (hf.re_deriv_pos_on_ball_sqrt_two_sub_one_of_re_div_nonneg hre)

end UnitDisc

/-! ### Rescaled MacGregor theorem on `Metric.ball (0 : ℂ) r` -/

section Rescaled

/-- **Rescaled MacGregor derivative positivity theorem.** If `0 < r`, `f` is complex
differentiable on `Metric.ball (0 : ℂ) r` with `f 0 = 0`, `0 < (deriv f 0).re`, and
`0 ≤ (f z / z).re` for all nonzero `z ∈ Metric.ball (0 : ℂ) r`, then `0 < (deriv f z).re` for
every `z ∈ Metric.ball (0 : ℂ) ((Real.sqrt 2 - 1) * r)`. -/
theorem re_deriv_pos_on_ball_sqrt_two_sub_one_mul_of_re_div_nonneg {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hf0 : f 0 = 0)
    (hd0 : 0 < (deriv f 0).re)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → 0 ≤ (f z / z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) ((Real.sqrt 2 - 1) * r), 0 < (deriv f z).re := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  let g : ℂ → ℂ := fun w ↦ f ((r : ℂ) * w) / (r : ℂ)
  have hmaps : Set.MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (Metric.ball 0 1) (Metric.ball 0 r) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hf.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hmaps).div_const (r : ℂ)
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv g w = deriv f ((r : ℂ) * w) := by
    intro w hw
    have hfd : HasDerivAt f (deriv f ((r : ℂ) * w)) ((r : ℂ) * w) :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hmaps hw))).hasDerivAt
    have hlin : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * u) (r : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (r : ℂ)
    have hgd : HasDerivAt g (deriv f ((r : ℂ) * w) * (r : ℂ) / (r : ℂ)) w :=
      (hfd.comp w hlin).div_const (r : ℂ)
    rw [hgd.deriv, mul_div_cancel_right₀ _ hrC]
  have hgd0 : 0 < (deriv g 0).re := by
    rw [hg_deriv 0 (mem_ball_self one_pos), mul_zero]
    exact hd0
  have hp : IsCaratheodoryOnDisc (dslope g 0) := by
    rw [isCaratheodoryOnDisc_iff]
    refine ⟨(_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg_diff, fun w hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same]
      exact hgd0.le
    · rw [dslope_of_ne _ hw0, slope_def_field, hg0, sub_zero, sub_zero]
      have hdiv : g w / w = f ((r : ℂ) * w) / ((r : ℂ) * w) := by
        simp only [g, div_div]
      rw [hdiv]
      exact hre ((r : ℂ) * w) (hmaps hw) (mul_ne_zero hrC hw0)
  have hpos_g := re_deriv_pos_on_ball_sqrt_two_sub_one_of_isCaratheodoryOnDisc hg0 hgd0 hp
  intro z hz
  have hw : z / (r : ℂ) ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1) := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]
    exact hz
  have hw1 : z / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hw).trans sqrt_two_sub_one_lt_one)
  have hrew : deriv g (z / (r : ℂ)) = deriv f z := by
    rw [hg_deriv _ hw1, mul_div_cancel₀ _ hrC]
  rw [← hrew]
  exact hpos_g (z / (r : ℂ)) hw

/-- **Rescaled MacGregor univalence theorem.** If `0 < r`, `f` is complex differentiable on
`Metric.ball (0 : ℂ) r` with `f 0 = 0`, `0 < (deriv f 0).re`, and `0 ≤ (f z / z).re` for all
nonzero `z ∈ Metric.ball (0 : ℂ) r`, then `f` is injective on
`Metric.ball (0 : ℂ) ((Real.sqrt 2 - 1) * r)`. -/
theorem injOn_ball_sqrt_two_sub_one_mul_of_re_div_nonneg {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hf0 : f 0 = 0)
    (hd0 : 0 < (deriv f 0).re)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → 0 ≤ (f z / z).re) :
    Set.InjOn f (Metric.ball 0 ((Real.sqrt 2 - 1) * r)) :=
  injOn_ball_of_re_deriv_pos
    (re_deriv_pos_on_ball_sqrt_two_sub_one_mul_of_re_div_nonneg hr hf hf0 hd0 hre)

end Rescaled

/-! ### Positive witness and sharpness of the radius `Real.sqrt 2 - 1` -/

section Witnesses

/-- Positive witness: `z ↦ z / (1 - z)` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_div_one_sub :
    IsNormalizedAnalytic (fun z : ℂ ↦ z / (1 - z)) := by
  rw [isNormalizedAnalytic_iff]
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  refine ⟨differentiableOn_id.div ((differentiableOn_const 1).sub differentiableOn_id) hne,
    by simp, ?_⟩
  have hd : HasDerivAt (fun z : ℂ ↦ z / (1 - z))
      ((1 * (1 - (0 : ℂ)) - 0 * (-1)) / (1 - 0) ^ 2) 0 :=
    (hasDerivAt_id (0 : ℂ)).div ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by norm_num)
  simpa using hd.deriv

/-- Positive witness: `z ↦ z / (1 - z)` satisfies `0 < ((z / (1 - z)) / z).re` for every nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_div_one_sub_div_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    0 < ((z / (1 - z)) / z).re := by
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hrew : (z / (1 - z)) / z = (1 - z)⁻¹ := by
    field_simp [hz0, h1z]
  rw [hrew, inv_re]
  have hre_pos : 0 < (1 - z).re := by
    have hle : z.re ≤ ‖z‖ := re_le_norm z
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [sub_re, one_re]
    linarith
  exact div_pos hre_pos (normSq_pos.mpr h1z)

/-- Positive witness: `z ↦ z / (1 - z)` is injective on `Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)`
by MacGregor's univalence theorem. -/
theorem injOn_div_one_sub_ball_sqrt_two_sub_one :
    Set.InjOn (fun z : ℂ ↦ z / (1 - z)) (Metric.ball 0 (Real.sqrt 2 - 1)) :=
  isNormalizedAnalytic_div_one_sub.injOn_ball_sqrt_two_sub_one_of_re_div_nonneg
    fun _ hz hz0 ↦ (re_div_one_sub_div_pos hz hz0).le

/-- Extremal witness: `z ↦ z * ((1 + z) / (1 - z))` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_mul_cayleyCaratheodory :
    IsNormalizedAnalytic (fun z : ℂ ↦ z * ((1 + z) / (1 - z))) := by
  rw [isNormalizedAnalytic_iff]
  have hcar : DifferentiableOn ℂ cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp isCaratheodoryOnDisc_cayleyCaratheodoryKernel).1
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z * ((1 + z) / (1 - z))) (Metric.ball 0 1) :=
    (differentiableOn_id.mul hcar).congr fun z _ ↦ by simp [cayleyCaratheodoryKernel_apply]
  refine ⟨hdiff, by simp, ?_⟩
  have hcar0 : HasDerivAt cayleyCaratheodoryKernel (deriv cayleyCaratheodoryKernel 0) 0 :=
    (hcar.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hd : HasDerivAt (fun z : ℂ ↦ z * cayleyCaratheodoryKernel z)
      (1 * cayleyCaratheodoryKernel 0 + 0 * deriv cayleyCaratheodoryKernel 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).fun_mul hcar0
  have hfun : (fun z : ℂ ↦ z * ((1 + z) / (1 - z))) = fun z ↦ z * cayleyCaratheodoryKernel z :=
    funext fun z ↦ by rw [cayleyCaratheodoryKernel_apply]
  rw [hfun, hd.deriv, cayleyCaratheodoryKernel_zero]
  ring

/-- Extremal witness: `z ↦ z * ((1 + z) / (1 - z))` satisfies `0 < (dslope f 0 z).re` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem re_dslope_mul_cayleyCaratheodory_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (dslope (fun w : ℂ ↦ w * ((1 + w) / (1 - w))) 0 z).re := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [isNormalizedAnalytic_mul_cayleyCaratheodory.dslope_zero, one_re]
    exact zero_lt_one
  · rw [isNormalizedAnalytic_mul_cayleyCaratheodory.dslope_eq_div hz0,
      mul_div_cancel_left₀ _ hz0, ← cayleyCaratheodoryKernel_apply]
    exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

/-- **Sharpness of MacGregor's radius `Real.sqrt 2 - 1`.** For every `r > Real.sqrt 2 - 1`, the
extremal function `z ↦ z * ((1 + z) / (1 - z))` fails to be injective on `Metric.ball (0 : ℂ) r`.
-/
theorem not_injOn_mul_cayleyCaratheodory_ball_of_sqrt_two_sub_one_lt {r : ℝ}
    (hr : Real.sqrt 2 - 1 < r) :
    ¬ Set.InjOn (fun z : ℂ ↦ z * ((1 + z) / (1 - z))) (Metric.ball 0 r) := by
  intro hinj
  have hsqrt2_lt_two : Real.sqrt 2 < 2 := by
    have := sqrt_two_sub_one_lt_one
    linarith
  have hone_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    have := sqrt_two_sub_one_pos
    linarith
  set m : ℝ := min (r + 1) 2
  have hsqrt2_lt_m : Real.sqrt 2 < m := lt_min (by linarith) hsqrt2_lt_two
  set u : ℝ := (Real.sqrt 2 + m) / 2 with hu_def
  have hsqrt2_lt_u : Real.sqrt 2 < u := by linarith [hu_def]
  have hu_lt_m : u < m := by linarith [hu_def]
  have hu_lt_r1 : u < r + 1 := hu_lt_m.trans_le (min_le_left _ _)
  have hu_lt_two : u < 2 := hu_lt_m.trans_le (min_le_right _ _)
  have hu_pos : 0 < u := by linarith
  have htwo_div_u_gt_one : 1 < 2 / u := (one_lt_div hu_pos).mpr hu_lt_two
  have htwo_div_u_lt_sqrt2 : 2 / u < Real.sqrt 2 := by
    rw [div_lt_iff₀ hu_pos]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  let z₁ : ℂ := ((1 - u : ℝ) : ℂ)
  let z₂ : ℂ := ((1 - 2 / u : ℝ) : ℂ)
  have hz₁ : z₁ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    simp only [z₁, norm_real, Real.norm_eq_abs, abs_of_neg (show 1 - u < 0 by linarith)]
    linarith
  have hz₂ : z₂ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    simp only [z₂, norm_real, Real.norm_eq_abs, abs_of_neg (show 1 - 2 / u < 0 by linarith)]
    linarith
  have hval : z₁ * ((1 + z₁) / (1 - z₁)) = z₂ * ((1 + z₂) / (1 - z₂)) := by
    have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu_pos.ne'
    have h1 : 1 - z₁ = (u : ℂ) := by simp only [z₁]; push_cast; ring
    have h2 : 1 - z₂ = (2 : ℂ) / (u : ℂ) := by simp only [z₂]; push_cast; ring
    have h1_ne : 1 - z₁ ≠ 0 := by rw [h1]; exact huC
    have h2_ne : 1 - z₂ ≠ 0 := by rw [h2]; exact div_ne_zero (by norm_num) huC
    simp only [z₁, z₂]
    push_cast
    field_simp [huC, h1_ne, h2_ne]
    ring
  have hEq := hinj hz₁ hz₂ hval
  have hreal : 1 - u = 1 - 2 / u := by
    have := congrArg re hEq
    simpa [z₁, z₂] using this
  have hu_sq : u ^ 2 = 2 := by
    have hu_eq : u = 2 / u := by linarith
    have hmul : u * u = 2 := (eq_div_iff hu_pos.ne').mp hu_eq
    nlinarith
  have hsq_gt : 2 < u ^ 2 := by
    calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < u ^ 2 := by nlinarith
  linarith

/-- Sharpness summary for MacGregor's univalence theorem: there exists a normalized analytic
function on `Metric.ball (0 : ℂ) 1` with `0 < (dslope f 0 z).re` throughout `Metric.ball (0 : ℂ) 1`
that is not injective on `Metric.ball (0 : ℂ) r` for any `r > Real.sqrt 2 - 1`. -/
theorem exists_isNormalizedAnalytic_re_dslope_pos_not_injOn_ball :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z).re) ∧
      ∀ r : ℝ, Real.sqrt 2 - 1 < r → ¬ Set.InjOn f (Metric.ball 0 r) :=
  ⟨fun z ↦ z * ((1 + z) / (1 - z)), isNormalizedAnalytic_mul_cayleyCaratheodory,
    fun _ hz ↦ re_dslope_mul_cayleyCaratheodory_pos hz,
    fun _ hr ↦ not_injOn_mul_cayleyCaratheodory_ball_of_sqrt_two_sub_one_lt hr⟩

end Witnesses

end Complex
