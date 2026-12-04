/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# One-Dimensional Parabolic Strong Maximum Principle on a Rectangle

Positivity propagation and vanishing rigidity for nonnegative classical supersolutions of
uniformly parabolic one-dimensional equations in non-divergence form

`a(t, x) ∂ₓ² w + b(t, x) ∂ₓ w + c(t, x) w ≤ ∂ₜ w`

on `(t₀, t₁] × (a, b)`. Starting from a strict positivity point `(s₀, x₀) ∈ (t₀, t₁) × (a, b)`
and an arbitrary target `(s₁, x₁) ∈ (s₀, t₁] × (a, b)`, the slanted-line change of coordinates
`z(s, y) = w(s₀ + s, x₀ + m s + y)` transports the origin along the segment from `(s₀, x₀)` to
`(s₁, x₁)` at speed `m = (x₁ - x₀) / (s₁ - s₀)`, shifting the drift coefficient to `b + m`.
On a small spatial cylinder `[0, T'] × [-ρ, ρ]` (`T' < s₁ - s₀`), an explicit Gaussian barrier
`h(s, y) = (w(s₀, x₀) / 2) exp(-M s) (exp(-K̄ y²) - exp(-K̄ ρ²))` is compared against `z` via
`TauCeti.PDE.le_exp_mul_mul_add_mul_of_le_parabolicBoundary`,
and continuity at `(s₁, x₁)` passes the strict lower bound to `T' ↑ s₁ - s₀`.

## Main declarations

* `PDE.hasDerivAt_slantedLine`: slanted-line chain rule for functions with continuous
  partial derivatives on an open rectangle `Ioo t₀ t₁ ×ˢ Ioo a b`.
* `PDE.strict_pos_of_nonneg_supersol_Ioc`: forward strict positivity propagation on
  `Ioc t₀ t₁ ×ˢ Ioo a b`.
* `PDE.eq_zero_of_nonneg_supersol_Ioc`: contrapositive backward vanishing on
  `Ioo t₀ s₁ ×ˢ Ioo a b` from a zero in `Ioc t₀ t₁ ×ˢ Ioo a b`.
* `PDE.eq_zero_of_nonneg_supersol_Ioo`: open-in-time backward vanishing corollary on
  `Ioo t₀ t₁ ×ˢ Ioo a b`.
* `PDE.witness_strict_pos_1d`: non-vacuity witness `exp t * (2 + cos x)` for
  `strict_pos_of_nonneg_supersol_Ioc`.
* `PDE.counterexample_degenerate_ellipticity_1d`: sharpness counterexample
  `(max 0 (1 - x²))³` showing that uniform ellipticity `a_min > 0` cannot be dropped.
-/

public section

noncomputable section

namespace PDE

open Filter Metric Set TauCeti.PDE Topology

/-! ### Slanted-line differentiation helper -/

/-- Differentiability along a slanted space-time line `r ↦ (s₀ + r, x₀ + m * r + y)` inside an
open rectangle `Ioo t₀ t₁ ×ˢ Ioo a b` for a function `w : ℝ → ℝ → ℝ` with continuous partial
derivatives `wt` (in time) and `wx` (in space). -/
theorem hasDerivAt_slantedLine {t₀ t₁ a b s₀ x₀ m y s : ℝ} {w wt wx : ℝ → ℝ → ℝ}
    (hwt : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, HasDerivAt (fun r ↦ w r x) (wt t x) t)
    (hwx : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, HasDerivAt (w t) (wx t x) x)
    (hwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ wt p.1 p.2) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (hwx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ wx p.1 p.2) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (hs : s₀ + s ∈ Ioo t₀ t₁) (hx : x₀ + m * s + y ∈ Ioo a b) :
    HasDerivAt (fun r ↦ w (s₀ + r) (x₀ + m * r + y))
      (wt (s₀ + s) (x₀ + m * s + y) + m * wx (s₀ + s) (x₀ + m * s + y)) s := by
  set t := s₀ + s
  set x := x₀ + m * s + y
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hopen : IsOpen (Ioo t₀ t₁ ×ˢ Ioo a b) := isOpen_Ioo.prod isOpen_Ioo
  have hwt_at : ContinuousAt (fun p : ℝ × ℝ ↦ wt p.1 p.2) (t, x) :=
    hwt_cont.continuousAt (hopen.mem_nhds ⟨hs, hx⟩)
  have hwx_at : ContinuousAt (fun p : ℝ × ℝ ↦ wx p.1 p.2) (t, x) :=
    hwx_cont.continuousAt (hopen.mem_nhds ⟨hs, hx⟩)
  obtain ⟨δ₁, hδ₁, hwt_ball⟩ := Metric.continuousAt_iff.mp hwt_at (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hwx_ball⟩ :=
    Metric.continuousAt_iff.mp hwx_at (ε / (2 * (|m| + 1))) (by positivity)
  have hrt : 0 < min (t - t₀) (t₁ - t) := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
  have hrx : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  set r₀ := min (min (t - t₀) (t₁ - t)) (min (x - a) (b - x))
  have hr₀ : 0 < r₀ := lt_min hrt hrx
  set M_m := |m| + 1
  have hM_m : 0 < M_m := by positivity
  set δ := min (min r₀ δ₁) (min (r₀ / M_m) (min (δ₁ / M_m) (δ₂ / M_m)))
  refine ⟨δ, lt_min (lt_min hr₀ hδ₁) (lt_min (div_pos hr₀ hM_m)
    (lt_min (div_pos hδ₁ hM_m) (div_pos hδ₂ hM_m))), fun r hr_ne hr_dist ↦ ?_⟩
  set h := r - s
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hr_ne
  have hh_abs : |h| < δ := by simpa [h, Real.dist_eq] using hr_dist
  have hh_r₀ : |h| < r₀ := hh_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_δ₁ : |h| < δ₁ := hh_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hmh_bound : |m * h| < r₀ := by
    rw [abs_mul]
    calc |m| * |h| ≤ M_m * |h| :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < M_m * (r₀ / M_m) := by
          gcongr
          exact hh_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      _ = r₀ := mul_div_cancel₀ r₀ hM_m.ne'
  have hmh_δ₁ : |m * h| < δ₁ := by
    rw [abs_mul]
    calc |m| * |h| ≤ M_m * |h| :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < M_m * (δ₁ / M_m) := by
          gcongr
          exact hh_abs.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      _ = δ₁ := mul_div_cancel₀ δ₁ hM_m.ne'
  have hmh_δ₂ : |m * h| < δ₂ := by
    rw [abs_mul]
    calc |m| * |h| ≤ M_m * |h| :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < M_m * (δ₂ / M_m) := by
          gcongr
          exact hh_abs.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      _ = δ₂ := mul_div_cancel₀ δ₂ hM_m.ne'
  have hr₀_t : t₀ ≤ t - r₀ ∧ t + r₀ ≤ t₁ := by
    have h1 : r₀ ≤ t - t₀ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : r₀ ≤ t₁ - t := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hr₀_x : a ≤ x - r₀ ∧ x + r₀ ≤ b := by
    have h1 : r₀ ≤ x - a := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r₀ ≤ b - x := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hx_mh : x + m * h ∈ Ioo a b := by
    have := abs_lt.mp hmh_bound
    exact ⟨by linarith [hr₀_x.1], by linarith [hr₀_x.2]⟩
  have hIcc_t : ∀ u ∈ uIcc t (t + h), u ∈ Ioo t₀ t₁ := fun u hu ↦ by
    have hu1 : |u - t| ≤ |h| := by
      rcases le_total t (t + h) with hle | hle
      · rw [uIcc_of_le hle] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (by linarith)]
        linarith [hu.2]
      · rw [uIcc_of_ge hle] at hu
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (by linarith)]
        linarith [hu.1]
    have := abs_lt.mp (hu1.trans_lt hh_r₀)
    exact ⟨by linarith [hr₀_t.1], by linarith [hr₀_t.2]⟩
  have hIcc_x : ∀ v ∈ uIcc x (x + m * h), v ∈ Ioo a b := fun v hv ↦ by
    have hv1 : |v - x| ≤ |m * h| := by
      rcases le_total x (x + m * h) with hle | hle
      · rw [uIcc_of_le hle] at hv
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1), abs_of_nonneg (by linarith)]
        linarith [hv.2]
      · rw [uIcc_of_ge hle] at hv
        rw [abs_of_nonpos (sub_nonpos.mpr hv.2), abs_of_nonpos (by linarith)]
        linarith [hv.1]
    have := abs_lt.mp (hv1.trans_lt hmh_bound)
    exact ⟨by linarith [hr₀_x.1], by linarith [hr₀_x.2]⟩
  -- MVT in the `t` variable at spatial coordinate `x + m * h`.
  have hmvt_t : ∃ c₁ ∈ Ioo (min t (t + h)) (max t (t + h)),
      w (t + h) (x + m * h) - w t (x + m * h) = wt c₁ (x + m * h) * h := by
    have hlt : min t (t + h) < max t (t + h) := by
      rcases lt_or_gt_of_ne hh_ne with hneg | hpos
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    have hd_t : ∀ u ∈ Icc (min t (t + h)) (max t (t + h)),
        HasDerivAt (fun q ↦ w q (x + m * h)) (wt u (x + m * h)) u := fun u hu ↦
      hwt u (hIcc_t u (by simpa [uIcc] using hu)) (x + m * h) hx_mh
    obtain ⟨c₁, hc₁, hslope⟩ := exists_hasDerivAt_eq_slope (fun q ↦ w q (x + m * h))
      (fun u ↦ wt u (x + m * h)) hlt
      (fun u hu ↦ (hd_t u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ hd_t u (Ioo_subset_Icc_self hu))
    refine ⟨c₁, hc₁, ?_⟩
    rcases lt_or_gt_of_ne hh_ne with hneg | hpos
    · have hmin : min t (t + h) = t + h := min_eq_right (by linarith)
      have hmax : max t (t + h) = t := max_eq_left (by linarith)
      rw [hmin, hmax] at hslope
      have h1 : wt c₁ (x + m * h) = (w (t + h) (x + m * h) - w t (x + m * h)) / h := by
        rw [hslope]
        field_simp [hh_ne]
        ring
      rw [h1, div_mul_cancel₀ _ hh_ne]
    · have hmin : min t (t + h) = t := min_eq_left (by linarith)
      have hmax : max t (t + h) = t + h := max_eq_right (by linarith)
      rw [hmin, hmax] at hslope
      have hsub : t + h - t = h := by ring
      rw [hsub] at hslope
      rw [hslope, div_mul_cancel₀ _ hh_ne]
  obtain ⟨c₁, hc₁, hdiff_t⟩ := hmvt_t
  have hc₁_dist : |c₁ - t| < δ₁ := by
    have hlt1 : min t (t + h) < c₁ ∧ c₁ < max t (t + h) := hc₁
    have h1 : |c₁ - t| < |h| := by
      rcases lt_or_gt_of_ne hh_ne with hneg | hpos
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hlt1
        rw [abs_of_neg (sub_neg.mpr hlt1.2), abs_of_neg hneg]
        linarith [hlt1.1]
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hlt1
        rw [abs_of_pos (sub_pos.mpr hlt1.1), abs_of_pos hpos]
        linarith [hlt1.2]
    exact h1.trans hh_δ₁
  have hwt_err : |wt c₁ (x + m * h) - wt t x| < ε / 2 := by
    have hdist : dist (c₁, x + m * h) (t, x) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hc₁_dist,
        by simpa [Real.dist_eq, add_sub_cancel_left] using hmh_δ₁⟩
    simpa [Real.dist_eq] using hwt_ball hdist
  -- MVT (or zero) in the `x` variable at time `t`.
  have hwx_err : |w t (x + m * h) - w t x - m * wx t x * h| ≤ (ε / 2) * |h| := by
    by_cases hm : m = 0
    · simp [hm, mul_nonneg (half_pos hε).le (abs_nonneg h)]
    · have hmh_ne : m * h ≠ 0 := mul_ne_zero hm hh_ne
      have hlt : min x (x + m * h) < max x (x + m * h) := by
        rcases lt_or_gt_of_ne hmh_ne with hneg | hpos
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      have hd_x : ∀ v ∈ Icc (min x (x + m * h)) (max x (x + m * h)),
          HasDerivAt (w t) (wx t v) v := fun v hv ↦
        hwx t hs v (hIcc_x v (by simpa [uIcc] using hv))
      obtain ⟨c₂, hc₂, hslope⟩ := exists_hasDerivAt_eq_slope (w t) (wx t) hlt
        (fun v hv ↦ (hd_x v hv).continuousAt.continuousWithinAt)
        (fun v hv ↦ hd_x v (Ioo_subset_Icc_self hv))
      have hdiff_x : w t (x + m * h) - w t x = wx t c₂ * (m * h) := by
        rcases lt_or_gt_of_ne hmh_ne with hneg | hpos
        · have hmin : min x (x + m * h) = x + m * h := min_eq_right (by linarith)
          have hmax : max x (x + m * h) = x := max_eq_left (by linarith)
          rw [hmin, hmax] at hslope
          have h1 : wx t c₂ = (w t (x + m * h) - w t x) / (m * h) := by
            rw [hslope]
            field_simp [hmh_ne]
            ring
          rw [h1, div_mul_cancel₀ _ hmh_ne]
        · have hmin : min x (x + m * h) = x := min_eq_left (by linarith)
          have hmax : max x (x + m * h) = x + m * h := max_eq_right (by linarith)
          rw [hmin, hmax] at hslope
          have hsub : x + m * h - x = m * h := by ring
          rw [hsub] at hslope
          rw [hslope, div_mul_cancel₀ _ hmh_ne]
      have hc₂_dist : |c₂ - x| < δ₂ := by
        have hlt2 : min x (x + m * h) < c₂ ∧ c₂ < max x (x + m * h) := hc₂
        have h2 : |c₂ - x| < |m * h| := by
          rcases lt_or_gt_of_ne hmh_ne with hneg | hpos
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hlt2
            rw [abs_of_neg (sub_neg.mpr hlt2.2), abs_of_neg hneg]
            linarith [hlt2.1]
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hlt2
            rw [abs_of_pos (sub_pos.mpr hlt2.1), abs_of_pos hpos]
            linarith [hlt2.2]
        exact h2.trans hmh_δ₂
      have hwx_diff : |wx t c₂ - wx t x| < ε / (2 * M_m) := by
        have hdist : dist (t, c₂) (t, x) < δ₂ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa using hδ₂, by simpa [Real.dist_eq] using hc₂_dist⟩
        simpa [Real.dist_eq] using hwx_ball hdist
      calc |w t (x + m * h) - w t x - m * wx t x * h|
          = |wx t c₂ - wx t x| * (|m| * |h|) := by
            rw [hdiff_x, show wx t c₂ * (m * h) - m * wx t x * h = (wx t c₂ - wx t x) * (m * h)
              by ring, abs_mul, abs_mul]
        _ ≤ |wx t c₂ - wx t x| * (M_m * |h|) := by
            gcongr
            exact le_add_of_nonneg_right zero_le_one
        _ ≤ (ε / (2 * M_m)) * (M_m * |h|) := by
            gcongr
        _ = (ε / 2) * |h| := by
            field_simp [hM_m.ne']
  have hslope_eq : slope (fun r ↦ w (s₀ + r) (x₀ + m * r + y)) s r =
      (w (t + h) (x + m * h) - w t x) / h := by
    rw [slope_def_field]
    have ht' : s₀ + r = t + h := by dsimp only [t, h]; ring
    have hx' : x₀ + m * r + y = x + m * h := by dsimp only [x, h]; ring
    rw [ht', hx']
  rw [Real.dist_eq, hslope_eq]
  have hnum : w (t + h) (x + m * h) - w t x - (wt t x + m * wx t x) * h =
      (wt c₁ (x + m * h) - wt t x) * h + (w t (x + m * h) - w t x - m * wx t x * h) := by
    linarith [hdiff_t]
  have hcomb : |w (t + h) (x + m * h) - w t x - (wt t x + m * wx t x) * h| < ε * |h| := by
    rw [hnum]
    calc |(wt c₁ (x + m * h) - wt t x) * h + (w t (x + m * h) - w t x - m * wx t x * h)|
        ≤ |(wt c₁ (x + m * h) - wt t x) * h| + |w t (x + m * h) - w t x - m * wx t x * h| :=
          abs_add_le _ _
      _ = |wt c₁ (x + m * h) - wt t x| * |h| + |w t (x + m * h) - w t x - m * wx t x * h| := by
          rw [abs_mul]
      _ < (ε / 2) * |h| + (ε / 2) * |h| :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hwt_err (abs_pos.mpr hh_ne)) hwx_err
      _ = ε * |h| := by ring
  rw [show (w (t + h) (x + m * h) - w t x) / h - (wt t x + m * wx t x) =
      (w (t + h) (x + m * h) - w t x - (wt t x + m * wx t x) * h) / h by field_simp [hh_ne],
    abs_div]
  exact (div_lt_iff₀ (abs_pos.mpr hh_ne)).mpr hcomb

/-! ### Strong maximum principle on a space-time rectangle -/

private abbrev coord1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ

private lemma coord1_apply (y : EuclideanSpace ℝ (Fin 1)) : coord1 y = y 0 := rfl

private lemma coord1_single (r : ℝ) : coord1 (EuclideanSpace.single 0 r) = r := by
  simp [coord1]

private lemma norm_sq_eq_coord1_sq (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ ^ 2 = (y 0) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

private lemma norm_eq_abs_coord1 (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [← Real.sqrt_sq (norm_nonneg y), norm_sq_eq_coord1_sq, Real.sqrt_sq_eq_abs]

private lemma barrier_pde_nonpos
    {a_min a_max B' C_max ρ K_bar M c₀ a_val b_val c_val s : ℝ}
    (ha_min : 0 < a_min) (hB' : 0 ≤ B') (hc₀ : 0 < c₀) (hρ : 0 < ρ)
    (hK_def : K_bar = (2 * a_max + 2 * B' * ρ + 1) / (a_min * ρ ^ 2))
    (hM_def : M = C_max + (2 * a_max + 2 * B' * ρ) * K_bar /
      (1 - Real.exp (-(3 / 4 * K_bar * ρ ^ 2))))
    (ha_bd : a_min ≤ a_val ∧ a_val ≤ a_max) (hb_bd : |b_val| ≤ B')
    (hc_bd : -C_max ≤ c_val)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) ρ) :
    let h : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun r z ↦
      c₀ * Real.exp (-M * r) * (Real.exp (-K_bar * ‖z‖ ^ 2) - Real.exp (-K_bar * ρ ^ 2))
    deriv (fun r ↦ h r y) s -
      (∑ i : Fin 1, ∑ j : Fin 1, Matrix.of (fun _ _ : Fin 1 ↦ a_val) i j *
          fderiv ℝ (fderiv ℝ (h s)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (h s) y (EuclideanSpace.single 0 b_val) + c_val * h s y) ≤ 0 := by
  intro h
  have ha_max : 0 < a_max := ha_min.trans_le (ha_bd.1.trans ha_bd.2)
  have hK_pos : 0 < K_bar := by
    rw [hK_def]
    positivity
  set θ : ℝ := 1 - Real.exp (-(3 / 4 * K_bar * ρ ^ 2))
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity : 0 < 3 / 4 * K_bar * ρ ^ 2))]
  have hM_ge_C : C_max ≤ M := by
    rw [hM_def]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) hθ_pos.le)
  set u := y 0
  have hy_norm : ‖y‖ < ρ := by simpa [mem_ball, dist_zero_right] using hy
  have hu_abs : |u| < ρ := by simpa [norm_eq_abs_coord1, u] using hy_norm
  have hu_sq : u ^ 2 < ρ ^ 2 := by
    rw [← sq_abs u]
    nlinarith [abs_nonneg u]
  set E₁ : ℝ := Real.exp (-K_bar * u ^ 2)
  set E₂ : ℝ := Real.exp (-K_bar * ρ ^ 2)
  set es : ℝ := c₀ * Real.exp (-M * s)
  have hE₁_pos : 0 < E₁ := Real.exp_pos _
  have hes_pos : 0 < es := mul_pos hc₀ (Real.exp_pos _)
  have hE_diff_nonneg : 0 ≤ E₁ - E₂ := by
    dsimp only [E₁, E₂]
    linarith [Real.exp_le_exp.mpr (by nlinarith : -K_bar * ρ ^ 2 ≤ -K_bar * u ^ 2)]
  -- Compute time derivative and spatial first/second derivatives of `h`.
  have hh_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
      h s z = (fun v : ℝ ↦ es * (Real.exp (-K_bar * v ^ 2) - E₂)) (coord1 z) := fun z ↦ by
    simp only [h, coord1_apply, norm_sq_eq_coord1_sq, es, E₂]
  have hφ_deriv : ∀ v : ℝ, HasDerivAt (fun t : ℝ ↦ es * (Real.exp (-K_bar * t ^ 2) - E₂))
      (es * (-2 * K_bar * v * Real.exp (-K_bar * v ^ 2))) v := fun v ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -K_bar * t ^ 2) (-2 * K_bar * v) v := by
      have hp := (hasDerivAt_pow 2 v).const_mul (-K_bar)
      exact hp.congr_deriv (by ring)
    exact ((h1.exp.sub_const E₂).const_mul es).congr_deriv (by ring)
  have hφ_deriv2 : ∀ v : ℝ, HasDerivAt
      (fun t : ℝ ↦ es * (-2 * K_bar * t * Real.exp (-K_bar * t ^ 2)))
      (es * ((4 * K_bar ^ 2 * v ^ 2 - 2 * K_bar) * Real.exp (-K_bar * v ^ 2))) v := fun v ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -K_bar * t ^ 2) (-2 * K_bar * v) v := by
      have hp := (hasDerivAt_pow 2 v).const_mul (-K_bar)
      exact hp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ -2 * K_bar * t) (-2 * K_bar) v := by
      simpa using (hasDerivAt_id v).const_mul (-2 * K_bar)
    exact ((h2.mul h1.exp).const_mul es).congr_deriv (by ring)
  have hd1 : deriv (fun v : ℝ ↦ es * (Real.exp (-K_bar * v ^ 2) - E₂)) u =
      es * (-2 * K_bar * u * E₁) := (hφ_deriv u).deriv
  have hd2 : deriv (deriv (fun v : ℝ ↦ es * (Real.exp (-K_bar * v ^ 2) - E₂))) u =
      es * ((4 * K_bar ^ 2 * u ^ 2 - 2 * K_bar) * E₁) := by
    have heq : deriv (fun t : ℝ ↦ es * (Real.exp (-K_bar * t ^ 2) - E₂)) =
        fun t : ℝ ↦ es * (-2 * K_bar * t * Real.exp (-K_bar * t ^ 2)) :=
      funext fun t ↦ (hφ_deriv t).deriv
    rw [heq]
    exact (hφ_deriv2 u).deriv
  have htime : deriv (fun r ↦ h r y) s = -M * (es * (E₁ - E₂)) := by
    have hconst : (fun r ↦ h r y) = fun r ↦ c₀ * Real.exp (-M * r) * (E₁ - E₂) :=
      funext fun r ↦ by simp [h, norm_sq_eq_coord1_sq, E₁, E₂, u]
    have hrexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-M * r)) (-M * Real.exp (-M * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-M)).exp
    have htot : HasDerivAt (fun r ↦ h r y) (-M * (es * (E₁ - E₂))) s := by
      rw [hconst]
      exact ((hrexp.const_mul c₀).mul_const (E₁ - E₂)).congr_deriv (by dsimp only [es]; ring)
    exact htot.deriv
  have hspatial1 : fderiv ℝ (h s) y (EuclideanSpace.single 0 b_val) =
      b_val * (es * (-2 * K_bar * u * E₁)) := by
    have hfun : h s = (fun v : ℝ ↦ es * (Real.exp (-K_bar * v ^ 2) - E₂)) ∘ coord1 :=
      funext hh_eq
    rw [hfun, coord1.comp_right_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      fderiv_eq_smul_deriv, smul_eq_mul]
    rw [coord1_single, coord1_apply, hd1]
  have hspatial2 : ∑ i : Fin 1, ∑ j : Fin 1, Matrix.of (fun _ _ : Fin 1 ↦ a_val) i j *
      fderiv ℝ (fderiv ℝ (h s)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      a_val * (es * ((4 * K_bar ^ 2 * u ^ 2 - 2 * K_bar) * E₁)) := by
    have hfun : h s = (fun v : ℝ ↦ es * (Real.exp (-K_bar * v ^ 2) - E₂)) ∘ coord1 :=
      funext hh_eq
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hfun, coord1.fderiv_fderiv_comp_right_apply]
    simp only [Matrix.of_apply, smul_eq_mul]
    rw [coord1_single, mul_one, one_mul, coord1_apply, hd2]
  have hval : h s y = es * (E₁ - E₂) := by
    simp [h, norm_sq_eq_coord1_sq, es, E₁, E₂, u]
  rw [htime, hspatial2, hspatial1, hval]
  set Q : ℝ := 4 * a_val * K_bar ^ 2 * u ^ 2 - 2 * a_val * K_bar - 2 * b_val * K_bar * u
  have hfactor : -M * (es * (E₁ - E₂)) -
      (a_val * (es * ((4 * K_bar ^ 2 * u ^ 2 - 2 * K_bar) * E₁)) +
        b_val * (es * (-2 * K_bar * u * E₁)) + c_val * (es * (E₁ - E₂))) =
      es * (-(M + c_val) * (E₁ - E₂) - E₁ * Q) := by
    dsimp only [Q]
    ring
  rw [hfactor]
  refine mul_nonpos_of_nonneg_of_nonpos hes_pos.le ?_
  have hMc_nonneg : 0 ≤ M + c_val := by linarith
  have hb_bound : -(2 * B' * K_bar * ρ) ≤ -2 * b_val * K_bar * u := by
    have habs : |2 * b_val * K_bar * u| ≤ 2 * B' * K_bar * ρ := by
      calc |2 * b_val * K_bar * u| = 2 * |b_val| * K_bar * |u| := by
            rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hK_pos]
        _ ≤ 2 * B' * K_bar * ρ := by
            gcongr
    linarith [(abs_le.mp habs).2]
  have ha_nonneg : 0 ≤ a_val := ha_min.le.trans ha_bd.1
  have ha_upper : -(2 * a_max * K_bar) ≤ -2 * a_val * K_bar := by
    have hmul : 2 * a_val * K_bar ≤ 2 * a_max * K_bar :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_bd.2 zero_le_two) hK_pos.le
    linarith
  by_cases hhalf : ρ / 2 ≤ ‖y‖
  · have hu_half : ρ / 2 ≤ |u| := by rwa [norm_eq_abs_coord1] at hhalf
    have hu_sq_ge : ρ ^ 2 / 4 ≤ u ^ 2 := by
      rw [← sq_abs u]
      nlinarith
    have hQ_pos : 0 ≤ Q := by
      have h1 : a_min * ρ ^ 2 * K_bar ^ 2 ≤ 4 * a_val * K_bar ^ 2 * u ^ 2 := by
        calc a_min * ρ ^ 2 * K_bar ^ 2
            = 4 * K_bar ^ 2 * (a_min * (ρ ^ 2 / 4)) := by ring
          _ ≤ 4 * K_bar ^ 2 * (a_val * u ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul ha_bd.1 hu_sq_ge (by positivity) ha_nonneg) (by positivity)
          _ = 4 * a_val * K_bar ^ 2 * u ^ 2 := by ring
      have hK_eq : a_min * ρ ^ 2 * K_bar = 2 * a_max + 2 * B' * ρ + 1 := by
        rw [hK_def]
        field_simp [ha_min.ne', hρ.ne']
      have hK_sq : (2 * a_max + 2 * B' * ρ) * K_bar ≤ a_min * ρ ^ 2 * K_bar ^ 2 := by
        calc (2 * a_max + 2 * B' * ρ) * K_bar
            ≤ (2 * a_max + 2 * B' * ρ + 1) * K_bar := by linarith [hK_pos]
          _ = a_min * ρ ^ 2 * K_bar * K_bar := by rw [hK_eq]
          _ = a_min * ρ ^ 2 * K_bar ^ 2 := by ring
      have h3 : 0 ≤ a_min * ρ ^ 2 * K_bar ^ 2 - (2 * a_max * K_bar + 2 * B' * K_bar * ρ) := by
        linarith
      dsimp only [Q]
      linarith
    have hterm1 : 0 ≤ (M + c_val) * (E₁ - E₂) := mul_nonneg hMc_nonneg hE_diff_nonneg
    have hterm2 : 0 ≤ E₁ * Q := mul_nonneg hE₁_pos.le hQ_pos
    linarith
  · have hu_half : |u| < ρ / 2 := by
      rw [← norm_eq_abs_coord1]
      exact lt_of_not_ge hhalf
    have hu_sq_lt : u ^ 2 < ρ ^ 2 / 4 := by
      rw [← sq_abs u]
      nlinarith [abs_nonneg u]
    have hE_diff_ge : θ * E₁ ≤ E₁ - E₂ := by
      have hsub : 3 / 4 * K_bar * ρ ^ 2 ≤ K_bar * (ρ ^ 2 - u ^ 2) := by
        have hru : 3 / 4 * ρ ^ 2 ≤ ρ ^ 2 - u ^ 2 := by linarith [hu_sq_lt]
        calc 3 / 4 * K_bar * ρ ^ 2 = K_bar * (3 / 4 * ρ ^ 2) := by ring
          _ ≤ K_bar * (ρ ^ 2 - u ^ 2) := mul_le_mul_of_nonneg_left hru hK_pos.le
      have hexp_le : Real.exp (-(K_bar * (ρ ^ 2 - u ^ 2))) ≤ Real.exp (-(3 / 4 * K_bar * ρ ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg hsub)
      have hE₂_eq : E₁ * Real.exp (-(K_bar * (ρ ^ 2 - u ^ 2))) = E₂ := by
        dsimp only [E₁, E₂]
        rw [← Real.exp_add]
        congr 1
        ring
      have h1 : θ * E₁ ≤ E₁ * (1 - Real.exp (-(K_bar * (ρ ^ 2 - u ^ 2)))) := by
        dsimp only [θ]
        exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hexp_le 1) hE₁_pos.le).trans_eq
          (mul_comm _ _)
      have h2 : E₁ * (1 - Real.exp (-(K_bar * (ρ ^ 2 - u ^ 2)))) = E₁ - E₂ := by
        rw [mul_sub, mul_one, hE₂_eq]
      linarith
    have hQ_ge : -((2 * a_max + 2 * B' * ρ) * K_bar) ≤ Q := by
      have h1 : 0 ≤ 4 * a_val * K_bar ^ 2 * u ^ 2 := by positivity
      dsimp only [Q]
      linarith
    have hM_eq : (M - C_max) * θ = (2 * a_max + 2 * B' * ρ) * K_bar := by
      rw [hM_def]
      field_simp [hθ_pos.ne']
      ring
    have hMc_ge : M - C_max ≤ M + c_val := by linarith
    have h1 : (M - C_max) * (θ * E₁) ≤ (M + c_val) * (E₁ - E₂) :=
      mul_le_mul hMc_ge hE_diff_ge (mul_nonneg hθ_pos.le hE₁_pos.le) hMc_nonneg
    have h1' : (2 * a_max + 2 * B' * ρ) * K_bar * E₁ ≤ (M + c_val) * (E₁ - E₂) := by
      calc (2 * a_max + 2 * B' * ρ) * K_bar * E₁
          = (M - C_max) * θ * E₁ := by rw [hM_eq]
        _ = (M - C_max) * (θ * E₁) := by ring
        _ ≤ (M + c_val) * (E₁ - E₂) := h1
    have hnegQ : -Q ≤ (2 * a_max + 2 * B' * ρ) * K_bar := by linarith [hQ_ge]
    have h2 : -E₁ * Q ≤ (2 * a_max + 2 * B' * ρ) * K_bar * E₁ := by
      calc -E₁ * Q = E₁ * (-Q) := by ring
        _ ≤ E₁ * ((2 * a_max + 2 * B' * ρ) * K_bar) :=
            mul_le_mul_of_nonneg_left hnegQ hE₁_pos.le
        _ = (2 * a_max + 2 * B' * ρ) * K_bar * E₁ := by ring
    linarith

private lemma pullback_pde_nonneg
    {t₀ t₁ a b s₀ x₀ m : ℝ} {w a_coeff b_coeff c_coeff : ℝ → ℝ → ℝ}
    (hw_c2 : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 (w t) x)
    (hw_dt : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw_dt_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w s p.2) p.1) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (hw_dx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b,
      a_coeff t x * deriv (deriv (w t)) x + b_coeff t x * deriv (w t) x +
        c_coeff t x * w t x ≤ deriv (fun s ↦ w s x) t)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin 1)}
    (hs : s₀ + s ∈ Ioo t₀ t₁) (hx : x₀ + m * s + y 0 ∈ Ioo a b) :
    let z : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun r u ↦ w (s₀ + r) (x₀ + m * r + u 0)
    let t := s₀ + s
    let x := x₀ + m * s + y 0
    ContDiffAt ℝ 2 (z s) y ∧
    DifferentiableAt ℝ (fun r ↦ z r y) s ∧
    0 ≤ deriv (fun r ↦ z r y) s -
      (∑ i : Fin 1, ∑ j : Fin 1, Matrix.of (fun _ _ : Fin 1 ↦ a_coeff t x) i j *
          fderiv ℝ (fderiv ℝ (z s)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (z s) y (EuclideanSpace.single 0 (b_coeff t x + m)) +
        c_coeff t x * z s y) := by
  intro z t x
  have hwt : ∀ t' ∈ Ioo t₀ t₁, ∀ x' ∈ Ioo a b,
      HasDerivAt (fun r ↦ w r x') (deriv (fun r ↦ w r x') t') t' :=
    fun t' ht' x' hx' ↦ (hw_dt t' ht' x' hx').hasDerivAt
  have hwx : ∀ t' ∈ Ioo t₀ t₁, ∀ x' ∈ Ioo a b, HasDerivAt (w t') (deriv (w t') x') x' :=
    fun t' ht' x' hx' ↦ ((hw_c2 t' ht' x' hx').differentiableAt two_ne_zero).hasDerivAt
  have hsl : HasDerivAt (fun r ↦ z r y) (deriv (fun r ↦ w r x) t + m * deriv (w t) x) s :=
    hasDerivAt_slantedLine hwt hwx hw_dt_cont hw_dx_cont hs hx
  have hslice_eq : z s = (fun u : ℝ ↦ w t (x₀ + m * s + u)) ∘ coord1 := rfl
  have hslice_c2 : ContDiffAt ℝ 2 (z s) y := by
    rw [hslice_eq]
    have hinner : ContDiffAt ℝ 2 (fun u : ℝ ↦ w t (x₀ + m * s + u)) (coord1 y) := by
      refine ContDiffAt.comp (coord1 y) ?_ (contDiffAt_const.add contDiffAt_id)
      simpa [coord1_apply, x] using hw_c2 t hs x hx
    exact hinner.comp y coord1.contDiff.contDiffAt
  have hgrad : fderiv ℝ (z s) y (EuclideanSpace.single 0 (b_coeff t x + m)) =
      (b_coeff t x + m) * deriv (w t) x := by
    rw [hslice_eq, coord1.comp_right_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      fderiv_eq_smul_deriv, smul_eq_mul, deriv_comp_const_add]
    rw [coord1_single, coord1_apply]
  have hhess : ∑ i : Fin 1, ∑ j : Fin 1, Matrix.of (fun _ _ : Fin 1 ↦ a_coeff t x) i j *
      fderiv ℝ (fderiv ℝ (z s)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      a_coeff t x * deriv (deriv (w t)) x := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hslice_eq, coord1.fderiv_fderiv_comp_right_apply]
    simp only [Matrix.of_apply, smul_eq_mul]
    rw [coord1_single, mul_one, one_mul, coord1_apply]
    rw [show deriv (fun u : ℝ ↦ w t (x₀ + m * s + u)) = fun u ↦ deriv (w t) (x₀ + m * s + u) from
      funext fun u ↦ deriv_comp_const_add (w t) (x₀ + m * s) u]
    rw [deriv_comp_const_add]
  refine ⟨hslice_c2, hsl.differentiableAt, ?_⟩
  rw [hsl.deriv, hhess, hgrad]
  have hring : deriv (fun r ↦ w r x) t + m * deriv (w t) x -
      (a_coeff t x * deriv (deriv (w t)) x + (b_coeff t x + m) * deriv (w t) x +
        c_coeff t x * z s y) =
      deriv (fun r ↦ w r x) t -
        (a_coeff t x * deriv (deriv (w t)) x + b_coeff t x * deriv (w t) x +
          c_coeff t x * w t x) := by
    dsimp only [z, t, x]
    ring
  rw [hring]
  exact sub_nonneg.mpr (hpde t hs x hx)

/-- **One-dimensional parabolic strong maximum principle on `(t₀, t₁] × (a, b)`.**
If `w` is a nonnegative classical supersolution of
`a_coeff ∂ₓ² w + b_coeff ∂ₓ w + c_coeff w ≤ ∂ₜ w` on `(t₀, t₁) × (a, b)` with uniform
ellipticity `0 < a_min ≤ a_coeff ≤ a_max`, bounded drift `|b_coeff| ≤ B_max`, and bounded
zeroth-order term `|c_coeff| ≤ C_max`, and `0 < w s₀ x₀` at some `(s₀, x₀) ∈ (t₀, t₁) × (a, b)`,
then `0 < w s₁ x₁` for every `(s₁, x₁) ∈ (s₀, t₁] × (a, b)`. -/
theorem strict_pos_of_nonneg_supersol_Ioc
    {t₀ t₁ a b a_min a_max B_max C_max s₀ x₀ : ℝ}
    {w a_coeff b_coeff c_coeff : ℝ → ℝ → ℝ}
    (ht₀ : t₀ < t₁) (hab : a < b) (ha_min : 0 < a_min) (hB : 0 ≤ B_max) (hC : 0 ≤ C_max)
    (hw_cont : ContinuousOn (Function.uncurry w) (Ioc t₀ t₁ ×ˢ Ioo a b))
    (hw_nonneg : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ Ioo a b, 0 ≤ w t x)
    (hw_c2 : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 (w t) x)
    (hw_dt : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw_dt_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w s p.2) p.1) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (hw_dx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (ha_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, a_min ≤ a_coeff t x ∧ a_coeff t x ≤ a_max)
    (hb_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, |b_coeff t x| ≤ B_max)
    (hc_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, -C_max ≤ c_coeff t x ∧ c_coeff t x ≤ C_max)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b,
      a_coeff t x * deriv (deriv (w t)) x + b_coeff t x * deriv (w t) x +
        c_coeff t x * w t x ≤ deriv (fun s ↦ w s x) t)
    (hs₀ : s₀ ∈ Ioo t₀ t₁) (hx₀ : x₀ ∈ Ioo a b) (hpos₀ : 0 < w s₀ x₀) :
    ∀ s₁ ∈ Ioc s₀ t₁, ∀ x₁ ∈ Ioo a b, 0 < w s₁ x₁ := by
  intro s₁ hs₁ x₁ hx₁
  set T : ℝ := s₁ - s₀
  have hT : 0 < T := sub_pos.mpr hs₁.1
  set m : ℝ := (x₁ - x₀) / T
  set c₀ : ℝ := w s₀ x₀ / 2
  have hc₀ : 0 < c₀ := half_pos hpos₀
  -- Continuity of `x ↦ w s₀ x` near `x₀` provides a spatial ball where `c₀ ≤ w s₀ x`.
  have hw₀_cont : ContinuousAt (w s₀) x₀ := by
    have hslice : ContinuousOn (w s₀) (Ioo a b) :=
      hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨⟨hs₀.1, hs₀.2.le⟩, hx⟩
    exact hslice.continuousAt (isOpen_Ioo.mem_nhds hx₀)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousAt_iff.mp hw₀_cont c₀ hc₀
  have hmargin : 0 < min (min (x₀ - a) (b - x₀)) (min (x₁ - a) (b - x₁)) / 2 :=
    half_pos (lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
      (lt_min (sub_pos.mpr hx₁.1) (sub_pos.mpr hx₁.2)))
  set ρ : ℝ :=
    min ((b - a) / 2) (min (δ₀ / 2) (min (min (x₀ - a) (b - x₀)) (min (x₁ - a) (b - x₁)) / 2))
  have hρ : 0 < ρ := lt_min (half_pos (sub_pos.mpr hab)) (lt_min (half_pos hδ₀) hmargin)
  have hρ_δ₀ : ρ < δ₀ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
  have hρ_margin : ρ ≤ min (min (x₀ - a) (b - x₀)) (min (x₁ - a) (b - x₁)) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ha_max : 0 < a_max :=
    ha_min.trans_le ((ha_bd s₀ hs₀ x₀ hx₀).1.trans (ha_bd s₀ hs₀ x₀ hx₀).2)
  set B' : ℝ := B_max + |m|
  have hB' : 0 ≤ B' := add_nonneg hB (abs_nonneg m)
  set K_bar : ℝ := (2 * a_max + 2 * B' * ρ + 1) / (a_min * ρ ^ 2)
  have hK_bar : 0 < K_bar := by positivity
  set θ : ℝ := 1 - Real.exp (-(3 / 4 * K_bar * ρ ^ 2))
  have hθ : 0 < θ := by
    dsimp only [θ]
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity : 0 < 3 / 4 * K_bar * ρ ^ 2))]
  set M : ℝ := C_max + (2 * a_max + 2 * B' * ρ) * K_bar / θ
  set K : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 ρ
  have hK : IsCompact K := isCompact_closedBall 0 ρ
  have hint_K : interior K = ball 0 ρ := interior_closedBall 0 hρ.ne'
  have hfr_K : frontier K = sphere 0 ρ := frontier_closedBall 0 hρ.ne'
  let z : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s y ↦ w (s₀ + s) (x₀ + m * s + y 0)
  let h : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s y ↦
    c₀ * Real.exp (-M * s) * (Real.exp (-K_bar * ‖y‖ ^ 2) - Real.exp (-K_bar * ρ ^ 2))
  -- Spatial containment `x₀ + m * s + y 0 ∈ Ioo a b` for `s ∈ [0, T]` and `y ∈ closedBall 0 ρ`.
  have hspatial_in : ∀ ⦃s : ℝ⦄, s ∈ Icc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin 1)⦄, y ∈ K →
      x₀ + m * s + y 0 ∈ Ioo a b := fun s hs y hy ↦ by
    have hline : x₀ + m * s = (1 - s / T) * x₀ + (s / T) * x₁ := by
      dsimp only [m]
      field_simp [hT.ne']
      ring
    have hmin_le : min x₀ x₁ ≤ x₀ + m * s := by
      rw [hline]
      have hs0 : 0 ≤ s / T := div_nonneg hs.1 hT.le
      have hs1 : s / T ≤ 1 := (div_le_one hT).mpr hs.2
      nlinarith [min_le_left x₀ x₁, min_le_right x₀ x₁]
    have hle_max : x₀ + m * s ≤ max x₀ x₁ := by
      rw [hline]
      have hs0 : 0 ≤ s / T := div_nonneg hs.1 hT.le
      have hs1 : s / T ≤ 1 := (div_le_one hT).mpr hs.2
      nlinarith [le_max_left x₀ x₁, le_max_right x₀ x₁]
    have hy_abs : |y 0| ≤ ρ := by
      rw [← norm_eq_abs_coord1]
      simpa [K, mem_closedBall, dist_zero_right] using hy
    have hy_bd := abs_le.mp hy_abs
    have ha_x₀ : a + 2 * ρ ≤ x₀ := by
      linarith [hρ_margin, min_le_left (x₀ - a) (b - x₀),
        min_le_left (min (x₀ - a) (b - x₀)) (min (x₁ - a) (b - x₁))]
    have hb_x₀ : x₀ ≤ b - 2 * ρ := by
      linarith [hρ_margin, min_le_right (x₀ - a) (b - x₀),
        min_le_left (min (x₀ - a) (b - x₀)) (min (x₁ - a) (b - x₁))]
    have ha_x₁ : a + 2 * ρ ≤ x₁ := by
      linarith [hρ_margin, min_le_left (x₁ - a) (b - x₁),
        min_le_right (min (x₀ - a) (b - x₀)) (min (x₁ - a) (b - x₁))]
    have hb_x₁ : x₁ ≤ b - 2 * ρ := by
      linarith [hρ_margin, min_le_right (x₁ - a) (b - x₁),
        min_le_right (min (x₀ - a) (b - x₀)) (min (x₁ - a) (b - x₁))]
    have hmin_ge : a + 2 * ρ ≤ min x₀ x₁ := le_min ha_x₀ ha_x₁
    have hmax_le : max x₀ x₁ ≤ b - 2 * ρ := max_le hb_x₀ hb_x₁
    exact ⟨by linarith [hmin_ge, hmin_le, hy_bd.1, hρ],
      by linarith [hmax_le, hle_max, hy_bd.2, hρ]⟩
  have htime_in : ∀ ⦃s : ℝ⦄, s ∈ Icc 0 T → s₀ + s ∈ Ioc t₀ t₁ := fun s hs ↦
    ⟨by linarith [hs₀.1, hs.1], by linarith [hs.2, hs₁.2]⟩
  have hh_cont_all : ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ K) := by
    have hcont : Continuous (Function.uncurry h) :=
      (continuous_const.mul ((continuous_const.mul continuous_fst).rexp)).mul
        (((continuous_const.mul ((continuous_snd.norm).pow 2)).rexp).sub continuous_const)
    exact hcont.continuousOn
  have hh_c2 : ∀ s, ContDiff ℝ 2 (h s) := fun s ↦ by
    have hsq : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 := by
      have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) = fun y ↦ (coord1 y) ^ 2 :=
        funext norm_sq_eq_coord1_sq
      rw [heq]
      exact (contDiff_id.pow 2).comp coord1.contDiff
    exact contDiff_const.mul ((contDiff_const.mul hsq).exp.sub contDiff_const)
  have hh_dt : ∀ s (y : EuclideanSpace ℝ (Fin 1)), DifferentiableAt ℝ (fun r ↦ h r y) s :=
    fun s y ↦ (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-M))).const_mul c₀
      |>.mul_const _).differentiableAt
  have hinit : ∀ ⦃y : EuclideanSpace ℝ (Fin 1)⦄, y ∈ K → h 0 y ≤ z 0 y := fun y hy ↦ by
    have hy_norm : ‖y‖ ≤ ρ := by simpa [K, mem_closedBall, dist_zero_right] using hy
    have hle_c₀ : h 0 y ≤ c₀ := by
      dsimp only [h]
      rw [mul_zero, Real.exp_zero, mul_one]
      have hneg_le : -K_bar * ‖y‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK_bar.le) (sq_nonneg _)
      have hdiff_le : Real.exp (-K_bar * ‖y‖ ^ 2) - Real.exp (-K_bar * ρ ^ 2) ≤ 1 := by
        linarith [Real.exp_le_one_iff.mpr hneg_le, Real.exp_pos (-K_bar * ρ ^ 2)]
      exact mul_le_of_le_one_right hc₀.le hdiff_le
    have hx_dist : dist (x₀ + y 0) x₀ < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, ← norm_eq_abs_coord1]
      exact hy_norm.trans_lt hρ_δ₀
    have hball_val : |w s₀ (x₀ + y 0) - w s₀ x₀| < c₀ := by
      simpa [Real.dist_eq] using hball₀ hx_dist
    have hlow : c₀ ≤ z 0 y := by
      dsimp only [z]
      rw [add_zero, mul_zero, add_zero]
      dsimp only [c₀] at hball_val ⊢
      linarith [(abs_lt.mp hball_val).1]
    exact hle_c₀.trans hlow
  -- Sequence `T_n ↑ T` remaining strictly inside `(0, T)`.
  set step : ℝ := min T (t₁ - t₀)
  have hstep_pos : 0 < step := lt_min hT (sub_pos.mpr ht₀)
  have hstep_le : step ≤ T := min_le_left T (t₁ - t₀)
  let seq : ℕ → ℝ := fun n ↦ T - step / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo 0 T := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < step / ((n : ℝ) + 2) := div_pos hstep_pos (by positivity)
    have hdiv_lt : step / ((n : ℝ) + 2) < T := by
      calc step / ((n : ℝ) + 2) ≤ T / 2 :=
            div_le_div₀ hT.le hstep_le zero_lt_two hn2
        _ < T := half_lt_self hT
    exact ⟨sub_pos.mpr hdiv_lt, sub_lt_self T hdiv_pos⟩
  have hcomp_seq : ∀ n : ℕ, h (seq n) 0 ≤ z (seq n) 0 := fun n ↦ by
    set T' := seq n
    have hT' : T' ∈ Ioo 0 T := hseq_mem n
    have hIcc_sub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'.2.le
    have hIoo_in : ∀ ⦃s : ℝ⦄, s ∈ Ioo 0 T' → s₀ + s ∈ Ioo t₀ t₁ := fun s hs ↦
      ⟨by linarith [hs₀.1, hs.1], by linarith [hs.2, hT'.2, hs₁.2]⟩
    have hz_cont_sub : ContinuousOn (Function.uncurry z) (Icc 0 T' ×ˢ K) := by
      have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          (s₀ + p.1, x₀ + m * p.1 + coord1 p.2)) :=
        (continuous_const.add continuous_fst).prodMk
          ((continuous_const.add (continuous_const.mul continuous_fst)).add
            (coord1.continuous.comp continuous_snd))
      exact hw_cont.comp hmap.continuousOn fun p hp ↦
        ⟨htime_in (hIcc_sub hp.1), hspatial_in (hIcc_sub hp.1) hp.2⟩
    let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s ↦ h s + (-1 : ℝ) • z s
    have hu_eq : ∀ s y, u s y = h s y - z s y := fun s y ↦ by
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T' ×ˢ K) :=
      ((hh_cont_all.mono (prod_mono hIcc_sub le_rfl)).sub hz_cont_sub).congr fun p _ ↦
        hu_eq p.1 p.2
    have hcomp := le_exp_mul_mul_add_mul_of_le_parabolicBoundary
      (a := fun s y ↦ Matrix.of fun _ _ : Fin 1 ↦ a_coeff (s₀ + s) (x₀ + m * s + y 0))
      (b := fun s y ↦ EuclideanSpace.single 0 (b_coeff (s₀ + s) (x₀ + m * s + y 0) + m))
      (c := fun s y ↦ c_coeff (s₀ + s) (x₀ + m * s + y 0))
      (u := u) (T := T') (γ := C_max) (M := 0) (F := 0) hK
      (fun s hs y hy ξ ↦ by
        have hy_K : y ∈ K := interior_subset hy
        have ha0 := (ha_bd (s₀ + s) (hIoo_in hs) (x₀ + m * s + y 0)
          (hspatial_in (hIcc_sub (Ioo_subset_Icc_self hs)) hy_K)).1
        simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
          Fin.sum_univ_one]
        nlinarith [ha_min.le.trans ha0, mul_self_nonneg (ξ.ofLp 0)])
      (fun s hs y hy ↦ (hc_bd (s₀ + s) (hIoo_in hs) (x₀ + m * s + y 0)
        (hspatial_in (hIcc_sub (Ioo_subset_Icc_self hs)) (interior_subset hy))).2)
      hC le_rfl le_rfl hu_cont
      (fun s hs y hy ↦ ((hh_c2 s).contDiffAt.add
        ((pullback_pde_nonneg hw_c2 hw_dt hw_dt_cont hw_dx_cont hpde
          (hIoo_in hs) (hspatial_in (hIcc_sub (Ioo_subset_Icc_self hs))
            (interior_subset hy))).1.const_smul (-1 : ℝ))))
      (fun s hs y hy ↦ by
        have hz_dt := (pullback_pde_nonneg hw_c2 hw_dt hw_dt_cont hw_dx_cont hpde
          (hIoo_in hs) (hspatial_in (hIcc_sub (Ioo_subset_Icc_self hs))
            (interior_subset hy))).2.1
        have hfun : (fun r ↦ u r y) = fun r ↦ h r y - z r y := funext fun r ↦ hu_eq r y
        rw [hfun]
        exact (hh_dt s y).sub hz_dt)
      (fun s hs y hy ↦ by
        have ht_in := hIoo_in hs
        have hx_in := hspatial_in (hIcc_sub (Ioo_subset_Icc_self hs)) (interior_subset hy)
        have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) ρ := hint_K ▸ hy
        have hb_shift : |b_coeff (s₀ + s) (x₀ + m * s + y.ofLp 0) + m| ≤ B' :=
          (abs_add_le _ _).trans (add_le_add (hb_bd _ ht_in _ hx_in) le_rfl)
        have hbar := barrier_pde_nonpos (s := s) (M := M) ha_min hB' hc₀ hρ rfl rfl
          (ha_bd _ ht_in _ hx_in) hb_shift (hc_bd _ ht_in _ hx_in).1 hy_ball
        have hz_pack := pullback_pde_nonneg hw_c2 hw_dt hw_dt_cont hw_dx_cont hpde ht_in hx_in
        have hz_c2 := hz_pack.1
        have hz_dt := hz_pack.2.1
        have hz_pde := hz_pack.2.2
        have hfun : (fun r ↦ u r y) = fun r ↦ h r y - z r y := funext fun r ↦ hu_eq r y
        rw [hfun, deriv_fun_sub (hh_dt s y) hz_dt]
        dsimp only [u]
        rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hh_c2 s).contDiffAt hz_c2]
        have hu_val : (h s + (-1 : ℝ) • z s) y = h s y - z s y := hu_eq s y
        rw [hu_val]
        linarith [hbar, hz_pde])
      (fun y hy ↦ by
        rw [hu_eq]
        exact sub_nonpos.mpr (hinit hy))
      (fun s hs y hy ↦ by
        rw [hfr_K, mem_sphere_zero_iff_norm] at hy
        have hy_K : y ∈ K := by simp [K, mem_closedBall, dist_zero_right, hy]
        have h_zero : h s y = 0 := by simp [h, hy]
        rw [hu_eq, h_zero, zero_sub, neg_nonpos]
        exact hw_nonneg _ (htime_in (hIcc_sub hs)) _ (hspatial_in (hIcc_sub hs) hy_K))
      ⟨hT'.1.le, le_rfl⟩ (mem_closedBall_self hρ.le)
    rw [hu_eq, mul_zero, add_zero, mul_zero] at hcomp
    linarith
  -- Pass `seq n ↑ T` to the limit by continuity at `(T, 0)` (i.e. `(s₁, x₁)`).
  have hseq_tendsto : Tendsto seq atTop (𝓝[Icc 0 T] T) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n)⟩
    have hdiv : Tendsto (fun n : ℕ ↦ step / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub hdiv
  have hh_cont_top : ContinuousWithinAt (fun s ↦ h s 0) (Icc 0 T) T := by
    have hcont : Continuous (fun s ↦ h s 0) :=
      (continuous_const.mul (continuous_const.mul continuous_id).rexp).mul continuous_const
    exact hcont.continuousAt.continuousWithinAt
  have hz_cont_top : ContinuousWithinAt (fun s ↦ z s 0) (Icc 0 T) T := by
    have hmap : Continuous (fun s : ℝ ↦ (s₀ + s, x₀ + m * s)) :=
      (continuous_const.add continuous_id).prodMk
        (continuous_const.add (continuous_const.mul continuous_id))
    have hcont : ContinuousOn (fun s ↦ z s 0) (Icc 0 T) :=
      (hw_cont.comp hmap.continuousOn fun s hs ↦
        ⟨htime_in hs, by simpa using hspatial_in hs (mem_closedBall_self hρ.le)⟩).congr
        fun s _ ↦ by simp [z]
    exact hcont T ⟨hT.le, le_rfl⟩
  have hlim : h T 0 ≤ z T 0 :=
    le_of_tendsto_of_tendsto (hh_cont_top.tendsto.comp hseq_tendsto)
      (hz_cont_top.tendsto.comp hseq_tendsto) (Eventually.of_forall hcomp_seq)
  have hpos_bar : 0 < h T 0 := by
    dsimp only [h]
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
    have hneg_lt : -K_bar * ρ ^ 2 < 0 := by
      nlinarith [mul_pos hK_bar (sq_pos_of_pos hρ)]
    have hexp_lt : Real.exp (-K_bar * ρ ^ 2) < 1 := Real.exp_lt_one_iff.mpr hneg_lt
    exact mul_pos (mul_pos hc₀ (Real.exp_pos _)) (sub_pos.mpr hexp_lt)
  have hz_top : z T 0 = w s₁ x₁ := by
    dsimp only [z, m, T]
    have h1 : s₀ + (s₁ - s₀) = s₁ := by ring
    have hTne : s₁ - s₀ ≠ 0 := hT.ne'
    have h2 : x₀ + (x₁ - x₀) / (s₁ - s₀) * (s₁ - s₀) + (0 : EuclideanSpace ℝ (Fin 1)) 0 = x₁ := by
      simp only [PiLp.zero_apply, add_zero]
      field_simp [hTne]
      ring
    rw [h1, h2]
  linarith [hpos_bar, hlim, hz_top]

/-- **Backward vanishing corollary on `(t₀, t₁] × (a, b)`.**
If a nonnegative classical supersolution `w` vanishes at `(s₁, x₁) ∈ (t₀, t₁] × (a, b)`, then
`w` vanishes identically on `(t₀, s₁) × (a, b)`. -/
theorem eq_zero_of_nonneg_supersol_Ioc
    {t₀ t₁ a b a_min a_max B_max C_max s₁ x₁ : ℝ}
    {w a_coeff b_coeff c_coeff : ℝ → ℝ → ℝ}
    (ht₀ : t₀ < t₁) (hab : a < b) (ha_min : 0 < a_min) (hB : 0 ≤ B_max) (hC : 0 ≤ C_max)
    (hw_cont : ContinuousOn (Function.uncurry w) (Ioc t₀ t₁ ×ˢ Ioo a b))
    (hw_nonneg : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ Ioo a b, 0 ≤ w t x)
    (hw_c2 : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 (w t) x)
    (hw_dt : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw_dt_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w s p.2) p.1) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (hw_dx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (ha_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, a_min ≤ a_coeff t x ∧ a_coeff t x ≤ a_max)
    (hb_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, |b_coeff t x| ≤ B_max)
    (hc_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, -C_max ≤ c_coeff t x ∧ c_coeff t x ≤ C_max)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b,
      a_coeff t x * deriv (deriv (w t)) x + b_coeff t x * deriv (w t) x +
        c_coeff t x * w t x ≤ deriv (fun s ↦ w s x) t)
    (hs₁ : s₁ ∈ Ioc t₀ t₁) (hx₁ : x₁ ∈ Ioo a b) (hzero : w s₁ x₁ = 0) :
    ∀ t ∈ Ioo t₀ s₁, ∀ x ∈ Ioo a b, w t x = 0 := by
  intro t ht x hx
  have ht_Ioc : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le.trans hs₁.2⟩
  have ht_Ioo : t ∈ Ioo t₀ t₁ := ⟨ht.1, ht.2.trans_le hs₁.2⟩
  have hs₁_Ioc : s₁ ∈ Ioc t t₁ := ⟨ht.2, hs₁.2⟩
  by_contra hne
  have hpos : 0 < w t x := lt_of_le_of_ne (hw_nonneg t ht_Ioc x hx) (Ne.symm hne)
  have hpos₁ := strict_pos_of_nonneg_supersol_Ioc ht₀ hab ha_min hB hC hw_cont hw_nonneg hw_c2
    hw_dt hw_dt_cont hw_dx_cont ha_bd hb_bd hc_bd hpde ht_Ioo hx hpos s₁ hs₁_Ioc x₁ hx₁
  linarith

/-- **Open-in-time backward vanishing corollary on `(t₀, t₁) × (a, b)`.**
If a nonnegative classical supersolution `w` on `(t₀, t₁) × (a, b)` vanishes at an interior point
`(s₁, x₁) ∈ (t₀, t₁) × (a, b)`, then `w` vanishes identically on `(t₀, s₁) × (a, b)`. -/
theorem eq_zero_of_nonneg_supersol_Ioo
    {t₀ t₁ a b a_min a_max B_max C_max s₁ x₁ : ℝ}
    {w a_coeff b_coeff c_coeff : ℝ → ℝ → ℝ}
    (hab : a < b) (ha_min : 0 < a_min) (hB : 0 ≤ B_max) (hC : 0 ≤ C_max)
    (hw_cont : ContinuousOn (Function.uncurry w) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (hw_nonneg : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, 0 ≤ w t x)
    (hw_c2 : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 (w t) x)
    (hw_dt : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw_dt_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w s p.2) p.1) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (hw_dx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioo t₀ t₁ ×ˢ Ioo a b))
    (ha_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, a_min ≤ a_coeff t x ∧ a_coeff t x ≤ a_max)
    (hb_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, |b_coeff t x| ≤ B_max)
    (hc_bd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b, -C_max ≤ c_coeff t x ∧ c_coeff t x ≤ C_max)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo a b,
      a_coeff t x * deriv (deriv (w t)) x + b_coeff t x * deriv (w t) x +
        c_coeff t x * w t x ≤ deriv (fun s ↦ w s x) t)
    (hs₁ : s₁ ∈ Ioo t₀ t₁) (hx₁ : x₁ ∈ Ioo a b) (hzero : w s₁ x₁ = 0) :
    ∀ t ∈ Ioo t₀ s₁, ∀ x ∈ Ioo a b, w t x = 0 := by
  have hIoc_sub : Ioc t₀ s₁ ×ˢ Ioo a b ⊆ Ioo t₀ t₁ ×ˢ Ioo a b :=
    prod_mono (fun t ht ↦ ⟨ht.1, ht.2.trans_lt hs₁.2⟩) le_rfl
  have hIoo_sub : Ioo t₀ s₁ ×ˢ Ioo a b ⊆ Ioo t₀ t₁ ×ˢ Ioo a b :=
    prod_mono (fun t ht ↦ ⟨ht.1, ht.2.trans hs₁.2⟩) le_rfl
  exact eq_zero_of_nonneg_supersol_Ioc (t₁ := s₁) hs₁.1 hab ha_min hB hC
    (hw_cont.mono hIoc_sub)
    (fun t ht x hx ↦ hw_nonneg t ⟨ht.1, ht.2.trans_lt hs₁.2⟩ x hx)
    (fun t ht x hx ↦ hw_c2 t ⟨ht.1, ht.2.trans hs₁.2⟩ x hx)
    (fun t ht x hx ↦ hw_dt t ⟨ht.1, ht.2.trans hs₁.2⟩ x hx)
    (hw_dt_cont.mono hIoo_sub) (hw_dx_cont.mono hIoo_sub)
    (fun t ht x hx ↦ ha_bd t ⟨ht.1, ht.2.trans hs₁.2⟩ x hx)
    (fun t ht x hx ↦ hb_bd t ⟨ht.1, ht.2.trans hs₁.2⟩ x hx)
    (fun t ht x hx ↦ hc_bd t ⟨ht.1, ht.2.trans hs₁.2⟩ x hx)
    (fun t ht x hx ↦ hpde t ⟨ht.1, ht.2.trans hs₁.2⟩ x hx)
    ⟨hs₁.1, le_rfl⟩ hx₁ hzero

/-! ### Domain-authentic non-vacuity witness and sharpness counterexample -/

/-- Non-vacuity witness: `w t x = exp t * (2 + cos x)` satisfies all hypotheses of
`strict_pos_of_nonneg_supersol_Ioc` with `a_coeff = 1`, `b_coeff = 0`, `c_coeff = 0` on
`(0, 1] × (0, 2)`, propagating strict positivity from `(1/2, 1)` to `(1/2, 1] × (0, 2)`. -/
theorem witness_strict_pos_1d :
    let w : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * (2 + Real.cos x)
    ContinuousOn (Function.uncurry w) (Ioc 0 1 ×ˢ Ioo 0 2) ∧
    (∀ t ∈ Ioc 0 1, ∀ x ∈ Ioo 0 2, 0 ≤ w t x) ∧
    (∀ t ∈ Ioo 0 1, ∀ x ∈ Ioo 0 2, ContDiffAt ℝ 2 (w t) x) ∧
    (∀ t ∈ Ioo 0 1, ∀ x ∈ Ioo 0 2, DifferentiableAt ℝ (fun s ↦ w s x) t) ∧
    (∀ t ∈ Ioo 0 1, ∀ x ∈ Ioo 0 2,
      1 * deriv (deriv (w t)) x + 0 * deriv (w t) x + 0 * w t x ≤ deriv (fun s ↦ w s x) t) ∧
    0 < w (1 / 2) 1 ∧
    ∀ s₁ ∈ Ioc (1 / 2 : ℝ) 1, ∀ x₁ ∈ Ioo (0 : ℝ) 2, 0 < w s₁ x₁ := by
  intro w
  have hw_cont : ContinuousOn (Function.uncurry w) (Ioc 0 1 ×ˢ Ioo 0 2) :=
    ((Real.continuous_exp.comp continuous_fst).mul
      (continuous_const.add (Real.continuous_cos.comp continuous_snd))).continuousOn
  have hw_nonneg : ∀ t ∈ Ioc 0 1, ∀ x ∈ Ioo 0 2, 0 ≤ w t x := fun t _ x _ ↦
    mul_nonneg (Real.exp_pos t).le (by linarith [Real.neg_one_le_cos x])
  have hw_c2 : ∀ t ∈ Ioo 0 1, ∀ x ∈ Ioo 0 2, ContDiffAt ℝ 2 (w t) x := fun t _ x _ ↦
    (contDiff_const.mul (contDiff_const.add Real.contDiff_cos)).contDiffAt
  have hw_dt_has : ∀ t x : ℝ, HasDerivAt (fun s ↦ w s x) (w t x) t := fun t x ↦
    (Real.hasDerivAt_exp t).mul_const (2 + Real.cos x)
  have hw_dt : ∀ t ∈ Ioo 0 1, ∀ x ∈ Ioo 0 2, DifferentiableAt ℝ (fun s ↦ w s x) t :=
    fun t _ x _ ↦ (hw_dt_has t x).differentiableAt
  have hw_dt_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w s p.2) p.1) (Ioo 0 1 ×ˢ Ioo 0 2) := by
    refine hw_cont.mono (prod_mono Ioo_subset_Ioc_self le_rfl) |>.congr fun p _ ↦ ?_
    exact (hw_dt_has p.1 p.2).deriv
  have hw_dx_has : ∀ t x : ℝ, HasDerivAt (w t) (-(Real.exp t * Real.sin x)) x := fun t x ↦ by
    have h1 := ((Real.hasDerivAt_cos x).const_add 2).const_mul (Real.exp t)
    exact h1.congr_deriv (by ring)
  have hw_dx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioo 0 1 ×ˢ Ioo 0 2) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ -(Real.exp p.1 * Real.sin p.2)) :=
      ((Real.continuous_exp.comp continuous_fst).mul
        (Real.continuous_sin.comp continuous_snd)).neg
    exact hcont.continuousOn.congr fun p _ ↦ (hw_dx_has p.1 p.2).deriv
  have hw_dxx : ∀ t x : ℝ, deriv (deriv (w t)) x = -(Real.exp t * Real.cos x) := fun t x ↦ by
    have heq : deriv (w t) = fun y ↦ -(Real.exp t * Real.sin y) :=
      funext fun y ↦ (hw_dx_has t y).deriv
    rw [heq]
    have h2 : HasDerivAt (fun y ↦ -(Real.exp t * Real.sin y)) (-(Real.exp t * Real.cos x)) x :=
      ((Real.hasDerivAt_sin x).const_mul (Real.exp t)).neg
    exact h2.deriv
  have hpde : ∀ t ∈ Ioo 0 1, ∀ x ∈ Ioo 0 2,
      (1 : ℝ) * deriv (deriv (w t)) x + 0 * deriv (w t) x + 0 * w t x ≤
        deriv (fun s ↦ w s x) t := fun t _ x _ ↦ by
    rw [hw_dxx t x, (hw_dt_has t x).deriv]
    dsimp only [w]
    nlinarith [Real.exp_pos t, Real.neg_one_le_cos x]
  have hpos₀ : 0 < w (1 / 2) 1 :=
    mul_pos (Real.exp_pos (1 / 2)) (by linarith [Real.neg_one_le_cos 1])
  have hstrong : ∀ s₁ ∈ Ioc (1 / 2 : ℝ) 1, ∀ x₁ ∈ Ioo (0 : ℝ) 2, 0 < w s₁ x₁ :=
    strict_pos_of_nonneg_supersol_Ioc (t₀ := 0) (t₁ := 1) (a := 0) (b := 2)
      (a_min := 1) (a_max := 1) (B_max := 0) (C_max := 0) (s₀ := 1 / 2) (x₀ := 1)
      (a_coeff := fun _ _ ↦ 1) (b_coeff := fun _ _ ↦ 0) (c_coeff := fun _ _ ↦ 0)
      zero_lt_one (by norm_num) zero_lt_one le_rfl le_rfl hw_cont hw_nonneg hw_c2 hw_dt
      hw_dt_cont hw_dx_cont (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ _ _ ↦ by simp)
      (fun _ _ _ _ ↦ by norm_num) hpde (by norm_num) (by norm_num) hpos₀
  exact ⟨hw_cont, hw_nonneg, hw_c2, hw_dt, hpde, hpos₀, hstrong⟩

private lemma contDiff_cube_max_zero : ContDiff ℝ 2 (fun u : ℝ ↦ (max 0 u) ^ 3) := by
  let g : ℝ → ℝ := fun u ↦ (max 0 u) ^ 3
  let g₁ : ℝ → ℝ := fun u ↦ 3 * (max 0 u) ^ 2
  let g₂ : ℝ → ℝ := fun u ↦ 6 * max 0 u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g₁ u) u := fun u ↦ by
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have hev : g =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hneg) fun v hv ↦ by
          simp [g, max_eq_left (le_of_lt hv)]
      have hval : g₁ u = 0 := by simp [g₁, max_eq_left hneg.le]
      rw [hval]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min 1 (Real.sqrt ε), lt_min zero_lt_one (Real.sqrt_pos.mpr hε), fun v hv hdist ↦ ?_⟩
      have hv_abs : |v| < min 1 (Real.sqrt ε) := by simpa [Real.dist_eq] using hdist
      have hv_lt1 : |v| < 1 := hv_abs.trans_le (min_le_left _ _)
      have hv_ltε : |v| ^ 2 < ε := by
        have hsq := hv_abs.trans_le (min_le_right _ _)
        calc |v| ^ 2 < (Real.sqrt ε) ^ 2 := by
              exact sq_lt_sq' (by linarith [abs_nonneg v]) hsq
          _ = ε := Real.sq_sqrt hε.le
      have hmax_le : max 0 v ≤ |v| := max_le (abs_nonneg v) (le_abs_self v)
      have hslope : |slope g 0 v| ≤ |v| ^ 2 := by
        rw [slope_def_field, sub_zero, show g 0 = 0 by simp [g], sub_zero, abs_div]
        have hpow : |g v| ≤ |v| ^ 3 := by
          dsimp only [g]
          rw [abs_of_nonneg (pow_nonneg (le_max_left _ _) 3)]
          exact pow_le_pow_left₀ (le_max_left _ _) hmax_le 3
        calc |g v| / |v| ≤ |v| ^ 3 / |v| := div_le_div_of_nonneg_right hpow (abs_nonneg v)
          _ = |v| ^ 2 := by
              have hne : |v| ≠ 0 := abs_ne_zero.mpr (by simpa using hv)
              field_simp [hne]
      simpa [g₁, Real.dist_eq] using hslope.trans_lt hv_ltε
    · have hev : g =ᶠ[𝓝 u] fun v ↦ v ^ 3 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun v hv ↦ by
          simp [g, max_eq_right (le_of_lt hv)]
      have hval : g₁ u = 3 * u ^ 2 := by simp [g₁, max_eq_right hpos.le]
      rw [hval]
      exact (hasDerivAt_pow 3 u).congr_of_eventuallyEq hev
  have hg₁_deriv : ∀ u : ℝ, HasDerivAt g₁ (g₂ u) u := fun u ↦ by
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have hev : g₁ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hneg) fun v hv ↦ by
          simp [g₁, max_eq_left (le_of_lt hv)]
      have hval : g₂ u = 0 := by simp [g₂, max_eq_left hneg.le]
      rw [hval]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε / 3, by positivity, fun v hv hdist ↦ ?_⟩
      have hv_abs : |v| < ε / 3 := by simpa [Real.dist_eq] using hdist
      have hmax_le : max 0 v ≤ |v| := max_le (abs_nonneg v) (le_abs_self v)
      have hslope : |slope g₁ 0 v| ≤ 3 * |v| := by
        rw [slope_def_field, sub_zero, show g₁ 0 = 0 by simp [g₁], sub_zero, abs_div]
        have hpow : |g₁ v| ≤ 3 * |v| ^ 2 := by
          dsimp only [g₁]
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
          nlinarith [pow_le_pow_left₀ (le_max_left _ v) hmax_le 2]
        calc |g₁ v| / |v| ≤ (3 * |v| ^ 2) / |v| := div_le_div_of_nonneg_right hpow (abs_nonneg v)
          _ = 3 * |v| := by
              have hne : |v| ≠ 0 := abs_ne_zero.mpr (by simpa using hv)
              field_simp [hne]
      simpa [g₂, Real.dist_eq] using hslope.trans_lt (by linarith)
    · have hev : g₁ =ᶠ[𝓝 u] fun v ↦ 3 * v ^ 2 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun v hv ↦ by
          simp [g₁, max_eq_right (le_of_lt hv)]
      have hval : g₂ u = 6 * u := by simp [g₂, max_eq_right hpos.le]
      rw [hval]
      exact ((hasDerivAt_pow 2 u).const_mul 3).congr_deriv (by ring) |>.congr_of_eventuallyEq hev
  have hg₂_cont : ContDiff ℝ 0 g₂ :=
    contDiff_zero.mpr (continuous_const.mul (continuous_const.max continuous_id))
  have hg₁_c1 : ContDiff ℝ 1 g₁ := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hg₁_deriv u).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv g₁ = g₂ from funext fun u ↦ (hg₁_deriv u).deriv]
    exact hg₂_cont
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hg_deriv u).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv g = g₁ from funext fun u ↦ (hg_deriv u).deriv]
  exact hg₁_c1

/-- Sharpness counterexample for degenerate ellipticity: `w t x = (max 0 (1 - x ^ 2)) ^ 3` on
`ℝ × ℝ` is `C²` in space and `C¹` in time, nonnegative everywhere, solves `0 * ∂ₓ² w = ∂ₜ w`,
and satisfies `w (1 / 2) 0 = 1 > 0`, yet `w 1 2 = 0`. Thus the uniform ellipticity lower bound
`0 < a_min` in `strict_pos_of_nonneg_supersol_Ioc` is sharp. -/
theorem counterexample_degenerate_ellipticity_1d :
    let w : ℝ → ℝ → ℝ := fun _ x ↦ (max 0 (1 - x ^ 2)) ^ 3
    (∀ t, ContDiff ℝ 2 (w t)) ∧
    (∀ x, ContDiff ℝ 1 (fun t ↦ w t x)) ∧
    (∀ t x, 0 ≤ w t x) ∧
    (∀ t x, deriv (fun s ↦ w s x) t = 0 ∧
      0 * deriv (deriv (w t)) x + 0 * deriv (w t) x + 0 * w t x = deriv (fun s ↦ w s x) t) ∧
    w (1 / 2) 0 = 1 ∧ 0 < w (1 / 2) 0 ∧ w 1 2 = 0 := by
  intro w
  have hc2 : ∀ t, ContDiff ℝ 2 (w t) := fun _ ↦
    contDiff_cube_max_zero.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hc1 : ∀ x, ContDiff ℝ 1 (fun t ↦ w t x) := fun _ ↦ contDiff_const
  have hnonneg : ∀ t x, 0 ≤ w t x := fun _ x ↦ pow_nonneg (le_max_left _ _) 3
  have hpde : ∀ t x, deriv (fun s ↦ w s x) t = 0 ∧
      0 * deriv (deriv (w t)) x + 0 * deriv (w t) x + 0 * w t x = deriv (fun s ↦ w s x) t :=
    fun t x ↦ by
      have h0 : deriv (fun s ↦ w s x) t = 0 := deriv_const t _
      exact ⟨h0, by rw [h0]; ring⟩
  have hval0 : w (1 / 2) 0 = 1 := by norm_num [w]
  have hval1 : w 1 2 = 0 := by norm_num [w]
  exact ⟨hc2, hc1, hnonneg, hpde, hval0, by norm_num [hval0], hval1⟩

end PDE

end
