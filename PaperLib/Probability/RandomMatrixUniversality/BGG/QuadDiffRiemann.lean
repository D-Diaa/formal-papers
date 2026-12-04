/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleCells

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Difference Quotients and Interior Riemann-Sum Splitting

Provides `C³` Taylor bounds for the quadratic difference quotient
`quadDiff φ φ' φ'' x t = (φ x - φ t - φ' x * (x - t)) / (x - t)²` (extended by `-φ'' x / 2`
at `t = x`), together with the interior quantile-cell Riemann-sum comparison lemma and
`blockMerge` sum-splitting bridges between `Fin N` and `Fin K ⊕ BlockExt N a K`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 1. Quadratic difference quotient and `C³` Taylor bounds -/

/-- Quadratic difference quotient of `φ` at `x`, continuously extended by `-φ'' x / 2` at `t = x`.
-/
def quadDiff (φ φ' φ'' : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t = x then -φ'' x / 2 else (φ x - φ t - φ' x * (x - t)) / (x - t) ^ 2

/-- Definitional expansion of `ProbabilityTheory.quadDiff`. -/
theorem quadDiff_def (φ φ' φ'' : ℝ → ℝ) (x t : ℝ) :
    quadDiff φ φ' φ'' x t =
      if t = x then -φ'' x / 2 else (φ x - φ t - φ' x * (x - t)) / (x - t) ^ 2 := (rfl)

@[simp] theorem quadDiff_self (φ φ' φ'' : ℝ → ℝ) (x : ℝ) :
    quadDiff φ φ' φ'' x x = -φ'' x / 2 := by
  simp [quadDiff_def]

theorem quadDiff_of_ne {φ φ' φ'' : ℝ → ℝ} {x t : ℝ} (ht : t ≠ x) :
    quadDiff φ φ' φ'' x t = (φ x - φ t - φ' x * (x - t)) / (x - t) ^ 2 := by
  rw [quadDiff_def]; simp only [ht, ↓reduceIte]

/-- Derivative of `t ↦ quadDiff φ φ' φ'' x t` away from `t = x`:
`q'(t) = (2 * (φ x - φ t) - (φ' x + φ' t) * (x - t)) / (x - t)³`. -/
def quadDiffDeriv (φ φ' : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (2 * (φ x - φ t) - (φ' x + φ' t) * (x - t)) / (x - t) ^ 3

/-- Definitional expansion of `ProbabilityTheory.quadDiffDeriv`. -/
theorem quadDiffDeriv_def (φ φ' : ℝ → ℝ) (x t : ℝ) :
    quadDiffDeriv φ φ' x t =
      (2 * (φ x - φ t) - (φ' x + φ' t) * (x - t)) / (x - t) ^ 3 := (rfl)

/-- Derivative of `quadDiff φ φ' φ'' x` at any `t ≠ x`. -/
theorem hasDerivAt_quadDiff {φ φ' φ'' : ℝ → ℝ} {x t : ℝ} (ht : t ≠ x)
    (hφ : HasDerivAt φ (φ' t) t) :
    HasDerivAt (quadDiff φ φ' φ'' x) (quadDiffDeriv φ φ' x t) t := by
  have hxt : x - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hnum : HasDerivAt (fun r : ℝ ↦ φ x - φ r - φ' x * (x - r)) (φ' x - φ' t) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ φ x - φ r) (-φ' t) t := hφ.const_sub (φ x)
    have h2 : HasDerivAt (fun r : ℝ ↦ φ' x * (x - r)) (-φ' x) t := by
      have hs : HasDerivAt (fun r : ℝ ↦ x - r) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      exact (hs.const_mul (φ' x)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun r : ℝ ↦ (x - r) ^ 2) (-2 * (x - t)) t := by
    have hs : HasDerivAt (fun r : ℝ ↦ x - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (x - t)) (x - t) := by
      simpa using hasDerivAt_pow 2 (x - t)
    exact (hp.comp t hs).congr_deriv (by ring)
  have hq : HasDerivAt (fun r : ℝ ↦ (φ x - φ r - φ' x * (x - r)) / (x - r) ^ 2)
      (quadDiffDeriv φ φ' x t) t := by
    refine (hnum.div hden (pow_ne_zero 2 hxt)).congr_deriv ?_
    rw [quadDiffDeriv_def]; field_simp [hxt]; ring
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with r (hr : r ≠ x)
  exact quadDiff_of_ne hr

/-- Pointwise bound away from `x`:
`|quadDiffDeriv φ φ' x t| ≤ 2 * |φ x - φ t| / |x - t|³ + (|φ' x| + |φ' t|) / (x - t)²`. -/
theorem abs_quadDiffDeriv_far_le {φ φ' : ℝ → ℝ} {x t : ℝ} (ht : t ≠ x) :
    |quadDiffDeriv φ φ' x t| ≤
      2 * |φ x - φ t| / |x - t| ^ 3 + (|φ' x| + |φ' t|) / (x - t) ^ 2 := by
  have hxt : x - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have habs_pos : 0 < |x - t| := abs_pos.mpr hxt
  rw [quadDiffDeriv_def, abs_div, abs_pow]
  calc |2 * (φ x - φ t) - (φ' x + φ' t) * (x - t)| / |x - t| ^ 3
      ≤ (|2 * (φ x - φ t)| + |(φ' x + φ' t) * (x - t)|) / |x - t| ^ 3 :=
        div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
    _ = 2 * |φ x - φ t| / |x - t| ^ 3 +
          |φ' x + φ' t| * |x - t| / |x - t| ^ 3 := by
        rw [abs_mul, abs_of_pos two_pos, abs_mul, add_div]
    _ ≤ 2 * |φ x - φ t| / |x - t| ^ 3 +
          (|φ' x| + |φ' t|) * |x - t| / |x - t| ^ 3 := by
        gcongr; exact abs_add_le _ _
    _ = 2 * |φ x - φ t| / |x - t| ^ 3 + (|φ' x| + |φ' t|) / (x - t) ^ 2 := by
        congr 1
        rw [show |x - t| ^ 3 = |x - t| * (x - t) ^ 2 by rw [← sq_abs (x - t)]; ring]
        field_simp [habs_pos.ne']

/-- Second-order Taylor bound for `quadDiff`: if `|φ''| ≤ M₂` on `[a, b]` and
`x, t ∈ [a, b]`, then `|quadDiff φ φ' φ'' x t| ≤ M₂ / 2`. -/
theorem abs_quadDiff_le {φ φ' φ'' : ℝ → ℝ} {a b x t M₂ : ℝ}
    (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) (_hM : 0 ≤ M₂)
    (hφ : ∀ r ∈ Icc a b, HasDerivAt φ (φ' r) r)
    (hφ' : ∀ r ∈ Icc a b, HasDerivAt φ' (φ'' r) r)
    (hbound : ∀ r ∈ Icc a b, |φ'' r| ≤ M₂) :
    |quadDiff φ φ' φ'' x t| ≤ M₂ / 2 := by
  by_cases htx : t = x
  · subst htx
    rw [quadDiff_self, abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hbound t ht) zero_le_two
  · have hsq_pos : 0 < (x - t) ^ 2 := by
      have hne : x - t ≠ 0 := sub_ne_zero.mpr (Ne.symm htx)
      exact sq_pos_of_ne_zero hne
    rw [quadDiff_of_ne htx, abs_div, abs_of_pos hsq_pos]
    have hdiff_φ' : ∀ r ∈ Icc a b, |φ' r - φ' x| ≤ M₂ * |r - x| := by
      intro r hr
      rcases eq_or_ne r x with rfl | hne
      · simp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Icc r x ⊆ Icc a b := Icc_subset_Icc hr.1 hx.2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' hlt
          (fun u hu ↦ (hφ' u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hφ' u (hsub ⟨hu.1.le, hu.2.le⟩))
        have heq : φ' x - φ' r = φ'' c * (x - r) := by
          rw [hslope]; field_simp [(sub_pos.mpr hlt).ne']
        rw [abs_sub_comm, heq, abs_mul, abs_of_pos (sub_pos.mpr hlt),
          abs_of_neg (sub_neg.mpr hlt), show -(r - x) = x - r by ring]
        exact mul_le_mul_of_nonneg_right (hbound c (hsub ⟨hc.1.le, hc.2.le⟩))
          (sub_pos.mpr hlt).le
      · have hsub : Icc x r ⊆ Icc a b := Icc_subset_Icc hx.1 hr.2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' hgt
          (fun u hu ↦ (hφ' u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hφ' u (hsub ⟨hu.1.le, hu.2.le⟩))
        have heq : φ' r - φ' x = φ'' c * (r - x) := by
          rw [hslope]; field_simp [(sub_pos.mpr hgt).ne']
        rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
        exact mul_le_mul_of_nonneg_right (hbound c (hsub ⟨hc.1.le, hc.2.le⟩))
          (sub_pos.mpr hgt).le
    have hrem : |φ t - φ x - φ' x * (t - x)| ≤ (M₂ / 2) * (t - x) ^ 2 := by
      let g : ℝ → ℝ := fun r ↦ φ r - φ x - φ' x * (r - x)
      have hg_deriv : ∀ r ∈ Icc a b, HasDerivAt g (φ' r - φ' x) r := fun r hr ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ φ r - φ x) (φ' r) r := (hφ r hr).sub_const (φ x)
        have h2 : HasDerivAt (fun r : ℝ ↦ φ' x * (r - x)) (φ' x) r := by
          simpa using ((hasDerivAt_id r).sub_const x).const_mul (φ' x)
        exact h1.sub h2
      have hg_x : g x = 0 := by simp [g]
      have haux : ∀ sgn : ℝ, |sgn| = 1 → sgn * g t ≤ (M₂ / 2) * (t - x) ^ 2 := by
        intro sgn hsgn
        let h : ℝ → ℝ := fun r ↦ (M₂ / 2) * (r - x) ^ 2 - sgn * g r
        have hh_x : h x = 0 := by simp [h, hg_x]
        have hh_deriv : ∀ r ∈ Icc a b,
            HasDerivAt h (M₂ * (r - x) - sgn * (φ' r - φ' x)) r := fun r hr ↦ by
          have hp : HasDerivAt (fun r : ℝ ↦ (M₂ / 2) * (r - x) ^ 2) (M₂ * (r - x)) r := by
            have hsq : HasDerivAt (fun r : ℝ ↦ (r - x) ^ 2) (2 * (r - x)) r :=
              (((hasDerivAt_id r).sub_const x).fun_pow 2).congr_deriv (by norm_num)
            exact (hsq.const_mul (M₂ / 2)).congr_deriv (by ring)
          exact hp.sub ((hg_deriv r hr).const_mul sgn)
        have hnn : 0 ≤ h t := by
          rcases lt_or_gt_of_ne htx with hlt | hgt
          · have hsub : Icc t x ⊆ Icc a b := Icc_subset_Icc ht.1 hx.2
            have hanti : AntitoneOn h (Icc t x) := antitoneOn_of_deriv_nonpos (convex_Icc t x)
              (fun r hr ↦ (hh_deriv r (hsub hr)).continuousAt.continuousWithinAt)
              (fun r hr ↦
                (hh_deriv r (hsub (interior_subset hr))).differentiableAt.differentiableWithinAt)
              fun r hr ↦ by
                have hmem : r ∈ Icc a b := hsub (interior_subset hr)
                rw [(hh_deriv r hmem).deriv]
                have hrx : r ≤ x := (interior_subset hr).2
                have h1 := hdiff_φ' r hmem
                rw [abs_of_nonpos (sub_nonpos.mpr hrx), show -(r - x) = x - r by ring] at h1
                have h2 : |sgn * (φ' r - φ' x)| ≤ M₂ * (x - r) := by
                  rw [abs_mul, hsgn, one_mul]; exact h1
                linarith only [(abs_le.mp h2).1]
            have := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
            linarith only [this, hh_x]
          · have hsub : Icc x t ⊆ Icc a b := Icc_subset_Icc hx.1 ht.2
            have hmono : MonotoneOn h (Icc x t) := monotoneOn_of_deriv_nonneg (convex_Icc x t)
              (fun r hr ↦ (hh_deriv r (hsub hr)).continuousAt.continuousWithinAt)
              (fun r hr ↦
                (hh_deriv r (hsub (interior_subset hr))).differentiableAt.differentiableWithinAt)
              fun r hr ↦ by
                have hmem : r ∈ Icc a b := hsub (interior_subset hr)
                rw [(hh_deriv r hmem).deriv]
                have hrx : x ≤ r := (interior_subset hr).1
                have h1 := hdiff_φ' r hmem
                rw [abs_of_nonneg (sub_nonneg.mpr hrx)] at h1
                have h2 : |sgn * (φ' r - φ' x)| ≤ M₂ * (r - x) := by
                  rw [abs_mul, hsgn, one_mul]; exact h1
                linarith only [(abs_le.mp h2).2]
            have := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le
            linarith only [this, hh_x]
        dsimp only [h] at hnn; linarith only [hnn]
      exact abs_le.mpr ⟨by have := haux (-1) (by norm_num); linarith only [this],
        by have := haux 1 (by norm_num); linarith only [this]⟩
    have hnum_eq : |φ x - φ t - φ' x * (x - t)| = |φ t - φ x - φ' x * (t - x)| := by
      rw [show φ x - φ t - φ' x * (x - t) = -(φ t - φ x - φ' x * (t - x)) by ring, abs_neg]
    rw [div_le_iff₀ hsq_pos, hnum_eq, show (x - t) ^ 2 = (t - x) ^ 2 by ring]
    exact hrem

/-- Sharp third-order Taylor bound for `quadDiffDeriv`:
if `|φ'''| ≤ M₃` on `[a, b]` and `x, t ∈ [a, b]` with `t ≠ x`, then
`|quadDiffDeriv φ φ' x t| ≤ M₃ / 6`. -/
theorem abs_quadDiffDeriv_near_le {φ φ' φ'' φ''' : ℝ → ℝ} {a b x t M₃ : ℝ}
    (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) (htx : t ≠ x) (_hM : 0 ≤ M₃)
    (hφ : ∀ r ∈ Icc a b, HasDerivAt φ (φ' r) r)
    (hφ' : ∀ r ∈ Icc a b, HasDerivAt φ' (φ'' r) r)
    (hφ'' : ∀ r ∈ Icc a b, HasDerivAt φ'' (φ''' r) r)
    (hbound : ∀ r ∈ Icc a b, |φ''' r| ≤ M₃) :
    |quadDiffDeriv φ φ' x t| ≤ M₃ / 6 := by
  let H : ℝ → ℝ := fun r ↦ 2 * (φ x - φ r) - (φ' x + φ' r) * (x - r)
  let H' : ℝ → ℝ := fun r ↦ (φ' x - φ' r) - φ'' r * (x - r)
  have hH_x : H x = 0 := by simp [H]
  have hH'_x : H' x = 0 := by simp [H']
  have hH_d : ∀ r ∈ Icc a b, HasDerivAt H (H' r) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * (φ x - φ r)) (-2 * φ' r) r :=
      (((hφ r hr).const_sub (φ x)).const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r : ℝ ↦ (φ' x + φ' r) * (x - r))
        (φ'' r * (x - r) - (φ' x + φ' r)) r := by
      have ha : HasDerivAt (fun r : ℝ ↦ φ' x + φ' r) (φ'' r) r :=
        (hφ' r hr).const_add (φ' x)
      have hb : HasDerivAt (fun r : ℝ ↦ x - r) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub x
      exact (ha.mul hb).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp only [H']; ring)
  have hH'_d : ∀ r ∈ Icc a b, HasDerivAt H' (-φ''' r * (x - r)) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ φ' x - φ' r) (-φ'' r) r :=
      (hφ' r hr).const_sub (φ' x)
    have h2 : HasDerivAt (fun r : ℝ ↦ φ'' r * (x - r)) (φ''' r * (x - r) - φ'' r) r := by
      have hb : HasDerivAt (fun r : ℝ ↦ x - r) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub x
      exact ((hφ'' r hr).mul hb).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hH'_bnd : ∀ r ∈ Icc a b, |H' r| ≤ (M₃ / 2) * (r - x) ^ 2 := by
    intro r hr
    by_cases hrx : r = x
    · subst hrx; simp [hH'_x]
    have haux : ∀ sgn : ℝ, |sgn| = 1 → sgn * H' r ≤ (M₃ / 2) * (r - x) ^ 2 := by
      intro sgn hsgn
      let f : ℝ → ℝ := fun u ↦ (M₃ / 2) * (u - x) ^ 2 - sgn * H' u
      have hf_x : f x = 0 := by simp [f, hH'_x]
      have hf_d : ∀ u ∈ Icc a b, HasDerivAt f (M₃ * (u - x) + sgn * φ''' u * (x - u)) u :=
        fun u hu ↦ by
          have hp : HasDerivAt (fun u : ℝ ↦ (M₃ / 2) * (u - x) ^ 2) (M₃ * (u - x)) u := by
            have hsq : HasDerivAt (fun u : ℝ ↦ (u - x) ^ 2) (2 * (u - x)) u :=
              (((hasDerivAt_id u).sub_const x).fun_pow 2).congr_deriv (by norm_num)
            exact (hsq.const_mul (M₃ / 2)).congr_deriv (by ring)
          exact (hp.sub ((hH'_d u hu).const_mul sgn)).congr_deriv (by ring)
      have hnn : 0 ≤ f r := by
        rcases lt_or_gt_of_ne hrx with hlt | hgt
        · have hsub : Icc r x ⊆ Icc a b := Icc_subset_Icc hr.1 hx.2
          have hanti := antitoneOn_of_deriv_nonpos (convex_Icc r x)
            (fun u hu ↦ (hf_d u (hsub hu)).continuousAt.continuousWithinAt)
            (fun u hu ↦
              (hf_d u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt)
            fun u hu ↦ by
              have hmem := hsub (interior_subset hu)
              rw [(hf_d u hmem).deriv]
              have hux : 0 ≤ x - u := sub_nonneg.mpr (interior_subset hu).2
              have h1 : |sgn * φ''' u| ≤ M₃ := by
                rw [abs_mul, hsgn, one_mul]; exact hbound u hmem
              have h2 : sgn * φ''' u * (x - u) ≤ M₃ * (x - u) :=
                mul_le_mul_of_nonneg_right (abs_le.mp h1).2 hux
              linarith only [h2]
          have := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
          linarith only [this, hf_x]
        · have hsub : Icc x r ⊆ Icc a b := Icc_subset_Icc hx.1 hr.2
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x r)
            (fun u hu ↦ (hf_d u (hsub hu)).continuousAt.continuousWithinAt)
            (fun u hu ↦
              (hf_d u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt)
            fun u hu ↦ by
              have hmem := hsub (interior_subset hu)
              rw [(hf_d u hmem).deriv]
              have hux : 0 ≤ u - x := sub_nonneg.mpr (interior_subset hu).1
              have h1 : |sgn * φ''' u| ≤ M₃ := by
                rw [abs_mul, hsgn, one_mul]; exact hbound u hmem
              have h2 : sgn * φ''' u * (u - x) ≤ M₃ * (u - x) :=
                mul_le_mul_of_nonneg_right (abs_le.mp h1).2 hux
              have hrew : sgn * φ''' u * (x - u) = -(sgn * φ''' u * (u - x)) := by ring
              linarith only [h2, hrew]
          have := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le
          linarith only [this, hf_x]
      dsimp only [f] at hnn; linarith only [hnn]
    exact abs_le.mpr ⟨by have := haux (-1) (by norm_num); linarith only [this],
      by have := haux 1 (by norm_num); linarith only [this]⟩
  have hH_bnd : |H t| ≤ (M₃ / 6) * |x - t| ^ 3 := by
    rcases lt_or_gt_of_ne htx with hlt | hgt
    · have hsub : Icc t x ⊆ Icc a b := Icc_subset_Icc ht.1 hx.2
      have haux : ∀ sgn : ℝ, |sgn| = 1 → sgn * H t ≤ (M₃ / 6) * (x - t) ^ 3 := by
        intro sgn hsgn
        let f : ℝ → ℝ := fun u ↦ (M₃ / 6) * (x - u) ^ 3 - sgn * H u
        have hf_x : f x = 0 := by simp [f, hH_x]
        have hf_d : ∀ u ∈ Icc a b, HasDerivAt f (-(M₃ / 2) * (x - u) ^ 2 - sgn * H' u) u :=
          fun u hu ↦ by
            have hs : HasDerivAt (fun u : ℝ ↦ x - u) (-1) u := by
              simpa using (hasDerivAt_id u).const_sub x
            have hp : HasDerivAt (fun u : ℝ ↦ (M₃ / 6) * (x - u) ^ 3)
                (-(M₃ / 2) * (x - u) ^ 2) u := by
              have h3 := (hasDerivAt_pow 3 (x - u)).comp u hs
              exact (h3.const_mul (M₃ / 6)).congr_deriv (by ring)
            exact hp.sub ((hH_d u hu).const_mul sgn)
        have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t x)
          (fun u hu ↦ (hf_d u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦
            (hf_d u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            have hmem := hsub (interior_subset hu)
            rw [(hf_d u hmem).deriv]
            have h1 : |sgn * H' u| ≤ (M₃ / 2) * (u - x) ^ 2 := by
              rw [abs_mul, hsgn, one_mul]; exact hH'_bnd u hmem
            rw [show (u - x) ^ 2 = (x - u) ^ 2 by ring] at h1
            linarith only [(abs_le.mp h1).1]
        have := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
        dsimp only [f] at this; linarith only [this, hf_x]
      rw [abs_of_pos (sub_pos.mpr hlt)]
      exact abs_le.mpr ⟨by have := haux (-1) (by norm_num); linarith only [this],
        by have := haux 1 (by norm_num); linarith only [this]⟩
    · have hsub : Icc x t ⊆ Icc a b := Icc_subset_Icc hx.1 ht.2
      have haux : ∀ sgn : ℝ, |sgn| = 1 → sgn * H t ≤ (M₃ / 6) * (t - x) ^ 3 := by
        intro sgn hsgn
        let f : ℝ → ℝ := fun u ↦ (M₃ / 6) * (u - x) ^ 3 - sgn * H u
        have hf_x : f x = 0 := by simp [f, hH_x]
        have hf_d : ∀ u ∈ Icc a b, HasDerivAt f ((M₃ / 2) * (u - x) ^ 2 - sgn * H' u) u :=
          fun u hu ↦ by
            have hp : HasDerivAt (fun u : ℝ ↦ (M₃ / 6) * (u - x) ^ 3)
                ((M₃ / 2) * (u - x) ^ 2) u := by
              have h3 := (hasDerivAt_pow 3 (u - x)).comp u ((hasDerivAt_id u).sub_const x)
              exact (h3.const_mul (M₃ / 6)).congr_deriv (by ring)
            exact hp.sub ((hH_d u hu).const_mul sgn)
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x t)
          (fun u hu ↦ (hf_d u (hsub hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦
            (hf_d u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            have hmem := hsub (interior_subset hu)
            rw [(hf_d u hmem).deriv]
            have h1 : |sgn * H' u| ≤ (M₃ / 2) * (u - x) ^ 2 := by
              rw [abs_mul, hsgn, one_mul]; exact hH'_bnd u hmem
            linarith only [(abs_le.mp h1).2]
        have := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le
        dsimp only [f] at this; linarith only [this, hf_x]
      rw [abs_of_neg (sub_neg.mpr hgt), show -(x - t) = t - x by ring]
      exact abs_le.mpr ⟨by have := haux (-1) (by norm_num); linarith only [this],
        by have := haux 1 (by norm_num); linarith only [this]⟩
  rw [quadDiffDeriv_def, abs_div, abs_pow]
  have habs_pos : 0 < |x - t| ^ 3 := pow_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm htx))) 3
  exact (div_le_iff₀ habs_pos).mpr hH_bnd

/-- Continuous limit of `quadDiff` at `t = x`:
`|quadDiff φ φ' φ'' x t - (-φ'' x / 2)| ≤ (M₃ / 6) * |t - x|` for `x, t ∈ [a, b]`. -/
theorem abs_quadDiff_sub_self_le {φ φ' φ'' φ''' : ℝ → ℝ} {a b x t M₃ : ℝ}
    (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) (_hM : 0 ≤ M₃)
    (hφ : ∀ r ∈ Icc a b, HasDerivAt φ (φ' r) r)
    (hφ' : ∀ r ∈ Icc a b, HasDerivAt φ' (φ'' r) r)
    (hφ'' : ∀ r ∈ Icc a b, HasDerivAt φ'' (φ''' r) r)
    (hbound : ∀ r ∈ Icc a b, |φ''' r| ≤ M₃) :
    |quadDiff φ φ' φ'' x t - quadDiff φ φ' φ'' x x| ≤ (M₃ / 6) * |t - x| := by
  by_cases htx : t = x
  · subst htx; simp
  · rw [quadDiff_of_ne htx, quadDiff_self]
    have hrew : (φ x - φ t - φ' x * (x - t)) / (x - t) ^ 2 - -φ'' x / 2 =
        (φ x - φ t - φ' x * (x - t) + (1 / 2) * φ'' x * (x - t) ^ 2) / (x - t) ^ 2 := by
      have hne : x - t ≠ 0 := sub_ne_zero.mpr (Ne.symm htx)
      field_simp [hne]; ring
    rw [hrew, abs_div, show |(x - t) ^ 2| = (x - t) ^ 2 by exact abs_of_nonneg (sq_nonneg _)]
    let R : ℝ → ℝ := fun r ↦ φ x - φ r - φ' x * (x - r) + (1 / 2) * φ'' x * (x - r) ^ 2
    let R' : ℝ → ℝ := fun r ↦ φ' x - φ' r - φ'' x * (x - r)
    have hR_x : R x = 0 := by simp [R]
    have hR'_x : R' x = 0 := by simp [R']
    have hR_d : ∀ r ∈ Icc a b, HasDerivAt R (R' r) r := fun r hr ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ φ x - φ r) (-φ' r) r := (hφ r hr).const_sub (φ x)
      have h2 : HasDerivAt (fun r : ℝ ↦ φ' x * (x - r)) (-φ' x) r := by
        have hs : HasDerivAt (fun r : ℝ ↦ x - r) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub x
        exact (hs.const_mul (φ' x)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun r : ℝ ↦ (1 / 2) * φ'' x * (x - r) ^ 2)
          (-(φ'' x * (x - r))) r := by
        have hs : HasDerivAt (fun r : ℝ ↦ x - r) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub x
        have hsq := (hasDerivAt_pow 2 (x - r)).comp r hs
        exact (hsq.const_mul ((1 / 2) * φ'' x)).congr_deriv (by ring)
      exact ((h1.sub h2).add h3).congr_deriv (by dsimp only [R']; ring)
    have hR'_d : ∀ r ∈ Icc a b, HasDerivAt R' (φ'' x - φ'' r) r := fun r hr ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ φ' x - φ' r) (-φ'' r) r :=
        (hφ' r hr).const_sub (φ' x)
      have h2 : HasDerivAt (fun r : ℝ ↦ φ'' x * (x - r)) (-φ'' x) r := by
        have hs : HasDerivAt (fun r : ℝ ↦ x - r) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub x
        exact (hs.const_mul (φ'' x)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hdiff2 : ∀ r ∈ Icc a b, |φ'' x - φ'' r| ≤ M₃ * |r - x| := by
      intro r hr
      have hd : ∀ u ∈ Icc a b, HasDerivWithinAt φ'' (φ''' u) (Icc a b) u := fun u hu ↦
        (hφ'' u hu).hasDerivWithinAt
      have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        hd (fun u hu ↦ by simpa [Real.norm_eq_abs] using hbound u hu) hx hr
      simpa [Real.norm_eq_abs, abs_sub_comm] using hle
    have hR'_bnd : ∀ r ∈ Icc a b, |R' r| ≤ (M₃ / 2) * (r - x) ^ 2 := by
      intro r hr
      by_cases hrx : r = x
      · subst hrx; simp [hR'_x]
      have haux : ∀ sgn : ℝ, |sgn| = 1 → sgn * R' r ≤ (M₃ / 2) * (r - x) ^ 2 := by
        intro sgn hsgn
        let f : ℝ → ℝ := fun u ↦ (M₃ / 2) * (u - x) ^ 2 - sgn * R' u
        have hf_x : f x = 0 := by simp [f, hR'_x]
        have hf_d : ∀ u ∈ Icc a b, HasDerivAt f (M₃ * (u - x) - sgn * (φ'' x - φ'' u)) u :=
          fun u hu ↦ by
            have hp := ((hasDerivAt_pow 2 (u - x)).comp u ((hasDerivAt_id u).sub_const x))
              |>.const_mul (M₃ / 2)
            exact (hp.congr_deriv (by ring)).sub ((hR'_d u hu).const_mul sgn)
        have hnn : 0 ≤ f r := by
          rcases lt_or_gt_of_ne hrx with hlt | hgt
          · have hsub : Icc r x ⊆ Icc a b := Icc_subset_Icc hr.1 hx.2
            have hanti := antitoneOn_of_deriv_nonpos (convex_Icc r x)
              (fun u hu ↦ (hf_d u (hsub hu)).continuousAt.continuousWithinAt)
              (fun u hu ↦
                (hf_d u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt)
              fun u hu ↦ by
                have hmem := hsub (interior_subset hu)
                rw [(hf_d u hmem).deriv]
                have h1 : |sgn * (φ'' x - φ'' u)| ≤ M₃ * (x - u) := by
                  rw [abs_mul, hsgn, one_mul]
                  have hle := hdiff2 u hmem
                  rw [abs_of_nonpos (sub_nonpos.mpr (interior_subset hu).2),
                    show -(u - x) = x - u by ring] at hle
                  exact hle
                linarith only [(abs_le.mp h1).1]
            have := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
            linarith only [this, hf_x]
          · have hsub : Icc x r ⊆ Icc a b := Icc_subset_Icc hx.1 hr.2
            have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x r)
              (fun u hu ↦ (hf_d u (hsub hu)).continuousAt.continuousWithinAt)
              (fun u hu ↦
                (hf_d u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt)
              fun u hu ↦ by
                have hmem := hsub (interior_subset hu)
                rw [(hf_d u hmem).deriv]
                have h1 : |sgn * (φ'' x - φ'' u)| ≤ M₃ * (u - x) := by
                  rw [abs_mul, hsgn, one_mul]
                  simpa [abs_of_nonneg (sub_nonneg.mpr (interior_subset hu).1)] using hdiff2 u hmem
                linarith only [(abs_le.mp h1).2]
            have := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le
            linarith only [this, hf_x]
        dsimp only [f] at hnn; linarith only [hnn]
      exact abs_le.mpr ⟨by have := haux (-1) (by norm_num); linarith only [this],
        by have := haux 1 (by norm_num); linarith only [this]⟩
    have hR_bnd : |R t| ≤ (M₃ / 6) * |t - x| ^ 3 := by
      rcases lt_or_gt_of_ne htx with hlt | hgt
      · have hsub : Icc t x ⊆ Icc a b := Icc_subset_Icc ht.1 hx.2
        have haux : ∀ sgn : ℝ, |sgn| = 1 → sgn * R t ≤ (M₃ / 6) * (x - t) ^ 3 := by
          intro sgn hsgn
          let f : ℝ → ℝ := fun u ↦ (M₃ / 6) * (x - u) ^ 3 - sgn * R u
          have hf_x : f x = 0 := by simp [f, hR_x]
          have hf_d : ∀ u ∈ Icc a b, HasDerivAt f (-(M₃ / 2) * (x - u) ^ 2 - sgn * R' u) u :=
            fun u hu ↦ by
              have hs : HasDerivAt (fun u : ℝ ↦ x - u) (-1) u := by
                simpa using (hasDerivAt_id u).const_sub x
              have hp := ((hasDerivAt_pow 3 (x - u)).comp u hs).const_mul (M₃ / 6)
              exact (hp.congr_deriv (by ring)).sub ((hR_d u hu).const_mul sgn)
          have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t x)
            (fun u hu ↦ (hf_d u (hsub hu)).continuousAt.continuousWithinAt)
            (fun u hu ↦
              (hf_d u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt)
            fun u hu ↦ by
              have hmem := hsub (interior_subset hu)
              rw [(hf_d u hmem).deriv]
              have h1 : |sgn * R' u| ≤ (M₃ / 2) * (x - u) ^ 2 := by
                rw [abs_mul, hsgn, one_mul, show (x - u) ^ 2 = (u - x) ^ 2 by ring]
                exact hR'_bnd u hmem
              linarith only [(abs_le.mp h1).1]
          have := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
          dsimp only [f] at this; linarith only [this, hf_x]
        rw [abs_of_neg (sub_neg.mpr hlt), show -(t - x) = x - t by ring]
        exact abs_le.mpr ⟨by have := haux (-1) (by norm_num); linarith only [this],
          by have := haux 1 (by norm_num); linarith only [this]⟩
      · have hsub : Icc x t ⊆ Icc a b := Icc_subset_Icc hx.1 ht.2
        have haux : ∀ sgn : ℝ, |sgn| = 1 → sgn * R t ≤ (M₃ / 6) * (t - x) ^ 3 := by
          intro sgn hsgn
          let f : ℝ → ℝ := fun u ↦ (M₃ / 6) * (u - x) ^ 3 - sgn * R u
          have hf_x : f x = 0 := by simp [f, hR_x]
          have hf_d : ∀ u ∈ Icc a b, HasDerivAt f ((M₃ / 2) * (u - x) ^ 2 - sgn * R' u) u :=
            fun u hu ↦ by
              have hp := ((hasDerivAt_pow 3 (u - x)).comp u ((hasDerivAt_id u).sub_const x))
                |>.const_mul (M₃ / 6)
              exact (hp.congr_deriv (by ring)).sub ((hR_d u hu).const_mul sgn)
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x t)
            (fun u hu ↦ (hf_d u (hsub hu)).continuousAt.continuousWithinAt)
            (fun u hu ↦
              (hf_d u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt)
            fun u hu ↦ by
              have hmem := hsub (interior_subset hu)
              rw [(hf_d u hmem).deriv]
              have h1 : |sgn * R' u| ≤ (M₃ / 2) * (u - x) ^ 2 := by
                rw [abs_mul, hsgn, one_mul]; exact hR'_bnd u hmem
              linarith only [(abs_le.mp h1).2]
          have := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le
          dsimp only [f] at this; linarith only [this, hf_x]
        rw [abs_of_pos (sub_pos.mpr hgt)]
        exact abs_le.mpr ⟨by have := haux (-1) (by norm_num); linarith only [this],
          by have := haux 1 (by norm_num); linarith only [this]⟩
    have hsq_pos : 0 < (x - t) ^ 2 :=
      by simpa [sq_abs] using sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm htx)))
    rw [div_le_iff₀ hsq_pos]
    calc |R t| ≤ (M₃ / 6) * |t - x| ^ 3 := hR_bnd
      _ = (M₃ / 6) * |t - x| * (x - t) ^ 2 := by
          rw [show (x - t) ^ 2 = |t - x| ^ 2 by rw [sq_abs, show (x - t) ^ 2 = (t - x) ^ 2 by ring]]
          ring

/-- Lipschitz bound for `quadDiff` on `[a, b]` containing `x`:
`|quadDiff φ φ' φ'' x u - quadDiff φ φ' φ'' x v| ≤ (M₃ / 6) * |u - v|`. -/
theorem abs_quadDiff_sub_near_le {φ φ' φ'' φ''' : ℝ → ℝ} {a b x u v M₃ : ℝ}
    (hx : x ∈ Icc a b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hM : 0 ≤ M₃)
    (hφ : ∀ r ∈ Icc a b, HasDerivAt φ (φ' r) r)
    (hφ' : ∀ r ∈ Icc a b, HasDerivAt φ' (φ'' r) r)
    (hφ'' : ∀ r ∈ Icc a b, HasDerivAt φ'' (φ''' r) r)
    (hbound : ∀ r ∈ Icc a b, |φ''' r| ≤ M₃) :
    |quadDiff φ φ' φ'' x u - quadDiff φ φ' φ'' x v| ≤ (M₃ / 6) * |u - v| := by
  let q := quadDiff φ φ' φ'' x
  have hsame : ∀ s t : ℝ, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      (t ≤ x ∨ x ≤ s) → |q s - q t| ≤ (M₃ / 6) * (t - s) := by
    intro s t hs ht hst hside
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · have hcont : ContinuousOn q (Icc s t) := by
        intro r hr
        by_cases hrx : r = x
        · subst hrx
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          refine ⟨ε / (M₃ / 6 + 1), div_pos hε (by positivity), fun w hw hdw ↦ ?_⟩
          have hmem : w ∈ Icc a b := ⟨hs.1.trans hw.1, hw.2.trans ht.2⟩
          have h1 := abs_quadDiff_sub_self_le hx hmem hM hφ hφ' hφ'' hbound
          rw [Real.dist_eq] at hdw ⊢
          calc |q w - q r| ≤ (M₃ / 6) * |w - r| := h1
            _ ≤ (M₃ / 6) * (ε / (M₃ / 6 + 1)) := by
                exact mul_le_mul_of_nonneg_left hdw.le (by positivity)
            _ < (M₃ / 6 + 1) * (ε / (M₃ / 6 + 1)) := by
                have hpos : 0 < ε / (M₃ / 6 + 1) := div_pos hε (by positivity)
                nlinarith only [hpos]
            _ = ε := mul_div_cancel₀ _ (by positivity)
        · exact (hasDerivAt_quadDiff hrx
            (hφ r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)).continuousAt.continuousWithinAt
      have hderiv : ∀ r ∈ Ioo s t, HasDerivAt q (quadDiffDeriv φ φ' x r) r := fun r hr ↦ by
        have hrx : r ≠ x := by rcases hside with h | h <;> linarith only [hr.1, hr.2, h]
        exact hasDerivAt_quadDiff hrx (hφ r ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩)
      have hbd : ∀ r ∈ Ioo s t, ‖quadDiffDeriv φ φ' x r‖ ≤ M₃ / 6 := fun r hr ↦ by
        have hrx : r ≠ x := by rcases hside with h | h <;> linarith only [hr.1, hr.2, h]
        simpa [Real.norm_eq_abs] using abs_quadDiffDeriv_near_le hx
          ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩ hrx hM hφ hφ' hφ'' hbound
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q (quadDiffDeriv φ φ' x) hlt
        hcont hderiv
      have hc_bnd := hbd c hc
      rw [Real.norm_eq_abs] at hc_bnd
      have hdiff_eq : q t - q s = quadDiffDeriv φ φ' x c * (t - s) := by
        rw [hslope]; field_simp [(sub_pos.mpr hlt).ne']
      rw [abs_sub_comm, hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hc_bnd (sub_pos.mpr hlt).le
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (q u), abs_sub_comm u v]
    exact this hv hu (le_of_not_ge huv)
  rcases le_total v x with hvx | hxv
  · rw [abs_of_nonpos (sub_nonpos.mpr huv), show -(u - v) = v - u by ring]
    exact hsame u v hu hv huv (Or.inl hvx)
  · rcases le_total x u with hxu | hux
    · rw [abs_of_nonpos (sub_nonpos.mpr huv), show -(u - v) = v - u by ring]
      exact hsame u v hu hv huv (Or.inr hxu)
    · have h1 := hsame u x hu hx hux (Or.inl le_rfl)
      have h2 := hsame x v hx hv hxv (Or.inr le_rfl)
      rw [abs_of_nonpos (sub_nonpos.mpr huv), show -(u - v) = v - u by ring]
      calc |q u - q v| = |(q u - q x) + (q x - q v)| := by ring_nf
        _ ≤ |q u - q x| + |q x - q v| := abs_add_le _ _
        _ ≤ (M₃ / 6) * (x - u) + (M₃ / 6) * (v - x) := add_le_add h1 h2
        _ = (M₃ / 6) * (v - u) := by ring

/-! ### 2. Interior quantile-cell Riemann-sum splitting -/

/-- For any `s ∈ (-2, 2)`, there is a quantile cell index `m : Fin N` such that
`semicircleCell N m ≤ s < semicircleCell N (m + 1)`. -/
theorem exists_interior_cell_bracket {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ Ioo (-2 : ℝ) 2) :
    ∃ m : Fin N, semicircleCell N m.val ≤ s ∧ s < semicircleCell N (m.val + 1) := by
  let I_s := Finset.univ.filter fun m : Fin N ↦ semicircleCell N (m.val + 1) ≤ s
  set k := I_s.card with hk_def
  have hmono : ∀ a b : Fin N, a ≤ b → b ∈ I_s → a ∈ I_s := fun a b hab hb ↦ by
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _,
      (semicircleCell_le_of_le hN (Nat.add_le_add_right hab 1) b.isLt).trans hb.2⟩
  have hI_eq : ∀ m : Fin N, m ∈ I_s ↔ m.val < k := by
    intro m; constructor
    · intro hm
      have hsub : (Finset.univ.filter fun j : Fin N ↦ j.val ≤ m.val) ⊆ I_s := fun j hj ↦
        hmono j m (Finset.mem_filter.mp hj).2 hm
      have hc : (Finset.univ.filter fun j : Fin N ↦ j.val ≤ m.val).card = m.val + 1 := by
        have : (Finset.univ.filter fun j : Fin N ↦ j.val ≤ m.val).image Fin.val =
            Finset.range (m.val + 1) := by
          ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; omega
          · intro hn; exact ⟨⟨n, by have := m.isLt; omega⟩, by dsimp; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
      have := Finset.card_le_card hsub; omega
    · intro hm; by_contra hm_not
      have hsub : I_s ⊆ Finset.univ.filter fun j : Fin N ↦ j.val < m.val := by
        intro j hj; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge; exact hm_not (hmono m j hge hj)
      have hc : (Finset.univ.filter fun j : Fin N ↦ j.val < m.val).card = m.val := by
        have : (Finset.univ.filter fun j : Fin N ↦ j.val < m.val).image Fin.val =
            Finset.range m.val := by
          ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hn; exact ⟨⟨n, by have := m.isLt; omega⟩, hn, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
      have := Finset.card_le_card hsub; omega
  have hk_lt : k < N := by
    by_contra hge; push Not at hge
    have hkN : k = N := le_antisymm (by simpa [hk_def] using Finset.card_le_univ I_s) hge
    have hlast : (⟨N - 1, by omega⟩ : Fin N) ∈ I_s := (hI_eq _).mpr (by dsimp; omega)
    have h2 := (Finset.mem_filter.mp hlast).2
    have hN1 : (N - 1) + 1 = N := by omega
    rw [hN1, semicircleCell_self hN] at h2; linarith only [h2, hs.2]
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · dsimp only
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, semicircleCell_zero]; exact hs.1.le
    · have hm : (⟨k - 1, by omega⟩ : Fin N) ∈ I_s := (hI_eq _).mpr (by dsimp; omega)
      have h1 := (Finset.mem_filter.mp hm).2
      have heq : (k - 1) + 1 = k := by omega
      rwa [heq] at h1
  · by_contra hle; push Not at hle
    have hm : (⟨k, hk_lt⟩ : Fin N) ∈ I_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have := (hI_eq ⟨k, hk_lt⟩).mp hm; dsimp at this; omega

/-- General interior quantile-cell Riemann-sum error bound on `[s_L, s_R]`.
With `I_in = {m : Fin N | s_L < q_m ∧ q_{m+1} ≤ s_R}` and
`S_in = {m : Fin N | s_L < z m ∧ z m < s_R}`, decomposes
`|∑ m ∈ S_in.erase k, f (z m) - N * ∫_{s_L}^{s_R} f t * ρ t|` into matched cells, omitted
cell `k`, symmetric-difference boundary cells, and the two partial edge cells. -/
theorem riemann_int_split_le {N : ℕ} (hN : 1 ≤ N) {s_L s_R : ℝ}
    (hLR : s_L < s_R) (z : Fin N → ℝ) (k : Fin N)
    {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable (fun t ↦ f t * stdSemicircleDensity t) volume s_L s_R)
    {M_L M_R : ℝ} (hML_nn : 0 ≤ M_L) (hMR_nn : 0 ≤ M_R)
    (m_L m_R : Fin N)
    (hmL : semicircleCell N m_L.val ≤ s_L ∧ s_L < semicircleCell N (m_L.val + 1))
    (hmR : semicircleCell N m_R.val ≤ s_R ∧ s_R < semicircleCell N (m_R.val + 1))
    (hmLR : m_L.val + 1 ≤ m_R.val)
    (hML : ∀ t ∈ Icc s_L (semicircleCell N (m_L.val + 1)), |f t| ≤ M_L)
    (hMR : ∀ t ∈ Icc (semicircleCell N m_R.val) s_R, |f t| ≤ M_R) :
    let S_in := Finset.univ.filter fun m : Fin N ↦ s_L < z m ∧ z m < s_R
    let I_in := Finset.univ.filter fun m : Fin N ↦
      s_L < semicircleCell N m.val ∧ semicircleCell N (m.val + 1) ≤ s_R
    let F := fun t ↦ f t * stdSemicircleDensity t
    |∑ m ∈ S_in.erase k, f (z m) - (N : ℝ) * ∫ t in s_L..s_R, F t| ≤
      (∑ m ∈ (S_in ∩ I_in).erase k,
        |f (z m) - (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t|) +
      (if k ∈ I_in then
        (N : ℝ) * |∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t| else 0) +
      (∑ m ∈ (S_in \ I_in).erase k, |f (z m)|) +
      (∑ m ∈ (I_in \ S_in).erase k,
        (N : ℝ) * |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t|) +
      M_L + M_R := by
  intro S_in I_in F
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqL_le_qR : semicircleCell N (m_L.val + 1) ≤ semicircleCell N m_R.val :=
    semicircleCell_le_of_le hN hmLR m_R.isLt.le
  have hI_eq : ∀ m : Fin N, m ∈ I_in ↔ m_L.val + 1 ≤ m.val ∧ m.val < m_R.val := by
    intro m; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have hle : m.val ≤ m_L.val := by omega
        have := semicircleCell_le_of_le hN hle m_L.isLt.le
        linarith only [this, hmL.1, h1]
      · by_contra hge; push Not at hge
        have := semicircleCell_le_of_le hN (Nat.add_le_add_right hge 1) m.isLt
        linarith only [this, hmR.2, h2]
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_lt_of_le hmL.2 (semicircleCell_le_of_le hN h1 m.isLt.le),
        (semicircleCell_le_of_le hN h2 m_R.isLt.le).trans hmR.1⟩
  have hsum_cells : ∑ m ∈ I_in,
      ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t =
      ∫ t in semicircleCell N (m_L.val + 1)..semicircleCell N m_R.val, F t := by
    have himg : I_in.image Fin.val = Finset.Ico (m_L.val + 1) m_R.val := by
      ext n; simp only [Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact (hI_eq m).mp hm
      · rintro ⟨h1, h2⟩
        exact ⟨⟨n, lt_trans h2 m_R.isLt⟩, (hI_eq _).mpr ⟨h1, h2⟩, rfl⟩
    rw [← Finset.sum_image
        (f := fun n ↦ ∫ t in semicircleCell N n..semicircleCell N (n + 1), F t)
        (g := Fin.val) (fun x _ y _ hxy ↦ Fin.ext hxy), himg]
    refine intervalIntegral.sum_integral_adjacent_intervals_Ico hmLR fun n hn ↦ ?_
    have hmn : n + 1 ≤ N := by have hn2 := hn.2; have := m_R.isLt; omega
    refine hf_int.mono_set ?_
    rw [uIcc_of_le (semicircleCell_le_of_le hN (Nat.le_succ n) hmn), uIcc_of_le hLR.le]
    exact Icc_subset_Icc
      (hmL.2.le.trans (semicircleCell_le_of_le hN hn.1 (by omega)))
      ((semicircleCell_le_of_le hN hn.2 m_R.isLt.le).trans hmR.1)
  have hiL : IntervalIntegrable F volume s_L (semicircleCell N (m_L.val + 1)) :=
    hf_int.mono_set (by
      rw [uIcc_of_le hmL.2.le, uIcc_of_le hLR.le]
      exact Icc_subset_Icc le_rfl (hqL_le_qR.trans hmR.1))
  have hiM : IntervalIntegrable F volume (semicircleCell N (m_L.val + 1))
      (semicircleCell N m_R.val) :=
    hf_int.mono_set (by
      rw [uIcc_of_le hqL_le_qR, uIcc_of_le hLR.le]
      exact Icc_subset_Icc hmL.2.le hmR.1)
  have hiR : IntervalIntegrable F volume (semicircleCell N m_R.val) s_R :=
    hf_int.mono_set (by
      rw [uIcc_of_le hmR.1, uIcc_of_le hLR.le]
      exact Icc_subset_Icc (hmL.2.le.trans hqL_le_qR) le_rfl)
  have hint_split : ∫ t in s_L..s_R, F t =
      (∫ t in s_L..semicircleCell N (m_L.val + 1), F t) +
      (∑ m ∈ I_in, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) +
      (∫ t in semicircleCell N m_R.val..s_R, F t) := by
    rw [hsum_cells]
    have h1 := intervalIntegral.integral_add_adjacent_intervals hiL hiM
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hiL.trans hiM) hiR
    linarith only [h1, h2]
  have hS_split : ∑ m ∈ S_in.erase k, f (z m) =
      (∑ m ∈ (S_in ∩ I_in).erase k, f (z m)) + ∑ m ∈ (S_in \ I_in).erase k, f (z m) := by
    have hdisj : Disjoint ((S_in ∩ I_in).erase k) ((S_in \ I_in).erase k) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        rw [Finset.mem_erase, Finset.mem_inter] at h1
        rw [Finset.mem_erase, Finset.mem_sdiff] at h2
        exact h2.2.2 h1.2.2
    rw [← Finset.sum_union hdisj]
    congr 1; ext m
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hI_split : ∑ m ∈ I_in, (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t =
      (∑ m ∈ (S_in ∩ I_in).erase k, (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) +
      (∑ m ∈ (I_in \ S_in).erase k, (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) +
      (if k ∈ I_in then (N : ℝ) *
        ∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t else 0) := by
    have h1 : ∑ m ∈ I_in, (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t =
        (∑ m ∈ I_in.erase k, (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) +
        (if k ∈ I_in then (N : ℝ) *
          ∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t else 0) := by
      split_ifs with hk
      · rw [add_comm]
        exact (Finset.add_sum_erase I_in (fun m ↦ (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) hk).symm
      · rw [Finset.erase_eq_of_notMem hk, add_zero]
    rw [h1]
    congr 1
    have hdisj : Disjoint ((S_in ∩ I_in).erase k) ((I_in \ S_in).erase k) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        rw [Finset.mem_erase, Finset.mem_inter] at h1
        rw [Finset.mem_erase, Finset.mem_sdiff] at h2
        exact h2.2.2 h1.2.1
    rw [← Finset.sum_union hdisj]
    congr 1; ext m
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hrem_L : (N : ℝ) * |∫ t in s_L..semicircleCell N (m_L.val + 1), F t| ≤ M_L := by
    have h1 : |∫ t in s_L..semicircleCell N (m_L.val + 1), F t| ≤
        ∫ t in s_L..semicircleCell N (m_L.val + 1), M_L * stdSemicircleDensity t := by
      calc |∫ t in s_L..semicircleCell N (m_L.val + 1), F t|
          ≤ ∫ t in s_L..semicircleCell N (m_L.val + 1), |F t| :=
            intervalIntegral.abs_integral_le_integral_abs hmL.2.le
        _ ≤ ∫ t in s_L..semicircleCell N (m_L.val + 1), M_L * stdSemicircleDensity t := by
            refine intervalIntegral.integral_mono_on hmL.2.le hiL.abs
              ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul M_L)
              fun t ht ↦ ?_
            dsimp only [F]; rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t)]
            exact mul_le_mul_of_nonneg_right (hML t ht) (stdSemicircleDensity_nonneg t)
    have h2 : ∫ t in s_L..semicircleCell N (m_L.val + 1), stdSemicircleDensity t ≤
        1 / (N : ℝ) := by
      rw [← integral_stdSemicircleDensity_cell m_L]
      have ha : IntervalIntegrable stdSemicircleDensity volume (semicircleCell N m_L.val) s_L :=
        continuous_stdSemicircleDensity.intervalIntegrable _ _
      have hb : IntervalIntegrable stdSemicircleDensity volume s_L
          (semicircleCell N (m_L.val + 1)) :=
        continuous_stdSemicircleDensity.intervalIntegrable _ _
      have hadd := intervalIntegral.integral_add_adjacent_intervals ha hb
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hmL.1
        fun t _ ↦ stdSemicircleDensity_nonneg t
      linarith only [hadd, hnn]
    rw [intervalIntegral.integral_const_mul] at h1
    calc (N : ℝ) * |∫ t in s_L..semicircleCell N (m_L.val + 1), F t|
        ≤ (N : ℝ) * (M_L * (1 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hML_nn)) hN_pos.le
      _ = M_L := by field_simp [hN_pos.ne']
  have hrem_R : (N : ℝ) * |∫ t in semicircleCell N m_R.val..s_R, F t| ≤ M_R := by
    have h1 : |∫ t in semicircleCell N m_R.val..s_R, F t| ≤
        ∫ t in semicircleCell N m_R.val..s_R, M_R * stdSemicircleDensity t := by
      calc |∫ t in semicircleCell N m_R.val..s_R, F t|
          ≤ ∫ t in semicircleCell N m_R.val..s_R, |F t| :=
            intervalIntegral.abs_integral_le_integral_abs hmR.1
        _ ≤ ∫ t in semicircleCell N m_R.val..s_R, M_R * stdSemicircleDensity t := by
            refine intervalIntegral.integral_mono_on hmR.1 hiR.abs
              ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul M_R)
              fun t ht ↦ ?_
            dsimp only [F]; rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t)]
            exact mul_le_mul_of_nonneg_right (hMR t ht) (stdSemicircleDensity_nonneg t)
    have h2 : ∫ t in semicircleCell N m_R.val..s_R, stdSemicircleDensity t ≤ 1 / (N : ℝ) := by
      rw [← integral_stdSemicircleDensity_cell m_R]
      have ha : IntervalIntegrable stdSemicircleDensity volume (semicircleCell N m_R.val) s_R :=
        continuous_stdSemicircleDensity.intervalIntegrable _ _
      have hb : IntervalIntegrable stdSemicircleDensity volume s_R
          (semicircleCell N (m_R.val + 1)) :=
        continuous_stdSemicircleDensity.intervalIntegrable _ _
      have hadd := intervalIntegral.integral_add_adjacent_intervals ha hb
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hmR.2.le
        fun t _ ↦ stdSemicircleDensity_nonneg t
      linarith only [hadd, hnn]
    rw [intervalIntegral.integral_const_mul] at h1
    calc (N : ℝ) * |∫ t in semicircleCell N m_R.val..s_R, F t|
        ≤ (N : ℝ) * (M_R * (1 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hMR_nn)) hN_pos.le
      _ = M_R := by field_simp [hN_pos.ne']
  have hdiff_eq : ∑ m ∈ S_in.erase k, f (z m) - (N : ℝ) * ∫ t in s_L..s_R, F t =
      (∑ m ∈ (S_in ∩ I_in).erase k,
        (f (z m) - (N : ℝ) *
          ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t)) -
      (if k ∈ I_in then (N : ℝ) *
        ∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t else 0) +
      (∑ m ∈ (S_in \ I_in).erase k, f (z m)) -
      (∑ m ∈ (I_in \ S_in).erase k, (N : ℝ) *
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t) -
      (N : ℝ) * (∫ t in s_L..semicircleCell N (m_L.val + 1), F t) -
      (N : ℝ) * (∫ t in semicircleCell N m_R.val..s_R, F t) := by
    rw [hint_split, mul_add, mul_add, Finset.mul_sum, hI_split, hS_split,
      Finset.sum_sub_distrib]
    ring
  rw [hdiff_eq]
  have htri : ∀ a b c d e g : ℝ,
      |a - b + c - d - e - g| ≤ |a| + |b| + |c| + |d| + |e| + |g| := by
    intro a b c d e g
    have h1 := abs_sub (a - b + c - d - e) g
    have h2 := abs_sub (a - b + c - d) e
    have h3 := abs_sub (a - b + c) d
    have h4 := abs_add_le (a - b) c
    have h5 := abs_sub a b
    linarith only [h1, h2, h3, h4, h5]
  refine (htri _ _ _ _ _ _).trans ?_
  have h1 := Finset.abs_sum_le_sum_abs
    (fun m : Fin N ↦ f (z m) - (N : ℝ) *
      ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t)
    ((S_in ∩ I_in).erase k)
  have h2 : |if k ∈ I_in then (N : ℝ) *
      ∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t else 0| =
      if k ∈ I_in then (N : ℝ) *
        |∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t| else 0 := by
    split_ifs <;> simp [abs_mul, abs_of_pos hN_pos]
  have h3 := Finset.abs_sum_le_sum_abs (fun m : Fin N ↦ f (z m)) ((S_in \ I_in).erase k)
  have h4 : |∑ m ∈ (I_in \ S_in).erase k, (N : ℝ) *
      ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
      ∑ m ∈ (I_in \ S_in).erase k, (N : ℝ) *
        |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ ↦ ?_))
    rw [abs_mul, abs_of_pos hN_pos]
  have h5 : |(N : ℝ) * ∫ t in s_L..semicircleCell N (m_L.val + 1), F t| ≤ M_L := by
    rw [abs_mul, abs_of_pos hN_pos]; exact hrem_L
  have h6 : |(N : ℝ) * ∫ t in semicircleCell N m_R.val..s_R, F t| ≤ M_R := by
    rw [abs_mul, abs_of_pos hN_pos]; exact hrem_R
  linarith only [h1, h2, h3, h4, h5, h6]

/-! ### 3. `blockMerge` sum-splitting lemmas -/

/-- Splits a `Fin N` sum of `f (blockMerge h u y m)` over `{m | s_L < z m ∧ z m < s_R}` minus
`blockIdx h k` into the `Fin K` interior sum (erasing `k`) plus the `BlockExt` interior sum,
whenever all block coordinates `u j` lie inside `(s_L, s_R)`. -/
theorem sum_blockMerge_interior_erase {N a K : ℕ} (h : a + K ≤ N)
    (u : Fin K → ℝ) (y : BlockExt N a K → ℝ) {s_L s_R : ℝ}
    (hu : ∀ j : Fin K, s_L < u j ∧ u j < s_R) (k : Fin K) (f : ℝ → ℝ) :
    let z := blockMerge h u y
    let S_in := Finset.univ.filter fun m : Fin N ↦ s_L < z m ∧ z m < s_R
    let E_in := Finset.univ.filter fun r : BlockExt N a K ↦ s_L < y r ∧ y r < s_R
    ∑ m ∈ S_in.erase (blockIdx h k), f (z m) =
      (∑ j ∈ Finset.univ.erase k, f (u j)) + ∑ r ∈ E_in, f (y r) := by
  intro z S_in E_in
  let A : Finset (Fin N) := (Finset.univ.erase k).image (blockIdx h)
  let B : Finset (Fin N) := E_in.image Subtype.val
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    rcases Finset.mem_image.mp hmA with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hmB with ⟨r, _, hr⟩
    rw [blockIdx_def] at hr
    have hval : a + j.val = r.1.val := congrArg Fin.val hr.symm
    rcases r.2 with h1 | h2 <;> omega
  have heq : S_in.erase (blockIdx h k) = A ∪ B := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, A, B, S_in, E_in, z]
    constructor
    · rintro ⟨hne, hm1, hm2⟩
      by_cases hblk : a ≤ m.val ∧ m.val < a + K
      · left
        refine ⟨⟨m.val - a, by omega⟩, ⟨?_, trivial⟩, ?_⟩
        · intro heq'
          apply hne; rw [blockIdx_def]; ext; dsimp
          have := congrArg Fin.val heq'; dsimp at this; omega
        · rw [blockIdx_def]; ext; dsimp; omega
      · right
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        have hz : blockMerge h u y m = y ⟨m, by omega⟩ := by
          rw [blockMerge_def]; split_ifs; rfl
        rw [hz] at hm1 hm2; exact ⟨hm1, hm2⟩
    · rintro (⟨j, ⟨hjne, _⟩, rfl⟩ | ⟨r, hr, rfl⟩)
      · refine ⟨?_, ?_⟩
        · intro heq'; apply hjne; ext
          have := congrArg Fin.val heq'; rw [blockIdx_def, blockIdx_def] at this; dsimp at this
          omega
        · rw [blockMerge_blockIdx]; exact hu j
      · refine ⟨?_, ?_⟩
        · intro heq'
          have := congrArg Fin.val heq'; rw [blockIdx_def] at this; dsimp at this
          rcases r.2 with h1 | h2 <;> omega
        · rw [blockMerge_ext]; exact hr
  rw [heq, Finset.sum_union hdisj]
  have h1 : ∑ m ∈ A, f (z m) = ∑ j ∈ Finset.univ.erase k, f (u j) := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ by
      ext; have := congrArg Fin.val hxy; rw [blockIdx_def, blockIdx_def] at this; dsimp at this
      omega)]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [z]; rw [blockMerge_blockIdx]
  have h2 : ∑ m ∈ B, f (z m) = ∑ r ∈ E_in, f (y r) := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext hxy)]
    refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [z]; rw [blockMerge_ext]
  rw [h1, h2]

/-- Rewrites the exterior `Fin N` sum `{m | z m ≤ s_L}` and `{m | s_R ≤ z m}` as `BlockExt` sums
when all interior coordinates `u j` satisfy `s_L < u j < s_R`. -/
theorem sum_blockMerge_exterior {N a K : ℕ} (h : a + K ≤ N)
    (u : Fin K → ℝ) (y : BlockExt N a K → ℝ) {s_L s_R : ℝ}
    (hu : ∀ j : Fin K, s_L < u j ∧ u j < s_R) (f : ℝ → ℝ) :
    let z := blockMerge h u y
    (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ z m ≤ s_L), f (z m) =
      ∑ r ∈ Finset.univ.filter (fun r : BlockExt N a K ↦ y r ≤ s_L), f (y r)) ∧
    (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ s_R ≤ z m), f (z m) =
      ∑ r ∈ Finset.univ.filter (fun r : BlockExt N a K ↦ s_R ≤ y r), f (y r)) := by
  intro z
  constructor
  · refine (Finset.sum_bij (fun r _ ↦ r.1) (fun r hr ↦ ?_)
      (fun p _ q _ hpq ↦ Subtype.ext hpq) (fun m hm ↦ ?_) (fun r _ ↦ ?_)).symm
    · rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩; dsimp only [z]; rw [blockMerge_ext]; exact hr.2
    · rw [Finset.mem_filter] at hm
      have hnot : ¬(a ≤ m.val ∧ m.val < a + K) := by
        intro hblk
        have hm' : blockMerge h u y m = u ⟨m.val - a, by omega⟩ := by
          rw [blockMerge_def]; split_ifs; rfl
        have hlt := (hu ⟨m.val - a, by omega⟩).1
        dsimp only [z] at hm; linarith only [hm.2, hm', hlt]
      refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hm' : blockMerge h u y m = y ⟨m, by omega⟩ := by
        rw [blockMerge_def]; split_ifs; rfl
      dsimp only [z] at hm; linarith only [hm.2, hm']
    · dsimp only [z]; rw [blockMerge_ext]
  · refine (Finset.sum_bij (fun r _ ↦ r.1) (fun r hr ↦ ?_)
      (fun p _ q _ hpq ↦ Subtype.ext hpq) (fun m hm ↦ ?_) (fun r _ ↦ ?_)).symm
    · rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩; dsimp only [z]; rw [blockMerge_ext]; exact hr.2
    · rw [Finset.mem_filter] at hm
      have hnot : ¬(a ≤ m.val ∧ m.val < a + K) := by
        intro hblk
        have hm' : blockMerge h u y m = u ⟨m.val - a, by omega⟩ := by
          rw [blockMerge_def]; split_ifs; rfl
        have hlt := (hu ⟨m.val - a, by omega⟩).2
        dsimp only [z] at hm; linarith only [hm.2, hm', hlt]
      refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hm' : blockMerge h u y m = y ⟨m, by omega⟩ := by
        rw [blockMerge_def]; split_ifs; rfl
      dsimp only [z] at hm; linarith only [hm.2, hm']
    · dsimp only [z]; rw [blockMerge_ext]

end ProbabilityTheory
