/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Symmetric Real Clamping and Tail-Truncation Inequalities

This module defines the symmetric clamping operator `clampR R u = max (-R) (min R u)` onto
`[-R, R] ⊆ ℝ` and establishes its basic pointwise identities, uniform bound, continuity, Borel
measurability, `1`-Lipschitz contraction property, and power-law tail-truncation bounds. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Real.clampR`: symmetric clamping `u ↦ max (-R) (min R u)` onto `[-R, R]`.

## Main results

* `PaperLib.Real.clampR_def`, `PaperLib.Real.clampR_eq_self`, `PaperLib.Real.clampR_eq_of_le`,
  `PaperLib.Real.clampR_eq_of_ge`, `PaperLib.Real.abs_clampR_le`: pointwise evaluation on the
  interior and outer rays, plus the uniform bound `|clampR R u| ≤ R` for `0 ≤ R`.
* `PaperLib.Real.continuous_clampR`, `PaperLib.Real.measurable_clampR`,
  `PaperLib.Real.abs_clampR_sub_le`, `PaperLib.Real.lipschitzWith_clampR`: continuity, Borel
  measurability, and the global `1`-Lipschitz bound `|clampR R u - clampR R v| ≤ |u - v|`.
* `PaperLib.Real.rpow_abs_sub_clampR_le_div_rpow`: real-exponent tail-truncation bound
  `|u - clampR R u| ^ p ≤ |u| ^ (p + q) / R ^ q` for `0 < R`, `0 < p`, and `0 ≤ q`.
* `PaperLib.Real.sq_sub_clampR_le_abs_pow_div`,
  `PaperLib.Real.sq_sub_clampR_le_pow_div_of_even`: quadratic tail-truncation corollaries
  `(u - clampR R u) ^ 2 ≤ |u| ^ (k + 2) / R ^ k` and (for even `k`) `u ^ (k + 2) / R ^ k`.

## References

* D. S. Mitrinović, *Analytic Inequalities* (1970), Grundlehren der mathematischen
  Wissenschaften 165, Springer, doi:10.1007/978-3-642-99970-3.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Chapters 3–4, ISBN 978-0-521-83378-3.

## Tags

clamping, truncation, Lipschitz, tail bound, real analysis
-/

public section

namespace PaperLib.Real

/-! ### 1. Definition and Pointwise Characterization -/

/-- Symmetric clamping of `u : ℝ` onto the interval `[-R, R]`, defined as
`max (-R) (min R u)`. -/
@[expose] def clampR (R u : ℝ) : ℝ :=
  max (-R) (min R u)

/-- Definitional unfolding lemma for `clampR`. -/
lemma clampR_def (R u : ℝ) : clampR R u = max (-R) (min R u) :=
  rfl

/-- Clamping fixes every real number `u` with `|u| ≤ R`. -/
lemma clampR_eq_self {R u : ℝ} (hu : |u| ≤ R) : clampR R u = u := by
  have ⟨hlo, hhi⟩ := abs_le.mp hu
  rw [clampR_def, min_eq_right hhi, max_eq_right hlo]

/-- Clamping sends every `u ≤ -R` to `-R`. -/
lemma clampR_eq_of_le {R u : ℝ} (hu : u ≤ -R) : clampR R u = -R :=
  max_eq_left ((min_le_right R u).trans hu)

/-- For `0 ≤ R`, clamping sends every `u ≥ R` to `R`. -/
lemma clampR_eq_of_ge {R u : ℝ} (hR : 0 ≤ R) (hu : R ≤ u) : clampR R u = R := by
  rw [clampR_def, min_eq_left hu, max_eq_right (neg_le_self hR)]

/-- For `0 ≤ R`, the clamped value satisfies `|clampR R u| ≤ R`. -/
lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clampR R u| ≤ R := by
  rw [clampR_def, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩

/-! ### 2. Continuity, Measurability, and `1`-Lipschitz Contraction -/

/-- For every `R : ℝ`, the clamping map `u ↦ clampR R u` is continuous. -/
@[fun_prop] lemma continuous_clampR (R : ℝ) : Continuous (clampR R) := by
  change Continuous fun u ↦ max (-R) (min R u)
  exact continuous_const.max (continuous_const.min continuous_id)

/-- For every `R : ℝ`, the clamping map `u ↦ clampR R u` is Borel measurable. -/
@[fun_prop] lemma measurable_clampR (R : ℝ) : Measurable (clampR R) :=
  (continuous_clampR R).measurable

private lemma clampR_le_add_abs_sub (R u v : ℝ) :
    clampR R u ≤ clampR R v + |u - v| := by
  rw [clampR_def, clampR_def]
  refine max_le ?_ ?_
  · exact le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _)
  · refine le_trans ?_ (add_le_add (le_max_right (-R) (min R v)) le_rfl)
    rw [min_add]
    refine le_min ?_ ?_
    · exact le_add_of_le_of_nonneg (min_le_left _ _) (abs_nonneg _)
    · exact le_trans (min_le_right _ _) (by linarith [le_abs_self (u - v)])

/-- Symmetric clamping is globally `1`-Lipschitz on `ℝ`:
`|clampR R u - clampR R v| ≤ |u - v|`. -/
lemma abs_clampR_sub_le (R u v : ℝ) : |clampR R u - clampR R v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [clampR_le_add_abs_sub R u v]
  · have h := clampR_le_add_abs_sub R v u
    rw [abs_sub_comm] at h
    linarith

/-- Symmetric clamping `clampR R` is `LipschitzWith 1`. -/
lemma lipschitzWith_clampR (R : ℝ) : LipschitzWith 1 (clampR R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simpa [Real.dist_eq] using abs_clampR_sub_le R u v

/-! ### 3. Power-Law Tail-Truncation Bounds -/

private lemma abs_sub_clampR_le_abs {R : ℝ} (hR : 0 ≤ R) (u : ℝ) :
    |u - clampR R u| ≤ |u| := by
  by_cases hle : |u| ≤ R
  · rw [clampR_eq_self hle, sub_self, abs_zero]
    exact abs_nonneg u
  · have hlt : R < |u| := lt_of_not_ge hle
    rcases le_or_gt 0 u with hu | hu
    · have huR : R ≤ u := by
        rw [abs_of_nonneg hu] at hlt
        exact hlt.le
      rw [clampR_eq_of_ge hR huR, abs_of_nonneg (sub_nonneg.mpr huR), abs_of_nonneg hu]
      linarith
    · have huR : u ≤ -R := by
        rw [abs_of_neg hu] at hlt
        linarith
      rw [clampR_eq_of_le huR, sub_neg_eq_add,
        abs_of_nonpos (by linarith : u + R ≤ 0), abs_of_neg hu]
      linarith

/-- Real-exponent tail-truncation bound: for `0 < R`, `0 < p`, and `0 ≤ q`,
`|u - clampR R u| ^ p ≤ |u| ^ (p + q) / R ^ q`. The strict positivity `0 < p` is sharp under
the convention `0 ^ (0 : ℝ) = 1` (since `p = 0, q = 1, R = 1, u = 0` yields `1 ≤ 0`). -/
theorem rpow_abs_sub_clampR_le_div_rpow {R : ℝ} (hR : 0 < R) {p q : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (u : ℝ) :
    |u - clampR R u| ^ p ≤ |u| ^ (p + q) / R ^ q := by
  by_cases hle : |u| ≤ R
  · rw [clampR_eq_self hle, sub_self, abs_zero, Real.zero_rpow hp.ne']
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg u) _) (Real.rpow_nonneg hR.le _)
  · have hRu : R < |u| := lt_of_not_ge hle
    have hu_pos : 0 < |u| := lt_trans hR hRu
    have hsub : |u - clampR R u| ≤ |u| := abs_sub_clampR_le_abs hR.le u
    have h1 : |u - clampR R u| ^ p ≤ |u| ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hsub hp.le
    have h2 : R ^ q ≤ |u| ^ q :=
      Real.rpow_le_rpow hR.le hRu.le hq
    have h3 : 1 ≤ |u| ^ q / R ^ q :=
      (one_le_div (Real.rpow_pos_of_pos hR q)).mpr h2
    calc
      |u - clampR R u| ^ p ≤ |u| ^ p := h1
      _ = |u| ^ p * 1 := (mul_one _).symm
      _ ≤ |u| ^ p * (|u| ^ q / R ^ q) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (abs_nonneg u) p)
      _ = |u| ^ p * |u| ^ q / R ^ q := by ring
      _ = |u| ^ (p + q) / R ^ q := by rw [← Real.rpow_add hu_pos]

/-- Quadratic tail-truncation bound: for `0 < R` and `k : ℕ`,
`(u - clampR R u) ^ 2 ≤ |u| ^ (k + 2) / R ^ k`. -/
theorem sq_sub_clampR_le_abs_pow_div {R : ℝ} (hR : 0 < R) (k : ℕ) (u : ℝ) :
    (u - clampR R u) ^ 2 ≤ |u| ^ (k + 2) / R ^ k := by
  have h := rpow_abs_sub_clampR_le_div_rpow hR (by norm_num : (0 : ℝ) < 2) (Nat.cast_nonneg k) u
  have hlhs : |u - clampR R u| ^ (2 : ℝ) = (u - clampR R u) ^ 2 := by
    rw [Real.rpow_two, sq_abs]
  have hnum : |u| ^ ((2 : ℝ) + (k : ℝ)) = |u| ^ (k + 2) := by
    rw [add_comm, ← Real.rpow_natCast]
    push_cast
    rfl
  have hden : R ^ (k : ℝ) = R ^ k := Real.rpow_natCast R k
  rwa [hlhs, hnum, hden] at h

/-- Even-exponent quadratic tail-truncation bound: for `0 < R` and even `k : ℕ`,
`(u - clampR R u) ^ 2 ≤ u ^ (k + 2) / R ^ k`. -/
theorem sq_sub_clampR_le_pow_div_of_even {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : Even k) (u : ℝ) :
    (u - clampR R u) ^ 2 ≤ u ^ (k + 2) / R ^ k := by
  have h := sq_sub_clampR_le_abs_pow_div hR k u
  have heven : Even (k + 2) := hk.add even_two
  rwa [heven.pow_abs] at h

/-! ### 4. Non-Vacuity, Active-Clipping, and Sharpness Witnesses -/

-- Active clipping on both outer rays (`|u| > R`) and identity on the interior (`|u| ≤ R`).
example :
    clampR 2 5 = 2 ∧
    clampR 2 (-5) = -2 ∧
    clampR 2 (3 / 2) = 3 / 2 ∧
    clampR 2 (-2) = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact clampR_eq_of_ge (by norm_num) (by norm_num)
  · exact clampR_eq_of_le (by norm_num)
  · exact clampR_eq_self (by norm_num)
  · exact clampR_eq_self (by norm_num)

-- Exact values for `rpow_abs_sub_clampR_le_div_rpow` at `R = 4, p = 1/2, q = 1/2, u = 8`.
example :
    |(8 : ℝ) - clampR 4 8| ^ (1 / 2 : ℝ) = 2 ∧
    |(8 : ℝ)| ^ ((1 / 2 : ℝ) + 1 / 2) / (4 : ℝ) ^ (1 / 2 : ℝ) = 4 ∧
    |(8 : ℝ) - clampR 4 8| ^ (1 / 2 : ℝ) <
      |(8 : ℝ)| ^ ((1 / 2 : ℝ) + 1 / 2) / (4 : ℝ) ^ (1 / 2 : ℝ) := by
  have hc : clampR 4 8 = 4 := clampR_eq_of_ge (by norm_num) (by norm_num)
  have hsqrt4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlhs : |(8 : ℝ) - clampR 4 8| ^ (1 / 2 : ℝ) = 2 := by
    rw [hc]
    norm_num [hsqrt4]
  have hrhs : |(8 : ℝ)| ^ ((1 / 2 : ℝ) + 1 / 2) / (4 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [hsqrt4]
    norm_num
  exact ⟨hlhs, hrhs, by linarith⟩

-- Exact values for `sq_sub_clampR_le_abs_pow_div` at `R = 2, k = 1, u = -4` and
-- `sq_sub_clampR_le_pow_div_of_even` at `R = 2, k = 2, u = -5`.
example :
    ((-4 : ℝ) - clampR 2 (-4)) ^ 2 = 4 ∧
    |(-4 : ℝ)| ^ (1 + 2) / (2 : ℝ) ^ 1 = 32 ∧
    ((-5 : ℝ) - clampR 2 (-5)) ^ 2 = 9 ∧
    (-5 : ℝ) ^ (2 + 2) / (2 : ℝ) ^ 2 = 625 / 4 := by
  have hc1 : clampR 2 (-4) = -2 := clampR_eq_of_le (by norm_num)
  have hc2 : clampR 2 (-5) = -2 := clampR_eq_of_le (by norm_num)
  rw [hc1, hc2]
  norm_num

-- Sharpness of `0 < p` in `rpow_abs_sub_clampR_le_div_rpow`: `p = 0, q = 1, R = 1, u = 0` fails.
example :
    ¬ (|(0 : ℝ) - clampR 1 0| ^ (0 : ℝ) ≤
        |(0 : ℝ)| ^ ((0 : ℝ) + 1) / (1 : ℝ) ^ (1 : ℝ)) := by
  have hc : clampR 1 0 = 0 := clampR_eq_self (by norm_num)
  rw [hc]
  norm_num

end PaperLib.Real
