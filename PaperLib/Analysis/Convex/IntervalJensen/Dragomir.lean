module

public import Mathlib.Analysis.Normed.Module.Convex

import Mathlib.Analysis.Convex.Mul

/-!
# Dragomir Convex-Interpolation Inequalities

This module formalizes S. S. Dragomir's midpoint-refined lower and max-refined upper
convex-interpolation inequalities on `[0, 1]` and arbitrary closed intervals `[a, b]` (`a ≤ b`
and `a < b`), assuming only `ConvexOn ℝ (Set.Icc ...)` with no continuity or differentiability
hypotheses, together with normed-space segment convexity and continuity refinements and concrete
sharpness witnesses.

## Main declarations

* `PaperLib.IntervalJensen.half_le_max_self_one_sub`,
  `PaperLib.IntervalJensen.two_mul_max_self_one_sub_pos`,
  `PaperLib.IntervalJensen.two_mul_min_self_one_sub_pos`: denominator positivity and
  `1 / 2 ≤ max t (1 - t)` bounds on `[0, 1]` and `(0, 1)`.
* `PaperLib.IntervalJensen.two_mul_min_sub_eq`, `PaperLib.IntervalJensen.two_mul_max_sub_eq`,
  `PaperLib.IntervalJensen.sub_le_two_mul_max_sub`,
  `PaperLib.IntervalJensen.two_mul_max_sub_pos`, `PaperLib.IntervalJensen.two_mul_min_sub_pos`:
  `[a, b]` midpoint-deviation identities and denominator positivity.
* `PaperLib.ConvexOn.half_add_sub_midpoint_nonneg_unit`, `PaperLib.ConvexOn.dragomir_min_le_unit`,
  `PaperLib.ConvexOn.dragomir_le_sub_min_unit`, `PaperLib.ConvexOn.dragomir_le_add_max_unit`,
  `PaperLib.ConvexOn.dragomir_div_max_nonneg_unit`, `PaperLib.ConvexOn.dragomir_div_max_le_unit`,
  `PaperLib.ConvexOn.dragomir_le_div_min_unit`, `PaperLib.ConvexOn.dragomir_div_bounds_unit`:
  Dragomir's `[0, 1]` convex-interpolation inequalities and safe quotient forms without continuity.
* `PaperLib.ConvexOn.comp_one_sub_mul_add_mul`, `PaperLib.ConvexOn.half_add_sub_midpoint_nonneg`,
  `PaperLib.ConvexOn.dragomir_min_le_lineMap`, `PaperLib.ConvexOn.dragomir_le_sub_min_lineMap`,
  `PaperLib.ConvexOn.dragomir_le_add_max_lineMap`,
  `PaperLib.ConvexOn.dragomir_div_max_le_lineMap`, `PaperLib.ConvexOn.dragomir_le_div_min_lineMap`,
  `PaperLib.ConvexOn.dragomir_mul_min_le`, `PaperLib.ConvexOn.dragomir_mul_le_sub_min`,
  `PaperLib.ConvexOn.dragomir_le_mul_add_max`, `PaperLib.ConvexOn.dragomir_div_max_nonneg`,
  `PaperLib.ConvexOn.dragomir_div_max_le`, `PaperLib.ConvexOn.dragomir_le_div_min`,
  `PaperLib.ConvexOn.dragomir_div_add_two_mul_abs_le`,
  `PaperLib.ConvexOn.dragomir_le_div_sub_two_mul_abs`, `PaperLib.ConvexOn.dragomir_div_bounds`:
  general `[a, b]` interval versions (`a ≤ b` / `a < b`) via the affine parametrization
  `t ↦ (1 - t) * a + t * b`.
* `PaperLib.IntervalJensen.convexOn_norm_one_sub_smul_add_smul`,
  `PaperLib.IntervalJensen.continuous_norm_one_sub_smul_add_smul`,
  `PaperLib.IntervalJensen.norm_one_sub_smul_add_smul_le_dragomir`,
  `PaperLib.IntervalJensen.one_sub_mul_norm_add_mul_norm_le_dragomir`,
  `PaperLib.IntervalJensen.dragomir_norm_div_max_le`,
  `PaperLib.IntervalJensen.dragomir_norm_le_div_min`: general normed-space segment convexity,
  continuity, and Dragomir triangle-inequality refinements.

## References

* S. S. Dragomir and C. J. Goh, *A counterpart of Jensen's discrete inequality for differentiable
  convex mappings and applications in information theory*, Mathematical and Computer Modelling
  (1996), DOI `10.1016/0895-7177(96)00085-4`.
* D. S. Mitrinović, J. E. Pečarić, and A. M. Fink, *Classical and New Inequalities in Analysis*,
  Springer Netherlands (1993), DOI `10.1007/978-94-017-1043-5`.
* E. F. Beckenbach and R. Bellman, *Inequalities*, Springer Berlin Heidelberg (1961),
  DOI `10.1007/978-3-642-64971-4`.
-/

public section

open Set

namespace PaperLib

namespace IntervalJensen

section MinMaxMidpoint

/-- For every real `t`, `1 / 2 ≤ max t (1 - t)`. In particular, this holds on
`Set.Icc (0 : ℝ) 1`. -/
theorem half_le_max_self_one_sub (t : ℝ) : 1 / 2 ≤ max t (1 - t) := by
  linarith [le_max_left t (1 - t), le_max_right t (1 - t)]

/-- For every real `t`, `0 < 2 * max t (1 - t)`. In particular, the Dragomir upper quotient
denominator is strictly positive everywhere on `Set.Icc (0 : ℝ) 1`. -/
theorem two_mul_max_self_one_sub_pos (t : ℝ) : 0 < 2 * max t (1 - t) := by
  linarith [half_le_max_self_one_sub t]

/-- On `Set.Ioo (0 : ℝ) 1`, the Dragomir lower quotient denominator `2 * min t (1 - t)` is
strictly positive. -/
theorem two_mul_min_self_one_sub_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 2 * min t (1 - t) :=
  mul_pos zero_lt_two (lt_min ht.1 (sub_pos.mpr ht.2))

/-- Midpoint-deviation identity for the minimum distance to the endpoints `a` and `b`:
`2 * min (x - a) (b - x) = (b - a) - 2 * |x - (a + b) / 2|`. -/
theorem two_mul_min_sub_eq (a b x : ℝ) :
    2 * min (x - a) (b - x) = (b - a) - 2 * |x - (a + b) / 2| := by
  rcases le_total (x - a) (b - x) with h | h
  · have habs : |x - (a + b) / 2| = -(x - (a + b) / 2) := abs_of_nonpos (by linarith)
    rw [min_eq_left h, habs]
    ring
  · have habs : |x - (a + b) / 2| = x - (a + b) / 2 := abs_of_nonneg (by linarith)
    rw [min_eq_right h, habs]
    ring

/-- Midpoint-deviation identity for the maximum distance to the endpoints `a` and `b`:
`2 * max (x - a) (b - x) = (b - a) + 2 * |x - (a + b) / 2|`. -/
theorem two_mul_max_sub_eq (a b x : ℝ) :
    2 * max (x - a) (b - x) = (b - a) + 2 * |x - (a + b) / 2| := by
  rcases le_total (x - a) (b - x) with h | h
  · have habs : |x - (a + b) / 2| = -(x - (a + b) / 2) := abs_of_nonpos (by linarith)
    rw [max_eq_right h, habs]
    ring
  · have habs : |x - (a + b) / 2| = x - (a + b) / 2 := abs_of_nonneg (by linarith)
    rw [max_eq_left h, habs]
    ring

/-- For all real `a`, `b`, and `x`, `b - a ≤ 2 * max (x - a) (b - x)`. -/
theorem sub_le_two_mul_max_sub (a b x : ℝ) : b - a ≤ 2 * max (x - a) (b - x) := by
  linarith [le_max_left (x - a) (b - x), le_max_right (x - a) (b - x)]

/-- When `a < b`, `0 < 2 * max (x - a) (b - x)` for every real `x`. -/
theorem two_mul_max_sub_pos {a b : ℝ} (hab : a < b) (x : ℝ) : 0 < 2 * max (x - a) (b - x) := by
  linarith [sub_pos.mpr hab, sub_le_two_mul_max_sub a b x]

/-- When `x ∈ Set.Ioo a b`, `0 < 2 * min (x - a) (b - x)`. -/
theorem two_mul_min_sub_pos {a b x : ℝ} (hx : x ∈ Set.Ioo a b) : 0 < 2 * min (x - a) (b - x) :=
  mul_pos zero_lt_two (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

end MinMaxMidpoint

end IntervalJensen

section UnitIntervalDragomir

open IntervalJensen

private lemma convexOn_Icc_comp_one_sub {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ f (1 - t)) := by
  have hmaps : Set.Icc (0 : ℝ) 1 ⊆ (AffineMap.lineMap (1 : ℝ) 0) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    intro t ht
    rw [Set.mem_preimage, AffineMap.lineMap_apply_ring]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomp := (hf.comp_affineMap (AffineMap.lineMap (1 : ℝ) 0)).subset hmaps (convex_Icc 0 1)
  refine hcomp.congr fun t _ ↦ ?_
  simp [AffineMap.lineMap_apply_ring]

private lemma dragomir_le_sub_min_unit_le_half {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ} (ht0 : 0 ≤ t) (hth : t ≤ 1 / 2) :
    f t ≤ (1 - t) * f 0 + t * f 1 - 2 * t * ((f 0 + f 1) / 2 - f (1 / 2)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hconv := hf.2 h0 hhalf (by linarith : 0 ≤ 1 - 2 * t) (by linarith : 0 ≤ 2 * t) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hconv
  rw [show 2 * t * (1 / 2 : ℝ) = t by ring] at hconv
  linarith

private lemma dragomir_le_add_max_unit_le_half {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ} (ht0 : 0 ≤ t) (hth : t ≤ 1 / 2) :
    (1 - t) * f 0 + t * f 1 ≤ f t + 2 * (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2)) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1t : 0 < 1 - t := by linarith
  have ha : 0 ≤ 1 / (2 * (1 - t)) := by positivity
  have hb : 0 ≤ (1 - 2 * t) / (2 * (1 - t)) := div_nonneg (by linarith) (by positivity)
  have hab : 1 / (2 * (1 - t)) + (1 - 2 * t) / (2 * (1 - t)) = 1 := by
    field_simp [h1t.ne']
    ring
  have hcomb : (1 / (2 * (1 - t))) • t + ((1 - 2 * t) / (2 * (1 - t))) • (1 : ℝ) = 1 / 2 := by
    simp only [smul_eq_mul]
    field_simp [h1t.ne']
    ring
  have hconv := hf.2 ⟨ht0, by linarith⟩ h1 ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 2 * (1 - t))
  have hne : 2 * (1 - t) ≠ 0 := by positivity
  have hrhs : 2 * (1 - t) * (1 / (2 * (1 - t)) * f t + (1 - 2 * t) / (2 * (1 - t)) * f 1) =
      f t + (1 - 2 * t) * f 1 := by
    field_simp [hne]
  rw [hrhs] at hmul
  linarith

private lemma convex_combo_sub_nonneg_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (1 - t) * f 0 + t * f 1 - f t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hconv := hf.2 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
  linarith

namespace ConvexOn

/-- For any convex function `f : ℝ → ℝ` on `[0, 1]` (without continuity assumptions), the
midpoint defect `(f 0 + f 1) / 2 - f (1 / 2)` is nonnegative. -/
theorem half_add_sub_midpoint_nonneg_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    0 ≤ (f 0 + f 1) / 2 - f (1 / 2) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hconv := hf.2 h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
  linarith

/-- **Dragomir's lower convex-interpolation bound on `[0, 1]`** (difference form, without
continuity): `2 * min t (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2)) ≤ (1 - t) * f 0 + t * f 1 - f t`
for all `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem dragomir_min_le_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * min t (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2)) ≤ (1 - t) * f 0 + t * f 1 - f t := by
  rcases le_total t (1 / 2) with hth | hht
  · rw [min_eq_left (by linarith)]
    linarith [dragomir_le_sub_min_unit_le_half hf ht.1 hth]
  · rw [min_eq_right (by linarith)]
    have hswap := dragomir_le_sub_min_unit_le_half (convexOn_Icc_comp_one_sub hf)
      (sub_nonneg.mpr ht.2) (by linarith)
    simp only [sub_zero, sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, sub_sub_cancel] at hswap
    linarith

/-- **Dragomir's lower convex-interpolation bound on `[0, 1]`** (pointwise form, without
continuity): `f t ≤ (1 - t) * f 0 + t * f 1 - 2 * min t (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2))`
for all `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem dragomir_le_sub_min_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f t ≤ (1 - t) * f 0 + t * f 1 - 2 * min t (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2)) := by
  linarith [ConvexOn.dragomir_min_le_unit hf ht]

/-- **Dragomir's upper convex-interpolation bound on `[0, 1]`** (without continuity):
`(1 - t) * f 0 + t * f 1 ≤ f t + 2 * max t (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2))`
for all `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem dragomir_le_add_max_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f 0 + t * f 1 ≤ f t + 2 * max t (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2)) := by
  rcases le_total t (1 / 2) with hth | hht
  · rw [max_eq_right (by linarith)]
    exact dragomir_le_add_max_unit_le_half hf ht.1 hth
  · rw [max_eq_left (by linarith)]
    have hswap := dragomir_le_add_max_unit_le_half (convexOn_Icc_comp_one_sub hf)
      (sub_nonneg.mpr ht.2) (by linarith)
    simp only [sub_zero, sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, sub_sub_cancel] at hswap
    linarith

/-- Nonnegativity of Dragomir's normalized max-quotient interpolation gap on `[0, 1]`. -/
theorem dragomir_div_max_nonneg_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ((1 - t) * f 0 + t * f 1 - f t) / (2 * max t (1 - t)) :=
  div_nonneg (convex_combo_sub_nonneg_unit hf ht) (two_mul_max_self_one_sub_pos t).le

/-- **Dragomir's safe max-quotient bound on `[0, 1]`**: for every convex function `f` on `[0, 1]`
and every `t ∈ Set.Icc (0 : ℝ) 1`,
`((1 - t) * f 0 + t * f 1 - f t) / (2 * max t (1 - t)) ≤ (f 0 + f 1) / 2 - f (1 / 2)`. -/
theorem dragomir_div_max_le_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) * f 0 + t * f 1 - f t) / (2 * max t (1 - t)) ≤ (f 0 + f 1) / 2 - f (1 / 2) := by
  rw [div_le_iff₀ (two_mul_max_self_one_sub_pos t)]
  linarith [ConvexOn.dragomir_le_add_max_unit hf ht]

/-- **Dragomir's safe min-quotient bound on `(0, 1)`**: for every convex function `f` on `[0, 1]`
and every `t ∈ Set.Ioo (0 : ℝ) 1`,
`(f 0 + f 1) / 2 - f (1 / 2) ≤ ((1 - t) * f 0 + t * f 1 - f t) / (2 * min t (1 - t))`. -/
theorem dragomir_le_div_min_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (f 0 + f 1) / 2 - f (1 / 2) ≤ ((1 - t) * f 0 + t * f 1 - f t) / (2 * min t (1 - t)) := by
  rw [le_div_iff₀ (two_mul_min_self_one_sub_pos ht)]
  linarith [ConvexOn.dragomir_min_le_unit hf (Set.Ioo_subset_Icc_self ht)]

/-- **Dragomir's double quotient chain on `(0, 1)`** for convex functions on `[0, 1]`. -/
theorem dragomir_div_bounds_unit {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ((1 - t) * f 0 + t * f 1 - f t) / (2 * max t (1 - t)) ∧
      ((1 - t) * f 0 + t * f 1 - f t) / (2 * max t (1 - t)) ≤ (f 0 + f 1) / 2 - f (1 / 2) ∧
      (f 0 + f 1) / 2 - f (1 / 2) ≤ ((1 - t) * f 0 + t * f 1 - f t) / (2 * min t (1 - t)) :=
  ⟨ConvexOn.dragomir_div_max_nonneg_unit hf (Set.Ioo_subset_Icc_self ht),
    ConvexOn.dragomir_div_max_le_unit hf (Set.Ioo_subset_Icc_self ht),
    ConvexOn.dragomir_le_div_min_unit hf ht⟩

end ConvexOn

end UnitIntervalDragomir

section IntervalDragomir

open IntervalJensen

namespace ConvexOn

/-- Precomposing a convex function on `[a, b]` (`a ≤ b`) by the affine parametrization
`t ↦ (1 - t) * a + t * b` yields a convex function on `[0, 1]`. -/
theorem comp_one_sub_mul_add_mul {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ f ((1 - t) * a + t * b)) := by
  have hmaps : Set.Icc (0 : ℝ) 1 ⊆ (AffineMap.lineMap a b) ⁻¹' Set.Icc a b := by
    intro t ht
    rw [Set.mem_preimage, AffineMap.lineMap_apply_ring]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hcomp := (hf.comp_affineMap (AffineMap.lineMap a b)).subset hmaps (convex_Icc 0 1)
  refine hcomp.congr fun t _ ↦ ?_
  simp [AffineMap.lineMap_apply_ring]

/-- For `a ≤ b` and any convex function `f : ℝ → ℝ` on `[a, b]`, the midpoint defect
`(f a + f b) / 2 - f ((a + b) / 2)` is nonnegative. -/
theorem half_add_sub_midpoint_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) : 0 ≤ (f a + f b) / 2 - f ((a + b) / 2) := by
  have h := ConvexOn.half_add_sub_midpoint_nonneg_unit (ConvexOn.comp_one_sub_mul_add_mul hab hf)
  rw [show (1 - (0 : ℝ)) * a + 0 * b = a by ring,
    show (1 - (1 : ℝ)) * a + 1 * b = b by ring,
    show (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring] at h
  exact h

/-- **Dragomir's lower convex-interpolation bound on `[a, b]`** (`a ≤ b`, difference
parameterized form). -/
theorem dragomir_min_le_lineMap {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * min t (1 - t) * ((f a + f b) / 2 - f ((a + b) / 2)) ≤
      (1 - t) * f a + t * f b - f ((1 - t) * a + t * b) := by
  have h := ConvexOn.dragomir_min_le_unit (ConvexOn.comp_one_sub_mul_add_mul hab hf) ht
  rw [show (1 - (0 : ℝ)) * a + 0 * b = a by ring,
    show (1 - (1 : ℝ)) * a + 1 * b = b by ring,
    show (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring] at h
  exact h

/-- **Dragomir's lower convex-interpolation bound on `[a, b]`** (`a ≤ b`, parameterized form). -/
theorem dragomir_le_sub_min_lineMap {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f ((1 - t) * a + t * b) ≤
      (1 - t) * f a + t * f b - 2 * min t (1 - t) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  linarith [ConvexOn.dragomir_min_le_lineMap hab hf ht]

/-- **Dragomir's upper convex-interpolation bound on `[a, b]`** (`a ≤ b`, parameterized form). -/
theorem dragomir_le_add_max_lineMap {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b ≤
      f ((1 - t) * a + t * b) + 2 * max t (1 - t) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  have h := ConvexOn.dragomir_le_add_max_unit (ConvexOn.comp_one_sub_mul_add_mul hab hf) ht
  rw [show (1 - (0 : ℝ)) * a + 0 * b = a by ring,
    show (1 - (1 : ℝ)) * a + 1 * b = b by ring,
    show (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring] at h
  exact h

/-- **Dragomir's safe max-quotient bound on `[a, b]`** (`a ≤ b`, parameterized form for
`t ∈ Set.Icc (0 : ℝ) 1`). -/
theorem dragomir_div_max_le_lineMap {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) * f a + t * f b - f ((1 - t) * a + t * b)) / (2 * max t (1 - t)) ≤
      (f a + f b) / 2 - f ((a + b) / 2) := by
  rw [div_le_iff₀ (two_mul_max_self_one_sub_pos t)]
  linarith [ConvexOn.dragomir_le_add_max_lineMap hab hf ht]

/-- **Dragomir's safe min-quotient bound on `[a, b]`** (`a ≤ b`, parameterized form for
`t ∈ Set.Ioo (0 : ℝ) 1`). -/
theorem dragomir_le_div_min_lineMap {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (f a + f b) / 2 - f ((a + b) / 2) ≤
      ((1 - t) * f a + t * f b - f ((1 - t) * a + t * b)) / (2 * min t (1 - t)) := by
  rw [le_div_iff₀ (two_mul_min_self_one_sub_pos ht)]
  linarith [ConvexOn.dragomir_min_le_lineMap hab hf (Set.Ioo_subset_Icc_self ht)]

private lemma dragomir_pointwise_mul_aux {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) :
    let t := (x - a) / (b - a)
    t ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - t = (b - x) / (b - a) ∧
      (1 - t) * a + t * b = x ∧
      (b - a) * (2 * min t (1 - t)) = 2 * min (x - a) (b - x) ∧
      (b - a) * (2 * max t (1 - t)) = 2 * max (x - a) (b - x) ∧
      (b - a) * ((1 - t) * f a + t * f b - f ((1 - t) * a + t * b)) =
        (b - x) * f a + (x - a) * f b - (b - a) * f x := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hne : b - a ≠ 0 := hpos.ne'
  set t := (x - a) / (b - a)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)⟩
  have h1t : 1 - t = (b - x) / (b - a) := by
    dsimp [t]
    field_simp [hne]
    ring
  have hpt : (1 - t) * a + t * b = x := by
    rw [h1t]
    dsimp [t]
    field_simp [hne]
    ring
  have hmin : (b - a) * (2 * min t (1 - t)) = 2 * min (x - a) (b - x) := by
    rw [h1t, show 2 * min ((x - a) / (b - a)) ((b - x) / (b - a)) =
      2 * (min (x - a) (b - x) / (b - a)) by rw [min_div_div_right hpos.le]]
    field_simp [hne]
  have hmax : (b - a) * (2 * max t (1 - t)) = 2 * max (x - a) (b - x) := by
    rw [h1t, show 2 * max ((x - a) / (b - a)) ((b - x) / (b - a)) =
      2 * (max (x - a) (b - x) / (b - a)) by rw [max_div_div_right hpos.le]]
    field_simp [hne]
  have hdiff : (b - a) * ((1 - t) * f a + t * f b - f ((1 - t) * a + t * b)) =
      (b - x) * f a + (x - a) * f b - (b - a) * f x := by
    rw [hpt, h1t]
    dsimp [t]
    field_simp [hne]
  exact ⟨ht_mem, h1t, hpt, hmin, hmax, hdiff⟩

/-- **Dragomir's scaled pointwise lower interpolation bound on `[a, b]`** (`a ≤ b`, without
continuity). -/
theorem dragomir_mul_min_le {f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) :
    2 * min (x - a) (b - x) * ((f a + f b) / 2 - f ((a + b) / 2)) ≤
      (b - x) * f a + (x - a) * f b - (b - a) * f x := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    simp
  · obtain ⟨ht_mem, _, _, hmin, _, hdiff⟩ := dragomir_pointwise_mul_aux (f := f) hlt hx
    have hmul := mul_le_mul_of_nonneg_left (ConvexOn.dragomir_min_le_lineMap hlt.le hf ht_mem)
      (sub_pos.mpr hlt).le
    rw [← mul_assoc, hmin, hdiff] at hmul
    exact hmul

/-- **Dragomir's pointwise lower interpolation bound on `[a, b]`** (`a ≤ b`). -/
theorem dragomir_mul_le_sub_min {f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) :
    (b - a) * f x ≤
      (b - x) * f a + (x - a) * f b -
        2 * min (x - a) (b - x) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  linarith [ConvexOn.dragomir_mul_min_le hab hf hx]

/-- **Dragomir's scaled pointwise upper interpolation bound on `[a, b]`** (`a ≤ b`, without
continuity). -/
theorem dragomir_le_mul_add_max {f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) :
    (b - x) * f a + (x - a) * f b ≤
      (b - a) * f x + 2 * max (x - a) (b - x) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    simp
  · obtain ⟨ht_mem, _, _, _, hmax, _⟩ := dragomir_pointwise_mul_aux (f := f) hlt hx
    have hmul := mul_le_mul_of_nonneg_left (ConvexOn.dragomir_le_add_max_lineMap hlt.le hf ht_mem)
      (sub_pos.mpr hlt).le
    have hcomm : (b - a) * ((1 - (x - a) / (b - a)) * f a + (x - a) / (b - a) * f b) ≤
        (b - a) * f ((1 - (x - a) / (b - a)) * a + (x - a) / (b - a) * b) +
          (b - a) * (2 * max ((x - a) / (b - a)) (1 - (x - a) / (b - a))) *
            ((f a + f b) / 2 - f ((a + b) / 2)) := by
      linarith
    rw [hmax] at hcomm
    have hpt : (1 - (x - a) / (b - a)) * a + (x - a) / (b - a) * b = x := by
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have hlin : (b - a) * ((1 - (x - a) / (b - a)) * f a + (x - a) / (b - a) * f b) =
        (b - x) * f a + (x - a) * f b := by
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    rw [hpt, hlin] at hcomm
    exact hcomm

/-- Nonnegativity of Dragomir's pointwise max-quotient on `[a, b]` for `a < b`. -/
theorem dragomir_div_max_nonneg {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) :
    0 ≤ ((b - x) * f a + (x - a) * f b - (b - a) * f x) / (2 * max (x - a) (b - x)) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hconv := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
    (div_nonneg (sub_nonneg.mpr hx.2) hpos.le)
    (div_nonneg (sub_nonneg.mpr hx.1) hpos.le) (by field_simp [hpos.ne']; ring)
  have hpt : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]
    field_simp [hpos.ne']
    ring
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hpos.le
  have hlhs : (b - a) * ((b - x) / (b - a) * f a + (x - a) / (b - a) * f b) =
      (b - x) * f a + (x - a) * f b := by
    field_simp [hpos.ne']
  rw [hlhs] at hmul
  exact div_nonneg (sub_nonneg.mpr hmul) (two_mul_max_sub_pos hab x).le

/-- **Dragomir's pointwise safe max-quotient bound on `[a, b]`** (`a < b`, `x ∈ Set.Icc a b`). -/
theorem dragomir_div_max_le {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) :
    ((b - x) * f a + (x - a) * f b - (b - a) * f x) / (2 * max (x - a) (b - x)) ≤
      (f a + f b) / 2 - f ((a + b) / 2) := by
  rw [div_le_iff₀ (two_mul_max_sub_pos hab x)]
  linarith [ConvexOn.dragomir_le_mul_add_max hab.le hf hx]

/-- **Dragomir's pointwise safe min-quotient bound on `(a, b)`** (`x ∈ Set.Ioo a b`). -/
theorem dragomir_le_div_min {f : ℝ → ℝ} {a b x : ℝ} (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hx : x ∈ Set.Ioo a b) :
    (f a + f b) / 2 - f ((a + b) / 2) ≤
      ((b - x) * f a + (x - a) * f b - (b - a) * f x) / (2 * min (x - a) (b - x)) := by
  rw [le_div_iff₀ (two_mul_min_sub_pos hx)]
  linarith [ConvexOn.dragomir_mul_min_le (hx.1.trans hx.2).le hf (Set.Ioo_subset_Icc_self hx)]

/-- Midpoint-deviation form of Dragomir's upper quotient bound on `[a, b]` (`a < b`). -/
theorem dragomir_div_add_two_mul_abs_le {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Icc a b) :
    ((b - x) * f a + (x - a) * f b - (b - a) * f x) / (b - a + 2 * |x - (a + b) / 2|) ≤
      (f a + f b) / 2 - f ((a + b) / 2) := by
  simpa only [two_mul_max_sub_eq] using ConvexOn.dragomir_div_max_le hab hf hx

/-- Midpoint-deviation form of Dragomir's lower quotient bound on `(a, b)`. -/
theorem dragomir_le_div_sub_two_mul_abs {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : x ∈ Set.Ioo a b) :
    (f a + f b) / 2 - f ((a + b) / 2) ≤
      ((b - x) * f a + (x - a) * f b - (b - a) * f x) / (b - a - 2 * |x - (a + b) / 2|) := by
  simpa only [two_mul_min_sub_eq] using ConvexOn.dragomir_le_div_min hf hx

/-- **Dragomir's pointwise double quotient chain on `(a, b)`**. -/
theorem dragomir_div_bounds {f : ℝ → ℝ} {a b x : ℝ} (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hx : x ∈ Set.Ioo a b) :
    0 ≤ ((b - x) * f a + (x - a) * f b - (b - a) * f x) / (2 * max (x - a) (b - x)) ∧
      ((b - x) * f a + (x - a) * f b - (b - a) * f x) / (2 * max (x - a) (b - x)) ≤
        (f a + f b) / 2 - f ((a + b) / 2) ∧
      (f a + f b) / 2 - f ((a + b) / 2) ≤
        ((b - x) * f a + (x - a) * f b - (b - a) * f x) / (2 * min (x - a) (b - x)) :=
  ⟨ConvexOn.dragomir_div_max_nonneg (hx.1.trans hx.2) hf (Set.Ioo_subset_Icc_self hx),
    ConvexOn.dragomir_div_max_le (hx.1.trans hx.2) hf (Set.Ioo_subset_Icc_self hx),
    ConvexOn.dragomir_le_div_min hf hx⟩

end ConvexOn

end IntervalDragomir

namespace IntervalJensen

section NormedSegment

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- For any two vectors `x, y` in a real seminormed (in particular, normed) vector space,
`t ↦ ‖(1 - t) • x + t • y‖` is convex on `Set.univ`. -/
theorem convexOn_norm_one_sub_smul_add_smul (x y : V) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖) := by
  have hcomp := (convexOn_univ_norm (E := V)).comp_affineMap (AffineMap.lineMap x y)
  refine hcomp.congr fun t _ ↦ ?_
  simp [AffineMap.lineMap_apply_module]

/-- For any two vectors `x, y` in a real seminormed (in particular, normed) vector space,
`t ↦ ‖(1 - t) • x + t • y‖` is continuous on `ℝ`. -/
theorem continuous_norm_one_sub_smul_add_smul (x y : V) :
    Continuous (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖) := by
  fun_prop

private lemma norm_half_smul_add_half_smul (x y : V) :
    ‖(1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y‖ = ‖x + y‖ / 2 := by
  have hvec : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by module
  rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-- **Dragomir's lower triangle-inequality refinement on a segment** in a real seminormed space:
`‖(1 - t) • x + t • y‖ ≤ (1 - t) * ‖x‖ + t * ‖y‖ - min t (1 - t) * (‖x‖ + ‖y‖ - ‖x + y‖)`
for all `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem norm_one_sub_smul_add_smul_le_dragomir (x y : V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - t) • x + t • y‖ ≤
      (1 - t) * ‖x‖ + t * ‖y‖ - min t (1 - t) * (‖x‖ + ‖y‖ - ‖x + y‖) := by
  have h := ConvexOn.dragomir_le_sub_min_unit
    ((convexOn_norm_one_sub_smul_add_smul x y).subset (Set.subset_univ _) (convex_Icc 0 1)) ht
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h
  rw [norm_half_smul_add_half_smul] at h
  linarith

/-- **Dragomir's upper triangle-inequality refinement on a segment** in a real seminormed space:
`(1 - t) * ‖x‖ + t * ‖y‖ ≤ ‖(1 - t) • x + t • y‖ + max t (1 - t) * (‖x‖ + ‖y‖ - ‖x + y‖)`
for all `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem one_sub_mul_norm_add_mul_norm_le_dragomir (x y : V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * ‖x‖ + t * ‖y‖ ≤
      ‖(1 - t) • x + t • y‖ + max t (1 - t) * (‖x‖ + ‖y‖ - ‖x + y‖) := by
  have h := ConvexOn.dragomir_le_add_max_unit
    ((convexOn_norm_one_sub_smul_add_smul x y).subset (Set.subset_univ _) (convex_Icc 0 1)) ht
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h
  rw [norm_half_smul_add_half_smul] at h
  linarith

/-- **Dragomir's normed-segment max-quotient bound**: for `t ∈ Set.Icc (0 : ℝ) 1`,
`((1 - t) * ‖x‖ + t * ‖y‖ - ‖(1 - t) • x + t • y‖) / max t (1 - t) ≤ ‖x‖ + ‖y‖ - ‖x + y‖`. -/
theorem dragomir_norm_div_max_le (x y : V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) * ‖x‖ + t * ‖y‖ - ‖(1 - t) • x + t • y‖) / max t (1 - t) ≤ ‖x‖ + ‖y‖ - ‖x + y‖ := by
  have hpos : 0 < max t (1 - t) := lt_of_lt_of_le (by norm_num) (half_le_max_self_one_sub t)
  rw [div_le_iff₀ hpos]
  linarith [one_sub_mul_norm_add_mul_norm_le_dragomir x y ht]

/-- **Dragomir's normed-segment min-quotient bound**: for `t ∈ Set.Ioo (0 : ℝ) 1`,
`‖x‖ + ‖y‖ - ‖x + y‖ ≤ ((1 - t) * ‖x‖ + t * ‖y‖ - ‖(1 - t) • x + t • y‖) / min t (1 - t)`. -/
theorem dragomir_norm_le_div_min (x y : V) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖x‖ + ‖y‖ - ‖x + y‖ ≤
      ((1 - t) * ‖x‖ + t * ‖y‖ - ‖(1 - t) • x + t • y‖) / min t (1 - t) := by
  have hpos : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
  rw [le_div_iff₀ hpos]
  linarith [norm_one_sub_smul_add_smul_le_dragomir x y (Set.Ioo_subset_Icc_self ht)]

end NormedSegment

section DragomirWitnesses

private lemma convexOn_Icc_abs_sub (c : ℝ) (a b : ℝ) :
    ConvexOn ℝ (Set.Icc a b) (fun t : ℝ ↦ |t - c|) := by
  have h := (convexOn_univ_norm (E := ℝ)).comp_affineMap
    (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ c)
  refine (h.subset (Set.subset_univ _) (convex_Icc a b)).congr fun t _ ↦ ?_
  simp [Real.norm_eq_abs]

/-- **Exact lower equality witness on `[0, 1]`**: the convex function `f(t) = |t - 1 / 2|` has
strictly positive midpoint defect `1 / 2` and attains exact equality in Dragomir's lower
interpolation bound for every `t ∈ [0, 1]` and in the `min`-quotient bound for every `t ∈ (0, 1)`,
as well as equality in the upper `max` bound at `t = 1 / 2`. -/
private theorem abs_sub_half_dragomir_eq_witness :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ |t - 1 / 2|) ∧
      0 < (|(0 : ℝ) - 1 / 2| + |(1 : ℝ) - 1 / 2|) / 2 - |(1 / 2 : ℝ) - 1 / 2| ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        |t - 1 / 2| = (1 - t) * |(0 : ℝ) - 1 / 2| + t * |(1 : ℝ) - 1 / 2| -
          2 * min t (1 - t) *
            ((|(0 : ℝ) - 1 / 2| + |(1 : ℝ) - 1 / 2|) / 2 - |(1 / 2 : ℝ) - 1 / 2|)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (|(0 : ℝ) - 1 / 2| + |(1 : ℝ) - 1 / 2|) / 2 - |(1 / 2 : ℝ) - 1 / 2| =
          ((1 - t) * |(0 : ℝ) - 1 / 2| + t * |(1 : ℝ) - 1 / 2| - |t - 1 / 2|) /
            (2 * min t (1 - t))) ∧
      ((1 - (1 / 2 : ℝ)) * |(0 : ℝ) - 1 / 2| + (1 / 2 : ℝ) * |(1 : ℝ) - 1 / 2| =
        |(1 / 2 : ℝ) - 1 / 2| + 2 * max (1 / 2 : ℝ) (1 - 1 / 2) *
          ((|(0 : ℝ) - 1 / 2| + |(1 : ℝ) - 1 / 2|) / 2 - |(1 / 2 : ℝ) - 1 / 2|)) := by
  refine ⟨convexOn_Icc_abs_sub (1 / 2) 0 1, by norm_num, fun t _ ↦ ?_, fun t ht ↦ ?_,
    by norm_num⟩
  · have hmin := two_mul_min_sub_eq 0 1 t
    norm_num at hmin ⊢
    linarith
  · have hpos : 0 < 2 * min t (1 - t) := two_mul_min_self_one_sub_pos ht
    have hmin := two_mul_min_sub_eq 0 1 t
    norm_num at hmin ⊢
    rw [eq_div_iff hpos.ne']
    linarith

/-- **Exact upper equality witness away from the midpoint on `[0, 1]`**: the convex function
`f(t) = max (1 / 4 - t) 0` has strictly positive midpoint defect `1 / 8` and attains exact equality
at `t = 1 / 4 ∈ [0, 1]` in both Dragomir's upper `max`-interpolation bound and safe `max`-quotient
bound. -/
private theorem max_quarter_sub_dragomir_upper_eq_witness :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ max (1 / 4 - t) 0) ∧
      0 < (max (1 / 4 - (0 : ℝ)) 0 + max (1 / 4 - (1 : ℝ)) 0) / 2 -
        max (1 / 4 - (1 / 2 : ℝ)) 0 ∧
      (1 - (1 / 4 : ℝ)) * max (1 / 4 - (0 : ℝ)) 0 + (1 / 4 : ℝ) * max (1 / 4 - (1 : ℝ)) 0 =
        max (1 / 4 - (1 / 4 : ℝ)) 0 + 2 * max (1 / 4 : ℝ) (1 - 1 / 4) *
          ((max (1 / 4 - (0 : ℝ)) 0 + max (1 / 4 - (1 : ℝ)) 0) / 2 -
            max (1 / 4 - (1 / 2 : ℝ)) 0) ∧
      ((1 - (1 / 4 : ℝ)) * max (1 / 4 - (0 : ℝ)) 0 + (1 / 4 : ℝ) * max (1 / 4 - (1 : ℝ)) 0 -
        max (1 / 4 - (1 / 4 : ℝ)) 0) / (2 * max (1 / 4 : ℝ) (1 - 1 / 4)) =
          (max (1 / 4 - (0 : ℝ)) 0 + max (1 / 4 - (1 : ℝ)) 0) / 2 -
            max (1 / 4 - (1 / 2 : ℝ)) 0 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have haff : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ 1 / 4 - t) := by
    have h := (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).comp_affineMap
      (AffineMap.const ℝ ℝ (1 / 4 : ℝ) - AffineMap.id ℝ ℝ)
    refine (h.subset (Set.subset_univ _) (convex_Icc 0 1)).congr fun t _ ↦ ?_
    simp
  exact haff.sup (convexOn_const 0 (convex_Icc 0 1))

/-- **Strict separation witness on `[0, 1]`**: `f(t) = t ^ 2` is convex on `[0, 1]` and at
`t = 1 / 4` satisfies strict inequality in both the lower and upper Dragomir interpolation bounds
as well as the double quotient chain `1 / 8 < 1 / 4 < 3 / 8`. -/
private theorem sq_dragomir_strict_witness :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ 2) ∧
      (1 / 4 : ℝ) ^ 2 < (1 - 1 / 4) * (0 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 : ℝ) ^ 2 -
        2 * min (1 / 4 : ℝ) (1 - 1 / 4) *
          ((((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2) - (1 / 2 : ℝ) ^ 2) ∧
      (1 - (1 / 4 : ℝ)) * (0 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 : ℝ) ^ 2 <
        (1 / 4 : ℝ) ^ 2 + 2 * max (1 / 4 : ℝ) (1 - 1 / 4) *
          ((((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2) - (1 / 2 : ℝ) ^ 2) ∧
      ((1 - (1 / 4 : ℝ)) * (0 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) /
          (2 * max (1 / 4 : ℝ) (1 - 1 / 4)) <
        (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2) - (1 / 2 : ℝ) ^ 2 ∧
      (((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / 2) - (1 / 2 : ℝ) ^ 2 <
        ((1 - (1 / 4 : ℝ)) * (0 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) /
          (2 * min (1 / 4 : ℝ) (1 - 1 / 4)) := by
  refine ⟨(convexOn_pow 2).subset (fun _ ht ↦ ht.1) (convex_Icc 0 1), ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Discontinuous-endpoint witness on `[0, 1]`**: the indicator of the boundary `{0, 1}` is
convex on `[0, 1]` despite jumping at both endpoints, has positive midpoint defect `1`, and
satisfies Dragomir's continuity-free bounds on `[0, 1]`. -/
private theorem discontinuous_endpoints_dragomir_witness :
    let f : ℝ → ℝ := fun t ↦ if t = 0 ∨ t = 1 then 1 else 0
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f ∧
      0 < (f 0 + f 1) / 2 - f (1 / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        f t ≤ (1 - t) * f 0 + t * f 1 - 2 * min t (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2)) ∧
        (1 - t) * f 0 + t * f 1 ≤ f t + 2 * max t (1 - t) * ((f 0 + f 1) / 2 - f (1 / 2))) := by
  intro f
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    by_cases hxy0 : a * x + b * y = 0
    · have hax : a * x = 0 := by nlinarith [hx.1, hy.1]
      have hby : b * y = 0 := by nlinarith [hx.1, hy.1]
      have hfx : a * f x = a := by
        rcases mul_eq_zero.mp hax with rfl | rfl <;> simp [f]
      have hfy : b * f y = b := by
        rcases mul_eq_zero.mp hby with rfl | rfl <;> simp [f]
      simp [f, hxy0, hfx, hfy, hab]
    · by_cases hxy1 : a * x + b * y = 1
      · have hax : a * (1 - x) = 0 := by nlinarith [hx.2, hy.2]
        have hby : b * (1 - y) = 0 := by nlinarith [hx.2, hy.2]
        have hfx : a * f x = a := by
          rcases mul_eq_zero.mp hax with rfl | hx1
          · simp
          · have : x = 1 := by linarith
            simp [f, this]
        have hfy : b * f y = b := by
          rcases mul_eq_zero.mp hby with rfl | hy1
          · simp
          · have : y = 1 := by linarith
            simp [f, this]
        simp [f, hxy1, hfx, hfy, hab]
      · have _hfx0 : 0 ≤ f x := by dsimp [f]; split_ifs <;> norm_num
        have _hfy0 : 0 ≤ f y := by dsimp [f]; split_ifs <;> norm_num
        simp only [f, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hxy0, hxy1⟩))]
        positivity
  refine ⟨hconv, by norm_num [f], fun t ht ↦
    ⟨ConvexOn.dragomir_le_sub_min_unit hconv ht, ConvexOn.dragomir_le_add_max_unit hconv ht⟩⟩

/-- **General `[1, 3]` interval sharpness and separation witnesses**: on `[1, 3]`,
`g(x) = |x - 2|` attains exact equality in Dragomir's scaled lower bound on `[1, 3]` and in the
`min`-quotient bound on `(1, 3)`, while `h(x) = x ^ 2` gives strict separation at `x = 3 / 2` in
both pointwise scaled bounds and both quotient bounds (`1 / 2 < 1 < 3 / 2`). -/
private theorem dragomir_Icc_one_three_witness :
    ConvexOn ℝ (Set.Icc (1 : ℝ) 3) (fun x : ℝ ↦ |x - 2|) ∧
      (∀ x ∈ Set.Icc (1 : ℝ) 3,
        2 * min (x - 1) (3 - x) *
            ((|(1 : ℝ) - 2| + |(3 : ℝ) - 2|) / 2 - |((1 + 3 : ℝ) / 2) - 2|) =
          (3 - x) * |(1 : ℝ) - 2| + (x - 1) * |(3 : ℝ) - 2| - (3 - 1) * |x - 2|) ∧
      (∀ x ∈ Set.Ioo (1 : ℝ) 3,
        (|(1 : ℝ) - 2| + |(3 : ℝ) - 2|) / 2 - |((1 + 3 : ℝ) / 2) - 2| =
          ((3 - x) * |(1 : ℝ) - 2| + (x - 1) * |(3 : ℝ) - 2| - (3 - 1) * |x - 2|) /
            (2 * min (x - 1) (3 - x))) ∧
      ConvexOn ℝ (Set.Icc (1 : ℝ) 3) (fun x : ℝ ↦ x ^ 2) ∧
      ((3 - 1 : ℝ) * (3 / 2 : ℝ) ^ 2 <
        (3 - (3 / 2 : ℝ)) * (1 : ℝ) ^ 2 + ((3 / 2 : ℝ) - 1) * (3 : ℝ) ^ 2 -
          2 * min ((3 / 2 : ℝ) - 1) (3 - (3 / 2 : ℝ)) *
            ((((1 : ℝ) ^ 2 + (3 : ℝ) ^ 2) / 2) - ((1 + 3 : ℝ) / 2) ^ 2) ∧
      (3 - (3 / 2 : ℝ)) * (1 : ℝ) ^ 2 + ((3 / 2 : ℝ) - 1) * (3 : ℝ) ^ 2 <
        (3 - 1 : ℝ) * (3 / 2 : ℝ) ^ 2 +
          2 * max ((3 / 2 : ℝ) - 1) (3 - (3 / 2 : ℝ)) *
            ((((1 : ℝ) ^ 2 + (3 : ℝ) ^ 2) / 2) - ((1 + 3 : ℝ) / 2) ^ 2) ∧
      ((3 - (3 / 2 : ℝ)) * (1 : ℝ) ^ 2 + ((3 / 2 : ℝ) - 1) * (3 : ℝ) ^ 2 -
          (3 - 1 : ℝ) * (3 / 2 : ℝ) ^ 2) /
          (2 * max ((3 / 2 : ℝ) - 1) (3 - (3 / 2 : ℝ))) <
        (((1 : ℝ) ^ 2 + (3 : ℝ) ^ 2) / 2) - ((1 + 3 : ℝ) / 2) ^ 2 ∧
      (((1 : ℝ) ^ 2 + (3 : ℝ) ^ 2) / 2) - ((1 + 3 : ℝ) / 2) ^ 2 <
        ((3 - (3 / 2 : ℝ)) * (1 : ℝ) ^ 2 + ((3 / 2 : ℝ) - 1) * (3 : ℝ) ^ 2 -
          (3 - 1 : ℝ) * (3 / 2 : ℝ) ^ 2) /
          (2 * min ((3 / 2 : ℝ) - 1) (3 - (3 / 2 : ℝ)))) := by
  refine ⟨convexOn_Icc_abs_sub 2 1 3, fun x _ ↦ ?_, fun x hx ↦ ?_,
    (convexOn_pow 2).subset (fun _ hx ↦ zero_le_one.trans hx.1) (convex_Icc 1 3), ?_⟩
  · have hmin := two_mul_min_sub_eq 1 3 x
    norm_num at hmin ⊢
    linarith
  · have hpos : 0 < 2 * min (x - 1) (3 - x) := two_mul_min_sub_pos hx
    have hmin := two_mul_min_sub_eq 1 3 x
    norm_num at hmin ⊢
    rw [eq_div_iff hpos.ne']
    linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end DragomirWitnesses

end IntervalJensen

end PaperLib
