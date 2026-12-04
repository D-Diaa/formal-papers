module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.Martingale.Transform.Isometry
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Dzhaparidze–van Zanten and Fan–Grama–Liu Martingale Exponential Supermartingales

This module develops the truncated quadratic variation processes, cumulant and rate functions,
exponential supermartingales, and concentration inequalities of Dzhaparidze–van Zanten (2001) and
Fan–Grama–Liu (2015, 2017) for discrete-time square-integrable martingale-difference sequences
without uniform upper bounds on the increments:

1. **Analytic cumulant and rate functions** (`MeasureTheory.dzhaparidzePsi`,
   `MeasureTheory.fanGramaLiuPhi`, `MeasureTheory.fanGramaLiuRate`,
   `MeasureTheory.fanGramaLiuOptLambda`): built on `ProbabilityTheory.bennettPhi` and
   `ProbabilityTheory.bennettRate`, with Legendre–Fenchel duality, Bernstein–Freedman rational
   comparisons, and pointwise truncated exponential majorants.
2. **Truncated quadratic variations** (`MeasureTheory.truncUpperQuadVar`,
   `MeasureTheory.truncLowerCondQuadVar`, `MeasureTheory.fanGramaLiuVar`,
   `MeasureTheory.dzhaparidzeVar`): one-sided split variation $B_n(y)$ and two-sided variation
   $H_n^y$, their $y = 0$ sign-split form, reduction to `MeasureTheory.predictableQuadVariation`
   under bounded increments, and the almost-sure inequality $B_n(y) \le H_n^y$.
3. **Exponential supermartingales and tail inequalities** (`MeasureTheory.fanGramaLiuExpProcess`,
   `MeasureTheory.dzhaparidzeExpProcess`): supermartingale and unit-expectation bounds,
   Dzhaparidze–van Zanten, Fan–Grama–Liu, Bernstein, Delyon, and self-normalized lower-slice
   concentration bounds, plus a fair-coin separation witness on `Bool`.

## Main declarations

* `MeasureTheory.dzhaparidzePsi`, `MeasureTheory.fanGramaLiuPhi`,
  `MeasureTheory.fanGramaLiuRate`, `MeasureTheory.fanGramaLiuOptLambda`,
  `MeasureTheory.one_div_one_add_div_three_le_dzhaparidzePsi`,
  `MeasureTheory.fanGramaLiuPhi_le_freedman`,
  `MeasureTheory.mul_sub_fanGramaLiuPhi_le_rate`,
  `MeasureTheory.fanGramaLiuOptLambda_mul_sub_eq_rate`,
  `MeasureTheory.bernstein_le_fanGramaLiuRate`,
  `MeasureTheory.exp_mul_sub_fanGramaLiuPhi_le`,
  `MeasureTheory.exp_mul_sub_dzhaparidze_le`: analytic cumulants, rate comparisons, and pointwise
  truncated exponential inequalities.
* `MeasureTheory.truncUpperQuadVar`, `MeasureTheory.truncLowerCondQuadVar`,
  `MeasureTheory.fanGramaLiuVar`, `MeasureTheory.dzhaparidzeVar`,
  `MeasureTheory.fanGramaLiuVar_ae_le_dzhaparidzeVar`,
  `MeasureTheory.fanGramaLiuVar_ae_eq_predictableQuadVariation`,
  `MeasureTheory.dzhaparidzeVar_ae_eq_predictableQuadVariation`: truncated quadratic variations.
* `MeasureTheory.fanGramaLiuExpProcess`, `MeasureTheory.dzhaparidzeExpProcess`,
  `MeasureTheory.IsMartingaleDifference.supermartingale_fanGramaLiuExpProcess`,
  `MeasureTheory.IsMartingaleDifference.integral_fanGramaLiuExpProcess_le_one`,
  `MeasureTheory.IsMartingaleDifference.supermartingale_dzhaparidzeExpProcess`,
  `MeasureTheory.IsMartingaleDifference.integral_dzhaparidzeExpProcess_le_one`: exponential
  supermartingales and unit-expectation bounds.
* `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_and_fanGramaLiuVar_le`,
  `IsMartingaleDifference.measureReal_martingaleSum_ge_and_fanGramaLiuVar_le_bernstein`,
  `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_and_fanGramaLiuVar_zero_le`,
  `MeasureTheory.IsMartingaleDifference.measureReal_martingaleSum_ge_and_dzhaparidzeVar_le`,
  `MeasureTheory.IsMartingaleDifference.measureReal_div_fanGramaLiuVar_ge_and_ge_le`,
  `MeasureTheory.IsMartingaleDifference.measureReal_div_dzhaparidzeVar_ge_and_ge_le`,
  `MeasureTheory.exists_nontrivial_fanGramaLiu_supermartingale_bool`: concentration bounds and
  fair-coin witness.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Analytic cumulant, rate, and pointwise truncated exponential inequalities -/

section AnalyticFunctions

/-- Normalized Dzhaparidze–van Zanten rate factor
`dzhaparidzePsi u = 2 * bennettRate u / u ^ 2` for `u ≠ 0`, with continuous limit `1` at `u = 0`. -/
def dzhaparidzePsi (u : ℝ) : ℝ :=
  if u = 0 then 1 else 2 * ProbabilityTheory.bennettRate u / u ^ 2

/-- Definitional unfolding of `MeasureTheory.dzhaparidzePsi`. -/
theorem dzhaparidzePsi_def (u : ℝ) :
    dzhaparidzePsi u = if u = 0 then 1 else 2 * ProbabilityTheory.bennettRate u / u ^ 2 := by
  rfl

@[simp, grind =]
theorem dzhaparidzePsi_zero : dzhaparidzePsi 0 = 1 := by simp [dzhaparidzePsi_def]

theorem dzhaparidzePsi_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    dzhaparidzePsi u = 2 * ProbabilityTheory.bennettRate u / u ^ 2 := by
  simp [dzhaparidzePsi_def, hu]

@[simp, grind =]
theorem dzhaparidzePsi_neg_one : dzhaparidzePsi (-1) = 2 := by
  rw [dzhaparidzePsi_of_ne_zero (by norm_num)]; norm_num

/-- Nonnegativity of `MeasureTheory.dzhaparidzePsi u` for every `u ≥ -1`. -/
theorem dzhaparidzePsi_nonneg {u : ℝ} (hu : -1 ≤ u) : 0 ≤ dzhaparidzePsi u := by
  rcases eq_or_ne u 0 with rfl | hne
  · simp
  · rw [dzhaparidzePsi_of_ne_zero hne]
    rcases eq_or_lt_of_le hu with rfl | hgt
    · norm_num
    · exact div_nonneg (mul_nonneg zero_le_two
        (ProbabilityTheory.bennettRate_nonneg_of_gt_neg_one hgt)) (sq_nonneg u)

private lemma bernstein_rate_le_bennettRate_neg {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    v ^ 2 / (2 * (1 - v / 3)) ≤ ProbabilityTheory.bennettRate (-v) := by
  let F : ℝ → ℝ := fun x ↦ ProbabilityTheory.bennettRate (-x) - (3 / 2 : ℝ) * (9 / (3 - x) - 3 - x)
  let F1 : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - (3 / 2 : ℝ) * (9 / (3 - x) ^ 2 - 1)
  have hB_eq : (3 / 2 : ℝ) * (9 / (3 - v) - 3 - v) = v ^ 2 / (2 * (1 - v / 3)) := by
    have h1 : (3 - v : ℝ) ≠ 0 := by linarith
    have h2 : 2 * (1 - v / 3) ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hF_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt F (F1 x) x := fun x hx ↦ by
    have h1x : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have h3x : (3 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have hrate :
        HasDerivAt (fun y : ℝ ↦ ProbabilityTheory.bennettRate (-y)) (-Real.log (1 - x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y) + y)
          ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x)) + 1) x :=
        (h1.mul (h1.log h1x)).add (hasDerivAt_id x)
      have hfn : (fun y : ℝ ↦ ProbabilityTheory.bennettRate (-y)) =
          fun y : ℝ ↦ (1 - y) * Real.log (1 - y) + y := by
        ext y; rw [ProbabilityTheory.bennettRate_def, ← sub_eq_add_neg, sub_neg_eq_add]
      rw [hfn]
      convert h2 using 1
      field_simp [h1x]; ring
    have h9 : HasDerivAt (fun y : ℝ ↦ 9 / (3 - y)) (9 / (3 - x) ^ 2) x := by
      have h3 : HasDerivAt (fun y : ℝ ↦ 3 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 3
      convert (hasDerivAt_const x (9 : ℝ)).div h3 h3x using 1; ring
    exact hrate.sub (((h9.sub_const 3).sub (hasDerivAt_id x)).const_mul (3 / 2))
  have hF1_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F1 (x ^ 2 * (9 - x) / ((1 - x) * (3 - x) ^ 3)) x := fun x hx ↦ by
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h3x : 0 < 3 - x := by linarith [hx.2]
    have hlog : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) (1 / (1 - x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      convert (h1.log h1x.ne').neg using 1; ring
    have hsq : HasDerivAt (fun y : ℝ ↦ (3 - y) ^ 2) (-2 * (3 - x)) x := by
      have h3 : HasDerivAt (fun y : ℝ ↦ 3 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 3
      convert h3.pow 2 using 1; ring
    have hrat : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * (9 / (3 - y) ^ 2 - 1))
        (27 / (3 - x) ^ 3) x := by
      have h9 := (hasDerivAt_const x (9 : ℝ)).div hsq (pow_ne_zero 2 h3x.ne')
      convert (h9.sub_const 1).const_mul (3 / 2 : ℝ) using 1
      field_simp [h3x.ne']; ring
    convert hlog.sub hrat using 1
    field_simp [h1x.ne', h3x.ne']; ring
  have hF1_cont : ContinuousOn F1 (Set.Icc 0 v) :=
    (ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.2, hv1]).neg.sub
      (continuousOn_const.mul ((continuousOn_const.div (by fun_prop)
        fun x hx ↦ pow_ne_zero 2 (by linarith [hx.2, hv1])).sub continuousOn_const))
  have hF1_mono : MonotoneOn F1 (Set.Icc 0 v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v) hF1_cont
      (by rw [interior_Icc]; exact fun x hx ↦
        (hF1_deriv x ⟨hx.1, lt_trans hx.2 hv1⟩).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro x hx
    rw [(hF1_deriv x ⟨hx.1, lt_trans hx.2 hv1⟩).deriv]
    have : 0 < 9 - x := by linarith [hx.2]
    have : 0 < 1 - x := by linarith [hx.2]
    have : 0 < 3 - x := by linarith [hx.2]
    positivity
  have hF_mono : MonotoneOn F (Set.Icc 0 v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
      (fun x hx ↦ (hF_deriv x ⟨hx.1, lt_of_le_of_lt hx.2 hv1⟩).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun x hx ↦
        (hF_deriv x ⟨hx.1.le, lt_trans hx.2 hv1⟩).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro x hx
    rw [(hF_deriv x ⟨hx.1.le, lt_trans hx.2 hv1⟩).deriv]
    have hge := hF1_mono ⟨le_rfl, hv0⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
    have hF1_0 : F1 0 = 0 := by dsimp only [F1]; norm_num
    rwa [hF1_0] at hge
  have hle := hF_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
  have hF_0 : F 0 = 0 := by dsimp only [F]; norm_num
  rw [hF_0] at hle; dsimp only [F] at hle; linarith [hB_eq]

/-- Rational Bernstein lower bound for `MeasureTheory.dzhaparidzePsi`: for every `u ≥ -1`,
`1 / (1 + u / 3) ≤ dzhaparidzePsi u`. -/
theorem one_div_one_add_div_three_le_dzhaparidzePsi {u : ℝ} (hu : -1 ≤ u) :
    1 / (1 + u / 3) ≤ dzhaparidzePsi u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [dzhaparidzePsi_of_ne_zero hlt.ne]
    rcases eq_or_lt_of_le hu with rfl | hgt1
    · norm_num
    · have hbn := bernstein_rate_le_bennettRate_neg (v := -u) (by linarith) (by linarith)
      simp only [neg_neg, neg_sq] at hbn
      have hden : 0 < 1 + u / 3 := by linarith
      have h3u : (3 + u : ℝ) ≠ 0 := by linarith
      rw [div_le_div_iff₀ hden (sq_pos_of_ne_zero hlt.ne)]
      have hrew : u ^ 2 / (2 * (1 + u / 3)) ≤ ProbabilityTheory.bennettRate u := by
        simpa [sub_eq_add_neg, neg_div] using hbn
      have hmul := mul_le_mul_of_nonneg_left hrew (by linarith : 0 ≤ 2 * (1 + u / 3))
      have hcancel : 2 * (1 + u / 3) * (u ^ 2 / (2 * (1 + u / 3))) = u ^ 2 := by
        field_simp [hden.ne', h3u]
      linarith
  · simp
  · rw [dzhaparidzePsi_of_ne_zero hgt.ne']
    have hbn := ProbabilityTheory.bernstein_rate_le_bennettRate hgt.le
    have hden : 0 < 1 + u / 3 := by linarith
    have h3u : (3 + u : ℝ) ≠ 0 := by linarith
    rw [div_le_div_iff₀ hden (sq_pos_of_pos hgt)]
    have hmul := mul_le_mul_of_nonneg_left hbn (by linarith : 0 ≤ 2 * (1 + u / 3))
    have hcancel : 2 * (1 + u / 3) * (u ^ 2 / (2 * (1 + u / 3))) = u ^ 2 := by
      field_simp [hden.ne', h3u]
    linarith

/-- Fan–Grama–Liu / Dzhaparidze–van Zanten cumulant function
`fanGramaLiuPhi l y = bennettPhi (l * y) / y ^ 2` for `y ≠ 0`, with limit `l ^ 2 / 2` at `y = 0`. -/
def fanGramaLiuPhi (l y : ℝ) : ℝ :=
  if y = 0 then l ^ 2 / 2 else ProbabilityTheory.bennettPhi (l * y) / y ^ 2

/-- Definitional unfolding of `MeasureTheory.fanGramaLiuPhi`. -/
theorem fanGramaLiuPhi_def (l y : ℝ) :
    fanGramaLiuPhi l y =
      if y = 0 then l ^ 2 / 2 else ProbabilityTheory.bennettPhi (l * y) / y ^ 2 := by
  rfl

@[simp, grind =]
theorem fanGramaLiuPhi_zero_right (l : ℝ) : fanGramaLiuPhi l 0 = l ^ 2 / 2 := by
  simp [fanGramaLiuPhi_def]

@[simp, grind =]
theorem fanGramaLiuPhi_zero_left (y : ℝ) : fanGramaLiuPhi 0 y = 0 := by
  by_cases hy : y = 0 <;> simp [fanGramaLiuPhi_def, hy]

theorem fanGramaLiuPhi_of_ne_zero (l : ℝ) {y : ℝ} (hy : y ≠ 0) :
    fanGramaLiuPhi l y = ProbabilityTheory.bennettPhi (l * y) / y ^ 2 := by
  simp [fanGramaLiuPhi_def, hy]

/-- Nonnegativity of `MeasureTheory.fanGramaLiuPhi l y` for all `l, y : ℝ`. -/
theorem fanGramaLiuPhi_nonneg (l y : ℝ) : 0 ≤ fanGramaLiuPhi l y := by
  by_cases hy : y = 0
  · rw [hy, fanGramaLiuPhi_zero_right]; positivity
  · rw [fanGramaLiuPhi_of_ne_zero l hy]
    exact div_nonneg (ProbabilityTheory.bennettPhi_nonneg _) (sq_nonneg y)

/-- Lower quadratic comparison: for `0 ≤ l` and `0 ≤ y`, `l ^ 2 / 2 ≤ fanGramaLiuPhi l y`. -/
theorem sq_div_two_le_fanGramaLiuPhi {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) :
    l ^ 2 / 2 ≤ fanGramaLiuPhi l y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · rw [fanGramaLiuPhi_of_ne_zero l hy_pos.ne', ProbabilityTheory.bennettPhi_def,
      le_div_iff₀ (sq_pos_of_pos hy_pos)]
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hl hy_pos.le)
    nlinarith

/-- Bernstein–Freedman upper comparison: for `0 ≤ l`, `0 ≤ y`, and `l * y < 3`,
`fanGramaLiuPhi l y ≤ l ^ 2 / (2 * (1 - l * y / 3))`. -/
theorem fanGramaLiuPhi_le_freedman {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (hly : l * y < 3) :
    fanGramaLiuPhi l y ≤ l ^ 2 / (2 * (1 - l * y / 3)) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · rw [fanGramaLiuPhi_of_ne_zero l hy_pos.ne', ProbabilityTheory.bennettPhi_def,
      div_le_iff₀ (sq_pos_of_pos hy_pos)]
    have hle := Real.exp_le_one_add_add_sq_div_of_le (le_refl (l * y))
      (mul_nonneg hl hy_pos.le) hly
    have hden : 0 < 2 * (1 - l * y / 3) := by linarith
    have hrew : (l * y) ^ 2 / (2 * (1 - l * y / 3)) =
        l ^ 2 / (2 * (1 - l * y / 3)) * y ^ 2 := by field_simp [hden.ne']
    linarith

/-- Fan–Grama–Liu Legendre–Fenchel rate function
`fanGramaLiuRate x y = bennettRate (x * y) / y ^ 2` for `y ≠ 0`, with limit `x ^ 2 / 2` at
`y = 0`. -/
def fanGramaLiuRate (x y : ℝ) : ℝ :=
  if y = 0 then x ^ 2 / 2 else ProbabilityTheory.bennettRate (x * y) / y ^ 2

/-- Definitional unfolding of `MeasureTheory.fanGramaLiuRate`. -/
theorem fanGramaLiuRate_def (x y : ℝ) :
    fanGramaLiuRate x y =
      if y = 0 then x ^ 2 / 2 else ProbabilityTheory.bennettRate (x * y) / y ^ 2 := by
  rfl

@[simp, grind =]
theorem fanGramaLiuRate_zero_right (x : ℝ) : fanGramaLiuRate x 0 = x ^ 2 / 2 := by
  simp [fanGramaLiuRate_def]

@[simp, grind =]
theorem fanGramaLiuRate_zero_left (y : ℝ) : fanGramaLiuRate 0 y = 0 := by
  by_cases hy : y = 0 <;> simp [fanGramaLiuRate_def, hy]

theorem fanGramaLiuRate_of_ne_zero (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    fanGramaLiuRate x y = ProbabilityTheory.bennettRate (x * y) / y ^ 2 := by
  simp [fanGramaLiuRate_def, hy]

/-- Nonnegativity of `MeasureTheory.fanGramaLiuRate x y` for `0 ≤ x` and `0 ≤ y`. -/
theorem fanGramaLiuRate_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ fanGramaLiuRate x y := by
  by_cases hy0 : y = 0
  · rw [hy0, fanGramaLiuRate_zero_right]; positivity
  · rw [fanGramaLiuRate_of_ne_zero x hy0]
    exact div_nonneg (ProbabilityTheory.bennettRate_nonneg (mul_nonneg hx hy)) (sq_nonneg y)

/-- Relation between `MeasureTheory.fanGramaLiuRate` and `MeasureTheory.dzhaparidzePsi`:
`fanGramaLiuRate x y = (x ^ 2 / 2) * dzhaparidzePsi (x * y)`. -/
theorem fanGramaLiuRate_eq_sq_div_two_mul_dzhaparidzePsi (x y : ℝ) :
    fanGramaLiuRate x y = x ^ 2 / 2 * dzhaparidzePsi (x * y) := by
  by_cases hy : y = 0
  · subst hy; simp
  · by_cases hx : x = 0
    · subst hx; simp
    · rw [fanGramaLiuRate_of_ne_zero x hy, dzhaparidzePsi_of_ne_zero (mul_ne_zero hx hy)]
      field_simp [hx, hy]

/-- Optimal tilt `fanGramaLiuOptLambda x y = log (1 + x * y) / y` for `y ≠ 0` and `x` at `y = 0`,
attaining `MeasureTheory.fanGramaLiuRate x y`. -/
def fanGramaLiuOptLambda (x y : ℝ) : ℝ :=
  if y = 0 then x else Real.log (1 + x * y) / y

/-- Definitional unfolding of `MeasureTheory.fanGramaLiuOptLambda`. -/
theorem fanGramaLiuOptLambda_def (x y : ℝ) :
    fanGramaLiuOptLambda x y = if y = 0 then x else Real.log (1 + x * y) / y := by
  rfl

@[simp, grind =]
theorem fanGramaLiuOptLambda_zero_right (x : ℝ) : fanGramaLiuOptLambda x 0 = x := by
  simp [fanGramaLiuOptLambda_def]

@[simp, grind =]
theorem fanGramaLiuOptLambda_zero_left (y : ℝ) : fanGramaLiuOptLambda 0 y = 0 := by
  by_cases hy : y = 0 <;> simp [fanGramaLiuOptLambda_def, hy]

/-- Nonnegativity of `MeasureTheory.fanGramaLiuOptLambda x y` for `0 ≤ x` and `0 ≤ y`. -/
theorem fanGramaLiuOptLambda_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ fanGramaLiuOptLambda x y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simpa using hx
  · simp only [fanGramaLiuOptLambda_def, hy_pos.ne', ↓reduceIte]
    exact div_nonneg (Real.log_nonneg (by nlinarith)) hy_pos.le

/-- Legendre–Fenchel upper bound: for `0 ≤ x`, `0 ≤ y`, and `l : ℝ`,
`l * x - fanGramaLiuPhi l y ≤ fanGramaLiuRate x y`. -/
theorem mul_sub_fanGramaLiuPhi_le_rate {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (l : ℝ) :
    l * x - fanGramaLiuPhi l y ≤ fanGramaLiuRate x y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp only [fanGramaLiuPhi_zero_right, fanGramaLiuRate_zero_right]
    nlinarith [sq_nonneg (l - x)]
  · rw [fanGramaLiuPhi_of_ne_zero l hy_pos.ne', fanGramaLiuRate_of_ne_zero x hy_pos.ne']
    have hdiv := div_le_div_of_nonneg_right
      (ProbabilityTheory.mul_sub_bennettPhi_le_bennettRate (mul_nonneg hx hy_pos.le) (l * y))
      (sq_nonneg y)
    have hlhs : (l * y * (x * y) - ProbabilityTheory.bennettPhi (l * y)) / y ^ 2 =
        l * x - ProbabilityTheory.bennettPhi (l * y) / y ^ 2 := by field_simp [hy_pos.ne']
    rwa [hlhs] at hdiv

/-- Exact attainment of `MeasureTheory.fanGramaLiuRate` at `MeasureTheory.fanGramaLiuOptLambda`. -/
theorem fanGramaLiuOptLambda_mul_sub_eq_rate {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fanGramaLiuOptLambda x y * x - fanGramaLiuPhi (fanGramaLiuOptLambda x y) y =
      fanGramaLiuRate x y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp; ring
  · simp only [fanGramaLiuOptLambda_def, hy_pos.ne', ↓reduceIte]
    rw [fanGramaLiuPhi_of_ne_zero _ hy_pos.ne', fanGramaLiuRate_of_ne_zero x hy_pos.ne',
      div_mul_cancel₀ _ hy_pos.ne']
    have hdual := ProbabilityTheory.mul_sub_bennettPhi_log_one_add (u := x * y) (by nlinarith)
    have hlhs : Real.log (1 + x * y) / y * x -
        ProbabilityTheory.bennettPhi (Real.log (1 + x * y)) / y ^ 2 =
        (Real.log (1 + x * y) * (x * y) -
          ProbabilityTheory.bennettPhi (Real.log (1 + x * y))) / y ^ 2 := by
      field_simp [hy_pos.ne']
    rw [hlhs, hdual]

/-- Bernstein rational lower bound: for `0 ≤ x` and `0 ≤ y`,
`x ^ 2 / (2 * (1 + x * y / 3)) ≤ fanGramaLiuRate x y`. -/
theorem bernstein_le_fanGramaLiuRate {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 / (2 * (1 + x * y / 3)) ≤ fanGramaLiuRate x y := by
  rw [fanGramaLiuRate_eq_sq_div_two_mul_dzhaparidzePsi]
  have hpsi := one_div_one_add_div_three_le_dzhaparidzePsi (u := x * y) (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_left hpsi (div_nonneg (sq_nonneg x) zero_le_two)
  have hden : 0 < 1 + x * y / 3 := by positivity
  have hrew : x ^ 2 / 2 * (1 / (1 + x * y / 3)) = x ^ 2 / (2 * (1 + x * y / 3)) := by
    field_simp [hden.ne']
  rwa [hrew] at hmul

private lemma exp_sub_sq_div_two_le_one_add {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t - t ^ 2 / 2) ≤ 1 + t := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by linarith), Real.log_exp]
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hg_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have hsub : HasDerivAt g (1 / (1 + x) - (1 - x)) x :=
      hlog.sub ((hasDerivAt_id x).sub hsq)
    convert hsub using 1
    field_simp [h1x.ne']; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (by rw [interior_Ici]; exact fun x hx ↦
        (hg_deriv x (le_of_lt hx)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro x hx
    rw [(hg_deriv x (le_of_lt hx)).deriv]
    exact div_nonneg (sq_nonneg x) (by linarith [Set.mem_Ioi.mp hx])
  have hge := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  rw [hg0] at hge; dsimp only [g] at hge; linarith

/-- **Pointwise Fan–Grama–Liu truncated exponential inequality**: for all `0 ≤ l`, `0 ≤ y`, and
`u : ℝ`,
`exp (l * u - fanGramaLiuPhi l y * (Ioi y).indicator (· ^ 2) u) ≤
1 + l * u + fanGramaLiuPhi l y * (Iic y).indicator (· ^ 2) u`. -/
theorem exp_mul_sub_fanGramaLiuPhi_le {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (u : ℝ) :
    Real.exp (l * u - fanGramaLiuPhi l y * (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) u) ≤
      1 + l * u + fanGramaLiuPhi l y * (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) u := by
  by_cases huy : u ≤ y
  · rw [Set.indicator_of_notMem (not_lt.mpr huy), mul_zero, sub_zero, Set.indicator_of_mem huy]
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [fanGramaLiuPhi_zero_right]
      have hq := Real.exp_le_one_add_add_sq_div_two_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hl huy)
      linarith [show (l * u) ^ 2 / 2 = l ^ 2 / 2 * u ^ 2 by ring]
    · rw [fanGramaLiuPhi_of_ne_zero l hy_pos.ne']
      exact ProbabilityTheory.exp_mul_le_one_add_mul_add_bennettPhi hy_pos hl huy
  · have hgt : y < u := not_le.mp huy
    rw [Set.indicator_of_mem hgt, Set.indicator_of_notMem huy, mul_zero, add_zero]
    have hmul := mul_le_mul_of_nonneg_right (sq_div_two_le_fanGramaLiuPhi hl hy) (sq_nonneg u)
    have hexp_le : l * u - fanGramaLiuPhi l y * u ^ 2 ≤ l * u - (l * u) ^ 2 / 2 := by
      linarith [show l ^ 2 / 2 * u ^ 2 = (l * u) ^ 2 / 2 by ring]
    exact (Real.exp_le_exp.mpr hexp_le).trans
      (exp_sub_sq_div_two_le_one_add (mul_nonneg hl (hy.trans hgt.le)))

/-- **Pointwise Dzhaparidze–van Zanten truncated exponential inequality**: for all `0 ≤ l`,
`0 ≤ y`, and `u : ℝ`,
`exp (l * u - fanGramaLiuPhi l y * {s | y < |s|}.indicator (· ^ 2) u) ≤
1 + l * u + fanGramaLiuPhi l y * u ^ 2`. -/
theorem exp_mul_sub_dzhaparidze_le {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (u : ℝ) :
    Real.exp (l * u - fanGramaLiuPhi l y * {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) u) ≤
      1 + l * u + fanGramaLiuPhi l y * u ^ 2 := by
  have hphi := fanGramaLiuPhi_nonneg l y
  have h_up : (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) u ≤
      {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) u :=
    Set.indicator_le_indicator_of_subset (fun s hs ↦ lt_of_lt_of_le hs (le_abs_self s))
      (fun s ↦ sq_nonneg s) u
  have h_lo : (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) u ≤ u ^ 2 :=
    Set.indicator_le_self' (fun s _ ↦ sq_nonneg s) u
  have hstep1 : Real.exp (l * u - fanGramaLiuPhi l y *
      {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) u) ≤
      Real.exp (l * u - fanGramaLiuPhi l y * (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) u) :=
    Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left h_up hphi) _)
  have hstep2 := exp_mul_sub_fanGramaLiuPhi_le hl hy u
  have hstep3 : fanGramaLiuPhi l y * (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) u ≤
      fanGramaLiuPhi l y * u ^ 2 := mul_le_mul_of_nonneg_left h_lo hphi
  linarith

private lemma mul_sub_fanGramaLiuPhi_upper {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (u : ℝ) :
    l * u - fanGramaLiuPhi l y * (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) u ≤ l * y + 1 / 2 := by
  by_cases huy : u ≤ y
  · rw [Set.indicator_of_notMem (not_lt.mpr huy), mul_zero, sub_zero]
    linarith [mul_le_mul_of_nonneg_left huy hl]
  · rw [Set.indicator_of_mem (not_le.mp huy)]
    have hmul := mul_le_mul_of_nonneg_right (sq_div_two_le_fanGramaLiuPhi hl hy) (sq_nonneg u)
    have hrew : l ^ 2 / 2 * u ^ 2 = (l * u) ^ 2 / 2 := by ring
    nlinarith [sq_nonneg (l * u - 1), mul_nonneg hl hy]

private lemma mul_sub_dzhaparidze_upper {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (u : ℝ) :
    l * u - fanGramaLiuPhi l y * {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) u ≤
      l * y + 1 / 2 := by
  have h_up : (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) u ≤
      {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) u :=
    Set.indicator_le_indicator_of_subset (fun s hs ↦ lt_of_lt_of_le hs (le_abs_self s))
      (fun s ↦ sq_nonneg s) u
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left h_up (fanGramaLiuPhi_nonneg l y)) _).trans
    (mul_sub_fanGramaLiuPhi_upper hl hy u)

end AnalyticFunctions

/-! ### Truncated quadratic variations and Dzhaparidze–van Zanten variation processes -/

section VariationProcesses

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Upper-truncated pathwise quadratic variation
`[S]_n(y)(ω) = ∑ k ∈ Finset.range n, (Ioi y).indicator (· ^ 2) (ξ k ω)`. -/
def truncUpperQuadVar (ξ : ℕ → Ω → ℝ) (y : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω)

theorem truncUpperQuadVar_def (ξ : ℕ → Ω → ℝ) (y : ℝ) (n : ℕ) (ω : Ω) :
    truncUpperQuadVar ξ y n ω =
      ∑ k ∈ Finset.range n, (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω) := by rfl

@[simp, grind =]
theorem truncUpperQuadVar_zero (ξ : ℕ → Ω → ℝ) (y : ℝ) (ω : Ω) :
    truncUpperQuadVar ξ y 0 ω = 0 := by simp [truncUpperQuadVar_def]

@[simp, grind =]
theorem truncUpperQuadVar_succ (ξ : ℕ → Ω → ℝ) (y : ℝ) (n : ℕ) (ω : Ω) :
    truncUpperQuadVar ξ y (n + 1) ω =
      truncUpperQuadVar ξ y n ω + (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) (ξ n ω) := by
  rw [truncUpperQuadVar_def, Finset.sum_range_succ, ← truncUpperQuadVar_def]

theorem truncUpperQuadVar_nonneg (ξ : ℕ → Ω → ℝ) (y : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ truncUpperQuadVar ξ y n ω :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

/-- At threshold `y = 0`, `MeasureTheory.truncUpperQuadVar` equals the positive-part quadratic
variation `∑ k ∈ Finset.range n, (max (ξ k ω) 0) ^ 2`. -/
theorem truncUpperQuadVar_zero_thresh (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    truncUpperQuadVar ξ 0 n ω = ∑ k ∈ Finset.range n, (max (ξ k ω) 0) ^ 2 := by
  rw [truncUpperQuadVar_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : 0 < ξ k ω
  · rw [Set.indicator_of_mem h, max_eq_left h.le]
  · rw [Set.indicator_of_notMem h, max_eq_right (not_lt.mp h), zero_pow (by norm_num)]

/-- Lower-truncated predictable conditional quadratic variation
`⟨S⟩_n(y)(ω) = ∑ k ∈ Finset.range n, μ[(Iic y).indicator (· ^ 2) ∘ ξ k | ℱ k] ω`. -/
def truncLowerCondQuadVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') | ℱ k] ω

theorem truncLowerCondQuadVar_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) :
    truncLowerCondQuadVar ξ ℱ μ y n ω =
      ∑ k ∈ Finset.range n,
        μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') | ℱ k] ω := by rfl

@[simp, grind =]
theorem truncLowerCondQuadVar_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (ω : Ω) :
    truncLowerCondQuadVar ξ ℱ μ y 0 ω = 0 := by simp [truncLowerCondQuadVar_def]

@[simp, grind =]
theorem truncLowerCondQuadVar_succ (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) :
    truncLowerCondQuadVar ξ ℱ μ y (n + 1) ω =
      truncLowerCondQuadVar ξ ℱ μ y n ω +
        μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ n ω') | ℱ n] ω := by
  rw [truncLowerCondQuadVar_def, Finset.sum_range_succ, ← truncLowerCondQuadVar_def]

theorem ae_nonneg_truncLowerCondQuadVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ truncLowerCondQuadVar ξ ℱ μ y n ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range n : Set ℕ),
      0 ≤ μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') | ℱ k] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      condExp_nonneg (ae_of_all _ fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
  filter_upwards [hall] with ω hω using Finset.sum_nonneg fun k hk ↦ hω k hk

/-- At threshold `y = 0`, `MeasureTheory.truncLowerCondQuadVar` equals the conditional negative-part
quadratic variation. -/
theorem truncLowerCondQuadVar_zero_thresh (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    truncLowerCondQuadVar ξ ℱ μ 0 n ω =
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ (max (-ξ k ω') 0) ^ 2 | ℱ k] ω := by
  rw [truncLowerCondQuadVar_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfn : (fun ω' ↦ (Set.Iic (0 : ℝ)).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω')) =
      fun ω' ↦ (max (-ξ k ω') 0) ^ 2 := by
    ext ω'; by_cases h : ξ k ω' ≤ 0
    · rw [Set.indicator_of_mem h, max_eq_left (neg_nonneg.mpr h), neg_sq]
    · rw [Set.indicator_of_notMem h, max_eq_right (by linarith), zero_pow (by norm_num)]
  rw [hfn]

/-- Fan–Grama–Liu mixed truncated variation process
$B_n(y)(\omega) = [S]_n(y)(\omega) + \langle S \rangle_n(y)(\omega)$. -/
def fanGramaLiuVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  truncUpperQuadVar ξ y n ω + truncLowerCondQuadVar ξ ℱ μ y n ω

theorem fanGramaLiuVar_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) :
    fanGramaLiuVar ξ ℱ μ y n ω =
      truncUpperQuadVar ξ y n ω + truncLowerCondQuadVar ξ ℱ μ y n ω := by rfl

@[simp, grind =]
theorem fanGramaLiuVar_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (ω : Ω) :
    fanGramaLiuVar ξ ℱ μ y 0 ω = 0 := by simp [fanGramaLiuVar_def]

@[simp, grind =]
theorem fanGramaLiuVar_succ (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) :
    fanGramaLiuVar ξ ℱ μ y (n + 1) ω =
      fanGramaLiuVar ξ ℱ μ y n ω +
        ((Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) (ξ n ω) +
          μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ n ω') | ℱ n] ω) := by
  simp only [fanGramaLiuVar_def, truncUpperQuadVar_succ, truncLowerCondQuadVar_succ]; ring

theorem ae_nonneg_fanGramaLiuVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ fanGramaLiuVar ξ ℱ μ y n ω := by
  filter_upwards [ae_nonneg_truncLowerCondQuadVar ξ ℱ μ y n] with ω hω
  exact add_nonneg (truncUpperQuadVar_nonneg ξ y n ω) hω

/-- Strong adaptedness of `MeasureTheory.fanGramaLiuVar`. -/
theorem stronglyAdapted_fanGramaLiuVar {ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} (μ : Measure Ω)
    (y : ℝ) (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) :
    StronglyAdapted ℱ (fanGramaLiuVar ξ ℱ μ y) := fun n ↦ by
  have hm_up : Measurable (fun s : ℝ ↦ (Set.Ioi y).indicator (fun t : ℝ ↦ t ^ 2) s) :=
    (measurable_id.pow_const 2).indicator measurableSet_Ioi
  have h1 : StronglyMeasurable[ℱ n] (truncUpperQuadVar ξ y n) := by
    rw [show truncUpperQuadVar ξ y n =
        ∑ k ∈ Finset.range n, fun ω ↦ (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω) by
      ext ω; simp only [truncUpperQuadVar_def, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hm_up.comp ((hξ k).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).measurable).stronglyMeasurable
  have h2 : StronglyMeasurable[ℱ n] (truncLowerCondQuadVar ξ ℱ μ y n) := by
    rw [show truncLowerCondQuadVar ξ ℱ μ y n =
        ∑ k ∈ Finset.range n,
          μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') | ℱ k] by
      ext ω; simp only [truncLowerCondQuadVar_def, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp hk).le)
  exact h1.add h2

/-- Dzhaparidze–van Zanten second-order variation process
$H_n^y(\omega) = \sum_{k=0}^{n-1} \xi_k(\omega)^2 \mathbf{1}_{\{|\xi_k(\omega)| > y\}} +
\sum_{k=0}^{n-1} \mathbb{E}_\mu[\xi_k^2 \mid \mathcal{F}_k](\omega)$. -/
def dzhaparidzeVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω)) +
    ∑ k ∈ Finset.range n, μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω

theorem dzhaparidzeVar_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) :
    dzhaparidzeVar ξ ℱ μ y n ω =
      (∑ k ∈ Finset.range n, {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω)) +
        ∑ k ∈ Finset.range n, μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω := by rfl

@[simp, grind =]
theorem dzhaparidzeVar_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (ω : Ω) :
    dzhaparidzeVar ξ ℱ μ y 0 ω = 0 := by simp [dzhaparidzeVar_def]

@[simp, grind =]
theorem dzhaparidzeVar_succ (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) :
    dzhaparidzeVar ξ ℱ μ y (n + 1) ω =
      dzhaparidzeVar ξ ℱ μ y n ω +
        ({s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (ξ n ω) +
          μ[fun ω' ↦ (ξ n ω') ^ 2 | ℱ n] ω) := by
  simp only [dzhaparidzeVar_def, Finset.sum_range_succ]; ring

theorem ae_nonneg_dzhaparidzeVar (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ dzhaparidzeVar ξ ℱ μ y n ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range n : Set ℕ),
      0 ≤ μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [hall] with ω hω
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    (Finset.sum_nonneg fun k hk ↦ hω k hk)

/-- Strong adaptedness of `MeasureTheory.dzhaparidzeVar`. -/
theorem stronglyAdapted_dzhaparidzeVar {ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} (μ : Measure Ω)
    (y : ℝ) (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) :
    StronglyAdapted ℱ (dzhaparidzeVar ξ ℱ μ y) := fun n ↦ by
  have hm_abs : Measurable (fun s : ℝ ↦ {t : ℝ | y < |t|}.indicator (fun t : ℝ ↦ t ^ 2) s) :=
    (measurable_id.pow_const 2).indicator
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have h1 : StronglyMeasurable[ℱ n]
      (fun ω ↦ ∑ k ∈ Finset.range n,
        {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω)) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range n,
          {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω)) =
        ∑ k ∈ Finset.range n, fun ω ↦ {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω) by
      ext ω; simp only [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hm_abs.comp ((hξ k).mono
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).measurable).stronglyMeasurable
  have h2 : StronglyMeasurable[ℱ n]
      (fun ω ↦ ∑ k ∈ Finset.range n, μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range n, μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω) =
        ∑ k ∈ Finset.range n, μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] by
      ext ω; simp only [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp hk).le)
  exact h1.add h2

/-- Almost-sure domination $B_n(y) \le H_n^y$ for square-integrable increments. -/
theorem fanGramaLiuVar_ae_le_dzhaparidzeVar {ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    (y : ℝ) {n : ℕ} (hmeas : ∀ k < n, AEStronglyMeasurable (ξ k) μ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ) :
    fanGramaLiuVar ξ ℱ μ y n ≤ᵐ[μ] dzhaparidzeVar ξ ℱ μ y n := by
  have hm_ind : Measurable (fun s : ℝ ↦ (Set.Iic y).indicator (fun t : ℝ ↦ t ^ 2) s) :=
    (measurable_id.pow_const 2).indicator measurableSet_Iic
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range n : Set ℕ),
      μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') | ℱ k] ω ≤
        μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω := by
    refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hint : Integrable (fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω')) μ :=
      (hsq k hkn).mono' (hm_ind.comp_aemeasurable (hmeas k hkn).aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω' ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
          exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) _)
    exact condExp_mono hint (hsq k hkn)
      (ae_of_all _ fun ω' ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) _)
  filter_upwards [hall] with ω hω
  rw [fanGramaLiuVar_def, truncUpperQuadVar_def, truncLowerCondQuadVar_def, dzhaparidzeVar_def]
  exact add_le_add (Finset.sum_le_sum fun k _ ↦ Set.indicator_le_indicator_of_subset
      (fun s hs ↦ lt_of_lt_of_le hs (le_abs_self s)) (fun s ↦ sq_nonneg s) (ξ k ω))
    (Finset.sum_le_sum fun k hk ↦ hω k hk)

/-- Under `ξ k ≤ y` a.e. for all `k < n`, `MeasureTheory.fanGramaLiuVar` reduces a.e. to
`MeasureTheory.predictableQuadVariation (martingaleSum ξ)`. -/
theorem fanGramaLiuVar_ae_eq_predictableQuadVariation {ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} (y : ℝ) {n : ℕ} (hb : ∀ k < n, ∀ᵐ ω ∂μ, ξ k ω ≤ y) :
    fanGramaLiuVar ξ ℱ μ y n =ᵐ[μ] predictableQuadVariation (martingaleSum ξ) ℱ μ n := by
  have hall_up : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range n : Set ℕ), ξ k ω ≤ y :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hb k (Finset.mem_range.mp hk)
  have hall_lo : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range n : Set ℕ),
      μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') | ℱ k] ω =
        μ[fun ω' ↦ ‖martingaleSum ξ (k + 1) ω' - martingaleSum ξ k ω'‖ ^ 2 | ℱ k] ω := by
    refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ condExp_congr_ae ?_
    filter_upwards [hb k (Finset.mem_range.mp hk)] with ω' hω'
    rw [Set.indicator_of_mem hω', martingaleSum_succ, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
  filter_upwards [hall_up, hall_lo] with ω hup hlo
  rw [fanGramaLiuVar_def, truncUpperQuadVar_def, truncLowerCondQuadVar_def,
    predictableQuadVariation_def,
    Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (not_lt.mpr (hup k hk)) _, zero_add]
  exact Finset.sum_congr rfl fun k hk ↦ hlo k hk

/-- Under `|ξ k| ≤ y` a.e. for all `k < n`, `MeasureTheory.dzhaparidzeVar` reduces a.e. to
`MeasureTheory.predictableQuadVariation (martingaleSum ξ)`. -/
theorem dzhaparidzeVar_ae_eq_predictableQuadVariation {ξ : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} (y : ℝ) {n : ℕ} (hb : ∀ k < n, ∀ᵐ ω ∂μ, |ξ k ω| ≤ y) :
    dzhaparidzeVar ξ ℱ μ y n =ᵐ[μ] predictableQuadVariation (martingaleSum ξ) ℱ μ n := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range n : Set ℕ), |ξ k ω| ≤ y :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hb k (Finset.mem_range.mp hk)
  filter_upwards [hall] with ω hω
  rw [dzhaparidzeVar_def, predictableQuadVariation_def,
    Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (not_lt.mpr (hω k hk)) _, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun ω' ↦ (ξ k ω') ^ 2) =
      fun ω' ↦ ‖martingaleSum ξ (k + 1) ω' - martingaleSum ξ k ω'‖ ^ 2 by
    ext ω'; rw [martingaleSum_succ, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]]

end VariationProcesses

/-! ### Exponential supermartingales and unit-expectation bounds -/

section ExponentialSupermartingales

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Fan–Grama–Liu exponential supermartingale process
`U_n(l, y)(ω) = exp (l * martingaleSum ξ n ω - fanGramaLiuPhi l y * fanGramaLiuVar ξ ℱ μ y n ω)`. -/
def fanGramaLiuExpProcess (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (l * martingaleSum ξ n ω - fanGramaLiuPhi l y * fanGramaLiuVar ξ ℱ μ y n ω)

theorem fanGramaLiuExpProcess_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (n : ℕ) (ω : Ω) :
    fanGramaLiuExpProcess ξ ℱ μ l y n ω =
      Real.exp (l * martingaleSum ξ n ω - fanGramaLiuPhi l y * fanGramaLiuVar ξ ℱ μ y n ω) := by
  rfl

@[simp, grind =]
theorem fanGramaLiuExpProcess_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (ω : Ω) : fanGramaLiuExpProcess ξ ℱ μ l y 0 ω = 1 := by
  simp [fanGramaLiuExpProcess_def]

@[simp, grind =]
theorem fanGramaLiuExpProcess_zero_lambda (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) : fanGramaLiuExpProcess ξ ℱ μ 0 y n ω = 1 := by
  simp [fanGramaLiuExpProcess_def]

theorem fanGramaLiuExpProcess_pos (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (n : ℕ) (ω : Ω) : 0 < fanGramaLiuExpProcess ξ ℱ μ l y n ω := Real.exp_pos _

theorem fanGramaLiuExpProcess_nonneg (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ fanGramaLiuExpProcess ξ ℱ μ l y n ω := (Real.exp_pos _).le

/-- Dzhaparidze–van Zanten exponential supermartingale process
`E_n(l, y)(ω) = exp (l * martingaleSum ξ n ω - fanGramaLiuPhi l y * dzhaparidzeVar ξ ℱ μ y n ω)`. -/
def dzhaparidzeExpProcess (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (l * martingaleSum ξ n ω - fanGramaLiuPhi l y * dzhaparidzeVar ξ ℱ μ y n ω)

theorem dzhaparidzeExpProcess_def (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (n : ℕ) (ω : Ω) :
    dzhaparidzeExpProcess ξ ℱ μ l y n ω =
      Real.exp (l * martingaleSum ξ n ω - fanGramaLiuPhi l y * dzhaparidzeVar ξ ℱ μ y n ω) := by
  rfl

@[simp, grind =]
theorem dzhaparidzeExpProcess_zero (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (ω : Ω) : dzhaparidzeExpProcess ξ ℱ μ l y 0 ω = 1 := by
  simp [dzhaparidzeExpProcess_def]

@[simp, grind =]
theorem dzhaparidzeExpProcess_zero_lambda (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (y : ℝ) (n : ℕ) (ω : Ω) : dzhaparidzeExpProcess ξ ℱ μ 0 y n ω = 1 := by
  simp [dzhaparidzeExpProcess_def]

theorem dzhaparidzeExpProcess_pos (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (n : ℕ) (ω : Ω) : 0 < dzhaparidzeExpProcess ξ ℱ μ l y n ω := Real.exp_pos _

theorem dzhaparidzeExpProcess_nonneg (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (l y : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ dzhaparidzeExpProcess ξ ℱ μ l y n ω := (Real.exp_pos _).le

private lemma supermartingale_exp_sum_sub_split {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    {g h : ℝ → ℝ} {l c M : ℝ} (hc : 0 ≤ c) (hg : Measurable g)
    (hupper : ∀ s, l * s - c * g s ≤ M) (hh_nn : ∀ s, 0 ≤ h s)
    (hh_int : ∀ k, Integrable (fun ω ↦ h (ξ k ω)) μ)
    (hpt : ∀ s, Real.exp (l * s - c * g s) ≤ 1 + l * s + c * h s) :
    Supermartingale (fun n ω ↦ Real.exp (l * martingaleSum ξ n ω -
      c * ((∑ k ∈ Finset.range n, g (ξ k ω)) +
        ∑ k ∈ Finset.range n, μ[fun ω' ↦ h (ξ k ω') | ℱ k] ω))) ℱ μ := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (l * martingaleSum ξ n ω -
    c * ((∑ k ∈ Finset.range n, g (ξ k ω)) +
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ h (ξ k ω') | ℱ k] ω))
  have hadp : StronglyAdapted ℱ Z := fun n ↦ by
    have hS : StronglyMeasurable[ℱ n] (martingaleSum ξ n) := by
      rw [show martingaleSum ξ n = ∑ k ∈ Finset.range n, ξ k by
        ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        (hξ.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    have hg_m : StronglyMeasurable[ℱ n] (fun ω ↦ ∑ k ∈ Finset.range n, g (ξ k ω)) := by
      rw [show (fun ω ↦ ∑ k ∈ Finset.range n, g (ξ k ω)) =
          ∑ k ∈ Finset.range n, fun ω ↦ g (ξ k ω) by ext ω; simp only [Finset.sum_apply]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        (hg.comp ((hξ.stronglyMeasurable_succ k).mono
          (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).measurable).stronglyMeasurable
    have hh_m : StronglyMeasurable[ℱ n]
        (fun ω ↦ ∑ k ∈ Finset.range n, μ[fun ω' ↦ h (ξ k ω') | ℱ k] ω) := by
      rw [show (fun ω ↦ ∑ k ∈ Finset.range n, μ[fun ω' ↦ h (ξ k ω') | ℱ k] ω) =
          ∑ k ∈ Finset.range n, μ[fun ω' ↦ h (ξ k ω') | ℱ k] by
        ext ω; simp only [Finset.sum_apply]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp hk).le)
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hS.const_mul l).sub ((hg_m.add hh_m).const_mul c))
  have hintZ : ∀ n, Integrable (Z n) μ := fun n ↦ by
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable (Real.exp (n * M)) ?_
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ (Finset.range n : Set ℕ),
        0 ≤ μ[fun ω' ↦ h (ξ k ω') | ℱ k] ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
        condExp_nonneg (ae_of_all _ fun ω' ↦ hh_nn (ξ k ω'))
    filter_upwards [hall] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hsplit : l * martingaleSum ξ n ω -
        c * ((∑ k ∈ Finset.range n, g (ξ k ω)) +
          ∑ k ∈ Finset.range n, μ[fun ω' ↦ h (ξ k ω') | ℱ k] ω) =
        (∑ k ∈ Finset.range n, (l * ξ k ω - c * g (ξ k ω))) -
          c * ∑ k ∈ Finset.range n, μ[fun ω' ↦ h (ξ k ω') | ℱ k] ω := by
      rw [martingaleSum_def, Finset.mul_sum, mul_add, Finset.mul_sum, sub_add_eq_sub_sub,
        ← Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.range n, (l * ξ k ω - c * g (ξ k ω)) ≤ n * M := by
      simpa using Finset.sum_le_card_nsmul (Finset.range n)
        (fun k ↦ l * ξ k ω - c * g (ξ k ω)) M fun k _ ↦ hupper (ξ k ω)
    have h2 : 0 ≤ c * ∑ k ∈ Finset.range n, μ[fun ω' ↦ h (ξ k ω') | ℱ k] ω :=
      mul_nonneg hc (Finset.sum_nonneg fun k hk ↦ hω k hk)
    linarith
  refine supermartingale_nat hadp hintZ fun k ↦ ?_
  let v : Ω → ℝ := μ[fun ω' ↦ h (ξ k ω') | ℱ k]
  let W : Ω → ℝ := fun ω ↦ Z k ω * Real.exp (-c * v ω)
  let G : Ω → ℝ := fun ω ↦ Real.exp (l * ξ k ω - c * g (ξ k ω))
  have hW_meas : StronglyMeasurable[ℱ k] W :=
    (hadp k).mul
      (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_condExp.const_mul _))
  have hfact : Z (k + 1) = W * G := by
    ext ω; simp only [Z, W, G, v, Pi.mul_apply, martingaleSum_succ, Finset.sum_range_succ]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hG_int : Integrable G μ :=
    Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
      ((((hξ.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).const_mul l).sub
        ((hg.comp ((hξ.stronglyMeasurable_succ k).mono
          (ℱ.le (k + 1))).measurable).stronglyMeasurable.const_mul c))).aestronglyMeasurable
      (Real.exp M) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]; exact hupper (ξ k ω))
  have hpull : μ[Z (k + 1) | ℱ k] =ᵐ[μ] W * μ[G | ℱ k] :=
    hfact ▸ condExp_mul_of_stronglyMeasurable_left hW_meas (hfact ▸ hintZ (k + 1)) hG_int
  have h12_int : Integrable (fun ω ↦ 1 + l * ξ k ω) μ :=
    (integrable_const 1).add ((hξ.integrable k).const_mul l)
  let Q : Ω → ℝ := fun ω ↦ 1 + l * ξ k ω + c * h (ξ k ω)
  have hQ_int : Integrable Q μ := h12_int.add ((hh_int k).const_mul c)
  have hcond_le : μ[G | ℱ k] ≤ᵐ[μ] μ[Q | ℱ k] :=
    condExp_mono (m := ℱ k) hG_int hQ_int (ae_of_all _ fun ω ↦ hpt (ξ k ω))
  have hcond_Q : μ[Q | ℱ k] =ᵐ[μ] fun ω ↦ 1 + l * μ[ξ k | ℱ k] ω + c * v ω := by
    have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
    have h12_eq : (fun ω' ↦ 1 + l * ξ k ω') = (fun _ : Ω ↦ (1 : ℝ)) + fun ω' ↦ l * ξ k ω' := rfl
    have hQ_eq : Q = (fun ω' ↦ 1 + l * ξ k ω') + fun ω' ↦ c * h (ξ k ω') := rfl
    have hs1 : μ[fun ω' ↦ l * ξ k ω' | ℱ k] =ᵐ[μ] l • μ[ξ k | ℱ k] := condExp_smul l (ξ k) (ℱ k)
    have hs2 : μ[fun ω' ↦ c * h (ξ k ω') | ℱ k] =ᵐ[μ] c • v :=
      condExp_smul c (fun ω' ↦ h (ξ k ω')) (ℱ k)
    filter_upwards [condExp_add h12_int ((hh_int k).const_mul c) (ℱ k),
      condExp_add (integrable_const (1 : ℝ)) ((hξ.integrable k).const_mul l) (ℱ k),
      hs1, hs2] with ω ha1 ha2 h1s h2s
    have h1 : μ[Q | ℱ k] ω =
        μ[fun ω' ↦ 1 + l * ξ k ω' | ℱ k] ω + μ[fun ω' ↦ c * h (ξ k ω') | ℱ k] ω := by
      rw [hQ_eq]; exact ha1
    have h2 : μ[fun ω' ↦ 1 + l * ξ k ω' | ℱ k] ω =
        1 + μ[fun ω' ↦ l * ξ k ω' | ℱ k] ω := by
      rw [h12_eq, ha2, Pi.add_apply, hc1]
    simp only [Pi.smul_apply, smul_eq_mul] at h1s h2s
    rw [h1, h2, h1s, h2s]
  filter_upwards [hpull, hcond_le, hcond_Q, hξ.condExp_ae_eq_zero k] with ω hp hle hq hz
  rw [hp, Pi.mul_apply]; simp only [Pi.zero_apply] at hz
  have hG_bd : μ[G | ℱ k] ω ≤ Real.exp (c * v ω) := by
    have hlin : μ[G | ℱ k] ω ≤ c * v ω + 1 := by rw [hz, mul_zero, add_zero] at hq; linarith
    exact hlin.trans (Real.add_one_le_exp _)
  calc W ω * μ[G | ℱ k] ω
      ≤ W ω * Real.exp (c * v ω) :=
        mul_le_mul_of_nonneg_left hG_bd (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = Z k ω * (Real.exp (-c * v ω) * Real.exp (c * v ω)) := by simp only [W, mul_assoc]
    _ = Z k ω := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

private def stopDiff (ξ : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ := if k < n then ξ k ω else 0

private lemma isMartingaleDifference_stopDiff {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) :
    IsMartingaleDifference (stopDiff ξ n) ℱ μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases hk : k < n
    · rw [show stopDiff ξ n k = ξ k by ext ω; simp [stopDiff, hk]]
      exact hξ.stronglyMeasurable_succ k
    · rw [show stopDiff ξ n k = fun _ ↦ (0 : ℝ) by ext ω; simp [stopDiff, hk]]
      exact stronglyMeasurable_const
  · by_cases hk : k < n
    · rw [show stopDiff ξ n k = ξ k by ext ω; simp [stopDiff, hk]]
      exact hξ.integrable k
    · rw [show stopDiff ξ n k = fun _ ↦ (0 : ℝ) by ext ω; simp [stopDiff, hk]]
      exact integrable_const (0 : ℝ)
  · by_cases hk : k < n
    · rw [show stopDiff ξ n k = ξ k by ext ω; simp [stopDiff, hk]]
      exact hξ.condExp_ae_eq_zero k
    · rw [show stopDiff ξ n k = 0 by ext ω; simp [stopDiff, hk], condExp_zero]

private lemma integrable_sq_stopDiff {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} {n : ℕ}
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ) (k : ℕ) :
    Integrable (fun ω ↦ (stopDiff ξ n k ω) ^ 2) μ := by
  by_cases hk : k < n
  · simpa only [stopDiff, hk, ↓reduceIte] using hsq k hk
  · simpa only [stopDiff, hk, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)] using
      integrable_const (0 : ℝ)

private lemma fanGramaLiuExpProcess_stopDiff_eq (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (l y : ℝ) (n : ℕ) :
    fanGramaLiuExpProcess (stopDiff ξ n) ℱ μ l y n = fanGramaLiuExpProcess ξ ℱ μ l y n := by
  ext ω
  simp only [fanGramaLiuExpProcess_def, martingaleSum_def, fanGramaLiuVar_def,
    truncUpperQuadVar_def, truncLowerCondQuadVar_def]
  congr 1
  have h1 : ∑ k ∈ Finset.range n, stopDiff ξ n k ω = ∑ k ∈ Finset.range n, ξ k ω :=
    Finset.sum_congr rfl fun k hk ↦ by simp [stopDiff, Finset.mem_range.mp hk]
  have h2 : ∑ k ∈ Finset.range n,
      (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) (stopDiff ξ n k ω) =
      ∑ k ∈ Finset.range n, (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [stopDiff, Finset.mem_range.mp hk]
  have h3 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (stopDiff ξ n k ω') | ℱ k] ω =
      ∑ k ∈ Finset.range n,
        μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') | ℱ k] ω :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [show (fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (stopDiff ξ n k ω')) =
          fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') by
        ext ω'; simp [stopDiff, Finset.mem_range.mp hk]]
  rw [h1, h2, h3]

private lemma dzhaparidzeExpProcess_stopDiff_eq (ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (l y : ℝ) (n : ℕ) :
    dzhaparidzeExpProcess (stopDiff ξ n) ℱ μ l y n = dzhaparidzeExpProcess ξ ℱ μ l y n := by
  ext ω
  simp only [dzhaparidzeExpProcess_def, martingaleSum_def, dzhaparidzeVar_def]
  congr 1
  have h1 : ∑ k ∈ Finset.range n, stopDiff ξ n k ω = ∑ k ∈ Finset.range n, ξ k ω :=
    Finset.sum_congr rfl fun k hk ↦ by simp [stopDiff, Finset.mem_range.mp hk]
  have h2 : ∑ k ∈ Finset.range n,
      {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (stopDiff ξ n k ω) =
      ∑ k ∈ Finset.range n, {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [stopDiff, Finset.mem_range.mp hk]
  have h3 : ∑ k ∈ Finset.range n, μ[fun ω' ↦ (stopDiff ξ n k ω') ^ 2 | ℱ k] ω =
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [show (fun ω' ↦ (stopDiff ξ n k ω') ^ 2) = fun ω' ↦ (ξ k ω') ^ 2 by
        ext ω'; simp [stopDiff, Finset.mem_range.mp hk]]
  rw [h1, h2, h3]

/-- **Fan–Grama–Liu exponential supermartingale** for a square-integrable martingale-difference
sequence `ξ` on a finite measure space (`0 ≤ l`, `0 ≤ y`). -/
theorem IsMartingaleDifference.supermartingale_fanGramaLiuExpProcess {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (hsq : ∀ k, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ) {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) :
    Supermartingale (fanGramaLiuExpProcess ξ ℱ μ l y) ℱ μ := by
  have hm_up : Measurable (fun s : ℝ ↦ (Set.Ioi y).indicator (fun t : ℝ ↦ t ^ 2) s) :=
    (measurable_id.pow_const 2).indicator measurableSet_Ioi
  have hm_lo : Measurable (fun s : ℝ ↦ (Set.Iic y).indicator (fun t : ℝ ↦ t ^ 2) s) :=
    (measurable_id.pow_const 2).indicator measurableSet_Iic
  have hsup := supermartingale_exp_sum_sub_split hξ (fanGramaLiuPhi_nonneg l y) hm_up
    (mul_sub_fanGramaLiuPhi_upper hl hy)
    (fun s ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) s)
    (fun k ↦ (hsq k).mono' (f := fun ω ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω))
      (hm_lo.comp_aemeasurable (hξ.integrable k).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) _))
    (exp_mul_sub_fanGramaLiuPhi_le hl hy)
  have heq : fanGramaLiuExpProcess ξ ℱ μ l y = fun n ω ↦ Real.exp (l * martingaleSum ξ n ω -
      fanGramaLiuPhi l y *
        ((∑ k ∈ Finset.range n, (Set.Ioi y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω)) +
        ∑ k ∈ Finset.range n,
          μ[fun ω' ↦ (Set.Iic y).indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω') | ℱ k] ω)) := by
    ext n ω; rw [fanGramaLiuExpProcess_def, fanGramaLiuVar_def, truncUpperQuadVar_def,
      truncLowerCondQuadVar_def]
  rwa [heq]

/-- Integrability of `MeasureTheory.fanGramaLiuExpProcess ξ ℱ μ l y n` when `ξ k ^ 2` is integrable
for `k < n`. -/
theorem IsMartingaleDifference.integrable_fanGramaLiuExpProcess {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ) {l y : ℝ}
    (hl : 0 ≤ l) (hy : 0 ≤ y) :
    Integrable (fanGramaLiuExpProcess ξ ℱ μ l y n) μ := by
  have hint := ((isMartingaleDifference_stopDiff hξ n).supermartingale_fanGramaLiuExpProcess
    (integrable_sq_stopDiff hsq) hl hy).integrable n
  rwa [fanGramaLiuExpProcess_stopDiff_eq] at hint

/-- Unit expectation bound for `MeasureTheory.fanGramaLiuExpProcess` on a probability space. -/
theorem IsMartingaleDifference.integral_fanGramaLiuExpProcess_le_one {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ) {l y : ℝ}
    (hl : 0 ≤ l) (hy : 0 ≤ y) :
    ∫ ω, fanGramaLiuExpProcess ξ ℱ μ l y n ω ∂μ ≤ 1 := by
  have hle := ((isMartingaleDifference_stopDiff hξ n).supermartingale_fanGramaLiuExpProcess
    (integrable_sq_stopDiff hsq) hl hy).setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  simp only [Measure.restrict_univ, fanGramaLiuExpProcess_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at hle
  rwa [fanGramaLiuExpProcess_stopDiff_eq] at hle

/-- **Dzhaparidze–van Zanten exponential supermartingale** for a square-integrable
martingale-difference sequence `ξ` on a finite measure space (`0 ≤ l`, `0 ≤ y`). -/
theorem IsMartingaleDifference.supermartingale_dzhaparidzeExpProcess {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (hsq : ∀ k, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ) {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) :
    Supermartingale (dzhaparidzeExpProcess ξ ℱ μ l y) ℱ μ := by
  have hm_abs : Measurable (fun s : ℝ ↦ {t : ℝ | y < |t|}.indicator (fun t : ℝ ↦ t ^ 2) s) :=
    (measurable_id.pow_const 2).indicator
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hsup := supermartingale_exp_sum_sub_split hξ (fanGramaLiuPhi_nonneg l y) hm_abs
    (mul_sub_dzhaparidze_upper hl hy) (fun s ↦ sq_nonneg s) hsq (exp_mul_sub_dzhaparidze_le hl hy)
  have heq : dzhaparidzeExpProcess ξ ℱ μ l y = fun n ω ↦ Real.exp (l * martingaleSum ξ n ω -
      fanGramaLiuPhi l y * ((∑ k ∈ Finset.range n,
        {s : ℝ | y < |s|}.indicator (fun s : ℝ ↦ s ^ 2) (ξ k ω)) +
        ∑ k ∈ Finset.range n, μ[fun ω' ↦ (ξ k ω') ^ 2 | ℱ k] ω)) := by
    ext n ω; rw [dzhaparidzeExpProcess_def, dzhaparidzeVar_def]
  rwa [heq]

/-- Integrability of `MeasureTheory.dzhaparidzeExpProcess ξ ℱ μ l y n` when `ξ k ^ 2` is integrable
for `k < n`. -/
theorem IsMartingaleDifference.integrable_dzhaparidzeExpProcess {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ) {l y : ℝ}
    (hl : 0 ≤ l) (hy : 0 ≤ y) :
    Integrable (dzhaparidzeExpProcess ξ ℱ μ l y n) μ := by
  have hint := ((isMartingaleDifference_stopDiff hξ n).supermartingale_dzhaparidzeExpProcess
    (integrable_sq_stopDiff hsq) hl hy).integrable n
  rwa [dzhaparidzeExpProcess_stopDiff_eq] at hint

/-- Unit expectation bound for `MeasureTheory.dzhaparidzeExpProcess` on a probability space. -/
theorem IsMartingaleDifference.integral_dzhaparidzeExpProcess_le_one {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} (hξ : IsMartingaleDifference ξ ℱ μ)
    (n : ℕ) (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ) {l y : ℝ}
    (hl : 0 ≤ l) (hy : 0 ≤ y) :
    ∫ ω, dzhaparidzeExpProcess ξ ℱ μ l y n ω ∂μ ≤ 1 := by
  have hle := ((isMartingaleDifference_stopDiff hξ n).supermartingale_dzhaparidzeExpProcess
    (integrable_sq_stopDiff hsq) hl hy).setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  simp only [Measure.restrict_univ, dzhaparidzeExpProcess_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at hle
  rwa [dzhaparidzeExpProcess_stopDiff_eq] at hle

end ExponentialSupermartingales

/-! ### Concentration and self-normalized tail inequalities -/

section TailInequalities

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma measureReal_le_exp_neg_of_mgf_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {E : Set Ω} {c : ℝ} (hE : MeasurableSet E)
    (hZ_int : Integrable (fun ω ↦ Real.exp (Z ω)) μ)
    (hZ_mgf : ∫ ω, Real.exp (Z ω) ∂μ ≤ 1) (hE_le : ∀ᵐ ω ∂μ, ω ∈ E → c ≤ Z ω) :
    μ.real E ≤ Real.exp (-c) := by
  have hle : Real.exp c * μ.real E ≤ 1 := calc
    Real.exp c * μ.real E = ∫ ω, E.indicator (fun _ ↦ Real.exp c) ω ∂μ := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, Real.exp (Z ω) ∂μ := by
      refine integral_mono_ae ((integrable_const _).indicator hE) hZ_int ?_
      filter_upwards [hE_le] with ω hω_imp
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Real.exp_le_exp]; exact hω_imp hω
      · rw [Set.indicator_of_notMem hω]; exact (Real.exp_pos _).le
    _ ≤ 1 := hZ_mgf
  calc μ.real E = Real.exp (-c) * (Real.exp c * μ.real E) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-c) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-c) := mul_one _

private lemma measureReal_ge_and_le_of_phi_mgf_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V)
    {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 < v)
    (h_int : ∀ l ≥ 0, Integrable (fun ω ↦ Real.exp (l * A ω - fanGramaLiuPhi l y * V ω)) μ)
    (h_mgf : ∀ l ≥ 0, ∫ ω, Real.exp (l * A ω - fanGramaLiuPhi l y * V ω) ∂μ ≤ 1) :
    μ.real {ω | x ≤ A ω ∧ V ω ≤ v} ≤
      Real.exp (-(x ^ 2 / (2 * v) * dzhaparidzePsi (x * y / v))) := by
  let l : ℝ := fanGramaLiuOptLambda (x / v) y
  have hl : 0 ≤ l := fanGramaLiuOptLambda_nonneg (div_nonneg hx hv.le) hy
  have hrate := fanGramaLiuOptLambda_mul_sub_eq_rate (div_nonneg hx hv.le) hy
  have hc_eq : v * fanGramaLiuRate (x / v) y = x ^ 2 / (2 * v) * dzhaparidzePsi (x * y / v) := by
    rw [fanGramaLiuRate_eq_sq_div_two_mul_dzhaparidzePsi, div_mul_eq_mul_div]; field_simp [hv.ne']
  refine measureReal_le_exp_neg_of_mgf_le
    ((measurableSet_le measurable_const hA).inter (measurableSet_le hV measurable_const))
    (h_int l hl) (h_mgf l hl) (ae_of_all _ fun ω ⟨h1, h2⟩ ↦ ?_)
  have hA1 := mul_le_mul_of_nonneg_left h1 hl
  have hV2 := mul_le_mul_of_nonneg_left h2 (fanGramaLiuPhi_nonneg l y)
  have h3 : l * x - fanGramaLiuPhi l y * v = v * (l * (x / v) - fanGramaLiuPhi l y) := by
    field_simp [hv.ne']
  rw [← hc_eq, ← hrate, ← h3]; linarith

private lemma measureReal_div_ge_and_ge_of_phi_mgf_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V) (hV_nn : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ)
    (h_int : ∀ l ≥ 0, Integrable (fun ω ↦ Real.exp (l * A ω - fanGramaLiuPhi l y * V ω)) μ)
    (h_mgf : ∀ l ≥ 0, ∫ ω, Real.exp (l * A ω - fanGramaLiuPhi l y * V ω) ∂μ ≤ 1) :
    μ.real {ω | x ≤ A ω / V ω ∧ z ≤ V ω} ≤ Real.exp (-(fanGramaLiuRate x y * z)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [fanGramaLiuRate_zero_left, zero_mul, neg_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rcases le_or_gt z 0 with hz_np | hz_pos
  · have hnn : 0 ≤ -(fanGramaLiuRate x y * z) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (fanGramaLiuRate_nonneg hx_pos.le hy) hz_np]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans
      (Real.one_le_exp hnn)
  · let l : ℝ := fanGramaLiuOptLambda x y
    have hl : 0 ≤ l := fanGramaLiuOptLambda_nonneg hx_pos.le hy
    have hrate := fanGramaLiuOptLambda_mul_sub_eq_rate hx_pos.le hy
    refine measureReal_le_exp_neg_of_mgf_le
      ((measurableSet_le measurable_const (hA.div hV)).inter (measurableSet_le measurable_const hV))
      (h_int l hl) (h_mgf l hl) ?_
    filter_upwards [hV_nn] with ω _ ⟨h1, h2⟩
    have hA_ge : x * V ω ≤ A ω := (le_div_iff₀ (hz_pos.trans_le h2)).mp h1
    have h1' := mul_le_mul_of_nonneg_left hA_ge hl
    have h2' := mul_le_mul_of_nonneg_left h2 (fanGramaLiuRate_nonneg hx_pos.le hy)
    have h3 : fanGramaLiuRate x y * V ω = (l * x - fanGramaLiuPhi l y) * V ω := by rw [hrate]
    linarith

private lemma measurable_martingaleSum {ℱ : Filtration ℕ m0} {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ) : Measurable (martingaleSum ξ n) := by
  have hsm : StronglyMeasurable[ℱ n] (martingaleSum ξ n) := by
    rw [show martingaleSum ξ n = ∑ k ∈ Finset.range n, ξ k by
      ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hξ.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  exact (hsm.mono (ℱ.le n)).measurable

/-- **Fan–Grama–Liu / Dzhaparidze–van Zanten concentration inequality** for $B_n(y)$: for `0 ≤ x`,
`0 ≤ y`, and `0 < v`,
`μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fanGramaLiuVar ξ ℱ μ y n ω ≤ v} ≤
Real.exp (-(x ^ 2 / (2 * v) * dzhaparidzePsi (x * y / v)))`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_and_fanGramaLiuVar_le
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ)
    {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 < v) :
    μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fanGramaLiuVar ξ ℱ μ y n ω ≤ v} ≤
      Real.exp (-(x ^ 2 / (2 * v) * dzhaparidzePsi (x * y / v))) :=
  measureReal_ge_and_le_of_phi_mgf_le (measurable_martingaleSum hξ n)
    ((stronglyAdapted_fanGramaLiuVar μ y hξ.stronglyMeasurable_succ n).mono (ℱ.le n)).measurable
    hx hy hv
    (fun _ hl ↦ hξ.integrable_fanGramaLiuExpProcess n hsq hl hy)
    (fun _ hl ↦ hξ.integral_fanGramaLiuExpProcess_le_one n hsq hl hy)

/-- Bernstein–Freedman rational upper bound for $B_n(y)$:
`μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fanGramaLiuVar ξ ℱ μ y n ω ≤ v} ≤
Real.exp (-x ^ 2 / (2 * (v + x * y / 3)))`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_and_fanGramaLiuVar_le_bernstein
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ)
    {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 < v) :
    μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fanGramaLiuVar ξ ℱ μ y n ω ≤ v} ≤
      Real.exp (-x ^ 2 / (2 * (v + x * y / 3))) := by
  refine (hξ.measureReal_martingaleSum_ge_and_fanGramaLiuVar_le n hsq hx hy hv).trans ?_
  rw [Real.exp_le_exp, neg_div]
  have hpsi := one_div_one_add_div_three_le_dzhaparidzePsi (u := x * y / v)
    (by linarith [div_nonneg (mul_nonneg hx hy) hv.le])
  have hmul := mul_le_mul_of_nonneg_left hpsi (div_nonneg (sq_nonneg x) (by positivity : 0 ≤ 2 * v))
  have hden : 0 < v + x * y / 3 := by positivity
  have hrew : x ^ 2 / (2 * v) * (1 / (1 + x * y / v / 3)) = x ^ 2 / (2 * (v + x * y / 3)) := by
    field_simp [hv.ne', hden.ne']
  linarith

/-- **Delyon's inequality** (`y = 0` specialization): for `0 ≤ x` and `0 < v`,
`μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fanGramaLiuVar ξ ℱ μ 0 n ω ≤ v} ≤
Real.exp (-x ^ 2 / (2 * v))`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_and_fanGramaLiuVar_zero_le
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ)
    {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real {ω | x ≤ martingaleSum ξ n ω ∧ fanGramaLiuVar ξ ℱ μ 0 n ω ≤ v} ≤
      Real.exp (-x ^ 2 / (2 * v)) := by
  simpa only [mul_zero, zero_div, dzhaparidzePsi_zero, mul_one, neg_div] using
    hξ.measureReal_martingaleSum_ge_and_fanGramaLiuVar_le n hsq hx le_rfl hv

/-- **Dzhaparidze–van Zanten (2001) inequality** for $H_n^y$: for `0 ≤ x`, `0 ≤ y`, and `0 < v`,
`μ.real {ω | x ≤ martingaleSum ξ n ω ∧ dzhaparidzeVar ξ ℱ μ y n ω ≤ v} ≤
Real.exp (-(x ^ 2 / (2 * v) * dzhaparidzePsi (x * y / v)))`. -/
theorem IsMartingaleDifference.measureReal_martingaleSum_ge_and_dzhaparidzeVar_le
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ)
    {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 < v) :
    μ.real {ω | x ≤ martingaleSum ξ n ω ∧ dzhaparidzeVar ξ ℱ μ y n ω ≤ v} ≤
      Real.exp (-(x ^ 2 / (2 * v) * dzhaparidzePsi (x * y / v))) :=
  measureReal_ge_and_le_of_phi_mgf_le (measurable_martingaleSum hξ n)
    ((stronglyAdapted_dzhaparidzeVar μ y hξ.stronglyMeasurable_succ n).mono (ℱ.le n)).measurable
    hx hy hv
    (fun _ hl ↦ hξ.integrable_dzhaparidzeExpProcess n hsq hl hy)
    (fun _ hl ↦ hξ.integral_dzhaparidzeExpProcess_le_one n hsq hl hy)

/-- Self-normalized lower-slice tail bound for $B_n(y)$: for all `0 ≤ x`, `0 ≤ y`, and `z : ℝ`,
`μ.real {ω | x ≤ martingaleSum ξ n ω / fanGramaLiuVar ξ ℱ μ y n ω ∧
  z ≤ fanGramaLiuVar ξ ℱ μ y n ω} ≤ Real.exp (-(fanGramaLiuRate x y * z))`. -/
theorem IsMartingaleDifference.measureReal_div_fanGramaLiuVar_ge_and_ge_le
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    μ.real {ω | x ≤ martingaleSum ξ n ω / fanGramaLiuVar ξ ℱ μ y n ω ∧
        z ≤ fanGramaLiuVar ξ ℱ μ y n ω} ≤
      Real.exp (-(fanGramaLiuRate x y * z)) :=
  measureReal_div_ge_and_ge_of_phi_mgf_le (measurable_martingaleSum hξ n)
    ((stronglyAdapted_fanGramaLiuVar μ y hξ.stronglyMeasurable_succ n).mono (ℱ.le n)).measurable
    (ae_nonneg_fanGramaLiuVar ξ ℱ μ y n) hx hy z
    (fun _ hl ↦ hξ.integrable_fanGramaLiuExpProcess n hsq hl hy)
    (fun _ hl ↦ hξ.integral_fanGramaLiuExpProcess_le_one n hsq hl hy)

/-- Self-normalized lower-slice tail bound for $H_n^y$: for all `0 ≤ x`, `0 ≤ y`, and `z : ℝ`,
`μ.real {ω | x ≤ martingaleSum ξ n ω / dzhaparidzeVar ξ ℱ μ y n ω ∧
  z ≤ dzhaparidzeVar ξ ℱ μ y n ω} ≤ Real.exp (-(fanGramaLiuRate x y * z))`. -/
theorem IsMartingaleDifference.measureReal_div_dzhaparidzeVar_ge_and_ge_le
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hξ : IsMartingaleDifference ξ ℱ μ) (n : ℕ)
    (hsq : ∀ k < n, Integrable (fun ω ↦ (ξ k ω) ^ 2) μ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    μ.real {ω | x ≤ martingaleSum ξ n ω / dzhaparidzeVar ξ ℱ μ y n ω ∧
        z ≤ dzhaparidzeVar ξ ℱ μ y n ω} ≤
      Real.exp (-(fanGramaLiuRate x y * z)) :=
  measureReal_div_ge_and_ge_of_phi_mgf_le (measurable_martingaleSum hξ n)
    ((stronglyAdapted_dzhaparidzeVar μ y hξ.stronglyMeasurable_succ n).mono (ℱ.le n)).measurable
    (ae_nonneg_dzhaparidzeVar ξ ℱ μ y n) hx hy z
    (fun _ hl ↦ hξ.integrable_dzhaparidzeExpProcess n hsq hl hy)
    (fun _ hl ↦ hξ.integral_dzhaparidzeExpProcess_le_one n hsq hl hy)

end TailInequalities

/-! ### Non-vacuity and separation witness on the fair-coin probability space -/

section Witness

/-- Non-vacuity and strict-separation witness on the nontrivial fair-coin probability space over
`Bool`: the one-step Rademacher martingale-difference sequence satisfies
`fanGramaLiuVar d ℱ μ (1 / 2) 1 false = 1 / 2`, `fanGramaLiuVar d ℱ μ (1 / 2) 1 true = 3 / 2`,
strictly smaller everywhere than `dzhaparidzeVar d ℱ μ (1 / 2) 1 b = 2`, produces a nonnegative
exponential supermartingale, and yields a strictly nontrivial Delyon tail bound `< 1`. -/
theorem exists_nontrivial_fanGramaLiu_supermartingale_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsMartingaleDifference d ℱ μ ∧
      fanGramaLiuVar d ℱ μ (1 / 2) 1 false = 1 / 2 ∧
      fanGramaLiuVar d ℱ μ (1 / 2) 1 true = 3 / 2 ∧
      (∀ b, dzhaparidzeVar d ℱ μ (1 / 2) 1 b = 2) ∧
      (∀ b, fanGramaLiuVar d ℱ μ (1 / 2) 1 b < dzhaparidzeVar d ℱ μ (1 / 2) 1 b) ∧
      Supermartingale (fanGramaLiuExpProcess d ℱ μ 1 (1 / 2)) ℱ μ ∧
      μ.real {ω | 1 ≤ martingaleSum d 1 ω ∧ fanGramaLiuVar d ℱ μ 0 1 ω ≤ 2} ≤
        Real.exp (-1 ^ 2 / (2 * 2)) ∧
      Real.exp (-1 ^ 2 / (2 * 2)) < 1 := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let d : ℕ → Bool → ℝ := fun k ω ↦ fairCoinWalk (k + 1) ω - fairCoinWalk k ω
  have hd : IsMartingaleDifference d fairCoinFiltration μ :=
    martingale_fairCoinWalk.isMartingaleDifference_sub
  have hd0_true : d 0 true = 1 := by simp [d]
  have hd0_false : d 0 false = -1 := by simp [d]
  have hcond_lo : ∀ b,
      μ[fun ω' ↦ (Set.Iic (1 / 2 : ℝ)).indicator (fun s : ℝ ↦ s ^ 2) (d 0 ω') |
        fairCoinFiltration 0] b = 1 / 2 := fun b ↦ by
    rw [fairCoinFiltration_zero, condExp_bot, ProbabilityTheory.integral_bernoulliMeasure]
    simp only [hd0_true, hd0_false]
    rw [Set.indicator_of_notMem (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
      Set.indicator_of_mem (by norm_num : (-1 : ℝ) ≤ 1 / 2)]
    norm_num
  have hcond_sq : ∀ b, μ[fun ω' ↦ (d 0 ω') ^ 2 | fairCoinFiltration 0] b = 1 := fun b ↦ by
    have hfn : (fun ω' : Bool ↦ (d 0 ω') ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω'; cases ω' <;> simp [hd0_true, hd0_false]
    rw [hfn, condExp_const (fairCoinFiltration.le 0) (1 : ℝ)]
  have hB_false : fanGramaLiuVar d fairCoinFiltration μ (1 / 2) 1 false = 1 / 2 := by
    rw [fanGramaLiuVar_succ, fanGramaLiuVar_zero, zero_add, hcond_lo false, hd0_false,
      Set.indicator_of_notMem (by norm_num : ¬ (1 / 2 : ℝ) < -1), zero_add]
  have hB_true : fanGramaLiuVar d fairCoinFiltration μ (1 / 2) 1 true = 3 / 2 := by
    rw [fanGramaLiuVar_succ, fanGramaLiuVar_zero, zero_add, hcond_lo true, hd0_true,
      Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have hH : ∀ b, dzhaparidzeVar d fairCoinFiltration μ (1 / 2) 1 b = 2 := fun b ↦ by
    rw [dzhaparidzeVar_succ, dzhaparidzeVar_zero, zero_add, hcond_sq b]
    cases b
    · rw [hd0_false, Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) < |-1|)]; norm_num
    · rw [hd0_true, Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) < |1|)]; norm_num
  refine ⟨μ, fairCoinFiltration, d, inferInstance, hd, hB_false, hB_true, hH, ?_,
    hd.supermartingale_fanGramaLiuExpProcess (fun _ ↦ Integrable.of_finite)
      zero_le_one (by norm_num),
    hd.measureReal_martingaleSum_ge_and_fanGramaLiuVar_zero_le 1 (fun _ _ ↦ Integrable.of_finite)
      zero_le_one zero_lt_two,
    by rw [Real.exp_lt_one_iff]; norm_num⟩
  rintro (_ | _) <;> [rw [hB_false, hH]; rw [hB_true, hH]] <;> norm_num

end Witness

end MeasureTheory

end
