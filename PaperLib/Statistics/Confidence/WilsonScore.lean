module

public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Univariate Wilson Score Intervals, Newcombe Method 10, and Wald Variance Bias

Foundational theory and finite-sample properties of:
1. **Univariate Wilson score quadratic and root-location theory** (`ν > 0`, `z`, `pHat : ℝ`,
   generalizing O'Neill 2021 to `pHat ≤ 1` and negative `pHat`): quadratic equivalence, `[0, 1]`
   root location, strict interiority, sample-size antitonicity, reflection symmetry, variational
   extrema, boundary evaluations, continuity, monotonicity in `z`, and limits as `z → 0⁺`, `+∞`.
2. **Two-sample plug-in variance, Wald intervals, and Newcombe Method 10**: point-estimate
   containment, `[-1, 1]` admissibility and reflection symmetries of Newcombe Method 10,
   contrasted with Wald overshoot and boundary collapse examples.
3. **Exact binomial variance and Wald plug-in bias**: expectations of plug-in variances under
   `HasLaw X Bin(ℝ, n, p) P` via `TauCeti.Probability.Distributions.Binomial.Basic`, exact
   variance of the difference of independent proportions, and Jensen's half-width inequality.

## Main declarations

- Univariate Wilson: `PaperLib.Statistics.wilsonQuad`, `PaperLib.Statistics.wilsonRegion`,
  `PaperLib.Statistics.wilsonDisc`, `PaperLib.Statistics.wilsonLower`,
  `PaperLib.Statistics.wilsonUpper`, `PaperLib.Statistics.mem_wilsonRegion_iff`,
  `PaperLib.Statistics.wilsonQuad_nonpos_iff_mem_wilsonRegion`,
  `PaperLib.Statistics.wilsonDisc_pos_of_mem_Icc`, `PaperLib.Statistics.wilsonRegion_eq_Icc`,
  `PaperLib.Statistics.wilsonRegion_antitone_sampleSize`,
  `PaperLib.Statistics.wilsonLower_one_sub`, `PaperLib.Statistics.isLeast_wilsonRegion`,
  `PaperLib.Statistics.isGreatest_wilsonRegion`, `PaperLib.Statistics.antitoneOn_wilsonLower_z`,
  `PaperLib.Statistics.monotoneOn_wilsonUpper_z`, `PaperLib.Statistics.tendsto_wilsonLower_atTop`,
  `PaperLib.Statistics.tendsto_wilsonUpper_atTop`.
- Two-sample Wald & Newcombe Method 10: `PaperLib.Statistics.binomPlugInVar`,
  `PaperLib.Statistics.binomDiffVar`, `PaperLib.Statistics.waldLower`,
  `PaperLib.Statistics.waldUpper`, `PaperLib.Statistics.newcombeLower`,
  `PaperLib.Statistics.newcombeUpper`, `PaperLib.Statistics.newcombeLower_ge_neg_one`,
  `PaperLib.Statistics.newcombeUpper_le_one`, `PaperLib.Statistics.Icc_newcombe_subset_Icc`.
- Exact variance & plug-in bias: `PaperLib.Statistics.integral_binomPlugInVar_of_hasLaw_binomial`,
  `PaperLib.Statistics.integral_binomDiffVar_of_hasLaw_binomial`,
  `PaperLib.Statistics.variance_sampleDiff_of_indepFun`,
  `PaperLib.Statistics.integral_waldHalfWidth_le_of_hasLaw_binomial`, plus concrete sharpness
  examples.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ProbabilityTheory unitInterval

namespace PaperLib.Statistics

/-! ### Univariate Wilson score quadratic, region, and roots -/

/-- The univariate Wilson score quadratic polynomial in `t`. -/
noncomputable def wilsonQuad (ν z pHat t : ℝ) : ℝ :=
  (1 + z ^ 2 / ν) * t ^ 2 - (2 * pHat + z ^ 2 / ν) * t + pHat ^ 2

/-- The univariate Wilson score acceptance region. -/
def wilsonRegion (ν z pHat : ℝ) : Set ℝ :=
  {t : ℝ | (pHat - t) ^ 2 ≤ z ^ 2 * (t * (1 - t)) / ν}

/-- The univariate Wilson score discriminant `z ^ 2 + 4 * ν * pHat * (1 - pHat)`. -/
noncomputable def wilsonDisc (ν z pHat : ℝ) : ℝ := z ^ 2 + 4 * ν * pHat * (1 - pHat)

/-- The lower endpoint of the univariate Wilson score interval. -/
noncomputable def wilsonLower (ν z pHat : ℝ) : ℝ :=
  (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) - z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2))

/-- The upper endpoint of the univariate Wilson score interval. -/
noncomputable def wilsonUpper (ν z pHat : ℝ) : ℝ :=
  (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) + z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2))

/-- Definitional unfolding of `wilsonQuad`. -/
theorem wilsonQuad_def (ν z pHat t : ℝ) : wilsonQuad ν z pHat t =
    (1 + z ^ 2 / ν) * t ^ 2 - (2 * pHat + z ^ 2 / ν) * t + pHat ^ 2 := by rfl

/-- Definitional unfolding of `wilsonRegion`. -/
theorem wilsonRegion_def (ν z pHat : ℝ) :
    wilsonRegion ν z pHat = {t : ℝ | (pHat - t) ^ 2 ≤ z ^ 2 * (t * (1 - t)) / ν} := by rfl

/-- Definitional unfolding of `wilsonDisc`. -/
theorem wilsonDisc_def (ν z pHat : ℝ) :
    wilsonDisc ν z pHat = z ^ 2 + 4 * ν * pHat * (1 - pHat) := by rfl

/-- Definitional unfolding of `wilsonLower`. -/
theorem wilsonLower_def (ν z pHat : ℝ) : wilsonLower ν z pHat =
    (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) - z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) := by
  rfl

/-- Definitional unfolding of `wilsonUpper`. -/
theorem wilsonUpper_def (ν z pHat : ℝ) : wilsonUpper ν z pHat =
    (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) + z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) := by
  rfl

/-- Membership characterization for `wilsonRegion`. -/
@[simp, grind =]
theorem mem_wilsonRegion_iff (ν z pHat t : ℝ) :
    t ∈ wilsonRegion ν z pHat ↔ (pHat - t) ^ 2 ≤ z ^ 2 * (t * (1 - t)) / ν := by rfl

/-- Evaluation of `wilsonQuad` at `t = 0`. -/
@[simp] theorem wilsonQuad_zero (ν z pHat : ℝ) : wilsonQuad ν z pHat 0 = pHat ^ 2 := by
  rw [wilsonQuad_def]; ring

/-- Evaluation of `wilsonQuad` at `t = 1`. -/
@[simp] theorem wilsonQuad_one (ν z pHat : ℝ) : wilsonQuad ν z pHat 1 = (1 - pHat) ^ 2 := by
  rw [wilsonQuad_def]; ring

/-- Identity relating `wilsonQuad` to `(pHat - t) ^ 2 - z ^ 2 * (t * (1 - t)) / ν`. -/
theorem wilsonQuad_eq_sub (ν z pHat t : ℝ) : wilsonQuad ν z pHat t =
    (pHat - t) ^ 2 - z ^ 2 * (t * (1 - t)) / ν := by rw [wilsonQuad_def]; ring

/-- Nonpositivity of `wilsonQuad` characterizes membership in `wilsonRegion`. -/
theorem wilsonQuad_nonpos_iff_mem_wilsonRegion (ν z pHat t : ℝ) :
    wilsonQuad ν z pHat t ≤ 0 ↔ t ∈ wilsonRegion ν z pHat := by
  rw [wilsonQuad_eq_sub, mem_wilsonRegion_iff, sub_nonpos]

/-- For `0 ≤ ν`, `0 < z`, and `pHat ∈ [0, 1]`, `0 < wilsonDisc ν z pHat`. -/
theorem wilsonDisc_pos_of_mem_Icc {ν z pHat : ℝ} (hν : 0 ≤ ν) (hz : 0 < z)
    (hp : pHat ∈ Icc (0 : ℝ) 1) : 0 < wilsonDisc ν z pHat := by
  rw [wilsonDisc_def]; have hp0 := hp.1; have h1p := sub_nonneg.mpr hp.2
  have hz2 := sq_pos_of_pos hz; positivity

/-- For `0 ≤ ν` and `0 ≤ z`, `wilsonLower ν z pHat ≤ wilsonUpper ν z pHat`. -/
theorem wilsonLower_le_wilsonUpper {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) (pHat : ℝ) :
    wilsonLower ν z pHat ≤ wilsonUpper ν z pHat := by
  rw [wilsonLower_def, wilsonUpper_def]
  linarith [show 0 ≤ z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) by positivity]

/-- For `0 < ν`, `0 < z`, and `0 < wilsonDisc ν z pHat`, `wilsonLower < wilsonUpper`. -/
theorem wilsonLower_lt_wilsonUpper {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hd : 0 < wilsonDisc ν z pHat) : wilsonLower ν z pHat < wilsonUpper ν z pHat := by
  rw [wilsonLower_def, wilsonUpper_def]
  have hsqrt := Real.sqrt_pos.mpr hd
  linarith [show 0 < z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) by positivity]

private lemma wilsonQuad_eq_completingSquare {ν : ℝ} (hν : 0 < ν) (z pHat t : ℝ) :
    wilsonQuad ν z pHat t = (1 + z ^ 2 / ν) * (t - (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2)) ^ 2 -
      z ^ 2 * wilsonDisc ν z pHat / (4 * ν * (ν + z ^ 2)) := by
  rw [wilsonQuad_def, wilsonDisc_def]
  have hν0 : ν ≠ 0 := hν.ne'; have hνz : ν + z ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma wilsonQuad_eq_mul {ν z pHat : ℝ} (hν : 0 < ν) (hd : 0 ≤ wilsonDisc ν z pHat)
    (t : ℝ) : wilsonQuad ν z pHat t =
      (1 + z ^ 2 / ν) * (t - wilsonLower ν z pHat) * (t - wilsonUpper ν z pHat) := by
  rw [wilsonQuad_eq_completingSquare hν, wilsonLower_def, wilsonUpper_def]
  have hν0 : ν ≠ 0 := hν.ne'; have hνz : ν + z ^ 2 ≠ 0 := by positivity
  have hsq : √(wilsonDisc ν z pHat) ^ 2 = wilsonDisc ν z pHat := Real.sq_sqrt hd
  have halg : (1 + z ^ 2 / ν) * (t - ((ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) -
      z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)))) * (t - ((ν * pHat + z ^ 2 / 2) /
      (ν + z ^ 2) + z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)))) =
      (1 + z ^ 2 / ν) * (t - (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2)) ^ 2 -
      (1 + z ^ 2 / ν) * (z / (2 * (ν + z ^ 2))) ^ 2 * √(wilsonDisc ν z pHat) ^ 2 := by ring
  rw [halg, hsq]; field_simp; ring

private lemma wilsonRegion_eq_Icc_of_nonneg {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z)
    (hd : 0 ≤ wilsonDisc ν z pHat) :
    wilsonRegion ν z pHat = Icc (wilsonLower ν z pHat) (wilsonUpper ν z pHat) := by
  ext t
  rw [← wilsonQuad_nonpos_iff_mem_wilsonRegion, wilsonQuad_eq_mul hν hd, mem_Icc, mul_assoc]
  have ha : 0 < 1 + z ^ 2 / ν := by positivity
  have hlu := wilsonLower_le_wilsonUpper hν.le hz pHat
  constructor
  · intro hm
    rcases mul_nonpos_iff.mp hm with ⟨_, h2⟩ | ⟨h1, _⟩
    · rcases mul_nonpos_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact ⟨by linarith, by linarith⟩
    · exact absurd h1 (not_le.mpr ha)
  · rintro ⟨hl, hu⟩
    exact mul_nonpos_of_nonneg_of_nonpos ha.le
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hu))

private lemma wilsonRegion_subset_Icc {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) (pHat : ℝ) :
    wilsonRegion ν z pHat ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  rw [mem_wilsonRegion_iff] at ht
  have h0 : 0 ≤ (z ^ 2 / ν) * (t * (1 - t)) := by
    rw [show (z ^ 2 / ν) * (t * (1 - t)) = z ^ 2 * (t * (1 - t)) / ν by ring]
    exact le_trans (sq_nonneg _) ht
  have hmul : 0 ≤ t * (1 - t) := nonneg_of_mul_nonneg_right h0 (by positivity)
  rcases mul_nonneg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma nonneg_fst_of_add_nonneg_of_mul_nonneg {x y : ℝ}
    (hadd : 0 ≤ x + y) (hmul : 0 ≤ x * y) : 0 ≤ x := by
  by_contra hx
  have hx0 : x < 0 := lt_of_not_ge hx; have hy0 : 0 < y := by linarith
  exact not_lt.mpr hmul (mul_neg_of_neg_of_pos hx0 hy0)

private lemma wilson_bounds_mem_Icc_of_nonneg {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z)
    (hp : pHat ≤ 1) (hd : 0 ≤ wilsonDisc ν z pHat) :
    wilsonLower ν z pHat ∈ Icc (0 : ℝ) 1 ∧ wilsonUpper ν z pHat ∈ Icc (0 : ℝ) 1 := by
  have hνz : 0 < ν + z ^ 2 := by positivity
  have hsum : wilsonLower ν z pHat + wilsonUpper ν z pHat =
      (2 * ν * pHat + z ^ 2) / (ν + z ^ 2) := by rw [wilsonLower_def, wilsonUpper_def]; ring
  have hprod : wilsonLower ν z pHat * wilsonUpper ν z pHat = ν * pHat ^ 2 / (ν + z ^ 2) := by
    have hq := wilsonQuad_eq_mul hν hd 0; rw [wilsonQuad_zero] at hq
    have ha : 1 + z ^ 2 / ν ≠ 0 := by positivity
    have hν0 : ν ≠ 0 := hν.ne'; field_simp at hq ⊢; linarith
  have hsum_nn : 0 ≤ wilsonLower ν z pHat + wilsonUpper ν z pHat := by
    rw [hsum]; refine div_nonneg ?_ hνz.le
    rcases le_or_gt 0 pHat with hp0 | hp0
    · positivity
    · rw [wilsonDisc_def] at hd
      nlinarith [mul_pos hν (neg_pos.mpr hp0), show (1 : ℝ) ≤ 1 - pHat by linarith]
  have h0 : 0 ≤ wilsonLower ν z pHat :=
    nonneg_fst_of_add_nonneg_of_mul_nonneg hsum_nn (by rw [hprod]; positivity)
  have h1_sum : (1 - wilsonUpper ν z pHat) + (1 - wilsonLower ν z pHat) =
      (2 * ν * (1 - pHat) + z ^ 2) / (ν + z ^ 2) := by
    rw [show (1 - wilsonUpper ν z pHat) + (1 - wilsonLower ν z pHat) =
      2 - (wilsonLower ν z pHat + wilsonUpper ν z pHat) by ring, hsum]; field_simp; ring
  have h1_prod : (1 - wilsonUpper ν z pHat) * (1 - wilsonLower ν z pHat) =
      (1 - pHat) ^ 2 / (1 + z ^ 2 / ν) := by
    have hq := wilsonQuad_eq_mul hν hd 1; rw [wilsonQuad_one] at hq
    have ha : 0 < 1 + z ^ 2 / ν := by positivity
    nlinarith [div_mul_cancel₀ ((1 - pHat) ^ 2) ha.ne']
  have h1_nn : 0 ≤ 1 - wilsonUpper ν z pHat :=
    nonneg_fst_of_add_nonneg_of_mul_nonneg
      (by rw [h1_sum]; exact div_nonneg (by have := sub_nonneg.mpr hp; positivity) hνz.le)
      (by rw [h1_prod]; positivity)
  have hlu := wilsonLower_le_wilsonUpper hν.le hz pHat
  exact ⟨⟨h0, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Root-location theorem and sample-size antitonicity -/

/-- When `0 < ν`, `0 < z`, and `wilsonDisc ν z pHat < 0`, `wilsonRegion ν z pHat = ∅`. -/
theorem wilsonRegion_eq_empty_of_disc_neg {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hd : wilsonDisc ν z pHat < 0) : wilsonRegion ν z pHat = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro t ht
  rw [← wilsonQuad_nonpos_iff_mem_wilsonRegion, wilsonQuad_eq_completingSquare hν] at ht
  have h1 : 0 ≤ (1 + z ^ 2 / ν) * (t - (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2)) ^ 2 := by positivity
  have h2 : z ^ 2 * wilsonDisc ν z pHat / (4 * ν * (ν + z ^ 2)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hz) hd) (by positivity)
  linarith

/-- **Root-location characterization of the Wilson region**: for `0 < ν`, `0 < z`, and
`0 ≤ wilsonDisc ν z pHat`, `wilsonRegion ν z pHat = Icc (wilsonLower ...) (wilsonUpper ...)`. -/
theorem wilsonRegion_eq_Icc {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hd : 0 ≤ wilsonDisc ν z pHat) :
    wilsonRegion ν z pHat = Icc (wilsonLower ν z pHat) (wilsonUpper ν z pHat) :=
  wilsonRegion_eq_Icc_of_nonneg hν hz.le hd

/-- For `0 < ν`, `0 < z`, `pHat ≤ 1`, and `0 ≤ wilsonDisc ν z pHat`,
`wilsonLower ν z pHat ∈ [0, 1]`. -/
theorem wilsonLower_mem_Icc_of_le_one {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z) (hp : pHat ≤ 1)
    (hd : 0 ≤ wilsonDisc ν z pHat) : wilsonLower ν z pHat ∈ Icc (0 : ℝ) 1 :=
  (wilson_bounds_mem_Icc_of_nonneg hν hz.le hp hd).1

/-- For `0 < ν`, `0 < z`, `pHat ≤ 1`, and `0 ≤ wilsonDisc ν z pHat`,
`wilsonUpper ν z pHat ∈ [0, 1]`. -/
theorem wilsonUpper_mem_Icc_of_le_one {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z) (hp : pHat ≤ 1)
    (hd : 0 ≤ wilsonDisc ν z pHat) : wilsonUpper ν z pHat ∈ Icc (0 : ℝ) 1 :=
  (wilson_bounds_mem_Icc_of_nonneg hν hz.le hp hd).2

/-- **Unit-interval containment**: for `0 < ν`, `0 < z`, and `0 ≤ wilsonDisc ν z pHat`,
`Icc (wilsonLower ν z pHat) (wilsonUpper ν z pHat) ⊆ [0, 1]`. -/
theorem Icc_wilson_subset_Icc {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hd : 0 ≤ wilsonDisc ν z pHat) :
    Icc (wilsonLower ν z pHat) (wilsonUpper ν z pHat) ⊆ Icc (0 : ℝ) 1 := by
  rw [← wilsonRegion_eq_Icc hν hz hd]; exact wilsonRegion_subset_Icc hν hz pHat

/-- For `0 < ν`, `0 < z`, and `pHat ∈ [0, 1]`, `wilsonLower ν z pHat < wilsonUpper ν z pHat`. -/
theorem wilsonLower_lt_wilsonUpper_of_mem_Icc {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hp : pHat ∈ Icc (0 : ℝ) 1) : wilsonLower ν z pHat < wilsonUpper ν z pHat :=
  wilsonLower_lt_wilsonUpper hν hz (wilsonDisc_pos_of_mem_Icc hν.le hz hp)

/-- For `0 < ν`, `0 < z`, and `pHat ∈ [0, 1]`,
`Ioo (wilsonLower ν z pHat) (wilsonUpper ν z pHat) ⊆ (0, 1)`. -/
theorem Ioo_wilson_subset_Ioo {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hp : pHat ∈ Icc (0 : ℝ) 1) :
    Ioo (wilsonLower ν z pHat) (wilsonUpper ν z pHat) ⊆ Ioo (0 : ℝ) 1 := by
  have hd := (wilsonDisc_pos_of_mem_Icc hν.le hz hp).le
  exact fun _ ht ↦ ⟨lt_of_le_of_lt (wilsonLower_mem_Icc_of_le_one hν hz hp.2 hd).1 ht.1,
    lt_of_lt_of_le ht.2 (wilsonUpper_mem_Icc_of_le_one hν hz hp.2 hd).2⟩

/-- For `0 < ν`, `0 < z`, and `pHat ∈ [0, 1]`, the open Wilson score interval is nonempty. -/
theorem nonempty_Ioo_wilson {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hp : pHat ∈ Icc (0 : ℝ) 1) : (Ioo (wilsonLower ν z pHat) (wilsonUpper ν z pHat)).Nonempty :=
  nonempty_Ioo.mpr (wilsonLower_lt_wilsonUpper_of_mem_Icc hν hz hp)

/-- **Sample-size antitonicity**: increasing `ν` shrinks `wilsonRegion ν z pHat`. -/
theorem wilsonRegion_antitone_sampleSize {ν ν' : ℝ} (hν' : 0 < ν') (hle : ν' ≤ ν) (z pHat : ℝ) :
    wilsonRegion ν z pHat ⊆ wilsonRegion ν' z pHat := by
  intro t ht; rw [mem_wilsonRegion_iff] at ht ⊢
  have hν : 0 < ν := lt_of_lt_of_le hν' hle
  have hnum : 0 ≤ z ^ 2 * (t * (1 - t)) := by
    have hmul : 0 ≤ (z ^ 2 * (t * (1 - t)) / ν) * ν := mul_nonneg (le_trans (sq_nonneg _) ht) hν.le
    rwa [div_mul_cancel₀ _ hν.ne'] at hmul
  exact le_trans ht (div_le_div_of_nonneg_left hnum hν' hle)

/-! ### Reflection symmetry, variational characterization, and boundary evaluations -/

/-- **Reflection symmetry**: `wilsonLower ν z (1 - pHat) = 1 - wilsonUpper ν z pHat`. -/
theorem wilsonLower_one_sub {ν : ℝ} (hν : 0 < ν) (z pHat : ℝ) :
    wilsonLower ν z (1 - pHat) = 1 - wilsonUpper ν z pHat := by
  rw [wilsonLower_def, wilsonUpper_def]
  rw [show wilsonDisc ν z (1 - pHat) = wilsonDisc ν z pHat by
    rw [wilsonDisc_def, wilsonDisc_def]; ring]
  have hνz : ν + z ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- **Dual reflection symmetry**: `wilsonUpper ν z (1 - pHat) = 1 - wilsonLower ν z pHat`. -/
theorem wilsonUpper_one_sub {ν : ℝ} (hν : 0 < ν) (z pHat : ℝ) :
    wilsonUpper ν z (1 - pHat) = 1 - wilsonLower ν z pHat := by
  have h := wilsonLower_one_sub hν z (1 - pHat); rw [sub_sub_cancel] at h; linarith

/-- **Variational characterization of the lower bound**: `wilsonLower ν z pHat` is the least
element of `wilsonRegion ν z pHat ∩ [0, 1]`. -/
theorem isLeast_wilsonRegion {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hd : 0 ≤ wilsonDisc ν z pHat) :
    IsLeast (wilsonRegion ν z pHat ∩ Icc (0 : ℝ) 1) (wilsonLower ν z pHat) := by
  rw [wilsonRegion_eq_Icc hν hz hd, inter_eq_left.mpr (Icc_wilson_subset_Icc hν hz hd)]
  exact isLeast_Icc (wilsonLower_le_wilsonUpper hν.le hz.le pHat)

/-- **Variational characterization of the upper bound**: `wilsonUpper ν z pHat` is the greatest
element of `wilsonRegion ν z pHat ∩ [0, 1]`. -/
theorem isGreatest_wilsonRegion {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hd : 0 ≤ wilsonDisc ν z pHat) :
    IsGreatest (wilsonRegion ν z pHat ∩ Icc (0 : ℝ) 1) (wilsonUpper ν z pHat) := by
  rw [wilsonRegion_eq_Icc hν hz hd, inter_eq_left.mpr (Icc_wilson_subset_Icc hν hz hd)]
  exact isGreatest_Icc (wilsonLower_le_wilsonUpper hν.le hz.le pHat)

/-- At `pHat = 0` with `0 ≤ z`, `wilsonLower ν z 0 = 0`. -/
theorem wilsonLower_zero {ν z : ℝ} (hz : 0 ≤ z) : wilsonLower ν z 0 = 0 := by
  rw [wilsonLower_def, wilsonDisc_def]
  simp only [mul_zero, zero_add, zero_mul, add_zero, Real.sqrt_sq hz]
  rw [div_div, ← sq, sub_self]

/-- At `pHat = 0` with `0 ≤ z`, `wilsonUpper ν z 0 = z ^ 2 / (ν + z ^ 2)`. -/
theorem wilsonUpper_zero {ν z : ℝ} (hz : 0 ≤ z) : wilsonUpper ν z 0 = z ^ 2 / (ν + z ^ 2) := by
  rw [wilsonUpper_def, wilsonDisc_def]
  simp only [mul_zero, zero_add, zero_mul, add_zero, Real.sqrt_sq hz]
  rw [← sq, ← div_div, div_right_comm, add_halves]

/-- At `pHat = 1` with `0 ≤ z`, `wilsonLower ν z 1 = ν / (ν + z ^ 2)`. -/
theorem wilsonLower_one {ν z : ℝ} (hz : 0 ≤ z) : wilsonLower ν z 1 = ν / (ν + z ^ 2) := by
  rw [wilsonLower_def, wilsonDisc_def]
  simp only [mul_one, sub_self, mul_zero, add_zero, Real.sqrt_sq hz]
  rw [add_div, div_div, ← sq, add_sub_cancel_right]

/-- At `pHat = 1` with `0 < ν` and `0 ≤ z`, `wilsonUpper ν z 1 = 1`. -/
theorem wilsonUpper_one {ν z : ℝ} (hν : 0 < ν) (hz : 0 ≤ z) : wilsonUpper ν z 1 = 1 := by
  rw [wilsonUpper_def, wilsonDisc_def]
  simp only [mul_one, sub_self, mul_zero, add_zero, Real.sqrt_sq hz]
  have hνz : ν + z ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- For `0 < ν` and `pHat ∈ [0, 1]`, `pHat` belongs to `wilsonRegion ν z pHat`. -/
theorem mem_wilsonRegion_self {ν : ℝ} (hν : 0 < ν) (z : ℝ) {pHat : ℝ}
    (hp : pHat ∈ Icc (0 : ℝ) 1) : pHat ∈ wilsonRegion ν z pHat := by
  rw [mem_wilsonRegion_iff, sub_self, zero_pow two_ne_zero]
  have hp0 := hp.1; have h1p := sub_nonneg.mpr hp.2; positivity

private lemma wilsonDisc_nonneg_of_mem_Icc {ν : ℝ} (hν : 0 ≤ ν) (z : ℝ) {pHat : ℝ}
    (hp : pHat ∈ Icc (0 : ℝ) 1) : 0 ≤ wilsonDisc ν z pHat := by
  rw [wilsonDisc_def]; have hp0 := hp.1; have h1p := sub_nonneg.mpr hp.2; positivity

private lemma self_mem_Icc_wilson {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z)
    (hp : pHat ∈ Icc (0 : ℝ) 1) : pHat ∈ Icc (wilsonLower ν z pHat) (wilsonUpper ν z pHat) := by
  rw [← wilsonRegion_eq_Icc_of_nonneg hν hz (wilsonDisc_nonneg_of_mem_Icc hν.le z hp)]
  exact mem_wilsonRegion_self hν z hp

/-- For `0 < ν`, `0 ≤ z`, and `pHat ∈ [0, 1]`, `wilsonLower ν z pHat ≤ pHat`. -/
theorem wilsonLower_le_self {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z)
    (hp : pHat ∈ Icc (0 : ℝ) 1) : wilsonLower ν z pHat ≤ pHat := (self_mem_Icc_wilson hν hz hp).1

/-- For `0 < ν`, `0 ≤ z`, and `pHat ∈ [0, 1]`, `pHat ≤ wilsonUpper ν z pHat`. -/
theorem self_le_wilsonUpper {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z)
    (hp : pHat ∈ Icc (0 : ℝ) 1) : pHat ≤ wilsonUpper ν z pHat := (self_mem_Icc_wilson hν hz hp).2

/-! ### Continuity, monotonicity, and boundary limits in `z` -/

private lemma continuous_wilsonCenter {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Continuous (fun z : ℝ ↦ (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2)) :=
  (continuous_const.add (continuous_pow 2 |>.div_const 2)).div
    (continuous_const.add (continuous_pow 2)) (fun _ ↦ by positivity)

private lemma continuous_wilsonHalfWidth {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Continuous (fun z : ℝ ↦ z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2))) := by
  simp only [wilsonDisc_def]
  exact (continuous_id.mul ((continuous_pow 2 |>.add continuous_const).sqrt)).div
    (continuous_const.mul (continuous_const.add (continuous_pow 2))) (fun _ ↦ by positivity)

private lemma continuous_wilsonLower {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Continuous (fun z ↦ wilsonLower ν z pHat) := by
  simp_rw [wilsonLower_def]
  exact (continuous_wilsonCenter hν pHat).fun_sub (continuous_wilsonHalfWidth hν pHat)

private lemma continuous_wilsonUpper {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Continuous (fun z ↦ wilsonUpper ν z pHat) := by
  simp_rw [wilsonUpper_def]
  exact (continuous_wilsonCenter hν pHat).fun_add (continuous_wilsonHalfWidth hν pHat)

/-- For `0 < ν`, `z ↦ wilsonLower ν z pHat` is continuous on `[0, ∞)`. -/
theorem continuousOn_wilsonLower {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    ContinuousOn (fun z ↦ wilsonLower ν z pHat) (Ici (0 : ℝ)) :=
  (continuous_wilsonLower hν pHat).continuousOn

/-- For `0 < ν`, `z ↦ wilsonUpper ν z pHat` is continuous on `[0, ∞)`. -/
theorem continuousOn_wilsonUpper {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    ContinuousOn (fun z ↦ wilsonUpper ν z pHat) (Ici (0 : ℝ)) :=
  (continuous_wilsonUpper hν pHat).continuousOn

private lemma wilson_Icc_subset_of_z_le {ν z₁ z₂ pHat : ℝ} (hν : 0 < ν)
    (hp : pHat ∈ Icc (0 : ℝ) 1) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hle : z₁ ≤ z₂) :
    Icc (wilsonLower ν z₁ pHat) (wilsonUpper ν z₁ pHat) ⊆
      Icc (wilsonLower ν z₂ pHat) (wilsonUpper ν z₂ pHat) := by
  rw [← wilsonRegion_eq_Icc_of_nonneg hν hz₁ (wilsonDisc_nonneg_of_mem_Icc hν.le z₁ hp),
    ← wilsonRegion_eq_Icc_of_nonneg hν hz₂ (wilsonDisc_nonneg_of_mem_Icc hν.le z₂ hp)]
  intro t ht
  rcases eq_or_lt_of_le hz₁ with rfl | hz₁pos
  · rw [mem_wilsonRegion_iff, zero_pow two_ne_zero, zero_mul, zero_div] at ht
    rw [show t = pHat by nlinarith]; exact mem_wilsonRegion_self hν z₂ hp
  · have htIcc := wilsonRegion_subset_Icc hν hz₁pos pHat ht
    have htprod := mul_nonneg htIcc.1 (sub_nonneg.mpr htIcc.2)
    have hzsq : z₁ ^ 2 ≤ z₂ ^ 2 := by nlinarith
    rw [mem_wilsonRegion_iff] at ht ⊢
    exact ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzsq htprod) hν.le)

/-- For `0 < ν` and `pHat ∈ [0, 1]`, `z ↦ wilsonLower ν z pHat` is antitone on `[0, ∞)`. -/
theorem antitoneOn_wilsonLower_z {ν pHat : ℝ} (hν : 0 < ν) (hp : pHat ∈ Icc (0 : ℝ) 1) :
    AntitoneOn (fun z ↦ wilsonLower ν z pHat) (Ici (0 : ℝ)) :=
  fun _ hz₁ _ hz₂ hle ↦ (wilson_Icc_subset_of_z_le hν hp hz₁ hz₂ hle
    ⟨le_rfl, wilsonLower_le_wilsonUpper hν.le hz₁ pHat⟩).1

/-- For `0 < ν` and `pHat ∈ [0, 1]`, `z ↦ wilsonUpper ν z pHat` is monotone on `[0, ∞)`. -/
theorem monotoneOn_wilsonUpper_z {ν pHat : ℝ} (hν : 0 < ν) (hp : pHat ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun z ↦ wilsonUpper ν z pHat) (Ici (0 : ℝ)) :=
  fun _ hz₁ _ hz₂ hle ↦ (wilson_Icc_subset_of_z_le hν hp hz₁ hz₂ hle
    ⟨wilsonLower_le_wilsonUpper hν.le hz₁ pHat, le_rfl⟩).2

/-- For `0 < ν`, `wilsonLower ν z pHat → pHat` as `z → 0⁺`. -/
theorem tendsto_wilsonLower_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Tendsto (fun z ↦ wilsonLower ν z pHat) (𝓝[>] 0) (𝓝 pHat) := by
  have hz0 : wilsonLower ν 0 pHat = pHat := by rw [wilsonLower_def]; simp [hν.ne']
  simpa only [hz0] using ((continuous_wilsonLower hν pHat).tendsto 0).mono_left nhdsWithin_le_nhds

/-- For `0 < ν`, `wilsonUpper ν z pHat → pHat` as `z → 0⁺`. -/
theorem tendsto_wilsonUpper_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Tendsto (fun z ↦ wilsonUpper ν z pHat) (𝓝[>] 0) (𝓝 pHat) := by
  have hz0 : wilsonUpper ν 0 pHat = pHat := by rw [wilsonUpper_def]; simp [hν.ne']
  simpa only [hz0] using ((continuous_wilsonUpper hν pHat).tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_wilsonCenter_atTop (ν pHat : ℝ) :
    Tendsto (fun z : ℝ ↦ (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2)) atTop (𝓝 (1 / 2)) := by
  have hpow : Tendsto (fun z : ℝ ↦ z ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hdiv : Tendsto (fun z : ℝ ↦ (ν * pHat / z ^ 2 + 1 / 2) / (ν / z ^ 2 + 1))
      atTop (𝓝 ((0 + 1 / 2) / (0 + 1))) :=
    ((tendsto_const_nhds.div_atTop hpow).add tendsto_const_nhds).div
      ((tendsto_const_nhds.div_atTop hpow).add tendsto_const_nhds) (by norm_num)
  rw [show (0 + 1 / 2 : ℝ) / (0 + 1) = 1 / 2 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; have hz0 := hz.ne'; field_simp

private lemma tendsto_wilsonHalfWidth_atTop {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Tendsto (fun z : ℝ ↦ z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2))) atTop (𝓝 (1 / 2)) := by
  have hpow : Tendsto (fun z : ℝ ↦ z ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  let c : ℝ := 4 * ν * pHat * (1 - pHat)
  have hrad : Tendsto (fun z : ℝ ↦ √(1 + c / z ^ 2)) atTop (𝓝 √(1 + 0)) :=
    (Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hpow))
  have hden : Tendsto (fun z : ℝ ↦ 2 * (ν / z ^ 2 + 1)) atTop (𝓝 (2 * (0 + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.div_atTop hpow).add tendsto_const_nhds)
  have hdiv : Tendsto (fun z : ℝ ↦ √(1 + c / z ^ 2) / (2 * (ν / z ^ 2 + 1)))
      atTop (𝓝 (√(1 + 0) / (2 * (0 + 1)))) := hrad.div hden (by norm_num)
  rw [show √(1 + 0 : ℝ) / (2 * (0 + 1)) = 1 / 2 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hz0 := hz.ne'; have hνz : ν + z ^ 2 ≠ 0 := by positivity
  have hdisc : wilsonDisc ν z pHat = z ^ 2 * (1 + c / z ^ 2) := by
    rw [wilsonDisc_def]; simp only [c]; field_simp
  rw [hdisc, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]; field_simp

/-- For `0 < ν`, `wilsonLower ν z pHat → 0` as `z → +∞`. -/
theorem tendsto_wilsonLower_atTop {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Tendsto (fun z ↦ wilsonLower ν z pHat) atTop (𝓝 0) := by
  simpa only [sub_self, wilsonLower_def] using
    (tendsto_wilsonCenter_atTop ν pHat).sub (tendsto_wilsonHalfWidth_atTop hν pHat)

/-- For `0 < ν`, `wilsonUpper ν z pHat → 1` as `z → +∞`. -/
theorem tendsto_wilsonUpper_atTop {ν : ℝ} (hν : 0 < ν) (pHat : ℝ) :
    Tendsto (fun z ↦ wilsonUpper ν z pHat) atTop (𝓝 1) := by
  simpa only [add_halves, wilsonUpper_def] using
    (tendsto_wilsonCenter_atTop ν pHat).add (tendsto_wilsonHalfWidth_atTop hν pHat)

/-! ### Two-sample binomial plug-in variance, Wald, and Newcombe Method 10 -/

/-- The binomial plug-in variance `p * (1 - p) / n`. -/
noncomputable def binomPlugInVar (n p : ℝ) : ℝ := p * (1 - p) / n

/-- The two-sample binomial difference variance `p₁ * (1 - p₁) / n₁ + p₂ * (1 - p₂) / n₂`. -/
noncomputable def binomDiffVar (n₁ n₂ p₁ p₂ : ℝ) : ℝ :=
  binomPlugInVar n₁ p₁ + binomPlugInVar n₂ p₂

/-- The lower endpoint of the two-sample Wald confidence interval for `p₁ - p₂`. -/
noncomputable def waldLower (n₁ n₂ z hp₁ hp₂ : ℝ) : ℝ :=
  (hp₁ - hp₂) - z * √(binomDiffVar n₁ n₂ hp₁ hp₂)

/-- The upper endpoint of the two-sample Wald confidence interval for `p₁ - p₂`. -/
noncomputable def waldUpper (n₁ n₂ z hp₁ hp₂ : ℝ) : ℝ :=
  (hp₁ - hp₂) + z * √(binomDiffVar n₁ n₂ hp₁ hp₂)

/-- The lower endpoint of Newcombe's Method 10 hybrid Wilson score interval for `p₁ - p₂`. -/
noncomputable def newcombeLower (n₁ n₂ z hp₁ hp₂ : ℝ) : ℝ :=
  (hp₁ - hp₂) - √((hp₁ - wilsonLower n₁ z hp₁) ^ 2 + (wilsonUpper n₂ z hp₂ - hp₂) ^ 2)

/-- The upper endpoint of Newcombe's Method 10 hybrid Wilson score interval for `p₁ - p₂`. -/
noncomputable def newcombeUpper (n₁ n₂ z hp₁ hp₂ : ℝ) : ℝ :=
  (hp₁ - hp₂) + √((wilsonUpper n₁ z hp₁ - hp₁) ^ 2 + (hp₂ - wilsonLower n₂ z hp₂) ^ 2)

/-- Definitional unfolding of `binomPlugInVar`. -/
theorem binomPlugInVar_def (n p : ℝ) : binomPlugInVar n p = p * (1 - p) / n := by rfl

/-- Definitional unfolding of `binomDiffVar`. -/
theorem binomDiffVar_def (n₁ n₂ p₁ p₂ : ℝ) :
    binomDiffVar n₁ n₂ p₁ p₂ = binomPlugInVar n₁ p₁ + binomPlugInVar n₂ p₂ := by rfl

/-- Definitional unfolding of `waldLower`. -/
theorem waldLower_def (n₁ n₂ z hp₁ hp₂ : ℝ) :
    waldLower n₁ n₂ z hp₁ hp₂ = (hp₁ - hp₂) - z * √(binomDiffVar n₁ n₂ hp₁ hp₂) := by rfl

/-- Definitional unfolding of `waldUpper`. -/
theorem waldUpper_def (n₁ n₂ z hp₁ hp₂ : ℝ) :
    waldUpper n₁ n₂ z hp₁ hp₂ = (hp₁ - hp₂) + z * √(binomDiffVar n₁ n₂ hp₁ hp₂) := by rfl

/-- Definitional unfolding of `newcombeLower`. -/
theorem newcombeLower_def (n₁ n₂ z hp₁ hp₂ : ℝ) : newcombeLower n₁ n₂ z hp₁ hp₂ =
    (hp₁ - hp₂) - √((hp₁ - wilsonLower n₁ z hp₁) ^ 2 + (wilsonUpper n₂ z hp₂ - hp₂) ^ 2) := by
  rfl

/-- Definitional unfolding of `newcombeUpper`. -/
theorem newcombeUpper_def (n₁ n₂ z hp₁ hp₂ : ℝ) : newcombeUpper n₁ n₂ z hp₁ hp₂ =
    (hp₁ - hp₂) + √((wilsonUpper n₁ z hp₁ - hp₁) ^ 2 + (hp₂ - wilsonLower n₂ z hp₂) ^ 2) := by
  rfl

/-- Symmetry of `binomPlugInVar` under `p ↦ 1 - p`. -/
theorem binomPlugInVar_one_sub (n p : ℝ) : binomPlugInVar n (1 - p) = binomPlugInVar n p := by
  rw [binomPlugInVar_def, binomPlugInVar_def]; ring

/-- Nonnegativity of `binomPlugInVar` for `0 ≤ n` and `p ∈ [0, 1]`. -/
theorem binomPlugInVar_nonneg {n p : ℝ} (hn : 0 ≤ n) (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ binomPlugInVar n p := by
  rw [binomPlugInVar_def]; have hp0 := hp.1; have h1p := sub_nonneg.mpr hp.2; positivity

/-- Nonnegativity of `binomDiffVar` for `0 ≤ n₁`, `0 ≤ n₂`, and `p₁, p₂ ∈ [0, 1]`. -/
theorem binomDiffVar_nonneg {n₁ n₂ p₁ p₂ : ℝ} (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) : 0 ≤ binomDiffVar n₁ n₂ p₁ p₂ :=
  add_nonneg (binomPlugInVar_nonneg hn₁ hp₁) (binomPlugInVar_nonneg hn₂ hp₂)

/-- For `0 ≤ z`, the Wald lower bound does not exceed the Wald upper bound. -/
theorem waldLower_le_waldUpper {n₁ n₂ z : ℝ} (hz : 0 ≤ z) (hp₁ hp₂ : ℝ) :
    waldLower n₁ n₂ z hp₁ hp₂ ≤ waldUpper n₁ n₂ z hp₁ hp₂ := by
  rw [waldLower_def, waldUpper_def]
  linarith [mul_nonneg hz (Real.sqrt_nonneg (binomDiffVar n₁ n₂ hp₁ hp₂))]

/-- For `0 ≤ z`, `hp₁ - hp₂` lies in the Wald confidence interval. -/
theorem sub_mem_waldInterval {n₁ n₂ z : ℝ} (hz : 0 ≤ z) (hp₁ hp₂ : ℝ) :
    hp₁ - hp₂ ∈ Icc (waldLower n₁ n₂ z hp₁ hp₂) (waldUpper n₁ n₂ z hp₁ hp₂) := by
  rw [mem_Icc, waldLower_def, waldUpper_def]
  have h := mul_nonneg hz (Real.sqrt_nonneg (binomDiffVar n₁ n₂ hp₁ hp₂))
  exact ⟨by linarith, by linarith⟩

/-- The Newcombe Method 10 lower bound never exceeds the upper bound. -/
theorem newcombeLower_le_newcombeUpper (n₁ n₂ z hp₁ hp₂ : ℝ) :
    newcombeLower n₁ n₂ z hp₁ hp₂ ≤ newcombeUpper n₁ n₂ z hp₁ hp₂ := by
  rw [newcombeLower_def, newcombeUpper_def]
  linarith [Real.sqrt_nonneg ((hp₁ - wilsonLower n₁ z hp₁) ^ 2 + (wilsonUpper n₂ z hp₂ - hp₂) ^ 2),
    Real.sqrt_nonneg ((wilsonUpper n₁ z hp₁ - hp₁) ^ 2 + (hp₂ - wilsonLower n₂ z hp₂) ^ 2)]

/-- The point estimate `hp₁ - hp₂` always belongs to the Newcombe Method 10 interval. -/
theorem sub_mem_newcombeInterval (n₁ n₂ z hp₁ hp₂ : ℝ) :
    hp₁ - hp₂ ∈ Icc (newcombeLower n₁ n₂ z hp₁ hp₂) (newcombeUpper n₁ n₂ z hp₁ hp₂) := by
  rw [mem_Icc, newcombeLower_def, newcombeUpper_def]
  have h1 := Real.sqrt_nonneg
    ((hp₁ - wilsonLower n₁ z hp₁) ^ 2 + (wilsonUpper n₂ z hp₂ - hp₂) ^ 2)
  have h2 := Real.sqrt_nonneg
    ((wilsonUpper n₁ z hp₁ - hp₁) ^ 2 + (hp₂ - wilsonLower n₂ z hp₂) ^ 2)
  exact ⟨by linarith, by linarith⟩

private lemma wilson_bounds_mem_Icc_of_mem_Icc {n z p : ℝ} (hn : 0 < n) (hz : 0 ≤ z)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    wilsonLower n z p ∈ Icc (0 : ℝ) 1 ∧ wilsonUpper n z p ∈ Icc (0 : ℝ) 1 :=
  wilson_bounds_mem_Icc_of_nonneg hn hz hp.2 (wilsonDisc_nonneg_of_mem_Icc hn.le z hp)

private lemma sqrt_sq_add_sq_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a ^ 2 + b ^ 2) ≤ a + b :=
  Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, by nlinarith⟩

/-- For `0 < n₁`, `0 < n₂`, `0 ≤ z`, and `hp₁, hp₂ ∈ [0, 1]`, `-1 ≤ newcombeLower`. -/
theorem newcombeLower_ge_neg_one {n₁ n₂ z hp₁ hp₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hz : 0 ≤ z) (hhp₁ : hp₁ ∈ Icc (0 : ℝ) 1) (hhp₂ : hp₂ ∈ Icc (0 : ℝ) 1) :
    -1 ≤ newcombeLower n₁ n₂ z hp₁ hp₂ := by
  rw [newcombeLower_def]
  have hl₁ := (wilson_bounds_mem_Icc_of_mem_Icc hn₁ hz hhp₁).1.1
  have hu₂ := (wilson_bounds_mem_Icc_of_mem_Icc hn₂ hz hhp₂).2.2
  have hnorm := sqrt_sq_add_sq_le_add (sub_nonneg.mpr (wilsonLower_le_self hn₁ hz hhp₁))
    (sub_nonneg.mpr (self_le_wilsonUpper hn₂ hz hhp₂))
  linarith

/-- For `0 < n₁`, `0 < n₂`, `0 ≤ z`, and `hp₁, hp₂ ∈ [0, 1]`, `newcombeUpper ≤ 1`. -/
theorem newcombeUpper_le_one {n₁ n₂ z hp₁ hp₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hz : 0 ≤ z) (hhp₁ : hp₁ ∈ Icc (0 : ℝ) 1) (hhp₂ : hp₂ ∈ Icc (0 : ℝ) 1) :
    newcombeUpper n₁ n₂ z hp₁ hp₂ ≤ 1 := by
  rw [newcombeUpper_def]
  have hu₁ := (wilson_bounds_mem_Icc_of_mem_Icc hn₁ hz hhp₁).2.2
  have hl₂ := (wilson_bounds_mem_Icc_of_mem_Icc hn₂ hz hhp₂).1.1
  have hnorm := sqrt_sq_add_sq_le_add (sub_nonneg.mpr (self_le_wilsonUpper hn₁ hz hhp₁))
    (sub_nonneg.mpr (wilsonLower_le_self hn₂ hz hhp₂))
  linarith

/-- **Admissibility of Newcombe Method 10**: for `0 < n₁`, `0 < n₂`, `0 ≤ z`, and
`hp₁, hp₂ ∈ [0, 1]`, the Newcombe interval lies inside `[-1, 1]`. -/
theorem Icc_newcombe_subset_Icc {n₁ n₂ z hp₁ hp₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hz : 0 ≤ z) (hhp₁ : hp₁ ∈ Icc (0 : ℝ) 1) (hhp₂ : hp₂ ∈ Icc (0 : ℝ) 1) :
    Icc (newcombeLower n₁ n₂ z hp₁ hp₂) (newcombeUpper n₁ n₂ z hp₁ hp₂) ⊆ Icc (-1 : ℝ) 1 :=
  fun _ ht ↦ ⟨(newcombeLower_ge_neg_one hn₁ hn₂ hz hhp₁ hhp₂).trans ht.1,
    ht.2.trans (newcombeUpper_le_one hn₁ hn₂ hz hhp₁ hhp₂)⟩

/-- Reflection symmetry of `newcombeLower` under `(hp₁, hp₂) ↦ (1 - hp₁, 1 - hp₂)`. -/
theorem newcombeLower_one_sub {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (z hp₁ hp₂ : ℝ) :
    newcombeLower n₁ n₂ z (1 - hp₁) (1 - hp₂) = -newcombeUpper n₁ n₂ z hp₁ hp₂ := by
  rw [newcombeLower_def, newcombeUpper_def, wilsonLower_one_sub hn₁, wilsonUpper_one_sub hn₂,
    show ((1 - hp₁) - (1 - wilsonUpper n₁ z hp₁)) ^ 2 = (wilsonUpper n₁ z hp₁ - hp₁) ^ 2 by ring,
    show ((1 - wilsonLower n₂ z hp₂) - (1 - hp₂)) ^ 2 = (hp₂ - wilsonLower n₂ z hp₂) ^ 2 by ring]
  ring

/-- Dual reflection symmetry of `newcombeUpper` under `(hp₁, hp₂) ↦ (1 - hp₁, 1 - hp₂)`. -/
theorem newcombeUpper_one_sub {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (z hp₁ hp₂ : ℝ) :
    newcombeUpper n₁ n₂ z (1 - hp₁) (1 - hp₂) = -newcombeLower n₁ n₂ z hp₁ hp₂ := by
  have h := newcombeLower_one_sub hn₁ hn₂ z (1 - hp₁) (1 - hp₂)
  rw [sub_sub_cancel, sub_sub_cancel] at h; linarith

/-! ### Exact binomial variance and Wald plug-in bias -/

private lemma integrable_binomPlugInVar_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : unitInterval} {X : Ω → ℝ} (hX : HasLaw X Bin(ℝ, n, p) P) :
    Integrable (fun ω ↦ binomPlugInVar (n : ℝ) (X ω / (n : ℝ))) P := by
  simpa [Function.comp_def] using hX.integrable_comp (integrable_map_cast_binomial (n := n)
    (p := p) (fun x : ℝ ↦ binomPlugInVar (n : ℝ) (x / (n : ℝ))))

/-- **Exact univariate plug-in variance bias**: for `0 < n` and `X ~ Bin(ℝ, n, p)`,
the expected plug-in variance equals `(1 - 1 / n) * binomPlugInVar n p`. -/
theorem integral_binomPlugInVar_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, n, p) P) :
    ∫ ω, binomPlugInVar (n : ℝ) (X ω / (n : ℝ)) ∂P =
      (1 - 1 / (n : ℝ)) * binomPlugInVar (n : ℝ) (p : ℝ) := by
  have hcomp : ∫ ω, binomPlugInVar (n : ℝ) (X ω / (n : ℝ)) ∂P =
      ∫ x : ℝ, binomPlugInVar (n : ℝ) (x / (n : ℝ)) ∂Bin(ℝ, n, p) := by
    simpa [Function.comp_def] using hX.integral_comp (integrable_map_cast_binomial (n := n)
      (p := p) (fun x : ℝ ↦ binomPlugInVar (n : ℝ) (x / (n : ℝ)))).aestronglyMeasurable
  have hfun : (fun x : ℝ ↦ binomPlugInVar (n : ℝ) (x / (n : ℝ))) =
      fun x : ℝ ↦ (1 / (n : ℝ) ^ 2) * x - (1 / (n : ℝ) ^ 3) * x ^ 2 := by
    ext x; rw [binomPlugInVar_def]; ring
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, n, p) = (p : ℝ) * n :=
    integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p)))
  rw [hcomp, hfun, integral_sub (integrable_map_cast_binomial _) (integrable_map_cast_binomial _),
    integral_const_mul, integral_const_mul, hmean,
    TauCeti.Probability.integral_sq_id_map_cast_binomial n p, binomPlugInVar_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp; ring

/-- **Exact two-sample Wald plug-in variance bias**: for `0 < n₁`, `0 < n₂`,
`X₁ ~ Bin(ℝ, n₁, p₁)`, and `X₂ ~ Bin(ℝ, n₂, p₂)`, the expected plug-in difference variance
equals `binomDiffVar n₁ n₂ p₁ p₂ - (p₁ * (1 - p₁) / n₁ ^ 2 + p₂ * (1 - p₂) / n₂ ^ 2)`. -/
theorem integral_binomDiffVar_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {p₁ p₂ : unitInterval}
    {X₁ X₂ : Ω → ℝ} (hX₁ : HasLaw X₁ Bin(ℝ, n₁, p₁) P) (hX₂ : HasLaw X₂ Bin(ℝ, n₂, p₂) P) :
    ∫ ω, binomDiffVar (n₁ : ℝ) (n₂ : ℝ) (X₁ ω / (n₁ : ℝ)) (X₂ ω / (n₂ : ℝ)) ∂P =
      binomDiffVar (n₁ : ℝ) (n₂ : ℝ) (p₁ : ℝ) (p₂ : ℝ) -
        ((p₁ : ℝ) * (1 - p₁) / (n₁ : ℝ) ^ 2 + (p₂ : ℝ) * (1 - p₂) / (n₂ : ℝ) ^ 2) := by
  simp_rw [binomDiffVar_def]
  rw [integral_add (integrable_binomPlugInVar_of_hasLaw_binomial hX₁)
    (integrable_binomPlugInVar_of_hasLaw_binomial hX₂),
    integral_binomPlugInVar_of_hasLaw_binomial hn₁ hX₁,
    integral_binomPlugInVar_of_hasLaw_binomial hn₂ hX₂, binomPlugInVar_def, binomPlugInVar_def]
  have hn₁0 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  field_simp; ring

private lemma memLp_div_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : unitInterval} {X : Ω → ℝ} (hX : HasLaw X Bin(ℝ, n, p) P) (c : ℝ) :
    MemLp (fun ω ↦ c * X ω) 2 P :=
  (hX.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (integrable_map_cast_binomial _))).const_mul c

/-- **Exact variance of the difference of two independent binomial proportions**: for
`0 < n₁`, `0 < n₂`, and independent `X₁ ~ Bin(ℝ, n₁, p₁)`, `X₂ ~ Bin(ℝ, n₂, p₂)`,
`Var[X₁ / n₁ - X₂ / n₂; P] = binomDiffVar n₁ n₂ p₁ p₂`. -/
theorem variance_sampleDiff_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {p₁ p₂ : unitInterval}
    {X₁ X₂ : Ω → ℝ} (hX₁ : HasLaw X₁ Bin(ℝ, n₁, p₁) P) (hX₂ : HasLaw X₂ Bin(ℝ, n₂, p₂) P)
    (hind : IndepFun X₁ X₂ P) :
    Var[fun ω ↦ X₁ ω / (n₁ : ℝ) - X₂ ω / (n₂ : ℝ); P] =
      binomDiffVar (n₁ : ℝ) (n₂ : ℝ) (p₁ : ℝ) (p₂ : ℝ) := by
  have hdiv₁ : MemLp (fun ω ↦ X₁ ω / (n₁ : ℝ)) 2 P := by
    rw [show (fun ω ↦ X₁ ω / (n₁ : ℝ)) = fun ω ↦ (n₁ : ℝ)⁻¹ * X₁ ω by ext ω; ring]
    exact memLp_div_of_hasLaw_binomial hX₁ _
  have hdiv₂ : MemLp (fun ω ↦ -(X₂ ω / (n₂ : ℝ))) 2 P := by
    rw [show (fun ω ↦ -(X₂ ω / (n₂ : ℝ))) = fun ω ↦ (-((n₂ : ℝ)⁻¹)) * X₂ ω by ext ω; ring]
    exact memLp_div_of_hasLaw_binomial hX₂ _
  have hind' := hind.comp (by fun_prop : Measurable fun x : ℝ ↦ x / (n₁ : ℝ))
    (by fun_prop : Measurable fun x : ℝ ↦ -(x / (n₂ : ℝ)))
  have hsub : (fun ω ↦ X₁ ω / (n₁ : ℝ) - X₂ ω / (n₂ : ℝ)) =
      fun ω ↦ X₁ ω / (n₁ : ℝ) + -(X₂ ω / (n₂ : ℝ)) := by ext ω; ring
  rw [hsub, hind'.variance_fun_add hdiv₁ hdiv₂, variance_fun_neg]
  have hv₁ :
      Var[fun ω ↦ X₁ ω / (n₁ : ℝ); P] = ((p₁ : ℝ) * (1 - p₁) * n₁) * ((n₁ : ℝ)⁻¹) ^ 2 := by
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, TauCeti.Probability.variance_of_hasLaw_binomial hX₁]
  have hv₂ :
      Var[fun ω ↦ X₂ ω / (n₂ : ℝ); P] = ((p₂ : ℝ) * (1 - p₂) * n₂) * ((n₂ : ℝ)⁻¹) ^ 2 := by
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, TauCeti.Probability.variance_of_hasLaw_binomial hX₂]
  rw [hv₁, hv₂, binomDiffVar_def, binomPlugInVar_def, binomPlugInVar_def]
  have hn₁0 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  field_simp

private lemma ae_mem_Icc_div_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, n, p) P) : ∀ᵐ ω ∂P, X ω / (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) := ⟨.of_discrete, rfl⟩
  have hae_nat : ∀ᵐ k : ℕ ∂Bin(n, p), (0 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) := by
    filter_upwards [ae_le_of_hasLaw_binomial (P := Bin(n, p)) HasLaw.id] with k hk
    exact ⟨Nat.cast_nonneg k, by exact_mod_cast hk⟩
  have hm : Measurable (fun x : ℝ ↦ (0 : ℝ) ≤ x ∧ x ≤ (n : ℝ)) := by fun_prop
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  filter_upwards [(hX.ae_iff hm).mpr ((hcast.ae_iff hm).mp hae_nat)] with ω hω
  exact ⟨div_nonneg hω.1 hnR.le, (div_le_one hnR).2 hω.2⟩

/-- **Expected Wald half-width bound (Jensen's inequality)**: for `0 < n₁`, `0 < n₂`, `0 ≤ z`,
and `Xᵢ ~ Bin(ℝ, nᵢ, pᵢ)`, the expected Wald half-width is at most
`z * √(binomDiffVar n₁ n₂ p₁ p₂ - (p₁ * (1 - p₁) / n₁ ^ 2 + p₂ * (1 - p₂) / n₂ ^ 2))`. -/
theorem integral_waldHalfWidth_le_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {z : ℝ} (hz : 0 ≤ z)
    {p₁ p₂ : unitInterval} {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ Bin(ℝ, n₁, p₁) P) (hX₂ : HasLaw X₂ Bin(ℝ, n₂, p₂) P) :
    ∫ ω, z * √(binomDiffVar (n₁ : ℝ) (n₂ : ℝ) (X₁ ω / (n₁ : ℝ)) (X₂ ω / (n₂ : ℝ))) ∂P ≤
      z * √(binomDiffVar (n₁ : ℝ) (n₂ : ℝ) (p₁ : ℝ) (p₂ : ℝ) -
        ((p₁ : ℝ) * (1 - p₁) / (n₁ : ℝ) ^ 2 + (p₂ : ℝ) * (1 - p₂) / (n₂ : ℝ) ^ 2)) := by
  let _ : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  let V : Ω → ℝ := fun ω ↦ binomDiffVar (n₁ : ℝ) (n₂ : ℝ) (X₁ ω / (n₁ : ℝ)) (X₂ ω / (n₂ : ℝ))
  have hV_int : Integrable V P := (integrable_binomPlugInVar_of_hasLaw_binomial hX₁).add
    (integrable_binomPlugInVar_of_hasLaw_binomial hX₂)
  have hV_ae : ∀ᵐ ω ∂P, V ω ∈ Icc (0 : ℝ) 2 := by
    filter_upwards [ae_mem_Icc_div_of_hasLaw_binomial hn₁ hX₁,
      ae_mem_Icc_div_of_hasLaw_binomial hn₂ hX₂] with ω h₁ h₂
    have hn₁_1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    have hn₂_1 : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
    have hb₁ : binomPlugInVar (n₁ : ℝ) (X₁ ω / (n₁ : ℝ)) ≤ 1 := by
      rw [binomPlugInVar_def]; exact (div_le_one (by linarith)).2 (by nlinarith [h₁.1, h₁.2])
    have hb₂ : binomPlugInVar (n₂ : ℝ) (X₂ ω / (n₂ : ℝ)) ≤ 1 := by
      rw [binomPlugInVar_def]; exact (div_le_one (by linarith)).2 (by nlinarith [h₂.1, h₂.2])
    refine ⟨binomDiffVar_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂) h₁ h₂, ?_⟩
    dsimp only [V]; rw [binomDiffVar_def]; linarith
  have hsqrt_int : Integrable (fun ω ↦ √(V ω)) P := Integrable.of_mem_Icc 0 2
    (Real.continuous_sqrt.measurable.comp_aemeasurable hV_int.aemeasurable) (by
      filter_upwards [hV_ae] with ω hω
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [hω.2]⟩⟩)
  have hjensen := Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici
    (by filter_upwards [hV_ae] with ω hω; exact hω.1) hV_int hsqrt_int
  rw [integral_const_mul, ← integral_binomDiffVar_of_hasLaw_binomial hn₁ hn₂ hX₁ hX₂]
  exact mul_le_mul_of_nonneg_left hjensen hz

/-! ### Concrete positive and negative examples -/

/-- Negative discriminant example: `wilsonRegion 1 1 (-1) = ∅`. -/
theorem wilsonRegion_one_one_neg_one : wilsonRegion 1 1 (-1) = ∅ := by
  refine wilsonRegion_eq_empty_of_disc_neg one_pos one_pos ?_; rw [wilsonDisc_def]; norm_num

/-- Negative-center admissible lower bound example: `wilsonLower 1 3 (-1) = 1 / 5`. -/
theorem wilsonLower_one_three_neg_one : wilsonLower 1 3 (-1) = 1 / 5 := by
  rw [wilsonLower_def, wilsonDisc_def]; norm_num

/-- Negative-center admissible upper bound example: `wilsonUpper 1 3 (-1) = 1 / 2`. -/
theorem wilsonUpper_one_three_neg_one : wilsonUpper 1 3 (-1) = 1 / 2 := by
  rw [wilsonUpper_def, wilsonDisc_def]; norm_num

/-- Negative-center interval example: `wilsonRegion 1 3 (-1) = [1 / 5, 1 / 2] ⊆ [0, 1]`. -/
theorem wilsonRegion_one_three_neg_one :
    wilsonRegion 1 3 (-1) = Icc (1 / 5 : ℝ) (1 / 2) ∧ wilsonRegion 1 3 (-1) ⊆ Icc (0 : ℝ) 1 := by
  have heq : wilsonRegion 1 3 (-1) = Icc (1 / 5 : ℝ) (1 / 2) := by
    rw [wilsonRegion_eq_Icc one_pos (by norm_num) (by rw [wilsonDisc_def]; norm_num),
      wilsonLower_one_three_neg_one, wilsonUpper_one_three_neg_one]
  exact ⟨heq, heq ▸ Icc_subset_Icc (by norm_num) (by norm_num)⟩

private lemma sqrt_wilsonDisc_four_two_half : √(wilsonDisc 4 2 (1 / 2)) = 2 * √2 := by
  rw [wilsonDisc_def,
    show (2 : ℝ) ^ 2 + 4 * 4 * (1 / 2) * (1 - 1 / 2) = 2 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]

/-- Concrete interior evaluation example: `wilsonLower 4 2 (1 / 2) = 1 / 2 - √2 / 4`. -/
theorem wilsonLower_four_two_half : wilsonLower 4 2 (1 / 2) = 1 / 2 - √2 / 4 := by
  rw [wilsonLower_def, sqrt_wilsonDisc_four_two_half]; ring

/-- Concrete interior evaluation example: `wilsonUpper 4 2 (1 / 2) = 1 / 2 + √2 / 4`. -/
theorem wilsonUpper_four_two_half : wilsonUpper 4 2 (1 / 2) = 1 / 2 + √2 / 4 := by
  rw [wilsonUpper_def, sqrt_wilsonDisc_four_two_half]; ring

/-- Concrete Wald non-admissibility example: `waldUpper 1 1 2 (1 / 2) 0 = 3 / 2 > 1`. -/
theorem waldUpper_overshoot :
    waldUpper 1 1 2 (1 / 2) 0 = 3 / 2 ∧ 1 < waldUpper 1 1 2 (1 / 2) 0 := by
  have heq : waldUpper 1 1 2 (1 / 2) 0 = 3 / 2 := by
    rw [waldUpper_def, binomDiffVar_def, binomPlugInVar_def, binomPlugInVar_def,
      show (1 / 2 : ℝ) * (1 - 1 / 2) / 1 + 0 * (1 - 0) / 1 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨heq, by linarith⟩

/-- Concrete Wald boundary collapse example at `hp₁ = hp₂ = 0`. -/
theorem waldInterval_zero_degenerate (n₁ n₂ z : ℝ) :
    waldLower n₁ n₂ z 0 0 = 0 ∧ waldUpper n₁ n₂ z 0 0 = 0 := by
  rw [waldLower_def, waldUpper_def, binomDiffVar_def, binomPlugInVar_def, binomPlugInVar_def]; simp

/-- Concrete two-sample plug-in variance bias example on `Bin(ℝ, 2, 1/2) × Bin(ℝ, 2, 1/2)`:
the expected Wald plug-in variance is `1 / 8 < 1 / 4 = Var[X₁ / 2 - X₂ / 2]`. -/
theorem integral_binomDiffVar_balanced_two_half :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (ℝ × ℝ) := Bin(ℝ, 2, half).prod Bin(ℝ, 2, half)
    (∫ ω, binomDiffVar 2 2 (ω.1 / 2) (ω.2 / 2) ∂P = 1 / 8) ∧
      (Var[fun ω ↦ ω.1 / 2 - ω.2 / 2; P] = 1 / 4) ∧
      (∫ ω, binomDiffVar 2 2 (ω.1 / 2) (ω.2 / 2) ∂P <
        Var[fun ω ↦ ω.1 / 2 - ω.2 / 2; P]) := by
  intro half P
  have hX₁ : HasLaw Prod.fst Bin(ℝ, 2, half) P := measurePreserving_fst.hasLaw
  have hX₂ : HasLaw Prod.snd Bin(ℝ, 2, half) P := measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  have hint : ∫ ω, binomDiffVar 2 2 (ω.1 / 2) (ω.2 / 2) ∂P = 1 / 8 := by
    have h0 := integral_binomDiffVar_of_hasLaw_binomial (n₁ := 2) (n₂ := 2)
      (by norm_num) (by norm_num) hX₁ hX₂
    simp only [Nat.cast_ofNat] at h0; rw [h0, binomDiffVar_def, binomPlugInVar_def, hhalf]; norm_num
  have hvar : Var[fun ω ↦ ω.1 / 2 - ω.2 / 2; P] = 1 / 4 := by
    have h0 := variance_sampleDiff_of_indepFun (n₁ := 2) (n₂ := 2)
      (by norm_num) (by norm_num) hX₁ hX₂ hind
    simp only [Nat.cast_ofNat] at h0; rw [h0, binomDiffVar_def, binomPlugInVar_def, hhalf]; norm_num
  exact ⟨hint, hvar, by linarith⟩

end PaperLib.Statistics
