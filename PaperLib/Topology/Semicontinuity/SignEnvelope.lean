module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Half-Line Indicators and Semicontinuous Sign Envelopes

This module defines the four half-line indicator functions on `ℝ` (`indUpperPos`, `indUpperNeg`,
`indLowerPos`, `indLowerNeg`) together with the upper and lower semicontinuous sign envelopes
`signStar` and `signLower`. It develops their evaluation rules, binary range characterizations,
partition-of-unity and difference identities, reflection dualities, pointwise order and
absolute-value bounds, global upper and lower semicontinuity on `ℝ`, and complete discontinuity
witnesses for all six functions and their negations at `0` within `Set.Icc (-1 : ℝ) 1`, on
`Set.Icc (-1 : ℝ) 1`, and on `ℝ`.

## Main declarations

- `indUpperPos`, `indUpperNeg`, `indLowerPos`, `indLowerNeg`: indicators of `[0, ∞)`, `(-∞, 0)`,
  `(0, ∞)`, and `(-∞, 0]` on `ℝ`.
- `signStar`, `signLower`: upper and lower semicontinuous sign envelopes on `ℝ`, taking values `1`
  and `-1` with `signLower 0 = -1 < 1 = signStar 0` and agreeing away from `0`.
- `indUpperPos_eq_zero_or_one`, `indUpperNeg_eq_zero_or_one`, `indLowerPos_eq_zero_or_one`,
  `indLowerNeg_eq_zero_or_one`, `signStar_eq_neg_one_or_one`, `signLower_eq_neg_one_or_one`:
  binary `{0, 1}` and `{-1, 1}` value characterizations.
- `indUpperPos_add_indUpperNeg`, `indLowerPos_add_indLowerNeg`, `indUpperPos_sub_indUpperNeg`,
  `indLowerPos_sub_indLowerNeg`: complementary indicator sums and sign-envelope difference
  decompositions.
- `indUpperPos_neg`, `indLowerNeg_neg`, `indUpperNeg_neg`, `indLowerPos_neg`, `signStar_neg`,
  `signLower_neg`: reflection dualities under `s ↦ -s`.
- `upperSemicontinuous_indUpperPos`, `lowerSemicontinuous_indUpperNeg`,
  `lowerSemicontinuous_indLowerPos`, `upperSemicontinuous_indLowerNeg`,
  `upperSemicontinuous_signStar`, `lowerSemicontinuous_signLower`,
  `lowerSemicontinuous_neg_indUpperPos`: global semicontinuity on `ℝ`.
- `not_continuousWithinAt_indUpperPos_zero`, `not_continuousWithinAt_indUpperNeg_zero`,
  `not_continuousWithinAt_indLowerPos_zero`, `not_continuousWithinAt_indLowerNeg_zero`,
  `not_continuousWithinAt_signStar_zero`, `not_continuousWithinAt_signLower_zero` (together with
  negated, `ContinuousOn (Set.Icc (-1 : ℝ) 1)`, and global `Continuous` counterparts): complete
  discontinuity witnesses for all six functions and their negations.
-/

@[expose] public section

open Set Filter
open scoped Topology

section SignEnvelope

/-- Closed nonnegative half-line indicator $\mathbf{1}_{[0, \infty)}(s)$ on $\mathbb{R}$. -/
noncomputable def indUpperPos (s : ℝ) : ℝ := if 0 ≤ s then 1 else 0

/-- Explicit unfolding of `indUpperPos`. -/
theorem indUpperPos_def (s : ℝ) : indUpperPos s = if 0 ≤ s then 1 else 0 := rfl

/-- Open negative half-line indicator $\mathbf{1}_{(-\infty, 0)}(s)$ on $\mathbb{R}$. -/
noncomputable def indUpperNeg (s : ℝ) : ℝ := if s < 0 then 1 else 0

/-- Explicit unfolding of `indUpperNeg`. -/
theorem indUpperNeg_def (s : ℝ) : indUpperNeg s = if s < 0 then 1 else 0 := rfl

/-- Open positive half-line indicator $\mathbf{1}_{(0, \infty)}(s)$ on $\mathbb{R}$. -/
noncomputable def indLowerPos (s : ℝ) : ℝ := if 0 < s then 1 else 0

/-- Explicit unfolding of `indLowerPos`. -/
theorem indLowerPos_def (s : ℝ) : indLowerPos s = if 0 < s then 1 else 0 := rfl

/-- Closed nonpositive half-line indicator $\mathbf{1}_{(-\infty, 0]}(s)$ on $\mathbb{R}$. -/
noncomputable def indLowerNeg (s : ℝ) : ℝ := if s ≤ 0 then 1 else 0

/-- Explicit unfolding of `indLowerNeg`. -/
theorem indLowerNeg_def (s : ℝ) : indLowerNeg s = if s ≤ 0 then 1 else 0 := rfl

/-- Upper semicontinuous sign envelope $\mathrm{sign}^*(s) = 1$ for $s \ge 0$ and $-1$ for
$s < 0$. -/
noncomputable def signStar (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1

/-- Explicit unfolding of `signStar`. -/
theorem signStar_def (s : ℝ) : signStar s = if 0 ≤ s then 1 else -1 := rfl

/-- Lower semicontinuous sign envelope $\mathrm{sign}_*(s) = 1$ for $s > 0$ and $-1$ for
$s \le 0$. -/
noncomputable def signLower (s : ℝ) : ℝ := if 0 < s then 1 else -1

/-- Explicit unfolding of `signLower`. -/
theorem signLower_def (s : ℝ) : signLower s = if 0 < s then 1 else -1 := rfl

/-- Value of `indUpperPos` for $s \ge 0$. -/
@[simp, grind =] theorem indUpperPos_of_nonneg {s : ℝ} (hs : 0 ≤ s) : indUpperPos s = 1 := by
  simp [indUpperPos_def, hs]

/-- Value of `indUpperPos` for $s < 0$. -/
@[simp, grind =] theorem indUpperPos_of_neg {s : ℝ} (hs : s < 0) : indUpperPos s = 0 := by
  simp [indUpperPos_def, not_le.mpr hs]

/-- Value of `indUpperNeg` for $s < 0$. -/
@[simp, grind =] theorem indUpperNeg_of_neg {s : ℝ} (hs : s < 0) : indUpperNeg s = 1 := by
  simp [indUpperNeg_def, hs]

/-- Value of `indUpperNeg` for $s \ge 0$. -/
@[simp, grind =] theorem indUpperNeg_of_nonneg {s : ℝ} (hs : 0 ≤ s) : indUpperNeg s = 0 := by
  simp [indUpperNeg_def, not_lt.mpr hs]

/-- Value of `indLowerPos` for $s > 0$. -/
@[simp, grind =] theorem indLowerPos_of_pos {s : ℝ} (hs : 0 < s) : indLowerPos s = 1 := by
  simp [indLowerPos_def, hs]

/-- Value of `indLowerPos` for $s \le 0$. -/
@[simp, grind =] theorem indLowerPos_of_nonpos {s : ℝ} (hs : s ≤ 0) : indLowerPos s = 0 := by
  simp [indLowerPos_def, not_lt.mpr hs]

/-- Value of `indLowerNeg` for $s \le 0$. -/
@[simp, grind =] theorem indLowerNeg_of_nonpos {s : ℝ} (hs : s ≤ 0) : indLowerNeg s = 1 := by
  simp [indLowerNeg_def, hs]

/-- Value of `indLowerNeg` for $s > 0$. -/
@[simp, grind =] theorem indLowerNeg_of_pos {s : ℝ} (hs : 0 < s) : indLowerNeg s = 0 := by
  simp [indLowerNeg_def, not_le.mpr hs]

/-- Value of `signStar` for $s \ge 0$. -/
@[simp, grind =] theorem signStar_of_nonneg {s : ℝ} (hs : 0 ≤ s) : signStar s = 1 := by
  simp [signStar_def, hs]

/-- Value of `signStar` for $s < 0$. -/
@[simp, grind =] theorem signStar_of_neg {s : ℝ} (hs : s < 0) : signStar s = -1 := by
  simp [signStar_def, not_le.mpr hs]

/-- Value of `signLower` for $s > 0$. -/
@[simp, grind =] theorem signLower_of_pos {s : ℝ} (hs : 0 < s) : signLower s = 1 := by
  simp [signLower_def, hs]

/-- Value of `signLower` for $s \le 0$. -/
@[simp, grind =] theorem signLower_of_nonpos {s : ℝ} (hs : s ≤ 0) : signLower s = -1 := by
  simp [signLower_def, not_lt.mpr hs]

/-- Evaluation $\mathrm{sign}^*(0) = 1$ for `signStar`. -/
theorem signStar_zero : signStar 0 = 1 := signStar_of_nonneg le_rfl

/-- Evaluation $\mathrm{sign}_*(0) = -1$ for `signLower`. -/
theorem signLower_zero : signLower 0 = -1 := signLower_of_nonpos le_rfl

/-- Strict jump $\mathrm{sign}_*(0) < \mathrm{sign}^*(0)$ at $0$. -/
theorem signLower_zero_lt_signStar_zero : signLower 0 < signStar 0 := by
  rw [signLower_zero, signStar_zero]
  norm_num

/-- Away from $0$, `signLower` and `signStar` agree. -/
theorem signLower_eq_signStar_of_ne_zero {s : ℝ} (hs : s ≠ 0) : signLower s = signStar s := by
  rcases lt_or_gt_of_ne hs with h | h
  · rw [signLower_of_nonpos h.le, signStar_of_neg h]
  · rw [signLower_of_pos h, signStar_of_nonneg h.le]

/-- Complementary partition identity $\mathbf{1}_{[0, \infty)}(s) + \mathbf{1}_{(-\infty, 0)}(s) =
1$. -/
theorem indUpperPos_add_indUpperNeg (s : ℝ) : indUpperPos s + indUpperNeg s = 1 := by
  rcases le_or_gt 0 s with hs | hs <;> simp [hs]

/-- Complementary partition identity $\mathbf{1}_{(0, \infty)}(s) + \mathbf{1}_{(-\infty, 0]}(s) =
1$. -/
theorem indLowerPos_add_indLowerNeg (s : ℝ) : indLowerPos s + indLowerNeg s = 1 := by
  rcases lt_or_ge 0 s with hs | hs <;> simp [hs]

/-- Difference decomposition $\mathbf{1}_{[0, \infty)}(s) - \mathbf{1}_{(-\infty, 0)}(s) =
\mathrm{sign}^*(s)$. -/
theorem indUpperPos_sub_indUpperNeg (s : ℝ) : indUpperPos s - indUpperNeg s = signStar s := by
  rcases le_or_gt 0 s with hs | hs <;> simp [hs]

/-- Difference decomposition $\mathbf{1}_{(0, \infty)}(s) - \mathbf{1}_{(-\infty, 0]}(s) =
\mathrm{sign}_*(s)$. -/
theorem indLowerPos_sub_indLowerNeg (s : ℝ) : indLowerPos s - indLowerNeg s = signLower s := by
  rcases lt_or_ge 0 s with hs | hs <;> simp [hs]

/-- Reflection identity $\mathbf{1}_{[0, \infty)}(-s) = \mathbf{1}_{(-\infty, 0]}(s)$. -/
@[simp, grind =] theorem indUpperPos_neg (s : ℝ) : indUpperPos (-s) = indLowerNeg s := by
  by_cases hs : s ≤ 0
  · rw [indUpperPos_of_nonneg (neg_nonneg.mpr hs), indLowerNeg_of_nonpos hs]
  · have hpos : 0 < s := not_le.mp hs
    rw [indUpperPos_of_neg (neg_lt_zero.mpr hpos), indLowerNeg_of_pos hpos]

/-- Reflection identity $\mathbf{1}_{(-\infty, 0]}(-s) = \mathbf{1}_{[0, \infty)}(s)$. -/
@[simp, grind =] theorem indLowerNeg_neg (s : ℝ) : indLowerNeg (-s) = indUpperPos s := by
  have h := indUpperPos_neg (-s)
  rwa [neg_neg, eq_comm] at h

/-- Reflection identity $\mathbf{1}_{(-\infty, 0)}(-s) = \mathbf{1}_{(0, \infty)}(s)$. -/
@[simp, grind =] theorem indUpperNeg_neg (s : ℝ) : indUpperNeg (-s) = indLowerPos s := by
  by_cases hs : 0 < s
  · rw [indUpperNeg_of_neg (neg_lt_zero.mpr hs), indLowerPos_of_pos hs]
  · have hle : s ≤ 0 := not_lt.mp hs
    rw [indUpperNeg_of_nonneg (neg_nonneg.mpr hle), indLowerPos_of_nonpos hle]

/-- Reflection identity $\mathbf{1}_{(0, \infty)}(-s) = \mathbf{1}_{(-\infty, 0)}(s)$. -/
@[simp, grind =] theorem indLowerPos_neg (s : ℝ) : indLowerPos (-s) = indUpperNeg s := by
  have h := indUpperNeg_neg (-s)
  rwa [neg_neg, eq_comm] at h

/-- Reflection duality $\mathrm{sign}^*(-s) = -\mathrm{sign}_*(s)$ between `signStar` and
`signLower`. -/
@[simp, grind =] theorem signStar_neg (s : ℝ) : signStar (-s) = -signLower s := by
  by_cases hs : 0 < s
  · rw [signStar_of_neg (neg_lt_zero.mpr hs), signLower_of_pos hs]
  · have hle : s ≤ 0 := not_lt.mp hs
    rw [signStar_of_nonneg (neg_nonneg.mpr hle), signLower_of_nonpos hle, neg_neg]

/-- Reflection duality $\mathrm{sign}_*(-s) = -\mathrm{sign}^*(s)$ between `signLower` and
`signStar`. -/
@[simp, grind =] theorem signLower_neg (s : ℝ) : signLower (-s) = -signStar s := by
  have h := signStar_neg (-s)
  rw [neg_neg] at h
  linarith

/-- Binary range $\mathbf{1}_{[0, \infty)}(s) \in \{0, 1\}$ of `indUpperPos`. -/
theorem indUpperPos_eq_zero_or_one (s : ℝ) : indUpperPos s = 0 ∨ indUpperPos s = 1 := by
  rcases le_or_gt 0 s with hs | hs <;> simp [hs]

/-- Binary range $\mathbf{1}_{(-\infty, 0)}(s) \in \{0, 1\}$ of `indUpperNeg`. -/
theorem indUpperNeg_eq_zero_or_one (s : ℝ) : indUpperNeg s = 0 ∨ indUpperNeg s = 1 := by
  rcases lt_or_ge s 0 with hs | hs <;> simp [hs]

/-- Binary range $\mathbf{1}_{(0, \infty)}(s) \in \{0, 1\}$ of `indLowerPos`. -/
theorem indLowerPos_eq_zero_or_one (s : ℝ) : indLowerPos s = 0 ∨ indLowerPos s = 1 := by
  rcases lt_or_ge 0 s with hs | hs <;> simp [hs]

/-- Binary range $\mathbf{1}_{(-\infty, 0]}(s) \in \{0, 1\}$ of `indLowerNeg`. -/
theorem indLowerNeg_eq_zero_or_one (s : ℝ) : indLowerNeg s = 0 ∨ indLowerNeg s = 1 := by
  rcases le_or_gt s 0 with hs | hs <;> simp [hs]

/-- Binary range $\mathrm{sign}^*(s) \in \{-1, 1\}$ of `signStar`. -/
theorem signStar_eq_neg_one_or_one (s : ℝ) : signStar s = -1 ∨ signStar s = 1 := by
  rcases le_or_gt 0 s with hs | hs <;> simp [hs]

/-- Binary range $\mathrm{sign}_*(s) \in \{-1, 1\}$ of `signLower`. -/
theorem signLower_eq_neg_one_or_one (s : ℝ) : signLower s = -1 ∨ signLower s = 1 := by
  rcases lt_or_ge 0 s with hs | hs <;> simp [hs]

/-- Nonnegativity $0 \le \mathbf{1}_{[0, \infty)}(s)$ of `indUpperPos`. -/
theorem zero_le_indUpperPos (s : ℝ) : 0 ≤ indUpperPos s := by
  rcases le_or_gt 0 s with hs | hs <;> simp [hs]

/-- Upper bound $\mathbf{1}_{[0, \infty)}(s) \le 1$ of `indUpperPos`. -/
theorem indUpperPos_le_one (s : ℝ) : indUpperPos s ≤ 1 := by
  rcases le_or_gt 0 s with hs | hs <;> simp [hs]

/-- Nonnegativity $0 \le \mathbf{1}_{(-\infty, 0)}(s)$ of `indUpperNeg`. -/
theorem zero_le_indUpperNeg (s : ℝ) : 0 ≤ indUpperNeg s := by
  rcases lt_or_ge s 0 with hs | hs <;> simp [hs]

/-- Upper bound $\mathbf{1}_{(-\infty, 0)}(s) \le 1$ of `indUpperNeg`. -/
theorem indUpperNeg_le_one (s : ℝ) : indUpperNeg s ≤ 1 := by
  rcases lt_or_ge s 0 with hs | hs <;> simp [hs]

/-- Nonnegativity $0 \le \mathbf{1}_{(0, \infty)}(s)$ of `indLowerPos`. -/
theorem zero_le_indLowerPos (s : ℝ) : 0 ≤ indLowerPos s := by
  rcases lt_or_ge 0 s with hs | hs <;> simp [hs]

/-- Upper bound $\mathbf{1}_{(0, \infty)}(s) \le 1$ of `indLowerPos`. -/
theorem indLowerPos_le_one (s : ℝ) : indLowerPos s ≤ 1 := by
  rcases lt_or_ge 0 s with hs | hs <;> simp [hs]

/-- Nonnegativity $0 \le \mathbf{1}_{(-\infty, 0]}(s)$ of `indLowerNeg`. -/
theorem zero_le_indLowerNeg (s : ℝ) : 0 ≤ indLowerNeg s := by
  rcases le_or_gt s 0 with hs | hs <;> simp [hs]

/-- Upper bound $\mathbf{1}_{(-\infty, 0]}(s) \le 1$ of `indLowerNeg`. -/
theorem indLowerNeg_le_one (s : ℝ) : indLowerNeg s ≤ 1 := by
  rcases le_or_gt s 0 with hs | hs <;> simp [hs]

/-- Lower bound $-1 \le \mathrm{sign}_*(s)$ for `signLower`. -/
theorem neg_one_le_signLower (s : ℝ) : -1 ≤ signLower s := by
  rcases lt_or_ge 0 s with hs | hs <;> simp [hs]

/-- Pointwise inequality $\mathrm{sign}_*(s) \le \mathrm{sign}^*(s)$ between `signLower` and
`signStar`. -/
theorem signLower_le_signStar (s : ℝ) : signLower s ≤ signStar s := by
  rcases lt_or_ge 0 s with hs | hs
  · simp [hs, hs.le]
  · rcases le_or_gt 0 s with hs0 | hs0 <;> simp [hs, hs0]

/-- Upper bound $\mathrm{sign}^*(s) \le 1$ for `signStar`. -/
theorem signStar_le_one (s : ℝ) : signStar s ≤ 1 := by
  rcases le_or_gt 0 s with hs | hs <;> simp [hs]

/-- Lower bound $-1 \le \mathrm{sign}^*(s)$ for `signStar`. -/
theorem neg_one_le_signStar (s : ℝ) : -1 ≤ signStar s :=
  (neg_one_le_signLower s).trans (signLower_le_signStar s)

/-- Upper bound $\mathrm{sign}_*(s) \le 1$ for `signLower`. -/
theorem signLower_le_one (s : ℝ) : signLower s ≤ 1 :=
  (signLower_le_signStar s).trans (signStar_le_one s)

/-- Unit absolute value $|\mathrm{sign}^*(s)| = 1$ for `signStar`. -/
theorem abs_signStar_eq_one (s : ℝ) : |signStar s| = 1 := by
  rcases le_or_gt 0 s with hs | hs <;> simp [hs]

/-- Unit absolute value $|\mathrm{sign}_*(s)| = 1$ for `signLower`. -/
theorem abs_signLower_eq_one (s : ℝ) : |signLower s| = 1 := by
  rcases lt_or_ge 0 s with hs | hs <;> simp [hs]

/-- Upper semicontinuity of `indUpperPos` on $\mathbb{R}$. -/
theorem upperSemicontinuous_indUpperPos : UpperSemicontinuous indUpperPos := by
  intro s c hc
  by_cases hs : 0 ≤ s
  · rw [indUpperPos_of_nonneg hs] at hc
    exact Eventually.of_forall fun y ↦ (indUpperPos_le_one y).trans_lt hc
  · have hs' : s < 0 := not_le.mp hs
    rw [indUpperPos_of_neg hs'] at hc
    filter_upwards [Iio_mem_nhds hs'] with y hy
    rwa [indUpperPos_of_neg hy]

/-- Lower semicontinuity of `indUpperNeg` on $\mathbb{R}$. -/
theorem lowerSemicontinuous_indUpperNeg : LowerSemicontinuous indUpperNeg := by
  intro s c hc
  by_cases hs : s < 0
  · rw [indUpperNeg_of_neg hs] at hc
    filter_upwards [Iio_mem_nhds hs] with y hy
    rwa [indUpperNeg_of_neg hy]
  · rw [indUpperNeg_of_nonneg (not_lt.mp hs)] at hc
    exact Eventually.of_forall fun y ↦ hc.trans_le (zero_le_indUpperNeg y)

/-- Lower semicontinuity of `indLowerPos` on $\mathbb{R}$. -/
theorem lowerSemicontinuous_indLowerPos : LowerSemicontinuous indLowerPos := by
  intro s c hc
  by_cases hs : 0 < s
  · rw [indLowerPos_of_pos hs] at hc
    filter_upwards [Ioi_mem_nhds hs] with y hy
    rwa [indLowerPos_of_pos hy]
  · rw [indLowerPos_of_nonpos (not_lt.mp hs)] at hc
    exact Eventually.of_forall fun y ↦ hc.trans_le (zero_le_indLowerPos y)

/-- Upper semicontinuity of `indLowerNeg` on $\mathbb{R}$. -/
theorem upperSemicontinuous_indLowerNeg : UpperSemicontinuous indLowerNeg := by
  intro s c hc
  by_cases hs : s ≤ 0
  · rw [indLowerNeg_of_nonpos hs] at hc
    exact Eventually.of_forall fun y ↦ (indLowerNeg_le_one y).trans_lt hc
  · have hs' : 0 < s := not_le.mp hs
    rw [indLowerNeg_of_pos hs'] at hc
    filter_upwards [Ioi_mem_nhds hs'] with y hy
    rwa [indLowerNeg_of_pos hy]

/-- Upper semicontinuity of `signStar` on $\mathbb{R}$. -/
theorem upperSemicontinuous_signStar : UpperSemicontinuous signStar := by
  intro s c hc
  by_cases hs : 0 ≤ s
  · rw [signStar_of_nonneg hs] at hc
    exact Eventually.of_forall fun y ↦ (signStar_le_one y).trans_lt hc
  · have hs' : s < 0 := not_le.mp hs
    rw [signStar_of_neg hs'] at hc
    filter_upwards [Iio_mem_nhds hs'] with y hy
    rwa [signStar_of_neg hy]

/-- Lower semicontinuity of `signLower` on $\mathbb{R}$. -/
theorem lowerSemicontinuous_signLower : LowerSemicontinuous signLower := by
  intro s c hc
  by_cases hs : 0 < s
  · rw [signLower_of_pos hs] at hc
    filter_upwards [Ioi_mem_nhds hs] with y hy
    rwa [signLower_of_pos hy]
  · rw [signLower_of_nonpos (not_lt.mp hs)] at hc
    exact Eventually.of_forall fun y ↦ hc.trans_le (neg_one_le_signLower y)

/-- Lower semicontinuity of `-indUpperPos` on $\mathbb{R}$. -/
theorem lowerSemicontinuous_neg_indUpperPos : LowerSemicontinuous (-indUpperPos) :=
  upperSemicontinuous_indUpperPos.neg

private lemma exists_neg_of_eventually_nhdsWithin_Icc_zero {P : ℝ → Prop}
    (h : ∀ᶠ y in 𝓝[Icc (-1 : ℝ) 1] 0, P y) : ∃ y < 0, P y := by
  rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h
  rcases h with ⟨u, hu, hsub⟩
  rcases exists_Ioc_subset_of_mem_nhds hu ⟨-1, by norm_num⟩ with ⟨l, hl0, hl⟩
  have hy_neg : max (l / 2) (-1 / 2) < 0 := max_lt (by linarith) (by norm_num)
  refine ⟨max (l / 2) (-1 / 2), hy_neg, hsub ⟨hl ⟨?_, hy_neg.le⟩, ?_, hy_neg.le.trans zero_le_one⟩⟩
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · exact le_trans (by norm_num) (le_max_right _ _)

private lemma exists_pos_of_eventually_nhdsWithin_Icc_zero {P : ℝ → Prop}
    (h : ∀ᶠ y in 𝓝[Icc (-1 : ℝ) 1] 0, P y) : ∃ y > 0, P y := by
  rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h
  rcases h with ⟨u, hu, hsub⟩
  rcases exists_Ico_subset_of_mem_nhds hu ⟨1, by norm_num⟩ with ⟨r, hr0, hr⟩
  have hy_pos : 0 < min (r / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine ⟨min (r / 2) (1 / 2), hy_pos, hsub ⟨hr ⟨hy_pos.le, ?_⟩, ?_, ?_⟩⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact le_trans (by norm_num) hy_pos.le
  · exact le_trans (min_le_right _ _) (by norm_num)

/-- The closed nonnegative half-line indicator `indUpperPos` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_indUpperPos_zero :
    ¬ ContinuousWithinAt indUpperPos (Set.Icc (-1 : ℝ) 1) 0 := by
  intro h0
  have h := lowerSemicontinuousWithinAt_iff.mp h0.lowerSemicontinuousWithinAt (1 / 2)
    (by rw [indUpperPos_of_nonneg le_rfl]; norm_num)
  rcases exists_neg_of_eventually_nhdsWithin_Icc_zero h with ⟨y, hy, hyP⟩
  rw [indUpperPos_of_neg hy] at hyP
  linarith

/-- The negated closed nonnegative half-line indicator `-indUpperPos` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_neg_indUpperPos_zero :
    ¬ ContinuousWithinAt (-indUpperPos) (Set.Icc (-1 : ℝ) 1) 0 := by
  intro h0
  exact not_continuousWithinAt_indUpperPos_zero (by simpa only [neg_neg] using h0.neg)

/-- The closed nonnegative half-line indicator `indUpperPos` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_indUpperPos : ¬ ContinuousOn indUpperPos (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_indUpperPos_zero (hcont 0 (by norm_num))

/-- The negated closed nonnegative half-line indicator `-indUpperPos` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_neg_indUpperPos : ¬ ContinuousOn (-indUpperPos) (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_neg_indUpperPos_zero (hcont 0 (by norm_num))

/-- The closed nonnegative half-line indicator `indUpperPos` is not continuous on `ℝ`. -/
theorem not_continuous_indUpperPos : ¬ Continuous indUpperPos :=
  fun h ↦ not_continuousWithinAt_indUpperPos_zero h.continuousWithinAt

/-- The negated closed nonnegative half-line indicator `-indUpperPos` is not continuous on `ℝ`. -/
theorem not_continuous_neg_indUpperPos : ¬ Continuous (-indUpperPos) :=
  fun h ↦ not_continuousWithinAt_neg_indUpperPos_zero h.continuousWithinAt

/-- The open negative half-line indicator `indUpperNeg` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_indUpperNeg_zero :
    ¬ ContinuousWithinAt indUpperNeg (Set.Icc (-1 : ℝ) 1) 0 := fun h0 ↦ by
  have hsub : (fun _ : ℝ ↦ (1 : ℝ)) - indUpperNeg = indUpperPos :=
    funext fun s ↦ sub_eq_of_eq_add (indUpperPos_add_indUpperNeg s).symm
  exact not_continuousWithinAt_indUpperPos_zero (hsub ▸ continuousWithinAt_const.sub h0)

/-- The negated open negative half-line indicator `-indUpperNeg` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_neg_indUpperNeg_zero :
    ¬ ContinuousWithinAt (-indUpperNeg) (Set.Icc (-1 : ℝ) 1) 0 :=
  fun h0 ↦ not_continuousWithinAt_indUpperNeg_zero (by simpa only [neg_neg] using h0.neg)

/-- The open negative half-line indicator `indUpperNeg` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_indUpperNeg : ¬ ContinuousOn indUpperNeg (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_indUpperNeg_zero (hcont 0 (by norm_num))

/-- The negated open negative half-line indicator `-indUpperNeg` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_neg_indUpperNeg : ¬ ContinuousOn (-indUpperNeg) (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_neg_indUpperNeg_zero (hcont 0 (by norm_num))

/-- The open negative half-line indicator `indUpperNeg` is not continuous on `ℝ`. -/
theorem not_continuous_indUpperNeg : ¬ Continuous indUpperNeg :=
  fun h ↦ not_continuousWithinAt_indUpperNeg_zero h.continuousWithinAt

/-- The negated open negative half-line indicator `-indUpperNeg` is not continuous on `ℝ`. -/
theorem not_continuous_neg_indUpperNeg : ¬ Continuous (-indUpperNeg) :=
  fun h ↦ not_continuousWithinAt_neg_indUpperNeg_zero h.continuousWithinAt

/-- The open positive half-line indicator `indLowerPos` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_indLowerPos_zero :
    ¬ ContinuousWithinAt indLowerPos (Set.Icc (-1 : ℝ) 1) 0 := fun h0 ↦ by
  have h : indLowerPos 0 < 1 / 2 := by rw [indLowerPos_of_nonpos le_rfl]; norm_num
  rcases exists_pos_of_eventually_nhdsWithin_Icc_zero
    (upperSemicontinuousWithinAt_iff.mp h0.upperSemicontinuousWithinAt _ h) with ⟨y, hy, hyP⟩
  linarith [indLowerPos_of_pos hy]

/-- The negated open positive half-line indicator `-indLowerPos` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_neg_indLowerPos_zero :
    ¬ ContinuousWithinAt (-indLowerPos) (Set.Icc (-1 : ℝ) 1) 0 :=
  fun h0 ↦ not_continuousWithinAt_indLowerPos_zero (by simpa only [neg_neg] using h0.neg)

/-- The open positive half-line indicator `indLowerPos` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_indLowerPos : ¬ ContinuousOn indLowerPos (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_indLowerPos_zero (hcont 0 (by norm_num))

/-- The negated open positive half-line indicator `-indLowerPos` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_neg_indLowerPos : ¬ ContinuousOn (-indLowerPos) (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_neg_indLowerPos_zero (hcont 0 (by norm_num))

/-- The open positive half-line indicator `indLowerPos` is not continuous on `ℝ`. -/
theorem not_continuous_indLowerPos : ¬ Continuous indLowerPos :=
  fun h ↦ not_continuousWithinAt_indLowerPos_zero h.continuousWithinAt

/-- The negated open positive half-line indicator `-indLowerPos` is not continuous on `ℝ`. -/
theorem not_continuous_neg_indLowerPos : ¬ Continuous (-indLowerPos) :=
  fun h ↦ not_continuousWithinAt_neg_indLowerPos_zero h.continuousWithinAt

/-- The closed nonpositive half-line indicator `indLowerNeg` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_indLowerNeg_zero :
    ¬ ContinuousWithinAt indLowerNeg (Set.Icc (-1 : ℝ) 1) 0 := fun h0 ↦ by
  have hsub : (fun _ : ℝ ↦ (1 : ℝ)) - indLowerNeg = indLowerPos :=
    funext fun s ↦ sub_eq_of_eq_add (indLowerPos_add_indLowerNeg s).symm
  exact not_continuousWithinAt_indLowerPos_zero (hsub ▸ continuousWithinAt_const.sub h0)

/-- The negated closed nonpositive half-line indicator `-indLowerNeg` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_neg_indLowerNeg_zero :
    ¬ ContinuousWithinAt (-indLowerNeg) (Set.Icc (-1 : ℝ) 1) 0 :=
  fun h0 ↦ not_continuousWithinAt_indLowerNeg_zero (by simpa only [neg_neg] using h0.neg)

/-- The closed nonpositive half-line indicator `indLowerNeg` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_indLowerNeg : ¬ ContinuousOn indLowerNeg (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_indLowerNeg_zero (hcont 0 (by norm_num))

/-- The negated closed nonpositive half-line indicator `-indLowerNeg` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_neg_indLowerNeg : ¬ ContinuousOn (-indLowerNeg) (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_neg_indLowerNeg_zero (hcont 0 (by norm_num))

/-- The closed nonpositive half-line indicator `indLowerNeg` is not continuous on `ℝ`. -/
theorem not_continuous_indLowerNeg : ¬ Continuous indLowerNeg :=
  fun h ↦ not_continuousWithinAt_indLowerNeg_zero h.continuousWithinAt

/-- The negated closed nonpositive half-line indicator `-indLowerNeg` is not continuous on `ℝ`. -/
theorem not_continuous_neg_indLowerNeg : ¬ Continuous (-indLowerNeg) :=
  fun h ↦ not_continuousWithinAt_neg_indLowerNeg_zero h.continuousWithinAt

/-- The upper semicontinuous sign envelope `signStar` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_signStar_zero :
    ¬ ContinuousWithinAt signStar (Set.Icc (-1 : ℝ) 1) 0 := by
  intro h0
  have h := lowerSemicontinuousWithinAt_iff.mp h0.lowerSemicontinuousWithinAt 0
    (by rw [signStar_zero]; norm_num)
  rcases exists_neg_of_eventually_nhdsWithin_Icc_zero h with ⟨y, hy, hyP⟩
  rw [signStar_of_neg hy] at hyP
  linarith

/-- The negated upper semicontinuous sign envelope `-signStar` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_neg_signStar_zero :
    ¬ ContinuousWithinAt (-signStar) (Set.Icc (-1 : ℝ) 1) 0 :=
  fun h0 ↦ not_continuousWithinAt_signStar_zero (by simpa only [neg_neg] using h0.neg)

/-- The upper semicontinuous sign envelope `signStar` is not continuous on `Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_signStar : ¬ ContinuousOn signStar (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_signStar_zero (hcont 0 (by norm_num))

/-- The negated upper semicontinuous sign envelope `-signStar` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_neg_signStar : ¬ ContinuousOn (-signStar) (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_neg_signStar_zero (hcont 0 (by norm_num))

/-- The upper semicontinuous sign envelope `signStar` is not continuous on `ℝ`. -/
theorem not_continuous_signStar : ¬ Continuous signStar :=
  fun h ↦ not_continuousWithinAt_signStar_zero h.continuousWithinAt

/-- The negated upper semicontinuous sign envelope `-signStar` is not continuous on `ℝ`. -/
theorem not_continuous_neg_signStar : ¬ Continuous (-signStar) :=
  fun h ↦ not_continuousWithinAt_neg_signStar_zero h.continuousWithinAt

/-- The lower semicontinuous sign envelope `signLower` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_signLower_zero :
    ¬ ContinuousWithinAt signLower (Set.Icc (-1 : ℝ) 1) 0 := by
  intro h0
  have h := upperSemicontinuousWithinAt_iff.mp h0.upperSemicontinuousWithinAt 0
    (by rw [signLower_zero]; norm_num)
  rcases exists_pos_of_eventually_nhdsWithin_Icc_zero h with ⟨y, hy, hyP⟩
  rw [signLower_of_pos hy] at hyP
  linarith

/-- The negated lower semicontinuous sign envelope `-signLower` is not continuous within
`Set.Icc (-1 : ℝ) 1` at `0`. -/
theorem not_continuousWithinAt_neg_signLower_zero :
    ¬ ContinuousWithinAt (-signLower) (Set.Icc (-1 : ℝ) 1) 0 :=
  fun h0 ↦ not_continuousWithinAt_signLower_zero (by simpa only [neg_neg] using h0.neg)

/-- The lower semicontinuous sign envelope `signLower` is not continuous on `Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_signLower : ¬ ContinuousOn signLower (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_signLower_zero (hcont 0 (by norm_num))

/-- The negated lower semicontinuous sign envelope `-signLower` is not continuous on
`Set.Icc (-1 : ℝ) 1`. -/
theorem not_continuousOn_neg_signLower : ¬ ContinuousOn (-signLower) (Set.Icc (-1 : ℝ) 1) :=
  fun hcont ↦ not_continuousWithinAt_neg_signLower_zero (hcont 0 (by norm_num))

/-- The lower semicontinuous sign envelope `signLower` is not continuous on `ℝ`. -/
theorem not_continuous_signLower : ¬ Continuous signLower :=
  fun h ↦ not_continuousWithinAt_signLower_zero h.continuousWithinAt

/-- The negated lower semicontinuous sign envelope `-signLower` is not continuous on `ℝ`. -/
theorem not_continuous_neg_signLower : ¬ Continuous (-signLower) :=
  fun h ↦ not_continuousWithinAt_neg_signLower_zero h.continuousWithinAt

end SignEnvelope
