module

public import PaperLib.Analysis.Mulholland.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Piecewise-Linear Mulholland Characteristics and Complementary $\Delta_2$ Criteria

This module develops the piecewise-linear characteristic constructor `MeasureTheory.piecewiseChar`
for Mulholland Young functions, establishing global convexity, continuity, monotonicity,
$N$-function regularity, global $\Delta_2$ growth bounds, non-affine characteristic oscillation, and
complementary $\Delta_2$ criteria under two-sided power bounds:

1. **Piecewise-linear characteristics (`MeasureTheory.piecewiseChar`)**:
   affine `c₀ + m₀ * s` on `(-∞, 0]` and continuous piecewise-linear with slope `m r` on
   `[r * step, (r + 1) * step]`. Supporting affine lines (`MeasureTheory.piecewiseCharLine`)
   yield global convexity, continuity, monotonicity, `IsMulhollandYoung`, and `IsNFunction`
   regularity for `mulhollandOfChar (piecewiseChar m₀ c₀ step m)`.
2. **Growth, $\Delta_2$, and non-affine oscillation**:
   uniform slope bounds `∀ r, m r ≤ M` yield `χ (s + d) - χ s ≤ M * d` and global `Δ₂`;
   strictly increasing bounded slopes `(StrictMono m, Tendsto m atTop (𝓝 M))` ensure every step
   `d > 0` exhibits varying characteristic increments `χ (s₁ + d) - χ s₁ ≠ χ (s₂ + d) - χ s₂`,
   preventing multiplicative homogeneity of `mulhollandOfChar χ` at every positive scale `c > 0`.
3. **Asymptote sandwich and complementary $\Delta_2$ under power bounds**:
   partial-sum deficit bounds yield `M * s + (c₀ - step * B) ≤ χ s ≤ M * s + c₀` for `s ≥ 0`,
   and two-sided power bounds near `+∞` (and on `[0, 1]`) imply `AsymptoticDelta2 (nComplement Φ)`
   (respectively `SatisfiesDelta2 (toYoungFunction (nComplement Φ))`).
4. **Witnesses**:
   a concrete dyadic characteristic witness satisfying `IsMulhollandYoung`, `IsNFunction`, global
   `Δ₂` for both `Φ` and `nComplement Φ`, and universal non-homogeneity, alongside negative
   convexity and $N$-function sharpness witnesses.

## Main declarations

* `MeasureTheory.piecewiseChar`, `MeasureTheory.piecewiseChar_def`,
  `MeasureTheory.piecewiseChar_zero`, `MeasureTheory.piecewiseChar_of_nonpos`,
  `MeasureTheory.piecewiseChar_nat_mul_step`, `MeasureTheory.piecewiseChar_of_mem_Icc`.
* `MeasureTheory.piecewiseCharLine`, `MeasureTheory.piecewiseCharLine_def`,
  `MeasureTheory.piecewiseCharLine_le_piecewiseChar`,
  `MeasureTheory.convexOn_piecewiseChar`, `MeasureTheory.continuous_piecewiseChar`,
  `MeasureTheory.monotone_piecewiseChar`,
  `MeasureTheory.isMulhollandYoung_mulhollandOfChar_piecewiseChar`,
  `MeasureTheory.isNFunction_mulhollandOfChar_piecewiseChar`.
* `MeasureTheory.piecewiseChar_add_sub_le_of_bdd`,
  `MeasureTheory.asymptoticDelta2_mulhollandOfChar_piecewiseChar`,
  `MeasureTheory.satisfiesDelta2_mulhollandOfChar_piecewiseChar`,
  `MeasureTheory.exists_diff_ne_of_strictMono_piecewiseChar`,
  `MeasureTheory.exists_ne_mul_nFunctionInv_two_of_nonconst_char_diff`,
  `MeasureTheory.piecewiseChar_between_asymptote`.
* `MeasureTheory.asymptoticDelta2_nComplement_of_rpow_bounds`,
  `MeasureTheory.satisfiesDelta2_nComplement_of_rpow_bounds`.
* Witnesses: `MeasureTheory.dyadicPiecewiseChar`,
  `MeasureTheory.isMulhollandYoung_dyadicPiecewiseChar`,
  `MeasureTheory.isNFunction_dyadicPiecewiseChar`,
  `MeasureTheory.satisfiesDelta2_dyadicPiecewiseChar`,
  `MeasureTheory.satisfiesDelta2_nComplement_dyadicPiecewiseChar`,
  `MeasureTheory.exists_ne_mul_nFunctionInv_two_dyadicPiecewiseChar`,
  `MeasureTheory.not_convexOn_piecewiseChar_nonmonotone`,
  `MeasureTheory.not_isNFunction_mulhollandOfChar_piecewiseChar_zero`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section PiecewiseChar

/-- Piecewise-linear characteristic function: equal to `c₀ + m₀ * s` for `s ≤ 0`, and on each
interval `[r * step, (r + 1) * step]` (`r = Nat.floor (s / step)`) equal to the continuous
piecewise-linear interpolation with slope `m r`. -/
noncomputable def piecewiseChar (m₀ c₀ step : ℝ) (m : ℕ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then c₀ + m₀ * s
  else
    let r := Nat.floor (s / step)
    c₀ + step * (∑ j ∈ Finset.range r, m j) + m r * (s - (r : ℝ) * step)

/-- Definitional unfolding of `MeasureTheory.piecewiseChar`. -/
theorem piecewiseChar_def (m₀ c₀ step : ℝ) (m : ℕ → ℝ) (s : ℝ) :
    piecewiseChar m₀ c₀ step m s =
      if s ≤ 0 then c₀ + m₀ * s
      else
        let r := Nat.floor (s / step)
        c₀ + step * (∑ j ∈ Finset.range r, m j) + m r * (s - (r : ℝ) * step) :=
  rfl

/-- Evaluation of `piecewiseChar` on `(-∞, 0]`. -/
theorem piecewiseChar_of_nonpos {m₀ c₀ step : ℝ} {m : ℕ → ℝ} {s : ℝ} (hs : s ≤ 0) :
    piecewiseChar m₀ c₀ step m s = c₀ + m₀ * s := by
  rw [piecewiseChar_def, ite_eq_left_iff.2 fun h ↦ (h hs).elim]

/-- Evaluation of `piecewiseChar` at `0`. -/
@[simp, grind =]
theorem piecewiseChar_zero (m₀ c₀ step : ℝ) (m : ℕ → ℝ) :
    piecewiseChar m₀ c₀ step m 0 = c₀ := by
  rw [piecewiseChar_of_nonpos le_rfl, mul_zero, add_zero]

/-- Exact evaluation of `piecewiseChar` at grid nodes `(r : ℝ) * step`. -/
theorem piecewiseChar_nat_mul_step {m₀ c₀ step : ℝ} {m : ℕ → ℝ} (hstep : 0 < step) (r : ℕ) :
    piecewiseChar m₀ c₀ step m ((r : ℝ) * step) = c₀ + step * (∑ j ∈ Finset.range r, m j) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hpos : 0 < (r : ℝ) * step := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hr)) hstep
    rw [piecewiseChar_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hpos)]
    dsimp only
    rw [mul_div_cancel_right₀ _ hstep.ne', Nat.floor_natCast, sub_self, mul_zero, add_zero]

/-- Exact affine formula for `piecewiseChar` on the closed interval `[r * step, (r + 1) * step]`. -/
theorem piecewiseChar_of_mem_Icc {m₀ c₀ step : ℝ} {m : ℕ → ℝ} (hstep : 0 < step) (r : ℕ)
    {s : ℝ} (hs : s ∈ Icc ((r : ℝ) * step) (((r : ℝ) + 1) * step)) :
    piecewiseChar m₀ c₀ step m s =
      c₀ + step * (∑ j ∈ Finset.range r, m j) + m r * (s - (r : ℝ) * step) := by
  rcases le_or_gt s 0 with hs0 | hs_pos
  · have hr0 : r = 0 := by
      by_contra hne
      have hpos : 0 < (r : ℝ) * step := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)) hstep
      linarith [hs.1]
    have hs_eq : s = 0 := le_antisymm hs0 (by simpa [hr0] using hs.1)
    subst hr0 hs_eq
    simp
  · rcases eq_or_lt_of_le hs.2 with hs_top | hs_lt
    · rw [hs_top, show ((r : ℝ) + 1) * step = ((r + 1 : ℕ) : ℝ) * step by push_cast; ring,
        piecewiseChar_nat_mul_step hstep (r + 1), Finset.sum_range_succ]
      push_cast
      ring
    · have hfl : Nat.floor (s / step) = r := by
        rw [Nat.floor_eq_iff (div_nonneg hs_pos.le hstep.le)]
        exact ⟨(le_div_iff₀ hstep).2 hs.1, (div_lt_iff₀ hstep).2 hs_lt⟩
      rw [piecewiseChar_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hs_pos)]
      dsimp only
      rw [hfl]

/-- Supporting affine line for `piecewiseChar`: the left-half-line formula `c₀ + m₀ * s` for
`k < 0`, and the `k.toNat`-th interval affine extension for `k ≥ 0`. -/
noncomputable def piecewiseCharLine (m₀ c₀ step : ℝ) (m : ℕ → ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  if k < 0 then c₀ + m₀ * s
  else
    let r := k.toNat
    c₀ + step * (∑ j ∈ Finset.range r, m j) + m r * (s - (r : ℝ) * step)

/-- Definitional unfolding of `MeasureTheory.piecewiseCharLine`. -/
theorem piecewiseCharLine_def (m₀ c₀ step : ℝ) (m : ℕ → ℝ) (k : ℤ) (s : ℝ) :
    piecewiseCharLine m₀ c₀ step m k s =
      if k < 0 then c₀ + m₀ * s
      else
        let r := k.toNat
        c₀ + step * (∑ j ∈ Finset.range r, m j) + m r * (s - (r : ℝ) * step) :=
  rfl

/-- Evaluation of `piecewiseCharLine` for negative indices `k < 0`. -/
theorem piecewiseCharLine_of_neg {m₀ c₀ step : ℝ} {m : ℕ → ℝ} {k : ℤ} (hk : k < 0) (s : ℝ) :
    piecewiseCharLine m₀ c₀ step m k s = c₀ + m₀ * s := by
  rw [piecewiseCharLine_def, ite_eq_left_iff.2 fun h ↦ (h hk).elim]

/-- Evaluation of `piecewiseCharLine` at `k = -1`. -/
@[simp]
theorem piecewiseCharLine_neg_one (m₀ c₀ step : ℝ) (m : ℕ → ℝ) (s : ℝ) :
    piecewiseCharLine m₀ c₀ step m (-1) s = c₀ + m₀ * s :=
  piecewiseCharLine_of_neg (by norm_num) s

/-- Evaluation of `piecewiseCharLine` at a nonnegative integer index `(r : ℤ)`. -/
@[simp]
theorem piecewiseCharLine_natCast (m₀ c₀ step : ℝ) (m : ℕ → ℝ) (r : ℕ) (s : ℝ) :
    piecewiseCharLine m₀ c₀ step m (r : ℤ) s =
      c₀ + step * (∑ j ∈ Finset.range r, m j) + m r * (s - (r : ℝ) * step) := by
  rw [piecewiseCharLine_def,
    ite_eq_right_iff.2 fun h ↦ absurd h (Int.not_lt.2 (Int.natCast_nonneg r))]
  simp

/-- Every value `piecewiseChar m₀ c₀ step m s` equals `piecewiseCharLine m₀ c₀ step m k s` for an
appropriate index `k : ℤ`. -/
theorem exists_piecewiseCharLine_eq {m₀ c₀ step : ℝ} {m : ℕ → ℝ} (s : ℝ) :
    ∃ k : ℤ, piecewiseChar m₀ c₀ step m s = piecewiseCharLine m₀ c₀ step m k s := by
  rcases le_or_gt s 0 with hs | hs
  · exact ⟨-1, by rw [piecewiseChar_of_nonpos hs, piecewiseCharLine_neg_one]⟩
  · refine ⟨(Nat.floor (s / step) : ℤ), ?_⟩
    rw [piecewiseChar_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hs),
      piecewiseCharLine_natCast]

/-- Supporting-line lower bound: when `0 < step`, `m₀ ≤ m 0`, and `Monotone m`, every supporting
affine line lies everywhere below `piecewiseChar`. -/
theorem piecewiseCharLine_le_piecewiseChar {m₀ c₀ step : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) (k : ℤ) (s : ℝ) :
    piecewiseCharLine m₀ c₀ step m k s ≤ piecewiseChar m₀ c₀ step m s := by
  have hm_ge : ∀ j : ℕ, m₀ ≤ m j := fun j ↦ hm₀.trans (hm (Nat.zero_le j))
  rcases lt_or_ge k 0 with hk | hk
  · rw [piecewiseCharLine_of_neg hk]
    rcases le_or_gt s 0 with hs | hs
    · rw [piecewiseChar_of_nonpos hs]
    · rw [piecewiseChar_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hs)]
      set q := Nat.floor (s / step)
      have hq_le : (q : ℝ) * step ≤ s :=
        (le_div_iff₀ hstep).1 (Nat.floor_le (div_nonneg hs.le hstep.le))
      have hsum : (q : ℝ) * m₀ ≤ ∑ j ∈ Finset.range q, m j := by
        calc
          (q : ℝ) * m₀ = ∑ _ ∈ Finset.range q, m₀ := by simp
          _ ≤ ∑ j ∈ Finset.range q, m j := Finset.sum_le_sum fun j _ ↦ hm_ge j
      have hmul1 : m₀ * ((q : ℝ) * step) ≤ step * ∑ j ∈ Finset.range q, m j := by
        nlinarith [mul_le_mul_of_nonneg_left hsum hstep.le]
      have hmul2 : m₀ * (s - (q : ℝ) * step) ≤ m q * (s - (q : ℝ) * step) :=
        mul_le_mul_of_nonneg_right (hm_ge q) (sub_nonneg.2 hq_le)
      linarith
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [piecewiseCharLine_natCast]
    rcases le_or_gt s 0 with hs | hs
    · rw [piecewiseChar_of_nonpos hs]
      have hsum : ∑ j ∈ Finset.range r, m j ≤ (r : ℝ) * m r := by
        calc
          ∑ j ∈ Finset.range r, m j ≤ ∑ _ ∈ Finset.range r, m r :=
            Finset.sum_le_sum fun j hj ↦ hm (Finset.mem_range.1 hj).le
          _ = (r : ℝ) * m r := by simp
      have hmul1 : step * ∑ j ∈ Finset.range r, m j ≤ m r * ((r : ℝ) * step) := by
        nlinarith [mul_le_mul_of_nonneg_left hsum hstep.le]
      have hmul2 : m r * s ≤ m₀ * s :=
        mul_le_mul_of_nonpos_right (hm_ge r) hs
      linarith
    · rw [piecewiseChar_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hs)]
      dsimp only
      set q := Nat.floor (s / step)
      have hq_le : (q : ℝ) * step ≤ s :=
        (le_div_iff₀ hstep).1 (Nat.floor_le (div_nonneg hs.le hstep.le))
      rcases lt_trichotomy r q with hrq | rfl | hqr
      · have hsplit : ∑ j ∈ Finset.range q, m j =
            ∑ j ∈ Finset.range r, m j + ∑ j ∈ Finset.Ico r q, m j := by
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
          exact (Finset.sum_Ico_consecutive m (Nat.zero_le r) hrq.le).symm
        have hico : ((q - r : ℕ) : ℝ) * m r ≤ ∑ j ∈ Finset.Ico r q, m j := by
          calc
            ((q - r : ℕ) : ℝ) * m r = ∑ _ ∈ Finset.Ico r q, m r := by simp [Nat.card_Ico]
            _ ≤ ∑ j ∈ Finset.Ico r q, m j :=
              Finset.sum_le_sum fun j hj ↦ hm (Finset.mem_Ico.1 hj).1
        have hcast : ((q - r : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) := by
          rw [Nat.cast_sub hrq.le]
        have hmul1 : m r * ((q : ℝ) * step - (r : ℝ) * step) ≤
            step * ∑ j ∈ Finset.Ico r q, m j := by
          rw [hcast] at hico
          nlinarith [mul_le_mul_of_nonneg_left hico hstep.le]
        have hmul2 : m r * (s - (q : ℝ) * step) ≤ m q * (s - (q : ℝ) * step) :=
          mul_le_mul_of_nonneg_right (hm hrq.le) (sub_nonneg.2 hq_le)
        rw [hsplit]
        linarith
      · exact le_rfl
      · have hsplit : ∑ j ∈ Finset.range r, m j =
            ∑ j ∈ Finset.range q, m j + (m q + ∑ j ∈ Finset.Ico (q + 1) r, m j) := by
          have h1 : ∑ j ∈ Finset.range r, m j =
              ∑ j ∈ Finset.range q, m j + ∑ j ∈ Finset.Ico q r, m j := by
            rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
            exact (Finset.sum_Ico_consecutive m (Nat.zero_le q) hqr.le).symm
          rw [h1, Finset.sum_eq_sum_Ico_succ_bot hqr]
        have hico : ∑ j ∈ Finset.Ico (q + 1) r, m j ≤ ((r - (q + 1) : ℕ) : ℝ) * m r := by
          calc
            ∑ j ∈ Finset.Ico (q + 1) r, m j ≤ ∑ _ ∈ Finset.Ico (q + 1) r, m r :=
              Finset.sum_le_sum fun j hj ↦ hm (Finset.mem_Ico.1 hj).2.le
            _ = ((r - (q + 1) : ℕ) : ℝ) * m r := by simp [Nat.card_Ico]
        have hcast : ((r - (q + 1) : ℕ) : ℝ) = (r : ℝ) - ((q : ℝ) + 1) := by
          rw [Nat.cast_sub hqr]
          push_cast
          ring
        have hmul1 : step * ∑ j ∈ Finset.Ico (q + 1) r, m j ≤
            m r * ((r : ℝ) * step - ((q : ℝ) + 1) * step) := by
          rw [hcast] at hico
          nlinarith [mul_le_mul_of_nonneg_left hico hstep.le]
        have hlt_top : s < ((q : ℝ) + 1) * step := (div_lt_iff₀ hstep).1 (Nat.lt_floor_add_one _)
        have hmul2 : m r * (s - ((q : ℝ) + 1) * step) ≤ m q * (s - ((q : ℝ) + 1) * step) :=
          mul_le_mul_of_nonpos_right (hm hqr.le) (sub_nonpos.2 hlt_top.le)
        rw [hsplit]
        linarith

/-- Global convexity of `piecewiseChar` whenever `0 < step`, `m₀ ≤ m 0`, and `Monotone m`. -/
theorem convexOn_piecewiseChar {m₀ c₀ step : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) :
    ConvexOn ℝ univ (piecewiseChar m₀ c₀ step m) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_piecewiseCharLine_eq (m₀ := m₀) (c₀ := c₀) (step := step) (m := m)
    (a • x + b • y)
  have hx := piecewiseCharLine_le_piecewiseChar (c₀ := c₀) hstep hm₀ hm k x
  have hy := piecewiseCharLine_le_piecewiseChar (c₀ := c₀) hstep hm₀ hm k y
  have haff : piecewiseCharLine m₀ c₀ step m k (a • x + b • y) =
      a • piecewiseCharLine m₀ c₀ step m k x + b • piecewiseCharLine m₀ c₀ step m k y := by
    simp only [piecewiseCharLine_def, smul_eq_mul]
    split_ifs
    · calc
        c₀ + m₀ * (a * x + b * y) = (a + b) * c₀ + m₀ * (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (c₀ + m₀ * x) + b * (c₀ + m₀ * y) := by ring
    · set C := c₀ + step * (∑ j ∈ Finset.range k.toNat, m j) - m k.toNat * ((k.toNat : ℝ) * step)
      calc
        c₀ + step * (∑ j ∈ Finset.range k.toNat, m j) +
            m k.toNat * (a * x + b * y - (k.toNat : ℝ) * step)
          = (a + b) * C + m k.toNat * (a * x + b * y) := by rw [hab, one_mul]; dsimp [C]; ring
        _ = a * (C + m k.toNat * x) + b * (C + m k.toNat * y) := by ring
        _ = a * (c₀ + step * (∑ j ∈ Finset.range k.toNat, m j) +
              m k.toNat * (x - (k.toNat : ℝ) * step)) +
            b * (c₀ + step * (∑ j ∈ Finset.range k.toNat, m j) +
              m k.toNat * (y - (k.toNat : ℝ) * step)) := by dsimp [C]; ring
  rw [hk, haff]
  simp only [smul_eq_mul] at hx hy ⊢
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Global continuity of `piecewiseChar` whenever `0 < step`, `m₀ ≤ m 0`, and `Monotone m`. -/
theorem continuous_piecewiseChar {m₀ c₀ step : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) :
    Continuous (piecewiseChar m₀ c₀ step m) :=
  continuousOn_univ.1 ((convexOn_piecewiseChar hstep hm₀ hm).continuousOn isOpen_univ)

/-- Global monotonicity of `piecewiseChar` whenever `0 < step`, `0 ≤ m₀`, `m₀ ≤ m 0`, and
`Monotone m`. -/
theorem monotone_piecewiseChar {m₀ c₀ step : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀_nn : 0 ≤ m₀) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) :
    Monotone (piecewiseChar m₀ c₀ step m) := by
  intro x y hxy
  obtain ⟨k, hk⟩ := exists_piecewiseCharLine_eq (m₀ := m₀) (c₀ := c₀) (step := step) (m := m) x
  have hline : piecewiseCharLine m₀ c₀ step m k x ≤ piecewiseCharLine m₀ c₀ step m k y := by
    rw [piecewiseCharLine_def, piecewiseCharLine_def]
    split_ifs
    · linarith [mul_le_mul_of_nonneg_left hxy hm₀_nn]
    · have hmr : 0 ≤ m k.toNat := hm₀_nn.trans (hm₀.trans (hm (Nat.zero_le _)))
      linarith [mul_le_mul_of_nonneg_left hxy hmr]
  exact (hk.trans_le hline).trans (piecewiseCharLine_le_piecewiseChar (c₀ := c₀) hstep hm₀ hm k y)

/-- Every piecewise-linear characteristic `piecewiseChar m₀ c₀ step m` with `0 < step`, `0 ≤ m₀`,
`m₀ ≤ m 0`, and `Monotone m` induces a Mulholland Young function. -/
theorem isMulhollandYoung_mulhollandOfChar_piecewiseChar {m₀ c₀ step : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀_nn : 0 ≤ m₀) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) :
    IsMulhollandYoung (mulhollandOfChar (piecewiseChar m₀ c₀ step m)) :=
  isMulhollandYoung_mulhollandOfChar (monotone_piecewiseChar hstep hm₀_nn hm₀ hm)
    (convexOn_piecewiseChar hstep hm₀ hm)

/-- When additionally `0 < m₀`, `mulhollandOfChar (piecewiseChar m₀ c₀ step m)` is a genuine
$N$-function. -/
theorem isNFunction_mulhollandOfChar_piecewiseChar {m₀ c₀ step : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀_pos : 0 < m₀) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) :
    IsNFunction (mulhollandOfChar (piecewiseChar m₀ c₀ step m)) := by
  have hY := isMulhollandYoung_mulhollandOfChar_piecewiseChar (c₀ := c₀) hstep hm₀_pos.le hm₀ hm
  refine isNFunction_iff.2 ⟨hY.even, hY.convexOn, fun _ ↦ hY.eq_zero_iff, ?_, ?_⟩
  · have heq : (fun t : ℝ ↦ mulhollandOfChar (piecewiseChar m₀ c₀ step m) t / t) =ᶠ[𝓝[>] 0]
        fun t ↦ Real.exp c₀ * t ^ m₀ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [mulhollandOfChar_of_pos _ ht.1, mul_div_cancel_left₀ _ ht.1.ne',
        piecewiseChar_of_nonpos (Real.log_nonpos ht.1.le ht.2.le), Real.exp_add,
        Real.rpow_def_of_pos ht.1, mul_comm m₀]
    rw [tendsto_congr' heq]
    have ht0 : Tendsto (fun t : ℝ ↦ Real.exp c₀ * t ^ m₀) (𝓝[>] 0) (𝓝 (Real.exp c₀ * 0)) :=
      tendsto_const_nhds.mul (by
        simpa [Real.zero_rpow hm₀_pos.ne'] using
          (Real.continuousAt_rpow_const 0 m₀ (Or.inr hm₀_pos.le)).tendsto.mono_left
            nhdsWithin_le_nhds)
    simpa [mul_zero] using ht0
  · refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop hm₀_pos).const_mul_atTop (Real.exp_pos c₀))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hlow := piecewiseCharLine_le_piecewiseChar (c₀ := c₀) hstep hm₀ hm (-1) (Real.log t)
    rw [piecewiseCharLine_neg_one] at hlow
    rw [mulhollandOfChar_of_pos _ ht_pos, mul_div_cancel_left₀ _ ht_pos.ne']
    calc
      Real.exp c₀ * t ^ m₀ = Real.exp (c₀ + m₀ * Real.log t) := by
        rw [Real.exp_add, Real.rpow_def_of_pos ht_pos, mul_comm m₀]
      _ ≤ Real.exp (piecewiseChar m₀ c₀ step m (Real.log t)) := Real.exp_le_exp.2 hlow

end PiecewiseChar

section GrowthOscillationAndAsymptote

/-- Uniform increment bound: if `∀ r, m r ≤ M`, then `χ (s + d) - χ s ≤ M * d` for all `s : ℝ`
and `d ≥ 0`. -/
theorem piecewiseChar_add_sub_le_of_bdd {m₀ c₀ step M : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) (hM : ∀ r, m r ≤ M)
    (s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    piecewiseChar m₀ c₀ step m (s + d) - piecewiseChar m₀ c₀ step m s ≤ M * d := by
  obtain ⟨k, hk⟩ := exists_piecewiseCharLine_eq (m₀ := m₀) (c₀ := c₀) (step := step) (m := m)
    (s + d)
  have hle := piecewiseCharLine_le_piecewiseChar (c₀ := c₀) hstep hm₀ hm k s
  have hdiff : piecewiseCharLine m₀ c₀ step m k (s + d) -
      piecewiseCharLine m₀ c₀ step m k s ≤ M * d := by
    rw [piecewiseCharLine_def, piecewiseCharLine_def]
    split_ifs
    · have hm₀M : m₀ ≤ M := hm₀.trans (hM 0)
      nlinarith [mul_le_mul_of_nonneg_right hm₀M hd]
    · have hmM : m k.toNat ≤ M := hM k.toNat
      nlinarith [mul_le_mul_of_nonneg_right hmM hd]
  linarith

/-- Asymptotic `Δ₂` for `mulhollandOfChar (piecewiseChar m₀ c₀ step m)` whenever the slopes `m`
are bounded above. -/
theorem asymptoticDelta2_mulhollandOfChar_piecewiseChar {m₀ c₀ step M : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) (hM : ∀ r, m r ≤ M) :
    AsymptoticDelta2 (mulhollandOfChar (piecewiseChar m₀ c₀ step m)) := by
  refine ⟨2 ^ (M + 1), Real.rpow_pos_of_pos zero_lt_two _, 0, le_rfl, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have h2x : 0 < 2 * x := mul_pos zero_lt_two hx_pos
    rw [mulhollandOfChar_of_pos _ h2x, mulhollandOfChar_of_pos _ hx_pos,
      Real.log_mul two_ne_zero hx_pos.ne', add_comm (Real.log 2)]
    have hdiff := piecewiseChar_add_sub_le_of_bdd (c₀ := c₀) hstep hm₀ hm hM (Real.log x)
      (Real.log_nonneg one_le_two)
    have hexp : Real.exp (piecewiseChar m₀ c₀ step m (Real.log x + Real.log 2)) ≤
        2 ^ M * Real.exp (piecewiseChar m₀ c₀ step m (Real.log x)) := by
      have h1 : Real.exp (piecewiseChar m₀ c₀ step m (Real.log x + Real.log 2) -
          piecewiseChar m₀ c₀ step m (Real.log x)) ≤ Real.exp (M * Real.log 2) :=
        Real.exp_le_exp.2 hdiff
      rw [Real.exp_sub] at h1
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) M]
      exact (div_le_iff₀ (Real.exp_pos _)).1 h1
    have hpow : (2 : ℝ) ^ (M + 1) = 2 * 2 ^ M := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_left hexp (mul_pos zero_lt_two hx_pos).le]

/-- Global `Δ₂` for `toYoungFunction (mulhollandOfChar (piecewiseChar m₀ c₀ step m))` whenever the
slopes `m` are bounded above. -/
theorem satisfiesDelta2_mulhollandOfChar_piecewiseChar {m₀ c₀ step M : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀ : m₀ ≤ m 0) (hm : Monotone m) (hM : ∀ r, m r ≤ M) :
    SatisfiesDelta2 (toYoungFunction (mulhollandOfChar (piecewiseChar m₀ c₀ step m))) := by
  have hglobal : ∀ x ≥ 0,
      mulhollandOfChar (piecewiseChar m₀ c₀ step m) (2 * x) ≤
        2 ^ (M + 1) * mulhollandOfChar (piecewiseChar m₀ c₀ step m) x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · rw [mulhollandOfChar_of_pos _ (mul_pos zero_lt_two hx_pos),
        mulhollandOfChar_of_pos _ hx_pos, Real.log_mul two_ne_zero hx_pos.ne',
        add_comm (Real.log 2)]
      have hdiff := piecewiseChar_add_sub_le_of_bdd (c₀ := c₀) hstep hm₀ hm hM (Real.log x)
        (Real.log_nonneg one_le_two)
      have hexp : Real.exp (piecewiseChar m₀ c₀ step m (Real.log x + Real.log 2)) ≤
          2 ^ M * Real.exp (piecewiseChar m₀ c₀ step m (Real.log x)) := by
        rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) M]
        exact (div_le_iff₀ (Real.exp_pos _)).1
          (by rw [← Real.exp_sub]; exact Real.exp_le_exp.2 hdiff)
      rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm (2 ^ M)]
      nlinarith [mul_le_mul_of_nonneg_left hexp (mul_pos zero_lt_two hx_pos).le]
  let Knn : ℝ≥0 := ⟨2 ^ (M + 1), (Real.rpow_pos_of_pos zero_lt_two _).le⟩
  rw [satisfiesDelta2_iff]
  refine ⟨Knn, fun t ↦ ?_⟩
  simp only [toYoungFunction_apply, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [← ENNReal.ofReal_coe_nnreal (p := Knn), ← ENNReal.ofReal_mul Knn.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (hglobal t t.coe_nonneg)

/-- Non-constant increments of `piecewiseChar`: when `0 < step`, `m₀ ≤ m 0`, `m` is strictly
increasing, and `m r → M` as `r → ∞`, every step size `d > 0` admits two points with distinct
characteristic increments `χ (s₁ + d) - χ s₁ ≠ χ (s₂ + d) - χ s₂`. -/
theorem exists_diff_ne_of_strictMono_piecewiseChar {m₀ c₀ step M : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm₀ : m₀ ≤ m 0) (hm : StrictMono m) (hlim : Tendsto m atTop (𝓝 M))
    {d : ℝ} (hd : 0 < d) :
    ∃ s₁ s₂ : ℝ,
      piecewiseChar m₀ c₀ step m (s₁ + d) - piecewiseChar m₀ c₀ step m s₁ ≠
        piecewiseChar m₀ c₀ step m (s₂ + d) - piecewiseChar m₀ c₀ step m s₂ := by
  have hm_lt : ∀ j : ℕ, m j < M := fun j ↦
    (hm (lt_add_one j)).trans_le (hm.monotone.ge_of_tendsto hlim (j + 1))
  have hd_lt : piecewiseChar m₀ c₀ step m d - piecewiseChar m₀ c₀ step m 0 < M * d := by
    rw [piecewiseChar_zero, piecewiseChar_def,
      ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hd)]
    dsimp only
    set q := Nat.floor (d / step)
    have hq_le : (q : ℝ) * step ≤ d :=
      (le_div_iff₀ hstep).1 (Nat.floor_le (div_nonneg hd.le hstep.le))
    rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hq_pos
    · rw [← hq0]
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, add_zero, Nat.cast_zero,
        sub_zero, add_sub_cancel_left]
      exact mul_lt_mul_of_pos_right (hm_lt 0) hd
    · have hsum_lt : ∑ j ∈ Finset.range q, m j < (q : ℝ) * M := by
        calc
          ∑ j ∈ Finset.range q, m j < ∑ _ ∈ Finset.range q, M :=
            Finset.sum_lt_sum (fun j _ ↦ (hm_lt j).le)
              ⟨0, Finset.mem_range.2 hq_pos, hm_lt 0⟩
          _ = (q : ℝ) * M := by simp
      have hmul1 : step * ∑ j ∈ Finset.range q, m j < M * ((q : ℝ) * step) := by
        have h := mul_lt_mul_of_pos_left hsum_lt hstep
        linarith
      have hmul2 : m q * (d - (q : ℝ) * step) ≤ M * (d - (q : ℝ) * step) :=
        mul_le_mul_of_nonneg_right (hm_lt q).le (sub_nonneg.2 hq_le)
      linarith
  have hdiv_lt : (piecewiseChar m₀ c₀ step m d - piecewiseChar m₀ c₀ step m 0) / d < M :=
    (div_lt_iff₀ hd).2 hd_lt
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hlim).1 _ hdiv_lt).exists
  have hR_lt : piecewiseChar m₀ c₀ step m d - piecewiseChar m₀ c₀ step m 0 < m R * d :=
    (div_lt_iff₀ hd).1 hR
  refine ⟨0, (R : ℝ) * step, fun hEq ↦ ?_⟩
  have hline : piecewiseCharLine m₀ c₀ step m (R : ℤ) ((R : ℝ) * step + d) ≤
      piecewiseChar m₀ c₀ step m ((R : ℝ) * step + d) :=
    piecewiseCharLine_le_piecewiseChar hstep hm₀ hm.monotone (R : ℤ) ((R : ℝ) * step + d)
  rw [piecewiseCharLine_natCast] at hline
  have hnode := piecewiseChar_nat_mul_step (m₀ := m₀) (c₀ := c₀) (m := m) hstep R
  rw [zero_add] at hEq
  linarith

/-- **Non-homogeneity bridge**: for any monotone globally convex characteristic `χ : ℝ → ℝ`, if
every positive step `d > 0` admits two points with distinct increments `χ (s₁ + d) - χ s₁ ≠
χ (s₂ + d) - χ s₂`, then `Φ := mulhollandOfChar χ` violates multiplicative homogeneity
`Φ (α * nFunctionInv Φ (2 * Φ c)) = 2 * Φ (α * c)` at some `α > 0` for every `c > 0`. -/
theorem exists_ne_mul_nFunctionInv_two_of_nonconst_char_diff {χ : ℝ → ℝ}
    (hmono : Monotone χ) (hconv : ConvexOn ℝ univ χ)
    (hdiff : ∀ d > 0, ∃ s₁ s₂ : ℝ, χ (s₁ + d) - χ s₁ ≠ χ (s₂ + d) - χ s₂)
    {c : ℝ} (hc : 0 < c) :
    ∃ α > 0, mulhollandOfChar χ (α * nFunctionInv (mulhollandOfChar χ) (2 * mulhollandOfChar χ c)) ≠
      2 * mulhollandOfChar χ (α * c) := by
  set Φ := mulhollandOfChar χ
  have hΦ : IsMulhollandYoung Φ := isMulhollandYoung_mulhollandOfChar hmono hconv
  set b := nFunctionInv Φ (2 * Φ c)
  have hb_nn : 0 ≤ b := hΦ.nFunctionInv_nonneg _
  have hΦc_pos : 0 < Φ c := hΦ.pos_of_ne_zero hc.ne'
  have hΦb : Φ b = 2 * Φ c := hΦ.apply_nFunctionInv (by linarith)
  have hcb : c < b := by
    by_contra hle
    push Not at hle
    have := hΦ.strictMonoOn_Ici.monotoneOn hb_nn hc.le hle
    linarith
  set d := Real.log (b / c)
  have hd : 0 < d := Real.log_pos ((one_lt_div hc).2 hcb)
  obtain ⟨s₁, s₂, hne⟩ := hdiff d hd
  let α₁ := Real.exp s₁ / c
  let α₂ := Real.exp s₂ / c
  have hα₁ : 0 < α₁ := div_pos (Real.exp_pos s₁) hc
  have hα₂ : 0 < α₂ := div_pos (Real.exp_pos s₂) hc
  have hratio : ∀ (α s : ℝ), 0 < α → Real.log (α * c) = s →
      Φ (α * b) = 2 * Φ (α * c) → (b / c) * Real.exp (χ (s + d) - χ s) = 2 := by
    intro α s hα hs hEq
    have hαc : 0 < α * c := mul_pos hα hc
    have hb_pos : 0 < b := hc.trans hcb
    have hαb : 0 < α * b := mul_pos hα hb_pos
    have hlog_b : Real.log (α * b) = s + d := by
      have : α * b = (α * c) * (b / c) := by field_simp [hc.ne']
      rw [this, Real.log_mul hαc.ne' (div_pos hb_pos hc).ne', hs]
    dsimp only [Φ] at hEq
    rw [mulhollandOfChar_of_pos _ hαb, mulhollandOfChar_of_pos _ hαc, hs, hlog_b] at hEq
    have hexp_pos : 0 < Real.exp (χ s) := Real.exp_pos _
    have hdiv_eq : (α * b) * Real.exp (χ (s + d)) / ((α * c) * Real.exp (χ s)) = 2 := by
      rw [hEq, mul_div_cancel_right₀ _ (mul_pos hαc hexp_pos).ne']
    have hsim : (α * b) * Real.exp (χ (s + d)) / ((α * c) * Real.exp (χ s)) =
        (b / c) * Real.exp (χ (s + d) - χ s) := by
      rw [Real.exp_sub]
      field_simp [hα.ne', hc.ne', hexp_pos.ne']
    rwa [hsim] at hdiv_eq
  by_contra hnone
  push Not at hnone
  have h1 := hratio α₁ s₁ hα₁ (by simp [α₁, div_mul_cancel₀ _ hc.ne']) (hnone α₁ hα₁)
  have h2 := hratio α₂ s₂ hα₂ (by simp [α₂, div_mul_cancel₀ _ hc.ne']) (hnone α₂ hα₂)
  have hbc : b / c ≠ 0 := (div_pos (hc.trans hcb) hc).ne'
  have hexp_eq : Real.exp (χ (s₁ + d) - χ s₁) = Real.exp (χ (s₂ + d) - χ s₂) :=
    mul_left_cancel₀ hbc (h1.trans h2.symm)
  exact hne (Real.exp_injective hexp_eq)

/-- Asymptote sandwich on `[0, ∞)`: if `∀ r, m r ≤ M` and all partial sums of the slope deficit
`∑ j ∈ Finset.range r, (M - m j)` are uniformly bounded by `B`, then for every `s ≥ 0`,
`M * s + (c₀ - step * B) ≤ piecewiseChar m₀ c₀ step m s ≤ M * s + c₀`. -/
theorem piecewiseChar_between_asymptote {m₀ c₀ step M B : ℝ} {m : ℕ → ℝ}
    (hstep : 0 < step) (hm : ∀ r, m r ≤ M) (hB : ∀ r, ∑ j ∈ Finset.range r, (M - m j) ≤ B)
    {s : ℝ} (hs : 0 ≤ s) :
    M * s + (c₀ - step * B) ≤ piecewiseChar m₀ c₀ step m s ∧
      piecewiseChar m₀ c₀ step m s ≤ M * s + c₀ := by
  have hB0 : 0 ≤ B := by simpa using hB 0
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [mul_zero, zero_add, piecewiseChar_zero]
    exact ⟨by nlinarith [mul_nonneg hstep.le hB0], le_rfl⟩
  · rw [piecewiseChar_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hs_pos)]
    dsimp only
    set q := Nat.floor (s / step)
    have hq_le : (q : ℝ) * step ≤ s :=
      (le_div_iff₀ hstep).1 (Nat.floor_le (div_nonneg hs_pos.le hstep.le))
    have hlt_top : s < ((q : ℝ) + 1) * step := (div_lt_iff₀ hstep).1 (Nat.lt_floor_add_one _)
    have hdiff : M * s + c₀ -
        (c₀ + step * (∑ j ∈ Finset.range q, m j) + m q * (s - (q : ℝ) * step)) =
        step * (∑ j ∈ Finset.range q, (M - m j)) + (M - m q) * (s - (q : ℝ) * step) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hterm1 : 0 ≤ step * ∑ j ∈ Finset.range q, (M - m j) :=
      mul_nonneg hstep.le (Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hm j))
    have hterm2 : 0 ≤ (M - m q) * (s - (q : ℝ) * step) :=
      mul_nonneg (sub_nonneg.2 (hm q)) (sub_nonneg.2 hq_le)
    have hupper : step * (∑ j ∈ Finset.range q, (M - m j)) + (M - m q) * (s - (q : ℝ) * step) ≤
        step * B := by
      have h1 : (M - m q) * (s - (q : ℝ) * step) ≤ step * (M - m q) := by
        have hstep_ge : s - (q : ℝ) * step ≤ step := by linarith
        linarith [mul_le_mul_of_nonneg_left hstep_ge (sub_nonneg.2 (hm q))]
      have h2 : step * (∑ j ∈ Finset.range q, (M - m j)) + step * (M - m q) =
          step * ∑ j ∈ Finset.range (q + 1), (M - m j) := by
        rw [Finset.sum_range_succ]
        ring
      have h3 : step * ∑ j ∈ Finset.range (q + 1), (M - m j) ≤ step * B :=
        mul_le_mul_of_nonneg_left (hB (q + 1)) hstep.le
      linarith
    exact ⟨by linarith, by linarith⟩

end GrowthOscillationAndAsymptote

section ComplementaryDelta2

private noncomputable def rpowConjConst (p c : ℝ) : ℝ :=
  ((p - 1) / p) / (p * c) ^ (1 / (p - 1))

private lemma rpowConjConst_pos {p c : ℝ} (hp : 1 < p) (hc : 0 < c) : 0 < rpowConjConst p c :=
  div_pos (div_pos (sub_pos.2 hp) (zero_lt_one.trans hp))
    (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hp) hc) _)

private lemma mul_sub_mul_rpow_le {p c t s : ℝ} (hp : 1 < p) (hc : 0 < c) (ht : 0 ≤ t)
    (hs : 0 ≤ s) :
    t * s - c * t ^ p ≤ rpowConjConst p c * s ^ (p / (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.2 hp
  let k := (p * c) ^ (1 / p)
  have hk : 0 < k := Real.rpow_pos_of_pos (mul_pos hp_pos hc) _
  have hw₁ : 0 ≤ 1 / p := div_nonneg zero_le_one hp_pos.le
  have hw₂ : 0 ≤ (p - 1) / p := div_nonneg hp_sub.le hp_pos.le
  have hw : 1 / p + (p - 1) / p = 1 := by field_simp [hp_pos.ne']; ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
    (Real.rpow_nonneg (mul_nonneg hk.le ht) p)
    (Real.rpow_nonneg (div_nonneg hs hk.le) (p / (p - 1))) hw
  have hx : ((k * t) ^ p) ^ (1 / p) = k * t := by
    rw [← Real.rpow_mul (mul_nonneg hk.le ht), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hy : ((s / k) ^ (p / (p - 1))) ^ ((p - 1) / p) = s / k := by
    have hexp : (p / (p - 1)) * ((p - 1) / p) = 1 := by
      field_simp [hp_pos.ne', hp_sub.ne']
    rw [← Real.rpow_mul (div_nonneg hs hk.le), hexp, Real.rpow_one]
  have hkt : (k * t) ^ p = p * c * t ^ p := by
    rw [Real.mul_rpow hk.le ht, ← Real.rpow_mul (mul_pos hp_pos hc).le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hsk : (s / k) ^ (p / (p - 1)) = s ^ (p / (p - 1)) / (p * c) ^ (1 / (p - 1)) := by
    have hexp : (1 / p) * (p / (p - 1)) = 1 / (p - 1) := by
      field_simp [hp_pos.ne', hp_sub.ne']
    rw [Real.div_rpow hs hk.le, ← Real.rpow_mul (mul_pos hp_pos hc).le, hexp]
  have hmul : k * t * (s / k) = t * s := by field_simp [hk.ne']
  rw [hx, hy, hkt, hsk, hmul] at ham
  have h1 : 1 / p * (p * c * t ^ p) = c * t ^ p := by field_simp [hp_pos.ne']
  have h2 : (p - 1) / p * (s ^ (p / (p - 1)) / (p * c) ^ (1 / (p - 1))) =
      rpowConjConst p c * s ^ (p / (p - 1)) := by
    dsimp [rpowConjConst]; ring
  linarith

private lemma mul_sub_mul_rpow_eq {p c s : ℝ} (hp : 1 < p) (hc : 0 < c) (hs : 0 ≤ s) :
    let t := (s / (p * c)) ^ (1 / (p - 1))
    t * s - c * t ^ p = rpowConjConst p c * s ^ (p / (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.2 hp
  have hpc : 0 < p * c := mul_pos hp_pos hc
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · dsimp only
    rw [zero_div, Real.zero_rpow (one_div_pos.2 hp_sub).ne', zero_mul,
      Real.zero_rpow hp_pos.ne', mul_zero, sub_zero,
      Real.zero_rpow (div_pos hp_pos hp_sub).ne', mul_zero]
  · dsimp only
    have htp : ((s / (p * c)) ^ (1 / (p - 1))) ^ p = (s / (p * c)) ^ (p / (p - 1)) := by
      have hexp : (1 / (p - 1)) * p = p / (p - 1) := by ring
      rw [← Real.rpow_mul (div_pos hs_pos hpc).le, hexp]
    have hts : (s / (p * c)) ^ (1 / (p - 1)) * s =
        (p * c) * (s / (p * c)) ^ (p / (p - 1)) := by
      have hadd : (1 : ℝ) / (p - 1) + 1 = p / (p - 1) := by field_simp [hp_sub.ne']; ring
      have hr : (s / (p * c)) ^ (1 / (p - 1)) * (s / (p * c)) =
          (s / (p * c)) ^ (p / (p - 1)) := by
        rw [← Real.rpow_add_one (div_pos hs_pos hpc).ne', hadd]
      calc
        (s / (p * c)) ^ (1 / (p - 1)) * s =
            (p * c) * ((s / (p * c)) ^ (1 / (p - 1)) * (s / (p * c))) := by
          field_simp [hpc.ne']
        _ = (p * c) * (s / (p * c)) ^ (p / (p - 1)) := by rw [hr]
    have hpow_pc : (p * c) ^ (p / (p - 1)) = (p * c) * (p * c) ^ (1 / (p - 1)) := by
      have hadd : 1 + 1 / (p - 1) = p / (p - 1) := by field_simp [hp_sub.ne']; ring
      rw [← hadd, Real.rpow_add hpc, Real.rpow_one]
    rw [htp, hts, Real.div_rpow hs_pos.le hpc.le, hpow_pc]
    dsimp [rpowConjConst]
    field_simp [hp_pos.ne', hc.ne', (Real.rpow_pos_of_pos hpc (1 / (p - 1))).ne']

private lemma nComplement_atTop_bounds {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {p c₁ c₂ T₀ : ℝ}
    (hp : 1 < p) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hT₀ : 1 ≤ T₀)
    (hpow : ∀ t ≥ T₀, c₁ * t ^ p ≤ Φ t ∧ Φ t ≤ c₂ * t ^ p) :
    ∃ s₀ > 0, ∀ s ≥ s₀,
      rpowConjConst p c₂ * s ^ (p / (p - 1)) ≤ nComplement Φ s ∧
        nComplement Φ s ≤ rpowConjConst p c₁ * s ^ (p / (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.2 hp
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀
  set C_up := rpowConjConst p c₁
  set s_up := (T₀ / C_up) ^ (p - 1)
  set s_lo := p * c₂ * T₀ ^ (p - 1)
  have hC_up : 0 < C_up := rpowConjConst_pos hp hc₁
  have hs_up : 0 < s_up := Real.rpow_pos_of_pos (div_pos hT₀_pos hC_up) _
  have hs_lo : 0 < s_lo := mul_pos (mul_pos hp_pos hc₂) (Real.rpow_pos_of_pos hT₀_pos _)
  refine ⟨max s_up s_lo, lt_max_of_lt_left hs_up, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := (lt_max_of_lt_left hs_up).trans_le hs
  have hs_ge_up : s_up ≤ s := (le_max_left _ _).trans hs
  have hs_ge_lo : s_lo ≤ s := (le_max_right _ _).trans hs
  refine ⟨?_, ?_⟩
  · set t := (s / (p * c₂)) ^ (1 / (p - 1))
    have ht_ge : T₀ ≤ t := by
      have hdiv : T₀ ^ (p - 1) ≤ s / (p * c₂) := (le_div_iff₀ (mul_pos hp_pos hc₂)).2 (by linarith)
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hT₀_pos.le _) hdiv (one_div_pos.2 hp_sub).le
      rwa [← Real.rpow_mul hT₀_pos.le, mul_one_div_cancel hp_sub.ne', Real.rpow_one] at hr
    have ht_nn : 0 ≤ t := hT₀_pos.le.trans ht_ge
    have hsub := hΦ.sub_le_nComplement ht_nn s
    rw [abs_of_pos hs_pos] at hsub
    have hΦt := (hpow t ht_ge).2
    have heq := mul_sub_mul_rpow_eq hp hc₂ hs_pos.le
    dsimp only at heq
    linarith
  · rw [nComplement_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [abs_of_pos hs_pos]
    rcases lt_or_ge t T₀ with htT | htT
    · have h1 : T₀ / C_up ≤ s ^ (1 / (p - 1)) := by
        have hr := Real.rpow_le_rpow hs_up.le hs_ge_up (one_div_pos.2 hp_sub).le
        rwa [← Real.rpow_mul (div_pos hT₀_pos hC_up).le, mul_one_div_cancel hp_sub.ne',
          Real.rpow_one] at hr
      have hmul : T₀ ≤ C_up * s ^ (1 / (p - 1)) := (div_le_iff₀' hC_up).1 h1
      have hT_le : T₀ * s ≤ C_up * s ^ (p / (p - 1)) := by
        have hadd : (1 : ℝ) / (p - 1) + 1 = p / (p - 1) := by field_simp [hp_sub.ne']; ring
        calc
          T₀ * s ≤ (C_up * s ^ (1 / (p - 1))) * s := mul_le_mul_of_nonneg_right hmul hs_pos.le
          _ = C_up * (s ^ (1 / (p - 1)) * s) := by ring
          _ = C_up * s ^ (p / (p - 1)) := by rw [← Real.rpow_add_one hs_pos.ne', hadd]
      have ht_le : t * s ≤ T₀ * s := mul_le_mul_of_nonneg_right htT.le hs_pos.le
      linarith [hΦ.nonneg t]
    · exact (sub_le_sub_left (hpow t htT).1 _).trans (mul_sub_mul_rpow_le hp hc₁ ht hs_pos.le)

/-- **Asymptotic `Δ₂` for `nComplement Φ` from asymptotic two-sided power bounds**: if `Φ` is an
$N$-function sandwiched by `c₁ * t ^ p ≤ Φ t ≤ c₂ * t ^ p` for `t ≥ T₀` (`1 < p`, `0 < c₁ ≤ c₂`,
`1 ≤ T₀`), then `nComplement Φ` satisfies `AsymptoticDelta2`. -/
theorem asymptoticDelta2_nComplement_of_rpow_bounds {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {p c₁ c₂ T₀ : ℝ} (hp : 1 < p) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hT₀ : 1 ≤ T₀)
    (hpow : ∀ t ≥ T₀, c₁ * t ^ p ≤ Φ t ∧ Φ t ≤ c₂ * t ^ p) :
    AsymptoticDelta2 (nComplement Φ) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨s₀, hs₀, hb⟩ := nComplement_atTop_bounds hΦ hp hc₁ hc₁₂ hT₀ hpow
  set q := p / (p - 1)
  set C_lo := rpowConjConst p c₂
  set C_up := rpowConjConst p c₁
  have hC_lo : 0 < C_lo := rpowConjConst_pos hp hc₂
  have hC_up : 0 < C_up := rpowConjConst_pos hp hc₁
  refine ⟨C_up * 2 ^ q / C_lo, div_pos (mul_pos hC_up (Real.rpow_pos_of_pos zero_lt_two q)) hC_lo,
    s₀, hs₀.le, fun s hs ↦ ?_⟩
  have h2s : s₀ ≤ 2 * s := by linarith
  have hs_nn : 0 ≤ s := hs₀.le.trans hs
  have hup := (hb (2 * s) h2s).2
  have hlo := (hb s hs).1
  rw [Real.mul_rpow zero_le_two hs_nn] at hup
  have h1 : nComplement Φ (2 * s) ≤ (C_up * 2 ^ q) * s ^ q := by linarith
  have h2 : (C_up * 2 ^ q) * s ^ q = (C_up * 2 ^ q / C_lo) * (C_lo * s ^ q) := by
    field_simp [hC_lo.ne']
  have h3 : (C_up * 2 ^ q / C_lo) * (C_lo * s ^ q) ≤ (C_up * 2 ^ q / C_lo) * nComplement Φ s :=
    mul_le_mul_of_nonneg_left hlo
      (div_pos (mul_pos hC_up (Real.rpow_pos_of_pos zero_lt_two q)) hC_lo).le
  linarith

private lemma nComplement_nhds_zero_delta2 {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {r d₁ d₂ : ℝ}
    (hr : 1 < r) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂)
    (hsmall : ∀ t ∈ Icc 0 1, d₁ * t ^ r ≤ Φ t ∧ Φ t ≤ d₂ * t ^ r) :
    ∃ s₁ > 0, ∃ M > 0, ∀ s ∈ Icc 0 s₁, nComplement Φ (2 * s) ≤ M * nComplement Φ s := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr_sub : 0 < r - 1 := sub_pos.2 hr
  have hd₂ : 0 < d₂ := hd₁.trans_le hd₁₂
  set q := r / (r - 1)
  set D_lo := rpowConjConst r d₂
  set D_up := rpowConjConst r d₁
  have hD_lo : 0 < D_lo := rpowConjConst_pos hr hd₂
  have hD_up : 0 < D_up := rpowConjConst_pos hr hd₁
  set s₁ := min (r * d₂) (d₁ / 2)
  have hs₁ : 0 < s₁ := lt_min (mul_pos hr_pos hd₂) (half_pos hd₁)
  refine ⟨s₁, hs₁, D_up * 2 ^ q / D_lo,
    div_pos (mul_pos hD_up (Real.rpow_pos_of_pos zero_lt_two q)) hD_lo, fun s hs ↦ ?_⟩
  have hlo : D_lo * s ^ q ≤ nComplement Φ s := by
    set t := (s / (r * d₂)) ^ (1 / (r - 1))
    have ht_nn : 0 ≤ t := Real.rpow_nonneg (div_nonneg hs.1 (mul_pos hr_pos hd₂).le) _
    have ht_le_one : t ≤ 1 := by
      have hdiv : s / (r * d₂) ≤ 1 := (div_le_one (mul_pos hr_pos hd₂)).2
        (hs.2.trans (min_le_left _ _))
      exact Real.rpow_le_one (div_nonneg hs.1 (mul_pos hr_pos hd₂).le) hdiv
        (one_div_pos.2 hr_sub).le
    have hΦt := (hsmall t ⟨ht_nn, ht_le_one⟩).2
    have hsub := hΦ.sub_le_nComplement ht_nn s
    rw [abs_of_nonneg hs.1] at hsub
    have heq := mul_sub_mul_rpow_eq hr hd₂ hs.1
    dsimp only at heq
    linarith
  have hup : nComplement Φ (2 * s) ≤ D_up * (2 * s) ^ q := by
    have h2s_nn : 0 ≤ 2 * s := mul_nonneg zero_le_two hs.1
    have h2s_le : 2 * s ≤ d₁ := by linarith [hs.2.trans (min_le_right (r * d₂) (d₁ / 2))]
    have hΦ1 : d₁ ≤ Φ 1 := by simpa using (hsmall 1 ⟨zero_le_one, le_rfl⟩).1
    rw [nComplement_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [abs_of_nonneg h2s_nn]
    rcases le_or_gt t 1 with ht1 | ht1
    · exact (sub_le_sub_left (hsmall t ⟨ht, ht1⟩).1 _).trans (mul_sub_mul_rpow_le hr hd₁ ht h2s_nn)
    · have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hsec := hΦ.le_div_mul_of_le zero_le_one ht1.le ht_pos
      have hΦt : t * d₁ ≤ Φ t := by
        have h1 : Φ 1 * t ≤ Φ t := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ht_pos] at hsec
          linarith
        linarith [mul_le_mul_of_nonneg_right hΦ1 ht_pos.le]
      have hnonpos : t * (2 * s) - Φ t ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left h2s_le ht_pos.le]
      exact hnonpos.trans (mul_nonneg hD_up.le (Real.rpow_nonneg h2s_nn q))
  rw [Real.mul_rpow zero_le_two hs.1] at hup
  have h2 : (D_up * 2 ^ q) * s ^ q = (D_up * 2 ^ q / D_lo) * (D_lo * s ^ q) := by
    field_simp [hD_lo.ne']
  have h3 : (D_up * 2 ^ q / D_lo) * (D_lo * s ^ q) ≤ (D_up * 2 ^ q / D_lo) * nComplement Φ s :=
    mul_le_mul_of_nonneg_left hlo
      (div_pos (mul_pos hD_up (Real.rpow_pos_of_pos zero_lt_two q)) hD_lo).le
  linarith

/-- **Global `Δ₂` for `nComplement Φ` from two-sided power bounds at `0` and `+∞`**: if `Φ` is an
$N$-function sandwiched by `c₁ * t ^ p ≤ Φ t ≤ c₂ * t ^ p` for `t ≥ T₀` (`1 < p`, `0 < c₁ ≤ c₂`,
`1 ≤ T₀`) and by `d₁ * t ^ r ≤ Φ t ≤ d₂ * t ^ r` on `[0, 1]` (`1 < r`, `0 < d₁ ≤ d₂`), then
`toYoungFunction (nComplement Φ)` satisfies global `SatisfiesDelta2`. -/
theorem satisfiesDelta2_nComplement_of_rpow_bounds {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {p c₁ c₂ T₀ r d₁ d₂ : ℝ} (hp : 1 < p) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hT₀ : 1 ≤ T₀)
    (hpow : ∀ t ≥ T₀, c₁ * t ^ p ≤ Φ t ∧ Φ t ≤ c₂ * t ^ p)
    (hr : 1 < r) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂)
    (hsmall : ∀ t ∈ Icc 0 1, d₁ * t ^ r ≤ Φ t ∧ Φ t ≤ d₂ * t ^ r) :
    SatisfiesDelta2 (toYoungFunction (nComplement Φ)) := by
  have hΨ : IsNFunction (nComplement Φ) := hΦ.nComplement
  rw [satisfiesDelta2_toYoungFunction_iff hΨ]
  obtain ⟨M₁, hM₁, s₀, hs₀, hbig⟩ :=
    asymptoticDelta2_nComplement_of_rpow_bounds hΦ hp hc₁ hc₁₂ hT₀ hpow
  obtain ⟨s₁, hs₁, M₂, hM₂, hnear⟩ :=
    nComplement_nhds_zero_delta2 hΦ hr hd₁ hd₁₂ hsmall
  set s₂ := max s₀ s₁
  have hs₁₂ : s₁ ≤ s₂ := le_max_right _ _
  have hΨs₁ : 0 < nComplement Φ s₁ := hΨ.pos_of_ne_zero hs₁.ne'
  set M₃ := nComplement Φ (2 * s₂) / nComplement Φ s₁
  have hM₃ : 0 < M₃ :=
    div_pos (hΨ.pos_of_ne_zero (mul_pos zero_lt_two (hs₁.trans_le hs₁₂)).ne') hΨs₁
  set K := max M₁ (max M₂ M₃)
  have hK : 0 < K := lt_max_of_lt_left hM₁
  refine ⟨K, hK, fun t ↦ ?_⟩
  rw [← hΨ.abs (2 * t), abs_mul, abs_of_pos zero_lt_two, ← hΨ.abs t]
  set u := |t|
  have hu_nn : 0 ≤ u := abs_nonneg t
  rcases le_or_gt u s₁ with hu1 | hu1
  · exact (hnear u ⟨hu_nn, hu1⟩).trans (mul_le_mul_of_nonneg_right
      ((le_max_left M₂ M₃).trans (le_max_right M₁ _)) (hΨ.nonneg u))
  · rcases le_or_gt u s₂ with hu2 | hu2
    · have h2le : nComplement Φ (2 * u) ≤ nComplement Φ (2 * s₂) :=
        hΨ.strictMonoOn_Ici.monotoneOn (mul_nonneg zero_le_two hu_nn)
          (mul_nonneg zero_le_two (hs₁.le.trans hs₁₂)) (mul_le_mul_of_nonneg_left hu2 zero_le_two)
      have h1le : nComplement Φ s₁ ≤ nComplement Φ u :=
        hΨ.strictMonoOn_Ici.monotoneOn hs₁.le hu_nn hu1.le
      have hmid : nComplement Φ (2 * u) ≤ M₃ * nComplement Φ u := by
        calc
          nComplement Φ (2 * u) ≤ nComplement Φ (2 * s₂) := h2le
          _ = M₃ * nComplement Φ s₁ := by dsimp [M₃]; rw [div_mul_cancel₀ _ hΨs₁.ne']
          _ ≤ M₃ * nComplement Φ u := mul_le_mul_of_nonneg_left h1le hM₃.le
      exact hmid.trans (mul_le_mul_of_nonneg_right
        ((le_max_right M₂ M₃).trans (le_max_right M₁ _)) (hΨ.nonneg u))
    · exact (hbig u ((le_max_left s₀ s₁).trans hu2.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hΨ.nonneg u))

end ComplementaryDelta2

section Witnesses

/-- Concrete dyadic piecewise-linear characteristic: `m₀ = 1`, `c₀ = 0`, `step = Real.log 2`, and
slopes `m r = 2 - (2 : ℝ)⁻¹ ^ r` converging strictly monotonically to `2`. -/
noncomputable def dyadicPiecewiseChar : ℝ → ℝ :=
  piecewiseChar 1 0 (Real.log 2) (fun r ↦ 2 - (2 : ℝ)⁻¹ ^ r)

/-- Definitional unfolding of `MeasureTheory.dyadicPiecewiseChar`. -/
theorem dyadicPiecewiseChar_def :
    dyadicPiecewiseChar = piecewiseChar 1 0 (Real.log 2) (fun r ↦ 2 - (2 : ℝ)⁻¹ ^ r) :=
  rfl

private lemma strictMono_dyadicSlopes : StrictMono (fun r : ℕ ↦ 2 - (2 : ℝ)⁻¹ ^ r) := by
  intro a b hab
  dsimp only
  have hpow : (2 : ℝ)⁻¹ ^ b < (2 : ℝ)⁻¹ ^ a :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
  linarith

private lemma tendsto_dyadicSlopes :
    Tendsto (fun r : ℕ ↦ 2 - (2 : ℝ)⁻¹ ^ r) atTop (𝓝 (2 : ℝ)) := by
  have h0 : Tendsto (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub h0

/-- Positive witness: `mulhollandOfChar dyadicPiecewiseChar` is a Mulholland Young function. -/
theorem isMulhollandYoung_dyadicPiecewiseChar :
    IsMulhollandYoung (mulhollandOfChar dyadicPiecewiseChar) :=
  isMulhollandYoung_mulhollandOfChar_piecewiseChar (Real.log_pos one_lt_two) zero_le_one
    (by norm_num) strictMono_dyadicSlopes.monotone

/-- Positive witness: `mulhollandOfChar dyadicPiecewiseChar` is a genuine $N$-function. -/
theorem isNFunction_dyadicPiecewiseChar :
    IsNFunction (mulhollandOfChar dyadicPiecewiseChar) :=
  isNFunction_mulhollandOfChar_piecewiseChar (Real.log_pos one_lt_two) zero_lt_one
    (by norm_num) strictMono_dyadicSlopes.monotone

/-- Positive `Δ₂` witness: `toYoungFunction (mulhollandOfChar dyadicPiecewiseChar)` satisfies
global `SatisfiesDelta2`. -/
theorem satisfiesDelta2_dyadicPiecewiseChar :
    SatisfiesDelta2 (toYoungFunction (mulhollandOfChar dyadicPiecewiseChar)) :=
  satisfiesDelta2_mulhollandOfChar_piecewiseChar (M := 2) (Real.log_pos one_lt_two) (by norm_num)
    strictMono_dyadicSlopes.monotone fun r ↦ by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := pow_nonneg (by norm_num) r
      linarith

/-- Positive complementary `Δ₂` witness: the Legendre–Fenchel complement
`toYoungFunction (nComplement (mulhollandOfChar dyadicPiecewiseChar))` satisfies global
`SatisfiesDelta2`. -/
theorem satisfiesDelta2_nComplement_dyadicPiecewiseChar :
    SatisfiesDelta2 (toYoungFunction (nComplement (mulhollandOfChar dyadicPiecewiseChar))) := by
  have hsand : ∀ s ≥ 0,
      2 * s - 2 * Real.log 2 ≤ dyadicPiecewiseChar s ∧ dyadicPiecewiseChar s ≤ 2 * s := by
    intro s hs
    have hbetween := piecewiseChar_between_asymptote (m₀ := 1) (c₀ := 0) (step := Real.log 2)
      (M := 2) (B := 2) (m := fun r ↦ 2 - (2 : ℝ)⁻¹ ^ r) (Real.log_pos one_lt_two)
      (fun r ↦ by have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := pow_nonneg (by norm_num) r; linarith)
      (fun r ↦ by
        have heq : ∑ j ∈ Finset.range r, (2 - (2 - (2 : ℝ)⁻¹ ^ j)) =
            ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by norm_num
        rw [heq]
        exact sum_geometric_two_le r)
      hs
    rw [zero_sub, mul_comm (Real.log 2) 2, ← sub_eq_add_neg, add_zero] at hbetween
    simpa [dyadicPiecewiseChar_def] using hbetween
  refine satisfiesDelta2_nComplement_of_rpow_bounds isNFunction_dyadicPiecewiseChar
    (p := 3) (c₁ := 1 / 4) (c₂ := 1) (T₀ := 1) (r := 2) (d₁ := 1) (d₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (fun t ht ↦ ?_)
    one_lt_two zero_lt_one le_rfl (fun t ht ↦ ?_)
  · have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hs := hsand (Real.log t) (Real.log_nonneg ht)
    rw [mulhollandOfChar_of_pos _ ht_pos]
    have hlo : (1 / 4 : ℝ) * t ^ (3 : ℝ) = t * Real.exp (2 * Real.log t - 2 * Real.log 2) := by
      rw [Real.exp_sub, mul_comm (2 : ℝ) (Real.log t), mul_comm (2 : ℝ) (Real.log 2),
        Real.exp_mul, Real.exp_mul, Real.exp_log ht_pos, Real.exp_log zero_lt_two,
        Real.rpow_two, Real.rpow_two]
      norm_num
      ring
    have hhi : (1 : ℝ) * t ^ (3 : ℝ) = t * Real.exp (2 * Real.log t) := by
      rw [mul_comm (2 : ℝ) (Real.log t), Real.exp_mul, Real.exp_log ht_pos, Real.rpow_two,
        show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add ht_pos, Real.rpow_one, Real.rpow_two]
      ring
    rw [hlo, hhi]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hs.1) ht_pos.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hs.2) ht_pos.le⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · simp only [mulhollandOfChar_of_pos _ ht_pos, dyadicPiecewiseChar_def,
        piecewiseChar_of_nonpos (Real.log_nonpos ht_pos.le ht.2), zero_add, one_mul,
        Real.exp_log ht_pos]
      norm_num
      rw [sq]
      exact ⟨le_rfl, le_rfl⟩

/-- Positive non-homogeneity witness: at every positive scale `c > 0`,
`mulhollandOfChar dyadicPiecewiseChar` fails multiplicative homogeneity for some dilation
`α > 0`. -/
theorem exists_ne_mul_nFunctionInv_two_dyadicPiecewiseChar {c : ℝ} (hc : 0 < c) :
    ∃ α > 0,
      mulhollandOfChar dyadicPiecewiseChar
          (α * nFunctionInv (mulhollandOfChar dyadicPiecewiseChar)
            (2 * mulhollandOfChar dyadicPiecewiseChar c)) ≠
        2 * mulhollandOfChar dyadicPiecewiseChar (α * c) :=
  exists_ne_mul_nFunctionInv_two_of_nonconst_char_diff
    (monotone_piecewiseChar (Real.log_pos one_lt_two) zero_le_one (by norm_num)
      strictMono_dyadicSlopes.monotone)
    (convexOn_piecewiseChar (Real.log_pos one_lt_two) (by norm_num)
      strictMono_dyadicSlopes.monotone)
    (fun _ hd ↦ exists_diff_ne_of_strictMono_piecewiseChar (Real.log_pos one_lt_two)
      (by norm_num) strictMono_dyadicSlopes tendsto_dyadicSlopes hd)
    hc

/-- Negative sharpness witness: when the slope sequence `m` fails monotonicity, `piecewiseChar`
need not be convex on `ℝ`. -/
theorem not_convexOn_piecewiseChar_nonmonotone :
    ¬ ConvexOn ℝ univ (piecewiseChar 0 0 1 (fun r : ℕ ↦ if r = 0 then (2 : ℝ) else 0)) := by
  intro hconv
  have hineq := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • 2 = 1 := by simp [smul_eq_mul]
  let m : ℕ → ℝ := fun r ↦ if r = 0 then 2 else 0
  have h1 : piecewiseChar 0 0 1 m 1 = 2 := by
    have hstep := piecewiseChar_nat_mul_step (m₀ := 0) (c₀ := 0) (m := m) zero_lt_one 1
    simpa [m] using hstep
  have h2 : piecewiseChar 0 0 1 m 2 = 2 := by
    have hstep := piecewiseChar_nat_mul_step (m₀ := 0) (c₀ := 0) (m := m) zero_lt_one 2
    simpa [m, Finset.sum_range_succ] using hstep
  change _ ≤ _ at hineq
  rw [hmid, h1, h2, piecewiseChar_zero] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

/-- Negative sharpness witness for `IsNFunction`: when `m₀ = 0`, `mulhollandOfChar (piecewiseChar
0 0 1 (fun _ ↦ 1))` is a Mulholland Young function yet fails `Φ t / t → 0` as `t → 0⁺`. -/
theorem not_isNFunction_mulhollandOfChar_piecewiseChar_zero :
    ¬ IsNFunction (mulhollandOfChar (piecewiseChar 0 0 1 (fun _ : ℕ ↦ (1 : ℝ)))) := by
  intro hΦ
  have heq : (fun t : ℝ ↦ mulhollandOfChar (piecewiseChar 0 0 1 (fun _ : ℕ ↦ (1 : ℝ))) t / t) =ᶠ[
      𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [mulhollandOfChar_of_pos _ ht.1, mul_div_cancel_left₀ _ ht.1.ne',
      piecewiseChar_of_nonpos (Real.log_nonpos ht.1.le ht.2.le)]
    simp
  have ht1 : Tendsto (fun t : ℝ ↦
      mulhollandOfChar (piecewiseChar 0 0 1 (fun _ : ℕ ↦ (1 : ℝ))) t / t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' heq.symm
  exact one_ne_zero (tendsto_nhds_unique ht1 hΦ.tendsto_div_nhdsWithin_zero)

end Witnesses

end MeasureTheory
