/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# Adaptive Composite Frank-Wolfe Scalar, Ratio-Increment, and Power-Law Sum Bounds

Deterministic scalar inequalities, adaptive STORM+ momentum ratio-increment bounds, and
power-law series estimates for adaptive composite Frank-Wolfe and momentum-based variance
reduction analyses. All results in this module (in namespace `PaperLib.Optimization`) are
established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Scalar logarithmic, self-referential recurrence, and power-decoupling bounds**:
   the linear-plus-log bound `Real.log x ≤ lam * x + |Real.log lam|`, uniform bounding of
   non-expansive prefix-supremum recurrences `A (T + 1) ≤ ζ + α * max_{0 ≤ t ≤ T} A t` for
   `0 ≤ α < 1`, sublinear power-absorption `x ≤ a * x ^ p → x ≤ a ^ (1 / (1 - p))`, and
   quadratic-completion bounds for `x ^ 2 ≤ a * x + b`.
2. **STORM+ adaptive ratio-increment sequence**: both the unshifted sequence `stormPlusRatio0`
   and the `0`-anchored shifted sequence `stormPlusRatio` defined by running minima of
   `((1 + max_{i} u_i) / (1 + ∑_{i} u_i)) ^ p`, proving positivity, boundedness in `(0, 1]`,
   antitonicity, inverse-sum lower bounds, and the exact inverse-increment bound
   `0 ≤ α (t + 1)⁻¹ - α t⁻¹ ≤ p` for `0 < p ≤ 1`.
3. **Power-law series and antitone-weighted epoch double-sum bounds**: logarithmic, square-root,
   general `(0, 1)` fractional-power, and `-(2 / 3)`-power upper bounds on
   `∑_{t=0}^T (1 + t * β) ^ (-p)` for `β > 0`, together with single-epoch and full-horizon
   periodic epoch double-sum reindexing bounds for nonnegative antitone weights.
4. **Sharpness counterexamples**: counterexamples showing failure when `lam ≤ 0`, `α = 1`, `p = 1`,
   or `p > 1`, plus a private exact rational `3`-step non-vacuity check for `stormPlusRatio`.

## Main definitions

Inside `namespace PaperLib.Optimization`:

- `stormPlusRatioRaw0`, `stormPlusRatio0`: unshifted raw and running-minimum STORM+ adaptive ratio
  sequences.
- `stormPlusRatioRaw`, `stormPlusRatio`: `0`-anchored raw and running-minimum STORM+ adaptive
  ratio sequences.

## Main results

Inside `namespace PaperLib.Optimization`:

- **Scalar log, recurrence, and power-decoupling bounds**:
  `log_le_mul_sub_log_sub_one`, `log_le_mul_add_abs_log`,
  `le_max_div_of_le_add_mul_sup_lt`, `le_max_div_of_le_add_mul_sup`,
  `le_max_div_of_le_add_mul_sup_Icc`, `le_rpow_inv_one_sub_of_le_mul_rpow`,
  `neg_sq_add_mul_le`, `le_add_sqrt_of_sq_le_mul_add`,
  `le_max_two_mul_sqrt_of_sq_le_mul_add`, `sq_le_max_of_sq_le_mul_add`.
- **STORM+ adaptive ratio-increment bounds**:
  `stormPlusRatioRaw0_pos`, `stormPlusRatioRaw0_le_one`, `stormPlusRatio0_antitone`,
  `stormPlusRatio0_pos`, `stormPlusRatio0_le_one`, `rpow_neg_one_add_sum_le_stormPlusRatio0`,
  `stormPlusRatio0_inv_sub_le`, `stormPlusRatio0_div_succ_le`,
  `stormPlusRatioRaw_pos`, `stormPlusRatioRaw_le_one`,
  `stormPlusRatio_succ_eq_stormPlusRatio0`, `stormPlusRatio_antitone`,
  `stormPlusRatio_pos`, `stormPlusRatio_le_one`, `rpow_neg_one_add_sum_le_stormPlusRatio`,
  `stormPlusRatio_inv_sub_le`, `stormPlusRatio_div_succ_le`.
- **Power-law series and antitone epoch double-sum bounds**:
  `sum_range_one_add_mul_inv_le`, `sum_range_one_add_mul_rpow_neg_half_le_sub`,
  `sum_range_one_add_mul_rpow_neg_half_le`, `sum_range_one_add_mul_rpow_neg_le`,
  `sum_range_one_add_mul_rpow_neg_two_thirds_le_sub`,
  `sum_range_one_add_mul_rpow_neg_two_thirds_le_mul`,
  `sum_range_one_add_mul_rpow_neg_two_thirds_le`, `sum_epoch_antitone_weighted_double_le`,
  `sum_range_epoch_antitone_weighted_double_le`.
- **Sharpness counterexamples**:
  `not_log_le_mul_add_abs_log_of_nonpos_lam`, `not_le_max_div_of_alpha_eq_one`,
  `not_le_rpow_inv_one_sub_of_p_eq_one`, `not_stormPlusRatio_inv_sub_le_of_p_gt_one`.

## References

- A. Cutkosky and F. Orabona, *Momentum-Based Variance Reduction in Non-Convex SGD*,
  Advances in Neural Information Processing Systems **32** (2019), `arXiv:1905.10018`,
  `doi:10.48550/arxiv.1905.10018`.
- H. B. McMahan and M. Streeter, *Adaptive Bound Optimization for Online Convex Optimization*,
  Proceedings of COLT (2010), `arXiv:1002.4908`, `doi:10.48550/arxiv.1002.4908`.

## Tags

adaptive stepsize, STORM+, Frank-Wolfe, ratio increment, power-law sum, optimization
-/

public section

open Optimization

namespace PaperLib.Optimization

/-! ### Scalar logarithmic, self-referential recurrence, and power-decoupling bounds -/

/-- Exact tangent upper bound for the natural logarithm at slope `lam > 0`:
for `0 < x` and `0 < lam`, `Real.log x ≤ lam * x - Real.log lam - 1`. -/
theorem log_le_mul_sub_log_sub_one {x lam : ℝ} (hx : 0 < x) (hlam : 0 < lam) :
    Real.log x ≤ lam * x - Real.log lam - 1 := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hlam hx)
  rw [Real.log_mul hlam.ne' hx.ne'] at h
  linarith

/-- Linear-plus-log upper bound for the natural logarithm: for `0 < x` and `0 < lam`,
`Real.log x ≤ lam * x + |Real.log lam|`. -/
theorem log_le_mul_add_abs_log {x lam : ℝ} (hx : 0 < x) (hlam : 0 < lam) :
    Real.log x ≤ lam * x + |Real.log lam| := by
  have h := log_le_mul_sub_log_sub_one hx hlam
  have habs : -Real.log lam ≤ |Real.log lam| := neg_le_abs (Real.log lam)
  linarith

/-- Finite-horizon uniform bound for a self-referential prefix-supremum recurrence:
if `0 ≤ α < 1` and `A (T + 1) ≤ ζ + α * (Finset.range (T + 1)).sup' _ A` for all `T < N`,
then `A t ≤ max (A 0) (ζ / (1 - α))` for every `t ≤ N`. -/
theorem le_max_div_of_le_add_mul_sup_lt {A : ℕ → ℝ} {ζ α : ℝ} {N : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrec : ∀ T < N, A (T + 1) ≤ ζ + α * (Finset.range (T + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) A)
    {t : ℕ} (ht : t ≤ N) :
    A t ≤ max (A 0) (ζ / (1 - α)) := by
  let M : ℝ := max (A 0) (ζ / (1 - α))
  have hprefix : ∀ k ≤ N, ∀ j ≤ k, A j ≤ M := by
    intro k hk
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact le_max_left (A 0) (ζ / (1 - α))
    | succ T ih =>
      intro j hj
      have ihT : ∀ i ≤ T, A i ≤ M := ih (Nat.le_of_succ_le hk)
      rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
      · exact ihT j (Nat.lt_succ_iff.mp hj_lt)
      · have hsup :
            (Finset.range (T + 1)).sup'
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) A ≤ M := by
          refine Finset.sup'_le _ _ fun i hi ↦ ?_
          exact ihT i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        have hstep := hrec T (Nat.lt_of_succ_le hk)
        have h1α : 0 < 1 - α := sub_pos.mpr hα1
        have hζ : ζ / (1 - α) ≤ M := le_max_right (A 0) (ζ / (1 - α))
        have hζ_mul : ζ ≤ (1 - α) * M := by linarith [(div_le_iff₀ h1α).mp hζ]
        have hα_mul :
            α * (Finset.range (T + 1)).sup'
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) A ≤ α * M :=
          mul_le_mul_of_nonneg_left hsup hα0
        linarith
  exact hprefix N le_rfl t ht

/-- Global uniform bound for a self-referential prefix-supremum recurrence:
if `0 ≤ α < 1` and `A (T + 1) ≤ ζ + α * (Finset.range (T + 1)).sup' _ A` for all `T : ℕ`,
then `A t ≤ max (A 0) (ζ / (1 - α))` for every `t : ℕ`. -/
theorem le_max_div_of_le_add_mul_sup {A : ℕ → ℝ} {ζ α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrec : ∀ T : ℕ, A (T + 1) ≤ ζ + α * (Finset.range (T + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) A)
    (t : ℕ) :
    A t ≤ max (A 0) (ζ / (1 - α)) :=
  le_max_div_of_le_add_mul_sup_lt hα0 hα1 (fun T _ ↦ hrec T) (le_rfl (a := t))

/-- Closed-interval `Finset.Icc 0 T` version of `le_max_div_of_le_add_mul_sup`:
if `0 ≤ α < 1` and `A (T + 1) ≤ ζ + α * (Finset.Icc 0 T).sup' _ A` for all `T : ℕ`,
then `A t ≤ max (A 0) (ζ / (1 - α))` for every `t : ℕ`. -/
theorem le_max_div_of_le_add_mul_sup_Icc {A : ℕ → ℝ} {ζ α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrec : ∀ T : ℕ, A (T + 1) ≤ ζ + α * (Finset.Icc 0 T).sup'
      ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩⟩ A)
    (t : ℕ) :
    A t ≤ max (A 0) (ζ / (1 - α)) := by
  refine le_max_div_of_le_add_mul_sup hα0 hα1 (fun T ↦ ?_) t
  have hset : Finset.range (T + 1) = Finset.Icc 0 T := by
    ext k
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  have hsup :
      (Finset.range (T + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) A =
        (Finset.Icc 0 T).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩⟩ A :=
    Finset.sup'_congr (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) hset fun _ _ ↦ rfl
  rw [hsup]
  exact hrec T

/-- Sublinear power-absorption bound: for `0 ≤ x`, `0 ≤ a`, and `p < 1`, if `x ≤ a * x ^ p`,
then `x ≤ a ^ (1 / (1 - p))`. -/
theorem le_rpow_inv_one_sub_of_le_mul_rpow {x a p : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hp : p < 1) (h : x ≤ a * x ^ p) :
    x ≤ a ^ (1 / (1 - p)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact Real.rpow_nonneg ha _
  · have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx_pos p
    have hsub_eq : x ^ (1 - p) = x / x ^ p := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one]
    have hxp_le : x ^ (1 - p) ≤ a := by
      rw [hsub_eq]
      exact (div_le_iff₀ hxp_pos).mpr h
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp
    have hpow := Real.rpow_le_rpow (z := 1 / (1 - p))
      (Real.rpow_nonneg hx (1 - p)) hxp_le (by positivity)
    have hlhs : (x ^ (1 - p)) ^ (1 / (1 - p)) = x := by
      rw [← Real.rpow_mul hx, mul_one_div_cancel h1p_pos.ne', Real.rpow_one]
    rwa [hlhs] at hpow

/-- Quadratic vertex upper bound: `-x ^ 2 + a * x ≤ a ^ 2 / 4` for all `x, a : ℝ`. -/
theorem neg_sq_add_mul_le (x a : ℝ) : -x ^ 2 + a * x ≤ a ^ 2 / 4 := by
  linarith [sq_nonneg (x - a / 2)]

/-- Linear-plus-root bound for quadratic inequalities: if `0 ≤ a`, `0 ≤ b`, and
`x ^ 2 ≤ a * x + b`, then `x ≤ a + Real.sqrt b`. -/
theorem le_add_sqrt_of_sq_le_mul_add {x a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ^ 2 ≤ a * x + b) :
    x ≤ a + Real.sqrt b := by
  have hsqrt_b : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  rcases le_or_gt x 0 with hx0 | hx_pos
  · linarith
  · have hsq : (x - a / 2) ^ 2 ≤ (a / 2 + Real.sqrt b) ^ 2 := by
      have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
      have hmul : 0 ≤ a * Real.sqrt b := mul_nonneg ha hsqrt_b
      nlinarith
    have hlin : x - a / 2 ≤ a / 2 + Real.sqrt b := by
      have hnonneg : 0 ≤ a / 2 + Real.sqrt b := by linarith
      nlinarith [hnonneg]
    linarith

/-- Max-form decoupling bound for quadratic inequalities: if `0 ≤ a` and
`x ^ 2 ≤ a * x + b`, then `x ≤ max (2 * a) (Real.sqrt (2 * b))`. -/
theorem le_max_two_mul_sqrt_of_sq_le_mul_add {x a b : ℝ}
    (ha : 0 ≤ a) (h : x ^ 2 ≤ a * x + b) :
    x ≤ max (2 * a) (Real.sqrt (2 * b)) := by
  rcases le_or_gt x 0 with hx0 | hx_pos
  · exact hx0.trans (le_trans (by linarith) (le_max_left _ _))
  · rcases le_or_gt (a * x) b with hab | hba
    · have hx2 : x ^ 2 ≤ 2 * b := by linarith
      have hx_sqrt : x ≤ Real.sqrt (2 * b) := by
        calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_pos.le).symm
          _ ≤ Real.sqrt (2 * b) := Real.sqrt_le_sqrt hx2
      exact hx_sqrt.trans (le_max_right _ _)
    · have hx_le : x ≤ 2 * a := by
        have hmul : x * x ≤ (2 * a) * x := by nlinarith
        exact le_of_mul_le_mul_right hmul hx_pos
      exact hx_le.trans (le_max_left _ _)

/-- Squared max-form decoupling bound: if `0 ≤ a`, `0 ≤ b`, and `x ^ 2 ≤ a * x + b`,
then `x ^ 2 ≤ max ((2 * a) ^ 2) (2 * b)`. -/
theorem sq_le_max_of_sq_le_mul_add {x a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ^ 2 ≤ a * x + b) :
    x ^ 2 ≤ max ((2 * a) ^ 2) (2 * b) := by
  rcases le_or_gt x 0 with hx0 | hx_pos
  · have hax : a * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hx0
    have hxb : x ^ 2 ≤ 2 * b := by linarith
    exact hxb.trans (le_max_right _ _)
  · have hle := le_max_two_mul_sqrt_of_sq_le_mul_add ha h
    have hsq : x ^ 2 ≤ (max (2 * a) (Real.sqrt (2 * b))) ^ 2 :=
      pow_le_pow_left₀ hx_pos.le hle 2
    have hm_sq : (max (2 * a) (Real.sqrt (2 * b))) ^ 2 = max ((2 * a) ^ 2) (2 * b) := by
      rcases le_total (2 * a) (Real.sqrt (2 * b)) with h1 | h1
      · rw [max_eq_right h1, Real.sq_sqrt (by linarith)]
        symm
        apply max_eq_right
        have hsq1 : (2 * a) ^ 2 ≤ (Real.sqrt (2 * b)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
        rwa [Real.sq_sqrt (by linarith)] at hsq1
      · rw [max_eq_left h1]
        symm
        apply max_eq_left
        have hsq1 : (Real.sqrt (2 * b)) ^ 2 ≤ (2 * a) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by linarith)] at hsq1
    linarith

/-! ### STORM+ adaptive ratio-increment sequence -/

/-- Unshifted raw STORM+ adaptive ratio sequence:
`((1 + max_{0 ≤ i ≤ t} u i) / (1 + ∑_{i=0}^t u i)) ^ p`. -/
@[expose] noncomputable def stormPlusRatioRaw0 (u : ℕ → ℝ) (p : ℝ) (t : ℕ) : ℝ :=
  ((1 + (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u) /
    (1 + ∑ i ∈ Finset.range (t + 1), u i)) ^ p

/-- Definitional unfolding of `stormPlusRatioRaw0`. -/
theorem stormPlusRatioRaw0_def (u : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    stormPlusRatioRaw0 u p t =
      ((1 + (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u) /
        (1 + ∑ i ∈ Finset.range (t + 1), u i)) ^ p :=
  rfl

/-- Evaluation of `stormPlusRatioRaw0` at `t = 0`. -/
@[simp, grind =]
theorem stormPlusRatioRaw0_zero (u : ℕ → ℝ) (p : ℝ) :
    stormPlusRatioRaw0 u p 0 = ((1 + u 0) / (1 + u 0)) ^ p := by
  simp [stormPlusRatioRaw0]

/-- When `0 ≤ u 0`, `stormPlusRatioRaw0 u p 0 = 1`. -/
theorem stormPlusRatioRaw0_zero_eq_one {u : ℕ → ℝ} (hu0 : 0 ≤ u 0) (p : ℝ) :
    stormPlusRatioRaw0 u p 0 = 1 := by
  have hpos : 0 < 1 + u 0 := by linarith
  simp [hpos.ne']

private lemma sup'_range_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (t : ℕ) :
    0 ≤ (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u := by
  exact (hu 0).trans (Finset.le_sup' u (Finset.mem_range.mpr (Nat.succ_pos t)))

private lemma sup'_range_le_sum {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (t : ℕ) :
    (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u ≤
      ∑ i ∈ Finset.range (t + 1), u i :=
  Finset.sup'_le _ _ fun _ hi ↦ Finset.single_le_sum (fun j _ ↦ hu j) hi

private lemma sup'_range_succ (f : ℕ → ℝ) (t : ℕ) :
    (Finset.range (t + 2)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (t + 1))) f =
      max ((Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) f)
        (f (t + 1)) := by
  have hrange : Finset.range (t + 2) = insert (t + 1) (Finset.range (t + 1)) :=
    Finset.range_add_one
  have hsup :
      (Finset.range (t + 2)).sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (t + 1))) f =
        (insert (t + 1) (Finset.range (t + 1))).sup'
          (Finset.insert_nonempty (t + 1) (Finset.range (t + 1))) f :=
    Finset.sup'_congr (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (t + 1)))
      hrange fun _ _ ↦ rfl
  rw [hsup, Finset.sup'_insert (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t))]
  exact max_comm _ _

private lemma inf'_range_succ (f : ℕ → ℝ) (t : ℕ) :
    (Finset.range (t + 2)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (t + 1))) f =
      min ((Finset.range (t + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) f)
        (f (t + 1)) := by
  have hrange : Finset.range (t + 2) = insert (t + 1) (Finset.range (t + 1)) :=
    Finset.range_add_one
  have hinf :
      (Finset.range (t + 2)).inf'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (t + 1))) f =
        (insert (t + 1) (Finset.range (t + 1))).inf'
          (Finset.insert_nonempty (t + 1) (Finset.range (t + 1))) f :=
    Finset.inf'_congr (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (t + 1)))
      hrange fun _ _ ↦ rfl
  rw [hinf, Finset.inf'_insert (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t))]
  exact min_comm _ _

/-- Positivity of `stormPlusRatioRaw0` for any nonnegative sequence `u` and exponent `p`. -/
theorem stormPlusRatioRaw0_pos {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (p : ℝ) (t : ℕ) :
    0 < stormPlusRatioRaw0 u p t := by
  have hM : 0 < 1 + (Finset.range (t + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u := by
    linarith [sup'_range_nonneg hu t]
  have hsum : 0 ≤ ∑ i ∈ Finset.range (t + 1), u i := Finset.sum_nonneg fun i _ ↦ hu i
  have hS : 0 < 1 + ∑ i ∈ Finset.range (t + 1), u i := by linarith
  exact Real.rpow_pos_of_pos (div_pos hM hS) p

/-- Upper bound `stormPlusRatioRaw0 u p t ≤ 1` when `∀ i, 0 ≤ u i` and `0 ≤ p`. -/
theorem stormPlusRatioRaw0_le_one {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) {p : ℝ} (hp : 0 ≤ p)
    (t : ℕ) :
    stormPlusRatioRaw0 u p t ≤ 1 := by
  have hM_le_S := sup'_range_le_sum hu t
  have hsum : 0 ≤ ∑ i ∈ Finset.range (t + 1), u i := Finset.sum_nonneg fun i _ ↦ hu i
  have hS_pos : 0 < 1 + ∑ i ∈ Finset.range (t + 1), u i := by linarith
  have hM_nonneg : 0 ≤ 1 + (Finset.range (t + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u := by
    linarith [sup'_range_nonneg hu t]
  have hdiv :
      (1 + (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u) /
        (1 + ∑ i ∈ Finset.range (t + 1), u i) ≤ 1 :=
    (div_le_one hS_pos).mpr (by linarith)
  exact Real.rpow_le_one (div_nonneg hM_nonneg hS_pos.le) hdiv hp

/-- Unshifted running-minimum STORM+ adaptive ratio sequence:
`stormPlusRatio0 u p t = min_{0 ≤ k ≤ t} stormPlusRatioRaw0 u p k`. -/
@[expose] noncomputable def stormPlusRatio0 (u : ℕ → ℝ) (p : ℝ) (t : ℕ) : ℝ :=
  (Finset.range (t + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t))
    (stormPlusRatioRaw0 u p)

/-- Definitional unfolding of `stormPlusRatio0`. -/
theorem stormPlusRatio0_def (u : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    stormPlusRatio0 u p t =
      (Finset.range (t + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t))
        (stormPlusRatioRaw0 u p) :=
  rfl

/-- Base value of `stormPlusRatio0` at `t = 0`. -/
@[simp, grind =]
theorem stormPlusRatio0_zero (u : ℕ → ℝ) (p : ℝ) :
    stormPlusRatio0 u p 0 = stormPlusRatioRaw0 u p 0 := by
  simp [stormPlusRatio0]

/-- When `0 ≤ u 0`, `stormPlusRatio0 u p 0 = 1`. -/
theorem stormPlusRatio0_zero_eq_one {u : ℕ → ℝ} (hu0 : 0 ≤ u 0) (p : ℝ) :
    stormPlusRatio0 u p 0 = 1 := by
  rw [stormPlusRatio0_zero, stormPlusRatioRaw0_zero_eq_one hu0 p]

/-- Stepwise recurrence for `stormPlusRatio0`. -/
@[simp, grind =]
theorem stormPlusRatio0_succ (u : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    stormPlusRatio0 u p (t + 1) = min (stormPlusRatio0 u p t) (stormPlusRatioRaw0 u p (t + 1)) :=
  inf'_range_succ (stormPlusRatioRaw0 u p) t

/-- `stormPlusRatio0` is bounded above by the raw value `stormPlusRatioRaw0` at the same step. -/
theorem stormPlusRatio0_le_raw (u : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    stormPlusRatio0 u p t ≤ stormPlusRatioRaw0 u p t :=
  Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self t))

/-- `stormPlusRatio0 u p` is antitone (nonincreasing) in the iteration index. -/
theorem stormPlusRatio0_antitone (u : ℕ → ℝ) (p : ℝ) : Antitone (stormPlusRatio0 u p) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [stormPlusRatio0_succ]
  exact min_le_left _ _

/-- Positivity of `stormPlusRatio0` for any nonnegative sequence `u` and exponent `p`. -/
theorem stormPlusRatio0_pos {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (p : ℝ) (t : ℕ) :
    0 < stormPlusRatio0 u p t := by
  rw [stormPlusRatio0]
  exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ stormPlusRatioRaw0_pos hu p k

/-- Upper bound `stormPlusRatio0 u p t ≤ 1` whenever `0 ≤ u 0`. -/
theorem stormPlusRatio0_le_one {u : ℕ → ℝ} (hu0 : 0 ≤ u 0) (p : ℝ) (t : ℕ) :
    stormPlusRatio0 u p t ≤ 1 :=
  (stormPlusRatio0_antitone u p (Nat.zero_le t)).trans (stormPlusRatio0_zero_eq_one hu0 p).le

/-- Inverse-sum lower bound for `stormPlusRatio0`: for `∀ i, 0 ≤ u i` and `0 ≤ p`,
`(1 + ∑ i ∈ Finset.range (t + 1), u i) ^ (-p) ≤ stormPlusRatio0 u p t`. -/
theorem rpow_neg_one_add_sum_le_stormPlusRatio0 {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    {p : ℝ} (hp : 0 ≤ p) (t : ℕ) :
    (1 + ∑ i ∈ Finset.range (t + 1), u i) ^ (-p) ≤ stormPlusRatio0 u p t := by
  rw [stormPlusRatio0]
  refine (Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_
  have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsum_t : 0 ≤ ∑ i ∈ Finset.range (t + 1), u i := Finset.sum_nonneg fun i _ ↦ hu i
  have hsum_k : 0 ≤ ∑ i ∈ Finset.range (k + 1), u i := Finset.sum_nonneg fun i _ ↦ hu i
  have hS_t_pos : 0 < 1 + ∑ i ∈ Finset.range (t + 1), u i := by linarith
  have hS_k_pos : 0 < 1 + ∑ i ∈ Finset.range (k + 1), u i := by linarith
  have hS_mono :
      1 + ∑ i ∈ Finset.range (k + 1), u i ≤ 1 + ∑ i ∈ Finset.range (t + 1), u i := by
    gcongr
    exact fun i _ _ ↦ hu i
  have hM_ge :
      (1 : ℝ) ≤ 1 + (Finset.range (k + 1)).sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) u := by
    linarith [sup'_range_nonneg hu k]
  have hinv_le :
      (1 + ∑ i ∈ Finset.range (t + 1), u i)⁻¹ ≤
        (1 + (Finset.range (k + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) u) /
          (1 + ∑ i ∈ Finset.range (k + 1), u i) := by
    calc (1 + ∑ i ∈ Finset.range (t + 1), u i)⁻¹
        ≤ (1 + ∑ i ∈ Finset.range (k + 1), u i)⁻¹ :=
          (inv_anti₀ hS_k_pos hS_mono)
      _ = 1 / (1 + ∑ i ∈ Finset.range (k + 1), u i) := (one_div _).symm
      _ ≤ (1 + (Finset.range (k + 1)).sup'
            (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) u) /
            (1 + ∑ i ∈ Finset.range (k + 1), u i) :=
          div_le_div_of_nonneg_right hM_ge hS_k_pos.le
  rw [Real.rpow_neg hS_t_pos.le, ← Real.inv_rpow hS_t_pos.le, stormPlusRatioRaw0_def]
  exact Real.rpow_le_rpow (inv_nonneg.mpr hS_t_pos.le) hinv_le hp

private lemma rpow_sub_rpow_le_mul_sub {a b p : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    b ^ p - a ^ p ≤ p * (b - a) := by
  have ha_pos : 0 < a := by linarith
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := b / a) (p₂ := 1)
    hp0 (sub_nonneg.mpr hp1) (div_nonneg (by linarith) ha_pos.le) zero_le_one
    (by ring : p + (1 - p) = 1)
  rw [Real.one_rpow, mul_one] at hamgm
  have harith : p * (b / a) + (1 - p) * 1 = 1 + p * ((b - a) / a) := by
    field_simp [ha_pos.ne']
    ring
  rw [harith] at hamgm
  have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha_pos p
  have hmul := mul_le_mul_of_nonneg_left hamgm hap_pos.le
  have hlhs : a ^ p * (b / a) ^ p = b ^ p := by
    rw [← Real.mul_rpow ha_pos.le (div_nonneg (by linarith) ha_pos.le)]
    congr 1
    field_simp [ha_pos.ne']
  have hdiv_le : a ^ p / a ≤ 1 := by
    have hap_le : a ^ p ≤ a := by
      calc a ^ p ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha hp1
        _ = a := Real.rpow_one a
    exact (div_le_one ha_pos).mpr hap_le
  have hrhs : a ^ p * (1 + p * ((b - a) / a)) = a ^ p + p * (b - a) * (a ^ p / a) := by
    ring
  rw [hlhs, hrhs] at hmul
  have hscale : p * (b - a) * (a ^ p / a) ≤ p * (b - a) := by
    nlinarith [mul_nonneg hp0 hba_nonneg]
  linarith

private noncomputable def stormRatio (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 + ∑ i ∈ Finset.range (t + 1), u i) /
    (1 + (Finset.range (t + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u)

private lemma stormRatio_ge_one {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (t : ℕ) :
    1 ≤ stormRatio u t := by
  have hM_nonneg := sup'_range_nonneg hu t
  have hM_le_S := sup'_range_le_sum hu t
  have hM_pos : 0 < 1 + (Finset.range (t + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u := by linarith
  exact (one_le_div hM_pos).mpr (by linarith)

private lemma stormRatio_rpow_eq_inv {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (p : ℝ) (t : ℕ) :
    (stormRatio u t) ^ p = (stormPlusRatioRaw0 u p t)⁻¹ := by
  have hM_nonneg : 0 ≤ (Finset.range (t + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)) u :=
    sup'_range_nonneg hu t
  have hsum : 0 ≤ ∑ i ∈ Finset.range (t + 1), u i := Finset.sum_nonneg fun i _ ↦ hu i
  rw [stormPlusRatioRaw0_def, ← Real.inv_rpow (by positivity) p]
  congr 1
  simp [stormRatio, inv_div]

private lemma stormRatio_succ_sub_le_one {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (t : ℕ) :
    stormRatio u (t + 1) - stormRatio u t ≤ 1 := by
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), u i
  let M : ℕ → ℝ := fun k ↦
    (Finset.range (k + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) u
  have hS_succ : S (t + 1) = S t + u (t + 1) := Finset.sum_range_succ u (t + 1)
  have hM_succ : M (t + 1) = max (M t) (u (t + 1)) := sup'_range_succ u t
  have hM_nonneg : 0 ≤ M t := sup'_range_nonneg hu t
  have hS_nonneg : 0 ≤ S t := Finset.sum_nonneg fun i _ ↦ hu i
  have h1M_pos : 0 < 1 + M t := by linarith
  have hr_t : stormRatio u t = (1 + S t) / (1 + M t) := rfl
  have hr_succ : stormRatio u (t + 1) = (1 + S (t + 1)) / (1 + M (t + 1)) := rfl
  rcases le_or_gt (u (t + 1)) (M t) with hle | hgt
  · have hM_eq : M (t + 1) = M t := by rw [hM_succ, max_eq_left hle]
    rw [hr_succ, hr_t, hS_succ, hM_eq]
    have hdiff :
        (1 + (S t + u (t + 1))) / (1 + M t) - (1 + S t) / (1 + M t) =
          u (t + 1) / (1 + M t) := by
      field_simp [h1M_pos.ne']
      ring
    rw [hdiff]
    exact (div_le_one h1M_pos).mpr (by linarith)
  · have hM_eq : M (t + 1) = u (t + 1) := by rw [hM_succ, max_eq_right hgt.le]
    have h1u_pos : 0 < 1 + u (t + 1) := by linarith
    have hr_split : stormRatio u (t + 1) = 1 + S t / (1 + u (t + 1)) := by
      rw [hr_succ, hS_succ, hM_eq]
      field_simp [h1u_pos.ne']
      ring
    have hdiv_le : S t / (1 + u (t + 1)) ≤ S t / (1 + M t) :=
      div_le_div_of_nonneg_left hS_nonneg h1M_pos (by linarith)
    have hr_bound : stormRatio u (t + 1) - stormRatio u t ≤ M t / (1 + M t) := by
      have hsub_eq : 1 + S t / (1 + M t) - (1 + S t) / (1 + M t) = M t / (1 + M t) := by
        field_simp [h1M_pos.ne']
        ring
      linarith
    exact hr_bound.trans ((div_le_one h1M_pos).mpr (by linarith))

private lemma div_succ_le_of_inv_sub_le {a b p : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1)
    (hp0 : 0 < p) (hinc : b⁻¹ - a⁻¹ ≤ p) :
    a / b ≤ 1 + p := by
  have hmul := mul_le_mul_of_nonneg_left hinc ha_pos.le
  have hlhs : a * (b⁻¹ - a⁻¹) = a / b - 1 := by field_simp [ha_pos.ne']
  have hrhs : a * p ≤ p := mul_le_of_le_one_left hp0.le ha_le
  linarith

/-- Exact STORM+ inverse ratio-increment bound for the unshifted sequence `stormPlusRatio0`:
if `∀ i, 0 ≤ u i` and `0 < p ≤ 1`, then for every `t : ℕ`,
`0 ≤ (stormPlusRatio0 u p (t + 1))⁻¹ - (stormPlusRatio0 u p t)⁻¹ ≤ p`. -/
theorem stormPlusRatio0_inv_sub_le {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    0 ≤ (stormPlusRatio0 u p (t + 1))⁻¹ - (stormPlusRatio0 u p t)⁻¹ ∧
      (stormPlusRatio0 u p (t + 1))⁻¹ - (stormPlusRatio0 u p t)⁻¹ ≤ p := by
  have hαt_pos : 0 < stormPlusRatio0 u p t := stormPlusRatio0_pos hu p t
  have hαs_pos : 0 < stormPlusRatio0 u p (t + 1) := stormPlusRatio0_pos hu p (t + 1)
  have hanti : stormPlusRatio0 u p (t + 1) ≤ stormPlusRatio0 u p t :=
    stormPlusRatio0_antitone u p (Nat.le_succ t)
  have hlow : 0 ≤ (stormPlusRatio0 u p (t + 1))⁻¹ - (stormPlusRatio0 u p t)⁻¹ :=
    sub_nonneg.mpr ((inv_le_inv₀ hαt_pos hαs_pos).mpr hanti)
  refine ⟨hlow, ?_⟩
  rw [stormPlusRatio0_succ]
  rcases le_or_gt (stormPlusRatio0 u p t) (stormPlusRatioRaw0 u p (t + 1)) with hle | hgt
  · rw [min_eq_left hle, sub_self]
    exact hp0.le
  · rw [min_eq_right hgt.le]
    have hraw_t_pos : 0 < stormPlusRatioRaw0 u p t := stormPlusRatioRaw0_pos hu p t
    have hαt_le_raw : stormPlusRatio0 u p t ≤ stormPlusRatioRaw0 u p t :=
      stormPlusRatio0_le_raw u p t
    have hinv_t_ge : (stormPlusRatioRaw0 u p t)⁻¹ ≤ (stormPlusRatio0 u p t)⁻¹ :=
      (inv_le_inv₀ hraw_t_pos hαt_pos).mpr hαt_le_raw
    have hraw_s_pos : 0 < stormPlusRatioRaw0 u p (t + 1) := stormPlusRatioRaw0_pos hu p (t + 1)
    have hinv_lt : (stormPlusRatioRaw0 u p t)⁻¹ < (stormPlusRatioRaw0 u p (t + 1))⁻¹ :=
      hinv_t_ge.trans_lt ((inv_lt_inv₀ hαt_pos hraw_s_pos).mpr hgt)
    rw [← stormRatio_rpow_eq_inv hu p t, ← stormRatio_rpow_eq_inv hu p (t + 1)] at hinv_lt
    have hr_lt : stormRatio u t < stormRatio u (t + 1) := by
      by_contra hnot
      have hle_r : stormRatio u (t + 1) ≤ stormRatio u t := le_of_not_gt hnot
      have hr_s_nonneg : 0 ≤ stormRatio u (t + 1) := by linarith [stormRatio_ge_one hu (t + 1)]
      have hpow_le : (stormRatio u (t + 1)) ^ p ≤ (stormRatio u t) ^ p :=
        Real.rpow_le_rpow hr_s_nonneg hle_r hp0.le
      linarith
    have hmvt := rpow_sub_rpow_le_mul_sub (stormRatio_ge_one hu t) hr_lt.le hp0.le hp1
    have hsub_le_p : (stormRatio u (t + 1)) ^ p - (stormRatio u t) ^ p ≤ p :=
      hmvt.trans (mul_le_of_le_one_right hp0.le (stormRatio_succ_sub_le_one hu t))
    rw [stormRatio_rpow_eq_inv hu p t, stormRatio_rpow_eq_inv hu p (t + 1)] at hsub_le_p
    linarith

/-- Adjacent ratio bound for `stormPlusRatio0`: under `∀ i, 0 ≤ u i` and `0 < p ≤ 1`,
`stormPlusRatio0 u p t / stormPlusRatio0 u p (t + 1) ≤ 1 + p`. -/
theorem stormPlusRatio0_div_succ_le {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    stormPlusRatio0 u p t / stormPlusRatio0 u p (t + 1) ≤ 1 + p :=
  div_succ_le_of_inv_sub_le (stormPlusRatio0_pos hu p t) (stormPlusRatio0_le_one (hu 0) p t) hp0
    (stormPlusRatio0_inv_sub_le hu hp0 hp1 t).2

/-- Shifted raw STORM+ adaptive ratio sequence anchored at `1` for `k = 0`:
`stormPlusRatioRaw u p 0 = 1` and for `k = j + 1`,
`stormPlusRatioRaw u p (j + 1) = ((1 + max_{0 ≤ i ≤ j} u i) / (1 + ∑_{i=0}^j u i)) ^ p`. -/
@[expose] noncomputable def stormPlusRatioRaw (u : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => stormPlusRatioRaw0 u p j

/-- Case-split characterization of `stormPlusRatioRaw`. -/
theorem stormPlusRatioRaw_def (u : ℕ → ℝ) (p : ℝ) (k : ℕ) :
    stormPlusRatioRaw u p k =
      match k with
      | 0 => 1
      | j + 1 =>
        ((1 + (Finset.range (j + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j)) u) /
          (1 + ∑ i ∈ Finset.range (j + 1), u i)) ^ p := by
  cases k <;> rfl

/-- Value of `stormPlusRatioRaw` at index `0`. -/
@[simp, grind =]
theorem stormPlusRatioRaw_zero (u : ℕ → ℝ) (p : ℝ) : stormPlusRatioRaw u p 0 = 1 := rfl

/-- Successor value of `stormPlusRatioRaw` in terms of `stormPlusRatioRaw0`. -/
@[simp, grind =]
theorem stormPlusRatioRaw_succ (u : ℕ → ℝ) (p : ℝ) (j : ℕ) :
    stormPlusRatioRaw u p (j + 1) = stormPlusRatioRaw0 u p j := rfl

/-- Positivity of `stormPlusRatioRaw` for any nonnegative sequence `u` and exponent `p`. -/
theorem stormPlusRatioRaw_pos {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (p : ℝ) :
    ∀ k : ℕ, 0 < stormPlusRatioRaw u p k
  | 0 => zero_lt_one
  | j + 1 => stormPlusRatioRaw0_pos hu p j

/-- Upper bound `stormPlusRatioRaw u p k ≤ 1` when `∀ i, 0 ≤ u i` and `0 ≤ p`. -/
theorem stormPlusRatioRaw_le_one {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) {p : ℝ} (hp : 0 ≤ p) :
    ∀ k : ℕ, stormPlusRatioRaw u p k ≤ 1
  | 0 => le_rfl
  | j + 1 => stormPlusRatioRaw0_le_one hu hp j

/-- Shifted running-minimum STORM+ adaptive ratio sequence anchored at `stormPlusRatio u p 0 = 1`:
`stormPlusRatio u p t = min_{0 ≤ k ≤ t} stormPlusRatioRaw u p k`. -/
@[expose] noncomputable def stormPlusRatio (u : ℕ → ℝ) (p : ℝ) (t : ℕ) : ℝ :=
  (Finset.range (t + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t))
    (stormPlusRatioRaw u p)

/-- Definitional unfolding of `stormPlusRatio`. -/
theorem stormPlusRatio_def (u : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    stormPlusRatio u p t =
      (Finset.range (t + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t))
        (stormPlusRatioRaw u p) :=
  rfl

/-- Initial value `stormPlusRatio u p 0 = 1`. -/
@[simp, grind =]
theorem stormPlusRatio_zero (u : ℕ → ℝ) (p : ℝ) : stormPlusRatio u p 0 = 1 := by
  simp [stormPlusRatio]

/-- Stepwise recurrence for `stormPlusRatio`. -/
@[simp, grind =]
theorem stormPlusRatio_succ (u : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    stormPlusRatio u p (t + 1) = min (stormPlusRatio u p t) (stormPlusRatioRaw u p (t + 1)) :=
  inf'_range_succ (stormPlusRatioRaw u p) t

/-- Equivalence of `stormPlusRatio u p (j + 1)` with `stormPlusRatio0 u p j` when `0 ≤ u 0`. -/
theorem stormPlusRatio_succ_eq_stormPlusRatio0 {u : ℕ → ℝ} (hu0 : 0 ≤ u 0) (p : ℝ) (j : ℕ) :
    stormPlusRatio u p (j + 1) = stormPlusRatio0 u p j := by
  induction j with
  | zero =>
    have hraw1 : stormPlusRatioRaw u p 1 = 1 := by
      rw [stormPlusRatioRaw_succ, stormPlusRatioRaw0_zero_eq_one hu0 p]
    rw [stormPlusRatio_succ, stormPlusRatio_zero, hraw1, min_self,
      stormPlusRatio0_zero_eq_one hu0 p]
  | succ m ih =>
    rw [stormPlusRatio_succ, ih, stormPlusRatioRaw_succ, stormPlusRatio0_succ]

/-- `stormPlusRatio` is bounded above by the raw sequence `stormPlusRatioRaw` at index `t`. -/
theorem stormPlusRatio_le_raw (u : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    stormPlusRatio u p t ≤ stormPlusRatioRaw u p t :=
  Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self t))

/-- `stormPlusRatio u p` is antitone (nonincreasing) in the iteration index. -/
theorem stormPlusRatio_antitone (u : ℕ → ℝ) (p : ℝ) : Antitone (stormPlusRatio u p) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [stormPlusRatio_succ]
  exact min_le_left _ _

/-- Positivity of `stormPlusRatio` for any nonnegative sequence `u` and exponent `p`. -/
theorem stormPlusRatio_pos {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (p : ℝ) (t : ℕ) :
    0 < stormPlusRatio u p t := by
  rw [stormPlusRatio]
  exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ stormPlusRatioRaw_pos hu p k

/-- Upper bound `stormPlusRatio u p t ≤ 1`. -/
theorem stormPlusRatio_le_one (u : ℕ → ℝ) (p : ℝ) (t : ℕ) :
    stormPlusRatio u p t ≤ 1 :=
  (stormPlusRatio_antitone u p (Nat.zero_le t)).trans (stormPlusRatio_zero u p).le

/-- Inverse-sum lower bound for `stormPlusRatio`: for `∀ i, 0 ≤ u i` and `0 ≤ p`,
`(1 + ∑ i ∈ Finset.range t, u i) ^ (-p) ≤ stormPlusRatio u p t`. -/
theorem rpow_neg_one_add_sum_le_stormPlusRatio {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    {p : ℝ} (hp : 0 ≤ p) (t : ℕ) :
    (1 + ∑ i ∈ Finset.range t, u i) ^ (-p) ≤ stormPlusRatio u p t := by
  cases t with
  | zero => simp
  | succ j =>
    rw [stormPlusRatio_succ_eq_stormPlusRatio0 (hu 0) p j]
    exact rpow_neg_one_add_sum_le_stormPlusRatio0 hu hp j

/-- Exact STORM+ inverse ratio-increment bound for `stormPlusRatio`:
if `∀ i, 0 ≤ u i` and `0 < p ≤ 1`, then for every `t : ℕ`,
`0 ≤ (stormPlusRatio u p (t + 1))⁻¹ - (stormPlusRatio u p t)⁻¹ ≤ p`. -/
theorem stormPlusRatio_inv_sub_le {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    0 ≤ (stormPlusRatio u p (t + 1))⁻¹ - (stormPlusRatio u p t)⁻¹ ∧
      (stormPlusRatio u p (t + 1))⁻¹ - (stormPlusRatio u p t)⁻¹ ≤ p := by
  cases t with
  | zero =>
    rw [stormPlusRatio_zero, stormPlusRatio_succ_eq_stormPlusRatio0 (hu 0) p 0,
      stormPlusRatio0_zero_eq_one (hu 0) p, inv_one, sub_self]
    exact ⟨le_rfl, hp0.le⟩
  | succ j =>
    rw [stormPlusRatio_succ_eq_stormPlusRatio0 (hu 0) p (j + 1),
      stormPlusRatio_succ_eq_stormPlusRatio0 (hu 0) p j]
    exact stormPlusRatio0_inv_sub_le hu hp0 hp1 j

/-- Adjacent ratio bound for `stormPlusRatio`: under `∀ i, 0 ≤ u i` and `0 < p ≤ 1`,
`stormPlusRatio u p t / stormPlusRatio u p (t + 1) ≤ 1 + p`. -/
theorem stormPlusRatio_div_succ_le {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℕ) :
    stormPlusRatio u p t / stormPlusRatio u p (t + 1) ≤ 1 + p :=
  div_succ_le_of_inv_sub_le (stormPlusRatio_pos hu p t) (stormPlusRatio_le_one u p t) hp0
    (stormPlusRatio_inv_sub_le hu hp0 hp1 t).2

/-! ### Power-law series and antitone epoch double-sum bounds -/

/-- Logarithmic upper bound on reciprocal arithmetic progressions: for `0 < β` and `T : ℕ`,
`∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β)⁻¹ ≤ 1 + Real.log (1 + β * T) / β`. -/
theorem sum_range_one_add_mul_inv_le {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β)⁻¹ ≤ 1 + Real.log (1 + β * (T : ℝ)) / β := by
  rw [Finset.sum_range_succ']
  have h0 : (1 + ((0 : ℕ) : ℝ) * β)⁻¹ = 1 := by norm_num
  have hlog := sum_range_div_add_partialSum_le_log (c := (1 : ℝ)) one_pos
    (a := fun _ ↦ β) (fun _ ↦ hβ.le) T
  have hsum_lhs :
      ∑ i ∈ Finset.range T, β / (1 + ∑ _j ∈ Finset.range (i + 1), β) =
        β * ∑ i ∈ Finset.range T, (1 + ((i + 1 : ℕ) : ℝ) * β)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
  have hsum_rhs : Real.log (1 + (∑ _j ∈ Finset.range T, β) / 1) = Real.log (1 + β * (T : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_one, mul_comm]
  rw [hsum_lhs, hsum_rhs] at hlog
  have hdiv :
      ∑ i ∈ Finset.range T, (1 + ((i + 1 : ℕ) : ℝ) * β)⁻¹ ≤
        Real.log (1 + β * (T : ℝ)) / β := by
    rw [le_div_iff₀ hβ]
    linarith
  linarith

/-- Tight square-root upper bound on inverse-square-root arithmetic progressions: for `0 < β` and
`T : ℕ`, `∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(1 / 2 : ℝ)) ≤
1 + 2 * (Real.sqrt (1 + (T : ℝ) * β) - 1) / β`. -/
theorem sum_range_one_add_mul_rpow_neg_half_le_sub {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(1 / 2 : ℝ)) ≤
      1 + 2 * (Real.sqrt (1 + (T : ℝ) * β) - 1) / β := by
  rw [Finset.sum_range_succ']
  have h0 : (1 + ((0 : ℕ) : ℝ) * β) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
  have hsqrt := sum_range_div_sqrt_add_partialSum_le_sub (c := (1 : ℝ)) one_pos
    (a := fun _ ↦ β) (fun _ ↦ hβ.le) T
  have hsum_lhs :
      ∑ i ∈ Finset.range T, β / Real.sqrt (1 + ∑ _j ∈ Finset.range (i + 1), β) =
        β * ∑ i ∈ Finset.range T, (1 + ((i + 1 : ℕ) : ℝ) * β) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : 0 ≤ 1 + ((i + 1 : ℕ) : ℝ) * β := by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_neg hpos,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hsum_rhs :
      2 * (Real.sqrt (1 + ∑ _j ∈ Finset.range T, β) - Real.sqrt 1) =
        2 * (Real.sqrt (1 + (T : ℝ) * β) - 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sqrt_one]
  rw [hsum_lhs, hsum_rhs] at hsqrt
  have hdiv :
      ∑ i ∈ Finset.range T, (1 + ((i + 1 : ℕ) : ℝ) * β) ^ (-(1 / 2 : ℝ)) ≤
        2 * (Real.sqrt (1 + (T : ℝ) * β) - 1) / β := by
    rw [le_div_iff₀ hβ]
    linarith
  linarith

/-- Square-root upper bound on inverse-square-root arithmetic progressions: for `0 < β` and
`T : ℕ`, `∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(1 / 2 : ℝ)) ≤
1 + 2 * Real.sqrt ((T : ℝ) / β)`. -/
theorem sum_range_one_add_mul_rpow_neg_half_le {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(1 / 2 : ℝ)) ≤
      1 + 2 * Real.sqrt ((T : ℝ) / β) := by
  have hbase := sum_range_one_add_mul_rpow_neg_half_le_sub hβ T
  have hsq_add : 1 + (T : ℝ) * β ≤ (1 + Real.sqrt ((T : ℝ) * β)) ^ 2 := by
    have h1 : Real.sqrt ((T : ℝ) * β) ^ 2 = (T : ℝ) * β := Real.sq_sqrt (by positivity)
    have h2 : 0 ≤ Real.sqrt ((T : ℝ) * β) := Real.sqrt_nonneg _
    nlinarith
  have hsqrt_le : Real.sqrt (1 + (T : ℝ) * β) ≤ 1 + Real.sqrt ((T : ℝ) * β) := by
    calc Real.sqrt (1 + (T : ℝ) * β)
        ≤ Real.sqrt ((1 + Real.sqrt ((T : ℝ) * β)) ^ 2) := Real.sqrt_le_sqrt hsq_add
      _ = 1 + Real.sqrt ((T : ℝ) * β) := Real.sqrt_sq (by positivity)
  have hsqrt_div : Real.sqrt ((T : ℝ) * β) / β = Real.sqrt ((T : ℝ) / β) := by
    rw [Real.sqrt_div (Nat.cast_nonneg T), Real.sqrt_mul (Nat.cast_nonneg T) β]
    have hβ_eq : β = Real.sqrt β * Real.sqrt β := (Real.mul_self_sqrt hβ.le).symm
    conv_lhs => rhs; rw [hβ_eq]
    exact mul_div_mul_right _ _ (Real.sqrt_pos.mpr hβ).ne'
  have hbound : 2 * (Real.sqrt (1 + (T : ℝ) * β) - 1) / β ≤ 2 * Real.sqrt ((T : ℝ) / β) := by
    calc 2 * (Real.sqrt (1 + (T : ℝ) * β) - 1) / β
        ≤ 2 * Real.sqrt ((T : ℝ) * β) / β :=
          div_le_div_of_nonneg_right (by linarith) hβ.le
      _ = 2 * (Real.sqrt ((T : ℝ) * β) / β) := by ring
      _ = 2 * Real.sqrt ((T : ℝ) / β) := by rw [hsqrt_div]
  linarith

private lemma sub_mul_rpow_neg_le_div {u v p : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (v - u) * v ^ (-p) ≤ (v ^ (1 - p) - u ^ (1 - p)) / (1 - p) := by
  set q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hv : 0 < v := hu.trans_le huv
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := u / v) (p₂ := 1)
    hq0.le (sub_nonneg.mpr hq1) (div_nonneg hu.le hv.le) zero_le_one
    (by ring : q + (1 - q) = 1)
  rw [Real.one_rpow, mul_one] at hamgm
  have harith : q * (u / v) + (1 - q) * 1 = 1 - q * ((v - u) / v) := by
    field_simp [hv.ne']
    ring
  rw [harith] at hamgm
  have hvq_pos : 0 < v ^ q := Real.rpow_pos_of_pos hv q
  have hmul := mul_le_mul_of_nonneg_left hamgm hvq_pos.le
  have hlhs : v ^ q * (u / v) ^ q = u ^ q := by
    rw [← Real.mul_rpow hv.le (div_nonneg hu.le hv.le)]
    congr 1
    field_simp [hv.ne']
  have hv_pow : v ^ q / v = v ^ (-p) := by
    calc v ^ q / v = v ^ q / v ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = v ^ (q - 1) := (Real.rpow_sub hv q 1).symm
      _ = v ^ (-p) := by congr 1; dsimp [q]; ring
  have hrhs : v ^ q * (1 - q * ((v - u) / v)) = v ^ q - q * (v - u) * v ^ (-p) := by
    rw [← hv_pow]
    ring
  rw [hlhs, hrhs] at hmul
  rw [le_div_iff₀ hq0]
  linarith

/-- General fractional-power upper bound on arithmetic-progression inverse powers:
for `0 < β`, `0 < p < 1`, and `T : ℕ`,
`∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-p) ≤
1 + ((1 + (T : ℝ) * β) ^ (1 - p) - 1) / ((1 - p) * β)`. -/
theorem sum_range_one_add_mul_rpow_neg_le {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1)
    (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-p) ≤
      1 + ((1 + (T : ℝ) * β) ^ (1 - p) - 1) / ((1 - p) * β) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Real.one_rpow]
  have hstep : ∀ i ∈ Finset.range T,
      (1 + ((i + 1 : ℕ) : ℝ) * β) ^ (-p) ≤
        ((1 + ((i + 1 : ℕ) : ℝ) * β) ^ (1 - p) - (1 + (i : ℝ) * β) ^ (1 - p)) /
          ((1 - p) * β) := by
    intro i _
    have hu : 0 < 1 + (i : ℝ) * β := by positivity
    have huv : 1 + (i : ℝ) * β ≤ 1 + ((i + 1 : ℕ) : ℝ) * β := by
      push_cast
      nlinarith
    have hbase := sub_mul_rpow_neg_le_div hu huv hp0 hp1
    have hdiff : (1 + ((i + 1 : ℕ) : ℝ) * β) - (1 + (i : ℝ) * β) = β := by
      push_cast
      ring
    rw [hdiff] at hbase
    have hq0 : 0 < 1 - p := sub_pos.mpr hp1
    rw [le_div_iff₀ (mul_pos hq0 hβ)]
    have hmul := (le_div_iff₀ hq0).mp hbase
    linarith
  have hsum := Finset.sum_le_sum hstep
  have htel :
      ∑ i ∈ Finset.range T,
          ((1 + ((i + 1 : ℕ) : ℝ) * β) ^ (1 - p) - (1 + (i : ℝ) * β) ^ (1 - p)) /
            ((1 - p) * β) =
        ((1 + (T : ℝ) * β) ^ (1 - p) - 1) / ((1 - p) * β) := by
    have hdiv_sum :
        ∑ i ∈ Finset.range T,
            ((1 + ((i + 1 : ℕ) : ℝ) * β) ^ (1 - p) - (1 + (i : ℝ) * β) ^ (1 - p)) /
              ((1 - p) * β) =
          (∑ i ∈ Finset.range T,
            ((1 + ((i + 1 : ℕ) : ℝ) * β) ^ (1 - p) - (1 + (i : ℝ) * β) ^ (1 - p))) /
              ((1 - p) * β) := by
      rw [← Finset.sum_div]
    rw [hdiv_sum]
    have hsub := Finset.sum_range_sub (fun i : ℕ ↦ (1 + (i : ℝ) * β) ^ (1 - p)) T
    simp only [Nat.cast_zero, zero_mul, add_zero, Real.one_rpow] at hsub
    rw [hsub]
  linarith

/-- Tight `-(2 / 3)`-power series upper bound: for `0 < β` and `T : ℕ`,
`∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(2 / 3 : ℝ)) ≤
1 + (3 / β) * ((1 + (T : ℝ) * β) ^ (1 / 3 : ℝ) - 1)`. -/
theorem sum_range_one_add_mul_rpow_neg_two_thirds_le_sub {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(2 / 3 : ℝ)) ≤
      1 + (3 / β) * ((1 + (T : ℝ) * β) ^ (1 / 3 : ℝ) - 1) := by
  have h := sum_range_one_add_mul_rpow_neg_le hβ (p := 2 / 3) (by norm_num) (by norm_num) T
  have hnorm2 : 1 - (2 / 3 : ℝ) = 1 / 3 := by norm_num
  have hnorm3 :
      ((1 + (T : ℝ) * β) ^ (1 / 3 : ℝ) - 1) / ((1 / 3 : ℝ) * β) =
        (3 / β) * ((1 + (T : ℝ) * β) ^ (1 / 3 : ℝ) - 1) := by
    field_simp [hβ.ne']
  rwa [hnorm2, hnorm3] at h

private lemma one_add_rpow_one_third_le {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ (1 / 3 : ℝ) ≤ 1 + x ^ (1 / 3 : ℝ) := by
  set y : ℝ := x ^ (1 / 3 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg hx (1 / 3)
  have hy3 : y ^ (3 : ℕ) = x := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hcub : 1 + x ≤ (1 + y) ^ (3 : ℕ) := by
    have hpoly : (1 + y) ^ (3 : ℕ) = 1 + 3 * y + 3 * y ^ 2 + y ^ (3 : ℕ) := by ring
    nlinarith [sq_nonneg y, hpoly]
  have hpow := Real.rpow_le_rpow (by positivity) hcub (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hrhs : ((1 + y) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 1 + y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rwa [hrhs] at hpow

/-- Sharp `-(2 / 3)`-power series upper bound without the constant offset inside the root:
for `0 < β` and `T : ℕ`,
`∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(2 / 3 : ℝ)) ≤
1 + 3 / β * ((T : ℝ) ^ (1 / 3 : ℝ) * β ^ (1 / 3 : ℝ))`. -/
theorem sum_range_one_add_mul_rpow_neg_two_thirds_le_mul {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(2 / 3 : ℝ)) ≤
      1 + 3 / β * ((T : ℝ) ^ (1 / 3 : ℝ) * β ^ (1 / 3 : ℝ)) := by
  have hbase := sum_range_one_add_mul_rpow_neg_two_thirds_le_sub hβ T
  have hle := one_add_rpow_one_third_le (x := (T : ℝ) * β) (by positivity)
  have hmul : ((T : ℝ) * β) ^ (1 / 3 : ℝ) = (T : ℝ) ^ (1 / 3 : ℝ) * β ^ (1 / 3 : ℝ) :=
    Real.mul_rpow (Nat.cast_nonneg T) hβ.le
  have hscaled :
      (3 / β) * ((1 + (T : ℝ) * β) ^ (1 / 3 : ℝ) - 1) ≤
        (3 / β) * ((T : ℝ) ^ (1 / 3 : ℝ) * β ^ (1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- `-(2 / 3)`-power series upper bound: for `0 < β` and `T : ℕ`,
`∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(2 / 3 : ℝ)) ≤
1 + 3 / β * (1 + (T : ℝ) ^ (1 / 3 : ℝ) * β ^ (1 / 3 : ℝ))`. -/
theorem sum_range_one_add_mul_rpow_neg_two_thirds_le {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (1 + (t : ℝ) * β) ^ (-(2 / 3 : ℝ)) ≤
      1 + 3 / β * (1 + (T : ℝ) ^ (1 / 3 : ℝ) * β ^ (1 / 3 : ℝ)) := by
  have hbase := sum_range_one_add_mul_rpow_neg_two_thirds_le_mul hβ T
  have h3b : 0 ≤ 3 / β := by positivity
  linarith

/-- Single-epoch antitone-weighted double-sum reindexing bound: for `q ≥ 1`, `t < (k + 1) * q`,
any nonnegative sequence `x : ℕ → ℝ`, and any nonnegative antitone weight sequence `w : ℕ → ℝ`,
`∑ j ∈ Finset.Icc (k * q) t, w j * (∑ i ∈ Finset.Ico (k * q) j, x i) ≤
(q : ℝ) * ∑ i ∈ Finset.Ico (k * q) t, w i * x i`. -/
theorem sum_epoch_antitone_weighted_double_le {q k t : ℕ} (hq : 1 ≤ q)
    (hhi : t < (k + 1) * q) {w x : ℕ → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_anti : Antitone w) (hx_nonneg : ∀ i, 0 ≤ x i) :
    ∑ j ∈ Finset.Icc (k * q) t, w j * (∑ i ∈ Finset.Ico (k * q) j, x i) ≤
      (q : ℝ) * ∑ i ∈ Finset.Ico (k * q) t, w i * x i := by
  have hterm_le :
      ∑ j ∈ Finset.Icc (k * q) t, w j * (∑ i ∈ Finset.Ico (k * q) j, x i) ≤
        ∑ _j ∈ Finset.Icc (k * q) t, ∑ i ∈ Finset.Ico (k * q) t, w i * x i := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ t := (Finset.mem_Icc.mp hj).2
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hj_le)
        fun i _ _ ↦ mul_nonneg (hw_nonneg i) (hx_nonneg i))
    have hij : i ≤ j := (Finset.mem_Ico.mp hi).2.le
    exact mul_le_mul_of_nonneg_right (hw_anti hij) (hx_nonneg i)
  have hconst :
      ∑ _j ∈ Finset.Icc (k * q) t, ∑ i ∈ Finset.Ico (k * q) t, w i * x i =
        ((Finset.Icc (k * q) t).card : ℝ) * ∑ i ∈ Finset.Ico (k * q) t, w i * x i := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((Finset.Icc (k * q) t).card : ℝ) ≤ (q : ℝ) := by
    have hcard_nat : (Finset.Icc (k * q) t).card ≤ q := by
      rw [Nat.card_Icc]
      have h1 : (k + 1) * q = k * q + q := by ring
      omega
    exact_mod_cast hcard_nat
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico (k * q) t, w i * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (hx_nonneg i)
  exact hterm_le.trans (hconst.le.trans (mul_le_mul_of_nonneg_right hcard_le hsum_nonneg))

/-- Full-horizon antitone-weighted epoch double-sum reindexing bound over `0..T-1`: for `q ≥ 1`,
any nonnegative sequence `x : ℕ → ℝ`, and any nonnegative antitone weight sequence `w : ℕ → ℝ`,
`∑ j ∈ Finset.range T, w j * (∑ i ∈ Finset.Ico (epochStart q j) j, x i) ≤
(q : ℝ) * ∑ i ∈ Finset.range T, w i * x i`. -/
theorem sum_range_epoch_antitone_weighted_double_le {q : ℕ} (hq : 1 ≤ q)
    {w x : ℕ → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_anti : Antitone w)
    (hx_nonneg : ∀ i, 0 ≤ x i) (T : ℕ) :
    ∑ j ∈ Finset.range T, w j * (∑ i ∈ Finset.Ico (epochStart q j) j, x i) ≤
      (q : ℝ) * ∑ i ∈ Finset.range T, w i * x i := by
  have hterm :
      ∑ j ∈ Finset.range T, w j * (∑ i ∈ Finset.Ico (epochStart q j) j, x i) ≤
        ∑ j ∈ Finset.range T, ∑ i ∈ Finset.Ico (epochStart q j) j, w i * x i := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hij : i ≤ j := (Finset.mem_Ico.mp hi).2.le
    exact mul_le_mul_of_nonneg_right (hw_anti hij) (hx_nonneg i)
  have hdouble := sum_range_epoch_double_le hq
    (x := fun i ↦ w i * x i) (fun i ↦ mul_nonneg (hw_nonneg i) (hx_nonneg i)) T
  have hq_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range T, w i * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (hx_nonneg i)
  exact hterm.trans (hdouble.trans (mul_le_mul_of_nonneg_right hq_le hsum_nonneg))

/-! ### Nontrivial positive and sharpness witnesses -/

/-- Concrete `3`-term non-vacuity witness for `stormPlusRatio` at `p = 2 / 3`
(`u = [511, 217, 271, 0, ...]`), exhibiting strict monotonicity `α 3 < α 2 < α 1 = 1`, exact
rational values `64 / 81` and `16 / 25`, and positive inverse increments `17 / 64` and `19 / 64`
strictly inside `(0, 2 / 3]`. -/
private theorem stormPlusRatio_fin3_witness :
    ∃ u : ℕ → ℝ,
      (∀ i, 0 ≤ u i) ∧
      stormPlusRatio u (2 / 3) 3 < stormPlusRatio u (2 / 3) 2 ∧
      stormPlusRatio u (2 / 3) 2 < stormPlusRatio u (2 / 3) 1 ∧
      stormPlusRatio u (2 / 3) 1 = 1 ∧
      stormPlusRatio u (2 / 3) 2 = 64 / 81 ∧
      stormPlusRatio u (2 / 3) 3 = 16 / 25 ∧
      (0 < (stormPlusRatio u (2 / 3) 2)⁻¹ - (stormPlusRatio u (2 / 3) 1)⁻¹ ∧
        (stormPlusRatio u (2 / 3) 2)⁻¹ - (stormPlusRatio u (2 / 3) 1)⁻¹ ≤ 2 / 3) ∧
      (0 < (stormPlusRatio u (2 / 3) 3)⁻¹ - (stormPlusRatio u (2 / 3) 2)⁻¹ ∧
        (stormPlusRatio u (2 / 3) 3)⁻¹ - (stormPlusRatio u (2 / 3) 2)⁻¹ ≤ 2 / 3) := by
  let u : ℕ → ℝ := fun t ↦ if t = 0 then 511 else if t = 1 then 217 else if t = 2 then 271 else 0
  have hu : ∀ i, 0 ≤ u i := by
    intro i
    dsimp [u]
    split_ifs <;> norm_num
  have hraw1 : stormPlusRatioRaw0 u (2 / 3) 1 = 64 / 81 := by
    have hsup1 :
        (Finset.range 2).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero 1)) u = 511 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have hi2 : i < 2 := Finset.mem_range.mp hi
        rcases i with _ | _ | i <;> [simp [u]; norm_num [u]; omega]
      · exact (by simp [u] : (511 : ℝ) ≤ u 0).trans
          (Finset.le_sup' u (Finset.mem_range.mpr (by decide : 0 < 2)))
    have hsum1 : ∑ i ∈ Finset.range 2, u i = 728 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [u]
      norm_num
    rw [stormPlusRatioRaw0_def, hsup1, hsum1]
    have hcube : (1 + (511 : ℝ)) / (1 + 728) = ((8 / 9 : ℝ) ^ (3 : ℕ)) := by norm_num
    rw [hcube, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hraw2 : stormPlusRatioRaw0 u (2 / 3) 2 = 16 / 25 := by
    have hsup2 :
        (Finset.range 3).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero 2)) u = 511 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have hi3 : i < 3 := Finset.mem_range.mp hi
        rcases i with _ | _ | _ | i <;> [simp [u]; norm_num [u]; norm_num [u]; omega]
      · exact (by simp [u] : (511 : ℝ) ≤ u 0).trans
          (Finset.le_sup' u (Finset.mem_range.mpr (by decide : 0 < 3)))
    have hsum2 : ∑ i ∈ Finset.range 3, u i = 999 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [u]
      norm_num
    rw [stormPlusRatioRaw0_def, hsup2, hsum2]
    have hcube : (1 + (511 : ℝ)) / (1 + 999) = ((4 / 5 : ℝ) ^ (3 : ℕ)) := by norm_num
    rw [hcube, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα1 : stormPlusRatio u (2 / 3) 1 = 1 := by
    rw [stormPlusRatio_succ_eq_stormPlusRatio0 (hu 0) (2 / 3) 0,
      stormPlusRatio0_zero_eq_one (hu 0) (2 / 3)]
  have hα2 : stormPlusRatio u (2 / 3) 2 = 64 / 81 := by
    rw [stormPlusRatio_succ, hα1, stormPlusRatioRaw_succ, hraw1]
    norm_num
  have hα3 : stormPlusRatio u (2 / 3) 3 = 16 / 25 := by
    rw [stormPlusRatio_succ, hα2, stormPlusRatioRaw_succ, hraw2]
    norm_num
  refine ⟨u, hu, ?_, ?_, hα1, hα2, hα3, ?_, ?_⟩ <;> simp only [hα1, hα2, hα3] <;> norm_num

/-- Sharpness counterexample showing that strict positivity `0 < lam` in
`log_le_mul_add_abs_log` cannot be relaxed to `lam ≤ 0`. -/
theorem not_log_le_mul_add_abs_log_of_nonpos_lam {lam : ℝ} (hlam : lam ≤ 0) :
    ∃ x : ℝ, 0 < x ∧ lam * x + |Real.log lam| < Real.log x := by
  refine ⟨Real.exp (|Real.log lam| + 1), Real.exp_pos _, ?_⟩
  rw [Real.log_exp]
  have hmul : lam * Real.exp (|Real.log lam| + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlam (Real.exp_pos _).le
  linarith

/-- Sharpness counterexample showing that `α < 1` in `le_max_div_of_le_add_mul_sup` cannot
be relaxed to `α = 1`: with `A t = t` and `ζ = 1`, `A (T + 1) ≤ ζ + 1 * sup_{t ≤ T} A t` holds
for all `T`, yet `A` is unbounded above. -/
theorem not_le_max_div_of_alpha_eq_one :
    ∃ A : ℕ → ℝ,
      (∀ t, 0 ≤ A t) ∧
      ∃ ζ : ℝ, 0 ≤ ζ ∧
        (∀ T : ℕ, A (T + 1) ≤ ζ + 1 * (Finset.range (T + 1)).sup'
          (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) A) ∧
        ∀ B : ℝ, ∃ t : ℕ, B < A t := by
  refine ⟨fun t ↦ (t : ℝ), fun t ↦ Nat.cast_nonneg t, 1, zero_le_one, ?_, ?_⟩
  · intro T
    have hle : (T : ℝ) ≤ (Finset.range (T + 1)).sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) (fun t ↦ (t : ℝ)) :=
      Finset.le_sup' (f := fun t : ℕ ↦ (t : ℝ)) (Finset.mem_range.mpr (Nat.lt_succ_self T))
    push_cast
    linarith
  · intro B
    exact exists_nat_gt B

/-- Sharpness counterexample showing that `p < 1` in `le_rpow_inv_one_sub_of_le_mul_rpow`
cannot be relaxed to `p = 1`: for `a = 2`, `x ≤ 2 * x ^ (1 : ℝ)` holds for arbitrarily large
`x ≥ 0`. -/
theorem not_le_rpow_inv_one_sub_of_p_eq_one :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ B : ℝ, ∃ x : ℝ, 0 ≤ x ∧ x ≤ a * x ^ (1 : ℝ) ∧ B < x := by
  refine ⟨2, by norm_num, fun B ↦ ?_⟩
  refine ⟨max 0 (B + 1), le_max_left _ _, ?_, ?_⟩
  · rw [Real.rpow_one]
    have h0 : 0 ≤ max 0 (B + 1) := le_max_left _ _
    linarith
  · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Sharpness counterexample showing that `p ≤ 1` in `stormPlusRatio_inv_sub_le` is sharp:
at `p = 2` and `u = [7, 7, 0, ...]`, the inverse increment at `t = 1` equals `161 / 64 > 2`. -/
theorem not_stormPlusRatio_inv_sub_le_of_p_gt_one :
    ∃ (u : ℕ → ℝ) (p : ℝ),
      (∀ i, 0 ≤ u i) ∧ 1 < p ∧
        p < (stormPlusRatio u p 2)⁻¹ - (stormPlusRatio u p 1)⁻¹ := by
  let u : ℕ → ℝ := fun t ↦ if t = 0 then 7 else if t = 1 then 7 else 0
  have hu : ∀ i, 0 ≤ u i := by
    intro i
    dsimp [u]
    split_ifs <;> norm_num
  have hraw1 : stormPlusRatioRaw0 u 2 1 = 64 / 225 := by
    have hsup1 :
        (Finset.range 2).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero 1)) u = 7 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have hi2 : i < 2 := Finset.mem_range.mp hi
        rcases i with _ | _ | i <;> [simp [u]; norm_num [u]; omega]
      · exact (by simp [u] : (7 : ℝ) ≤ u 0).trans
          (Finset.le_sup' u (Finset.mem_range.mpr (by decide : 0 < 2)))
    have hsum1 : ∑ i ∈ Finset.range 2, u i = 14 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [u]
      norm_num
    rw [stormPlusRatioRaw0_def, hsup1, hsum1]
    norm_num
  have hα1 : stormPlusRatio u 2 1 = 1 := by
    rw [stormPlusRatio_succ_eq_stormPlusRatio0 (hu 0) 2 0, stormPlusRatio0_zero_eq_one (hu 0) 2]
  have hα2 : stormPlusRatio u 2 2 = 64 / 225 := by
    rw [stormPlusRatio_succ, hα1, stormPlusRatioRaw_succ, hraw1]
    norm_num
  refine ⟨u, 2, hu, by norm_num, ?_⟩
  rw [hα1, hα2]
  norm_num

end PaperLib.Optimization
