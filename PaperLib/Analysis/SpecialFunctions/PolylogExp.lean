/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.Analysis.SpecialFunctions.PolylogIntegral
public import Mathlib.Analysis.Calculus.Taylor

import PaperLib.Analysis.SpecialFunctions.TangentSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Real Exponential-Argument Polylogarithms and Small-Argument Expansions

This module develops the real exponential-argument polylogarithm
`Real.polylogExp α s = (Complex.polylog (α : ℂ) (Complex.exp (-(s : ℂ)))).re` for `α : ℝ`,
`s ≥ 0`: convergent Dirichlet-exponential series on `(0, ∞)`, equivalence with
`Real.boseEinsteinIntegral`, closed forms at `-1, 0, 1`, `s = 0` evaluation via `riemannZeta`,
strict anti-monotonicity, limits as `s → 0⁺` and `s → +∞`, unique inverse `Real.polylogExpInv`,
`C^∞` smoothness on `(0, ∞)` and `C^k` regularity on `[0, ∞)` for `k + 1 < α`, and small-`s`
Taylor, logarithmic integer-weight, and `Real.Gamma (-d) * s ^ d` non-integer singular expansions.

## Main declarations

* Series & values: `Real.polylogExp`, `Real.polylogExp_def`, `Real.ofReal_polylogExp`,
  `Real.riemannZeta_ofReal_im`, `Real.polylogExp_zero_of_one_lt`, `Real.polylogExp_zero_pos`,
  `Real.hasSum_polylogExp`, `Real.summable_polylogExp`, `Real.polylogExp_eq_tsum`,
  `Real.polylogExp_pos`, `Real.polylogExp_nonneg`, `Real.polylogExp_eq_boseEinsteinIntegral`,
  `Real.polylogExp_zero_weight_eq`, `Real.polylogExp_one_eq`, `Real.polylogExp_neg_one_eq`,
  `Real.polylogExp_two_zero`, `Real.polylogExp_four_zero`, `Real.polylogExp_one_log_two`.
* Calculus & inverse: `Real.hasDerivAt_polylogExp`, `Real.differentiableOn_polylogExp_Ioi`,
  `Real.continuousOn_polylogExp_Ioi`, `Real.contDiffOn_polylogExp_Ioi`,
  `Real.iteratedDerivWithin_polylogExp_Ioi`, `Real.iteratedDeriv_polylogExp`,
  `Real.hasDerivWithinAt_polylogExp_zero`, `Real.contDiffOn_polylogExp_Ici_of_lt`,
  `Real.iteratedDerivWithin_polylogExp_zero`, `Real.strictAntiOn_polylogExp_Ioi`,
  `Real.strictAntiOn_polylogExp_Ici`, `Real.tendsto_polylogExp_nhdsWithin_zero_of_one_lt`,
  `Real.continuousWithinAt_polylogExp_zero`, `Real.continuousOn_polylogExp_Ici`,
  `Real.tendsto_polylogExp_nhdsWithin_zero_of_le_one`, `Real.tendsto_polylogExp_div_exp_atTop`,
  `Real.tendsto_polylogExp_atTop`, `Real.polylogExpInv` (with inverse & limit APIs).
* Expansions: `Real.polylogExp_sub_taylor_isLittleO`, `Real.polylogExp_sub_taylor2_isLittleO`,
  `Real.polylogExp_sub_singular_int_harmonic_isBigO`, `Real.polylogExp_sub_singular_int_isBigO`,
  `Real.polylogExp_sub_singular_nonint_isBigO`, `Real.polylogExp_sub_singular_nonint_isLittleO`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Real

/-! ### Definition, Series Representation, and Elementary Values -/

/-- The real exponential-argument polylogarithm
`polylogExp α s = (Complex.polylog (α : ℂ) (Complex.exp (-(s : ℂ)))).re`,
convergent as `∑' n : ℕ, exp (-((n + 1) * s)) / (n + 1) ^ α` for `s > 0` (and `s ≥ 0` when
`1 < α`), and totalized outside. -/
noncomputable def polylogExp (α s : ℝ) : ℝ :=
  (Complex.polylog (α : ℂ) (Complex.exp (-(s : ℂ)))).re

/-- Definitional unfolding of `Real.polylogExp`. -/
theorem polylogExp_def (α s : ℝ) :
    polylogExp α s = (Complex.polylog (α : ℂ) (Complex.exp (-(s : ℂ)))).re := by rfl

private lemma norm_exp_neg_lt_one {s : ℝ} (hs : 0 < s) : ‖Complex.exp (-(s : ℂ))‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr hs

private lemma ofReal_polylogExp_term (α s : ℝ) (n : ℕ) :
    ((Real.exp (-((n + 1 : ℝ) * s)) / (n + 1 : ℝ) ^ α : ℝ) : ℂ) =
      (Complex.exp (-(s : ℂ))) ^ (n + 1) / ((n + 1 : ℂ) ^ (α : ℂ)) := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [Complex.ofReal_div, Complex.ofReal_exp, ← Complex.exp_nat_mul, Complex.ofReal_cpow hn.le]
  push_cast; congr 2; ring

/-- For all real `α` and `s`, the complex-weight polylogarithm at `(α, exp (-s))` is real and
equals `(Real.polylogExp α s : ℂ)`. -/
theorem ofReal_polylogExp (α s : ℝ) :
    (polylogExp α s : ℂ) = Complex.polylog (α : ℂ) (Complex.exp (-(s : ℂ))) := by
  rw [polylogExp_def, Complex.polylog_def]
  refine Complex.ext rfl (Complex.conj_eq_iff_im.mp ?_).symm
  rw [← Complex.conjCLE_apply, ContinuousLinearEquiv.map_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.conjCLE_apply, ← ofReal_polylogExp_term, Complex.conj_ofReal]

/-- For every real `α`, `riemannZeta (α : ℂ)` has imaginary part `0`. -/
theorem riemannZeta_ofReal_im (α : ℝ) : (riemannZeta (α : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [← riemannZeta_conj, Complex.conj_ofReal])

/-- Boundary evaluation at `s = 0` when `1 < α`: `polylogExp α 0 = (riemannZeta (α : ℂ)).re`. -/
theorem polylogExp_zero_of_one_lt {α : ℝ} (hα : 1 < α) :
    polylogExp α 0 = (riemannZeta (α : ℂ)).re := by
  rw [polylogExp_def, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
    Complex.polylog_one_eq_riemannZeta hα]

/-- Positivity at `s = 0` when `1 < α`. -/
theorem polylogExp_zero_pos {α : ℝ} (hα : 1 < α) : 0 < polylogExp α 0 :=
  (polylogExp_zero_of_one_lt hα).symm ▸ riemannZeta_re_pos_of_one_lt hα

/-- Series representation of `Real.polylogExp α s` for `0 < s`. -/
theorem hasSum_polylogExp (α : ℝ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n + 1 : ℝ) * s)) / (n + 1 : ℝ) ^ α) (polylogExp α s) := by
  have h := Complex.reCLM.hasSum (Complex.hasSum_polylog (α : ℂ) (norm_exp_neg_lt_one hs))
  rw [Complex.reCLM_apply, ← polylogExp_def] at h
  exact h.congr_fun fun n ↦ by
    rw [Complex.reCLM_apply, ← ofReal_polylogExp_term, Complex.ofReal_re]

/-- Summability of the Dirichlet-exponential series defining `Real.polylogExp α s` for `0 < s`. -/
theorem summable_polylogExp (α : ℝ) {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℕ ↦ Real.exp (-((n + 1 : ℝ) * s)) / (n + 1 : ℝ) ^ α :=
  (hasSum_polylogExp α hs).summable

/-- `tsum` formula for `Real.polylogExp α s` when `0 < s`. -/
theorem polylogExp_eq_tsum (α : ℝ) {s : ℝ} (hs : 0 < s) :
    polylogExp α s = ∑' n : ℕ, Real.exp (-((n + 1 : ℝ) * s)) / (n + 1 : ℝ) ^ α :=
  (hasSum_polylogExp α hs).tsum_eq.symm

/-- Strict positivity of `Real.polylogExp α s` for all `α : ℝ` and `0 < s`. -/
theorem polylogExp_pos (α : ℝ) {s : ℝ} (hs : 0 < s) : 0 < polylogExp α s :=
  (polylogExp_eq_tsum α hs).symm ▸
    (summable_polylogExp α hs).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

/-- Nonnegativity of `Real.polylogExp α s` for all `α : ℝ` and `0 ≤ s`. -/
theorem polylogExp_nonneg (α : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ polylogExp α s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [polylogExp_def, Complex.ofReal_zero, neg_zero, Complex.exp_zero, Complex.polylog_def]
    simp_rw [show ∀ n : ℕ, (1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (α : ℂ)) =
        (((1 : ℝ) / (n + 1 : ℝ) ^ α : ℝ) : ℂ) from fun n ↦ by
      simpa using (ofReal_polylogExp_term α 0 n).symm]
    by_cases hsum : Summable fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ α
    · rw [(by simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum hsum.hasSum :
        HasSum (fun n : ℕ ↦ (((1 : ℝ) / (n + 1 : ℝ) ^ α : ℝ) : ℂ))
          ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ α : ℝ) : ℂ)).tsum_eq, Complex.ofReal_re]
      exact tsum_nonneg fun _ ↦ by positivity
    · have hc : ¬ Summable fun n : ℕ ↦ (((1 : ℝ) / (n + 1 : ℝ) ^ α : ℝ) : ℂ) := fun hc ↦
        hsum ((Complex.reCLM.summable hc).congr fun n ↦ by simp)
      rw [tsum_eq_zero_of_not_summable hc, Complex.zero_re]
  · exact (polylogExp_pos α hs_pos).le

/-- Coincidence with the real Bose--Einstein integral for `0 < α` and `0 < s`. -/
theorem polylogExp_eq_boseEinsteinIntegral {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    polylogExp α s = boseEinsteinIntegral α (Real.exp (-s)) := by
  rw [polylogExp_def, Complex.polylog_eq_boseEinsteinIntegral (α := (α : ℂ))
      (z := Complex.exp (-(s : ℂ))) (by simpa using hα) (norm_exp_neg_lt_one hs),
    ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.boseEinsteinIntegral_ofReal hα (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)),
    Complex.ofReal_re]

/-- Closed form at weight `0` for `0 < s`: `polylogExp 0 s = exp (-s) / (1 - exp (-s))`. -/
theorem polylogExp_zero_weight_eq {s : ℝ} (hs : 0 < s) :
    polylogExp 0 s = Real.exp (-s) / (1 - Real.exp (-s)) := by
  rw [polylogExp_def, Complex.ofReal_zero,
    Complex.polylog_zero_weight_eq (norm_exp_neg_lt_one hs), ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    Complex.ofReal_re]

/-- Closed form at weight `1` for `0 < s`: `polylogExp 1 s = -Real.log (1 - exp (-s))`. -/
theorem polylogExp_one_eq {s : ℝ} (hs : 0 < s) :
    polylogExp 1 s = -Real.log (1 - Real.exp (-s)) := by
  have hpos : 0 ≤ 1 - Real.exp (-s) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)]
  rw [polylogExp_def, Complex.ofReal_one, Complex.polylog_one_eq (norm_exp_neg_lt_one hs),
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_log hpos, ← Complex.ofReal_neg, Complex.ofReal_re]

/-- Closed form at weight `-1` for `0 < s`:
`polylogExp (-1) s = exp (-s) / (1 - exp (-s)) ^ 2`. -/
theorem polylogExp_neg_one_eq {s : ℝ} (hs : 0 < s) :
    polylogExp (-1) s = Real.exp (-s) / (1 - Real.exp (-s)) ^ 2 := by
  rw [polylogExp_def, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.polylog_neg_one_eq (norm_exp_neg_lt_one hs), ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-- Special value at `α = 2`, `s = 0`: `polylogExp 2 0 = Real.pi ^ 2 / 6`. -/
theorem polylogExp_two_zero : polylogExp 2 0 = Real.pi ^ 2 / 6 := by
  rw [polylogExp_zero_of_one_lt (by norm_num)]; simp [riemannZeta_two, ← Complex.ofReal_pow]

/-- Special value at `α = 4`, `s = 0`: `polylogExp 4 0 = Real.pi ^ 4 / 90`. -/
theorem polylogExp_four_zero : polylogExp 4 0 = Real.pi ^ 4 / 90 := by
  rw [polylogExp_zero_of_one_lt (by norm_num)]; simp [riemannZeta_four, ← Complex.ofReal_pow]

/-- Special value at `α = 1`, `s = Real.log 2`: `polylogExp 1 (Real.log 2) = Real.log 2`. -/
theorem polylogExp_one_log_two : polylogExp 1 (Real.log 2) = Real.log 2 := by
  rw [polylogExp_one_eq (Real.log_pos one_lt_two), Real.exp_neg, Real.exp_log zero_lt_two]
  norm_num; rw [one_div, Real.log_inv, neg_neg]

/-! ### Differentiation and Smoothness -/

/-- For every `α : ℝ` and `0 < s`, `polylogExp α` has derivative `-polylogExp (α - 1) s`
at `s`. -/
theorem hasDerivAt_polylogExp (α : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (polylogExp α) (-polylogExp (α - 1) s) s := by
  have hc := Complex.hasDerivAt_polylog_exp (α : ℂ) (by simpa using hs : (-(s : ℂ)).re < 0)
  have hneg : HasDerivAt (fun x : ℝ ↦ -(x : ℂ)) (-1 : ℂ) s :=
    (Complex.ofRealCLM.hasDerivAt (x := s)).fun_neg.congr_deriv (by simp)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hc.comp s hneg)).congr_deriv ?_
  simp only [Complex.reCLM_apply, mul_neg, mul_one, Complex.neg_re,
    polylogExp_def, Complex.ofReal_sub, Complex.ofReal_one]

/-- Differentiability of `Real.polylogExp α` on `(0, ∞)`. -/
theorem differentiableOn_polylogExp_Ioi (α : ℝ) :
    DifferentiableOn ℝ (polylogExp α) (Set.Ioi 0) :=
  fun _ hs ↦ (hasDerivAt_polylogExp α hs).differentiableAt.differentiableWithinAt

/-- Continuity of `Real.polylogExp α` on `(0, ∞)`. -/
theorem continuousOn_polylogExp_Ioi (α : ℝ) :
    ContinuousOn (polylogExp α) (Set.Ioi 0) :=
  (differentiableOn_polylogExp_Ioi α).continuousOn

/-- Iterated derivative formula within `(0, ∞)` for `Real.polylogExp α`. -/
theorem iteratedDerivWithin_polylogExp_Ioi (α : ℝ) (k : ℕ) :
    ∀ s ∈ Set.Ioi (0 : ℝ),
      iteratedDerivWithin k (polylogExp α) (Set.Ioi 0) s =
        (-1 : ℝ) ^ k * polylogExp (α - k) s := by
  induction k generalizing α with
  | zero => intro s _; simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro s hs; rw [iteratedDerivWithin_succ, derivWithin_congr (ih α) (ih α s hs)]
    have hd : HasDerivWithinAt (fun t ↦ (-1 : ℝ) ^ k * polylogExp (α - k) t)
        ((-1 : ℝ) ^ k * (-polylogExp (α - k - 1) s)) (Set.Ioi 0) s :=
      ((hasDerivAt_polylogExp (α - k) hs).const_mul _).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Ioi 0 s hs), pow_succ, Nat.cast_add, Nat.cast_one,
      sub_add_eq_sub_sub]; ring

/-- Iterated derivative formula at every `s > 0` for `Real.polylogExp α`. -/
theorem iteratedDeriv_polylogExp (α : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (polylogExp α) s = (-1 : ℝ) ^ k * polylogExp (α - k) s := by
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioi hs]
  exact iteratedDerivWithin_polylogExp_Ioi α k s hs

private lemma contDiffOn_nat_polylogExp_Ioi (n : ℕ) :
    ∀ α : ℝ, ContDiffOn ℝ n (polylogExp α) (Set.Ioi 0) := by
  induction n with
  | zero => intro α; exact contDiffOn_zero.mpr (continuousOn_polylogExp_Ioi α)
  | succ n ih =>
    intro α; rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi 0)]
    refine ⟨differentiableOn_polylogExp_Ioi α, fun h ↦ absurd h WithTop.coe_ne_top,
      (ih (α - 1)).neg.congr fun t ht ↦
        (hasDerivAt_polylogExp α ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 t ht)⟩

/-- Smoothness of `Real.polylogExp α` on `(0, ∞)` for every `α : ℝ`. -/
theorem contDiffOn_polylogExp_Ioi (α : ℝ) :
    ContDiffOn ℝ ∞ (polylogExp α) (Set.Ioi 0) :=
  contDiffOn_infty.mpr fun n ↦ contDiffOn_nat_polylogExp_Ioi n α

private lemma zeta_hasSum_real {α : ℝ} (hα : 1 < α) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ α) (riemannZeta (α : ℂ)).re := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hα : 1 < (α : ℂ).re)
  have hsum_real : Summable fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ α := by
    simpa [Nat.cast_add, Nat.cast_one, one_div] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hα)
  have hsum_c : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℂ) ^ (α : ℂ)))
      ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ α : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasSum hsum_real.hasSum).congr_fun fun n ↦ by
      simpa [Complex.ofRealCLM_apply] using (ofReal_polylogExp_term α 0 n).symm
  rw [hz, hsum_c.tsum_eq, Complex.ofReal_re]; exact hsum_real.hasSum

/-- Right-hand limit at `0` for `1 < α`: `polylogExp α s → (riemannZeta (α : ℂ)).re`. -/
theorem tendsto_polylogExp_nhdsWithin_zero_of_one_lt {α : ℝ} (hα : 1 < α) :
    Tendsto (polylogExp α) (𝓝[>] 0) (𝓝 (riemannZeta (α : ℂ)).re) := by
  have hzeta := zeta_hasSum_real hα
  have hlim : Tendsto
      (fun s : ℝ ↦ ∑' n : ℕ, Real.exp (-((n + 1 : ℝ) * s)) / (n + 1 : ℝ) ^ α)
      (𝓝[>] 0) (𝓝 (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ α)) := by
    refine tendsto_tsum_of_dominated_convergence hzeta.summable (fun n ↦ ?_) ?_
    · simpa using ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).div_const _).tendsto 0 |>.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) n
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (by positivity)
  rw [hzeta.tsum_eq] at hlim
  exact hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs; exact (polylogExp_eq_tsum α hs).symm)

/-- Continuity within `[0, ∞)` at `0` for `1 < α`. -/
theorem continuousWithinAt_polylogExp_zero {α : ℝ} (hα : 1 < α) :
    ContinuousWithinAt (polylogExp α) (Set.Ici 0) 0 := by
  rw [show Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) by ext x; simp [le_iff_lt_or_eq, eq_comm],
    continuousWithinAt_insert_self, ContinuousWithinAt, polylogExp_zero_of_one_lt hα]
  exact tendsto_polylogExp_nhdsWithin_zero_of_one_lt hα

/-- Continuity of `Real.polylogExp α` on `[0, ∞)` when `1 < α`. -/
theorem continuousOn_polylogExp_Ici {α : ℝ} (hα : 1 < α) :
    ContinuousOn (polylogExp α) (Set.Ici 0) := fun s hs ↦ by
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
  · exact continuousWithinAt_polylogExp_zero hα
  · exact ((continuousOn_polylogExp_Ioi α).continuousAt
      (isOpen_Ioi.mem_nhds hs_pos)).continuousWithinAt

/-- Right-hand derivative at `0` when `2 < α`:
`HasDerivWithinAt (polylogExp α) (-(riemannZeta (α - 1 : ℂ)).re) (Set.Ici 0) 0`. -/
theorem hasDerivWithinAt_polylogExp_zero {α : ℝ} (hα : 2 < α) :
    HasDerivWithinAt (polylogExp α) (-(riemannZeta (α - 1 : ℂ)).re) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim : Tendsto (fun c : ℝ ↦ -polylogExp (α - 1) c) (𝓝[>] 0)
      (𝓝 (-(riemannZeta (α - 1 : ℂ)).re)) := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using
      (tendsto_polylogExp_nhdsWithin_zero_of_one_lt (by linarith : 1 < α - 1)).neg
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hlim ε hε; refine ⟨δ, hδ, fun s hs_mem hs_dist ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 (Ne.symm hs_mem.2)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (polylogExp α)
    (fun x ↦ -polylogExp (α - 1) x) hs_pos
    ((continuousOn_polylogExp_Ici (by linarith)).mono Set.Icc_subset_Ici_self)
    fun x hx ↦ hasDerivAt_polylogExp α hx.1
  rw [slope_def_field, ← hslope]
  exact hball hc.1 (by
    simpa [Real.dist_eq, abs_of_pos hc.1, abs_of_pos hs_pos] using hc.2.trans (by
      simpa [Real.dist_eq, abs_of_pos hs_pos] using hs_dist))

private lemma contDiffOn_and_iteratedDerivWithin_polylogExp_Ici (k : ℕ) :
    ∀ α : ℝ, (k : ℝ) + 1 < α →
      ContDiffOn ℝ k (polylogExp α) (Set.Ici 0) ∧
      ∀ j ≤ k, iteratedDerivWithin j (polylogExp α) (Set.Ici 0) 0 =
        (-1 : ℝ) ^ j * (riemannZeta ((α - j : ℝ) : ℂ)).re := by
  induction k with
  | zero =>
    intro α hα; have hα1 : 1 < α := by simpa using hα
    exact ⟨contDiffOn_zero.mpr (continuousOn_polylogExp_Ici hα1), fun j hj ↦ by
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      simp [iteratedDerivWithin_zero, polylogExp_zero_of_one_lt hα1]⟩
  | succ k ih =>
    intro α hα; have hα_prev : (k : ℝ) + 1 < α - 1 := by push_cast at hα; linarith
    have hα2 : 2 < α := by have := k.cast_nonneg (α := ℝ); push_cast at hα; linarith
    have hα1 : 1 < α := by linarith
    obtain ⟨hcd_sub, hid_sub⟩ := ih (α - 1) hα_prev
    have hd_within : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (polylogExp α) (-polylogExp (α - 1) s) (Set.Ici 0) s := fun s hs ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
      · simpa [polylogExp_zero_of_one_lt (by linarith : 1 < α - 1)] using
          hasDerivWithinAt_polylogExp_zero hα2
      · exact (hasDerivAt_polylogExp α hs_pos).hasDerivWithinAt
    have hderiv_eq : Set.EqOn (derivWithin (polylogExp α) (Set.Ici 0))
        (-polylogExp (α - 1)) (Set.Ici 0) := fun s hs ↦
      (hd_within s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (polylogExp α) (Set.Ici 0) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
      exact ⟨fun s hs ↦ (hd_within s hs).differentiableWithinAt,
        fun h ↦ absurd h WithTop.coe_ne_top, hcd_sub.neg.congr hderiv_eq⟩
    refine ⟨hcd, fun j hj ↦ ?_⟩
    cases j with
    | zero => simp [iteratedDerivWithin_zero, polylogExp_zero_of_one_lt hα1]
    | succ j =>
      rw [iteratedDerivWithin_succ',
        iteratedDerivWithin_congr hderiv_eq (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl),
        iteratedDerivWithin_neg, hid_sub j (Nat.succ_le_succ_iff.mp hj),
        pow_succ', Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]; ring_nf

/-- `C^k` regularity of `Real.polylogExp α` on `[0, ∞)` whenever `(k : ℝ) + 1 < α`. -/
theorem contDiffOn_polylogExp_Ici_of_lt {k : ℕ} {α : ℝ} (hα : (k : ℝ) + 1 < α) :
    ContDiffOn ℝ k (polylogExp α) (Set.Ici 0) :=
  (contDiffOn_and_iteratedDerivWithin_polylogExp_Ici k α hα).1

/-- Iterated right-hand derivative at `0` whenever `(k : ℝ) + 1 < α`. -/
theorem iteratedDerivWithin_polylogExp_zero {k : ℕ} {α : ℝ} (hα : (k : ℝ) + 1 < α) :
    iteratedDerivWithin k (polylogExp α) (Set.Ici 0) 0 =
      (-1 : ℝ) ^ k * (riemannZeta ((α - k : ℝ) : ℂ)).re :=
  (contDiffOn_and_iteratedDerivWithin_polylogExp_Ici k α hα).2 k le_rfl

/-! ### Monotonicity, Boundary Asymptotics, and Unique Inverse -/

/-- Strict anti-monotonicity of `Real.polylogExp α` on `(0, ∞)` for every `α : ℝ`. -/
theorem strictAntiOn_polylogExp_Ioi (α : ℝ) :
    StrictAntiOn (polylogExp α) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt; rw [polylogExp_eq_tsum α hs₁, polylogExp_eq_tsum α hs₂]
  refine (summable_polylogExp α hs₂).tsum_lt_tsum (fun n ↦ ?_) ?_
    (summable_polylogExp α hs₁) (i := 0)
  · exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [n.cast_nonneg (α := ℝ)]))
      (Real.rpow_nonneg (by positivity) _)
  · refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_)
      (Real.rpow_pos_of_pos (by positivity) _)
    simp only [Nat.cast_zero, zero_add, one_mul]; exact neg_lt_neg hlt

/-- Strict anti-monotonicity of `Real.polylogExp α` on `[0, ∞)` when `1 < α`. -/
theorem strictAntiOn_polylogExp_Ici {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (polylogExp α) (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs₁) with rfl | hs₁_pos
  · have hsum0 := zeta_hasSum_real hα
    rw [polylogExp_zero_of_one_lt hα, ← hsum0.tsum_eq, polylogExp_eq_tsum α hlt]
    refine (summable_polylogExp α hlt).tsum_lt_tsum (fun n ↦ ?_) ?_ hsum0.summable (i := 0)
    · exact div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
        (Real.rpow_nonneg (by positivity) _)
    · simp only [Nat.cast_zero, zero_add, one_mul, Real.one_rpow, div_one]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlt)
  · exact strictAntiOn_polylogExp_Ioi α hs₁_pos (hs₁_pos.trans hlt) hlt

/-- Divergence to `+∞` as `s → 0⁺` for every `α ≤ 1`. -/
theorem tendsto_polylogExp_nhdsWithin_zero_of_le_one {α : ℝ} (hα : α ≤ 1) :
    Tendsto (polylogExp α) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun s : ℝ ↦ polylogExp 1 s) (𝓝[>] 0) atTop := by
    have h0 : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-s)) (𝓝 0) (𝓝 (1 - Real.exp (-0))) :=
      tendsto_const_nhds.sub (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto
    have hsub : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-s)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
           exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))⟩
    exact ((Filter.tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero).comp hsub).congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (polylogExp_one_eq hs).symm)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [polylogExp_eq_tsum 1 hs, polylogExp_eq_tsum α hs]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_polylogExp 1 hs) (summable_polylogExp α hs)
  have hpow : (n + 1 : ℝ) ^ α ≤ (n + 1 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [n.cast_nonneg (α := ℝ)]) hα
  rw [Real.rpow_one] at hpow ⊢
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow

/-- Exponential asymptotic as `s → +∞`: `polylogExp α s / exp (-s) → 1` for all `α : ℝ`. -/
theorem tendsto_polylogExp_div_exp_atTop (α : ℝ) :
    Tendsto (fun s ↦ polylogExp α s / Real.exp (-s)) atTop (𝓝 1) := by
  let C := ∑' n : ℕ, Real.exp (-(n : ℝ)) / (n + 2 : ℝ) ^ α
  have hC_sum : Summable fun n : ℕ ↦ Real.exp (-(n : ℝ)) / (n + 2 : ℝ) ^ α :=
    ((summable_nat_add_iff 1).2 ((summable_polylogExp α zero_lt_one).mul_left (Real.exp 2))).congr
      fun n ↦ by
        rw [← mul_div_assoc, ← Real.exp_add]; congr 1 <;> [congr 1; skip] <;> (push_cast; ring_nf)
  have hbound : ∀ᶠ s in atTop,
      (1 : ℝ) ≤ polylogExp α s / Real.exp (-s) ∧
        polylogExp α s / Real.exp (-s) ≤ 1 + C * Real.exp (-s) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hsum_div : HasSum (fun n : ℕ ↦ Real.exp (-((n : ℝ) * s)) / (n + 1 : ℝ) ^ α)
        (polylogExp α s / Real.exp (-s)) :=
      ((hasSum_polylogExp α (zero_lt_one.trans_le hs1)).div_const (Real.exp (-s))).congr_fun
        fun n ↦ by
          rw [div_div, div_eq_div_iff (by positivity) (by positivity), mul_left_comm,
            show Real.exp (-((n : ℝ) * s)) * Real.exp (-s) =
              Real.exp (-((n + 1 : ℝ) * s)) by rw [← Real.exp_add]; congr 1; ring, mul_comm]
    have hsum_shift :
        HasSum (fun n : ℕ ↦ Real.exp (-(((n + 1 : ℕ) : ℝ) * s)) / ((n + 1 : ℕ) + 1 : ℝ) ^ α)
          (polylogExp α s / Real.exp (-s) - 1) := by
      simpa using (hasSum_nat_add_iff' 1).2 hsum_div
    have hle_term : ∀ n : ℕ,
        Real.exp (-(((n + 1 : ℕ) : ℝ) * s)) / ((n + 1 : ℕ) + 1 : ℝ) ^ α ≤
          Real.exp (-s) * (Real.exp (-(n : ℝ)) / (n + 2 : ℝ) ^ α) := fun n ↦ by
      rw [show Real.exp (-(((n + 1 : ℕ) : ℝ) * s)) = Real.exp (-s) * Real.exp (-((n : ℝ) * s)) by
          rw [← Real.exp_add]; congr 1; push_cast; ring,
        show (((n + 1 : ℕ) : ℝ) + 1) = (n + 2 : ℝ) by push_cast; ring, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [n.cast_nonneg (α := ℝ)])) (by positivity))
        (Real.exp_pos _).le
    have hnn : 0 ≤ ∑' n : ℕ,
        Real.exp (-(((n + 1 : ℕ) : ℝ) * s)) / ((n + 1 : ℕ) + 1 : ℝ) ^ α :=
      tsum_nonneg fun _ ↦ by positivity
    have hle := Summable.tsum_le_tsum hle_term hsum_shift.summable (hC_sum.mul_left _)
    rw [hsum_shift.tsum_eq] at hnn hle; rw [tsum_mul_left] at hle
    exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := C)).mul Real.tendsto_exp_neg_atTop_nhds_zero))
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Decay to `0` as `s → +∞`: `polylogExp α s → 0` for every `α : ℝ`. -/
theorem tendsto_polylogExp_atTop (α : ℝ) : Tendsto (polylogExp α) atTop (𝓝 0) :=
  ((by simpa using (tendsto_polylogExp_div_exp_atTop α).mul Real.tendsto_exp_neg_atTop_nhds_zero :
      Tendsto (fun s : ℝ ↦ (polylogExp α s / Real.exp (-s)) * Real.exp (-s)) atTop (𝓝 0))).congr
    fun s ↦ div_mul_cancel₀ _ (Real.exp_pos _).ne'

/-- The unique inverse of `Real.polylogExp α` on `(0, ∞)`: defined for `y` in the range of
`polylogExp α` on `(0, ∞)` (namely `(0, (riemannZeta α).re)` when `1 < α`, and `(0, ∞)` when
`α ≤ 1`), and totalized to `0` outside. -/
noncomputable def polylogExpInv (α y : ℝ) : ℝ := by
  classical
  exact if h : ∃ s ∈ Set.Ioi (0 : ℝ), polylogExp α s = y then h.choose else 0

private lemma polylogExpInv_eq_choose {α y : ℝ} (h : ∃ s ∈ Set.Ioi (0 : ℝ), polylogExp α s = y) :
    polylogExpInv α y = h.choose := by
  classical
  change (if h' : ∃ s ∈ Set.Ioi (0 : ℝ), polylogExp α s = y then h'.choose else 0) = h.choose
  split_ifs; rfl

private lemma polylogExpInv_eq_zero_of_not_exists {α y : ℝ}
    (h : ¬ ∃ s ∈ Set.Ioi (0 : ℝ), polylogExp α s = y) : polylogExpInv α y = 0 := by
  classical
  change (if h' : ∃ s ∈ Set.Ioi (0 : ℝ), polylogExp α s = y then h'.choose else 0) = 0
  split_ifs; rfl

private lemma exists_polylogExp_eq_of_lt {α y : ℝ} (hy0 : 0 < y)
    (h_above : ∃ a ∈ Set.Ioi (0 : ℝ), y < polylogExp α a) :
    ∃ s ∈ Set.Ioi (0 : ℝ), polylogExp α s = y := by
  obtain ⟨a, ha0, ha_gt⟩ := h_above
  obtain ⟨b, hb_lt, hba⟩ := ((tendsto_polylogExp_atTop α).eventually
    (Iio_mem_nhds hy0)).and (eventually_ge_atTop a) |>.exists
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hba
    ((continuousOn_polylogExp_Ioi α).mono fun _ hx ↦ lt_of_lt_of_le ha0 hx.1)
    ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨s, lt_of_lt_of_le ha0 hs_mem.1, hs_eq⟩

private lemma exists_polylogExp_eq_of_one_lt {α y : ℝ} (hα : 1 < α)
    (hy0 : 0 < y) (hyz : y < (riemannZeta (α : ℂ)).re) :
    ∃ s ∈ Set.Ioi (0 : ℝ), polylogExp α s = y :=
  exists_polylogExp_eq_of_lt hy0 <| by
    obtain ⟨a, ha_gt, ha0⟩ := ((tendsto_polylogExp_nhdsWithin_zero_of_one_lt hα).eventually
      (Ioi_mem_nhds hyz)).and self_mem_nhdsWithin |>.exists
    exact ⟨a, ha0, ha_gt⟩

private lemma exists_polylogExp_eq_of_le_one {α y : ℝ} (hα : α ≤ 1) (hy0 : 0 < y) :
    ∃ s ∈ Set.Ioi (0 : ℝ), polylogExp α s = y :=
  exists_polylogExp_eq_of_lt hy0 <| by
    obtain ⟨a, ha_gt, ha0⟩ := ((tendsto_polylogExp_nhdsWithin_zero_of_le_one hα).eventually
      (eventually_gt_atTop y)).and self_mem_nhdsWithin |>.exists
    exact ⟨a, ha0, ha_gt⟩

/-- Right inverse identity for `1 < α` and `y ∈ (0, (riemannZeta α).re)`. -/
@[simp] theorem polylogExp_polylogExpInv_of_one_lt {α y : ℝ} (hα : 1 < α)
    (hy0 : 0 < y) (hyz : y < (riemannZeta (α : ℂ)).re) :
    polylogExp α (polylogExpInv α y) = y :=
  let hex := exists_polylogExp_eq_of_one_lt hα hy0 hyz
  (polylogExpInv_eq_choose hex).symm ▸ hex.choose_spec.2

/-- Right inverse identity for `α ≤ 1` and `y > 0`. -/
@[simp] theorem polylogExp_polylogExpInv_of_le_one {α y : ℝ} (hα : α ≤ 1) (hy0 : 0 < y) :
    polylogExp α (polylogExpInv α y) = y :=
  let hex := exists_polylogExp_eq_of_le_one hα hy0
  (polylogExpInv_eq_choose hex).symm ▸ hex.choose_spec.2

/-- Left inverse identity on `(0, ∞)` for every `α : ℝ`. -/
@[simp] theorem polylogExpInv_polylogExp (α : ℝ) {s : ℝ} (hs : 0 < s) :
    polylogExpInv α (polylogExp α s) = s := by
  have hex : ∃ t ∈ Set.Ioi (0 : ℝ), polylogExp α t = polylogExp α s := ⟨s, hs, rfl⟩
  rw [polylogExpInv_eq_choose hex]
  exact (strictAntiOn_polylogExp_Ioi α).injOn hex.choose_spec.1 hs hex.choose_spec.2

/-- Positivity of `Real.polylogExpInv α y` for `1 < α` and `y ∈ (0, (riemannZeta α).re)`. -/
theorem polylogExpInv_pos_of_one_lt {α y : ℝ} (hα : 1 < α)
    (hy0 : 0 < y) (hyz : y < (riemannZeta (α : ℂ)).re) : 0 < polylogExpInv α y :=
  let hex := exists_polylogExp_eq_of_one_lt hα hy0 hyz
  (polylogExpInv_eq_choose hex).symm ▸ hex.choose_spec.1

/-- Positivity of `Real.polylogExpInv α y` for `α ≤ 1` and `y > 0`. -/
theorem polylogExpInv_pos_of_le_one {α y : ℝ} (hα : α ≤ 1) (hy0 : 0 < y) :
    0 < polylogExpInv α y :=
  let hex := exists_polylogExp_eq_of_le_one hα hy0
  (polylogExpInv_eq_choose hex).symm ▸ hex.choose_spec.1

/-- Characterization of `polylogExpInv α y = s` for every `s > 0`. -/
theorem polylogExpInv_eq_iff {α y s : ℝ} (hs : 0 < s) :
    polylogExpInv α y = s ↔ polylogExp α s = y :=
  ⟨fun h ↦ by
    by_cases hex : ∃ t ∈ Set.Ioi (0 : ℝ), polylogExp α t = y
    · rw [polylogExpInv_eq_choose hex] at h; subst h; exact hex.choose_spec.2
    · rw [polylogExpInv_eq_zero_of_not_exists hex] at h; linarith,
   fun h ↦ h ▸ polylogExpInv_polylogExp α hs⟩

/-- Totalization to `0` for `y ≤ 0`. -/
theorem polylogExpInv_eq_zero_of_nonpos (α : ℝ) {y : ℝ} (hy : y ≤ 0) :
    polylogExpInv α y = 0 :=
  polylogExpInv_eq_zero_of_not_exists fun ⟨_, hs, h⟩ ↦ by linarith [polylogExp_pos α hs]

/-- Totalization to `0` for `(riemannZeta (α : ℂ)).re ≤ y` when `1 < α`. -/
theorem polylogExpInv_eq_zero_of_zeta_le {α y : ℝ} (hα : 1 < α)
    (hy : (riemannZeta (α : ℂ)).re ≤ y) : polylogExpInv α y = 0 :=
  polylogExpInv_eq_zero_of_not_exists fun ⟨s, hs, h⟩ ↦ by
    have hlt := strictAntiOn_polylogExp_Ici hα (Set.mem_Ici.mpr le_rfl)
      (Set.Ioi_subset_Ici_self hs) hs
    rw [polylogExp_zero_of_one_lt hα, h] at hlt; linarith

private lemma strictAntiOn_polylogExpInv_aux {α : ℝ} {U : Set ℝ}
    (hpos : ∀ y ∈ U, 0 < polylogExpInv α y)
    (hinv : ∀ y ∈ U, polylogExp α (polylogExpInv α y) = y) :
    StrictAntiOn (polylogExpInv α) U := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have := congrArg (polylogExp α) heq; rw [hinv y₁ hy₁, hinv y₂ hy₂] at this; linarith
  · have := strictAntiOn_polylogExp_Ioi α (hpos y₁ hy₁) (hpos y₂ hy₂) hgt
    rw [hinv y₁ hy₁, hinv y₂ hy₂] at this; linarith

/-- Strict anti-monotonicity of `Real.polylogExpInv α` on `(0, (riemannZeta α).re)`
for `1 < α`. -/
theorem strictAntiOn_polylogExpInv_of_one_lt {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (polylogExpInv α) (Set.Ioo 0 (riemannZeta (α : ℂ)).re) :=
  strictAntiOn_polylogExpInv_aux (fun _ hy ↦ polylogExpInv_pos_of_one_lt hα hy.1 hy.2)
    (fun _ hy ↦ polylogExp_polylogExpInv_of_one_lt hα hy.1 hy.2)

/-- Strict anti-monotonicity of `Real.polylogExpInv α` on `(0, ∞)` for `α ≤ 1`. -/
theorem strictAntiOn_polylogExpInv_of_le_one {α : ℝ} (hα : α ≤ 1) :
    StrictAntiOn (polylogExpInv α) (Set.Ioi 0) :=
  strictAntiOn_polylogExpInv_aux (fun _ hy ↦ polylogExpInv_pos_of_le_one hα hy)
    (fun _ hy ↦ polylogExp_polylogExpInv_of_le_one hα hy)

private lemma continuousOn_polylogExpInv_aux {α : ℝ} {U : Set ℝ}
    (hpos : ∀ y ∈ U, 0 < polylogExpInv α y)
    (hinv : ∀ y ∈ U, polylogExp α (polylogExpInv α y) = y)
    (hanti : StrictAntiOn (polylogExpInv α) U)
    (him : ∀ s : ℝ, 0 < s → polylogExp α s ∈ U) :
    ContinuousOn (polylogExpInv α) U := by
  intro y₀ hy₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let s₀ := polylogExpInv α y₀; have hs₀ : 0 < s₀ := hpos y₀ hy₀
  let δ₁ := min (s₀ / 2) (ε / 2)
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hs₀) (half_pos hε)
  have hs_lo : 0 < s₀ - δ₁ := by dsimp [δ₁]; linarith [min_le_left (s₀ / 2) (ε / 2)]
  have hs_hi : 0 < s₀ + δ₁ := add_pos hs₀ hδ₁
  let y₁ := polylogExp α (s₀ + δ₁); let y₂ := polylogExp α (s₀ - δ₁)
  have hy₁ : y₁ < y₀ :=
    hinv y₀ hy₀ ▸ strictAntiOn_polylogExp_Ioi α hs₀ hs_hi (lt_add_of_pos_right s₀ hδ₁)
  have hy₂ : y₀ < y₂ := hinv y₀ hy₀ ▸ strictAntiOn_polylogExp_Ioi α hs_lo hs₀ (sub_lt_self s₀ hδ₁)
  refine ⟨min (y₀ - y₁) (y₂ - y₀), lt_min (sub_pos.mpr hy₁) (sub_pos.mpr hy₂),
    fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢; have ha := abs_lt.mp hdist
  have hlo : s₀ - δ₁ < polylogExpInv α y := polylogExpInv_polylogExp α hs_lo ▸
    hanti hy (him _ hs_lo) (by linarith [min_le_right (y₀ - y₁) (y₂ - y₀)])
  have hhi : polylogExpInv α y < s₀ + δ₁ := polylogExpInv_polylogExp α hs_hi ▸
    hanti (him _ hs_hi) hy (by linarith [min_le_left (y₀ - y₁) (y₂ - y₀)])
  exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le
    ((min_le_right (s₀ / 2) (ε / 2)).trans (by linarith))

/-- Continuity of `Real.polylogExpInv α` on `(0, (riemannZeta α).re)` for `1 < α`. -/
theorem continuousOn_polylogExpInv_of_one_lt {α : ℝ} (hα : 1 < α) :
    ContinuousOn (polylogExpInv α) (Set.Ioo 0 (riemannZeta (α : ℂ)).re) :=
  continuousOn_polylogExpInv_aux (fun _ hy ↦ polylogExpInv_pos_of_one_lt hα hy.1 hy.2)
    (fun _ hy ↦ polylogExp_polylogExpInv_of_one_lt hα hy.1 hy.2)
    (strictAntiOn_polylogExpInv_of_one_lt hα) fun s hs ↦ ⟨polylogExp_pos α hs, by
      have := strictAntiOn_polylogExp_Ici hα (Set.mem_Ici.mpr le_rfl)
        (Set.Ioi_subset_Ici_self hs) hs
      rwa [polylogExp_zero_of_one_lt hα] at this⟩

/-- Continuity of `Real.polylogExpInv α` on `(0, ∞)` for `α ≤ 1`. -/
theorem continuousOn_polylogExpInv_of_le_one {α : ℝ} (hα : α ≤ 1) :
    ContinuousOn (polylogExpInv α) (Set.Ioi 0) :=
  continuousOn_polylogExpInv_aux (fun _ hy ↦ polylogExpInv_pos_of_le_one hα hy)
    (fun _ hy ↦ polylogExp_polylogExpInv_of_le_one hα hy)
    (strictAntiOn_polylogExpInv_of_le_one hα) fun _ hs ↦ polylogExp_pos α hs

/-- For `1 < α`, `polylogExpInv α y → 0` as `y ↗ (riemannZeta α).re`. -/
theorem tendsto_polylogExpInv_zeta {α : ℝ} (hα : 1 < α) :
    Tendsto (polylogExpInv α) (𝓝[<] (riemannZeta (α : ℂ)).re) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have hy₀_lt : polylogExp α ε < (riemannZeta (α : ℂ)).re := by
    simpa [polylogExp_zero_of_one_lt hα] using
      strictAntiOn_polylogExp_Ici hα (Set.mem_Ici.mpr le_rfl) (Set.Ioi_subset_Ici_self hε) hε
  refine ⟨(riemannZeta (α : ℂ)).re - polylogExp α ε, sub_pos.mpr hy₀_lt, fun y hy hdist ↦ ?_⟩
  have hy_gt : polylogExp α ε < y := by
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hdist)).1]
  have hy_pos : 0 < y := (polylogExp_pos α hε).trans hy_gt
  have hlt_eps : polylogExpInv α y < ε := by
    rw [← polylogExpInv_polylogExp α hε]
    exact strictAntiOn_polylogExpInv_of_one_lt hα ⟨polylogExp_pos α hε, hy₀_lt⟩ ⟨hy_pos, hy⟩ hy_gt
  simpa [Real.dist_eq, abs_of_pos (polylogExpInv_pos_of_one_lt hα hy_pos hy)] using hlt_eps

private lemma polylogExp_polylogExpInv_eventually (α : ℝ) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), polylogExp α (polylogExpInv α y) = y := by
  rcases le_or_gt α 1 with hα | hα
  · filter_upwards [self_mem_nhdsWithin] with y hy; exact polylogExp_polylogExpInv_of_le_one hα hy
  · filter_upwards [Ioo_mem_nhdsGT (riemannZeta_re_pos_of_one_lt hα)] with y hy
    exact polylogExp_polylogExpInv_of_one_lt hα hy.1 hy.2

private lemma tendsto_polylogExpInv_nhdsGT_zero_atTop (α : ℝ) :
    Tendsto (polylogExpInv α) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let M' := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [Ioo_mem_nhdsGT (polylogExp_pos α hM'),
    polylogExp_polylogExpInv_eventually α] with y hy heq
  have hs_pos : 0 < polylogExpInv α y := by
    rcases le_or_gt α 1 with hα | hα
    · exact polylogExpInv_pos_of_le_one hα hy.1
    · refine polylogExpInv_pos_of_one_lt hα hy.1 (hy.2.trans ?_)
      simpa [polylogExp_zero_of_one_lt hα] using
        strictAntiOn_polylogExp_Ici hα (Set.mem_Ici.mpr le_rfl) (Set.Ioi_subset_Ici_self hM') hM'
  have hlt_inv : M' < polylogExpInv α y := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h, heq] at hy; exact hy.2.false
    · have hmono := strictAntiOn_polylogExp_Ioi α hs_pos hM' h; rw [heq] at hmono; linarith [hy.2]
  exact (le_max_left M 1).trans hlt_inv.le

/-- Logarithmic asymptotic as `y → 0⁺`: `polylogExpInv α y / (-Real.log y) → 1`. -/
theorem tendsto_polylogExpInv_zero (α : ℝ) :
    Tendsto (fun y ↦ polylogExpInv α y / (-Real.log y)) (𝓝[>] 0) (𝓝 1) := by
  have hsum_zero : Tendsto (fun y ↦ polylogExpInv α y + Real.log y) (𝓝[>] 0) (𝓝 0) := by
    have hlog1 : Tendsto (fun s : ℝ ↦ Real.log (polylogExp α s / Real.exp (-s))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_polylogExp_div_exp_atTop α)
    refine (hlog1.comp (tendsto_polylogExpInv_nhdsGT_zero_atTop α)).congr' ?_
    filter_upwards [polylogExp_polylogExpInv_eventually α,
      (tendsto_polylogExpInv_nhdsGT_zero_atTop α).eventually_gt_atTop 0] with y heq hs_pos
    rw [Function.comp_apply, Real.log_div (polylogExp_pos α hs_pos).ne' (Real.exp_pos _).ne',
      Real.log_exp, heq, sub_neg_eq_add, add_comm]
  refine (by simpa using tendsto_const_nhds.add (hsum_zero.div_atTop
    (Filter.tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero)) :
    Tendsto (fun y ↦ 1 + (polylogExpInv α y + Real.log y) / (-Real.log y))
      (𝓝[>] 0) (𝓝 1)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
  have hlog_ne : Real.log y ≠ 0 := (Real.log_neg hy.1 hy.2).ne
  field_simp [hlog_ne]; ring

/-- Special value at `α = 1`: `polylogExpInv 1 (Real.log 2) = Real.log 2`. -/
theorem polylogExpInv_one_log_two : polylogExpInv 1 (Real.log 2) = Real.log 2 :=
  (polylogExpInv_eq_iff (Real.log_pos one_lt_two)).2 polylogExp_one_log_two

/-! ### Small-Argument Taylor and Singular Expansions -/

/-- General `C^k` Taylor expansion at `0⁺` for `(k : ℝ) + 1 < α`:
`polylogExp α s = ∑ j ≤ k, ((-1)^j / j!) * (riemannZeta (α - j)).re * s^j + o(s^k)`. -/
theorem polylogExp_sub_taylor_isLittleO {k : ℕ} {α : ℝ} (hα : (k : ℝ) + 1 < α) :
    (fun s ↦ polylogExp α s - ∑ j ∈ Finset.range (k + 1),
      ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * (riemannZeta ((α - j : ℝ) : ℂ)).re * s ^ j)
      =o[𝓝[>] 0] (fun s ↦ s ^ k) := by
  have ht := (taylor_isLittleO (convex_Ici (0 : ℝ)) (Set.mem_Ici.mpr le_rfl)
    (contDiffOn_polylogExp_Ici_of_lt hα)).mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  refine ht.congr' ?_ (Eventually.of_forall fun s ↦ by simp)
  filter_upwards with s; rw [taylor_within_apply]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hαj : (j : ℝ) + 1 < α := by
    have := Nat.cast_le (α := ℝ).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)); linarith
  rw [iteratedDerivWithin_polylogExp_zero hαj, smul_eq_mul, sub_zero]; ring

/-- Second-order Taylor expansion at `0⁺` for `3 < α`:
`polylogExp α s = ζ(α) - ζ(α - 1) s + (1 / 2) ζ(α - 2) s^2 + o(s^2)`. -/
theorem polylogExp_sub_taylor2_isLittleO {α : ℝ} (hα : 3 < α) :
    (fun s ↦ polylogExp α s - ((riemannZeta (α : ℂ)).re -
      (riemannZeta (α - 1 : ℂ)).re * s + (1 / 2) * (riemannZeta (α - 2 : ℂ)).re * s ^ 2))
      =o[𝓝[>] 0] (fun s ↦ s ^ 2) := by
  refine (polylogExp_sub_taylor_isLittleO (k := 2) (α := α) (by norm_num; linarith)).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with s; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.cast_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    mul_one, pow_one, Nat.factorial_one, one_div, Nat.cast_ofNat, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat]; norm_num [Nat.factorial]; ring

private noncomputable def intPoly (d : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range d,
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (riemannZeta ((d + 1 - k : ℕ) : ℂ)).re * s ^ k

private lemma continuous_intPoly (d : ℕ) : Continuous (intPoly d) := by unfold intPoly; fun_prop

private noncomputable def intLogTerm (d : ℕ) (s : ℝ) : ℝ :=
  ((-1 : ℝ) ^ (d + 1) / (d.factorial : ℝ)) * s ^ d *
    (Real.log s - ∑ j ∈ Finset.range d, ((j + 1 : ℝ))⁻¹)

private lemma hasDerivAt_intPoly_succ (d : ℕ) (t : ℝ) :
    HasDerivAt (intPoly (d + 1)) (-intPoly d t) t := by
  have hsum : intPoly (d + 1) = fun x ↦ (riemannZeta ((d + 2 : ℕ) : ℂ)).re +
      ∑ k ∈ Finset.range d, ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (riemannZeta ((d + 1 - k : ℕ) : ℂ)).re * x ^ (k + 1) := by
    ext x; unfold intPoly; rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_zero,
      one_mul, mul_one]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show d + 1 + 1 - (k + 1) = d + 1 - k by omega]
  rw [hsum]
  refine ((hasDerivAt_const t _).fun_add (HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_pow (k + 1) t).const_mul _)).congr_deriv ?_
  rw [zero_add]; unfold intPoly; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    show ((k : ℝ) + 1) ≠ 0 by positivity]
  simp only [Nat.add_sub_cancel]

private lemma hasDerivAt_intLogTerm_succ (d : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (intLogTerm (d + 1)) (-intLogTerm d t) t := by
  let H := ∑ j ∈ Finset.range d, ((j + 1 : ℝ))⁻¹
  let H' := ∑ j ∈ Finset.range (d + 1), ((j + 1 : ℝ))⁻¹
  have hH' : H' = H + ((d + 1 : ℝ))⁻¹ := by dsimp [H', H]; rw [Finset.sum_range_succ]
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (d + 1)) ((d + 1 : ℝ) * t ^ d) t := by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (d + 1) t
  have hprod := (hpow.mul ((Real.hasDerivAt_log ht.ne').sub_const H')).const_mul
    ((-1 : ℝ) ^ (d + 2) / ((d + 1).factorial : ℝ))
  rw [show intLogTerm (d + 1) = fun x ↦
      ((-1 : ℝ) ^ (d + 2) / ((d + 1).factorial : ℝ)) * (x ^ (d + 1) * (Real.log x - H')) by
    ext x; unfold intLogTerm; dsimp [H']; ring]
  refine hprod.congr_deriv ?_; unfold intLogTerm
  change ((-1 : ℝ) ^ (d + 2) / ((d + 1).factorial : ℝ)) *
      ((d + 1 : ℝ) * t ^ d * (Real.log t - H') + t ^ (d + 1) * t⁻¹) =
    -((-1 : ℝ) ^ (d + 1) / (d.factorial : ℝ) * t ^ d * (Real.log t - H))
  rw [hH', pow_succ t d, mul_assoc (t ^ d) t t⁻¹, mul_inv_cancel₀ ht.ne', mul_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ' (-1 : ℝ) (d + 1)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d),
    show ((d : ℝ) + 1) ≠ 0 by positivity]
  ring

private lemma exp_neg_le_one_sub_add_half_sq {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt φ (-1 + x + Real.exp (-x)) x := fun x ↦
    ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_add
      ((hasDerivAt_pow 2 x).div_const 2)).fun_sub
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)).congr_deriv (by ring)
  have h0 : φ 0 ≤ φ s := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x _ ↦ by
      rw [(hderiv x).deriv]; linarith [Real.add_one_le_exp (-x)])
    (Set.mem_Ici.mpr le_rfl) hs hs
  dsimp [φ] at h0; norm_num at h0; linarith

private lemma polylogExp_one_add_log_isBigO :
    (fun s ↦ polylogExp 1 s - (-Real.log s)) =O[𝓝[>] 0] (fun s ↦ s) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hs0 : 0 < s := hs.1; rw [polylogExp_one_eq hs0]
  let q := (1 - Real.exp (-s)) / s
  have hq_pos : 0 < q := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs0))) hs0
  have hq_le1 : q ≤ 1 := (div_le_one hs0).mpr (by linarith [Real.add_one_le_exp (-s)])
  have hq_ge : 1 - s / 2 ≤ q :=
    (le_div_iff₀ hs0).mpr (by linarith [exp_neg_le_one_sub_add_half_sq hs0.le])
  have hlog_eq : -Real.log (1 - Real.exp (-s)) - (-Real.log s) = -Real.log q := by
    rw [show 1 - Real.exp (-s) = s * q by dsimp [q]; field_simp [hs0.ne'],
      Real.log_mul hs0.ne' hq_pos.ne']; ring
  have hneg_log_le : -Real.log q ≤ s := by
    have h1 := Real.one_sub_inv_le_log_of_pos hq_pos
    have h3 : q⁻¹ - 1 = (1 - q) / q := by field_simp [hq_pos.ne']
    have h4 : (1 - q) / q ≤ (s / 2) / (1 / 2) :=
      div_le_div₀ (by linarith) (by linarith) (by norm_num) (by linarith [hs.2])
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hlog_eq,
    abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le1)), abs_of_pos hs0, one_mul]
  exact hneg_log_le

private lemma norm_integral_le_pow {f : ℝ → ℝ} {a b C : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C) (hint : IntervalIntegrable f volume a b)
    (hbd : ∀ t ∈ Set.Ioc a b, |f t| ≤ C * t ^ m) :
    ‖∫ t in a..b, f t‖ ≤ C / (m + 1 : ℝ) * b ^ (m + 1) := by
  have h2 : ∫ t in a..b, ‖f t‖ ≤ ∫ t in a..b, C * t ^ m := by
    refine intervalIntegral.integral_mono_ae_restrict hab hint.norm
      ((continuous_const.mul (continuous_pow m)).intervalIntegrable a b) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ a} = 0))] with t ht hne
    simpa [Real.norm_eq_abs] using hbd t ⟨lt_of_le_of_ne ht.1 hne.symm, ht.2⟩
  have h3 : ∫ t in a..b, C * t ^ m = C / (m + 1 : ℝ) * (b ^ (m + 1) - a ^ (m + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans (h2.trans (h3.le.trans
    (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ha (m + 1)]) (by positivity))))

/-- Sharp small-`s` singular expansion for integer `d : ℕ` with explicit harmonic constant:
`polylogExp (d + 1) s = ∑_{k < d} (-1)^k/k! * ζ(d+1-k) * s^k +
(-1)^(d+1)/d! * s^d * (log s - H_d) + O(s^(d+1))`. -/
theorem polylogExp_sub_singular_int_harmonic_isBigO (d : ℕ) :
    (fun s ↦ polylogExp (d + 1 : ℝ) s -
      (∑ k ∈ Finset.range d,
        ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (riemannZeta ((d + 1 - k : ℕ) : ℂ)).re * s ^ k +
        ((-1 : ℝ) ^ (d + 1) / (d.factorial : ℝ)) * s ^ d *
          (Real.log s - ∑ j ∈ Finset.range d, ((j + 1 : ℝ))⁻¹)))
      =O[𝓝[>] 0] (fun s ↦ s ^ (d + 1)) := by
  change (fun s ↦ polylogExp (d + 1 : ℝ) s - (intPoly d s + intLogTerm d s))
      =O[𝓝[>] 0] (fun s ↦ s ^ (d + 1))
  induction d with
  | zero => simpa [intPoly, intLogTerm] using polylogExp_one_add_log_isBigO
  | succ d ih =>
    let R : ℝ → ℝ := fun t ↦ polylogExp ((d : ℝ) + 1) t - (intPoly d t + intLogTerm d t)
    let F : ℝ → ℝ := fun t ↦ polylogExp (((d + 1 : ℕ) : ℝ) + 1) t -
      (intPoly (d + 1) t + intLogTerm (d + 1) t)
    obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.1 ih; let C' := max C 0
    have hC'_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |R t| ≤ C' * t ^ (d + 1) := by
      filter_upwards [hC_ev, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht0 _)] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht0.le _))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC'_ev
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hC'_ev
    rw [Asymptotics.isBigO_iff]; refine ⟨C' / (d + 2 : ℝ), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
    have hs_pos : 0 < s := hs.1
    have hR_cont : ContinuousOn R (Set.Ioi 0) :=
      (continuousOn_polylogExp_Ioi _).sub ((continuous_intPoly d).continuousOn.add fun t ht ↦
        ((continuousAt_const.mul (ContinuousAt.pow continuousAt_id d)).mul
          ((Real.continuousAt_log (ne_of_gt ht)).sub continuousAt_const)).continuousWithinAt)
    have hbound_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) s,
        |F s| ≤ |F ε| + C' / (d + 2 : ℝ) * s ^ (d + 2) := fun ε hε ↦ by
      have hR_int : IntervalIntegrable (fun t ↦ -R t) volume ε s :=
        (hR_cont.neg.mono fun t ht ↦ lt_of_lt_of_le hε.1
          (by rw [Set.uIcc_of_le hε.2.le] at ht; exact ht.1)).intervalIntegrable
      have hFTC : ∫ t in ε..s, (-R t) = F s - F ε :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
          rw [Set.uIcc_of_le hε.2.le] at ht; have ht0 : 0 < t := lt_of_lt_of_le hε.1 ht.1
          exact ((hasDerivAt_polylogExp _ ht0).fun_sub ((hasDerivAt_intPoly_succ d t).fun_add
            (hasDerivAt_intLogTerm_succ d ht0))).congr_deriv (by dsimp [R]; push_cast; ring_nf))
          hR_int
      have hnorm := norm_integral_le_pow (C := C') hε.1.le hε.2.le (le_max_right C 0)
        hR_int fun t ht ↦ by
        have ht0 : 0 < t := hε.1.trans ht.1
        simpa [abs_neg] using hδ_bound
          (by simpa [Real.dist_eq, abs_of_pos ht0] using lt_of_le_of_lt ht.2 hs.2) ht0
      rw [hFTC, Real.norm_eq_abs, show ((d + 1 : ℕ) : ℝ) + 1 = d + 2 by push_cast; ring] at hnorm
      have htri := abs_add_le (F ε) (F s - F ε); rw [add_sub_cancel] at htri; linarith
    have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hpoly := tendsto_polylogExp_nhdsWithin_zero_of_one_lt
        (by push_cast; linarith : 1 < ((d + 1 : ℕ) : ℝ) + 1)
      have hintP : Tendsto (intPoly (d + 1)) (𝓝[>] 0)
          (𝓝 (riemannZeta ((((d + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ)).re) := by
        rw [← show intPoly (d + 1) 0 = (riemannZeta ((((d + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ)).re by
          unfold intPoly; rw [Finset.sum_range_succ']; simp [Finset.sum_eq_zero]]
        exact (continuous_intPoly (d + 1)).continuousWithinAt
      have hlog : Tendsto (intLogTerm (d + 1)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (by
          simpa using tendsto_const_nhds.mul
            ((((continuous_pow d).tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul h1).sub
              (((continuous_pow (d + 1)).tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul_const
                _)) :
          Tendsto (fun t : ℝ ↦ (-1 : ℝ) ^ (d + 2) / ((d + 1).factorial : ℝ) * (t ^ d *
            (t * Real.log t) - t ^ (d + 1) * ∑ j ∈ Finset.range (d + 1), ((j + 1 : ℝ))⁻¹))
            (𝓝[>] 0) (𝓝 0)).congr fun t ↦ by unfold intLogTerm; rw [pow_succ]; ring
      simpa only [F, add_zero, sub_self] using hpoly.sub (hintP.add hlog)
    have hF_bd : |F s| ≤ C' / (d + 2 : ℝ) * s ^ (d + 2) := ge_of_tendsto (by
        simpa only [abs_zero, zero_add] using
          hF0.abs.add (tendsto_const_nhds (x := C' / (d + 2 : ℝ) * s ^ (d + 2))))
      (by filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε; exact hbound_eps ε hε)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs_pos _)]
    simpa [F, show s ^ (d + 2) = s ^ ((d + 1) + 1) from rfl,
      show (((d + 1 : ℕ) : ℝ) + 1) = ((d + 1 : ℕ) + 1 : ℝ) by push_cast; ring] using hF_bd

/-- Small-`s` singular expansion for integer `d : ℕ`:
`polylogExp (d + 1) s = ∑_{k < d} (-1)^k/k! * ζ(d + 1 - k) * s^k +
(-1)^(d+1)/d! * s^d * log s + O(s^d)`. -/
theorem polylogExp_sub_singular_int_isBigO (d : ℕ) :
    (fun s ↦ polylogExp (d + 1 : ℝ) s -
      (∑ k ∈ Finset.range d,
        ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (riemannZeta ((d + 1 - k : ℕ) : ℂ)).re * s ^ k +
        ((-1 : ℝ) ^ (d + 1) / (d.factorial : ℝ)) * s ^ d * Real.log s))
      =O[𝓝[>] 0] (fun s ↦ s ^ d) := by
  have hpow : (fun s : ℝ ↦ s ^ (d + 1)) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ d) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs.1 _),
      abs_of_pos (pow_pos hs.1 _), pow_succ, one_mul]
    exact mul_le_of_le_one_right (pow_nonneg hs.1.le d) hs.2.le
  exact (((polylogExp_sub_singular_int_harmonic_isBigO d).trans hpow).sub
    ((Asymptotics.isBigO_refl _ _).const_mul_left _ :
      (fun s : ℝ ↦ ((-1 : ℝ) ^ (d + 1) / (d.factorial : ℝ)) *
        (∑ j ∈ Finset.range d, ((j + 1 : ℝ))⁻¹) * s ^ d) =O[𝓝[>] 0] (fun s ↦ s ^ d))).congr'
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

private lemma rpow_isLittleO_rpow {a b : ℝ} (hab : b < a) :
    (fun s : ℝ ↦ s ^ a) =o[𝓝[>] 0] (fun s ↦ s ^ b) := by
  have h1 : (fun s : ℝ ↦ s ^ (a - b)) =o[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa [Real.zero_rpow (sub_pos.mpr hab).ne'] using
      (Real.continuousAt_rpow_const 0 (a - b) (Or.inr (sub_pos.mpr hab).le)).tendsto.mono_left
        nhdsWithin_le_nhds
  rw [Asymptotics.isLittleO_iff] at h1 ⊢; intro ε hε
  filter_upwards [h1 hε, self_mem_nhdsWithin] with s hs_bd (hs_pos : 0 < s)
  simp only [Real.norm_eq_abs, norm_one, mul_one,
    abs_of_pos (Real.rpow_pos_of_pos hs_pos _)] at hs_bd ⊢
  rw [show s ^ a = s ^ (a - b) * s ^ b by rw [← Real.rpow_add hs_pos]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right hs_bd (Real.rpow_pos_of_pos hs_pos b).le

private lemma poly_isLittleO_pow_eq_zero (k : ℕ) (b : ℕ → ℝ)
    (hb : (fun s : ℝ ↦ ∑ i ∈ Finset.range (k + 1), b i * s ^ i) =o[𝓝[>] 0] (fun s ↦ s ^ k)) :
    ∀ i ≤ k, b i = 0 := by
  intro i hi; induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hsplit : ∀ s : ℝ, s ≠ 0 → (∑ j ∈ Finset.range (k + 1), b j * s ^ j) / s ^ i =
        b i + ∑ j ∈ Finset.Ico (i + 1) (k + 1), b j * s ^ (j - i) := fun s hs ↦ by
      rw [show Finset.range (k + 1) = Finset.range i ∪ Finset.Ico i (k + 1) by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega,
        Finset.sum_union (Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
          rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega),
        Finset.sum_eq_zero (fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hi), zero_mul]),
        zero_add, ← Finset.insert_Ico_succ_left_eq_Ico (Nat.lt_succ_iff.mpr hi),
        Finset.sum_insert (by simp), add_div, Finset.sum_div,
        mul_div_cancel_right₀ _ (pow_ne_zero i hs)]
      refine congrArg (b i + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hji : i ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      rw [show s ^ j = s ^ (j - i) * s ^ i by rw [← pow_add, Nat.sub_add_cancel hji],
        ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero i hs)]
    have hpow_ki : (fun s : ℝ ↦ s ^ k) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ i) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs.1 _),
        abs_of_pos (pow_pos hs.1 _), one_mul]
      exact pow_le_pow_of_le_one hs.1.le hs.2.le hi
    have hcont : ContinuousAt
        (fun s : ℝ ↦ ∑ j ∈ Finset.Ico (i + 1) (k + 1), b j * s ^ (j - i)) 0 :=
      (by fun_prop : Continuous fun s : ℝ ↦
        ∑ j ∈ Finset.Ico (i + 1) (k + 1), b j * s ^ (j - i)).continuousAt
    rw [ContinuousAt, Finset.sum_eq_zero fun j hj ↦ by
      rw [zero_pow (by have := (Finset.mem_Ico.mp hj).1; omega), mul_zero]] at hcont
    exact tendsto_nhds_unique (((by
      simpa using (tendsto_const_nhds (x := b i)).add (hcont.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun s : ℝ ↦ b i + ∑ j ∈ Finset.Ico (i + 1) (k + 1), b j * s ^ (j - i))
        (𝓝[>] 0) (𝓝 (b i)))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs; exact (hsplit s (ne_of_gt hs)).symm))
      (hb.trans_isBigO hpow_ki).tendsto_div_nhds_zero

private lemma nonint_base_bound {d : ℝ} (hd_nonint : ∀ k : ℕ, (k : ℝ) ≠ d) :
    let k₀ : ℕ := Nat.ceil d + 1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |polylogExp (d + 1 - k₀) t - Real.Gamma ((k₀ : ℝ) - d) * t ^ (d - k₀)| ≤ C := by
  intro k₀
  have hα₀ : 1 < (k₀ : ℝ) - d := by
    have := lt_of_le_of_ne (Nat.le_ceil d) (hd_nonint (Nat.ceil d)).symm
    dsimp [k₀]; push_cast; linarith
  obtain ⟨C, hC⟩ := Complex.exists_norm_polylog_one_sub_exp_sub_Gamma_le (R := 1) hα₀
    (by linarith [Real.two_le_pi])
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have hbd := hC (-(t : ℂ)) (by simpa using ht.1)
    (by simpa [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2)
  rw [← show (Complex.polylog (1 - (((k₀ : ℝ) - d : ℝ) : ℂ)) (Complex.exp (-(t : ℂ))) -
      Complex.Gamma (((k₀ : ℝ) - d : ℝ) : ℂ) * (-(-(t : ℂ))) ^ (-(((k₀ : ℝ) - d : ℝ) : ℂ))).re =
      polylogExp (d + 1 - k₀) t - Real.Gamma ((k₀ : ℝ) - d) * t ^ (d - k₀) by
    rw [Complex.sub_re, show (1 - (((k₀ : ℝ) - d : ℝ) : ℂ)) = ((d + 1 - (k₀ : ℝ) : ℝ) : ℂ) by
        push_cast; ring, ← polylogExp_def, neg_neg, ← Complex.ofReal_neg, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 2; ring_nf]
  exact (Complex.abs_re_le_norm _).trans (hbd.trans (le_max_left C 0))

private lemma nonint_integration_step {d C : ℝ} (hd_nonint : ∀ k : ℕ, (k : ℝ) ≠ d)
    (hC : 0 ≤ C) (k₀ m : ℕ) (hm : m < k₀) (c : ℕ → ℝ) (R : ℝ → ℝ)
    (hR_cont : ContinuousOn R (Set.Ioi 0))
    (hR_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |R t| ≤ C * t ^ m)
    (h_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, polylogExp (d + 1 - ((k₀ - m : ℕ) : ℝ)) t =
      (∑ i ∈ Finset.range m, c i * t ^ i) +
        Real.Gamma (((k₀ - m : ℕ) : ℝ) - d) * t ^ (d - ((k₀ - m : ℕ) : ℝ)) + R t) :
    ∃ (c' : ℕ → ℝ) (R' : ℝ → ℝ), ContinuousOn R' (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, |R' t| ≤ C * t ^ (m + 1)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, polylogExp (d + 1 - ((k₀ - (m + 1) : ℕ) : ℝ)) t =
        (∑ i ∈ Finset.range (m + 1), c' i * t ^ i) +
          Real.Gamma (((k₀ - (m + 1) : ℕ) : ℝ) - d) *
            t ^ (d - ((k₀ - (m + 1) : ℕ) : ℝ)) + R' t) := by
  let n := k₀ - (m + 1); have hkm : k₀ - m = n + 1 := by omega
  have hR_01 : IntervalIntegrable R volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((hR_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (Real.norm_eq_abs _).trans_le <|
      (hR_bound t ht).trans (mul_le_of_le_one_right hC (pow_le_one₀ ht.1.le ht.2))
  have hR_0s : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → IntervalIntegrable R volume 0 s := fun hs0 hs1 ↦
    hR_01.mono_set (by
      rw [Set.uIcc_of_le hs0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hs1)
  let R' : ℝ → ℝ := fun s ↦ -∫ t in (0 : ℝ)..s, R t
  have hR'_deriv : ∀ s : ℝ, 0 < s → HasDerivAt R' (-R s) s := fun s hs ↦
    (intervalIntegral.integral_hasDerivAt_right (by
      rcases le_or_gt s 1 with hs1 | hs1
      · exact hR_0s hs.le hs1
      · exact hR_01.trans ((hR_cont.mono fun x hx ↦ zero_lt_one.trans_le
          (by rw [Set.uIcc_of_le hs1.le] at hx; exact hx.1)).intervalIntegrable))
      (hR_cont.stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (hR_cont.continuousAt (Ioi_mem_nhds hs))).neg
  have hR'_cont : ContinuousOn R' (Set.Ioi 0) :=
    fun s hs ↦ (hR'_deriv s hs).continuousAt.continuousWithinAt
  have hR'_bd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |R' t| ≤ C * t ^ (m + 1) := fun t ht ↦ by
    have hbd := norm_integral_le_pow le_rfl ht.1.le hC (hR_0s ht.1.le ht.2) fun x hx ↦
      hR_bound x ⟨hx.1, hx.2.trans ht.2⟩
    rw [show |R' t| = ‖∫ x in (0 : ℝ)..t, R x‖ by simp [R', Real.norm_eq_abs]]
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (div_le_self hC (by linarith [m.cast_nonneg (α := ℝ)])) (pow_nonneg ht.1.le _))
  let G : ℝ → ℝ := fun s ↦ polylogExp (d + 1 - (n : ℝ)) s -
    (Real.Gamma ((n : ℝ) - d) * s ^ (d - (n : ℝ)) + R' s)
  let P : ℝ → ℝ := fun s ↦ G 1 + ∑ i ∈ Finset.range m, c i / (i + 1 : ℝ) -
    ∑ i ∈ Finset.range m, c i / (i + 1 : ℝ) * s ^ (i + 1)
  have hGP : ∀ s ∈ Set.Ioc (0 : ℝ) 1, G s = P s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · dsimp [P]; ring_nf
    · have hderiv : ∀ t ∈ Set.Ioo s 1, HasDerivAt (fun x ↦ G x - P x) 0 t := fun t ht ↦ by
        have ht0 : 0 < t := hs.1.trans ht.1
        have h1 : HasDerivAt (polylogExp (d + 1 - (n : ℝ)))
            (-polylogExp (d + 1 - ((n + 1 : ℕ) : ℝ)) t) t := by
          convert hasDerivAt_polylogExp (d + 1 - (n : ℝ)) ht0 using 2; push_cast; ring_nf
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.Gamma ((n : ℝ) - d) * x ^ (d - (n : ℝ)))
            (-Real.Gamma (((n + 1 : ℕ) : ℝ) - d) * t ^ (d - ((n + 1 : ℕ) : ℝ))) t := by
          refine ((Real.hasDerivAt_rpow_const (p := d - (n : ℝ)) (Or.inl ht0.ne')).const_mul
            _).congr_deriv ?_
          rw [show Real.Gamma (((n + 1 : ℕ) : ℝ) - d) = ((n : ℝ) - d) * Real.Gamma ((n : ℝ) - d)
              by rw [show (((n + 1 : ℕ) : ℝ) - d) = ((n : ℝ) - d) + 1 by push_cast; ring,
                Real.Gamma_add_one (sub_ne_zero.mpr (hd_nonint n))],
            show d - ((n + 1 : ℕ) : ℝ) = d - (n : ℝ) - 1 by push_cast; ring]; ring
        have hP : HasDerivAt P (-∑ i ∈ Finset.range m, c i * t ^ i) t := by
          refine ((hasDerivAt_const t _).fun_sub (HasDerivAt.fun_sum (u := Finset.range m)
            fun i _ ↦ (hasDerivAt_pow (i + 1) t).const_mul (c i / (i + 1 : ℝ)))).congr_deriv ?_
          rw [zero_sub]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.cast_add, Nat.cast_one]; field_simp [show (i + 1 : ℝ) ≠ 0 by positivity]
          simp only [Nat.add_sub_cancel]
        refine ((h1.fun_sub (h2.fun_add (hR'_deriv t ht0))).fun_sub hP).congr_deriv ?_
        have h_ih := h_eq t ⟨ht0, ht.2.le⟩; rw [hkm] at h_ih; linarith
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ G x - P x) (fun _ ↦ 0) hs_lt
        (((continuousOn_polylogExp_Ioi _).mono (fun x hx ↦ hs.1.trans_le (Set.mem_Icc.mp hx).1)
          |>.sub ((continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
            Or.inl (hs.1.trans_le (Set.mem_Icc.mp hx).1).ne')).add
            (hR'_cont.mono fun x hx ↦ hs.1.trans_le (Set.mem_Icc.mp hx).1))).sub
          (by dsimp [P]; fun_prop : Continuous P).continuousOn) hderiv
      rw [eq_div_iff (sub_ne_zero.mpr hs_lt.ne')] at hslope
      linarith [show G 1 - P 1 = 0 by dsimp [P]; ring_nf]
  let c' : ℕ → ℝ := fun i ↦
    if i = 0 then G 1 + ∑ j ∈ Finset.range m, c j / (j + 1 : ℝ) else -(c (i - 1) / (i : ℝ))
  refine ⟨c', R', hR'_cont, hR'_bd, fun t ht ↦ ?_⟩
  have hP_eq : P t = ∑ i ∈ Finset.range (m + 1), c' i * t ^ i := by
    dsimp [P]; rw [Finset.sum_range_succ', sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [c', ↓reduceIte, pow_zero, mul_one, add_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Nat.cast_add, Nat.cast_one]
  have hGt := hGP t ht; dsimp [G] at hGt; rw [hP_eq] at hGt; linarith

private lemma nonint_expansion_raw {d : ℝ} (hd_nonint : ∀ k : ℕ, (k : ℝ) ≠ d) :
    let k₀ : ℕ := Nat.ceil d + 1
    ∃ (c : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |polylogExp (d + 1) t -
        ((∑ i ∈ Finset.range k₀, c i * t ^ i) + Real.Gamma (-d) * t ^ d)| ≤ C * t ^ k₀ := by
  intro k₀; obtain ⟨C, hC_nn, hC_base⟩ := nonint_base_bound hd_nonint
  have hstep : ∀ m ≤ k₀, ∃ (c : ℕ → ℝ) (R : ℝ → ℝ), ContinuousOn R (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, |R t| ≤ C * t ^ m) ∧ (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        polylogExp (d + 1 - ((k₀ - m : ℕ) : ℝ)) t = (∑ i ∈ Finset.range m, c i * t ^ i) +
          Real.Gamma (((k₀ - m : ℕ) : ℝ) - d) * t ^ (d - ((k₀ - m : ℕ) : ℝ)) + R t) := by
    intro m hm; induction m with
    | zero =>
      exact ⟨fun _ ↦ 0,
        fun t ↦ polylogExp (d + 1 - k₀) t - Real.Gamma ((k₀ : ℝ) - d) * t ^ (d - k₀),
        (continuousOn_polylogExp_Ioi _).sub (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))),
        fun t ht ↦ by simpa [k₀] using hC_base t ht, fun t _ ↦ by simp⟩
    | succ m ih =>
      obtain ⟨c, R, hRc, hRb, hRe⟩ := ih (Nat.le_of_succ_le hm)
      exact nonint_integration_step hd_nonint hC_nn k₀ m hm c R hRc hRb hRe
  obtain ⟨c, R, _, hR_bd, hR_eq⟩ := hstep k₀ le_rfl
  refine ⟨c, C, hC_nn, fun t ht ↦ ?_⟩
  have h1 := hR_eq t ht; simp only [Nat.sub_self, Nat.cast_zero, sub_zero, zero_sub] at h1
  simpa [show polylogExp (d + 1) t -
    ((∑ i ∈ Finset.range k₀, c i * t ^ i) + Real.Gamma (-d) * t ^ d) = R t by linarith]
    using hR_bd t ht

/-- Small-`s` singular expansion for non-integer `d > 0` with `O(s ^ Nat.ceil d)` remainder:
`polylogExp (d + 1) s = ∑_{k < ⌈d⌉} (-1)^k/k! * ζ(d + 1 - k) * s^k + Γ(-d) * s^d + O(s^⌈d⌉)`. -/
theorem polylogExp_sub_singular_nonint_isBigO {d : ℝ} (hd : 0 < d)
    (hd_nonint : ∀ k : ℕ, (k : ℝ) ≠ d) :
    (fun s ↦ polylogExp (d + 1) s -
      (∑ k ∈ Finset.range (Nat.ceil d),
        ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (riemannZeta ((d + 1 - k : ℝ) : ℂ)).re * s ^ k +
        Real.Gamma (-d) * s ^ d))
      =O[𝓝[>] 0] (fun s ↦ s ^ Nat.ceil d) := by
  let k₀ := Nat.ceil d + 1; obtain ⟨c, C, _, hbd⟩ := nonint_expansion_raw hd_nonint
  let n := Nat.floor d
  have hn_lt_d : (n : ℝ) < d := lt_of_le_of_ne (Nat.floor_le hd.le) (hd_nonint n)
  have hceil_eq : Nat.ceil d = n + 1 := by
    have := Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one d).le)
    have := Nat.lt_ceil.mpr (by exact_mod_cast hn_lt_d); omega
  have hraw_O : (fun s : ℝ ↦ polylogExp (d + 1) s -
      ((∑ i ∈ Finset.range (n + 1), c i * s ^ i) + Real.Gamma (-d) * s ^ d))
      =O[𝓝[>] 0] (fun s ↦ s ^ (n + 1)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨|c (n + 1)| + C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hk0 : k₀ = (n + 1) + 1 := by dsimp [k₀]; omega
    have hsum_split : ∑ i ∈ Finset.range k₀, c i * s ^ i =
        (∑ i ∈ Finset.range (n + 1), c i * s ^ i) + c (n + 1) * s ^ (n + 1) :=
      hk0 ▸ Finset.sum_range_succ _ _
    have hpow_le : s ^ k₀ ≤ s ^ (n + 1) := by
      rw [hk0, pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hs.1.le _) hs.2.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs.1 _),
      show polylogExp (d + 1) s -
        ((∑ i ∈ Finset.range (n + 1), c i * s ^ i) + Real.Gamma (-d) * s ^ d) =
        (polylogExp (d + 1) s -
          ((∑ i ∈ Finset.range k₀, c i * s ^ i) + Real.Gamma (-d) * s ^ d)) +
          c (n + 1) * s ^ (n + 1) by rw [hsum_split]; ring]
    exact (abs_add_le _ _).trans <| (add_le_add (hbd s ⟨hs.1, hs.2.le⟩)
      (by rw [abs_mul, abs_of_pos (pow_pos hs.1 (n + 1))])).trans <| by
      nlinarith [pow_nonneg hs.1.le (n + 1)]
  have hpow_succ_o : (fun s : ℝ ↦ s ^ (n + 1)) =o[𝓝[>] 0] (fun s : ℝ ↦ s ^ n) :=
    (rpow_isLittleO_rpow (by exact_mod_cast Nat.lt_succ_self n)).congr'
      (Eventually.of_forall fun s ↦ Real.rpow_natCast s _)
      (Eventually.of_forall fun s ↦ Real.rpow_natCast s _)
  have hpoly_o : (fun s : ℝ ↦ ∑ i ∈ Finset.range (n + 1),
      (c i - ((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (riemannZeta ((d + 1 - i : ℝ) : ℂ)).re) *
        s ^ i) =o[𝓝[>] 0] (fun s ↦ s ^ n) := by
    have hrpow_o := (rpow_isLittleO_rpow hn_lt_d).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun s ↦ Real.rpow_natCast s n)
    refine ((polylogExp_sub_taylor_isLittleO (k := n) (α := d + 1) (by linarith)).sub
      ((hraw_O.trans_isLittleO hpow_succ_o).add
        (hrpow_o.const_mul_left (Real.Gamma (-d))))).congr'
      (Eventually.of_forall fun s ↦ by
        dsimp only; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hceil_eq]; refine hraw_O.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with s; congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [sub_eq_zero.mp (poly_isLittleO_pow_eq_zero n _ hpoly_o i
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]

/-- Small-`s` singular expansion for non-integer `d > 0` with `o(s ^ d)` remainder:
`polylogExp (d + 1) s = ∑_{k < ⌈d⌉} (-1)^k/k! * ζ(d + 1 - k) * s^k + Γ(-d) * s^d + o(s^d)`. -/
theorem polylogExp_sub_singular_nonint_isLittleO {d : ℝ} (hd : 0 < d)
    (hd_nonint : ∀ k : ℕ, (k : ℝ) ≠ d) :
    (fun s ↦ polylogExp (d + 1) s -
      (∑ k ∈ Finset.range (Nat.ceil d),
        ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (riemannZeta ((d + 1 - k : ℝ) : ℂ)).re * s ^ k +
        Real.Gamma (-d) * s ^ d))
      =o[𝓝[>] 0] (fun s ↦ s ^ d) :=
  (polylogExp_sub_singular_nonint_isBigO hd hd_nonint).trans_isLittleO
    ((rpow_isLittleO_rpow (lt_of_le_of_ne (Nat.le_ceil d) (hd_nonint (Nat.ceil d)).symm)).congr'
      (Eventually.of_forall fun s ↦ Real.rpow_natCast s (Nat.ceil d))
      (Eventually.of_forall fun _ ↦ rfl))

end Real
