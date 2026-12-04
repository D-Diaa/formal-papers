/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Wishart.Basic

import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Determinant

/-!
# Jonsson's Central Limit Theorem for the Log-Determinant of Wishart Matrices

This module proves Jonsson's central limit theorem for the log-determinant of a standard
Gaussian-Gram Wishart matrix in the proportional high-dimensional regime $p(n) / n \to y \in (0, 1)$
under standard Lean axioms.

Given a sequence of dimensions $p(n)$ with $p(n) / n \to y \in (0, 1)$, let
$A_n \sim \mathrm{Wishart}(n, I_{p(n)})$ be distributed according to
`TauCeti.Probability.wishartGramMeasure n 1`. By Bartlett's determinant factorization, the real
power moments $\mathbb{E}[(\det A_n)^s]$ admit an explicit closed form in terms of the multivariate
Gamma function on $s > -(n - p(n) + 1) / 2$. Expanding $\log \Gamma((n - j)/2 + s)$ to third order
via quantitative digamma, trigamma, and tetragamma bounds yields convergence of the
moment-generating function of the standardized log-determinant `ProbabilityTheory.wishartLogDetStd`
to $\exp(t^2 / 2)$ on an open neighborhood of the origin. Curtiss's MGF continuity theorem then
yields weak convergence to the standard Gaussian law `ProbabilityTheory.gaussianReal 0 1`, and the
Portmanteau theorem yields asymptotic upper bounds on symmetric tail probabilities.

## Main definitions

* `ProbabilityTheory.wishartLogDetStd` — the centered and scaled log-determinant statistic
  $(-2 \log(1 - y))^{-1/2} \bigl(\log \det A - \sum_{j=0}^{p-1} \log(n - (j + 1))\bigr)$.

## Main results

* `Real.inv_le_polygamma_one` and `Real.polygamma_one_le_inv_add_inv_sq` — two-sided bounds
  $x^{-1} \le \psi_1(x) \le x^{-1} + x^{-2}$ for the trigamma function on $(0, \infty)$.
* `Real.neg_polygamma_two_le` — upper bound $-\psi_2(x) \le x^{-2} + 2 x^{-3}$ for the tetragamma
  function on $(0, \infty)$.
* `Real.digamma_sub_log_add_half_inv_le_zero` and `Real.abs_digamma_sub_log_add_half_inv_le` —
  sharp Bernoulli bounds $-\frac{1}{12 x^2} \le \psi(x) - \log x + \frac{1}{2 x} \le 0$ for the
  digamma function on $(0, \infty)$.
* `ProbabilityTheory.tendstoInDistribution_log_det_wishartGramMeasure` — Jonsson's central limit
  theorem for `wishartLogDetStd (p n) n y` under `wishartGramMeasure n 1`.
* `ProbabilityTheory.eventually_measureReal_abs_wishartLogDetStd_gt_le` — Portmanteau tail bound
  for `|wishartLogDetStd (p n) n y A| > t`.
* `ProbabilityTheory.tendstoInDistribution_log_det_wishartGramMeasure_half` — concrete witness with
  $p(n) = \lfloor n / 2 \rfloor$ and $y = 1 / 2$.

## References

* D. Jonsson, *Some limit theorems for the eigenvalues of a sample covariance matrix*,
  J. Multivariate Anal. 12 (1982), no. 1, 1–38, Theorem 5.1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Quantitative polygamma and digamma bounds -/

namespace Real

private lemma hasSum_sub_succ {f : ℕ → ℝ} (hanti : ∀ k, f (k + 1) ≤ f k)
    (htend : Tendsto f atTop (𝓝 0)) :
    HasSum (fun k ↦ f k - f (k + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr (hanti k))]
  simp_rw [Finset.sum_range_sub' f]
  simpa using tendsto_const_nhds.sub htend

private lemma tendsto_one_div_add_nat {x : ℝ} :
    Tendsto (fun k : ℕ ↦ 1 / (x + k)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)

private lemma hasSum_polygamma_one_of_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ 1 / (x + k) ^ 2) (polygamma 1 x) := by
  simpa using hasSum_polygamma_of_pos (le_refl 1) hx

private lemma hasSum_neg_polygamma_two_of_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ 2 / (x + k) ^ 3) (-polygamma 2 x) := by
  refine (hasSum_polygamma_of_pos (by omega : 1 ≤ 2) hx).neg.congr_fun fun k ↦ ?_
  norm_num [Nat.factorial]
  ring

private lemma hasSum_telescoping_inv {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ 1 / (x + k) - 1 / (x + ((k + 1 : ℕ) : ℝ))) (1 / x) := by
  simpa using hasSum_sub_succ (f := fun k : ℕ ↦ 1 / (x + k))
    (fun k ↦ one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    tendsto_one_div_add_nat

/-- **Lower bound for the trigamma function**: for every `x > 0`, `1 / x ≤ polygamma 1 x`. -/
theorem inv_le_polygamma_one {x : ℝ} (hx : 0 < x) : 1 / x ≤ polygamma 1 x := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_telescoping_inv hx) (hasSum_polygamma_one_of_pos hx)
  have hxk : 0 < x + k := by positivity
  have hxk1 : 0 < x + ((k + 1 : ℕ) : ℝ) := by positivity
  rw [div_sub_div _ _ hxk.ne' hxk1.ne', div_le_div_iff₀ (mul_pos hxk hxk1) (sq_pos_of_pos hxk)]
  push_cast
  nlinarith

/-- **Upper bound for the trigamma function**: for every `x > 0`,
`polygamma 1 x ≤ 1 / x + 1 / x ^ 2`. -/
theorem polygamma_one_le_inv_add_inv_sq {x : ℝ} (hx : 0 < x) :
    polygamma 1 x ≤ 1 / x + 1 / x ^ 2 := by
  have hshift : polygamma 1 (x + 1) ≤ 1 / x := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_polygamma_one_of_pos (by linarith : 0 < x + 1))
      (hasSum_telescoping_inv hx)
    have hxk : 0 < x + k := by positivity
    have hxk1 : 0 < x + ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show x + 1 + (k : ℝ) = x + ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      div_sub_div _ _ hxk.ne' hxk1.ne', div_le_div_iff₀ (sq_pos_of_pos hxk1) (mul_pos hxk hxk1)]
    push_cast
    nlinarith
  have hrec := polygamma_add_one_of_pos (le_refl 1) hx
  norm_num [Nat.factorial] at hrec
  rw [neg_div] at hrec
  linarith

/-- **Upper bound for the negated tetragamma function**: for every `x > 0`,
`-polygamma 2 x ≤ 1 / x ^ 2 + 2 / x ^ 3`. -/
theorem neg_polygamma_two_le {x : ℝ} (hx : 0 < x) :
    -polygamma 2 x ≤ 1 / x ^ 2 + 2 / x ^ 3 := by
  have htend_sq : Tendsto (fun k : ℕ ↦ 1 / (x + k) ^ 2) atTop (𝓝 0) := by
    simpa [one_div_pow] using (tendsto_one_div_add_nat (x := x)).pow 2
  have htel : HasSum
      (fun k : ℕ ↦ 1 / (x + k) ^ 2 - 1 / (x + ((k + 1 : ℕ) : ℝ)) ^ 2) (1 / x ^ 2) := by
    simpa using hasSum_sub_succ (f := fun k : ℕ ↦ 1 / (x + k) ^ 2)
      (fun k ↦ one_div_le_one_div_of_le (sq_pos_of_pos (by positivity))
        (sq_le_sq' (by push_cast; linarith) (by push_cast; linarith)))
      htend_sq
  have hshift : -polygamma 2 (x + 1) ≤ 1 / x ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_neg_polygamma_two_of_pos (by linarith : 0 < x + 1)) htel
    have hxk : 0 < x + k := by positivity
    have hxk1 : 0 < x + ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show x + 1 + (k : ℝ) = x + ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      div_sub_div _ _ (sq_pos_of_pos hxk).ne' (sq_pos_of_pos hxk1).ne',
      div_le_div_iff₀ (pow_pos hxk1 3) (mul_pos (sq_pos_of_pos hxk) (sq_pos_of_pos hxk1))]
    push_cast
    nlinarith [sq_nonneg (x + k)]
  have hrec := polygamma_add_one_of_pos (by omega : 1 ≤ 2) hx
  norm_num [Nat.factorial] at hrec
  linarith

private lemma digamma_step_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u / 2 + u / (2 * (1 + u)) - log (1 + u) ∧
      u / 2 + u / (2 * (1 + u)) - log (1 + u) ≤ (u ^ 2 - (u / (1 + u)) ^ 2) / 12 := by
  let g : ℝ → ℝ := fun v ↦ v / 2 + v / (2 * (1 + v)) - log (1 + v)
  let h : ℝ → ℝ := fun v ↦ (v ^ 2 - (v / (1 + v)) ^ 2) / 12 - g v
  have hg_deriv : ∀ v ∈ Set.Ici (0 : ℝ), HasDerivAt g (v ^ 2 / (2 * (1 + v) ^ 2)) v := by
    intro v hv
    have hv1 : 0 < 1 + v := by linarith [Set.mem_Ici.mp hv]
    have h1v : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 v := by
      simpa using (hasDerivAt_const v (1 : ℝ)).fun_add (hasDerivAt_id' v)
    have h1 : HasDerivAt (fun w : ℝ ↦ w / 2) (1 / 2) v := (hasDerivAt_id' v).div_const 2
    have h2 : HasDerivAt (fun w : ℝ ↦ w / (2 * (1 + w)))
        ((1 * (2 * (1 + v)) - v * (2 * 1)) / (2 * (1 + v)) ^ 2) v :=
      (hasDerivAt_id' v).fun_div (h1v.const_mul 2) (by positivity)
    convert (h1.fun_add h2).fun_sub (h1v.log hv1.ne') using 1
    field_simp
    ring
  have hh_deriv : ∀ v ∈ Set.Ici (0 : ℝ), HasDerivAt h (v ^ 4 / (6 * (1 + v) ^ 3)) v := by
    intro v hv
    have hv1 : 0 < 1 + v := by linarith [Set.mem_Ici.mp hv]
    have h1v : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 v := by
      simpa using (hasDerivAt_const v (1 : ℝ)).fun_add (hasDerivAt_id' v)
    have hq : HasDerivAt (fun w : ℝ ↦ w / (1 + w)) ((1 * (1 + v) - v * 1) / (1 + v) ^ 2) v :=
      (hasDerivAt_id' v).fun_div h1v hv1.ne'
    have hk : HasDerivAt (fun w : ℝ ↦ (w ^ 2 - (w / (1 + w)) ^ 2) / 12)
        ((2 * v ^ (2 - 1) - 2 * (v / (1 + v)) ^ (2 - 1) *
          ((1 * (1 + v) - v * 1) / (1 + v) ^ 2)) / 12) v :=
      ((hasDerivAt_pow 2 v).fun_sub (hq.pow 2)).div_const 12
    convert hk.fun_sub (hg_deriv v hv) using 1
    norm_num
    field_simp
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun v hv ↦ (hg_deriv v hv).continuousAt.continuousWithinAt)
      (fun v hv ↦ (hg_deriv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ by
        rw [(hg_deriv v (interior_subset hv)).deriv]
        have : 0 < 1 + v := by linarith [Set.mem_Ici.mp (interior_subset hv)]
        positivity)
  have hh_mono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun v hv ↦ (hh_deriv v hv).continuousAt.continuousWithinAt)
      (fun v hv ↦ (hh_deriv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ by
        rw [(hh_deriv v (interior_subset hv)).deriv]
        have : 0 < 1 + v := by linarith [Set.mem_Ici.mp (interior_subset hv)]
        positivity)
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  exact ⟨by simpa [g] using hg_mono h0 hu hu,
    sub_nonneg.mp (by simpa [h, g] using hh_mono h0 hu hu)⟩

private lemma digamma_remainder_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ -(digamma x - log x + 1 / (2 * x)) ∧
      -(digamma x - log x + 1 / (2 * x)) ≤ 1 / (12 * x ^ 2) := by
  let r : ℝ → ℝ := fun t ↦ digamma t - log t + 1 / (2 * t)
  have hstep (t : ℝ) (ht : 0 < t) :
      0 ≤ r (t + 1) - r t ∧
        r (t + 1) - r t ≤ 1 / (12 * t ^ 2) - 1 / (12 * (t + 1) ^ 2) := by
    have ht1 : 0 < t + 1 := by linarith
    have hrec : digamma (t + 1) = digamma t + 1 / t :=
      digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlog : log (t + 1) - log t = log (1 + 1 / t) := by
      rw [← log_div ht1.ne' ht.ne']; congr 1; field_simp
    have hdiff : r (t + 1) - r t =
        (1 / t) / 2 + (1 / t) / (2 * (1 + 1 / t)) - log (1 + 1 / t) := by
      dsimp only [r]
      rw [hrec, show (1 / t) / (2 * (1 + 1 / t)) = 1 / (2 * (t + 1)) by field_simp, ← hlog]
      ring
    have htop : ((1 / t) ^ 2 - ((1 / t) / (1 + 1 / t)) ^ 2) / 12 =
        1 / (12 * t ^ 2) - 1 / (12 * (t + 1) ^ 2) := by
      rw [show (1 / t) / (1 + 1 / t) = 1 / (t + 1) by field_simp]
      field_simp
    rw [hdiff, ← htop]
    exact digamma_step_bounds (by positivity)
  have hbound (N : ℕ) :
      0 ≤ r (x + N) - r x ∧ r (x + N) - r x ≤ 1 / (12 * x ^ 2) := by
    have htel : r (x + N) - r x =
        ∑ j ∈ Finset.range N, (r (x + ((j + 1 : ℕ) : ℝ)) - r (x + j)) := by
      simpa only [Nat.cast_zero, add_zero] using
        (Finset.sum_range_sub (fun j : ℕ ↦ r (x + j)) N).symm
    have htel_up : ∑ j ∈ Finset.range N,
        (1 / (12 * (x + j) ^ 2) - 1 / (12 * (x + ((j + 1 : ℕ) : ℝ)) ^ 2)) =
        1 / (12 * x ^ 2) - 1 / (12 * (x + N) ^ 2) := by
      simpa only [Nat.cast_zero, add_zero] using
        Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (12 * (x + j) ^ 2)) N
    rw [htel]
    refine ⟨Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
    · rw [show x + ((j + 1 : ℕ) : ℝ) = (x + j) + 1 by push_cast; ring]
      exact (hstep (x + j) (by positivity)).1
    · calc
        ∑ j ∈ Finset.range N, (r (x + ((j + 1 : ℕ) : ℝ)) - r (x + j))
            ≤ ∑ j ∈ Finset.range N,
                (1 / (12 * (x + j) ^ 2) - 1 / (12 * (x + ((j + 1 : ℕ) : ℝ)) ^ 2)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [show x + ((j + 1 : ℕ) : ℝ) = (x + j) + 1 by push_cast; ring]
              exact (hstep (x + j) (by positivity)).2
        _ = 1 / (12 * x ^ 2) - 1 / (12 * (x + N) ^ 2) := htel_up
        _ ≤ 1 / (12 * x ^ 2) := by linarith [show 0 ≤ 1 / (12 * (x + N) ^ 2) by positivity]
  have hr_tend : Tendsto (fun N : ℕ ↦ r (x + N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ ↦ 3 / (2 * (x + N))) (fun N ↦ ?_) ?_
    · have hxN : 0 < x + N := by positivity
      rw [Real.norm_eq_abs]
      calc
        |digamma (x + N) - log (x + N) + 1 / (2 * (x + N))|
            ≤ |digamma (x + N) - log (x + N)| + |1 / (2 * (x + N))| := abs_add_le _ _
        _ ≤ 1 / (x + N) + 1 / (2 * (x + N)) := by
              gcongr
              · exact abs_digamma_sub_log_le hxN
              · rw [abs_of_pos (by positivity)]
        _ = 3 / (2 * (x + N)) := by field_simp; ring
    · simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (tendsto_one_div_add_nat (x := x)).const_mul (3 / 2 : ℝ)
  have hsub_tend : Tendsto (fun N : ℕ ↦ r (x + N) - r x) atTop (𝓝 (-r x)) := by
    simpa using hr_tend.sub tendsto_const_nhds
  exact ⟨ge_of_tendsto' hsub_tend fun N ↦ (hbound N).1,
    le_of_tendsto' hsub_tend fun N ↦ (hbound N).2⟩

/-- **Sharp upper sign bound for the digamma asymptotic remainder**: for every `x > 0`,
`digamma x - log x + 1 / (2 * x) ≤ 0`. -/
theorem digamma_sub_log_add_half_inv_le_zero {x : ℝ} (hx : 0 < x) :
    digamma x - log x + 1 / (2 * x) ≤ 0 := by
  linarith [(digamma_remainder_bounds hx).1]

/-- **Sharp Bernoulli error bound for the digamma function**: for every `x > 0`,
`|digamma x - (log x - 1 / (2 * x))| ≤ 1 / (12 * x ^ 2)`. -/
theorem abs_digamma_sub_log_add_half_inv_le {x : ℝ} (hx : 0 < x) :
    |digamma x - (log x - 1 / (2 * x))| ≤ 1 / (12 * x ^ 2) := by
  have ⟨h1, h2⟩ := digamma_remainder_bounds hx
  rw [show digamma x - (log x - 1 / (2 * x)) = digamma x - log x + 1 / (2 * x) by ring,
    abs_of_nonpos (by linarith)]
  exact h2

end Real

/-! ### Standardized Wishart log-determinant and Jonsson's CLT -/

namespace ProbabilityTheory

/-- The standardized log-determinant statistic for a `p × p` symmetric matrix at degree `n` and
asymptotic aspect ratio `y`:
`(-2 * log (1 - y))⁻¹/² * (log det A - ∑ j < p, log (n - (j + 1)))`. -/
def wishartLogDetStd (p n : ℕ) (y : ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) : ℝ :=
  (Real.sqrt (-2 * Real.log (1 - y)))⁻¹ *
    (Real.log (A : Matrix (Fin p) (Fin p) ℝ).det -
      ∑ j ∈ Finset.range p, Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ)))

/-- Definitional expansion of `wishartLogDetStd` as a function on symmetric matrices. -/
theorem wishartLogDetStd_def (p n : ℕ) (y : ℝ) :
    wishartLogDetStd p n y = fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (Real.sqrt (-2 * Real.log (1 - y)))⁻¹ *
        (Real.log (A : Matrix (Fin p) (Fin p) ℝ).det -
          ∑ j ∈ Finset.range p, Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) := by
  rfl

/-- Pointwise evaluation of `wishartLogDetStd`. -/
@[simp, grind =]
theorem wishartLogDetStd_apply (p n : ℕ) (y : ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    wishartLogDetStd p n y A =
      (Real.sqrt (-2 * Real.log (1 - y)))⁻¹ *
        (Real.log (A : Matrix (Fin p) (Fin p) ℝ).det -
          ∑ j ∈ Finset.range p, Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) := by
  rfl

/-- `wishartLogDetStd p n y` is Borel measurable on symmetric `p × p` matrices. -/
@[fun_prop]
theorem measurable_wishartLogDetStd (p n : ℕ) (y : ℝ) :
    Measurable (wishartLogDetStd p n y) := by
  have hdet : Measurable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (A : Matrix (Fin p) (Fin p) ℝ).det) := by fun_prop
  unfold wishartLogDetStd
  fun_prop

/-! #### Third-order Taylor bound for `log ∘ Gamma` and single-term asymptotics -/

private lemma hasDerivAt_digamma_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.digamma (Real.polygamma 1 t) t := by
  have hd : DifferentiableAt ℝ (Real.polygamma 0) t :=
    Real.differentiableAt_polygamma 0 fun k ↦ by positivity
  rw [show Real.polygamma 0 = Real.digamma from funext Real.polygamma_zero] at hd
  simpa [Real.polygamma_one] using hd.hasDerivAt

private lemma hasDerivAt_polygamma_one_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Real.polygamma 1) (Real.polygamma 2 t) t := by
  have hd : DifferentiableAt ℝ (Real.polygamma 1) t :=
    Real.differentiableAt_polygamma 1 fun k ↦ by positivity
  simpa [Real.polygamma_succ] using hd.hasDerivAt

private lemma abs_le_of_hasDerivAt_bound {r : ℝ} (hr : 0 ≤ r) {f f' b b' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hb0 : b 0 = 0)
    (hf : ∀ u ∈ Set.Icc 0 r, HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ Set.Icc 0 r, HasDerivAt b (b' u) u)
    (hle : ∀ u ∈ Set.Icc 0 r, |f' u| ≤ b' u) :
    ∀ u ∈ Set.Icc 0 r, |f u| ≤ b u := by
  have hmono_pos : MonotoneOn (fun u ↦ b u - f u) (Set.Icc 0 r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun u hu ↦ ((hb u hu).fun_sub (hf u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ ((hb u (interior_subset hu)).fun_sub
        (hf u (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [((hb u (interior_subset hu)).fun_sub (hf u (interior_subset hu))).deriv]
        linarith [(abs_le.mp (hle u (interior_subset hu))).2])
  have hmono_neg : MonotoneOn (fun u ↦ b u + f u) (Set.Icc 0 r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun u hu ↦ ((hb u hu).fun_add (hf u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ ((hb u (interior_subset hu)).fun_add
        (hf u (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [((hb u (interior_subset hu)).fun_add (hf u (interior_subset hu))).deriv]
        linarith [(abs_le.mp (hle u (interior_subset hu))).1])
  intro u hu
  have h1 := hmono_pos ⟨le_rfl, hr⟩ hu hu.1
  have h2 := hmono_neg ⟨le_rfl, hr⟩ hu hu.1
  dsimp only at h1 h2
  rw [hf0, hb0] at h1 h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_log_Gamma_taylor_le {x s : ℝ} (hx : 1 ≤ x) (hs : |s| ≤ x / 2) :
    |Real.log (Real.Gamma (x + s)) - Real.log (Real.Gamma x) -
        s * Real.digamma x - s ^ 2 / 2 * Real.polygamma 1 x| ≤
      10 * |s| ^ 3 / (3 * x ^ 2) := by
  let r : ℝ := |s|
  have hr : 0 ≤ r := abs_nonneg s
  let σ : ℝ := if 0 ≤ s then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσr : σ * r = s := by
    dsimp only [σ, r]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]
  let M : ℝ := 20 / x ^ 2
  have hpos : ∀ u ∈ Set.Icc 0 r, x / 2 ≤ x + σ * u := fun u hu ↦ by
    have h1 : |σ * u| ≤ r := by
      rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg hu.1]; exact hu.2
    linarith [(abs_le.mp h1).1]
  let h0 : ℝ → ℝ := fun u ↦
    Real.log (Real.Gamma (x + σ * u)) - Real.log (Real.Gamma x) -
      (σ * u) * Real.digamma x - u ^ 2 / 2 * Real.polygamma 1 x
  let h1 : ℝ → ℝ := fun u ↦
    σ * Real.digamma (x + σ * u) - σ * Real.digamma x - u * Real.polygamma 1 x
  let h2 : ℝ → ℝ := fun u ↦ Real.polygamma 1 (x + σ * u) - Real.polygamma 1 x
  have hlin (u : ℝ) : HasDerivAt (fun v ↦ x + σ * v) σ u := by
    simpa using (hasDerivAt_const u x).fun_add ((hasDerivAt_id' u).const_mul σ)
  have hh2_deriv : ∀ u ∈ Set.Icc 0 r, HasDerivAt h2 (σ * Real.polygamma 2 (x + σ * u)) u := by
    intro u hu
    have ht : 0 < x + σ * u := by linarith [hpos u hu]
    have hc : HasDerivAt (fun v ↦ Real.polygamma 1 (x + σ * v))
        (Real.polygamma 2 (x + σ * u) * σ) u := (hasDerivAt_polygamma_one_of_pos ht).comp u (hlin u)
    convert hc.fun_sub (hasDerivAt_const u (Real.polygamma 1 x)) using 1
    ring
  have hh1_deriv : ∀ u ∈ Set.Icc 0 r, HasDerivAt h1 (h2 u) u := by
    intro u hu
    have ht : 0 < x + σ * u := by linarith [hpos u hu]
    have hc : HasDerivAt (fun v ↦ σ * Real.digamma (x + σ * v))
        (σ * (Real.polygamma 1 (x + σ * u) * σ)) u :=
      ((hasDerivAt_digamma_of_pos ht).comp u (hlin u)).const_mul σ
    convert (hc.fun_sub (hasDerivAt_const u (σ * Real.digamma x))).fun_sub
      ((hasDerivAt_id' u).mul_const (Real.polygamma 1 x)) using 1
    dsimp only [h2]
    rw [mul_left_comm, ← sq, hσ_sq, mul_one, sub_zero, one_mul]
  have hh0_deriv : ∀ u ∈ Set.Icc 0 r, HasDerivAt h0 (h1 u) u := by
    intro u hu
    have ht : 0 < x + σ * u := by linarith [hpos u hu]
    have hc : HasDerivAt (fun v ↦ Real.log (Real.Gamma (x + σ * v)))
        (Real.digamma (x + σ * u) * σ) u :=
      (Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).comp u (hlin u)
    convert ((hc.fun_sub (hasDerivAt_const u (Real.log (Real.Gamma x)))).fun_sub
      (((hasDerivAt_id' u).const_mul σ).mul_const (Real.digamma x))).fun_sub
      (((hasDerivAt_pow 2 u).div_const 2).mul_const (Real.polygamma 1 x)) using 1
    dsimp only [h1]
    ring
  have hbound2 : ∀ u ∈ Set.Icc 0 r, |h2 u| ≤ M * u := by
    refine abs_le_of_hasDerivAt_bound hr (by simp [h2]) (by simp) hh2_deriv
      (fun u _ ↦ by simpa using (hasDerivAt_id' u).const_mul M) fun u hu ↦ ?_
    have htx : x / 2 ≤ x + σ * u := hpos u hu
    have ht : 0 < x + σ * u := by linarith
    have hneg_pos : 0 < -Real.polygamma 2 (x + σ * u) := by
      have h := Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) ht
      norm_num at h
      linarith
    have hpow : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by omega)
    rw [abs_mul, hσ_abs, one_mul, ← abs_neg, abs_of_pos hneg_pos]
    calc
      -Real.polygamma 2 (x + σ * u)
          ≤ 1 / (x + σ * u) ^ 2 + 2 / (x + σ * u) ^ 3 := Real.neg_polygamma_two_le ht
      _ ≤ 1 / (x / 2) ^ 2 + 2 / (x / 2) ^ 3 := by gcongr
      _ = 4 / x ^ 2 + 16 / x ^ 3 := by field_simp; ring
      _ ≤ 4 / x ^ 2 + 16 / x ^ 2 :=
            add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16)
              (pow_pos (by linarith) 2) hpow)
      _ = M := by dsimp only [M]; ring
  have hbound1 : ∀ u ∈ Set.Icc 0 r, |h1 u| ≤ M * u ^ 2 / 2 :=
    abs_le_of_hasDerivAt_bound hr (by simp [h1]) (by simp) hh1_deriv
      (fun u _ ↦ by convert ((hasDerivAt_pow 2 u).const_mul M).div_const 2 using 1; ring) hbound2
  have hbound0 : ∀ u ∈ Set.Icc 0 r, |h0 u| ≤ M * u ^ 3 / 6 :=
    abs_le_of_hasDerivAt_bound hr (by simp [h0]) (by simp) hh0_deriv
      (fun u _ ↦ by convert ((hasDerivAt_pow 3 u).const_mul M).div_const 6 using 1; ring) hbound1
  have hfin := hbound0 r ⟨hr, le_rfl⟩
  rw [show h0 r = Real.log (Real.Gamma (x + s)) - Real.log (Real.Gamma x) -
      s * Real.digamma x - s ^ 2 / 2 * Real.polygamma 1 x by
    dsimp only [h0]; rw [hσr, show r ^ 2 = s ^ 2 by simp [r]]] at hfin
  calc
    |Real.log (Real.Gamma (x + s)) - Real.log (Real.Gamma x) -
        s * Real.digamma x - s ^ 2 / 2 * Real.polygamma 1 x|
        ≤ M * r ^ 3 / 6 := hfin
    _ = 10 * |s| ^ 3 / (3 * x ^ 2) := by dsimp only [M, r]; ring

private lemma abs_log_two_add_digamma_half_sub_log_pred_le {k : ℝ} (hk : 2 ≤ k) :
    |Real.log 2 + Real.digamma (k / 2) - Real.log (k - 1)| ≤ 2 / k ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hkhalf : 0 < k / 2 := by linarith
  have hlog_eq : Real.log 2 + Real.log (k / 2) - Real.log (k - 1) = Real.log (k / (k - 1)) := by
    rw [← Real.log_mul (by norm_num) hkhalf.ne',
      show (2 : ℝ) * (k / 2) = k by ring, Real.log_div hk0.ne' hk1.ne']
  have hlog_hi : Real.log (k / (k - 1)) ≤ 1 / (k - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    have : k / (k - 1) - 1 = 1 / (k - 1) := by field_simp; ring
    linarith
  have hlog_lo : 1 / k ≤ Real.log (k / (k - 1)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
    rw [Real.log_div hk1.ne' hk0.ne'] at h
    rw [Real.log_div hk0.ne' hk1.ne']
    have : (k - 1) / k - 1 = -(1 / k) := by field_simp; ring
    linarith
  have hgap : 1 / (k - 1) - 1 / k ≤ 2 / k ^ 2 := by
    rw [div_sub_div _ _ hk1.ne' hk0.ne', div_le_div_iff₀ (mul_pos hk1 hk0) (sq_pos_of_pos hk0)]
    nlinarith
  have hdig_hi : Real.digamma (k / 2) - Real.log (k / 2) + 1 / k ≤ 0 := by
    simpa [show 2 * (k / 2) = k by ring] using Real.digamma_sub_log_add_half_inv_le_zero hkhalf
  have hdig_abs : |Real.digamma (k / 2) - (Real.log (k / 2) - 1 / k)| ≤ 1 / (3 * k ^ 2) := by
    simpa [show 2 * (k / 2) = k by ring, show 12 * (k / 2) ^ 2 = 3 * k ^ 2 by ring] using
      Real.abs_digamma_sub_log_add_half_inv_le hkhalf
  have hdig_lo : -(1 / (3 * k ^ 2)) ≤ Real.digamma (k / 2) - Real.log (k / 2) + 1 / k := by
    linarith [(abs_le.mp hdig_abs).1]
  have h3 : 1 / (3 * k ^ 2) ≤ 2 / k ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [show Real.log 2 + Real.digamma (k / 2) - Real.log (k - 1) =
      (Real.log (k / (k - 1)) - 1 / k) + (Real.digamma (k / 2) - Real.log (k / 2) + 1 / k) by
    linarith [hlog_eq], abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_single_log_mgf_term_sub_le {k s : ℝ} (hk : 2 ≤ k) (hs : |s| ≤ 1 / 2) :
    |(s * Real.log 2 + Real.log (Real.Gamma (k / 2 + s)) - Real.log (Real.Gamma (k / 2)) -
        s * Real.log (k - 1)) - s ^ 2 / k| ≤
      (2 * |s| + 2 * s ^ 2 + 14 * |s| ^ 3) / k ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hkhalf_pos : 0 < k / 2 := by linarith
  let t1 : ℝ := s * (Real.log 2 + Real.digamma (k / 2) - Real.log (k - 1))
  let t2 : ℝ := s ^ 2 / 2 * (Real.polygamma 1 (k / 2) - 2 / k)
  let t3 : ℝ := Real.log (Real.Gamma (k / 2 + s)) - Real.log (Real.Gamma (k / 2)) -
      s * Real.digamma (k / 2) - s ^ 2 / 2 * Real.polygamma 1 (k / 2)
  have ht1 : |t1| ≤ 2 * |s| / k ^ 2 := by
    dsimp only [t1]
    rw [abs_mul]
    calc
      |s| * |Real.log 2 + Real.digamma (k / 2) - Real.log (k - 1)|
          ≤ |s| * (2 / k ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_log_two_add_digamma_half_sub_log_pred_le hk)
              (abs_nonneg s)
      _ = 2 * |s| / k ^ 2 := by ring
  have ht2 : |t2| ≤ 2 * s ^ 2 / k ^ 2 := by
    dsimp only [t2]
    have hlo : 2 / k ≤ Real.polygamma 1 (k / 2) := by
      simpa [div_div] using Real.inv_le_polygamma_one hkhalf_pos
    have hhi : Real.polygamma 1 (k / 2) ≤ 2 / k + 4 / k ^ 2 := by
      have h := Real.polygamma_one_le_inv_add_inv_sq hkhalf_pos
      have : 1 / (k / 2) = 2 / k := by ring
      have : 1 / (k / 2) ^ 2 = 4 / k ^ 2 := by ring
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2),
      abs_of_nonneg (sub_nonneg.mpr hlo)]
    calc s ^ 2 / 2 * (Real.polygamma 1 (k / 2) - 2 / k)
        ≤ s ^ 2 / 2 * (4 / k ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * s ^ 2 / k ^ 2 := by ring
  have ht3 : |t3| ≤ 14 * |s| ^ 3 / k ^ 2 := by
    calc
      |t3| ≤ 10 * |s| ^ 3 / (3 * (k / 2) ^ 2) :=
            abs_log_Gamma_taylor_le (by linarith) (by linarith)
      _ = 40 * |s| ^ 3 / (3 * k ^ 2) := by ring
      _ ≤ 14 * |s| ^ 3 / k ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [pow_nonneg (abs_nonneg s) 3]
  rw [show (s * Real.log 2 + Real.log (Real.Gamma (k / 2 + s)) -
      Real.log (Real.Gamma (k / 2)) - s * Real.log (k - 1)) - s ^ 2 / k = t1 + t2 + t3 by
    dsimp only [t1, t2, t3]; ring]
  calc
    |t1 + t2 + t3| ≤ |t1 + t2| + |t3| := abs_add_le _ _
    _ ≤ |t1| + |t2| + |t3| := by linarith [abs_add_le t1 t2]
    _ ≤ 2 * |s| / k ^ 2 + 2 * s ^ 2 / k ^ 2 + 14 * |s| ^ 3 / k ^ 2 := by linarith
    _ = (2 * |s| + 2 * s ^ 2 + 14 * |s| ^ 3) / k ^ 2 := by ring

/-! #### Harmonic sum limit, exact MGF formula, and main CLT -/

private lemma eventually_pos_and_add_two_le {p : ℕ → ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 y)) :
    ∀ᶠ n : ℕ in atTop, 0 < p n ∧ p n + 2 ≤ n := by
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hpos_p : ∀ᶠ n : ℕ in atTop, y / 2 < (p n : ℝ) / (n : ℝ) :=
    hp.eventually (lt_mem_nhds (by linarith [hy.1]))
  have h1sub : ∀ᶠ n : ℕ in atTop, (1 - y) / 2 < 1 - (p n : ℝ) / (n : ℝ) :=
    (tendsto_const_nhds.sub hp).eventually (lt_mem_nhds (by linarith))
  have hbig : ∀ᶠ n : ℕ in atTop, 4 / (1 - y) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4 / (1 - y)))
  filter_upwards [hpos_p, h1sub, hbig, eventually_ge_atTop 2] with n hpos_p h1sub hbig hn2
  have hn0 : (0 : ℝ) < n := by positivity
  have hp0_real : (0 : ℝ) < p n := by
    have := mul_lt_mul_of_pos_right hpos_p hn0
    rw [div_mul_cancel₀ _ hn0.ne'] at this
    linarith [mul_pos (half_pos hy.1) hn0]
  have hdiff : 2 < (n : ℝ) - (p n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right h1sub hn0
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn0.ne'] at hmul
    rw [div_lt_iff₀ hy1] at hbig
    linarith
  exact ⟨by exact_mod_cast hp0_real, by
    have : ((p n + 2 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast this.le⟩

private lemma tendsto_sum_inv_sub_range {p : ℕ → ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (p n), (1 : ℝ) / ((n : ℝ) - (j : ℝ))) atTop
      (𝓝 (-Real.log (1 - y))) := by
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have h1sub : Tendsto (fun n ↦ 1 - (p n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - y)) :=
    tendsto_const_nhds.sub hp
  have hev := eventually_pos_and_add_two_le hy hp
  have hlo_tend : Tendsto
      (fun n : ℕ ↦ Real.log ((1 + 1 / (n : ℝ)) / (1 - (p n : ℝ) / (n : ℝ) + 1 / (n : ℝ))))
      atTop (𝓝 (-Real.log (1 - y))) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hden : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ))
        atTop (𝓝 (1 - y)) := by
      simpa using h1sub.add hinv
    simpa [Real.log_div, Real.log_one] using
      (hnum.div hden hy1.ne').log (div_pos zero_lt_one hy1).ne'
  have hhi_tend : Tendsto (fun n : ℕ ↦ -Real.log (1 - (p n : ℝ) / (n : ℝ)))
      atTop (𝓝 (-Real.log (1 - y))) :=
    (h1sub.log hy1.ne').neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [hev] with n ⟨_, hpn⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hgap : (2 : ℝ) ≤ (n : ℝ) - p n := by
      have : ((p n + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hpn
      push_cast at this; linarith
    have htel : ∑ j ∈ Finset.range (p n),
        (Real.log ((n : ℝ) + 1 - j) - Real.log ((n : ℝ) - j)) =
        Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - p n + 1) := by
      have h := Finset.sum_range_sub' (fun j : ℕ ↦ Real.log ((n : ℝ) + 1 - j)) (p n)
      have hcongr : ∑ j ∈ Finset.range (p n),
          (Real.log ((n : ℝ) + 1 - j) - Real.log ((n : ℝ) - j)) =
          ∑ j ∈ Finset.range (p n),
            (Real.log ((n : ℝ) + 1 - j) - Real.log ((n : ℝ) + 1 - ((j + 1 : ℕ) : ℝ))) :=
        Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf
      rw [hcongr, h]
      simp [sub_add_eq_add_sub, add_sub_assoc]
    have hrewrite : Real.log ((1 + 1 / (n : ℝ)) / (1 - (p n : ℝ) / (n : ℝ) + 1 / (n : ℝ))) =
        Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - p n + 1) := by
      rw [← Real.log_div (by positivity) (by linarith)]
      congr 1; field_simp
    rw [hrewrite, ← htel]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjlt : (j : ℝ) < p n := by exact_mod_cast Finset.mem_range.mp hj
    have hk : (0 : ℝ) < (n : ℝ) - j := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (n : ℝ) + 1 - j) hk)
    rw [Real.log_div (by linarith) hk.ne'] at hlog
    have : ((n : ℝ) + 1 - j) / ((n : ℝ) - j) - 1 = 1 / ((n : ℝ) - j) := by field_simp; ring
    linarith
  · filter_upwards [hev] with n ⟨_, hpn⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hgap : (2 : ℝ) ≤ (n : ℝ) - p n := by
      have : ((p n + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hpn
      push_cast at this; linarith
    have htel : ∑ j ∈ Finset.range (p n),
        (Real.log ((n : ℝ) - j) - Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) =
        Real.log (n : ℝ) - Real.log ((n : ℝ) - p n) := by
      simpa using Finset.sum_range_sub' (fun j : ℕ ↦ Real.log ((n : ℝ) - j)) (p n)
    have hrewrite : -Real.log (1 - (p n : ℝ) / (n : ℝ)) =
        Real.log (n : ℝ) - Real.log ((n : ℝ) - p n) := by
      rw [← Real.log_div hn0.ne' (by linarith), ← Real.log_inv]
      congr 1; field_simp
    rw [hrewrite, ← htel]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjp : ((j + 1 : ℕ) : ℝ) ≤ p n := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hk1 : (0 : ℝ) < (n : ℝ) - ((j + 1 : ℕ) : ℝ) := by linarith
    have hk : (0 : ℝ) < (n : ℝ) - j := by push_cast at hk1; linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hk)
    rw [Real.log_div hk1.ne' hk.ne'] at hlog
    have : ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) / ((n : ℝ) - j) - 1 = -(1 / ((n : ℝ) - j)) := by
      push_cast; field_simp; ring
    linarith

private lemma tendsto_div_sub_sq_zero {p : ℕ → ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n ↦ (p n : ℝ) / ((n : ℝ) - (p n : ℝ)) ^ 2) atTop (𝓝 0) := by
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have h1sub : Tendsto (fun n ↦ 1 - (p n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - y)) :=
    tendsto_const_nhds.sub hp
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hprod : Tendsto
      (fun n : ℕ ↦ ((p n : ℝ) / (n : ℝ) / (1 - (p n : ℝ) / (n : ℝ)) ^ 2) * (1 / (n : ℝ)))
      atTop (𝓝 ((y / (1 - y) ^ 2) * 0)) :=
    (hp.div (h1sub.pow 2) (sq_pos_of_pos hy1).ne').mul hinv
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

private lemma integrable_and_mgf_wishartLogDetStd {p n : ℕ} {y t : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hp0 : 0 < p) (hpn : p + 2 ≤ n)
    (ht : |t| < Real.sqrt (-2 * Real.log (1 - y)) / 4) :
    let σ := Real.sqrt (-2 * Real.log (1 - y))
    let s := t / σ
    Integrable (fun x ↦ Real.exp (t * x))
      ((TauCeti.Probability.wishartGramMeasure n
        (1 : Matrix (Fin p) (Fin p) ℝ)).map (wishartLogDetStd p n y)) ∧
    mgf id ((TauCeti.Probability.wishartGramMeasure n
        (1 : Matrix (Fin p) (Fin p) ℝ)).map (wishartLogDetStd p n y)) t =
      Real.exp (∑ j ∈ Finset.range p,
        (s * Real.log 2 + Real.log (Real.Gamma (((n : ℝ) - j) / 2 + s)) -
          Real.log (Real.Gamma (((n : ℝ) - j) / 2)) -
          s * Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ)))) := by
  intro σ s
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg (sub_pos.mpr hy.2) (by linarith [hy.1])
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hs_abs : |s| < 1 / 4 := by
    dsimp only [s]; rw [abs_div, abs_of_pos hσ_pos, div_lt_iff₀ hσ_pos]; linarith
  have hpn_le : p ≤ n := by omega
  have hpn_real : (p : ℝ) - 1 < (n : ℝ) := by
    have : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn_le
    linarith
  have hgap : (2 : ℝ) ≤ (n : ℝ) - (p : ℝ) := by
    have : (p : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hpn
    linarith
  have hq : -(((n : ℝ) - (p : ℝ) + 1) / 2) < s := by linarith [(abs_le.mp hs_abs.le).1]
  have hagree : TauCeti.Probability.wishartGramMeasure n (1 : Matrix (Fin p) (Fin p) ℝ) =
      TauCeti.Probability.nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) :=
    TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hpn_le
  let c : ℝ := ∑ j ∈ Finset.range p, Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ))
  have hae : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      Real.exp (t * wishartLogDetStd p n y A)) =ᵐ[
        TauCeti.Probability.wishartGramMeasure n (1 : Matrix (Fin p) (Fin p) ℝ)]
      fun A ↦ Real.exp (-s * c) * (A : Matrix (Fin p) (Fin p) ℝ).det ^ s := by
    filter_upwards [TauCeti.Probability.ae_posDef_wishartGramMeasure Matrix.PosDef.one hpn_le]
      with A hA
    rw [wishartLogDetStd_apply, Real.rpow_def_of_pos hA.det_pos, ← Real.exp_add]
    congr 1
    change t * (σ⁻¹ * (Real.log (A : Matrix (Fin p) (Fin p) ℝ).det - c)) =
      -s * c + Real.log (A : Matrix (Fin p) (Fin p) ℝ).det * s
    rw [← mul_assoc, show t * σ⁻¹ = s by dsimp only [s]; ring]
    ring
  have hint_det : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (A : Matrix (Fin p) (Fin p) ℝ).det ^ s)
      (TauCeti.Probability.nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)) :=
    (TauCeti.Probability.integrable_rpow_det_nonsingularWishartMeasure_iff hp0
      Matrix.PosDef.one hpn_real s).mpr hq
  have hint_map : Integrable (fun x ↦ Real.exp (t * x))
      ((TauCeti.Probability.wishartGramMeasure n
        (1 : Matrix (Fin p) (Fin p) ℝ)).map (wishartLogDetStd p n y)) := by
    rw [integrable_map_measure (by fun_prop) (measurable_wishartLogDetStd p n y).aemeasurable]
    change Integrable (fun A ↦ Real.exp (t * wishartLogDetStd p n y A)) _
    rw [integrable_congr hae, hagree]
    exact hint_det.const_mul (Real.exp (-s * c))
  refine ⟨hint_map, ?_⟩
  rw [mgf_id_map (measurable_wishartLogDetStd p n y).aemeasurable, mgf]
  change ∫ A, Real.exp (t * wishartLogDetStd p n y A) ∂_ = _
  rw [integral_congr_ae hae, integral_const_mul, hagree,
    TauCeti.Probability.integral_rpow_det_nonsingularWishartMeasure
      Matrix.PosDef.one hpn_real hq,
    Matrix.det_one, Real.one_rpow, mul_one, mul_div_assoc,
    TauCeti.multivariateGamma_div_multivariateGamma]
  have hprod_fin : (∏ i : Fin p,
      Real.Gamma ((n : ℝ) / 2 + s - (i.1 : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 - (i.1 : ℝ) / 2)) =
      ∏ j ∈ Finset.range p,
        Real.Gamma (((n : ℝ) - j) / 2 + s) / Real.Gamma (((n : ℝ) - j) / 2) := by
    rw [Fin.prod_univ_eq_prod_range
      (fun j : ℕ ↦ Real.Gamma ((n : ℝ) / 2 + s - (j : ℝ) / 2) /
        Real.Gamma ((n : ℝ) / 2 - (j : ℝ) / 2))]
    exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
  rw [hprod_fin, Real.exp_sum]
  have hterm_exp (j : ℕ) (hj : j ∈ Finset.range p) :
      Real.exp (s * Real.log 2 + Real.log (Real.Gamma (((n : ℝ) - j) / 2 + s)) -
        Real.log (Real.Gamma (((n : ℝ) - j) / 2)) -
        s * Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      Real.exp (-(s * Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ)))) *
        (2 ^ s * (Real.Gamma (((n : ℝ) - j) / 2 + s) / Real.Gamma (((n : ℝ) - j) / 2))) := by
    have hjp : (j : ℝ) < p := by exact_mod_cast Finset.mem_range.mp hj
    have harg1 : 0 < ((n : ℝ) - j) / 2 := by linarith
    have harg2 : 0 < ((n : ℝ) - j) / 2 + s := by linarith [(abs_le.mp hs_abs.le).1]
    rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_add,
      Real.exp_neg, Real.exp_log (Real.Gamma_pos_of_pos harg2),
      Real.exp_log (Real.Gamma_pos_of_pos harg1),
      show s * Real.log 2 = Real.log 2 * s by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [Finset.prod_congr rfl hterm_exp, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.prod_const, Finset.card_range,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm s (p : ℝ)]
  congr 1
  dsimp only [c]
  rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- **Jonsson's Central Limit Theorem for the Wishart log-determinant** (Jonsson 1982,
Theorem 5.1): if `p(n) / n → y ∈ (0, 1)`, then the pushforward of `wishartGramMeasure n 1` under
`wishartLogDetStd (p n) n y` converges weakly to the standard normal distribution
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_log_det_wishartGramMeasure
    {p : ℕ → ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hp : Filter.Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) Filter.atTop (nhds y)) :
    Filter.Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(TauCeti.Probability.wishartGramMeasure n
        (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)).map
        (wishartLogDetStd (p n) n y), inferInstance⟩)
      Filter.atTop
      (nhds ⟨gaussianReal 0 1, inferInstance⟩) := by
  let σ : ℝ := Real.sqrt (-2 * Real.log (1 - y))
  have hlog_neg : Real.log (1 - y) < 0 := Real.log_neg (sub_pos.mpr hy.2) (by linarith [hy.1])
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hσ_sq : σ ^ 2 = -2 * Real.log (1 - y) := Real.sq_sqrt (by linarith)
  let δ : ℝ := σ / 4
  have hδ : 0 < δ := by positivity
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(TauCeti.Probability.wishartGramMeasure n
      (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)).map (wishartLogDetStd (p n) n y), inferInstance⟩
  have hev_dim := eventually_pos_and_add_two_le hy hp
  have hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ) := fun t ht ↦
    hev_dim.mono fun n ⟨hp0, hpn⟩ ↦
      (integrable_and_mgf_wishartLogDetStd hy hp0 hpn (abs_lt.mpr ht)).1
  have hμ_mgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (Real.exp (t ^ 2 / 2))) := by
    intro t ht
    have htabs : |t| < σ / 4 := abs_lt.mpr ht
    let s : ℝ := t / σ
    have hs_abs : |s| ≤ 1 / 2 := by
      have : |s| < 1 / 4 := by
        dsimp only [s]; rw [abs_div, abs_of_pos hσ_pos, div_lt_iff₀ hσ_pos]; linarith
      linarith
    let L : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (p n),
      (s * Real.log 2 + Real.log (Real.Gamma (((n : ℝ) - j) / 2 + s)) -
        Real.log (Real.Gamma (((n : ℝ) - j) / 2)) -
        s * Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ)))
    let main : ℕ → ℝ := fun n ↦
      s ^ 2 * ∑ j ∈ Finset.range (p n), (1 : ℝ) / ((n : ℝ) - (j : ℝ))
    have hmain_tend : Tendsto main atTop (𝓝 (t ^ 2 / 2)) := by
      have hlim : s ^ 2 * (-Real.log (1 - y)) = t ^ 2 / 2 := by
        dsimp only [s]
        rw [div_pow, hσ_sq]
        have hne : Real.log (1 - y) ≠ 0 := hlog_neg.ne
        field_simp
      rw [← hlim]
      exact (tendsto_sum_inv_sub_range hy hp).const_mul (s ^ 2)
    have herr_tend : Tendsto (fun n ↦ L n - main n) atTop (𝓝 0) := by
      let C : ℝ := 2 * |s| + 2 * s ^ 2 + 14 * |s| ^ 3
      have hC_tend : Tendsto (fun n ↦ C * ((p n : ℝ) / ((n : ℝ) - (p n : ℝ)) ^ 2))
          atTop (𝓝 0) := by
        simpa using (tendsto_div_sub_sq_zero hy hp).const_mul C
      refine squeeze_zero_norm' ?_ hC_tend
      filter_upwards [hev_dim] with n ⟨_, hpn⟩
      have hgap : (2 : ℝ) ≤ (n : ℝ) - (p n : ℝ) := by
        have : ((p n + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
        push_cast at this; linarith
      rw [Real.norm_eq_abs]
      have hsub_eq : L n - main n = ∑ j ∈ Finset.range (p n),
          ((s * Real.log 2 + Real.log (Real.Gamma (((n : ℝ) - j) / 2 + s)) -
            Real.log (Real.Gamma (((n : ℝ) - j) / 2)) -
            s * Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) - s ^ 2 / ((n : ℝ) - j)) := by
        dsimp only [L, main]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub_eq]
      calc
        |∑ j ∈ Finset.range (p n), _|
            ≤ ∑ j ∈ Finset.range (p n),
                |(s * Real.log 2 + Real.log (Real.Gamma (((n : ℝ) - j) / 2 + s)) -
                  Real.log (Real.Gamma (((n : ℝ) - j) / 2)) -
                  s * Real.log ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) - s ^ 2 / ((n : ℝ) - j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (p n), C / ((n : ℝ) - j) ^ 2 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjp : (j : ℝ) < p n := by exact_mod_cast Finset.mem_range.mp hj
              have hcast : (n : ℝ) - ((j + 1 : ℕ) : ℝ) = (n : ℝ) - j - 1 := by
                push_cast; ring
              simpa only [hcast] using
                abs_single_log_mgf_term_sub_le (k := (n : ℝ) - j) (by linarith) hs_abs
        _ ≤ ∑ _j ∈ Finset.range (p n), C / ((n : ℝ) - (p n : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjp : (j : ℝ) < p n := by exact_mod_cast Finset.mem_range.mp hj
              exact div_le_div_of_nonneg_left (by dsimp only [C]; positivity)
                (sq_pos_of_pos (by linarith)) (sq_le_sq' (by linarith) (by linarith))
        _ = C * ((p n : ℝ) / ((n : ℝ) - (p n : ℝ)) ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hL_tend : Tendsto L atTop (𝓝 (t ^ 2 / 2)) := by
      simpa only [zero_add, sub_add_cancel] using herr_tend.add hmain_tend
    refine ((Real.continuous_exp.tendsto _).comp hL_tend).congr' ?_
    filter_upwards [hev_dim] with n ⟨hp0, hpn⟩
    exact (integrable_and_mgf_wishartLogDetStd hy hp0 hpn htabs).2.symm
  exact (tendsto_gaussianReal_and_moments_of_tendsto_mgf hδ hμ_int hμ_mgf).1

/-- **Asymptotic tail bound for the standardized Wishart log-determinant**: for every `t > 0` and
`ε > 0`, eventually the probability that `|wishartLogDetStd (p n) n y A| > t` under
`wishartGramMeasure n 1` is at most `ε + (gaussianReal 0 1).real {x | t < |x|}`. -/
theorem eventually_measureReal_abs_wishartLogDetStd_gt_le
    {p : ℕ → ℕ} {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hp : Filter.Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) Filter.atTop (nhds y))
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      (TauCeti.Probability.wishartGramMeasure n
        (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)).real
          {A | t < |wishartLogDetStd (p n) n y A|} ≤
        ε + (gaussianReal 0 1).real {x | t < |x|} := by
  let S : Set ℝ := {x : ℝ | t < |x|}
  have hS_open : IsOpen S := isOpen_lt continuous_const continuous_abs
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hfront_sub : frontier S ⊆ ({t, -t} : Set ℝ) := by
    intro x hx
    have hcl : x ∈ {z : ℝ | t ≤ |z|} :=
      closure_minimal (fun z hz ↦ le_of_lt hz) (isClosed_le continuous_const continuous_abs) hx.1
    have hnot : ¬ t < |x| := by
      have h := hx.2
      rwa [hS_open.interior_eq] at h
    have heq : |x| = t := le_antisymm (not_lt.mp hnot) hcl
    rcases (abs_eq ht.le).mp heq with rfl | rfl <;> simp
  have hnull : (gaussianReal 0 1) (frontier S) = 0 := by
    refine measure_mono_null hfront_sub ?_
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (Set.toFinite ({t, -t} : Set ℝ)).measurableSet]
    exact setLIntegral_measure_zero _ _ ((Set.toFinite ({t, -t} : Set ℝ)).measure_zero volume)
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(TauCeti.Probability.wishartGramMeasure n
      (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)).map (wishartLogDetStd (p n) n y), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hweak : Tendsto μ atTop (𝓝 ν) := tendstoInDistribution_log_det_wishartGramMeasure hy hp
  have hport : Tendsto (fun n ↦ μ n S) atTop (𝓝 (ν S)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak
      ((ProbabilityMeasure.null_iff_toMeasure_null ν (frontier S)).mpr hnull)
  have hreal : Tendsto
      (fun n ↦ (TauCeti.Probability.wishartGramMeasure n
        (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)).real
          {A | t < |wishartLogDetStd (p n) n y A|})
      atTop (𝓝 ((gaussianReal 0 1).real S)) := by
    refine ((NNReal.continuous_coe.tendsto (ν S)).comp hport).congr fun n ↦ ?_
    change ((TauCeti.Probability.wishartGramMeasure n
      (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)).map (wishartLogDetStd (p n) n y)).real S = _
    rw [Measure.real, Measure.map_apply (measurable_wishartLogDetStd (p n) n y) hS_meas]
    rfl
  filter_upwards [hreal.eventually (gt_mem_nhds (by linarith :
    (gaussianReal 0 1).real S < ε + (gaussianReal 0 1).real S))] with n hn
  exact hn.le

/-- **Concrete high-dimensional witness for Jonsson's CLT**: for `p(n) = ⌊n / 2⌋` and `y = 1 / 2`,
the standardized Wishart log-determinant converges weakly to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_log_det_wishartGramMeasure_half :
    Filter.Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(TauCeti.Probability.wishartGramMeasure n
        (1 : Matrix (Fin (n / 2)) (Fin (n / 2)) ℝ)).map
        (wishartLogDetStd (n / 2) n (1 / 2)), inferInstance⟩)
      Filter.atTop
      (nhds ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine tendstoInDistribution_log_det_wishartGramMeasure (y := 1 / 2) (by norm_num) ?_
  have hlo : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hdiv : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have hmod : n % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt n (by norm_num))
      have heq : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have hcast : 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast heq
      have hm : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
      linarith
    rw [sub_div' (by positivity), div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hdiv : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    linarith

end ProbabilityTheory

end
