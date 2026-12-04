module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Siegmund's Boundary-Crossing Function, Spitzer Representation, and Overshoot Constant

This module develops Siegmund's discrete-time boundary-crossing correction function $\nu(x)$
(Siegmund 1985, eq. (8.49) / p. 82; Siegmund & Yakir 2000), its exact Spitzer–Sparre Andersen
infinite-horizon survival representation for negative-drift Gaussian random walks, Siegmund's
overshoot constant $\rho_+ \approx 0.5826$ with its exponential approximation $e^{-\rho_+ x}$, and
the window-change integral substitution identities used in windowed generalized likelihood ratio
approximations.

## Main declarations

- `PaperLib.ProbabilityTheory.summable_gaussianQ_div`,
  `PaperLib.ProbabilityTheory.tsum_gaussianQ_div_le`, `PaperLib.ProbabilityTheory.siegmundNu`,
  `PaperLib.ProbabilityTheory.siegmundNu_def`, `PaperLib.ProbabilityTheory.siegmundNu_of_pos`,
  `PaperLib.ProbabilityTheory.siegmundNu_zero`, `PaperLib.ProbabilityTheory.siegmundNu_of_nonpos`,
  `PaperLib.ProbabilityTheory.siegmundNu_pos`, `PaperLib.ProbabilityTheory.siegmundNu_nonneg`,
  `PaperLib.ProbabilityTheory.siegmundNu_le_two_div_sq`,
  `PaperLib.ProbabilityTheory.siegmundNu_lt_two_div_sq`,
  `PaperLib.ProbabilityTheory.tendsto_sq_mul_siegmundNu_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_siegmundNu_atTop`,
  `PaperLib.ProbabilityTheory.continuousOn_siegmundNu_Ioi`: Siegmund's function
  $\nu(x) = (2 / x^2) \exp(-2 \sum_{n=1}^\infty n^{-1} Q(x\sqrt{n}/2))$ for $x > 0$ (and $1$ for
  $x \le 0$), summability and geometric upper bound for the defining series, positivity, strict
  upper bound $2 / x^2$, large-$x$ asymptotics $x^2 \nu(x) \to 2$ and $\nu(x) \to 0$, and
  continuity on $(0, \infty)$.
- `PaperLib.ProbabilityTheory.prob_walkSum_pos_gaussian`,
  `PaperLib.ProbabilityTheory.tendsto_weakSurvivalProb_atTop`,
  `PaperLib.ProbabilityTheory.prob_forall_walkSum_nonpos`,
  `PaperLib.ProbabilityTheory.siegmundNu_eq_two_div_sq_mul_prob_forall_walkSum_nonpos_sq`,
  `PaperLib.ProbabilityTheory.sq_div_two_mul_siegmundNu_eq_prob_forall_walkSum_nonpos_sq`,
  `PaperLib.ProbabilityTheory.siegmundNu_eq_infinitePi_gaussian`: exact Gaussian random-walk upper
  tail formula, general Spitzer infinite-horizon weak survival identity for i.i.d. walks with
  $\sum_{n \ge 1} P(S_n > 0) / n < \infty$, the exact Siegmund–Spitzer identity
  $\nu(x) = (2 / x^2) P(\forall n, S_n \le 0)^2$ for i.i.d. $\mathcal{N}(-x^2/2, x^2)$ increments,
  and a concrete product-measure realization on `Measure.infinitePi`.
- `PaperLib.ProbabilityTheory.siegmundRhoPlus`, `PaperLib.ProbabilityTheory.siegmundRhoPlus_def`,
  `PaperLib.ProbabilityTheory.integrableOn_siegmundRhoPlus_integrand`,
  `PaperLib.ProbabilityTheory.half_lt_siegmundRhoPlus`,
  `PaperLib.ProbabilityTheory.siegmundRhoPlus_lt_inv_sqrt_two`,
  `PaperLib.ProbabilityTheory.siegmundRhoPlus_pos`,
  `PaperLib.ProbabilityTheory.siegmundRhoPlus_lt_one`,
  `PaperLib.ProbabilityTheory.siegmundNuApprox`, `PaperLib.ProbabilityTheory.siegmundNuApprox_def`,
  `PaperLib.ProbabilityTheory.siegmundNuApprox_zero`,
  `PaperLib.ProbabilityTheory.siegmundNuApprox_pos`,
  `PaperLib.ProbabilityTheory.strictAnti_siegmundNuApprox`,
  `PaperLib.ProbabilityTheory.siegmundNuApprox_add`,
  `PaperLib.ProbabilityTheory.siegmundNuApprox_sq`,
  `PaperLib.ProbabilityTheory.continuous_siegmundNuApprox`,
  `PaperLib.ProbabilityTheory.tendsto_siegmundNuApprox_atTop`: Siegmund's overshoot constant
  $\rho_+ = -\pi^{-1} \int_0^\infty u^{-2} \log(2(1 - e^{-u^2/2}) / u^2)\,du$, integrability,
  strict enclosure $1/2 < \rho_+ < 1/\sqrt{2} < 1$, and the exponential approximation
  $e^{-\rho_+ x}$.
- `PaperLib.ProbabilityTheory.integral_window_change_of_continuousOn`,
  `PaperLib.ProbabilityTheory.integral_siegmundNu_sq_window_change`,
  `PaperLib.ProbabilityTheory.integral_siegmundNu_sq_window_change_1d`,
  `PaperLib.ProbabilityTheory.integral_siegmundNu_sq_window_change_multivariate`: window-change
  integral substitution $u = b / \sqrt{L t}$ for general continuous functions on $(0, \infty)$ and
  its one-dimensional and multivariate $\nu^2$ specializations.

## References

- D. Siegmund, *Sequential Analysis: Tests and Confidence Intervals*, Springer, New York, 1985,
  ISBN 978-0-387-96134-7.
- D. Siegmund and B. Yakir, *Tail probabilities for the null distribution of scanning statistics*,
  Bernoulli 6 (2000), no. 2, 191–213, DOI `10.2307/3318574`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  DOI `10.1007/978-3-030-61871-1`.
-/

public section

open Filter MeasureTheory PaperLib.Probability ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Siegmund's boundary-crossing function -/

section SiegmundNu

private lemma gaussianQ_div_le_geometric {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (n : ℕ) :
    gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1) ≤
      (1 / 2) * Real.exp (-a ^ 2 / 8) * (Real.exp (-a ^ 2 / 8)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have harg_le : a * Real.sqrt ((n : ℝ) + 1) / 2 ≤ x * Real.sqrt ((n : ℝ) + 1) / 2 := by
    gcongr
  have harg_nn : 0 ≤ a * Real.sqrt ((n : ℝ) + 1) / 2 := by positivity
  have hq_le : gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) ≤
      (1 / 2) * Real.exp (-(a * Real.sqrt ((n : ℝ) + 1) / 2) ^ 2 / 2) :=
    (antitone_gaussianQ harg_le).trans (gaussianQ_le_half_mul_exp_neg_sq_div_two harg_nn)
  have hexp_eq : Real.exp (-(a * Real.sqrt ((n : ℝ) + 1) / 2) ^ 2 / 2) =
      Real.exp (-a ^ 2 / 8) * (Real.exp (-a ^ 2 / 8)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    ring
  calc
    gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1)
        ≤ gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / 1 :=
          div_le_div_of_nonneg_left (gaussianQ_nonneg _) zero_lt_one hn_ge1
    _ = gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) := div_one _
    _ ≤ (1 / 2) * Real.exp (-(a * Real.sqrt ((n : ℝ) + 1) / 2) ^ 2 / 2) := hq_le
    _ = (1 / 2) * Real.exp (-a ^ 2 / 8) * (Real.exp (-a ^ 2 / 8)) ^ n := by
          rw [hexp_eq]; ring

private lemma summable_exp_neg_sq_div_eight {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ (1 / 2) * Real.exp (-a ^ 2 / 8) * (Real.exp (-a ^ 2 / 8)) ^ n) := by
  have hr_lt : Real.exp (-a ^ 2 / 8) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left _

/-- For every `x > 0`, the Siegmund tail series `∑' n, Q(x √(n + 1) / 2) / (n + 1)` converges. -/
theorem summable_gaussianQ_div {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1)) :=
  Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (gaussianQ_nonneg _) (by positivity))
    (fun n ↦ gaussianQ_div_le_geometric hx le_rfl n)
    (summable_exp_neg_sq_div_eight hx)

/-- Quantitative geometric upper bound for the Siegmund tail series at positive arguments `x > 0`:
`∑' n, Q(x √(n + 1) / 2) / (n + 1) ≤ (1 / 2) * (exp (x ^ 2 / 8) - 1)⁻¹`. -/
theorem tsum_gaussianQ_div_le {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1) ≤
      (1 / 2) * (Real.exp (x ^ 2 / 8) - 1)⁻¹ := by
  have hle := (summable_gaussianQ_div hx).tsum_le_tsum
    (fun n ↦ gaussianQ_div_le_geometric hx le_rfl n)
    (summable_exp_neg_sq_div_eight hx)
  have hr_lt : Real.exp (-x ^ 2 / 8) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt] at hle
  have hgt : 1 < Real.exp (x ^ 2 / 8) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  have hden1 : 1 - Real.exp (-x ^ 2 / 8) ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have hden2 : Real.exp (x ^ 2 / 8) - 1 ≠ 0 := (sub_pos.mpr hgt).ne'
  have hprod : Real.exp (-x ^ 2 / 8) * Real.exp (x ^ 2 / 8) = 1 := by
    rw [← Real.exp_add, show -x ^ 2 / 8 + x ^ 2 / 8 = 0 by ring, Real.exp_zero]
  have hinv : Real.exp (-x ^ 2 / 8) * (1 - Real.exp (-x ^ 2 / 8))⁻¹ =
      (Real.exp (x ^ 2 / 8) - 1)⁻¹ := by
    refine mul_right_cancel₀ hden2 ?_
    rw [inv_mul_cancel₀ hden2, mul_assoc, mul_comm (1 - Real.exp (-x ^ 2 / 8))⁻¹, ← mul_assoc]
    have hfac : Real.exp (-x ^ 2 / 8) * (Real.exp (x ^ 2 / 8) - 1) =
        1 - Real.exp (-x ^ 2 / 8) := by
      rw [mul_sub, mul_one, hprod]
    rw [hfac, mul_inv_cancel₀ hden1]
  rw [mul_assoc, hinv] at hle
  exact hle

/-- Siegmund's boundary-crossing correction function:
$$\nu(x) = \frac{2}{x^2} \exp\left(-2 \sum_{n=1}^\infty \frac{1}{n}
  Q\left(\frac{x\sqrt{n}}{2}\right)\right)$$
for $x > 0$, and $1$ for $x \le 0$. -/
noncomputable def siegmundNu (x : ℝ) : ℝ :=
  if 0 < x then
    (2 / x ^ 2) * Real.exp
      (-2 * ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1))
  else
    1

/-- Definitional formula for `PaperLib.ProbabilityTheory.siegmundNu`. -/
theorem siegmundNu_def (x : ℝ) :
    siegmundNu x =
      if 0 < x then
        (2 / x ^ 2) * Real.exp
          (-2 * ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1))
      else
        1 := by rfl

/-- Explicit series formula for `PaperLib.ProbabilityTheory.siegmundNu` at positive arguments
`x > 0`. -/
theorem siegmundNu_of_pos {x : ℝ} (hx : 0 < x) :
    siegmundNu x =
      (2 / x ^ 2) * Real.exp
        (-2 * ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1)) := by
  rw [siegmundNu_def, ite_eq_left hx]

/-- At the origin, `PaperLib.ProbabilityTheory.siegmundNu` equals `1`. -/
@[simp, grind =]
theorem siegmundNu_zero : siegmundNu 0 = 1 := by
  rw [siegmundNu_def, ite_eq_right (lt_irrefl 0)]

/-- For every nonpositive argument `x ≤ 0`, `PaperLib.ProbabilityTheory.siegmundNu` equals `1`. -/
theorem siegmundNu_of_nonpos {x : ℝ} (hx : x ≤ 0) : siegmundNu x = 1 := by
  rw [siegmundNu_def, ite_eq_right (not_lt.mpr hx)]

/-- `PaperLib.ProbabilityTheory.siegmundNu` is strictly positive at every real argument. -/
theorem siegmundNu_pos (x : ℝ) : 0 < siegmundNu x := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [siegmundNu_of_pos hx]
    positivity
  · rw [siegmundNu_of_nonpos hx]
    exact one_pos

/-- `PaperLib.ProbabilityTheory.siegmundNu` is nonnegative at every real argument. -/
theorem siegmundNu_nonneg (x : ℝ) : 0 ≤ siegmundNu x :=
  (siegmundNu_pos x).le

/-- Strict upper bound `siegmundNu x < 2 / x ^ 2` for every `x > 0`. -/
theorem siegmundNu_lt_two_div_sq {x : ℝ} (hx : 0 < x) : siegmundNu x < 2 / x ^ 2 := by
  rw [siegmundNu_of_pos hx]
  have hsum_pos :
      0 < ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1) := by
    have h0 : 0 < gaussianQ (x * Real.sqrt (((0 : ℕ) : ℝ) + 1) / 2) / (((0 : ℕ) : ℝ) + 1) :=
      div_pos (gaussianQ_pos _) (by positivity)
    exact h0.trans_le ((summable_gaussianQ_div hx).le_tsum 0 fun k _ ↦
      div_nonneg (gaussianQ_nonneg _) (by positivity))
  have hexp_lt :
      Real.exp (-2 * ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hpref : 0 < 2 / x ^ 2 := by positivity
  nlinarith

/-- Upper bound `siegmundNu x ≤ 2 / x ^ 2` for every `x > 0`. -/
theorem siegmundNu_le_two_div_sq {x : ℝ} (hx : 0 < x) : siegmundNu x ≤ 2 / x ^ 2 :=
  (siegmundNu_lt_two_div_sq hx).le

/-- Large-argument asymptotic `x ^ 2 * siegmundNu x → 2` as `x → +∞`. -/
theorem tendsto_sq_mul_siegmundNu_atTop :
    Tendsto (fun x : ℝ ↦ x ^ 2 * siegmundNu x) atTop (𝓝 2) := by
  have hexp_zero : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / 8)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2 / 8) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      dsimp only [id]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      linarith
    have hneg := tendsto_neg_atTop_atBot.comp hsq
    exact hneg.congr fun x ↦ by dsimp only [Function.comp_apply]; ring
  have hmaj : Tendsto
      (fun x : ℝ ↦ (1 / 2) * Real.exp (-x ^ 2 / 8) * (1 - Real.exp (-x ^ 2 / 8))⁻¹)
      atTop (𝓝 0) := by
    have hden : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x ^ 2 / 8))⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub hexp_zero).inv₀ (by norm_num)
    simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hexp_zero).mul hden
  have htsum_zero : Tendsto
      (fun x : ℝ ↦ ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj
    · exact Eventually.of_forall fun x ↦
        tsum_nonneg fun n ↦ div_nonneg (gaussianQ_nonneg _) (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hle := (summable_gaussianQ_div hx).tsum_le_tsum
        (fun n ↦ gaussianQ_div_le_geometric hx le_rfl n)
        (summable_exp_neg_sq_div_eight hx)
      have hr_lt : Real.exp (-x ^ 2 / 8) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt] at hle
      exact hle
  have hexp_one : Tendsto
      (fun x : ℝ ↦ 2 * Real.exp (-2 *
        ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1)))
      atTop (𝓝 2) := by
    have harg : Tendsto
        (fun x : ℝ ↦ -2 * ∑' n : ℕ, gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa using htsum_zero.const_mul (-2 : ℝ)
    simpa using ((Real.continuous_exp.tendsto 0).comp harg).const_mul (2 : ℝ)
  refine hexp_one.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [siegmundNu_of_pos hx, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hx.ne')]

/-- Large-argument decay `siegmundNu x → 0` as `x → +∞`. -/
theorem tendsto_siegmundNu_atTop : Tendsto siegmundNu atTop (𝓝 0) := by
  have hsq_atTop : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
    tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; dsimp only [id]; nlinarith)
      tendsto_id
  have hmaj : Tendsto (fun x : ℝ ↦ 2 / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq_atTop
  refine squeeze_zero' (Eventually.of_forall siegmundNu_nonneg) ?_ hmaj
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact siegmundNu_le_two_div_sq hx

/-- `PaperLib.ProbabilityTheory.siegmundNu` is continuous on the positive half-line `(0, ∞)`. -/
theorem continuousOn_siegmundNu_Ioi : ContinuousOn siegmundNu (Set.Ioi 0) := by
  intro x hx
  have hx_pos : 0 < x := hx
  let a : ℝ := x / 2
  have ha_pos : 0 < a := half_pos hx_pos
  have hcont_tsum : ContinuousOn
      (fun y : ℝ ↦ ∑' n : ℕ, gaussianQ (y * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1))
      (Set.Ici a) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦
        (1 / 2) * Real.exp (-a ^ 2 / 8) * (Real.exp (-a ^ 2 / 8)) ^ n)
      (fun n ↦ ?_) (summable_exp_neg_sq_div_eight ha_pos) (fun n y hy ↦ ?_)
    · exact ((continuous_gaussianQ.comp
        ((continuous_id.mul continuous_const).div_const 2)).div_const _).continuousOn
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (gaussianQ_nonneg _) (by positivity))]
      exact gaussianQ_div_le_geometric ha_pos hy n
  have hcont_tsum_at : ContinuousAt
      (fun y : ℝ ↦ ∑' n : ℕ, gaussianQ (y * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1)) x :=
    hcont_tsum.continuousAt (Ici_mem_nhds (by dsimp only [a]; linarith))
  have hcont_formula : ContinuousAt
      (fun y : ℝ ↦ (2 / y ^ 2) * Real.exp (-2 *
        ∑' n : ℕ, gaussianQ (y * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1))) x := by
    have h1 : ContinuousAt (fun y : ℝ ↦ 2 / y ^ 2) x :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx_pos.ne')
    have h2 : ContinuousAt
        (fun y : ℝ ↦ Real.exp (-2 *
          ∑' n : ℕ, gaussianQ (y * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1))) x :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hcont_tsum_at)
    exact h1.mul h2
  have heq : (fun y : ℝ ↦ (2 / y ^ 2) * Real.exp (-2 *
      ∑' n : ℕ, gaussianQ (y * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1))) =ᶠ[𝓝 x]
      siegmundNu := by
    filter_upwards [Ioi_mem_nhds hx_pos] with y hy
    exact (siegmundNu_of_pos hy).symm
  exact (hcont_formula.congr heq).continuousWithinAt

end SiegmundNu

/-! ### 2. Spitzer–Sparre Andersen survival representation -/

section SpitzerRepresentation

private lemma convolutionPower_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (gaussianReal m v).convolutionPower n = gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v) := by
  induction n with
  | zero =>
    simp [Measure.convolutionPower_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, gaussianReal_conv_gaussianReal]
    congr 1
    · push_cast; ring
    · push_cast; ring

/-- For an i.i.d. sequence `W` with law `N(-x^2/2, x^2)` (`x > 0`), the upper tail probability of
the `n`-th partial sum (`n ≥ 1`) equals `gaussianQ (x * √n / 2)`. -/
theorem prob_walkSum_pos_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} {x : ℝ} (hx : 0 < x)
    (hind : iIndepFun W P)
    (hW : ∀ j : ℕ, HasLaw (W j) (gaussianReal (-x ^ 2 / 2) ⟨x ^ 2, sq_nonneg x⟩) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | 0 < walkSum W n ω} = gaussianQ (x * Real.sqrt (n : ℝ) / 2) := by
  let v : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩
  have hsum_law : HasLaw (walkSum W n)
      (gaussianReal ((n : ℝ) * (-x ^ 2 / 2)) ((n : ℝ≥0) * v)) P := by
    have h1 : HasLaw (∑ i ∈ Finset.range n, W i)
        ((gaussianReal (-x ^ 2 / 2) v).convolutionPower (Finset.range n).card) P :=
      hind.hasLaw_finset_sum_convolutionPower hW (Finset.range n)
    rw [Finset.card_range, convolutionPower_gaussianReal] at h1
    have hfun : (∑ i ∈ Finset.range n, W i) = walkSum W n := by
      ext ω
      simp [walkSum_def]
    rwa [hfun] at h1
  have hvn_ne : (n : ℝ≥0) * v ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
    intro hv0
    have : x ^ 2 = 0 := congrArg NNReal.toReal hv0
    exact (pow_ne_zero 2 hx.ne') this
  have hset : {ω | 0 < walkSum W n ω} = walkSum W n ⁻¹' Set.Ioi (0 : ℝ) := rfl
  rw [hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hsum_law.aemeasurable measurableSet_Ioi,
    hsum_law.map_eq, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hvn_ne 0,
    gaussianQ_eq_cdf_neg]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_coe : (((n : ℝ≥0) * v : ℝ≥0) : ℝ) = (n : ℝ) * x ^ 2 := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    rfl
  have hsqrt : Real.sqrt (((n : ℝ≥0) * v : ℝ≥0) : ℝ) = Real.sqrt (n : ℝ) * x := by
    rw [hv_coe, Real.sqrt_mul hn_pos.le, Real.sqrt_sq hx.le]
  rw [sub_zero, hsqrt]
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hx.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  rw [hsqn]

private lemma tendsto_one_sub_mul_tsum_pow_mul {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, r ^ n * a n) (𝓝[<] 1) (𝓝 L) := by
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |a n - L| ≤ M := by
    have hdiff : Tendsto (fun n ↦ a n - L) atTop (𝓝 0) := by
      simpa using ha.sub_const L
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiff) 1 zero_lt_one
    let M : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n ↦ |a n - L|)
    have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    refine ⟨M, hM_nonneg, fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (f := fun k ↦ |a k - L|) (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _)
    · have hlt := hN n (by omega)
      rw [Real.dist_eq, sub_zero] at hlt
      exact hlt.le.trans (le_max_left _ _)
  obtain ⟨M, hM_nonneg, hM⟩ := hbdd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha) (ε / 2) (half_pos hε)
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * ((N : ℝ) * M + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hmem : Set.Ioo (1 - δ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hmem] with r hr
  have hr_pos : 0 < r := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith [hr.1]
  have hr_lt1 : r < 1 := hr.2
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hsum_geom : Summable (fun n : ℕ ↦ r ^ n) :=
    summable_geometric_of_lt_one hr_pos.le hr_lt1
  have hsum_diff : Summable (fun n : ℕ ↦ r ^ n * (a n - L)) := by
    refine Summable.of_norm_bounded (hsum_geom.mul_right M) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg hr_pos.le n)
  have hsum_a : Summable (fun n : ℕ ↦ r ^ n * a n) := by
    have hadd := hsum_diff.add (hsum_geom.mul_right L)
    exact hadd.congr fun n ↦ by ring
  have hgeom_val : (1 - r) * ∑' n : ℕ, r ^ n * L = L := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr_pos.le hr_lt1, ← mul_assoc,
      mul_inv_cancel₀ h1r_pos.ne', one_mul]
  have hsub_eq : (1 - r) * (∑' n : ℕ, r ^ n * a n) - L =
      (1 - r) * ∑' n : ℕ, r ^ n * (a n - L) := by
    calc
      (1 - r) * (∑' n : ℕ, r ^ n * a n) - L
          = (1 - r) * (∑' n : ℕ, r ^ n * a n) - (1 - r) * ∑' n : ℕ, r ^ n * L := by
            rw [hgeom_val]
      _ = (1 - r) * ((∑' n : ℕ, r ^ n * a n) - ∑' n : ℕ, r ^ n * L) := by ring
      _ = (1 - r) * ∑' n : ℕ, (r ^ n * a n - r ^ n * L) := by
            rw [← hsum_a.tsum_sub (hsum_geom.mul_right L)]
      _ = (1 - r) * ∑' n : ℕ, r ^ n * (a n - L) := by
            congr 1; exact tsum_congr fun n ↦ by ring
  rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos h1r_pos]
  rw [← hsum_diff.sum_add_tsum_nat_add N]
  have hhead : |∑ n ∈ Finset.range N, r ^ n * (a n - L)| ≤ (N : ℝ) * M := by
    calc
      |∑ n ∈ Finset.range N, r ^ n * (a n - L)|
          ≤ ∑ n ∈ Finset.range N, |r ^ n * (a n - L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range N, M := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [abs_mul, abs_pow, abs_of_pos hr_pos]
            calc
              r ^ n * |a n - L| ≤ 1 * M :=
                mul_le_mul (pow_le_one₀ hr_pos.le hr_lt1.le) (hM n) (abs_nonneg _) zero_le_one
              _ = M := one_mul M
      _ = (N : ℝ) * M := by simp
  have htail_sum : Summable (fun n : ℕ ↦ r ^ (n + N) * (a (n + N) - L)) :=
    (summable_nat_add_iff N).mpr hsum_diff
  have htail_maj : Summable (fun n : ℕ ↦ (r ^ N * (ε / 2)) * r ^ n) :=
    hsum_geom.mul_left _
  have htail : |∑' n : ℕ, r ^ (n + N) * (a (n + N) - L)| ≤ r ^ N * (ε / 2) * (1 - r)⁻¹ := by
    have h1 : ‖∑' n : ℕ, r ^ (n + N) * (a (n + N) - L)‖ ≤
        ∑' n : ℕ, ‖r ^ (n + N) * (a (n + N) - L)‖ :=
      norm_tsum_le_tsum_norm htail_sum.norm
    have h2 : ∑' n : ℕ, ‖r ^ (n + N) * (a (n + N) - L)‖ ≤
        ∑' n : ℕ, (r ^ N * (ε / 2)) * r ^ n := by
      refine htail_sum.norm.tsum_le_tsum (fun n ↦ ?_) htail_maj
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr_pos, pow_add]
      have hdist : |a (n + N) - L| ≤ ε / 2 := by
        simpa [Real.dist_eq] using (hN (n + N) (Nat.le_add_left N n)).le
      calc
        r ^ n * r ^ N * |a (n + N) - L| ≤ r ^ n * r ^ N * (ε / 2) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = r ^ N * (ε / 2) * r ^ n := by ring
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1] at h2
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hhead_lt : (1 - r) * ((N : ℝ) * M) < ε / 2 := by
    have h1r_lt : 1 - r < δ := by linarith [hr.1]
    have hδ_le : δ ≤ ε / (2 * ((N : ℝ) * M + 1)) := min_le_right _ _
    have h1r_lt' : 1 - r < ε / (2 * ((N : ℝ) * M + 1)) := h1r_lt.trans_le hδ_le
    have hden_pos : 0 < (N : ℝ) * M + 1 := by positivity
    calc
      (1 - r) * ((N : ℝ) * M) ≤ (1 - r) * ((N : ℝ) * M + 1) := by nlinarith
      _ < (ε / (2 * ((N : ℝ) * M + 1))) * ((N : ℝ) * M + 1) :=
        mul_lt_mul_of_pos_right h1r_lt' hden_pos
      _ = ε / 2 := by field_simp [hden_pos.ne']
  have htail_le : (1 - r) * (r ^ N * (ε / 2) * (1 - r)⁻¹) ≤ ε / 2 := by
    have hcancel : (1 - r) * (r ^ N * (ε / 2) * (1 - r)⁻¹) = r ^ N * (ε / 2) := by
      field_simp [h1r_pos.ne']
    rw [hcancel]
    have hrN : r ^ N ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
    nlinarith
  calc
    (1 - r) * |∑ n ∈ Finset.range N, r ^ n * (a n - L) +
        ∑' n : ℕ, r ^ (n + N) * (a (n + N) - L)|
        ≤ (1 - r) * (|∑ n ∈ Finset.range N, r ^ n * (a n - L)| +
            |∑' n : ℕ, r ^ (n + N) * (a (n + N) - L)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) h1r_pos.le
    _ ≤ (1 - r) * ((N : ℝ) * M + r ^ N * (ε / 2) * (1 - r)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add hhead htail) h1r_pos.le
    _ = (1 - r) * ((N : ℝ) * M) + (1 - r) * (r ^ N * (ε / 2) * (1 - r)⁻¹) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_lt htail_le
    _ = ε := add_halves ε

private lemma tendsto_weakSurvivalProb_forall_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ}
    (hW : ∀ j : ℕ, AEMeasurable (W j) P) :
    Tendsto (weakSurvivalProb P W) atTop (𝓝 (P.real {ω | ∀ n : ℕ, walkSum W n ω ≤ 0})) := by
  let E : ℕ → Set Ω := fun n ↦ {ω | ∀ k ∈ Finset.Icc 1 n, walkSum W k ω ≤ 0}
  have hE_meas : ∀ n : ℕ, NullMeasurableSet (E n) P := fun n ↦ by
    have hEq : E n = ⋂ k ∈ Finset.Icc 1 n, walkSum W k ⁻¹' Set.Iic (0 : ℝ) := by
      ext ω; simp [E]
    rw [hEq]
    refine NullMeasurableSet.biInter (Set.to_countable _) fun k _ ↦ ?_
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hW i).nullMeasurableSet_preimage
      measurableSet_Iic
  have hE_anti : Antitone E := fun m n hmn ω hω k hk ↦
    hω k (Finset.Icc_subset_Icc_right hmn hk)
  have hInter : ⋂ n : ℕ, E n = {ω | ∀ n : ℕ, walkSum W n ω ≤ 0} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, E, Finset.mem_Icc]
    refine ⟨fun h n ↦ ?_, fun h n k _ ↦ h k⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [walkSum_def]
    · exact h n n ⟨hn_pos, le_rfl⟩
  have hlim : Tendsto (fun n ↦ P (E n)) atTop (𝓝 (P (⋂ n, E n))) :=
    tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top P (E 0)⟩
  have hreal : Tendsto (fun n ↦ (P (E n)).toReal) atTop (𝓝 ((P (⋂ n, E n)).toReal)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp hlim
  rw [hInter] at hreal
  exact hreal

/-- **Spitzer infinite-horizon weak survival limit**: for any i.i.d. real-valued random walk `W`
satisfying `Summable (fun n ↦ P(S_{n+1} > 0) / (n + 1))`, the finite-horizon weak survival
probabilities `weakSurvivalProb P W n` converge to
`exp (-∑' n, P(S_{n+1} > 0) / (n + 1))`. -/
theorem tendsto_weakSurvivalProb_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hind : iIndepFun W P)
    (hident : ∀ j : ℕ, IdentDistrib (W j) (W 0) P P)
    (hsum : Summable (fun n : ℕ ↦ P.real {ω | 0 < walkSum W (n + 1) ω} / ((n : ℝ) + 1))) :
    Tendsto (weakSurvivalProb P W) atTop
      (𝓝 (Real.exp (-∑' n : ℕ, P.real {ω | 0 < walkSum W (n + 1) ω} / ((n : ℝ) + 1)))) := by
  let L : ℝ := P.real {ω | ∀ n : ℕ, walkSum W n ω ≤ 0}
  have hp_lim : Tendsto (weakSurvivalProb P W) atTop (𝓝 L) :=
    tendsto_weakSurvivalProb_forall_nonpos fun j ↦ (hident j).aemeasurable_fst
  have hLHS : Tendsto
      (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, r ^ n * weakSurvivalProb P W n) (𝓝[<] 1) (𝓝 L) :=
    tendsto_one_sub_mul_tsum_pow_mul hp_lim
  let c : ℕ → ℝ := fun k ↦ P.real {ω | 0 < walkSum W (k + 1) ω} / ((k : ℝ) + 1)
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦ div_nonneg measureReal_nonneg (by positivity)
  have htsum_lim :
      Tendsto (fun r : ℝ ↦ ∑' k : ℕ, r ^ (k + 1) * c k) (𝓝[<] 1) (𝓝 (∑' k : ℕ, c k)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_) ?_
    · have h1 : Tendsto (fun r : ℝ ↦ r ^ (k + 1) * c k) (𝓝 (1 : ℝ))
          (𝓝 ((1 : ℝ) ^ (k + 1) * c k)) :=
        ((continuous_pow (k + 1)).tendsto 1).mul_const (c k)
      rw [one_pow, one_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr k
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr.1, abs_of_nonneg (hc_nonneg k)]
      calc
        r ^ (k + 1) * c k ≤ 1 * c k :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hr.1.le hr.2.le) (hc_nonneg k)
        _ = c k := one_mul _
  have hRHS : Tendsto (fun r : ℝ ↦ Real.exp (-∑' k : ℕ, r ^ (k + 1) * c k))
      (𝓝[<] 1) (𝓝 (Real.exp (-∑' k : ℕ, c k))) :=
    (Real.continuous_exp.tendsto _).comp htsum_lim.neg
  have heq : (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, r ^ n * weakSurvivalProb P W n) =ᶠ[𝓝[<] 1]
      (fun r : ℝ ↦ Real.exp (-∑' k : ℕ, r ^ (k + 1) * c k)) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
    have hr_Ioo : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hspitzer := tsum_pow_mul_weakSurvivalProb_eq_exp hind hident hr_Ioo
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hr_abs
    have hcompl : ∀ k : ℕ,
        P.real {ω | walkSum W (k + 1) ω ≤ 0} = 1 - P.real {ω | 0 < walkSum W (k + 1) ω} := by
      intro k
      have hae : AEMeasurable (walkSum W (k + 1)) P :=
        Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
      have hgt_m : NullMeasurableSet {ω | 0 < walkSum W (k + 1) ω} P :=
        hae.nullMeasurableSet_preimage measurableSet_Ioi
      have hd : Disjoint {ω | walkSum W (k + 1) ω ≤ 0} {ω | 0 < walkSum W (k + 1) ω} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (show walkSum W (k + 1) _ ≤ 0 from h1)
            (show 0 < walkSum W (k + 1) _ from h2)
      have huniv : {ω | walkSum W (k + 1) ω ≤ 0} ∪ {ω | 0 < walkSum W (k + 1) ω} = Set.univ := by
        ext ω; simp [le_or_gt]
      have hadd := measure_union₀ hgt_m hd.aedisjoint
      rw [huniv, measure_univ] at hadd
      have hreal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_one,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
      have hreal' : 1 =
          P.real {ω | walkSum W (k + 1) ω ≤ 0} + P.real {ω | 0 < walkSum W (k + 1) ω} := hreal
      linarith
    have hsum_rc : Summable (fun k : ℕ ↦ r ^ (k + 1) * c k) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hr.1.le _) (hc_nonneg k))
        (fun k ↦ ?_) hsum
      calc
        r ^ (k + 1) * c k ≤ 1 * c k :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hr.1.le hr.2.le) (hc_nonneg k)
        _ = c k := one_mul _
    have hexp_arg :
        ∑' k : ℕ, r ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum W (k + 1) ω ≤ 0} =
          -Real.log (1 - r) - ∑' k : ℕ, r ^ (k + 1) * c k := by
      have hcongr :
          (fun k : ℕ ↦ r ^ (k + 1) / ((k : ℝ) + 1) * P.real {ω | walkSum W (k + 1) ω ≤ 0}) =
          (fun k : ℕ ↦ r ^ (k + 1) / ((k : ℝ) + 1) - r ^ (k + 1) * c k) := by
        ext k
        rw [hcompl k]
        dsimp only [c]
        ring
      rw [hcongr, hlog.summable.tsum_sub hsum_rc, hlog.tsum_eq]
    rw [hspitzer, hexp_arg]
    calc
      (1 - r) * Real.exp (-Real.log (1 - r) - ∑' k : ℕ, r ^ (k + 1) * c k)
          = Real.exp (Real.log (1 - r)) *
              Real.exp (-Real.log (1 - r) - ∑' k : ℕ, r ^ (k + 1) * c k) := by
            rw [Real.exp_log h1r_pos]
      _ = Real.exp (Real.log (1 - r) + (-Real.log (1 - r) - ∑' k : ℕ, r ^ (k + 1) * c k)) := by
            rw [← Real.exp_add]
      _ = Real.exp (-∑' k : ℕ, r ^ (k + 1) * c k) := by congr 1; ring
  have hL_eq : L = Real.exp (-∑' k : ℕ, c k) :=
    tendsto_nhds_unique hLHS (hRHS.congr' heq.symm)
  rwa [hL_eq] at hp_lim

/-- **Spitzer infinite-horizon weak survival formula**: for any i.i.d. real-valued random walk `W`
satisfying `Summable (fun n ↦ P(S_{n+1} > 0) / (n + 1))`,
`P(∀ n, S_n ≤ 0) = exp (-∑' n, P(S_{n+1} > 0) / (n + 1))`. -/
theorem prob_forall_walkSum_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hind : iIndepFun W P)
    (hident : ∀ j : ℕ, IdentDistrib (W j) (W 0) P P)
    (hsum : Summable (fun n : ℕ ↦ P.real {ω | 0 < walkSum W (n + 1) ω} / ((n : ℝ) + 1))) :
    P.real {ω | ∀ n : ℕ, walkSum W n ω ≤ 0} =
      Real.exp (-∑' n : ℕ, P.real {ω | 0 < walkSum W (n + 1) ω} / ((n : ℝ) + 1)) :=
  tendsto_nhds_unique
    (tendsto_weakSurvivalProb_forall_nonpos fun j ↦ (hident j).aemeasurable_fst)
    (tendsto_weakSurvivalProb_atTop hind hident hsum)

/-- **Siegmund–Spitzer survival representation**: for `x > 0` and an i.i.d. sequence `W` with law
`N(-x^2/2, x^2)`, `siegmundNu x = (2 / x ^ 2) * P(∀ n, walkSum W n ≤ 0) ^ 2`. -/
theorem siegmundNu_eq_two_div_sq_mul_prob_forall_walkSum_nonpos_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ} {x : ℝ} (hx : 0 < x) (hind : iIndepFun W P)
    (hW : ∀ j : ℕ, HasLaw (W j) (gaussianReal (-x ^ 2 / 2) ⟨x ^ 2, sq_nonneg x⟩) P) :
    siegmundNu x = (2 / x ^ 2) * (P.real {ω | ∀ n : ℕ, walkSum W n ω ≤ 0}) ^ 2 := by
  have hident : ∀ j : ℕ, IdentDistrib (W j) (W 0) P P := fun j ↦
    ⟨(hW j).aemeasurable, (hW 0).aemeasurable, (hW j).map_eq.trans (hW 0).map_eq.symm⟩
  have hterm : ∀ n : ℕ,
      P.real {ω | 0 < walkSum W (n + 1) ω} / ((n : ℝ) + 1) =
        gaussianQ (x * Real.sqrt ((n : ℝ) + 1) / 2) / ((n : ℝ) + 1) := fun n ↦ by
    have h := prob_walkSum_pos_gaussian hx hind hW (Nat.succ_pos n)
    push_cast at h
    rw [h]
  have hsum : Summable (fun n : ℕ ↦ P.real {ω | 0 < walkSum W (n + 1) ω} / ((n : ℝ) + 1)) :=
    (summable_gaussianQ_div hx).congr fun n ↦ (hterm n).symm
  have hsurv := prob_forall_walkSum_nonpos hind hident hsum
  simp_rw [hterm] at hsurv
  rw [siegmundNu_of_pos hx, hsurv, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- Rearranged **Siegmund–Spitzer survival representation**: for `x > 0` and an i.i.d. sequence `W`
with law `N(-x^2/2, x^2)`, `(x ^ 2 / 2) * siegmundNu x = P(∀ n, walkSum W n ≤ 0) ^ 2`. -/
theorem sq_div_two_mul_siegmundNu_eq_prob_forall_walkSum_nonpos_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ} {x : ℝ} (hx : 0 < x) (hind : iIndepFun W P)
    (hW : ∀ j : ℕ, HasLaw (W j) (gaussianReal (-x ^ 2 / 2) ⟨x ^ 2, sq_nonneg x⟩) P) :
    (x ^ 2 / 2) * siegmundNu x = (P.real {ω | ∀ n : ℕ, walkSum W n ω ≤ 0}) ^ 2 := by
  rw [siegmundNu_eq_two_div_sq_mul_prob_forall_walkSum_nonpos_sq hx hind hW, ← mul_assoc]
  field_simp [hx.ne']

/-- Concrete Gaussian product-space realization of the Siegmund–Spitzer identity on
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (-x^2 / 2) ⟨x^2, sq_nonneg x⟩)`. -/
theorem siegmundNu_eq_infinitePi_gaussian {x : ℝ} (hx : 0 < x) :
    siegmundNu x = (2 / x ^ 2) *
      ((Measure.infinitePi (fun _ : ℕ ↦
        gaussianReal (-x ^ 2 / 2) ⟨x ^ 2, sq_nonneg x⟩)).real
        {ω : ℕ → ℝ | ∀ n : ℕ, walkSum (fun j (ω' : ℕ → ℝ) ↦ ω' j) n ω ≤ 0}) ^ 2 := by
  let v : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩
  let ρ : Measure ℝ := gaussianReal (-x ^ 2 / 2) v
  have hρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (gaussianReal _ v))
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  have hP : IsProbabilityMeasure P := inferInstance
  let W : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hind : iIndepFun W P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (u : ℝ) ↦ u) fun _ ↦ measurable_id
  have hW : ∀ j : ℕ, HasLaw (W j) ρ P := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j).hasLaw
  exact siegmundNu_eq_two_div_sq_mul_prob_forall_walkSum_nonpos_sq hx hind hW

-- Non-vacuity witness for the Siegmund–Spitzer survival representation on `Measure.infinitePi`.
example {x : ℝ} (hx : 0 < x) :
    ∃ (P : Measure (ℕ → ℝ)) (W : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun W P ∧
      (∀ j : ℕ, HasLaw (W j) (gaussianReal (-x ^ 2 / 2) ⟨x ^ 2, sq_nonneg x⟩) P) ∧
      siegmundNu x = (2 / x ^ 2) * (P.real {ω | ∀ n : ℕ, walkSum W n ω ≤ 0}) ^ 2 := by
  let v : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩
  let ρ : Measure ℝ := gaussianReal (-x ^ 2 / 2) v
  have hρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (gaussianReal _ v))
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  have hP : IsProbabilityMeasure P := inferInstance
  let W : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hind : iIndepFun W P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (u : ℝ) ↦ u) fun _ ↦ measurable_id
  have hW : ∀ j : ℕ, HasLaw (W j) ρ P := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j).hasLaw
  exact ⟨P, W, hP, hind, hW, siegmundNu_eq_infinitePi_gaussian hx⟩

end SpitzerRepresentation

/-! ### 3. Siegmund's overshoot constant and exponential approximation -/

section OvershootConstant

private lemma inv_add_one_lt_one_sub_exp_div {t : ℝ} (ht : 0 < t) :
    1 / (1 + t) < (1 - Real.exp (-t)) / t := by
  have h1 : 1 + t < Real.exp t := by linarith [Real.add_one_lt_exp ht.ne']
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_lt_div_iff₀ (by positivity) ht]
  nlinarith [Real.exp_pos t]

private lemma one_sub_exp_div_lt_inv_add_half {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-t)) / t < 1 / (1 + t / 2) := by
  let h : ℝ → ℝ := fun s ↦ (1 + s / 2) * Real.exp (-s) - (1 - s / 2)
  have hderiv : ∀ s : ℝ, HasDerivAt h ((1 / 2) * (1 - (1 + s) * Real.exp (-s))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id' s).div_const 2).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id' s).neg.exp
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-(1 / 2)) s := by
      simpa using ((hasDerivAt_id' s).div_const 2).const_sub 1
    refine ((h1.mul h2).sub h3).congr_deriv ?_
    ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Differentiable.continuous fun s ↦ (hderiv s).differentiableAt).continuousOn ?_
    intro s hs
    rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hderiv s).deriv]
    have h1 : 1 + s < Real.exp s := by linarith [Real.add_one_lt_exp hs.ne']
    have hprod : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
    nlinarith
  have hpos : 0 < h t := by
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hmono (Set.mem_Ici.mpr le_rfl) ht.le ht
  rw [div_lt_div_iff₀ ht (by positivity)]
  dsimp only [h] at hpos
  linarith

private lemma log_one_add_mul_sq_div_sq_integrable_and_integral {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.log (1 + c * u ^ 2) / u ^ 2) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), Real.log (1 + c * u ^ 2) / u ^ 2 = Real.pi * Real.sqrt c := by
  let s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc.le
  let F : ℝ → ℝ := fun u ↦ 2 * s * Real.arctan (s * u) - Real.log (1 + c * u ^ 2) / u
  have hF0 : F 0 = 0 := by simp [F]
  have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have h1 : ContinuousWithinAt (fun u : ℝ ↦ 2 * s * Real.arctan (s * u)) (Set.Ici 0) 0 :=
      (continuous_const.mul (Real.continuous_arctan.comp
        (continuous_const.mul continuous_id))).continuousWithinAt
    have h2 : ContinuousWithinAt (fun u : ℝ ↦ Real.log (1 + c * u ^ 2) / u) (Set.Ici 0) 0 := by
      rw [ContinuousWithinAt, show Real.log (1 + c * (0 : ℝ) ^ 2) / 0 = 0 by simp]
      refine squeeze_zero' ?_ ?_ (by
        have hlin : Tendsto (fun u : ℝ ↦ c * u) (𝓝[≥] (0 : ℝ)) (𝓝 (c * 0)) :=
          (continuous_const.mul continuous_id).continuousWithinAt
        simpa using hlin)
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have h1cu : 1 ≤ 1 + c * u ^ 2 := by nlinarith [sq_nonneg u]
        exact div_nonneg (Real.log_nonneg h1cu) hu
      · filter_upwards [self_mem_nhdsWithin] with u hu
        rcases eq_or_lt_of_le hu with rfl | hu_pos
        · simp
        · have hlog_le : Real.log (1 + c * u ^ 2) ≤ c * u ^ 2 := by
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + c * u ^ 2)]
          rw [div_le_iff₀ hu_pos]
          nlinarith
    exact h1.sub h2
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Real.log (1 + c * u ^ 2) / u ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hden_pos : 0 < 1 + c * u ^ 2 := by positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * s * Real.arctan (s * y))
        (2 * c / (1 + c * u ^ 2)) u := by
      have ha : HasDerivAt (fun y : ℝ ↦ Real.arctan (s * y))
          ((1 / (1 + (s * u) ^ 2)) * s) u :=
        (Real.hasDerivAt_arctan (s * u)).comp u (by simpa using (hasDerivAt_id' u).const_mul s)
      refine (ha.const_mul (2 * s)).congr_deriv ?_
      rw [mul_pow, hs_sq]
      field_simp [hden_pos.ne']
      rw [hs_sq]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + c * y ^ 2))
        (2 * c * u / (1 + c * u ^ 2)) u := by
      have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + c * y ^ 2) (2 * c * u) u := by
        have hp : HasDerivAt (fun y : ℝ ↦ c * y ^ 2) (c * (2 * u)) u := by
          simpa using (hasDerivAt_pow 2 u).const_mul c
        simpa [mul_comm, mul_left_comm, mul_assoc] using hp.const_add 1
      exact hpoly.log hden_pos.ne'
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + c * y ^ 2) / y)
        (2 * c / (1 + c * u ^ 2) - Real.log (1 + c * u ^ 2) / u ^ 2) u := by
      refine (hlog.div (hasDerivAt_id' u) hu_pos.ne').congr_deriv ?_
      field_simp [hu_pos.ne', hden_pos.ne']
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hnonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.log (1 + c * u ^ 2) / u ^ 2 := fun u _ ↦
    div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u])) (sq_nonneg u)
  have htop : Tendsto F atTop (𝓝 (Real.pi * s)) := by
    have h1 : Tendsto (fun u : ℝ ↦ 2 * s * Real.arctan (s * u)) atTop (𝓝 (Real.pi * s)) := by
      have harc : Tendsto (fun u : ℝ ↦ Real.arctan (s * u)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_id.const_mul_atTop hs_pos)
      have hmul := harc.const_mul (2 * s)
      have hval : 2 * s * (Real.pi / 2) = Real.pi * s := by ring
      rwa [hval] at hmul
    have h2 : Tendsto (fun u : ℝ ↦ Real.log (1 + c * u ^ 2) / u) atTop (𝓝 0) := by
      have hsqrt_atTop : Tendsto (fun u : ℝ ↦ Real.sqrt u) atTop atTop :=
        Real.tendsto_sqrt_atTop
      have hmaj : Tendsto
          (fun u : ℝ ↦ 4 * Real.sqrt (Real.sqrt (1 + c)) / Real.sqrt u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_atTop
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u])) hu.le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := by linarith
        have h1cu_pos : 0 < 1 + c * u ^ 2 := by positivity
        let r : ℝ := Real.sqrt (Real.sqrt (1 + c * u ^ 2))
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1cu_pos)
        have hr4 : r ^ 4 = 1 + c * u ^ 2 := by
          dsimp only [r]
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt h1cu_pos.le]
        have hlog_le : Real.log (1 + c * u ^ 2) ≤ 4 * r := by
          rw [← hr4, Real.log_pow]
          have hlr : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
          push_cast
          linarith
        have hcu_le : 1 + c * u ^ 2 ≤ (1 + c) * u ^ 2 := by nlinarith
        have hr_le : r ≤ Real.sqrt (Real.sqrt (1 + c)) * Real.sqrt u := by
          have hstep1 : Real.sqrt (1 + c * u ^ 2) ≤ Real.sqrt (1 + c) * u := by
            calc
              Real.sqrt (1 + c * u ^ 2) ≤ Real.sqrt ((1 + c) * u ^ 2) :=
                Real.sqrt_le_sqrt hcu_le
              _ = Real.sqrt (1 + c) * Real.sqrt (u ^ 2) := Real.sqrt_mul (by positivity) _
              _ = Real.sqrt (1 + c) * u := by rw [Real.sqrt_sq hu_pos.le]
          calc
            r = Real.sqrt (Real.sqrt (1 + c * u ^ 2)) := rfl
            _ ≤ Real.sqrt (Real.sqrt (1 + c) * u) := Real.sqrt_le_sqrt hstep1
            _ = Real.sqrt (Real.sqrt (1 + c)) * Real.sqrt u :=
              Real.sqrt_mul (Real.sqrt_nonneg _) _
        have hdiv : Real.sqrt u / u = (Real.sqrt u)⁻¹ := by
          have hs_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
          rw [div_eq_iff hu_pos.ne']
          calc
            Real.sqrt u = (Real.sqrt u)⁻¹ * (Real.sqrt u * Real.sqrt u) := by
              rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
            _ = (Real.sqrt u)⁻¹ * u := by rw [Real.mul_self_sqrt hu_pos.le]
        calc
          Real.log (1 + c * u ^ 2) / u ≤ 4 * r / u := div_le_div_of_nonneg_right hlog_le hu_pos.le
          _ ≤ 4 * (Real.sqrt (Real.sqrt (1 + c)) * Real.sqrt u) / u :=
            div_le_div_of_nonneg_right (by linarith) hu_pos.le
          _ = 4 * Real.sqrt (Real.sqrt (1 + c)) * (Real.sqrt u / u) := by ring
          _ = 4 * Real.sqrt (Real.sqrt (1 + c)) / Real.sqrt u := by
            rw [hdiv, div_eq_mul_inv]
    simpa only [sub_zero] using h1.sub h2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv hnonneg htop, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont0 hderiv hnonneg htop, hF0, sub_zero]

/-- Siegmund's overshoot constant
$$\rho_+ = -\frac{1}{\pi} \int_0^\infty \frac{1}{u^2}
  \log\left(\frac{2(1 - e^{-u^2/2})}{u^2}\right) du \approx 0.5826.$$ -/
noncomputable def siegmundRhoPlus : ℝ :=
  -(1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ),
    (1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2)

/-- Definitional integral formula for `PaperLib.ProbabilityTheory.siegmundRhoPlus`. -/
theorem siegmundRhoPlus_def :
    siegmundRhoPlus =
      -(1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ),
        (1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2) := by rfl

private lemma siegmundRhoPlus_integrand_bounds {u : ℝ} (hu : 0 < u) :
    Real.log (1 + (1 / 4) * u ^ 2) / u ^ 2 <
      -((1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2)) ∧
    -((1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2)) <
      Real.log (1 + (1 / 2) * u ^ 2) / u ^ 2 := by
  let t : ℝ := u ^ 2 / 2
  have ht : 0 < t := by positivity
  have harg : 2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2 = (1 - Real.exp (-t)) / t := by
    dsimp only [t]
    field_simp [hu.ne']
  have hlb := inv_add_one_lt_one_sub_exp_div ht
  have hub := one_sub_exp_div_lt_inv_add_half ht
  have hmid_pos : 0 < (1 - Real.exp (-t)) / t := lt_trans (by positivity) hlb
  have hlog_lb : -Real.log (1 + t) < Real.log ((1 - Real.exp (-t)) / t) := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < 1 / (1 + t)) hlb
    rwa [one_div, Real.log_inv] at h
  have hlog_ub : Real.log ((1 - Real.exp (-t)) / t) < -Real.log (1 + t / 2) := by
    have h := Real.log_lt_log hmid_pos hub
    rwa [one_div, Real.log_inv] at h
  have ht1 : 1 + t = 1 + (1 / 2) * u ^ 2 := by dsimp only [t]; ring
  have ht2 : 1 + t / 2 = 1 + (1 / 4) * u ^ 2 := by dsimp only [t]; ring
  rw [harg]
  have hu2 : 0 < u ^ 2 := by positivity
  constructor
  · rw [← ht2, show -((1 / u ^ 2) * Real.log ((1 - Real.exp (-t)) / t)) =
      (-Real.log ((1 - Real.exp (-t)) / t)) / u ^ 2 by ring]
    exact div_lt_div_of_pos_right (by linarith) hu2
  · rw [← ht1, show -((1 / u ^ 2) * Real.log ((1 - Real.exp (-t)) / t)) =
      (-Real.log ((1 - Real.exp (-t)) / t)) / u ^ 2 by ring]
    exact div_lt_div_of_pos_right (by linarith) hu2

private lemma continuousOn_siegmundRhoPlus_integrand :
    ContinuousOn (fun u : ℝ ↦ (1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2))
      (Set.Ioi 0) := by
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_const.div (continuous_pow 2).continuousOn fun u hu ↦
      pow_ne_zero 2 (ne_of_gt hu)
  · refine ContinuousOn.log ?_ fun u hu ↦ ?_
    · refine (continuousOn_const.mul (continuousOn_const.sub ?_)).div
        (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2 (ne_of_gt hu)
      exact (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)).continuousOn
    · have hu_pos : 0 < u := hu
      have hexp_lt : Real.exp (-u ^ 2 / 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact (div_pos (mul_pos two_pos (sub_pos.mpr hexp_lt)) (sq_pos_of_pos hu_pos)).ne'

/-- The improper integrand defining `PaperLib.ProbabilityTheory.siegmundRhoPlus` is integrable on
`(0, ∞)`. -/
theorem integrableOn_siegmundRhoPlus_integrand :
    IntegrableOn
      (fun u : ℝ ↦ (1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  have hdom :=
    (log_one_add_mul_sq_div_sq_integrable_and_integral (by norm_num : (0 : ℝ) < 1 / 2)).1
  refine hdom.mono'
    (continuousOn_siegmundRhoPlus_integrand.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hbd := siegmundRhoPlus_integrand_bounds hu
  have hlog_nn : 0 ≤ Real.log (1 + (1 / 4 : ℝ) * u ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg u])
  have hneg_pos : 0 < -((1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2)) :=
    lt_of_le_of_lt (div_nonneg hlog_nn (sq_nonneg u)) hbd.1
  rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
  exact hbd.2.le

private lemma setIntegral_Ioi_pos_of_continuousOn_pos {h : ℝ → ℝ}
    (hint : IntegrableOn h (Set.Ioi (0 : ℝ)))
    (hcont : ContinuousOn h (Set.Ioi (0 : ℝ)))
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < h u) :
    0 < ∫ u in Set.Ioi (0 : ℝ), h u := by
  have hIcc_sub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦
    lt_of_lt_of_le zero_lt_one hu.1
  have h12 : 0 < ∫ u in (1 : ℝ)..2, h u :=
    intervalIntegral.integral_pos (by norm_num) (hcont.mono hIcc_sub)
      (fun u hu ↦ (hpos u (lt_trans zero_lt_one hu.1)).le)
      ⟨1, ⟨le_rfl, by norm_num⟩, hpos 1 zero_lt_one⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] at h12
  have hle : ∫ u in Set.Ioc (1 : ℝ) 2, h u ≤ ∫ u in Set.Ioi (0 : ℝ), h u := by
    refine setIntegral_mono_set hint ?_
      (Eventually.of_forall fun u (hu : u ∈ Set.Ioc (1 : ℝ) 2) ↦ lt_trans zero_lt_one hu.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hpos u hu).le
  exact h12.trans_le hle

/-- Strict lower bound `1 / 2 < siegmundRhoPlus`. -/
theorem half_lt_siegmundRhoPlus : 1 / 2 < siegmundRhoPlus := by
  let g : ℝ → ℝ := fun u ↦ -((1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2))
  let lb : ℝ → ℝ := fun u ↦ Real.log (1 + (1 / 4) * u ^ 2) / u ^ 2
  have hlb_data := log_one_add_mul_sq_div_sq_integrable_and_integral (by norm_num : (0 : ℝ) < 1 / 4)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_siegmundRhoPlus_integrand.neg
  have hlb_cont : ContinuousOn lb (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.div (ContinuousOn.log ?_ fun u _ ↦ by positivity)
      (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2 (ne_of_gt hu)
    exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
  have hdiff_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (g u - lb u) :=
    setIntegral_Ioi_pos_of_continuousOn_pos (hg_int.sub hlb_data.1)
      (continuousOn_siegmundRhoPlus_integrand.neg.sub hlb_cont)
      fun u hu ↦ sub_pos.mpr (siegmundRhoPlus_integrand_bounds hu).1
  rw [integral_sub hg_int hlb_data.1, hlb_data.2] at hdiff_pos
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hdiff_pos
  have hrho : siegmundRhoPlus = (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [siegmundRhoPlus_def]
    simp only [g, integral_neg]
    ring
  rw [hrho, one_div_mul_eq_div, lt_div_iff₀ Real.pi_pos]
  linarith

/-- Strict upper bound `siegmundRhoPlus < (Real.sqrt 2)⁻¹` ($\approx 0.7071$). -/
theorem siegmundRhoPlus_lt_inv_sqrt_two : siegmundRhoPlus < (Real.sqrt 2)⁻¹ := by
  let g : ℝ → ℝ := fun u ↦ -((1 / u ^ 2) * Real.log (2 * (1 - Real.exp (-u ^ 2 / 2)) / u ^ 2))
  let ub : ℝ → ℝ := fun u ↦ Real.log (1 + (1 / 2) * u ^ 2) / u ^ 2
  have hub_data := log_one_add_mul_sq_div_sq_integrable_and_integral (by norm_num : (0 : ℝ) < 1 / 2)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_siegmundRhoPlus_integrand.neg
  have hub_cont : ContinuousOn ub (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.div (ContinuousOn.log ?_ fun u _ ↦ by positivity)
      (continuous_pow 2).continuousOn fun u hu ↦ pow_ne_zero 2 (ne_of_gt hu)
    exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
  have hdiff_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (ub u - g u) :=
    setIntegral_Ioi_pos_of_continuousOn_pos (hub_data.1.sub hg_int)
      (hub_cont.sub continuousOn_siegmundRhoPlus_integrand.neg)
      fun u hu ↦ sub_pos.mpr (siegmundRhoPlus_integrand_bounds hu).2
  rw [integral_sub hub_data.1 hg_int, hub_data.2] at hdiff_pos
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [one_div, Real.sqrt_inv]
  rw [hsqrt] at hdiff_pos
  have hrho : siegmundRhoPlus = (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [siegmundRhoPlus_def]
    simp only [g, integral_neg]
    ring
  rw [hrho, one_div, inv_mul_eq_div, div_lt_iff₀ Real.pi_pos]
  linarith

/-- Siegmund's overshoot constant `PaperLib.ProbabilityTheory.siegmundRhoPlus` is strictly
positive. -/
theorem siegmundRhoPlus_pos : 0 < siegmundRhoPlus :=
  lt_trans (by norm_num) half_lt_siegmundRhoPlus

/-- Strict upper bound `siegmundRhoPlus < 1`. -/
theorem siegmundRhoPlus_lt_one : siegmundRhoPlus < 1 := by
  have h1 : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  exact siegmundRhoPlus_lt_inv_sqrt_two.trans h1

/-- Siegmund's exponential approximation $\exp(-\rho_+ x)$ to
`PaperLib.ProbabilityTheory.siegmundNu`. -/
noncomputable def siegmundNuApprox (x : ℝ) : ℝ :=
  Real.exp (-siegmundRhoPlus * x)

/-- Definitional formula for `PaperLib.ProbabilityTheory.siegmundNuApprox`. -/
theorem siegmundNuApprox_def (x : ℝ) :
    siegmundNuApprox x = Real.exp (-siegmundRhoPlus * x) := by rfl

/-- At the origin, `PaperLib.ProbabilityTheory.siegmundNuApprox` equals `1`. -/
@[simp, grind =]
theorem siegmundNuApprox_zero : siegmundNuApprox 0 = 1 := by
  simp [siegmundNuApprox_def]

/-- `PaperLib.ProbabilityTheory.siegmundNuApprox` is strictly positive at every real point. -/
theorem siegmundNuApprox_pos (x : ℝ) : 0 < siegmundNuApprox x :=
  Real.exp_pos _

/-- `PaperLib.ProbabilityTheory.siegmundNuApprox` is strictly decreasing on `ℝ`. -/
theorem strictAnti_siegmundNuApprox : StrictAnti siegmundNuApprox := by
  intro x y hxy
  rw [siegmundNuApprox_def, siegmundNuApprox_def, Real.exp_lt_exp]
  nlinarith [siegmundRhoPlus_pos]

/-- Multiplicative addition law for `PaperLib.ProbabilityTheory.siegmundNuApprox`. -/
theorem siegmundNuApprox_add (x y : ℝ) :
    siegmundNuApprox (x + y) = siegmundNuApprox x * siegmundNuApprox y := by
  rw [siegmundNuApprox_def, siegmundNuApprox_def, siegmundNuApprox_def, ← Real.exp_add]
  congr 1
  ring

/-- Squaring law `siegmundNuApprox x ^ 2 = siegmundNuApprox (2 * x)`. -/
theorem siegmundNuApprox_sq (x : ℝ) : siegmundNuApprox x ^ 2 = siegmundNuApprox (2 * x) := by
  rw [sq, ← siegmundNuApprox_add, two_mul]

/-- `PaperLib.ProbabilityTheory.siegmundNuApprox` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_siegmundNuApprox : Continuous siegmundNuApprox := by
  rw [funext siegmundNuApprox_def]
  fun_prop

/-- `PaperLib.ProbabilityTheory.siegmundNuApprox` decays to `0` as `x → +∞`. -/
theorem tendsto_siegmundNuApprox_atTop : Tendsto siegmundNuApprox atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ -siegmundRhoPlus * x) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop siegmundRhoPlus_pos)
    exact h.congr fun x ↦ by dsimp only [Function.comp_apply, id]; ring
  exact (Real.tendsto_exp_atBot.comp hneg).congr fun x ↦ (siegmundNuApprox_def x).symm

end OvershootConstant

/-! ### 4. Window-change integral identities -/

section WindowChangeIntegral

/-- **Window-change integral substitution**: for any function `f` continuous on `(0, ∞)` and any
`0 < L`, `0 < b`, `0 < w₀ ≤ w₁`, the change of variables $u = b / \sqrt{L t}$ transforms
$\int_{w_0/L}^{w_1/L} f(b / \sqrt{L t}) / (4 t^2)\,dt$ into
$(L / b^2) \int_{b/\sqrt{w_1}}^{b/\sqrt{w_0}} (u f(u) / 2)\,du$. -/
theorem integral_window_change_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) {L b w₀ w₁ : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hw₀ : 0 < w₀) (hw : w₀ ≤ w₁) :
    ∫ t in (w₀ / L)..(w₁ / L), f (b / Real.sqrt (L * t)) / (4 * t ^ 2) =
      (L / b ^ 2) * ∫ u in (b / Real.sqrt w₁)..(b / Real.sqrt w₀), u * f u / 2 := by
  let φ : ℝ → ℝ := fun t ↦ b / Real.sqrt (L * t)
  let φ' : ℝ → ℝ := fun t ↦ -(b / (2 * t * Real.sqrt (L * t)))
  let g : ℝ → ℝ := fun u ↦ -(u * f u / 2)
  have ha_le : w₀ / L ≤ w₁ / L := div_le_div_of_nonneg_right hw hL.le
  have ht_pos : ∀ t ∈ Set.uIcc (w₀ / L) (w₁ / L), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le ha_le] at ht
    exact lt_of_lt_of_le (div_pos hw₀ hL) ht.1
  have hderiv : ∀ t ∈ Set.uIcc (w₀ / L) (w₁ / L), HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht0 : 0 < t := ht_pos t ht
    have hLt_pos : 0 < L * t := mul_pos hL ht0
    have h1 : HasDerivAt (fun s : ℝ ↦ L * s) L t := by
      simpa using (hasDerivAt_id' t).const_mul L
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (L * s)) (L / (2 * Real.sqrt (L * t))) t := by
      refine (h1.sqrt hLt_pos.ne').congr_deriv ?_
      ring
    have h3 : HasDerivAt φ
        ((0 * Real.sqrt (L * t) - b * (L / (2 * Real.sqrt (L * t)))) / (Real.sqrt (L * t)) ^ 2)
        t :=
      (hasDerivAt_const t b).fun_div h2 (Real.sqrt_pos.mpr hLt_pos).ne'
    refine h3.congr_deriv ?_
    dsimp only [φ']
    rw [Real.sq_sqrt hLt_pos.le]
    field_simp [hL.ne', ht0.ne', (Real.sqrt_pos.mpr hLt_pos).ne']
    ring
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (w₀ / L) (w₁ / L)) := by
    refine ContinuousOn.neg ?_
    refine continuousOn_const.div ?_ fun t ht ↦ ?_
    · exact (continuousOn_const.mul continuousOn_id).mul
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
    · have ht0 : 0 < t := ht_pos t ht
      positivity
  have hφ_pos : ∀ u ∈ φ '' Set.uIcc (w₀ / L) (w₁ / L), 0 < u := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht_pos t ht
    dsimp only [φ]
    positivity
  have hg_cont : ContinuousOn g (φ '' Set.uIcc (w₀ / L) (w₁ / L)) := by
    refine ContinuousOn.neg ?_
    refine (continuousOn_id.mul (hf.mono hφ_pos)).div_const 2
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hφ'_cont hg_cont
  have hφa : φ (w₀ / L) = b / Real.sqrt w₀ := by
    dsimp only [φ]
    rw [mul_div_cancel₀ _ hL.ne']
  have hφb : φ (w₁ / L) = b / Real.sqrt w₁ := by
    dsimp only [φ]
    rw [mul_div_cancel₀ _ hL.ne']
  rw [hφa, hφb, intervalIntegral.integral_symm (b / Real.sqrt w₁) (b / Real.sqrt w₀)] at hsub
  have hRHS_eq : -(∫ u in (b / Real.sqrt w₁)..(b / Real.sqrt w₀), g u) =
      ∫ u in (b / Real.sqrt w₁)..(b / Real.sqrt w₀), u * f u / 2 := by
    dsimp only [g]
    rw [intervalIntegral.integral_neg, neg_neg]
  have hLHS_eq :
      (∫ t in (w₀ / L)..(w₁ / L), (g ∘ φ) t * φ' t) =
        (b ^ 2 / L) * ∫ t in (w₀ / L)..(w₁ / L), f (b / Real.sqrt (L * t)) / (4 * t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht0 : 0 < t := ht_pos t ht
    have hLt_pos : 0 < L * t := mul_pos hL ht0
    have hsq : Real.sqrt (L * t) ^ 2 = L * t := Real.sq_sqrt hLt_pos.le
    dsimp only [Function.comp_apply, g, φ, φ']
    have hsqrt_ne : Real.sqrt (L * t) ≠ 0 := (Real.sqrt_pos.mpr hLt_pos).ne'
    field_simp [hL.ne', ht0.ne', hsqrt_ne]
    rw [hsq]
    ring
  rw [hLHS_eq, hRHS_eq] at hsub
  have hinv : (L / b ^ 2) * (b ^ 2 / L) = 1 := by field_simp [hL.ne', hb.ne']
  calc
    ∫ t in (w₀ / L)..(w₁ / L), f (b / Real.sqrt (L * t)) / (4 * t ^ 2)
        = (L / b ^ 2) * ((b ^ 2 / L) *
            ∫ t in (w₀ / L)..(w₁ / L), f (b / Real.sqrt (L * t)) / (4 * t ^ 2)) := by
          rw [← mul_assoc, hinv, one_mul]
    _ = (L / b ^ 2) * ∫ u in (b / Real.sqrt w₁)..(b / Real.sqrt w₀), u * f u / 2 := by
          rw [hsub]

/-- Window-change integral identity specialized to `fun u ↦ siegmundNu u ^ 2`. -/
theorem integral_siegmundNu_sq_window_change {L b w₀ w₁ : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hw₀ : 0 < w₀) (hw : w₀ ≤ w₁) :
    ∫ t in (w₀ / L)..(w₁ / L), siegmundNu (b / Real.sqrt (L * t)) ^ 2 / (4 * t ^ 2) =
      (L / b ^ 2) * ∫ u in (b / Real.sqrt w₁)..(b / Real.sqrt w₀),
        u * siegmundNu u ^ 2 / 2 :=
  integral_window_change_of_continuousOn (continuousOn_siegmundNu_Ioi.pow 2) hL hb hw₀ hw

/-- One-dimensional windowed-GLRT integral identity for `PaperLib.ProbabilityTheory.siegmundNu`
weighted by the standard Gaussian density `gaussianPDFReal 0 1 b`. -/
theorem integral_siegmundNu_sq_window_change_1d {L b w₀ w₁ : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hw₀ : 0 < w₀) (hw : w₀ ≤ w₁) :
    b ^ 3 * gaussianPDFReal 0 1 b *
      ∫ t in (w₀ / L)..(w₁ / L), siegmundNu (b / Real.sqrt (L * t)) ^ 2 / (4 * t ^ 2) =
    L * b * gaussianPDFReal 0 1 b *
      ∫ u in (b / Real.sqrt w₁)..(b / Real.sqrt w₀), u * siegmundNu u ^ 2 / 2 := by
  rw [integral_siegmundNu_sq_window_change hL hb hw₀ hw, ← mul_assoc]
  congr 1
  field_simp [hb.ne']

/-- Multivariate windowed-GLRT integral identity for `PaperLib.ProbabilityTheory.siegmundNu`
weighted by the chi-square tail prefactor
`(b^2 / 2) ^ (N / 2 - 1) * exp (-b^2 / 2) / Γ(N / 2)`. -/
theorem integral_siegmundNu_sq_window_change_multivariate {N L b w₀ w₁ : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hw₀ : 0 < w₀) (hw : w₀ ≤ w₁) :
    (b ^ 2 / 2) ^ (N / 2 - 1) * Real.exp (-b ^ 2 / 2) / Real.Gamma (N / 2) *
      ∫ t in (w₀ / L)..(w₁ / L),
        b ^ 4 / (4 * t ^ 2) * siegmundNu (b / Real.sqrt (L * t)) ^ 2 =
    2 * L * ((b ^ 2 / 2) ^ (N / 2) * Real.exp (-b ^ 2 / 2) / Real.Gamma (N / 2)) *
      ∫ u in (b / Real.sqrt w₁)..(b / Real.sqrt w₀), u * siegmundNu u ^ 2 / 2 := by
  have hint_eq :
      (∫ t in (w₀ / L)..(w₁ / L), b ^ 4 / (4 * t ^ 2) * siegmundNu (b / Real.sqrt (L * t)) ^ 2) =
        b ^ 4 * ∫ t in (w₀ / L)..(w₁ / L),
          siegmundNu (b / Real.sqrt (L * t)) ^ 2 / (4 * t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hint_eq, integral_siegmundNu_sq_window_change hL hb hw₀ hw]
  have hrpow : (b ^ 2 / 2) ^ (N / 2 - 1) * (b ^ 2 / 2) = (b ^ 2 / 2) ^ (N / 2) := by
    have hb2 : (0 : ℝ) < b ^ 2 / 2 := by positivity
    calc
      (b ^ 2 / 2) ^ (N / 2 - 1) * (b ^ 2 / 2)
          = (b ^ 2 / 2) ^ (N / 2 - 1) * (b ^ 2 / 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (b ^ 2 / 2) ^ (N / 2 - 1 + 1) := (Real.rpow_add hb2 _ _).symm
      _ = (b ^ 2 / 2) ^ (N / 2) := by rw [sub_add_cancel]
  have hpref :
      (b ^ 2 / 2) ^ (N / 2 - 1) * Real.exp (-b ^ 2 / 2) / Real.Gamma (N / 2) *
        (b ^ 4 * (L / b ^ 2)) =
      2 * L * ((b ^ 2 / 2) ^ (N / 2) * Real.exp (-b ^ 2 / 2) / Real.Gamma (N / 2)) := by
    have hb4 : b ^ 4 * (L / b ^ 2) = 2 * L * (b ^ 2 / 2) := by
      field_simp [hb.ne']
    rw [hb4, ← hrpow]
    ring
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (b ^ 4), hpref]

end WindowChangeIntegral

end PaperLib.ProbabilityTheory
