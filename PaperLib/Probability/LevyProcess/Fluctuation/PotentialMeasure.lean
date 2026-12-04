module

public import PaperLib.Probability.LevyProcess.ScaleFunction
public import PaperLib.Probability.LevyProcess.ScaleFunctionExistence
public import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
public import PaperLib.Probability.LevyProcess.TwoSidedExit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second Scale Function and Killed Potential Densities for Spectrally Negative Lévy Processes

This module develops the analytic and probabilistic theory of the second $q$-scale function
$Z^{(q)}$ and the killed potential densities on $(0, \infty)$ and $[0, a]$ for spectrally negative
Lévy processes, under standard Lean axioms.

## Main Definitions

* `ProbabilityTheory.LevyFluctuation.secondScaleFunction`: the second $q$-scale function
  $Z^{(q)}(x) = 1 + q \int_0^x W^{(q)}(y)\,\mathrm{d}y$ for $x \ge 0$, extended by $1$ on
  $(-\infty, 0)$.
* `ProbabilityTheory.LevyFluctuation.killedHalfLinePotentialDensity`: the killed half-line
  $q$-potential density $u^{(q)}(x, y) = e^{-\Phi(q) y} W^{(q)}(x) - W^{(q)}(x - y)$.
* `ProbabilityTheory.LevyFluctuation.intervalPotentialDensity`: the two-sided exit $q$-potential
  density $u_a^{(q)}(x, y) = W^{(q)}(x) W^{(q)}(a - y) / W^{(q)}(a) - W^{(q)}(x - y)$ on $[0, a]$.

## Main Results

* Continuity, differentiability, monotonicity, convexity on $\mathbb{R}$, and the Laplace transform
  $\int_0^\infty e^{-wx} Z^{(q)}(x)\,\mathrm{d}x = \psi(w) / (w(\psi(w) - q))$ for $w > \Phi(q)$.
* Nonnegativity, Laplace-resolvent identity, total-mass identity, and probabilistic verification
  via first downward passage times and joint $(L, I)$ laws for `killedHalfLinePotentialDensity`.
* Nonnegativity from log-concavity, total-mass and two-sided exit-time resolvent identities, and
  convergence as $a \to \infty$ to `killedHalfLinePotentialDensity` for `intervalPotentialDensity`.
* Concrete positive and negative witnesses for linear drift, standard Brownian motion, and
  non-log-concave functions.
-/

public section
noncomputable section

namespace ProbabilityTheory.LevyFluctuation

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Section 1: Second `q`-Scale Function -/

section SecondScaleFunction

/-- The **second $q$-scale function** associated with a scale function $W : \mathbb{R} \to
\mathbb{R}$ and discount rate $q \in \mathbb{R}$, defined by
$Z^{(q)}(x) = 1 + q \int_0^x W(y)\,\mathrm{d}y$ for $x \ge 0$ and $Z^{(q)}(x) = 1$ for $x < 0$. -/
def secondScaleFunction (q : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then scaleFunctionK q W x else 1

/-- Unfolding identity for `secondScaleFunction`. -/
theorem secondScaleFunction_def (q : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    secondScaleFunction q W x = if 0 ≤ x then scaleFunctionK q W x else 1 := by
  rfl

/-- For `x ≥ 0`, `secondScaleFunction q W x` agrees with `scaleFunctionK q W x`. -/
@[simp, grind =]
theorem secondScaleFunction_of_nonneg (q : ℝ) (W : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    secondScaleFunction q W x = scaleFunctionK q W x := by
  rw [secondScaleFunction_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- For `x < 0`, `secondScaleFunction q W x = 1`. -/
@[simp, grind =]
theorem secondScaleFunction_of_neg (q : ℝ) (W : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    secondScaleFunction q W x = 1 := by
  rw [secondScaleFunction_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- At `x = 0`, `secondScaleFunction q W 0 = 1`. -/
@[grind =]
theorem secondScaleFunction_zero (q : ℝ) (W : ℝ → ℝ) :
    secondScaleFunction q W 0 = 1 := by
  rw [secondScaleFunction_of_nonneg q W le_rfl, scaleFunctionK_zero]

/-- At discount rate `q = 0`, `secondScaleFunction 0 W x = 1` for all `x`. -/
@[simp, grind =]
theorem secondScaleFunction_zero_rate (W : ℝ → ℝ) (x : ℝ) :
    secondScaleFunction 0 W x = 1 := by
  rw [secondScaleFunction_def]
  split_ifs
  · exact scaleFunctionK_zero_rate W x
  · rfl

/-- When `W` is a `q`-scale function for `ψ`, `secondScaleFunction q W` coincides with
`scaleFunctionK q W` everywhere on `ℝ`. -/
theorem secondScaleFunction_eq_scaleFunctionK_of_isScaleFunction {ψ : ℝ → ℝ} {q : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) (x : ℝ) :
    secondScaleFunction q W x = scaleFunctionK q W x := by
  by_cases hx : 0 ≤ x
  · exact secondScaleFunction_of_nonneg q W hx
  · push Not at hx
    rw [secondScaleFunction_of_neg q W hx, scaleFunctionK_def, scaleFunctionBar_def]
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have hzero : ∫ y in (0 : ℝ)..x, W y = 0 := by
      rw [intervalIntegral.integral_symm]
      have hsub : ∫ y in x..0, W y = ∫ _ in x..0, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with y hy hmem
        rw [Set.uIoc_of_le hx.le] at hmem
        exact hW.eq_zero_of_neg (lt_of_le_of_ne hmem.2 hy)
      rw [hsub, intervalIntegral.integral_zero, neg_zero]
    rw [hzero, mul_zero, add_zero]

/-- `1 ≤ secondScaleFunction q W x` for all `x : ℝ` when `0 ≤ q` and `W ≥ 0` on `[0, ∞)`. -/
theorem one_le_secondScaleFunction {q : ℝ} (hq : 0 ≤ q) {W : ℝ → ℝ}
    (hW : ∀ y ≥ 0, 0 ≤ W y) (x : ℝ) :
    1 ≤ secondScaleFunction q W x := by
  by_cases hx : 0 ≤ x
  · rw [secondScaleFunction_of_nonneg q W hx]
    exact one_le_scaleFunctionK hq hW hx
  · rw [secondScaleFunction_of_neg q W (not_le.mp hx)]

/-- `0 < secondScaleFunction q W x` for all `x : ℝ` when `0 ≤ q` and `W ≥ 0` on `[0, ∞)`. -/
theorem secondScaleFunction_pos {q : ℝ} (hq : 0 ≤ q) {W : ℝ → ℝ}
    (hW : ∀ y ≥ 0, 0 ≤ W y) (x : ℝ) :
    0 < secondScaleFunction q W x :=
  lt_of_lt_of_le zero_lt_one (one_le_secondScaleFunction hq hW x)

/-- `secondScaleFunction q W` is continuous on all of `ℝ` whenever `W` is continuous on `[0, ∞)`. -/
theorem continuous_secondScaleFunction (q : ℝ) {W : ℝ → ℝ} (hW : ContinuousOn W (Ici 0)) :
    Continuous (secondScaleFunction q W) := by
  have h1 : ContinuousOn (secondScaleFunction q W) (Ici 0) :=
    (continuousOn_scaleFunctionK q hW).congr fun x hx ↦ secondScaleFunction_of_nonneg q W hx
  have h2 : ContinuousOn (secondScaleFunction q W) (Iic 0) := by
    refine (continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact secondScaleFunction_zero q W
    · exact secondScaleFunction_of_neg q W hlt
  have hunion : ContinuousOn (secondScaleFunction q W) (Iic 0 ∪ Ici 0) :=
    h2.union_of_isClosed h1 isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at hunion
  exact continuousOn_univ.mp hunion

/-- On `[0, ∞)`, `secondScaleFunction q W` has right/within derivative `q * W x`. -/
theorem hasDerivWithinAt_secondScaleFunction_Ici (q : ℝ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (secondScaleFunction q W) (q * W x) (Ici 0) x := by
  have hK : HasDerivWithinAt (scaleFunctionK q W) (q * W x) (Ici 0) x := by
    have hbar := (hasDerivWithinAt_scaleFunctionBar hW hx).const_mul q
    have hadd := hbar.const_add (1 : ℝ)
    exact hadd.congr (fun y _ ↦ scaleFunctionK_def q W y) (scaleFunctionK_def q W x)
  exact hK.congr (fun y hy ↦ secondScaleFunction_of_nonneg q W hy)
    (secondScaleFunction_of_nonneg q W hx)

/-- For `x > 0`, `secondScaleFunction q W` is differentiable with derivative `q * W x`. -/
theorem hasDerivAt_secondScaleFunction_of_pos (q : ℝ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Ici 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (secondScaleFunction q W) (q * W x) x := by
  refine (hasDerivAt_scaleFunctionK q hW hx).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact secondScaleFunction_of_nonneg q W hy.out.le

/-- For `x < 0`, `secondScaleFunction q W` is differentiable with derivative `0`. -/
theorem hasDerivAt_secondScaleFunction_of_neg (q : ℝ) (W : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (secondScaleFunction q W) 0 x := by
  refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact secondScaleFunction_of_neg q W hy

/-- If `W` is continuous on `[0, ∞)` and `W 0 = 0`, then `secondScaleFunction q W` is
differentiable at `0` with derivative `0`. -/
theorem hasDerivAt_secondScaleFunction_zero (q : ℝ) {W : ℝ → ℝ}
    (hW : ContinuousOn W (Ici 0)) (hW0 : W 0 = 0) :
    HasDerivAt (secondScaleFunction q W) 0 0 := by
  have hright : HasDerivWithinAt (secondScaleFunction q W) 0 (Ici 0) 0 := by
    simpa [hW0] using hasDerivWithinAt_secondScaleFunction_Ici q hW le_rfl
  have hleft : HasDerivWithinAt (secondScaleFunction q W) 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (1 : ℝ)).congr (fun y hy ↦ ?_)
      (secondScaleFunction_zero q W)
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact secondScaleFunction_zero q W
    · exact secondScaleFunction_of_neg q W hlt
  have hunion : HasDerivWithinAt (secondScaleFunction q W) 0 (Iic 0 ∪ Ici 0) 0 :=
    hleft.union hright
  rw [Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

/-- `secondScaleFunction q W` is monotone on `ℝ` for `0 ≤ q`, continuous nonnegative `W` on
`[0, ∞)`. -/
theorem monotone_secondScaleFunction {q : ℝ} (hq : 0 ≤ q) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_nn : ∀ y ≥ 0, 0 ≤ W y) :
    Monotone (secondScaleFunction q W) := by
  intro x y hxy
  by_cases hy : 0 ≤ y
  · by_cases hx : 0 ≤ x
    · rw [secondScaleFunction_of_nonneg q W hx, secondScaleFunction_of_nonneg q W hy,
        scaleFunctionK_def, scaleFunctionK_def]
      have hbar := monotoneOn_scaleFunctionBar hW_cont hW_nn hx hy hxy
      nlinarith
    · rw [secondScaleFunction_of_neg q W (not_le.mp hx)]
      exact one_le_secondScaleFunction hq hW_nn y
  · rw [secondScaleFunction_of_neg q W (lt_of_le_of_lt hxy (not_le.mp hy)),
      secondScaleFunction_of_neg q W (not_le.mp hy)]

private lemma integral_sub_le_mul_of_monotoneOn {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    (hW_mono : MonotoneOn W (Ici 0)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (v - u) * W u ≤ ∫ t in u..v, W t ∧ ∫ t in u..v, W t ≤ (v - u) * W v := by
  have hint : IntervalIntegrable W volume u v :=
    (hW_cont.mono (by
      rw [Set.uIcc_of_le huv]
      exact fun t ht ↦ le_trans hu ht.1)).intervalIntegrable
  have hconst_u : IntervalIntegrable (fun _ : ℝ ↦ W u) volume u v := intervalIntegrable_const
  have hconst_v : IntervalIntegrable (fun _ : ℝ ↦ W v) volume u v := intervalIntegrable_const
  constructor
  · have h1 := intervalIntegral.integral_mono_on huv hconst_u hint fun t ht ↦
      hW_mono hu (le_trans hu ht.1) ht.1
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  · have h2 := intervalIntegral.integral_mono_on huv hint hconst_v fun t ht ↦
      hW_mono (le_trans hu ht.1) (le_trans hu huv) ht.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h2

private lemma convex_comb_secondScaleFunction_of_le {q : ℝ} (hq : 0 ≤ q) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_mono : MonotoneOn W (Ici 0))
    {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    secondScaleFunction q W (a * x + b * y) ≤
      a * secondScaleFunction q W x + b * secondScaleFunction q W y := by
  set m := a * x + b * y
  have hxm : x ≤ m := by nlinarith
  have hmy : m ≤ y := by nlinarith
  have hm0 : 0 ≤ m := le_trans hx hxm
  have hy0 : 0 ≤ y := le_trans hm0 hmy
  rw [secondScaleFunction_of_nonneg q W hm0, secondScaleFunction_of_nonneg q W hx,
    secondScaleFunction_of_nonneg q W hy0, scaleFunctionK_def, scaleFunctionK_def,
    scaleFunctionK_def, scaleFunctionBar_def, scaleFunctionBar_def, scaleFunctionBar_def]
  have hint_xm : IntervalIntegrable W volume x m :=
    (hW_cont.mono (by
      rw [Set.uIcc_of_le hxm]; exact fun t ht ↦ le_trans hx ht.1)).intervalIntegrable
  have hint_my : IntervalIntegrable W volume m y :=
    (hW_cont.mono (by
      rw [Set.uIcc_of_le hmy]; exact fun t ht ↦ le_trans hm0 ht.1)).intervalIntegrable
  have hint_0x : IntervalIntegrable W volume 0 x :=
    (hW_cont.mono (by rw [Set.uIcc_of_le hx]; exact fun t ht ↦ ht.1)).intervalIntegrable
  have hint_0m : IntervalIntegrable W volume 0 m :=
    (hW_cont.mono (by rw [Set.uIcc_of_le hm0]; exact fun t ht ↦ ht.1)).intervalIntegrable
  have hsplit1 : (∫ t in (0 : ℝ)..m, W t) - ∫ t in (0 : ℝ)..x, W t = ∫ t in x..m, W t := by
    have := intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xm
    linarith
  have hsplit2 : (∫ t in (0 : ℝ)..y, W t) - ∫ t in (0 : ℝ)..m, W t = ∫ t in m..y, W t := by
    have := intervalIntegral.integral_add_adjacent_intervals hint_0m hint_my
    linarith
  have hub := (integral_sub_le_mul_of_monotoneOn hW_cont hW_mono hx hxm).2
  have hlb := (integral_sub_le_mul_of_monotoneOn hW_cont hW_mono hm0 hmy).1
  have hmx : m - x = b * (y - x) := by dsimp only [m]; nlinarith
  have hym : y - m = a * (y - x) := by dsimp only [m]; nlinarith
  have hkey : a * (∫ t in x..m, W t) ≤ b * (∫ t in m..y, W t) := by
    calc a * (∫ t in x..m, W t)
        ≤ a * ((m - x) * W m) := mul_le_mul_of_nonneg_left hub ha
      _ = b * ((y - m) * W m) := by rw [hmx, hym]; ring
      _ ≤ b * (∫ t in m..y, W t) := mul_le_mul_of_nonneg_left hlb hb
  have hqkey : q * (a * (∫ t in x..m, W t)) ≤ q * (b * (∫ t in m..y, W t)) :=
    mul_le_mul_of_nonneg_left hkey hq
  have hdiff :
      a * (1 + q * ∫ t in (0 : ℝ)..x, W t) + b * (1 + q * ∫ t in (0 : ℝ)..y, W t) -
        (1 + q * ∫ t in (0 : ℝ)..m, W t) =
      q * (b * ∫ t in m..y, W t) - q * (a * ∫ t in x..m, W t) := by
    rw [← hsplit1, ← hsplit2]
    linear_combination (1 + q * ∫ t in (0 : ℝ)..m, W t) * hab
  linarith

/-- `secondScaleFunction q W` is convex on `[0, ∞)` when `0 ≤ q` and `W` is continuous and
monotone on `[0, ∞)`. -/
theorem convexOn_secondScaleFunction_Ici {q : ℝ} (hq : 0 ≤ q) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_mono : MonotoneOn W (Ici 0)) :
    ConvexOn ℝ (Ici 0) (secondScaleFunction q W) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact convex_comb_secondScaleFunction_of_le hq hW_cont hW_mono hx hxy ha hb hab
  · have h := convex_comb_secondScaleFunction_of_le hq hW_cont hW_mono hy hyx hb ha (by linarith)
    rw [add_comm (b * y) (a * x)] at h
    linarith

private lemma convex_comb_secondScaleFunction_univ_of_le {q : ℝ} (hq : 0 ≤ q) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_mono : MonotoneOn W (Ici 0))
    (hW_nn : ∀ y ≥ 0, 0 ≤ W y) {x y a b : ℝ} (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    secondScaleFunction q W (a * x + b * y) ≤
      a * secondScaleFunction q W x + b * secondScaleFunction q W y := by
  set m := a * x + b * y
  by_cases hm : m ≤ 0
  · have hZm : secondScaleFunction q W m = 1 := by
      rcases eq_or_lt_of_le hm with h0 | hlt
      · rw [h0, secondScaleFunction_zero]
      · exact secondScaleFunction_of_neg q W hlt
    have hZx := one_le_secondScaleFunction hq hW_nn x
    have hZy := one_le_secondScaleFunction hq hW_nn y
    rw [hZm]
    nlinarith
  · push Not at hm
    by_cases hx : 0 ≤ x
    · exact convex_comb_secondScaleFunction_of_le hq hW_cont hW_mono hx hxy ha hb hab
    · push Not at hx
      have hmy : m ≤ y := by nlinarith
      have hy0 : 0 ≤ y := le_trans hm.le hmy
      rw [secondScaleFunction_of_nonneg q W hm.le, secondScaleFunction_of_neg q W hx,
        secondScaleFunction_of_nonneg q W hy0, scaleFunctionK_def, scaleFunctionK_def,
        scaleFunctionBar_def, scaleFunctionBar_def]
      have hint_0m : IntervalIntegrable W volume 0 m :=
        (hW_cont.mono (by rw [Set.uIcc_of_le hm.le]; exact fun t ht ↦ ht.1)).intervalIntegrable
      have hint_my : IntervalIntegrable W volume m y :=
        (hW_cont.mono (by
          rw [Set.uIcc_of_le hmy]; exact fun t ht ↦ le_trans hm.le ht.1)).intervalIntegrable
      have hsplit : (∫ t in (0 : ℝ)..y, W t) - ∫ t in (0 : ℝ)..m, W t = ∫ t in m..y, W t := by
        have := intervalIntegral.integral_add_adjacent_intervals hint_0m hint_my
        linarith
      have hub := (integral_sub_le_mul_of_monotoneOn hW_cont hW_mono le_rfl hm.le).2
      have hlb := (integral_sub_le_mul_of_monotoneOn hW_cont hW_mono hm.le hmy).1
      have hWm_nn : 0 ≤ W m := hW_nn m hm.le
      have hmx : m - x = b * (y - x) := by dsimp only [m]; nlinarith
      have hym : y - m = a * (y - x) := by dsimp only [m]; nlinarith
      have hm_le_mx : m ≤ m - x := by linarith
      have hkey : a * (∫ t in (0 : ℝ)..m, W t) ≤ b * (∫ t in m..y, W t) := by
        calc a * (∫ t in (0 : ℝ)..m, W t)
            ≤ a * ((m - 0) * W m) := mul_le_mul_of_nonneg_left hub ha
          _ = a * (m * W m) := by ring
          _ ≤ a * ((m - x) * W m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le_mx hWm_nn) ha
          _ = b * ((y - m) * W m) := by rw [hmx, hym]; ring
          _ ≤ b * (∫ t in m..y, W t) := mul_le_mul_of_nonneg_left hlb hb
      have hqkey : q * (a * (∫ t in (0 : ℝ)..m, W t)) ≤ q * (b * (∫ t in m..y, W t)) :=
        mul_le_mul_of_nonneg_left hkey hq
      have hdiff :
          a * 1 + b * (1 + q * ∫ t in (0 : ℝ)..y, W t) - (1 + q * ∫ t in (0 : ℝ)..m, W t) =
          q * (b * ∫ t in m..y, W t) - q * (a * ∫ t in (0 : ℝ)..m, W t) := by
        rw [← hsplit]
        linear_combination (1 + q * ∫ t in (0 : ℝ)..m, W t) * hab
      linarith

/-- `secondScaleFunction q W` is convex on all of `ℝ` when `0 ≤ q` and `W` is continuous,
nonnegative, and monotone on `[0, ∞)`. -/
theorem convexOn_secondScaleFunction {q : ℝ} (hq : 0 ≤ q) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_mono : MonotoneOn W (Ici 0))
    (hW_nn : ∀ y ≥ 0, 0 ≤ W y) :
    ConvexOn ℝ Set.univ (secondScaleFunction q W) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact convex_comb_secondScaleFunction_univ_of_le hq hW_cont hW_mono hW_nn hxy ha hb hab
  · have h := convex_comb_secondScaleFunction_univ_of_le hq hW_cont hW_mono hW_nn hyx hb ha
      (by linarith)
    rw [add_comm (b * y) (a * x)] at h
    linarith

private lemma integrableOn_and_integral_exp_mul_scaleFunctionBar {ψ : ℝ → ℝ} {q w : ℝ}
    {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) (hw_pos : 0 < w)
    (hw : laplaceRightInverse ψ q < w) :
    IntegrableOn (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * scaleFunctionBar W x =
        w⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * W y := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hW_aem : AEMeasurable W μ :=
    (hW.continuousOn.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  let G : ℝ × ℝ → ℝ≥0∞ :=
    {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ ENNReal.ofReal (Real.exp (-w * p.1) * W p.2)
  have hG_aem : AEMeasurable G (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hprod_aem : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-w * p.1) * W p.2))
        (μ.prod μ) :=
      ENNReal.measurable_ofReal.comp_aemeasurable <|
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_fst)).aemeasurable).mul hW_aem.comp_snd
    exact hprod_aem.indicator hset
  have hG_x : ∀ x ∈ Ioi (0 : ℝ),
      ∫⁻ y, G (x, y) ∂μ = ENNReal.ofReal (Real.exp (-w * x) * scaleFunctionBar W x) := by
    intro x hx
    have hG_eq : (fun y ↦ G (x, y)) =
        (Iic x).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-w * x) * W y)) := by
      ext y; simp [G, Set.indicator, Set.mem_Iic]
    rw [hG_eq, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic]
    have hint_Ioc : IntegrableOn (fun y ↦ Real.exp (-w * x) * W y) (Ioc 0 x) volume := by
      have hcont : ContinuousOn (fun y ↦ Real.exp (-w * x) * W y) (Icc 0 x) :=
        continuousOn_const.mul (hW.continuousOn.mono fun y hy ↦ hy.1)
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_nonneg _) (hW.nonneg y)),
      ← intervalIntegral.integral_of_le hx.out.le, intervalIntegral.integral_const_mul,
      scaleFunctionBar_def]
  have hG_y : ∀ y ∈ Ioi (0 : ℝ),
      ∫⁻ x, G (x, y) ∂μ = ENNReal.ofReal (w⁻¹ * (Real.exp (-w * y) * W y)) := by
    intro y hy
    have hG_eq : (fun x ↦ G (x, y)) =
        (Ici y).indicator (fun x ↦ ENNReal.ofReal (Real.exp (-w * x) * W y)) := by
      ext x; simp [G, Set.indicator, Set.mem_Ici]
    have hinter : Ici y ∩ Ioi (0 : ℝ) = Ici y :=
      Set.inter_eq_left.mpr fun x hx ↦ lt_of_lt_of_le hy.out hx
    rw [hG_eq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hinter, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hneg : -w < 0 := neg_lt_zero.mpr hw_pos
    have hint_Ioi : IntegrableOn (fun x ↦ Real.exp (-w * x) * W y) (Ioi y) volume :=
      (integrableOn_exp_mul_Ioi hneg y).mul_const (W y)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi
        (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_nonneg _) (hW.nonneg y)),
      integral_mul_const, integral_exp_mul_Ioi hneg y]
    congr 1
    field_simp [hw_pos.ne']
  have htonelli :
      ∫⁻ x, ENNReal.ofReal (Real.exp (-w * x) * scaleFunctionBar W x) ∂μ =
        ∫⁻ y, ENNReal.ofReal (w⁻¹ * (Real.exp (-w * y) * W y)) ∂μ := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (-w * x) * scaleFunctionBar W x) ∂μ
        = ∫⁻ x, ∫⁻ y, G (x, y) ∂μ ∂μ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hG_x x hx).symm
      _ = ∫⁻ p, G p ∂(μ.prod μ) := (lintegral_prod G hG_aem).symm
      _ = ∫⁻ y, ∫⁻ x, G (x, y) ∂μ ∂μ := lintegral_prod_symm G hG_aem
      _ = ∫⁻ y, ENNReal.ofReal (w⁻¹ * (Real.exp (-w * y) * W y)) ∂μ :=
          setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hG_y y hy
  have hint_rhs : IntegrableOn (fun y ↦ w⁻¹ * (Real.exp (-w * y) * W y)) (Ioi 0) volume :=
    (hW.integrableOn_exp_mul hw).const_mul w⁻¹
  have hbar_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-w * x) * scaleFunctionBar W x := fun x hx ↦
    mul_nonneg (Real.exp_nonneg _) (scaleFunctionBar_nonneg (fun y hy ↦ hW.nonneg_of_nonneg hy)
      hx.out.le)
  have hbar_aesm : AEStronglyMeasurable (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) μ := by
    have hcont : ContinuousOn (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) (Ioi 0) :=
      (by fun_prop : Continuous fun x ↦ Real.exp (-w * x)).continuousOn.mul
        ((continuousOn_scaleFunctionBar hW.continuousOn).mono Ioi_subset_Ici_self)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hfin : HasFiniteIntegral (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) μ := by
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ hbar_nn)), htonelli]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
      (ae_of_all _ fun y ↦ mul_nonneg (inv_nonneg.mpr hw_pos.le)
        (mul_nonneg (Real.exp_nonneg _) (hW.nonneg y)))]
    exact ENNReal.ofReal_lt_top
  have hint_lhs : IntegrableOn (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) (Ioi 0) volume :=
    ⟨hbar_aesm, hfin⟩
  refine ⟨hint_lhs, ?_⟩
  have hofReal :
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * scaleFunctionBar W x) =
        ENNReal.ofReal (w⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * W y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbar_nn)),
      htonelli,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs
        (ae_of_all _ fun y ↦ mul_nonneg (inv_nonneg.mpr hw_pos.le)
          (mul_nonneg (Real.exp_nonneg _) (hW.nonneg y))),
      integral_const_mul]
  have hlhs_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * scaleFunctionBar W x :=
    setIntegral_nonneg measurableSet_Ioi hbar_nn
  have hrhs_nn : 0 ≤ w⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * W y :=
    mul_nonneg (inv_nonneg.mpr hw_pos.le)
      (setIntegral_nonneg measurableSet_Ioi fun y _ ↦
        mul_nonneg (Real.exp_nonneg _) (hW.nonneg y))
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hofReal

/-- Integrability of `x ↦ e^{-w x} Z^{(q)}(x)` on `(0, ∞)` for `w > max(0, Φ(q))`. -/
theorem integrableOn_exp_mul_secondScaleFunction {ψ : ℝ → ℝ} {q w : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) (hw_pos : 0 < w) (hw : laplaceRightInverse ψ q < w) :
    IntegrableOn (fun x ↦ Real.exp (-w * x) * secondScaleFunction q W x) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun x ↦ Real.exp (-w * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0
  have h2 : IntegrableOn (fun x ↦ q * (Real.exp (-w * x) * scaleFunctionBar W x)) (Ioi 0) volume :=
    (integrableOn_and_integral_exp_mul_scaleFunctionBar hW hw_pos hw).1.const_mul q
  refine (h1.add h2).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  rw [secondScaleFunction_of_nonneg q W hx.out.le, scaleFunctionK_def]
  ring

/-- **Laplace transform of the second $q$-scale function**: for `hW : IsScaleFunction ψ q W`,
`w > 0`, `w > Φ(q)`, and `ψ w - q ≠ 0`,
$$\int_0^\infty e^{-w x} Z^{(q)}(x)\,\mathrm{d}x = \frac{\psi(w)}{w (\psi(w) - q)}.$$ -/
theorem integral_exp_mul_secondScaleFunction {ψ : ℝ → ℝ} {q w : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) (hw_pos : 0 < w) (hw : laplaceRightInverse ψ q < w)
    (hψ_ne : ψ w - q ≠ 0) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * secondScaleFunction q W x =
      ψ w / (w * (ψ w - q)) := by
  have h1 : IntegrableOn (fun x ↦ Real.exp (-w * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0
  have hbar := integrableOn_and_integral_exp_mul_scaleFunctionBar hW hw_pos hw
  have h2 : IntegrableOn (fun x ↦ q * (Real.exp (-w * x) * scaleFunctionBar W x)) (Ioi 0) volume :=
    hbar.1.const_mul q
  have heq : EqOn (fun x ↦ Real.exp (-w * x) * secondScaleFunction q W x)
      (fun x ↦ Real.exp (-w * x) + q * (Real.exp (-w * x) * scaleFunctionBar W x)) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [secondScaleFunction_of_nonneg q W hx.out.le, scaleFunctionK_def]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_add h1 h2,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0, integral_const_mul, hbar.2,
    hW.integral_exp_mul hw]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp [hw_pos.ne', hψ_ne]
  ring

/-- Convenience form of `integral_exp_mul_secondScaleFunction` when `ψ 0 = 0` and
`ψ → ∞` at `+∞`: `w > Φ(q)` automatically yields `w > 0` and `ψ w > q`. -/
theorem integral_exp_mul_secondScaleFunction_of_tendsto {ψ : ℝ → ℝ} {q w : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop atTop)
    (hw : laplaceRightInverse ψ q < w) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * secondScaleFunction q W x =
      ψ w / (w * (ψ w - q)) := by
  have hΦ_nn : 0 ≤ laplaceRightInverse ψ q := laplaceRightInverse_nonneg h0 htop hW.rate_nonneg
  have hw_pos : 0 < w := lt_of_le_of_lt hΦ_nn hw
  have hψ_gt : q < ψ w := psi_gt_of_gt_laplaceRightInverse h0 htop hW.rate_nonneg hw
  exact integral_exp_mul_secondScaleFunction hW hw_pos hw (sub_ne_zero.mpr hψ_gt.ne')

end SecondScaleFunction

/-! ### Section 2: Killed Half-Line Potential Density -/

section KilledHalfLinePotentialDensity

/-- The **killed half-line $q$-potential density** on $(0, \infty)$:
$$u^{(q)}(x, y) := e^{-\Phi y} W(x) - W(x - y).$$ -/
def killedHalfLinePotentialDensity (Φ : ℝ) (W : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-Φ * y) * W x - W (x - y)

/-- Unfolding identity for `killedHalfLinePotentialDensity`. -/
theorem killedHalfLinePotentialDensity_def (Φ : ℝ) (W : ℝ → ℝ) (x y : ℝ) :
    killedHalfLinePotentialDensity Φ W x y = Real.exp (-Φ * y) * W x - W (x - y) := by
  rfl

/-- For `x < y` and `W` vanishing on `(-∞, 0)`,
`killedHalfLinePotentialDensity Φ W x y = e^{-Φ y} W x`. -/
@[simp, grind =]
theorem killedHalfLinePotentialDensity_of_lt (Φ : ℝ) {W : ℝ → ℝ}
    (hW_neg : ∀ z < 0, W z = 0) {x y : ℝ} (hxy : x < y) :
    killedHalfLinePotentialDensity Φ W x y = Real.exp (-Φ * y) * W x := by
  rw [killedHalfLinePotentialDensity_def, hW_neg (x - y) (sub_neg.mpr hxy), sub_zero]

/-- At `x = 0` with `y > 0` and `W` vanishing on `(-∞, 0)`,
`killedHalfLinePotentialDensity Φ W 0 y = e^{-Φ y} W 0`. -/
@[grind =]
theorem killedHalfLinePotentialDensity_zero_left (Φ : ℝ) {W : ℝ → ℝ}
    (hW_neg : ∀ z < 0, W z = 0) {y : ℝ} (hy : 0 < y) :
    killedHalfLinePotentialDensity Φ W 0 y = Real.exp (-Φ * y) * W 0 :=
  killedHalfLinePotentialDensity_of_lt Φ hW_neg hy

/-- At `y = 0`, `killedHalfLinePotentialDensity Φ W x 0 = 0`. -/
@[simp, grind =]
theorem killedHalfLinePotentialDensity_zero_right (Φ : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    killedHalfLinePotentialDensity Φ W x 0 = 0 := by
  simp [killedHalfLinePotentialDensity_def]

/-- Nonnegativity of `killedHalfLinePotentialDensity Φ W x y` on `[0, ∞) × [0, ∞)` whenever
`z ↦ e^{-Φ z} W(z)` is monotone on `[0, ∞)`. -/
theorem killedHalfLinePotentialDensity_nonneg {Φ : ℝ} {W : ℝ → ℝ}
    (hW_neg : ∀ z < 0, W z = 0) (hW_nn : ∀ z ≥ 0, 0 ≤ W z)
    (hmono : MonotoneOn (fun z ↦ Real.exp (-Φ * z) * W z) (Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ killedHalfLinePotentialDensity Φ W x y := by
  by_cases hxy : x < y
  · rw [killedHalfLinePotentialDensity_of_lt Φ hW_neg hxy]
    exact mul_nonneg (Real.exp_nonneg _) (hW_nn x hx)
  · push Not at hxy
    rw [killedHalfLinePotentialDensity_def]
    have hsub_nn : 0 ≤ x - y := sub_nonneg.mpr hxy
    have hle := hmono hsub_nn hx (by linarith : x - y ≤ x)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (Φ * (x - y))).le
    have hL : Real.exp (Φ * (x - y)) * (Real.exp (-Φ * (x - y)) * W (x - y)) = W (x - y) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : Φ * (x - y) + -Φ * (x - y) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hR : Real.exp (Φ * (x - y)) * (Real.exp (-Φ * x) * W x) = Real.exp (-Φ * y) * W x := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith

section CanonicalScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

private lemma integrable_inf_exp (h : IsLevyProcess P L) {Φ t : ℝ} (hΦ : 0 ≤ Φ) (ht : 0 ≤ t)
    (z : ℝ) :
    Integrable (fun ω ↦ if -z ≤ sInf ((L · ω) '' Icc 0 t) then
      Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) P := by
  have hP := h.isProbabilityMeasure
  have hI_meas : Measurable (fun ω ↦ sInf ((L · ω) '' Icc 0 t)) := by
    have hm := h.measurable_sInf_uncurry.comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω ↦ t))
    simpa [Function.comp_def, max_eq_left ht] using hm
  have hmeas : Measurable (fun ω ↦ if -z ≤ sInf ((L · ω) '' Icc 0 t) then
      Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) :=
    Measurable.ite (measurableSet_le measurable_const hI_meas)
      (Real.continuous_exp.measurable.comp (measurable_const.mul hI_meas)) measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  split_ifs with hle
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ (h.sInf_Icc_nonpos ht ω))
  · simp

private lemma integrableOn_inf_exp_outer (h : IsLevyProcess P L) {q Φ : ℝ} (hq : 0 < q)
    (hΦ : 0 ≤ Φ) (z : ℝ) :
    IntegrableOn (fun t ↦ q * Real.exp (-q * t) *
      ∫ ω, (if -z ≤ sInf ((L · ω) '' Icc 0 t) then
        Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
  have hP := h.isProbabilityMeasure
  let μ : Measure (ℝ × Ω) := (volume.restrict (Ioi (0 : ℝ))).prod P
  let F : ℝ × Ω → ℝ := fun p ↦ q * Real.exp (-q * p.1) *
    (if -z ≤ sInf ((L · p.2) '' Icc 0 (max p.1 0)) then
      Real.exp (Φ * sInf ((L · p.2) '' Icc 0 (max p.1 0))) else 0)
  have hI_m : Measurable (fun p : ℝ × Ω ↦ sInf ((L · p.2) '' Icc 0 (max p.1 0))) :=
    h.measurable_sInf_uncurry.comp measurable_swap
  have hF_m : Measurable F :=
    ((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_fst)))).mul
      (Measurable.ite (measurableSet_le measurable_const hI_m)
        (Real.continuous_exp.measurable.comp (measurable_const.mul hI_m)) measurable_const)
  have hdom : Integrable (fun p : ℝ × Ω ↦ q * Real.exp (-q * p.1)) μ :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q).comp_fst P
  have hF_int : Integrable F μ := by
    refine hdom.mono' hF_m.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hq.le (Real.exp_nonneg _))]
    have hinner : |if -z ≤ sInf ((L · p.2) '' Icc 0 (max p.1 0)) then
        Real.exp (Φ * sInf ((L · p.2) '' Icc 0 (max p.1 0))) else 0| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hΦ (h.sInf_Icc_nonpos (le_max_right _ _) p.2))
      · simp
    calc q * Real.exp (-q * p.1) *
          |if -z ≤ sInf ((L · p.2) '' Icc 0 (max p.1 0)) then
            Real.exp (Φ * sInf ((L · p.2) '' Icc 0 (max p.1 0))) else 0|
        ≤ q * Real.exp (-q * p.1) * 1 :=
          mul_le_mul_of_nonneg_left hinner (mul_nonneg hq.le (Real.exp_nonneg _))
      _ = q * Real.exp (-q * p.1) := mul_one _
  refine IntegrableOn.congr_fun hF_int.integral_prod_left (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only [F]
  simp only [max_eq_left ht.out.le, integral_const_mul]

/-- The exponentially damped canonical $q$-scale function $z \mapsto e^{-\Phi(q) z} W^{(q)}(z)$ is
monotone on $[0, \infty)$ for every $q > 0$. -/
theorem monotoneOn_exp_neg_mul_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    MonotoneOn (fun z ↦ Real.exp (-laplaceRightInverse ψ q * z) *
      canonicalScaleFunction P L ψ q z) (Ici 0) := by
  set Φ := laplaceRightInverse ψ q
  have hΦ : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  intro z₁ hz₁ z₂ hz₂ hle
  dsimp only
  rw [canonicalScaleFunction_def, canonicalScaleFunction_def,
    ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hz₁),
    ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hz₂)]
  have hcancel (z : ℝ) (I : ℝ) :
      Real.exp (-Φ * z) * ((Φ / q) * Real.exp (Φ * z) * I) = (Φ / q) * I := by
    have hmul : Real.exp (-Φ * z) * Real.exp (Φ * z) = 1 := by
      rw [← Real.exp_add]
      have : -Φ * z + Φ * z = 0 := by ring
      rw [this, Real.exp_zero]
    calc Real.exp (-Φ * z) * ((Φ / q) * Real.exp (Φ * z) * I)
        = (Φ / q) * (Real.exp (-Φ * z) * Real.exp (Φ * z)) * I := by ring
      _ = (Φ / q) * I := by rw [hmul, mul_one]
  rw [hcancel z₁, hcancel z₂]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hΦ.le hq.le)
  refine setIntegral_mono_on (integrableOn_inf_exp_outer h.isLevyProcess hq hΦ.le z₁)
    (integrableOn_inf_exp_outer h.isLevyProcess hq hΦ.le z₂) measurableSet_Ioi fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq.le (Real.exp_nonneg _))
  refine integral_mono (integrable_inf_exp h.isLevyProcess hΦ.le ht.out.le z₁)
    (integrable_inf_exp h.isLevyProcess hΦ.le ht.out.le z₂) fun ω ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (le_trans (neg_le_neg hle) h1) h2
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- Unconditional nonnegativity of `killedHalfLinePotentialDensity` for the canonical scale
function ($q > 0$, $x \ge 0$, $y \ge 0$). -/
theorem killedHalfLinePotentialDensity_canonicalScaleFunction_nonneg
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop) {q x y : ℝ}
    (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ killedHalfLinePotentialDensity (laplaceRightInverse ψ q)
      (canonicalScaleFunction P L ψ q) x y :=
  killedHalfLinePotentialDensity_nonneg
    (fun _ hz ↦ canonicalScaleFunction_of_neg P L ψ q hz)
    (fun z _ ↦ canonicalScaleFunction_nonneg h htop hq z)
    (monotoneOn_exp_neg_mul_canonicalScaleFunction h htop hq) hx hy

end CanonicalScale

private lemma integrableOn_and_integral_exp_mul_shift {ψ : ℝ → ℝ} {q w y : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) (hw : laplaceRightInverse ψ q < w) (hy : 0 ≤ y) :
    IntegrableOn (fun x ↦ Real.exp (-w * x) * W (x - y)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * W (x - y) =
        Real.exp (-w * y) * (ψ w - q)⁻¹ := by
  have hint_W : IntegrableOn (fun u ↦ Real.exp (-w * u) * W u) (Ioi 0) volume :=
    hW.integrableOn_exp_mul hw
  have hind_W : Integrable ((Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-w * u) * W u)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hint_W
  have hind_eq :
      (fun x ↦ (Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-w * u) * W u) (x - y)) =
        (Ioi y).indicator (fun x ↦ Real.exp (-w * (x - y)) * W (x - y)) := by
    ext x
    by_cases hx : y < x
    · have h1 : x - y ∈ Ioi (0 : ℝ) := sub_pos.mpr hx
      simp [Set.indicator, h1, show x ∈ Ioi y from hx]
    · have h1 : x - y ∉ Ioi (0 : ℝ) := fun h ↦ hx (sub_pos.mp h)
      simp [Set.indicator, h1, show x ∉ Ioi y from hx]
  have hshift_base : IntegrableOn (fun x ↦ Real.exp (-w * (x - y)) * W (x - y)) (Ioi y) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mp (hind_eq ▸ hind_W.comp_sub_right y)
  have hshift_int : IntegrableOn (fun x ↦ Real.exp (-w * x) * W (x - y)) (Ioi y) volume := by
    refine IntegrableOn.congr_fun (hshift_base.const_mul (Real.exp (-w * y)))
      (fun x _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hne : ∀ᵐ x : ℝ ∂volume.restrict (Ioc 0 y), x ≠ y :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hae : (fun x ↦ Real.exp (-w * x) * W (x - y)) =ᵐ[volume.restrict (Ioc 0 y)]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with x hx hne'
    rw [hW.eq_zero_of_neg (sub_neg.mpr (lt_of_le_of_ne hx.2 hne')), mul_zero]
  have hzero_int : IntegrableOn (fun x ↦ Real.exp (-w * x) * W (x - y)) (Ioc 0 y) volume :=
    (integrableOn_zero (s := Ioc 0 y) (μ := volume)).congr hae.symm
  have hunion : Ioc (0 : ℝ) y ∪ Ioi y = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hy
  have hint_Ioi : IntegrableOn (fun x ↦ Real.exp (-w * x) * W (x - y)) (Ioi 0) volume := by
    rw [← hunion]
    exact hzero_int.union hshift_int
  refine ⟨hint_Ioi, ?_⟩
  rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hzero_int hshift_int]
  have hzero_val : ∫ x in Ioc (0 : ℝ) y, Real.exp (-w * x) * W (x - y) = 0 := by
    rw [integral_congr_ae hae, integral_zero]
  rw [hzero_val, zero_add]
  have hrew : EqOn (fun x ↦ Real.exp (-w * x) * W (x - y))
      (fun x ↦ Real.exp (-w * y) * (Real.exp (-w * (x - y)) * W (x - y))) (Ioi y) := by
    intro x _
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
  have hchg : ∫ x in Ioi y, Real.exp (-w * (x - y)) * W (x - y) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-w * u) * W u := by
    rw [← integral_indicator measurableSet_Ioi, ← hind_eq,
      integral_sub_right_eq_self _ y, integral_indicator measurableSet_Ioi]
  rw [hchg, hW.integral_exp_mul hw]

/-- Integrability of `x ↦ e^{-w x} u^{(q)}(x, y)` on `(0, ∞)` for `w > Φ(q)` and `y ≥ 0`. -/
theorem integrableOn_exp_mul_killedHalfLinePotentialDensity_left {ψ : ℝ → ℝ} {q w Φ y : ℝ}
    {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) (hw : laplaceRightInverse ψ q < w) (hy : 0 ≤ y) :
    IntegrableOn (fun x ↦ Real.exp (-w * x) * killedHalfLinePotentialDensity Φ W x y)
      (Ioi 0) volume := by
  have h1 : IntegrableOn (fun x ↦ Real.exp (-Φ * y) * (Real.exp (-w * x) * W x)) (Ioi 0) volume :=
    (hW.integrableOn_exp_mul hw).const_mul (Real.exp (-Φ * y))
  have h2 := (integrableOn_and_integral_exp_mul_shift hW hw hy).1
  refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  rw [killedHalfLinePotentialDensity_def]
  ring

/-- **Laplace-resolvent identity for `killedHalfLinePotentialDensity`**: for
`hW : IsScaleFunction ψ q W`, `w > Φ(q)`, and `y ≥ 0`,
$$\int_0^\infty e^{-w x} \bigl(e^{-\Phi y} W(x) - W(x - y)\bigr)\,\mathrm{d}x
  = \frac{e^{-\Phi y} - e^{-w y}}{\psi(w) - q}.$$ -/
theorem integral_exp_mul_killedHalfLinePotentialDensity_left {ψ : ℝ → ℝ} {q w Φ y : ℝ}
    {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) (hw : laplaceRightInverse ψ q < w) (hy : 0 ≤ y) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * killedHalfLinePotentialDensity Φ W x y =
      (Real.exp (-Φ * y) - Real.exp (-w * y)) / (ψ w - q) := by
  have h1 : IntegrableOn (fun x ↦ Real.exp (-Φ * y) * (Real.exp (-w * x) * W x)) (Ioi 0) volume :=
    (hW.integrableOn_exp_mul hw).const_mul (Real.exp (-Φ * y))
  have h2 := integrableOn_and_integral_exp_mul_shift hW hw hy
  have heq : EqOn (fun x ↦ Real.exp (-w * x) * killedHalfLinePotentialDensity Φ W x y)
      (fun x ↦ Real.exp (-Φ * y) * (Real.exp (-w * x) * W x) -
        Real.exp (-w * x) * W (x - y)) (Ioi 0) := by
    intro x _
    dsimp only
    rw [killedHalfLinePotentialDensity_def]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub h1 h2.1, integral_const_mul,
    hW.integral_exp_mul hw, h2.2, div_eq_mul_inv, sub_mul]

private lemma integrableOn_and_integral_W_sub_Ioi {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_neg : ∀ z < 0, W z = 0) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y ↦ W (x - y)) (Ioi 0) volume ∧
      ∫ y in Ioi (0 : ℝ), W (x - y) = scaleFunctionBar W x := by
  have hint_Ioc : IntegrableOn (fun y ↦ W (x - y)) (Ioc 0 x) volume := by
    have hcont : ContinuousOn (fun y ↦ W (x - y)) (Icc 0 x) :=
      hW_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ sub_nonneg.mpr hy.2
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_Ioi : IntegrableOn (fun y ↦ W (x - y)) (Ioi x) volume := by
    refine (integrableOn_zero (s := Ioi x) (μ := volume)).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioi
    exact (hW_neg (x - y) (sub_neg.mpr hy.out)).symm
  have hunion : Ioc (0 : ℝ) x ∪ Ioi x = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hx
  have hint : IntegrableOn (fun y ↦ W (x - y)) (Ioi 0) volume := by
    rw [← hunion]
    exact hint_Ioc.union hint_Ioi
  refine ⟨hint, ?_⟩
  rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi]
  have htail : ∫ y in Ioi x, W (x - y) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hW_neg (x - y) (sub_neg.mpr hy.out),
      integral_zero]
  rw [htail, add_zero, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_comp_sub_left W x, sub_zero, sub_self, scaleFunctionBar_def]

/-- Integrability of `y ↦ killedHalfLinePotentialDensity Φ W x y` on `(0, ∞)` for `Φ > 0` and
`x ≥ 0`. -/
theorem integrableOn_killedHalfLinePotentialDensity_Ioi {ψ : ℝ → ℝ} {q Φ x : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) (hΦ : 0 < Φ) (hx : 0 ≤ x) :
    IntegrableOn (fun y ↦ killedHalfLinePotentialDensity Φ W x y) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun y ↦ Real.exp (-Φ * y) * W x) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hΦ) 0).mul_const (W x)
  have h2 := (integrableOn_and_integral_W_sub_Ioi hW.continuousOn
    (fun _ hz ↦ hW.eq_zero_of_neg hz) hx).1
  exact (h1.sub h2).congr_fun (fun y _ ↦ (killedHalfLinePotentialDensity_def Φ W x y).symm)
    measurableSet_Ioi

/-- **Total mass of the killed half-line potential density**: for `hW : IsScaleFunction ψ q W`,
`Φ > 0`, and `x ≥ 0`,
$$\int_0^\infty u^{(q)}(x, y)\,\mathrm{d}y = \frac{W(x)}{\Phi} - \bar{W}(x).$$ -/
theorem integral_killedHalfLinePotentialDensity_Ioi {ψ : ℝ → ℝ} {q Φ x : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) (hΦ : 0 < Φ) (hx : 0 ≤ x) :
    ∫ y in Ioi (0 : ℝ), killedHalfLinePotentialDensity Φ W x y =
      W x / Φ - scaleFunctionBar W x := by
  have h1 : IntegrableOn (fun y ↦ Real.exp (-Φ * y) * W x) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hΦ) 0).mul_const (W x)
  have h2 := integrableOn_and_integral_W_sub_Ioi hW.continuousOn
    (fun _ hz ↦ hW.eq_zero_of_neg hz) hx
  rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ killedHalfLinePotentialDensity_def Φ W x y,
    integral_sub h1 h2.1, integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hΦ) 0, h2.2]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

/-- Scaled total-mass identity relating `q * ∫_0^∞ u^{(q)}(x, y) dy` to `secondScaleFunction`. -/
theorem mul_integral_killedHalfLinePotentialDensity_Ioi {ψ : ℝ → ℝ} {q Φ x : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) (hΦ : 0 < Φ) (hx : 0 ≤ x) :
    q * ∫ y in Ioi (0 : ℝ), killedHalfLinePotentialDensity Φ W x y =
      1 - (secondScaleFunction q W x - (q / Φ) * W x) := by
  rw [integral_killedHalfLinePotentialDensity_Ioi hW hΦ hx,
    secondScaleFunction_of_nonneg q W hx, scaleFunctionK_def]
  ring

section ProbabilisticHalfLine

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- **Probabilistic resolvent verification on `(0, ∞)`**: for `q > 0` and `x ≥ 0`,
$$q \int_0^\infty u^{(q)}(x, y)\,\mathrm{d}y = 1 - \mathbb{E}_x\bigl[e^{-q \tau_0^-}\bigr].$$ -/
theorem integral_killedHalfLinePotentialDensity_Ioi_eq_expNeg_firstDownCrossing
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop) {q x : ℝ}
    (hq : 0 < q) (hx : 0 ≤ x) :
    q * ∫ y in Ioi (0 : ℝ),
        killedHalfLinePotentialDensity (laplaceRightInverse ψ q)
          (canonicalScaleFunction P L ψ q) x y =
      1 - ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal q *
        firstDownCrossing (fun t ↦ x + L t ω) 0) : ℝ≥0) : ℝ) ∂P := by
  have hW := isScaleFunction_canonicalScaleFunction h htop hq
  have hΦ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  rw [mul_integral_killedHalfLinePotentialDensity_Ioi hW hΦ hx,
    secondScaleFunction_of_nonneg q _ hx,
    integral_expNeg_firstDownCrossing_eq h htop hq hx]

/-- **Probabilistic tail-mass verification**: for `q > 0` and `0 ≤ x ≤ a`,
$$q \int_a^\infty u^{(q)}(x, y)\,\mathrm{d}y
  = \int_0^\infty q e^{-q t} P\bigl(L_t > a - x,\; I_t \ge -x\bigr)\,\mathrm{d}t.$$ -/
theorem integral_killedHalfLinePotentialDensity_tail_eq_prob
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop) {q x a : ℝ}
    (hq : 0 < q) (hx : 0 ≤ x) (hxa : x ≤ a) :
    q * ∫ y in Ioi a,
        killedHalfLinePotentialDensity (laplaceRightInverse ψ q)
          (canonicalScaleFunction P L ψ q) x y =
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        P.real {ω | a - x < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)} := by
  set Φ := laplaceRightInverse ψ q
  set W := canonicalScaleFunction P L ψ q
  have hΦ : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have heq : EqOn (fun y ↦ killedHalfLinePotentialDensity Φ W x y)
      (fun y ↦ Real.exp (-Φ * y) * W x) (Ioi a) := by
    intro y hy
    exact killedHalfLinePotentialDensity_of_lt Φ
      (fun _ hz ↦ canonicalScaleFunction_of_neg P L ψ q hz) (lt_of_le_of_lt hxa hy.out)
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_mul_const,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hΦ) a,
    prob_L_gt_and_sInf_ge_eq_canonicalScaleFunction h htop hq hx hxa]
  simp only [neg_div_neg_eq]
  ring

end ProbabilisticHalfLine

end KilledHalfLinePotentialDensity

/-! ### Section 3: Killed Interval Potential Density -/

section IntervalPotentialDensity

/-- The **killed interval $q$-potential density** on $[0, a]$:
$$u_a^{(q)}(x, y) := \frac{W(x)\, W(a - y)}{W(a)} - W(x - y).$$ -/
def intervalPotentialDensity (W : ℝ → ℝ) (a x y : ℝ) : ℝ :=
  W x * W (a - y) / W a - W (x - y)

/-- Unfolding identity for `intervalPotentialDensity`. -/
theorem intervalPotentialDensity_def (W : ℝ → ℝ) (a x y : ℝ) :
    intervalPotentialDensity W a x y = W x * W (a - y) / W a - W (x - y) := by
  rfl

/-- For `x < y` and `W` vanishing on `(-∞, 0)`,
`intervalPotentialDensity W a x y = W x * W (a - y) / W a`. -/
@[simp, grind =]
theorem intervalPotentialDensity_of_lt {W : ℝ → ℝ} (hW_neg : ∀ z < 0, W z = 0)
    (a : ℝ) {x y : ℝ} (hxy : x < y) :
    intervalPotentialDensity W a x y = W x * W (a - y) / W a := by
  rw [intervalPotentialDensity_def, hW_neg (x - y) (sub_neg.mpr hxy), sub_zero]

/-- At `y = 0`, `intervalPotentialDensity W a x 0 = 0` whenever `W a ≠ 0`. -/
@[simp, grind =]
theorem intervalPotentialDensity_zero_right {W : ℝ → ℝ} {a : ℝ} (hWa : W a ≠ 0) (x : ℝ) :
    intervalPotentialDensity W a x 0 = 0 := by
  rw [intervalPotentialDensity_def, sub_zero, sub_zero, mul_div_cancel_right₀ _ hWa, sub_self]

/-- At `x = a`, `intervalPotentialDensity W a a y = 0` whenever `W a ≠ 0`. -/
@[simp, grind =]
theorem intervalPotentialDensity_self_left {W : ℝ → ℝ} {a : ℝ} (hWa : W a ≠ 0) (y : ℝ) :
    intervalPotentialDensity W a a y = 0 := by
  rw [intervalPotentialDensity_def, mul_div_cancel_left₀ _ hWa, sub_self]

private lemma mul_le_mul_of_logConcave_interior {W : ℝ → ℝ} (hW_pos : ∀ z > 0, 0 < W z)
    (hW_lc : ConcaveOn ℝ (Ioi 0) (Real.log ∘ W)) {a x y : ℝ}
    (hy : 0 < y) (hyx : y < x) (hxa : x < a) :
    W (x - y) * W a ≤ W x * W (a - y) := by
  have hxy_pos : 0 < x - y := sub_pos.mpr hyx
  have hax_pos : 0 < a - x := sub_pos.mpr hxa
  have hay_pos : 0 < a - y := by linarith
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  set d : ℝ := a - (x - y)
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hd_ne : a - (x - y) ≠ 0 := hd_pos.ne'
  set α : ℝ := (a - x) / d
  set β : ℝ := y / d
  have hα_nn : 0 ≤ α := div_nonneg hax_pos.le hd_pos.le
  have hβ_nn : 0 ≤ β := div_nonneg hy.le hd_pos.le
  have hαβ : α + β = 1 := by dsimp only [α, β, d]; field_simp [hd_ne]; ring
  have hcomb1 : α * (x - y) + β * a = x := by dsimp only [α, β, d]; field_simp [hd_ne]; ring
  have hcomb2 : β * (x - y) + α * a = a - y := by dsimp only [α, β, d]; field_simp [hd_ne]; ring
  have h1 := hW_lc.2 hxy_pos ha_pos hα_nn hβ_nn hαβ
  have h2 := hW_lc.2 hxy_pos ha_pos hβ_nn hα_nn (by linarith)
  simp only [Function.comp_apply, smul_eq_mul] at h1 h2
  rw [hcomb1] at h1
  rw [hcomb2] at h2
  have hlog : Real.log (W (x - y)) + Real.log (W a) ≤ Real.log (W x) + Real.log (W (a - y)) := by
    have hsum : (α + β) * Real.log (W (x - y)) + (α + β) * Real.log (W a) ≤
        Real.log (W x) + Real.log (W (a - y)) := by linarith
    rwa [hαβ, one_mul, one_mul] at hsum
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_add,
    Real.exp_log (hW_pos _ hxy_pos), Real.exp_log (hW_pos _ ha_pos),
    Real.exp_log (hW_pos _ hx_pos), Real.exp_log (hW_pos _ hay_pos)] at hexp
  exact hexp

/-- **Nonnegativity of `intervalPotentialDensity` from log-concavity**: if `W` vanishes on
`(-∞, 0)`, is strictly positive and log-concave on `(0, ∞)`, and is continuous on `[0, ∞)`, then
`0 ≤ intervalPotentialDensity W a x y` for all `0 < a` and `x, y ∈ [0, a]`. -/
theorem intervalPotentialDensity_nonneg_of_logConcave {W : ℝ → ℝ}
    (hW_neg : ∀ z < 0, W z = 0) (hW_pos : ∀ z > 0, 0 < W z)
    (hW_cont : ContinuousOn W (Ici 0)) (hW_lc : ConcaveOn ℝ (Ioi 0) (Real.log ∘ W))
    {a x y : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) (hy0 : 0 ≤ y) (hya : y ≤ a) :
    0 ≤ intervalPotentialDensity W a x y := by
  have hWa_pos : 0 < W a := hW_pos a ha
  have hW_nn : ∀ z ≥ 0, 0 ≤ W z := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hpos
    · exact ge_of_tendsto ((hW_cont 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))
        (eventually_nhdsWithin_of_forall fun _ ht ↦ (hW_pos _ ht).le)
    · exact (hW_pos z hpos).le
  by_cases hxy : x < y
  · rw [intervalPotentialDensity_of_lt hW_neg a hxy]
    exact div_nonneg (mul_nonneg (hW_nn x hx0) (hW_nn (a - y) (sub_nonneg.mpr hya))) hWa_pos.le
  · push Not at hxy
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · rw [intervalPotentialDensity_zero_right hWa_pos.ne']
    · rcases eq_or_lt_of_le hxa with rfl | hxa_lt
      · rw [intervalPotentialDensity_self_left hWa_pos.ne']
      · rw [intervalPotentialDensity_def, sub_nonneg, le_div_iff₀ hWa_pos]
        rcases eq_or_lt_of_le hxy with rfl | hyx_lt
        · rw [sub_self]
          have hlimL : Tendsto (fun ε : ℝ ↦ W ε * W a) (𝓝[>] 0) (𝓝 (W 0 * W a)) :=
            ((hW_cont 0 self_mem_Ici).mono_left
              (nhdsWithin_mono 0 Ioi_subset_Ici_self)).mul tendsto_const_nhds
          have hlimR : Tendsto (fun ε : ℝ ↦ W y * W (a - y + ε)) (𝓝[>] 0)
              (𝓝 (W y * W (a - y))) := by
            have hsub :
                Tendsto (fun ε : ℝ ↦ a - y + ε) (𝓝[>] (0 : ℝ)) (𝓝[Ici (0 : ℝ)] (a - y)) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
              · simpa using (tendsto_const_nhds (x := a - y)).add
                  (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ)))
              · filter_upwards [self_mem_nhdsWithin] with ε hε
                change (0 : ℝ) ≤ a - y + ε
                linarith [hε.out, sub_nonneg.mpr hya]
            exact tendsto_const_nhds.mul
              ((hW_cont (a - y) (sub_nonneg.mpr hya)).tendsto.comp hsub)
          refine le_of_tendsto_of_tendsto hlimL hlimR ?_
          filter_upwards [Ioo_mem_nhdsGT hy_pos] with ε hε
          have h1 := mul_le_mul_of_logConcave_interior hW_pos hW_lc (a := a) (x := y)
            (y := y - ε) (sub_pos.mpr hε.2) (by linarith [hε.1]) hxa_lt
          have heq1 : y - (y - ε) = ε := by ring
          have heq2 : a - (y - ε) = a - y + ε := by ring
          rwa [heq1, heq2] at h1
        · exact mul_le_mul_of_logConcave_interior hW_pos hW_lc hy_pos hyx_lt hxa_lt

/-- Unconditional nonnegativity of `intervalPotentialDensity` for `canonicalScaleFunction`
($q > 0$, $0 < a$, $x, y \in [0, a]$). -/
theorem intervalPotentialDensity_canonicalScaleFunction_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q a x y : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) (hy0 : 0 ≤ y) (hya : y ≤ a) :
    0 ≤ intervalPotentialDensity (canonicalScaleFunction P L ψ q) a x y :=
  intervalPotentialDensity_nonneg_of_logConcave
    (fun _ hz ↦ canonicalScaleFunction_of_neg P L ψ q hz)
    (fun _ hz ↦ canonicalScaleFunction_pos_of_pos h htop hq hz)
    (isScaleFunction_canonicalScaleFunction h htop hq).continuousOn
    (logConcaveOn_canonicalScaleFunction h htop hq) ha hx0 hxa hy0 hya

/-- **Total-mass identity for `intervalPotentialDensity`** on `[0, a]`: for continuous `W` on
`[0, ∞)` vanishing on `(-∞, 0)`, `0 < a`, and `0 ≤ x ≤ a`,
$$\int_0^a u_a(x, y)\,\mathrm{d}y = \frac{W(x)}{W(a)}\,\bar{W}(a) - \bar{W}(x).$$ -/
theorem integral_intervalPotentialDensity_Ioo {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_neg : ∀ z < 0, W z = 0)
    {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    ∫ y in (0 : ℝ)..a, intervalPotentialDensity W a x y =
      W x / W a * scaleFunctionBar W a - scaleFunctionBar W x := by
  have hint1 : IntervalIntegrable (fun y ↦ W x * W (a - y) / W a) volume 0 a := by
    have hcont : ContinuousOn (fun y ↦ W x * W (a - y) / W a) (Icc 0 a) := by
      refine (continuousOn_const.mul ?_).div_const (W a)
      exact hW_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ sub_nonneg.mpr hy.2
    exact (hcont.mono (by rw [Set.uIcc_of_le ha.le])).intervalIntegrable
  have hint2_0x : IntervalIntegrable (fun y ↦ W (x - y)) volume 0 x := by
    have hcont : ContinuousOn (fun y ↦ W (x - y)) (Icc 0 x) :=
      hW_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun y hy ↦ sub_nonneg.mpr hy.2
    exact (hcont.mono (by rw [Set.uIcc_of_le hx0])).intervalIntegrable
  have hint2_xa : IntervalIntegrable (fun y ↦ W (x - y)) volume x a := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro y hy
    rw [Set.uIoc_of_le hxa] at hy
    exact (hW_neg (x - y) (sub_neg.mpr hy.1)).symm
  have hint2 : IntervalIntegrable (fun y ↦ W (x - y)) volume 0 a := hint2_0x.trans hint2_xa
  have heq : EqOn (fun y ↦ intervalPotentialDensity W a x y)
      (fun y ↦ W x * W (a - y) / W a - W (x - y)) (Set.uIcc 0 a) := fun y _ ↦
    intervalPotentialDensity_def W a x y
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub hint1 hint2]
  have hI1 : ∫ y in (0 : ℝ)..a, W x * W (a - y) / W a = W x / W a * scaleFunctionBar W a := by
    have hrw : (fun y ↦ W x * W (a - y) / W a) = fun y ↦ (W x / W a) * W (a - y) := by
      ext y; ring
    rw [hrw, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left W a, sub_zero, sub_self, scaleFunctionBar_def]
  have hI2 : ∫ y in (0 : ℝ)..a, W (x - y) = scaleFunctionBar W x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint2_0x hint2_xa]
    have hxa_zero : ∫ y in x..a, W (x - y) = 0 := by
      have hc : ∫ y in x..a, W (x - y) = ∫ _ in x..a, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ by
          rw [Set.uIoc_of_le hxa] at hy
          exact hW_neg (x - y) (sub_neg.mpr hy.1))
      rw [hc, intervalIntegral.integral_zero]
    rw [hxa_zero, add_zero, intervalIntegral.integral_comp_sub_left W x, sub_zero, sub_self,
      scaleFunctionBar_def]
  rw [hI1, hI2]

/-- Scaled total-mass identity on `[0, a]` relating `q * ∫_0^a u_a(x, y) dy` to the upper and
lower two-sided exit formulas. -/
theorem mul_integral_intervalPotentialDensity {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_neg : ∀ z < 0, W z = 0)
    (q : ℝ) {a x : ℝ} (ha : 0 < a) (hWa : W a ≠ 0) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    q * ∫ y in (0 : ℝ)..a, intervalPotentialDensity W a x y =
      1 - W x / W a -
        (secondScaleFunction q W x - secondScaleFunction q W a / W a * W x) := by
  rw [integral_intervalPotentialDensity_Ioo hW_cont hW_neg ha hx0 hxa,
    secondScaleFunction_of_nonneg q W hx0, secondScaleFunction_of_nonneg q W ha.le,
    scaleFunctionK_def, scaleFunctionK_def]
  field_simp [hWa]
  ring

section ProbabilisticIntervalAndLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- **Probabilistic two-sided exit-time resolvent verification on `[0, a]`**: for `q > 0`,
`0 < a`, and `0 ≤ x ≤ a`,
$$q \int_0^a u_a^{(q)}(x, y)\,\mathrm{d}y
  = 1 - \mathbb{E}_x\bigl[e^{-q \tau_a^+} \mathbf{1}_{\{\tau_a^+ < \tau_0^-\}}\bigr]
      - \mathbb{E}_x\bigl[e^{-q \tau_0^-} \mathbf{1}_{\{\tau_0^- < \tau_a^+\}}\bigr].$$ -/
theorem mul_integral_intervalPotentialDensity_canonicalScaleFunction_eq_exit
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop) {q a x : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    q * ∫ y in (0 : ℝ)..a,
        intervalPotentialDensity (canonicalScaleFunction P L ψ q) a x y =
      1 - (∫ ω, (if firstUpCrossing (fun t ↦ x + L t ω) a <
            firstDownCrossing (fun t ↦ x + L t ω) 0 then
          ((ENNReal.expNeg (ENNReal.ofReal q *
            firstUpCrossing (fun t ↦ x + L t ω) a) : ℝ≥0) : ℝ) else 0) ∂P) -
        (∫ ω, (if firstDownCrossing (fun t ↦ x + L t ω) 0 <
            firstUpCrossing (fun t ↦ x + L t ω) a then
          ((ENNReal.expNeg (ENNReal.ofReal q *
            firstDownCrossing (fun t ↦ x + L t ω) 0) : ℝ≥0) : ℝ) else 0) ∂P) := by
  have hW := isScaleFunction_canonicalScaleFunction h htop hq
  have hWa : canonicalScaleFunction P L ψ q a ≠ 0 :=
    (canonicalScaleFunction_pos_of_pos h htop hq ha).ne'
  rw [mul_integral_intervalPotentialDensity hW.continuousOn (fun _ hz ↦ hW.eq_zero_of_neg hz)
      q ha hWa hx0 hxa,
    secondScaleFunction_of_nonneg q _ hx0, secondScaleFunction_of_nonneg q _ ha.le,
    upper_exit_canonicalScaleFunction h htop hq hx0 hxa ha,
    lower_exit_canonicalScaleFunction h htop hq hx0 hxa ha]

/-- **Exponential growth rate limit of `canonicalScaleFunction`**: for `q > 0`, there exists
`c > 0` such that `e^{-Φ(q) z} W^{(q)}(z) → c` as `z → +∞`. -/
theorem tendsto_exp_neg_mul_canonicalScaleFunction_atTop (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    ∃ c > 0, Tendsto (fun z ↦ Real.exp (-laplaceRightInverse ψ q * z) *
      canonicalScaleFunction P L ψ q z) atTop (𝓝 c) := by
  have hP := h.isProbabilityMeasure
  set Φ := laplaceRightInverse ψ q
  have hΦ : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  let g : ℝ → ℝ := fun z ↦ Real.exp (-Φ * z) * canonicalScaleFunction P L ψ q z
  let g' : ℝ → ℝ := fun z ↦ g (max z 0)
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_exp_neg_mul_canonicalScaleFunction h htop hq
  have hg'_mono : Monotone g' := fun x y hxy ↦
    hg_mono (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)
  have hg_bdd : ∀ z ≥ 0, g z ≤ Φ / q := by
    intro z hz
    dsimp only [g]
    rw [canonicalScaleFunction_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hz)]
    set I : ℝ := ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, (if -z ≤ sInf ((L · ω) '' Icc 0 t) then
        Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P
    have hcancel : Real.exp (-Φ * z) * ((Φ / q) * Real.exp (Φ * z) * I) = (Φ / q) * I := by
      have hmul : Real.exp (-Φ * z) * Real.exp (Φ * z) = 1 := by
        rw [← Real.exp_add]
        have : -Φ * z + Φ * z = 0 := by ring
        rw [this, Real.exp_zero]
      calc Real.exp (-Φ * z) * ((Φ / q) * Real.exp (Φ * z) * I)
          = (Φ / q) * (Real.exp (-Φ * z) * Real.exp (Φ * z)) * I := by ring
        _ = (Φ / q) * I := by rw [hmul, mul_one]
    rw [hcancel]
    have hI_le : I ≤ 1 := by
      have hdom : IntegrableOn (fun t ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q
      have hle : I ≤ ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) := by
        refine setIntegral_mono_on (integrableOn_inf_exp_outer h.isLevyProcess hq hΦ.le z)
          hdom measurableSet_Ioi fun t ht ↦ ?_
        have hinner : ∫ ω, (if -z ≤ sInf ((L · ω) '' Icc 0 t) then
            Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P ≤ 1 := by
          have h1 := integral_mono (integrable_inf_exp h.isLevyProcess hΦ.le ht.out.le z)
            (integrable_const (1 : ℝ)) fun ω ↦ by
              split_ifs
              · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ.le
                  (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω))
              · exact zero_le_one
          simpa using h1
        calc q * Real.exp (-q * t) *
              ∫ ω, (if -z ≤ sInf ((L · ω) '' Icc 0 t) then
                Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P
            ≤ q * Real.exp (-q * t) * 1 :=
              mul_le_mul_of_nonneg_left hinner (mul_nonneg hq.le (Real.exp_nonneg _))
          _ = q * Real.exp (-q * t) := mul_one _
      have hexp1 : ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) = 1 := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 0]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
        field_simp [hq.ne']
      linarith
    calc (Φ / q) * I ≤ (Φ / q) * 1 := mul_le_mul_of_nonneg_left hI_le (div_nonneg hΦ.le hq.le)
      _ = Φ / q := mul_one _
  have hbda : BddAbove (Set.range g') :=
    ⟨Φ / q, by rintro _ ⟨z, rfl⟩; exact hg_bdd _ (le_max_right z 0)⟩
  refine ⟨⨆ z, g' z, ?_, ?_⟩
  · have h1 : 0 < g' 1 := by
      dsimp only [g', g]
      rw [max_eq_left zero_le_one]
      exact mul_pos (Real.exp_pos _) (canonicalScaleFunction_pos_of_pos h htop hq zero_lt_one)
    exact lt_of_lt_of_le h1 (le_ciSup hbda 1)
  · refine (tendsto_atTop_ciSup hg'_mono hbda).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    dsimp only [g']
    rw [max_eq_left hz]

/-- **Ratio asymptotic of `canonicalScaleFunction`**: for `q > 0` and any `y : ℝ`,
$$\lim_{a \to \infty} \frac{W^{(q)}(a - y)}{W^{(q)}(a)} = e^{-\Phi(q) y}.$$ -/
theorem tendsto_canonicalScaleFunction_sub_div_atTop (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) (y : ℝ) :
    Tendsto (fun a ↦ canonicalScaleFunction P L ψ q (a - y) /
      canonicalScaleFunction P L ψ q a) atTop (𝓝 (Real.exp (-laplaceRightInverse ψ q * y))) := by
  set Φ := laplaceRightInverse ψ q
  set W := canonicalScaleFunction P L ψ q
  obtain ⟨c, hc_pos, hc_lim⟩ := tendsto_exp_neg_mul_canonicalScaleFunction_atTop h htop hq
  have hshift : Tendsto (fun a ↦ Real.exp (-Φ * (a - y)) * W (a - y)) atTop (𝓝 c) := by
    have hsub : Tendsto (fun a : ℝ ↦ a - y) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-y) tendsto_id
    exact hc_lim.comp hsub
  have hdiv : Tendsto (fun a ↦
      Real.exp (-Φ * y) * ((Real.exp (-Φ * (a - y)) * W (a - y)) / (Real.exp (-Φ * a) * W a)))
      atTop (𝓝 (Real.exp (-Φ * y))) := by
    have hq_lim := (hshift.div hc_lim hc_pos.ne').const_mul (Real.exp (-Φ * y))
    simpa [div_self hc_pos.ne'] using hq_lim
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hWa : W a ≠ 0 := (canonicalScaleFunction_pos_of_pos h htop hq ha).ne'
  have hexp_ne : Real.exp (-Φ * a) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_eq : Real.exp (-Φ * y) * Real.exp (-Φ * (a - y)) = Real.exp (-Φ * a) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-Φ * y) * ((Real.exp (-Φ * (a - y)) * W (a - y)) / (Real.exp (-Φ * a) * W a))
      = (Real.exp (-Φ * y) * Real.exp (-Φ * (a - y)) * W (a - y)) / (Real.exp (-Φ * a) * W a) := by
        ring
    _ = (Real.exp (-Φ * a) * W (a - y)) / (Real.exp (-Φ * a) * W a) := by rw [hexp_eq]
    _ = W (a - y) / W a := mul_div_mul_left _ _ hexp_ne

/-- **Convergence of the interval potential density to the half-line potential density** as
`a → ∞`: for `q > 0` and all `x, y : ℝ`,
$$\lim_{a \to \infty} u_a^{(q)}(x, y) = u^{(q)}(x, y).$$ -/
theorem tendsto_intervalPotentialDensity_atTop (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) (x y : ℝ) :
    Tendsto (fun a ↦ intervalPotentialDensity (canonicalScaleFunction P L ψ q) a x y) atTop
      (𝓝 (killedHalfLinePotentialDensity (laplaceRightInverse ψ q)
        (canonicalScaleFunction P L ψ q) x y)) := by
  set Φ := laplaceRightInverse ψ q
  set W := canonicalScaleFunction P L ψ q
  have hlim := ((tendsto_canonicalScaleFunction_sub_div_atTop h htop hq y).const_mul (W x)).sub
    (tendsto_const_nhds (x := W (x - y)))
  have hrhs : W x * Real.exp (-Φ * y) - W (x - y) = killedHalfLinePotentialDensity Φ W x y := by
    rw [killedHalfLinePotentialDensity_def]
    ring
  rw [hrhs] at hlim
  refine hlim.congr fun a ↦ ?_
  rw [intervalPotentialDensity_def, mul_div_assoc]

end ProbabilisticIntervalAndLimits

end IntervalPotentialDensity

/-! ### Section 4: Concrete Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

/-- **Positive witness (unit linear drift, second scale function)**: for `ψ(w) = w`,
`W(y) = e^{q y} 1_{[0, ∞)}(y)`, `q ≥ 0`, and `x ≥ 0`, `Z^{(q)}(x) = e^{q x}`. -/
theorem secondScaleFunction_linearDrift_witness {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) :
    secondScaleFunction q (fun y ↦ if 0 ≤ y then Real.exp (q * y) else 0) x =
      Real.exp (q * x) := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp
  · rw [secondScaleFunction_of_nonneg q _ hx, scaleFunctionK_def, scaleFunctionBar_def]
    have heq : EqOn (fun y ↦ if 0 ≤ y then Real.exp (q * y) else 0)
        (fun y ↦ Real.exp (q * y)) (Set.uIcc 0 x) := by
      intro y hy
      rw [Set.uIcc_of_le hx] at hy
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy.1 h
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t ↦ Real.exp (q * t) / q) (Real.exp (q * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ q * t) q y := by
        simpa using (hasDerivAt_id y).const_mul q
      have h2 := h1.exp.div_const q
      convert h2 using 1
      field_simp [hq_pos.ne']
    have hint : IntervalIntegrable (fun y ↦ Real.exp (q * y)) volume 0 x :=
      (by fun_prop : Continuous fun y ↦ Real.exp (q * y)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hq_pos.ne']
    ring

/-- **Positive witness (unit linear drift, half-line potential density)**: for `ψ(w) = w`,
`Φ = q`, `W(y) = e^{q y} 1_{[0, ∞)}(y)`, and `x ≥ 0`,
`u^{(q)}(x, y) = e^{-q (y - x)}` if `x < y` and `0` otherwise. -/
theorem killedHalfLinePotentialDensity_linearDrift_witness (q : ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    killedHalfLinePotentialDensity q (fun z ↦ if 0 ≤ z then Real.exp (q * z) else 0) x y =
      if x < y then Real.exp (-q * (y - x)) else 0 := by
  rw [killedHalfLinePotentialDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  split_ifs with hxy hsub hsub
  · exfalso; linarith
  · rw [← Real.exp_add]
    have : -q * y + q * x = q * (x - y) := by ring
    rw [this, sub_self]
  · rw [sub_zero, ← Real.exp_add]
    congr 1; ring
  · exfalso; linarith

/-- **Positive witness (unit linear drift, interval potential density)**: for `W(y) = e^{q y}`
on `[0, ∞)` and `0 ≤ a`, `0 ≤ x`, `y ≤ a`,
`u_a^{(q)}(x, y) = e^{-q (y - x)}` if `x < y` and `0` otherwise. -/
theorem intervalPotentialDensity_linearDrift_witness (q : ℝ) {a x y : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hya : y ≤ a) :
    intervalPotentialDensity (fun z ↦ if 0 ≤ z then Real.exp (q * z) else 0) a x y =
      if x < y then Real.exp (-q * (y - x)) else 0 := by
  rw [intervalPotentialDensity_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    ite_eq_left_iff.mpr fun h ↦ absurd (sub_nonneg.mpr hya) h,
    ite_eq_left_iff.mpr fun h ↦ absurd ha h]
  have hfrac : Real.exp (q * x) * Real.exp (q * (a - y)) / Real.exp (q * a) =
      Real.exp (-q * (y - x)) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1; ring
  rw [hfrac]
  split_ifs with hxy hsub hsub
  · exfalso; linarith
  · have : -q * (y - x) = q * (x - y) := by ring
    rw [this, sub_self]
  · exact sub_zero _
  · exfalso; linarith

/-- **Positive witness (unit linear drift, Laplace transform of `secondScaleFunction`)**: for
`0 ≤ q < w`,
$$\int_0^\infty e^{-w x} Z^{(q)}(x)\,\mathrm{d}x = \frac{w}{w (w - q)} = \frac{1}{w - q}.$$ -/
theorem integral_exp_mul_secondScaleFunction_linearDrift_witness {q w : ℝ}
    (hq : 0 ≤ q) (hw : q < w) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) *
      secondScaleFunction q (fun y ↦ if 0 ≤ y then Real.exp (q * y) else 0) x =
      (w - q)⁻¹ := by
  have hW := isScaleFunction_drift hq
  have hw' : laplaceRightInverse (fun u : ℝ ↦ u) q < w := by
    rwa [laplaceRightInverse_id hq]
  have hw_pos : 0 < w := lt_of_le_of_lt hq hw
  have hsub_ne : w - q ≠ 0 := (sub_pos.mpr hw).ne'
  rw [integral_exp_mul_secondScaleFunction hW hw_pos hw' hsub_ne]
  field_simp [hw_pos.ne', hsub_ne]

/-- **Positive witness (standard Brownian motion, second scale function)**: for `ψ(w) = w^2 / 2`,
`q > 0`, `W(y) = (2 / √(2q)) sinh(√(2q) y) 1_{[0, ∞)}(y)`, and `x ≥ 0`,
`Z^{(q)}(x) = cosh(√(2q) x)`. -/
theorem secondScaleFunction_brownian_witness {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    secondScaleFunction q
      (fun y ↦ if 0 ≤ y then (2 / Real.sqrt (2 * q)) * Real.sinh (Real.sqrt (2 * q) * y) else 0)
      x = Real.cosh (Real.sqrt (2 * q) * x) := by
  set α : ℝ := Real.sqrt (2 * q)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = 2 * q := Real.sq_sqrt (by linarith)
  rw [secondScaleFunction_of_nonneg q _ hx, scaleFunctionK_def, scaleFunctionBar_def]
  have heq : EqOn
      (fun y ↦ if 0 ≤ y then (2 / α) * Real.sinh (α * y) else 0)
      (fun y ↦ (2 / α) * Real.sinh (α * y)) (Set.uIcc 0 x) := by
    intro y hy
    rw [Set.uIcc_of_le hx] at hy
    exact ite_eq_left_iff.mpr fun h ↦ absurd hy.1 h
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t ↦ (2 / α ^ 2) * Real.cosh (α * t)) ((2 / α) * Real.sinh (α * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ ↦ α * t) α y := by
      simpa using (hasDerivAt_id y).const_mul α
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (α * t)) (Real.sinh (α * y) * α) y :=
      (Real.hasDerivAt_cosh (α * y)).comp y h1
    convert h2.const_mul (2 / α ^ 2) using 1
    field_simp [hα_pos.ne']
  have hint : IntervalIntegrable (fun y ↦ (2 / α) * Real.sinh (α * y)) volume 0 x :=
    (by fun_prop : Continuous fun y ↦ (2 / α) * Real.sinh (α * y)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hα_sq]
  simp only [mul_zero, Real.cosh_zero]
  field_simp [hq.ne']
  ring

/-- **Negative witness (nontriviality of `secondScaleFunction`)**: for unit linear drift with
`q > 0`, `secondScaleFunction q W 1 ≠ 1`. -/
theorem secondScaleFunction_linearDrift_ne_one {q : ℝ} (hq : 0 < q) :
    secondScaleFunction q (fun y ↦ if 0 ≤ y then Real.exp (q * y) else 0) 1 ≠ 1 := by
  rw [secondScaleFunction_linearDrift_witness hq.le zero_le_one, mul_one]
  exact (Real.one_lt_exp_iff.mpr hq).ne'

/-- **Negative witness (failure of nonnegativity without log-concavity)**: for the non-log-concave
function `W(y) = exp(y^2) 1_{[0, ∞)}(y)`, `intervalPotentialDensity W 2 1 1 < 0`. -/
theorem intervalPotentialDensity_neg_of_not_logConcave :
    intervalPotentialDensity (fun y ↦ if 0 ≤ y then Real.exp (y ^ 2) else 0) 2 1 1 < 0 := by
  rw [intervalPotentialDensity_def]
  norm_num
  rw [← Real.exp_add, ← Real.exp_sub]
  norm_num

end Witnesses

end ProbabilityTheory.LevyFluctuation

end
end
