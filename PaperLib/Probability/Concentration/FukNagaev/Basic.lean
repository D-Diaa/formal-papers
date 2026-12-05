/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.KatzPetrov
import PaperLib.Probability.Martingale.FukNagaev
import PaperLib.Probability.Martingale.VonBahrEsseen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Basic

/-!
# Fuk–Nagaev Probability Inequalities for Independent Sums

This module develops classical Fuk–Nagaev polynomial-plus-Gaussian concentration inequalities for
finite sums of mutually independent (not necessarily identically distributed) almost-everywhere
measurable centered real random variables on an arbitrary probability space, proved under standard
Lean axioms.

1. **Explicit constants and elementary moment / Gaussian lemmas**: explicit constants
   `fukNagaevQuadConst`, `fukNagaevOneSidedConst`, `fukNagaevOneSidedExpConst`, `fukNagaevCutoff`,
   `fukNagaevSmallBallSlope`, `fukNagaevExpConst`, `fukNagaevPolyConst`, and
   `vonBahrEsseenTailConst`, lower-moment / centering / finite-sum $L^r$ integrability,
   Lyapunov–Young third-moment interpolation for $r > 3$, and Gaussian small-ball and weighted
   product estimates.
2. **Regime $1 \le r \le 2$**: Markov's inequality combined with the von Bahr–Esseen (1965) $L^r$
   bound yields
   $P(|\sum_{j \in s} X_j| \ge u) \le 2^{2 - r} u^{-r} \sum_{j \in s} \mathbb{E}[|X_j|^r]$.
3. **Regime $r \ge 2$**: upper truncation and exponential tilting give the one-sided and factor-two
   two-sided Fuk–Nagaev bounds; combining the large-deviation regime with the Katz–Petrov
   $(2 + \delta)$ Berry–Esseen theorem and Lyapunov–Young interpolation eliminates the factor of $2$
   in front of the Gaussian exponential term.

## Main definitions

* `PaperLib.ProbabilityTheory.fukNagaevQuadConst`
* `PaperLib.ProbabilityTheory.fukNagaevOneSidedConst`
* `PaperLib.ProbabilityTheory.fukNagaevOneSidedExpConst`
* `PaperLib.ProbabilityTheory.fukNagaevCutoff`
* `PaperLib.ProbabilityTheory.fukNagaevSmallBallSlope`
* `PaperLib.ProbabilityTheory.fukNagaevExpConst`
* `PaperLib.ProbabilityTheory.fukNagaevPolyConst`
* `PaperLib.ProbabilityTheory.vonBahrEsseenTailConst`

## Main results

* `PaperLib.ProbabilityTheory.integrable_abs_rpow_of_le`,
  `PaperLib.ProbabilityTheory.integrable_of_integrable_abs_rpow`,
  `PaperLib.ProbabilityTheory.integrable_sq_of_integrable_abs_rpow`,
  `PaperLib.ProbabilityTheory.integrable_abs_sub_integral_rpow`,
  `PaperLib.ProbabilityTheory.integrable_abs_finset_sum_rpow`: lower-moment, centering, and
  finite-sum $L^r$ integrability.
* `PaperLib.ProbabilityTheory.sum_integral_abs_rpow_pos_of_sum_sq_pos`,
  `PaperLib.ProbabilityTheory.sum_integral_abs_cube_div_rpow_le`: Lyapunov–Young third-moment
  interpolation for $r > 3$.
* `PaperLib.ProbabilityTheory.gaussianReal_cdf_sub_ge_smallBallSlope_mul`,
  `PaperLib.ProbabilityTheory.one_sub_smallBallSlope_mul_le_exp`,
  `PaperLib.ProbabilityTheory.rpow_mul_rpow_le_max`: Gaussian small-ball and weighted product
  estimates.
* `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_ge_le_of_le_two`,
  `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_gt_le_of_le_two`: Fuk–Nagaev /
  von Bahr–Esseen tail inequality for $1 \le r \le 2$.
* `PaperLib.ProbabilityTheory.exp_mul_le_fukNagaev_trunc`,
  `PaperLib.ProbabilityTheory.measureReal_finset_sum_ge_le_fukNagaev_trunc`,
  `PaperLib.ProbabilityTheory.measureReal_finset_sum_ge_le_fukNagaev_oneSided`,
  `PaperLib.ProbabilityTheory.measureReal_finset_sum_le_neg_le_fukNagaev_oneSided`,
  `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_ge_le_fukNagaev_two`: truncated
  exponential, one-sided, and factor-two two-sided Fuk–Nagaev bounds for $r \ge 2$.
* `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_ge_le_fukNagaev`,
  `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_gt_le_fukNagaev`,
  `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_ge_le_fukNagaev_of_pos`,
  `PaperLib.ProbabilityTheory.measureReal_abs_finset_sum_gt_le_fukNagaev_of_pos`: factor-one
  two-sided Fuk–Nagaev inequality for independent sums with $r \ge 2$.

## References

* D. Kh. Fuk and S. V. Nagaev, *Probability inequalities for sums of independent random variables*,
  Theory of Probability and Its Applications **16** (1971), no. 4, 643–660,
  doi:10.1137/1116071.
* B. von Bahr and C.-G. Esseen, *Inequalities for the $r$th absolute moment of a sum of random
  variables, $1 \le r \le 2$*, Annals of Mathematical Statistics **36** (1965), no. 1, 299–303,
  doi:10.1214/aoms/1177700291.
* M. L. Katz, *Note on the Berry–Esseen theorem*, Annals of Mathematical Statistics **34** (1963),
  no. 3, 1107–1108, doi:10.1214/aoms/1177704037.
* V. V. Petrov, *Sums of Independent Random Variables*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **82**, Springer, Berlin, 1975, doi:10.1007/978-3-642-65809-9.

## Tags

probability, concentration inequalities, Fuk-Nagaev inequality, von Bahr-Esseen inequality,
Berry-Esseen, heavy tails
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Explicit Constants and Positivity -/

section Constants

/-- Quadratic exponential constant `K_r = (e^r - 1 - r) / r^2` in the Fuk–Nagaev truncation
majorant. -/
def fukNagaevQuadConst (r : ℝ) : ℝ := (Real.exp r - 1 - r) / r ^ 2

/-- Polynomial constant `C_1(r) = 2 * 4^r` in the one-sided Fuk–Nagaev inequality for `r ≥ 2`. -/
def fukNagaevOneSidedConst (r : ℝ) : ℝ := 2 * (4 : ℝ) ^ r

/-- Gaussian exponent constant `c_1(r) = 3 / (16 * K_r)` in the one-sided Fuk–Nagaev inequality
for `r ≥ 2`. -/
def fukNagaevOneSidedExpConst (r : ℝ) : ℝ := 3 / (16 * fukNagaevQuadConst r)

/-- Large-deviation threshold `z_0(r) = √(2 log 2 / c_1(r))` separating the exponential and
Berry–Esseen regimes in the factor-one two-sided Fuk–Nagaev inequality. -/
def fukNagaevCutoff (r : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log 2 / fukNagaevOneSidedExpConst r)

/-- Standard normal small-ball density lower bound
`α(r) = (2π)^(-1/2) * exp(-z_0(r)^2 / 8)` on `[-z_0(r)/2, z_0(r)/2]`. -/
def fukNagaevSmallBallSlope (r : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(fukNagaevCutoff r ^ 2 / 8))

/-- Gaussian exponent constant `c_FN(r) = min(c_1(r) / 2, α(r) / (2 z_0(r)))` in the factor-one
two-sided Fuk–Nagaev inequality for `r ≥ 2`. -/
def fukNagaevExpConst (r : ℝ) : ℝ :=
  min (fukNagaevOneSidedExpConst r / 2)
    (fukNagaevSmallBallSlope r / (2 * fukNagaevCutoff r))

/-- Polynomial constant `C_FN(r)` in the factor-one two-sided Fuk–Nagaev inequality for `r ≥ 2`. -/
def fukNagaevPolyConst (r : ℝ) : ℝ :=
  max (4 * (4 : ℝ) ^ r)
    (max (192 * fukNagaevCutoff r ^ r)
      ((192 : ℝ) ^ (r + 1) * (2 / fukNagaevSmallBallSlope r) ^ r))

/-- Von Bahr–Esseen tail constant `C_vBE(r) = 2^(2 - r)` for `1 ≤ r ≤ 2`. -/
def vonBahrEsseenTailConst (r : ℝ) : ℝ := (2 : ℝ) ^ (2 - r)

/-- Explicit formula `vonBahrEsseenTailConst r = 2 ^ (2 - r)`. -/
theorem vonBahrEsseenTailConst_eq (r : ℝ) : vonBahrEsseenTailConst r = (2 : ℝ) ^ (2 - r) := by
  rw [vonBahrEsseenTailConst]

/-- At `r = 1`, `vonBahrEsseenTailConst 1 = 2`. -/
@[simp]
theorem vonBahrEsseenTailConst_one : vonBahrEsseenTailConst 1 = 2 := by
  rw [vonBahrEsseenTailConst]; norm_num

/-- At `r = 2`, `vonBahrEsseenTailConst 2 = 1`. -/
@[simp]
theorem vonBahrEsseenTailConst_two : vonBahrEsseenTailConst 2 = 1 := by
  rw [vonBahrEsseenTailConst]; norm_num

/-- `vonBahrEsseenTailConst` is antitone in `r`. -/
@[gcongr]
theorem vonBahrEsseenTailConst_le_vonBahrEsseenTailConst {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    vonBahrEsseenTailConst r₂ ≤ vonBahrEsseenTailConst r₁ :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `fukNagaevOneSidedConst` is monotone in `r`. -/
@[gcongr]
theorem fukNagaevOneSidedConst_le_fukNagaevOneSidedConst {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    fukNagaevOneSidedConst r₁ ≤ fukNagaevOneSidedConst r₂ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) h) (by norm_num)

/-- For `r ≤ 2`, `1 ≤ vonBahrEsseenTailConst r`. -/
theorem one_le_vonBahrEsseenTailConst {r : ℝ} (hr2 : r ≤ 2) :
    1 ≤ vonBahrEsseenTailConst r := by
  rw [← vonBahrEsseenTailConst_two]
  exact vonBahrEsseenTailConst_le_vonBahrEsseenTailConst hr2

/-- For `1 ≤ r`, `vonBahrEsseenTailConst r ≤ 2`. -/
theorem vonBahrEsseenTailConst_le_two {r : ℝ} (hr1 : 1 ≤ r) :
    vonBahrEsseenTailConst r ≤ 2 := by
  rw [← vonBahrEsseenTailConst_one]
  exact vonBahrEsseenTailConst_le_vonBahrEsseenTailConst hr1

/-- For every `r : ℝ`, `0 < vonBahrEsseenTailConst r`. -/
theorem vonBahrEsseenTailConst_pos (r : ℝ) : 0 < vonBahrEsseenTailConst r :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- For `r ≥ 2`, `1 / 2 ≤ fukNagaevQuadConst r`. -/
theorem half_le_fukNagaevQuadConst {r : ℝ} (hr : 2 ≤ r) :
    (1 / 2 : ℝ) ≤ fukNagaevQuadConst r := by
  have hr_pos : 0 < r := by linarith
  have hexp : 1 + r + r ^ 2 / 2 ≤ Real.exp r := by
    have h := Real.sum_le_exp_of_nonneg hr_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, pow_one, zero_add] at h
    linarith
  rw [fukNagaevQuadConst, le_div_iff₀ (sq_pos_of_pos hr_pos)]
  linarith

/-- For `r ≥ 2`, `0 < fukNagaevQuadConst r`. -/
theorem fukNagaevQuadConst_pos {r : ℝ} (hr : 2 ≤ r) : 0 < fukNagaevQuadConst r :=
  lt_of_lt_of_le (by norm_num) (half_le_fukNagaevQuadConst hr)

/-- For every `r : ℝ`, `0 < fukNagaevOneSidedConst r`. -/
theorem fukNagaevOneSidedConst_pos (r : ℝ) : 0 < fukNagaevOneSidedConst r := by
  rw [fukNagaevOneSidedConst]; positivity

/-- For `r ≥ 2`, `0 < fukNagaevOneSidedExpConst r`. -/
theorem fukNagaevOneSidedExpConst_pos {r : ℝ} (hr : 2 ≤ r) :
    0 < fukNagaevOneSidedExpConst r := by
  have hK := fukNagaevQuadConst_pos hr
  rw [fukNagaevOneSidedExpConst]; positivity

/-- For `r ≥ 2`, `0 < fukNagaevCutoff r`. -/
theorem fukNagaevCutoff_pos {r : ℝ} (hr : 2 ≤ r) : 0 < fukNagaevCutoff r := by
  have hc := fukNagaevOneSidedExpConst_pos hr
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [fukNagaevCutoff]
  exact Real.sqrt_pos.mpr (by positivity)

/-- For every `r : ℝ`, `0 < fukNagaevSmallBallSlope r`. -/
theorem fukNagaevSmallBallSlope_pos (r : ℝ) : 0 < fukNagaevSmallBallSlope r := by
  rw [fukNagaevSmallBallSlope]; positivity

/-- For `r ≥ 2`, `0 < fukNagaevExpConst r`. -/
theorem fukNagaevExpConst_pos {r : ℝ} (hr : 2 ≤ r) : 0 < fukNagaevExpConst r := by
  have hc := fukNagaevOneSidedExpConst_pos hr
  have hz := fukNagaevCutoff_pos hr
  have hα := fukNagaevSmallBallSlope_pos r
  rw [fukNagaevExpConst]
  exact lt_min (by positivity) (by positivity)

/-- For every `r : ℝ`, `0 < fukNagaevPolyConst r`. -/
theorem fukNagaevPolyConst_pos (r : ℝ) : 0 < fukNagaevPolyConst r := by
  rw [fukNagaevPolyConst]
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * (4 : ℝ) ^ r) (le_max_left _ _)

end Constants

/-! ### 2. Elementary Moment and Gaussian Lemmas -/

section Preliminaries

/-- **Lower-moment integrability**: on a finite measure space, if `0 < q ≤ r` and `|Z| ^ r` is
integrable with `Z` a.e. measurable, then `|Z| ^ q` is integrable. -/
theorem integrable_abs_rpow_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r)
    (hZ : AEMeasurable Z P) (hint : Integrable (fun ω ↦ |Z ω| ^ r) P) :
    Integrable (fun ω ↦ |Z ω| ^ q) P := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' ?_ ?_
  · exact (hZ.norm.pow_const q).aestronglyMeasurable
  · refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    dsimp only [Pi.add_apply]
    by_cases h1 : |Z ω| ≤ 1
    · have hle : |Z ω| ^ q ≤ 1 := Real.rpow_le_one (abs_nonneg _) h1 hq.le
      linarith [Real.rpow_nonneg (abs_nonneg (Z ω)) r]
    · push Not at h1
      have hle : |Z ω| ^ q ≤ |Z ω| ^ r := Real.rpow_le_rpow_of_exponent_le h1.le hqr
      linarith

/-- On a finite measure space, integrability of `|Z| ^ r` (`r ≥ 1`) implies `Z` is integrable. -/
theorem integrable_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hZ : AEMeasurable Z P) (hint : Integrable (fun ω ↦ |Z ω| ^ r) P) :
    Integrable Z P := by
  have h1 := integrable_abs_rpow_of_le zero_lt_one hr hZ hint
  refine h1.mono' hZ.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.rpow_one]

/-- On a finite measure space, integrability of `|Z| ^ r` (`r ≥ 2`) implies `Z ^ 2` is
integrable. -/
theorem integrable_sq_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} {r : ℝ} (hr : 2 ≤ r)
    (hZ : AEMeasurable Z P) (hint : Integrable (fun ω ↦ |Z ω| ^ r) P) :
    Integrable (fun ω ↦ Z ω ^ 2) P := by
  have h2 := integrable_abs_rpow_of_le (by norm_num : (0 : ℝ) < 2) hr hZ hint
  exact h2.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])

/-- **Centered-moment integrability**: on a finite measure space, if `r ≥ 1`, `Y` is a.e.
measurable, and `|Y| ^ r` is integrable, then `|Y - ∫ Y| ^ r` is integrable. -/
theorem integrable_abs_sub_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hY : AEMeasurable Y P) (hint : Integrable (fun ω ↦ |Y ω| ^ r) P) :
    Integrable (fun ω ↦ |Y ω - ∫ ω', Y ω' ∂P| ^ r) P := by
  set m : ℝ := ∫ ω', Y ω' ∂P
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ (r - 1) * (|Y ω| ^ r + |m| ^ r)) P :=
    (hint.add (integrable_const (|m| ^ r))).const_mul _
  refine hdom.mono' (((hY.sub_const m).norm.pow_const r).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hconv := (convexOn_rpow hr).right
    (Set.mem_Ici.mpr (abs_nonneg (Y ω))) (Set.mem_Ici.mpr (abs_nonneg m))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hpow : (|Y ω| + |m|) ^ r ≤ (2 : ℝ) ^ (r - 1) * (|Y ω| ^ r + |m| ^ r) := by
    have hmul : ((1 / 2 : ℝ) * |Y ω| + (1 / 2 : ℝ) * |m|) ^ r =
        (2 : ℝ) ^ (-r) * (|Y ω| + |m|) ^ r := by
      rw [show (1 / 2 : ℝ) * |Y ω| + (1 / 2 : ℝ) * |m| = (2 : ℝ)⁻¹ * (|Y ω| + |m|) by ring,
        Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hmul] at hconv
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
    have hmul2 := mul_le_mul_of_nonneg_left hconv h2pos.le
    calc (|Y ω| + |m|) ^ r
        = (2 : ℝ) ^ r * ((2 : ℝ) ^ (-r) * (|Y ω| + |m|) ^ r) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ r * ((1 / 2 : ℝ) * |Y ω| ^ r + (1 / 2 : ℝ) * |m| ^ r) := hmul2
      _ = (2 : ℝ) ^ (r - 1) * (|Y ω| ^ r + |m| ^ r) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub (Y ω) m) (by linarith)).trans hpow

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | insert a s ha ih =>
    have hf' : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hf']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a s ha ih =>
    have hf' : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hf', integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Finite-sum `L^r` integrability**: for `r ≥ 1` and a finite family `(X j)_{j ∈ s}` of a.e.
measurable real random variables with `|X j| ^ r` integrable, `|∑ j ∈ s, X j| ^ r` is integrable. -/
theorem integrable_abs_finset_sum_rpow {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {X : ι → Ω → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P) :
    Integrable (fun ω ↦ |∑ j ∈ s, X j ω| ^ r) P := by
  by_cases hs : s = ∅
  · subst hs
    simp only [Finset.sum_empty, abs_zero, Real.zero_rpow (by linarith : r ≠ 0)]
    exact integrable_zero _ _ _
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
  have hk_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ j ∈ s, X j ω) P :=
    Finset.aemeasurable_fun_sum s hX
  have hdom : Integrable (fun ω ↦ (s.card : ℝ) ^ (r - 1) * ∑ j ∈ s, |X j ω| ^ r) P :=
    (integrable_finset_sum_fun s hint).const_mul _
  refine hdom.mono' ((hsum_meas.norm.pow_const r).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hjensen := (convexOn_rpow hr).map_sum_le
    (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := fun j ↦ |X j ω|)
    (fun _ _ ↦ inv_nonneg.mpr hk_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne'])
    (fun _ _ ↦ Set.mem_Ici.mpr (abs_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hkr_pos : (0 : ℝ) < (s.card : ℝ) ^ r := Real.rpow_pos_of_pos hk_pos r
  have hmul := mul_le_mul_of_nonneg_left hjensen hkr_pos.le
  have htri : |∑ j ∈ s, X j ω| ^ r ≤ (∑ j ∈ s, |X j ω|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (by linarith)
  refine htri.trans ?_
  calc (∑ j ∈ s, |X j ω|) ^ r
      = (s.card : ℝ) ^ r * ((s.card : ℝ)⁻¹ * ∑ j ∈ s, |X j ω|) ^ r := by
        rw [Real.mul_rpow (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
          Real.inv_rpow hk_pos.le, ← mul_assoc, mul_inv_cancel₀ hkr_pos.ne', one_mul]
    _ ≤ (s.card : ℝ) ^ r * ((s.card : ℝ)⁻¹ * ∑ j ∈ s, |X j ω| ^ r) := hmul
    _ = (s.card : ℝ) ^ (r - 1) * ∑ j ∈ s, |X j ω| ^ r := by
        rw [Real.rpow_sub hk_pos, Real.rpow_one, div_eq_mul_inv, mul_assoc]

/-- If `|X j| ^ r` is integrable for every `j ∈ s` and `∑ j ∈ s, ∫ X j ^ 2 > 0`, then
`∑ j ∈ s, ∫ |X j| ^ r > 0`. -/
theorem sum_integral_abs_rpow_pos_of_sum_sq_pos {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset ι} {X : ι → Ω → ℝ} {r : ℝ}
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hB : 0 < ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) :
    0 < ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P := by
  have hnn : 0 ≤ ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have heach : ∀ j ∈ s, ∫ ω, |X j ω| ^ r ∂P = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).mp h0.symm
    have hsq0 : ∀ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = 0 := fun j hj ↦ by
      have hae : (fun ω ↦ |X j ω| ^ r) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (hint j hj)).mp (heach j hj)
      have hae0 : ∀ᵐ ω ∂P, X j ω ^ 2 = 0 := by
        filter_upwards [hae] with ω hω
        have hXr : |X j ω| ^ r = 0 := hω
        have hX0 : |X j ω| = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) r).ne' hXr
        rw [abs_eq_zero.mp hX0, sq, zero_mul]
      exact (integral_congr_ae hae0).trans (by rw [integral_zero])
    linarith [Finset.sum_eq_zero hsq0]
  · exact hpos

/-- **Lyapunov–Young third-moment interpolation**: for `r > 3` and a finite family `(X j)_{j ∈ s}`
with `|X j| ^ r` integrable and positive total second moment `B = ∑ j ∈ s, ∫ X j ^ 2 > 0`,
`M_3 / B^(3/2) ≤ (M_r / B^(r/2))^(1 / (r - 2))`. -/
theorem sum_integral_abs_cube_div_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s : Finset ι} {X : ι → Ω → ℝ} {r : ℝ} (hr : 3 < r)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hB : 0 < ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) :
    (∑ j ∈ s, ∫ ω, |X j ω| ^ (3 : ℝ) ∂P) / (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) ^ ((3 : ℝ) / 2) ≤
      ((∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) ^ (r / 2)) ^
        (1 / (r - 2)) := by
  set B : ℝ := ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P
  set M3 : ℝ := ∑ j ∈ s, ∫ ω, |X j ω| ^ (3 : ℝ) ∂P
  set Mr : ℝ := ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P
  have hMr : 0 < Mr := sum_integral_abs_rpow_pos_of_sum_sq_pos hint hB
  have hsq_int : ∀ j ∈ s, Integrable (fun ω ↦ X j ω ^ 2) P :=
    fun j hj ↦ integrable_sq_of_integrable_abs_rpow (by linarith) (hX j hj) (hint j hj)
  have h3_int : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ (3 : ℝ)) P :=
    fun j hj ↦ integrable_abs_rpow_of_le (by norm_num) hr.le (hX j hj) (hint j hj)
  set p : ℝ := (r - 2) / (r - 3)
  set q : ℝ := r - 2
  have hp1 : 1 < p := by
    rw [one_lt_div (by linarith : 0 < r - 3)]; linarith
  have hq1 : 1 < q := by linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [p, q]
    field_simp [(by linarith : r - 2 ≠ 0), (by linarith : r - 3 ≠ 0)]
    ring
  have h_pt : ∀ t : ℝ, 0 ≤ t →
      t ^ (3 : ℝ) / (B ^ (1 / p) * Mr ^ (1 / q)) ≤
        (1 / p) * (t ^ 2 / B) + (1 / q) * (t ^ r / Mr) := fun t ht ↦ by
    have hu_nn : 0 ≤ (t ^ (2 : ℝ) / B) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
    have hv_nn : 0 ≤ (t ^ r / Mr) ^ (1 / q) := Real.rpow_nonneg (by positivity) _
    have hyoung := Real.young_inequality_of_nonneg hu_nn hv_nn hpq
    have hup : ((t ^ (2 : ℝ) / B) ^ (1 / p)) ^ p = t ^ 2 / B := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p ≠ 0),
        Real.rpow_one, Real.rpow_two]
    have hvq : ((t ^ r / Mr) ^ (1 / q)) ^ q = t ^ r / Mr := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one]
    have huv : (t ^ (2 : ℝ) / B) ^ (1 / p) * (t ^ r / Mr) ^ (1 / q) =
        t ^ (3 : ℝ) / (B ^ (1 / p) * Mr ^ (1 / q)) := by
      rw [Real.div_rpow (Real.rpow_nonneg ht _) hB.le,
        Real.div_rpow (Real.rpow_nonneg ht _) hMr.le, div_mul_div_comm,
        ← Real.rpow_mul ht, ← Real.rpow_mul ht]
      congr 1
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [Real.zero_rpow (by positivity : (2 : ℝ) * (1 / p) ≠ 0), zero_mul,
          Real.zero_rpow (by norm_num)]
      · rw [← Real.rpow_add ht_pos]
        congr 1
        dsimp only [p, q]
        field_simp [(by linarith : r - 2 ≠ 0), (by linarith : r - 3 ≠ 0)]
        ring
    rw [huv, hup, hvq] at hyoung
    linarith [show (t ^ 2 / B) / p = (1 / p) * (t ^ 2 / B) by ring,
      show (t ^ r / Mr) / q = (1 / q) * (t ^ r / Mr) by ring]
  have hsum_le : M3 / (B ^ (1 / p) * Mr ^ (1 / q)) ≤ 1 := by
    have hterm : ∀ j ∈ s, (∫ ω, |X j ω| ^ (3 : ℝ) ∂P) / (B ^ (1 / p) * Mr ^ (1 / q)) ≤
        (1 / p) * ((∫ ω, X j ω ^ 2 ∂P) / B) + (1 / q) * ((∫ ω, |X j ω| ^ r ∂P) / Mr) := by
      intro j hj
      have h1 : Integrable (fun ω ↦ |X j ω| ^ (3 : ℝ) / (B ^ (1 / p) * Mr ^ (1 / q))) P :=
        (h3_int j hj).div_const _
      have h2 : Integrable (fun ω ↦ (1 / p) * (X j ω ^ 2 / B) +
          (1 / q) * (|X j ω| ^ r / Mr)) P :=
        (((hsq_int j hj).div_const B).const_mul (1 / p)).add
          (((hint j hj).div_const Mr).const_mul (1 / q))
      have hmono := integral_mono h1 h2 fun ω ↦ by
        simpa only [sq_abs] using h_pt |X j ω| (abs_nonneg _)
      rw [integral_div, integral_add (((hsq_int j hj).div_const B).const_mul _)
        (((hint j hj).div_const Mr).const_mul _), integral_const_mul, integral_const_mul,
        integral_div, integral_div] at hmono
      exact hmono
    calc M3 / (B ^ (1 / p) * Mr ^ (1 / q))
        = ∑ j ∈ s, (∫ ω, |X j ω| ^ (3 : ℝ) ∂P) / (B ^ (1 / p) * Mr ^ (1 / q)) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ j ∈ s, ((1 / p) * ((∫ ω, X j ω ^ 2 ∂P) / B) +
            (1 / q) * ((∫ ω, |X j ω| ^ r ∂P) / Mr)) := Finset.sum_le_sum hterm
      _ = (1 / p) * (B / B) + (1 / q) * (Mr / Mr) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by
          rw [div_self hB.ne', div_self hMr.ne', mul_one, mul_one, one_div, one_div,
            hpq.inv_add_inv_eq_one]
  have hM3_le : M3 ≤ B ^ (1 / p) * Mr ^ (1 / q) :=
    (div_le_one (by positivity)).mp hsum_le
  have hB32_pos : 0 < B ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hB _
  calc M3 / B ^ ((3 : ℝ) / 2)
      ≤ (B ^ (1 / p) * Mr ^ (1 / q)) / B ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_right hM3_le hB32_pos.le
    _ = (Mr / B ^ (r / 2)) ^ (1 / (r - 2)) := by
        rw [Real.div_rpow hMr.le (Real.rpow_pos_of_pos hB _).le, ← Real.rpow_mul hB.le]
        have hexp : r / 2 * (1 / (r - 2)) = (3 : ℝ) / 2 - 1 / p := by
          dsimp only [p]
          field_simp [(by linarith : r - 2 ≠ 0), (by linarith : r - 3 ≠ 0)]
          ring
        rw [hexp, Real.rpow_sub hB]
        have h1p : B ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
        dsimp only [q]
        field_simp [hB32_pos.ne', h1p]

/-- **Gaussian small-ball lower bound**: for `0 < z ≤ fukNagaevCutoff r`,
`fukNagaevSmallBallSlope r * z ≤ Φ(z / 2) - Φ(-z / 2)`. -/
theorem gaussianReal_cdf_sub_ge_smallBallSlope_mul {r z : ℝ} (hz0 : 0 < z)
    (hz : z ≤ fukNagaevCutoff r) :
    fukNagaevSmallBallSlope r * z ≤
      cdf (gaussianReal 0 1) (z / 2) - cdf (gaussianReal 0 1) (-(z / 2)) := by
  have hderiv : ∀ u ∈ Set.Icc (-(z / 2)) (z / 2),
      HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 u) u :=
    fun u _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u
  have hle : -(z / 2) ≤ z / 2 := by linarith
  have hcont : ContinuousOn (gaussianPDFReal 0 1) (Set.uIcc (-(z / 2)) (z / 2)) := by
    have hpdf : gaussianPDFReal 0 1 =
        fun u : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
      ext u; rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    rw [hpdf]
    exact (by fun_prop : Continuous fun u : ℝ ↦ _).continuousOn
  have hftc : ∫ u in (-(z / 2))..(z / 2), gaussianPDFReal 0 1 u =
      cdf (gaussianReal 0 1) (z / 2) - cdf (gaussianReal 0 1) (-(z / 2)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hderiv u (by rwa [Set.uIcc_of_le hle] at hu))
      hcont.intervalIntegrable
  rw [← hftc]
  have hlow : ∀ u ∈ Set.Icc (-(z / 2)) (z / 2),
      fukNagaevSmallBallSlope r ≤ gaussianPDFReal 0 1 u := fun u hu ↦ by
    rw [fukNagaevSmallBallSlope, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have habs : |u| ≤ z / 2 := abs_le.mpr hu
    have hsq : u ^ 2 ≤ (fukNagaevCutoff r) ^ 2 / 4 := by
      have h1 : u ^ 2 ≤ (z / 2) ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg u) habs 2
      have h2 : (z / 2) ^ 2 ≤ (fukNagaevCutoff r / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    linarith
  calc fukNagaevSmallBallSlope r * z
      = ∫ _u in (-(z / 2))..(z / 2), fukNagaevSmallBallSlope r := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ u in (-(z / 2))..(z / 2), gaussianPDFReal 0 1 u :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const
          hcont.intervalIntegrable hlow

/-- **Small-deviation exponential comparison**: for `r ≥ 2` and `0 < z ≤ fukNagaevCutoff r`,
`1 - α(r) * z ≤ exp(-c_FN(r) * z^2) - (α(r) / 2) * z`. -/
theorem one_sub_smallBallSlope_mul_le_exp {r z : ℝ} (hr : 2 ≤ r) (hz0 : 0 < z)
    (hz : z ≤ fukNagaevCutoff r) :
    1 - fukNagaevSmallBallSlope r * z ≤
      Real.exp (-(fukNagaevExpConst r * z ^ 2)) - fukNagaevSmallBallSlope r / 2 * z := by
  have hz0_pos : 0 < fukNagaevCutoff r := fukNagaevCutoff_pos hr
  have hα_pos : 0 < fukNagaevSmallBallSlope r := fukNagaevSmallBallSlope_pos r
  have hc_le : fukNagaevExpConst r ≤ fukNagaevSmallBallSlope r / (2 * fukNagaevCutoff r) :=
    min_le_right _ _
  have hcz2 : fukNagaevExpConst r * z ^ 2 ≤ fukNagaevSmallBallSlope r / 2 * z := by
    calc fukNagaevExpConst r * z ^ 2
        ≤ (fukNagaevSmallBallSlope r / (2 * fukNagaevCutoff r)) * z ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le (sq_nonneg z)
      _ ≤ (fukNagaevSmallBallSlope r / (2 * fukNagaevCutoff r)) * (fukNagaevCutoff r * z) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = fukNagaevSmallBallSlope r / 2 * z := by field_simp [hz0_pos.ne']
  have hexp : 1 - fukNagaevExpConst r * z ^ 2 ≤ Real.exp (-(fukNagaevExpConst r * z ^ 2)) := by
    linarith [Real.add_one_le_exp (-(fukNagaevExpConst r * z ^ 2))]
  linarith

/-- **Weighted product bound**: for `a, b ≥ 0` and `p, q ≥ 0` with `p + q = 1`,
`a ^ p * b ^ q ≤ max a b`. -/
theorem rpow_mul_rpow_le_max {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    a ^ p * b ^ q ≤ max a b := by
  set M : ℝ := max a b
  have hM : 0 ≤ M := le_trans ha (le_max_left a b)
  rcases eq_or_lt_of_le hM with hM0 | hM_pos
  · have ha0 : a = 0 := le_antisymm ((le_max_left a b).trans_eq hM0.symm) ha
    have hb0 : b = 0 := le_antisymm ((le_max_right a b).trans_eq hM0.symm) hb
    rw [ha0, hb0, ← hM0]
    by_cases hp0 : p = 0
    · have hq1 : q = 1 := by linarith
      rw [hq1, Real.rpow_one, mul_zero]
    · rw [Real.zero_rpow hp0, zero_mul]
  · calc a ^ p * b ^ q
        ≤ M ^ p * M ^ q :=
          mul_le_mul (Real.rpow_le_rpow ha (le_max_left a b) hp)
            (Real.rpow_le_rpow hb (le_max_right a b) hq)
            (Real.rpow_nonneg hb q) (Real.rpow_nonneg hM p)
      _ = M ^ (p + q) := (Real.rpow_add hM_pos p q).symm
      _ = M := by rw [hpq, Real.rpow_one]

end Preliminaries

/-! ### 3. Fuk–Nagaev Inequality for Independent Sums with `1 ≤ r ≤ 2` -/

section RegimeLeTwo

/-- **Fuk–Nagaev / von Bahr–Esseen tail inequality (`1 ≤ r ≤ 2`, non-strict tail)**: for mutually
independent centered `P`-a.e. measurable real random variables `(X j)_{j ∈ s}` with finite `r`-th
absolute moment and `u > 0`,
`P.real {ω | u ≤ |∑ j ∈ s, X j ω|} ≤ 2 ^ (2 - r) * u ^ (-r) * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P`. -/
theorem measureReal_abs_finset_sum_ge_le_of_le_two
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0) :
    P.real {ω | u ≤ |∑ j ∈ s, X j ω|} ≤
      (2 : ℝ) ^ (2 - r) * u ^ (-r) * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P := by
  have hr_pos : 0 < r := by linarith
  have hW_int : Integrable (fun ω ↦ |∑ j ∈ s, X j ω| ^ r) P :=
    integrable_abs_finset_sum_rpow hr1 hX hint
  have hsub : {ω | u ≤ |∑ j ∈ s, X j ω|} ⊆ {ω | u ^ r ≤ |∑ j ∈ s, X j ω| ^ r} :=
    fun ω hω ↦ Real.rpow_le_rpow hu.le hω hr_pos.le
  have hmarkov : P.real {ω | u ≤ |∑ j ∈ s, X j ω|} ≤
      u ^ (-r) * ∫ ω, |∑ j ∈ s, X j ω| ^ r ∂P := by
    have hmul := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (abs_nonneg (∑ j ∈ s, X j ω)) r) hW_int (u ^ r)
    have hmon := measureReal_mono hsub (measure_ne_top P _)
    have hur_pos : 0 < u ^ r := Real.rpow_pos_of_pos hu r
    rw [Real.rpow_neg hu.le, inv_mul_eq_div, le_div_iff₀ hur_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hmon hur_pos.le).trans hmul
  have hmom : ∫ ω, |∑ j ∈ s, X j ω| ^ r ∂P ≤
      (2 : ℝ) ^ (2 - r) * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P := by
    rcases eq_or_lt_of_le hr1 with rfl | hr1_lt
    · have h1_int : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω|) P := fun j hj ↦
        (hint j hj).congr (ae_of_all _ fun ω ↦ Real.rpow_one _)
      have htri : ∫ ω, |∑ j ∈ s, X j ω| ^ (1 : ℝ) ∂P ≤ ∑ j ∈ s, ∫ ω, |X j ω| ^ (1 : ℝ) ∂P := by
        calc ∫ ω, |∑ j ∈ s, X j ω| ^ (1 : ℝ) ∂P
            ≤ ∫ ω, ∑ j ∈ s, |X j ω| ∂P :=
              integral_mono hW_int (integrable_finset_sum_fun s h1_int) fun ω ↦ by
                rw [Real.rpow_one]; exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ s, ∫ ω, |X j ω| ∂P := integral_finset_sum_fun s h1_int
          _ = ∑ j ∈ s, ∫ ω, |X j ω| ^ (1 : ℝ) ∂P :=
              Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦
                (Real.rpow_one _).symm)
      have hnn : 0 ≤ ∑ j ∈ s, ∫ ω, |X j ω| ^ (1 : ℝ) ∂P :=
        Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      rw [show (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 by norm_num]
      linarith
    · have hvbe := ProbabilityTheory.iIndepFun.integral_abs_sum_rpow_le
        (s := (Finset.univ : Finset s)) hind hr1_lt hr2
        (fun j _ ↦ hX j.val j.property)
        (fun j _ ↦ hint j.val j.property)
        (fun j _ ↦ hmean j.val j.property)
      have hlhs : (∫ ω, |∑ j ∈ s, X j ω| ^ r ∂P) =
          ∫ ω, |∑ j ∈ (Finset.univ : Finset s), s.restrict X j ω| ^ r ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        congr 2
        exact (Finset.sum_coe_sort s fun j ↦ X j ω).symm
      have hrhs : (∑ j ∈ (Finset.univ : Finset s), ∫ ω, |s.restrict X j ω| ^ r ∂P) =
          ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P :=
        Finset.sum_coe_sort s fun j ↦ ∫ ω, |X j ω| ^ r ∂P
      rw [hlhs, ← hrhs]
      exact hvbe
  calc P.real {ω | u ≤ |∑ j ∈ s, X j ω|}
      ≤ u ^ (-r) * ∫ ω, |∑ j ∈ s, X j ω| ^ r ∂P := hmarkov
    _ ≤ u ^ (-r) * ((2 : ℝ) ^ (2 - r) * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) :=
        mul_le_mul_of_nonneg_left hmom (Real.rpow_nonneg hu.le _)
    _ = (2 : ℝ) ^ (2 - r) * u ^ (-r) * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P := by ring

/-- **Fuk–Nagaev / von Bahr–Esseen tail inequality (`1 ≤ r ≤ 2`, strict tail)**: strict-exceedance
version of `measureReal_abs_finset_sum_ge_le_of_le_two`. -/
theorem measureReal_abs_finset_sum_gt_le_of_le_two
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0) :
    P.real {ω | u < |∑ j ∈ s, X j ω|} ≤
      (2 : ℝ) ^ (2 - r) * u ^ (-r) * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)).trans
    (measureReal_abs_finset_sum_ge_le_of_le_two hr1 hr2 hu hX hind hint hmean)

end RegimeLeTwo

/-! ### 4. One-Sided and Factor-One Two-Sided Fuk–Nagaev Inequalities for `r ≥ 2` -/

section RegimeGeTwo

/-- **Scalar exponential truncation bound (`r ≥ 2`)**: for `r ≥ 2`, `θ > 0`, `y > 0`, and `t ≤ y`,
`exp(θ t) ≤ 1 + θ t + K_r θ^2 t^2 + 1_{θ y > r} (exp(θ y) / y^r) |t|^r`. -/
theorem exp_mul_le_fukNagaev_trunc {r θ y t : ℝ} (hr : 2 ≤ r) (hθ : 0 < θ) (hy : 0 < y)
    (ht : t ≤ y) :
    Real.exp (θ * t) ≤ 1 + θ * t + fukNagaevQuadConst r * θ ^ 2 * t ^ 2 +
      if r < θ * y then Real.exp (θ * y) / y ^ r * |t| ^ r else 0 := by
  have h := MeasureTheory.exp_mul_le_trunc_fukNagaev hr hθ hy ht
  rw [fukNagaevQuadConst]
  split_ifs at h ⊢ with h1 h2
  · exfalso; linarith
  · exact h
  · exact h
  · exfalso; linarith

private def upperTruncLe (y t : ℝ) : ℝ := if t ≤ y then t else 0

private lemma measurable_upperTruncLe (y : ℝ) : Measurable (upperTruncLe y) :=
  measurable_id.ite measurableSet_Iic measurable_const

private lemma upperTruncLe_le {y t : ℝ} (hy : 0 < y) : upperTruncLe y t ≤ y := by
  unfold upperTruncLe; split_ifs with h <;> linarith

private lemma upperTruncLe_le_self {y t : ℝ} (hy : 0 < y) : upperTruncLe y t ≤ t := by
  unfold upperTruncLe; split_ifs with h <;> linarith

private lemma abs_upperTruncLe_le (y t : ℝ) : |upperTruncLe y t| ≤ |t| := by
  unfold upperTruncLe; split_ifs <;> simp [abs_nonneg]

private lemma sq_upperTruncLe_le (y t : ℝ) : (upperTruncLe y t) ^ 2 ≤ t ^ 2 := by
  unfold upperTruncLe; split_ifs <;> nlinarith

/-- **Truncated exponential Fuk–Nagaev inequality (`r ≥ 2`)**: for mutually independent centered
`P`-a.e. measurable real random variables `(X j)_{j ∈ s}` with finite `r`-th absolute moment,
`y > 0`, `θ > 0`, and `u : ℝ`,
`P.real {ω | u ≤ ∑ j ∈ s, X j ω} ≤ M_r / y^r + exp(-θ u + K_r θ^2 B + 1_{θ y > r}(e^{θ y}/y^r)M_r)`.
-/
theorem measureReal_finset_sum_ge_le_fukNagaev_trunc
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r y θ : ℝ} (u : ℝ)
    (hr : 2 ≤ r) (hy : 0 < y) (hθ : 0 < θ)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0) :
    P.real {ω | u ≤ ∑ j ∈ s, X j ω} ≤
      (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / y ^ r +
        Real.exp (-(θ * u) + fukNagaevQuadConst r * θ ^ 2 * (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) +
          if r < θ * y then Real.exp (θ * y) / y ^ r * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P else 0) := by
  set X' : ι → Ω → ℝ := fun j ω ↦ upperTruncLe y (X j ω)
  have hX'_meas : ∀ j ∈ s, AEMeasurable (X' j) P :=
    fun j hj ↦ (measurable_upperTruncLe y).comp_aemeasurable (hX j hj)
  have hX'_ind : iIndepFun (s.restrict X') P :=
    hind.comp (fun _ : s ↦ upperTruncLe y) (fun _ ↦ measurable_upperTruncLe y)
  have hsub : {ω | u ≤ ∑ j ∈ s, X j ω} ⊆
      (⋃ j ∈ s, {ω | y < X j ω}) ∪ {ω | u ≤ ∑ j ∈ s, X' j ω} := by
    intro ω hω
    by_cases hbig : ∃ j ∈ s, y < X j ω
    · rcases hbig with ⟨j, hj, hxj⟩
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hxj⟩)
    · push Not at hbig
      right
      have hsum_eq : ∑ j ∈ s, X' j ω = ∑ j ∈ s, X j ω :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [X', upperTruncLe, hbig j hj, ↓reduceIte]
      change u ≤ ∑ j ∈ s, X' j ω
      rwa [hsum_eq]
  have htail_j : ∀ j ∈ s, P.real {ω | y < X j ω} ≤ (∫ ω, |X j ω| ^ r ∂P) / y ^ r := by
    intro j hj
    have hyr_pos : 0 < y ^ r := Real.rpow_pos_of_pos hy r
    have hsub_j : {ω | y < X j ω} ⊆ {ω | y ^ r ≤ |X j ω| ^ r} := fun ω hω ↦
      Real.rpow_le_rpow hy.le (hω.le.trans (le_abs_self _)) (by linarith)
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (abs_nonneg (X j ω)) r) (hint j hj) (y ^ r)
    rw [le_div_iff₀ hyr_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub_j (measure_ne_top P _))
      hyr_pos.le).trans hmarkov
  have htrunc_tail : P.real (⋃ j ∈ s, {ω | y < X j ω}) ≤
      (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / y ^ r := calc
    P.real (⋃ j ∈ s, {ω | y < X j ω})
        ≤ ∑ j ∈ s, P.real {ω | y < X j ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ s, (∫ ω, |X j ω| ^ r ∂P) / y ^ r := Finset.sum_le_sum htail_j
    _ = (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / y ^ r := (Finset.sum_div _ _ _).symm
  set cw : ℝ := if r < θ * y then Real.exp (θ * y) / y ^ r else 0
  have hcw_nn : 0 ≤ cw := by
    dsimp only [cw]; split_ifs <;> positivity
  have hmgf_j : ∀ j ∈ s, mgf (X' j) P θ ≤
      Real.exp (fukNagaevQuadConst r * θ ^ 2 * ∫ ω, X j ω ^ 2 ∂P +
        cw * ∫ ω, |X j ω| ^ r ∂P) := by
    intro j hj
    have hXj_int : Integrable (X j) P :=
      integrable_of_integrable_abs_rpow (by linarith) (hX j hj) (hint j hj)
    have hXj_sq : Integrable (fun ω ↦ X j ω ^ 2) P :=
      integrable_sq_of_integrable_abs_rpow hr (hX j hj) (hint j hj)
    have hX'j_int : Integrable (X' j) P :=
      hXj_int.norm.mono' (hX'_meas j hj).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simpa only [Real.norm_eq_abs] using abs_upperTruncLe_le y (X j ω))
    have hX'j_mean : ∫ ω, X' j ω ∂P ≤ 0 := by
      calc ∫ ω, X' j ω ∂P ≤ ∫ ω, X j ω ∂P :=
            integral_mono hX'j_int hXj_int fun ω ↦ upperTruncLe_le_self hy
        _ = 0 := hmean j hj
    have hexp_int : Integrable (fun ω ↦ Real.exp (θ * X' j ω)) P :=
      integrable_exp_mul_of_le θ y hθ.le (hX'_meas j hj) (ae_of_all _ fun ω ↦ upperTruncLe_le hy)
    have hdom1 : Integrable (fun ω ↦ 1 + θ * X' j ω) P :=
      (integrable_const (1 : ℝ)).add (hX'j_int.const_mul θ)
    have hdom2 : Integrable (fun ω ↦ fukNagaevQuadConst r * θ ^ 2 * X j ω ^ 2 + cw * |X j ω| ^ r)
        P := (hXj_sq.const_mul _).add ((hint j hj).const_mul cw)
    have hK_nn : 0 ≤ fukNagaevQuadConst r := (fukNagaevQuadConst_pos hr).le
    have hint_le : mgf (X' j) P θ ≤ 1 +
        fukNagaevQuadConst r * θ ^ 2 * (∫ ω, X j ω ^ 2 ∂P) + cw * ∫ ω, |X j ω| ^ r ∂P := by
      have hmono := integral_mono hexp_int (hdom1.add hdom2) fun ω ↦ by
        have hpt := exp_mul_le_fukNagaev_trunc hr hθ hy (upperTruncLe_le (t := X j ω) hy)
        have hif : (if r < θ * y then Real.exp (θ * y) / y ^ r * |X' j ω| ^ r else 0) =
            cw * |X' j ω| ^ r := by
          dsimp only [cw]; split_ifs <;> ring
        rw [hif] at hpt
        have hsq_le : X' j ω ^ 2 ≤ X j ω ^ 2 := sq_upperTruncLe_le y (X j ω)
        have hrp_le : |X' j ω| ^ r ≤ |X j ω| ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_upperTruncLe_le y (X j ω)) (by linarith)
        have h1 : fukNagaevQuadConst r * θ ^ 2 * X' j ω ^ 2 ≤
            fukNagaevQuadConst r * θ ^ 2 * X j ω ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        have h2 : cw * |X' j ω| ^ r ≤ cw * |X j ω| ^ r :=
          mul_le_mul_of_nonneg_left hrp_le hcw_nn
        dsimp only [Pi.add_apply]
        linarith
      have hrhs_eq : ∫ ω, ((1 + θ * X' j ω) +
            (fukNagaevQuadConst r * θ ^ 2 * X j ω ^ 2 + cw * |X j ω| ^ r)) ∂P =
          (1 + θ * ∫ ω, X' j ω ∂P) +
            (fukNagaevQuadConst r * θ ^ 2 * (∫ ω, X j ω ^ 2 ∂P) + cw * ∫ ω, |X j ω| ^ r ∂P) := by
        rw [integral_add hdom1 hdom2,
          integral_add (integrable_const (1 : ℝ)) (hX'j_int.const_mul θ),
          integral_add (hXj_sq.const_mul _) ((hint j hj).const_mul cw),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
          integral_const_mul]
      rw [mgf]
      dsimp only [Pi.add_apply] at hmono
      rw [hrhs_eq] at hmono
      nlinarith
    linarith [Real.add_one_le_exp (fukNagaevQuadConst r * θ ^ 2 * (∫ ω, X j ω ^ 2 ∂P) +
      cw * ∫ ω, |X j ω| ^ r ∂P)]
  have hS'_tail : P.real {ω | u ≤ ∑ j ∈ s, X' j ω} ≤
      Real.exp (-(θ * u) + fukNagaevQuadConst r * θ ^ 2 * (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) +
        if r < θ * y then Real.exp (θ * y) / y ^ r * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P else 0) := by
    have hS'_meas : AEMeasurable (fun ω ↦ ∑ j ∈ s, X' j ω) P :=
      Finset.aemeasurable_fun_sum s hX'_meas
    have hS'_le : ∀ᵐ ω ∂P, ∑ j ∈ s, X' j ω ≤ (s.card : ℝ) * y := ae_of_all _ fun ω ↦ by
      simpa only [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul s (fun j ↦ X' j ω) y fun j _ ↦ upperTruncLe_le hy
    have hchern := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω ↦ ∑ j ∈ s, X' j ω)
      u hθ.le (integrable_exp_mul_of_le θ ((s.card : ℝ) * y) hθ.le hS'_meas hS'_le)
    have hprod : mgf (fun ω ↦ ∑ j ∈ s, X' j ω) P θ = ∏ j ∈ s, mgf (X' j) P θ := by
      have h1 := hX'_ind.mgf_sum_of_aemeasurable (s := (Finset.univ : Finset s))
        (fun j _ ↦ hX'_meas j.val j.property) (t := θ)
      have hsum_eq : (fun ω ↦ ∑ j ∈ s, X' j ω) =
          fun ω ↦ ∑ j ∈ (Finset.univ : Finset s), s.restrict X' j ω := by
        ext ω; exact (Finset.sum_coe_sort s fun j ↦ X' j ω).symm
      rw [hsum_eq, h1]
      exact Finset.prod_coe_sort s fun j ↦ mgf (X' j) P θ
    have hmgf_prod : mgf (fun ω ↦ ∑ j ∈ s, X' j ω) P θ ≤
        Real.exp (fukNagaevQuadConst r * θ ^ 2 * (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) +
          cw * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) := by
      rw [hprod]
      calc ∏ j ∈ s, mgf (X' j) P θ
          ≤ ∏ j ∈ s, Real.exp (fukNagaevQuadConst r * θ ^ 2 * ∫ ω, X j ω ^ 2 ∂P +
              cw * ∫ ω, |X j ω| ^ r ∂P) := by
            gcongr with j hj
            · exact fun _ _ ↦ mgf_nonneg
            · exact hmgf_j j hj
        _ = Real.exp (∑ j ∈ s, (fukNagaevQuadConst r * θ ^ 2 * ∫ ω, X j ω ^ 2 ∂P +
              cw * ∫ ω, |X j ω| ^ r ∂P)) := (Real.exp_sum _ _).symm
        _ = Real.exp (fukNagaevQuadConst r * θ ^ 2 * (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) +
              cw * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcw_eq : cw * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P =
        if r < θ * y then Real.exp (θ * y) / y ^ r * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P else 0 := by
      dsimp only [cw]; split_ifs <;> ring
    calc P.real {ω | u ≤ ∑ j ∈ s, X' j ω}
        ≤ Real.exp (-θ * u) * mgf (fun ω ↦ ∑ j ∈ s, X' j ω) P θ := hchern
      _ ≤ Real.exp (-θ * u) *
            Real.exp (fukNagaevQuadConst r * θ ^ 2 * (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) +
              cw * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) :=
          mul_le_mul_of_nonneg_left hmgf_prod (Real.exp_pos _).le
      _ = Real.exp (-(θ * u) + fukNagaevQuadConst r * θ ^ 2 * (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) +
            if r < θ * y then Real.exp (θ * y) / y ^ r * ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P else 0) := by
          rw [← Real.exp_add, hcw_eq]; congr 1; ring
  have huni := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  linarith

/-- If `r ≥ 2` and `∑ j ∈ s, ∫ X j ^ 2 = 0`, then `∑ j ∈ s, X j = 0` almost everywhere. -/
theorem ae_finset_sum_eq_zero_of_sum_sq_eq_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r : ℝ} (hr : 2 ≤ r)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hB0 : ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = 0) :
    ∀ᵐ ω ∂P, ∑ j ∈ s, X j ω = 0 := by
  have heach : ∀ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).mp hB0
  have hXj0 : ∀ j ∈ s, ∀ᵐ ω ∂P, X j ω = 0 := fun j hj ↦ by
    have hsq := integrable_sq_of_integrable_abs_rpow hr (hX j hj) (hint j hj)
    have hae : (fun ω ↦ X j ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq).mp (heach j hj)
    filter_upwards [hae] with ω hω
    exact sq_eq_zero_iff.mp hω
  filter_upwards [(Filter.eventually_all_finset s).2 hXj0] with ω hω
  exact Finset.sum_eq_zero hω

/-- **Optimized one-sided Fuk–Nagaev inequality (`r ≥ 2`, upper tail)**: for mutually independent
centered `P`-a.e. measurable real random variables `(X j)_{j ∈ s}` with finite `r`-th absolute
moment and `u > 0`,
`P.real {ω | u ≤ ∑ j ∈ s, X j ω} ≤ C_1(r) M_r / u^r + if B = 0 then 0 else exp(-c_1(r) u^2 / B)`.
-/
theorem measureReal_finset_sum_ge_le_fukNagaev_oneSided
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr : 2 ≤ r) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0) :
    P.real {ω | u ≤ ∑ j ∈ s, X j ω} ≤
      fukNagaevOneSidedConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r +
        if ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = 0 then 0
        else Real.exp (-(fukNagaevOneSidedExpConst r * u ^ 2 / ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)) := by
  set B : ℝ := ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P
  set Mr : ℝ := ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P
  have hK_pos : 0 < fukNagaevQuadConst r := fukNagaevQuadConst_pos hr
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hMr_nn : 0 ≤ Mr :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hC1_pos : 0 < fukNagaevOneSidedConst r := fukNagaevOneSidedConst_pos r
  by_cases hB0 : B = 0
  · simp only [hB0, ↓reduceIte, add_zero]
    have hsum0 := ae_finset_sum_eq_zero_of_sum_sq_eq_zero hr hX hint hB0
    have hnull : P.real {ω | u ≤ ∑ j ∈ s, X j ω} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum0)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    rw [hnull]; positivity
  simp only [hB0, ↓reduceIte]
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  set y : ℝ := u / 4
  have hy_pos : 0 < y := by positivity
  have h4r : Mr / y ^ r = (4 : ℝ) ^ r * Mr / u ^ r := by
    dsimp only [y]
    rw [Real.div_rpow hu.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div, mul_comm]
  by_cases hMr0 : Mr = 0
  · set θ : ℝ := u / (2 * fukNagaevQuadConst r * B)
    have hθ_pos : 0 < θ := by positivity
    have htrunc := measureReal_finset_sum_ge_le_fukNagaev_trunc u hr hy_pos hθ_pos hX hind hint
      hmean
    rw [show ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P = Mr from rfl,
      show ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = B from rfl, hMr0] at htrunc
    have hzero_if : (if r < θ * y then Real.exp (θ * y) / y ^ r * 0 else 0) = 0 := by
      split_ifs <;> ring
    rw [zero_div, zero_add, hzero_if, add_zero] at htrunc
    have hexp_eq : -(θ * u) + fukNagaevQuadConst r * θ ^ 2 * B =
        -(u ^ 2 / (4 * fukNagaevQuadConst r * B)) := by
      dsimp only [θ]; field_simp [hK_pos.ne', hB_pos.ne']; ring
    rw [hexp_eq] at htrunc
    have hle : -(u ^ 2 / (4 * fukNagaevQuadConst r * B)) ≤
        -(fukNagaevOneSidedExpConst r * u ^ 2 / B) := by
      rw [fukNagaevOneSidedExpConst, neg_le_neg_iff]
      calc 3 / (16 * fukNagaevQuadConst r) * u ^ 2 / B
          = 3 * u ^ 2 / (16 * fukNagaevQuadConst r * B) := by ring
        _ ≤ 4 * u ^ 2 / (16 * fukNagaevQuadConst r * B) := by gcongr; norm_num
        _ = u ^ 2 / (4 * fukNagaevQuadConst r * B) := by ring
    calc P.real {ω | u ≤ ∑ j ∈ s, X j ω}
        ≤ Real.exp (-(u ^ 2 / (4 * fukNagaevQuadConst r * B))) := htrunc
      _ ≤ Real.exp (-(fukNagaevOneSidedExpConst r * u ^ 2 / B)) := Real.exp_le_exp.mpr hle
      _ = fukNagaevOneSidedConst r * 0 / u ^ r +
            Real.exp (-(fukNagaevOneSidedExpConst r * u ^ 2 / B)) := by ring
      _ = fukNagaevOneSidedConst r * Mr / u ^ r +
            Real.exp (-(fukNagaevOneSidedExpConst r * u ^ 2 / B)) := by rw [hMr0]
  have hMr_pos : 0 < Mr := lt_of_le_of_ne hMr_nn (Ne.symm hMr0)
  by_cases htriv : y ^ r ≤ Mr
  · have hprob : P.real {ω | u ≤ ∑ j ∈ s, X j ω} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
    have hterm1 : 2 ≤ fukNagaevOneSidedConst r * Mr / u ^ r := by
      have h1 : 1 ≤ Mr / y ^ r := (one_le_div (Real.rpow_pos_of_pos hy_pos r)).mpr htriv
      rw [fukNagaevOneSidedConst]
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * (Mr / y ^ r) := by linarith
        _ = 2 * (4 : ℝ) ^ r * Mr / u ^ r := by rw [h4r]; ring
    linarith [Real.exp_pos (-(fukNagaevOneSidedExpConst r * u ^ 2 / B))]
  push Not at htriv
  set θ1 : ℝ := y⁻¹ * Real.log (y ^ r / Mr)
  set θ2 : ℝ := u / (2 * fukNagaevQuadConst r * B)
  have hθ1_pos : 0 < θ1 := by
    have hgt : 1 < y ^ r / Mr := (one_lt_div hMr_pos).mpr htriv
    exact mul_pos (inv_pos.mpr hy_pos) (Real.log_pos hgt)
  have hθ2_pos : 0 < θ2 := by positivity
  set θ : ℝ := min θ1 θ2
  have hθ_pos : 0 < θ := lt_min hθ1_pos hθ2_pos
  have htrunc := measureReal_finset_sum_ge_le_fukNagaev_trunc u hr hy_pos hθ_pos hX hind hint hmean
  rw [show ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P = Mr from rfl,
    show ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = B from rfl] at htrunc
  have hexp_θy_le : Real.exp (θ * y) / y ^ r * Mr ≤ 1 := by
    have hθ_le : θ * y ≤ θ1 * y := mul_le_mul_of_nonneg_right (min_le_left _ _) hy_pos.le
    have hθ1y : θ1 * y = Real.log (y ^ r / Mr) := by
      dsimp only [θ1]; field_simp [hy_pos.ne']
    have hexp_le : Real.exp (θ * y) ≤ y ^ r / Mr := by
      calc Real.exp (θ * y) ≤ Real.exp (θ1 * y) := Real.exp_le_exp.mpr hθ_le
        _ = y ^ r / Mr := by
            rw [hθ1y, Real.exp_log (div_pos (Real.rpow_pos_of_pos hy_pos r) hMr_pos)]
    calc Real.exp (θ * y) / y ^ r * Mr
        ≤ (y ^ r / Mr) / y ^ r * Mr := by gcongr
      _ = 1 := by field_simp [(Real.rpow_pos_of_pos hy_pos r).ne', hMr_pos.ne']
  have hif_le : (if r < θ * y then Real.exp (θ * y) / y ^ r * Mr else 0) ≤
      if r < θ * y then 1 else 0 := by
    split_ifs <;> linarith
  rcases le_total θ1 θ2 with h12 | h21
  · have hθ_eq : θ = θ1 := min_eq_left h12
    have hquad : fukNagaevQuadConst r * θ1 * B ≤ u / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ fukNagaevQuadConst r * B)
      have hrhs : fukNagaevQuadConst r * B * θ2 = u / 2 := by
        dsimp only [θ2]; field_simp [hK_pos.ne', hB_pos.ne']
      linarith
    have hmain : -(θ1 * u) + fukNagaevQuadConst r * θ1 ^ 2 * B ≤ -(2 * (θ1 * y)) := by
      have h1 : fukNagaevQuadConst r * θ1 ^ 2 * B = θ1 * (fukNagaevQuadConst r * θ1 * B) := by ring
      have h2 : θ1 * (fukNagaevQuadConst r * θ1 * B) ≤ θ1 * (u / 2) :=
        mul_le_mul_of_nonneg_left hquad hθ1_pos.le
      have h3 : θ1 * u = 4 * (θ1 * y) := by dsimp only [y]; ring
      linarith
    have hexp_arg : -(θ * u) + fukNagaevQuadConst r * θ ^ 2 * B +
        (if r < θ * y then Real.exp (θ * y) / y ^ r * Mr else 0) ≤ -(θ1 * y) := by
      rw [hθ_eq] at hif_le ⊢
      have hθ1y_pos : 0 < θ1 * y := mul_pos hθ1_pos hy_pos
      split_ifs at hif_le ⊢ with hbig <;> linarith
    have hexp_eq : Real.exp (-(θ1 * y)) = Mr / y ^ r := by
      have hθ1y : θ1 * y = Real.log (y ^ r / Mr) := by
        dsimp only [θ1]; field_simp [hy_pos.ne']
      rw [hθ1y, Real.exp_neg, Real.exp_log (div_pos (Real.rpow_pos_of_pos hy_pos r) hMr_pos),
        inv_div]
    have hbound : P.real {ω | u ≤ ∑ j ∈ s, X j ω} ≤ 2 * (Mr / y ^ r) := by
      have he := (Real.exp_le_exp.mpr hexp_arg).trans_eq hexp_eq
      linarith
    have h2eq : 2 * (Mr / y ^ r) = fukNagaevOneSidedConst r * Mr / u ^ r := by
      rw [h4r, fukNagaevOneSidedConst]; ring
    linarith [Real.exp_pos (-(fukNagaevOneSidedExpConst r * u ^ 2 / B))]
  · have hθ_eq : θ = θ2 := min_eq_right h21
    have hquad_eq : -(θ2 * u) + fukNagaevQuadConst r * θ2 ^ 2 * B =
        -(u ^ 2 / (4 * fukNagaevQuadConst r * B)) := by
      dsimp only [θ2]; field_simp [hK_pos.ne', hB_pos.ne']; ring
    have hθ2y_eq : θ2 * y = u ^ 2 / (8 * fukNagaevQuadConst r * B) := by
      dsimp only [θ2, y]; ring
    have hexp_arg : -(θ * u) + fukNagaevQuadConst r * θ ^ 2 * B +
        (if r < θ * y then Real.exp (θ * y) / y ^ r * Mr else 0) ≤
        -(fukNagaevOneSidedExpConst r * u ^ 2 / B) := by
      rw [hθ_eq] at hif_le ⊢
      rw [hquad_eq, fukNagaevOneSidedExpConst]
      set q16 : ℝ := u ^ 2 / (16 * fukNagaevQuadConst r * B)
      have h4 : u ^ 2 / (4 * fukNagaevQuadConst r * B) = 4 * q16 := by
        dsimp only [q16]; ring
      have h3 : 3 / (16 * fukNagaevQuadConst r) * u ^ 2 / B = 3 * q16 := by
        dsimp only [q16]; ring
      have h2 : u ^ 2 / (8 * fukNagaevQuadConst r * B) = 2 * q16 := by
        dsimp only [q16]; ring
      rw [h4, h3]
      split_ifs at hif_le ⊢ with hbig
      · have h1 : (1 : ℝ) < q16 := by linarith
        linarith
      · have hnn : 0 ≤ q16 := by dsimp only [q16]; positivity
        linarith
    have hpoly : Mr / y ^ r ≤ fukNagaevOneSidedConst r * Mr / u ^ r := by
      rw [h4r, fukNagaevOneSidedConst]
      have hnn : 0 ≤ (4 : ℝ) ^ r * Mr / u ^ r := by positivity
      linarith [show 2 * (4 : ℝ) ^ r * Mr / u ^ r = 2 * ((4 : ℝ) ^ r * Mr / u ^ r) by ring]
    linarith [Real.exp_le_exp.mpr hexp_arg]

/-- **Optimized one-sided Fuk–Nagaev inequality (`r ≥ 2`, lower tail)**: symmetric counterpart of
`measureReal_finset_sum_ge_le_fukNagaev_oneSided`. -/
theorem measureReal_finset_sum_le_neg_le_fukNagaev_oneSided
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr : 2 ≤ r) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0) :
    P.real {ω | ∑ j ∈ s, X j ω ≤ -u} ≤
      fukNagaevOneSidedConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r +
        if ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = 0 then 0
        else Real.exp (-(fukNagaevOneSidedExpConst r * u ^ 2 / ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)) := by
  have hneg_ind : iIndepFun (s.restrict fun j ω ↦ -X j ω) P :=
    hind.comp (fun _ : s ↦ fun t : ℝ ↦ -t) (fun _ ↦ measurable_neg)
  have hbound := measureReal_finset_sum_ge_le_fukNagaev_oneSided
    (X := fun j ω ↦ -X j ω) hr hu
    (fun j hj ↦ (hX j hj).neg) hneg_ind
    (fun j hj ↦ by simpa only [abs_neg] using hint j hj)
    (fun j hj ↦ by rw [integral_neg, hmean j hj, neg_zero])
  have hset : {ω | ∑ j ∈ s, X j ω ≤ -u} = {ω | u ≤ ∑ j ∈ s, -X j ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, le_neg]
  rw [hset]
  simpa only [abs_neg, neg_sq] using hbound

/-- **Factor-two two-sided Fuk–Nagaev inequality (`r ≥ 2`)**: obtained by combining the upper- and
lower-tail bounds of `measureReal_finset_sum_ge_le_fukNagaev_oneSided`. -/
theorem measureReal_abs_finset_sum_ge_le_fukNagaev_two
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr : 2 ≤ r) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0) :
    P.real {ω | u ≤ |∑ j ∈ s, X j ω|} ≤
      2 * fukNagaevOneSidedConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r +
        if ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = 0 then 0
        else 2 * Real.exp
          (-(fukNagaevOneSidedExpConst r * u ^ 2 / ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)) := by
  have hsub : {ω | u ≤ |∑ j ∈ s, X j ω|} ⊆
      {ω | u ≤ ∑ j ∈ s, X j ω} ∪ {ω | ∑ j ∈ s, X j ω ≤ -u} := fun ω hω ↦ by
    rcases le_abs.mp (Set.mem_ofPred_eq.mp hω) with h1 | h2
    · exact Or.inl (Set.mem_ofPred_eq.mpr h1)
    · exact Or.inr (Set.mem_ofPred_eq.mpr (by linarith))
  have huni := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hup := measureReal_finset_sum_ge_le_fukNagaev_oneSided hr hu hX hind hint hmean
  have hlo := measureReal_finset_sum_le_neg_le_fukNagaev_oneSided hr hu hX hind hint hmean
  have h2 : 2 * fukNagaevOneSidedConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r =
      2 * (fukNagaevOneSidedConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r) := by ring
  rw [h2]
  split_ifs at hup hlo ⊢ <;> linarith

private lemma measureReal_abs_ge_le_katzPetrov
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {δ z : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hz : 0 < z)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ (2 + δ)) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) :
    P.real {ω | z ≤ (√(∑ j ∈ s, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ * |∑ j ∈ s, X j ω|} ≤
      1 - (cdf (gaussianReal 0 1) (z / 2) - cdf (gaussianReal 0 1) (-(z / 2))) +
        192 * ((∑ j ∈ s, ∫ ω, |X j ω| ^ (2 + δ) ∂P) /
          (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) ^ ((2 + δ) / 2)) := by
  set B : ℝ := ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P
  set W : Ω → ℝ := fun ω ↦ (√B)⁻¹ * ∑ j ∈ s, X j ω
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr hB
  have hW_meas : AEMeasurable W P :=
    (Finset.aemeasurable_fun_sum s hX).const_mul (√B)⁻¹
  have hW_abs : {ω | z ≤ (√B)⁻¹ * |∑ j ∈ s, X j ω|} = {ω | z ≤ |W ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, W, abs_mul, abs_of_pos (inv_pos.mpr hsqrtB_pos)]
  rw [hW_abs]
  have hsub : {ω | z ≤ |W ω|} ⊆ {ω | z / 2 < W ω} ∪ {ω | W ω ≤ -(z / 2)} := fun ω hω ↦ by
    rcases le_abs.mp (Set.mem_ofPred_eq.mp hω) with h1 | h2
    · exact Or.inl (Set.mem_ofPred_eq.mpr (by linarith))
    · exact Or.inr (Set.mem_ofPred_eq.mpr (by linarith))
  have huni := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hcompl : P.real {ω | z / 2 < W ω} = 1 - P.real {ω | W ω ≤ z / 2} := by
    have hnm : NullMeasurableSet {ω | W ω ≤ z / 2} P :=
      hW_meas.nullMeasurable measurableSet_Iic
    have heq : {ω | z / 2 < W ω} = {ω | W ω ≤ z / 2}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [heq, measureReal_def, prob_compl_eq_one_sub₀ hnm,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def]
  have hkp_pos := ProbabilityTheory.abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow
    s hδ0 hδ1 hX hind hint hmean hB (z / 2)
  have hkp_neg := ProbabilityTheory.abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow
    s hδ0 hδ1 hX hind hint hmean hB (-(z / 2))
  have hL_eq : B ^ (-(2 + δ) / 2) * (∑ j ∈ s, ∫ ω, |X j ω| ^ (2 + δ) ∂P) =
      (∑ j ∈ s, ∫ ω, |X j ω| ^ (2 + δ) ∂P) / B ^ ((2 + δ) / 2) := by
    rw [neg_div, Real.rpow_neg hB.le, inv_mul_eq_div]
  have h1 : 1 - P.real {ω | W ω ≤ z / 2} ≤ 1 - cdf (gaussianReal 0 1) (z / 2) +
      96 * ((∑ j ∈ s, ∫ ω, |X j ω| ^ (2 + δ) ∂P) / B ^ ((2 + δ) / 2)) := by
    have hle := (abs_le.mp hkp_pos).left
    rw [mul_assoc, hL_eq] at hle
    linarith
  have h2 : P.real {ω | W ω ≤ -(z / 2)} ≤ cdf (gaussianReal 0 1) (-(z / 2)) +
      96 * ((∑ j ∈ s, ∫ ω, |X j ω| ^ (2 + δ) ∂P) / B ^ ((2 + δ) / 2)) := by
    have hle := (abs_le.mp hkp_neg).right
    rw [mul_assoc, hL_eq] at hle
    linarith
  linarith

/-- **Factor-one two-sided Fuk–Nagaev inequality (`r ≥ 2`, non-strict tail)**: for mutually
independent centered `P`-a.e. measurable real random variables `(X j)_{j ∈ s}` with finite `r`-th
absolute moment and `u > 0`,
`P.real {ω | u ≤ |∑ j ∈ s, X j ω|} ≤ C_FN(r) M_r / u^r + if B = 0 then 0 else exp(-c_FN(r) u^2/B)`.
-/
theorem measureReal_abs_finset_sum_ge_le_fukNagaev
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr : 2 ≤ r) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0) :
    P.real {ω | u ≤ |∑ j ∈ s, X j ω|} ≤
      fukNagaevPolyConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r +
        if ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = 0 then 0
        else Real.exp (-(fukNagaevExpConst r * u ^ 2 / ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)) := by
  set B : ℝ := ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P
  set Mr : ℝ := ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hMr_nn : 0 ≤ Mr :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hC_pos : 0 < fukNagaevPolyConst r := fukNagaevPolyConst_pos r
  by_cases hB0 : B = 0
  · simp only [hB0, ↓reduceIte, add_zero]
    have hsum0 := ae_finset_sum_eq_zero_of_sum_sq_eq_zero hr hX hint hB0
    have hnull : P.real {ω | u ≤ |∑ j ∈ s, X j ω|} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum0)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro h0; rw [h0, abs_zero] at hω; linarith
    rw [hnull]; positivity
  simp only [hB0, ↓reduceIte]
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr hB_pos
  set z : ℝ := u / √B
  set Lr : ℝ := Mr / B ^ (r / 2)
  have hz_pos : 0 < z := div_pos hu hsqrtB_pos
  have hLr_nn : 0 ≤ Lr := div_nonneg hMr_nn (Real.rpow_pos_of_pos hB_pos _).le
  have hz2 : u ^ 2 / B = z ^ 2 := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt hB_pos.le]
  have hLr_z : Lr * z ^ (-r) = Mr / u ^ r := by
    dsimp only [Lr, z]
    rw [Real.rpow_neg hz_pos.le, Real.div_rpow hu.le hsqrtB_pos.le, inv_div,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hB_pos.le, show (1 / 2 : ℝ) * r = r / 2 by ring]
    field_simp [(Real.rpow_pos_of_pos hB_pos (r / 2)).ne', (Real.rpow_pos_of_pos hu r).ne']
  have hset_W : {ω | u ≤ |∑ j ∈ s, X j ω|} = {ω | z ≤ (√B)⁻¹ * |∑ j ∈ s, X j ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, z, div_eq_inv_mul, inv_mul_le_iff₀ hsqrtB_pos,
      ← mul_assoc, mul_inv_cancel₀ hsqrtB_pos.ne', one_mul]
  have hz0_pos : 0 < fukNagaevCutoff r := fukNagaevCutoff_pos hr
  have hc1_pos : 0 < fukNagaevOneSidedExpConst r := fukNagaevOneSidedExpConst_pos hr
  -- Case 1: z ≥ z_0(r)
  by_cases hlarge : fukNagaevCutoff r ≤ z
  · have htwo := measureReal_abs_finset_sum_ge_le_fukNagaev_two hr hu hX hind hint hmean
    simp only [show ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = B from rfl,
      show ∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P = Mr from rfl, hB0, ↓reduceIte] at htwo
    have hpoly_le : 2 * fukNagaevOneSidedConst r ≤ fukNagaevPolyConst r := by
      rw [fukNagaevOneSidedConst, fukNagaevPolyConst]
      simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
        le_max_left (4 * (4 : ℝ) ^ r) _
    have hcz : 2 * Real.log 2 ≤ fukNagaevOneSidedExpConst r * z ^ 2 := by
      have hsq : fukNagaevCutoff r ^ 2 ≤ z ^ 2 :=
        pow_le_pow_left₀ hz0_pos.le hlarge 2
      have hz0_sq : fukNagaevCutoff r ^ 2 = 2 * Real.log 2 / fukNagaevOneSidedExpConst r :=
        Real.sq_sqrt (by positivity)
      rw [hz0_sq, div_le_iff₀ hc1_pos] at hsq
      linarith
    have hexp_le : 2 * Real.exp (-(fukNagaevOneSidedExpConst r * u ^ 2 / B)) ≤
        Real.exp (-(fukNagaevExpConst r * u ^ 2 / B)) := by
      rw [show fukNagaevOneSidedExpConst r * u ^ 2 / B =
            fukNagaevOneSidedExpConst r * (u ^ 2 / B) by ring,
          show fukNagaevExpConst r * u ^ 2 / B =
            fukNagaevExpConst r * (u ^ 2 / B) by ring, hz2]
      calc 2 * Real.exp (-(fukNagaevOneSidedExpConst r * z ^ 2))
          = Real.exp (Real.log 2) * Real.exp (-(fukNagaevOneSidedExpConst r * z ^ 2)) := by
            rw [Real.exp_log (by norm_num)]
        _ = Real.exp (Real.log 2 - fukNagaevOneSidedExpConst r * z ^ 2) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(fukNagaevOneSidedExpConst r / 2 * z ^ 2)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp (-(fukNagaevExpConst r * z ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hmin : fukNagaevExpConst r ≤ fukNagaevOneSidedExpConst r / 2 := min_le_left _ _
            nlinarith [sq_nonneg z]
    have hterm1 : 2 * fukNagaevOneSidedConst r * Mr / u ^ r ≤ fukNagaevPolyConst r * Mr / u ^ r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly_le hMr_nn)
        (Real.rpow_nonneg hu.le r)
    linarith
  -- Case 2: 0 < z < z_0(r)
  push Not at hlarge
  have hgoal_iff : fukNagaevPolyConst r * Mr / u ^ r +
      Real.exp (-(fukNagaevExpConst r * u ^ 2 / B)) =
      fukNagaevPolyConst r * Lr * z ^ (-r) + Real.exp (-(fukNagaevExpConst r * z ^ 2)) := by
    rw [mul_div_assoc, ← hLr_z, mul_assoc,
      show fukNagaevExpConst r * u ^ 2 / B = fukNagaevExpConst r * (u ^ 2 / B) by ring, hz2]
  rw [hgoal_iff]
  have h192_le : 192 * fukNagaevCutoff r ^ r ≤ fukNagaevPolyConst r :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h192_z : 1 ≤ fukNagaevCutoff r ^ r * z ^ (-r) := by
    rw [Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hz_pos r)]
    exact Real.rpow_le_rpow hz_pos.le hlarge.le (by linarith)
  have hprob_le_one : P.real {ω | u ≤ |∑ j ∈ s, X j ω|} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
  -- Subcase 2a: r = 2
  rcases eq_or_lt_of_le hr with rfl | hr2_lt
  · have hLr_eq : Lr = 1 := by
      dsimp only [Lr, Mr, B]
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      have hsq : (∑ j ∈ s, ∫ ω, |X j ω| ^ (2 : ℝ) ∂P) = ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P :=
        Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only; rw [Real.rpow_two, sq_abs])
      rw [hsq, div_self hB_pos.ne']
    have hz0_le_C : fukNagaevCutoff 2 ^ (2 : ℝ) ≤ fukNagaevPolyConst 2 := by
      have hnn : 0 ≤ fukNagaevCutoff 2 ^ (2 : ℝ) := Real.rpow_nonneg hz0_pos.le _
      linarith
    have hterm : 1 ≤ fukNagaevPolyConst 2 * Lr * z ^ (-(2 : ℝ)) := by
      rw [hLr_eq, mul_one]
      calc (1 : ℝ) ≤ fukNagaevCutoff 2 ^ (2 : ℝ) * z ^ (-(2 : ℝ)) := h192_z
        _ ≤ fukNagaevPolyConst 2 * z ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hz0_le_C (Real.rpow_nonneg hz_pos.le _)
    linarith [Real.exp_pos (-(fukNagaevExpConst 2 * z ^ 2))]
  -- Subcase 2b: 2 < r ≤ 3
  by_cases hr3 : r ≤ 3
  · set δ : ℝ := r - 2
    have hδ0 : 0 < δ := by linarith
    have hδ1 : δ ≤ 1 := by linarith
    have h2δ : 2 + δ = r := by ring
    have hkp := measureReal_abs_ge_le_katzPetrov hδ0 hδ1 hz_pos hX hind
      (by simpa only [h2δ] using hint) hmean hB_pos
    rw [hset_W]
    simp only [h2δ] at hkp
    have hsb := gaussianReal_cdf_sub_ge_smallBallSlope_mul hz_pos hlarge.le
    have hexp := one_sub_smallBallSlope_mul_le_exp hr hz_pos hlarge.le
    have hα_pos : 0 < fukNagaevSmallBallSlope r := fukNagaevSmallBallSlope_pos r
    have hpoly_part : 192 * Lr ≤ fukNagaevPolyConst r * Lr * z ^ (-r) := by
      calc 192 * Lr
          ≤ 192 * Lr * (fukNagaevCutoff r ^ r * z ^ (-r)) := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left h192_z (by positivity : 0 ≤ 192 * Lr)
        _ = (192 * fukNagaevCutoff r ^ r) * (Lr * z ^ (-r)) := by ring
        _ ≤ fukNagaevPolyConst r * (Lr * z ^ (-r)) :=
            mul_le_mul_of_nonneg_right h192_le (mul_nonneg hLr_nn (Real.rpow_nonneg hz_pos.le _))
        _ = fukNagaevPolyConst r * Lr * z ^ (-r) := by ring
    have hαz_pos : 0 < fukNagaevSmallBallSlope r / 2 * z := by positivity
    linarith
  -- Subcase 2c: r > 3
  push Not at hr3
  by_cases hLr1 : 1 ≤ Lr
  · have hz0_le_C : fukNagaevCutoff r ^ r ≤ fukNagaevPolyConst r := by
      have hnn : 0 ≤ fukNagaevCutoff r ^ r := Real.rpow_nonneg hz0_pos.le _
      linarith
    have hterm : 1 ≤ fukNagaevPolyConst r * Lr * z ^ (-r) := by
      calc (1 : ℝ) ≤ 1 * (fukNagaevCutoff r ^ r * z ^ (-r)) := by linarith
        _ ≤ Lr * (fukNagaevCutoff r ^ r * z ^ (-r)) :=
            mul_le_mul_of_nonneg_right hLr1 (by positivity)
        _ = fukNagaevCutoff r ^ r * (Lr * z ^ (-r)) := by ring
        _ ≤ fukNagaevPolyConst r * (Lr * z ^ (-r)) :=
            mul_le_mul_of_nonneg_right hz0_le_C (mul_nonneg hLr_nn (Real.rpow_nonneg hz_pos.le _))
        _ = fukNagaevPolyConst r * Lr * z ^ (-r) := by ring
    linarith [Real.exp_pos (-(fukNagaevExpConst r * z ^ 2))]
  push Not at hLr1
  have h3_int : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ (2 + (1 : ℝ))) P := fun j hj ↦ by
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
    exact integrable_abs_rpow_of_le (by norm_num) hr3.le (hX j hj) (hint j hj)
  have hkp := measureReal_abs_ge_le_katzPetrov zero_lt_one le_rfl hz_pos hX hind h3_int hmean hB_pos
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hkp
  rw [hset_W]
  have hsb := gaussianReal_cdf_sub_ge_smallBallSlope_mul hz_pos hlarge.le
  have hexp := one_sub_smallBallSlope_mul_le_exp hr hz_pos hlarge.le
  have hlyap := sum_integral_abs_cube_div_rpow_le hr3 hX hint hB_pos
  set L3 : ℝ := (∑ j ∈ s, ∫ ω, |X j ω| ^ (3 : ℝ) ∂P) / B ^ ((3 : ℝ) / 2)
  have hLr_pow : Lr ^ (1 / (r - 2)) ≤ Lr ^ (1 / (r + 1)) := by
    have hexp_lt : 1 / (r + 1) ≤ 1 / (r - 2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    rcases eq_or_lt_of_le hLr_nn with h0 | hLr_pos
    · rw [← h0, Real.zero_rpow (by positivity : (1 : ℝ) / (r - 2) ≠ 0),
        Real.zero_rpow (by positivity : (1 : ℝ) / (r + 1) ≠ 0)]
    · exact Real.rpow_le_rpow_of_exponent_ge hLr_pos hLr1.le hexp_lt
  have hα_pos : 0 < fukNagaevSmallBallSlope r := fukNagaevSmallBallSlope_pos r
  set a : ℝ := fukNagaevSmallBallSlope r / 2 * z
  set b : ℝ := (192 : ℝ) ^ (r + 1) * (2 / fukNagaevSmallBallSlope r) ^ r * Lr * z ^ (-r)
  set p : ℝ := r / (r + 1)
  set q : ℝ := 1 / (r + 1)
  have ha_pos : 0 < a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq : p + q = 1 := by
    dsimp only [p, q]; field_simp [(by linarith : r + 1 ≠ 0)]
  have hab_eq : a ^ p * b ^ q = 192 * Lr ^ (1 / (r + 1)) := by
    rcases eq_or_lt_of_le hLr_nn with h0 | hLr_pos
    · have hb0 : b = 0 := by dsimp only [b]; rw [← h0]; ring
      rw [hb0, Real.zero_rpow hq_pos.ne', mul_zero, ← h0, Real.zero_rpow hq_pos.ne', mul_zero]
    · have hinv : (2 / fukNagaevSmallBallSlope r) = (fukNagaevSmallBallSlope r / 2)⁻¹ := by
        field_simp [hα_pos.ne']
      have h1 : b ^ q = 192 * (fukNagaevSmallBallSlope r / 2) ^ (-p) * Lr ^ q * z ^ (-p) := by
        dsimp only [b]
        rw [hinv,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hz_pos.le _),
          Real.mul_rpow (by positivity) hLr_pos.le,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 192),
          show (r + 1) * q = 1 by dsimp only [q]; field_simp [(by linarith : r + 1 ≠ 0)],
          Real.rpow_one,
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul hz_pos.le]
        have hrq : -r * q = -p := by
          dsimp only [p, q]; field_simp [(by linarith : r + 1 ≠ 0)]
        rw [hrq]
      have h2 : a ^ p = (fukNagaevSmallBallSlope r / 2) ^ p * z ^ p :=
        Real.mul_rpow (by positivity) hz_pos.le
      rw [h1, h2]
      have hc1 : (fukNagaevSmallBallSlope r / 2) ^ p *
          (fukNagaevSmallBallSlope r / 2) ^ (-p) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      have hc2 : z ^ p * z ^ (-p) = 1 := by
        rw [← Real.rpow_add hz_pos, add_neg_cancel, Real.rpow_zero]
      calc (fukNagaevSmallBallSlope r / 2) ^ p * z ^ p *
            (192 * (fukNagaevSmallBallSlope r / 2) ^ (-p) * Lr ^ q * z ^ (-p))
          = 192 * ((fukNagaevSmallBallSlope r / 2) ^ p *
              (fukNagaevSmallBallSlope r / 2) ^ (-p)) * (z ^ p * z ^ (-p)) * Lr ^ q := by ring
        _ = 192 * Lr ^ q := by rw [hc1, hc2]; ring
  have hb_le : b ≤ fukNagaevPolyConst r * Lr * z ^ (-r) := by
    have hconst : (192 : ℝ) ^ (r + 1) * (2 / fukNagaevSmallBallSlope r) ^ r ≤
        fukNagaevPolyConst r :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hnn : 0 ≤ Lr * z ^ (-r) := mul_nonneg hLr_nn (Real.rpow_nonneg hz_pos.le _)
    calc b = ((192 : ℝ) ^ (r + 1) * (2 / fukNagaevSmallBallSlope r) ^ r) * (Lr * z ^ (-r)) := by
            dsimp only [b]; ring
      _ ≤ fukNagaevPolyConst r * (Lr * z ^ (-r)) := mul_le_mul_of_nonneg_right hconst hnn
      _ = fukNagaevPolyConst r * Lr * z ^ (-r) := by ring
  have h192_L3 : 192 * L3 ≤ a + fukNagaevPolyConst r * Lr * z ^ (-r) := by
    have hprod_le : a ^ p * b ^ q ≤ a + b :=
      (rpow_mul_rpow_le_max ha_pos.le hb_nn hp_pos.le hq_pos.le hpq).trans
        (max_le (le_add_of_nonneg_right hb_nn) (le_add_of_nonneg_left ha_pos.le))
    have hL3_le : L3 ≤ Lr ^ (1 / (r + 1)) := hlyap.trans hLr_pow
    linarith
  linarith

/-- **Factor-one two-sided Fuk–Nagaev inequality (`r ≥ 2`, strict tail)**: strict-exceedance
counterpart of `measureReal_abs_finset_sum_ge_le_fukNagaev`. -/
theorem measureReal_abs_finset_sum_gt_le_fukNagaev
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr : 2 ≤ r) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0) :
    P.real {ω | u < |∑ j ∈ s, X j ω|} ≤
      fukNagaevPolyConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r +
        if ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P = 0 then 0
        else Real.exp (-(fukNagaevExpConst r * u ^ 2 / ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)).trans
    (measureReal_abs_finset_sum_ge_le_fukNagaev hr hu hX hind hint hmean)

/-- **Factor-one two-sided Fuk–Nagaev inequality (`r ≥ 2`, positive-variance form, non-strict
tail)**. -/
theorem measureReal_abs_finset_sum_ge_le_fukNagaev_of_pos
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr : 2 ≤ r) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) :
    P.real {ω | u ≤ |∑ j ∈ s, X j ω|} ≤
      fukNagaevPolyConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r +
        Real.exp (-(fukNagaevExpConst r * u ^ 2 / ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)) := by
  simpa only [hB.ne', ↓reduceIte] using
    measureReal_abs_finset_sum_ge_le_fukNagaev hr hu hX hind hint hmean

/-- **Factor-one two-sided Fuk–Nagaev inequality (`r ≥ 2`, positive-variance form, strict tail)**.
-/
theorem measureReal_abs_finset_sum_gt_le_fukNagaev_of_pos
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {X : ι → Ω → ℝ} {r u : ℝ} (hr : 2 ≤ r) (hu : 0 < u)
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P)
    (hint : ∀ j ∈ s, Integrable (fun ω ↦ |X j ω| ^ r) P)
    (hmean : ∀ j ∈ s, ∫ ω, X j ω ∂P = 0)
    (hB : 0 < ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) :
    P.real {ω | u < |∑ j ∈ s, X j ω|} ≤
      fukNagaevPolyConst r * (∑ j ∈ s, ∫ ω, |X j ω| ^ r ∂P) / u ^ r +
        Real.exp (-(fukNagaevExpConst r * u ^ 2 / ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)).trans
    (measureReal_abs_finset_sum_ge_le_fukNagaev_of_pos hr hu hX hind hint hmean hB)

end RegimeGeTwo

end PaperLib.ProbabilityTheory
