module

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import PaperLib.InformationTheory.Divergence.Unified.ComparisonInequalities
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-2 and $q$-ary Entropy Bounds, Pinsker's $L^2$ Inequality, and Conditional PMF Laws

This module bridges `Real.qaryEntropyBase` and `InformationTheory.realBinaryEntropyBits`, proves
analytic upper and lower bounds for $\log(1 - t)$, binary entropy in bits, and $q$-ary entropy
near $1 - \sigma$, establishes Pinsker's $L^2$ divergence inequality in base 2 for finite
probability mass functions, provides base-2 Shannon and conditional entropy wrappers for random
variables on general probability spaces, and defines the conditional distribution `PMF.condLaw`
along with the expected KL divergence formula for mutual information.

## Main declarations

- `InformationTheory.qaryEntropyBase_eq_realBinaryEntropyBits`,
  `InformationTheory.qaryEntropyBase_two_eq_realBinaryEntropyBits`: exact relation between
  `Real.qaryEntropyBase` and `InformationTheory.realBinaryEntropyBits`.
- `InformationTheory.log_one_sub_bounds`, `InformationTheory.realBinaryEntropyBits_approx`,
  `InformationTheory.realBinaryEntropyBits_one_sub_approx`,
  `InformationTheory.qaryEntropyBase_one_sub_approx`: logarithmic and entropy bounds.
- `InformationTheory.measureEntropyBits`, `InformationTheory.measureCondEntropyBits`: base-2
  Shannon entropy and conditional entropy of discrete random variables on probability spaces.
- `InformationTheory.pinsker_l2_sq_le_pmfKLDivBase2`: base-2 Pinsker $L^2$ bound for finite PMFs.
- `PMF.condLaw`, `InformationTheory.mutualInfoRVBase2_eq_expect_pmfKLDivBase2`: conditional
  probability mass function and expected base-2 KL divergence representation of mutual
  information.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory PaperLib.InformationTheory
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### 1. Exact bridge between `Real.qaryEntropyBase` and `realBinaryEntropyBits` -/

private lemma real_qaryEntropy_eq (q : ℕ) (t : ℝ) :
    Real.qaryEntropy q t = t * Real.log (q - 1 : ℤ) + Real.binEntropy t := by
  let F : ℝ → ℝ :=
    fun u ↦ Real.qaryEntropy q u - (u * Real.log (q - 1 : ℤ) + Real.binEntropy u)
  suffices hF : F t = 0 by
    have hdef : F t = Real.qaryEntropy q t - (t * Real.log (q - 1 : ℤ) + Real.binEntropy t) :=
      rfl
    linarith
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact Real.qaryEntropy_continuous.sub
      ((continuous_id.mul continuous_const).add Real.binEntropy_continuous)
  have hF_diff : ∀ u : ℝ, u ≠ 0 → u ≠ 1 → DifferentiableAt ℝ F u := fun u hu0 hu1 ↦
    (Real.differentiableAt_qaryEntropy hu0 hu1).sub
      ((differentiableAt_id.mul_const _).add (Real.differentiableAt_binEntropy hu0 hu1))
  have hF_deriv : ∀ u : ℝ, u ≠ 0 → u ≠ 1 → deriv F u = 0 := by
    intro u hu0 hu1
    have hd1 := Real.hasDerivAt_qaryEntropy (q := q) hu0 hu1
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * Real.log (q - 1 : ℤ))
        (1 * Real.log (q - 1 : ℤ)) u :=
      (hasDerivAt_id' u).mul_const _
    have hd3 := Real.hasDerivAt_binEntropy hu0 hu1
    have hd : HasDerivAt F 0 u := by
      convert hd1.fun_sub (hd2.fun_add hd3) using 1
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      ring
    exact hd.deriv
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by simp [F]
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope F ht_neg hF_cont.continuousOn
      (fun u hu ↦ (hF_diff u hu.2.ne (by linarith [hu.2])).differentiableWithinAt)
    have hc0 := hF_deriv c hc.2.ne (by linarith [hc.2])
    rw [hc0, eq_comm, div_eq_zero_iff] at hderiv
    rcases hderiv with hsub | hne <;> linarith [ht_neg]
  · exact hF0
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope F ht_pos hF_cont.continuousOn
        (fun u hu ↦ (hF_diff u hu.1.ne' (by linarith [hu.2, ht_lt1])).differentiableWithinAt)
      have hc0 := hF_deriv c hc.1.ne' (by linarith [hc.2, ht_lt1])
      rw [hc0, eq_comm, div_eq_zero_iff] at hderiv
      rcases hderiv with hsub | hne <;> linarith [ht_pos]
    · exact hF1
    · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope F ht_gt1 hF_cont.continuousOn
        (fun u hu ↦ (hF_diff u (by linarith [hu.1]) hu.1.ne').differentiableWithinAt)
      have hc0 := hF_deriv c (by linarith [hc.1]) hc.1.ne'
      rw [hc0, eq_comm, div_eq_zero_iff] at hderiv
      rcases hderiv with hsub | hne <;> linarith [ht_gt1]

/-- Exact base-2 decomposition of the `q`-ary entropy function:
`Real.qaryEntropyBase q t = (t * log₂ (q - 1) + realBinaryEntropyBits t) / log₂ q` for `2 ≤ q`. -/
theorem qaryEntropyBase_eq_realBinaryEntropyBits {q : ℕ} (_hq : 2 ≤ q) (t : ℝ) :
    Real.qaryEntropyBase q t =
      (t * Real.logb 2 ((q : ℝ) - 1) + realBinaryEntropyBits t) / Real.logb 2 q := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hq_cast : ((q - 1 : ℤ) : ℝ) = (q : ℝ) - 1 := by push_cast; ring
  rw [Real.qaryEntropyBase_def, real_qaryEntropy_eq, hq_cast, realBinaryEntropyBits_def,
    realBinaryEntropy_eq_binEntropy, Real.logb, Real.logb]
  field_simp

/-- At `q = 2`, `Real.qaryEntropyBase 2 t` coincides with `realBinaryEntropyBits t`. -/
theorem qaryEntropyBase_two_eq_realBinaryEntropyBits (t : ℝ) :
    Real.qaryEntropyBase 2 t = realBinaryEntropyBits t := by
  rw [Real.qaryEntropyBase_def, Real.qaryEntropy_two, realBinaryEntropyBits_def,
    realBinaryEntropy_eq_binEntropy]
  simp only [Nat.cast_ofNat]

/-! ### 2. Logarithmic and entropy approximations -/

/-- Two-sided quadratic logarithm bound on `[0, 1 / 2]`:
`-t * (1 + t) ≤ log (1 - t) ≤ -t`. -/
theorem log_one_sub_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    -t * (1 + t) ≤ Real.log (1 - t) ∧ Real.log (1 - t) ≤ -t := by
  have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
  have h_upper : Real.log (1 - t) ≤ -t := by
    linarith [Real.log_le_sub_one_of_pos h1mt_pos]
  let g : ℝ → ℝ := fun u ↦ Real.log (1 - u) + u * (1 + u)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    refine ContinuousOn.add ?_ (by fun_prop)
    refine ContinuousOn.log (by fun_prop) fun u hu ↦ by linarith [hu.2]
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 (1 / 2))) := by
    intro u hu
    rw [interior_Icc] at hu
    have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - u)) u := hsub.log h1mu
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * (1 + x)) (1 + 2 * u) u := by
      convert (hasDerivAt_id' u).fun_mul ((hasDerivAt_id' u).const_add (1 : ℝ)) using 1
      ring
    exact (hd1.fun_add hd2).differentiableAt.differentiableWithinAt
  have hg_deriv_nn : ∀ u ∈ interior (Set.Icc 0 (1 / 2)), 0 ≤ deriv g u := by
    intro u hu
    rw [interior_Icc] at hu
    have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - u)) u :=
      hsub.log h1mu_pos.ne'
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * (1 + x)) (1 + 2 * u) u := by
      convert (hasDerivAt_id' u).fun_mul ((hasDerivAt_id' u).const_add (1 : ℝ)) using 1
      ring
    rw [(hd1.fun_add hd2).deriv]
    have heq : -1 / (1 - u) + (1 + 2 * u) = u * (1 - 2 * u) / (1 - u) := by
      have := h1mu_pos.ne'
      field_simp
      ring
    rw [heq]
    have h1m2u : 0 ≤ 1 - 2 * u := by linarith [hu.2]
    exact div_nonneg (mul_nonneg hu.1.le h1m2u) h1mu_pos.le
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hg_cont hg_diff hg_deriv_nn
  have hg0 : g 0 ≤ g t := hg_mono ⟨le_rfl, by norm_num⟩ ht ht.1
  have h_lower : -t * (1 + t) ≤ Real.log (1 - t) := by
    dsimp only [g] at hg0
    simp only [sub_zero, Real.log_one, zero_mul, add_zero] at hg0
    linarith
  exact ⟨h_lower, h_upper⟩

private lemma neg_one_sub_mul_log_one_sub_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    0 ≤ -(1 - σ) * Real.log (1 - σ) ∧ -(1 - σ) * Real.log (1 - σ) ≤ σ := by
  have h1m_pos : 0 < 1 - σ := sub_pos.mpr hσ1
  have h_log_neg : Real.log (1 - σ) < 0 := Real.log_neg h1m_pos (by linarith)
  have h_nn : 0 ≤ -(1 - σ) * Real.log (1 - σ) := by nlinarith
  let h : ℝ → ℝ := fun u ↦ u + (1 - u) * Real.log (1 - u)
  have hh_cont : ContinuousOn h (Set.Icc 0 σ) := by
    refine ContinuousOn.add continuousOn_id ?_
    refine ContinuousOn.mul (by fun_prop) ?_
    refine ContinuousOn.log (by fun_prop) fun u hu ↦ by linarith [hu.2, hσ1]
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc 0 σ)) := by
    intro u hu
    rw [interior_Icc] at hu
    have h1mu : 1 - u ≠ 0 := by linarith [hu.2, hσ1]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - u)) u := hsub.log h1mu
    have hprod : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        (-1 * Real.log (1 - u) + (1 - u) * (-1 / (1 - u))) u := hsub.fun_mul hlog
    exact ((hasDerivAt_id' u).fun_add hprod).differentiableAt.differentiableWithinAt
  have hh_deriv_nn : ∀ u ∈ interior (Set.Icc 0 σ), 0 ≤ deriv h u := by
    intro u hu
    rw [interior_Icc] at hu
    have h1mu_pos : 0 < 1 - u := by linarith [hu.2, hσ1]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - u)) u :=
      hsub.log h1mu_pos.ne'
    have hprod : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        (-1 * Real.log (1 - u) + (1 - u) * (-1 / (1 - u))) u := hsub.fun_mul hlog
    rw [((hasDerivAt_id' u).fun_add hprod).deriv]
    have heq : 1 + (-1 * Real.log (1 - u) + (1 - u) * (-1 / (1 - u))) = -Real.log (1 - u) := by
      have := h1mu_pos.ne'
      field_simp
      ring
    rw [heq]
    exact neg_nonneg.mpr (Real.log_neg h1mu_pos (by linarith [hu.1])).le
  have hh_mono : MonotoneOn h (Set.Icc 0 σ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 σ) hh_cont hh_diff hh_deriv_nn
  have hh0 : h 0 ≤ h σ := hh_mono ⟨le_rfl, hσ0.le⟩ ⟨hσ0.le, le_rfl⟩ hσ0.le
  dsimp only [h] at hh0
  simp only [zero_add, sub_zero, Real.log_one, mul_zero] at hh0
  exact ⟨h_nn, by linarith⟩

/-- Standard binary entropy approximation in bits on `(0, 1)`:
`σ * log₂ (σ⁻¹) ≤ realBinaryEntropyBits σ ≤ σ * (log₂ (σ⁻¹) + 2 / ln 2)`. -/
theorem realBinaryEntropyBits_approx {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    σ * Real.logb 2 σ⁻¹ ≤ realBinaryEntropyBits σ ∧
      realBinaryEntropyBits σ ≤ σ * (Real.logb 2 σ⁻¹ + 2 / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h_nn, h_le⟩ := neg_one_sub_mul_log_one_sub_le hσ0 hσ1
  have h_eq : realBinaryEntropyBits σ =
      σ * Real.logb 2 σ⁻¹ + (-(1 - σ) * Real.log (1 - σ)) / Real.log 2 := by
    rw [realBinaryEntropyBits_def, realBinaryEntropy_eq_binEntropy,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [Real.logb, Real.log_inv σ]
    ring
  rw [h_eq]
  refine ⟨?_, ?_⟩
  · have hdiv_nn : 0 ≤ (-(1 - σ) * Real.log (1 - σ)) / Real.log 2 :=
      div_nonneg h_nn hlog2.le
    linarith
  · have h_le2 : -(1 - σ) * Real.log (1 - σ) ≤ 2 * σ := by linarith
    have hdiv_le : (-(1 - σ) * Real.log (1 - σ)) / Real.log 2 ≤ 2 * σ / Real.log 2 :=
      div_le_div_of_nonneg_right h_le2 hlog2.le
    linarith [show σ * (Real.logb 2 σ⁻¹ + 2 / Real.log 2) =
      σ * Real.logb 2 σ⁻¹ + 2 * σ / Real.log 2 by ring]

/-- Symmetric binary entropy approximation in bits at `1 - σ` on `(0, 1)`. -/
theorem realBinaryEntropyBits_one_sub_approx {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    σ * Real.logb 2 σ⁻¹ ≤ realBinaryEntropyBits (1 - σ) ∧
      realBinaryEntropyBits (1 - σ) ≤ σ * (Real.logb 2 σ⁻¹ + 2 / Real.log 2) := by
  rw [realBinaryEntropyBits_one_sub]
  exact realBinaryEntropyBits_approx hσ0 hσ1

/-- Two-sided approximation for `Real.qaryEntropyBase q (1 - σ)` when `2 ≤ q` and `σ ∈ (0, 1)`. -/
theorem qaryEntropyBase_one_sub_approx {q : ℕ} (hq : 2 ≤ q) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ((1 - σ) * Real.logb 2 ((q : ℝ) - 1) + σ * Real.logb 2 σ⁻¹) / Real.logb 2 q ≤
        Real.qaryEntropyBase q (1 - σ) ∧
      Real.qaryEntropyBase q (1 - σ) ≤
        ((1 - σ) * Real.logb 2 ((q : ℝ) - 1) + σ * (Real.logb 2 σ⁻¹ + 2 / Real.log 2)) /
          Real.logb 2 q := by
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hq)
  have hlogb_pos : 0 < Real.logb 2 (q : ℝ) := Real.logb_pos (by norm_num) hq_gt_one
  obtain ⟨h_lo, h_hi⟩ := realBinaryEntropyBits_one_sub_approx hσ0 hσ1
  rw [qaryEntropyBase_eq_realBinaryEntropyBits hq (1 - σ)]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hlogb_pos.le,
    div_le_div_of_nonneg_right (by linarith) hlogb_pos.le⟩

/-! ### 3. Base-2 Shannon and conditional entropy for measure-space random variables -/

/-- Base-2 Shannon entropy of a finite-valued random variable `U : Ω → X` under measure `P`. -/
def measureEntropyBits {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

/-- Definitional unfolding of `measureEntropyBits`. -/
theorem measureEntropyBits_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] :
    (measureEntropyBits (Ω := Ω) (X := X)) =
      fun U P ↦ shannonEntropyRVReal U P / Real.log 2 := by
  rfl

/-- Applied unfolding of `measureEntropyBits`. -/
@[simp]
theorem measureEntropyBits_apply {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) :
    measureEntropyBits U P = shannonEntropyRVReal U P / Real.log 2 := by
  rfl

/-- Base-2 conditional Shannon entropy `H(U | V)` of finite-valued random variables under `P`. -/
def measureCondEntropyBits {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

/-- Definitional unfolding of `measureCondEntropyBits`. -/
theorem measureCondEntropyBits_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] :
    (measureCondEntropyBits (Ω := Ω) (X := X) (Y := Y)) =
      fun U V P ↦ condEntropyRVReal U V P / Real.log 2 := by
  rfl

/-- Applied unfolding of `measureCondEntropyBits`. -/
@[simp]
theorem measureCondEntropyBits_apply {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    measureCondEntropyBits U V P = condEntropyRVReal U V P / Real.log 2 := by
  rfl

/-- Nonnegativity of `measureEntropyBits` on probability spaces. -/
theorem measureEntropyBits_nonneg {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] (U : Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ measureEntropyBits U P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [measureEntropyBits_apply, shannonEntropyRVReal_def]
  exact div_nonneg (shannonEntropyReal_nonneg _) hlog2.le

/-- Cardinality upper bound `measureEntropyBits U P ≤ log₂ |X|`. -/
theorem measureEntropyBits_le_logb_card {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {U : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    measureEntropyBits U P ≤ Real.logb 2 (Fintype.card X) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have _ : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  rw [measureEntropyBits_apply, shannonEntropyRVReal_def, Real.logb]
  exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card _) hlog2.le

/-- Nonnegativity of `measureCondEntropyBits` on probability spaces. -/
theorem measureCondEntropyBits_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ measureCondEntropyBits U V P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [measureCondEntropyBits_apply]
  exact div_nonneg (condEntropyRVReal_nonneg U V P) hlog2.le

/-- Conditioning cannot increase base-2 Shannon entropy: `H(U | V) ≤ H(U)`. -/
theorem measureCondEntropyBits_le {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    measureCondEntropyBits U V P ≤ measureEntropyBits U P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [measureCondEntropyBits_apply, measureEntropyBits_apply]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV) hlog2.le

/-- Chain rule for two variables in base 2: `H(U, V) = H(V) + H(U | V)`. -/
theorem measureEntropyBits_prod_eq_right {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    measureEntropyBits (fun ω ↦ (U ω, V ω)) P =
      measureEntropyBits V P + measureCondEntropyBits U V P := by
  simp only [measureEntropyBits_apply, measureCondEntropyBits_apply]
  rw [shannonEntropyRVReal_prod_eq_right hU hV, add_div]

/-- Chain rule for two variables in base 2: `H(U, V) = H(U) + H(V | U)`. -/
theorem measureEntropyBits_prod_eq_left {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    measureEntropyBits (fun ω ↦ (U ω, V ω)) P =
      measureEntropyBits U P + measureCondEntropyBits V U P := by
  simp only [measureEntropyBits_apply, measureCondEntropyBits_apply]
  rw [shannonEntropyRVReal_prod_eq_left hU hV, add_div]

/-- Additivity of base-2 Shannon entropy for independent random variables. -/
theorem measureEntropyBits_prod_of_indep {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hind : ProbabilityTheory.IndepFun U V P) :
    measureEntropyBits (fun ω ↦ (U ω, V ω)) P =
      measureEntropyBits U P + measureEntropyBits V P := by
  simp only [measureEntropyBits_apply]
  rw [(shannonEntropyRVReal_prod_eq_add_iff hU hV).mpr hind, add_div]

/-- Chain rule for base-2 Shannon entropy of a finite tuple of random variables. -/
theorem measureEntropyBits_chain_rule {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) :
    measureEntropyBits (fun ω (k : Fin n) ↦ U k ω) P = ∑ k : Fin n,
      measureCondEntropyBits (U k) (fun ω (j : Fin k.val) ↦ U ⟨j.val,
        j.isLt.trans k.isLt⟩ ω) P := by
  simp only [measureEntropyBits_apply, measureCondEntropyBits_apply]
  rw [shannonEntropyRVReal_pi_fin hU, Finset.sum_div]

/-- Conditional chain rule for a pair conditioned on `W` in base 2:
`H₂(U, V | W) = H₂(V | W) + H₂(U | V, W)`. -/
theorem measureCondEntropyBits_prod_left {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    measureCondEntropyBits (fun ω ↦ (U ω, V ω)) W P =
      measureCondEntropyBits V W P + measureCondEntropyBits U (fun ω ↦ (V ω, W ω)) P := by
  simp only [measureCondEntropyBits_apply]
  rw [condEntropyRVReal_prod_left hU hV hW, add_div]

/-- Adding a side observation cannot increase base-2 conditional entropy:
`H₂(U | V, W) ≤ H₂(U | W)`. -/
theorem measureCondEntropyBits_prod_right_le {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [Fintype Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    measureCondEntropyBits U (fun ω ↦ (V ω, W ω)) P ≤ measureCondEntropyBits U W P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [measureCondEntropyBits_apply, measureCondEntropyBits_apply]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_prod_right_le hU hV hW) hlog2.le

/-- Chain rule for base-2 conditional Shannon entropy of a finite tuple of random variables
conditioned on `W`: `H₂(U₁, ..., Uₙ | W) = ∑ k, H₂(U_k | U_{<k}, W)`. -/
theorem measureCondEntropyBits_chain_rule {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin n, Ω → α k} {W : Ω → Y}
    (hU : ∀ k, AEMeasurable (U k) P) (hW : AEMeasurable W P) :
    measureCondEntropyBits (fun ω (k : Fin n) ↦ U k ω) W P = ∑ k : Fin n,
      measureCondEntropyBits (U k)
        (fun ω ↦ (fun j : Fin k.val ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω, W ω)) P := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hconst : (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ default := by
      ext ω k
      exact absurd k.isLt (Nat.not_lt_zero _)
    rw [hconst, measureCondEntropyBits_apply, condEntropyRVReal_const_left default hW, zero_div]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hUeval : AEMeasurable (fun ω (k : Fin (m + 1)) ↦ U k ω) P := AEMeasurable.of_eval hU
    have hUpair : (e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω) =
        fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω) := by
      funext ω
      ext1 <;> [rfl; (funext j; rfl)]
    have heqv :
        measureCondEntropyBits (fun ω (k : Fin (m + 1)) ↦ U k ω) W P =
          measureCondEntropyBits
            (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) W P := by
      rw [measureCondEntropyBits_apply, measureCondEntropyBits_apply,
        ← condEntropyRVReal_comp_equiv_left e hUeval hW, hUpair]
    rw [heqv, measureCondEntropyBits_prod_left (hU (Fin.last m))
      (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hW,
      ih (fun j ↦ hU j.castSucc), Fin.sum_univ_castSucc]
    rfl

/-- Subadditivity of base-2 conditional Shannon entropy over coordinates of a finite tuple:
`H₂(U₁, ..., Uₙ | W) ≤ ∑ k, H₂(U_k | W)`. -/
theorem measureCondEntropyBits_pi_le_sum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin n, Ω → α k} {W : Ω → Y}
    (hU : ∀ k, AEMeasurable (U k) P) (hW : AEMeasurable W P) :
    measureCondEntropyBits (fun ω (k : Fin n) ↦ U k ω) W P ≤
      ∑ k : Fin n, measureCondEntropyBits (U k) W P := by
  rw [measureCondEntropyBits_chain_rule hU hW]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact measureCondEntropyBits_prod_right_le (hU k)
    (AEMeasurable.of_eval fun j : Fin k.val ↦ hU ⟨j.val, j.isLt.trans k.isLt⟩) hW

/-- Base-2 mutual information equals marginal entropy minus conditional entropy:
`I(U; V) = H(V) - H(V | U)`. -/
theorem mutualInfoRVBase2_eq_sub_measureCondEntropyBits {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBase2 U V P = measureEntropyBits V P - measureCondEntropyBits V U P := by
  rw [mutualInfoRVBase2_comm hU hV, mutualInfoRVBase2_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hU, sub_div,
    measureEntropyBits_apply, measureCondEntropyBits_apply]

/-! ### 4. Base-2 Pinsker's $L^2$ inequality for finite PMFs -/

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc
    ∑ i ∈ s, (f i) ^ 2 = ∑ i ∈ s, f i * f i := by
      refine Finset.sum_congr rfl fun i _ ↦ sq (f i)
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
    _ = (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, sq]

private lemma sum_sq_sub_le_two_mul_tvDistFinite_sq {α : Type*} [Fintype α] (p q : PMF α) :
    ∑ a : α, ((p a).toReal - (q a).toReal) ^ 2 ≤
      2 * (UnifiedDiv.tvDistFinite
        (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal)) ^ 2 := by
  classical
  let d : α → ℝ := fun a ↦ (p a).toReal - (q a).toReal
  let sPos : Finset α := Finset.univ.filter fun a ↦ 0 ≤ d a
  let sNeg : Finset α := Finset.univ.filter fun a ↦ d a < 0
  have hsum_zero : ∑ a : α, d a = 0 := by
    simp only [d, Finset.sum_sub_distrib, p.sum_toReal_eq_one, q.sum_toReal_eq_one, sub_self]
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_filter] at ha hb
    linarith
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext a
    simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_or_gt 0 (d a)
  have hsplit_d : ∑ a ∈ sPos, d a + ∑ a ∈ sNeg, d a = 0 := by
    rw [← Finset.sum_union hdisj, hunion]
    exact hsum_zero
  let Ppos : ℝ := ∑ a ∈ sPos, d a
  let Pneg : ℝ := ∑ a ∈ sNeg, (-d a)
  have hPeq : Ppos = Pneg := by
    dsimp only [Ppos, Pneg]
    rw [Finset.sum_neg_distrib]
    linarith
  have h_tv :
      UnifiedDiv.tvDistFinite (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) = Ppos := by
    rw [UnifiedDiv.tvDistFinite_def, ← hunion, Finset.sum_union hdisj]
    have h1 : ∑ a ∈ sPos, |(p a).toReal - (q a).toReal| = Ppos := by
      refine Finset.sum_congr rfl fun a ha ↦ abs_of_nonneg (Finset.mem_filter.mp ha).2
    have h2 : ∑ a ∈ sNeg, |(p a).toReal - (q a).toReal| = Pneg := by
      refine Finset.sum_congr rfl fun a ha ↦ abs_of_neg (Finset.mem_filter.mp ha).2
    rw [h1, h2, ← hPeq]
    ring
  have hsq_pos : ∑ a ∈ sPos, (d a) ^ 2 ≤ Ppos ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg sPos fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hsq_neg : ∑ a ∈ sNeg, (d a) ^ 2 ≤ Pneg ^ 2 := by
    have hrewrite : ∑ a ∈ sNeg, (d a) ^ 2 = ∑ a ∈ sNeg, (-d a) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hrewrite]
    exact sum_sq_le_sq_sum_of_nonneg sNeg fun a ha ↦ neg_nonneg.mpr (Finset.mem_filter.mp ha).2.le
  rw [← hunion, Finset.sum_union hdisj, h_tv]
  change ∑ a ∈ sPos, (d a) ^ 2 + ∑ a ∈ sNeg, (d a) ^ 2 ≤ 2 * Ppos ^ 2
  rw [← hPeq] at hsq_neg
  linarith

/-- **Pinsker's $L^2$ inequality in base 2**: for finite probability mass functions `p` and `q`
with `p.support ⊆ q.support`, `∑ a, (p(a) - q(a)) ^ 2 ≤ pmfKLDivBase2 p q / (2 * ln 2)`. -/
theorem pinsker_l2_sq_le_pmfKLDivBase2 {α : Type*} [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    ∑ a : α, ((p a).toReal - (q a).toReal) ^ 2 ≤ pmfKLDivBase2 p q / (2 * Real.log 2) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hac : p.toMeasure ≪ q.toMeasure := by
    intro s hs
    rw [PMF.toMeasure_apply_eq_zero_iff _ .of_discrete] at hs ⊢
    exact hs.mono_left hsub
  have hfin : klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
    klDiv_ne_top hac Integrable.of_finite
  have hpinsker := UnifiedDiv.pinsker_tv_le_toReal_kl hfin
  rw [UnifiedDiv.tvDistMeasure_pmf_eq_tvDistFinite] at hpinsker
  have hkl_eq :
      (klDiv p.toMeasure q.toMeasure).toReal = Real.log 2 * pmfKLDivBase2 p q := by
    rw [pmfKLDivBase2_eq_toReal_klDiv_div hsub]
    have hne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst : Real.log 2 ≤ 1 / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.log_two_lt_d9]
  have hkl_nn : 0 ≤ pmfKLDivBase2 p q := pmfKLDivBase2_nonneg hsub
  calc
    ∑ a : α, ((p a).toReal - (q a).toReal) ^ 2
      ≤ 2 * (UnifiedDiv.tvDistFinite
          (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal)) ^ 2 :=
        sum_sq_sub_le_two_mul_tvDistFinite_sq p q
    _ ≤ (klDiv p.toMeasure q.toMeasure).toReal := hpinsker
    _ = Real.log 2 * pmfKLDivBase2 p q := hkl_eq
    _ ≤ (1 / (2 * Real.log 2)) * pmfKLDivBase2 p q :=
        mul_le_mul_of_nonneg_right hconst hkl_nn
    _ = pmfKLDivBase2 p q / (2 * Real.log 2) := by ring

end InformationTheory

/-! ### 5. Conditional distribution of a joint PMF and expected KL decomposition -/

namespace PMF

/-- Conditional distribution of `Y` given `X = x` for a joint probability mass function
`ρ : PMF (α × β)`, defaulting to a point mass when the first marginal at `x` is zero. -/
def condLaw {α β : Type*} [Fintype β] (ρ : PMF (α × β)) (x : α) : PMF β :=
  if hx : ρ.map Prod.fst x ≠ 0 then
    PMF.ofFintype (fun y ↦ ρ (x, y) * (ρ.map Prod.fst x)⁻¹) (by
      rw [← Finset.sum_mul, ← PMF.map_fst_apply_fintype,
        ENNReal.mul_inv_cancel hx ((ρ.map Prod.fst).apply_ne_top x)])
  else PMF.pure ρ.support_nonempty.some.2

/-- Definitional unfolding of `PMF.condLaw`. -/
theorem condLaw_def {α β : Type*} [Fintype β] (ρ : PMF (α × β)) (x : α) :
    ρ.condLaw x =
      if hx : ρ.map Prod.fst x ≠ 0 then
        PMF.ofFintype (fun y ↦ ρ (x, y) * (ρ.map Prod.fst x)⁻¹) (by
          rw [← Finset.sum_mul, ← PMF.map_fst_apply_fintype,
            ENNReal.mul_inv_cancel hx ((ρ.map Prod.fst).apply_ne_top x)])
      else PMF.pure ρ.support_nonempty.some.2 := by
  rfl

/-- Pointwise evaluation of `PMF.condLaw` on fibers of nonzero marginal mass. -/
theorem condLaw_apply_of_ne_zero {α β : Type*} [Fintype β] (ρ : PMF (α × β))
    {x : α} (hx : ρ.map Prod.fst x ≠ 0) (y : β) :
    ρ.condLaw x y = ρ (x, y) * (ρ.map Prod.fst x)⁻¹ := by
  rw [condLaw_def, dite_eq_left hx, PMF.ofFintype_apply]

end PMF

namespace InformationTheory

private lemma pmf_apply_le_map_fst {α β : Type*} [Finite β] (ρ : PMF (α × β))
    (x : α) (y : β) : ρ (x, y) ≤ ρ.map Prod.fst x := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [PMF.map_fst_apply_fintype]
  exact Finset.single_le_sum (f := fun y' ↦ ρ (x, y')) (fun _ _ ↦ by positivity)
    (Finset.mem_univ y)

private lemma pmf_apply_le_map_snd {α β : Type*} [Finite α] (ρ : PMF (α × β))
    (x : α) (y : β) : ρ (x, y) ≤ ρ.map Prod.snd y := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.map_snd_apply_fintype]
  exact Finset.single_le_sum (f := fun x' ↦ ρ (x', y)) (fun _ _ ↦ by positivity)
    (Finset.mem_univ x)

/-- Mutual information in base 2 equals the expected base-2 KL divergence from the conditional
distribution `ρ.condLaw x` to the second marginal `ρ.map Prod.snd`. -/
theorem mutualInfoRVBase2_eq_expect_pmfKLDivBase2 {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (ρ : PMF (α × β)) :
    mutualInfoRVBase2 Prod.fst Prod.snd ρ.toMeasure =
      ∑ x : α, (ρ.map Prod.fst x).toReal * pmfKLDivBase2 (ρ.condLaw x) (ρ.map Prod.snd) := by
  let px := ρ.map Prod.fst
  let py := ρ.map Prod.snd
  have h_id : (fun z : α × β ↦ (z.1, z.2)) = id := rfl
  have h_lhs :
      mutualInfoRVBase2 Prod.fst Prod.snd ρ.toMeasure =
        (∑ x : α, ∑ y : β,
          if ρ (x, y) = 0 then 0 else
            (ρ (x, y)).toReal * Real.logb 2 ((ρ (x, y)).toReal /
              ((px x).toReal * (py y).toReal))) := by
    rw [mutualInfoRVBase2_def, mutualInfoRV_def, h_id, Measure.map_id,
      toReal_mutualInfo_eq, shannonEntropyReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def, Measure.fst, PMF.toMeasure_map Prod.fst ρ measurable_fst,
      Measure.snd, PMF.toMeasure_map Prod.snd ρ measurable_snd, Fintype.sum_prod_type]
    simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hpx_sum : ∑ x : α, Real.negMulLog (px x).toReal =
        ∑ x : α, ∑ y : β, -(ρ (x, y)).toReal * Real.log (px x).toReal := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hrow : (px x).toReal = ∑ y : β, (ρ (x, y)).toReal := by
        dsimp only [px]
        rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun y _ ↦ ρ.apply_ne_top (x, y)]
      rw [Real.negMulLog_def]
      dsimp only
      rw [neg_mul, hrow, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hpy_sum : ∑ y : β, Real.negMulLog (py y).toReal =
        ∑ x : α, ∑ y : β, -(ρ (x, y)).toReal * Real.log (py y).toReal := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcol : (py y).toReal = ∑ x : α, (ρ (x, y)).toReal := by
        dsimp only [py]
        rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x _ ↦ ρ.apply_ne_top (x, y)]
      rw [Real.negMulLog_def]
      dsimp only
      rw [neg_mul, hcol, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hpx_sum, hpy_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : ρ (x, y) = 0
    · simp [hxy]
    · have hxy_pos : 0 < (ρ (x, y)).toReal := ENNReal.toReal_pos hxy (ρ.apply_ne_top (x, y))
      have hpx_pos : 0 < (px x).toReal :=
        lt_of_lt_of_le hxy_pos
          (ENNReal.toReal_mono (px.apply_ne_top x) (pmf_apply_le_map_fst ρ x y))
      have hpy_pos : 0 < (py y).toReal :=
        lt_of_lt_of_le hxy_pos
          (ENNReal.toReal_mono (py.apply_ne_top y) (pmf_apply_le_map_snd ρ x y))
      rw [ite_eq_right hxy, Real.logb, Real.negMulLog_def,
        Real.log_div hxy_pos.ne' (mul_pos hpx_pos hpy_pos).ne',
        Real.log_mul hpx_pos.ne' hpy_pos.ne']
      ring
  rw [h_lhs]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : px x = 0
  · have hxy0 : ∀ y : β, ρ (x, y) = 0 := fun y ↦
      le_antisymm ((pmf_apply_le_map_fst ρ x y).trans_eq hx) (by positivity)
    simp [px, hx, hxy0]
  · rw [pmfKLDivBase2_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [PMF.condLaw_apply_of_ne_zero ρ hx y, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hpx_pos : 0 < (px x).toReal := ENNReal.toReal_pos hx (px.apply_ne_top x)
    by_cases hxy : ρ (x, y) = 0
    · simp [hxy]
    · rw [ite_eq_right hxy]
      have h1 : (px x).toReal * ((ρ (x, y)).toReal * (px x).toReal⁻¹) = (ρ (x, y)).toReal := by
        have := hpx_pos.ne'
        field_simp
      have h2 : (ρ (x, y)).toReal * (px x).toReal⁻¹ / (py y).toReal =
          (ρ (x, y)).toReal / ((px x).toReal * (py y).toReal) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm (px x).toReal⁻¹]
      rw [← mul_assoc, h1, h2]

end InformationTheory

end
