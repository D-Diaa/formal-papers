module

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Sub-Weibull Tails, Gamma Moment Growth, and Moment-Condition Bernstein Concentration

Unconditional and conditional sub-Weibull tail bounds, sharp Gamma and factorial moment
inequalities, product closure, and the moment-condition Bernstein inequality of van der Vaart
and Wellner via `PaperLib.Probability.Concentration.SubGamma`.

## Main declarations

* `HasSubWeibullTail`, `hasSubWeibullTail_iff`, `hasSubWeibullTail_iff_measureReal`,
  `hasSubWeibullTail_exp_one_iff`, `hasSubWeibullTail_iff_strict`, `.exp_one_of_prefactor`.
* `HasCondSubWeibullTail`, `hasCondSubWeibullTail_iff`, `hasCondSubWeibullTail_bot_iff`,
  `hasCondSubWeibullTail_iff_condExp_indicator_le`, `_lt`, `_exp_one_iff_condExp_indicator_lt`.
* `gamma_le_one_of_mem_Icc`, `gamma_le_gamma_of_one_le`, `gamma_div_add_one_le_factorial`,
  `div_mul_gamma_div_le_factorial`, `HasSubWeibullTail.lintegral_abs_rpow_le`,
  `integral_abs_rpow_le`, `integral_abs_pow_le_factorial`, `condExp_abs_rpow_le`.
* `HasSubWeibullTail.mul`, `mul_exp_one`, `HasCondSubWeibullTail.mul`, `mul_exp_one`.
* `HasBernsteinMomentBound`, `hasBernsteinMomentBound_iff`, `_iff_integrable_integral`,
  `.hasTwoSidedSubGammaMGF`, `iIndepFun.measureReal_abs_sum_ge_le_of_hasBernsteinMomentBound`,
  `HasSubWeibullTail.hasBernsteinMomentBound`, `.hasBernsteinMomentBound_sub_mean`.
* `hasSubWeibullTail_id_weibullMeasure`, `not_hasBernsteinMomentBound_weibullMeasure_half`,
  `exists_nontrivial_hasSubWeibullTail_witness`, `exists_nontrivial_not_hasSubWeibullTail_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Sub-Weibull and conditional sub-Weibull tail predicates -/

section Predicates

variable {Ω : Type*}

/-- Sub-Weibull tail: `μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (c * exp (-(t / K) ^ r))` for `t ≥ 0`
(`c, K, r > 0`). Evaluating at `t = 0` forces `IsFiniteMeasure μ`; `c = exp 1` yields
`exp (1 - (t / K) ^ r)`. -/
def HasSubWeibullTail {mΩ : MeasurableSpace Ω} (X : Ω → ℝ) (μ : Measure Ω) (c K r : ℝ) : Prop :=
  0 < c ∧ 0 < K ∧ 0 < r ∧
    ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (c * Real.exp (-(t / K) ^ r))

/-- Characterization of `HasSubWeibullTail`. -/
@[simp, grind =]
theorem hasSubWeibullTail_iff {mΩ : MeasurableSpace Ω} (X : Ω → ℝ) (μ : Measure Ω) (c K r : ℝ) :
    HasSubWeibullTail X μ c K r ↔ 0 < c ∧ 0 < K ∧ 0 < r ∧
      ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (c * Real.exp (-(t / K) ^ r)) := by rfl

/-- Conditional sub-Weibull tail given `mG`: for `t ≥ 0` and `mG`-measurable `s`,
`μ ({ω | t ≤ |X ω|} ∩ s) ≤ ENNReal.ofReal (c * exp (-(t / K) ^ r)) * μ s`. -/
def HasCondSubWeibullTail (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (X : Ω → ℝ)
    (μ : Measure Ω) (c K r : ℝ) : Prop :=
  0 < c ∧ 0 < K ∧ 0 < r ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : Set Ω, MeasurableSet[mG] s →
    μ ({ω | t ≤ |X ω|} ∩ s) ≤ ENNReal.ofReal (c * Real.exp (-(t / K) ^ r)) * μ s

/-- Characterization of `HasCondSubWeibullTail`. -/
@[simp, grind =]
theorem hasCondSubWeibullTail_iff (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (X : Ω → ℝ)
    (μ : Measure Ω) (c K r : ℝ) :
    HasCondSubWeibullTail mG X μ c K r ↔ 0 < c ∧ 0 < K ∧ 0 < r ∧
      ∀ t : ℝ, 0 ≤ t → ∀ s : Set Ω, MeasurableSet[mG] s →
        μ ({ω | t ≤ |X ω|} ∩ s) ≤ ENNReal.ofReal (c * Real.exp (-(t / K) ^ r)) * μ s := by rfl

private lemma exp_sub_eq_exp_one_mul (K r t : ℝ) :
    Real.exp (1 - (t / K) ^ r) = Real.exp 1 * Real.exp (-(t / K) ^ r) := by
  rw [← Real.exp_add, sub_eq_add_neg]

private lemma exp_one_absorb_aux {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}
    {s : Set Ω} {a : ℝ≥0∞} {c K r r' t : ℝ} (hc : 0 < c) (hK : 0 < K) (hr : 0 < r)
    (hr'0 : 0 < r') (hr' : r' ≤ r) (ht : 0 ≤ t) (hs : μ ({ω | t ≤ |X ω|} ∩ s) ≤ a)
    (htail : μ ({ω | t ≤ |X ω|} ∩ s) ≤ ENNReal.ofReal (c * Real.exp (-(t / K) ^ r)) * a) :
    μ ({ω | t ≤ |X ω|} ∩ s) ≤ ENNReal.ofReal
      (Real.exp (1 - (t / (K * (1 + max 0 (Real.log c - 1)) ^ (1 / r))) ^ r')) * a := by
  set A := max 0 (Real.log c - 1); have hA0 : 0 ≤ A := le_max_left _ _
  have h1A : 0 < 1 + A := by linarith
  set K' := K * (1 + A) ^ (1 / r); have hK' : 0 < K' := by positivity
  by_cases hle : t ≤ K'
  · have h1 : (1 : ℝ) ≤ Real.exp (1 - (t / K') ^ r') := Real.one_le_exp <| sub_nonneg.mpr <|
      Real.rpow_le_one (div_nonneg ht hK'.le) ((div_le_one hK').mpr hle) hr'0.le
    exact (hs.trans_eq (one_mul a).symm).trans
      (mul_le_mul_left (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1) a)
  push Not at hle; set u := t / K'; have hu1 : 1 < u := (one_lt_div hK').mpr hle
  have htk : (t / K) ^ r = (1 + A) * u ^ r := by
    rw [show t / K = (K' / K) * u by dsimp [u]; field_simp,
      Real.mul_rpow (div_nonneg hK'.le hK.le) (by linarith),
      show K' / K = (1 + A) ^ (1 / r) by dsimp [K']; field_simp,
      ← Real.rpow_mul h1A.le, one_div_mul_cancel hr.ne', Real.rpow_one]
  refine htail.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) a)
  rw [← Real.exp_log hc, ← Real.exp_add]
  have h1 := Real.rpow_le_rpow_of_exponent_le hu1.le hr'
  have h2 := le_mul_of_one_le_right hA0 (Real.one_le_rpow hu1.le hr.le)
  have h3 : Real.log c - 1 ≤ A := le_max_right _ _
  exact Real.exp_le_exp.mpr (by rw [htk]; nlinarith)

private lemma measureReal_le_of_strict_inter {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {s : Set Ω} {C K r t : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hstrict : ∀ u : ℝ, 0 ≤ u → u < t →
      μ.real ({ω | u < |X ω|} ∩ s) ≤ C * Real.exp (-(u / K) ^ r)) :
    μ.real ({ω | t ≤ |X ω|} ∩ s) ≤ C * Real.exp (-(t / K) ^ r) :=
  ge_of_tendsto ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      ((continuousAt_id.div_const K).rpow_const
        (Or.inl (div_pos ht hK).ne')).neg)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t)))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht) fun u hu ↦
      (measureReal_mono (inter_subset_inter_left s
        (ofPred_subset_ofPred.mpr fun _ hω ↦ hu.2.trans_le hω))).trans (hstrict u hu.1.le hu.2))

private lemma mono_tail_bound {c c' K K' r t : ℝ} (hc : 0 < c) (hK : 0 < K) (hr : 0 < r)
    (hcc' : c ≤ c') (hKK' : K ≤ K') (ht : 0 ≤ t) :
    ENNReal.ofReal (c * Real.exp (-(t / K) ^ r)) ≤ ENNReal.ofReal (c' * Real.exp (-(t / K') ^ r)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul hcc' (Real.exp_le_exp.mpr (neg_le_neg
    (Real.rpow_le_rpow (div_nonneg ht (hK.trans_le hKK').le)
      (div_le_div_of_nonneg_left ht hK hKK') hr.le))) (Real.exp_nonneg _) (hc.trans_le hcc').le)

variable {mG mG₁ mG₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {c c' K K' r : ℝ}

/-- Evaluating a sub-Weibull tail at `t = 0` bounds `μ Set.univ ≤ ENNReal.ofReal c`. -/
theorem HasSubWeibullTail.measure_univ_le (h : HasSubWeibullTail X μ c K r) :
    μ Set.univ ≤ ENNReal.ofReal c := by
  simpa [show {ω : Ω | (0 : ℝ) ≤ |X ω|} = Set.univ by ext; simp, Real.zero_rpow h.2.2.1.ne']
    using h.2.2.2 0 le_rfl

/-- Any measure supporting a sub-Weibull tail is automatically finite. -/
theorem HasSubWeibullTail.isFiniteMeasure (h : HasSubWeibullTail X μ c K r) :
    IsFiniteMeasure μ := ⟨h.measure_univ_le.trans_lt ENNReal.ofReal_lt_top⟩

/-- Real-valued tail bound for a sub-Weibull variable. -/
theorem HasSubWeibullTail.measureReal_ge_le (h : HasSubWeibullTail X μ c K r)
    {t : ℝ} (ht : 0 ≤ t) : μ.real {ω | t ≤ |X ω|} ≤ c * Real.exp (-(t / K) ^ r) :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.1.le (Real.exp_nonneg _)) (h.2.2.2 t ht)

/-- On a finite measure space, `HasSubWeibullTail` is equivalent to the real-valued tail bound. -/
theorem hasSubWeibullTail_iff_measureReal [IsFiniteMeasure μ] :
    HasSubWeibullTail X μ c K r ↔ 0 < c ∧ 0 < K ∧ 0 < r ∧
      ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ c * Real.exp (-(t / K) ^ r) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ht ↦ h.measureReal_ge_le ht⟩,
    fun ⟨hc, hK, hr, htail⟩ ↦ ⟨hc, hK, hr, fun t ht ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (htail t ht)⟩⟩

/-- Specialization of `HasSubWeibullTail` at `c = Real.exp 1` (`exp (1 - (t / K) ^ r)` form). -/
theorem hasSubWeibullTail_exp_one_iff :
    HasSubWeibullTail X μ (Real.exp 1) K r ↔ 0 < K ∧ 0 < r ∧
      ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (Real.exp (1 - (t / K) ^ r)) := by
  simp only [hasSubWeibullTail_iff, Real.exp_pos, true_and, exp_sub_eq_exp_one_mul]

/-- When `μ Set.univ ≤ ENNReal.ofReal c` (e.g. a probability measure with `1 ≤ c`),
`HasSubWeibullTail` is equivalent to the strict-inequality tail bound `t < |X ω|`. -/
theorem hasSubWeibullTail_iff_strict (hμ : μ Set.univ ≤ ENNReal.ofReal c) :
    HasSubWeibullTail X μ c K r ↔ 0 < c ∧ 0 < K ∧ 0 < r ∧
      ∀ t : ℝ, 0 ≤ t → μ {ω | t < |X ω|} ≤ ENNReal.ofReal (c * Real.exp (-(t / K) ^ r)) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun t ht ↦
      (measure_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans (h.2.2.2 t ht)⟩,
    fun ⟨hc, hK, hr, htail⟩ ↦ ⟨hc, hK, hr, fun t ht ↦ ?_⟩⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [Real.zero_rpow hr.ne'] using (measure_mono (subset_univ _)).trans hμ
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
  refine ENNReal.ofReal_le_ofReal (by
    simpa only [inter_univ] using measureReal_le_of_strict_inter (s := Set.univ) hK ht_pos
      fun u hu _ ↦ by
        rw [inter_univ]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (htail u hu))

/-- Almost-everywhere congruence for `HasSubWeibullTail`. -/
theorem HasSubWeibullTail.congr (h : HasSubWeibullTail X μ c K r) (hXY : X =ᵐ[μ] Y) :
    HasSubWeibullTail Y μ c K r := ⟨h.1, h.2.1, h.2.2.1, fun t ht ↦
  (measure_congr (hXY.symm.mono fun _ hω ↦ by simp only [mem_ofPred_eq, hω])).trans_le
    (h.2.2.2 t ht)⟩

/-- Monotonicity of `HasSubWeibullTail` in the prefactor `c` and scale `K`. -/
theorem HasSubWeibullTail.mono (h : HasSubWeibullTail X μ c K r) (hc : c ≤ c') (hK : K ≤ K') :
    HasSubWeibullTail X μ c' K' r := ⟨h.1.trans_le hc, h.2.1.trans_le hK, h.2.2.1, fun t ht ↦
  (h.2.2.2 t ht).trans (mono_tail_bound h.1 h.2.1 h.2.2.1 hc hK ht)⟩

/-- Nonzero scalar multiplication scales the sub-Weibull parameter `K` by `|a|`. -/
theorem HasSubWeibullTail.const_mul (h : HasSubWeibullTail X μ c K r) {a : ℝ} (ha : a ≠ 0) :
    HasSubWeibullTail (fun ω ↦ a * X ω) μ c (|a| * K) r :=
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  ⟨h.1, mul_pos ha_pos h.2.1, h.2.2.1, fun t ht ↦ by
    rw [show {ω | t ≤ |a * X ω|} = {ω | t / |a| ≤ |X ω|} by
      ext ω; simp only [mem_ofPred_eq, abs_mul, div_le_iff₀' ha_pos],
      show t / (|a| * K) = (t / |a|) / K by ring]
    exact h.2.2.2 (t / |a|) (div_nonneg ht ha_pos.le)⟩

/-- Any a.e.-bounded variable `|X| ≤ M` (`M > 0`) on a sub-probability space has a sub-Weibull
tail with prefactor `exp 1`, scale `M`, and every exponent `r > 0`. -/
theorem HasSubWeibullTail.of_ae_abs_le (hμ : μ Set.univ ≤ 1) {M : ℝ} (hM : 0 < M)
    (hr : 0 < r) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ M) : HasSubWeibullTail X μ (Real.exp 1) M r :=
  hasSubWeibullTail_exp_one_iff.mpr ⟨hM, hr, fun t ht ↦ by
    by_cases hle : t ≤ M
    · exact ((measure_mono (subset_univ _)).trans hμ).trans
        (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.one_le_exp <| sub_nonneg.mpr <|
          Real.rpow_le_one (div_nonneg ht hM.le) ((div_le_one hM).mpr hle) hr.le))
    · push Not at hle; rw [measure_mono_null (ofPred_subset_ofPred.mpr fun _ hω ↦ hle.trans_le hω)
        (by rw [ae_iff] at hb; simpa only [not_le] using hb)]; exact bot_le⟩

/-- Prefactor absorption on a sub-probability space: converts `c > 0` to `exp 1` for `0 < r' ≤ r`,
with `K' = K * (1 + max 0 (log c - 1)) ^ (1 / r)`. -/
theorem HasSubWeibullTail.exp_one_of_prefactor (h : HasSubWeibullTail X μ c K r)
    (hμ : μ Set.univ ≤ 1) {r' : ℝ} (hr'0 : 0 < r') (hr' : r' ≤ r) :
    HasSubWeibullTail X μ (Real.exp 1) (K * (1 + max 0 (Real.log c - 1)) ^ (1 / r)) r' :=
  hasSubWeibullTail_exp_one_iff.mpr ⟨mul_pos h.2.1 (Real.rpow_pos_of_pos
      (by linarith [le_max_left (0 : ℝ) (Real.log c - 1)]) _), hr'0, fun t ht ↦ by
    simpa only [inter_univ, mul_one] using exp_one_absorb_aux (s := Set.univ) (a := 1) h.1 h.2.1
      h.2.2.1 hr'0 hr' ht (by rw [inter_univ]; exact (measure_mono (subset_univ _)).trans hμ)
      (by simpa only [inter_univ, mul_one] using h.2.2.2 t ht)⟩

/-- On a sub-probability space, a conditional sub-Weibull tail implies `HasSubWeibullTail`. -/
theorem HasCondSubWeibullTail.hasSubWeibullTail (h : HasCondSubWeibullTail mG X μ c K r)
    (hμ : μ Set.univ ≤ 1) : HasSubWeibullTail X μ c K r := ⟨h.1, h.2.1, h.2.2.1, fun t ht ↦
  (inter_univ _ ▸ h.2.2.2 t ht Set.univ .univ).trans (mul_le_of_le_one_right' hμ)⟩

/-- Conditioning on `⊥` on a probability space is equivalent to `HasSubWeibullTail`. -/
theorem hasCondSubWeibullTail_bot_iff [IsProbabilityMeasure μ] :
    HasCondSubWeibullTail ⊥ X μ c K r ↔ HasSubWeibullTail X μ c K r :=
  ⟨fun h ↦ h.hasSubWeibullTail measure_univ.le, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun t ht s hs ↦
    (MeasurableSpace.measurableSet_bot_iff.mp hs).elim (fun h0 ↦ by simp [h0]) fun h1 ↦ by
      simpa only [h1, inter_univ, measure_univ, mul_one] using h.2.2.2 t ht⟩⟩

/-- Tower monotonicity: a conditional tail given `mG₂` implies the same given `mG₁ ≤ mG₂`. -/
theorem HasCondSubWeibullTail.anti_sigmaAlgebra (h : HasCondSubWeibullTail mG₂ X μ c K r)
    (hle : mG₁ ≤ mG₂) : HasCondSubWeibullTail mG₁ X μ c K r :=
  ⟨h.1, h.2.1, h.2.2.1, fun t ht s hs ↦ h.2.2.2 t ht s (hle s hs)⟩

/-- Almost-everywhere congruence for `HasCondSubWeibullTail`. -/
theorem HasCondSubWeibullTail.congr (h : HasCondSubWeibullTail mG X μ c K r) (hXY : X =ᵐ[μ] Y) :
    HasCondSubWeibullTail mG Y μ c K r := ⟨h.1, h.2.1, h.2.2.1, fun t ht s hs ↦
  (measure_congr (hXY.symm.mono fun _ hω ↦
    by simp only [mem_inter_iff, mem_ofPred_eq, hω])).trans_le (h.2.2.2 t ht s hs)⟩

/-- Monotonicity of `HasCondSubWeibullTail` in the prefactor `c` and scale `K`. -/
theorem HasCondSubWeibullTail.mono (h : HasCondSubWeibullTail mG X μ c K r)
    (hc : c ≤ c') (hK : K ≤ K') : HasCondSubWeibullTail mG X μ c' K' r :=
  ⟨h.1.trans_le hc, h.2.1.trans_le hK, h.2.2.1, fun t ht s hs ↦
    (h.2.2.2 t ht s hs).trans (mul_le_mul_left (mono_tail_bound h.1 h.2.1 h.2.2.1 hc hK ht) (μ s))⟩

/-- Conditional prefactor absorption to `exp (1 - (t / K') ^ r')` for `0 < r' ≤ r`. -/
theorem HasCondSubWeibullTail.exp_one_of_prefactor (h : HasCondSubWeibullTail mG X μ c K r)
    {r' : ℝ} (hr'0 : 0 < r') (hr' : r' ≤ r) : HasCondSubWeibullTail mG X μ (Real.exp 1)
      (K * (1 + max 0 (Real.log c - 1)) ^ (1 / r)) r' :=
  ⟨Real.exp_pos 1, mul_pos h.2.1 (Real.rpow_pos_of_pos
      (by linarith [le_max_left (0 : ℝ) (Real.log c - 1)]) _), hr'0, fun t ht s hs ↦ by
    rw [← exp_sub_eq_exp_one_mul]
    exact exp_one_absorb_aux h.1 h.2.1 h.2.2.1 hr'0 hr' ht (measure_mono inter_subset_right)
      (h.2.2.2 t ht s hs)⟩

private lemma condExp_le_const_iff_forall_setIntegral_le [IsFiniteMeasure μ]
    (hm : mG ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f μ) (B : ℝ) :
    μ[f | mG] ≤ᵐ[μ] (fun _ ↦ B) ↔
      ∀ s : Set Ω, MeasurableSet[mG] s → (∫ ω in s, f ω ∂μ) ≤ B * μ.real s := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  refine ⟨fun h s hs ↦ by
      rw [← setIntegral_condExp hm hf hs]
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_ae (s := s) (μ := μ)
        integrable_condExp.integrableOn (integrable_const B).integrableOn h,
    fun h ↦ ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim hm stronglyMeasurable_condExp)
      ((integrable_const B).trim hm stronglyMeasurable_const) fun s hs _ ↦ by
        rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
          ← setIntegral_trim hm stronglyMeasurable_const hs,
          setIntegral_condExp hm hf hs, setIntegral_const, smul_eq_mul, mul_comm]; exact h s hs)⟩

private lemma condExp_indicator_le_const_iff [IsFiniteMeasure μ]
    (hm : mG ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) (B : ℝ) :
    μ[A.indicator (fun _ ↦ (1 : ℝ)) | mG] ≤ᵐ[μ] (fun _ ↦ B) ↔
      ∀ s : Set Ω, MeasurableSet[mG] s → μ.real (A ∩ s) ≤ B * μ.real s := by
  rw [condExp_le_const_iff_forall_setIntegral_le hm ((integrable_const (1 : ℝ)).indicator hA)]
  exact forall₂_congr fun _ _ ↦ by
    rw [show A.indicator (fun _ ↦ (1 : ℝ)) = A.indicator 1 from rfl,
      integral_indicator_one hA, measureReal_def, Measure.restrict_apply hA, ← measureReal_def]

/-- Characterization of `HasCondSubWeibullTail` via `μ[{t ≤ |X|}.indicator 1 | mG]`. -/
theorem hasCondSubWeibullTail_iff_condExp_indicator_le [IsFiniteMeasure μ]
    (hm : mG ≤ mΩ) (hX : Measurable X) :
    HasCondSubWeibullTail mG X μ c K r ↔ 0 < c ∧ 0 < K ∧ 0 < r ∧
      ∀ t : ℝ, 0 ≤ t → μ[({ω | t ≤ |X ω|}).indicator (fun _ ↦ (1 : ℝ)) | mG] ≤ᵐ[μ]
        fun _ ↦ c * Real.exp (-(t / K) ^ r) := by
  have hA (t : ℝ) : MeasurableSet {ω | t ≤ |X ω|} :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp hX)
  simp_rw [hasCondSubWeibullTail_iff, condExp_indicator_le_const_iff hm (hA _)]
  refine ⟨fun ⟨hc, hK, hr, htail⟩ ↦ ⟨hc, hK, hr, fun t ht s hs ↦ by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.exp_nonneg _)),
        measureReal_def] using ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s)) (htail t ht s hs)⟩,
    fun ⟨hc, hK, hr, htail⟩ ↦ ⟨hc, hK, hr, fun t ht s hs ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_toReal (measure_ne_top μ s),
        ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.exp_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (htail t ht s hs)⟩⟩

/-- When `1 ≤ c`, `HasCondSubWeibullTail` is equivalent to the strict-threshold bound
`P(|X| > t | mG) ≤ᵐ[μ] c * exp (-(t / K) ^ r)`. -/
theorem hasCondSubWeibullTail_iff_condExp_indicator_lt [IsFiniteMeasure μ]
    (hm : mG ≤ mΩ) (hX : Measurable X) (hc1 : 1 ≤ c) :
    HasCondSubWeibullTail mG X μ c K r ↔ 0 < c ∧ 0 < K ∧ 0 < r ∧
      ∀ t : ℝ, 0 ≤ t → μ[({ω | t < |X ω|}).indicator (fun _ ↦ (1 : ℝ)) | mG] ≤ᵐ[μ]
        fun _ ↦ c * Real.exp (-(t / K) ^ r) := by
  have hAlt (t : ℝ) : MeasurableSet {ω | t < |X ω|} :=
    measurableSet_Ioi.preimage (continuous_abs.measurable.comp hX)
  have hAle (t : ℝ) : MeasurableSet {ω | t ≤ |X ω|} :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp hX)
  rw [hasCondSubWeibullTail_iff_condExp_indicator_le hm hX]
  simp_rw [condExp_indicator_le_const_iff hm (hAle _), condExp_indicator_le_const_iff hm (hAlt _)]
  refine ⟨fun ⟨hc, hK, hr, htail⟩ ↦ ⟨hc, hK, hr, fun t ht s hs ↦
      (measureReal_mono (inter_subset_inter_left s
        (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le))).trans (htail t ht s hs)⟩,
    fun ⟨hc, hK, hr, htail⟩ ↦ ⟨hc, hK, hr, fun t ht s hs ↦ ?_⟩⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_div, Real.zero_rpow hr.ne', neg_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono inter_subset_right).trans (le_mul_of_one_le_left measureReal_nonneg hc1)
  exact (measureReal_le_of_strict_inter (C := c * μ.real s) (s := s) hK ht_pos fun u hu _ ↦
    (htail u hu s hs).trans_eq (by ring)).trans_eq (by ring)

/-- Specialization of `hasCondSubWeibullTail_iff_condExp_indicator_lt` at `c = Real.exp 1`. -/
theorem hasCondSubWeibullTail_exp_one_iff_condExp_indicator_lt [IsFiniteMeasure μ]
    (hm : mG ≤ mΩ) (hX : Measurable X) :
    HasCondSubWeibullTail mG X μ (Real.exp 1) K r ↔ 0 < K ∧ 0 < r ∧
      ∀ t : ℝ, 0 ≤ t → μ[({ω | t < |X ω|}).indicator (fun _ ↦ (1 : ℝ)) | mG] ≤ᵐ[μ]
        fun _ ↦ Real.exp (1 - (t / K) ^ r) := by
  rw [hasCondSubWeibullTail_iff_condExp_indicator_lt hm hX (Real.one_le_exp zero_le_one)]
  simp only [Real.exp_pos, true_and, exp_sub_eq_exp_one_mul]

end Predicates

/-! ### 2. Gamma function bounds and layer-cake moment inequalities -/

section GammaAndMoments

/-- On `[1, 2]`, convexity of `Real.Gamma` and `Γ(1) = Γ(2) = 1` yield `Γ(x) ≤ 1`. -/
theorem gamma_le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) : Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1) (by ring)
  rw [show (2 - x) • (1 : ℝ) + (x - 1) • (2 : ℝ) = x by simp only [smul_eq_mul]; ring,
    Real.Gamma_one, Real.Gamma_two] at hconv
  simp only [smul_eq_mul, mul_one] at hconv; linarith

/-- Whenever `1 ≤ x ≤ y` and `2 ≤ y`, `Γ(x) ≤ Γ(y)` (bridging the dip of `Γ` on `(1, 2)`). -/
theorem gamma_le_gamma_of_one_le {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) (hy2 : 2 ≤ y) :
    Real.Gamma x ≤ Real.Gamma y :=
  (le_total x 2).elim (fun hx2 ↦ (gamma_le_one_of_mem_Icc ⟨hx1, hx2⟩).trans
    (Real.Gamma_two ▸ Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp) hy2 hy2))
    fun hx2 ↦ Real.Gamma_strictMonoOn_Ici.monotoneOn hx2 hy2 hxy

/-- Sharp Gamma-to-factorial bound: for all `m : ℕ` and `r ≥ 1`, `Γ(m / r + 1) ≤ m!`. -/
theorem gamma_div_add_one_le_factorial {r : ℝ} (hr : 1 ≤ r) :
    ∀ m : ℕ, Real.Gamma ((m : ℝ) / r + 1) ≤ (m ! : ℝ)
  | 0 => by simp
  | k + 1 => by
      have hm1 : (1 : ℝ) ≤ (k + 1 : ℕ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
      have hnn := div_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) (zero_le_one.trans hr)
      have hle := div_le_self (Nat.cast_nonneg (α := ℝ) (k + 1)) hr
      rw [← Real.Gamma_nat_eq_factorial (k + 1)]
      exact gamma_le_gamma_of_one_le (by linarith) (by linarith) (by linarith)

/-- Exact identity `(m / r) * Γ(m / r) = Γ(m / r + 1)` and sharp factorial bound `≤ m!`. -/
theorem div_mul_gamma_div_le_factorial {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) / r) * Real.Gamma ((m : ℝ) / r) = Real.Gamma ((m : ℝ) / r + 1) ∧
      ((m : ℝ) / r) * Real.Gamma ((m : ℝ) / r) ≤ (m ! : ℝ) :=
  have hid := (Real.Gamma_add_one
    (div_pos (Nat.cast_pos.mpr hm) (zero_lt_one.trans_le hr)).ne').symm
  ⟨hid, hid ▸ gamma_div_add_one_le_factorial hr m⟩

private lemma exp_one_mul_le_mul_m {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp 1 * K ^ m * (m ! : ℝ) ≤ Real.exp 1 * (m : ℝ) * K ^ m * (m ! : ℝ) :=
  (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hm)).trans_eq (by ring)

private lemma lintegral_exp_neg_div_rpow_mul {K r p : ℝ} (hK : 0 < K) (hr : 0 < r) (hp : 0 < p) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(t / K) ^ r)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (K ^ p * Real.Gamma (p / r + 1)) := by
  set b := (K ^ r)⁻¹; have hb : 0 < b := inv_pos.mpr (Real.rpow_pos_of_pos hK r)
  have hlin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t / K) ^ r)) *
      ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-b * t ^ r)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith)
      hr hb) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _))]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.div_rpow (mem_Ioi.mp ht).le hK.le,
        mul_comm]; congr 3; dsimp [b]; ring
  rw [hlin, ← ENNReal.ofReal_mul hp.le, integral_rpow_mul_exp_neg_mul_rpow hr (by linarith) hb]
  congr 1; rw [show b ^ (-(p - 1 + 1) / r) = K ^ p by
    rw [Real.inv_rpow (Real.rpow_nonneg hK.le r), ← Real.rpow_neg (Real.rpow_nonneg hK.le r),
      ← Real.rpow_mul hK.le]; congr 1; field_simp; ring,
    show p - 1 + 1 = p by ring, Real.Gamma_add_one (div_pos hp hr).ne']; ring

variable {Ω : Type*} {mG mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c K r : ℝ}

/-- Extended real-power moment bound from a sub-Weibull tail via the layer-cake formula. -/
theorem HasSubWeibullTail.lintegral_abs_rpow_le (h : HasSubWeibullTail X μ c K r)
    (hX : AEMeasurable X μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ ≤ ENNReal.ofReal (c * K ^ p * Real.Gamma (p / r + 1)) := by
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ fun _ ↦ abs_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hX.norm) hp]
  refine (mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi
    (ae_of_all _ fun t ht ↦ mul_le_mul_left (h.2.2.2 t (mem_Ioi.mp ht).le) _)) _).trans_eq ?_
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by
      rw [ENNReal.ofReal_mul h.1.le, mul_assoc]), lintegral_const_mul'' _ (by fun_prop),
    mul_left_comm, lintegral_exp_neg_div_rpow_mul h.2.1 h.2.2.1 hp,
    ← ENNReal.ofReal_mul h.1.le, mul_assoc]

/-- Every positive real power `|X| ^ p` of an a.e.-measurable sub-Weibull variable is integrable. -/
theorem HasSubWeibullTail.integrable_abs_rpow (h : HasSubWeibullTail X μ c K r)
    (hX : AEMeasurable X μ) {p : ℝ} (hp : 0 < p) : Integrable (fun ω ↦ |X ω| ^ p) μ :=
  ⟨((continuous_abs.measurable.comp_aemeasurable hX).pow_const p).aestronglyMeasurable, by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p)] using
      (h.lintegral_abs_rpow_le hX hp).trans_lt ENNReal.ofReal_lt_top⟩

/-- Bochner real-power moment bound `∫ |X|^p ∂μ ≤ c * K^p * Γ(p / r + 1)` for `p > 0`. -/
theorem HasSubWeibullTail.integral_abs_rpow_le (h : HasSubWeibullTail X μ c K r)
    (hX : AEMeasurable X μ) {p : ℝ} (hp : 0 < p) :
    ∫ ω, |X ω| ^ p ∂μ ≤ c * K ^ p * Real.Gamma (p / r + 1) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (h.integrable_abs_rpow hX hp).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg h.1.le
    (Real.rpow_nonneg h.2.1.le p)) (Real.Gamma_pos_of_pos (by positivity [h.2.2.1])).le)
    (h.lintegral_abs_rpow_le hX hp)

/-- Every natural absolute power `|X| ^ m` of an a.e.-measurable sub-Weibull variable is
integrable. -/
theorem HasSubWeibullTail.integrable_abs_pow (h : HasSubWeibullTail X μ c K r)
    (hX : AEMeasurable X μ) : ∀ m : ℕ, Integrable (fun ω ↦ |X ω| ^ m) μ
  | 0 => have := h.isFiniteMeasure; by simpa only [pow_zero] using integrable_const (1 : ℝ)
  | k + 1 => by simpa only [Real.rpow_natCast] using
      h.integrable_abs_rpow hX (Nat.cast_pos.mpr (Nat.succ_pos k))

/-- Every a.e.-measurable sub-Weibull variable is integrable. -/
theorem HasSubWeibullTail.integrable (h : HasSubWeibullTail X μ c K r) (hX : AEMeasurable X μ) :
    Integrable X μ := (h.integrable_abs_pow hX 1).mono' hX.aestronglyMeasurable
  (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])

/-- Natural-power moment bound `∫ |X|^m ∂μ ≤ c * K^m * Γ(m / r + 1)` for all `m : ℕ`. -/
theorem HasSubWeibullTail.integral_abs_pow_le (h : HasSubWeibullTail X μ c K r)
    (hX : AEMeasurable X μ) : ∀ m : ℕ, ∫ ω, |X ω| ^ m ∂μ ≤ c * K ^ m * Real.Gamma ((m : ℝ) / r + 1)
  | 0 => by
      have := h.isFiniteMeasure
      simpa [smul_eq_mul, measureReal_def] using
        ENNReal.toReal_le_of_le_ofReal h.1.le h.measure_univ_le
  | k + 1 => by simpa only [Real.rpow_natCast] using
      h.integral_abs_rpow_le hX (Nat.cast_pos.mpr (Nat.succ_pos k))

/-- Sharp factorial moment bound: for `r ≥ 1` and every `m : ℕ`, `∫ |X|^m ∂μ ≤ c * K^m * m!`. -/
theorem HasSubWeibullTail.integral_abs_pow_le_factorial (h : HasSubWeibullTail X μ c K r)
    (hX : AEMeasurable X μ) (hr : 1 ≤ r) (m : ℕ) :
    ∫ ω, |X ω| ^ m ∂μ ≤ c * K ^ m * (m ! : ℝ) :=
  (h.integral_abs_pow_le hX m).trans (mul_le_mul_of_nonneg_left
    (gamma_div_add_one_le_factorial hr m) (mul_nonneg h.1.le (pow_nonneg h.2.1.le m)))

/-- Weakened factorial moment bound with extra factor `m` at `c = Real.exp 1` (`r ≥ 1`, `m ≥ 1`). -/
theorem HasSubWeibullTail.integral_abs_pow_le_exp_one_mul_factorial
    (h : HasSubWeibullTail X μ (Real.exp 1) K r) (hX : AEMeasurable X μ)
    (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, |X ω| ^ m ∂μ ≤ Real.exp 1 * (m : ℝ) * K ^ m * (m ! : ℝ) :=
  (h.integral_abs_pow_le_factorial hX hr m).trans (exp_one_mul_le_mul_m h.2.1.le hm)

/-- Extended set-integral moment bound on every `mG`-measurable set `s` (`mG ≤ mΩ`). -/
theorem HasCondSubWeibullTail.setLIntegral_abs_rpow_le (h : HasCondSubWeibullTail mG X μ c K r)
    (hm : mG ≤ mΩ) (hX : AEMeasurable X μ) {p : ℝ} (hp : 0 < p) {s : Set Ω}
    (hs : MeasurableSet[mG] s) : ∫⁻ ω in s, ENNReal.ofReal (|X ω| ^ p) ∂μ ≤
      ENNReal.ofReal (c * K ^ p * Real.Gamma (p / r + 1)) * μ s := by
  have hG := Real.Gamma_pos_of_pos (add_pos (div_pos hp h.2.2.1) zero_lt_one)
  by_cases htop : μ s = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (mul_pos (mul_pos h.1 (Real.rpow_pos_of_pos h.2.1 p)) hG)).ne']; exact le_top
  by_cases hzero : μ s = 0
  · rw [setLIntegral_measure_zero s _ hzero]; exact bot_le
  have hres : HasSubWeibullTail X (μ.restrict s) (c * μ.real s) K r :=
    ⟨mul_pos h.1 (ENNReal.toReal_pos hzero htop), h.2.1, h.2.2.1, fun t ht ↦ by
      rw [Measure.restrict_apply' (hm s hs)]
      refine (h.2.2.2 t ht s hs).trans_eq ?_
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (mul_nonneg h.1.le
        (Real.exp_nonneg _)), ← measureReal_def]; congr 1; ring⟩
  refine (hres.lintegral_abs_rpow_le hX.restrict hp).trans_eq ?_
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h.1.le
    (Real.rpow_nonneg h.2.1.le p)) hG.le), ← measureReal_def]; congr 1; ring

/-- On a finite measure space, `HasCondSubWeibullTail` guarantees integrability of `|X| ^ p`. -/
theorem HasCondSubWeibullTail.integrable_abs_rpow [IsFiniteMeasure μ]
    (h : HasCondSubWeibullTail mG X μ c K r) (hm : mG ≤ mΩ) (hX : AEMeasurable X μ)
    {p : ℝ} (hp : 0 < p) : Integrable (fun ω ↦ |X ω| ^ p) μ :=
  ⟨((continuous_abs.measurable.comp_aemeasurable hX).pow_const p).aestronglyMeasurable, by
    have hle := Measure.restrict_univ (μ := μ) ▸ h.setLIntegral_abs_rpow_le hm hX hp .univ
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p)] using
      hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))⟩

/-- On a finite measure space, `HasCondSubWeibullTail` guarantees integrability of `|X| ^ m`. -/
theorem HasCondSubWeibullTail.integrable_abs_pow [IsFiniteMeasure μ]
    (h : HasCondSubWeibullTail mG X μ c K r) (hm : mG ≤ mΩ) (hX : AEMeasurable X μ) :
    ∀ m : ℕ, Integrable (fun ω ↦ |X ω| ^ m) μ
  | 0 => by simpa only [pow_zero] using integrable_const (1 : ℝ)
  | k + 1 => by simpa only [Real.rpow_natCast] using
      h.integrable_abs_rpow hm hX (Nat.cast_pos.mpr (Nat.succ_pos k))

/-- Conditional real-power Gamma moment bound for `p > 0`. -/
theorem HasCondSubWeibullTail.condExp_abs_rpow_le [IsFiniteMeasure μ]
    (h : HasCondSubWeibullTail mG X μ c K r) (hm : mG ≤ mΩ) (hX : AEMeasurable X μ)
    {p : ℝ} (hp : 0 < p) :
    μ[(fun ω ↦ |X ω| ^ p) | mG] ≤ᵐ[μ] fun _ ↦ c * K ^ p * Real.Gamma (p / r + 1) := by
  have hint := h.integrable_abs_rpow hm hX hp
  rw [condExp_le_const_iff_forall_setIntegral_le hm hint]; intro s hs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hint.aestronglyMeasurable.restrict]
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s))
    (h.setLIntegral_abs_rpow_le hm hX hp hs)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg h.1.le
    (Real.rpow_nonneg h.2.1.le p)) (Real.Gamma_pos_of_pos (by positivity [h.2.2.1])).le),
    ← measureReal_def] at hto

/-- Conditional natural-power Gamma moment bound for all `m : ℕ`. -/
theorem HasCondSubWeibullTail.condExp_abs_pow_le [IsFiniteMeasure μ]
    (h : HasCondSubWeibullTail mG X μ c K r) (hm : mG ≤ mΩ) (hX : AEMeasurable X μ) :
    ∀ m : ℕ, μ[(fun ω ↦ |X ω| ^ m) | mG] ≤ᵐ[μ] fun _ ↦ c * K ^ m * Real.Gamma ((m : ℝ) / r + 1)
  | 0 => by
      simp only [pow_zero, Nat.cast_zero, zero_div, zero_add, Real.Gamma_one, mul_one]
      rw [condExp_le_const_iff_forall_setIntegral_le hm (integrable_const (1 : ℝ))]; intro s hs
      have h0 := h.2.2.2 0 le_rfl s hs
      rw [show {ω : Ω | (0 : ℝ) ≤ |X ω|} ∩ s = s by ext; simp, zero_div,
        Real.zero_rpow h.2.2.1.ne', neg_zero, Real.exp_zero, mul_one] at h0
      simpa [setIntegral_const, smul_eq_mul, measureReal_def, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal h.1.le] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s)) h0
  | k + 1 => by simpa only [Real.rpow_natCast] using
      h.condExp_abs_rpow_le hm hX (Nat.cast_pos.mpr (Nat.succ_pos k))

/-- Sharp conditional factorial moment bound (`r ≥ 1`, `m : ℕ`): `c * K ^ m * m!`. -/
theorem HasCondSubWeibullTail.condExp_abs_pow_le_factorial [IsFiniteMeasure μ]
    (h : HasCondSubWeibullTail mG X μ c K r) (hm : mG ≤ mΩ) (hX : AEMeasurable X μ)
    (hr : 1 ≤ r) (m : ℕ) :
    μ[(fun ω ↦ |X ω| ^ m) | mG] ≤ᵐ[μ] fun _ ↦ c * K ^ m * (m ! : ℝ) :=
  (h.condExp_abs_pow_le hm hX m).mono fun _ hω ↦ hω.trans (mul_le_mul_of_nonneg_left
    (gamma_div_add_one_le_factorial hr m) (mul_nonneg h.1.le (pow_nonneg h.2.1.le m)))

/-- Weakened conditional factorial moment bound at `c = Real.exp 1` (`r ≥ 1`, `m ≥ 1`). -/
theorem HasCondSubWeibullTail.condExp_abs_pow_le_exp_one_mul_factorial [IsFiniteMeasure μ]
    (h : HasCondSubWeibullTail mG X μ (Real.exp 1) K r) (hm : mG ≤ mΩ) (hX : AEMeasurable X μ)
    (hr : 1 ≤ r) {m : ℕ} (hm1 : 1 ≤ m) :
    μ[(fun ω ↦ |X ω| ^ m) | mG] ≤ᵐ[μ] fun _ ↦ Real.exp 1 * (m : ℝ) * K ^ m * (m ! : ℝ) :=
  (h.condExp_abs_pow_le_factorial hm hX hr m).mono fun _ hω ↦
    hω.trans (exp_one_mul_le_mul_m h.2.1.le hm1)

end GammaAndMoments

/-! ### 3. Product closure for sub-Weibull tails -/

section Closure

variable {Ω : Type*} {mG mΩ : MeasurableSpace Ω} {μ : Measure Ω}
variable {X Y : Ω → ℝ} {c₁ c₂ K₁ K₂ r₁ r₂ : ℝ}

private lemma mul_tail_union_aux {s : Set Ω} {a : ℝ≥0∞} {t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht : 0 ≤ t)
    (hX : ∀ u, 0 ≤ u → μ ({ω | u ≤ |X ω|} ∩ s) ≤
      ENNReal.ofReal (c₁ * Real.exp (-(u / K₁) ^ r₁)) * a)
    (hY : ∀ u, 0 ≤ u → μ ({ω | u ≤ |Y ω|} ∩ s) ≤
      ENNReal.ofReal (c₂ * Real.exp (-(u / K₂) ^ r₂)) * a) :
    μ ({ω | t ≤ |X ω * Y ω|} ∩ s) ≤
      ENNReal.ofReal ((c₁ + c₂) * Real.exp (-(t / (K₁ * K₂)) ^ (r₁ * r₂ / (r₁ + r₂)))) * a := by
  set r := r₁ * r₂ / (r₁ + r₂); have hr : 0 < r := div_pos (mul_pos hr₁ hr₂) (add_pos hr₁ hr₂)
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 := hX 0 le_rfl
    rw [zero_div, Real.zero_rpow hr₁.ne', neg_zero, Real.exp_zero, mul_one] at h0
    rw [zero_div, Real.zero_rpow hr.ne', neg_zero, Real.exp_zero, mul_one, show {ω : Ω | (0 : ℝ) ≤
      |X ω * Y ω|} ∩ s = {ω : Ω | (0 : ℝ) ≤ |X ω|} ∩ s by
        ext; simp only [mem_inter_iff, mem_ofPred_eq, abs_nonneg]]
    exact h0.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  set u := t / (K₁ * K₂); set M := K₂ * u ^ (r / r₂)
  have hu : 0 < u := div_pos ht_pos (mul_pos hK₁ hK₂)
  have hM : 0 < M := mul_pos hK₂ (Real.rpow_pos_of_pos hu _)
  have hr1 : ((t / M) / K₁) ^ r₁ = u ^ r := by
    have hsum : r₁ + r₂ ≠ 0 := (add_pos hr₁ hr₂).ne'
    have hrat : (t / M) / K₁ = u ^ (r / r₁) := by
      rw [show (t / M) / K₁ = u / u ^ (r / r₂) by dsimp [M, u]; field_simp,
        show u / u ^ (r / r₂) = u ^ (1 - r / r₂) by rw [Real.rpow_sub hu, Real.rpow_one]]
      congr 1; dsimp [r]; field_simp; ring
    rw [hrat, ← Real.rpow_mul hu.le, div_mul_cancel₀ _ hr₁.ne']
  have hr2 : (M / K₂) ^ r₂ = u ^ r := by
    rw [show M / K₂ = u ^ (r / r₂) by dsimp [M]; field_simp, ← Real.rpow_mul hu.le,
      div_mul_cancel₀ _ hr₂.ne']
  have hsub : {ω | t ≤ |X ω * Y ω|} ∩ s ⊆ ({ω | t / M ≤ |X ω|} ∩ s) ∪ ({ω | M ≤ |Y ω|} ∩ s) := by
    rw [← union_inter_distrib_right]; refine inter_subset_inter_left s fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, mem_union, abs_mul] at hω ⊢
    exact (le_or_gt M |Y ω|).symm.imp (fun hlt ↦ (div_le_iff₀ hM).mpr
      (hω.trans (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)))) id
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add (hX _ (div_nonneg ht_pos.le hM.le)) (hY _ hM.le)).trans_eq (by
      rw [hr1, hr2, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]))

/-- Product closure (unconditional) with harmonic-type exponent `r₁ * r₂ / (r₁ + r₂)`. -/
theorem HasSubWeibullTail.mul (hX : HasSubWeibullTail X μ c₁ K₁ r₁)
    (hY : HasSubWeibullTail Y μ c₂ K₂ r₂) :
    HasSubWeibullTail (fun ω ↦ X ω * Y ω) μ (c₁ + c₂) (K₁ * K₂) (r₁ * r₂ / (r₁ + r₂)) :=
  ⟨add_pos hX.1 hY.1, mul_pos hX.2.1 hY.2.1,
    div_pos (mul_pos hX.2.2.1 hY.2.2.1) (add_pos hX.2.2.1 hY.2.2.1), fun _ ht ↦ by
      simpa only [inter_univ, mul_one] using mul_tail_union_aux (s := Set.univ) (a := 1)
        hX.1 hY.1 hX.2.1 hY.2.1 hX.2.2.1 hY.2.2.1 ht
        (fun u hu ↦ by simpa only [inter_univ, mul_one] using hX.2.2.2 u hu)
        (fun u hu ↦ by simpa only [inter_univ, mul_one] using hY.2.2.2 u hu)⟩

/-- Product closure (conditional) with harmonic-type exponent `r₁ * r₂ / (r₁ + r₂)`. -/
theorem HasCondSubWeibullTail.mul (hX : HasCondSubWeibullTail mG X μ c₁ K₁ r₁)
    (hY : HasCondSubWeibullTail mG Y μ c₂ K₂ r₂) :
    HasCondSubWeibullTail mG (fun ω ↦ X ω * Y ω) μ (c₁ + c₂) (K₁ * K₂) (r₁ * r₂ / (r₁ + r₂)) :=
  ⟨add_pos hX.1 hY.1, mul_pos hX.2.1 hY.2.1,
    div_pos (mul_pos hX.2.2.1 hY.2.2.1) (add_pos hX.2.2.1 hY.2.2.1), fun _ ht s hs ↦
      mul_tail_union_aux hX.1 hY.1 hX.2.1 hY.2.1 hX.2.2.1 hY.2.2.1 ht
        (fun u hu ↦ hX.2.2.2 u hu s hs) (fun u hu ↦ hY.2.2.2 u hu s hs)⟩

private lemma log_two_mul_exp_one_sub_one :
    max (0 : ℝ) (Real.log (Real.exp 1 + Real.exp 1) - 1) = Real.log 2 := by
  rw [show Real.exp 1 + Real.exp 1 = 2 * Real.exp 1 by ring,
    Real.log_mul two_ne_zero (Real.exp_ne_zero 1), Real.log_exp, add_sub_cancel_right,
    max_eq_right (Real.log_nonneg (by norm_num))]

/-- Absorbed `exp (1 - (t / K*) ^ r*)` product closure (unconditional, `μ Set.univ ≤ 1`). -/
theorem HasSubWeibullTail.mul_exp_one (hX : HasSubWeibullTail X μ (Real.exp 1) K₁ r₁)
    (hY : HasSubWeibullTail Y μ (Real.exp 1) K₂ r₂) (hμ : μ Set.univ ≤ 1)
    {r_star : ℝ} (hr0 : 0 < r_star) (hr_le : r_star ≤ r₁ * r₂ / (r₁ + r₂)) :
    HasSubWeibullTail (fun ω ↦ X ω * Y ω) μ (Real.exp 1)
      (K₁ * K₂ * (1 + Real.log 2) ^ (1 / (r₁ * r₂ / (r₁ + r₂)))) r_star := by
  simpa only [log_two_mul_exp_one_sub_one] using (hX.mul hY).exp_one_of_prefactor hμ hr0 hr_le

/-- Absorbed `exp (1 - (t / K*) ^ r*)` product closure (conditional). -/
theorem HasCondSubWeibullTail.mul_exp_one (hX : HasCondSubWeibullTail mG X μ (Real.exp 1) K₁ r₁)
    (hY : HasCondSubWeibullTail mG Y μ (Real.exp 1) K₂ r₂)
    {r_star : ℝ} (hr0 : 0 < r_star) (hr_le : r_star ≤ r₁ * r₂ / (r₁ + r₂)) :
    HasCondSubWeibullTail mG (fun ω ↦ X ω * Y ω) μ (Real.exp 1)
      (K₁ * K₂ * (1 + Real.log 2) ^ (1 / (r₁ * r₂ / (r₁ + r₂)))) r_star := by
  simpa only [log_two_mul_exp_one_sub_one] using (hX.mul hY).exp_one_of_prefactor hr0 hr_le

end Closure

/-! ### 4. Moment-condition Bernstein inequality (van der Vaart & Wellner Lemma 2.2.11) -/

section BernsteinMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Bernstein moment condition via `lintegral` (avoiding totalized Bochner-integral vacuity):
`∫⁻ |Y|^m ∂μ ≤ ENNReal.ofReal ((m ! / 2) * M ^ (m - 2) * v)` for all `m ≥ 2`. -/
def HasBernsteinMomentBound (Y : Ω → ℝ) (v M : ℝ≥0) (μ : Measure Ω) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ m) ∂μ ≤
    ENNReal.ofReal ((m ! : ℝ) / 2 * (M : ℝ) ^ (m - 2) * (v : ℝ))

/-- Characterization of `HasBernsteinMomentBound`. -/
@[simp, grind =]
theorem hasBernsteinMomentBound_iff (Y : Ω → ℝ) (v M : ℝ≥0) (μ : Measure Ω) :
    HasBernsteinMomentBound Y v M μ ↔ ∀ m : ℕ, 2 ≤ m → ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ m) ∂μ ≤
      ENNReal.ofReal ((m ! : ℝ) / 2 * (M : ℝ) ^ (m - 2) * (v : ℝ)) := by rfl

variable {μ : Measure Ω} {Y Z : Ω → ℝ} {v v' M M' : ℝ≥0}

/-- Equivalence between `HasBernsteinMomentBound` and explicit integrability + Bochner bounds. -/
theorem hasBernsteinMomentBound_iff_integrable_integral (hY : AEMeasurable Y μ) :
    HasBernsteinMomentBound Y v M μ ↔ ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |Y ω| ^ m) μ ∧
        ∫ ω, |Y ω| ^ m ∂μ ≤ (m ! : ℝ) / 2 * (M : ℝ) ^ (m - 2) * (v : ℝ) := by
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (h m hm).1
      (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) m)]
    exact ENNReal.ofReal_le_ofReal (h m hm).2⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ |Y ω| ^ m) μ :=
    ((continuous_abs.measurable.comp_aemeasurable hY).pow_const m).aestronglyMeasurable
  refine ⟨⟨hmeas, by simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (pow_nonneg (abs_nonneg _) m)]
    using (h m hm).trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) m) hmeas]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h m hm)

/-- Almost-everywhere congruence for `HasBernsteinMomentBound`. -/
theorem HasBernsteinMomentBound.congr (h : HasBernsteinMomentBound Y v M μ) (hYZ : Y =ᵐ[μ] Z) :
    HasBernsteinMomentBound Z v M μ := fun m hm ↦ by
  rw [lintegral_congr_ae (hYZ.symm.mono fun _ hω ↦ congrArg (fun x ↦ ENNReal.ofReal (|x| ^ m)) hω)]
  exact h m hm

/-- Monotonicity of `HasBernsteinMomentBound` in `v` and `M`. -/
theorem HasBernsteinMomentBound.mono (h : HasBernsteinMomentBound Y v M μ)
    (hv : v ≤ v') (hM : M ≤ M') : HasBernsteinMomentBound Y v' M' μ := fun m hm ↦
  (h m hm).trans (ENNReal.ofReal_le_ofReal (by
    have hv' : (v : ℝ) ≤ v' := hv; have hM' : (M : ℝ) ≤ M' := hM; gcongr))

/-- Every natural absolute power `|Y| ^ m` is integrable under `HasBernsteinMomentBound`. -/
theorem HasBernsteinMomentBound.integrable_abs_pow [IsFiniteMeasure μ]
    (h : HasBernsteinMomentBound Y v M μ) (hY : AEMeasurable Y μ) :
    ∀ m : ℕ, Integrable (fun ω ↦ |Y ω| ^ m) μ
  | 0 => by simpa only [pow_zero] using integrable_const (1 : ℝ)
  | 1 => ((integrable_const (1 : ℝ)).add
      ((hasBernsteinMomentBound_iff_integrable_integral hY).mp h 2 le_rfl).1).mono'
      ((continuous_abs.measurable.comp_aemeasurable hY).pow_const 1).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [pow_one, Real.norm_eq_abs, abs_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|Y ω| - 1)])
  | k + 2 => ((hasBernsteinMomentBound_iff_integrable_integral hY).mp h (k + 2) (by omega)).1

private lemma hasSum_real_exp_div (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma abs_pow_div_factorial (x : ℝ) (m : ℕ) :
    |x ^ m / (m ! : ℝ)| = |x| ^ m / (m ! : ℝ) := by
  rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m !)]

/-- **Bernstein moment condition implies two-sided sub-gamma MGF** for centered `Y` (`μ[Y] = 0`). -/
theorem HasBernsteinMomentBound.hasTwoSidedSubGammaMGF [IsProbabilityMeasure μ]
    (h : HasBernsteinMomentBound Y v M μ) (hY : AEMeasurable Y μ) (hmean : μ[Y] = 0) :
    HasTwoSidedSubGammaMGF Y v M μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hmom := (hasBernsteinMomentBound_iff_integrable_integral hY).mp h
  have hstep (t : ℝ) (hMt : (M : ℝ) * |t| < 1) :
      let F : ℕ → Ω → ℝ := fun m ω ↦ (t * Y ω) ^ m / (m ! : ℝ)
      (∀ m, Integrable (F m) μ) ∧ Summable (fun m ↦ ∫ ω, ‖F m ω‖ ∂μ) ∧
      ∀ k : ℕ, ∫ ω, ‖F (k + 2) ω‖ ∂μ ≤ (v : ℝ) * t ^ 2 / 2 * ((M : ℝ) * |t|) ^ k := by
    intro F
    have hF_int (m : ℕ) : Integrable (F m) μ := by
      rw [show F m = fun ω ↦ (t ^ m / (m ! : ℝ)) * Y ω ^ m by
        funext ω; dsimp [F]; rw [mul_pow]; ring]
      exact ((h.integrable_abs_pow hY m).mono' (hY.pow_const m).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])).const_mul _
    have htail (k : ℕ) : ∫ ω, ‖F (k + 2) ω‖ ∂μ ≤ (v : ℝ) * t ^ 2 / 2 * ((M : ℝ) * |t|) ^ k := by
      rw [show (fun ω ↦ ‖F (k + 2) ω‖) = fun ω ↦ (|t| ^ (k + 2) / ((k + 2)! : ℝ)) * |Y ω| ^ (k + 2)
        by funext ω; dsimp [F]; rw [abs_pow_div_factorial, abs_mul, mul_pow]; ring,
        integral_const_mul]
      have hmk := (hmom (k + 2) (by omega)).2; simp only [Nat.add_sub_cancel] at hmk
      exact (mul_le_mul_of_nonneg_left hmk (by positivity)).trans_eq (by
        rw [pow_add, sq_abs, mul_pow]; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'])
    exact ⟨hF_int, (summable_nat_add_iff 2).mp (Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) htail
      ((summable_geometric_of_lt_one (by positivity) hMt).mul_left _)), htail⟩
  refine ⟨fun t hMt ↦ ?_, fun t hMt ↦ ?_⟩
  · obtain ⟨hF_int, hsum_norm, _⟩ := hstep t hMt
    refine ⟨(Real.continuous_exp.measurable.comp_aemeasurable
      (hY.const_mul t)).aestronglyMeasurable, ((lintegral_mono fun ω ↦ ?_).trans_eq (by
        rw [lintegral_tsum fun m ↦ (hF_int m).norm.aemeasurable.ennreal_ofReal,
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
        exact tsum_congr fun m ↦ (ofReal_integral_eq_lintegral_ofReal (hF_int m).norm
          (ae_of_all _ fun _ ↦ norm_nonneg _)).symm)).trans_lt ENNReal.ofReal_lt_top⟩
    have hne (m : ℕ) : |t * Y ω| ^ m / (m ! : ℝ) = ‖(t * Y ω) ^ m / (m ! : ℝ)‖ := by
      rw [Real.norm_eq_abs, abs_pow_div_factorial]
    rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _), ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ norm_nonneg _) ((hasSum_real_exp_div |t * Y ω|).summable.congr hne),
      ← tsum_congr hne, (hasSum_real_exp_div |t * Y ω|).tsum_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_abs_self _))
  · obtain ⟨hF_int, hsum_norm, htail_le⟩ := hstep t hMt
    have hsum_F : Summable (fun m : ℕ ↦ ∫ ω, (t * Y ω) ^ m / (m ! : ℝ) ∂μ) :=
      hsum_norm.of_norm_bounded fun m ↦ norm_integral_le_integral_norm _
    have htail_bound : (∑' k : ℕ, ∫ ω, (t * Y ω) ^ (k + 2) / ((k + 2)! : ℝ) ∂μ) ≤
        (v : ℝ) * t ^ 2 / (2 * (1 - (M : ℝ) * |t|)) :=
      (((summable_nat_add_iff 2).mpr hsum_F).tsum_le_tsum (fun k ↦ (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (htail_le k)))
        ((summable_geometric_of_lt_one (by positivity) hMt).mul_left _)).trans_eq (by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hMt]
          field_simp [(sub_pos.mpr hMt).ne'])
    rw [mgf, show (fun ω ↦ Real.exp (t * Y ω)) = fun ω ↦ ∑' m : ℕ, (t * Y ω) ^ m / (m ! : ℝ) from
      funext fun ω ↦ (hasSum_real_exp_div (t * Y ω)).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hsum_norm, hsum_F.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum_F).tsum_eq_zero_add]
    have h01 : ∫ ω, (t * Y ω) ^ 0 / ((0 : ℕ)! : ℝ) ∂μ = 1 ∧
        ∫ ω, (t * Y ω) ^ 1 / ((1 : ℕ)! : ℝ) ∂μ = 0 := by simp [integral_const_mul, hmean]
    linarith [h01.1, h01.2, Real.add_one_le_exp ((v : ℝ) * t ^ 2 / (2 * (1 - (M : ℝ) * |t|)))]

/-- Additive stability of `HasTwoSidedSubGammaMGF` for independent centered Bernstein sums. -/
theorem iIndepFun.hasTwoSidedSubGammaMGF_sum_of_hasBernsteinMomentBound {ι : Type*}
    {Y : ι → Ω → ℝ} (h_indep : iIndepFun Y μ) {s : Finset ι} {v : ι → ℝ≥0} {M : ℝ≥0}
    (hY : ∀ i ∈ s, AEMeasurable (Y i) μ) (hmean : ∀ i ∈ s, μ[Y i] = 0)
    (hmom : ∀ i ∈ s, HasBernsteinMomentBound (Y i) (v i) M μ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i ∈ s, Y i ω) (∑ i ∈ s, v i) M μ := by
  have := h_indep.isProbabilityMeasure
  exact (HasTwoSidedSubGammaMGF.sum_of_iIndepFun h_indep (v := v) (c := fun _ ↦ M) (s := s)
    fun i hi ↦ (hmom i hi).hasTwoSidedSubGammaMGF (hY i hi) (hmean i hi)).mono le_rfl
    (Finset.sup_le fun _ _ ↦ le_rfl)

/-- **Moment-condition Bernstein inequality (van der Vaart and Wellner)**:
for independent centered `Y_i` with `∑ v_i ≤ V`, `P(|∑ Y_i| ≥ t) ≤ 2 exp (-t² / (2 (V + M t)))`. -/
theorem iIndepFun.measureReal_abs_sum_ge_le_of_hasBernsteinMomentBound {ι : Type*}
    {Y : ι → Ω → ℝ} (h_indep : iIndepFun Y μ) {s : Finset ι} {v : ι → ℝ≥0} {V M : ℝ≥0}
    (hY : ∀ i ∈ s, AEMeasurable (Y i) μ) (hmean : ∀ i ∈ s, μ[Y i] = 0)
    (hmom : ∀ i ∈ s, HasBernsteinMomentBound (Y i) (v i) M μ)
    (hV : ∑ i ∈ s, v i ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, Y i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((V : ℝ) + (M : ℝ) * t))) :=
  ((h_indep.hasTwoSidedSubGammaMGF_sum_of_hasBernsteinMomentBound hY hmean hmom).mono hV le_rfl
    ).measureReal_abs_ge_le ht

/-- **Sub-Weibull to Bernstein moment bridge** (`1 ≤ r`): `v = 2 c K ^ 2`, `M = K`. -/
theorem HasSubWeibullTail.hasBernsteinMomentBound {X : Ω → ℝ} {c K r : ℝ}
    (h : HasSubWeibullTail X μ c K r) (hX : AEMeasurable X μ) (hr : 1 ≤ r) :
    HasBernsteinMomentBound X (Real.toNNReal (2 * c * K ^ 2)) (Real.toNNReal K) μ := by
  have := h.isFiniteMeasure; have hc := h.1; have hK := h.2.1
  rw [hasBernsteinMomentBound_iff_integrable_integral hX]; intro m hm
  refine ⟨h.integrable_abs_pow hX m, (h.integral_abs_pow_le_factorial hX hr m).trans_eq ?_⟩
  rw [Real.coe_toNNReal (2 * c * K ^ 2) (by positivity), Real.coe_toNNReal K hK.le,
    show K ^ m = K ^ (m - 2) * K ^ 2 by rw [← pow_add, Nat.sub_add_cancel hm]]; ring

/-- Centering bridge (`1 ≤ r`): `X - μ[X]` has Bernstein parameters `v = 8 c K ^ 2`, `M = 2 K`. -/
theorem HasSubWeibullTail.hasBernsteinMomentBound_sub_mean [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {c K r : ℝ} (h : HasSubWeibullTail X μ c K r) (hX : AEMeasurable X μ) (hr : 1 ≤ r) :
    HasBernsteinMomentBound (fun ω ↦ X ω - μ[X]) (Real.toNNReal (8 * c * K ^ 2))
      (Real.toNNReal (2 * K)) μ := by
  have hc := h.1; have hK := h.2.1
  have hXc : AEMeasurable (fun ω ↦ X ω - μ[X]) μ := hX.sub aemeasurable_const
  rw [hasBernsteinMomentBound_iff_integrable_integral hXc]; intro m hm
  have h2m : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hdom (ω : Ω) : |X ω - μ[X]| ^ m ≤ (2 : ℝ) ^ (m - 1) * (|X ω| ^ m + |μ[X]| ^ m) := by
    have hcv := (convexOn_pow m).2 (abs_nonneg (X ω)) (abs_nonneg (μ[X]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcv
    rw [show (1 / 2 : ℝ) * |X ω| + (1 / 2 : ℝ) * |μ[X]| = (|X ω| + |μ[X]|) / 2 by ring,
      div_pow] at hcv
    have hm' := mul_le_mul_of_nonneg_left hcv (pow_nonneg zero_le_two m)
    rw [mul_div_cancel₀ _ (pow_ne_zero m two_ne_zero), h2m] at hm'
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) m).trans (by linarith)
  have hint_dom : Integrable (fun ω ↦ (2 : ℝ) ^ (m - 1) * (|X ω| ^ m + |μ[X]| ^ m)) μ :=
    ((h.integrable_abs_pow hX m).add (integrable_const (|μ[X]| ^ m))).const_mul _
  have hint_c : Integrable (fun ω ↦ |X ω - μ[X]| ^ m) μ := hint_dom.mono'
    ((continuous_abs.measurable.comp_aemeasurable hXc).pow_const m).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]; exact hdom ω)
  have h1 : |μ[X]| ≤ ∫ ω, |X ω| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm X
  have hjensen : |μ[X]| ^ m ≤ ∫ ω, |X ω| ^ m ∂μ :=
    (pow_le_pow_left₀ (abs_nonneg _) h1 m).trans ((convexOn_pow m).map_integral_le
      (continuous_pow m).continuousOn isClosed_Ici (ae_of_all _ fun _ ↦ abs_nonneg _)
      (h.integrable hX).abs (h.integrable_abs_pow hX m))
  have hle := integral_mono hint_c hint_dom hdom
  rw [integral_const_mul, integral_add (h.integrable_abs_pow hX m) (integrable_const _)] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  have hle2 : ∫ ω, |X ω - μ[X]| ^ m ∂μ ≤ (2 : ℝ) ^ m * ∫ ω, |X ω| ^ m ∂μ :=
    hle.trans (by rw [h2m]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m - 1)])
  refine ⟨hint_c, (hle2.trans (mul_le_mul_of_nonneg_left
    (h.integral_abs_pow_le_factorial hX hr m) (by positivity))).trans_eq (by
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), mul_pow,
        show (2 : ℝ) ^ m = 2 ^ (m - 2) * 4 by rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num,
        show K ^ m = K ^ (m - 2) * K ^ 2 by rw [← pow_add, Nat.sub_add_cancel hm]]; ring)⟩

end BernsteinMoments

/-! ### 5. Canonical Weibull bridge, sharpness, and non-vacuity witnesses -/

section Witnesses

/-- **Exact Weibull bridge**: `weibullMeasure r K` attains equality in tail and Gamma bounds. -/
theorem hasSubWeibullTail_id_weibullMeasure {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    HasSubWeibullTail id (TauCeti.Probability.weibullMeasure r K) 1 K r ∧
      (∀ t : ℝ, 0 < t → (TauCeti.Probability.weibullMeasure r K).real {y : ℝ | t < |y|} =
        Real.exp (-(t / K) ^ r)) ∧
      ∀ p : ℝ, 0 < p → ∫ y : ℝ, |y| ^ p ∂TauCeti.Probability.weibullMeasure r K =
        1 * K ^ p * Real.Gamma (p / r + 1) := by
  have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hr hK
  have hpos := TauCeti.Probability.ae_pos_weibullMeasure r K
  have htail (t : ℝ) (ht : 0 < t) : (TauCeti.Probability.weibullMeasure r K).real
      {y : ℝ | t < |y|} = Real.exp (-(t / K) ^ r) := by
    rw [measureReal_congr (show {y : ℝ | t < |y|} =ᵐ[_] Ioi t from
      hpos.mono fun y hy ↦ by simp [abs_of_pos hy]),
      TauCeti.Probability.measureReal_Ioi_weibullMeasure hr hK ht]
  refine ⟨(hasSubWeibullTail_iff_strict (by simp)).mpr ⟨zero_lt_one, hK, hr, fun t ht ↦
      ht.eq_or_lt.elim (fun h0 ↦ by subst h0; simpa [Real.zero_rpow hr.ne'] using prob_le_one)
        fun ht_pos ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), one_mul]
          exact ENNReal.ofReal_le_ofReal (htail t ht_pos).le⟩, htail, fun p hp ↦ by
    rw [show ∫ y : ℝ, |y| ^ p ∂TauCeti.Probability.weibullMeasure r K =
        ∫ y : ℝ, y ^ p ∂TauCeti.Probability.weibullMeasure r K from
      integral_congr_ae (hpos.mono fun y hy ↦ by dsimp only; rw [abs_of_pos hy]),
      TauCeti.Probability.integral_rpow_weibullMeasure hr hK (by linarith), one_mul, add_comm]⟩

/-- **Sharpness of `1 ≤ r`**: `weibullMeasure (1 / 2) 1` fails `HasBernsteinMomentBound`. -/
theorem not_hasBernsteinMomentBound_weibullMeasure_half (v M : ℝ≥0) :
    ¬ HasBernsteinMomentBound id v M (TauCeti.Probability.weibullMeasure (1 / 2) 1) := by
  intro hb
  let N : ℕ := Nat.ceil (v : ℝ) + Nat.ceil (M : ℝ) + 2
  have hN_ge : (v : ℝ) + (M : ℝ) + 1 < N := by
    push_cast [N]; linarith [Nat.le_ceil (v : ℝ), Nat.le_ceil (M : ℝ)]
  have hleN := ((hasBernsteinMomentBound_iff_integrable_integral
    measurable_id.aemeasurable).mp hb N (by omega)).2
  rw [show (fun ω : ℝ ↦ |id ω| ^ N) = fun ω ↦ |ω| ^ N from rfl,
    show ∫ y : ℝ, |y| ^ N ∂TauCeti.Probability.weibullMeasure (1 / 2) 1 =
      ∫ y : ℝ, y ^ N ∂TauCeti.Probability.weibullMeasure (1 / 2) 1 from
      integral_congr_ae ((TauCeti.Probability.ae_pos_weibullMeasure (1 / 2) 1).mono
        fun y hy ↦ by dsimp only; rw [abs_of_pos hy]),
    TauCeti.Probability.integral_pow_weibullMeasure (by norm_num) zero_lt_one N, one_pow, one_mul,
    show 1 + (N : ℝ) / (1 / 2) = ((2 * N : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at hleN
  have hnat (k : ℕ) : N ! * N ^ k ≤ (N + k)! := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ← add_assoc, Nat.factorial_succ]
      exact (Nat.mul_le_mul_right N ih).trans
        ((Nat.mul_le_mul_left _ (by omega)).trans_eq (Nat.mul_comm _ _))
  have hfac : (N ! : ℝ) * (N : ℝ) ^ N ≤ ((2 * N)! : ℝ) := by
    exact_mod_cast (show N ! * N ^ N ≤ (2 * N)! by rw [show 2 * N = N + N by omega]; exact hnat N)
  have hN2 : 2 ≤ N := by omega
  have hpow : (M : ℝ) ^ (N - 2) * (v : ℝ) < (N : ℝ) ^ N :=
    calc (M : ℝ) ^ (N - 2) * (v : ℝ)
        ≤ (N : ℝ) ^ (N - 2) * (v : ℝ) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ M.coe_nonneg (by linarith [v.coe_nonneg]) _) v.coe_nonneg
      _ < (N : ℝ) ^ (N - 2) * (N : ℝ) := mul_lt_mul_of_pos_left (by linarith [M.coe_nonneg])
          (pow_pos (Nat.cast_pos.mpr (by omega)) _)
      _ = (N : ℝ) ^ (N - 1) := by rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]
      _ ≤ (N : ℝ) ^ N := pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)
  nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos N),
    show (0 : ℝ) ≤ (M : ℝ) ^ (N - 2) * (v : ℝ) by positivity]

/-- Positive nontrivial witness: symmetric Rademacher on `Bool`. -/
theorem exists_nontrivial_hasSubWeibullTail_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      Measurable X ∧ X ≠ Function.const Ω (X (Classical.arbitrary Ω)) ∧ μ[X] = 0 ∧
      HasSubWeibullTail X μ (Real.exp 1) 1 2 ∧ HasCondSubWeibullTail ⊥ X μ (Real.exp 1) 1 2 ∧
      HasBernsteinMomentBound X (Real.toNNReal (2 * Real.exp 1)) 1 μ ∧
      HasTwoSidedSubGammaMGF X (Real.toNNReal (2 * Real.exp 1)) 1 μ := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • .dirac true + (1 / 2 : ℝ≥0∞) • .dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hX : Measurable X := measurable_of_finite X
  have hne : X ≠ Function.const Bool (X (Classical.arbitrary Bool)) := fun h ↦ by
    have h1 := congrFun h true; have h2 := congrFun h false
    dsimp [X, Function.const] at h1 h2; linarith
  have hmean : μ[X] = 0 := by
    have hi (b : Bool) := (integrable_dirac (a := b) (by simp) : Integrable X _).smul_measure
      (c := (1 / 2 : ℝ≥0∞)) (by norm_num)
    rw [show μ[X] = ∫ b, X b ∂((1 / 2 : ℝ≥0∞) • .dirac true + (1 / 2 : ℝ≥0∞) • .dirac false) from
      rfl, integral_add_measure (hi true) (hi false), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; simp [X]
  have hsw : HasSubWeibullTail X μ (Real.exp 1) 1 2 :=
    HasSubWeibullTail.of_ae_abs_le measure_univ.le zero_lt_one (by norm_num)
      (ae_of_all _ fun b ↦ by cases b <;> simp [X])
  have hbern : HasBernsteinMomentBound X (Real.toNNReal (2 * Real.exp 1)) 1 μ := by
    simpa using hsw.hasBernsteinMomentBound hX.aemeasurable (by norm_num)
  exact ⟨Bool, inferInstance, inferInstance, μ, hμ, X, hX, hne, hmean, hsw,
    hasCondSubWeibullTail_bot_iff.mpr hsw, hbern,
    hbern.hasTwoSidedSubGammaMGF hX.aemeasurable hmean⟩

/-- Negative nontrivial witness: `X(n) = 2 ^ n` under `μ({n}) = 2 ^ (-(n+1))` on `ℕ`. -/
theorem exists_nontrivial_not_hasSubWeibullTail_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      Measurable X ∧ (∀ c K r : ℝ, ¬ HasSubWeibullTail X μ c K r) ∧
      (∀ (mG : MeasurableSpace Ω) (c K r : ℝ), ¬ HasCondSubWeibullTail mG X μ c K r) ∧
      (∀ v M : ℝ≥0, ¬ HasBernsteinMomentBound X v M μ) := by
  let μ : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ .univ]; simp_rw [show ∀ n : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) •
      Measure.dirac n) Set.univ = 2⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n from fun n ↦ by simp [pow_succ'],
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by
        rw [← ENNReal.inv_two_add_inv_two]
        exact ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr two_ne_zero)]
    exact ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero)⟩
  let X : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n; have hX : Measurable X := measurable_of_countable X
  have hnot : ¬ Integrable (fun n ↦ |X n|) μ := fun h ↦ by
    have hlin : ∫⁻ n, ‖|X n|‖ₑ ∂μ = ⊤ := by
      rw [lintegral_countable']; simp_rw [show ∀ n : ℕ, ‖|X n|‖ₑ * μ {n} = (2 : ℝ≥0∞)⁻¹ from
        fun n ↦ by
          rw [show μ {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) by rw [Measure.sum_apply _
            (measurableSet_singleton n), tsum_eq_single n fun m hmn ↦ by simp [hmn]]; simp]
          dsimp [X]; rw [Real.eNorm_eq_ofReal (abs_nonneg _), abs_of_pos (pow_pos two_pos n),
            ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, pow_succ, ← mul_assoc, ← mul_pow,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    have hf := h.hasFiniteIntegral; rw [HasFiniteIntegral, hlin] at hf; exact lt_irrefl ⊤ hf
  have hsw : ∀ c K r : ℝ, ¬ HasSubWeibullTail X μ c K r := fun _ _ _ h ↦
    hnot (by simpa only [pow_one] using h.integrable_abs_pow hX.aemeasurable 1)
  exact ⟨ℕ, inferInstance, inferInstance, μ, hμ, X, hX, hsw,
    fun _ _ _ _ h ↦ hsw _ _ _ (h.hasSubWeibullTail (by simp)),
    fun _ _ h ↦ hnot (by simpa only [pow_one] using h.integrable_abs_pow hX.aemeasurable 1)⟩

end Witnesses
end ProbabilityTheory
end
