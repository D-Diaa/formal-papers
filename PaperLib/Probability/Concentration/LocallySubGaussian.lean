module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Laplace.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Locally Sub-Gaussian Random Variables and Light-Tail Concentration

This module develops light-tailed and locally sub-Gaussian random variables in Lean with standard
axioms:

1. **Predicates and structural API**: `ProbabilityTheory.HasLightTail` and
   `ProbabilityTheory.HasLocallySubgaussianMGF`, unfolding lemmas, projections, negation,
   monotonicity, a.e. congruence, scalar multiplication, finiteness of the underlying measure,
   interior exponential integrability, `L^p` integrability, vanishing expectation on probability
   spaces, independent sum stability, and equivalence with
   `ProbabilityTheory.HasSubgaussianMGF` across all positive thresholds.
2. **Second-derivative Taylor MGF criterion**:
   `ProbabilityTheory.hasLocallySubgaussianMGF_of_iteratedDeriv_two_le` and
   `ProbabilityTheory.exists_hasLocallySubgaussianMGF_of_hasLightTail`, proving that every
   centered light-tailed random variable on a probability space is locally sub-Gaussian on a
   compact neighborhood of `0` via Lagrange remainder Taylor expansion of `mgf X μ`.
3. **Mixed Gaussian and sub-exponential tail bounds**: single-variable one-sided and two-sided
   tail bounds (`ProbabilityTheory.HasLocallySubgaussianMGF.measureReal_ge_le`,
   `.measureReal_le_neg_le`, `.measureReal_abs_ge_le`) and sample-mean concentration inequalities
   for independent locally sub-Gaussian sequences
   (`ProbabilityTheory.iIndepFun.measureReal_sum_div_sub_ge_le`,
   `.measureReal_sum_div_sub_le_neg_le`).
4. **Non-vacuity and threshold-sharpness witnesses**: concrete witnesses on `ℝ` via the standard
   Laplace law (`TauCeti.Probability.laplaceMeasure`) separating local from global
   sub-Gaussianity and illustrating the breakdown at the exponential-integrability threshold.

## Main declarations

* `ProbabilityTheory.HasLightTail`, `ProbabilityTheory.hasLightTail_def`,
  `ProbabilityTheory.hasLightTail_iff`
* `ProbabilityTheory.HasLocallySubgaussianMGF`, `ProbabilityTheory.hasLocallySubgaussianMGF_def`,
  `ProbabilityTheory.hasLocallySubgaussianMGF_iff`
* `ProbabilityTheory.HasSubgaussianMGF.hasLocallySubgaussianMGF`,
  `ProbabilityTheory.hasSubgaussianMGF_iff_forall_hasLocallySubgaussianMGF`
* `ProbabilityTheory.hasLocallySubgaussianMGF_of_iteratedDeriv_two_le`,
  `ProbabilityTheory.exists_hasLocallySubgaussianMGF_of_hasLightTail`
* `ProbabilityTheory.HasLocallySubgaussianMGF.measureReal_ge_le`,
  `ProbabilityTheory.HasLocallySubgaussianMGF.measureReal_ge_le_of_lt`,
  `ProbabilityTheory.HasLocallySubgaussianMGF.measureReal_ge_le_of_le`,
  `ProbabilityTheory.HasLocallySubgaussianMGF.measureReal_le_neg_le`,
  `ProbabilityTheory.HasLocallySubgaussianMGF.measureReal_abs_ge_le`
* `ProbabilityTheory.iIndepFun.measureReal_sum_div_sub_ge_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_div_sub_le_neg_le`
* `ProbabilityTheory.exists_nontrivial_hasLocallySubgaussianMGF_and_not_hasSubgaussianMGF`,
  `ProbabilityTheory.exists_nontrivial_not_hasLocallySubgaussianMGF_at_threshold`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Predicates, structural API, and bridge to global sub-Gaussianity -/

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real random variable `X` has a light tail under `μ` if `exp (u * X)` is `μ`-integrable on
some symmetric neighborhood `[-u₀, u₀]` with `0 < u₀`. -/
@[expose]
def HasLightTail (X : Ω → ℝ) (μ : Measure Ω := by volume_tac) : Prop :=
  ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, |u| ≤ u₀ → Integrable (fun ω ↦ Real.exp (u * X ω)) μ

/-- Definitional unfolding of `HasLightTail`. -/
lemma hasLightTail_def (X : Ω → ℝ) (μ : Measure Ω) :
    HasLightTail X μ =
      (∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, |u| ≤ u₀ → Integrable (fun ω ↦ Real.exp (u * X ω)) μ) :=
  rfl

/-- Characterization of `HasLightTail`. -/
@[simp, grind =]
lemma hasLightTail_iff {X : Ω → ℝ} {μ : Measure Ω} :
    HasLightTail X μ ↔
      ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, |u| ≤ u₀ → Integrable (fun ω ↦ Real.exp (u * X ω)) μ :=
  Iff.rfl

/-- A real random variable `X` has a locally sub-Gaussian moment-generating function with parameter
`ζ : ℝ≥0` and threshold `u₀ : ℝ` under `μ` if `0 < u₀` and, for all `|u| ≤ u₀`, `exp (u * X)` is
`μ`-integrable and `mgf X μ u ≤ exp (ζ * u ^ 2 / 2)`. -/
@[expose]
def HasLocallySubgaussianMGF (X : Ω → ℝ) (ζ : ℝ≥0) (u₀ : ℝ)
    (μ : Measure Ω := by volume_tac) : Prop :=
  0 < u₀ ∧
    (∀ u : ℝ, |u| ≤ u₀ → Integrable (fun ω ↦ Real.exp (u * X ω)) μ) ∧
    (∀ u : ℝ, |u| ≤ u₀ → mgf X μ u ≤ Real.exp ((ζ : ℝ) * u ^ 2 / 2))

/-- Definitional unfolding of `HasLocallySubgaussianMGF`. -/
lemma hasLocallySubgaussianMGF_def (X : Ω → ℝ) (ζ : ℝ≥0) (u₀ : ℝ) (μ : Measure Ω) :
    HasLocallySubgaussianMGF X ζ u₀ μ =
      (0 < u₀ ∧
        (∀ u : ℝ, |u| ≤ u₀ → Integrable (fun ω ↦ Real.exp (u * X ω)) μ) ∧
        (∀ u : ℝ, |u| ≤ u₀ → mgf X μ u ≤ Real.exp ((ζ : ℝ) * u ^ 2 / 2))) :=
  rfl

/-- Characterization of `HasLocallySubgaussianMGF`. -/
@[simp, grind =]
lemma hasLocallySubgaussianMGF_iff {X : Ω → ℝ} {ζ : ℝ≥0} {u₀ : ℝ} {μ : Measure Ω} :
    HasLocallySubgaussianMGF X ζ u₀ μ ↔
      0 < u₀ ∧
        (∀ u : ℝ, |u| ≤ u₀ → Integrable (fun ω ↦ Real.exp (u * X ω)) μ) ∧
        (∀ u : ℝ, |u| ≤ u₀ → mgf X μ u ≤ Real.exp ((ζ : ℝ) * u ^ 2 / 2)) :=
  Iff.rfl

end Definitions

section BasicAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {ζ ζ' : ℝ≥0}
  {u₀ u₀' : ℝ}

/-- Positivity of the threshold radius `u₀` in `HasLocallySubgaussianMGF`. -/
lemma HasLocallySubgaussianMGF.pos (h : HasLocallySubgaussianMGF X ζ u₀ μ) : 0 < u₀ := h.1

/-- Local exponential integrability for `|u| ≤ u₀`. -/
lemma HasLocallySubgaussianMGF.integrable_exp_mul (h : HasLocallySubgaussianMGF X ζ u₀ μ)
    {u : ℝ} (hu : |u| ≤ u₀) : Integrable (fun ω ↦ Real.exp (u * X ω)) μ := h.2.1 u hu

/-- Local sub-Gaussian MGF bound for `|u| ≤ u₀`. -/
lemma HasLocallySubgaussianMGF.mgf_le (h : HasLocallySubgaussianMGF X ζ u₀ μ)
    {u : ℝ} (hu : |u| ≤ u₀) : mgf X μ u ≤ Real.exp ((ζ : ℝ) * u ^ 2 / 2) := h.2.2 u hu

/-- Local sub-Gaussian cumulant-generating function bound for `|u| ≤ u₀`. -/
theorem HasLocallySubgaussianMGF.cgf_le (h : HasLocallySubgaussianMGF X ζ u₀ μ)
    {u : ℝ} (hu : |u| ≤ u₀) : cgf X μ u ≤ (ζ : ℝ) * u ^ 2 / 2 := by
  by_cases hμ : μ = 0
  · simp only [hμ, cgf_zero_measure, Pi.zero_apply]; positivity
  · exact (Real.log_le_log (mgf_pos' hμ (h.integrable_exp_mul hu)) (h.mgf_le hu)).trans_eq
      (Real.log_exp _)

/-- Every locally sub-Gaussian random variable has a light tail. -/
theorem HasLocallySubgaussianMGF.hasLightTail (h : HasLocallySubgaussianMGF X ζ u₀ μ) :
    HasLightTail X μ :=
  ⟨u₀, h.pos, h.2.1⟩

/-- Negation stability of `HasLightTail`. -/
theorem HasLightTail.neg (h : HasLightTail X μ) : HasLightTail (-X) μ := by
  obtain ⟨u₀, hu₀, hint⟩ := h
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  simpa only [Pi.neg_apply, mul_neg, neg_mul] using hint (-u) (by simpa only [abs_neg] using hu)

/-- Negation stability of `HasLocallySubgaussianMGF`. -/
theorem HasLocallySubgaussianMGF.neg (h : HasLocallySubgaussianMGF X ζ u₀ μ) :
    HasLocallySubgaussianMGF (-X) ζ u₀ μ := by
  refine ⟨h.pos, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hu' : |-u| ≤ u₀ := by simpa only [abs_neg] using hu
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using h.integrable_exp_mul hu'
  · have hu' : |-u| ≤ u₀ := by simpa only [abs_neg] using hu
    simpa only [mgf_neg, neg_sq] using h.mgf_le hu'

/-- Monotonicity of `HasLocallySubgaussianMGF` in increasing variance proxy `ζ ≤ ζ'` and
shrinking positive threshold `0 < u₀' ≤ u₀`. -/
theorem HasLocallySubgaussianMGF.mono (h : HasLocallySubgaussianMGF X ζ u₀ μ)
    (hζ : ζ ≤ ζ') (hu₀' : 0 < u₀') (hu₀ : u₀' ≤ u₀) :
    HasLocallySubgaussianMGF X ζ' u₀' μ := by
  refine ⟨hu₀', fun u hu ↦ h.integrable_exp_mul (hu.trans hu₀), fun u hu ↦ ?_⟩
  refine (h.mgf_le (hu.trans hu₀)).trans (Real.exp_le_exp.mpr ?_)
  gcongr

/-- Almost-everywhere congruence for `HasLightTail`. -/
theorem HasLightTail.congr_ae (h : HasLightTail X μ) (hXY : X =ᵐ[μ] Y) : HasLightTail Y μ := by
  obtain ⟨u₀, hu₀, hint⟩ := h
  exact ⟨u₀, hu₀, fun u hu ↦
    (hint u hu).congr (hXY.mono fun ω hω ↦ by dsimp only; rw [hω])⟩

/-- Almost-everywhere congruence for `HasLocallySubgaussianMGF`. -/
theorem HasLocallySubgaussianMGF.congr_ae (h : HasLocallySubgaussianMGF X ζ u₀ μ)
    (hXY : X =ᵐ[μ] Y) : HasLocallySubgaussianMGF Y ζ u₀ μ :=
  ⟨h.pos,
    fun u hu ↦ (h.integrable_exp_mul hu).congr (hXY.mono fun ω hω ↦ by dsimp only; rw [hω]),
    fun u hu ↦ (mgf_congr hXY.symm).trans_le (h.mgf_le hu)⟩

/-- Shifting a light-tailed random variable by a constant preserves `HasLightTail`. -/
theorem HasLightTail.sub_const (h : HasLightTail X μ) (c : ℝ) :
    HasLightTail (fun ω ↦ X ω - c) μ := by
  obtain ⟨u₀, hu₀, hint⟩ := h
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  rw [show (fun ω ↦ Real.exp (u * (X ω - c))) =
      fun ω ↦ Real.exp (-(u * c)) * Real.exp (u * X ω) by
    funext ω; rw [← Real.exp_add]; congr 1; ring]
  exact (hint u hu).const_mul _

/-- Scalar multiplication stability of `HasLightTail`. -/
theorem HasLightTail.const_mul (h : HasLightTail X μ) (a : ℝ) :
    HasLightTail (fun ω ↦ a * X ω) μ := by
  obtain ⟨u₀, hu₀, hint⟩ := h
  refine ⟨u₀ / (|a| + 1), by positivity, fun u hu ↦ ?_⟩
  have hau : |u * a| ≤ u₀ := by
    rw [abs_mul]
    have h1 : |u| * |a| ≤ (u₀ / (|a| + 1)) * |a| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg a)
    have h2 : (u₀ / (|a| + 1)) * |a| ≤ u₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact h1.trans h2
  simpa only [← mul_assoc] using hint (u * a) hau

/-- Nonzero scalar multiplication stability of `HasLocallySubgaussianMGF`: scaling `X` by `a ≠ 0`
scales `ζ` to `‖a‖₊ ^ 2 * ζ` and divides the threshold `u₀` by `|a|`. -/
theorem HasLocallySubgaussianMGF.const_mul (h : HasLocallySubgaussianMGF X ζ u₀ μ)
    {a : ℝ} (ha : a ≠ 0) :
    HasLocallySubgaussianMGF (fun ω ↦ a * X ω) (‖a‖₊ ^ 2 * ζ) (u₀ / |a|) μ := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  refine ⟨div_pos h.pos ha_pos, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hau : |u * a| ≤ u₀ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hu (abs_nonneg a)).trans_eq
        (div_mul_cancel₀ u₀ ha_pos.ne')
    simpa only [← mul_assoc] using h.integrable_exp_mul hau
  · have hau : |a * u| ≤ u₀ := by
      rw [abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right hu (abs_nonneg a)).trans_eq
        (div_mul_cancel₀ u₀ ha_pos.ne')
    rw [mgf_const_mul]
    refine (h.mgf_le hau).trans_eq ?_
    congr 1
    have ha_norm : (‖a‖₊ : ℝ) = |a| := by simp [coe_nnNorm, Real.norm_eq_abs]
    push_cast [ha_norm]
    rw [sq_abs]
    ring

/-- The constant zero function is locally sub-Gaussian with parameter `0` on any positive radius
under a zero or probability measure. -/
theorem HasLocallySubgaussianMGF.fun_zero [IsZeroOrProbabilityMeasure μ]
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    HasLocallySubgaussianMGF (fun _ ↦ 0) 0 u₀ μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _ <;>
    exact ⟨hu₀, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- `0 : Ω → ℝ` is locally sub-Gaussian with parameter `0` on any positive radius under a zero or
probability measure. -/
theorem HasLocallySubgaussianMGF.zero [IsZeroOrProbabilityMeasure μ]
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    HasLocallySubgaussianMGF (0 : Ω → ℝ) 0 u₀ μ :=
  HasLocallySubgaussianMGF.fun_zero hu₀

/-- The constant zero function has a light tail under any finite measure. -/
theorem HasLightTail.fun_zero [IsFiniteMeasure μ] : HasLightTail (fun _ : Ω ↦ (0 : ℝ)) μ :=
  ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- `0 : Ω → ℝ` has a light tail under any finite measure. -/
theorem HasLightTail.zero [IsFiniteMeasure μ] : HasLightTail (0 : Ω → ℝ) μ :=
  HasLightTail.fun_zero

/-- Any measure supporting a light-tailed random variable is finite. -/
theorem HasLightTail.isFiniteMeasure (h : HasLightTail X μ) : IsFiniteMeasure μ := by
  obtain ⟨u₀, hu₀, hint⟩ := h
  exact TauCeti.isFiniteMeasure_of_zero_mem_integrableExpSet
    (hint 0 (by simpa only [abs_zero] using hu₀.le))

/-- Any measure supporting a locally sub-Gaussian random variable is finite. -/
theorem HasLocallySubgaussianMGF.isFiniteMeasure (h : HasLocallySubgaussianMGF X ζ u₀ μ) :
    IsFiniteMeasure μ :=
  h.hasLightTail.isFiniteMeasure

/-- Any measure supporting a locally sub-Gaussian random variable satisfies `μ Set.univ ≤ 1`. -/
theorem HasLocallySubgaussianMGF.measure_univ_le_one (h : HasLocallySubgaussianMGF X ζ u₀ μ) :
    μ Set.univ ≤ 1 := by
  let _ := h.isFiniteMeasure
  have h0 := h.mgf_le (u := 0) (by simpa only [abs_zero] using h.pos.le)
  simp only [mgf_zero', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, Real.exp_zero] at h0
  rwa [← ENNReal.ofReal_one, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) zero_le_one]

/-- Zero belongs to the interior of `integrableExpSet X μ` for any light-tailed random variable. -/
theorem HasLightTail.zero_mem_interior_integrableExpSet (h : HasLightTail X μ) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
  obtain ⟨u₀, hu₀, hint⟩ := h
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr hu₀) hu₀) fun u hu ↦
    hint u (abs_lt.mpr hu).le

/-- Zero belongs to the interior of `integrableExpSet X μ` for any locally sub-Gaussian variable. -/
theorem HasLocallySubgaussianMGF.zero_mem_interior_integrableExpSet
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
  h.hasLightTail.zero_mem_interior_integrableExpSet

/-- Every light-tailed random variable is `AEMeasurable`. -/
theorem HasLightTail.aemeasurable (h : HasLightTail X μ) : AEMeasurable X μ :=
  aemeasurable_of_mem_interior_integrableExpSet h.zero_mem_interior_integrableExpSet

/-- Every locally sub-Gaussian random variable is `AEMeasurable`. -/
theorem HasLocallySubgaussianMGF.aemeasurable (h : HasLocallySubgaussianMGF X ζ u₀ μ) :
    AEMeasurable X μ :=
  h.hasLightTail.aemeasurable

/-- Every light-tailed random variable is `AEStronglyMeasurable`. -/
theorem HasLightTail.aestronglyMeasurable (h : HasLightTail X μ) : AEStronglyMeasurable X μ :=
  h.aemeasurable.aestronglyMeasurable

/-- Every locally sub-Gaussian random variable is `AEStronglyMeasurable`. -/
theorem HasLocallySubgaussianMGF.aestronglyMeasurable (h : HasLocallySubgaussianMGF X ζ u₀ μ) :
    AEStronglyMeasurable X μ :=
  h.aemeasurable.aestronglyMeasurable

/-- Every light-tailed random variable is `μ`-integrable. -/
theorem HasLightTail.integrable (h : HasLightTail X μ) : Integrable X μ :=
  integrable_of_mem_interior_integrableExpSet h.zero_mem_interior_integrableExpSet

/-- Every locally sub-Gaussian random variable is `μ`-integrable. -/
theorem HasLocallySubgaussianMGF.integrable (h : HasLocallySubgaussianMGF X ζ u₀ μ) :
    Integrable X μ :=
  h.hasLightTail.integrable

/-- Every light-tailed random variable belongs to `L^p(μ)` for every finite `p : ℝ≥0`. -/
theorem HasLightTail.memLp (h : HasLightTail X μ) (p : ℝ≥0) : MemLp X p μ :=
  memLp_of_mem_interior_integrableExpSet h.zero_mem_interior_integrableExpSet p

/-- Every locally sub-Gaussian random variable belongs to `L^p(μ)` for every finite `p : ℝ≥0`. -/
theorem HasLocallySubgaussianMGF.memLp (h : HasLocallySubgaussianMGF X ζ u₀ μ) (p : ℝ≥0) :
    MemLp X p μ :=
  h.hasLightTail.memLp p

private lemma HasLocallySubgaussianMGF.integral_le_zero [IsProbabilityMeasure μ]
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) : μ[X] ≤ 0 := by
  have hbound : ∀ u ∈ Ioo 0 u₀, μ[X] ≤ (ζ : ℝ) * u / 2 := by
    intro u hu
    have hu_abs : |u| ≤ u₀ := (abs_of_pos hu.1).symm ▸ hu.2.le
    have hjensen : Real.exp (u * μ[X]) ≤ mgf X μ u := by
      rw [mgf, ← integral_const_mul]
      exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (by simp) (h.integrable.const_mul u) (h.integrable_exp_mul hu_abs)
    have hle := Real.exp_le_exp.mp (hjensen.trans (h.mgf_le hu_abs))
    exact le_of_mul_le_mul_left (by convert hle using 1; ring) hu.1
  have htend : Tendsto (fun u : ℝ ↦ (ζ : ℝ) * u / 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ (ζ : ℝ) * u / 2) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT h.pos) hbound)

/-- On a probability space, every locally sub-Gaussian random variable has expectation zero. -/
theorem HasLocallySubgaussianMGF.integral_eq_zero [IsProbabilityMeasure μ]
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) : μ[X] = 0 := by
  have h1 : μ[X] ≤ 0 := h.integral_le_zero
  have h2 : μ[-X] ≤ 0 := h.neg.integral_le_zero
  simp only [Pi.neg_apply, integral_neg] at h2
  linarith

/-- Sum of two independent light-tailed random variables is light-tailed. -/
theorem HasLightTail.add_of_indepFun (hX : HasLightTail X μ) (hY : HasLightTail Y μ)
    (hindep : X ⟂ᵢ[μ] Y) : HasLightTail (fun ω ↦ X ω + Y ω) μ := by
  obtain ⟨uX, huX, hintX⟩ := hX
  obtain ⟨uY, huY, hintY⟩ := hY
  exact ⟨min uX uY, lt_min huX huY, fun u hu ↦
    hindep.integrable_exp_mul_add (hintX u (hu.trans (min_le_left uX uY)))
      (hintY u (hu.trans (min_le_right uX uY)))⟩

/-- Sum of two independent locally sub-Gaussian random variables with parameters `(ζX, uX)` and
`(ζY, uY)` is locally sub-Gaussian with parameter `ζX + ζY` and threshold `min uX uY`. -/
theorem HasLocallySubgaussianMGF.add_of_indepFun
    (hX : HasLocallySubgaussianMGF X ζ u₀ μ) {ζY : ℝ≥0} {uY : ℝ}
    (hY : HasLocallySubgaussianMGF Y ζY uY μ) (hindep : X ⟂ᵢ[μ] Y) :
    HasLocallySubgaussianMGF (fun ω ↦ X ω + Y ω) (ζ + ζY) (min u₀ uY) μ := by
  refine ⟨lt_min hX.pos hY.pos, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · exact hindep.integrable_exp_mul_add
      (hX.integrable_exp_mul (hu.trans (min_le_left u₀ uY)))
      (hY.integrable_exp_mul (hu.trans (min_le_right u₀ uY)))
  · change mgf (X + Y) μ u ≤ _
    rw [hindep.mgf_add
      (hX.integrable_exp_mul (hu.trans (min_le_left u₀ uY))).aestronglyMeasurable
      (hY.integrable_exp_mul (hu.trans (min_le_right u₀ uY))).aestronglyMeasurable]
    calc mgf X μ u * mgf Y μ u
        ≤ Real.exp ((ζ : ℝ) * u ^ 2 / 2) * Real.exp ((ζY : ℝ) * u ^ 2 / 2) :=
          mul_le_mul (hX.mgf_le (hu.trans (min_le_left u₀ uY)))
            (hY.mgf_le (hu.trans (min_le_right u₀ uY))) mgf_nonneg (Real.exp_nonneg _)
      _ = Real.exp (((ζ + ζY : ℝ≥0) : ℝ) * u ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma exists_uniform_lightTail_threshold {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, HasLightTail (X i) μ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ i ∈ s, ∀ u : ℝ, |u| ≤ u₀ → Integrable (fun ω ↦ Real.exp (u * X i ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | insert i s his ih =>
    obtain ⟨u₁, hu₁, hint₁⟩ := hX i (Finset.mem_insert_self i s)
    obtain ⟨u₂, hu₂, hint₂⟩ := ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)
    refine ⟨min u₁ u₂, lt_min hu₁ hu₂, fun j hj u hu ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hint₁ u (hu.trans (min_le_left u₁ u₂))
    · exact hint₂ j hj' u (hu.trans (min_le_right u₁ u₂))

/-- Finite sums of mutually independent light-tailed random variables have light tails. -/
theorem HasLightTail.sum_of_iIndepFun [IsProbabilityMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, HasLightTail (X i) μ) :
    HasLightTail (fun ω ↦ ∑ i ∈ s, X i ω) μ := by
  obtain ⟨u₀, hu₀, hint⟩ := exists_uniform_lightTail_threshold hX
  exact ⟨u₀, hu₀, fun u hu ↦
    h_indep.integrable_exp_mul_sum_of_aemeasurable (fun i hi ↦ (hX i hi).aemeasurable)
      fun i hi ↦ hint i hi u hu⟩

/-- Finite sums of mutually independent locally sub-Gaussian random variables with common threshold
`u₀ > 0` are locally sub-Gaussian with parameter `∑ i ∈ s, ζ i` and threshold `u₀`. -/
theorem HasLocallySubgaussianMGF.sum_of_iIndepFun [IsProbabilityMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ζ : ι → ℝ≥0} {u₀ : ℝ} (hu₀ : 0 < u₀)
    {s : Finset ι} (hX : ∀ i ∈ s, HasLocallySubgaussianMGF (X i) (ζ i) u₀ μ) :
    HasLocallySubgaussianMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, ζ i) u₀ μ := by
  have hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ := fun i hi ↦ (hX i hi).aemeasurable
  refine ⟨hu₀, fun u hu ↦ h_indep.integrable_exp_mul_sum_of_aemeasurable hX_meas
      fun i hi ↦ (hX i hi).integrable_exp_mul hu, fun u hu ↦ ?_⟩
  rw [h_indep.mgf_sum_of_aemeasurable hX_meas]
  calc ∏ i ∈ s, mgf (X i) μ u
      ≤ ∏ i ∈ s, Real.exp ((ζ i : ℝ) * u ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦ (hX i hi).mgf_le hu
    _ = Real.exp (((∑ i ∈ s, ζ i : ℝ≥0) : ℝ) * u ^ 2 / 2) := by
        rw [← Real.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul, Finset.sum_div]

/-- Finite nonempty sums of mutually independent locally sub-Gaussian random variables with
individual thresholds `u i > 0` are locally sub-Gaussian with parameter `∑ i ∈ s, ζ i` and
threshold `s.inf' hs u`. -/
theorem HasLocallySubgaussianMGF.sum_of_iIndepFun_nonempty [IsProbabilityMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ζ : ι → ℝ≥0} {u : ι → ℝ}
    {s : Finset ι} (hs : s.Nonempty)
    (hX : ∀ i ∈ s, HasLocallySubgaussianMGF (X i) (ζ i) (u i) μ) :
    HasLocallySubgaussianMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, ζ i) (s.inf' hs u) μ := by
  have hinf : 0 < s.inf' hs u := (Finset.lt_inf'_iff hs).mpr fun i hi ↦ (hX i hi).pos
  exact HasLocallySubgaussianMGF.sum_of_iIndepFun h_indep hinf fun i hi ↦
    (hX i hi).mono le_rfl hinf (Finset.inf'_le u hi)

/-- Every globally sub-Gaussian random variable is locally sub-Gaussian at every positive
threshold `u₀ > 0`. -/
theorem HasSubgaussianMGF.hasLocallySubgaussianMGF (h : HasSubgaussianMGF X ζ μ)
    {u₀ : ℝ} (hu₀ : 0 < u₀) : HasLocallySubgaussianMGF X ζ u₀ μ :=
  ⟨hu₀, fun u _ ↦ h.integrable_exp_mul u, fun u _ ↦ h.mgf_le u⟩

/-- Global sub-Gaussianity with parameter `ζ` is equivalent to local sub-Gaussianity with
parameter `ζ` at every positive threshold `u₀ > 0`. -/
theorem hasSubgaussianMGF_iff_forall_hasLocallySubgaussianMGF :
    HasSubgaussianMGF X ζ μ ↔ ∀ u₀ : ℝ, 0 < u₀ → HasLocallySubgaussianMGF X ζ u₀ μ := by
  refine ⟨fun h _ hu₀ ↦ h.hasLocallySubgaussianMGF hu₀, fun h ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · exact (h (|t| + 1) (by positivity)).integrable_exp_mul (by linarith)
  · exact (h (|t| + 1) (by positivity)).mgf_le (by linarith)

end BasicAPI

/-! ### 2. Chareka–Chareka–Kennedy second-derivative Taylor MGF criterion -/

section TaylorCriterion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- **Second-derivative Taylor MGF bound**: on a probability space, if `X` has expectation zero,
`[-u₀, u₀] ⊆ interior (integrableExpSet X μ)` with `0 < u₀`, and the second derivative of `mgf X μ`
is bounded above by `ζ` on `[-u₀, u₀]`, then `HasLocallySubgaussianMGF X ζ u₀ μ`. -/
theorem hasLocallySubgaussianMGF_of_iteratedDeriv_two_le [IsProbabilityMeasure μ]
    {ζ : ℝ≥0} {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hsub : Set.Icc (-u₀) u₀ ⊆ interior (integrableExpSet X μ))
    (hmean : μ[X] = 0)
    (hderiv2 : ∀ u ∈ Set.Icc (-u₀) u₀, iteratedDeriv 2 (mgf X μ) u ≤ (ζ : ℝ)) :
    HasLocallySubgaussianMGF X ζ u₀ μ := by
  refine ⟨hu₀, fun u hu ↦ interior_subset (hsub (abs_le.mp hu)), fun u hu ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu_ne
  · simp
  have h0Icc : (0 : ℝ) ∈ Set.Icc (-u₀) u₀ := ⟨by linarith, hu₀.le⟩
  have huIcc : u ∈ Set.Icc (-u₀) u₀ := abs_le.mp hu
  have huIcc_sub : uIcc 0 u ⊆ Set.Icc (-u₀) u₀ := uIcc_subset_Icc h0Icc huIcc
  have hcont : ContDiffOn ℝ (1 + 1 : ℕ) (mgf X μ) (uIcc 0 u) :=
    (analyticOnNhd_mgf.mono (huIcc_sub.trans hsub)).contDiffOn_of_completeSpace
  obtain ⟨x', hx', hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hu_ne) hcont
  have htaylor : taylorWithinEval (mgf X μ) 1 (uIcc 0 u) 0 u = 1 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, mgf_zero,
      (differentiableAt_mgf (hsub h0Icc)).derivWithin
        (uniqueDiffOn_uIcc (Ne.symm hu_ne) 0 left_mem_uIcc),
      deriv_mgf_zero (hsub h0Icc), hmean, smul_zero, add_zero]
  rw [htaylor, sub_eq_iff_eq_add] at hrem
  have hx'Icc : x' ∈ Set.Icc (-u₀) u₀ := huIcc_sub (Ioo_subset_Icc_self hx')
  have hd2 : iteratedDeriv 2 (mgf X μ) x' ≤ (ζ : ℝ) := hderiv2 x' hx'Icc
  have hle_poly : mgf X μ u ≤ 1 + (ζ : ℝ) * u ^ 2 / 2 := by
    rw [hrem, sub_zero]
    norm_num [Nat.factorial]
    have hsq : 0 ≤ u ^ 2 / 2 := by positivity
    calc iteratedDeriv 2 (mgf X μ) x' * u ^ 2 / 2 + 1
        = iteratedDeriv 2 (mgf X μ) x' * (u ^ 2 / 2) + 1 := by ring
      _ ≤ (ζ : ℝ) * (u ^ 2 / 2) + 1 := by gcongr
      _ = 1 + (ζ : ℝ) * u ^ 2 / 2 := by ring
  exact hle_poly.trans (by linarith [Real.add_one_le_exp ((ζ : ℝ) * u ^ 2 / 2)])

/-- **Centered light-tailed variables are locally sub-Gaussian**: on a probability space, every
light-tailed random variable `X` has a centered version `X - μ[X]` satisfying
`HasLocallySubgaussianMGF` with some strictly positive parameter `ζ > 0` and radius `u₀ > 0`. -/
theorem exists_hasLocallySubgaussianMGF_of_hasLightTail [IsProbabilityMeasure μ]
    (h : HasLightTail X μ) :
    ∃ ζ : ℝ≥0, ∃ u₀ : ℝ, 0 < ζ ∧
      HasLocallySubgaussianMGF (fun ω ↦ X ω - μ[X]) ζ u₀ μ := by
  set Y : Ω → ℝ := fun ω ↦ X ω - μ[X]
  obtain ⟨u₁, hu₁, hintY⟩ := h.sub_const μ[X]
  set r : ℝ := u₁ / 2
  have hr : 0 < r := half_pos hu₁
  have hIoo_sub : Ioo (-u₁) u₁ ⊆ interior (integrableExpSet Y μ) :=
    interior_maximal (fun u hu ↦ hintY u (abs_lt.mpr hu).le) isOpen_Ioo
  have hsub : Set.Icc (-r) r ⊆ interior (integrableExpSet Y μ) :=
    (Icc_subset_Ioo (by dsimp only [r]; linarith) (by dsimp only [r]; linarith)).trans hIoo_sub
  have hmeanY : μ[Y] = 0 := by
    dsimp only [Y]
    rw [integral_sub h.integrable (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hcont : ContinuousOn (iteratedDeriv 2 (mgf Y μ)) (Set.Icc (-r) r) :=
    (analyticOnNhd_iteratedDeriv_mgf (X := Y) (μ := μ) 2).continuousOn.mono hsub
  obtain ⟨u_max, _, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hcont
  set M : ℝ := iteratedDeriv 2 (mgf Y μ) u_max
  refine ⟨Real.toNNReal M + 1, r, by positivity,
    hasLocallySubgaussianMGF_of_iteratedDeriv_two_le hr hsub hmeanY fun u hu ↦ ?_⟩
  have h1 : iteratedDeriv 2 (mgf Y μ) u ≤ M := hu_max hu
  have h2 : M ≤ (Real.toNNReal M : ℝ) := Real.le_coe_toNNReal M
  push_cast
  linarith

end TaylorCriterion

/-! ### 3. Locally sub-Gaussian tail bounds and sample-mean concentration -/

section TailBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {ζ : ℝ≥0} {u₀ : ℝ}

private lemma measureReal_ge_le_exp_subgaussian_tilt
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) (ε : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ u₀) :
    μ.real {ω | ε ≤ X ω} ≤ Real.exp (-u * ε + (ζ : ℝ) * u ^ 2 / 2) := by
  let _ := h.isFiniteMeasure
  have hu_abs : |u| ≤ u₀ := (abs_of_nonneg hu0).symm ▸ hu
  refine (measure_ge_le_exp_mul_mgf ε hu0 (h.integrable_exp_mul hu_abs)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.mgf_le hu_abs) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]

/-- **Sub-Gaussian regime tail bound**: for `0 < ε < ζ * u₀`,
`μ.real {ω | ε ≤ X ω} ≤ exp (-ε ^ 2 / (2 * ζ))`. -/
theorem HasLocallySubgaussianMGF.measureReal_ge_le_of_lt
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) {ε : ℝ} (hε : 0 < ε) (hlt : ε < (ζ : ℝ) * u₀) :
    μ.real {ω | ε ≤ X ω} ≤ Real.exp (-ε ^ 2 / (2 * (ζ : ℝ))) := by
  have hζ_pos : (0 : ℝ) < ζ := by
    by_contra! hζ0
    have hζ_eq : (ζ : ℝ) = 0 := le_antisymm hζ0 ζ.coe_nonneg
    rw [hζ_eq, zero_mul] at hlt
    linarith
  set u : ℝ := ε / (ζ : ℝ)
  have hu0 : 0 ≤ u := div_nonneg hε.le hζ_pos.le
  have hu : u ≤ u₀ := ((div_lt_iff₀ hζ_pos).mpr (hlt.trans_eq (mul_comm _ _))).le
  refine (measureReal_ge_le_exp_subgaussian_tilt h ε hu0 hu).trans_eq ?_
  congr 1
  dsimp only [u]
  field_simp
  ring

/-- **Sub-exponential (boundary tilt) tail bound**: for `ζ * u₀ ≤ ε`,
`μ.real {ω | ε ≤ X ω} ≤ exp (-u₀ * ε / 2)`. -/
theorem HasLocallySubgaussianMGF.measureReal_ge_le_of_le
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) {ε : ℝ} (hle : (ζ : ℝ) * u₀ ≤ ε) :
    μ.real {ω | ε ≤ X ω} ≤ Real.exp (-u₀ * ε / 2) := by
  refine (measureReal_ge_le_exp_subgaussian_tilt h ε h.pos.le le_rfl).trans
    (Real.exp_le_exp.mpr ?_)
  have hmul : (ζ : ℝ) * u₀ ^ 2 ≤ u₀ * ε := by
    calc (ζ : ℝ) * u₀ ^ 2 = ((ζ : ℝ) * u₀) * u₀ := by ring
      _ ≤ ε * u₀ := mul_le_mul_of_nonneg_right hle h.pos.le
      _ = u₀ * ε := mul_comm _ _
  linarith

/-- **Locally sub-Gaussian upper-tail inequality**: for `0 < ε`,
`μ.real {ω | ε ≤ X ω} ≤ if ε < ζ * u₀ then exp (-ε ^ 2 / (2 * ζ)) else exp (-u₀ * ε / 2)`. -/
theorem HasLocallySubgaussianMGF.measureReal_ge_le
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ X ω} ≤
      if ε < (ζ : ℝ) * u₀ then Real.exp (-ε ^ 2 / (2 * (ζ : ℝ)))
      else Real.exp (-u₀ * ε / 2) := by
  split_ifs with hlt
  · exact h.measureReal_ge_le_of_lt hε hlt
  · exact h.measureReal_ge_le_of_le (not_lt.mp hlt)

/-- **Locally sub-Gaussian lower-tail inequality**: for `0 < ε`,
`μ.real {ω | X ω ≤ -ε} ≤ if ε < ζ * u₀ then exp (-ε ^ 2 / (2 * ζ)) else exp (-u₀ * ε / 2)`. -/
theorem HasLocallySubgaussianMGF.measureReal_le_neg_le
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | X ω ≤ -ε} ≤
      if ε < (ζ : ℝ) * u₀ then Real.exp (-ε ^ 2 / (2 * (ζ : ℝ)))
      else Real.exp (-u₀ * ε / 2) := by
  have hset : {ω | X ω ≤ -ε} = {ω | ε ≤ (-X) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, le_neg]
  rw [hset]
  exact h.neg.measureReal_ge_le hε

/-- **Locally sub-Gaussian two-sided tail inequality**: for `0 < ε`,
`μ.real {ω | ε ≤ |X ω|} ≤ 2 * if ε < ζ * u₀ then exp (-ε ^ 2 / (2 * ζ)) else exp (-u₀ * ε / 2)`. -/
theorem HasLocallySubgaussianMGF.measureReal_abs_ge_le
    (h : HasLocallySubgaussianMGF X ζ u₀ μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |X ω|} ≤
      2 * if ε < (ζ : ℝ) * u₀ then Real.exp (-ε ^ 2 / (2 * (ζ : ℝ)))
        else Real.exp (-u₀ * ε / 2) :=
  (TauCeti.measureReal_le_abs_le_add).trans
    ((add_le_add (h.measureReal_ge_le hε) (h.neg.measureReal_ge_le hε)).trans_eq (by ring))

/-- Centered sample mean of `t ≥ 1` independent locally sub-Gaussian random variables satisfies
`HasLocallySubgaussianMGF` with scaled parameter `‖(t : ℝ)⁻¹‖₊ ^ 2 * (t • ζ)` and expanded
threshold `u₀ / |(t : ℝ)⁻¹|`. -/
theorem iIndepFun.hasLocallySubgaussianMGF_sum_div_sub [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ) {θ : ℝ} {ζ : ℝ≥0} {u₀ : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hX : ∀ k < t, HasLocallySubgaussianMGF (fun ω ↦ X k ω - θ) ζ u₀ μ) :
    HasLocallySubgaussianMGF (fun ω ↦ (∑ k ∈ Finset.range t, X k ω) / (t : ℝ) - θ)
      (‖(t : ℝ)⁻¹‖₊ ^ 2 * (t • ζ)) (u₀ / |(t : ℝ)⁻¹|) μ := by
  have hu₀ : 0 < u₀ := (hX 0 (by omega)).pos
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_indep_sub : iIndepFun (fun k ω ↦ X k ω - θ) μ :=
    h_indep.comp (fun _ x ↦ x - θ) (fun _ ↦ measurable_id.sub_const θ)
  have hsum : HasLocallySubgaussianMGF (fun ω ↦ ∑ k ∈ Finset.range t, (X k ω - θ))
      (∑ _ ∈ Finset.range t, ζ) u₀ μ :=
    HasLocallySubgaussianMGF.sum_of_iIndepFun h_indep_sub hu₀
      (s := Finset.range t) fun k hk ↦ hX k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range] at hsum
  have hscaled := hsum.const_mul (a := (t : ℝ)⁻¹) (inv_ne_zero ht_ne)
  refine hscaled.congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private lemma sampleMean_tail_rhs_eq (ζ : ℝ≥0) (u₀ ε : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (if ε < ((‖(t : ℝ)⁻¹‖₊ ^ 2 * (t • ζ) : ℝ≥0) : ℝ) * (u₀ / |(t : ℝ)⁻¹|)
      then Real.exp (-ε ^ 2 / (2 * ((‖(t : ℝ)⁻¹‖₊ ^ 2 * (t • ζ) : ℝ≥0) : ℝ)))
      else Real.exp (-(u₀ / |(t : ℝ)⁻¹|) * ε / 2)) =
    (if ε < (ζ : ℝ) * u₀ then Real.exp (-(t : ℝ) / (2 * (ζ : ℝ)) * ε ^ 2)
      else Real.exp (-(t : ℝ) * u₀ / 2 * ε)) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hnorm : (‖(t : ℝ)⁻¹‖₊ : ℝ) = (t : ℝ)⁻¹ := by simp
  have habs : |(t : ℝ)⁻¹| = (t : ℝ)⁻¹ := abs_of_pos (inv_pos.mpr ht_pos)
  have hthresh : ((‖(t : ℝ)⁻¹‖₊ ^ 2 * (t • ζ) : ℝ≥0) : ℝ) * (u₀ / |(t : ℝ)⁻¹|) =
      (ζ : ℝ) * u₀ := by
    push_cast [hnorm, habs, nsmul_eq_mul]
    field_simp
  have hexp1 : -ε ^ 2 / (2 * ((‖(t : ℝ)⁻¹‖₊ ^ 2 * (t • ζ) : ℝ≥0) : ℝ)) =
      -(t : ℝ) / (2 * (ζ : ℝ)) * ε ^ 2 := by
    push_cast [hnorm, nsmul_eq_mul]
    by_cases hζ0 : (ζ : ℝ) = 0
    · simp [hζ0]
    · field_simp
  have hexp2 : -(u₀ / |(t : ℝ)⁻¹|) * ε / 2 = -(t : ℝ) * u₀ / 2 * ε := by
    rw [habs]
    field_simp
  rw [hthresh, hexp1, hexp2]

/-- **Sample-mean upper-tail concentration** for independent locally sub-Gaussian random
variables. -/
theorem iIndepFun.measureReal_sum_div_sub_ge_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ) {θ : ℝ} {ζ : ℝ≥0} {u₀ : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hX : ∀ k < t, HasLocallySubgaussianMGF (fun ω ↦ X k ω - θ) ζ u₀ μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ (∑ k ∈ Finset.range t, X k ω) / (t : ℝ) - θ} ≤
      if ε < (ζ : ℝ) * u₀ then Real.exp (-(t : ℝ) / (2 * (ζ : ℝ)) * ε ^ 2)
      else Real.exp (-(t : ℝ) * u₀ / 2 * ε) :=
  ((h_indep.hasLocallySubgaussianMGF_sum_div_sub ht hX).measureReal_ge_le hε).trans_eq
    (sampleMean_tail_rhs_eq ζ u₀ ε ht)

/-- **Sample-mean lower-tail concentration** for independent locally sub-Gaussian random
variables. -/
theorem iIndepFun.measureReal_sum_div_sub_le_neg_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ) {θ : ℝ} {ζ : ℝ≥0} {u₀ : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hX : ∀ k < t, HasLocallySubgaussianMGF (fun ω ↦ X k ω - θ) ζ u₀ μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | (∑ k ∈ Finset.range t, X k ω) / (t : ℝ) - θ ≤ -ε} ≤
      if ε < (ζ : ℝ) * u₀ then Real.exp (-(t : ℝ) / (2 * (ζ : ℝ)) * ε ^ 2)
      else Real.exp (-(t : ℝ) * u₀ / 2 * ε) :=
  ((h_indep.hasLocallySubgaussianMGF_sum_div_sub ht hX).measureReal_le_neg_le hε).trans_eq
    (sampleMean_tail_rhs_eq ζ u₀ ε ht)

/-- **Sample-mean two-sided concentration** for independent locally sub-Gaussian random
variables. -/
theorem iIndepFun.measureReal_abs_sum_div_sub_ge_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ) {θ : ℝ} {ζ : ℝ≥0} {u₀ : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hX : ∀ k < t, HasLocallySubgaussianMGF (fun ω ↦ X k ω - θ) ζ u₀ μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |(∑ k ∈ Finset.range t, X k ω) / (t : ℝ) - θ|} ≤
      2 * if ε < (ζ : ℝ) * u₀ then Real.exp (-(t : ℝ) / (2 * (ζ : ℝ)) * ε ^ 2)
        else Real.exp (-(t : ℝ) * u₀ / 2 * ε) := by
  have h := (h_indep.hasLocallySubgaussianMGF_sum_div_sub ht hX).measureReal_abs_ge_le hε
  rwa [sampleMean_tail_rhs_eq ζ u₀ ε ht] at h

end TailBounds

/-! ### 4. Non-vacuity and threshold-sharpness witnesses via the Laplace law -/

section Witnesses

private lemma hasLocallySubgaussianMGF_id_laplaceMeasure_zero_one :
    HasLocallySubgaussianMGF id 4 (1 / 2) (TauCeti.Probability.laplaceMeasure 0 1) := by
  refine ⟨by norm_num, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hu_Ioo : u ∈ Set.Ioo (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹ := by
      rcases abs_le.mp hu with ⟨h1, h2⟩
      simp only [inv_one, Set.mem_Ioo]
      constructor <;> linarith
    simpa only [id_eq] using
      (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff zero_lt_one 0 u).mpr hu_Ioo
  · have hu_Ioo : u ∈ Set.Ioo (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹ := by
      rcases abs_le.mp hu with ⟨h1, h2⟩
      simp only [inv_one, Set.mem_Ioo]
      constructor <;> linarith
    rw [TauCeti.Probability.mgf_id_laplaceMeasure 0 hu_Ioo, zero_mul, Real.exp_zero, one_pow,
      one_mul]
    have hu_sq : u ^ 2 ≤ 1 / 4 := by
      have : |u| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
      simpa only [sq_abs] using this.trans_eq (by norm_num)
    have hden : 0 < 1 - u ^ 2 := by linarith
    have h1 : 1 / (1 - u ^ 2) = 1 + u ^ 2 / (1 - u ^ 2) := by
      field_simp
      ring
    have h2 : u ^ 2 / (1 - u ^ 2) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg u]
    rw [h1]
    refine (add_le_add_right h2 1).trans ?_
    simpa [add_comm] using
      (Real.add_one_le_exp (2 * u ^ 2)).trans_eq (by congr 1; ring)

private lemma not_hasLocallySubgaussianMGF_id_two_half_laplaceMeasure_zero_one :
    ¬ HasLocallySubgaussianMGF id 2 (1 / 2) (TauCeti.Probability.laplaceMeasure 0 1) := by
  intro hloc
  have hu_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹ := by
    simp only [inv_one, Set.mem_Ioo]
    constructor <;> norm_num
  have hmgf := hloc.mgf_le (u := 1 / 2) (by norm_num)
  rw [TauCeti.Probability.mgf_id_laplaceMeasure 0 hu_Ioo] at hmgf
  have hval : (4 / 3 : ℝ) ≤ Real.exp (1 / 4) := by
    convert hmgf using 1 <;> norm_num
  have hexp_neg : (3 / 4 : ℝ) < Real.exp (-1 / 4) := by
    have hlt := Real.add_one_lt_exp (show (-1 / 4 : ℝ) ≠ 0 by norm_num)
    linarith
  have hexp_lt : Real.exp (1 / 4) < 4 / 3 := by
    have hpos : (0 : ℝ) < Real.exp (1 / 4) := Real.exp_pos _
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg] at hexp_neg
    have hmul : (3 / 4 : ℝ) * Real.exp (1 / 4) < 1 := by
      calc (3 / 4 : ℝ) * Real.exp (1 / 4)
          < (Real.exp (1 / 4))⁻¹ * Real.exp (1 / 4) := mul_lt_mul_of_pos_right hexp_neg hpos
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  linarith

private lemma not_hasSubgaussianMGF_id_laplaceMeasure_zero_one (σ : ℝ≥0) :
    ¬ HasSubgaussianMGF id σ (TauCeti.Probability.laplaceMeasure 0 1) := by
  intro hsub
  have hint : Integrable (fun x : ℝ ↦ Real.exp (1 * x))
      (TauCeti.Probability.laplaceMeasure 0 1) :=
    hsub.integrable_exp_mul 1
  have hmem := (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff zero_lt_one 0 1).mp hint
  simp only [inv_one, Set.mem_Ioo, lt_self_iff_false, and_false] at hmem

/-- **Non-vacuity and strict separation witness**: on the nontrivial measurable space `ℝ`, the
standard Laplace law `laplaceMeasure 0 1` is a probability measure whose identity coordinate is
locally sub-Gaussian (`HasLocallySubgaussianMGF id 4 (1 / 2)`) yet fails global
`HasSubgaussianMGF id σ` for every `σ : ℝ≥0`. -/
theorem exists_nontrivial_hasLocallySubgaussianMGF_and_not_hasSubgaussianMGF :
    ∃ μ : Measure ℝ, Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧
      HasLocallySubgaussianMGF id 4 (1 / 2) μ ∧
      ∀ σ : ℝ≥0, ¬ HasSubgaussianMGF id σ μ :=
  ⟨TauCeti.Probability.laplaceMeasure 0 1, inferInstance,
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0,
    hasLocallySubgaussianMGF_id_laplaceMeasure_zero_one,
    not_hasSubgaussianMGF_id_laplaceMeasure_zero_one⟩

/-- **Threshold-sharpness witness**: on `ℝ`, the standard Laplace law `laplaceMeasure 0 1` fails
`HasLocallySubgaussianMGF id ζ 1` for every `ζ : ℝ≥0`, because `1` lies at the boundary of its
exponential-integrability interval `(-1, 1)`. -/
theorem exists_nontrivial_not_hasLocallySubgaussianMGF_at_threshold :
    ∃ μ : Measure ℝ, Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧
      ∀ ζ : ℝ≥0, ¬ HasLocallySubgaussianMGF id ζ 1 μ := by
  refine ⟨TauCeti.Probability.laplaceMeasure 0 1, inferInstance,
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0, fun ζ hloc ↦ ?_⟩
  have hint : Integrable (fun x : ℝ ↦ Real.exp (1 * x))
      (TauCeti.Probability.laplaceMeasure 0 1) :=
    hloc.integrable_exp_mul (u := 1) (by simp)
  have hmem := (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff zero_lt_one 0 1).mp hint
  simp only [inv_one, Set.mem_Ioo, lt_self_iff_false, and_false] at hmem

end Witnesses

end ProbabilityTheory
