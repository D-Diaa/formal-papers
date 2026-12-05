module

public import PaperLib.Statistics.Nonparametric.LocalPolynomialRegression
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.SubgaussianMomentClass
import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Local Polynomial Estimator Concentration Under Uniform Sub-Gaussian Noise

Uniform conditional sub-Gaussian tail-to-MGF conversion, clipped local polynomial regression
estimators, Gram matrix eigenvalue concentration, unconditional Taylor monomial expansion,
bias concentration, and finite-sample exponential concentration under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology Matrix PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Uniform Conditional Sub-Gaussian Tails and MGF Conversion -/

section SubgaussianTail

/-- A joint Borel probability measure `P` on `α × ℝ` has a uniform conditional sub-Gaussian
tail with parameters `(c₁, c₂)` if `0 < c₁`, `0 < c₂`, `Prod.snd` is `P`-integrable, and
`(P.map Prod.fst)`-almost surely `ℙ(|Y| ≥ t | X = x) ≤ c₁ * exp (-c₂ * t ^ 2)` for `t > 0`. -/
def HasUniformCondSubgaussianTail {α : Type*} [MeasurableSpace α] (c₁ c₂ : ℝ)
    (P : Measure (α × ℝ)) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ IsProbabilityMeasure P ∧ Integrable Prod.snd P ∧
    ∀ [IsProbabilityMeasure P], ∀ᵐ x ∂(P.map Prod.fst), ∀ t : ℝ, 0 < t →
      (condDistrib Prod.snd Prod.fst P x).real {y | t ≤ |y|} ≤ c₁ * Real.exp (-c₂ * t ^ 2)

theorem hasUniformCondSubgaussianTail_def {α : Type*} [MeasurableSpace α] (c₁ c₂ : ℝ)
    (P : Measure (α × ℝ)) : HasUniformCondSubgaussianTail c₁ c₂ P = (0 < c₁ ∧ 0 < c₂ ∧
      IsProbabilityMeasure P ∧ Integrable Prod.snd P ∧ ∀ [IsProbabilityMeasure P],
        ∀ᵐ x ∂(P.map Prod.fst), ∀ t : ℝ, 0 < t → (condDistrib Prod.snd Prod.fst P x).real
          {y | t ≤ |y|} ≤ c₁ * Real.exp (-c₂ * t ^ 2)) := by rfl

@[simp, grind =] theorem hasUniformCondSubgaussianTail_iff {α : Type*} [MeasurableSpace α]
    (c₁ c₂ : ℝ) (P : Measure (α × ℝ)) : HasUniformCondSubgaussianTail c₁ c₂ P ↔
      0 < c₁ ∧ 0 < c₂ ∧ IsProbabilityMeasure P ∧ Integrable Prod.snd P ∧
        ∀ [IsProbabilityMeasure P], ∀ᵐ x ∂(P.map Prod.fst), ∀ t : ℝ, 0 < t →
          (condDistrib Prod.snd Prod.fst P x).real {y | t ≤ |y|} ≤
            c₁ * Real.exp (-c₂ * t ^ 2) := Iff.rfl

theorem HasUniformCondSubgaussianTail.isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {c₁ c₂ : ℝ} {P : Measure (α × ℝ)} (hP : HasUniformCondSubgaussianTail c₁ c₂ P) :
    IsProbabilityMeasure P := hP.2.2.1

theorem HasUniformCondSubgaussianTail.integrable_snd {α : Type*} [MeasurableSpace α]
    {c₁ c₂ : ℝ} {P : Measure (α × ℝ)} (hP : HasUniformCondSubgaussianTail c₁ c₂ P) :
    Integrable Prod.snd P := hP.2.2.2.1

/-- Canonical first-moment envelope `c₁ * √π / (2 * √c₂)` for tail `c₁ * exp (-c₂ * t ^ 2)`. -/
def subgaussianTailMeanBound (c₁ c₂ : ℝ) : ℝ := c₁ * Real.sqrt Real.pi / (2 * Real.sqrt c₂)

theorem subgaussianTailMeanBound_def (c₁ c₂ : ℝ) :
    subgaussianTailMeanBound c₁ c₂ = c₁ * Real.sqrt Real.pi / (2 * Real.sqrt c₂) := by rfl

theorem subgaussianTailMeanBound_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < subgaussianTailMeanBound c₁ c₂ := by rw [subgaussianTailMeanBound_def]; positivity

/-- Canonical variance proxy `128 * (max 1 c₁) ^ 2 / c₂` as an `ℝ≥0` parameter. -/
def subgaussianTailVarProxy (c₁ c₂ : ℝ) : ℝ≥0 := Real.toNNReal (128 * (max 1 c₁) ^ 2 / c₂)

theorem subgaussianTailVarProxy_def (c₁ c₂ : ℝ) :
    subgaussianTailVarProxy c₁ c₂ = Real.toNNReal (128 * (max 1 c₁) ^ 2 / c₂) := by rfl

theorem subgaussianTailVarProxy_pos (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    0 < subgaussianTailVarProxy c₁ c₂ := by
  rw [subgaussianTailVarProxy_def, Real.toNNReal_pos]; have := le_max_left (1 : ℝ) c₁; positivity

private lemma nat_factorial_le_pow_pred_aux : ∀ m : ℕ, 1 ≤ m → m.factorial ≤ m ^ (m - 1)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp
  | k + 2, _ => (Nat.factorial_succ (k + 1)).trans_le <| (Nat.mul_le_mul_left (k + 2)
      (nat_factorial_le_pow_pred_aux (k + 1) (by omega))).trans <| (Nat.mul_le_mul_left (k + 2)
        (Nat.pow_le_pow_left (by omega) k)).trans_eq (pow_succ' (k + 2) k).symm

private lemma gamma_half_add_one_le_rpow {p : ℝ} (hp : 2 < p) :
    Real.Gamma (p / 2 + 1) ≤ p ^ (p / 2) := by
  set m : ℕ := ⌈p / 2⌉₊
  have hm2 : 2 ≤ m := Nat.succ_le_of_lt
    (Nat.one_lt_cast.mp ((by linarith : (1 : ℝ) < p / 2).trans_le (Nat.le_ceil _)))
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ (m - 1) := by
    exact_mod_cast nat_factorial_le_pow_pred_aux m (by omega)
  have hmp : (m : ℝ) ≤ p := (Nat.ceil_lt_add_one (by positivity : 0 ≤ p / 2)).le.trans (by linarith)
  have h3 : p ^ (m - 1) ≤ p ^ (p / 2) := by
    rw [← Real.rpow_natCast]; refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ p / 2)]
  exact (Real.Gamma_strictMonoOn_Ici.monotoneOn (by change (2 : ℝ) ≤ p / 2 + 1; linarith)
    (by change (2 : ℝ) ≤ (m : ℝ) + 1; exact_mod_cast (by omega : 2 ≤ m + 1))
    (by linarith [Nat.le_ceil (p / 2)])).trans <| (Real.Gamma_nat_eq_factorial m).trans_le
      (h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg m) hmp _).trans h3))

private lemma tail_abs_rpow_integrable_and_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c₁ c₂ p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (htail : ∀ t : ℝ, 0 < t → ν.real {y | t ≤ |y|} ≤ c₁ * Real.exp (-c₂ * t ^ 2)) :
    Integrable (fun y : ℝ ↦ |y| ^ p) ν ∧
      ∫ y : ℝ, |y| ^ p ∂ν ≤ c₁ * Real.Gamma (p / 2 + 1) * c₂ ^ (-p / 2) := by
  have hGamma_eq : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-c₂ * t ^ 2) =
      c₂ ^ (-p / 2) * (1 / 2) * Real.Gamma (p / 2) := by
    simpa [Real.rpow_two, show (p - 1 + 1) / 2 = p / 2 by ring,
      show -(p - 1 + 1) / 2 = -p / 2 by ring] using
      integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p - 1) (b := c₂) two_pos (by linarith) hc₂
  have hrec : p * Real.Gamma (p / 2) = 2 * Real.Gamma (p / 2 + 1) := by
    rw [Real.Gamma_add_one (by positivity)]; ring
  have hrhs_pos : 0 < c₁ * Real.Gamma (p / 2 + 1) * c₂ ^ (-p / 2) := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < p / 2 + 1); positivity
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-c₂ * t ^ 2))
      (Ioi (0 : ℝ)) volume := by
    by_contra hnot; rw [integral_undef hnot] at hGamma_eq
    have := Real.Gamma_pos_of_pos (half_pos hp)
    linarith [show 0 < c₂ ^ (-p / 2) * (1 / 2) * Real.Gamma (p / 2) by positivity]
  have hmeas_abs : AEMeasurable (fun y : ℝ ↦ |y|) ν := continuous_abs.measurable.aemeasurable
  have hlint_le : ∫⁻ y : ℝ, ENNReal.ofReal (|y| ^ p) ∂ν ≤
      ENNReal.ofReal (c₁ * Real.Gamma (p / 2 + 1) * c₂ ^ (-p / 2)) := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul ν (ae_of_all ν fun _ ↦ abs_nonneg _) hmeas_abs hp]
    calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ν {y | t ≤ |y|} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (c₁ * (t ^ (p - 1) * Real.exp (-c₂ * t ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_)
            zero_le
          have hm : ν {y | t ≤ |y|} ≤ ENNReal.ofReal (c₁ * Real.exp (-c₂ * t ^ 2)) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
            exact ENNReal.ofReal_le_ofReal (htail t ht)
          exact (mul_le_mul_left hm _).trans_eq (by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
      _ = ENNReal.ofReal (c₁ * Real.Gamma (p / 2 + 1) * c₂ ^ (-p / 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_rhs.const_mul c₁) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact mul_nonneg hc₁.le (mul_nonneg (Real.rpow_nonneg ht.le _)
                (Real.exp_nonneg _))), integral_const_mul, ← ENNReal.ofReal_mul hp.le, hGamma_eq]
          congr 1; rw [show p * (c₁ * (c₂ ^ (-p / 2) * (1 / 2) * Real.Gamma (p / 2))) =
            c₁ * (1 / 2) * (p * Real.Gamma (p / 2)) * c₂ ^ (-p / 2) by ring, hrec]; ring
  refine ⟨⟨(hmeas_abs.pow_const p).aestronglyMeasurable,
    ((by simpa [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p)] using hlint_le :
      ∫⁻ y : ℝ, ‖|y| ^ p‖ₑ ∂ν ≤ _).trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all ν fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (hmeas_abs.pow_const p).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hrhs_pos.le hlint_le

/-- If a probability measure `ν` on `ℝ` satisfies `ν.real {y | t ≤ |y|} ≤ c₁ * exp (-c₂ * t ^ 2)`
for all `t > 0`, then `id` is `ν`-integrable and `|∫ y, y ∂ν| ≤ subgaussianTailMeanBound c₁ c₂`. -/
theorem subgaussian_mean_bound {ν : Measure ℝ} [IsProbabilityMeasure ν] {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (htail : ∀ t : ℝ, 0 < t → ν.real {y | t ≤ |y|} ≤ c₁ * Real.exp (-c₂ * t ^ 2)) :
    Integrable id ν ∧ |∫ y : ℝ, y ∂ν| ≤ subgaussianTailMeanBound c₁ c₂ := by
  have h1 := tail_abs_rpow_integrable_and_le hc₁ hc₂ one_pos htail
  have hle := h1.2; simp only [Real.rpow_one] at hle
  refine ⟨Integrable.mono' h1.1 aestronglyMeasurable_id (ae_of_all ν fun _ ↦ by
    simp [Real.norm_eq_abs]), abs_integral_le_integral_abs.trans (hle.trans_eq ?_)⟩
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show c₂ ^ (-(1 : ℝ) / 2) = (Real.sqrt c₂)⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc₂.le]; congr 1; ring, subgaussianTailMeanBound_def]
  ring

private lemma eLpNorm_id_ofReal_eq {ν : Measure ℝ} {q : ℝ} (hq : 0 < q)
    (hm : MemLp id (ENNReal.ofReal q) ν) (hi : Integrable (fun y : ℝ ↦ |y| ^ q) ν) :
    eLpNorm id (ENNReal.ofReal q) ν = ENNReal.ofReal ((∫ y : ℝ, |y| ^ q ∂ν) ^ (1 / q)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
    show ∫⁻ y : ℝ, ‖id y‖ₑ ^ q ∂ν = ENNReal.ofReal (∫ y : ℝ, |y| ^ q ∂ν) from by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all ν fun _ ↦ by positivity)]
      exact lintegral_congr fun y ↦ by
        rw [id_eq, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le],
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]

private lemma isSubgaussianMomentBounded_of_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (htail : ∀ t : ℝ, 0 < t → ν.real {y | t ≤ |y|} ≤ c₁ * Real.exp (-c₂ * t ^ 2)) :
    IsSubgaussianMomentBounded id ν (max 1 c₁ / Real.sqrt c₂) := by
  set M := max 1 c₁; have hsqrt_c2 : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have hmem_fn {q : ℝ} (hq : 0 < q) (hi : Integrable (fun y : ℝ ↦ |y| ^ q) ν) :
      MemLp id (ENNReal.ofReal q) ν := by
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]; simpa [id_eq, Real.norm_eq_abs] using hi
  rw [isSubgaussianMomentBounded_iff]; refine ⟨by positivity, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_int := (tail_abs_rpow_integrable_and_le hc₁ hc₂ hp_pos htail).1
  have hmem := hmem_fn hp_pos hp_int; refine ⟨hmem, ?_⟩
  by_cases hp2 : p ≤ 2
  · have h2 := tail_abs_rpow_integrable_and_le hc₁ hc₂ two_pos htail
    have h2_bd : ∫ y : ℝ, |y| ^ (2 : ℝ) ∂ν ≤ c₁ / c₂ := h2.2.trans_eq <| by
      rw [show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, mul_one,
        show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
    have h2_root : (∫ y : ℝ, |y| ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) ≤ M / Real.sqrt c₂ := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt h2_bd).trans (by
        rw [Real.sqrt_div hc₁.le]; exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr
          ⟨by positivity, by nlinarith [le_max_left 1 c₁, le_max_right 1 c₁]⟩) hsqrt_c2.le)
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (f := id) (μ := ν) (ENNReal.ofReal_le_ofReal hp2)
    rw [eLpNorm_id_ofReal_eq hp_pos hmem hp_int,
      eLpNorm_id_ofReal_eq two_pos (hmem_fn two_pos h2.1) h2.1] at hle
    exact (((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (integral_nonneg fun _ ↦
      by positivity) _)).mp hle).trans h2_root).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hp))
  · push Not at hp2
    have h1 : c₁ * Real.Gamma (p / 2 + 1) * c₂ ^ (-p / 2) ≤ M ^ p * p ^ (p / 2) * c₂ ^ (-p / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_right 1 c₁).trans
        (Real.self_le_rpow_of_one_le (le_max_left 1 c₁) hp)) (gamma_half_add_one_le_rpow hp2)
        (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)) (by positivity)
    have hbound_p : ∫ y : ℝ, |y| ^ p ∂ν ≤ (M / Real.sqrt c₂ * Real.sqrt p) ^ p :=
      (tail_abs_rpow_integrable_and_le hc₁ hc₂ hp_pos htail).2.trans (h1.trans_eq <| by
        rw [show c₂ ^ (-p / 2) = (Real.sqrt c₂ ^ p)⁻¹ by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc₂.le, ← Real.rpow_neg hc₂.le]; congr 1; ring,
          show p ^ (p / 2) = Real.sqrt p ^ p by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]; congr 1; ring,
          Real.mul_rpow (by positivity) (Real.sqrt_nonneg p),
          Real.div_rpow (by positivity) hsqrt_c2.le, div_eq_mul_inv]; ring)
    exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hbound_p
      (by positivity)).trans_eq (by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one])

/-- Any sub-Gaussian probability measure `ν` on `ℝ` is centered-sub-Gaussian around its mean
with variance proxy `subgaussianTailVarProxy c₁ c₂`. -/
theorem hasSubgaussianMGF_sub_mean_of_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (htail : ∀ t : ℝ, 0 < t → ν.real {y | t ≤ |y|} ≤ c₁ * Real.exp (-c₂ * t ^ 2)) :
    HasSubgaussianMGF (fun y : ℝ ↦ y - ∫ y' : ℝ, y' ∂ν) (subgaussianTailVarProxy c₁ c₂) ν := by
  set μ₀ := ∫ y' : ℝ, y' ∂ν; have hmean := subgaussian_mean_bound hc₁ hc₂ htail
  have hpi_le : Real.sqrt Real.pi / 2 ≤ 1 := (div_le_one zero_lt_two).mpr <|
    (Real.sqrt_le_sqrt Real.pi_lt_four.le).trans_eq (by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
  have hμ₀_le : |μ₀| ≤ max 1 c₁ / Real.sqrt c₂ :=
    ((subgaussianTailMeanBound_def c₁ c₂ ▸ hmean.2).trans_eq (by ring)).trans
      ((mul_le_of_le_one_right (by positivity) hpi_le).trans
        (div_le_div_of_nonneg_right (le_max_right 1 c₁) (Real.sqrt_nonneg c₂)))
  have hconst_mom :
      IsSubgaussianMomentBounded (fun _ : ℝ ↦ -μ₀) ν (max 1 c₁ / Real.sqrt c₂) := by
    rw [isSubgaussianMomentBounded_iff]; refine ⟨by positivity, fun p hp ↦ ⟨memLp_const (-μ₀), ?_⟩⟩
    rw [integral_const, probReal_univ, one_smul, abs_neg, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel (zero_lt_one.trans_le hp).ne', Real.rpow_one]
    exact hμ₀_le.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hp))
  have hsub_mom : IsSubgaussianMomentBounded (fun y : ℝ ↦ y - μ₀) ν
      (2 * max 1 c₁ / Real.sqrt c₂) := by
    simpa [sub_eq_add_neg, show max 1 c₁ / Real.sqrt c₂ + max 1 c₁ / Real.sqrt c₂ =
      2 * max 1 c₁ / Real.sqrt c₂ by ring] using
      (isSubgaussianMomentBounded_of_tail hc₁ hc₂ htail).add hconst_mom
  have hcent : ∫ y : ℝ, (y - μ₀) ∂ν = 0 := by
    rw [show (fun y : ℝ ↦ y - μ₀) = fun y ↦ id y - μ₀ from rfl,
      integral_sub hmean.1 (integrable_const μ₀), integral_const, probReal_univ, one_smul]
    exact sub_eq_zero.mpr rfl
  have hpar : (⟨32 * (2 * max 1 c₁ / Real.sqrt c₂) ^ 2, by positivity⟩ : ℝ≥0) =
      subgaussianTailVarProxy c₁ c₂ := NNReal.coe_injective <| by
    rw [subgaussianTailVarProxy_def, Real.coe_toNNReal _ (by positivity)]
    change 32 * (2 * max 1 c₁ / Real.sqrt c₂) ^ 2 = 128 * max 1 c₁ ^ 2 / c₂
    rw [div_pow, mul_pow, Real.sq_sqrt hc₂.le]; ring
  exact hpar ▸ hsub_mom.hasSubgaussianMGF_of_integral_eq_zero hcent

/-- Centered version of `hasSubgaussianMGF_sub_mean_of_tail`. -/
theorem hasSubgaussianMGF_of_tail {ν : Measure ℝ} [IsProbabilityMeasure ν] {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hmean : ∫ y : ℝ, y ∂ν = 0)
    (htail : ∀ t : ℝ, 0 < t → ν.real {y | t ≤ |y|} ≤ c₁ * Real.exp (-c₂ * t ^ 2)) :
    HasSubgaussianMGF id (subgaussianTailVarProxy c₁ c₂) ν := by
  have h := hasSubgaussianMGF_sub_mean_of_tail hc₁ hc₂ htail
  simp only [hmean, sub_zero] at h; exact h

/-- Under `HasUniformCondSubgaussianTail c₁ c₂ P`, for `(P.map Prod.fst)`-almost every `x`,
`κ x := condDistrib Prod.snd Prod.fst P x` has integrable mean bounded by `subgaussianTailMeanBound`
and centered sub-Gaussian MGF with variance proxy `subgaussianTailVarProxy c₁ c₂`. -/
theorem hasSubgaussianMGF_condDistrib_of_tail {α : Type*} [MeasurableSpace α] {c₁ c₂ : ℝ}
    {P : Measure (α × ℝ)} [IsProbabilityMeasure P]
    (hP : HasUniformCondSubgaussianTail c₁ c₂ P) :
    ∀ᵐ x ∂(P.map Prod.fst),
      Integrable id (condDistrib Prod.snd Prod.fst P x) ∧
      |∫ y : ℝ, y ∂(condDistrib Prod.snd Prod.fst P x)| ≤ subgaussianTailMeanBound c₁ c₂ ∧
      HasSubgaussianMGF (fun y : ℝ ↦ y - ∫ y' : ℝ, y' ∂(condDistrib Prod.snd Prod.fst P x))
        (subgaussianTailVarProxy c₁ c₂) (condDistrib Prod.snd Prod.fst P x) := by
  filter_upwards [hP.2.2.2.2] with x hx; have hm := subgaussian_mean_bound hP.1 hP.2.1 hx
  exact ⟨hm.1, hm.2, hasSubgaussianMGF_sub_mean_of_tail hP.1 hP.2.1 hx⟩

private lemma hasSubgaussianMGF_measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c μ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |Z ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * (c : ℝ))) :=
  have h1 : μ.real {ω | r ≤ Z ω} ≤ Real.exp (-r ^ 2 / (2 * (c : ℝ))) := hZ.measure_ge_le hr
  have h2 : μ.real {ω | r ≤ -Z ω} ≤ Real.exp (-r ^ 2 / (2 * (c : ℝ))) :=
    by simpa using hZ.neg.measure_ge_le hr
  have hsub : {ω | r ≤ |Z ω|} ⊆ {ω | r ≤ Z ω} ∪ {ω | r ≤ -Z ω} := fun _ hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; exact le_abs.mp hω
  (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith [h1, h2]))

end SubgaussianTail

/-! ### 2. Clipped Local Polynomial Regression Estimator -/

section ClippedLPR

variable {d : ℕ}

/-- Clipped local polynomial estimator `max (-bound) (min bound (lprEstimator ...))`. -/
def clippedLprEstimator (K : EuclideanSpace ℝ (Fin d) → ℝ) (p n : ℕ)
    (h lam0 bound : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (-bound) (min bound (lprEstimator K p n h lam0 X Y x₀))

theorem clippedLprEstimator_def (K : EuclideanSpace ℝ (Fin d) → ℝ) (p n : ℕ)
    (h lam0 bound : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    clippedLprEstimator K p n h lam0 bound X Y =
      fun x₀ ↦ max (-bound) (min bound (lprEstimator K p n h lam0 X Y x₀)) := by rfl

@[simp, grind =] theorem clippedLprEstimator_apply (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (p n : ℕ) (h lam0 bound : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    clippedLprEstimator K p n h lam0 bound X Y x₀ =
      max (-bound) (min bound (lprEstimator K p n h lam0 X Y x₀)) := by rfl

/-- Joint Borel measurability of `clippedLprEstimator K p n h lam0 bound` in `(X, Y, x₀)`. -/
theorem measurable_clippedLprEstimator {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable K) (p n : ℕ) (h lam0 bound : ℝ) :
    Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        EuclideanSpace ℝ (Fin d) ↦
      clippedLprEstimator K p n h lam0 bound q.1 q.2.1 q.2.2) :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable.comp
    (measurable_lprEstimator hK p n h lam0)

/-- Uniform absolute bound on `clippedLprEstimator` for `0 ≤ bound`. -/
theorem abs_clippedLprEstimator_le {K : EuclideanSpace ℝ (Fin d) → ℝ} {p n : ℕ}
    {h lam0 bound : ℝ} (hb : 0 ≤ bound) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    |clippedLprEstimator K p n h lam0 bound X Y x₀| ≤ bound := by
  rw [clippedLprEstimator_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Clipping contraction: if `|y| ≤ bound`, clipping onto `[-bound, bound]` cannot increase
distance to `y`. -/
theorem abs_clippedLprEstimator_sub_le {K : EuclideanSpace ℝ (Fin d) → ℝ} {p n : ℕ}
    {h lam0 bound y : ℝ} (hy : |y| ≤ bound) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    |clippedLprEstimator K p n h lam0 bound X Y x₀ - y| ≤
      |lprEstimator K p n h lam0 X Y x₀ - y| := by
  rw [clippedLprEstimator_apply]; set z := lprEstimator K p n h lam0 X Y x₀
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy; rw [abs_le]
  rcases le_total z (-bound) with hz1 | hz1
  · rw [min_eq_right (hz1.trans (by linarith)), max_eq_left hz1]
    exact ⟨by linarith [neg_le_abs (z - y)], by linarith [abs_nonneg (z - y)]⟩
  · rw [max_eq_right (le_min (by linarith) hz1)]
    rcases le_total z bound with hz2 | hz2
    · rw [min_eq_right hz2]; exact abs_le.mp le_rfl
    · rw [min_eq_left hz2]
      exact ⟨by linarith [abs_nonneg (z - y)], by linarith [le_abs_self (z - y)]⟩

end ClippedLPR

/-! ### 3. Unconditional Taylor Expansion, Gram Concentration, and Bias Concentration -/

section GramAndBias

private lemma abs_monomialVec_mul_le {d p : ℕ} {β : ℝ} (hp : (p : ℝ) ≤ β)
    (u : EuclideanSpace ℝ (Fin d)) (s t : ↥(EuclideanSpace.multiIndexFinset d p)) :
    |EuclideanSpace.monomialVec d p u s * EuclideanSpace.monomialVec d p u t| ≤
      1 + ‖u‖ ^ (2 * β) := by
  have hsingle (q : ↥(EuclideanSpace.multiIndexFinset d p)) :
      |EuclideanSpace.monomialVec d p u q| ≤ max 1 (‖u‖ ^ β) := by
    rw [EuclideanSpace.monomialVec_apply, Finset.abs_prod]; simp_rw [abs_pow]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ pow_le_pow_left₀
      (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j) _).trans ?_
    rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast]
    rcases le_or_gt ‖u‖ 1 with hu1 | hu1
    · exact (Real.rpow_le_one (norm_nonneg u) hu1 (Nat.cast_nonneg _)).trans (le_max_left 1 _)
    · exact (Real.rpow_le_rpow_of_exponent_le hu1.le
        ((Nat.cast_le.mpr (EuclideanSpace.mem_multiIndexFinset.mp q.2)).trans hp)).trans
        (le_max_right 1 _)
  rw [abs_mul]; refine (mul_le_mul (hsingle s) (hsingle t) (abs_nonneg _) (by positivity)).trans ?_
  rcases le_or_gt (‖u‖ ^ β) 1 with h1 | h1
  · rw [max_eq_left h1, one_mul]; linarith [Real.rpow_nonneg (norm_nonneg u) (2 * β)]
  · have hu_pos : 0 < ‖u‖ := by
      by_contra hle; have h0 : ‖u‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg u)
      rw [h0] at h1; by_cases hβ0 : β = 0; · simp [hβ0] at h1
      · simp [hβ0] at h1; linarith
    rw [max_eq_right h1.le, ← Real.rpow_add hu_pos, show β + β = 2 * β by ring]; linarith

private lemma lprGramMatrix_minRayleigh_lt_of_forall_entry_abs_lt {d p n : ℕ}
    {h lam0 : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hpop : 2 * lam0 ≤ (lprPopulationGram K p h P_X x₀).minRayleigh)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hlt : (lprGramMatrix K p n h X x₀).minRayleigh < lam0) :
    ∃ s t : ↥(EuclideanSpace.multiIndexFinset d p),
      lam0 / (Fintype.card ↥(EuclideanSpace.multiIndexFinset d p) : ℝ) ^ 2 ≤
        |lprGramMatrix K p n h X x₀ s t - lprPopulationGram K p h P_X x₀ s t| := by
  let ι := ↥(EuclideanSpace.multiIndexFinset d p)
  have hne : Nonempty ι := ⟨EuclideanSpace.zeroMultiIndex d p⟩
  by_contra hnot; push Not at hnot
  set B := lprGramMatrix K p n h X x₀; set Bbar := lprPopulationGram K p h P_X x₀
  have hle : lam0 ≤ B.minRayleigh := Matrix.le_minRayleigh_iff.mpr fun c hc ↦ by
    have hc_bd (i : ι) : |c i| ≤ 1 := abs_le.mpr <| by
      have hi := (Finset.single_le_sum (fun _ _ ↦ sq_nonneg (c _)) (Finset.mem_univ i)).trans_eq hc
      exact ⟨by nlinarith, by nlinarith⟩
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hdiff : |c ⬝ᵥ (Bbar *ᵥ c) - c ⬝ᵥ (B *ᵥ c)| ≤ lam0 := by
      rw [← dotProduct_sub, ← sub_mulVec]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      calc |∑ s : ι, ∑ t : ι, c s * ((Bbar - B) s t * c t)|
          ≤ ∑ s : ι, ∑ t : ι, |c s * ((Bbar - B) s t * c t)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _s : ι, ∑ _t : ι, lam0 / (Fintype.card ι : ℝ) ^ 2 :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ by
              simp only [abs_mul, Matrix.sub_apply]
              have hst := abs_sub_comm (B s t) (Bbar s t) ▸ (hnot s t).le
              have hnn : 0 ≤ lam0 / (Fintype.card ι : ℝ) ^ 2 := (abs_nonneg _).trans hst
              exact (mul_le_mul (hc_bd s) (mul_le_mul_of_nonneg_right hst (abs_nonneg _))
                (by positivity) zero_le_one).trans ((mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hc_bd t) hnn) zero_le_one).trans_eq (by ring))
        _ = lam0 := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_ne]
    linarith [Matrix.le_minRayleigh_iff.mp hpop c hc, (abs_le.mp hdiff).2]
  linarith

private lemma integral_withDensity_le_const_mul {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {μmax : ℝ} (hμmax : 0 ≤ μmax)
    (hPle : P_X ≤ ENNReal.ofReal μmax • volume) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_vol : Integrable g volume) (hg_P : Integrable g P_X) :
    ∫ x, g x ∂P_X ≤ μmax * ∫ x, g x ∂volume := by
  have h1 := (lintegral_mono' hPle le_rfl).trans_eq (by
    rw [lintegral_smul_measure, smul_eq_mul] :
      ∫⁻ x, ENNReal.ofReal (g x) ∂(ENNReal.ofReal μmax • volume) = _)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_P (ae_of_all _ hg_nn),
    ← ofReal_integral_eq_lintegral_ofReal hg_vol (ae_of_all _ hg_nn),
    ← ENNReal.ofReal_mul hμmax] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hμmax (integral_nonneg hg_nn))).mp h1

private lemma measureReal_le_of_hasStrongDensity {d : ℕ} {c₀ r₀ μmin μmax : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : HasStrongDensity c₀ r₀ μmin μmax P_X) :
    P_X ≤ ENNReal.ofReal μmax • volume :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hS, _⟩ := hP.exists_support_witness
  Measure.le_iff'.mpr fun s ↦ (hS s).trans_eq (by simp [smul_eq_mul])

private lemma integral_comp_dilation_sub {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {h : ℝ} (hh : 0 < h) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), F (h⁻¹ • (x - x₀)) =
      h ^ d * ∫ u : EuclideanSpace ℝ (Fin d), F u := by
  rw [show ∫ x : EuclideanSpace ℝ (Fin d), F (h⁻¹ • (x - x₀)) =
      ∫ y : EuclideanSpace ℝ (Fin d), F (h⁻¹ • y) from by
        simpa [sub_eq_add_neg] using MeasureTheory.integral_add_right_eq_self
          (fun y : EuclideanSpace ℝ (Fin d) ↦ F (h⁻¹ • y)) (-x₀),
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume) F hh.le,
    finrank_euclideanSpace_fin, smul_eq_mul]

private lemma integrable_comp_dilation_sub {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Integrable F volume) {h : ℝ} (hh : 0 < h) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ F (h⁻¹ • (x - x₀))) volume :=
  by simpa [sub_eq_add_neg] using (hF.comp_smul (inv_ne_zero hh.ne')).comp_add_right (-x₀)

private lemma bennett_abs_sum_dilated_kernel_le {d n : ℕ} {β μmax h C M : ℝ}
    (b δ : ℝ) {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRegularKernel β K) (hμmax : 0 ≤ μmax)
    (hh : 0 < h) (hn : 0 < n) (hb : 0 < b) (hC : 0 ≤ C) (hδ : 0 < δ)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (hPle : P_X ≤ ENNReal.ofReal μmax • volume) (x₀ : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g) (hg_bd : ∀ x, |g x| ≤ M)
    (hg_sub_bd : ∀ x, |g x - ∫ y, g y ∂P_X| ≤ b)
    (hg_sq_dom : ∀ x, g x ^ 2 ≤ C * ((1 + ‖h⁻¹ • (x - x₀)‖ ^ (4 * β)) *
      K (h⁻¹ • (x - x₀)) ^ 2)) :
    (Measure.pi fun _ : Fin n ↦ P_X).real {X | (n : ℝ) * h ^ d * δ ≤
        |∑ i : Fin n, (g (X i) - ∫ y, g y ∂P_X)|} ≤
      2 * Real.exp (-(δ ^ 2 / (2 * (C * μmax * ((∫ u : EuclideanSpace ℝ (Fin d),
        (1 + ‖u‖ ^ (4 * β)) * K u ^ 2) + 1) + b * δ / 3))) * ((n : ℝ) * h ^ d)) := by
  set I_K := ∫ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ (4 * β)) * K u ^ 2
  set v₀ : ℝ := C * μmax * (I_K + 1); set μX := Measure.pi fun _ : Fin n ↦ P_X
  set m_g : ℝ := ∫ x, g x ∂P_X
  let W : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun i X ↦ g (X i) - m_g
  have hIK_nn : 0 ≤ I_K := integral_nonneg fun _ ↦ by positivity
  have hv₀ : 0 ≤ v₀ := by positivity
  have hg1_P : Integrable g P_X := Integrable.of_bound hg_m.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bd x)
  have hg2_P : Integrable (fun x ↦ g x ^ 2) P_X := Integrable.of_bound
    (hg_m.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x) 2)
  have hW_indep : iIndepFun W μX := (iIndepFun_pi (fun _ ↦ hg_m.aemeasurable)).comp
    (fun _ z ↦ z - m_g) fun _ ↦ measurable_id.sub_const _
  have hW_meas (i : Fin n) : Measurable (W i) := (hg_m.comp (measurable_pi_apply i)).sub_const m_g
  have hW_L2 (i : Fin n) : MemLp (W i) 2 μX := MemLp.of_bound (hW_meas i).aestronglyMeasurable
    b (ae_of_all _ fun X ↦ by rw [Real.norm_eq_abs]; exact hg_sub_bd (X i))
  have hW_mean (i : Fin n) : μX[W i] = 0 := by
    have hs : Integrable (fun x ↦ g x - m_g) P_X := hg1_P.sub (integrable_const m_g)
    dsimp only [μX]; rw [show W i = fun X ↦ (fun x ↦ g x - m_g) (X i) from rfl,
      integral_comp_eval (μ := fun _ : Fin n ↦ P_X) hs.aestronglyMeasurable,
      integral_sub hg1_P (integrable_const m_g), integral_const, probReal_univ, one_smul, sub_self]
  have hnh : 0 < (n : ℝ) * h ^ d := by positivity
  set v : ℝ := ∑ i : Fin n, ∫ X, W i X ^ 2 ∂μX
  rcases (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ v).eq_or_lt
    with hv0 | hvpos
  · have hsub0 : {X | (n : ℝ) * h ^ d * δ ≤ |∑ i : Fin n, W i X|} ⊆
        {X | (n : ℝ) * h ^ d * δ ≤ ∑ i : Fin n, W i X} ∪
        {X | (n : ℝ) * h ^ d * δ ≤ ∑ i : Fin n, (-W i X)} :=
      fun X (hX : (n : ℝ) * h ^ d * δ ≤ |∑ i : Fin n, W i X|) ↦
        (le_abs.mp hX).imp id fun h1 ↦ by simpa [← Finset.sum_neg_distrib] using h1
    have h1 := hW_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (ε := (n : ℝ) * h ^ d * δ) (fun i _ ↦ hW_L2 i) hv0.symm (mul_pos hnh hδ)
    have h2 : μX.real {X | (n : ℝ) * h ^ d * δ ≤ ∑ i : Fin n, (-W i X)} = 0 := by
      simpa only [Function.comp_def] using (hW_indep.comp (fun _ ↦ Neg.neg)
        (fun _ ↦ measurable_neg)).measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (ε := (n : ℝ) * h ^ d * δ) (fun i _ ↦ (hW_L2 i).neg) (by simpa [neg_sq] using hv0.symm)
        (mul_pos hnh hδ)
    have h0 := (measureReal_mono (μ := μX) hsub0).trans (measureReal_union_le _ _)
    rw [h1, h2, add_zero] at h0; exact h0.trans (by positivity)
  · have hdom := (integrable_comp_dilation_sub hK.sq_integrable hh x₀).const_mul C
    have hg2_vol : Integrable (fun x ↦ g x ^ 2) volume :=
      hdom.mono' (hg_m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_sq]; exact hg_sq_dom x)
    have hg2_int : ∫ x, g x ^ 2 ∂volume ≤ C * I_K * h ^ d :=
      (integral_mono hg2_vol hdom hg_sq_dom).trans_eq <| by
        rw [integral_const_mul, integral_comp_dilation_sub
          (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖ ^ (4 * β)) * K u ^ 2) hh x₀]
        dsimp [I_K]; ring
    have hint_sub : Integrable (fun x ↦ (g x - m_g) ^ 2) P_X :=
      ((hg2_P.sub (hg1_P.const_mul (2 * m_g))).add (integrable_const (m_g ^ 2))).congr
        (ae_of_all _ fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hvar : ∫ x, (g x - m_g) ^ 2 ∂P_X ≤ ∫ x, g x ^ 2 ∂P_X := by
      have hint12 : Integrable (fun x ↦ g x ^ 2 - 2 * m_g * g x) P_X :=
        (hg2_P.sub (hg1_P.const_mul (2 * m_g))).congr (ae_of_all _ fun x ↦ by simp [mul_assoc])
      rw [show (fun x ↦ (g x - m_g) ^ 2) = fun x ↦ (g x ^ 2 - 2 * m_g * g x) + m_g ^ 2 from
          funext fun x ↦ by ring, integral_add hint12 (integrable_const _),
        integral_sub hg2_P (hg1_P.const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul]; nlinarith [sq_nonneg m_g]
    have hv_le : v ≤ v₀ * ((n : ℝ) * h ^ d) := by
      have hterm (i : Fin n) : ∫ X, W i X ^ 2 ∂μX ≤ v₀ * h ^ d := by
        dsimp only [μX]
        rw [show (fun X ↦ W i X ^ 2) = fun X ↦ (fun x ↦ (g x - m_g) ^ 2) (X i) from rfl,
          integral_comp_eval (μ := fun _ : Fin n ↦ P_X) hint_sub.aestronglyMeasurable]
        refine hvar.trans ((integral_withDensity_le_const_mul hμmax hPle (fun _ ↦ sq_nonneg _)
          hg2_vol hg2_P).trans ((mul_le_mul_of_nonneg_left hg2_int hμmax).trans ?_))
        dsimp [v₀]; nlinarith [show 0 ≤ C * μmax * h ^ d by positivity]
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    refine ((hW_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (fun i _ ↦
      (hW_meas i).aemeasurable) (fun i _ ↦ hW_mean i) (fun i _ ↦ ae_of_all _ fun X ↦
        hg_sub_bd (X i)) hb hvpos (by positivity)).trans (mul_le_mul_of_nonneg_left
        (exp_neg_bennettRate_le_exp_neg_bernstein hb hvpos (by positivity)) zero_le_two)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hexp : δ ^ 2 / (2 * (v₀ + b * δ / 3)) * ((n : ℝ) * h ^ d) =
        ((n : ℝ) * h ^ d * δ) ^ 2 /
          (2 * (v₀ * ((n : ℝ) * h ^ d) + b * ((n : ℝ) * h ^ d * δ) / 3)) := by
      field_simp [hnh.ne', (by positivity : 2 * (v₀ + b * δ / 3) ≠ 0),
        (by positivity : 2 * (v₀ * ((n : ℝ) * h ^ d) + b * ((n : ℝ) * h ^ d * δ) / 3) ≠ 0)]
    rw [neg_div, neg_mul, hexp]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))

/-- **Gram matrix minimum Rayleigh quotient concentration**: under strong design density and
`β`-regular kernel (`(p : ℝ) ≤ β`), the probability that `(lprGramMatrix K p n h X x₀).minRayleigh`
drops below `lam0` decays exponentially in `n * h ^ d` whenever `2 * lam0 ≤ minRayleigh (pop)`. -/
theorem lprGramMatrix_minRayleigh_concentration (d p : ℕ) {β μmax lam0 : ℝ}
    (hμmax : 0 < μmax) {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRegularKernel β K)
    (hp : (p : ℝ) ≤ β) (hlam0 : 0 < lam0) :
    ∃ C_g > 0, ∃ c_g > 0, ∀ {c₀ r₀ μmin : ℝ} (P_X : Measure (EuclideanSpace ℝ (Fin d))),
      HasStrongDensity c₀ r₀ μmin μmax P_X →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ), 0 < h →
      2 * lam0 ≤ (lprPopulationGram K p h P_X x₀).minRayleigh →
      ∀ (n : ℕ), (Measure.pi fun _ : Fin n ↦ P_X).real
        {X | (lprGramMatrix K p n h X x₀).minRayleigh < lam0} ≤
        C_g * Real.exp (-c_g * (n : ℝ) * h ^ d) := by
  let ι := ↥(EuclideanSpace.multiIndexFinset d p)
  have hne : Nonempty ι := ⟨EuclideanSpace.zeroMultiIndex d p⟩
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨M_K, hMK, hMK_bd⟩ := hK.exists_sup_bound
  set I_K : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ (4 * β)) * K u ^ 2
  set δ : ℝ := lam0 / (Fintype.card ι : ℝ) ^ 2; have hδ : 0 < δ := by positivity
  set C_g : ℝ := 2 * (Fintype.card ι : ℝ) ^ 2
  set c_g : ℝ := δ ^ 2 / (2 * (2 * μmax * (I_K + 1) + 2 * M_K * δ / 3))
  have hc_g_pos : 0 < c_g := by
    have : 0 ≤ I_K := integral_nonneg fun _ ↦ by positivity
    positivity
  refine ⟨C_g, by positivity, c_g, hc_g_pos, fun {c₀ r₀ μmin} P_X hP x₀ h hh hpop n ↦ ?_⟩
  have hPXprob : IsProbabilityMeasure P_X := (hasStrongDensity_iff.mp hP).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    simpa using measureReal_le_one.trans (by dsimp [C_g]; nlinarith)
  have hPle := measureReal_le_of_hasStrongDensity hP; set μX := Measure.pi fun _ : Fin n ↦ P_X
  have hunion_le : μX.real {X | (lprGramMatrix K p n h X x₀).minRayleigh < lam0} ≤
      ∑ s : ι, ∑ t : ι, μX.real {X | δ ≤
        |lprGramMatrix K p n h X x₀ s t - lprPopulationGram K p h P_X x₀ s t|} :=
    (measureReal_mono fun X hX ↦ let ⟨s, t, hst⟩ :=
      lprGramMatrix_minRayleigh_lt_of_forall_entry_abs_lt hpop hX
      Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨t, hst⟩⟩).trans
      ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun _ _ ↦
        measureReal_iUnion_fintype_le _))
  have hentry (s t : ι) : μX.real {X | δ ≤
      |lprGramMatrix K p n h X x₀ s t - lprPopulationGram K p h P_X x₀ s t|} ≤
      2 * Real.exp (-c_g * (n : ℝ) * h ^ d) := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ K (h⁻¹ • (x - x₀)) *
      EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) s *
      EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) t
    have harg : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • (x - x₀)) :=
      ((continuous_id.sub continuous_const).const_smul h⁻¹).measurable
    have hg_meas : Measurable g := ((hK.measurable.comp harg).mul ((measurable_pi_apply s).comp
      ((EuclideanSpace.measurable_monomialVec d p).comp harg))).mul
      ((measurable_pi_apply t).comp ((EuclideanSpace.measurable_monomialVec d p).comp harg))
    have hg_bd (x : EuclideanSpace ℝ (Fin d)) : |g x| ≤ M_K := by
      rw [show g x = K (h⁻¹ • (x - x₀)) * (EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) s *
        EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) t) by ring, abs_mul,
        abs_of_nonneg (hK.nonneg _)]
      exact (mul_le_mul_of_nonneg_left (abs_monomialVec_mul_le hp _ s t)
        (hK.nonneg _)).trans (by rw [mul_comm]; exact (hMK_bd _).1)
    have hm_bd : |∫ x, g x ∂P_X| ≤ M_K := (abs_integral_le_integral_abs).trans
      ((integral_mono (Integrable.of_bound hg_meas.aestronglyMeasurable M_K (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hg_bd x)).abs (integrable_const M_K) hg_bd).trans_eq (by simp))
    have hg_sq_dom (x : EuclideanSpace ℝ (Fin d)) : g x ^ 2 ≤
        2 * ((1 + ‖h⁻¹ • (x - x₀)‖ ^ (4 * β)) * K (h⁻¹ • (x - x₀)) ^ 2) := by
      have ha := pow_le_pow_left₀ (abs_nonneg _) (abs_monomialVec_mul_le hp (h⁻¹ • (x - x₀)) s t) 2
      have hr : (‖h⁻¹ • (x - x₀)‖ ^ (2 * β)) ^ 2 = ‖h⁻¹ • (x - x₀)‖ ^ (4 * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      have h1 : (EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) s *
          EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) t) ^ 2 ≤
          2 * (1 + ‖h⁻¹ • (x - x₀)‖ ^ (4 * β)) := by
        rw [sq_abs] at ha; nlinarith [sq_nonneg (1 - ‖h⁻¹ • (x - x₀)‖ ^ (2 * β))]
      rw [show g x ^ 2 = K (h⁻¹ • (x - x₀)) ^ 2 * (EuclideanSpace.monomialVec d p
        (h⁻¹ • (x - x₀)) s * EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) t) ^ 2 by
          dsimp [g]; ring]; exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by ring)
    have hnh : 0 < (n : ℝ) * h ^ d := by positivity
    have hsub_set : {X | δ ≤
        |lprGramMatrix K p n h X x₀ s t - lprPopulationGram K p h P_X x₀ s t|} ⊆
        {X | (n : ℝ) * h ^ d * δ ≤ |∑ i : Fin n, (g (X i) - ∫ y, g y ∂P_X)|} := by
      intro X hX
      simp only [Set.mem_ofPred_eq, lprGramMatrix_apply, lprPopulationGram_apply] at hX ⊢
      have hdiff : ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n, g (X i) - (h ^ d)⁻¹ * ∫ y, g y ∂P_X =
          ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n, (g (X i) - ∫ y, g y ∂P_X) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]; field_simp [Nat.cast_ne_zero.mpr hn.ne', (pow_pos hh d).ne']
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hnh)] at hX; exact (le_inv_mul_iff₀ hnh).mp hX
    refine (measureReal_mono hsub_set).trans <| (bennett_abs_sum_dilated_kernel_le (2 * M_K) δ hK
      hμmax.le hh hn (by positivity) zero_le_two hδ hPle x₀ hg_meas hg_bd
      (fun x ↦ (abs_sub _ _).trans (by linarith [hg_bd x, hm_bd])) hg_sq_dom).trans_eq ?_
    congr 2; dsimp [c_g]; ring
  refine hunion_le.trans ((Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    hentry _ _).trans_eq ?_); simp [C_g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Uniform strong-density version of `lprGramMatrix_minRayleigh_concentration`. -/
theorem lprGramMatrix_minRayleigh_concentration_of_hasStrongDensity (d p : ℕ)
    {β c₀ r₀ μmin μmax : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 < r₀) (hμmin : 0 < μmin)
    (hμmax : 0 < μmax) {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRegularKernel β K)
    (hp : (p : ℝ) ≤ β) :
    ∃ lam0 > 0, ∃ C_g > 0, ∃ c_g > 0, ∀ (P_X : Measure (EuclideanSpace ℝ (Fin d))),
      HasStrongDensity c₀ r₀ μmin μmax P_X →
      ∃ A : Set (EuclideanSpace ℝ (Fin d)), P_X A = 1 ∧ IsCompact A ∧
        MeasureTheory.IsRegularSet c₀ r₀ A ∧ ∀ x₀ ∈ A, ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ (n : ℕ),
          (Measure.pi fun _ : Fin n ↦ P_X).real
            {X | (lprGramMatrix K p n h X x₀).minRayleigh < lam0} ≤
            C_g * Real.exp (-c_g * (n : ℝ) * h ^ d) := by
  obtain ⟨lam0, hlam0, hpop⟩ :=
    lprPopulationGram_minRayleigh_pos_of_hasStrongDensity d p (μmax := μmax) hc₀ hr₀ hμmin hK
  obtain ⟨C_g, hCg, c_g, hcg, hconc⟩ :=
    lprGramMatrix_minRayleigh_concentration d p hμmax hK hp hlam0
  refine ⟨lam0, hlam0, C_g, hCg, c_g, hcg, fun P_X hP ↦ ?_⟩
  obtain ⟨A, hPA, hAcomp, hAreg, hmin⟩ := hpop P_X hP
  exact ⟨A, hPA, hAcomp, hAreg, fun x₀ hx₀ h hh n ↦ hconc P_X hP x₀ h hh.1 (hmin x₀ hx₀ h hh) n⟩

private def coordCountFun {i d : ℕ} (w : Fin i → Fin d) : Fin d → ℕ :=
  fun j ↦ (Finset.univ.filter fun q : Fin i ↦ w q = j).card

private lemma sum_coordCountFun {i d : ℕ} (w : Fin i → Fin d) :
    ∑ j : Fin d, coordCountFun w j = i := by
  simp only [coordCountFun, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Unconditional scaled monomial-basis representation of `EuclideanSpace.taylorPolyOrder k f x₀ x`
whenever `k ≤ p` and `h ≠ 0` (requiring no `ContDiffAt` regularity). -/
theorem taylorPolyOrder_eq_sum_monomialVec_unconditional {d k p : ℕ} (hk : k ≤ p)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : h ≠ 0) :
    ∃ c : ↥(EuclideanSpace.multiIndexFinset d p) → ℝ,
      c (EuclideanSpace.zeroMultiIndex d p) = f x₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), EuclideanSpace.taylorPolyOrder k f x₀ x =
        ∑ s : ↥(EuclideanSpace.multiIndexFinset d p),
          c s * EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) s := by classical
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let c : ↥(EuclideanSpace.multiIndexFinset d p) → ℝ := fun s ↦
    let i := ∑ j : Fin d, s.1 j
    if i ≤ k then (i.factorial : ℝ)⁻¹ * h ^ i * ∑ w : Fin i → Fin d,
      if coordCountFun w = s.1 then iteratedFDeriv ℝ i f x₀ (fun q ↦ e (w q)) else 0
    else 0
  have hc0 : c (EuclideanSpace.zeroMultiIndex d p) = f x₀ := by
    have h0 : ∑ j : Fin d, (EuclideanSpace.zeroMultiIndex d p).1 j = 0 := by simp
    change (if ∑ j : Fin d, (EuclideanSpace.zeroMultiIndex d p).1 j ≤ k then _ else 0) = f x₀
    rw [h0]; simp only [Nat.zero_le, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, mul_one, one_mul]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin d)]
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (by ext j; simp [coordCountFun] :
        coordCountFun (Fin.elim0 : Fin 0 → Fin d) = (EuclideanSpace.zeroMultiIndex d p).1) hne,
        iteratedFDeriv_zero_apply]
    · intro w _ hw; exact absurd (Subsingleton.elim w Fin.elim0) hw
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨c, hc0, fun x ↦ ?_⟩; rw [EuclideanSpace.taylorPolyOrder_def]
  have hbi : ∑ s : ↥(EuclideanSpace.multiIndexFinset d p),
      c s * EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) s =
      ∑ i ∈ Finset.range (k + 1), ∑ s ∈ Finset.univ.filter
        (fun s : ↥(EuclideanSpace.multiIndexFinset d p) ↦ ∑ j : Fin d, s.1 j = i),
        c s * EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) s := by
    rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun s ha hb ↦
      hab (by simp_all)), show (Finset.range (k + 1)).biUnion (fun i ↦ Finset.univ.filter
        (fun s : ↥(EuclideanSpace.multiIndexFinset d p) ↦ ∑ j : Fin d, s.1 j = i)) =
        Finset.univ.filter (fun s : ↥(EuclideanSpace.multiIndexFinset d p) ↦
          ∑ j : Fin d, s.1 j ≤ k) from by ext s; simp]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ by
      have : ¬ ∑ j : Fin d, s.1 j ≤ k := (by simpa using hs); simp [c, this]).symm
  rw [hbi]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let M := (iteratedFDeriv ℝ i f x₀).toMultilinearMap
  have hcoord : (fun _ : Fin i ↦ x - x₀) = fun _ ↦ ∑ j : Fin d, (x j - x₀ j) • e j :=
    funext fun _ ↦ by ext j; simp [e, Finset.sum_apply, Pi.single_apply]
  have hexp : iteratedFDeriv ℝ i f x₀ (fun _ ↦ x - x₀) =
      ∑ w : Fin i → Fin d, iteratedFDeriv ℝ i f x₀ (fun q ↦ e (w q)) *
        ∏ j : Fin d, (x j - x₀ j) ^ (coordCountFun w j) := by
    change M (fun _ ↦ x - x₀) = _; rw [hcoord, M.map_sum_finset, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [M.map_smul_univ, smul_eq_mul, mul_comm]; congr 1
    simpa [Finset.prod_const, coordCountFun] using (Finset.prod_fiberwise_of_maps_to'
      (s := (Finset.univ : Finset (Fin i))) (t := Finset.univ) (g := w)
      (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ x j - x₀ j)).symm
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin i → Fin d)),
      (⟨coordCountFun w, EuclideanSpace.mem_multiIndexFinset.mpr
        ((sum_coordCountFun w).le.trans (hik.trans hk))⟩ :
        ↥(EuclideanSpace.multiIndexFinset d p)) ∈ Finset.univ.filter
        (fun s : ↥(EuclideanSpace.multiIndexFinset d p) ↦ ∑ j : Fin d, s.1 j = i) :=
    fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, sum_coordCountFun w⟩
  rw [hexp, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_i : ∑ j : Fin d, s.1 j = i := (Finset.mem_filter.mp hs).2
  have hmon : h ^ i * EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) s =
      ∏ j : Fin d, (x j - x₀ j) ^ (s.1 j) := by
    rw [← hs_i, EuclideanSpace.monomialVec_apply, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← mul_pow, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; congr 1; field_simp [hh]
  have hleft : ∑ w ∈ Finset.univ.filter (fun w : Fin i → Fin d ↦
      (⟨coordCountFun w, EuclideanSpace.mem_multiIndexFinset.mpr
        ((sum_coordCountFun w).le.trans (hik.trans hk))⟩ :
        ↥(EuclideanSpace.multiIndexFinset d p)) = s),
      (i.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ i f x₀ (fun q ↦ e (w q)) *
        ∏ j : Fin d, (x j - x₀ j) ^ (coordCountFun w j)) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin i → Fin d ↦ coordCountFun w = s.1),
        (i.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ i f x₀ (fun q ↦ e (w q)) *
          (h ^ i * EuclideanSpace.monomialVec d p (h⁻¹ • (x - x₀)) s)) :=
    Finset.sum_congr (by ext w; simp [Subtype.ext_iff]) fun w hw ↦ by
      rw [(Finset.mem_filter.mp hw).2, hmon]
  have hcs : c s = (i.factorial : ℝ)⁻¹ * h ^ i * ∑ w : Fin i → Fin d,
      if coordCountFun w = s.1 then iteratedFDeriv ℝ i f x₀ (fun q ↦ e (w q)) else 0 := by
    dsimp [c]; rw [hs_i, ite_eq_left_iff.mpr fun hne ↦ absurd hik hne]
  rw [hleft, hcs, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring

/-- **Bias concentration for local polynomial regression**: under `IsRegularKernel β K`,
integrability of `(1 + ‖u‖ ^ (2 * β)) * K u`, strong upper density `P_X ≤ μmax • volume` on `A`,
and `(β, Kβ)`-Hölder smoothness of `m` on `A`, the weighted Taylor-remainder bias exceeds
`C_b * h ^ β` with probability at most `C_b2 * exp (-c_b * n * h ^ d)`. -/
theorem lprEstimator_bias_concentration (d p : ℕ) {β Kβ μmax lam0 : ℝ}
    (hKβ : 0 ≤ Kβ) (hμmax : 0 < μmax) (hlam0 : 0 < lam0)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRegularKernel β K)
    (hKint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖ ^ (2 * β)) * K u) volume) :
    ∃ C_b ≥ 0, ∃ C_b2 > 0, ∃ c_b > 0, ∀ (P_X : Measure (EuclideanSpace ℝ (Fin d)))
      (A : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → ℝ),
      IsProbabilityMeasure P_X → P_X Aᶜ = 0 → P_X ≤ ENNReal.ofReal μmax • volume →
      IsHolderSmoothOn β Kβ m A → ∀ x₀ ∈ A, ∀ (h : ℝ), 0 < h → ∀ (n : ℕ),
      (Measure.pi fun _ : Fin n ↦ P_X).real {X | C_b * h ^ β <
        ∑ i : Fin n, |lprWeight K p n h lam0 X x₀ i| *
          |m (X i) - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ m x₀ (X i)|} ≤
        C_b2 * Real.exp (-c_b * (n : ℝ) * h ^ d) := by
  obtain ⟨M_K, hMK, hMK_bd⟩ := hK.exists_sup_bound
  set J_K : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ (2 * β)) * K u
  set I_K : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ (4 * β)) * K u ^ 2
  have hJK_nn : 0 ≤ J_K := integral_nonneg fun u ↦ mul_nonneg (by positivity) (hK.nonneg u)
  have hIK_nn : 0 ≤ I_K := integral_nonneg fun _ ↦ by positivity
  set C_b : ℝ := Kβ * Real.sqrt (lam0⁻¹ * (μmax * J_K + 1))
  set c_b : ℝ := 1 / (2 * (μmax * (I_K + 1) + M_K / 3))
  refine ⟨C_b, by positivity, 2, zero_lt_two, c_b, by positivity,
    fun P_X A m hPX hPAc hPle hm x₀ hx₀ h hh n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show {X : Fin 0 → EuclideanSpace ℝ (Fin d) | C_b * h ^ β <
        ∑ i : Fin 0, |lprWeight K p 0 h lam0 X x₀ i| *
          |m (X i) - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ m x₀ (X i)|} = ∅ from
      Set.eq_empty_of_forall_notMem fun X hX ↦ by
        simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty] at hX
        linarith [show 0 ≤ C_b * h ^ β by positivity], measureReal_empty]; positivity
  set μX := Measure.pi fun _ : Fin n ↦ P_X
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ K (h⁻¹ • (x - x₀)) * ‖h⁻¹ • (x - x₀)‖ ^ (2 * β)
  have harg : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • (x - x₀)) :=
    ((continuous_id.sub continuous_const).const_smul h⁻¹).measurable
  have hf_meas : Measurable f :=
    (hK.measurable.comp harg).mul ((continuous_norm.measurable.comp harg).pow_const (2 * β))
  have hf_nn (x) : 0 ≤ f x := mul_nonneg (hK.nonneg _) (by positivity)
  have hf_dom (x) : f x ≤ (1 + ‖h⁻¹ • (x - x₀)‖ ^ (2 * β)) * K (h⁻¹ • (x - x₀)) := by
    have := hK.nonneg (h⁻¹ • (x - x₀)); dsimp [f]; nlinarith
  have hf_bd (x) : f x ≤ M_K := (hf_dom x).trans (hMK_bd _).1
  have hf_int : Integrable f P_X := Integrable.of_bound hf_meas.aestronglyMeasurable M_K
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]; exact hf_bd x)
  set m_f : ℝ := ∫ x, f x ∂P_X; have hm_f_nn : 0 ≤ m_f := integral_nonneg hf_nn
  have hm_f_le_MK : m_f ≤ M_K := (integral_mono hf_int (integrable_const M_K) hf_bd).trans_eq
    (by simp)
  have hf_vol : Integrable f volume :=
    (integrable_comp_dilation_sub hKint hh x₀).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]; exact hf_dom x)
  have hm_f_le_J : m_f ≤ μmax * J_K * h ^ d := by
    refine (integral_withDensity_le_const_mul hμmax.le hPle hf_nn hf_vol hf_int).trans ?_
    have hint_dom := integral_mono hf_vol (integrable_comp_dilation_sub hKint hh x₀) hf_dom
    rw [integral_comp_dilation_sub (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖u‖ ^ (2 * β)) * K u) hh x₀] at hint_dom
    exact (mul_le_mul_of_nonneg_left hint_dom hμmax.le).trans_eq (by dsimp [J_K]; ring)
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | C_b * h ^ β <
      ∑ i : Fin n, |lprWeight K p n h lam0 X x₀ i| *
        |m (X i) - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ m x₀ (X i)|} ⊆
      {X | ¬ ∀ i : Fin n, X i ∈ A} ∪
        {X | (n : ℝ) * h ^ d * 1 ≤ |∑ i : Fin n, (f (X i) - m_f)|} := by
    intro X hX; by_cases hA : ∀ i : Fin n, X i ∈ A
    · right; by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hnh : 0 < (n : ℝ) * h ^ d := by positivity
      have hsum_f : ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n, f (X i) ≤ μmax * J_K + 1 := by
        rw [show ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n, f (X i) =
            m_f / h ^ d + ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n, (f (X i) - m_f) by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub]; field_simp [Nat.cast_ne_zero.mpr hn.ne', (pow_pos hh d).ne']
          ring]
        linarith [(div_le_iff₀ (pow_pos hh d)).mpr hm_f_le_J,
          (inv_mul_le_iff₀ hnh).mpr (by linarith [(le_abs_self _).trans hlt.le] :
            ∑ i : Fin n, (f (X i) - m_f) ≤ (n : ℝ) * h ^ d * 1)]
      have hrem (i : Fin n) : |m (X i) - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ m x₀ (X i)| ≤
          Kβ * h ^ β * ‖h⁻¹ • (X i - x₀)‖ ^ β := by
        have hnorm : ‖x₀ - X i‖ = h * ‖h⁻¹ • (X i - x₀)‖ := by
          rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
            ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
        exact ((isHolderSmoothOn_iff.mp hm).2.2.2 x₀ hx₀ (X i) (hA i)).trans_eq
          (by rw [hnorm, Real.mul_rpow hh.le (norm_nonneg _), mul_assoc])
      have hcs := sum_abs_lprWeight_mul_nonneg (p := p) (X := X) (x₀ := x₀) hlam0 hh
        hK.nonneg (v := fun i ↦ ‖h⁻¹ • (X i - x₀)‖ ^ β) fun _ ↦ by positivity
      rw [show ∑ i : Fin n, K (h⁻¹ • (X i - x₀)) * (‖h⁻¹ • (X i - x₀)‖ ^ β) ^ 2 =
          ∑ i : Fin n, f (X i) from Finset.sum_congr rfl fun i _ ↦ by
            dsimp [f]; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
              show β * (2 : ℕ) = 2 * β by ring]] at hcs
      have hle_bias : ∑ i : Fin n, |lprWeight K p n h lam0 X x₀ i| *
          |m (X i) - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ m x₀ (X i)| ≤ C_b * h ^ β := calc
        _ ≤ Kβ * h ^ β * ∑ i : Fin n, |lprWeight K p n h lam0 X x₀ i| *
              ‖h⁻¹ • (X i - x₀)‖ ^ β := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
              (mul_le_mul_of_nonneg_left (hrem i) (abs_nonneg _)).trans_eq (by ring)
        _ ≤ C_b * h ^ β := (mul_le_mul_of_nonneg_left (hcs.trans (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left hsum_f (by positivity)))) (by positivity)).trans_eq
            (by dsimp [C_b]; ring)
      linarith [Set.mem_ofPred_eq ▸ hX]
    · exact Or.inl hA
  have hnull : μX.real {X | ¬ ∀ i : Fin n, X i ∈ A} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp (ae_all_iff.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P_X) i).ae (ae_iff.mpr hPAc))
  have hf_sq_dom (x) : f x ^ 2 ≤
      1 * ((1 + ‖h⁻¹ • (x - x₀)‖ ^ (4 * β)) * K (h⁻¹ • (x - x₀)) ^ 2) := by
    have hr : (‖h⁻¹ • (x - x₀)‖ ^ (2 * β)) ^ 2 = ‖h⁻¹ • (x - x₀)‖ ^ (4 * β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    dsimp [f]; rw [mul_pow, hr, one_mul]; nlinarith [sq_nonneg (K (h⁻¹ • (x - x₀)))]
  refine (((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_eq
    (by rw [hnull, zero_add])).trans ((bennett_abs_sum_dilated_kernel_le M_K 1 hK hμmax.le hh hn
      hMK zero_le_one one_pos hPle x₀ hf_meas (fun x ↦ (abs_of_nonneg (hf_nn x)).symm ▸ hf_bd x)
      (fun x ↦ abs_le.mpr ⟨by linarith [hf_nn x, hm_f_le_MK], by linarith [hf_bd x, hm_f_nn]⟩)
      hf_sq_dom).trans_eq (by congr 2; dsimp [c_b, I_K]; ring))

end GramAndBias

/-! ### 4. Product-Space Disintegration and Full Exponential Concentration -/

section MainConcentration

private def finPiKernel {α : Type*} [MeasurableSpace α] :
    (n : ℕ) → Kernel α ℝ → Kernel (Fin n → α) (Fin n → ℝ)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) (by fun_prop)
  | n + 1, κ => ((κ ∥ₖ finPiKernel n κ).comap (fun X : Fin (n + 1) → α ↦
      (X 0, fun i : Fin n ↦ X i.succ)) (by fun_prop)).map
      (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)

private lemma measurable_cons_pair {n : ℕ} :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  measurable_pi_iff.mpr fun j ↦ Fin.cases measurable_fst
    (fun i ↦ (measurable_pi_apply i).comp measurable_snd) j

private lemma isMarkovKernel_finPiKernel {α : Type*} [MeasurableSpace α] (n : ℕ)
    (κ : Kernel α ℝ) [IsMarkovKernel κ] : IsMarkovKernel (finPiKernel n κ) := by
  induction n with
  | zero => dsimp [finPiKernel]; infer_instance
  | succ n _ => dsimp [finPiKernel]; exact Kernel.IsMarkovKernel.map _ measurable_cons_pair

private lemma finPiKernel_apply {α : Type*} [MeasurableSpace α] (n : ℕ) (κ : Kernel α ℝ)
    [IsMarkovKernel κ] (X : Fin n → α) :
    finPiKernel n κ X = Measure.pi (fun i : Fin n ↦ κ (X i)) := by
  induction n with
  | zero =>
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    have hmk : IsMarkovKernel (finPiKernel 0 κ) := isMarkovKernel_finPiKernel 0 κ
    rw [show (Set.univ : Set (Fin 0)).pi s = Set.univ from by ext x; simp,
      measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    have hmk : IsMarkovKernel (finPiKernel n κ) := isMarkovKernel_finPiKernel n κ
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) ⁻¹'
        (Set.univ.pi s) = s 0 ×ˢ Set.univ.pi (fun i : Fin n ↦ s i.succ) := by
      ext ⟨y, Y⟩; simp [Fin.forall_fin_succ]
    dsimp [finPiKernel]
    rw [Kernel.map_apply _ measurable_cons_pair, Kernel.comap_apply,
      Measure.map_apply measurable_cons_pair (MeasurableSet.univ_pi hs), hpre,
      Kernel.parallelComp_apply_prod, ih (fun i ↦ X i.succ), Measure.pi_pi, Fin.prod_univ_succ]

private lemma map_compProd_finPiKernel_eq_pi {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] :
    ((Measure.pi fun _ : Fin n ↦ P.map Prod.fst) ⊗ₘ
        finPiKernel n (condDistrib Prod.snd Prod.fst P)).map
      (fun p : (Fin n → α) × (Fin n → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun _ : Fin n ↦ P := by
  let P_X := P.map Prod.fst; let κ := condDistrib Prod.snd Prod.fst P
  let μX := Measure.pi fun _ : Fin n ↦ P_X
  have hmk : IsMarkovKernel (finPiKernel n κ) := isMarkovKernel_finPiKernel n κ
  let pairPi : (Fin n → α) × (Fin n → ℝ) → Fin n → α × ℝ := fun p i ↦ (p.1 i, p.2 i)
  have hpair_meas : Measurable pairPi := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hpair_meas (MeasurableSet.univ_pi hs),
    Measure.compProd_apply (hpair_meas (MeasurableSet.univ_pi hs))]
  have hpre (X : Fin n → α) : Prod.mk X ⁻¹' (pairPi ⁻¹' Set.univ.pi s) =
      Set.univ.pi (fun i : Fin n ↦ Prod.mk (X i) ⁻¹' s i) := by ext Y; simp [pairPi]
  simp_rw [hpre, finPiKernel_apply, Measure.pi_pi]
  let φ : Fin n → α → ℝ := fun i x ↦ (κ x).real (Prod.mk x ⁻¹' s i)
  have hφ_meas (i : Fin n) : Measurable (φ i) :=
    (Kernel.measurable_kernel_prodMk_left (hs i)).ennreal_toReal
  have hφ_ofReal (i : Fin n) (x : α) : ENNReal.ofReal (φ i x) = κ x (Prod.mk x ⁻¹' s i) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  calc ∫⁻ X, ∏ i : Fin n, κ (X i) (Prod.mk (X i) ⁻¹' s i) ∂μX
      = ∫⁻ X, ENNReal.ofReal (∏ i : Fin n, φ i (X i)) ∂μX := lintegral_congr fun X ↦ by
          rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
          exact Finset.prod_congr rfl fun i _ ↦ (hφ_ofReal i (X i)).symm
    _ = ENNReal.ofReal (∫ X, ∏ i : Fin n, φ i (X i) ∂μX) := by
        have hint_prod : Integrable (fun X : Fin n → α ↦ ∏ i : Fin n, φ i (X i)) μX :=
          Integrable.of_bound (Finset.measurable_fun_prod _ fun i _ ↦
            (hφ_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable 1 (ae_of_all _ fun X ↦ by
              rw [Real.norm_eq_abs, Finset.abs_prod]
              exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
                rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        exact (ofReal_integral_eq_lintegral_ofReal hint_prod
          (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)).symm
    _ = ∏ i : Fin n, P (s i) := by
        dsimp only [μX]
        rw [integral_fin_nat_prod_eq_prod φ, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ measureReal_nonneg]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hint_i : Integrable (φ i) P_X := Integrable.of_bound (hφ_meas i).aestronglyMeasurable
          1 (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        rw [ofReal_integral_eq_lintegral_ofReal hint_i (ae_of_all _ fun _ ↦ measureReal_nonneg)]
        simp_rw [hφ_ofReal i]
        rw [← Measure.compProd_apply (hs i), compProd_map_condDistrib
          measurable_fst.aemeasurable measurable_snd.aemeasurable]; simp [Prod.mk.eta]

private lemma abs_le_of_ae_le_on_regular {d : ℕ} {c₀ r₀ μmin μmax : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {A : Set (EuclideanSpace ℝ (Fin d))}
    {pX m : EuclideanSpace ℝ (Fin d) → ℝ} (hμmin : 0 < μmin) (hAreg : IsRegularSet c₀ r₀ A)
    (hPeq : P_X = volume.withDensity (fun x ↦ ENNReal.ofReal (pX x)))
    (hpbounds : ∀ x ∈ A, μmin ≤ pX x ∧ pX x ≤ μmax)
    (hmcont : ContinuousOn m A) {B : ℝ} (hae : ∀ᵐ x ∂P_X, |m x| ≤ B) :
    ∀ x₀ ∈ A, |m x₀| ≤ B := by
  have hreg := MeasureTheory.isRegularSet_iff.mp hAreg
  intro x₀ hx₀; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hmδ⟩ := Metric.continuousWithinAt_iff.mp (hmcont x₀ hx₀) ε hε
  set r := min (δ / 2) r₀; have hr : 0 < r := lt_min (half_pos hδ) hreg.2.1
  have hvol_pos : 0 < volume (Metric.closedBall x₀ r) :=
    (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hP_pos : 0 < P_X (A ∩ Metric.closedBall x₀ r) := by
    rw [hPeq, withDensity_apply _ (hreg.2.2.1.inter isClosed_closedBall.measurableSet)]
    refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hμmin).ne'
      (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hreg.1).ne' hvol_pos.ne')
        (hreg.2.2.2 x₀ hx₀ r ⟨hr, min_le_right _ _⟩)).ne') ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono_ae' (hreg.2.2.1.inter isClosed_closedBall.measurableSet)
      (ae_of_all _ fun y hy ↦ ENNReal.ofReal_le_ofReal (hpbounds y hy.1).1)
  obtain ⟨x, hx_mem, hmx⟩ := Set.not_subset.mp fun hsub ↦
    hP_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  simp only [Set.mem_ofPred_eq, not_not] at hmx
  have hm_diff : |m x - m x₀| < ε := by
    simpa [Real.dist_eq] using hmδ hx_mem.1
      ((Metric.mem_closedBall.mp hx_mem.2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  linarith [(abs_sub _ _).trans' (show |m x₀| ≤ |m x - (m x - m x₀)| by ring_nf; rfl)]

private lemma finPiKernel_good_event_le {d p n : ℕ} {β h lam0 bound M_K C_b t a_n : ℝ}
    {σsq : ℝ≥0} {K : EuclideanSpace ℝ (Fin d) → ℝ} {κ : Kernel (EuclideanSpace ℝ (Fin d)) ℝ}
    [IsMarkovKernel κ] {m : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hh_pos : 0 < h) (hn : 0 < n) (hlam0 : 0 < lam0) (hMK : 0 < M_K) (hσsq : 0 < (σsq : ℝ))
    (ha_n : 0 < a_n) (ha_mul_hb : a_n * h ^ β = 1) (hnh_eq : (n : ℝ) * h ^ d = a_n ^ 2)
    (ht : 2 * C_b < t) (hKnn : ∀ u, 0 ≤ K u) (hKbd : ∀ u, K u ≤ M_K)
    (hp : ⌊β⌋₊ ≤ p) (hm_x₀ : |m x₀| ≤ bound)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hXg : lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh)
    (hXb : ∑ i : Fin n, |lprWeight K p n h lam0 X x₀ i| *
      |m (X i) - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ m x₀ (X i)| ≤ C_b * h ^ β)
    (hXsg : ∀ i : Fin n, m (X i) = ∫ y, y ∂(κ (X i)) ∧
      HasSubgaussianMGF (fun y : ℝ ↦ y - ∫ y', y' ∂(κ (X i))) σsq (κ (X i))) :
    finPiKernel n κ X (Prod.mk X ⁻¹' ((fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
      fun i ↦ (q.1 i, q.2 i)) ⁻¹' {D | t ≤ a_n *
        |clippedLprEstimator K p n h lam0 bound (fun i ↦ (D i).1) (fun i ↦ (D i).2) x₀ -
          m x₀|})) ≤
      ENNReal.ofReal (2 * Real.exp (-(lam0 / (8 * M_K * (σsq : ℝ))) * t ^ 2)) := by
  rw [finPiKernel_apply]; let μY := Measure.pi fun i : Fin n ↦ κ (X i)
  obtain ⟨c_tay, hc0_tay, hQ_tay⟩ := taylorPolyOrder_eq_sum_monomialVec_unconditional
    hp m x₀ hh_pos.ne'
  let Q := EuclideanSpace.taylorPolyOrder ⌊β⌋₊ m x₀
  have hreprod_w : ∑ i : Fin n, lprWeight K p n h lam0 X x₀ i * Q (X i) = m x₀ := by
    have h1 := lprEstimator_reproduces_poly (K := K) hlam0 hh_pos hn hXg c_tay
    exact (lprEstimator_eq_sum_weights K p n h lam0 X (fun i ↦ Q (X i)) x₀).symm.trans
      ((show (fun i ↦ Q (X i)) = fun i ↦ ∑ s, c_tay s *
        EuclideanSpace.monomialVec d p (h⁻¹ • (X i - x₀)) s from funext fun i ↦ hQ_tay (X i)) ▸
          h1.1.trans (h1.2.trans hc0_tay))
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i Y ↦ lprWeight K p n h lam0 X x₀ i * (Y i - m (X i))
  have hsub_Y : Prod.mk X ⁻¹' ((fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
      fun i ↦ (q.1 i, q.2 i)) ⁻¹' {D | t ≤ a_n *
        |clippedLprEstimator K p n h lam0 bound (fun i ↦ (D i).1) (fun i ↦ (D i).2) x₀ -
          m x₀|}) ⊆ {Y | t / (2 * a_n) ≤ |∑ i : Fin n, Z i Y|} := by
    intro Y hY; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hY ⊢
    have hclip := abs_clippedLprEstimator_sub_le (K := K) (p := p) (n := n) (h := h)
      (lam0 := lam0) hm_x₀ X Y x₀
    have hdecomp : lprEstimator K p n h lam0 X Y x₀ - m x₀ = ∑ i : Fin n, Z i Y +
        ∑ i : Fin n, lprWeight K p n h lam0 X x₀ i * (m (X i) - Q (X i)) := by
      rw [lprEstimator_eq_sum_weights, ← hreprod_w, sub_eq_add_neg,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [Z]; ring
    have hbias_le : |∑ i : Fin n, lprWeight K p n h lam0 X x₀ i * (m (X i) - Q (X i))| ≤
        C_b * h ^ β :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by simp_rw [abs_mul]; exact hXb
    have htri : |lprEstimator K p n h lam0 X Y x₀ - m x₀| ≤
        |∑ i : Fin n, Z i Y| + C_b * h ^ β :=
      hdecomp ▸ (abs_add_le _ _).trans (add_le_add le_rfl hbias_le)
    have han_le : t ≤ a_n * |∑ i : Fin n, Z i Y| + C_b := calc
      t ≤ a_n * |clippedLprEstimator K p n h lam0 bound X Y x₀ - m x₀| := hY
      _ ≤ a_n * |lprEstimator K p n h lam0 X Y x₀ - m x₀| :=
          mul_le_mul_of_nonneg_left hclip ha_n.le
      _ ≤ a_n * (|∑ i : Fin n, Z i Y| + C_b * h ^ β) := mul_le_mul_of_nonneg_left htri ha_n.le
      _ = a_n * |∑ i : Fin n, Z i Y| + C_b := by rw [mul_add, mul_left_comm, ha_mul_hb, mul_one]
    rw [div_le_iff₀ (by positivity)]; linarith only [han_le, ht]
  have hZ_indep : iIndepFun Z μY := (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
    (fun i y ↦ lprWeight K p n h lam0 X x₀ i * (y - m (X i)))
    fun i ↦ measurable_const.mul (measurable_id.sub_const _)
  have hZ_sg (i : Fin n) : HasSubgaussianMGF (Z i)
      (⟨lprWeight K p n h lam0 X x₀ i ^ 2, sq_nonneg _⟩ * σsq) μY := by
    have hsg_i : HasSubgaussianMGF (fun y : ℝ ↦ y - m (X i)) σsq (κ (X i)) := by
      rw [(hXsg i).1]; exact (hXsg i).2
    exact (HasSubgaussianMGF.of_map (X := fun y : ℝ ↦ y - m (X i))
      (measurable_pi_apply i).aemeasurable
      (((measurePreserving_eval (fun i ↦ κ (X i)) i).map_eq) ▸ hsg_i)).const_mul _
  have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hZ_indep fun i _ ↦ hZ_sg i
  set c_sum : ℝ≥0 := ∑ i : Fin n, ⟨lprWeight K p n h lam0 X x₀ i ^ 2, sq_nonneg _⟩ * σsq
  have hCb_nn : 0 ≤ C_b := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ ↦ by positivity).trans hXb) (Real.rpow_pos_of_pos hh_pos β)
  have ht_pos : 0 < t := by linarith only [ht, hCb_nn]
  have htail_real : μY.real {Y | t / (2 * a_n) ≤ |∑ i : Fin n, Z i Y|} ≤
      2 * Real.exp (-(lam0 / (8 * M_K * (σsq : ℝ))) * t ^ 2) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg c_sum) with hc0 | hcpos
    · have hcs0 : c_sum = 0 := NNReal.coe_injective hc0.symm
      change HasSubgaussianMGF _ c_sum μY at hsum_sg; rw [hcs0] at hsum_sg
      have hnull : μY {Y | t / (2 * a_n) ≤ |∑ i : Fin n, Z i Y|} = 0 :=
        measure_mono_null (fun Y hY ↦ by
          simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hY ⊢
          intro h0; rw [h0, abs_zero] at hY; linarith [show 0 < t / (2 * a_n) by positivity])
          (ae_iff.mp hsum_sg.ae_eq_zero_of_hasSubgaussianMGF_zero)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
    · refine (hasSubgaussianMGF_measureReal_abs_ge_le hsum_sg (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have hcsum_le : (c_sum : ℝ) ≤ M_K / (lam0 * (n : ℝ) * h ^ d) * (σsq : ℝ) := by
        rw [show (c_sum : ℝ) = (∑ i : Fin n, lprWeight K p n h lam0 X x₀ i ^ 2) *
            (σsq : ℝ) from by
          rw [Finset.sum_mul]; exact (NNReal.coe_sum _ _).trans
            (Finset.sum_congr rfl fun _ _ ↦ rfl)]
        exact mul_le_mul_of_nonneg_right
          (sum_sq_lprWeight_le (p := p) hlam0 hh_pos hKnn hKbd X x₀) hσsq.le
      have hdiv : -(t / (2 * a_n)) ^ 2 / (2 * (c_sum : ℝ)) ≤
          -(t / (2 * a_n)) ^ 2 / (2 * (M_K / (lam0 * (n : ℝ) * h ^ d) * (σsq : ℝ))) := by
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hcsum_le zero_le_two))
      refine hdiv.trans_eq ?_
      have hnh_ne : (n : ℝ) * h ^ d ≠ 0 := (by positivity : 0 < (n : ℝ) * h ^ d).ne'
      rw [neg_div, div_pow, mul_pow, show a_n ^ 2 = (n : ℝ) * h ^ d from hnh_eq.symm]
      field_simp [hnh_ne, hMK.ne', hlam0.ne', hσsq.ne']; ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top μY _)]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub_Y).trans htail_real)

/-- **Full finite-sample exponential concentration for clipped local polynomial estimators**:
given `0 < β`, `0 ≤ Kβ`, `⌊β⌋₊ ≤ p`, `(max β p)`-regular kernel `K` with integrable `(2 * β)`
moment, strong density `(c₀, r₀, μmin, μmax)`, sub-Gaussian `(c₁, c₂)`, and `bound ≥ B_sg`, there
exist `lam0, ρ₁, ρ₂ > 0` depending only on these parameters such that at `h = n ^ (-1 / (2*β+d))`,
for any such distribution on `(A, pX)` with Hölder smooth `m` on `A`, `n ≥ 1`, `x₀ ∈ A`, `t > 0`,
`ℙ(n ^ (β / (2 * β + d)) * |clipped - m x₀| ≥ t) ≤ ρ₁ * exp (-ρ₂ * t ^ 2)`. -/
theorem clippedLprEstimator_concentration (d p : ℕ) {β Kβ c₀ r₀ μmin μmax c₁ c₂ bound : ℝ}
    (hβ : 0 < β) (hKβ : 0 ≤ Kβ) (hc₀ : 0 < c₀) (hr₀ : 0 < r₀)
    (hμmin : 0 < μmin) (hμmax : μmin ≤ μmax) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbound : subgaussianTailMeanBound c₁ c₂ ≤ bound) (hp : ⌊β⌋₊ ≤ p)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsRegularKernel (max β p) K)
    (hKint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖ ^ (2 * β)) * K u) volume) :
    ∃ lam0 > 0, ∃ ρ₁ > 0, ∃ ρ₂ > 0,
      ∀ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
        (A : Set (EuclideanSpace ℝ (Fin d))) (pX : EuclideanSpace ℝ (Fin d) → ℝ)
        (m : EuclideanSpace ℝ (Fin d) → ℝ),
        HasUniformCondSubgaussianTail c₁ c₂ P →
        IsCompact A → MeasureTheory.IsRegularSet c₀ r₀ A →
        P.map Prod.fst = volume.withDensity (fun x ↦ ENNReal.ofReal (pX x)) →
        (∀ x ∉ A, pX x = 0) → (∀ x ∈ A, μmin ≤ pX x ∧ pX x ≤ μmax) → Measurable pX →
        (m =ᵐ[P.map Prod.fst] fun x ↦ ∫ y, y ∂(condDistrib Prod.snd Prod.fst P x)) →
        IsHolderSmoothOn β Kβ m A →
        ∀ (n : ℕ), 1 ≤ n →
        let h := (n : ℝ) ^ (-(1 : ℝ) / (2 * β + d))
        ∀ x₀ ∈ A, ∀ t : ℝ, 0 < t →
        (Measure.pi fun _ : Fin n ↦ P).real
          {D | t ≤ (n : ℝ) ^ (β / (2 * β + d)) *
            |clippedLprEstimator K p n h lam0 bound
              (fun i ↦ (D i).1) (fun i ↦ (D i).2) x₀ - m x₀|} ≤
          ρ₁ * Real.exp (-ρ₂ * t ^ 2) := by
  have hKβ_reg : IsRegularKernel β K := hK.mono hβ (le_max_left _ _)
  obtain ⟨M_K, hMK, hMK_bd⟩ := hKβ_reg.exists_sup_bound
  obtain ⟨lam0, hlam0, hpop_direct⟩ :=
    lprPopulationGram_minRayleigh_pos d p hc₀ hr₀ hμmin hK.nonneg hK.exists_pos_lower
  obtain ⟨C_g, hCg_pos, c_g, hcg, hgram⟩ :=
    lprGramMatrix_minRayleigh_concentration d p (hμmin.trans_le hμmax) hK (le_max_right β p) hlam0
  obtain ⟨C_b, _, C_b2, hCb2_pos, c_b, hcb, hbias⟩ :=
    lprEstimator_bias_concentration d p hKβ (hμmin.trans_le hμmax) hlam0 hKβ_reg hKint
  have hbound_pos : 0 < bound := (subgaussianTailMeanBound_pos hc₁ hc₂).trans_le hbound
  set σsq : ℝ≥0 := subgaussianTailVarProxy c₁ c₂
  have hσsq_pos : 0 < (σsq : ℝ) := subgaussianTailVarProxy_pos c₁ hc₂
  set c_noise : ℝ := lam0 / (8 * M_K * (σsq : ℝ))
  set c_rare : ℝ := min c_g c_b; have hc_rare : 0 < c_rare := lt_min hcg hcb
  set ρ₂ : ℝ := min c_noise (c_rare / (4 * bound ^ 2))
  have hρ₂ : 0 < ρ₂ := lt_min (by positivity) (by positivity)
  set ρ₁ : ℝ := max (Real.exp (4 * C_b ^ 2 * ρ₂)) (C_g + C_b2 + 2)
  refine ⟨lam0, hlam0, ρ₁, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), ρ₂, hρ₂,
    fun P _ A pX m hP hAcomp hAreg hPeq hpzero hpbounds hpmeas hm_ae hm_hold n hn x₀ hx₀ t ht ↦ ?_⟩
  let h := (n : ℝ) ^ (-(1 : ℝ) / (2 * β + d)); let P_X := P.map Prod.fst
  have hPX_strong : HasStrongDensity c₀ r₀ μmin μmax P_X := hasStrongDensity_iff.mpr
    ⟨inferInstance, A, pX, hAcomp, hAreg, hPeq, hpzero, hpbounds, hpmeas⟩
  let κ := condDistrib Prod.snd Prod.fst P
  have hm_x₀_bd : |m x₀| ≤ bound := abs_le_of_ae_le_on_regular hμmin hAreg hPeq hpbounds
    (isHolderSmoothOn_iff.mp hm_hold).2.2.1.continuousOn (by
      filter_upwards [hm_ae, hasSubgaussianMGF_condDistrib_of_tail hP] with x hmx hsg
      exact hmx ▸ hsg.2.1.trans hbound) x₀ hx₀
  set a_n : ℝ := (n : ℝ) ^ (β / (2 * β + d)); have hexp_pos : 0 < 2 * β + d := by positivity
  have ha_n_pos : 0 < a_n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hh_le_one : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hexp_pos.le)
  have ha_mul_hb : a_n * h ^ β = 1 := by
    dsimp [a_n, h]; rw [← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_add (Nat.cast_pos.mpr hn),
      show β / (2 * β + d) + -(1 : ℝ) / (2 * β + d) * β = 0 by field_simp [hexp_pos.ne']; ring,
      Real.rpow_zero]
  have hnh_eq_an2 : (n : ℝ) * h ^ d = a_n ^ 2 := by
    have hpos : (1 : ℝ) + -(1 : ℝ) / (2 * β + d) * d ≠ 0 := by
      rw [show (1 : ℝ) + -(1 : ℝ) / (2 * β + d) * d = 2 * β / (2 * β + d) by
        field_simp [hexp_pos.ne']; ring]; positivity
    dsimp [a_n, h]; rw [← Real.rpow_natCast ((n : ℝ) ^ _) d, ← Real.rpow_mul (Nat.cast_nonneg n),
      ← Real.rpow_one_add' (Nat.cast_nonneg n) hpos, ← Real.rpow_natCast (_ : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; field_simp [hexp_pos.ne']; ring
  by_cases ht_big : 2 * a_n * bound < t
  · rw [show {D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | t ≤ a_n *
        |clippedLprEstimator K p n h lam0 bound (fun i ↦ (D i).1)
          (fun i ↦ (D i).2) x₀ - m x₀|} = ∅ from Set.eq_empty_of_forall_notMem fun D hD ↦ by
      have hdiff : |clippedLprEstimator K p n h lam0 bound (fun i ↦ (D i).1)
          (fun i ↦ (D i).2) x₀ - m x₀| ≤ 2 * bound := ((abs_sub _ _).trans (add_le_add
        (abs_clippedLprEstimator_le (K := K) (p := p) (n := n) (h := h)
          (lam0 := lam0) hbound_pos.le _ _ x₀) hm_x₀_bd)).trans_eq (by ring)
      exact not_le.mpr ((mul_le_mul_of_nonneg_left hdiff ha_n_pos.le).trans_lt <|
        by simpa only [mul_assoc, mul_left_comm] using ht_big) hD, measureReal_empty]
    positivity
  push Not at ht_big
  by_cases ht_small : t ≤ 2 * C_b
  · refine measureReal_le_one.trans ((Real.one_le_exp_iff.mpr ?_).trans <| by
      rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ht.le ht_small 2).trans_eq
      (by ring : (2 * C_b) ^ 2 = 4 * C_b ^ 2)) hρ₂.le]
  push Not at ht_small
  have ht2_nh : t ^ 2 / (4 * bound ^ 2) ≤ (n : ℝ) * h ^ d := by
    rw [hnh_eq_an2, div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ ht.le ht_big 2).trans_eq (by ring)
  have hAreg' := MeasureTheory.isRegularSet_iff.mp hAreg
  have hPAc : P_X Aᶜ = 0 := by
    dsimp only [P_X]; rw [hPeq, withDensity_apply _ hAreg'.2.2.1.compl,
      lintegral_eq_zero_iff hpmeas.ennreal_ofReal]
    filter_upwards [ae_restrict_mem hAreg'.2.2.1.compl] with x hx; simp [hpzero x hx]
  have hPA : P_X A = 1 := (prob_compl_eq_zero_iff (μ := P_X) hAreg'.2.2.1).mp hPAc
  have hpop_x₀ : 2 * lam0 ≤ (lprPopulationGram K p h P_X x₀).minRayleigh := by
    dsimp only [P_X]; rw [hPeq]
    refine hpop_direct A pX hAreg hpmeas (fun x hx ↦ (hpbounds x hx).1) x₀ hx₀ h
      ⟨hh_pos, hh_le_one⟩ fun s t' ↦ ?_
    rw [← hPeq]; exact integrable_lprPopulationGram_integrand_of_compact hK.measurable
      ⟨M_K, fun u ↦ (abs_of_nonneg (hK.nonneg u)).symm ▸ (hMK_bd u).2⟩ hAcomp hPAc
      (hPA.symm ▸ ENNReal.one_ne_top) p h x₀ s t'
  let μX := Measure.pi fun _ : Fin n ↦ P_X
  have hS_sg_cond : ∀ᵐ x ∂P_X, m x = ∫ y, y ∂(κ x) ∧
      HasSubgaussianMGF (fun y : ℝ ↦ y - ∫ y', y' ∂(κ x)) σsq (κ x) := by
    filter_upwards [hm_ae, hasSubgaussianMGF_condDistrib_of_tail hP] with x hmx hsg
    exact ⟨hmx, hsg.2.2⟩
  have hS_sg_pi : ∀ᵐ X ∂μX, ∀ i : Fin n, m (X i) = ∫ y, y ∂(κ (X i)) ∧
      HasSubgaussianMGF (fun y : ℝ ↦ y - ∫ y', y' ∂(κ (X i))) σsq (κ (X i)) :=
    ae_all_iff.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P_X) i).ae hS_sg_cond
  let BadGram : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {X | (lprGramMatrix K p n h X x₀).minRayleigh < lam0}
  let BadBias : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {X | C_b * h ^ β < ∑ i : Fin n, |lprWeight K p n h lam0 X x₀ i| *
      |m (X i) - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ m x₀ (X i)|}
  let pairPi : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) →
      Fin n → EuclideanSpace ℝ (Fin d) × ℝ := fun q i ↦ (q.1 i, q.2 i)
  have hpair_meas : Measurable pairPi := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {D | t ≤ a_n * |clippedLprEstimator K p n h lam0 bound
      (fun i ↦ (D i).1) (fun i ↦ (D i).2) x₀ - m x₀|}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const <| measurable_const.mul <|
    continuous_abs.measurable.comp (((measurable_clippedLprEstimator hK.measurable p n h lam0
      bound).comp ((measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp (measurable_pi_apply i)).prodMk
      ((measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)).prodMk
      measurable_const))).sub_const (m x₀))
  have hmk : IsMarkovKernel (finPiKernel n κ) := isMarkovKernel_finPiKernel n κ
  have hLHS_eq : (Measure.pi fun _ : Fin n ↦ P).real E =
      (∫⁻ X, finPiKernel n κ X (Prod.mk X ⁻¹' (pairPi ⁻¹' E)) ∂μX).toReal := by
    rw [← map_compProd_finPiKernel_eq_pi n P, measureReal_def,
      Measure.map_apply hpair_meas hE_meas, Measure.compProd_apply (hpair_meas hE_meas)]
  let BadMeas : Set (Fin n → EuclideanSpace ℝ (Fin d)) := toMeasurable μX (BadGram ∪ BadBias)
  have hBadMeas_le : μX BadMeas ≤
      ENNReal.ofReal ((C_g + C_b2) * Real.exp (-c_rare * (n : ℝ) * h ^ d)) := by
    rw [measure_toMeasurable, ← ENNReal.ofReal_toReal (measure_ne_top μX (BadGram ∪ BadBias))]
    refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans <|
      (add_le_add (hgram P_X hPX_strong x₀ h hh_pos hpop_x₀ n) (hbias P_X A m
        inferInstance hPAc (measureReal_le_of_hasStrongDensity hPX_strong)
        hm_hold x₀ hx₀ h hh_pos n)).trans ?_)
    let hexp_le {c : ℝ} (hc : c_rare ≤ c) := Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (neg_le_neg hc) (Nat.cast_nonneg n)) (pow_nonneg hh_pos.le d)
    exact (add_le_add (mul_le_mul_of_nonneg_left (hexp_le (min_le_left _ _)) hCg_pos.le)
      (mul_le_mul_of_nonneg_left (hexp_le (min_le_right _ _)) hCb2_pos.le)).trans_eq (by ring)
  have hae_lint : ∀ᵐ X ∂μX, finPiKernel n κ X (Prod.mk X ⁻¹' (pairPi ⁻¹' E)) ≤
      BadMeas.indicator (fun _ ↦ (1 : ℝ≥0∞)) X +
        ENNReal.ofReal (2 * Real.exp (-c_noise * t ^ 2)) := by
    filter_upwards [hS_sg_pi] with X hXsg
    by_cases hbad : X ∈ BadMeas
    · rw [Set.indicator_of_mem hbad]
      exact (measure_mono (Set.subset_univ _)).trans (prob_le_one.trans le_self_add)
    · have hnot : X ∉ BadGram ∪ BadBias := fun hmem ↦ hbad (subset_toMeasurable _ _ hmem)
      rw [Set.mem_union, not_or] at hnot; rw [Set.indicator_of_notMem hbad, zero_add]
      exact finPiKernel_good_event_le hh_pos hn hlam0 hMK hσsq_pos ha_n_pos ha_mul_hb hnh_eq_an2
        ht_small hKβ_reg.nonneg (fun u ↦ (hMK_bd u).2) hp hm_x₀_bd (not_lt.mp hnot.1)
        (not_lt.mp hnot.2) hXsg
  have hlint_le : ∫⁻ X, finPiKernel n κ X (Prod.mk X ⁻¹' (pairPi ⁻¹' E)) ∂μX ≤
      ENNReal.ofReal ((C_g + C_b2) * Real.exp (-c_rare * (n : ℝ) * h ^ d) +
        2 * Real.exp (-c_noise * t ^ 2)) := calc
    _ ≤ ∫⁻ X, BadMeas.indicator (fun _ ↦ (1 : ℝ≥0∞)) X +
          ENNReal.ofReal (2 * Real.exp (-c_noise * t ^ 2)) ∂μX := lintegral_mono_ae hae_lint
    _ = μX BadMeas + ENNReal.ofReal (2 * Real.exp (-c_noise * t ^ 2)) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_indicator (measurableSet_toMeasurable μX _), setLIntegral_one,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal ((C_g + C_b2) * Real.exp (-c_rare * (n : ℝ) * h ^ d)) +
          ENNReal.ofReal (2 * Real.exp (-c_noise * t ^ 2)) := add_le_add hBadMeas_le le_rfl
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  rw [hLHS_eq]; refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le).trans ?_
  have hexp_rare : Real.exp (-c_rare * (n : ℝ) * h ^ d) ≤ Real.exp (-ρ₂ * t ^ 2) :=
    Real.exp_le_exp.mpr <| by
      have h1 : ρ₂ * t ^ 2 ≤ c_rare * ((n : ℝ) * h ^ d) :=
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_left ht2_nh hc_rare.le)
      linarith only [h1, show c_rare * (n : ℝ) * h ^ d = c_rare * ((n : ℝ) * h ^ d) by ring]
  have hexp_noise : Real.exp (-c_noise * t ^ 2) ≤ Real.exp (-ρ₂ * t ^ 2) :=
    Real.exp_le_exp.mpr <| by
      rw [neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (sq_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left hexp_rare (by positivity))
    (mul_le_mul_of_nonneg_left hexp_noise zero_le_two)).trans ?_
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end MainConcentration

/-! ### 5. Standard Gaussian Density Kernel Moment Integrability and Joint Non-Vacuity Witness -/

section Witnesses

/-- For every `d : ℕ` and `s ≥ 0`, `(1 + ‖u‖ ^ s) * gaussianDensityKernel d u` is integrable over
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_one_add_rpow_mul_gaussianDensityKernel (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖ ^ s) * gaussianDensityKernel d u)
      volume := by
  set k := Nat.ceil (s / 2)
  have hexp_bound (u : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖u‖ ^ s) * Real.exp (-‖u‖ ^ 2 / 4) ≤ 2 + 4 ^ k * k.factorial := by
    have hpow : ‖u‖ ^ s ≤ 1 + (‖u‖ ^ 2) ^ k := (le_or_gt ‖u‖ 1).elim
      (fun h ↦ by linarith [Real.rpow_le_one (norm_nonneg u) h hs, pow_nonneg (sq_nonneg ‖u‖) k])
      fun h ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg u)]
        linarith [Real.rpow_le_rpow_of_exponent_le h.le (by linarith [Nat.le_ceil (s / 2)] :
          s ≤ 2 * (k : ℝ))]
    have hd := Real.pow_div_factorial_le_exp (x := ‖u‖ ^ 2 / 4) (by positivity) k
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hd
    have hexp : (‖u‖ ^ 2) ^ k * Real.exp (-‖u‖ ^ 2 / 4) ≤ (4 : ℝ) ^ k * k.factorial :=
      (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _)).trans_eq <| by
        rw [mul_right_comm, ← Real.exp_add, show ‖u‖ ^ 2 / 4 + -‖u‖ ^ 2 / 4 = 0 by ring,
          Real.exp_zero, one_mul]
    have hexp_le1 : Real.exp (-‖u‖ ^ 2 / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖u‖])
    nlinarith [Real.exp_pos (-‖u‖ ^ 2 / 4)]
  have hint_half : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2 / 4))
      volume := by
    rw [show (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2 / 4)) =
        fun u ↦ ∏ j : Fin d, Real.exp (-(1 / 4 : ℝ) *
          ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm u j) ^ 2) from funext fun u ↦ by
        rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]; congr 1
        simp [← Finset.mul_sum, Real.norm_eq_abs, sq_abs]; ring]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _) |>.mpr
      (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4))
  refine (hint_half.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 + 4 ^ k * k.factorial))).mono'
    (((measurable_const.add (continuous_norm.measurable.pow_const s)).mul
      (measurable_gaussianDensityKernel d)).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianDensityKernel_nonneg d u)),
    gaussianDensityKernel_apply, show Real.exp (-‖u‖ ^ 2 / 2) =
      Real.exp (-‖u‖ ^ 2 / 4) * Real.exp (-‖u‖ ^ 2 / 4) by rw [← Real.exp_add]; congr 1; ring]
  calc (1 + ‖u‖ ^ s) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (Real.exp (-‖u‖ ^ 2 / 4) * Real.exp (-‖u‖ ^ 2 / 4)))
      = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (((1 + ‖u‖ ^ s) * Real.exp (-‖u‖ ^ 2 / 4)) * Real.exp (-‖u‖ ^ 2 / 4)) := by ring
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          ((2 + 4 ^ k * k.factorial) * Real.exp (-‖u‖ ^ 2 / 4)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hexp_bound u) (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

private lemma gaussianKernel_shift_eq {α : Type*} [MeasurableSpace α] {m : α → ℝ}
    (hm : Measurable m) (x : α) :
    ((Kernel.id ×ₖ Kernel.const α (gaussianReal 0 1)).map (fun q : α × ℝ ↦ m q.1 + q.2)) x =
      (gaussianReal 0 1).map (fun ε ↦ m x + ε) := by
  have hm1 : Measurable (fun q : α × ℝ ↦ m q.1 + q.2) := (hm.comp measurable_fst).add measurable_snd
  rw [Kernel.map_apply _ hm1, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm1 measurable_prodMk_left]; rfl

private lemma hasSubgaussianMGF_gaussianReal_zero_one : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
  ⟨fun r ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) r,
    fun r ↦ by rw [mgf_id_gaussianReal]; simp⟩

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`): `volume.restrict`
on `closedUnitCube d`, `(3/2, 1)`-Hölder `m(x) = x₀ ^ 2`, `N(0, 1)` noise, and
`gaussianDensityKernel` jointly satisfy `clippedLprEstimator_concentration` for `p = 1`. -/
theorem exists_clippedLprEstimator_concentration_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ (lam0 ρ₁ ρ₂ : ℝ) (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)),
      0 < lam0 ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
      HasUniformCondSubgaussianTail (2 * Real.exp (1 / 2)) (1 / 8) P ∧
      HasStrongDensity (((4 * Real.sqrt d)⁻¹) ^ d) 1 1 1 (P.map Prod.fst) ∧
      ∀ (n : ℕ), 1 ≤ n →
        let h := (n : ℝ) ^ (-(1 : ℝ) / (2 * (3 / 2 : ℝ) + d))
        ∀ x₀ ∈ EuclideanSpace.closedUnitCube d, ∀ t : ℝ, 0 < t →
        (Measure.pi fun _ : Fin n ↦ P).real
          {D | t ≤ (n : ℝ) ^ ((3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + d)) *
            |clippedLprEstimator (gaussianDensityKernel d) 1 n h lam0
              (subgaussianTailMeanBound (2 * Real.exp (1 / 2)) (1 / 8))
              (fun i ↦ (D i).1) (fun i ↦ (D i).2) x₀ - (x₀ ⟨0, hd⟩) ^ 2|} ≤
          ρ₁ * Real.exp (-ρ₂ * t ^ 2) := by
  let A := EuclideanSpace.closedUnitCube d
  let pX : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator fun _ ↦ 1
  let P_X : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict A
  let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (x ⟨0, hd⟩) ^ 2
  have hm_meas : Measurable m :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hd⟩ : Fin d)).continuous.pow 2).measurable
  let P : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (P_X.prod (gaussianReal 0 1)).map (fun q ↦ (q.1, m q.1 + q.2))
  have hP_strong : HasStrongDensity (((4 * Real.sqrt d)⁻¹) ^ d) 1 1 1 P_X :=
    EuclideanSpace.hasStrongDensity_restrict_closedUnitCube d
  have hPX_prob : IsProbabilityMeasure P_X := (hasStrongDensity_iff.mp hP_strong).1
  have hmap_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (q.1, m q.1 + q.2)) :=
    measurable_fst.prodMk ((hm_meas.comp measurable_fst).add measurable_snd)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hPfst : P.map Prod.fst = P_X := by
    dsimp only [P]; rw [Measure.map_map measurable_fst hmap_meas]; simp [Function.comp_def]
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
    (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (gaussianReal 0 1)).map
      fun q ↦ m q.1 + q.2
  have hκ_eq : condDistrib Prod.snd Prod.fst P =ᵐ[P_X] κ := by
    have hκ_eq' : condDistrib Prod.snd Prod.fst P =ᵐ[P.map Prod.fst] κ := by
      refine condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
        measurable_snd.aemeasurable ?_
      rw [hPfst]; ext s hs
      rw [show (fun x : EuclideanSpace ℝ (Fin d) × ℝ ↦ (x.1, x.2)) = id from rfl, Measure.map_id]
      dsimp only [P]
      rw [Measure.compProd_apply hs, Measure.map_apply hmap_meas hs,
        Measure.prod_apply (hmap_meas hs)]
      refine lintegral_congr fun x ↦ ?_
      rw [gaussianKernel_shift_eq hm_meas x,
        Measure.map_apply (measurable_const_add (m x)) (measurable_prodMk_left hs)]; rfl
    simpa only [hPfst] using hκ_eq'
  have hPA : ∀ᵐ x ∂P_X, x ∈ A := ae_restrict_mem (EuclideanSpace.measurableSet_closedUnitCube d)
  have hm_int : Integrable Prod.snd P := by
    dsimp only [P]
    rw [integrable_map_measure measurable_snd.aestronglyMeasurable hmap_meas.aemeasurable]
    refine (Integrable.of_bound (hm_meas.comp measurable_fst).aestronglyMeasurable 1 ?_).add
      (hasSubgaussianMGF_gaussianReal_zero_one.integrable.comp_snd (μ := P_X))
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P_X)
      (ν := gaussianReal 0 1)).ae hPA] with q hq
    have h01 := Set.mem_Icc.mp (EuclideanSpace.mem_closedUnitCube.mp hq ⟨0, hd⟩)
    dsimp only [Function.comp_apply, m]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith
  have hP_tail : HasUniformCondSubgaussianTail (2 * Real.exp (1 / 2)) (1 / 8) P := by
    refine ⟨by positivity, by norm_num, hP_prob, hm_int, @fun _ ↦ ?_⟩
    rw [hPfst]; filter_upwards [hPA, hκ_eq] with x hx hkx t ht
    rw [hkx, gaussianKernel_shift_eq hm_meas x, measureReal_def,
      Measure.map_apply (measurable_const_add (m x))
        (isClosed_le continuous_const continuous_abs).measurableSet]
    have h01 := Set.mem_Icc.mp (EuclideanSpace.mem_closedUnitCube.mp hx ⟨0, hd⟩)
    have hmx_bd : |m x| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    by_cases ht2 : t ≤ 2
    · have hle1 : (gaussianReal 0 1 ((fun ε ↦ m x + ε) ⁻¹' {y | t ≤ |y|})).toReal ≤ 1 := by
        rw [← measureReal_def]; exact measureReal_le_one
      have hexp : 1 ≤ Real.exp ((1 / 2 : ℝ) + -(1 / 8 : ℝ) * t ^ 2) :=
        Real.one_le_exp (by nlinarith [pow_le_pow_left₀ ht.le ht2 2])
      rw [mul_assoc, ← Real.exp_add]; linarith
    · push Not at ht2
      have hsub : (fun ε ↦ m x + ε) ⁻¹' {y | t ≤ |y|} ⊆ {ε : ℝ | t / 2 ≤ |ε|} := fun ε hε ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hε ⊢
        linarith [(abs_add_le (m x) ε).trans' hε]
      have htail := hasSubgaussianMGF_measureReal_abs_ge_le hasSubgaussianMGF_gaussianReal_zero_one
        (r := t / 2) (by positivity)
      simp only [NNReal.coe_one, mul_one, id_eq, show (-(t / 2) ^ 2 / 2 : ℝ) = -(1 / 8 : ℝ) * t ^ 2
        by ring] at htail
      rw [← measureReal_def]; exact ((measureReal_mono hsub).trans htail).trans (by
        nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.exp_pos (-(1 / 8 : ℝ) * t ^ 2)])
  have hm_ae_mean : m =ᵐ[P.map Prod.fst] fun x ↦ ∫ y, y ∂(condDistrib Prod.snd Prod.fst P x) := by
    have hgi : Integrable (fun ε : ℝ ↦ ε) (gaussianReal 0 1) :=
      hasSubgaussianMGF_gaussianReal_zero_one.integrable
    rw [hPfst]; filter_upwards [hκ_eq] with x hkx
    rw [hkx, gaussianKernel_shift_eq hm_meas x, integral_map (f := fun y : ℝ ↦ y)
      (measurable_const_add (m x)).aemeasurable measurable_id.aestronglyMeasurable,
      integral_add (integrable_const (m x)) hgi, integral_const, probReal_univ, one_smul,
      integral_id_gaussianReal, add_zero]
  have hc₀_pos : 0 < ((4 * Real.sqrt d)⁻¹) ^ d := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity); positivity
  obtain ⟨lam0, hlam0, ρ₁, hρ₁, ρ₂, hρ₂, hconc⟩ :=
    clippedLprEstimator_concentration d 1 (β := 3 / 2) (Kβ := 1)
      (c₀ := ((4 * Real.sqrt d)⁻¹) ^ d) (r₀ := 1) (μmin := 1) (μmax := 1)
      (c₁ := 2 * Real.exp (1 / 2)) (c₂ := 1 / 8)
      (bound := subgaussianTailMeanBound (2 * Real.exp (1 / 2)) (1 / 8))
      (by norm_num) zero_le_one hc₀_pos one_pos one_pos le_rfl (by positivity) (by norm_num)
      le_rfl ((Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)).le
      (isRegularKernel_gaussianDensityKernel (by positivity))
      (integrable_one_add_rpow_mul_gaussianDensityKernel d (by norm_num : 0 ≤ 2 * (3 / 2 : ℝ)))
  exact ⟨lam0, ρ₁, ρ₂, P, hlam0, hρ₁, hρ₂, hP_tail, hPfst ▸ hP_strong, fun n hn x₀ hx₀ t ht ↦
    hconc P A pX m hP_tail (EuclideanSpace.isCompact_closedUnitCube d)
      (EuclideanSpace.isRegularSet_closedUnitCube d) (by
        rw [hPfst]; dsimp only [P_X]
        rw [← withDensity_indicator_one (EuclideanSpace.measurableSet_closedUnitCube d)]
        congr 1; ext x; by_cases hx : x ∈ A <;> simp [pX, A, hx])
      (fun x hx ↦ by simp [pX, hx]) (fun x hx ↦ by simp [pX, hx])
      (measurable_const.indicator (EuclideanSpace.measurableSet_closedUnitCube d))
      hm_ae_mean (isHolderSmoothOn_coord_sq_closedUnitCube hd) n hn x₀ hx₀ t ht⟩

end Witnesses

end ProbabilityTheory
end
