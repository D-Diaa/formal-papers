module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Sign-Biased Rademacher Product Measures and Coordinate-Flip Likelihood Scores

This module defines sign-biased Rademacher measures `InformationTheory.signBiasMeasure` and
their `d`-fold product laws `InformationTheory.signBiasPi` on `Fin d → ℝ`, establishes
sub-Gaussian moment generating function bounds for centered linear combinations, proves exact
coordinate-flip Radon–Nikodym likelihood score identities and KL divergences under
`ProbabilityTheory.hypercubeFlip`, and derives the Donsker–Varadhan sub-Gaussian projection
inequality `InformationTheory.sum_sq_integral_sub_le_two_mul_toReal_klDiv`.

## Main declarations

* `InformationTheory.boolSign`, `InformationTheory.signBiasMeasure`,
  `InformationTheory.isProbabilityMeasure_signBiasMeasure`,
  `InformationTheory.integral_signBiasMeasure`, `InformationTheory.integral_id_signBiasMeasure`.
* `InformationTheory.signBiasMeasure_not_eq_withDensity`,
  `InformationTheory.klDiv_signBiasMeasure_not`, `InformationTheory.klDiv_signBiasMeasure_not_le`.
* `InformationTheory.signBiasPi`, `InformationTheory.isProbabilityMeasure_signBiasPi`,
  `InformationTheory.signBiasPi_hasSubgaussianMGF_centered`,
  `InformationTheory.signBiasPi_hasSubgaussianMGF_sum`,
  `InformationTheory.integral_exp_sum_signBiasPi_le`.
* `InformationTheory.signBiasPi_flip_eq_withDensity`,
  `InformationTheory.signBiasPi_rnDeriv_flip`,
  `InformationTheory.signBiasPi_toReal_rnDeriv_flip_sub_one`,
  `InformationTheory.klDiv_signBiasPi_flip`, `InformationTheory.klDiv_signBiasPi_flip_le`.
* `InformationTheory.sum_sq_integral_sub_le_two_mul_toReal_klDiv`.
* `InformationTheory.klDiv_le_of_le_smul`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Sign-biased Rademacher measures and product laws -/

section SignBias

/-- Signed Rademacher value `boolSign b ∈ {-1, 1}` attached to a Boolean `b : Bool`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `InformationTheory.boolSign`. -/
lemma boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 := rfl

/-- Signed Rademacher value of `true` is `1`. -/
@[simp, grind =] lemma boolSign_true : boolSign true = 1 := rfl

/-- Signed Rademacher value of `false` is `-1`. -/
@[simp, grind =] lemma boolSign_false : boolSign false = -1 := rfl

/-- Negating a Boolean negates its signed Rademacher value. -/
@[simp, grind =] lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num

/-- Every signed Rademacher value squares to `1`. -/
@[simp, grind =] lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Product of `boolSign b` with itself equals `1`. -/
@[simp, grind =] lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num

/-- Every signed Rademacher value lies in `{1, -1}`. -/
lemma boolSign_eq_one_or_neg_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp

/-- `boolSign : Bool → ℝ` is injective. -/
lemma boolSign_injective : Function.Injective boolSign := by
  intro a b hab
  cases a <;> cases b <;>
    first | rfl | (simp only [boolSign_true, boolSign_false] at hab; norm_num at hab)

/-- Sign-biased Rademacher measure on `ℝ` with parameter `δ : ℝ` and sign bit `b : Bool`. -/
noncomputable def signBiasMeasure (δ : ℝ) (b : Bool) : Measure ℝ :=
  ENNReal.ofReal ((1 + δ * boolSign b) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - δ * boolSign b) / 2) • Measure.dirac (-1)

/-- Definitional unfolding of `InformationTheory.signBiasMeasure`. -/
lemma signBiasMeasure_def (δ : ℝ) (b : Bool) :
    signBiasMeasure δ b =
      ENNReal.ofReal ((1 + δ * boolSign b) / 2) • Measure.dirac 1 +
        ENNReal.ofReal ((1 - δ * boolSign b) / 2) • Measure.dirac (-1) := rfl

/-- `signBiasMeasure δ b` is a finite measure for every `δ : ℝ` and `b : Bool`. -/
instance instIsFiniteMeasureSignBiasMeasure (δ : ℝ) (b : Bool) :
    IsFiniteMeasure (signBiasMeasure δ b) := by
  refine ⟨?_⟩; rw [signBiasMeasure_def, add_apply, smul_apply, smul_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

private lemma one_add_mul_boolSign_nonneg {δ : ℝ} (hδ : |δ| ≤ 1) (b : Bool) :
    0 ≤ 1 + δ * boolSign b := by
  have h := abs_le.1 hδ
  cases b <;> simp only [boolSign_true, boolSign_false, mul_one, mul_neg] <;> linarith

private lemma one_sub_mul_boolSign_nonneg {δ : ℝ} (hδ : |δ| ≤ 1) (b : Bool) :
    0 ≤ 1 - δ * boolSign b := by
  have h := abs_le.1 hδ
  cases b <;> simp only [boolSign_true, boolSign_false, mul_one, mul_neg] <;> linarith

private lemma one_add_mul_boolSign_pos {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    0 < 1 + δ * boolSign b := by
  have h := abs_lt.1 hδ
  cases b <;> simp only [boolSign_true, boolSign_false, mul_one, mul_neg] <;> linarith

private lemma one_sub_mul_boolSign_pos {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    0 < 1 - δ * boolSign b := by
  have h := abs_lt.1 hδ
  cases b <;> simp only [boolSign_true, boolSign_false, mul_one, mul_neg] <;> linarith

/-- When `|δ| ≤ 1`, `signBiasMeasure δ b` is a probability measure. -/
theorem isProbabilityMeasure_signBiasMeasure {δ : ℝ} (hδ : |δ| ≤ 1) (b : Bool) :
    IsProbabilityMeasure (signBiasMeasure δ b) := by
  refine ⟨?_⟩; rw [signBiasMeasure_def, add_apply, smul_apply, smul_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (div_nonneg (one_add_mul_boolSign_nonneg hδ b) zero_le_two)
    (div_nonneg (one_sub_mul_boolSign_nonneg hδ b) zero_le_two),
    show (1 + δ * boolSign b) / 2 + (1 - δ * boolSign b) / 2 = 1 by ring, ENNReal.ofReal_one]

/-- Evaluation of `signBiasMeasure δ b` on a measurable set `s : Set ℝ`. -/
@[grind =] theorem signBiasMeasure_apply {δ : ℝ} {b : Bool} {s : Set ℝ}
    (hs : MeasurableSet s) :
    signBiasMeasure δ b s =
      ENNReal.ofReal ((1 + δ * boolSign b) / 2) * s.indicator 1 1 +
        ENNReal.ofReal ((1 - δ * boolSign b) / 2) * s.indicator 1 (-1) := by
  rw [signBiasMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

/-- The mass of `{1}` under `signBiasMeasure δ b`. -/
@[simp, grind =] theorem signBiasMeasure_singleton_one (δ : ℝ) (b : Bool) :
    signBiasMeasure δ b {1} = ENNReal.ofReal ((1 + δ * boolSign b) / 2) := by
  rw [signBiasMeasure_apply (measurableSet_singleton 1)]
  simp [show (-1 : ℝ) ∉ ({1} : Set ℝ) by norm_num]

/-- The mass of `{-1}` under `signBiasMeasure δ b`. -/
@[simp, grind =] theorem signBiasMeasure_singleton_neg_one (δ : ℝ) (b : Bool) :
    signBiasMeasure δ b {-1} = ENNReal.ofReal ((1 - δ * boolSign b) / 2) := by
  rw [signBiasMeasure_apply (measurableSet_singleton (-1))]
  simp [show (1 : ℝ) ∉ ({-1} : Set ℝ) by norm_num]

/-- Almost every point under `signBiasMeasure δ b` lies in `{1, -1}`. -/
theorem signBiasMeasure_ae_mem_pair (δ : ℝ) (b : Bool) :
    ∀ᵐ x ∂(signBiasMeasure δ b), x = 1 ∨ x = -1 := by
  have hset : {x : ℝ | ¬(x = 1 ∨ x = -1)} = ({1} ∪ {-1} : Set ℝ)ᶜ := by ext x; simp [and_comm]
  rw [ae_iff, hset, signBiasMeasure_apply
    (((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl)]; simp

private lemma integrable_signBiasMeasure (δ : ℝ) (b : Bool) (f : ℝ → ℝ) :
    Integrable f (signBiasMeasure δ b) := by
  rw [signBiasMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Bochner integral against `signBiasMeasure δ b` when `|δ| ≤ 1`. -/
theorem integral_signBiasMeasure {δ : ℝ} (hδ : |δ| ≤ 1) (b : Bool) (f : ℝ → ℝ) :
    ∫ x, f x ∂(signBiasMeasure δ b) =
      ((1 + δ * boolSign b) / 2) * f 1 + ((1 - δ * boolSign b) / 2) * f (-1) := by
  rw [signBiasMeasure_def, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg (one_add_mul_boolSign_nonneg hδ b) zero_le_two),
    ENNReal.toReal_ofReal (div_nonneg (one_sub_mul_boolSign_nonneg hδ b) zero_le_two)]

/-- The mean of the identity function under `signBiasMeasure δ b` is `δ * boolSign b`. -/
theorem integral_id_signBiasMeasure {δ : ℝ} (hδ : |δ| ≤ 1) (b : Bool) :
    ∫ x, x ∂(signBiasMeasure δ b) = δ * boolSign b := by
  change ∫ x, (id x) ∂(signBiasMeasure δ b) = δ * boolSign b
  rw [integral_signBiasMeasure hδ b id]; simp only [id_eq]; ring

/-- Density representation of `signBiasMeasure δ (!b)` relative to `signBiasMeasure δ b`. -/
theorem signBiasMeasure_not_eq_withDensity {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    signBiasMeasure δ (!b) =
      (signBiasMeasure δ b).withDensity
        fun x ↦ ENNReal.ofReal ((1 - δ * boolSign b * x) / (1 + δ * boolSign b * x)) := by
  let g : ℝ → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((1 - δ * boolSign b * x) / (1 + δ * boolSign b * x))
  have h1p : 0 < 1 + δ := by linarith [(abs_lt.1 hδ).1]
  have h1m : 0 < 1 - δ := by linarith [(abs_lt.1 hδ).2]
  have hg1 : ENNReal.ofReal ((1 + δ * boolSign b) / 2) * g 1 =
      ENNReal.ofReal ((1 + δ * boolSign (!b)) / 2) := by
    rw [← ENNReal.ofReal_mul (div_pos (one_add_mul_boolSign_pos hδ b) zero_lt_two).le]; congr 1
    cases b <;> simp only [boolSign_false, boolSign_true, Bool.not_false, Bool.not_true,
      mul_one, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] <;> field_simp [h1p.ne', h1m.ne']
  have hgm1 : ENNReal.ofReal ((1 - δ * boolSign b) / 2) * g (-1) =
      ENNReal.ofReal ((1 - δ * boolSign (!b)) / 2) := by
    rw [← ENNReal.ofReal_mul (div_pos (one_sub_mul_boolSign_pos hδ b) zero_lt_two).le]; congr 1
    cases b <;> simp only [boolSign_false, boolSign_true, Bool.not_false, Bool.not_true,
      mul_one, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] <;> field_simp [h1p.ne', h1m.ne']
  ext s hs; rw [withDensity_apply _ hs, signBiasMeasure_apply hs]
  have hset : ((signBiasMeasure δ b).restrict s) =
      (ENNReal.ofReal ((1 + δ * boolSign b) / 2) * s.indicator 1 1) • Measure.dirac 1 +
        (ENNReal.ofReal ((1 - δ * boolSign b) / 2) * s.indicator 1 (-1)) • Measure.dirac (-1) := by
    ext t ht
    rw [Measure.restrict_apply ht, signBiasMeasure_apply (ht.inter hs), add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' _ ht, Measure.dirac_apply' _ ht, smul_eq_mul, smul_eq_mul]
    congr 1 <;>
      by_cases h1s : (1 : ℝ) ∈ s <;> by_cases h1t : (1 : ℝ) ∈ t <;>
        by_cases hm1s : (-1 : ℝ) ∈ s <;> by_cases hm1t : (-1 : ℝ) ∈ t <;>
        simp [h1s, h1t, hm1s, hm1t]
  rw [hset, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac', lintegral_dirac']
  · by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem hm1, Pi.one_apply, mul_one]
      rw [← hg1, ← hgm1]; simp [g]
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem hm1, Pi.one_apply, mul_one,
        mul_zero, zero_smul, add_zero]; rw [← hg1]; simp [g]
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem hm1, Pi.one_apply, mul_one,
        mul_zero, zero_smul, zero_add]; rw [← hgm1]; simp [g]
    · simp [h1, hm1]
  all_goals exact (Measurable.ennreal_ofReal (by fun_prop))

/-- For `|δ| < 1`, `signBiasMeasure δ (!b) ≪ signBiasMeasure δ b`. -/
theorem signBiasMeasure_absolutelyContinuous_not {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    signBiasMeasure δ (!b) ≪ signBiasMeasure δ b := by
  rw [signBiasMeasure_not_eq_withDensity hδ b]; exact withDensity_absolutelyContinuous _ _

/-- Explicit Radon–Nikodym derivative of `signBiasMeasure δ (!b)` wrt `signBiasMeasure δ b`. -/
theorem signBiasMeasure_rnDeriv_not {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    (signBiasMeasure δ (!b)).rnDeriv (signBiasMeasure δ b) =ᵐ[signBiasMeasure δ b]
      fun x ↦ ENNReal.ofReal ((1 - δ * boolSign b * x) / (1 + δ * boolSign b * x)) := by
  rw [signBiasMeasure_not_eq_withDensity hδ b]
  exact Measure.rnDeriv_withDensity (signBiasMeasure δ b) (Measurable.ennreal_ofReal (by fun_prop))

/-- Real-valued Radon–Nikodym derivative of `signBiasMeasure δ (!b)` wrt `signBiasMeasure δ b`. -/
theorem signBiasMeasure_toReal_rnDeriv_not {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    (fun x ↦ ((signBiasMeasure δ (!b)).rnDeriv (signBiasMeasure δ b) x).toReal) =ᵐ[
        signBiasMeasure δ b]
      fun x ↦ (1 - δ * boolSign b * x) / (1 + δ * boolSign b * x) := by
  filter_upwards [signBiasMeasure_rnDeriv_not hδ b, signBiasMeasure_ae_mem_pair δ b] with x hrx hx
  rw [hrx, ENNReal.toReal_ofReal]
  rcases hx with rfl | rfl
  · exact div_nonneg (by linarith [one_sub_mul_boolSign_pos hδ b])
      (by linarith [one_add_mul_boolSign_pos hδ b])
  · exact div_nonneg (by linarith [one_add_mul_boolSign_pos hδ b])
      (by linarith [one_sub_mul_boolSign_pos hδ b])

private lemma log_le_half_sub_inv {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ (u - u⁻¹) / 2 := by
  let f : ℝ → ℝ := fun t ↦ (t - t⁻¹) / 2 - Real.log t
  let f' : ℝ → ℝ := fun t ↦ (1 + t⁻¹ ^ 2) / 2 - t⁻¹
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt f (f' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.1 ht]
    exact (((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).div_const 2 |>.sub
      (Real.hasDerivAt_log ht0)).congr_deriv (by dsimp [f']; rw [inv_pow]; ring)
  have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 1) ?_
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x _ ↦ by dsimp [f']; nlinarith [sq_nonneg (1 - x⁻¹)])
    refine ContinuousOn.sub ?_ (Real.continuousOn_log.mono fun x hx h0 ↦ by
      rw [Set.mem_singleton_iff] at h0; linarith [Set.mem_Ici.1 hx])
    exact (continuousOn_id.sub (continuousOn_inv₀.mono fun x hx h0 ↦ by
      rw [Set.mem_singleton_iff] at h0; linarith [Set.mem_Ici.1 hx])).div_const 2
  have hf1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  dsimp [f] at hf1; norm_num at hf1; linarith

private lemma mul_log_one_add_div_one_sub_le {δ : ℝ} (hδ : |δ| < 1) :
    δ * Real.log ((1 + δ) / (1 - δ)) ≤ 2 * δ ^ 2 / (1 - δ ^ 2) := by
  have h1p : 0 < 1 + |δ| := by linarith [abs_nonneg δ]
  have h1m : 0 < 1 - |δ| := by linarith [hδ]
  have hpos : 0 < 1 - δ ^ 2 := by nlinarith [sq_abs δ, abs_nonneg δ]
  have hsymm : δ * Real.log ((1 + δ) / (1 - δ)) = |δ| * Real.log ((1 + |δ|) / (1 - |δ|)) := by
    rcases le_or_gt 0 δ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0]
      have hp : 0 < 1 + δ := by linarith [(abs_lt.1 hδ).1]
      have hm : 0 < 1 - δ := by linarith [(abs_lt.1 hδ).2]
      have hinv : (1 + -δ) / (1 - -δ) = ((1 + δ) / (1 - δ))⁻¹ := by
        field_simp [hp.ne', hm.ne']; ring
      rw [hinv, Real.log_inv]; ring
  rw [hsymm]
  have h1le : 1 - |δ| ≤ 1 + |δ| := by linarith [abs_nonneg δ]
  have hu : 1 ≤ (1 + |δ|) / (1 - |δ|) := (one_le_div h1m).2 h1le
  have hlog := log_le_half_sub_inv hu
  have hdiff : (((1 + |δ|) / (1 - |δ|)) - ((1 + |δ|) / (1 - |δ|))⁻¹) / 2 =
      2 * |δ| / (1 - δ ^ 2) := by
    rw [inv_div]; field_simp [h1m.ne', h1p.ne', hpos.ne']; nlinarith [sq_abs δ]
  rw [hdiff] at hlog
  calc |δ| * Real.log ((1 + |δ|) / (1 - |δ|))
      ≤ |δ| * (2 * |δ| / (1 - δ ^ 2)) := mul_le_mul_of_nonneg_left hlog (abs_nonneg δ)
    _ = 2 * δ ^ 2 / (1 - δ ^ 2) := by rw [← mul_div_assoc, mul_left_comm, ← sq, sq_abs]

/-- Exact closed form for `klDiv (signBiasMeasure δ (!b)) (signBiasMeasure δ b)`. -/
theorem klDiv_signBiasMeasure_not {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    klDiv (signBiasMeasure δ (!b)) (signBiasMeasure δ b) =
      ENNReal.ofReal (δ * Real.log ((1 + δ) / (1 - δ))) := by
  have hprob1 := isProbabilityMeasure_signBiasMeasure hδ.le b
  have hprob2 := isProbabilityMeasure_signBiasMeasure hδ.le (!b)
  have h1p : 0 < 1 + δ := by linarith [(abs_lt.1 hδ).1]
  have h1m : 0 < 1 - δ := by linarith [(abs_lt.1 hδ).2]
  rw [klDiv_of_ac_of_integrable (signBiasMeasure_absolutelyContinuous_not hδ b)
      (integrable_signBiasMeasure δ (!b) _), probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_signBiasMeasure hδ.le (!b) (llr (signBiasMeasure δ (!b)) (signBiasMeasure δ b))]
  have hllr_ae : llr (signBiasMeasure δ (!b)) (signBiasMeasure δ b) =ᵐ[signBiasMeasure δ b]
      fun x ↦ Real.log ((1 - δ * boolSign b * x) / (1 + δ * boolSign b * x)) := by
    filter_upwards [signBiasMeasure_toReal_rnDeriv_not hδ b] with x hx; simp only [llr, hx]
  have hllr_1 : llr (signBiasMeasure δ (!b)) (signBiasMeasure δ b) 1 =
      Real.log ((1 - δ * boolSign b) / (1 + δ * boolSign b)) := by
    by_contra hne
    have h0 := measure_mono_null (fun x (hx : x ∈ ({1} : Set ℝ)) ↦ by
      rw [Set.mem_singleton_iff.1 hx]; simpa using hne) (ae_iff.1 hllr_ae)
    rw [signBiasMeasure_singleton_one] at h0
    have hpos : 0 < (1 + δ * boolSign b) / 2 := div_pos (one_add_mul_boolSign_pos hδ b) zero_lt_two
    exact hpos.ne' ((ENNReal.ofReal_eq_zero.1 h0).antisymm hpos.le)
  have hllr_m1 : llr (signBiasMeasure δ (!b)) (signBiasMeasure δ b) (-1) =
      Real.log ((1 + δ * boolSign b) / (1 - δ * boolSign b)) := by
    by_contra hne
    have h0 := measure_mono_null (fun x (hx : x ∈ ({-1} : Set ℝ)) ↦ by
      rw [Set.mem_singleton_iff.1 hx]; simpa [sub_eq_add_neg] using hne) (ae_iff.1 hllr_ae)
    rw [signBiasMeasure_singleton_neg_one] at h0
    have hpos : 0 < (1 - δ * boolSign b) / 2 := div_pos (one_sub_mul_boolSign_pos hδ b) zero_lt_two
    exact hpos.ne' ((ENNReal.ofReal_eq_zero.1 h0).antisymm hpos.le)
  rw [hllr_1, hllr_m1]; congr 1
  have hinv : (1 - δ) / (1 + δ) = ((1 + δ) / (1 - δ))⁻¹ := by field_simp [h1p.ne', h1m.ne']
  cases b <;> simp only [Bool.not_false, Bool.not_true, boolSign_true, boolSign_false, mul_one,
    mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] <;> rw [hinv, Real.log_inv] <;> ring

/-- Upper bound `klDiv (signBiasMeasure δ (!b)) (signBiasMeasure δ b) ≤ 2 * δ² / (1 - δ²)`. -/
theorem klDiv_signBiasMeasure_not_le {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    klDiv (signBiasMeasure δ (!b)) (signBiasMeasure δ b) ≤
      ENNReal.ofReal (2 * δ ^ 2 / (1 - δ ^ 2)) := by
  rw [klDiv_signBiasMeasure_not hδ b]
  exact ENNReal.ofReal_le_ofReal (mul_log_one_add_div_one_sub_le hδ)

/-- Product of `d` independent sign-biased Rademacher measures on `Fin d → ℝ`. -/
noncomputable def signBiasPi (d : ℕ) (δ : ℝ) (u : Fin d → Bool) : Measure (Fin d → ℝ) :=
  Measure.pi fun j ↦ signBiasMeasure δ (u j)

/-- Definitional unfolding of `InformationTheory.signBiasPi`. -/
lemma signBiasPi_def (d : ℕ) (δ : ℝ) (u : Fin d → Bool) :
    signBiasPi d δ u = Measure.pi fun j ↦ signBiasMeasure δ (u j) := rfl

/-- `signBiasPi d δ u` is a finite measure on `Fin d → ℝ`. -/
instance instIsFiniteMeasureSignBiasPi (d : ℕ) (δ : ℝ) (u : Fin d → Bool) :
    IsFiniteMeasure (signBiasPi d δ u) := by
  rw [signBiasPi_def]; infer_instance

/-- When `|δ| ≤ 1`, `signBiasPi d δ u` is a probability measure. -/
theorem isProbabilityMeasure_signBiasPi (d : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1) (u : Fin d → Bool) :
    IsProbabilityMeasure (signBiasPi d δ u) := by
  have hcoord : ∀ j : Fin d, IsProbabilityMeasure (signBiasMeasure δ (u j)) :=
    fun j ↦ isProbabilityMeasure_signBiasMeasure hδ (u j)
  rw [signBiasPi_def]
  exact @Measure.pi.instIsProbabilityMeasure _ _ _ _ (fun j ↦ signBiasMeasure δ (u j)) hcoord

/-- Almost every vector under `signBiasPi d δ u` has all coordinates in `{1, -1}`. -/
theorem signBiasPi_ae_mem_pair (d : ℕ) (δ : ℝ) (u : Fin d → Bool) :
    ∀ᵐ x ∂(signBiasPi d δ u), ∀ j : Fin d, x j = 1 ∨ x j = -1 := by
  rw [ae_all_iff]; intro j; rw [signBiasPi_def]
  exact (Measure.quasiMeasurePreserving_eval (fun k ↦ signBiasMeasure δ (u k)) j).ae
    (signBiasMeasure_ae_mem_pair δ (u j))

/-- Under `|δ| ≤ 1`, each centered coordinate `x j - δ * boolSign (u j)` has sub-Gaussian MGF
equal to `1`. -/
theorem signBiasPi_hasSubgaussianMGF_centered {d : ℕ} {δ : ℝ} (hδ : |δ| ≤ 1)
    (u : Fin d → Bool) (j : Fin d) :
    HasSubgaussianMGF (fun x : Fin d → ℝ ↦ x j - δ * boolSign (u j)) 1 (signBiasPi d δ u) := by
  have hprob := isProbabilityMeasure_signBiasPi d hδ u
  have hprob_j := isProbabilityMeasure_signBiasMeasure hδ (u j)
  have hmp : MeasurePreserving (Function.eval j) (signBiasPi d δ u) (signBiasMeasure δ (u j)) := by
    have hcoord : ∀ k : Fin d, IsProbabilityMeasure (signBiasMeasure δ (u k)) :=
      fun k ↦ isProbabilityMeasure_signBiasMeasure hδ (u k)
    rw [signBiasPi_def]
    exact @measurePreserving_eval _ _ _ _ (fun k ↦ signBiasMeasure δ (u k)) hcoord j
  have h1d : HasSubgaussianMGF (fun t : ℝ ↦ t - δ * boolSign (u j)) 1
      (signBiasMeasure δ (u j)) := by
    let a : ℝ := -1 - δ * boolSign (u j)
    let b : ℝ := 1 - δ * boolSign (u j)
    have hmem : ∀ᵐ t ∂(signBiasMeasure δ (u j)), t - δ * boolSign (u j) ∈ Set.Icc a b := by
      filter_upwards [signBiasMeasure_ae_mem_pair δ (u j)] with t ht
      rcases ht with rfl | rfl <;> simp only [Set.mem_Icc, a, b] <;> constructor <;> linarith
    have hint0 : ∫ t, (t - δ * boolSign (u j)) ∂(signBiasMeasure δ (u j)) = 0 := by
      rw [integral_sub (integrable_signBiasMeasure δ (u j) _) (integrable_const _),
        integral_id_signBiasMeasure hδ (u j), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self]
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (by fun_prop) hmem hint0
    have hparam : (‖b - a‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext; have hba : b - a = 2 := by dsimp [a, b]; ring
      simp [hba]
    rwa [hparam] at hsub
  have hmap : HasSubgaussianMGF (fun t : ℝ ↦ t - δ * boolSign (u j)) 1
      ((signBiasPi d δ u).map fun f ↦ f j) := by
    change HasSubgaussianMGF (fun t : ℝ ↦ t - δ * boolSign (u j)) 1
      ((signBiasPi d δ u).map (Function.eval j))
    rwa [hmp.map_eq]
  exact HasSubgaussianMGF.of_map (Y := fun f : Fin d → ℝ ↦ f j)
    (measurable_pi_apply j).aemeasurable hmap

/-- Under `|δ| ≤ 1`, `∑ j, w j * (x j - δ * boolSign (u j))` has sub-Gaussian MGF
`∑ j, ‖w j‖₊ ^ 2`. -/
theorem signBiasPi_hasSubgaussianMGF_sum {d : ℕ} {δ : ℝ} (hδ : |δ| ≤ 1)
    (u : Fin d → Bool) (w : Fin d → ℝ) :
    HasSubgaussianMGF (fun x : Fin d → ℝ ↦ ∑ j : Fin d, w j * (x j - δ * boolSign (u j)))
      (∑ j : Fin d, ‖w j‖₊ ^ 2) (signBiasPi d δ u) := by
  have hprob_coord : ∀ j : Fin d, IsProbabilityMeasure (signBiasMeasure δ (u j)) :=
    fun j ↦ isProbabilityMeasure_signBiasMeasure hδ (u j)
  have hindep : iIndepFun (fun (j : Fin d) (x : Fin d → ℝ) ↦ w j * (x j - δ * boolSign (u j)))
      (signBiasPi d δ u) := by
    rw [signBiasPi_def]
    exact @iIndepFun_pi (Fin d) _ (fun _ ↦ ℝ) _ (fun k ↦ signBiasMeasure δ (u k)) hprob_coord
      (fun _ ↦ ℝ) _ (fun j t ↦ w j * (t - δ * boolSign (u j)))
      (fun j ↦ (by fun_prop : Measurable _).aemeasurable)
  have hsub : ∀ j ∈ Finset.univ,
      HasSubgaussianMGF (fun x : Fin d → ℝ ↦ w j * (x j - δ * boolSign (u j)))
        (‖w j‖₊ ^ 2) (signBiasPi d δ u) := fun j _ ↦ by
    have hc := (signBiasPi_hasSubgaussianMGF_centered hδ u j).const_mul (w j)
    have heq : (⟨w j ^ 2, sq_nonneg (w j)⟩ * 1 : ℝ≥0) = ‖w j‖₊ ^ 2 :=
      Subtype.ext (by change (w j ^ 2 : ℝ) * 1 = (‖w j‖ : ℝ) ^ 2; simp)
    rwa [heq] at hc
  exact HasSubgaussianMGF.sum_of_iIndepFun hindep hsub

/-- Real-valued exponential moment bound for weighted centered linear combinations. -/
theorem integral_exp_sum_signBiasPi_le {d : ℕ} {δ : ℝ} (hδ : |δ| ≤ 1)
    (u : Fin d → Bool) (w : Fin d → ℝ) :
    ∫ x, Real.exp (∑ j : Fin d, w j * (x j - δ * boolSign (u j))) ∂(signBiasPi d δ u) ≤
      Real.exp ((∑ j : Fin d, w j ^ 2) / 2) := by
  have hsub := (signBiasPi_hasSubgaussianMGF_sum hδ u w).mgf_le 1
  simpa only [mgf, one_mul, one_pow, mul_one, NNReal.coe_sum, coe_nnNorm, NNReal.coe_pow,
    Real.norm_eq_abs, sq_abs] using hsub

end SignBias

/-! ### Coordinate-flip Radon–Nikodym score identity and variational projection -/

section CoordinateFlipScore

/-- Density representation of `signBiasPi d δ (hypercubeFlip u j)` wrt `signBiasPi d δ u`. -/
theorem signBiasPi_flip_eq_withDensity {d : ℕ} {δ : ℝ} (hδ : |δ| < 1)
    (u : Fin d → Bool) (j : Fin d) :
    signBiasPi d δ (hypercubeFlip u j) =
      (signBiasPi d δ u).withDensity fun x ↦
        ENNReal.ofReal ((1 - δ * boolSign (u j) * x j) / (1 + δ * boolSign (u j) * x j)) := by
  let g : ℝ → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal ((1 - δ * boolSign (u j) * y) / (1 + δ * boolSign (u j) * y))
  let f : Fin d → ℝ → ℝ≥0∞ := fun k y ↦ if k = j then g y else 1
  have hf_meas : ∀ k : Fin d, Measurable (f k) := fun k ↦ by
    by_cases hk : k = j
    · simp only [f, hk, ↓reduceIte, g]; exact Measurable.ennreal_ofReal (by fun_prop)
    · simp only [f, hk, ↓reduceIte]; exact measurable_const
  have hcoord : ∀ k : Fin d,
      signBiasMeasure δ (hypercubeFlip u j k) = (signBiasMeasure δ (u k)).withDensity (f k) := by
    intro k; by_cases hk : k = j
    · subst hk; rw [hypercubeFlip_self]; simp only [f, ↓reduceIte, g]
      exact signBiasMeasure_not_eq_withDensity hδ (u k)
    · rw [hypercubeFlip_of_ne u hk]; simp only [f, hk, ↓reduceIte]; exact withDensity_one.symm
  have hsf : ∀ k : Fin d, SigmaFinite ((signBiasMeasure δ (u k)).withDensity (f k)) := fun k ↦ by
    rw [← hcoord k]; infer_instance
  rw [signBiasPi_def, signBiasPi_def]; simp_rw [hcoord]
  rw [TauCeti.pi_withDensity (fun k ↦ signBiasMeasure δ (u k)) hf_meas]
  congr 1; ext x; simp [f, g, Finset.prod_ite_eq']

/-- For `|δ| < 1`, flipping bit `j` preserves absolute continuity on `signBiasPi d δ u`. -/
theorem signBiasPi_absolutelyContinuous_flip {d : ℕ} {δ : ℝ} (hδ : |δ| < 1)
    (u : Fin d → Bool) (j : Fin d) :
    signBiasPi d δ (hypercubeFlip u j) ≪ signBiasPi d δ u := by
  rw [signBiasPi_flip_eq_withDensity hδ u j]; exact withDensity_absolutelyContinuous _ _

/-- Coordinate-flip Radon–Nikodym derivative of `signBiasPi d δ (hypercubeFlip u j)`. -/
theorem signBiasPi_rnDeriv_flip {d : ℕ} {δ : ℝ} (hδ : |δ| < 1)
    (u : Fin d → Bool) (j : Fin d) :
    (signBiasPi d δ (hypercubeFlip u j)).rnDeriv (signBiasPi d δ u) =ᵐ[signBiasPi d δ u]
      fun x ↦ ENNReal.ofReal
        ((1 - δ * boolSign (u j) * x j) / (1 + δ * boolSign (u j) * x j)) := by
  rw [signBiasPi_flip_eq_withDensity hδ u j]
  exact Measure.rnDeriv_withDensity (signBiasPi d δ u) (Measurable.ennreal_ofReal (by fun_prop))

/-- Centered coordinate-flip Radon–Nikodym score identity under `signBiasPi d δ u`. -/
theorem signBiasPi_toReal_rnDeriv_flip_sub_one {d : ℕ} {δ : ℝ} (hδ : |δ| < 1)
    (u : Fin d → Bool) (j : Fin d) :
    (fun x ↦ ((signBiasPi d δ (hypercubeFlip u j)).rnDeriv (signBiasPi d δ u) x).toReal - 1)
      =ᵐ[signBiasPi d δ u]
      fun x ↦ (-2 * δ * boolSign (u j) / (1 - δ ^ 2)) * (x j - δ * boolSign (u j)) := by
  filter_upwards [signBiasPi_rnDeriv_flip hδ u j, signBiasPi_ae_mem_pair d δ u] with x hrx hx
  have h1p : 0 < 1 + δ * boolSign (u j) * x j := by
    rcases hx j with h | h <;> rw [h]
    · simpa using one_add_mul_boolSign_pos hδ (u j)
    · linarith [one_sub_mul_boolSign_pos hδ (u j)]
  have h1m : 0 ≤ 1 - δ * boolSign (u j) * x j := by
    rcases hx j with h | h <;> rw [h]
    · linarith [one_sub_mul_boolSign_pos hδ (u j)]
    · linarith [one_add_mul_boolSign_pos hδ (u j)]
  have hp : 0 < 1 + δ := by linarith [(abs_lt.1 hδ).1]
  have hm : 0 < 1 - δ := by linarith [(abs_lt.1 hδ).2]
  have h1d2 : 1 - δ ^ 2 ≠ 0 := by nlinarith [sq_abs δ, abs_nonneg δ]
  rw [hrx, ENNReal.toReal_ofReal (div_nonneg h1m h1p.le)]
  rcases hx j with h | h <;> cases u j <;>
    simp only [h, boolSign_true, boolSign_false, mul_one, mul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg, neg_mul, neg_neg] <;> field_simp [hp.ne', hm.ne', h1d2] <;> ring

/-- Exact coordinate-flip KL divergence on `signBiasPi d δ u` when `|δ| < 1`. -/
theorem klDiv_signBiasPi_flip {d : ℕ} {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) (j : Fin d) :
    klDiv (signBiasPi d δ (hypercubeFlip u j)) (signBiasPi d δ u) =
      ENNReal.ofReal (δ * Real.log ((1 + δ) / (1 - δ))) := by
  have hprob : ∀ k : Fin d, IsProbabilityMeasure (signBiasMeasure δ (u k)) :=
    fun k ↦ isProbabilityMeasure_signBiasMeasure hδ.le (u k)
  have hprob_f : ∀ k : Fin d, IsProbabilityMeasure (signBiasMeasure δ (hypercubeFlip u j k)) :=
    fun k ↦ isProbabilityMeasure_signBiasMeasure hδ.le (hypercubeFlip u j k)
  rw [signBiasPi_def, signBiasPi_def, klDiv_pi_eq_sum, Finset.sum_eq_single j]
  · rw [hypercubeFlip_self]; exact klDiv_signBiasMeasure_not hδ (u j)
  · intro k _ hkj; rw [hypercubeFlip_of_ne u hkj, klDiv_self]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Quadratic upper bound on the coordinate-flip KL divergence for `signBiasPi d δ u`. -/
theorem klDiv_signBiasPi_flip_le {d : ℕ} {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) (j : Fin d) :
    klDiv (signBiasPi d δ (hypercubeFlip u j)) (signBiasPi d δ u) ≤
      ENNReal.ofReal (2 * δ ^ 2 / (1 - δ ^ 2)) := by
  rw [klDiv_signBiasPi_flip hδ u j]
  exact ENNReal.ofReal_le_ofReal (mul_log_one_add_div_one_sub_le hδ)

/-- **Donsker–Varadhan sub-Gaussian projection inequality**. -/
theorem sum_sq_integral_sub_le_two_mul_toReal_klDiv {d : ℕ} {δ : ℝ} (hδ : |δ| ≤ 1)
    (u : Fin d → Bool) {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hkl : klDiv μ (signBiasPi d δ u) ≠ ∞) :
    ∑ j : Fin d, (∫ x, (x j - δ * boolSign (u j)) ∂μ) ^ 2 ≤
      2 * (klDiv μ (signBiasPi d δ u)).toReal := by
  have hprob := isProbabilityMeasure_signBiasPi d hδ u
  have hμν : μ ≪ signBiasPi d δ u := (klDiv_ne_top_iff.1 hkl).1
  have hint_j : ∀ j : Fin d, Integrable (fun x : Fin d → ℝ ↦ x j - δ * boolSign (u j)) μ := fun j ↦
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 2 (by
      filter_upwards [hμν.ae_le (signBiasPi_ae_mem_pair d δ u)] with x hx
      rw [Real.norm_eq_abs]
      have h1 := (abs_le.1 hδ).1; have h2 := (abs_le.1 hδ).2
      rcases hx j with hxj | hxj <;> cases u j <;> simp only [hxj, boolSign_true, boolSign_false,
        mul_one, mul_neg] <;> exact abs_le.2 ⟨by linarith, by linarith⟩)
  let a : Fin d → ℝ := fun j ↦ ∫ x, (x j - δ * boolSign (u j)) ∂μ
  let f : (Fin d → ℝ) → ℝ := fun x ↦ ∑ j : Fin d, a j * (x j - δ * boolSign (u j))
  have hf_int : Integrable f μ := integrable_finsetSum _ fun j _ ↦ (hint_j j).const_mul (a j)
  have hef_int : Integrable (fun x ↦ Real.exp (f x)) (signBiasPi d δ u) := by
    simpa only [f, one_mul] using (signBiasPi_hasSubgaussianMGF_sum hδ u a).integrable_exp_mul 1
  have hDV := (ENNReal.ofReal_le_iff_le_toReal hkl).1
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int)
  have hf_mean : ∫ x, f x ∂μ = ∑ j : Fin d, a j ^ 2 := by
    simp only [f]; rw [integral_finsetSum _ fun j _ ↦ (hint_j j).const_mul (a j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, sq]
  have hexp_bound : Real.log (∫ x, Real.exp (f x) ∂(signBiasPi d δ u)) ≤
      (∑ j : Fin d, a j ^ 2) / 2 :=
    (Real.log_le_iff_le_exp (integral_exp_pos hef_int)).2 (integral_exp_sum_signBiasPi_le hδ u a)
  rw [hf_mean] at hDV; linarith

end CoordinateFlipScore

/-! ### Bounded-likelihood-ratio divergence helpers -/

section LikelihoodHelpers

private lemma rnDeriv_ae_le_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [SigmaFinite ν] {c : ℝ≥0∞} (h : μ ≤ c • ν) :
    μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ c :=
  ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν) fun s _ _ ↦
    (Measure.setLIntegral_rnDeriv_le s).trans ((h s).trans_eq (by
      rw [smul_apply, smul_eq_mul, setLIntegral_const]))

private lemma absolutelyContinuous_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {c : ℝ≥0∞} (h : μ ≤ c • ν) : μ ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hsle := h s; rw [smul_apply, hs, smul_eq_mul, mul_zero] at hsle
    exact nonpos_iff_eq_zero.1 hsle

/-- A dominated likelihood bound `μ ≤ ENNReal.ofReal C • ν` (`0 < C`) implies
`klDiv μ ν ≤ ENNReal.ofReal (Real.log C)`. -/
lemma klDiv_le_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 < C)
    (h : μ ≤ ENNReal.ofReal C • ν) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log C) := by
  have h1C : 1 ≤ C := by
    have h1 := h Set.univ
    simpa [measure_univ, smul_apply, smul_eq_mul, mul_one, ENNReal.one_le_ofReal] using h1
  have hμν : μ ≪ ν := absolutelyContinuous_of_le_smul h
  have hrn : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ ENNReal.ofReal C := rnDeriv_ae_le_of_le_smul h
  have hchi_le : chiSqDiv μ ν ≤ ENNReal.ofReal (max C 1 ^ 2) := by
    rw [chiSqDiv_of_ac hμν]
    calc ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν
        ≤ ∫⁻ _x, ENNReal.ofReal (max C 1 ^ 2) ∂ν := lintegral_mono_ae (by
          filter_upwards [hrn, μ.rnDeriv_lt_top ν] with x hrx htop
          refine ENNReal.ofReal_le_ofReal ?_
          have hrx' : (μ.rnDeriv ν x).toReal ≤ C :=
            ((ENNReal.toReal_le_toReal htop.ne ENNReal.ofReal_ne_top).2 hrx).trans_eq
              (ENNReal.toReal_ofReal hC.le)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2
            ⟨by linarith [ENNReal.toReal_nonneg (a := μ.rnDeriv ν x), le_max_right C 1],
             by linarith [le_max_left C 1]⟩) 2)
      _ = ENNReal.ofReal (max C 1 ^ 2) := by simp
  have hkl_ne_top : klDiv μ ν ≠ ∞ :=
    ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hchi_le) (klDiv_le_chiSqDiv μ ν)
  have hllr_le : llr μ ν ≤ᵐ[μ] fun _ ↦ Real.log C := by
    filter_upwards [hμν.ae_le hrn, hμν.ae_le (μ.rnDeriv_lt_top ν)] with x hrx htop
    simp only [llr]
    have hrx' : (μ.rnDeriv ν x).toReal ≤ C :=
      ((ENNReal.toReal_le_toReal htop.ne ENNReal.ofReal_ne_top).2 hrx).trans_eq
        (ENNReal.toReal_ofReal hC.le)
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)) with h0 | hpos
    · rw [← h0, Real.log_zero]; exact Real.log_nonneg h1C
    · exact Real.log_le_log hpos hrx'
  have hreal_le : (klDiv μ ν).toReal ≤ Real.log C := by
    rw [toReal_klDiv_of_measure_eq hμν (by simp)]
    exact (integral_mono_ae (klDiv_ne_top_iff.1 hkl_ne_top).2 (integrable_const _)
      hllr_le).trans_eq (by simp)
  rw [← ENNReal.ofReal_toReal hkl_ne_top]; exact ENNReal.ofReal_le_ofReal hreal_le

end LikelihoodHelpers

end InformationTheory
