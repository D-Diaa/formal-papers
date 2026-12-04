module

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Statistics.Asymptotic.SalicruTest
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Quantile
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# Sub-Gamma Cumulant Bounds and Birgé Tail Inequalities for Noncentral Chi-Squared Laws

This module bridges `TauCeti.Probability.noncentralChiSquaredMeasure` to the sub-gamma
concentration calculus in `PaperLib.Probability.Concentration.SubGamma` and proves Birgé's
(2001, Lemma 8.1) non-asymptotic upper and lower tail inequalities together with the central
chi-squared quantile bound and test-acceptance / rejection corollaries.

## Main declarations

* `ProbabilityTheory.cgf_sub_noncentralChiSquaredMeasure`,
  `ProbabilityTheory.cgf_const_sub_noncentralChiSquaredMeasure`: centered cumulant identities.
* `ProbabilityTheory.hasSubGammaMGF_sub_noncentralChiSquaredMeasure`,
  `ProbabilityTheory.hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_noncentralChiSquaredMeasure`, and `HasLaw`
  transfers: sub-gamma bridges with variance factor `2 * (k + 2 * l)` and scale `2` (upper tail)
  or `0` (lower tail).
* `ProbabilityTheory.birge_noncentralChiSquared_upper`,
  `ProbabilityTheory.birge_noncentralChiSquared_upper_Ioi`,
  `ProbabilityTheory.birge_noncentralChiSquared_lower`,
  `ProbabilityTheory.birge_noncentralChiSquared_lower_Iio`, rational excess forms, `HasLaw`
  variants, central chi-squared / Gaussian norm-squared specializations, and stochastic-order
  transfers (`cdf_noncentralChiSquaredMeasure_le`).
* `ProbabilityTheory.noncentralChiSquaredMeasure_quantile_one_sub_le`,
  `ProbabilityTheory.chiSquaredMeasure_quantile_one_sub_le`,
  `ProbabilityTheory.chiSquaredAcceptSet_subset_birge`,
  `ProbabilityTheory.birge_subset_chiSquaredRejectSet`,
  `ProbabilityTheory.HasLaw.measureReal_chiSquaredAcceptSet_le_of_noncentralChiSquared`,
  `ProbabilityTheory.HasLaw.le_measureReal_chiSquaredRejectSet_of_noncentralChiSquared`.
* `ProbabilityTheory.exists_nontrivial_birge_noncentralChiSquared_witness`,
  `ProbabilityTheory.not_hasSubGammaMGF_sub_noncentralChiSquaredMeasure_of_lt_two`,
  `ProbabilityTheory.not_hasSubGammaMGF_sub_noncentralChiSquaredMeasure_zero_scale`,
  `ProbabilityTheory.not_birge_noncentralChiSquared_lower_Iic_zero_of_pos`,
  `ProbabilityTheory.not_birge_noncentralChiSquared_lower_Iic_zero`.

## References

* L. Birgé, *An alternative point of view on Lepski's method*, in *State of the Art in
  Probability and Statistics*, IMS Lecture Notes Monogr. Ser. 36, 2001, 113–133, Lemma 8.1.
* B. Laurent and P. Massart, *Adaptive estimation of a quadratic functional by model selection*,
  Ann. Statist. 28 (2000), 1302–1338, Lemma 1.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, §2.4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Cumulant Bounds and Sub-Gamma Bridges -/

section SubGammaBridges

private lemma neg_log_one_add_add_le_sq_div_two {w : ℝ} (hw : 0 ≤ w) :
    -Real.log (1 + w) + w ≤ w ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + Real.log (1 + x) - x
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have hx1 : (0 : ℝ) < 1 + x := by linarith [show 0 ≤ x from hx]
    exact ((((hasDerivAt_id' x).pow 2).div_const 2).add
      (((hasDerivAt_id' x).const_add 1).log hx1.ne') |>.sub (hasDerivAt_id' x)).congr_deriv
      (by field_simp; ring)
  have hle : g 0 ≤ g w := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by have hx' : 0 ≤ x := interior_subset hx; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hw hw
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.log_one, sub_zero] at hle
  linarith

/-- Exact cumulant-generating function identity for the centered coordinate `x ↦ x - (k + l)`
under `noncentralChiSquaredMeasure k l` for `t < 2⁻¹`. -/
theorem cgf_sub_noncentralChiSquaredMeasure (k l : ℝ≥0) {t : ℝ} (ht : t < 2⁻¹) :
    cgf (fun x : ℝ ↦ x - ((k : ℝ) + l)) (noncentralChiSquaredMeasure k l) t =
      ((k : ℝ) / 2) * (-Real.log (1 - 2 * t) - 2 * t) +
        2 * (l : ℝ) * t ^ 2 / (1 - 2 * t) := by
  have hb : 0 < 1 - 2 * t := by linarith
  have hfn : (fun x : ℝ ↦ x - ((k : ℝ) + l)) = fun x : ℝ ↦ id x + -((k : ℝ) + l) :=
    funext fun x ↦ sub_eq_add_neg x _
  rw [cgf, hfn, mgf_add_const, mgf_id_noncentralChiSquaredMeasure k.coe_nonneg l ht]
  have hpos : 0 < (1 - 2 * t) ^ (-((k : ℝ) / 2)) *
      Real.exp ((l : ℝ) * t / (1 - 2 * t)) * Real.exp (t * -((k : ℝ) + l)) := by
    positivity
  rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos hb _) (Real.exp_pos _)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hb _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hb, Real.log_exp, Real.log_exp]
  field_simp [hb.ne']
  ring

/-- Exact cumulant-generating function identity for the negated centered coordinate
`x ↦ (k + l) - x` under `noncentralChiSquaredMeasure k l` for `-t < 2⁻¹` (in particular, all
`t ≥ 0`). -/
theorem cgf_const_sub_noncentralChiSquaredMeasure (k l : ℝ≥0) {t : ℝ} (ht : -t < 2⁻¹) :
    cgf (fun x : ℝ ↦ ((k : ℝ) + l) - x) (noncentralChiSquaredMeasure k l) t =
      ((k : ℝ) / 2) * (-Real.log (1 + 2 * t) + 2 * t) +
        2 * (l : ℝ) * t ^ 2 / (1 + 2 * t) := by
  have hb : 0 < 1 + 2 * t := by linarith
  have hfn : (fun x : ℝ ↦ ((k : ℝ) + l) - x) = fun x : ℝ ↦ ((k : ℝ) + l) + (-id) x :=
    funext fun x ↦ sub_eq_add_neg _ x
  rw [cgf, hfn, mgf_const_add, mgf_neg, mgf_id_noncentralChiSquaredMeasure k.coe_nonneg l ht,
    show 1 - 2 * -t = 1 + 2 * t by ring]
  rw [Real.log_mul (Real.exp_pos _).ne'
      (mul_pos (Real.rpow_pos_of_pos hb _) (Real.exp_pos _)).ne',
    Real.log_mul (Real.rpow_pos_of_pos hb _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hb, Real.log_exp, Real.log_exp]
  have hb' : 1 + t * 2 ≠ 0 := by linarith
  field_simp [hb']
  ring

/-- **Right-tail sub-gamma bridge for noncentral chi-squared laws**: for every `k l : ℝ≥0`, under
`noncentralChiSquaredMeasure k l`, the centered coordinate `x ↦ x - (k + l)` satisfies
`HasSubGammaMGF` with variance factor `2 * (k + 2 * l)` and scale parameter `2`. -/
private theorem hasSubGammaMGF_sub_noncentralChiSquaredMeasure (k l : ℝ≥0) :
    HasSubGammaMGF (fun x : ℝ ↦ x - ((k : ℝ) + l)) (2 * (k + 2 * l)) 2
      (noncentralChiSquaredMeasure k l) := by
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t _ hct ↦ ?_, fun t ht hct ↦ ?_⟩
  · have ht' : t < 2⁻¹ := by push_cast at hct; linarith
    rw [show (fun x : ℝ ↦ Real.exp (t * (x - ((k : ℝ) + l)))) =
        fun x : ℝ ↦ Real.exp (-(t * ((k : ℝ) + l))) * Real.exp (t * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (integrable_exp_mul_noncentralChiSquaredMeasure l ht').const_mul _
  · have ht' : t < 2⁻¹ := by push_cast at hct; linarith
    have hb : 0 < 1 - 2 * t := by linarith
    have hlog := Real.neg_log_one_sub_sub_le (x := 2 * t) (by positivity) (by linarith)
    let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k.coe_nonneg l
    have hint : Integrable (fun x : ℝ ↦ Real.exp (t * (x - ((k : ℝ) + l))))
        (noncentralChiSquaredMeasure k l) := by
      rw [show (fun x : ℝ ↦ Real.exp (t * (x - ((k : ℝ) + l)))) =
          fun x : ℝ ↦ Real.exp (-(t * ((k : ℝ) + l))) * Real.exp (t * x) by
        funext x; rw [← Real.exp_add]; congr 1; ring]
      exact (integrable_exp_mul_noncentralChiSquaredMeasure l ht').const_mul _
    rw [← Real.exp_log (mgf_pos hint)]
    change Real.exp (cgf (fun x : ℝ ↦ x - ((k : ℝ) + l)) (noncentralChiSquaredMeasure k l) t) ≤ _
    rw [cgf_sub_noncentralChiSquaredMeasure k l ht']
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (k : ℝ) / 2)
    have hsum := add_le_add hmul (le_refl (2 * (l : ℝ) * t ^ 2 / (1 - 2 * t)))
    refine hsum.trans_eq ?_
    push_cast
    field_simp [hb.ne']

/-- **Left-tail sub-gamma bridge for noncentral chi-squared laws**: for every `k l : ℝ≥0`, under
`noncentralChiSquaredMeasure k l`, the negated centered coordinate `x ↦ (k + l) - x` satisfies
`HasSubGammaMGF` with variance factor `2 * (k + 2 * l)` and scale parameter `0` (sub-Gaussian
lower tail). -/
private theorem hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure (k l : ℝ≥0) :
    HasSubGammaMGF (fun x : ℝ ↦ ((k : ℝ) + l) - x) (2 * (k + 2 * l)) 0
      (noncentralChiSquaredMeasure k l) := by
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩
  · rw [show (fun x : ℝ ↦ Real.exp (t * (((k : ℝ) + l) - x))) =
        fun x : ℝ ↦ Real.exp (t * ((k : ℝ) + l)) * Real.exp ((-t) * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (integrable_exp_mul_noncentralChiSquaredMeasure l (by linarith)).const_mul _
  · have hb : 0 < 1 + 2 * t := by linarith
    have hlog := neg_log_one_add_add_le_sq_div_two (w := 2 * t) (by positivity)
    let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k.coe_nonneg l
    have hint : Integrable (fun x : ℝ ↦ Real.exp (t * (((k : ℝ) + l) - x)))
        (noncentralChiSquaredMeasure k l) := by
      rw [show (fun x : ℝ ↦ Real.exp (t * (((k : ℝ) + l) - x))) =
          fun x : ℝ ↦ Real.exp (t * ((k : ℝ) + l)) * Real.exp ((-t) * x) by
        funext x; rw [← Real.exp_add]; congr 1; ring]
      exact (integrable_exp_mul_noncentralChiSquaredMeasure l (by linarith)).const_mul _
    rw [← Real.exp_log (mgf_pos hint)]
    change Real.exp (cgf (fun x : ℝ ↦ ((k : ℝ) + l) - x) (noncentralChiSquaredMeasure k l) t) ≤ _
    rw [cgf_const_sub_noncentralChiSquaredMeasure k l (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (k : ℝ) / 2)
    have h2 : 2 * (l : ℝ) * t ^ 2 / (1 + 2 * t) ≤ 2 * (l : ℝ) * t ^ 2 :=
      div_le_self (by positivity) (by linarith)
    refine (add_le_add h1 h2).trans_eq ?_
    push_cast
    ring

/-- **Two-sided sub-gamma bridge for noncentral chi-squared laws**: under
`noncentralChiSquaredMeasure k l`, the centered coordinate `x ↦ x - (k + l)` satisfies
`HasTwoSidedSubGammaMGF` with variance factor `2 * (k + 2 * l)` and scale parameter `2`. -/
private theorem hasTwoSidedSubGammaMGF_sub_noncentralChiSquaredMeasure (k l : ℝ≥0) :
    HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - ((k : ℝ) + l)) (2 * (k + 2 * l)) 2
      (noncentralChiSquaredMeasure k l) :=
  hasTwoSidedSubGammaMGF_iff.mpr
    ⟨hasSubGammaMGF_sub_noncentralChiSquaredMeasure k l,
      ((hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure k l).mono
          le_rfl (by positivity)).congr
        (.of_forall fun _ ↦ by simp [Pi.neg_apply, neg_sub])⟩

/-- Random-variable (`HasLaw`) right-tail sub-gamma bridge for noncentral chi-squared
variables. -/
theorem HasLaw.hasSubGammaMGF_sub_noncentralChiSquaredMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k l : ℝ≥0}
    (hX : HasLaw X (noncentralChiSquaredMeasure k l) P) :
    HasSubGammaMGF (fun ω ↦ X ω - ((k : ℝ) + l)) (2 * (k + 2 * l)) 2 P :=
  HasSubGammaMGF.of_map (X := fun x : ℝ ↦ x - ((k : ℝ) + l)) hX.aemeasurable
    (hX.map_eq ▸ ProbabilityTheory.hasSubGammaMGF_sub_noncentralChiSquaredMeasure k l)

/-- Random-variable (`HasLaw`) left-tail sub-gamma bridge for noncentral chi-squared variables. -/
theorem HasLaw.hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {k l : ℝ≥0}
    (hX : HasLaw X (noncentralChiSquaredMeasure k l) P) :
    HasSubGammaMGF (fun ω ↦ ((k : ℝ) + l) - X ω) (2 * (k + 2 * l)) 0 P :=
  HasSubGammaMGF.of_map (X := fun x : ℝ ↦ ((k : ℝ) + l) - x) hX.aemeasurable
    (hX.map_eq ▸ ProbabilityTheory.hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure k l)

/-- Random-variable (`HasLaw`) two-sided sub-gamma bridge for noncentral chi-squared variables. -/
theorem HasLaw.hasTwoSidedSubGammaMGF_sub_noncentralChiSquaredMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {k l : ℝ≥0}
    (hX : HasLaw X (noncentralChiSquaredMeasure k l) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω - ((k : ℝ) + l)) (2 * (k + 2 * l)) 2 P :=
  HasTwoSidedSubGammaMGF.of_map (X := fun x : ℝ ↦ x - ((k : ℝ) + l)) hX.aemeasurable
    (hX.map_eq ▸ ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_noncentralChiSquaredMeasure k l)

end SubGammaBridges

/-! ### 2. Birgé Lemma 8.1 Upper and Lower Tail Bounds -/

section BirgeTails

private lemma sqrt_two_mul_two_mul (k l : ℝ≥0) (t : ℝ) :
    √(2 * ((2 * (k + 2 * l) : ℝ≥0) : ℝ) * t) = 2 * √(((k : ℝ) + 2 * l) * t) := by
  have hsq : 2 * ((2 * (k + 2 * l) : ℝ≥0) : ℝ) * t = 2 ^ 2 * (((k : ℝ) + 2 * l) * t) := by
    push_cast; ring
  rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **Birgé (2001) Lemma 8.1 upper tail bound** (closed ray `Ici`): for all `k l : ℝ≥0` and
`t ≥ 0`,
`(noncentralChiSquaredMeasure k l).real (Set.Ici (k + l + 2 * √((k + 2 * l) * t) + 2 * t)) ≤
Real.exp (-t)`. -/
theorem birge_noncentralChiSquared_upper (k l : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (noncentralChiSquaredMeasure k l).real
        (Set.Ici ((k : ℝ) + l + 2 * √(((k : ℝ) + 2 * l) * t) + 2 * t)) ≤ Real.exp (-t) := by
  have h := (hasSubGammaMGF_sub_noncentralChiSquaredMeasure k l).measureReal_ge_quantile_le
    (Or.inr (by norm_num : (0 : ℝ≥0) < 2)) ht
  rw [sqrt_two_mul_two_mul k l t] at h
  have hset : Set.Ici ((k : ℝ) + l + 2 * √(((k : ℝ) + 2 * l) * t) + 2 * t) =
      {x : ℝ | 2 * √(((k : ℝ) + 2 * l) * t) + ((2 : ℝ≥0) : ℝ) * t ≤ x - ((k : ℝ) + l)} := by
    ext x
    simp only [Set.mem_Ici, Set.mem_ofPred_eq, NNReal.coe_ofNat]
    constructor <;> intro hx <;> linarith
  rwa [hset]

/-- **Birgé (2001) Lemma 8.1 upper tail bound** (open ray `Ioi`): for all `k l : ℝ≥0` and
`t ≥ 0`,
`(noncentralChiSquaredMeasure k l).real (Set.Ioi (k + l + 2 * √((k + 2 * l) * t) + 2 * t)) ≤
Real.exp (-t)`. -/
theorem birge_noncentralChiSquared_upper_Ioi (k l : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (noncentralChiSquaredMeasure k l).real
        (Set.Ioi ((k : ℝ) + l + 2 * √(((k : ℝ) + 2 * l) * t) + 2 * t)) ≤ Real.exp (-t) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k.coe_nonneg l
  exact (measureReal_mono Ioi_subset_Ici_self).trans (birge_noncentralChiSquared_upper k l ht)

/-- **Birgé (2001) Lemma 8.1 lower tail bound** (closed ray `Iic`): whenever `0 < k ∨ 0 < l` and
`t ≥ 0`, `(noncentralChiSquaredMeasure k l).real (Set.Iic (k + l - 2 * √((k + 2 * l) * t))) ≤
Real.exp (-t)`. -/
theorem birge_noncentralChiSquared_lower {k l : ℝ≥0} (hkl : 0 < k ∨ 0 < l) {t : ℝ} (ht : 0 ≤ t) :
    (noncentralChiSquaredMeasure k l).real
        (Set.Iic ((k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t))) ≤ Real.exp (-t) := by
  have hv : 0 < 2 * (k + 2 * l) := by
    rcases hkl with hk | hl
    · positivity
    · exact mul_pos (by norm_num) (lt_of_lt_of_le (mul_pos (by norm_num) hl) (le_add_self))
  have h := (hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure k l).measureReal_ge_quantile_le
    (Or.inl hv) ht
  rw [sqrt_two_mul_two_mul k l t] at h
  have hset : Set.Iic ((k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t)) =
      {x : ℝ | 2 * √(((k : ℝ) + 2 * l) * t) + ((0 : ℝ≥0) : ℝ) * t ≤ ((k : ℝ) + l) - x} := by
    ext x
    simp only [Set.mem_Iic, Set.mem_ofPred_eq, NNReal.coe_zero, zero_mul, add_zero]
    constructor <;> intro hx <;> linarith
  rwa [hset]

/-- **Birgé (2001) Lemma 8.1 strict lower tail bound** (open ray `Iio`): for all `k l : ℝ≥0`
(including `(0, 0)`) and `t ≥ 0`,
`(noncentralChiSquaredMeasure k l).real (Set.Iio (k + l - 2 * √((k + 2 * l) * t))) ≤
Real.exp (-t)`. -/
theorem birge_noncentralChiSquared_lower_Iio (k l : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (noncentralChiSquaredMeasure k l).real
        (Set.Iio ((k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t))) ≤ Real.exp (-t) := by
  have h :=
    (hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure k l).measureReal_gt_quantile_le ht
  rw [sqrt_two_mul_two_mul k l t] at h
  have hset : Set.Iio ((k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t)) =
      {x : ℝ | 2 * √(((k : ℝ) + 2 * l) * t) + ((0 : ℝ≥0) : ℝ) * t < ((k : ℝ) + l) - x} := by
    ext x
    simp only [Set.mem_Iio, Set.mem_ofPred_eq, NNReal.coe_zero, zero_mul, add_zero]
    constructor <;> intro hx <;> linarith
  rwa [hset]

/-- Rational Bernstein upper-tail form for `noncentralChiSquaredMeasure k l`: for all `k l : ℝ≥0`
and `u ≥ 0`, `(noncentralChiSquaredMeasure k l).real (Set.Ici (k + l + u)) ≤
Real.exp (-u ^ 2 / (4 * (k + 2 * l + u)))`. -/
theorem noncentralChiSquaredMeasure_real_Ici_add_le (k l : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    (noncentralChiSquaredMeasure k l).real (Set.Ici ((k : ℝ) + l + u)) ≤
      Real.exp (-u ^ 2 / (4 * ((k : ℝ) + 2 * l + u))) := by
  have h := (hasSubGammaMGF_sub_noncentralChiSquaredMeasure k l).measureReal_ge_le hu
  have hset : Set.Ici ((k : ℝ) + l + u) = {x : ℝ | u ≤ x - ((k : ℝ) + l)} := by
    ext x; simp only [Set.mem_Ici, Set.mem_ofPred_eq]; constructor <;> intro hx <;> linarith
  rw [hset]
  refine h.trans_eq ?_
  congr 1; push_cast; ring

/-- Rational sub-Gaussian lower-tail form for `noncentralChiSquaredMeasure k l`: for all
`k l : ℝ≥0` and `u ≥ 0`, `(noncentralChiSquaredMeasure k l).real (Set.Iic (k + l - u)) ≤
Real.exp (-u ^ 2 / (4 * (k + 2 * l)))`. -/
theorem noncentralChiSquaredMeasure_real_Iic_sub_le (k l : ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    (noncentralChiSquaredMeasure k l).real (Set.Iic ((k : ℝ) + l - u)) ≤
      Real.exp (-u ^ 2 / (4 * ((k : ℝ) + 2 * l))) := by
  have h := (hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure k l).measureReal_ge_le hu
  have hset : Set.Iic ((k : ℝ) + l - u) = {x : ℝ | u ≤ ((k : ℝ) + l) - x} := by
    ext x; simp only [Set.mem_Iic, Set.mem_ofPred_eq]; constructor <;> intro hx <;> linarith
  rw [hset]
  refine h.trans_eq ?_
  congr 1; push_cast; ring

/-- **Birgé (2001) Lemma 8.1 upper tail bound** (`HasLaw` form, closed threshold): for any random
variable `X : Ω → ℝ` with law `noncentralChiSquaredMeasure k l` under `P` and any `t ≥ 0`,
`P.real {ω | k + l + 2 * √((k + 2 * l) * t) + 2 * t ≤ X ω} ≤ Real.exp (-t)`. -/
theorem HasLaw.birge_noncentralChiSquared_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k l : ℝ≥0} (hX : HasLaw X (noncentralChiSquaredMeasure k l) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (k : ℝ) + l + 2 * √(((k : ℝ) + 2 * l) * t) + 2 * t ≤ X ω} ≤ Real.exp (-t) := by
  rw [hX.measureReal_eq (p := fun x : ℝ ↦ (k : ℝ) + l + 2 * √(((k : ℝ) + 2 * l) * t) + 2 * t ≤ x)
    measurableSet_Ici]
  exact ProbabilityTheory.birge_noncentralChiSquared_upper k l ht

/-- **Birgé (2001) Lemma 8.1 upper tail bound** (`HasLaw` form, strict threshold). -/
theorem HasLaw.birge_noncentralChiSquared_upper_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k l : ℝ≥0}
    (hX : HasLaw X (noncentralChiSquaredMeasure k l) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (k : ℝ) + l + 2 * √(((k : ℝ) + 2 * l) * t) + 2 * t < X ω} ≤ Real.exp (-t) := by
  rw [hX.measureReal_eq (p := fun x : ℝ ↦ (k : ℝ) + l + 2 * √(((k : ℝ) + 2 * l) * t) + 2 * t < x)
    measurableSet_Ioi]
  exact ProbabilityTheory.birge_noncentralChiSquared_upper_Ioi k l ht

/-- **Birgé (2001) Lemma 8.1 lower tail bound** (`HasLaw` form, closed threshold): for any random
variable `X : Ω → ℝ` with law `noncentralChiSquaredMeasure k l` under `P` (`0 < k ∨ 0 < l`) and
any `t ≥ 0`, `P.real {ω | X ω ≤ k + l - 2 * √((k + 2 * l) * t)} ≤ Real.exp (-t)`. -/
theorem HasLaw.birge_noncentralChiSquared_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k l : ℝ≥0} (hX : HasLaw X (noncentralChiSquaredMeasure k l) P)
    (hkl : 0 < k ∨ 0 < l) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | X ω ≤ (k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t)} ≤ Real.exp (-t) := by
  rw [hX.measureReal_eq (p := fun x : ℝ ↦ x ≤ (k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t))
    measurableSet_Iic]
  exact ProbabilityTheory.birge_noncentralChiSquared_lower hkl ht

/-- **Birgé (2001) Lemma 8.1 strict lower tail bound** (`HasLaw` form, open threshold, valid for
all `k l : ℝ≥0`). -/
theorem HasLaw.birge_noncentralChiSquared_lower_Iio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k l : ℝ≥0}
    (hX : HasLaw X (noncentralChiSquaredMeasure k l) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | X ω < (k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t)} ≤ Real.exp (-t) := by
  rw [hX.measureReal_eq (p := fun x : ℝ ↦ x < (k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t))
    measurableSet_Iio]
  exact ProbabilityTheory.birge_noncentralChiSquared_lower_Iio k l ht

/-- **Laurent–Massart / Birgé upper tail bound for central chi-squared laws** (`Ici` form). -/
theorem birge_chiSquared_upper (k : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (chiSquaredMeasure k).real (Set.Ici ((k : ℝ) + 2 * √((k : ℝ) * t) + 2 * t)) ≤
      Real.exp (-t) := by
  simpa using birge_noncentralChiSquared_upper k 0 ht

/-- **Laurent–Massart / Birgé upper tail bound for central chi-squared laws** (`Ioi` form). -/
theorem birge_chiSquared_upper_Ioi (k : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (chiSquaredMeasure k).real (Set.Ioi ((k : ℝ) + 2 * √((k : ℝ) * t) + 2 * t)) ≤
      Real.exp (-t) := by
  simpa using birge_noncentralChiSquared_upper_Ioi k 0 ht

/-- **Laurent–Massart / Birgé lower tail bound for positive-degree central chi-squared laws**
(`Iic` form). -/
theorem birge_chiSquared_lower {k : ℝ≥0} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    (chiSquaredMeasure k).real (Set.Iic ((k : ℝ) - 2 * √((k : ℝ) * t))) ≤ Real.exp (-t) := by
  simpa using birge_noncentralChiSquared_lower (k := k) (l := 0) (Or.inl hk) ht

/-- **Laurent–Massart / Birgé strict lower tail bound for central chi-squared laws** (`Iio` form,
valid for all `k : ℝ≥0`). -/
theorem birge_chiSquared_lower_Iio (k : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (chiSquaredMeasure k).real (Set.Iio ((k : ℝ) - 2 * √((k : ℝ) * t))) ≤ Real.exp (-t) := by
  simpa using birge_noncentralChiSquared_lower_Iio k 0 ht

/-- **Laurent–Massart / Birgé upper tail bound** (`HasLaw` form for central chi-squared). -/
theorem HasLaw.birge_chiSquared_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k : ℝ≥0} (hX : HasLaw X (chiSquaredMeasure k) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (k : ℝ) + 2 * √((k : ℝ) * t) + 2 * t ≤ X ω} ≤ Real.exp (-t) := by
  rw [← noncentralChiSquaredMeasure_zero_noncentrality (k : ℝ)] at hX
  simpa using hX.birge_noncentralChiSquared_upper ht

/-- **Laurent–Massart / Birgé lower tail bound** (`HasLaw` form for central chi-squared with
`0 < k`). -/
theorem HasLaw.birge_chiSquared_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k : ℝ≥0} (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 < k)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | X ω ≤ (k : ℝ) - 2 * √((k : ℝ) * t)} ≤ Real.exp (-t) := by
  rw [← noncentralChiSquaredMeasure_zero_noncentrality (k : ℝ)] at hX
  simpa using hX.birge_noncentralChiSquared_lower (Or.inl hk) ht

/-- **Birgé upper tail bound for sums of squares of independent unit-variance Gaussians**. -/
theorem iIndepFun.birge_sum_sq_gaussianReal_noncentral_upper {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ} {m : ι → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    let l : ℝ≥0 := ∑ i, ‖m i‖₊ ^ 2
    P.real {ω | (Fintype.card ι : ℝ) + l +
        2 * √(((Fintype.card ι : ℝ) + 2 * l) * t) + 2 * t ≤ ∑ i, X i ω ^ 2} ≤
      Real.exp (-t) := by
  intro l
  have hsum := hindep.hasLaw_sum_sq_gaussianReal_noncentral hlaw
  simpa [l] using hsum.birge_noncentralChiSquared_upper (k := Fintype.card ι) (l := l) ht

/-- **Birgé lower tail bound for sums of squares of independent unit-variance Gaussians** when
`Nonempty ι` (or nonzero mean sum). -/
theorem iIndepFun.birge_sum_sq_gaussianReal_noncentral_lower {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ} {m : ι → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) 1) P)
    (hkl : 0 < (Fintype.card ι : ℝ≥0) ∨ 0 < ∑ i, ‖m i‖₊ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    let l : ℝ≥0 := ∑ i, ‖m i‖₊ ^ 2
    P.real {ω | ∑ i, X i ω ^ 2 ≤ (Fintype.card ι : ℝ) + l -
        2 * √(((Fintype.card ι : ℝ) + 2 * l) * t)} ≤ Real.exp (-t) := by
  intro l
  have hsum := hindep.hasLaw_sum_sq_gaussianReal_noncentral hlaw
  simpa [l] using hsum.birge_noncentralChiSquared_lower (k := Fintype.card ι) (l := l) hkl ht

/-- **Birgé upper tail bound for the squared Euclidean norm of an identity-covariance Gaussian
random vector**. -/
theorem HasLaw.birge_norm_sq_multivariateGaussian_upper {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateGaussian m (1 : Matrix ι ι ℝ)) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (Fintype.card ι : ℝ) + ‖m‖₊ ^ 2 +
        2 * √(((Fintype.card ι : ℝ) + 2 * (‖m‖₊ ^ 2 : ℝ≥0)) * t) + 2 * t ≤ ‖X ω‖ ^ 2} ≤
      Real.exp (-t) := by
  simpa using (hX.norm_sq_multivariateGaussian).birge_noncentralChiSquared_upper
    (k := Fintype.card ι) (l := ‖m‖₊ ^ 2) ht

/-- **Birgé lower tail bound for the squared Euclidean norm of an identity-covariance Gaussian
random vector** when `0 < Fintype.card ι` or `0 < ‖m‖₊ ^ 2`. -/
theorem HasLaw.birge_norm_sq_multivariateGaussian_lower {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateGaussian m (1 : Matrix ι ι ℝ)) P)
    (hkl : 0 < (Fintype.card ι : ℝ≥0) ∨ 0 < ‖m‖₊ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ‖X ω‖ ^ 2 ≤ (Fintype.card ι : ℝ) + ‖m‖₊ ^ 2 -
        2 * √(((Fintype.card ι : ℝ) + 2 * (‖m‖₊ ^ 2 : ℝ≥0)) * t)} ≤ Real.exp (-t) := by
  simpa using (hX.norm_sq_multivariateGaussian).birge_noncentralChiSquared_lower
    (k := Fintype.card ι) (l := ‖m‖₊ ^ 2) hkl ht

/-- Stochastic comparison upper-tail transfer: if `k₁ ≤ k₂` and `l₁ ≤ l₂`, then
`noncentralChiSquaredMeasure k₁ l₁` obeys the Birgé upper tail bound at parameters `(k₂, l₂)`. -/
theorem birge_noncentralChiSquared_upper_Ioi_of_le {k₁ k₂ l₁ l₂ : ℝ≥0} (hk : k₁ ≤ k₂)
    (hl : l₁ ≤ l₂) {t : ℝ} (ht : 0 ≤ t) :
    (noncentralChiSquaredMeasure k₁ l₁).real
        (Set.Ioi ((k₂ : ℝ) + l₂ + 2 * √(((k₂ : ℝ) + 2 * l₂) * t) + 2 * t)) ≤ Real.exp (-t) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k₁.coe_nonneg l₁
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k₂.coe_nonneg l₂
  have hcdf := cdf_noncentralChiSquaredMeasure_le k₁.coe_nonneg (NNReal.coe_le_coe.mpr hk) hl
    ((k₂ : ℝ) + l₂ + 2 * √(((k₂ : ℝ) + 2 * l₂) * t) + 2 * t)
  have hle : (noncentralChiSquaredMeasure k₁ l₁).real
      (Set.Ioi ((k₂ : ℝ) + l₂ + 2 * √(((k₂ : ℝ) + 2 * l₂) * t) + 2 * t)) ≤
      (noncentralChiSquaredMeasure k₂ l₂).real
        (Set.Ioi ((k₂ : ℝ) + l₂ + 2 * √(((k₂ : ℝ) + 2 * l₂) * t) + 2 * t)) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
    linarith
  exact hle.trans (birge_noncentralChiSquared_upper_Ioi k₂ l₂ ht)

/-- Stochastic comparison lower-tail transfer: if `k₁ ≤ k₂`, `l₁ ≤ l₂`, and `0 < k₁ ∨ 0 < l₁`,
then `noncentralChiSquaredMeasure k₂ l₂` obeys the Birgé lower tail bound at `(k₁, l₁)`. -/
theorem birge_noncentralChiSquared_lower_of_le {k₁ k₂ l₁ l₂ : ℝ≥0} (hkl : 0 < k₁ ∨ 0 < l₁)
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) {t : ℝ} (ht : 0 ≤ t) :
    (noncentralChiSquaredMeasure k₂ l₂).real
        (Set.Iic ((k₁ : ℝ) + l₁ - 2 * √(((k₁ : ℝ) + 2 * l₁) * t))) ≤ Real.exp (-t) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k₁.coe_nonneg l₁
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k₂.coe_nonneg l₂
  have hcdf := cdf_noncentralChiSquaredMeasure_le k₁.coe_nonneg (NNReal.coe_le_coe.mpr hk) hl
    ((k₁ : ℝ) + l₁ - 2 * √(((k₁ : ℝ) + 2 * l₁) * t))
  rw [← cdf_eq_real] at *
  exact hcdf.trans (by rw [cdf_eq_real]; exact birge_noncentralChiSquared_lower hkl ht)

end BirgeTails

/-! ### 3. Chi-Squared Quantile Upper Bound and Decision-Set Corollaries -/

section QuantileAndTests

/-- **Birgé upper bound on noncentral chi-squared quantiles**: for all `k l : ℝ≥0` and
`α ∈ (0, 1)`, `(noncentralChiSquaredMeasure k l).quantile (1 - α) ≤
k + l + 2 * √((k + 2 * l) * (-Real.log α)) + 2 * (-Real.log α)`. -/
theorem noncentralChiSquaredMeasure_quantile_one_sub_le (k l : ℝ≥0) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    (noncentralChiSquaredMeasure k l).quantile (1 - α) ≤
      (k : ℝ) + l + 2 * √(((k : ℝ) + 2 * l) * (-Real.log α)) + 2 * (-Real.log α) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k.coe_nonneg l
  have ht : 0 ≤ -Real.log α := neg_nonneg.mpr (Real.log_nonpos hα₀.le hα₁.le)
  have htail := birge_noncentralChiSquared_upper_Ioi k l ht
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, neg_neg, Real.exp_log hα₀] at htail
  exact (Measure.quantile_le_iff _ (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)).mpr (by linarith)

/-- **Birgé / Laurent–Massart upper bound on central chi-squared quantiles**: for `0 < k` and
`α ∈ (0, 1)`, `(chiSquaredMeasure k).quantile (1 - α) ≤
k + 2 * √(k * (-Real.log α)) + 2 * (-Real.log α)`. -/
theorem chiSquaredMeasure_quantile_one_sub_le {k : ℝ≥0} {α : ℝ} (hk : 0 < k)
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    (chiSquaredMeasure k).quantile (1 - α) ≤
      (k : ℝ) + 2 * √((k : ℝ) * (-Real.log α)) + 2 * (-Real.log α) := by
  have hk' : (0 : ℝ) < k := hk
  let _ := isProbabilityMeasure_chiSquaredMeasure hk'.le
  have ht : 0 ≤ -Real.log α := neg_nonneg.mpr (Real.log_nonpos hα₀.le hα₁.le)
  have htail : (chiSquaredMeasure k).real
      (Set.Ioi ((k : ℝ) + 2 * √((k : ℝ) * (-Real.log α)) + 2 * (-Real.log α))) ≤ α := by
    refine (measureReal_mono Ioi_subset_Ici_self).trans ?_
    simpa [Real.exp_log hα₀] using birge_chiSquared_upper k ht
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at htail
  exact (Measure.quantile_le_iff _ (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)).mpr (by linarith)

/-- The level-`α` chi-squared acceptance region `chiSquaredAcceptSet k α S` is contained in the
Birgé explicit threshold sublevel set
`{x | S x ≤ k + 2 * √(k * (-Real.log α)) + 2 * (-Real.log α)}` whenever `0 < k` and
`α ∈ (0, 1)`. -/
theorem chiSquaredAcceptSet_subset_birge {X : Type*} {k : ℝ≥0} {α : ℝ} (hk : 0 < k)
    (hα₀ : 0 < α) (hα₁ : α < 1) (S : X → ℝ) :
    chiSquaredAcceptSet k α S ⊆
      {x : X | S x ≤ (k : ℝ) + 2 * √((k : ℝ) * (-Real.log α)) + 2 * (-Real.log α)} :=
  fun _ hx ↦ le_trans hx (chiSquaredMeasure_quantile_one_sub_le hk hα₀ hα₁)

/-- Exceeding the Birgé explicit threshold `k + 2 * √(k * (-Real.log α)) + 2 * (-Real.log α)`
implies membership in `chiSquaredRejectSet k α S` whenever `0 < k` and `α ∈ (0, 1)`. -/
theorem birge_subset_chiSquaredRejectSet {X : Type*} {k : ℝ≥0} {α : ℝ} (hk : 0 < k)
    (hα₀ : 0 < α) (hα₁ : α < 1) (S : X → ℝ) :
    {x : X | (k : ℝ) + 2 * √((k : ℝ) * (-Real.log α)) + 2 * (-Real.log α) < S x} ⊆
      chiSquaredRejectSet k α S :=
  fun _ hx ↦ lt_of_le_of_lt (chiSquaredMeasure_quantile_one_sub_le hk hα₀ hα₁) hx

/-- **Type II error upper bound for level-`α` chi-squared acceptance tests under noncentral
alternatives**: if `S` has law `noncentralChiSquaredMeasure k l` under `P` (`0 < k`),
`α ∈ (0, 1)`, `t ≥ 0`, and the noncentrality satisfies the Birgé separation condition
`2 * √(k * (-Real.log α)) + 2 * (-Real.log α) + 2 * √((k + 2 * l) * t) ≤ l`, then
`P.real (chiSquaredAcceptSet k α S) ≤ Real.exp (-t)`. -/
theorem HasLaw.measureReal_chiSquaredAcceptSet_le_of_noncentralChiSquared {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ} {k l : ℝ≥0} {α t : ℝ}
    (hS : HasLaw S (noncentralChiSquaredMeasure k l) P) (hk : 0 < k) (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 ≤ t)
    (hsep : 2 * √((k : ℝ) * (-Real.log α)) + 2 * (-Real.log α) +
      2 * √(((k : ℝ) + 2 * l) * t) ≤ l) :
    P.real (chiSquaredAcceptSet k α S) ≤ Real.exp (-t) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k.coe_nonneg l
  let _ := hS.isFiniteMeasure
  have hsub : chiSquaredAcceptSet k α S ⊆
      {ω : Ω | S ω ≤ (k : ℝ) + l - 2 * √(((k : ℝ) + 2 * l) * t)} := fun ω hω ↦ by
    have hq := chiSquaredAcceptSet_subset_birge hk hα₀ hα₁ S hω
    dsimp only [Set.mem_ofPred_eq] at hq ⊢
    linarith
  exact (measureReal_mono hsub).trans (hS.birge_noncentralChiSquared_lower (Or.inl hk) ht)

/-- **Power lower bound for level-`α` chi-squared rejection tests under noncentral alternatives**:
under the hypotheses of `HasLaw.measureReal_chiSquaredAcceptSet_le_of_noncentralChiSquared`,
`1 - Real.exp (-t) ≤ P.real (chiSquaredRejectSet k α S)`. -/
theorem HasLaw.le_measureReal_chiSquaredRejectSet_of_noncentralChiSquared {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → ℝ} {k l : ℝ≥0} {α t : ℝ}
    (hS : HasLaw S (noncentralChiSquaredMeasure k l) P) (hk : 0 < k) (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 ≤ t)
    (hsep : 2 * √((k : ℝ) * (-Real.log α)) + 2 * (-Real.log α) +
      2 * √(((k : ℝ) + 2 * l) * t) ≤ l) :
    1 - Real.exp (-t) ≤ P.real (chiSquaredRejectSet k α S) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure k.coe_nonneg l
  have hacc := hS.measureReal_chiSquaredAcceptSet_le_of_noncentralChiSquared hk hα₀ hα₁ ht hsep
  have hacc_eq : P.real (chiSquaredAcceptSet k α S) =
      (noncentralChiSquaredMeasure k l).real (Set.Iic ((chiSquaredMeasure k).quantile (1 - α))) :=
    hS.measureReal_eq (p := fun x : ℝ ↦ x ≤ (chiSquaredMeasure k).quantile (1 - α))
      measurableSet_Iic
  have hrej_eq : P.real (chiSquaredRejectSet k α S) =
      (noncentralChiSquaredMeasure k l).real (Set.Ioi ((chiSquaredMeasure k).quantile (1 - α))) :=
    hS.measureReal_eq (p := fun x : ℝ ↦ (chiSquaredMeasure k).quantile (1 - α) < x)
      measurableSet_Ioi
  have hcompl : (noncentralChiSquaredMeasure k l).real
      (Set.Ioi ((chiSquaredMeasure k).quantile (1 - α))) =
      1 - (noncentralChiSquaredMeasure k l).real
        (Set.Iic ((chiSquaredMeasure k).quantile (1 - α))) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [hrej_eq, hcompl, ← hacc_eq]
  linarith

end QuantileAndTests

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness at `(k, l) = (1, 1)`**: on the nontrivial probability space `ℝ` under
`gaussianReal 1 1`, `X x = x ^ 2` has law `noncentralChiSquaredMeasure 1 1`, satisfies the
two-sided sub-gamma cumulant bridge with `(v, c) = (6, 2)` and left-tail sub-gamma bridge
`(6, 0)`, and at `t = 1 / 12` exhibits strictly positive upper and lower tail masses bounded by
`Real.exp (-(1 / 12))`. -/
theorem exists_nontrivial_birge_noncentralChiSquared_witness :
    Nontrivial ℝ ∧
      IsProbabilityMeasure (noncentralChiSquaredMeasure 1 1) ∧
      HasLaw (fun x : ℝ ↦ x ^ 2) (noncentralChiSquaredMeasure 1 1) (gaussianReal 1 1) ∧
      HasSubGammaMGF (fun x : ℝ ↦ x - ((1 : ℝ) + 1)) (2 * (1 + 2 * 1)) 2
        (noncentralChiSquaredMeasure 1 1) ∧
      HasSubGammaMGF (fun x : ℝ ↦ ((1 : ℝ) + 1) - x) (2 * (1 + 2 * 1)) 0
        (noncentralChiSquaredMeasure 1 1) ∧
      0 < (noncentralChiSquaredMeasure 1 1).real
        (Set.Ici ((1 : ℝ) + 1 + 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)) + 2 * (1 / 12))) ∧
      (noncentralChiSquaredMeasure 1 1).real
        (Set.Ici ((1 : ℝ) + 1 + 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)) + 2 * (1 / 12))) ≤
        Real.exp (-(1 / 12)) ∧
      0 < (noncentralChiSquaredMeasure 1 1).real
        (Set.Iic ((1 : ℝ) + 1 - 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)))) ∧
      (noncentralChiSquaredMeasure 1 1).real
        (Set.Iic ((1 : ℝ) + 1 - 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)))) ≤
        Real.exp (-(1 / 12)) := by
  have hprob : IsProbabilityMeasure (noncentralChiSquaredMeasure 1 1) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one 1
  have hlaw : HasLaw (fun x : ℝ ↦ x ^ 2) (noncentralChiSquaredMeasure 1 1) (gaussianReal 1 1) :=
    ⟨by fun_prop, by simpa using gaussianReal_map_sq_noncentral 1⟩
  have hup_pos : 0 < (noncentralChiSquaredMeasure 1 1).real
      (Set.Ici ((1 : ℝ) + 1 + 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)) + 2 * (1 / 12))) := by
    have hlt := cdf_noncentralChiSquaredMeasure_lt_one (k := 1) (l := 1) zero_le_one
      (Or.inl one_ne_zero) ((1 : ℝ) + 1 + 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)) + 2 * (1 / 12))
    have hIoi : 0 < (noncentralChiSquaredMeasure 1 1).real
        (Set.Ioi ((1 : ℝ) + 1 + 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)) + 2 * (1 / 12))) := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; linarith
    exact hIoi.trans_le (measureReal_mono Ioi_subset_Ici_self)
  have hlo_pos : 0 < (noncentralChiSquaredMeasure 1 1).real
      (Set.Iic ((1 : ℝ) + 1 - 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)))) := by
    have hval : (1 : ℝ) + 1 - 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)) = 1 := by
      rw [show ((1 : ℝ) + 2 * 1) * (1 / 12) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hval, ← cdf_eq_real]
    exact cdf_noncentralChiSquaredMeasure_pos 1 zero_lt_one
  have hup_le : (noncentralChiSquaredMeasure 1 1).real
      (Set.Ici ((1 : ℝ) + 1 + 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)) + 2 * (1 / 12))) ≤
      Real.exp (-(1 / 12)) := by
    simpa using birge_noncentralChiSquared_upper 1 1 (t := 1 / 12) (by norm_num)
  have hlo_le : (noncentralChiSquaredMeasure 1 1).real
      (Set.Iic ((1 : ℝ) + 1 - 2 * √(((1 : ℝ) + 2 * 1) * (1 / 12)))) ≤
      Real.exp (-(1 / 12)) := by
    simpa using birge_noncentralChiSquared_lower (k := 1) (l := 1) (Or.inl zero_lt_one)
      (t := 1 / 12) (by norm_num)
  exact ⟨inferInstance, hprob, hlaw,
    by simpa using hasSubGammaMGF_sub_noncentralChiSquaredMeasure 1 1,
    by simpa using hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure 1 1,
    hup_pos, hup_le, hlo_pos, hlo_le⟩

/-- **Sharpness of the right-tail scale `c = 2`**: whenever `0 < k ∨ 0 < l`, no variance factor
`v : ℝ≥0` and scale `c < 2` can satisfy `HasSubGammaMGF (fun x ↦ x - (k + l)) v c` under
`noncentralChiSquaredMeasure k l`, because exponential integrability fails at `t = 2⁻¹`. -/
theorem not_hasSubGammaMGF_sub_noncentralChiSquaredMeasure_of_lt_two {k l : ℝ≥0}
    (hkl : 0 < k ∨ 0 < l) (v : ℝ≥0) {c : ℝ≥0} (hc : c < 2) :
    ¬ HasSubGammaMGF (fun x : ℝ ↦ x - ((k : ℝ) + l)) v c
      (noncentralChiSquaredMeasure k l) := by
  intro hsg
  have hc_lt : (c : ℝ) * 2⁻¹ < 1 := by have hc' : (c : ℝ) < 2 := hc; linarith
  have hint := hsg.integrable_exp_mul (by norm_num) hc_lt
  have hint_id : Integrable (fun x : ℝ ↦ Real.exp (2⁻¹ * x))
      (noncentralChiSquaredMeasure k l) := by
    rw [show (fun x : ℝ ↦ Real.exp (2⁻¹ * x)) =
        fun x : ℝ ↦ Real.exp (2⁻¹ * ((k : ℝ) + l)) * Real.exp (2⁻¹ * (x - ((k : ℝ) + l))) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact hint.const_mul _
  have hne : (k : ℝ) ≠ 0 ∨ l ≠ 0 := by
    rcases hkl with hk | hl
    · exact Or.inl (NNReal.coe_pos.mpr hk).ne'
    · exact Or.inr hl.ne'
  exact not_integrable_exp_mul_noncentralChiSquaredMeasure k.coe_nonneg hne le_rfl hint_id

/-- **Non-sub-Gaussianity of noncentral chi-squared upper tails**: whenever `0 < k ∨ 0 < l`, scale
`c = 0` fails `HasSubGammaMGF` for `x ↦ x - (k + l)` under `noncentralChiSquaredMeasure k l`. -/
theorem not_hasSubGammaMGF_sub_noncentralChiSquaredMeasure_zero_scale {k l : ℝ≥0}
    (hkl : 0 < k ∨ 0 < l) (v : ℝ≥0) :
    ¬ HasSubGammaMGF (fun x : ℝ ↦ x - ((k : ℝ) + l)) v 0
      (noncentralChiSquaredMeasure k l) :=
  not_hasSubGammaMGF_sub_noncentralChiSquaredMeasure_of_lt_two hkl v zero_lt_two

/-- **Sharpness of `0 < k ∨ 0 < l` in the closed lower tail (all `t > 0`)**: at `(k, l) = (0, 0)`,
`noncentralChiSquaredMeasure 0 0 = Measure.dirac 0`, so the `Iic` lower tail has mass
`1 > exp (-t)` for every `t > 0`. -/
theorem not_birge_noncentralChiSquared_lower_Iic_zero_of_pos {t : ℝ} (ht : 0 < t) :
    ¬ (noncentralChiSquaredMeasure 0 0).real
        (Set.Iic ((0 : ℝ) + 0 - 2 * √(((0 : ℝ) + 2 * 0) * t))) ≤ Real.exp (-t) := by
  simp only [add_zero, mul_zero, zero_mul, Real.sqrt_zero, sub_zero,
    noncentralChiSquaredMeasure_zero_noncentrality, chiSquaredMeasure_zero]
  rw [measureReal_def, Measure.dirac_apply_of_mem (Set.mem_Iic.mpr le_rfl), ENNReal.toReal_one]
  exact not_le_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

/-- **Sharpness witness at `t = 1`**: `(k, l) = (0, 0)` violates the closed lower-tail `Iic`
Birgé bound at `t = 1`. -/
theorem not_birge_noncentralChiSquared_lower_Iic_zero :
    ¬ (noncentralChiSquaredMeasure 0 0).real
        (Set.Iic ((0 : ℝ) + 0 - 2 * √(((0 : ℝ) + 2 * 0) * 1))) ≤ Real.exp (-1) :=
  not_birge_noncentralChiSquared_lower_Iic_zero_of_pos zero_lt_one

end Witnesses

end ProbabilityTheory
