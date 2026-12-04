module

public import PaperLib.Probability.Concentration.SubGamma
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
public import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Support
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

/-!
# Central Lower-Tail Sub-Gaussianity and Noncentral Chi-Squared Tail Bounds

This module establishes quadratic sub-Gaussian lower-tail inequalities for central chi-squared laws
together with non-asymptotic Cramér–Chernoff, sub-gamma, Birgé–Massart, and multiplicative
lower-tail bounds for `TauCeti.Probability.noncentralChiSquaredMeasure`:

1. **Central chi-squared quadratic lower tail**:
   - `ProbabilityTheory.measureReal_chiSquaredMeasure_Iic_sub_le_exp` and
     `ProbabilityTheory.measureReal_chiSquaredMeasure_Iio_sub_le_exp`: for every `k > 0` and
     `c ≥ 0`, `(chiSquaredMeasure k).real (Iic (k - c)) ≤ exp (-(c ^ 2 / (4 * k)))` (and
     corresponding `HasLaw` forms).
2. **Noncentral chi-squared upper tail and sub-gamma / Birgé–Massart bounds**:
   - `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp` and
     `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Ioi_add_le_exp`: for `p > 0`,
     `l : ℝ≥0`, and `c ≥ 0`,
     `(noncentralChiSquaredMeasure p l).real (Ici (p + l + c)) ≤
       exp (-(p / 2) * (c / (p + l) - log (1 + c / (p + l))))`,
     alongside relative-deviation (`(1 + ε) * (p + l)`) and rational Bernstein corollaries.
   - `ProbabilityTheory.hasSubGammaMGF_sub_noncentralChiSquaredMeasure`,
     `ProbabilityTheory.hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure`, and
     `ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_noncentralChiSquaredMeasure`: centered
     noncentral chi-squared variables satisfy `HasTwoSidedSubGammaMGF` with parameters
     `(2 * (p + 2 * l), 2)`, while their negated deviations satisfy one-sided sub-Gaussian
     tail bounds (`c = 0`), yielding Birgé–Massart quantile tail inequalities.
3. **Noncentral chi-squared lower tails**:
   - `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp_sqrt` and
     `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp`: for `p ≥ 0`,
     `l : ℝ≥0`, and `0 ≤ ω ≤ 1`,
     `(noncentralChiSquaredMeasure p l).real (Iic (ω * l)) ≤ exp (-(l * (1 - √ω) ^ 2 / 2)) ≤
       exp (-(l * (1 - ω) ^ 2 / 8))`.
   - `ProbabilityTheory.exists_pos_measureReal_noncentralChiSquaredMeasure_Iic_mul_le`: for
     every `ω < 1`, there exists `c₁ > 0` depending only on `ω` such that for all `p ≥ 0` and
     `l > 0`, `(noncentralChiSquaredMeasure p l).real (Iic (ω * l)) ≤
       c₁ * l⁻¹ * exp (-(l * (1 - ω) ^ 2 / 8))`.
   - `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Iic_sub_le_exp`: for `p > 0`,
     `l : ℝ≥0`, and `c ≥ 0`, `(noncentralChiSquaredMeasure p l).real (Iic (p - c)) ≤
       exp (-(c ^ 2 / (4 * p)))`.
4. **Concrete evaluations, non-vacuity witnesses, and sharpness counterexamples**:
   - `ProbabilityTheory.measureReal_chiSquaredMeasure_two_Ioi`: exact survival probability
     `(chiSquaredMeasure 2).real (Ioi x) = exp (-x / 2)` for `x ≥ 0`.
   - `ProbabilityTheory.two_mul_exp_lt_measureReal_chiSquaredMeasure_two_abs_gt` and
     `ProbabilityTheory.not_forall_two_mul_exp_le_chiSquaredMeasure_two`: refutation of a global
     two-sided sub-Gaussian bound `2 * exp (-(c ^ 2 / (4 * k)))` at `k = 2`, `c = 7`.
   - `ProbabilityTheory.not_exists_uniform_const_noncentralChiSquared_lower_tail`: failure of a
     single prefactor `c₁` uniform over `ω < 1` in the inverse-noncentrality lower tail.
   - `ProbabilityTheory.exists_nontrivial_multivariateGaussian_norm_sq_noncentralChiSquared_tails`:
     realization via `HasLaw.norm_sq_multivariateGaussian` on `EuclideanSpace ℝ (Fin 4)`.

## Main declarations

* `ProbabilityTheory.measureReal_chiSquaredMeasure_Iic_sub_le_exp`
* `ProbabilityTheory.measureReal_chiSquaredMeasure_Iio_sub_le_exp`
* `ProbabilityTheory.HasLaw.measureReal_sub_le_neg_le_exp_of_chiSquared`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Ioi_add_le_exp`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Ici_one_add_mul_le_exp`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp_div`
* `ProbabilityTheory.hasSubGammaMGF_sub_noncentralChiSquaredMeasure`
* `ProbabilityTheory.hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure`
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_noncentralChiSquaredMeasure`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Ici_birge_le_exp`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp_subGamma`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Iic_add_sub_le_exp`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp_sqrt`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp`
* `ProbabilityTheory.exists_pos_measureReal_noncentralChiSquaredMeasure_Iic_mul_le`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Iic_sub_le_exp`
* `ProbabilityTheory.measureReal_noncentralChiSquaredMeasure_Iio_sub_le_exp`
* `ProbabilityTheory.measureReal_chiSquaredMeasure_two_Ioi`
* `ProbabilityTheory.two_mul_exp_lt_measureReal_chiSquaredMeasure_two_abs_gt`
* `ProbabilityTheory.not_forall_two_mul_exp_le_chiSquaredMeasure_two`
* `ProbabilityTheory.not_exists_uniform_const_noncentralChiSquared_lower_tail`
* `ProbabilityTheory.exists_nontrivial_multivariateGaussian_norm_sq_noncentralChiSquared_tails`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Elementary logarithm inequalities and central chi-squared lower tail -/

section CentralLowerTail

private lemma neg_log_one_add_add_le_half_sq {u : ℝ} (hu : 0 ≤ u) :
    -Real.log (1 + u) + u ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + Real.log (1 + x) - x
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [show 0 ≤ x from hx]
    exact ((((hasDerivAt_id' x).pow 2).div_const 2).add
      (((hasDerivAt_id' x).const_add 1).log hx1.ne') |>.sub
      (hasDerivAt_id' x)).congr_deriv (by field_simp [hx1.ne']; ring)
  have hle : g 0 ≤ g u := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by have hx' : 0 ≤ x := interior_subset hx; positivity)
    (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.log_one, sub_zero] at hle
  linarith

private lemma div_two_mul_one_add_le_sub_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u)) ≤ u - Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x ↦ x - Real.log (1 + x) - x ^ 2 / (2 * (1 + x))
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (x ^ 2 / (2 * (1 + x) ^ 2)) x := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [show 0 ≤ x from hx]
    have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
    have hd_num : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
      ((hasDerivAt_id' x).pow 2).congr_deriv (by simp)
    have hd_den : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y)) 2 x := by simpa using hd1.const_mul 2
    exact (((hasDerivAt_id' x).sub (hd1.log hx1.ne')).sub
      (hd_num.div hd_den (by positivity))).congr_deriv (by field_simp [hx1.ne']; ring)
  have hle : f 0 ≤ f u := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by have hx' : 0 ≤ x := interior_subset hx; positivity)
    (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_one, zero_div] at hle
  linarith

/-- **Central chi-squared quadratic closed lower tail.** For every `k > 0` and `c ≥ 0`,
`(chiSquaredMeasure k).real (Iic (k - c)) ≤ exp (-(c ^ 2 / (4 * k)))`. -/
theorem measureReal_chiSquaredMeasure_Iic_sub_le_exp {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    (chiSquaredMeasure k).real (Iic (k - c)) ≤ Real.exp (-(c ^ 2 / (4 * k))) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  let t : ℝ := -c / (2 * k)
  have ht_np : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by positivity)
  have ht_lt : t < 2⁻¹ := ht_np.trans_lt (by norm_num)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure k) := by
    have hmem : t ∈ integrableExpSet id (chiSquaredMeasure k) := by
      rw [integrableExpSet_id_chiSquaredMeasure hk, Set.mem_Iio, one_div]
      exact ht_lt
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
  have hch := measure_le_le_exp_mul_mgf (X := id) (μ := chiSquaredMeasure k) (k - c) ht_np hint
  rw [mgf_id_chiSquaredMeasure hk.le ht_lt] at hch
  have h1_sub : 1 - 2 * t = 1 + c / k := by
    dsimp only [t]; field_simp [hk.ne']; ring
  have hpos : 0 < 1 + c / k := by positivity
  have hrpow : (1 - 2 * t) ^ (-(k / 2)) = Real.exp (-(k / 2) * Real.log (1 + c / k)) := by
    rw [h1_sub, Real.rpow_def_of_pos hpos]
    congr 1; ring
  rw [hrpow, ← Real.exp_add] at hch
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  have hlog : -Real.log (1 + c / k) + c / k ≤ (c / k) ^ 2 / 2 :=
    neg_log_one_add_add_le_half_sq (div_nonneg hc hk.le)
  have hcomb : -t * (k - c) + -(k / 2) * Real.log (1 + c / k) =
      (k / 2) * (-Real.log (1 + c / k) + c / k) - c ^ 2 / (2 * k) := by
    dsimp only [t]; field_simp [hk.ne']; ring
  rw [hcomb]
  calc (k / 2) * (-Real.log (1 + c / k) + c / k) - c ^ 2 / (2 * k)
      ≤ (k / 2) * ((c / k) ^ 2 / 2) - c ^ 2 / (2 * k) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hlog (by positivity)) _
    _ = -(c ^ 2 / (4 * k)) := by field_simp [hk.ne']; ring

/-- **Central chi-squared quadratic strict lower tail.** For every `k > 0` and `c ≥ 0`,
`(chiSquaredMeasure k).real (Iio (k - c)) ≤ exp (-(c ^ 2 / (4 * k)))`. -/
theorem measureReal_chiSquaredMeasure_Iio_sub_le_exp {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    (chiSquaredMeasure k).real (Iio (k - c)) ≤ Real.exp (-(c ^ 2 / (4 * k))) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  exact (measureReal_mono Iio_subset_Iic_self).trans
    (measureReal_chiSquaredMeasure_Iic_sub_le_exp hk hc)

/-- **Central chi-squared `HasLaw` closed deviation lower tail.** If `X` has law
`chiSquaredMeasure k` (`k > 0`) under `P`, then for every `c ≥ 0`,
`P.real {ω | X ω - k ≤ -c} ≤ exp (-(c ^ 2 / (4 * k)))`. -/
theorem HasLaw.measureReal_sub_le_neg_le_exp_of_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hX : HasLaw X (chiSquaredMeasure k) P) :
    P.real {ω | X ω - k ≤ -c} ≤ Real.exp (-(c ^ 2 / (4 * k))) := by
  have hset : {ω | X ω - k ≤ -c} = {ω | X ω ≤ k - c} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset, hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ k - c) measurableSet_Iic]
  exact measureReal_chiSquaredMeasure_Iic_sub_le_exp hk hc

/-- **Central chi-squared `HasLaw` strict deviation lower tail.** If `X` has law
`chiSquaredMeasure k` (`k > 0`) under `P`, then for every `c ≥ 0`,
`P.real {ω | X ω - k < -c} ≤ exp (-(c ^ 2 / (4 * k)))`. -/
theorem HasLaw.measureReal_sub_lt_neg_le_exp_of_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hX : HasLaw X (chiSquaredMeasure k) P) :
    P.real {ω | X ω - k < -c} ≤ Real.exp (-(c ^ 2 / (4 * k))) := by
  have hset : {ω | X ω - k < -c} = {ω | X ω < k - c} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset, hX.measureReal_eq (p := fun y : ℝ ↦ y < k - c) measurableSet_Iio]
  exact measureReal_chiSquaredMeasure_Iio_sub_le_exp hk hc

/-- **Central chi-squared `HasLaw` closed lower tail.** If `X` has law `chiSquaredMeasure k`
(`k > 0`) under `P`, then for every `c ≥ 0`, `P.real {ω | X ω ≤ k - c} ≤ exp (-(c ^ 2 / (4 * k)))`.
-/
theorem HasLaw.measureReal_le_sub_le_exp_of_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hX : HasLaw X (chiSquaredMeasure k) P) :
    P.real {ω | X ω ≤ k - c} ≤ Real.exp (-(c ^ 2 / (4 * k))) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ k - c) measurableSet_Iic]
  exact measureReal_chiSquaredMeasure_Iic_sub_le_exp hk hc

/-- **Central chi-squared `HasLaw` strict lower tail.** If `X` has law `chiSquaredMeasure k`
(`k > 0`) under `P`, then for every `c ≥ 0`, `P.real {ω | X ω < k - c} ≤ exp (-(c ^ 2 / (4 * k)))`.
-/
theorem HasLaw.measureReal_lt_sub_le_exp_of_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c)
    (hX : HasLaw X (chiSquaredMeasure k) P) :
    P.real {ω | X ω < k - c} ≤ Real.exp (-(c ^ 2 / (4 * k))) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y < k - c) measurableSet_Iio]
  exact measureReal_chiSquaredMeasure_Iio_sub_le_exp hk hc

end CentralLowerTail

/-! ### 2. Noncentral chi-squared upper tail inequalities -/

section NoncentralUpperTail

/-- **Noncentral chi-squared Cramér–Chernoff closed upper tail.** For `p > 0`, `l : ℝ≥0`, and
`c ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ici (p + l + c)) ≤
  exp (-(p / 2) * (c / (p + l) - log (1 + c / (p + l))))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp {p : ℝ} (hp : 0 < p) (l : ℝ≥0)
    {c : ℝ} (hc : 0 ≤ c) :
    (noncentralChiSquaredMeasure p l).real (Ici (p + (l : ℝ) + c)) ≤
      Real.exp (-(p / 2) * (c / (p + (l : ℝ)) - Real.log (1 + c / (p + (l : ℝ))))) := by
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp.le l
  have hpl : 0 < p + (l : ℝ) := by positivity
  let u : ℝ := c / (p + (l : ℝ))
  have hu : 0 ≤ u := div_nonneg hc hpl.le
  let t : ℝ := u / (2 * (1 + u))
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have ht_lt : t < 2⁻¹ := by
    dsimp only [t]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hint := integrable_exp_mul_noncentralChiSquaredMeasure (k := p) l ht_lt
  have hch := measure_ge_le_exp_mul_mgf (X := id) (μ := noncentralChiSquaredMeasure p l)
    (p + (l : ℝ) + c) ht_nn hint
  rw [mgf_id_noncentralChiSquaredMeasure hp.le l ht_lt] at hch
  have h1u : 0 < 1 + u := by linarith
  have h1_sub : 1 - 2 * t = (1 + u)⁻¹ := by
    dsimp only [t]; field_simp [h1u.ne']; ring
  have hrpow : (1 - 2 * t) ^ (-(p / 2)) = Real.exp ((p / 2) * Real.log (1 + u)) := by
    rw [h1_sub, Real.rpow_def_of_pos (inv_pos.mpr h1u), Real.log_inv]
    congr 1; ring
  have hc_eq : c = (p + (l : ℝ)) * u := by
    dsimp only [u]; field_simp [hpl.ne']
  have hexp_eq : Real.exp (-t * (p + (l : ℝ) + c)) *
      ((1 - 2 * t) ^ (-(p / 2)) * Real.exp ((l : ℝ) * t / (1 - 2 * t))) =
      Real.exp (-(p / 2) * (u - Real.log (1 + u))) := by
    rw [hrpow, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hc_eq, h1_sub]
    dsimp only [t]
    field_simp [h1u.ne']
    ring
  simpa only [Set.Ici, id_eq, hexp_eq] using hch

/-- **Noncentral chi-squared Cramér–Chernoff strict upper tail.** For `p > 0`, `l : ℝ≥0`, and
`c ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ioi (p + l + c)) ≤
  exp (-(p / 2) * (c / (p + l) - log (1 + c / (p + l))))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ioi_add_le_exp {p : ℝ} (hp : 0 < p) (l : ℝ≥0)
    {c : ℝ} (hc : 0 ≤ c) :
    (noncentralChiSquaredMeasure p l).real (Ioi (p + (l : ℝ) + c)) ≤
      Real.exp (-(p / 2) * (c / (p + (l : ℝ)) - Real.log (1 + c / (p + (l : ℝ))))) := by
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp.le l
  exact (measureReal_mono Ioi_subset_Ici_self).trans
    (measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp hp l hc)

/-- **Noncentral chi-squared relative upper tail (closed).** For `p > 0`, `l : ℝ≥0`, and `ε ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ici ((1 + ε) * (p + l))) ≤
  exp (-(p / 2) * (ε - log (1 + ε)))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ici_one_add_mul_le_exp {p ε : ℝ} (hp : 0 < p)
    (l : ℝ≥0) (hε : 0 ≤ ε) :
    (noncentralChiSquaredMeasure p l).real (Ici ((1 + ε) * (p + (l : ℝ)))) ≤
      Real.exp (-(p / 2) * (ε - Real.log (1 + ε))) := by
  have hpl : 0 < p + (l : ℝ) := by positivity
  have h := measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp hp l
    (c := ε * (p + (l : ℝ))) (mul_nonneg hε hpl.le)
  have hdiv : ε * (p + (l : ℝ)) / (p + (l : ℝ)) = ε := mul_div_cancel_right₀ ε hpl.ne'
  have hsum : p + (l : ℝ) + ε * (p + (l : ℝ)) = (1 + ε) * (p + (l : ℝ)) := by ring
  simpa only [hdiv, hsum] using h

/-- **Noncentral chi-squared relative upper tail (strict).** For `p > 0`, `l : ℝ≥0`, and `ε ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ioi ((1 + ε) * (p + l))) ≤
  exp (-(p / 2) * (ε - log (1 + ε)))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ioi_one_add_mul_le_exp {p ε : ℝ} (hp : 0 < p)
    (l : ℝ≥0) (hε : 0 ≤ ε) :
    (noncentralChiSquaredMeasure p l).real (Ioi ((1 + ε) * (p + (l : ℝ)))) ≤
      Real.exp (-(p / 2) * (ε - Real.log (1 + ε))) := by
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp.le l
  exact (measureReal_mono Ioi_subset_Ici_self).trans
    (measureReal_noncentralChiSquaredMeasure_Ici_one_add_mul_le_exp hp l hε)

private lemma exp_noncentral_log_le_exp_div {p : ℝ} (hp : 0 < p) (l : ℝ≥0) {c : ℝ}
    (hc : 0 ≤ c) :
    Real.exp (-(p / 2) * (c / (p + (l : ℝ)) - Real.log (1 + c / (p + (l : ℝ))))) ≤
      Real.exp (-(p * c ^ 2 / (4 * (p + (l : ℝ)) * (p + (l : ℝ) + c)))) := by
  have hpl : 0 < p + (l : ℝ) := by positivity
  have hlow := div_two_mul_one_add_le_sub_log_one_add (div_nonneg hc hpl.le)
  refine Real.exp_le_exp.mpr ?_
  have hrhs : -(p / 2) * ((c / (p + (l : ℝ))) ^ 2 / (2 * (1 + c / (p + (l : ℝ))))) =
      -(p * c ^ 2 / (4 * (p + (l : ℝ)) * (p + (l : ℝ) + c))) := by
    field_simp [hpl.ne']; ring
  rw [← hrhs]
  exact mul_le_mul_of_nonpos_left hlow (by linarith)

/-- **Rational Cramér–Chernoff closed upper tail for noncentral chi-squared laws.** For `p > 0`,
`l : ℝ≥0`, and `c ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ici (p + l + c)) ≤
  exp (-(p * c ^ 2 / (4 * (p + l) * (p + l + c))))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp_div {p : ℝ} (hp : 0 < p)
    (l : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    (noncentralChiSquaredMeasure p l).real (Ici (p + (l : ℝ) + c)) ≤
      Real.exp (-(p * c ^ 2 / (4 * (p + (l : ℝ)) * (p + (l : ℝ) + c)))) :=
  (measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp hp l hc).trans
    (exp_noncentral_log_le_exp_div hp l hc)

/-- **Rational Cramér–Chernoff strict upper tail for noncentral chi-squared laws.** For `p > 0`,
`l : ℝ≥0`, and `c ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ioi (p + l + c)) ≤
  exp (-(p * c ^ 2 / (4 * (p + l) * (p + l + c))))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ioi_add_le_exp_div {p : ℝ} (hp : 0 < p)
    (l : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    (noncentralChiSquaredMeasure p l).real (Ioi (p + (l : ℝ) + c)) ≤
      Real.exp (-(p * c ^ 2 / (4 * (p + (l : ℝ)) * (p + (l : ℝ) + c)))) :=
  (measureReal_noncentralChiSquaredMeasure_Ioi_add_le_exp hp l hc).trans
    (exp_noncentral_log_le_exp_div hp l hc)

/-- **Bounded-ratio quadratic upper tail for noncentral chi-squared laws.** When `p > 0`,
`l : ℝ≥0`, and `0 ≤ c ≤ M * (p + l)`,
`(noncentralChiSquaredMeasure p l).real (Ici (p + l + c)) ≤
  exp (-(p * c ^ 2 / (4 * (1 + M) * (p + l) ^ 2)))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp_of_le {p M : ℝ} (hp : 0 < p)
    (l : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M * (p + (l : ℝ))) :
    (noncentralChiSquaredMeasure p l).real (Ici (p + (l : ℝ) + c)) ≤
      Real.exp (-(p * c ^ 2 / (4 * (1 + M) * (p + (l : ℝ)) ^ 2))) := by
  have hpl : 0 < p + (l : ℝ) := by positivity
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left (hc.trans hcM) hpl
  refine (measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp_div hp l hc).trans
    (Real.exp_le_exp.mpr (neg_le_neg ?_))
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  calc 4 * (p + (l : ℝ)) * (p + (l : ℝ) + c)
      ≤ 4 * (p + (l : ℝ)) * (p + (l : ℝ) + M * (p + (l : ℝ))) := by gcongr
    _ = 4 * (1 + M) * (p + (l : ℝ)) ^ 2 := by ring

/-- **Noncentral chi-squared `HasLaw` closed upper tail.** -/
theorem HasLaw.measureReal_ge_add_le_exp_of_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (l : ℝ≥0) (hc : 0 ≤ c)
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    P.real {ω | p + (l : ℝ) + c ≤ X ω} ≤
      Real.exp (-(p / 2) * (c / (p + (l : ℝ)) - Real.log (1 + c / (p + (l : ℝ))))) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ p + (l : ℝ) + c ≤ y) measurableSet_Ici]
  exact measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp hp l hc

/-- **Noncentral chi-squared `HasLaw` strict upper tail.** -/
theorem HasLaw.measureReal_gt_add_le_exp_of_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (l : ℝ≥0) (hc : 0 ≤ c)
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    P.real {ω | p + (l : ℝ) + c < X ω} ≤
      Real.exp (-(p / 2) * (c / (p + (l : ℝ)) - Real.log (1 + c / (p + (l : ℝ))))) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ p + (l : ℝ) + c < y) measurableSet_Ioi]
  exact measureReal_noncentralChiSquaredMeasure_Ioi_add_le_exp hp l hc

/-- **Noncentral chi-squared `HasLaw` closed centered upper tail.** -/
theorem HasLaw.measureReal_sub_ge_le_exp_of_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (l : ℝ≥0) (hc : 0 ≤ c)
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    P.real {ω | c ≤ X ω - (p + (l : ℝ))} ≤
      Real.exp (-(p / 2) * (c / (p + (l : ℝ)) - Real.log (1 + c / (p + (l : ℝ))))) := by
  have hset : {ω | c ≤ X ω - (p + (l : ℝ))} = {ω | p + (l : ℝ) + c ≤ X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact hX.measureReal_ge_add_le_exp_of_noncentralChiSquared hp l hc

/-- **Noncentral chi-squared `HasLaw` strict centered upper tail.** -/
theorem HasLaw.measureReal_sub_gt_le_exp_of_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (l : ℝ≥0) (hc : 0 ≤ c)
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    P.real {ω | c < X ω - (p + (l : ℝ))} ≤
      Real.exp (-(p / 2) * (c / (p + (l : ℝ)) - Real.log (1 + c / (p + (l : ℝ))))) := by
  have hset : {ω | c < X ω - (p + (l : ℝ))} = {ω | p + (l : ℝ) + c < X ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact hX.measureReal_gt_add_le_exp_of_noncentralChiSquared hp l hc

end NoncentralUpperTail

/-! ### 3. Sub-gamma MGF bridge and Birgé–Massart bounds for noncentral chi-squared laws -/

section NoncentralSubGamma

/-- **Noncentral chi-squared right-tail sub-gamma bridge.** For any `p l : ℝ≥0`, the centered
variable `x ↦ x - (p + l)` under `noncentralChiSquaredMeasure p l` satisfies `HasSubGammaMGF`
with variance factor `2 * (p + 2 * l)` and scale parameter `2`. -/
theorem hasSubGammaMGF_sub_noncentralChiSquaredMeasure (p l : ℝ≥0) :
    HasSubGammaMGF (fun x : ℝ ↦ x - ((p : ℝ) + (l : ℝ))) (2 * (p + 2 * l)) 2
      (noncentralChiSquaredMeasure p l) := by
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t _ hct ↦ ?_, fun t ht hct ↦ ?_⟩
  · have ht_lt : t < 2⁻¹ := by push_cast at hct; linarith
    rw [show (fun x : ℝ ↦ Real.exp (t * (x - ((p : ℝ) + (l : ℝ))))) =
        fun x : ℝ ↦ Real.exp (-(t * ((p : ℝ) + (l : ℝ)))) * Real.exp (t * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (integrable_exp_mul_noncentralChiSquaredMeasure l ht_lt).const_mul _
  · have ht_lt : t < 2⁻¹ := by push_cast at hct; linarith
    have h12t : 0 < 1 - 2 * t := by linarith
    have hm : mgf (fun x : ℝ ↦ x - ((p : ℝ) + (l : ℝ))) (noncentralChiSquaredMeasure p l) t =
        Real.exp (((p : ℝ) / 2) * (-Real.log (1 - 2 * t) - 2 * t) +
          2 * (l : ℝ) * t ^ 2 / (1 - 2 * t)) := by
      rw [show (fun x : ℝ ↦ x - ((p : ℝ) + (l : ℝ))) =
            fun x : ℝ ↦ id x + -((p : ℝ) + (l : ℝ)) from
          funext fun _ ↦ sub_eq_add_neg _ _,
        mgf_add_const, mgf_id_noncentralChiSquaredMeasure p.coe_nonneg l ht_lt,
        Real.rpow_def_of_pos h12t, ← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [h12t.ne']; ring
    rw [hm]
    refine Real.exp_le_exp.mpr ?_
    have hlog := Real.neg_log_one_sub_sub_le (x := 2 * t) (by positivity) (by linarith)
    calc ((p : ℝ) / 2) * (-Real.log (1 - 2 * t) - 2 * t) +
          2 * (l : ℝ) * t ^ 2 / (1 - 2 * t)
        ≤ ((p : ℝ) / 2) * ((2 * t) ^ 2 / (2 * (1 - 2 * t))) +
            2 * (l : ℝ) * t ^ 2 / (1 - 2 * t) := by
          gcongr
      _ = ((2 * (p + 2 * l) : ℝ≥0) : ℝ) * t ^ 2 / (2 * (1 - ((2 : ℝ≥0) : ℝ) * t)) := by
          push_cast; field_simp [h12t.ne']

/-- **Noncentral chi-squared left-tail sub-Gaussian bridge.** For any `p l : ℝ≥0`, the negated
centered variable `x ↦ (p + l) - x` under `noncentralChiSquaredMeasure p l` satisfies
`HasSubGammaMGF` with variance factor `2 * (p + 2 * l)` and scale parameter `0`. -/
theorem hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure (p l : ℝ≥0) :
    HasSubGammaMGF (fun x : ℝ ↦ ((p : ℝ) + (l : ℝ)) - x) (2 * (p + 2 * l)) 0
      (noncentralChiSquaredMeasure p l) := by
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩
  · have ht_lt : -t < 2⁻¹ := by linarith
    rw [show (fun x : ℝ ↦ Real.exp (t * (((p : ℝ) + (l : ℝ)) - x))) =
        fun x : ℝ ↦ Real.exp (t * ((p : ℝ) + (l : ℝ))) * Real.exp ((-t) * x) by
      funext x; rw [← Real.exp_add]; congr 1; ring]
    exact (integrable_exp_mul_noncentralChiSquaredMeasure l ht_lt).const_mul _
  · have ht_lt : -t < 2⁻¹ := by linarith
    have h12t : 0 < 1 + 2 * t := by positivity
    have hm : mgf (fun x : ℝ ↦ ((p : ℝ) + (l : ℝ)) - x) (noncentralChiSquaredMeasure p l) t =
        Real.exp (((p : ℝ) / 2) * (-Real.log (1 + 2 * t) + 2 * t) +
          2 * (l : ℝ) * t ^ 2 / (1 + 2 * t)) := by
      rw [show (fun x : ℝ ↦ ((p : ℝ) + (l : ℝ)) - x) =
            fun x : ℝ ↦ ((p : ℝ) + (l : ℝ)) + (-id) x from
          funext fun _ ↦ sub_eq_add_neg _ _,
        mgf_const_add, mgf_neg, mgf_id_noncentralChiSquaredMeasure p.coe_nonneg l ht_lt,
        show 1 - 2 * -t = 1 + 2 * t by ring, Real.rpow_def_of_pos h12t, ← mul_assoc,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [h12t.ne']; ring
    rw [hm]
    refine Real.exp_le_exp.mpr ?_
    have hlog := neg_log_one_add_add_le_half_sq (u := 2 * t) (by positivity)
    have hdiv_le : 2 * (l : ℝ) * t ^ 2 / (1 + 2 * t) ≤ 2 * (l : ℝ) * t ^ 2 :=
      div_le_self (by positivity) (by linarith)
    calc ((p : ℝ) / 2) * (-Real.log (1 + 2 * t) + 2 * t) +
          2 * (l : ℝ) * t ^ 2 / (1 + 2 * t)
        ≤ ((p : ℝ) / 2) * ((2 * t) ^ 2 / 2) + 2 * (l : ℝ) * t ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hlog (by positivity)) hdiv_le
      _ = ((2 * (p + 2 * l) : ℝ≥0) : ℝ) * t ^ 2 / (2 * (1 - ((0 : ℝ≥0) : ℝ) * t)) := by
          push_cast; ring

/-- **Noncentral chi-squared two-sided sub-gamma bridge.** For any `p l : ℝ≥0`, under
`noncentralChiSquaredMeasure p l`, the centered variable `x ↦ x - (p + l)` satisfies
`HasTwoSidedSubGammaMGF` with variance factor `2 * (p + 2 * l)` and scale parameter `2`. -/
theorem hasTwoSidedSubGammaMGF_sub_noncentralChiSquaredMeasure (p l : ℝ≥0) :
    HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - ((p : ℝ) + (l : ℝ))) (2 * (p + 2 * l)) 2
      (noncentralChiSquaredMeasure p l) := by
  rw [hasTwoSidedSubGammaMGF_iff]
  exact ⟨hasSubGammaMGF_sub_noncentralChiSquaredMeasure p l,
    ((hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure p l).mono (c' := 2) le_rfl
      (by positivity)).congr (.of_forall fun _ ↦ by simp [Pi.neg_apply, neg_sub])⟩

/-- **Noncentral chi-squared `HasLaw` two-sided sub-gamma bridge.** -/
theorem HasLaw.hasTwoSidedSubGammaMGF_sub_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p l : ℝ≥0}
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω - ((p : ℝ) + (l : ℝ))) (2 * (p + 2 * l)) 2 P := by
  rw [← Function.comp_def (fun x : ℝ ↦ x - ((p : ℝ) + (l : ℝ))) X]
  refine HasTwoSidedSubGammaMGF.of_map hX.aemeasurable ?_
  rw [hX.map_eq]
  exact hasTwoSidedSubGammaMGF_sub_noncentralChiSquaredMeasure p l

/-- **Birgé–Massart strict upper quantile tail for noncentral chi-squared laws.** For every
`p ≥ 0`, `l : ℝ≥0`, and `s ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ioi (p + l + 2 * √((p + 2 * l) * s) + 2 * s)) ≤
  exp (-s)`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ioi_birge_le_exp {p s : ℝ} (hp : 0 ≤ p)
    (l : ℝ≥0) (hs : 0 ≤ s) :
    (noncentralChiSquaredMeasure p l).real
        (Ioi (p + (l : ℝ) + 2 * √((p + 2 * (l : ℝ)) * s) + 2 * s)) ≤
      Real.exp (-s) := by
  let p₀ : ℝ≥0 := ⟨p, hp⟩
  have hq := (hasSubGammaMGF_sub_noncentralChiSquaredMeasure p₀ l).measureReal_gt_quantile_le hs
  have hset : Ioi (p + (l : ℝ) + 2 * √((p + 2 * (l : ℝ)) * s) + 2 * s) =
      {x : ℝ | √(2 * ((2 * (p₀ + 2 * l) : ℝ≥0) : ℝ) * s) + ((2 : ℝ≥0) : ℝ) * s <
        x - ((p₀ : ℝ) + (l : ℝ))} := by
    ext x
    simp only [mem_Ioi, Set.mem_ofPred_eq, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add]
    have hsqrt : √(2 * (2 * (p + 2 * (l : ℝ))) * s) = 2 * √((p + 2 * (l : ℝ)) * s) := by
      rw [show 2 * (2 * (p + 2 * (l : ℝ))) * s = 2 ^ 2 * ((p + 2 * (l : ℝ)) * s) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    change p + (l : ℝ) + 2 * √((p + 2 * (l : ℝ)) * s) + 2 * s < x ↔
      √(2 * (2 * (p + 2 * (l : ℝ))) * s) + 2 * s < x - (p + (l : ℝ))
    rw [hsqrt]
    constructor <;> intro h <;> linarith
  rwa [hset]

/-- **Birgé–Massart closed upper quantile tail for noncentral chi-squared laws.** For every
`p ≥ 0`, `l : ℝ≥0`, and `s ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ici (p + l + 2 * √((p + 2 * l) * s) + 2 * s)) ≤
  exp (-s)`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ici_birge_le_exp {p s : ℝ} (hp : 0 ≤ p)
    (l : ℝ≥0) (hs : 0 ≤ s) :
    (noncentralChiSquaredMeasure p l).real
        (Ici (p + (l : ℝ) + 2 * √((p + 2 * (l : ℝ)) * s) + 2 * s)) ≤
      Real.exp (-s) := by
  let p₀ : ℝ≥0 := ⟨p, hp⟩
  have hvc : 0 < 2 * (p₀ + 2 * l) ∨ (0 : ℝ≥0) < 2 := Or.inr two_pos
  have hq := (hasSubGammaMGF_sub_noncentralChiSquaredMeasure p₀ l).measureReal_ge_quantile_le hvc hs
  have hset : Ici (p + (l : ℝ) + 2 * √((p + 2 * (l : ℝ)) * s) + 2 * s) =
      {x : ℝ | √(2 * ((2 * (p₀ + 2 * l) : ℝ≥0) : ℝ) * s) + ((2 : ℝ≥0) : ℝ) * s ≤
        x - ((p₀ : ℝ) + (l : ℝ))} := by
    ext x
    simp only [mem_Ici, Set.mem_ofPred_eq, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add]
    have hsqrt : √(2 * (2 * (p + 2 * (l : ℝ))) * s) = 2 * √((p + 2 * (l : ℝ)) * s) := by
      rw [show 2 * (2 * (p + 2 * (l : ℝ))) * s = 2 ^ 2 * ((p + 2 * (l : ℝ)) * s) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    change p + (l : ℝ) + 2 * √((p + 2 * (l : ℝ)) * s) + 2 * s ≤ x ↔
      √(2 * (2 * (p + 2 * (l : ℝ))) * s) + 2 * s ≤ x - (p + (l : ℝ))
    rw [hsqrt]
    constructor <;> intro h <;> linarith
  rwa [hset]

/-- **Sub-gamma rational upper tail centered at `p + l`.** For every `p ≥ 0`, `l : ℝ≥0`, and
`c ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Ici (p + l + c)) ≤
  exp (-(c ^ 2 / (4 * (p + 2 * l + c))))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Ici_add_le_exp_subGamma {p : ℝ} (hp : 0 ≤ p)
    (l : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    (noncentralChiSquaredMeasure p l).real (Ici (p + (l : ℝ) + c)) ≤
      Real.exp (-(c ^ 2 / (4 * (p + 2 * (l : ℝ) + c)))) := by
  let p₀ : ℝ≥0 := ⟨p, hp⟩
  have hq := (hasSubGammaMGF_sub_noncentralChiSquaredMeasure p₀ l).measureReal_ge_le hc
  have hset : Ici (p + (l : ℝ) + c) = {x : ℝ | c ≤ x - ((p₀ : ℝ) + (l : ℝ))} := by
    ext x
    simp only [mem_Ici, Set.mem_ofPred_eq]
    change p + (l : ℝ) + c ≤ x ↔ c ≤ x - (p + (l : ℝ))
    constructor <;> intro h <;> linarith
  have hexp : -c ^ 2 / (2 * (((2 * (p₀ + 2 * l) : ℝ≥0) : ℝ) + ((2 : ℝ≥0) : ℝ) * c)) =
      -(c ^ 2 / (4 * (p + 2 * (l : ℝ) + c))) := by
    push_cast; change -c ^ 2 / (2 * (2 * (p + 2 * (l : ℝ)) + 2 * c)) = _; ring
  rw [hset]; rwa [hexp] at hq

/-- **Sub-Gaussian lower tail centered at the mean `p + l`.** For every `p ≥ 0`, `l : ℝ≥0`, and
`c ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Iic (p + l - c)) ≤
  exp (-(c ^ 2 / (4 * (p + 2 * l))))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Iic_add_sub_le_exp {p : ℝ} (hp : 0 ≤ p)
    (l : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    (noncentralChiSquaredMeasure p l).real (Iic (p + (l : ℝ) - c)) ≤
      Real.exp (-(c ^ 2 / (4 * (p + 2 * (l : ℝ))))) := by
  let p₀ : ℝ≥0 := ⟨p, hp⟩
  have hq := (hasSubGammaMGF_const_sub_noncentralChiSquaredMeasure p₀ l).measureReal_ge_le hc
  have hset : Iic (p + (l : ℝ) - c) = {x : ℝ | c ≤ ((p₀ : ℝ) + (l : ℝ)) - x} := by
    ext x
    simp only [mem_Iic, Set.mem_ofPred_eq]
    change x ≤ p + (l : ℝ) - c ↔ c ≤ (p + (l : ℝ)) - x
    constructor <;> intro h <;> linarith
  have hexp : -c ^ 2 / (2 * (((2 * (p₀ + 2 * l) : ℝ≥0) : ℝ) + ((0 : ℝ≥0) : ℝ) * c)) =
      -(c ^ 2 / (4 * (p + 2 * (l : ℝ)))) := by
    push_cast; change -c ^ 2 / (2 * (2 * (p + 2 * (l : ℝ)) + 0 * c)) = _; ring
  rw [hset]; rwa [hexp] at hq

/-- **Noncentral chi-squared `HasLaw` Birgé–Massart upper tail.** -/
theorem HasLaw.measureReal_gt_birge_le_exp_of_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p s : ℝ} (hp : 0 ≤ p) (l : ℝ≥0) (hs : 0 ≤ s)
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    P.real {ω | p + (l : ℝ) + 2 * √((p + 2 * (l : ℝ)) * s) + 2 * s < X ω} ≤ Real.exp (-s) := by
  rw [hX.measureReal_eq
    (p := fun y : ℝ ↦ p + (l : ℝ) + 2 * √((p + 2 * (l : ℝ)) * s) + 2 * s < y) measurableSet_Ioi]
  exact measureReal_noncentralChiSquaredMeasure_Ioi_birge_le_exp hp l hs

end NoncentralSubGamma

/-! ### 4. Noncentral chi-squared multiplicative and degree-anchored lower tails -/

section NoncentralLowerTail

/-- **Sharp Chernoff lower tail for noncentral chi-squared laws below `ω * l`.** For every `p ≥ 0`,
`l : ℝ≥0`, and `ω ∈ [0, 1]`,
`(noncentralChiSquaredMeasure p l).real (Iic (ω * l)) ≤ exp (-(l * (1 - √ω) ^ 2 / 2))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp_sqrt {p ω : ℝ} (hp : 0 ≤ p)
    (l : ℝ≥0) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1) :
    (noncentralChiSquaredMeasure p l).real (Iic (ω * (l : ℝ))) ≤
      Real.exp (-((l : ℝ) * (1 - √ω) ^ 2 / 2)) := by
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp l
  rcases hω₀.eq_or_lt with rfl | hω_pos
  · rw [zero_mul, Real.sqrt_zero, sub_zero, one_pow, mul_one, ← cdf_eq_real,
      cdf_noncentralChiSquaredMeasure_zero hp l]
    split_ifs
    · rw [neg_div]
    · exact (Real.exp_pos _).le
  rcases hω₁.eq_or_lt with rfl | hω_lt
  · rw [Real.sqrt_one, sub_self, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
    exact measureReal_le_one
  let s : ℝ := √ω
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hω_pos
  have hs_lt : s < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hω_lt)
  let t : ℝ := (1 - s⁻¹) / 2
  have hs_inv : 1 < s⁻¹ := one_lt_inv₀ hs_pos |>.mpr hs_lt
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hs_inv) two_pos
  have ht_lt : t < 2⁻¹ := ht_neg.trans (by norm_num)
  have hint := integrable_exp_mul_noncentralChiSquaredMeasure (k := p) l ht_lt
  have hch := measure_le_le_exp_mul_mgf (X := id) (μ := noncentralChiSquaredMeasure p l)
    (ω * (l : ℝ)) ht_neg.le hint
  rw [mgf_id_noncentralChiSquaredMeasure hp l ht_lt] at hch
  have h12t : 1 - 2 * t = s⁻¹ := by dsimp only [t]; ring
  have hpow_le : (1 - 2 * t) ^ (-(p / 2)) ≤ 1 := by
    rw [h12t]
    exact Real.rpow_le_one_of_one_le_of_nonpos hs_inv.le (by linarith)
  have hexp_le : Real.exp (-t * (ω * (l : ℝ))) *
      ((1 - 2 * t) ^ (-(p / 2)) * Real.exp ((l : ℝ) * t / (1 - 2 * t))) ≤
      Real.exp (-t * (ω * (l : ℝ))) * (1 * Real.exp ((l : ℝ) * t / (1 - 2 * t))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (Real.exp_pos _).le
  have hω_sq : ω = s ^ 2 := (Real.sq_sqrt hω₀).symm
  have hexp_eq : Real.exp (-t * (ω * (l : ℝ))) * (1 * Real.exp ((l : ℝ) * t / (1 - 2 * t))) =
      Real.exp (-((l : ℝ) * (1 - √ω) ^ 2 / 2)) := by
    rw [one_mul, ← Real.exp_add]
    congr 1
    rw [h12t, hω_sq, Real.sqrt_sq hs_pos.le]
    dsimp only [t]
    field_simp [hs_pos.ne']
    ring
  exact (hch.trans hexp_le).trans_eq hexp_eq

/-- **Sharp Chernoff strict lower tail for noncentral chi-squared laws below `ω * l`.** -/
theorem measureReal_noncentralChiSquaredMeasure_Iio_mul_le_exp_sqrt {p ω : ℝ} (hp : 0 ≤ p)
    (l : ℝ≥0) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1) :
    (noncentralChiSquaredMeasure p l).real (Iio (ω * (l : ℝ))) ≤
      Real.exp (-((l : ℝ) * (1 - √ω) ^ 2 / 2)) := by
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp l
  exact (measureReal_mono Iio_subset_Iic_self).trans
    (measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp_sqrt hp l hω₀ hω₁)

private lemma one_sub_sq_div_eight_le_one_sub_sqrt_sq_div_two {ω : ℝ} (hω₀ : 0 ≤ ω)
    (hω₁ : ω ≤ 1) :
    (1 - ω) ^ 2 / 8 ≤ (1 - √ω) ^ 2 / 2 := by
  have hsqrt_le : √ω ≤ 1 := Real.sqrt_le_one.mpr hω₁
  have hprod : 1 - ω = (1 - √ω) * (1 + √ω) := by
    nlinarith [Real.sq_sqrt hω₀]
  have hbound : 1 - ω ≤ 2 * (1 - √ω) := by
    rw [hprod, mul_comm 2 (1 - √ω)]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg ω]) (sub_nonneg.mpr hsqrt_le)
  have hsq : (1 - ω) ^ 2 ≤ (2 * (1 - √ω)) ^ 2 :=
    sq_le_sq' (by linarith [sub_nonneg.mpr hω₁, sub_nonneg.mpr hsqrt_le]) hbound
  linarith

/-- **Quadratic `(1 - ω) ^ 2 / 8` closed lower tail for noncentral chi-squared laws.** For every
`p ≥ 0`, `l : ℝ≥0`, and `ω ∈ [0, 1]`,
`(noncentralChiSquaredMeasure p l).real (Iic (ω * l)) ≤ exp (-(l * (1 - ω) ^ 2 / 8))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp {p ω : ℝ} (hp : 0 ≤ p)
    (l : ℝ≥0) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1) :
    (noncentralChiSquaredMeasure p l).real (Iic (ω * (l : ℝ))) ≤
      Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) := by
  refine (measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp_sqrt hp l hω₀ hω₁).trans
    (Real.exp_le_exp.mpr ?_)
  have hcmp := one_sub_sq_div_eight_le_one_sub_sqrt_sq_div_two hω₀ hω₁
  nlinarith [l.coe_nonneg]

/-- **Quadratic `(1 - ω) ^ 2 / 8` strict lower tail for noncentral chi-squared laws.** -/
theorem measureReal_noncentralChiSquaredMeasure_Iio_mul_le_exp {p ω : ℝ} (hp : 0 ≤ p)
    (l : ℝ≥0) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1) :
    (noncentralChiSquaredMeasure p l).real (Iio (ω * (l : ℝ))) ≤
      Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) := by
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp l
  exact (measureReal_mono Iio_subset_Iic_self).trans
    (measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp hp l hω₀ hω₁)

/-- **Inverse-noncentrality lower tail for noncentral chi-squared laws (closed).** For every
`ω < 1`, there exists `c₁ > 0` depending only on `ω` such that for all `p ≥ 0` and all
`l : ℝ≥0` with `0 < l`,
`(noncentralChiSquaredMeasure p l).real (Iic (ω * l)) ≤
  c₁ * l⁻¹ * exp (-(l * (1 - ω) ^ 2 / 8))`. -/
theorem exists_pos_measureReal_noncentralChiSquaredMeasure_Iic_mul_le {ω : ℝ} (hω : ω < 1) :
    ∃ c₁ > 0, ∀ {p : ℝ}, 0 ≤ p → ∀ {l : ℝ≥0}, 0 < (l : ℝ) →
      (noncentralChiSquaredMeasure p l).real (Iic (ω * (l : ℝ))) ≤
        c₁ * (l : ℝ)⁻¹ * Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) := by
  rcases lt_or_ge ω 0 with hω_neg | hω_nn
  · refine ⟨1, one_pos, fun {p} hp {l} hl ↦ ?_⟩
    let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
      isProbabilityMeasure_noncentralChiSquaredMeasure hp l
    rw [← cdf_eq_real, cdf_noncentralChiSquaredMeasure_of_neg l (mul_neg_of_neg_of_pos hω_neg hl)]
    positivity
  · let δ : ℝ := (1 - √ω) ^ 2 / 2 - (1 - ω) ^ 2 / 8
    have hsqrt_lt : √ω < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hω)
    have hprod : 1 - ω = (1 - √ω) * (1 + √ω) := by nlinarith [Real.sq_sqrt hω_nn]
    have hlt_mul : 1 - ω < 2 * (1 - √ω) := by
      rw [hprod, mul_comm 2 (1 - √ω)]
      exact mul_lt_mul_of_pos_left (by linarith [Real.sqrt_nonneg ω]) (sub_pos.mpr hsqrt_lt)
    have hsq_lt : (1 - ω) ^ 2 < (2 * (1 - √ω)) ^ 2 := by
      nlinarith [sub_pos.mpr hω, sub_pos.mpr hsqrt_lt]
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    refine ⟨δ⁻¹, inv_pos.mpr hδ_pos, fun {p} hp {l} hl ↦ ?_⟩
    have hsharp := measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp_sqrt hp l hω_nn hω.le
    have hsplit : -((l : ℝ) * (1 - √ω) ^ 2 / 2) =
        -((l : ℝ) * δ) + -((l : ℝ) * (1 - ω) ^ 2 / 8) := by
      dsimp only [δ]; ring
    have hexp_inv : Real.exp (-((l : ℝ) * δ)) ≤ δ⁻¹ * (l : ℝ)⁻¹ := by
      have hx : 0 < δ * (l : ℝ) := mul_pos hδ_pos hl
      have hle : δ * (l : ℝ) ≤ Real.exp ((l : ℝ) * δ) := by
        linarith [Real.add_one_le_exp ((l : ℝ) * δ)]
      rw [Real.exp_neg, ← mul_inv]
      exact inv_anti₀ hx hle
    calc (noncentralChiSquaredMeasure p l).real (Iic (ω * (l : ℝ)))
        ≤ Real.exp (-((l : ℝ) * (1 - √ω) ^ 2 / 2)) := hsharp
      _ = Real.exp (-((l : ℝ) * δ)) * Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) := by
          rw [hsplit, Real.exp_add]
      _ ≤ (δ⁻¹ * (l : ℝ)⁻¹) * Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_right hexp_inv (Real.exp_pos _).le

/-- **Inverse-noncentrality lower tail for noncentral chi-squared laws (strict).** -/
theorem exists_pos_measureReal_noncentralChiSquaredMeasure_Iio_mul_le {ω : ℝ} (hω : ω < 1) :
    ∃ c₁ > 0, ∀ {p : ℝ}, 0 ≤ p → ∀ {l : ℝ≥0}, 0 < (l : ℝ) →
      (noncentralChiSquaredMeasure p l).real (Iio (ω * (l : ℝ))) ≤
        c₁ * (l : ℝ)⁻¹ * Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) := by
  obtain ⟨c₁, hc₁, hbound⟩ := exists_pos_measureReal_noncentralChiSquaredMeasure_Iic_mul_le hω
  refine ⟨c₁, hc₁, fun {p} hp {l} hl ↦ ?_⟩
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp l
  exact (measureReal_mono Iio_subset_Iic_self).trans (hbound hp hl)

/-- **Noncentral chi-squared quadratic lower tail below the degree `p` (closed).** For `p > 0`,
`l : ℝ≥0`, and `c ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Iic (p - c)) ≤ exp (-(c ^ 2 / (4 * p)))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Iic_sub_le_exp {p : ℝ} (hp : 0 < p) (l : ℝ≥0)
    {c : ℝ} (hc : 0 ≤ c) :
    (noncentralChiSquaredMeasure p l).real (Iic (p - c)) ≤ Real.exp (-(c ^ 2 / (4 * p))) := by
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp.le l
  let _ : IsProbabilityMeasure (chiSquaredMeasure p) := isProbabilityMeasure_chiSquaredMeasure hp.le
  calc (noncentralChiSquaredMeasure p l).real (Iic (p - c))
      = cdf (noncentralChiSquaredMeasure p l) (p - c) := (cdf_eq_real _ _).symm
    _ ≤ cdf (noncentralChiSquaredMeasure p 0) (p - c) :=
        cdf_noncentralChiSquaredMeasure_le hp.le le_rfl bot_le (p - c)
    _ = (chiSquaredMeasure p).real (Iic (p - c)) := by
        rw [noncentralChiSquaredMeasure_zero_noncentrality, cdf_eq_real]
    _ ≤ Real.exp (-(c ^ 2 / (4 * p))) := measureReal_chiSquaredMeasure_Iic_sub_le_exp hp hc

/-- **Noncentral chi-squared quadratic lower tail below the degree `p` (strict).** For `p > 0`,
`l : ℝ≥0`, and `c ≥ 0`,
`(noncentralChiSquaredMeasure p l).real (Iio (p - c)) ≤ exp (-(c ^ 2 / (4 * p)))`. -/
theorem measureReal_noncentralChiSquaredMeasure_Iio_sub_le_exp {p : ℝ} (hp : 0 < p) (l : ℝ≥0)
    {c : ℝ} (hc : 0 ≤ c) :
    (noncentralChiSquaredMeasure p l).real (Iio (p - c)) ≤ Real.exp (-(c ^ 2 / (4 * p))) := by
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure p l) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hp.le l
  exact (measureReal_mono Iio_subset_Iic_self).trans
    (measureReal_noncentralChiSquaredMeasure_Iic_sub_le_exp hp l hc)

/-- **Noncentral chi-squared `HasLaw` quadratic lower tail below `ω * l`.** -/
theorem HasLaw.measureReal_le_mul_le_exp_of_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p ω : ℝ} (hp : 0 ≤ p) (l : ℝ≥0) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1)
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    P.real {ω' | X ω' ≤ ω * (l : ℝ)} ≤ Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ ω * (l : ℝ)) measurableSet_Iic]
  exact measureReal_noncentralChiSquaredMeasure_Iic_mul_le_exp hp l hω₀ hω₁

/-- **Noncentral chi-squared `HasLaw` closed lower tail below the degree `p`.** -/
theorem HasLaw.measureReal_le_sub_le_exp_of_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (l : ℝ≥0) (hc : 0 ≤ c)
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    P.real {ω | X ω ≤ p - c} ≤ Real.exp (-(c ^ 2 / (4 * p))) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ p - c) measurableSet_Iic]
  exact measureReal_noncentralChiSquaredMeasure_Iic_sub_le_exp hp l hc

/-- **Noncentral chi-squared `HasLaw` strict lower tail below the degree `p`.** -/
theorem HasLaw.measureReal_lt_sub_le_exp_of_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (l : ℝ≥0) (hc : 0 ≤ c)
    (hX : HasLaw X (noncentralChiSquaredMeasure p l) P) :
    P.real {ω | X ω < p - c} ≤ Real.exp (-(c ^ 2 / (4 * p))) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y < p - c) measurableSet_Iio]
  exact measureReal_noncentralChiSquaredMeasure_Iio_sub_le_exp hp l hc

end NoncentralLowerTail

/-! ### 5. Exact `chiSquaredMeasure 2` survival, counterexamples, and Gaussian witness -/

section Witnesses

/-- **Exact survival probability for `chiSquaredMeasure 2`.** Because
`chiSquaredMeasure 2 = expMeasure (1 / 2)`, for every `x ≥ 0` we have
`(chiSquaredMeasure 2).real (Ioi x) = exp (-x / 2)`. -/
theorem measureReal_chiSquaredMeasure_two_Ioi {x : ℝ} (hx : 0 ≤ x) :
    (chiSquaredMeasure 2).real (Ioi x) = Real.exp (-x / 2) := by
  have hprob : IsProbabilityMeasure (expMeasure (1 / 2)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  rw [chiSquaredMeasure_two, Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_expMeasure_eq (by norm_num) x, ite_eq_left hx]
  ring_nf

/-- **Exact closed survival probability for `chiSquaredMeasure 2`.** For every `x ≥ 0`,
`(chiSquaredMeasure 2).real (Ici x) = exp (-x / 2)`. -/
theorem measureReal_chiSquaredMeasure_two_Ici {x : ℝ} (hx : 0 ≤ x) :
    (chiSquaredMeasure 2).real (Ici x) = Real.exp (-x / 2) := by
  let _ : NullSingletonClass (chiSquaredMeasure 2) := nullSingletonClass_chiSquaredMeasure two_pos
  rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := chiSquaredMeasure 2))]
  exact measureReal_chiSquaredMeasure_two_Ioi hx

/-- **Counterexample to global two-sided sub-Gaussianity of `chiSquaredMeasure 2` (strict).** At
`k = 2` and `c = 7`, `(chiSquaredMeasure 2).real {x | 7 < |x - 2|} > 2 * exp (-(7 ^ 2 / (4 * 2)))`.
-/
theorem two_mul_exp_lt_measureReal_chiSquaredMeasure_two_abs_gt :
    2 * Real.exp (-(7 ^ 2 / (4 * 2))) < (chiSquaredMeasure 2).real {x : ℝ | 7 < |x - 2|} := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hsub : Ioi (9 : ℝ) ⊆ {x : ℝ | 7 < |x - 2|} := fun x (hx : 9 < x) ↦ by
    simp only [Set.mem_ofPred_eq]
    exact lt_of_lt_of_le (by linarith) (le_abs_self (x - 2))
  have hlt : 2 * Real.exp (-(7 ^ 2 / (4 * 2))) < Real.exp (-(9 : ℝ) / 2) := by
    have hexp_13_8 : (2 : ℝ) < Real.exp (13 / 8) := by
      have h := Real.add_one_le_exp (13 / 8 : ℝ)
      linarith
    calc 2 * Real.exp (-(7 ^ 2 / (4 * 2)))
        < Real.exp (13 / 8) * Real.exp (-(7 ^ 2 / (4 * 2))) :=
          mul_lt_mul_of_pos_right hexp_13_8 (Real.exp_pos _)
      _ = Real.exp (-(9 : ℝ) / 2) := by
          rw [← Real.exp_add]; congr 1; norm_num
  exact hlt.trans_le
    ((measureReal_chiSquaredMeasure_two_Ioi (by norm_num : (0 : ℝ) ≤ 9)).symm.trans_le
      (measureReal_mono hsub))

/-- **Counterexample to global two-sided sub-Gaussianity of `chiSquaredMeasure 2` (weak).** At
`k = 2` and `c = 7`, `(chiSquaredMeasure 2).real {x | 7 ≤ |x - 2|} > 2 * exp (-(7 ^ 2 / (4 * 2)))`.
-/
theorem two_mul_exp_lt_measureReal_chiSquaredMeasure_two_abs_ge :
    2 * Real.exp (-(7 ^ 2 / (4 * 2))) < (chiSquaredMeasure 2).real {x : ℝ | 7 ≤ |x - 2|} := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  have hsub : {x : ℝ | 7 < |x - 2|} ⊆ {x : ℝ | 7 ≤ |x - 2|} := fun _ (hx : 7 < |_|) ↦ hx.le
  exact two_mul_exp_lt_measureReal_chiSquaredMeasure_two_abs_gt.trans_le (measureReal_mono hsub)

/-- **Failure of global two-sided quadratic tail bounds for `chiSquaredMeasure 2`.** There is no
valid universal inequality `(chiSquaredMeasure 2).real {x | c < |x - 2|} ≤ 2 * exp (-(c ^ 2 / 8))`
across all `c ≥ 0`. -/
theorem not_forall_two_mul_exp_le_chiSquaredMeasure_two :
    ¬ ∀ c : ℝ, 0 ≤ c →
      (chiSquaredMeasure 2).real {x : ℝ | c < |x - 2|} ≤ 2 * Real.exp (-(c ^ 2 / (4 * 2))) := by
  intro h
  exact not_lt_of_ge (h 7 (by norm_num)) two_mul_exp_lt_measureReal_chiSquaredMeasure_two_abs_gt

/-- **Non-uniformity in `ω < 1` of the inverse-noncentrality lower tail.** No single positive
constant `c₁ > 0` satisfies `(noncentralChiSquaredMeasure 1 l).real (Iic (ω * l)) ≤
c₁ * l⁻¹ * exp (-(l * (1 - ω) ^ 2 / 8))` uniformly over all `ω < 1` and all `l > 0`. -/
theorem not_exists_uniform_const_noncentralChiSquared_lower_tail :
    ¬ ∃ c₁ > 0, ∀ ω < (1 : ℝ), ∀ l : ℝ≥0, 0 < (l : ℝ) →
      (noncentralChiSquaredMeasure 1 l).real (Iic (ω * (l : ℝ))) ≤
        c₁ * (l : ℝ)⁻¹ * Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) := by
  rintro ⟨c₁, hc₁_pos, hbound⟩
  let c₀ : ℝ := (gaussianReal 0 1).real (Icc (-2) (-1))
  have hmem : (-3 / 2 : ℝ) ∈ (gaussianReal 0 1).support := by
    rw [support_gaussianReal 0 1]
    simp
  have hc₀_pos : 0 < c₀ := by
    have hopen : 0 < (gaussianReal 0 1) (Ioo (-2 : ℝ) (-1)) :=
      (Measure.mem_support_iff_forall (-3 / 2 : ℝ)).mp hmem (Ioo (-2) (-1))
        (isOpen_Ioo.mem_nhds (by norm_num))
    have hsub : Ioo (-2 : ℝ) (-1) ⊆ Icc (-2 : ℝ) (-1) := Ioo_subset_Icc_self
    have hlt_top : (gaussianReal 0 1) (Icc (-2 : ℝ) (-1)) ≠ ⊤ := measure_ne_top _ _
    have hmeas_pos : 0 < (gaussianReal 0 1) (Icc (-2 : ℝ) (-1)) :=
      hopen.trans_le (measure_mono hsub)
    exact ENNReal.toReal_pos hmeas_pos.ne' hlt_top
  let L : ℝ := max 4 ((c₁ + 1) / c₀)
  have hL_ge4 : 4 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  let l : ℝ≥0 := ⟨L, hL_pos.le⟩
  have hl_pos : 0 < (l : ℝ) := hL_pos
  have hsqrt_ge2 : 2 ≤ √L := by
    rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
  have hsqrt_pos : 0 < √L := by linarith
  let ω : ℝ := (1 - 1 / √L) ^ 2
  have hratio_le : 1 / √L ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hsqrt_ge2
  have hratio_pos : 0 < 1 / √L := one_div_pos.mpr hsqrt_pos
  have h1_sub_pos : 0 < 1 - 1 / √L := by linarith
  have h1_sub_lt : 1 - 1 / √L < 1 := by linarith
  have hω_lt : ω < 1 := by
    dsimp only [ω]
    nlinarith
  have hmap : ((gaussianReal 0 1).map (fun z : ℝ ↦ (z + √L) ^ 2)) =
      noncentralChiSquaredMeasure 1 l := by
    have hcomp : (fun z : ℝ ↦ (z + √L) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (· + √L) := rfl
    have hnorm : ‖√L‖₊ ^ 2 = l := by
      apply NNReal.eq
      simp only [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hsqrt_pos.le,
        Real.sq_sqrt hL_pos.le]
      rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_add_const,
      zero_add, gaussianReal_map_sq_noncentral, hnorm]
  have hpre : Icc (-2 : ℝ) (-1) ⊆ (fun z : ℝ ↦ (z + √L) ^ 2) ⁻¹' Iic (ω * (l : ℝ)) := by
    intro z hz
    simp only [mem_preimage, mem_Iic]
    have hznn : 0 ≤ z + √L := by linarith [hz.1, hsqrt_ge2]
    have hz_le : z + √L ≤ (1 - 1 / √L) * √L := by
      have hmul : (1 - 1 / √L) * √L = √L - 1 := by field_simp [hsqrt_pos.ne']
      rw [hmul]; linarith [hz.2]
    calc (z + √L) ^ 2 ≤ ((1 - 1 / √L) * √L) ^ 2 := by nlinarith
      _ = ω * (l : ℝ) := by
          dsimp only [ω, l]; rw [mul_pow, Real.sq_sqrt hL_pos.le]; rfl
  have h_lower : c₀ ≤ (noncentralChiSquaredMeasure 1 l).real (Iic (ω * (l : ℝ))) := by
    rw [← hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    exact measureReal_mono hpre
  have h_upper := hbound ω hω_lt l hl_pos
  have hexp_le1 : Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hrhs_lt : c₁ * (l : ℝ)⁻¹ * Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8)) < c₀ := by
    have hL_ge : (c₁ + 1) / c₀ ≤ L := le_max_right _ _
    have hL_inv : (l : ℝ)⁻¹ ≤ c₀ / (c₁ + 1) := by
      change L⁻¹ ≤ c₀ / (c₁ + 1)
      rw [inv_eq_one_div, div_le_div_iff₀ hL_pos (by positivity)]
      have hmul : (c₁ + 1) / c₀ * c₀ = c₁ + 1 := div_mul_cancel₀ _ hc₀_pos.ne'
      nlinarith
    calc c₁ * (l : ℝ)⁻¹ * Real.exp (-((l : ℝ) * (1 - ω) ^ 2 / 8))
        ≤ c₁ * (l : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = c₁ * (l : ℝ)⁻¹ := mul_one _
      _ ≤ c₁ * (c₀ / (c₁ + 1)) := mul_le_mul_of_nonneg_left hL_inv hc₁_pos.le
      _ < (c₁ + 1) * (c₀ / (c₁ + 1)) := by
          have hpos_frac : 0 < c₀ / (c₁ + 1) := div_pos hc₀_pos (by positivity)
          linarith [mul_lt_mul_of_pos_right (lt_add_one c₁) hpos_frac]
      _ = c₀ := mul_div_cancel₀ _ (by positivity)
  linarith [h_lower.trans h_upper]

/-- **Positive multivariate Gaussian norm-squared witness.** On `EuclideanSpace ℝ (Fin 4)`
with mean `m = EuclideanSpace.single 0 (2 : ℝ)` (`‖m‖ ^ 2 = 4`), the squared norm `ω ↦ ‖ω‖ ^ 2`
under `multivariateGaussian m 1` has law `noncentralChiSquaredMeasure 4 4` and satisfies the
upper-tail, multiplicative lower-tail, and degree-anchored lower-tail inequalities simultaneously
alongside `HasTwoSidedSubGammaMGF` around `p + l = 8`. -/
theorem exists_nontrivial_multivariateGaussian_norm_sq_noncentralChiSquared_tails :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : MeasurableSpace E)
      (_ : Nontrivial E) (P : Measure E) (X : E → ℝ),
      IsProbabilityMeasure P ∧ HasLaw X (noncentralChiSquaredMeasure 4 4) P ∧
        HasTwoSidedSubGammaMGF (fun ω ↦ X ω - 8) 24 2 P ∧
        P.real {ω | 12 ≤ X ω} ≤ Real.exp (-2 * (1 / 2 - Real.log (3 / 2))) ∧
        P.real {ω | X ω ≤ 1} ≤ Real.exp (-(9 : ℝ) / 32) ∧
        P.real {ω | X ω ≤ 2} ≤ Real.exp (-(1 / 4 : ℝ)) := by
  let m : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (2 : ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 4)) := multivariateGaussian m 1
  have _ : IsProbabilityMeasure P := inferInstance
  let X : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hm_sq : (‖m‖₊ ^ 2 : ℝ≥0) = 4 := by
    apply NNReal.eq
    simp only [m, NNReal.coe_pow, coe_nnNorm, PiLp.norm_single]
    norm_num
  have hX : HasLaw X (noncentralChiSquaredMeasure 4 4) P := by
    have h := HasLaw.norm_sq_multivariateGaussian (P := P) (X := id) (m := m)
      (HasLaw.mk measurable_id.aemeasurable (Measure.map_id))
    simpa [hm_sq, Fintype.card_fin] using h
  have hX' : HasLaw X (noncentralChiSquaredMeasure ((4 : ℝ≥0) : ℝ) (4 : ℝ≥0)) P := by
    simpa using hX
  have hsg : HasTwoSidedSubGammaMGF (fun ω ↦ X ω - 8) 24 2 P := by
    have hsg0 := hX'.hasTwoSidedSubGammaMGF_sub_noncentralChiSquared
    rw [show (2 : ℝ≥0) * (4 + 2 * 4) = 24 by norm_num] at hsg0
    exact hsg0.congr (.of_forall fun _ ↦ by push_cast; ring)
  have hup := hX.measureReal_ge_add_le_exp_of_noncentralChiSquared (p := 4) (l := 4)
    (c := 4) (by norm_num) (by norm_num)
  have hup' : P.real {ω | 12 ≤ X ω} ≤ Real.exp (-2 * (1 / 2 - Real.log (3 / 2))) := by
    rw [show (12 : ℝ) = 4 + ((4 : ℝ≥0) : ℝ) + 4 by norm_num]
    exact hup.trans_eq (by congr 1; norm_num)
  have hmul := hX.measureReal_le_mul_le_exp_of_noncentralChiSquared (p := 4) (l := 4)
    (ω := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hmul' : P.real {ω | X ω ≤ 1} ≤ Real.exp (-(9 : ℝ) / 32) := by
    rw [show (1 : ℝ) = 1 / 4 * ((4 : ℝ≥0) : ℝ) by norm_num]
    exact hmul.trans_eq (by congr 1; norm_num)
  have hsub := hX.measureReal_le_sub_le_exp_of_noncentralChiSquared (p := 4) (l := 4)
    (c := 2) (by norm_num) (by norm_num)
  have hsub' : P.real {ω | X ω ≤ 2} ≤ Real.exp (-(1 / 4 : ℝ)) := by
    rw [show (2 : ℝ) = 4 - 2 by norm_num]
    exact hsub.trans_eq (by congr 1; norm_num)
  exact ⟨EuclideanSpace ℝ (Fin 4), inferInstance, inferInstance, inferInstance, inferInstance,
    P, X, inferInstance, hX, hsg, hup', hmul', hsub'⟩

end Witnesses

end ProbabilityTheory

end
