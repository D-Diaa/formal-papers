module

public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Moments.Basic

/-!
# Chung--Lu One-Sided Lower Tail Inequality for Nonnegative Sums

This module develops the Chung--Lu (2006) one-sided lower tail inequality for finite sums of
independent nonnegative square-integrable random variables. Unlike Hoeffding's or Bennett's
inequalities, the lower-tail bound requires **no** almost-sure upper bound on the summands:
nonnegativity `0 ≤ᵐ[μ] X i` alone keeps `exp (-t * X i)` bounded by `1` for every `t ≥ 0` and
allows the elementary quadratic upper bound `exp (-x) ≤ 1 - x + x ^ 2 / 2` (`0 ≤ x`) to control
the negative-argument Laplace transform purely in terms of the mean and second moment.

- **Elementary quadratic exponential bound**:
  - `exp_neg_le_one_sub_add_sq_div_two`: `exp (-x) ≤ 1 - x + x ^ 2 / 2` for all `0 ≤ x`;
  - `exp_neg_mul_le_one_sub_add_sq_div_two`: scaled form
    `exp (-t * x) ≤ 1 - t * x + t ^ 2 * x ^ 2 / 2` for `0 ≤ t` and `0 ≤ x`;
  - `not_exp_neg_le_one_sub_add_sq_div_two_neg_one`: sharp negative witness at `x = -1`, showing
    the nonnegativity hypothesis `0 ≤ x` is essential.
- **Single-variable Laplace transform bounds**:
  - `integrable_exp_neg_mul_of_nonneg`: integrability of `ω ↦ exp (-t * X ω)` for finite measures
    whenever `X` is a.e. measurable, `0 ≤ᵐ[μ] X`, and `0 ≤ t`;
  - `integral_exp_neg_mul_le_one_sub_add_of_nonneg`: linear moment bound
    `∫ ω, exp (-t * X ω) ∂μ ≤ 1 - t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ)`;
  - `integral_exp_neg_mul_le_exp_of_nonneg`: exponential Laplace bound
    `∫ ω, exp (-t * X ω) ∂μ ≤ exp (-t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ))`.
- **Independent-sum Laplace transform & Chung--Lu lower-tail inequalities**:
  - `integral_exp_neg_mul_sum_le_exp_of_iIndepFun`: product Laplace transform bound for a finite
    sum of mutually independent nonnegative `L²(μ)` random variables;
  - `measureReal_sum_sub_integral_le_neg_le_exp_chungLu_of_le`: Chung--Lu lower-tail bound using
    any positive upper bound `B` on `∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ`;
  - `measureReal_sum_sub_integral_le_neg_le_exp_chungLu`: exact second-moment-sum Chung--Lu
    lower-tail bound (`0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ`);
  - `measureReal_sum_sub_integral_le_neg_eq_zero_of_sq_sum_eq_zero`: degenerate zero-variance edge
    case (`∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0`, `0 < lam`);
  - `measureReal_empMean_sub_integral_le_neg_le_exp_chungLu`: empirical mean specialization under
    a uniform second-moment bound `M2 > 0`;
  - `measureReal_empMean_sq_sub_integral_le_neg_le_exp_chungLu`: squared-variable empirical mean
    specialization under `MemLp (Z i) 4 μ` and a uniform fourth-moment bound `C4 > 0`;
  - `exists_nontrivial_chungLu_witness`: concrete nontrivial witness on `Fin 2 → Bool` with
    product fair Bernoulli law, verifying all hypotheses, `V = 1 > 0`, and a strict `< 1` Chung--Lu
    bound at `lam = 1 / 2`.

## Main declarations

- `ProbabilityTheory.exp_neg_le_one_sub_add_sq_div_two`,
  `ProbabilityTheory.exp_neg_mul_le_one_sub_add_sq_div_two`,
  `ProbabilityTheory.not_exp_neg_le_one_sub_add_sq_div_two_neg_one`: elementary quadratic
  exponential upper bound and sharpness counterexample.
- `ProbabilityTheory.integrable_exp_neg_mul_of_nonneg`,
  `ProbabilityTheory.integral_exp_neg_mul_le_one_sub_add_of_nonneg`,
  `ProbabilityTheory.integral_exp_neg_mul_le_exp_of_nonneg`: single-variable integrability and
  Laplace transform bounds.
- `ProbabilityTheory.integral_exp_neg_mul_sum_le_exp_of_iIndepFun`: independent-sum Laplace
  transform bound.
- `ProbabilityTheory.measureReal_sum_sub_integral_le_neg_le_exp_chungLu_of_le`,
  `ProbabilityTheory.measureReal_sum_sub_integral_le_neg_le_exp_chungLu`,
  `ProbabilityTheory.measureReal_sum_sub_integral_le_neg_eq_zero_of_sq_sum_eq_zero`: Chung--Lu
  lower-tail inequalities and zero-variance edge case.
- `ProbabilityTheory.measureReal_empMean_sub_integral_le_neg_le_exp_chungLu`,
  `ProbabilityTheory.measureReal_empMean_sq_sub_integral_le_neg_le_exp_chungLu`: empirical mean
  and fourth-moment squared-variable specializations.
- `ProbabilityTheory.exists_nontrivial_chungLu_witness`: concrete positive non-vacuity witness on
  `Fin 2 → Bool`.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Elementary quadratic exponential bound -/

section ExponentialBound

/-- Elementary quadratic upper bound for the decaying exponential: for every `x ≥ 0`,
`exp (-x) ≤ 1 - x + x ^ 2 / 2`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hderiv : ∀ u : ℝ, HasDerivAt f (u - 1 + Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) u u := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * u) u := by
        simpa [pow_one] using hasDerivAt_pow 2 u
      convert hsq.div_const 2 using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    convert (h1.add h2).sub h3 using 1
    ring
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hderiv u).differentiableAt) fun u ↦ ?_
    rw [(hderiv u).deriv]
    linarith [Real.add_one_le_exp (-u)]
  have h0 : f 0 ≤ f x := hmono hx
  dsimp only [f] at h0
  norm_num at h0
  linarith

/-- Scaled quadratic upper bound for the decaying exponential: for all `0 ≤ t` and `0 ≤ x`,
`exp (-t * x) ≤ 1 - t * x + t ^ 2 * x ^ 2 / 2`. -/
theorem exp_neg_mul_le_one_sub_add_sq_div_two {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Real.exp (-t * x) ≤ 1 - t * x + t ^ 2 * x ^ 2 / 2 := by
  have h := exp_neg_le_one_sub_add_sq_div_two (mul_nonneg ht hx)
  rw [neg_mul]
  convert h using 1
  ring

/-- Sharpness witness showing that nonnegativity `0 ≤ x` is essential in
`exp_neg_le_one_sub_add_sq_div_two`: at `x = -1`, `exp 1 > 2.5 = 1 - (-1) + (-1) ^ 2 / 2`. -/
theorem not_exp_neg_le_one_sub_add_sq_div_two_neg_one :
    ¬ (Real.exp (-(-1 : ℝ)) ≤ 1 - (-1) + (-1) ^ 2 / 2) := by
  have h : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  norm_num
  linarith

end ExponentialBound

/-! ### Single-variable Laplace transform bounds -/

section SingleVariableLaplace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- Under any finite measure `μ`, if `X` is a.e. measurable and `0 ≤ᵐ[μ] X`, then for every
`t ≥ 0`, `ω ↦ exp (-t * X ω)` is `μ`-integrable (since it takes values in `[0, 1]` a.e.). -/
theorem integrable_exp_neg_mul_of_nonneg [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hX0 : 0 ≤ᵐ[μ] X) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-t * X ω)) μ := by
  refine Integrable.of_mem_Icc 0 1
    (measurable_exp.comp_aemeasurable (hX.const_mul (-t))) ?_
  filter_upwards [hX0] with ω hω
  exact ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hω)⟩

/-- Linear moment bound for the negative-argument Laplace transform of a nonnegative `L²(μ)`
random variable on a probability space: for `0 ≤ t`,
`∫ ω, exp (-t * X ω) ∂μ ≤ 1 - t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ)`. -/
theorem integral_exp_neg_mul_le_one_sub_add_of_nonneg [IsProbabilityMeasure μ]
    (hX0 : 0 ≤ᵐ[μ] X) (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-t * X ω) ∂μ ≤
      1 - t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ) := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hexp_int : Integrable (fun ω ↦ Real.exp (-t * X ω)) μ :=
    integrable_exp_neg_mul_of_nonneg hX.aestronglyMeasurable.aemeasurable hX0 ht
  have hint1 : Integrable (fun ω ↦ 1 - t * X ω) μ :=
    (integrable_const 1).sub (hXi.const_mul t)
  have hint : Integrable (fun ω ↦ 1 - t * X ω + t ^ 2 / 2 * X ω ^ 2) μ :=
    hint1.add (hX2.const_mul (t ^ 2 / 2))
  have hpt : ∀ᵐ ω ∂μ, Real.exp (-t * X ω) ≤ 1 - t * X ω + t ^ 2 / 2 * X ω ^ 2 := by
    filter_upwards [hX0] with ω hω
    have h := exp_neg_mul_le_one_sub_add_sq_div_two ht hω
    linarith
  calc
    ∫ ω, Real.exp (-t * X ω) ∂μ
      ≤ ∫ ω, (1 - t * X ω + t ^ 2 / 2 * X ω ^ 2) ∂μ :=
        integral_mono_ae hexp_int hint hpt
    _ = (∫ _ω, (1 : ℝ) ∂μ) - t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ) := by
        rw [integral_add hint1 (hX2.const_mul (t ^ 2 / 2)),
          integral_sub (integrable_const 1) (hXi.const_mul t),
          integral_const_mul, integral_const_mul]
    _ = 1 - t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ) := by
        simp

/-- Exponential Laplace transform bound for a nonnegative `L²(μ)` random variable on a probability
space: for `0 ≤ t`,
`∫ ω, exp (-t * X ω) ∂μ ≤ exp (-t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ))`. -/
theorem integral_exp_neg_mul_le_exp_of_nonneg [IsProbabilityMeasure μ]
    (hX0 : 0 ≤ᵐ[μ] X) (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-t * X ω) ∂μ ≤
      Real.exp (-t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ)) := by
  have hlin := integral_exp_neg_mul_le_one_sub_add_of_nonneg hX0 hX ht
  have hexp := Real.add_one_le_exp (-t * (∫ ω, X ω ∂μ) + t ^ 2 / 2 * (∫ ω, X ω ^ 2 ∂μ))
  linarith

end SingleVariableLaplace

/-! ### Independent-sum Laplace transform and Chung--Lu lower-tail inequalities -/

section ChungLuInequalities

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Independent-sum Laplace transform bound**: for mutually independent nonnegative `L²(μ)`
random variables `(X i)_{i ∈ s}` and `0 ≤ t`,
`∫ ω, exp (-t * ∑ i ∈ s, X i ω) ∂μ ≤
  exp (-t * (∑ i ∈ s, ∫ ω, X i ω ∂μ) + t ^ 2 / 2 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ))`. -/
theorem integral_exp_neg_mul_sum_le_exp_of_iIndepFun (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX0 : ∀ i ∈ s, 0 ≤ᵐ[μ] X i) (hX : ∀ i ∈ s, MemLp (X i) 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-t * ∑ i ∈ s, X i ω) ∂μ ≤
      Real.exp (-t * (∑ i ∈ s, ∫ ω, X i ω ∂μ) +
        t ^ 2 / 2 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hmgf : mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ (-t) = ∏ i ∈ s, mgf (X i) μ (-t) :=
    h_indep.mgf_sum_of_aemeasurable fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  have hexp_eq :
      -t * (∑ i ∈ s, ∫ ω, X i ω ∂μ) + t ^ 2 / 2 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) =
        ∑ i ∈ s, (-t * (∫ ω, X i ω ∂μ) + t ^ 2 / 2 * (∫ ω, X i ω ^ 2 ∂μ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  change mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ (-t) ≤ _
  rw [hmgf, hexp_eq, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _i _hi ↦ mgf_nonneg) fun i hi ↦
    integral_exp_neg_mul_le_exp_of_nonneg (hX0 i hi) (hX i hi) ht

/-- **Chung--Lu one-sided lower-tail inequality (upper-bounded second moment form)**: for mutually
independent nonnegative `L²(μ)` random variables `(X i)_{i ∈ s}`, any positive upper bound `B`
satisfying `∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ B`, and any `0 ≤ lam`,
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - lam} ≤ exp (-(lam ^ 2) / (2 * B))`. -/
theorem measureReal_sum_sub_integral_le_neg_le_exp_chungLu_of_le (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX0 : ∀ i ∈ s, 0 ≤ᵐ[μ] X i) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    {B lam : ℝ} (hB : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ B) (hB_pos : 0 < B) (hlam : 0 ≤ lam) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - lam} ≤
      Real.exp (-(lam ^ 2) / (2 * B)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set M : ℝ := ∑ i ∈ s, ∫ ω, X i ω ∂μ
  set V : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  set t : ℝ := lam / B
  have ht : 0 ≤ t := div_nonneg hlam hB_pos.le
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  have hS_nonneg : 0 ≤ᵐ[μ] fun ω ↦ ∑ i ∈ s, X i ω := by
    filter_upwards [(Filter.eventually_all_finset s).2 hX0] with ω hω
    exact Finset.sum_nonneg hω
  have hS_int : Integrable (fun ω ↦ Real.exp (-t * ∑ i ∈ s, X i ω)) μ :=
    integrable_exp_neg_mul_of_nonneg hS_meas hS_nonneg ht
  calc
    μ.real {ω | ∑ i ∈ s, X i ω ≤ M - lam}
      ≤ Real.exp (-(-t) * (M - lam)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ (-t) :=
        measure_le_le_exp_mul_mgf (M - lam) (neg_nonpos.mpr ht) hS_int
    _ ≤ Real.exp (t * (M - lam)) * Real.exp (-t * M + t ^ 2 / 2 * V) := by
        rw [neg_neg]
        gcongr
        exact integral_exp_neg_mul_sum_le_exp_of_iIndepFun h_indep hX0 hX ht
    _ = Real.exp (-t * lam + t ^ 2 / 2 * V) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-t * lam + t ^ 2 / 2 * B) := by
        gcongr
    _ = Real.exp (-(lam ^ 2) / (2 * B)) := by
        congr 1
        dsimp only [t]
        field_simp [hB_pos.ne']
        ring

/-- **Chung--Lu one-sided lower-tail inequality**: for mutually independent nonnegative `L²(μ)`
random variables `(X i)_{i ∈ s}` with strictly positive second-moment sum
`0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ`, and any `0 ≤ lam`,
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - lam} ≤
  exp (-(lam ^ 2) / (2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ))`. -/
theorem measureReal_sum_sub_integral_le_neg_le_exp_chungLu (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX0 : ∀ i ∈ s, 0 ≤ᵐ[μ] X i) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    {lam : ℝ} (hV : 0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) (hlam : 0 ≤ lam) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - lam} ≤
      Real.exp (-(lam ^ 2) / (2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) :=
  measureReal_sum_sub_integral_le_neg_le_exp_chungLu_of_le h_indep hX0 hX le_rfl hV hlam

/-- Degenerate zero-variance companion to the Chung--Lu inequality: if
`∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0` for `L²(μ)` random variables `(X i)_{i ∈ s}` and `0 < lam`,
then `μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - lam} = 0`. -/
theorem measureReal_sum_sub_integral_le_neg_eq_zero_of_sq_sum_eq_zero {s : Finset ι}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hV : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - lam} = 0 := by
  have hsq : ∀ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _hi ↦ integral_nonneg fun ω ↦ sq_nonneg _).1 hV
  have hae : ∀ i ∈ s, X i =ᵐ[μ] 0 := fun i hi ↦ by
    have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (X i ω))
      (hX i hi).integrable_sq).1 (hsq i hi)
    filter_upwards [h] with ω hω
    simpa using hω
  have hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_congr_ae (hae i hi)]
    simp only [Pi.zero_apply, integral_zero]
  have hsum_zero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 :=
    TauCeti.ae_sum_eq_zero_of_sum_integral_sq_eq_zero hX hV
  have hnull : μ {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - lam} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum_zero)
    simp only [Set.mem_ofPred_eq, hmean, zero_sub] at hω ⊢
    linarith
  rw [Measure.real, hnull, ENNReal.toReal_zero]

/-- **Empirical mean Chung--Lu lower-tail inequality**: for a nonempty finite set `s` and mutually
independent nonnegative `L²(μ)` random variables `(X i)_{i ∈ s}` with uniform second-moment bound
`∀ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ M2` (`0 < M2`), and every `0 ≤ δ`,
`μ.real {ω | (s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω ≤
  (s.card : ℝ)⁻¹ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - δ} ≤
    exp (-(s.card : ℝ) * δ ^ 2 / (2 * M2))`. -/
theorem measureReal_empMean_sub_integral_le_neg_le_exp_chungLu (h_indep : iIndepFun X μ)
    {s : Finset ι} (hs : s.Nonempty) (hX0 : ∀ i ∈ s, 0 ≤ᵐ[μ] X i)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) {M2 δ : ℝ} (hM2 : ∀ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ M2)
    (hM2_pos : 0 < M2) (hδ : 0 ≤ δ) :
    μ.real {ω | (s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω ≤
        (s.card : ℝ)⁻¹ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - δ} ≤
      Real.exp (-(s.card : ℝ) * δ ^ 2 / (2 * M2)) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hB : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ (s.card : ℝ) * M2 := by
    calc
      ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ ∑ _i ∈ s, M2 := Finset.sum_le_sum hM2
      _ = (s.card : ℝ) * M2 := by simp
  have hB_pos : 0 < (s.card : ℝ) * M2 := mul_pos hcard hM2_pos
  have hlam : 0 ≤ (s.card : ℝ) * δ := mul_nonneg hcard.le hδ
  have hset :
      {ω | (s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω ≤
          (s.card : ℝ)⁻¹ * (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - δ} =
        {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, ∫ ω', X i ω' ∂μ) - (s.card : ℝ) * δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hcard.le
      rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul, one_mul] at hmul
      exact hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcard.le)
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul] at hmul
      exact hmul
  rw [hset]
  refine (measureReal_sum_sub_integral_le_neg_le_exp_chungLu_of_le h_indep hX0 hX hB hB_pos
    hlam).trans_eq ?_
  congr 1
  field_simp [hcard.ne', hM2_pos.ne']

/-- **Fourth-moment empirical mean specialization for squared random variables**: for a nonempty
finite set `s` and mutually independent `L⁴(μ)` random variables `(Z i)_{i ∈ s}` with uniform
fourth-moment bound `∀ i ∈ s, ∫ ω, Z i ω ^ 4 ∂μ ≤ C4` (`0 < C4`), and every `0 ≤ δ`,
`μ.real {ω | (s.card : ℝ)⁻¹ * ∑ i ∈ s, Z i ω ^ 2 ≤
  (s.card : ℝ)⁻¹ * (∑ i ∈ s, ∫ ω', Z i ω' ^ 2 ∂μ) - δ} ≤
    exp (-(s.card : ℝ) * δ ^ 2 / (2 * C4))`. -/
theorem measureReal_empMean_sq_sub_integral_le_neg_le_exp_chungLu {Z : ι → Ω → ℝ}
    (h_indep : iIndepFun Z μ) {s : Finset ι} (hs : s.Nonempty)
    (hZ : ∀ i ∈ s, MemLp (Z i) 4 μ) {C4 δ : ℝ} (hC4 : ∀ i ∈ s, ∫ ω, Z i ω ^ 4 ∂μ ≤ C4)
    (hC4_pos : 0 < C4) (hδ : 0 ≤ δ) :
    μ.real {ω | (s.card : ℝ)⁻¹ * ∑ i ∈ s, Z i ω ^ 2 ≤
        (s.card : ℝ)⁻¹ * (∑ i ∈ s, ∫ ω', Z i ω' ^ 2 ∂μ) - δ} ≤
      Real.exp (-(s.card : ℝ) * δ ^ 2 / (2 * C4)) := by
  have hindep_sq : iIndepFun (fun i ω ↦ Z i ω ^ 2) μ :=
    h_indep.comp (fun _ x ↦ x ^ 2) fun _ ↦ measurable_id.pow_const 2
  have hnonneg : ∀ i ∈ s, 0 ≤ᵐ[μ] fun ω ↦ Z i ω ^ 2 := fun _i _hi ↦
    ae_of_all _ fun ω ↦ sq_nonneg _
  have hmem2 : ∀ i ∈ s, MemLp (fun ω ↦ Z i ω ^ 2) 2 μ := fun i hi ↦ by
    have h4 : Integrable (fun ω ↦ ‖Z i ω‖ ^ 4) μ :=
      (hZ i hi).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    have hsq_int : Integrable (fun ω ↦ (Z i ω ^ 2) ^ 2) μ := by
      refine h4.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
    exact (memLp_two_iff_integrable_sq ((hZ i hi).aestronglyMeasurable.pow 2)).2 hsq_int
  have hM2 : ∀ i ∈ s, ∫ ω, (Z i ω ^ 2) ^ 2 ∂μ ≤ C4 := fun i hi ↦ by
    have heq : (fun ω ↦ (Z i ω ^ 2) ^ 2) = fun ω ↦ Z i ω ^ 4 := by
      ext ω
      ring
    rw [heq]
    exact hC4 i hi
  exact measureReal_empMean_sub_integral_le_neg_le_exp_chungLu hindep_sq hs hnonneg hmem2
    hM2 hC4_pos hδ

end ChungLuInequalities

/-! ### Nontrivial positive witness -/

section Witness

/-- **Nontrivial positive witness for the Chung--Lu inequality**: under the product fair
Bernoulli probability measure on `[Nontrivial (Fin 2 → Bool)]` with indicator coordinates
`X i ω = if ω i then 1 else 0`, the family is mutually independent, nonnegative, `L²`, has exact
mean sum `1` and second-moment sum `1 > 0`, and at `lam = 1 / 2` the Chung--Lu lower-tail bound
gives `Real.exp (-((1 / 2 : ℝ) ^ 2) / (2 * 1)) < 1`. -/
theorem exists_nontrivial_chungLu_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (X : Fin 2 → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧
      IsProbabilityMeasure μ ∧
      iIndepFun X μ ∧
      (∀ i : Fin 2, 0 ≤ᵐ[μ] X i) ∧
      (∀ i : Fin 2, MemLp (X i) 2 μ) ∧
      (∑ i : Fin 2, ∫ ω, X i ω ∂μ) = 1 ∧
      (∑ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ) = 1 ∧
      0 < (∑ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ) ∧
      μ.real {ω | ∑ i : Fin 2, X i ω ≤ (∑ i : Fin 2, ∫ ω', X i ω' ∂μ) - (1 / 2 : ℝ)} ≤
        Real.exp (-((1 / 2 : ℝ) ^ 2) / (2 * ∑ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ)) ∧
      Real.exp (-((1 / 2 : ℝ) ^ 2) / (2 * ∑ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ)) < 1 := by
  let bern : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hbern_prob : IsProbabilityMeasure bern := by
    refine ⟨?_⟩
    simp only [bern, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  let μ : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ bern
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ ind (ω i)
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ bern) (X := fun _ ↦ ind)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX0 : ∀ i : Fin 2, 0 ≤ᵐ[μ] X i := fun i ↦ ae_of_all _ fun ω ↦ by
    dsimp only [X, ind]
    split_ifs <;> norm_num
  have hX2 : ∀ i : Fin 2, MemLp (X i) 2 μ := fun i ↦ by
    have hmeas : Measurable (X i) :=
      (Measurable.of_discrete (f := ind)).comp (measurable_pi_apply i)
    refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [X, ind]
    split_ifs <;> norm_num
  have hint_eval : ∀ (i : Fin 2) (f : Bool → ℝ),
      ∫ ω, f (ω i) ∂μ = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    intro i f
    have hmp : MeasurePreserving (fun ω : Fin 2 → Bool ↦ ω i) μ bern :=
      measurePreserving_eval (fun _ : Fin 2 ↦ bern) i
    have heval : ∫ ω, f (ω i) ∂μ = ∫ b, f b ∂bern := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [heval]
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have hfin1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      Integrable.of_finite
    have hfin2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      Integrable.of_finite
    dsimp only [bern]
    rw [integral_add_measure hfin1 hfin2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [smul_eq_mul]
  have hmean_i : ∀ i : Fin 2, ∫ ω, X i ω ∂μ = 1 / 2 := fun i ↦ by
    rw [show (∫ ω, X i ω ∂μ) = ∫ ω, ind (ω i) ∂μ from rfl, hint_eval i ind]
    dsimp only [ind]
    norm_num
  have hsq_i : ∀ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ = 1 / 2 := fun i ↦ by
    rw [show (∫ ω, X i ω ^ 2 ∂μ) = ∫ ω, (fun b ↦ ind b ^ 2) (ω i) ∂μ from rfl,
      hint_eval i (fun b ↦ ind b ^ 2)]
    dsimp only [ind]
    norm_num
  have hmean_sum : ∑ i : Fin 2, ∫ ω, X i ω ∂μ = 1 := by
    simp [hmean_i]
  have hsq_sum : ∑ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ = 1 := by
    simp [hsq_i]
  have hV_pos : 0 < ∑ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ := by
    rw [hsq_sum]
    norm_num
  have htail := measureReal_sum_sub_integral_le_neg_le_exp_chungLu hindep
    (s := Finset.univ) (fun i _ ↦ hX0 i) (fun i _ ↦ hX2 i) hV_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hstrict : Real.exp (-((1 / 2 : ℝ) ^ 2) / (2 * ∑ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ)) < 1 := by
    rw [hsq_sum]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨μ, X, inferInstance, hμ_prob, hindep, hX0, hX2, hmean_sum, hsq_sum, hV_pos, htail,
    hstrict⟩

end Witness

end ProbabilityTheory
