module

public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Zero-Truncated Poisson Characteristic Function, Moments, Cumulants, and Tail Bounds

This module develops the complex characteristic function `ProbabilityTheory.ztpCharFun` of the
zero-truncated Poisson distribution `ProbabilityTheory.ztPoissonMeasure r`, exact factorial and
centered moment identities up to order `5`, non-asymptotic two-sided variance bounds, third and
fourth cumulant bounds, fifth absolute moment bounds, and a uniform sub-Gaussian upper bound
`ProbabilityTheory.norm_ztpCharFun_le` across all `r : ℝ≥0` and `θ ∈ [-π, π]`.

## Main declarations

- `ProbabilityTheory.ztpCharFun`, `ProbabilityTheory.ztpCharFun_def`,
  `ProbabilityTheory.ztpCharFun_zero_left`, `ProbabilityTheory.ztpCharFun_of_ne_zero`,
  `ProbabilityTheory.ztpCharFun_zero_right`: characteristic function of `ztPoissonMeasure r`.
- `ProbabilityTheory.ztpCharFun_hasSum`, `ProbabilityTheory.ztpCharFun_eq_integral`,
  `ProbabilityTheory.centered_ztpCharFun_eq_integral`,
  `ProbabilityTheory.ztpCharFun_centered_re_im`: series, integral, and centered real/imaginary
  representations of `ztpCharFun`.
- `ProbabilityTheory.integrable_natCast_pow_ztPoissonMeasure`,
  `ProbabilityTheory.integrable_ztPoissonMeasure_sub_mean_pow`,
  `ProbabilityTheory.integral_ztPoissonMeasure_of_ne_zero`,
  `ProbabilityTheory.integral_descFactorial_ztPoissonMeasure`: integrability and exact factorial
  moments under `ztPoissonMeasure r`.
- `ProbabilityTheory.ztpVar_le_self`, `ProbabilityTheory.ztpVar_ge_sixth`,
  `ProbabilityTheory.ztpVar_ge_quarter_of_one_le`,
  `ProbabilityTheory.ztpVar_ge_half_of_ten_le`: uniform two-sided bounds on `ztpVar`.
- `ProbabilityTheory.ztp_centered_moments_eval`, `ProbabilityTheory.ztp_kappa3_kappa4_bounds`,
  `ProbabilityTheory.ztp_fifth_abs_moment_le`: exact centered moments through order `5`,
  cumulant bounds `|κ₃| ≤ 17 v` and `|κ₄| ≤ 640 v`, and fifth absolute moment estimates.
- `ProbabilityTheory.norm_ztpCharFun_le`: uniform sub-Gaussian Fourier bound
  `‖ztpCharFun r θ‖ ≤ exp (-(1 / 4000000) * ztpVar r * θ ^ 2)` for `|θ| ≤ π`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Characteristic function, integrability, and factorial moments -/

/-- Characteristic function of `ztPoissonMeasure r` evaluated at `θ : ℝ`, extended continuously to
`r = 0` by `Complex.exp ((θ : ℂ) * Complex.I)` matching `ztPoissonMeasure 0 = Measure.dirac 1`. -/
@[expose] noncomputable def ztpCharFun (r : ℝ≥0) (θ : ℝ) : ℂ :=
  if r = 0 then Complex.exp ((θ : ℂ) * Complex.I)
  else (Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) / (Complex.exp (r : ℂ) - 1)

/-- Definitional unfolding of `ProbabilityTheory.ztpCharFun`. -/
theorem ztpCharFun_def (r : ℝ≥0) (θ : ℝ) :
    ztpCharFun r θ =
      if r = 0 then Complex.exp ((θ : ℂ) * Complex.I)
      else (Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) /
        (Complex.exp (r : ℂ) - 1) := by
  rfl

/-- At `r = 0`, `ztpCharFun 0 θ = Complex.exp (θ * I)`. -/
@[simp, grind =]
theorem ztpCharFun_zero_left (θ : ℝ) :
    ztpCharFun 0 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [ztpCharFun_def]

/-- For nonzero rate `r ≠ 0`, explicit formula for `ztpCharFun r θ`. -/
theorem ztpCharFun_of_ne_zero {r : ℝ≥0} (hr : r ≠ 0) (θ : ℝ) :
    ztpCharFun r θ =
      (Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) /
        (Complex.exp (r : ℂ) - 1) := by
  simp [ztpCharFun_def, hr]

/-- At `θ = 0`, `ztpCharFun r 0 = 1`. -/
@[simp, grind =]
theorem ztpCharFun_zero_right (r : ℝ≥0) : ztpCharFun r 0 = 1 := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [ztpCharFun_of_ne_zero hr]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    have hden : Complex.exp (r : ℂ) - 1 ≠ 0 := by
      have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by linarith [Real.add_one_lt_exp hr_pos.ne'])
    exact div_self hden

private lemma integrable_add_fun {f g : ℕ → ℝ} {μ : Measure ℕ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun k ↦ f k + g k) μ := hf.add hg

private lemma integrable_sub_fun {f g : ℕ → ℝ} {μ : Measure ℕ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun k ↦ f k - g k) μ := hf.sub hg

/-- All polynomial moments `k ↦ (k : ℝ) ^ m` are integrable under `ztPoissonMeasure r`. -/
theorem integrable_natCast_pow_ztPoissonMeasure (r : ℝ≥0) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (ztPoissonMeasure r) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero]; exact integrable_const 1
  · exact ((integrable_map_measure (by fun_prop :
        AEStronglyMeasurable (fun x : ℝ ↦ ‖x‖ ^ m) _) Measurable.of_discrete.aemeasurable).mp
      ((memLp_id_map_cast_ztPoissonMeasure r m).integrable_norm_pow
        (by positivity))).congr (ae_of_all _ fun k ↦ by simp)

/-- All centered polynomial moments `k ↦ (k - ztpMean r) ^ m` are integrable under
`ztPoissonMeasure r`. -/
theorem integrable_ztPoissonMeasure_sub_mean_pow (r : ℝ≥0) (m : ℕ) :
    Integrable (fun k : ℕ ↦ ((k : ℝ) - ztpMean (r : ℝ)) ^ m) (ztPoissonMeasure r) := by
  have hsub : (fun k : ℕ ↦ ((k : ℝ) - ztpMean (r : ℝ)) ^ m) =
      fun k : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * (-ztpMean (r : ℝ)) ^ (m - j)) * (k : ℝ) ^ j := by
    ext k; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub]
  induction (Finset.range (m + 1)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact integrable_add_fun ((integrable_natCast_pow_ztPoissonMeasure r a).const_mul _) ih

/-- Series expansion of the expectation `∫ k, f k ∂(ztPoissonMeasure r)` for `r ≠ 0`. -/
theorem integral_ztPoissonMeasure_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {r : ℝ≥0} (hr : r ≠ 0) {f : ℕ → E}
    (hf : Integrable f (ztPoissonMeasure r)) :
    ∫ k : ℕ, f k ∂(ztPoissonMeasure r) =
      ∑' k : ℕ, (ztPoissonMeasure r).real {k} • f k := by
  have hf_po : Integrable f (poissonMeasure r) := by
    rwa [ztPoissonMeasure_of_ne_zero hr, integrable_cond_compl_singleton_iff] at hf
  rw [ztPoissonMeasure_of_ne_zero hr, integral_cond_compl_singleton hf_po]
  have hs : HasSum (fun k : ℕ ↦ (poissonMeasure r)[|{0}ᶜ].real {k} • f k)
      ((1 - (poissonMeasure r).real {0})⁻¹ •
        (∫ k : ℕ, f k ∂(poissonMeasure r) - (poissonMeasure r).real {0} • f 0)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, ← ztPoissonMeasure_of_ne_zero hr,
      ztPoissonMeasure_real_singleton_zero, zero_smul, sub_zero,
      TauCeti.Probability.poissonMeasure_real_singleton_zero]
    have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_integral_poissonMeasure hf_po)
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one] at h1
    refine (h1.const_smul ((1 - Real.exp (-(r : ℝ)))⁻¹ : ℝ)).congr_fun fun k ↦ ?_
    rw [ztPoissonMeasure_of_ne_zero hr, smul_smul, ← ztPoissonMeasure_of_ne_zero hr,
      ztPoissonMeasure_real_singleton_exp_neg hr (Nat.succ_ne_zero k), Nat.succ_eq_add_one]
    have h1e : 1 - Real.exp (-(r : ℝ)) ≠ 0 := by
      have hr_pos := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
      rw [sub_ne_zero]; exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos)).ne'
    congr 1; field_simp [h1e, (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero :
      ((k + 1).factorial : ℝ) ≠ 0)]
  exact hs.tsum_eq.symm

/-- Series identity `HasSum (fun k ↦ (ztPoissonMeasure r).real {k} * exp (k * θ * I))`
converging to `ztpCharFun r θ` for all `r : ℝ≥0` and `θ : ℝ`. -/
theorem ztpCharFun_hasSum (r : ℝ≥0) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ ((ztPoissonMeasure r).real {k} : ℂ) *
        Complex.exp ((k : ℂ) * θ * Complex.I)) (ztpCharFun r θ) := by
  by_cases hr : r = 0
  · subst hr; rw [ztpCharFun_zero_left]
    refine (hasSum_ite_eq (1 : ℕ) (Complex.exp ((θ : ℂ) * Complex.I))).congr_fun fun k ↦ ?_
    by_cases hk : k = 1 <;> simp [hk, ztPoissonMeasure_zero]
  · rw [ztpCharFun_of_ne_zero hr]
    have hexp : HasSum (fun k : ℕ ↦ (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k /
        (k.factorial : ℂ))) (Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
    have hshift := (hasSum_nat_add_iff' 1).mpr hexp
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, ztPoissonMeasure_real_singleton_zero,
      Complex.ofReal_zero, zero_mul, sub_zero]
    have hr_pos := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
    have hden : (Real.exp (r : ℝ) : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by linarith [Real.add_one_lt_exp hr_pos.ne'])
    refine (hshift.div_const (Complex.exp (r : ℂ) - 1)).congr_fun fun k ↦ ?_
    rw [ztPoissonMeasure_real_singleton_of_ne_zero hr (Nat.succ_ne_zero k), Nat.succ_eq_add_one]
    push_cast; rw [← Complex.ofReal_exp, mul_pow, ← Complex.exp_nat_mul]
    rw [show Complex.exp (((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I) by
      congr 1; push_cast; ring]
    field_simp [hden, (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero :
      (((k + 1).factorial : ℂ)) ≠ 0)]

/-- Expectation representation `ztpCharFun r θ = ∫ k, exp (k * θ * I) ∂(ztPoissonMeasure r)`. -/
theorem ztpCharFun_eq_integral (r : ℝ≥0) (θ : ℝ) :
    ztpCharFun r θ =
      ∫ k : ℕ, Complex.exp ((k : ℂ) * θ * Complex.I) ∂(ztPoissonMeasure r) := by
  by_cases hr : r = 0
  · subst hr; simp [ztPoissonMeasure_zero, ztpCharFun_zero_left]
  · have hint : Integrable (fun k : ℕ ↦ Complex.exp ((k : ℂ) * θ * Complex.I))
        (ztPoissonMeasure r) :=
      Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1 (ae_of_all _ fun k ↦ by
        rw [show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    rw [integral_ztPoissonMeasure_of_ne_zero hr hint]
    simpa [Complex.real_smul] using (ztpCharFun_hasSum r θ).tsum_eq.symm

/-- Centered characteristic function identity for `ztPoissonMeasure r`. -/
theorem centered_ztpCharFun_eq_integral (r : ℝ≥0) (θ : ℝ) :
    Complex.exp (-((ztpMean (r : ℝ) : ℂ) * θ * Complex.I)) * ztpCharFun r θ =
      ∫ k : ℕ, Complex.exp ((((k : ℝ) - ztpMean (r : ℝ)) * θ : ℝ) * Complex.I)
        ∂(ztPoissonMeasure r) := by
  rw [ztpCharFun_eq_integral r θ, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun k ↦ by
    dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)

/-- Real and imaginary parts of the centered ZTP characteristic function as cosine and sine
expectations. -/
theorem ztpCharFun_centered_re_im (r : ℝ≥0) (θ : ℝ) :
    let μ := ztpMean (r : ℝ)
    let ψ₀ := Complex.exp (-((μ : ℂ) * θ * Complex.I)) * ztpCharFun r θ
    ψ₀.re = ∫ k : ℕ, Real.cos (((k : ℝ) - μ) * θ) ∂(ztPoissonMeasure r) ∧
      ψ₀.im = ∫ k : ℕ, Real.sin (((k : ℝ) - μ) * θ) ∂(ztPoissonMeasure r) := by
  dsimp only; set μ := ztpMean (r : ℝ)
  have hf_int : Integrable (fun k : ℕ ↦ Complex.exp ((((k : ℝ) - μ) * θ : ℝ) * Complex.I))
      (ztPoissonMeasure r) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (ae_of_all _ fun k ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  refine ⟨?_, ?_⟩
  · rw [centered_ztpCharFun_eq_integral r θ, ← RCLike.re_to_complex, ← integral_re hf_int]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only; rw [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re]
  · rw [centered_ztpCharFun_eq_integral r θ, ← RCLike.im_to_complex, ← integral_im hf_int]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only; rw [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im]

private lemma integral_descFactorial_integrable (r : ℝ≥0) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k.descFactorial m : ℝ)) (ztPoissonMeasure r) :=
  (integrable_natCast_pow_ztPoissonMeasure r m).mono'
    (Measurable.of_discrete).aestronglyMeasurable (ae_of_all _ fun k ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.descFactorial_le_pow k m)

/-- Exact `m`-th falling-factorial moment `E[X^{\underline{m}}] = ztpMean r * r ^ (m - 1)` for
`r ≠ 0` and `1 ≤ m`. -/
theorem integral_descFactorial_ztPoissonMeasure {r : ℝ≥0} (hr : r ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∫ k : ℕ, (k.descFactorial m : ℝ) ∂(ztPoissonMeasure r) =
      ztpMean (r : ℝ) * (r : ℝ) ^ (m - 1) := by
  rw [integral_ztPoissonMeasure_of_ne_zero hr (integral_descFactorial_integrable r m)]
  have hr_pos := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hexp : HasSum (fun j : ℕ ↦ (r : ℝ) ^ j / (j.factorial : ℝ)) (Real.exp (r : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
  have hden : Real.exp (r : ℝ) - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hr_pos.ne']
  have hs_shift : HasSum (fun j : ℕ ↦ (ztPoissonMeasure r).real {j + m} *
        ((j + m).descFactorial m : ℝ)) (ztpMean (r : ℝ) * (r : ℝ) ^ (m - 1)) := by
    have hs1 := hexp.mul_left ((r : ℝ) ^ m / (Real.exp (r : ℝ) - 1))
    have hlim : (r : ℝ) ^ m / (Real.exp (r : ℝ) - 1) * Real.exp (r : ℝ) =
        ztpMean (r : ℝ) * (r : ℝ) ^ (m - 1) := by
      rw [ztpMean_of_pos hr_pos, Real.exp_neg]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h1e : 1 - (Real.exp (r : ℝ))⁻¹ ≠ 0 := by
        rw [← Real.exp_neg]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos)]
      simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hden, (Real.exp_pos (r : ℝ)).ne', h1e]
    rw [hlim] at hs1; refine hs1.congr_fun fun j ↦ ?_
    rw [ztPoissonMeasure_real_singleton_of_ne_zero hr (by omega)]
    have hdesc : ((j + m).descFactorial m : ℝ) * (j.factorial : ℝ) = ((j + m).factorial : ℝ) := by
      have h := Nat.descFactorial_eq_div (by omega : m ≤ j + m); rw [Nat.add_sub_cancel] at h
      exact_mod_cast (by rw [h]; exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega)))
    rw [pow_add, ← hdesc]; field_simp [hden, Nat.cast_ne_zero.mpr (j + m).factorial_ne_zero,
      Nat.cast_ne_zero.mpr j.factorial_ne_zero]
  have hs_full : HasSum (fun k : ℕ ↦ (ztPoissonMeasure r).real {k} * (k.descFactorial m : ℝ))
      (ztpMean (r : ℝ) * (r : ℝ) ^ (m - 1)) := by
    rw [← hasSum_nat_add_iff' m]
    have hz : ∑ k ∈ Finset.range m, (ztPoissonMeasure r).real {k} * (k.descFactorial m : ℝ) =
        0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero]
    simpa [hz] using hs_shift
  simpa [smul_eq_mul] using hs_full.tsum_eq

/-! ### Non-asymptotic ZTP variance bounds -/

/-- Upper variance bound `ztpVar ω ≤ ω` for `0 ≤ ω`. -/
theorem ztpVar_le_self {ω : ℝ} (hω : 0 ≤ ω) : ztpVar ω ≤ ω := by
  rcases hω.eq_or_lt with rfl | hpos
  · simp
  · rw [ztpVar_of_pos hpos]
    have hden : 0 < 1 - Real.exp (-ω) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    rw [show ω * (1 + ω) / (1 - Real.exp (-ω)) - (ω / (1 - Real.exp (-ω))) ^ 2 =
      (ω * (1 + ω) * (1 - Real.exp (-ω)) - ω ^ 2) / (1 - Real.exp (-ω)) ^ 2 by
        field_simp [hden.ne'], div_le_iff₀ (sq_pos_of_pos hden)]
    linarith [mul_nonneg (by positivity : 0 ≤ ω * Real.exp (-ω))
      (by linarith [Real.add_one_le_exp (-ω)] : 0 ≤ Real.exp (-ω) - (1 - ω))]

private lemma ztpVar_ge_mul_of_num_le {ω c : ℝ} (hω : 0 < ω)
    (hc : c ≤ 1 - Real.exp (-ω) - ω * Real.exp (-ω)) (hc0 : 0 ≤ c) : c * ω ≤ ztpVar ω := by
  rw [ztpVar_of_pos hω]
  have hden : 0 < 1 - Real.exp (-ω) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  rw [show ω * (1 + ω) / (1 - Real.exp (-ω)) - (ω / (1 - Real.exp (-ω))) ^ 2 =
    ω * (1 - Real.exp (-ω) - ω * Real.exp (-ω)) / (1 - Real.exp (-ω)) ^ 2 by
      field_simp [hden.ne']; ring]
  have hden_le : (1 - Real.exp (-ω)) ^ 2 ≤ 1 := by
    have h1 := sub_le_self 1 (Real.exp_pos (-ω)).le; nlinarith only [hden.le, h1]
  calc c * ω = ω * c / 1 := by ring
    _ ≤ ω * (1 - Real.exp (-ω) - ω * Real.exp (-ω)) / (1 - Real.exp (-ω)) ^ 2 :=
        div_le_div₀ (mul_nonneg hω.le (hc0.trans hc)) (mul_le_mul_of_nonneg_left hc hω.le)
          (sq_pos_of_pos hden) hden_le

/-- Lower variance bound `ω / 4 ≤ ztpVar ω` for `1 ≤ ω`. -/
theorem ztpVar_ge_quarter_of_one_le {ω : ℝ} (hω : 1 ≤ ω) : ω / 4 ≤ ztpVar ω := by
  have hpos : 0 < ω := by linarith
  have h4 := Real.sum_le_exp_of_nonneg hpos.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, div_one] at h4
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h4
  have hm : Real.exp ω * Real.exp (-ω) = 1 := by rw [← Real.exp_add]; simp
  have hpoly : 4 * (1 + ω) ≤ 3 * (1 + ω + ω ^ 2 / 2 + ω ^ 3 / 6) := by
    linarith [mul_nonneg (sub_nonneg.mpr hω) (by positivity : 0 ≤ ω ^ 2 + 4 * ω + 2)]
  have hnum : (1 / 4 : ℝ) ≤ 1 - Real.exp (-ω) - ω * Real.exp (-ω) := by
    nlinarith only [Real.exp_pos (-ω), h4, hm, hpoly]
  simpa [div_eq_mul_inv, mul_comm] using ztpVar_ge_mul_of_num_le hpos hnum (by norm_num)

/-- Uniform lower variance bound `ω / 6 ≤ ztpVar ω` for all `0 < ω`. -/
theorem ztpVar_ge_sixth {ω : ℝ} (hω : 0 < ω) : ω / 6 ≤ ztpVar ω := by
  by_cases hω1 : 1 ≤ ω
  · linarith [ztpVar_ge_quarter_of_one_le hω1]
  · push Not at hω1; rw [ztpVar_of_pos hω]
    have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω.ne']
    have h1e_pos : 0 < 1 - Real.exp (-ω) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    rw [show ω * (1 + ω) / (1 - Real.exp (-ω)) - (ω / (1 - Real.exp (-ω))) ^ 2 =
      ω * Real.exp ω * (Real.exp ω - 1 - ω) / (Real.exp ω - 1) ^ 2 by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos ω).ne',
          (by rw [← Real.exp_neg]; exact h1e_pos.ne' : 1 - (Real.exp ω)⁻¹ ≠ 0), hden_pos.ne']; ring,
      le_div_iff₀ (sq_pos_of_pos hden_pos)]
    have hquad : ω ^ 2 / 2 ≤ Real.exp ω - 1 - ω := by
      have h3 := Real.sum_le_exp_of_nonneg hω.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h3; linarith
    have hm : Real.exp ω * Real.exp (-ω) = 1 := by rw [← Real.exp_add]; simp
    have hden_le : Real.exp ω - 1 ≤ ω * Real.exp ω := by
      nlinarith only [Real.exp_pos ω, Real.add_one_le_exp (-ω), hm]
    have hexp_le3 : Real.exp ω ≤ 3 := (Real.exp_le_exp.mpr hω1.le).trans Real.exp_one_lt_three.le
    calc ω / 6 * (Real.exp ω - 1) ^ 2 ≤ ω / 6 * (ω * Real.exp ω) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hden_pos.le hden_le 2) (by positivity)
      _ = ω ^ 3 * Real.exp ω * Real.exp ω / 6 := by ring
      _ ≤ ω ^ 3 * Real.exp ω * 3 / 6 := by gcongr
      _ ≤ ω * Real.exp ω * (Real.exp ω - 1 - ω) := by
          nlinarith only [hω.le, Real.exp_pos ω, hquad, mul_nonneg hω.le (Real.exp_pos ω).le]

/-- Lower variance bound `ω / 2 ≤ ztpVar ω` for `10 ≤ ω`. -/
theorem ztpVar_ge_half_of_ten_le {ω : ℝ} (hω : 10 ≤ ω) : ω / 2 ≤ ztpVar ω := by
  have hpos : 0 < ω := by linarith
  have hexp_ge : ω ^ 3 / 6 ≤ Real.exp ω := by
    have h4 := Real.sum_le_exp_of_nonneg hpos.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h4
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h4
    nlinarith only [h4, show 0 ≤ (1 : ℝ) + ω + ω ^ 2 / 2 by positivity]
  have hm : Real.exp ω * Real.exp (-ω) = 1 := by rw [← Real.exp_add]; simp
  have hsq : (100 : ℝ) ≤ ω ^ 2 := by nlinarith only [hω]
  have hωe : ω * Real.exp (-ω) ≤ 6 / 100 :=
    ((le_div_iff₀ (sq_pos_of_pos hpos)).mpr (by nlinarith only [Real.exp_pos (-ω), hexp_ge, hm]))
      |>.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq)
  have he : Real.exp (-ω) ≤ 6 / 1000 :=
    ((le_div_iff₀ (pow_pos hpos 3)).mpr (by nlinarith only [Real.exp_pos (-ω), hexp_ge, hm]))
      |>.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hω, hsq]))
  simpa [div_eq_mul_inv, mul_comm] using ztpVar_ge_mul_of_num_le hpos (by linarith) (by norm_num)

/-! ### Exact centered moments, cumulant bounds, and 5th absolute moment -/

private lemma descFactorial_cast (k m : ℕ) :
    (k.descFactorial m : ℝ) = ∏ i ∈ Finset.range m, ((k : ℝ) - i) := by
  rcases le_or_gt m k with hmk | hkm
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi ↦ Nat.cast_sub (le_trans (Finset.mem_range.mp hi).le hmk)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkm, Nat.cast_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hkm) (sub_self (k : ℝ))).symm

private lemma integral_comb5 {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hi : ∀ m ≤ 5, Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) μ) (c0 c1 c2 c3 c4 c5 : ℝ) :
    ∫ k : ℕ, (c0 + c1 * (k : ℝ) + c2 * (k : ℝ) ^ 2 + c3 * (k : ℝ) ^ 3 +
        c4 * (k : ℝ) ^ 4 + c5 * (k : ℝ) ^ 5) ∂μ =
      c0 * μ.real Set.univ + c1 * ∫ k : ℕ, (k : ℝ) ∂μ + c2 * ∫ k : ℕ, (k : ℝ) ^ 2 ∂μ +
        c3 * ∫ k : ℕ, (k : ℝ) ^ 3 ∂μ + c4 * ∫ k : ℕ, (k : ℝ) ^ 4 ∂μ +
        c5 * ∫ k : ℕ, (k : ℝ) ^ 5 ∂μ := by
  have h1 : Integrable (fun k : ℕ ↦ c1 * (k : ℝ)) μ := by
    simpa only [pow_one] using (hi 1 (by omega)).const_mul c1
  have h2 := (hi 2 (by omega)).const_mul c2; have h3 := (hi 3 (by omega)).const_mul c3
  have h4 := (hi 4 (by omega)).const_mul c4; have h5 := (hi 5 (by omega)).const_mul c5
  rw [integral_add (integrable_add_fun (integrable_add_fun (integrable_add_fun
        (integrable_add_fun (integrable_const c0) h1) h2) h3) h4) h5,
    integral_add (integrable_add_fun (integrable_add_fun (integrable_add_fun
        (integrable_const c0) h1) h2) h3) h4,
    integral_add (integrable_add_fun (integrable_add_fun (integrable_const c0) h1) h2) h3,
    integral_add (integrable_add_fun (integrable_const c0) h1) h2,
    integral_add (integrable_const c0) h1, integral_const, smul_eq_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]; ring

private lemma integral_desc_comb5 {r : ℝ≥0} (hr : r ≠ 0) (c1 c2 c3 c4 c5 : ℝ) :
    ∫ k : ℕ, (c1 * (k.descFactorial 1 : ℝ) + c2 * (k.descFactorial 2 : ℝ) +
        c3 * (k.descFactorial 3 : ℝ) + c4 * (k.descFactorial 4 : ℝ) +
        c5 * (k.descFactorial 5 : ℝ)) ∂(ztPoissonMeasure r) =
      ztpMean (r : ℝ) *
        (c1 + c2 * (r : ℝ) + c3 * (r : ℝ) ^ 2 + c4 * (r : ℝ) ^ 3 + c5 * (r : ℝ) ^ 4) := by
  have hi := fun m c ↦ (integral_descFactorial_integrable r m).const_mul c
  have hm := fun m (hm1 : 1 ≤ m) ↦ integral_descFactorial_ztPoissonMeasure hr hm1
  rw [integral_add (integrable_add_fun (integrable_add_fun (integrable_add_fun (hi 1 c1)
        (hi 2 c2)) (hi 3 c3)) (hi 4 c4)) (hi 5 c5),
    integral_add (integrable_add_fun (integrable_add_fun (hi 1 c1) (hi 2 c2)) (hi 3 c3))
      (hi 4 c4),
    integral_add (integrable_add_fun (hi 1 c1) (hi 2 c2)) (hi 3 c3),
    integral_add (hi 1 c1) (hi 2 c2), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
    hm 4 (by omega), hm 5 (by omega)]; ring

/-- Exact polynomial formulas for the first five centered moments (and fourth cumulant
`μ₄ - 3 v ^ 2`) of `ztPoissonMeasure r` (`r ≠ 0`). -/
theorem ztp_centered_moments_eval {r : ℝ≥0} (hr : r ≠ 0) :
    let μ := ztpMean (r : ℝ); let ω := (r : ℝ); let d := ω - μ
    (∫ k : ℕ, ((k : ℝ) - μ) ∂(ztPoissonMeasure r) = 0) ∧
      (∫ k : ℕ, ((k : ℝ) - μ) ^ 2 ∂(ztPoissonMeasure r) = ztpVar ω) ∧
      (∫ k : ℕ, ((k : ℝ) - μ) ^ 3 ∂(ztPoissonMeasure r) =
        μ * (2 * d ^ 2 + 3 * d + 1 - ω * d)) ∧
      (∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ztPoissonMeasure r) - 3 * (ztpVar ω) ^ 2 =
        μ * (μ ^ 2 * d - 6 * μ * d - 4 * μ * d ^ 2 + d ^ 3 + 6 * d ^ 2 + 7 * d + 1)) ∧
      (∫ k : ℕ, ((k : ℝ) - μ) ^ 5 ∂(ztPoissonMeasure r) =
        d ^ 4 * μ + d ^ 3 * (-μ ^ 2 + 10 * μ) + d ^ 2 * (μ ^ 3 + 25 * μ) +
          d * (-μ ^ 4 + 15 * μ ^ 2 + 15 * μ) + 10 * μ ^ 2 + μ) := by
  dsimp only; set μ := ztpMean (r : ℝ); set ω := (r : ℝ)
  have h1 := integral_natCast_ztPoissonMeasure r
  have h2 := integral_natCast_sq_ztPoissonMeasure r
  have hpow : ∀ k : ℕ, ((k : ℝ) ^ 3 = 1 * (k.descFactorial 1 : ℝ) + 3 * (k.descFactorial 2 : ℝ) +
        1 * (k.descFactorial 3 : ℝ) + 0 * (k.descFactorial 4 : ℝ) + 0 * (k.descFactorial 5 : ℝ)) ∧
      ((k : ℝ) ^ 4 = 1 * (k.descFactorial 1 : ℝ) + 7 * (k.descFactorial 2 : ℝ) +
        6 * (k.descFactorial 3 : ℝ) + 1 * (k.descFactorial 4 : ℝ) + 0 * (k.descFactorial 5 : ℝ)) ∧
      ((k : ℝ) ^ 5 = 1 * (k.descFactorial 1 : ℝ) + 15 * (k.descFactorial 2 : ℝ) +
        25 * (k.descFactorial 3 : ℝ) + 10 * (k.descFactorial 4 : ℝ) +
        1 * (k.descFactorial 5 : ℝ)) := fun k ↦ by
    simp only [descFactorial_cast, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
      one_mul, Nat.cast_zero, sub_zero, Nat.cast_ofNat]; exact ⟨by ring, by ring, by ring⟩
  have h3 : ∫ k : ℕ, (k : ℝ) ^ 3 ∂(ztPoissonMeasure r) = μ * (ω ^ 2 + 3 * ω + 1) := by
    simp_rw [(hpow _).1]; rw [integral_desc_comb5 hr]; ring
  have h4 : ∫ k : ℕ, (k : ℝ) ^ 4 ∂(ztPoissonMeasure r) =
      μ * (ω ^ 3 + 6 * ω ^ 2 + 7 * ω + 1) := by
    simp_rw [(hpow _).2.1]; rw [integral_desc_comb5 hr]; ring
  have h5 : ∫ k : ℕ, (k : ℝ) ^ 5 ∂(ztPoissonMeasure r) =
      μ * (ω ^ 4 + 10 * ω ^ 3 + 25 * ω ^ 2 + 15 * ω + 1) := by
    simp_rw [(hpow _).2.2]; rw [integral_desc_comb5 hr]; ring
  have hv : ztpVar ω = μ * (1 + ω - μ) := by
    have h := ztpVar_add_ztpMean_sq r.coe_nonneg
    change ztpVar ω + μ ^ 2 = μ * (ω + 1) at h; linarith
  have hi : ∀ m ≤ 5, Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (ztPoissonMeasure r) :=
    fun m _ ↦ integrable_natCast_pow_ztPoissonMeasure r m
  have hu : (ztPoissonMeasure r).real Set.univ = 1 := probReal_univ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun k : ℕ ↦ (k : ℝ) - μ) = fun k : ℕ ↦ (-μ) + 1 * (k : ℝ) + 0 * (k : ℝ) ^ 2 +
        0 * (k : ℝ) ^ 3 + 0 * (k : ℝ) ^ 4 + 0 * (k : ℝ) ^ 5 by ext; ring,
      integral_comb5 hi, hu, h1]; ring
  · rw [show (fun k : ℕ ↦ ((k : ℝ) - μ) ^ 2) = fun k : ℕ ↦ μ ^ 2 + (-2 * μ) * (k : ℝ) +
        1 * (k : ℝ) ^ 2 + 0 * (k : ℝ) ^ 3 + 0 * (k : ℝ) ^ 4 + 0 * (k : ℝ) ^ 5 by ext; ring,
      integral_comb5 hi, hu, h1, h2, hv]; ring
  · rw [show (fun k : ℕ ↦ ((k : ℝ) - μ) ^ 3) = fun k : ℕ ↦ (-μ ^ 3) + (3 * μ ^ 2) * (k : ℝ) +
        (-3 * μ) * (k : ℝ) ^ 2 + 1 * (k : ℝ) ^ 3 + 0 * (k : ℝ) ^ 4 + 0 * (k : ℝ) ^ 5 by
        ext; ring, integral_comb5 hi, hu, h1, h2, h3]; ring
  · rw [show (fun k : ℕ ↦ ((k : ℝ) - μ) ^ 4) = fun k : ℕ ↦ μ ^ 4 + (-4 * μ ^ 3) * (k : ℝ) +
        (6 * μ ^ 2) * (k : ℝ) ^ 2 + (-4 * μ) * (k : ℝ) ^ 3 + 1 * (k : ℝ) ^ 4 +
        0 * (k : ℝ) ^ 5 by ext; ring, integral_comb5 hi, hu, h1, h2, h3, h4, hv]; ring
  · rw [show (fun k : ℕ ↦ ((k : ℝ) - μ) ^ 5) = fun k : ℕ ↦ (-μ ^ 5) + (5 * μ ^ 4) * (k : ℝ) +
        (-10 * μ ^ 3) * (k : ℝ) ^ 2 + (10 * μ ^ 2) * (k : ℝ) ^ 3 + (-5 * μ) * (k : ℝ) ^ 4 +
        1 * (k : ℝ) ^ 5 by ext; ring, integral_comb5 hi, hu, h1, h2, h3, h4, h5]; ring

/-- Uniform cumulant bounds `|κ₃| ≤ 17 * ztpVar r` and `|κ₄| ≤ 640 * ztpVar r` for `r ≠ 0`. -/
theorem ztp_kappa3_kappa4_bounds {r : ℝ≥0} (hr : r ≠ 0) :
    let μ := ztpMean (r : ℝ); let v := ztpVar (r : ℝ)
    |∫ k : ℕ, ((k : ℝ) - μ) ^ 3 ∂(ztPoissonMeasure r)| ≤ 17 * v ∧
      |∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ztPoissonMeasure r) - 3 * v ^ 2| ≤ 640 * v := by
  dsimp only; set μ := ztpMean (r : ℝ); set ω := (r : ℝ)
  set v := ztpVar ω; set d := ω - μ
  have hω_pos : 0 < ω := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hμ_ge := self_le_ztpMean hω_pos.le
  have hμ_le := ztpMean_le_add_one hω_pos.le
  have hμ_nn : 0 ≤ μ := (ztpMean_pos _).le
  have hv_eq : v = μ * (1 + d) := by
    have h := ztpVar_add_ztpMean_sq hω_pos.le
    change v + μ ^ 2 = μ * (ω + 1) at h; dsimp only [d]; linarith
  have hv_ge6 := ztpVar_ge_sixth hω_pos
  have hd_lo : -1 ≤ d := by dsimp only [d]; linarith
  have hd_hi : d ≤ 0 := by dsimp only [d]; linarith
  have h1d_nn : 0 ≤ 1 + d := by linarith
  have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
  have hωd_eq : -ω * d = ω ^ 2 / (Real.exp ω - 1) := by
    have hμ_eq : μ = ω / (1 - Real.exp (-ω)) := ztpMean_of_pos hω_pos
    dsimp only [d]; rw [hμ_eq, Real.exp_neg]; field_simp [hden_pos.ne', (Real.exp_pos ω).ne']; ring
  have hωd_le2 : -ω * d ≤ 2 := by
    rw [hωd_eq, div_le_iff₀ hden_pos]
    have h3 := Real.sum_le_exp_of_nonneg hω_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h3; nlinarith only [hω_pos, h3]
  obtain ⟨_, _, hk3, hk4, _⟩ := ztp_centered_moments_eval hr
  constructor
  · rw [hk3, abs_mul, abs_of_nonneg hμ_nn,
      show 2 * d ^ 2 + 3 * d + 1 - ω * d = (1 + d) * (1 + 2 * d) - ω * d by ring]
    have h1d_part : |(1 + d) * (1 + 2 * d)| ≤ 1 + d := by
      rw [abs_mul, abs_of_nonneg h1d_nn]
      exact mul_le_of_le_one_right h1d_nn (abs_le.mpr ⟨by linarith, by linarith⟩)
    have habs : |-(ω * d)| = -ω * d :=
      (abs_of_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hω_pos.le hd_hi))).trans
        (by ring)
    have htri : |(1 + d) * (1 + 2 * d) - ω * d| ≤ 1 + d + (-ω * d) := by
      rw [sub_eq_add_neg]; linarith [abs_add_le ((1 + d) * (1 + 2 * d)) (-(ω * d))]
    by_cases hω1 : ω ≤ 1
    · calc μ * |(1 + d) * (1 + 2 * d) - ω * d| ≤ μ * (1 + d + ω) :=
            mul_le_mul_of_nonneg_left (htri.trans (by nlinarith only [hω_pos, hd_lo, hd_hi])) hμ_nn
        _ = v + μ * ω := by rw [hv_eq]; ring
        _ ≤ v + 2 * ω := by gcongr; linarith
        _ ≤ 17 * v := by linarith
    · push Not at hω1; have hv_ge4 := ztpVar_ge_quarter_of_one_le hω1.le
      calc μ * |(1 + d) * (1 + 2 * d) - ω * d| ≤ μ * (1 + d + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hμ_nn
        _ = v + 2 * μ := by rw [hv_eq]; ring
        _ ≤ 17 * v := by linarith
  · rw [hk4, abs_mul, abs_of_nonneg hμ_nn]
    set P : ℝ := μ ^ 2 * d - 6 * μ * d - 4 * μ * d ^ 2 + d ^ 3 + 6 * d ^ 2 + 7 * d + 1
    by_cases hω1 : ω ≤ 1
    · set ε := μ - 1; set α := 1 + d
      have hε_nn : 0 ≤ ε := by dsimp only [ε]; linarith [one_le_ztpMean hω_pos.le]
      have hε_le : ε ≤ ω := by dsimp only [ε]; linarith
      have hα_le : α ≤ ω := by dsimp only [α, d]; linarith
      have hP_exp : P = α - ε ^ 2 - α ^ 2 + 4 * ε * α + ε ^ 2 * α - 4 * ε * α ^ 2 + α ^ 3 := by
        dsimp only [P]; rw [show μ = 1 + ε by dsimp only [ε]; ring,
          show d = α - 1 by dsimp only [α]; ring]; ring
      have hP_abs : |P| ≤ α + ε ^ 2 + α ^ 2 + 4 * ε * α + ε ^ 2 * α + 4 * ε * α ^ 2 + α ^ 3 := by
        rw [hP_exp]; exact abs_le.mpr ⟨by nlinarith only [hε_nn, h1d_nn, sq_nonneg ε, sq_nonneg α],
          by nlinarith only [hε_nn, h1d_nn, sq_nonneg ε, sq_nonneg α]⟩
      have hP_le : |P| ≤ 13 * ω := by
        nlinarith only [hP_abs, hα_le, hε_nn, hε_le, h1d_nn, hω1,
          show ε ^ 2 ≤ ω by nlinarith only [hε_nn, hε_le, hω1],
          show α ^ 2 ≤ ω by nlinarith only [h1d_nn, hα_le, hω1],
          show ε * α ≤ ω by nlinarith only [hε_nn, hε_le, h1d_nn, hα_le, hω1]]
      calc μ * |P| ≤ 2 * (13 * ω) := mul_le_mul (by linarith) hP_le (abs_nonneg _) (by positivity)
        _ ≤ 640 * v := by linarith
    · push Not at hω1; have hv_ge4 := ztpVar_ge_quarter_of_one_le hω1.le
      have h1d_ge : 1 / 8 ≤ 1 + d := by
        rw [show 1 + d = v / μ by rw [hv_eq, mul_div_cancel_left₀ _ (by linarith)],
          le_div_iff₀ (by linarith)]; linarith
      have hcube : ω ^ 3 / 6 ≤ Real.exp ω - 1 := by
        have h4 := Real.sum_le_exp_of_nonneg hω_pos.le 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h4
        rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h4
        linarith [show 0 ≤ ω + ω ^ 2 / 2 by positivity]
      have hneg_d : -d = ω / (Real.exp ω - 1) :=
        mul_left_cancel₀ hω_pos.ne' (by rw [mul_neg, ← neg_mul, hωd_eq]; ring)
      have hμ2d : -24 ≤ μ ^ 2 * d ∧ μ ^ 2 * d ≤ 0 := by
        have h1 : ω ^ 3 / (Real.exp ω - 1) ≤ 6 := by rw [div_le_iff₀ hden_pos]; linarith
        have hμ2 : μ ^ 2 ≤ 4 * ω ^ 2 := by nlinarith only [hμ_ge, hμ_le, hω1]
        have hle : μ ^ 2 * (-d) ≤ 24 := calc
          μ ^ 2 * (-d) ≤ (4 * ω ^ 2) * (ω / (Real.exp ω - 1)) := by
            rw [hneg_d]; exact mul_le_mul_of_nonneg_right hμ2 (by positivity)
          _ = 4 * (ω ^ 3 / (Real.exp ω - 1)) := by ring
          _ ≤ 24 := by linarith
        exact ⟨by linarith, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) hd_hi⟩
      have hμd : -4 ≤ μ * d ∧ μ * d ≤ 0 :=
        ⟨by nlinarith only [hμ_ge, hμ_le, hω1, hωd_le2, hd_hi],
         mul_nonpos_of_nonneg_of_nonpos hμ_nn hd_hi⟩
      have hd2 : 0 ≤ d ^ 2 ∧ d ^ 2 ≤ 1 := ⟨sq_nonneg d, by nlinarith only [hd_lo, hd_hi]⟩
      have hd3 : -1 ≤ d ^ 3 ∧ d ^ 3 ≤ 0 := by
        rw [show d ^ 3 = d ^ 2 * d by ring]
        exact ⟨by nlinarith only [hd2, hd_lo, hd_hi], mul_nonpos_of_nonneg_of_nonpos hd2.1 hd_hi⟩
      have hμd2 : 0 ≤ μ * d ^ 2 ∧ μ * d ^ 2 ≤ 4 :=
        ⟨mul_nonneg hμ_nn hd2.1, by nlinarith only [hμd, hd_lo, hd_hi]⟩
      have hP_le : |P| ≤ 79 := abs_le.mpr ⟨by dsimp only [P]; linarith, by dsimp only [P]; linarith⟩
      calc μ * |P| ≤ μ * 79 := mul_le_mul_of_nonneg_left hP_le hμ_nn
        _ ≤ μ * (640 * (1 + d)) := mul_le_mul_of_nonneg_left (by linarith) hμ_nn
        _ = 640 * v := by rw [hv_eq]; ring

/-- Uniform fifth absolute centered moment bounds for `ztPoissonMeasure r` (`r ≠ 0`). -/
theorem ztp_fifth_abs_moment_le {r : ℝ≥0} (hr : r ≠ 0) :
    let μ := ztpMean (r : ℝ); let v := ztpVar (r : ℝ)
    ((r : ℝ) ≤ 1 →
      ∫ k : ℕ, |((k : ℝ) - μ)| ^ 5 ∂(ztPoissonMeasure r) ≤ 1230 * v) ∧
    (1 ≤ (r : ℝ) →
      ∫ k : ℕ, |((k : ℝ) - μ)| ^ 5 ∂(ztPoissonMeasure r) ≤ 300000 * v ^ 3) := by
  dsimp only; set μ := ztpMean (r : ℝ); set ω := (r : ℝ); set v := ztpVar ω
  have hω_pos : 0 < ω := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hμ_ge := self_le_ztpMean hω_pos.le
  have hμ_ge1 := one_le_ztpMean hω_pos.le
  have hμ_le := ztpMean_le_add_one hω_pos.le
  have hi5 : Integrable (fun k : ℕ ↦ |(k : ℝ) - μ| ^ 5) (ztPoissonMeasure r) :=
    (integrable_add_fun (integrable_ztPoissonMeasure_sub_mean_pow r 6) (integrable_const 1)).mono'
      (Measurable.of_discrete).aestronglyMeasurable (ae_of_all _ fun k ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        change |(k : ℝ) - μ| ^ 5 ≤ ((k : ℝ) - μ) ^ 6 + 1
        have hsq6 : ((k : ℝ) - μ) ^ 6 = |(k : ℝ) - μ| ^ 6 := by
          rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
        by_cases h : |(k : ℝ) - μ| ≤ 1
        · exact (pow_le_one₀ (abs_nonneg _) h).trans (by linarith [sq_nonneg (((k : ℝ) - μ) ^ 3)])
        · push Not at h; rw [hsq6, pow_succ]
          linarith [le_mul_of_one_le_right (pow_nonneg (abs_nonneg ((k : ℝ) - μ)) 5) h.le])
  constructor
  · intro hω1; have hv_ge6 := ztpVar_ge_sixth hω_pos
    have hae : (fun k : ℕ ↦ |(k : ℝ) - μ| ^ 5) ≤ᵐ[ztPoissonMeasure r]
        (fun k : ℕ ↦ ω + 2 * ((k : ℝ) ^ 5 - (k : ℝ))) :=
      ae_iff.mpr (measure_mono_null (fun k hk ↦ by
        simp only [Set.mem_singleton_iff]; by_contra hk0; apply hk
        rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hk0) with rfl | hk2
        · have hω5 : ω ^ 5 ≤ ω := (show ω ^ 5 = ω * ω ^ 4 by ring) ▸
            mul_le_of_le_one_right hω_pos.le (pow_le_one₀ hω_pos.le hω1)
          simp only [Nat.cast_one, one_pow, sub_self, mul_zero, add_zero]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 5).trans
            hω5
        · have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hp5 : |(k : ℝ) - μ| ^ 5 ≤ (k : ℝ) ^ 5 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 5
          have hk2_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkr]
          have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith only [hk2_sq]
          linarith [show (k : ℝ) ^ 5 ≤ 2 * ((k : ℝ) ^ 5 - (k : ℝ)) by nlinarith only [hkr, hk4]])
        (ztPoissonMeasure_singleton_zero r))
    have hi_sub := integrable_sub_fun (integrable_natCast_pow_ztPoissonMeasure r 5)
      (by simpa only [pow_one] using integrable_natCast_pow_ztPoissonMeasure r 1)
    have hmono := integral_mono_ae hi5 (integrable_add_fun (integrable_const ω)
      (hi_sub.const_mul 2)) hae
    have hpow5 : ∀ k : ℕ, (k : ℝ) ^ 5 = 1 * (k.descFactorial 1 : ℝ) +
        15 * (k.descFactorial 2 : ℝ) + 25 * (k.descFactorial 3 : ℝ) +
        10 * (k.descFactorial 4 : ℝ) + 1 * (k.descFactorial 5 : ℝ) := fun k ↦ by
      simp only [descFactorial_cast, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
        one_mul, Nat.cast_zero, sub_zero, Nat.cast_ofNat]; ring
    have h5 : ∫ k : ℕ, (k : ℝ) ^ 5 ∂(ztPoissonMeasure r) =
        μ * (ω ^ 4 + 10 * ω ^ 3 + 25 * ω ^ 2 + 15 * ω + 1) := by
      simp_rw [hpow5]; rw [integral_desc_comb5 hr]; ring
    rw [integral_add (integrable_const ω) (hi_sub.const_mul 2), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, integral_sub
        (integrable_natCast_pow_ztPoissonMeasure r 5)
        (by simpa only [pow_one] using integrable_natCast_pow_ztPoissonMeasure r 1),
      h5, integral_natCast_ztPoissonMeasure r] at hmono
    have hω2 : ω ^ 2 ≤ ω := by nlinarith only [hω_pos, hω1]
    have hω3 : ω ^ 3 ≤ ω := by nlinarith only [hω_pos, hω1, hω2]
    have hω4 : ω ^ 4 ≤ ω := by nlinarith only [hω_pos, hω1, hω3]
    have hmul : μ * (ω ^ 4 + 10 * ω ^ 3 + 25 * ω ^ 2 + 15 * ω) ≤ 2 * (51 * ω) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith
  · intro hω1; have hv_ge4 := ztpVar_ge_quarter_of_one_le hω1
    have hpt : ∀ k : ℕ, |(k : ℝ) - μ| ^ 5 ≤ ((k : ℝ) - μ) ^ 5 + 2 * μ * ((k : ℝ) - μ) ^ 4 :=
      fun k ↦ by
        have hkm : |(k : ℝ) - μ| ≤ ((k : ℝ) - μ) + 2 * μ := by
          rcases le_total μ (k : ℝ) with h | h
          · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith [Nat.cast_nonneg (α := ℝ) k]
        calc |(k : ℝ) - μ| ^ 5 = |(k : ℝ) - μ| * ((k : ℝ) - μ) ^ 4 := by
              rw [show ((k : ℝ) - μ) ^ 4 = |(k : ℝ) - μ| ^ 4 by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]; ring
          _ ≤ (((k : ℝ) - μ) + 2 * μ) * ((k : ℝ) - μ) ^ 4 :=
              mul_le_mul_of_nonneg_right hkm (by positivity)
          _ = ((k : ℝ) - μ) ^ 5 + 2 * μ * ((k : ℝ) - μ) ^ 4 := by ring
    have hi4 := integrable_ztPoissonMeasure_sub_mean_pow r 4
    have hi_s5 := integrable_ztPoissonMeasure_sub_mean_pow r 5
    have hmono := integral_mono hi5 (integrable_add_fun hi_s5 (hi4.const_mul (2 * μ))) hpt
    rw [integral_add hi_s5 (hi4.const_mul (2 * μ)), integral_const_mul] at hmono
    obtain ⟨_, _, _, _, hk5_eq⟩ := ztp_centered_moments_eval hr
    have h4_bd : ∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ztPoissonMeasure r) ≤ 3 * v ^ 2 + 640 * v := by
      linarith [(abs_le.mp (ztp_kappa3_kappa4_bounds hr).2).2]
    set d := ω - μ; have hd_lo : -1 ≤ d := by dsimp only [d]; linarith
    have hd_hi : d ≤ 0 := by dsimp only [d]; linarith
    have hd2 : d ^ 2 ≤ 1 := by nlinarith only [hd_lo, hd_hi]
    have hd4 : d ^ 4 ≤ 1 := (show d ^ 4 = (d ^ 2) ^ 2 by ring) ▸ pow_le_one₀ (sq_nonneg d) hd2
    have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
    have hneg_d : -d = ω / (Real.exp ω - 1) := by
      have hμ_eq : μ = ω / (1 - Real.exp (-ω)) := ztpMean_of_pos hω_pos
      dsimp only [d]; rw [hμ_eq, Real.exp_neg]
      field_simp [hden_pos.ne', (Real.exp_pos ω).ne']; ring
    have hsum6 : ω ^ 4 / 24 + ω ^ 5 / 120 ≤ Real.exp ω - 1 := by
      have h6 := Real.sum_le_exp_of_nonneg hω_pos.le 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
        Nat.cast_ofNat, div_one] at h6
      norm_num [Nat.factorial] at h6; linarith [show 0 ≤ ω + ω ^ 2 / 2 + ω ^ 3 / 6 by positivity]
    have hdiv4 : (-d) * ω ^ 3 ≤ 24 := by
      rw [hneg_d, show ω / (Real.exp ω - 1) * ω ^ 3 = ω ^ 4 / (Real.exp ω - 1) by ring,
        div_le_iff₀ hden_pos]; linarith [show 0 ≤ ω ^ 5 / 120 by positivity]
    have hdiv5 : (-d) * ω ^ 4 ≤ 120 := by
      rw [hneg_d, show ω / (Real.exp ω - 1) * ω ^ 4 = ω ^ 5 / (Real.exp ω - 1) by ring,
        div_le_iff₀ hden_pos]; linarith [show 0 ≤ ω ^ 4 / 24 by positivity]
    have hμ_2ω : μ ≤ 2 * ω := by linarith
    have hμ2 : μ ^ 2 ≤ 4 * ω ^ 2 := by nlinarith only [hμ_ge, hμ_2ω]
    have hμ3 : μ ^ 3 ≤ 8 * ω ^ 3 := by nlinarith only [hμ2, hμ_ge, hμ_2ω]
    have hμ4 : μ ^ 4 ≤ 16 * ω ^ 4 := by
      calc μ ^ 4 = μ ^ 3 * μ := by ring
        _ ≤ (8 * ω ^ 3) * (2 * ω) := mul_le_mul hμ3 hμ_2ω (by positivity) (by positivity)
        _ = 16 * ω ^ 4 := by ring
    have ht1 : d ^ 4 * μ ≤ 2 * ω := by nlinarith only [hd4, hμ_2ω, hμ_ge1]
    have ht2 : d ^ 3 * (-μ ^ 2 + 10 * μ) ≤ μ ^ 2 := by
      have hd3_neg : d ^ 3 ≤ 0 := (show d ^ 3 = d ^ 2 * d by ring) ▸
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hd_hi
      have hd3_lo : -1 ≤ d ^ 3 := by
        rw [show d ^ 3 = d ^ 2 * d by ring]; nlinarith only [hd2, hd_lo, hd_hi]
      nlinarith only [hd3_neg, hd3_lo, hμ_ge1]
    have ht3 : d ^ 2 * (μ ^ 3 + 25 * μ) ≤ 192 + 50 * ω := by
      have h1 : d ^ 2 * μ ^ 3 ≤ (-d) * (8 * ω ^ 3) :=
        mul_le_mul (by nlinarith only [hd_lo, hd_hi]) hμ3 (by positivity) (by linarith)
      have h5 : d ^ 2 * (25 * μ) ≤ 50 * ω := by nlinarith only [hd2, hμ_2ω, hμ_ge1]
      linarith
    have ht4 : d * (-μ ^ 4 + 15 * μ ^ 2 + 15 * μ) ≤ 1920 := by
      have h1 : (-d) * μ ^ 4 ≤ (-d) * (16 * ω ^ 4) := mul_le_mul_of_nonneg_left hμ4 (by linarith)
      have hpos : 0 ≤ (-d) * (15 * μ ^ 2 + 15 * μ) := mul_nonneg (by linarith) (by positivity)
      linarith [show d * (-μ ^ 4 + 15 * μ ^ 2 + 15 * μ) =
        (-d) * μ ^ 4 - (-d) * (15 * μ ^ 2 + 15 * μ) by ring]
    have h5_bd : ∫ k : ℕ, ((k : ℝ) - μ) ^ 5 ∂(ztPoissonMeasure r) ≤
        44 * ω ^ 2 + 54 * ω + 2112 := by
      rw [hk5_eq]; dsimp only [μ] at ht1 ht2 ht3 ht4 hμ2 hμ_2ω ⊢; linarith
    have hv_ge_q : 1 / 4 ≤ v := by linarith
    have hω_4v : ω ≤ 4 * v := by linarith
    have h1_4v : 1 ≤ 4 * v := by linarith
    have hω_sq : ω ^ 2 ≤ 16 * v ^ 2 := by nlinarith only [hω_pos, hω_4v]
    have h1_16v2 : 1 ≤ 16 * v ^ 2 := by nlinarith only [h1_4v]
    have hω2_v3 : ω ^ 2 ≤ 64 * v ^ 3 := by nlinarith only [hω_sq, h1_4v, sq_nonneg v]
    have hω1_v3 : ω ≤ 64 * v ^ 3 := by nlinarith only [hω_4v, h1_16v2, hω_pos]
    have h1_v3 : 1 ≤ 64 * v ^ 3 := by nlinarith only [h1_4v, h1_16v2]
    have hv_v3 : v ≤ 16 * v ^ 3 := by nlinarith only [hv_ge_q, h1_16v2]
    have hv2_v3 : v ^ 2 ≤ 4 * v ^ 3 := by nlinarith only [hv_ge_q]
    have hprod4 : 2 * μ * ∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ztPoissonMeasure r) ≤
        2 * (8 * v) * (3 * v ^ 2 + 640 * v) :=
      mul_le_mul (by linarith) h4_bd (integral_nonneg fun k ↦ by positivity) (by positivity)
    linarith

/-! ### Trigonometric Taylor helpers and uniform sub-Gaussian ZTP Fourier bound -/

private lemma norm_exp_I_mul_sub_sum_le (u : ℝ) (m : ℕ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) -
        ∑ j ∈ Finset.range m, ((u : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)‖ ≤
      |u| ^ m / (m.factorial : ℝ) := by
  let R : ℕ → ℝ → ℂ := fun n t ↦ Complex.exp ((t : ℂ) * Complex.I) -
    ∑ j ∈ Finset.range n, ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)
  have hnonneg : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ‖R n t‖ ≤ t ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero => intro t _; dsimp only [R]; simp [Complex.norm_exp_ofReal_mul_I]
    | succ n ih =>
      intro t ht
      have h0 : R (n + 1) 0 = 0 := by
        dsimp only [R]; rw [Finset.sum_range_succ']; simp [Complex.ofReal_zero]
      have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ R (n + 1) x) (Complex.I * R n s) s := fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I s := by
          simpa using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I)
        have hterm : ∀ j ∈ Finset.range (n + 1), HasDerivAt (fun x : ℝ ↦
            ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
            (if j = 0 then 0 else Complex.I *
              (((s : ℂ) * Complex.I) ^ (j - 1) / ((j - 1).factorial : ℂ))) s := fun j _ ↦ by
          cases j with
          | zero => simpa using hasDerivAt_const s (1 : ℂ)
          | succ j =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            refine ((hlin.pow (j + 1)).div_const _).congr_deriv ?_
            rw [Nat.factorial_succ]; push_cast
            field_simp [(by exact_mod_cast Nat.succ_ne_zero j : ((j : ℂ) + 1) ≠ 0)]
        have hsum : HasDerivAt (fun x : ℝ ↦
            ∑ j ∈ Finset.range (n + 1), ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
            (Complex.I * ∑ j ∈ Finset.range n,
              ((s : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) s := by
          refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
          rw [Finset.sum_range_succ']; simp [Finset.mul_sum]
        exact (hlin.cexp.sub hsum).congr_deriv (by dsimp only [R]; ring)
      have hint : ∫ s in (0 : ℝ)..t, Complex.I * R n s = R (n + 1) t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          ((by dsimp only [R]; fun_prop : Continuous fun s : ℝ ↦ Complex.I * R n s)
            |>.intervalIntegrable 0 t), h0, sub_zero]
      calc ‖R (n + 1) t‖ = ‖∫ s in (0 : ℝ)..t, Complex.I * R n s‖ := by rw [hint]
        _ ≤ ∫ s in (0 : ℝ)..t, s ^ n / (n.factorial : ℝ) :=
            intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs ↦ by
              rw [norm_mul, Complex.norm_I, one_mul]; exact ih s hs.1.le)
              ((by fun_prop : Continuous fun s : ℝ ↦
                s ^ n / (n.factorial : ℝ)).intervalIntegrable 0 t)
        _ = t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n),
              sub_zero, Nat.factorial_succ]; push_cast
            field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n),
              Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rcases le_total 0 u with hu | hu
  · simpa [abs_of_nonneg hu] using hnonneg m u hu
  · have harg : starRingEnd ℂ (((-u : ℝ) : ℂ) * Complex.I) = (u : ℂ) * Complex.I := by simp
    have hconj : R m u = starRingEnd ℂ (R m (-u)) := by
      dsimp only [R]; rw [map_sub, ← Complex.exp_conj, harg, map_sum]
      simp only [map_div₀, map_pow, map_natCast, harg]
    calc ‖R m u‖ = ‖R m (-u)‖ := by rw [hconj, Complex.norm_conj]
      _ ≤ (-u) ^ m / (m.factorial : ℝ) := hnonneg m (-u) (neg_nonneg.mpr hu)
      _ = |u| ^ m / (m.factorial : ℝ) := by rw [abs_of_nonpos hu]

private lemma one_sub_cos_ge_sq_div_five {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    θ ^ 2 / 5 ≤ 1 - Real.cos θ := by
  have h := Real.cos_le_one_sub_mul_cos_sq hθ
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have hdiv : 1 / 5 ≤ 2 / Real.pi ^ 2 := (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right hdiv (sq_nonneg θ)]

private lemma cos_le_one_sub_sq_add_fourth (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h := (Complex.abs_re_le_norm _).trans (norm_exp_I_mul_sub_sum_le u 4)
  have hsum : (∑ j ∈ Finset.range 4, ((u : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) =
      (1 - u ^ 2 / 2 : ℝ) + ((u - u ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat]
    rw [show (Nat.factorial 3 : ℂ) = 6 by norm_num [Nat.factorial]]
    push_cast; rw [pow_succ _ 2, pow_two]; ring_nf; simp [Complex.I_sq]; ring
  rw [hsum] at h
  have hre : (Complex.exp ((u : ℂ) * Complex.I) -
      ((((1 - u ^ 2 / 2 : ℝ) : ℂ) + ((u - u ^ 3 / 6 : ℝ) : ℂ) * Complex.I))).re =
      Real.cos u - (1 - u ^ 2 / 2) := by
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one,
      sub_zero, add_zero]
  rw [hre, show |u| ^ 4 / ((4 : ℕ).factorial : ℝ) = u ^ 4 / 24 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs,
      show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]]; ring] at h
  linarith [(abs_le.mp h).2]

/-- Uniform sub-Gaussian Fourier bound `‖ztpCharFun r θ‖ ≤ exp (-ztpVar r * θ ^ 2 / 4000000)`
for all `r : ℝ≥0` and `|θ| ≤ π`. -/
theorem norm_ztpCharFun_le (r : ℝ≥0) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖ztpCharFun r θ‖ ≤ Real.exp (-(1 / 4000000 : ℝ) * ztpVar (r : ℝ) * θ ^ 2) := by
  by_cases hr : r = 0
  · subst hr; simp [Complex.norm_exp_ofReal_mul_I]
  set ω := (r : ℝ); set v := ztpVar ω
  have hω_pos : 0 < ω := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
  have hv_le := ztpVar_le_self hω_pos.le
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) (ztpVar_ge_sixth hω_pos)
  by_cases hω10 : ω ≤ 10
  · set p : ℕ → ℝ := fun k ↦ (ztPoissonMeasure r).real {k}
    have hp_nn : ∀ k, 0 ≤ p k := fun _ ↦ ENNReal.toReal_nonneg
    have hp0 : p 0 = 0 := ztPoissonMeasure_real_singleton_zero r
    have hsum_p : HasSum p 1 := by
      have hz0 : ztpCharFun r 0 = 1 := ztpCharFun_zero_right r
      refine (Complex.reCLM.hasSum (hz0 ▸ ztpCharFun_hasSum r 0)).congr_fun fun b ↦ ?_
      simp [p, Complex.reCLM_apply]
    have hts := ztpCharFun_hasSum r θ
    have hsplit := hts.summable.sum_add_tsum_nat_add 3; rw [hts.tsum_eq] at hsplit
    have hp_split := hsum_p.summable.sum_add_tsum_nat_add 3; rw [hsum_p.tsum_eq] at hp_split
    have htsum_tail : ∑' m : ℕ, p (m + 3) = 1 - (p 1 + p 2) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hp0]
        at hp_split; linarith
    have hnorm_tail : ‖∑' m : ℕ, ((p (m + 3) : ℂ) *
        Complex.exp (((m + 3 : ℕ) : ℂ) * θ * Complex.I))‖ ≤ 1 - (p 1 + p 2) := by
      refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff 3).mpr hts.summable).norm).trans_eq ?_
      refine (tsum_congr fun m ↦ ?_).trans htsum_tail
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn (m + 3)),
        show ((m + 3 : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
          ((((m + 3 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcf : ztpCharFun r θ = ((p 1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
          (p 2 : ℂ) * Complex.exp ((2 : ℂ) * θ * Complex.I)) +
          ∑' m : ℕ, ((p (m + 3) : ℂ) * Complex.exp (((m + 3 : ℕ) : ℂ) * θ * Complex.I)) := by
      dsimp only [p]; simpa [Finset.sum_range_succ, hp0] using hsplit.symm
    set z : ℂ := (p 1 : ℂ) + (p 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hpair : (p 1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (p 2 : ℂ) * Complex.exp ((2 : ℂ) * θ * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * z := by
      rw [show (2 : ℂ) * (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by ring,
        Complex.exp_add]; dsimp only [z]; ring
    have hz_sq : ‖z‖ ^ 2 = (p 1 + p 2) ^ 2 - 2 * p 1 * p 2 * (1 - Real.cos θ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : z.re = p 1 + p 2 * Real.cos θ := by simp [z, Complex.exp_ofReal_mul_I_re]
      have him : z.im = p 2 * Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
      rw [hre, him]
      calc _ = (p 1 + p 2) ^ 2 - 2 * p 1 * p 2 * (1 - Real.cos θ) +
              p 2 ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2 - 1) := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq, sub_self, mul_zero, add_zero]
    have hp1 : p 1 = ω / (Real.exp ω - 1) := by
      simpa [p] using ztPoissonMeasure_real_singleton_of_ne_zero hr one_ne_zero
    have hp2 : p 2 = ω ^ 2 / (2 * (Real.exp ω - 1)) := by
      have h2 := ztPoissonMeasure_real_singleton_of_ne_zero hr (by decide : 2 ≠ 0)
      dsimp only [p]; rw [h2]; norm_num [Nat.factorial]; ring
    set A : ℝ := p 1 + p 2; set B : ℝ := 2 * p 1 * p 2 * (1 - Real.cos θ)
    have hA_pos : 0 < A := by dsimp only [A]; rw [hp1, hp2]; positivity
    have hB_le : B ≤ A ^ 2 := by
      have hcos : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
      have h1 : B ≤ 4 * p 1 * p 2 :=
        (mul_le_mul_of_nonneg_left hcos (by positivity)).trans_eq (by ring)
      nlinarith only [h1, sq_nonneg (p 1 - p 2)]
    have hz_le : ‖z‖ ≤ A - B / (2 * A) := by
      have hA_sub : 0 ≤ A - B / (2 * A) := by
        rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith only [hB_le, hA_pos]
      refine (sq_le_sq₀ (norm_nonneg _) hA_sub).mp ?_; rw [hz_sq, sub_sq]
      nlinarith only [sq_nonneg (B / (2 * A)), show 2 * A * (B / (2 * A)) = B by
        field_simp [hA_pos.ne']]
    have htri : ‖ztpCharFun r θ‖ ≤ 1 - B / (2 * A) := by
      have hnp : ‖(p 1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
          (p 2 : ℂ) * Complex.exp ((2 : ℂ) * θ * Complex.I)‖ ≤ A - B / (2 * A) := by
        rw [hpair, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hz_le
      rw [hcf]; exact (norm_add_le _ _).trans (by linarith [hnp, hnorm_tail])
    have hexp10 : Real.exp ω - 1 ≤ ω * 59049 := by
      have hm : Real.exp ω * Real.exp (-ω) = 1 := by rw [← Real.exp_add]; simp
      have h1 : Real.exp ω - 1 ≤ ω * Real.exp ω := by
        nlinarith only [Real.exp_pos ω, Real.add_one_le_exp (-ω), hm]
      have hexp_le : Real.exp ω ≤ 59049 := by
        calc Real.exp ω ≤ Real.exp 10 := Real.exp_le_exp.mpr hω10
          _ = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 10
          _ = 59049 := by norm_num
      nlinarith only [hω_pos, h1, hexp_le]
    have hBA_ge : (1 / 4000000 : ℝ) * v * θ ^ 2 ≤ B / (2 * A) := by
      have hBA_eq : B / (2 * A) = ω ^ 2 * (1 - Real.cos θ) / ((Real.exp ω - 1) * (2 + ω)) := by
        dsimp only [A, B]; rw [hp1, hp2]
        field_simp [hden_pos.ne', hω_pos.ne', (by linarith : (2 : ℝ) + ω ≠ 0)]
      rw [hBA_eq, le_div_iff₀ (mul_pos hden_pos (by linarith))]
      have hden_le : (Real.exp ω - 1) * (2 + ω) ≤ ω * 708588 :=
        (mul_le_mul hexp10 (by linarith : 2 + ω ≤ 12) (by positivity) (by positivity)).trans_eq
          (by ring)
      calc (1 / 4000000 : ℝ) * v * θ ^ 2 * ((Real.exp ω - 1) * (2 + ω))
          ≤ (1 / 4000000 : ℝ) * ω * θ ^ 2 * (ω * 708588) := by gcongr
        _ ≤ ω ^ 2 * (θ ^ 2 / 5) := by nlinarith only [sq_nonneg ω, sq_nonneg θ]
        _ ≤ ω ^ 2 * (1 - Real.cos θ) :=
            mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq_div_five hθ) (sq_nonneg ω)
    exact (htri.trans (by linarith : 1 - B / (2 * A) ≤ 1 - (1 / 4000000 : ℝ) * v * θ ^ 2)).trans
      (by have := Real.add_one_le_exp (-(1 / 4000000 : ℝ) * v * θ ^ 2); linarith)
  · push Not at hω10; have hv5 : 5 ≤ v := by linarith [ztpVar_ge_half_of_ten_le hω10.le]
    by_cases hθ_sm : |θ| ≤ 1 / (8 * Real.sqrt v)
    · set μ := ztpMean (r : ℝ)
      set ψ₀ := Complex.exp (-((μ : ℂ) * θ * Complex.I)) * ztpCharFun r θ
      have hnorm_eq : ‖ztpCharFun r θ‖ = ‖ψ₀‖ := by
        dsimp only [ψ₀]; rw [norm_mul, show -((μ : ℂ) * (θ : ℂ) * Complex.I) =
            ((-(μ * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      obtain ⟨hre_eq, him_eq⟩ := ztpCharFun_centered_re_im r θ
      change ψ₀.re = _ at hre_eq; change ψ₀.im = _ at him_eq
      obtain ⟨hm1, hm2, _, _, _⟩ := ztp_centered_moments_eval hr
      obtain ⟨_, hk4_bd⟩ := ztp_kappa3_kappa4_bounds hr
      have h4_bd : ∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ztPoissonMeasure r) ≤ 131 * v ^ 2 := by
        have h1 := (abs_le.mp hk4_bd).2; nlinarith only [hv5, h1]
      have hvθ2 : v * θ ^ 2 ≤ 1 / 64 := by
        have hsq : θ ^ 2 ≤ (1 / (8 * Real.sqrt v)) ^ 2 := by
          rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) hθ_sm 2
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hv_pos.le] at hsq
        calc v * θ ^ 2 ≤ v * (1 / (8 ^ 2 * v)) := mul_le_mul_of_nonneg_left hsq hv_pos.le
          _ = 1 / 64 := by field_simp [hv_pos.ne']; norm_num
      have hi2 := integrable_ztPoissonMeasure_sub_mean_pow r 2
      have hi4 := integrable_ztPoissonMeasure_sub_mean_pow r 4
      have hcos_int : Integrable (fun k : ℕ ↦ Real.cos (((k : ℝ) - μ) * θ))
          (ztPoissonMeasure r) :=
        Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
          (ae_of_all _ fun k : ℕ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hre_hi : ψ₀.re ≤ 1 - (3 / 8 : ℝ) * v * θ ^ 2 := by
        have hmono := integral_mono hcos_int (integrable_add_fun
          (integrable_sub_fun (integrable_const 1) (hi2.const_mul (θ ^ 2 / 2)))
          (hi4.const_mul (θ ^ 4 / 24))) fun k ↦ by
            have hc := cos_le_one_sub_sq_add_fourth (((k : ℝ) - μ) * θ)
            linarith [show (((k : ℝ) - μ) * θ) ^ 2 / 2 = (θ ^ 2 / 2) * ((k : ℝ) - μ) ^ 2 by ring,
              show (((k : ℝ) - μ) * θ) ^ 4 / 24 = (θ ^ 4 / 24) * ((k : ℝ) - μ) ^ 4 by ring]
        rw [← hre_eq, integral_add (integrable_sub_fun (integrable_const 1)
          (hi2.const_mul (θ ^ 2 / 2))) (hi4.const_mul (θ ^ 4 / 24)),
          integral_sub (integrable_const 1) (hi2.const_mul (θ ^ 2 / 2)),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_const_mul, hm2] at hmono
        have h4t : (θ ^ 4 / 24) * ∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ztPoissonMeasure r) ≤
            (1 / 8 : ℝ) * (v * θ ^ 2) :=
          calc _ ≤ (θ ^ 4 / 24) * (131 * v ^ 2) := by gcongr
            _ = (131 / 24 : ℝ) * (v * θ ^ 2) * (v * θ ^ 2) := by ring
            _ ≤ (131 / 24 : ℝ) * (1 / 64) * (v * θ ^ 2) := by gcongr
            _ ≤ (1 / 8 : ℝ) * (v * θ ^ 2) := by nlinarith only [hv_pos, sq_nonneg θ]
        linarith
      have hre_lo : 0 ≤ ψ₀.re := by
        have hmono := integral_mono (integrable_sub_fun (integrable_const 1)
          (hi2.const_mul (θ ^ 2 / 2))) hcos_int fun k ↦ by
            have hc := Real.one_sub_sq_div_two_le_cos (x := ((k : ℝ) - μ) * θ)
            linarith [show (((k : ℝ) - μ) * θ) ^ 2 / 2 = (θ ^ 2 / 2) * ((k : ℝ) - μ) ^ 2 by ring]
        rw [integral_sub (integrable_const 1) (hi2.const_mul (θ ^ 2 / 2)), integral_const,
          probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hm2, ← hre_eq] at hmono
        linarith
      have him_abs : |ψ₀.im| ≤ 11 * v * Real.sqrt v * |θ| ^ 3 := by
        have h1i : Integrable (fun k : ℕ ↦ ((k : ℝ) - μ)) (ztPoissonMeasure r) :=
          (integrable_ztPoissonMeasure_sub_mean_pow r 1).congr (ae_of_all _ fun k ↦ by simp [μ])
        have hsin : Integrable (fun k : ℕ ↦ Real.sin (((k : ℝ) - μ) * θ)) (ztPoissonMeasure r) :=
          Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
            (ae_of_all _ fun k : ℕ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
        have him_sub : ψ₀.im = ∫ k : ℕ, (Real.sin (((k : ℝ) - μ) * θ) - ((k : ℝ) - μ) * θ)
            ∂(ztPoissonMeasure r) := by
          rw [integral_sub hsin (h1i.mul_const θ), ← him_eq, integral_mul_const, hm1, zero_mul,
            sub_zero]
        have hi3 : Integrable (fun k : ℕ ↦ |((k : ℝ) - μ)| ^ 3) (ztPoissonMeasure r) :=
          (integrable_add_fun hi2 hi4).mono' (Measurable.of_discrete).aestronglyMeasurable
            (ae_of_all _ fun k ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              nlinarith only [sq_nonneg (|(k : ℝ) - μ| - 1), sq_abs ((k : ℝ) - μ),
                show |(k : ℝ) - μ| ^ 4 = ((k : ℝ) - μ) ^ 4 by
                  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]])
        have h3_bd : ∫ k : ℕ, |(k : ℝ) - μ| ^ 3 ∂(ztPoissonMeasure r) ≤ 66 * v * Real.sqrt v := by
          have hmono3 := integral_mono (hi3.const_mul (2 * Real.sqrt v))
            (integrable_add_fun (hi2.const_mul v) hi4) fun k ↦ by
              have h0 : 0 ≤ ((k : ℝ) - μ) ^ 2 * (|(k : ℝ) - μ| - Real.sqrt v) ^ 2 := by positivity
              nlinarith only [h0, sq_abs ((k : ℝ) - μ), Real.sq_sqrt hv_pos.le]
          rw [integral_const_mul, integral_add (hi2.const_mul v) hi4, integral_const_mul, hm2]
            at hmono3
          have hsqrt_pos := Real.sqrt_pos.mpr hv_pos
          calc _ ≤ (v * v + 131 * v ^ 2) / (2 * Real.sqrt v) :=
                (le_div_iff₀' (by positivity : 0 < 2 * Real.sqrt v)).mpr (by linarith)
            _ = 66 * v * Real.sqrt v := by
                have := Real.mul_self_sqrt hv_pos.le; field_simp [hsqrt_pos.ne']; linarith
        calc |ψ₀.im| = ‖∫ k : ℕ, (Real.sin (((k : ℝ) - μ) * θ) - ((k : ℝ) - μ) * θ)
              ∂(ztPoissonMeasure r)‖ := by rw [him_sub, Real.norm_eq_abs]
          _ ≤ ∫ k : ℕ, (|θ| ^ 3 / 6) * |(k : ℝ) - μ| ^ 3 ∂(ztPoissonMeasure r) :=
              norm_integral_le_of_norm_le (hi3.const_mul _) (ae_of_all _ fun k ↦ by
                rw [Real.norm_eq_abs, abs_sub_comm]
                exact (Real.abs_sub_sin_le _).trans_eq (by rw [abs_mul, mul_pow]; ring))
          _ = (|θ| ^ 3 / 6) * ∫ k : ℕ, |(k : ℝ) - μ| ^ 3 ∂(ztPoissonMeasure r) :=
              integral_const_mul _ _
          _ ≤ (|θ| ^ 3 / 6) * (66 * v * Real.sqrt v) := by gcongr
          _ = 11 * v * Real.sqrt v * |θ| ^ 3 := by ring
      have hre_sq : ψ₀.re ^ 2 ≤ 1 - (3 / 4 : ℝ) * (v * θ ^ 2) + (9 / 64 : ℝ) * (v * θ ^ 2) ^ 2 :=
        (pow_le_pow_left₀ hre_lo (by linarith : ψ₀.re ≤ 1 - (3 / 8 : ℝ) * (v * θ ^ 2)) 2).trans_eq
          (by ring)
      have him_sq : ψ₀.im ^ 2 ≤ 121 * (v * θ ^ 2) ^ 3 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) him_abs 2; rw [sq_abs] at h1
        calc ψ₀.im ^ 2 ≤ (11 * v * Real.sqrt v * |θ| ^ 3) ^ 2 := h1
          _ = 121 * v ^ 2 * (Real.sqrt v) ^ 2 * (|θ| ^ 2) ^ 3 := by ring
          _ = 121 * (v * θ ^ 2) ^ 3 := by rw [Real.sq_sqrt hv_pos.le, sq_abs]; ring
      have h9 : (9 / 64 : ℝ) * (v * θ ^ 2) ^ 2 ≤ (9 / 4096 : ℝ) * (v * θ ^ 2) := by
        calc (9 / 64 : ℝ) * (v * θ ^ 2) ^ 2 = (9 / 64 : ℝ) * (v * θ ^ 2) * (v * θ ^ 2) := by ring
          _ ≤ (9 / 64 : ℝ) * (1 / 64) * (v * θ ^ 2) := by gcongr
          _ = _ := by norm_num
      have h121 : 121 * (v * θ ^ 2) ^ 3 ≤ (121 / 4096 : ℝ) * (v * θ ^ 2) := by
        have hsq : (v * θ ^ 2) ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ (by positivity) hvθ2 2
        calc 121 * (v * θ ^ 2) ^ 3 = 121 * (v * θ ^ 2) ^ 2 * (v * θ ^ 2) := by ring
          _ ≤ 121 * (1 / 64 : ℝ) ^ 2 * (v * θ ^ 2) := by gcongr
          _ = _ := by norm_num
      have hnorm_sq : ‖ψ₀‖ ^ 2 ≤ Real.exp (-(1 / 2 : ℝ) * v * θ ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, ← pow_two]
        have hvθ_nn : 0 ≤ v * θ ^ 2 := by positivity
        exact (by linarith : ψ₀.re ^ 2 + ψ₀.im ^ 2 ≤ 1 - (1 / 2 : ℝ) * v * θ ^ 2).trans
          (by have := Real.add_one_le_exp (-(1 / 2 : ℝ) * v * θ ^ 2); linarith)
      have hψ_le : ‖ψ₀‖ ≤ Real.exp (-(1 / 4 : ℝ) * v * θ ^ 2) := by
        refine (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp ?_
        rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-(1 / 4 : ℝ) * v * θ ^ 2) =
          -(1 / 2 : ℝ) * v * θ ^ 2 by ring]
      rw [hnorm_eq]
      exact hψ_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hv_pos, sq_nonneg θ]))
    · push Not at hθ_sm
      have hnorm_bd : ‖ztpCharFun r θ‖ ≤ (Real.exp (ω * Real.cos θ) + 1) / (Real.exp ω - 1) := by
        rw [ztpCharFun_of_ne_zero hr]
        have hnum : ‖Complex.exp ((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1‖ ≤
            Real.exp (ω * Real.cos θ) + 1 :=
          (norm_sub_le _ _).trans (by
            rw [Complex.norm_exp, norm_one]; simp [Complex.exp_ofReal_mul_I_re])
        have hden : ‖Complex.exp (ω : ℂ) - 1‖ = Real.exp ω - 1 := by
          rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg hden_pos.le]
        rw [norm_div, hden]; exact div_le_div_of_nonneg_right hnum hden_pos.le
      have hexp1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp10 : 20000 ≤ Real.exp ω := by
        calc (20000 : ℝ) ≤ (27 / 10 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by positivity) hexp1 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp ω := Real.exp_le_exp.mpr hω10.le
      have hexp9 : 7600 ≤ Real.exp (9 / 10 * ω) := by
        calc (7600 : ℝ) ≤ (27 / 10 : ℝ) ^ 9 := by norm_num
          _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by positivity) hexp1 9
          _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (9 / 10 * ω) := Real.exp_le_exp.mpr (by linarith)
      have hθ2_le : θ ^ 2 ≤ 10 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hθ 2; rw [sq_abs] at h
        nlinarith only [h, Real.pi_lt_d2, Real.pi_pos]
      by_cases hcos : Real.cos θ ≤ 0
      · have hnum2 : Real.exp (ω * Real.cos θ) + 1 ≤ 2 := by
          have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hω_pos.le hcos); linarith
        have hexp5 : 4 ≤ Real.exp (ω / 2) := by
          calc (4 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by positivity) hexp1 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (ω / 2) := Real.exp_le_exp.mpr (by linarith)
        calc ‖ztpCharFun r θ‖ ≤ 2 / (Real.exp ω / 2) :=
              hnorm_bd.trans (div_le_div₀ (by positivity) hnum2 (by positivity) (by linarith))
          _ = 4 * Real.exp (-ω) := by rw [Real.exp_neg]; ring
          _ ≤ Real.exp (ω / 2) * Real.exp (-ω) :=
              mul_le_mul_of_nonneg_right hexp5 (Real.exp_pos _).le
          _ = Real.exp (-(ω / 2)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(1 / 4000000 : ℝ) * v * θ ^ 2) := Real.exp_le_exp.mpr (by
              have := mul_le_mul hv_le hθ2_le (sq_nonneg _) hω_pos.le; linarith)
      · push Not at hcos; set x := v * θ ^ 2
        have hx_lo : 1 / 64 ≤ x := by
          have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (8 * Real.sqrt v)) hθ_sm.le 2
          rw [sq_abs, div_pow, one_pow, mul_pow, Real.sq_sqrt hv_pos.le] at h1
          calc (1 / 64 : ℝ) = v * (1 / (8 ^ 2 * v)) := by field_simp [hv_pos.ne']; norm_num
            _ ≤ v * θ ^ 2 := mul_le_mul_of_nonneg_left h1 hv_pos.le
        have hx_hi : x ≤ ω * 10 := mul_le_mul hv_le hθ2_le (sq_nonneg _) hω_pos.le
        have hcos_le : ω * Real.cos θ ≤ ω - x / 5 := by
          have h1 : ω * Real.cos θ ≤ ω - ω * θ ^ 2 / 5 := by
            nlinarith only [one_sub_cos_ge_sq_div_five hθ, hω_pos]
          have h2 : x / 5 ≤ ω * θ ^ 2 / 5 := by dsimp only [x]; gcongr
          linarith
        have he_neg : Real.exp (-(1 / 400 : ℝ)) ≤ 400 / 401 := by
          have := Real.add_one_le_exp (1 / 400 : ℝ)
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
        have hterm1 : Real.exp (ω * Real.cos θ) * Real.exp ((1 / 4000000 : ℝ) * x) ≤
            Real.exp ω * (400 / 401) := by
          calc _ = Real.exp (ω * Real.cos θ + (1 / 4000000 : ℝ) * x) := by rw [← Real.exp_add]
            _ ≤ Real.exp (ω - 1 / 400) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp ω * Real.exp (-(1 / 400 : ℝ)) := by
                rw [← Real.exp_add, show ω - 1 / 400 = ω + -(1 / 400 : ℝ) by ring]
            _ ≤ Real.exp ω * (400 / 401) := mul_le_mul_of_nonneg_left he_neg (Real.exp_pos _).le
        have hterm2 : Real.exp ((1 / 4000000 : ℝ) * x) ≤ Real.exp ω / 7600 := by
          have he_split : Real.exp ω = Real.exp (ω / 10) * Real.exp (9 / 10 * ω) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ Real.exp (ω / 10) := Real.exp_le_exp.mpr (by linarith)
            _ ≤ Real.exp (ω / 10) * (Real.exp (9 / 10 * ω) / 7600) :=
                le_mul_of_one_le_right (Real.exp_pos _).le ((one_le_div (by norm_num)).mpr hexp9)
            _ = Real.exp ω / 7600 := by rw [he_split]; ring
        have hstep : Real.exp (ω * Real.cos θ) + 1 ≤
            Real.exp (-(1 / 4000000 : ℝ) * x) * (Real.exp ω - 1) := by
          rw [show -(1 / 4000000 : ℝ) * x = -((1 / 4000000 : ℝ) * x) by ring, Real.exp_neg,
            inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
          linarith
        refine hnorm_bd.trans ((div_le_iff₀ hden_pos).mpr ?_)
        simpa [x, mul_assoc] using hstep

end ProbabilityTheory
