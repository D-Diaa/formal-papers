module

public import PaperLib.Probability.Distributions.InfinitelyDivisible.Basic

import Mathlib.Analysis.Analytic.Order

/-!
# Entire Complex Moment-Generating Functions and Non-Infinite Divisibility

Develops bilateral exponential-moment inheritance under convolution roots, entire analyticity and
convolution multiplicativity of `ProbabilityTheory.complexMGF`, and the entire complex MGF zero
criterion ruling out infinite divisibility for probability measures on `ℝ` and `ℤ`, together with
Gaussian, beyond-Khintchine Bernoulli, and heavy-tailed compound Poisson sharpness witnesses.

## Main declarations

* `PaperLib.MeasureTheory.Measure.integrable_exp_mul_abs_of_conv_right`,
  `PaperLib.MeasureTheory.Measure.integrable_exp_mul_abs_of_conv_left`,
  `PaperLib.MeasureTheory.Measure.integrable_exp_mul_abs_of_convolutionPower`.
* `PaperLib.ProbabilityTheory.integrableExpSet_id_eq_univ_iff`,
  `PaperLib.ProbabilityTheory.hasDerivAt_complexMGF_id`,
  `PaperLib.ProbabilityTheory.differentiable_complexMGF_id`,
  `PaperLib.ProbabilityTheory.analyticOnNhd_complexMGF_id`,
  `PaperLib.ProbabilityTheory.complexMGF_id_conv`,
  `PaperLib.ProbabilityTheory.complexMGF_id_convolutionPower`.
* `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.complexMGF_id_ne_zero`,
  `PaperLib.ProbabilityTheory.not_isInfinitelyDivisible_of_complex_mgf_eq_zero`,
  `PaperLib.ProbabilityTheory.not_isInfinitelyDivisible_of_intCast_complex_mgf_eq_zero`.
* `PaperLib.ProbabilityTheory.isInfinitelyDivisible_gaussianReal_complexMGF_id_ne_zero`,
  `PaperLib.ProbabilityTheory.exists_not_isInfinitelyDivisible_intCast`,
  `PaperLib.ProbabilityTheory.exists_not_isInfinitelyDivisible_charFun_ne_zero`,
  `PaperLib.ProbabilityTheory.exists_isInfinitelyDivisible_complexMGF_id_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Exponential moment inheritance under convolution and convolution roots -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory.Measure

/-- If a convolution `ν ∗ ρ` on `ℝ` with a probability right factor `ρ` integrates
`x ↦ Real.exp (r * |x|)` for some `r ≥ 0`, then the left factor `ν` also integrates
`x ↦ Real.exp (r * |x|)`. -/
theorem integrable_exp_mul_abs_of_conv_right {ν ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {r : ℝ} (hr : 0 ≤ r)
    (hconv : Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) (ν ∗ ρ)) :
    Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ν := by
  have hiUnion : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = univ :=
    iUnion_eq_univ_iff.mpr fun y ↦ let ⟨n, hn⟩ := exists_nat_ge |y|; ⟨n, abs_le.mp hn⟩
  have hmono : Monotone fun n : ℕ ↦ Icc (-(n : ℝ)) n := fun _ _ hmn ↦
    Icc_subset_Icc (by gcongr) (by gcongr)
  have htend : Tendsto (fun n : ℕ ↦ ρ (Icc (-(n : ℝ)) n)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := ρ) hmono
    rwa [hiUnion, measure_univ] at ht
  obtain ⟨R, hR⟩ := (htend.eventually (lt_mem_nhds (ENNReal.half_lt_self one_ne_zero
    ENNReal.one_ne_top))).exists
  let F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (r * |x|))
  have hF_meas : Measurable F := by fun_prop
  have hbound : ∀ x : ℝ, (1 / 2 : ℝ≥0∞) * F x ≤
      ENNReal.ofReal (Real.exp (r * R)) * ∫⁻ y, F (x + y) ∂ρ := fun x ↦ by
    have hpt : ∀ y ∈ Icc (-(R : ℝ)) R, F x ≤ ENNReal.ofReal (Real.exp (r * R)) * F (x + y) :=
      fun y hy ↦ by
        have hx_le : |x| ≤ |x + y| + (R : ℝ) := by
          linarith [abs_sub (x + y) y, abs_le.mpr hy, show |x| = |(x + y) - y| by ring_nf]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
    calc (1 / 2 : ℝ≥0∞) * F x ≤ ρ (Icc (-(R : ℝ)) R) * F x := by gcongr
      _ = ∫⁻ _ in Icc (-(R : ℝ)) R, F x ∂ρ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in Icc (-(R : ℝ)) R, ENNReal.ofReal (Real.exp (r * R)) * F (x + y) ∂ρ :=
          setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hpt)
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (r * R)) * F (x + y) ∂ρ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (r * R)) * ∫⁻ y, F (x + y) ∂ρ :=
          lintegral_const_mul _ (hF_meas.comp (measurable_const_add x))
  have hle : (1 / 2 : ℝ≥0∞) * ∫⁻ x, F x ∂ν ≤
      ENNReal.ofReal (Real.exp (r * R)) * ∫⁻ z, F z ∂(ν ∗ ρ) := by
    calc (1 / 2 : ℝ≥0∞) * ∫⁻ x, F x ∂ν
        = ∫⁻ x, (1 / 2 : ℝ≥0∞) * F x ∂ν := (lintegral_const_mul _ hF_meas).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (r * R)) * ∫⁻ y, F (x + y) ∂ρ ∂ν := lintegral_mono hbound
      _ = ENNReal.ofReal (Real.exp (r * R)) * ∫⁻ x, ∫⁻ y, F (x + y) ∂ρ ∂ν :=
          lintegral_const_mul _ (hF_meas.comp measurable_add).lintegral_prod_right'
      _ = ENNReal.ofReal (Real.exp (r * R)) * ∫⁻ z, F z ∂(ν ∗ ρ) := by
          rw [Measure.lintegral_conv hF_meas]
  have hconv_top : ∫⁻ z, F z ∂(ν ∗ ρ) < ⊤ := by
    simpa only [HasFiniteIntegral, F, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.exp_nonneg _)] using hconv.hasFiniteIntegral
  have hint_top : ∫⁻ x, F x ∂ν < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp
        (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hconv_top)) with
        ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exfalso; norm_num at h0
    · simp [h0]
  refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ Real.exp (r * |x|)).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, F, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (Real.exp_nonneg _)] using hint_top

/-- Symmetric form of `integrable_exp_mul_abs_of_conv_right`: if `ν ∗ ρ` integrates
`x ↦ Real.exp (r * |x|)` for `r ≥ 0` with `ν` a probability measure and `ρ` s-finite, then `ρ`
also integrates `x ↦ Real.exp (r * |x|)`. -/
theorem integrable_exp_mul_abs_of_conv_left {ν ρ : Measure ℝ} [IsProbabilityMeasure ν]
    [SFinite ρ] {r : ℝ} (hr : 0 ≤ r)
    (hconv : Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) (ν ∗ ρ)) :
    Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ρ := by
  rw [Measure.conv_comm] at hconv
  exact integrable_exp_mul_abs_of_conv_right hr hconv

/-- If a positive convolution power `ν.convolutionPower n` (`n > 0`) of a probability measure `ν`
on `ℝ` integrates `x ↦ Real.exp (r * |x|)` for `r ≥ 0`, then `ν` itself integrates
`x ↦ Real.exp (r * |x|)`. -/
theorem integrable_exp_mul_abs_of_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (hpow : Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) (ν.convolutionPower n)) :
    Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ν := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Measure.convolutionPower_succ] at hpow
  exact integrable_exp_mul_abs_of_conv_left hr hpow

end PaperLib.MeasureTheory.Measure

/-! ### Entire analyticity and convolution multiplicativity of `complexMGF` -/

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory.Measure

/-- A measure `μ` on `ℝ` has `integrableExpSet id μ = Set.univ` if and only if
`x ↦ Real.exp (r * |x|)` is `μ`-integrable for every `r > 0`. -/
theorem integrableExpSet_id_eq_univ_iff (μ : Measure ℝ) :
    (∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ) ↔
      integrableExpSet id μ = Set.univ := by
  constructor
  · intro hint
    refine Set.eq_univ_iff_forall.mpr fun t ↦ ?_
    refine (hint (max 1 |t|) (by positivity)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc t * x ≤ |t * x| := le_abs_self _
      _ = |t| * |x| := abs_mul t x
      _ ≤ max 1 |t| * |x| := mul_le_mul_of_nonneg_right (le_max_right 1 |t|) (abs_nonneg x)
  · intro huniv r _
    exact integrable_exp_mul_abs
      (integrable_of_mem_integrableExpSet (show r ∈ integrableExpSet id μ by simp [huniv]))
      (integrable_of_mem_integrableExpSet (show -r ∈ integrableExpSet id μ by simp [huniv]))

/-- Under finite bilateral exponential moments of all orders `r > 0`, `complexMGF id μ` is
complex differentiable at every `z : ℂ` with derivative
`∫ x : ℝ, (x : ℂ) * Complex.exp (z * (x : ℂ)) ∂μ`. -/
theorem hasDerivAt_complexMGF_id {μ : Measure ℝ}
    (hint : ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ) (z : ℂ) :
    HasDerivAt (complexMGF id μ) (∫ x : ℝ, (x : ℂ) * Complex.exp (z * (x : ℂ)) ∂μ) z :=
  hasDerivAt_complexMGF (by simp [(integrableExpSet_id_eq_univ_iff μ).mp hint])

/-- Under finite bilateral exponential moments of all orders `r > 0`, `complexMGF id μ` is
complex differentiable on all of `ℂ`. -/
theorem differentiable_complexMGF_id {μ : Measure ℝ}
    (hint : ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ) :
    Differentiable ℂ (complexMGF id μ) := fun z ↦
  (hasDerivAt_complexMGF_id hint z).differentiableAt

/-- Under finite bilateral exponential moments of all orders `r > 0`, `complexMGF id μ` is
analytic on all of `ℂ`. -/
theorem analyticOnNhd_complexMGF_id {μ : Measure ℝ}
    (hint : ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ) :
    AnalyticOnNhd ℂ (complexMGF id μ) Set.univ := by
  simpa [(integrableExpSet_id_eq_univ_iff μ).mp hint] using
    (analyticOnNhd_complexMGF (X := id) (μ := μ))

/-- The complex MGF of a convolution of two s-finite measures on `ℝ` factors as the product of
their complex MGFs. -/
theorem complexMGF_id_conv (ν ρ : Measure ℝ) [SFinite ν] [SFinite ρ] (z : ℂ) :
    complexMGF id (ν ∗ ρ) z = complexMGF id ν z * complexMGF id ρ z := by
  simp only [complexMGF, id_eq, Measure.conv]
  rw [integral_map measurable_add.aemeasurable (by fun_prop)]
  rw [show (fun p : ℝ × ℝ ↦ Complex.exp (z * ((p.1 + p.2 : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦ Complex.exp (z * (p.1 : ℂ)) * Complex.exp (z * (p.2 : ℂ)) by
    ext p; push_cast; rw [mul_add, Complex.exp_add]]
  exact integral_prod_mul (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)))
    (fun y : ℝ ↦ Complex.exp (z * (y : ℂ)))

/-- The complex MGF of the `n`-th convolution power of an s-finite measure on `ℝ` equals the
`n`-th power of its complex MGF. -/
theorem complexMGF_id_convolutionPower (ν : Measure ℝ) [SFinite ν] (n : ℕ) (z : ℂ) :
    complexMGF id (ν.convolutionPower n) z = complexMGF id ν z ^ n := by
  induction n with
  | zero => simp [complexMGF]
  | succ n ih => rw [Measure.convolutionPower_succ, complexMGF_id_conv, ih, pow_succ]

/-! ### Entire complex MGF zero criterion for non-infinite divisibility -/

/-- If an infinitely divisible measure `μ` on `ℝ` integrates `x ↦ Real.exp (r * |x|)` for every
`r > 0`, then its complex moment-generating function `complexMGF id μ` has no zeros in `ℂ`. -/
theorem IsInfinitelyDivisible.complexMGF_id_ne_zero {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ)
    (hint : ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ) (z₀ : ℂ) :
    complexMGF id μ z₀ ≠ 0 := by
  intro hz₀
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let M : ℂ → ℂ := complexMGF id μ
  have hM_an : ∀ z : ℂ, AnalyticAt ℂ M z := fun z ↦
    analyticOnNhd_complexMGF_id hint z (Set.mem_univ z)
  have hM0 : M 0 = 1 := by
    change complexMGF id μ ((0 : ℝ) : ℂ) = 1
    rw [complexMGF_ofReal 0, mgf_zero, Complex.ofReal_one]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z₀ hM_an).mp
      fun hzero ↦ by simp [hzero] at hM0)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦
    (hM_an z₀).analyticOrderAt_ne_zero.mpr hz₀ (by rw [← hk, h0, Nat.cast_zero])
  obtain ⟨ν, hν_prob, hν_pow⟩ := hμ.exists_convolutionPower (Nat.succ_pos k)
  have hint_ν : ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ν := fun r hr ↦
    integrable_exp_mul_abs_of_convolutionPower (Nat.succ_pos k) hr.le
      (by rw [hν_pow]; exact hint r hr)
  let N : ℂ → ℂ := complexMGF id ν
  have hN_an : AnalyticAt ℂ N z₀ := analyticOnNhd_complexMGF_id hint_ν z₀ (Set.mem_univ z₀)
  have hM_eq_pow : M = N ^ (k + 1) := by
    ext z; dsimp only [M, N, Pi.pow_apply]; rw [← hν_pow, complexMGF_id_convolutionPower]
  have horder_pow : (k : ℕ∞) = (k + 1) • analyticOrderAt N z₀ := by
    rw [hk, hM_eq_pow, analyticOrderAt_pow hN_an (k + 1)]
  have hN_ne_top : analyticOrderAt N z₀ ≠ ⊤ := fun htop ↦ by
    have htop' : (k + 1) • (⊤ : ℕ∞) = ⊤ := by simp [nsmul_eq_mul]
    rw [htop, htop'] at horder_pow
    exact ENat.natCast_ne_top k horder_pow
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hN_ne_top
  have hcast : (k : ℕ∞) = (((k + 1) * j : ℕ) : ℕ∞) := by
    simpa [← hj, nsmul_eq_mul] using horder_pow
  have hnat : k = (k + 1) * j := Nat.cast_injective hcast
  rcases j with _ | j
  · simp at hnat; omega
  · nlinarith

/-- **Entire complex MGF zero criterion (real measures)**: if a measure `μ` on `ℝ` integrates
`x ↦ Real.exp (r * |x|)` for all `r > 0` and its complex moment-generating function vanishes at
some `z₀ : ℂ`, then `μ` is not infinitely divisible (in particular, any probability measure with
these properties fails to be infinitely divisible). -/
theorem not_isInfinitelyDivisible_of_complex_mgf_eq_zero {μ : Measure ℝ}
    (hint : ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ)
    (hzero : ∃ z₀ : ℂ, ∫ x : ℝ, Complex.exp (z₀ * (x : ℂ)) ∂μ = 0) :
    ¬ IsInfinitelyDivisible μ :=
  let ⟨z₀, hz₀⟩ := hzero
  fun hμ ↦ hμ.complexMGF_id_ne_zero hint z₀ hz₀

/-- **Entire complex MGF zero criterion (integer-valued measures)**: if a measure `μ` on `ℤ`
integrates `n ↦ Real.exp (r * |(n : ℝ)|)` for all `r > 0` and its complex moment-generating
function vanishes at some `z₀ : ℂ`, then `μ` is not infinitely divisible. -/
theorem not_isInfinitelyDivisible_of_intCast_complex_mgf_eq_zero {μ : Measure ℤ}
    (hint : ∀ r : ℝ, 0 < r → Integrable (fun n : ℤ ↦ Real.exp (r * |(n : ℝ)|)) μ)
    (hzero : ∃ z₀ : ℂ, ∫ n : ℤ, Complex.exp (z₀ * (n : ℂ)) ∂μ = 0) :
    ¬ IsInfinitelyDivisible μ := by
  have hcast : Measurable (Int.castAddHom ℝ) := measurable_of_countable _
  have hint_ℝ : ∀ r : ℝ, 0 < r →
      Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) (μ.map (Int.castAddHom ℝ)) := fun r hr ↦ by
    rw [integrable_map_measure (by fun_prop) hcast.aemeasurable]; exact hint r hr
  have hzero_ℝ : ∃ z₀ : ℂ,
      ∫ x : ℝ, Complex.exp (z₀ * (x : ℂ)) ∂(μ.map (Int.castAddHom ℝ)) = 0 := by
    obtain ⟨z₀, hz₀⟩ := hzero
    refine ⟨z₀, ?_⟩
    rw [integral_map hcast.aemeasurable (by fun_prop)]; simpa [Int.castAddHom] using hz₀
  exact fun hμ ↦ not_isInfinitelyDivisible_of_complex_mgf_eq_zero hint_ℝ hzero_ℝ
    (hμ.map (Int.castAddHom ℝ) hcast)

/-! ### Non-vacuity, beyond-Khintchine, and sharpness witnesses -/

section Witnesses

private noncomputable def asymmBernoulliInt : Measure ℤ :=
  ENNReal.ofReal (2 / 3) • Measure.dirac (0 : ℤ) + ENNReal.ofReal (1 / 3) • Measure.dirac (1 : ℤ)

private lemma isProbabilityMeasure_asymmBernoulliInt :
    IsProbabilityMeasure asymmBernoulliInt := by
  refine ⟨?_⟩
  simp only [asymmBernoulliInt, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma integrable_asymmBernoulliInt {E : Type*} [NormedAddCommGroup E] (f : ℤ → E) :
    Integrable f asymmBernoulliInt :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne |>.add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)

private lemma integral_asymmBernoulliInt (z : ℂ) :
    ∫ n : ℤ, Complex.exp (z * ((n : ℝ) : ℂ)) ∂asymmBernoulliInt =
      (2 / 3 : ℂ) + (1 / 3 : ℂ) * Complex.exp z := by
  rw [asymmBernoulliInt, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp [Complex.real_smul]

private lemma asymmBernoulliInt_mgf_zero :
    ∫ n : ℤ, Complex.exp (((Real.log 2 : ℂ) + Real.pi * Complex.I) * ((n : ℝ) : ℂ))
      ∂asymmBernoulliInt = 0 := by
  rw [integral_asymmBernoulliInt, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    Real.exp_log two_pos]
  norm_num

/-- Positive non-vacuity witness: the standard Gaussian `gaussianReal 0 1` is infinitely divisible,
integrates `x ↦ Real.exp (r * |x|)` for all `r > 0`, and has nowhere-vanishing entire complex
moment-generating function. -/
theorem isInfinitelyDivisible_gaussianReal_complexMGF_id_ne_zero :
    IsInfinitelyDivisible (gaussianReal 0 1) ∧
      (∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) (gaussianReal 0 1)) ∧
      ∀ z : ℂ, complexMGF id (gaussianReal 0 1) z ≠ 0 :=
  have hid := gaussianReal_isInfinitelyDivisible 0 1
  have hint := (integrableExpSet_id_eq_univ_iff (gaussianReal 0 1)).mpr
    integrableExpSet_id_gaussianReal
  ⟨hid, hint, fun z ↦ hid.complexMGF_id_ne_zero hint z⟩

/-- Non-ID witness on `ℤ` separated by the complex MGF zero criterion:
`(2/3) • dirac 0 + (1/3) • dirac 1` on `ℤ` is not infinitely divisible because its complex MGF
vanishes at `log 2 + π i`. -/
theorem exists_not_isInfinitelyDivisible_intCast :
    ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧ ¬ IsInfinitelyDivisible μ :=
  ⟨asymmBernoulliInt, isProbabilityMeasure_asymmBernoulliInt,
    not_isInfinitelyDivisible_of_intCast_complex_mgf_eq_zero
      (fun _ _ ↦ integrable_asymmBernoulliInt _)
      ⟨(Real.log 2 : ℂ) + Real.pi * Complex.I, by
        simpa [Complex.ofReal_intCast] using asymmBernoulliInt_mgf_zero⟩⟩

/-- Separation beyond Khintchine's real-axis criterion: the pushforward of
`(2/3) • dirac 0 + (1/3) • dirac 1` from `ℤ` to `ℝ` is a probability measure whose characteristic
function satisfies `charFun μ t ≠ 0` for all `t : ℝ`, yet `¬ IsInfinitelyDivisible μ` by the
entire complex MGF zero criterion at `log 2 + π i`. -/
theorem exists_not_isInfinitelyDivisible_charFun_ne_zero :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ t : ℝ, charFun μ t ≠ 0) ∧
      ¬ IsInfinitelyDivisible μ := by
  have hcast : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
  let μ : Measure ℝ := asymmBernoulliInt.map ((↑) : ℤ → ℝ)
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    hcast.aemeasurable).mpr isProbabilityMeasure_asymmBernoulliInt
  have hchar : ∀ t : ℝ, charFun μ t ≠ 0 := fun t h0 ↦ by
    have hval : charFun μ t =
        (2 / 3 : ℂ) - -(1 / 3 : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [MeasureTheory.charFun_apply_real, integral_map hcast.aemeasurable (by fun_prop)]
      simpa [mul_assoc, mul_comm Complex.I, sub_neg_eq_add] using
        integral_asymmBernoulliInt ((t : ℂ) * Complex.I)
    have hsub := norm_sub_norm_le (2 / 3 : ℂ) (-(1 / 3 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hnorm2 : ‖-(1 / 3 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = 1 / 3 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
    rw [← hval, h0, norm_zero, show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num, hnorm2] at hsub
    norm_num at hsub
  refine ⟨μ, inferInstance, hchar, not_isInfinitelyDivisible_of_complex_mgf_eq_zero
    (fun _ _ ↦ by
      rw [integrable_map_measure (by fun_prop) hcast.aemeasurable]
      exact integrable_asymmBernoulliInt _)
    ⟨(Real.log 2 : ℂ) + Real.pi * Complex.I, by
      rw [integral_map hcast.aemeasurable (by fun_prop)]
      exact asymmBernoulliInt_mgf_zero⟩⟩

/-- Sharpness witness for the exponential-integrability hypothesis in
`not_isInfinitelyDivisible_of_complex_mgf_eq_zero`: a compound Poisson law with geometric jump law
`∑_{n ≥ 0} 2^{-(n+1)} δ_n` is infinitely divisible, yet fails exponential integrability at `r = 2`,
so its totalized `complexMGF` vanishes at `z₀ = 2`. -/
theorem exists_isInfinitelyDivisible_complexMGF_id_eq_zero :
    ∃ μ : Measure ℝ, IsInfinitelyDivisible μ ∧ ∃ z₀ : ℂ, complexMGF id μ z₀ = 0 := by
  let ν : Measure ℝ := Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac (n : ℝ)
  have hν_univ : ν Set.univ = 1 := by
    rw [Measure.sum_apply_of_countable]
    simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hsum : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
      simpa only [pow_succ'] using (summable_geometric_two).mul_left (1 / 2 : ℝ)
    have htsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum, htsum, ENNReal.ofReal_one]
  have _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let μ : Measure ℝ := compoundPoissonMeasure 1 ν
  refine ⟨μ, isInfinitelyDivisible_compoundPoissonMeasure 1 ν, (2 : ℂ),
    complexMGF_undef aemeasurable_id fun hint ↦ ?_⟩
  have hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * x)) ∂μ < ⊤ := by
    have hf := hint.hasFiniteIntegral
    change (∫⁻ x : ℝ, ‖Real.exp (2 * x)‖ₑ ∂μ) < ⊤ at hf
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_nonneg _)] using hf
  have hν_top : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * x)) ∂ν = ⊤ := by
    rw [lintegral_sum_measure]; simp_rw [lintegral_smul_measure, lintegral_dirac]
    have hge : ∀ n : ℕ, ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) * ENNReal.ofReal (Real.exp (2 * (n : ℝ))) := by
      intro n
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (1 : ℝ)
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
      have hpow : (4 : ℝ) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) hexp2 n
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      calc (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) * (4 : ℝ) ^ n := by
            rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (2 * (n : ℝ)) := by gcongr
    have hconst : (∑' _ : ℕ, ENNReal.ofReal (1 / 2)) = ⊤ := by
      simp [ENNReal.tsum_const, ENat.card_eq_top_of_infinite]
    exact le_antisymm le_top (hconst ▸ tsum_le_tsum hge)
  have hμ_ge : ENNReal.ofReal (Real.exp (-1)) * ∫⁻ x, ENNReal.ofReal (Real.exp (2 * x)) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (2 * x)) ∂μ := by
    dsimp only [μ]; conv_rhs => rw [compoundPoissonMeasure_eq_sum, lintegral_sum_measure]
    refine le_trans ?_ (le_tsum _ 1)
    rw [lintegral_smul_measure, Measure.convolutionPower_one]; simp
  exact absurd hμ_ge (by
    rw [hν_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact hfin.not_ge)

end Witnesses

end PaperLib.ProbabilityTheory
