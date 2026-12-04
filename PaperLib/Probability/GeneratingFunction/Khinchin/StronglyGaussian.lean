module

public import PaperLib.Probability.GeneratingFunction.Khinchin.Gaussian
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Strongly Gaussian Khinchin Families, Hayman's Formula, and Báez–Duarte Substitution

A Khinchin power series `f = ∑ aₙ Xⁿ` on `[0, R)` (`R > 0`) is **strongly Gaussian**
(`PowerSeries.IsStronglyGaussianKhinchin`) when its tilted variance `f.tiltedVar t` diverges to
`+∞` as `t → R⁻` and the characteristic function of its standardized law
`f.khinchinNormMeasure R t` converges in `L¹([-π σ_f(t), π σ_f(t)])` to the standard normal
characteristic function `θ ↦ exp (-θ² / 2)` as `t → R⁻`.

Strong Gaussianity implies both ordinary Gaussianity (`PowerSeries.IsGaussianKhinchin`, via
equicontinuity of standardized characteristic functions) and divergence of the tilted mean
`f.tiltedMean t → +∞` as `t → R⁻` (by testing weak convergence against a compactly supported
continuous bump function supported near `-2`). Consequently, `f.tiltedMean` is a bijection from
`[0, R)` onto `[0, ∞)`, yielding a unique saddle point `PowerSeries.saddlePoint f R y ∈ [0, R)`
solving `f.tiltedMean t = y` for every `y ≥ 0`, with `f.saddlePoint R n → R⁻` as `n → ∞`.

Combining exact Fourier inversion on `[-π σ_f(t), π σ_f(t)]` with dominated convergence yields
Hayman's asymptotic formula (`PowerSeries.hayman_asymptotic`) at the exact saddle point
`tₙ = f.saddlePoint R n`, as well as the Báez–Duarte substitution theorem
(`PowerSeries.baezDuarte_asymptotic` and `PowerSeries.baezDuarte_asymptotic_of_std_equiv`)
along any approximate mean sequence `τₙ` solving `m̃(τₙ) = n` with `(m_f(t) - m̃(t)) / σ_f(t) → 0`.

## Main declarations

* `PowerSeries.IsStronglyGaussianKhinchin`, `PowerSeries.isStronglyGaussianKhinchin_def`,
  `PowerSeries.IsStronglyGaussianKhinchin.tiltedVar_tendsto_atTop`,
  `PowerSeries.IsStronglyGaussianKhinchin.khinchinStd_tendsto_atTop`: definition and basic
  variance/standard-deviation divergence consequences of strong Gaussianity.
* `PowerSeries.IsStronglyGaussianKhinchin.isGaussianKhinchin`,
  `PowerSeries.IsStronglyGaussianKhinchin.tiltedMean_tendsto_atTop`: strong Gaussianity implies
  ordinary Gaussianity and divergence of the tilted mean along `𝓝[<] R`.
* `PowerSeries.existsUnique_tiltedMean_eq`, `PowerSeries.existsUnique_tiltedMean_eq_of_pos`,
  `PowerSeries.saddlePoint`, `PowerSeries.saddlePoint_mem`, `PowerSeries.saddlePoint_mem_Ioo`,
  `PowerSeries.tiltedMean_saddlePoint`, `PowerSeries.saddlePoint_eq_of_tiltedMean_eq`,
  `PowerSeries.saddlePoint_zero`, `PowerSeries.saddlePoint_tendsto`: unique solvability and
  asymptotics of the saddle-point equation `f.tiltedMean t = y`.
* `PowerSeries.coeff_mul_pow_mul_std_div_evalAt_eq_integral`,
  `PowerSeries.tendsto_coeff_mul_pow_mul_std_div_evalAt`,
  `PowerSeries.asymptotic_coeff_of_tendsto`: exact Fourier inversion formula and general
  saddle-point coefficient asymptotics.
* `PowerSeries.exists_baezDuarte_seq`, `PowerSeries.baezDuarte_asymptotic`,
  `PowerSeries.baezDuarte_asymptotic_of_std_equiv`, `PowerSeries.hayman_asymptotic`,
  `PowerSeries.eventually_coeff_pos`: Báez–Duarte mean/variance substitution and Hayman's
  asymptotic formula.
* `PowerSeries.not_isStronglyGaussianKhinchin_one_add_X`,
  `PowerSeries.exists_not_isStronglyGaussianKhinchin`: non-tautology witnesses.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics ENNReal NNReal Topology

namespace PowerSeries

/-! ### Strongly Gaussian Khinchin Families -/

/-- A real formal power series `f` is **strongly Gaussian** on `[0, R)` when its tilted variance
`f.tiltedVar t` diverges to `+∞` along `𝓝[<] R` and the characteristic function of its
standardized Khinchin law `f.khinchinNormMeasure R t` converges in `L¹([-π σ_f(t), π σ_f(t)])`
to `θ ↦ Complex.exp (-(θ : ℂ) ^ 2 / 2)` along `𝓝[<] R`. -/
def IsStronglyGaussianKhinchin (f : ℝ⟦X⟧) (R : ℝ) : Prop :=
  Tendsto (fun t ↦ f.tiltedVar t) (𝓝[<] R) atTop ∧
    Tendsto (fun t ↦ ∫ θ in (-Real.pi * f.khinchinStd t)..(Real.pi * f.khinchinStd t),
      ‖charFun (f.khinchinNormMeasure R t) θ - Complex.exp (-(θ : ℂ) ^ 2 / 2)‖)
      (𝓝[<] R) (𝓝 0)

/-- Unfolding characterization of `PowerSeries.IsStronglyGaussianKhinchin`. -/
theorem isStronglyGaussianKhinchin_def (f : ℝ⟦X⟧) (R : ℝ) :
    IsStronglyGaussianKhinchin f R ↔
      Tendsto (fun t ↦ f.tiltedVar t) (𝓝[<] R) atTop ∧
        Tendsto (fun t ↦ ∫ θ in (-Real.pi * f.khinchinStd t)..(Real.pi * f.khinchinStd t),
          ‖charFun (f.khinchinNormMeasure R t) θ - Complex.exp (-(θ : ℂ) ^ 2 / 2)‖)
          (𝓝[<] R) (𝓝 0) :=
  Iff.rfl

/-- For a strongly Gaussian Khinchin family, the tilted variance `f.tiltedVar t` tends to `+∞`
along `𝓝[<] R`. -/
theorem IsStronglyGaussianKhinchin.tiltedVar_tendsto_atTop {f : ℝ⟦X⟧} {R : ℝ}
    (hSG : IsStronglyGaussianKhinchin f R) :
    Tendsto (fun t ↦ f.tiltedVar t) (𝓝[<] R) atTop :=
  hSG.1

/-- For a strongly Gaussian Khinchin family, the tilted standard deviation `f.khinchinStd t` tends
to `+∞` along `𝓝[<] R`. -/
theorem IsStronglyGaussianKhinchin.khinchinStd_tendsto_atTop {f : ℝ⟦X⟧} {R : ℝ}
    (hSG : IsStronglyGaussianKhinchin f R) :
    Tendsto (fun t ↦ f.khinchinStd t) (𝓝[<] R) atTop := by
  simp_rw [khinchinStd_def]
  exact Real.tendsto_sqrt_atTop.comp hSG.tiltedVar_tendsto_atTop

/-! ### Strong Gaussianity Implies Gaussianity and Mean Divergence -/

private lemma norm_cexp_ofReal_mul_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have hderiv : ∀ s : ℝ, s ∈ Set.uIcc 0 u →
      HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ ↦ by
    have hd := ((hasDerivAt_id (s : ℂ)).mul_const Complex.I).cexp.comp_ofReal
    refine hd.congr_deriv ?_
    simp [mul_comm]
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.I * Complex.exp ((s : ℂ) * Complex.I)) volume 0 u :=
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  have heq : Complex.exp ((u : ℂ) * Complex.I) - 1 =
      ∫ s in (0 : ℝ)..u, Complex.I * Complex.exp ((s : ℂ) * Complex.I) := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  rw [heq]
  have hbound : ∀ s ∈ Set.uIoc 0 u,
      ‖Complex.I * Complex.exp ((s : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun s _ ↦ by
    rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma aemeasurable_khinchinNormalize (f : ℝ⟦X⟧) (t : ℝ) (μ : Measure ℝ) :
    AEMeasurable (f.khinchinNormalize t) μ := by
  rw [show f.khinchinNormalize t = fun x ↦ (x - f.tiltedMean t) / f.khinchinStd t from
    funext (khinchinNormalize_def f t)]
  fun_prop

private lemma integrable_sq_khinchinNormMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) :
    Integrable (fun x : ℝ ↦ x ^ 2) (f.khinchinNormMeasure R t) := by
  rw [khinchinNormMeasure_def,
    integrable_map_measure (by fun_prop) (aemeasurable_khinchinNormalize f t _)]
  simp only [Function.comp_def, khinchinNormalize_def, div_pow]
  exact (integrable_sq_sub_khinchinMeasure hf ht).div_const _

private lemma integrable_abs_khinchinNormMeasure {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) :
    Integrable (fun x : ℝ ↦ |x|) (f.khinchinNormMeasure R t) := by
  refine Integrable.mono'
    ((integrable_const (1 : ℝ)).add (integrable_sq_khinchinNormMeasure hf ht))
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (abs_nonneg x)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma integral_abs_khinchinNormMeasure_le_one {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ioo 0 R) :
    ∫ x : ℝ, |x| ∂f.khinchinNormMeasure R t ≤ 1 := by
  let μ := f.khinchinNormMeasure R t
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    integrable_sq_khinchinNormMeasure hf (Set.Ioo_subset_Ico_self ht)
  have habs_int : Integrable (fun x : ℝ ↦ |x|) μ :=
    integrable_abs_khinchinNormMeasure hf (Set.Ioo_subset_Ico_self ht)
  have hle : ∀ x : ℝ, (2 : ℝ) * |x| ≤ x ^ 2 + 1 := fun x ↦ by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hint_le : ∫ x : ℝ, (2 : ℝ) * |x| ∂μ ≤ ∫ x : ℝ, (x ^ 2 + 1) ∂μ :=
    integral_mono (habs_int.const_mul 2) (hsq_int.add (integrable_const 1)) hle
  rw [integral_const_mul, integral_add hsq_int (integrable_const 1),
    integral_sq_khinchinNormMeasure hf ht, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, mul_one] at hint_le
  linarith

private lemma norm_charFun_khinchinNormMeasure_sub_le {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ioo 0 R) (θ₁ θ₂ : ℝ) :
    ‖charFun (f.khinchinNormMeasure R t) θ₁ - charFun (f.khinchinNormMeasure R t) θ₂‖ ≤
      |θ₁ - θ₂| := by
  let μ := f.khinchinNormMeasure R t
  rw [charFun_apply_real, charFun_apply_real]
  have hint : ∀ θ : ℝ, Integrable (fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)) μ :=
    fun θ ↦ Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun x ↦ by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [← integral_sub (hint θ₁) (hint θ₂)]
  have hpoint : ∀ x : ℝ,
      ‖Complex.exp ((θ₁ : ℂ) * (x : ℂ) * Complex.I) -
          Complex.exp ((θ₂ : ℂ) * (x : ℂ) * Complex.I)‖ ≤
        |θ₁ - θ₂| * |x| := fun x ↦ by
    have hexp_eq : Complex.exp ((θ₂ : ℂ) * (x : ℂ) * Complex.I) *
        Complex.exp (((θ₁ - θ₂) * x : ℝ) * Complex.I) =
        Complex.exp ((θ₁ : ℂ) * (x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    have hfac : Complex.exp ((θ₁ : ℂ) * (x : ℂ) * Complex.I) -
          Complex.exp ((θ₂ : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp ((θ₂ : ℂ) * (x : ℂ) * Complex.I) *
          (Complex.exp (((θ₁ - θ₂) * x : ℝ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, hexp_eq]
    rw [hfac, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
    exact norm_cexp_ofReal_mul_I_sub_one_le ((θ₁ - θ₂) * x)
  calc ‖∫ x : ℝ, (Complex.exp ((θ₁ : ℂ) * (x : ℂ) * Complex.I) -
          Complex.exp ((θ₂ : ℂ) * (x : ℂ) * Complex.I)) ∂μ‖
      ≤ ∫ x : ℝ, ‖Complex.exp ((θ₁ : ℂ) * (x : ℂ) * Complex.I) -
          Complex.exp ((θ₂ : ℂ) * (x : ℂ) * Complex.I)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, |θ₁ - θ₂| * |x| ∂μ :=
        integral_mono ((hint θ₁).sub (hint θ₂)).norm
          ((integrable_abs_khinchinNormMeasure hf (Set.Ioo_subset_Ico_self ht)).const_mul
            |θ₁ - θ₂|) hpoint
    _ = |θ₁ - θ₂| * ∫ x : ℝ, |x| ∂μ := integral_const_mul _ _
    _ ≤ |θ₁ - θ₂| * 1 :=
        mul_le_mul_of_nonneg_left (integral_abs_khinchinNormMeasure_le_one hf ht) (abs_nonneg _)
    _ = |θ₁ - θ₂| := mul_one _

private lemma norm_cexp_neg_sq_div_two_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (-(θ₁ : ℂ) ^ 2 / 2) - Complex.exp (-(θ₂ : ℂ) ^ 2 / 2)‖ ≤ |θ₁ - θ₂| := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt g (-x * Real.exp (-x ^ 2 / 2)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-(2 * x) / 2) x := by
      simpa using ((hasDerivAt_pow 2 x).neg.div_const 2 :
        HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) _ x)
    refine hd1.exp.congr_deriv ?_
    ring
  have hbound : ∀ x : ℝ, ‖-x * Real.exp (-x ^ 2 / 2)‖ ≤ (1 : ℝ) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hexp_ge : |x| ≤ Real.exp (x ^ 2 / 2) := by
      have h1 : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (x ^ 2 / 2)]
      have h2 : |x| ≤ 1 + x ^ 2 / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      exact h2.trans h1
    calc |x| * Real.exp (-x ^ 2 / 2)
        ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hmvt : ‖g θ₁ - g θ₂‖ ≤ 1 * |θ₁ - θ₂| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ (hderiv x).differentiableAt)
      (fun x _ ↦ (hderiv x).deriv ▸ hbound x) convex_univ trivial trivial
  have heq : ∀ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 / 2) = (g x : ℂ) := fun x ↦ by
    dsimp only [g]
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [heq θ₁, heq θ₂, ← Complex.ofReal_sub, Complex.norm_real]
  simpa [Real.norm_eq_abs] using hmvt

private lemma norm_cexp_neg_sq_div_two (θ : ℝ) :
    ‖Complex.exp (-(θ : ℂ) ^ 2 / 2)‖ = Real.exp (-(1 / 2 : ℝ) * θ ^ 2) := by
  rw [show -(θ : ℂ) ^ 2 / 2 = (((-(1 / 2 : ℝ) * θ ^ 2 : ℝ)) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **Strong Gaussianity implies Gaussianity**: every strongly Gaussian Khinchin family is a
Gaussian Khinchin family (`PowerSeries.IsGaussianKhinchin`). -/
theorem IsStronglyGaussianKhinchin.isGaussianKhinchin {f : ℝ⟦X⟧} {R : ℝ}
    (hf : IsKhinchin f R) (hSG : IsStronglyGaussianKhinchin f R) :
    IsGaussianKhinchin f R := by
  rw [isGaussianKhinchin_iff_tendsto_charFun]
  intro θ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min 1 (ε / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le : 2 * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / 4 := min_le_right 1 (ε / 4)
    linarith
  have hstd_large : ∀ᶠ t in 𝓝[<] R, |θ| + δ ≤ Real.pi * f.khinchinStd t := by
    have hlim : Tendsto (fun t ↦ Real.pi * f.khinchinStd t) (𝓝[<] R) atTop :=
      Tendsto.const_mul_atTop Real.pi_pos hSG.khinchinStd_tendsto_atTop
    exact hlim.eventually_ge_atTop (|θ| + δ)
  have hl1_small : ∀ᶠ t in 𝓝[<] R,
      ∫ η in (-Real.pi * f.khinchinStd t)..(Real.pi * f.khinchinStd t),
        ‖charFun (f.khinchinNormMeasure R t) η - Complex.exp (-(η : ℂ) ^ 2 / 2)‖ < δ * ε := by
    refine (Metric.tendsto_nhds.mp hSG.2 (δ * ε) (by positivity)).mono fun t ht ↦ ?_
    have hint_nn : 0 ≤ ∫ η in (-Real.pi * f.khinchinStd t)..(Real.pi * f.khinchinStd t),
        ‖charFun (f.khinchinNormMeasure R t) η - Complex.exp (-(η : ℂ) ^ 2 / 2)‖ := by
      refine intervalIntegral.integral_nonneg ?_ fun _ _ ↦ norm_nonneg _
      rw [khinchinStd_def]
      nlinarith [Real.pi_pos, Real.sqrt_nonneg (f.tiltedVar t)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn] at ht
    exact ht
  filter_upwards [Ioo_mem_nhdsLT hf.radius_pos, hstd_large, hl1_small] with t ht_ioo hσ hL1
  rw [dist_eq_norm]
  let φ : ℝ → ℂ := fun η ↦ charFun (f.khinchinNormMeasure R t) η
  let ψ : ℝ → ℂ := fun η ↦ Complex.exp (-(η : ℂ) ^ 2 / 2)
  have hsub_le : -Real.pi * f.khinchinStd t ≤ θ - δ := by linarith [neg_abs_le θ]
  have hsup_le : θ + δ ≤ Real.pi * f.khinchinStd t := by linarith [le_abs_self θ]
  have hab : θ - δ ≤ θ + δ := by linarith
  have hpoint : ∀ η ∈ Set.Icc (θ - δ) (θ + δ),
      ‖φ θ - ψ θ‖ ≤ 2 * δ + ‖φ η - ψ η‖ := fun η hη ↦ by
    have h1 : ‖φ θ - φ η‖ ≤ |θ - η| := norm_charFun_khinchinNormMeasure_sub_le hf ht_ioo θ η
    have h2 : ‖ψ η - ψ θ‖ ≤ |η - θ| := norm_cexp_neg_sq_div_two_sub_le η θ
    have h3 : |θ - η| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have h4 : |η - θ| ≤ δ := by rwa [abs_sub_comm]
    calc ‖φ θ - ψ θ‖
        = ‖(φ θ - φ η) + (φ η - ψ η) + (ψ η - ψ θ)‖ := by ring_nf
      _ ≤ ‖(φ θ - φ η) + (φ η - ψ η)‖ + ‖ψ η - ψ θ‖ := norm_add_le _ _
      _ ≤ (‖φ θ - φ η‖ + ‖φ η - ψ η‖) + ‖ψ η - ψ θ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (δ + ‖φ η - ψ η‖) + δ := by linarith
      _ = 2 * δ + ‖φ η - ψ η‖ := by ring
  have hsm : StronglyMeasurable (fun η : ℝ ↦ ‖φ η - ψ η‖) :=
    (stronglyMeasurable_charFun.sub (by fun_prop)).norm
  have hle2 : ∀ η : ℝ, ‖‖φ η - ψ η‖‖ ≤ 2 := fun η ↦ by
    rw [norm_norm]
    calc ‖φ η - ψ η‖
        ≤ ‖φ η‖ + ‖ψ η‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one η) (by
          rw [norm_cexp_neg_sq_div_two]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg η]))
      _ = 2 := by norm_num
  have hint_sub : IntervalIntegrable (fun η : ℝ ↦ ‖φ η - ψ η‖) volume (θ - δ) (θ + δ) :=
    IntervalIntegrable.mono_fun' (g := fun _ ↦ (2 : ℝ)) (by simp)
      hsm.aestronglyMeasurable (ae_of_all _ hle2)
  have hint_full : IntervalIntegrable (fun η : ℝ ↦ ‖φ η - ψ η‖) volume
      (-Real.pi * f.khinchinStd t) (Real.pi * f.khinchinStd t) :=
    IntervalIntegrable.mono_fun' (g := fun _ ↦ (2 : ℝ)) (by simp)
      hsm.aestronglyMeasurable (ae_of_all _ hle2)
  have hint_mono1 : (∫ _ in (θ - δ)..(θ + δ), ‖φ θ - ψ θ‖) ≤
      ∫ η in (θ - δ)..(θ + δ), (2 * δ + ‖φ η - ψ η‖) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_const.add hint_sub) hpoint
  have hint_mono2 : (∫ η in (θ - δ)..(θ + δ), ‖φ η - ψ η‖) ≤
      ∫ η in (-Real.pi * f.khinchinStd t)..(Real.pi * f.khinchinStd t), ‖φ η - ψ η‖ :=
    intervalIntegral.integral_mono_interval hsub_le hab hsup_le
      (ae_restrict_of_ae (ae_of_all volume fun _ ↦ norm_nonneg _)) hint_full
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show θ + δ - (θ - δ) = 2 * δ by ring] at hint_mono1
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_sub,
    intervalIntegral.integral_const, smul_eq_mul,
    show θ + δ - (θ - δ) = 2 * δ by ring] at hint_mono1
  have h2δ_pos : 0 < 2 * δ := by positivity
  have hmul_lt : 2 * δ * ‖φ θ - ψ θ‖ < 2 * δ * (2 * δ + ε / 2) := by
    calc 2 * δ * ‖φ θ - ψ θ‖
        ≤ 2 * δ * (2 * δ) + ∫ η in (θ - δ)..(θ + δ), ‖φ η - ψ η‖ := hint_mono1
      _ ≤ 2 * δ * (2 * δ) +
          ∫ η in (-Real.pi * f.khinchinStd t)..(Real.pi * f.khinchinStd t), ‖φ η - ψ η‖ := by
          gcongr
      _ < 2 * δ * (2 * δ) + δ * ε := by gcongr
      _ = 2 * δ * (2 * δ + ε / 2) := by ring
  exact (lt_of_mul_lt_mul_left hmul_lt h2δ_pos.le).trans_le (by linarith)

private lemma integral_bump_gaussianReal_pos :
    0 < ∫ x : ℝ, max (0 : ℝ) (1 - |x + 2|) ∂ProbabilityTheory.gaussianReal 0 1 := by
  let g : ℝ → ℝ := fun x ↦ max (0 : ℝ) (1 - |x + 2|)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ le_max_left 0 _
  have hg_int : Integrable g (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn x)]
      exact max_le zero_le_one (by linarith [abs_nonneg (x + 2)]))
  let S : Set ℝ := Set.Ioo (-5 / 2 : ℝ) (-3 / 2 : ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Ioo
  have hS_ind_le : ∀ x : ℝ, S.indicator (fun _ ↦ (1 / 2 : ℝ)) x ≤ g x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have habs : |x + 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact le_trans (by linarith) (le_max_right 0 _)
    · rw [Set.indicator_of_notMem hx]
      exact hg_nn x
  have hS_ind_int : Integrable (S.indicator (fun _ ↦ (1 / 2 : ℝ)))
      (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_const (1 / 2 : ℝ)).indicator hS_meas
  have h_le_int : (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal 0 1).real S ≤
      ∫ x : ℝ, g x ∂ProbabilityTheory.gaussianReal 0 1 := by
    calc (1 / 2 : ℝ) * (ProbabilityTheory.gaussianReal 0 1).real S
        = ∫ x : ℝ, S.indicator (fun _ ↦ (1 / 2 : ℝ)) x
            ∂ProbabilityTheory.gaussianReal 0 1 := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm,
            measureReal_def]
      _ ≤ ∫ x : ℝ, g x ∂ProbabilityTheory.gaussianReal 0 1 :=
          integral_mono hS_ind_int hg_int hS_ind_le
  have hS_pos : 0 < (ProbabilityTheory.gaussianReal 0 1).real S := by
    rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero S,
      ENNReal.toReal_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-5 / 2 : ℝ) ≤ -3 / 2)]
      exact intervalIntegral.intervalIntegral_pos_of_pos
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable
        (fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero) (by norm_num)
    · exact setIntegral_nonneg hS_meas fun x _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
  exact lt_of_lt_of_le (mul_pos (by norm_num) hS_pos) h_le_int

/-- **Strong Gaussianity implies divergence of the tilted mean**: for any strongly Gaussian
Khinchin family `f` on `[0, R)`, `f.tiltedMean t → +∞` as `t → R⁻`. -/
theorem IsStronglyGaussianKhinchin.tiltedMean_tendsto_atTop {f : ℝ⟦X⟧} {R : ℝ}
    (hf : IsKhinchin f R) (hSG : IsStronglyGaussianKhinchin f R) :
    Tendsto f.tiltedMean (𝓝[<] R) atTop := by
  by_contra hnot
  rw [tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hM_freq⟩ := hnot
  have hM_bound : ∀ t ∈ Set.Ico 0 R, f.tiltedMean t ≤ M := by
    intro t ht
    obtain ⟨s, hs_lt, hs_ioo⟩ := (hM_freq.and_eventually (Ioo_mem_nhdsLT ht.2)).exists
    exact (hf.strictMonoOn_tiltedMean.monotoneOn ht ⟨ht.1.trans hs_ioo.1.le, hs_ioo.2⟩
      hs_ioo.1.le).trans hs_lt.le
  let gFun : ℝ → ℝ := fun x ↦ max (0 : ℝ) (1 - |x + 2|)
  have hg_mem : ∀ x : ℝ, gFun x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (by linarith [abs_nonneg (x + 2)])⟩
  let g : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨gFun, by fun_prop⟩ 1
      (fun x y ↦ (Real.dist_le_of_mem_Icc (hg_mem x) (hg_mem y)).trans_eq (sub_zero 1))
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    ((isGaussianKhinchin_def f R).mp (hSG.isGaussianKhinchin hf)) g
  have hzero_ev : ∀ᶠ t in 𝓝[<] R,
      ∫ x : ℝ, g x ∂((f.khinchinNormProbMeasure R t : ProbabilityMeasure ℝ) : Measure ℝ) = 0 := by
    have hstd_gt : ∀ᶠ t in 𝓝[<] R, M < f.khinchinStd t :=
      hSG.khinchinStd_tendsto_atTop.eventually_gt_atTop M
    filter_upwards [Ioo_mem_nhdsLT hf.radius_pos, hstd_gt] with t ht_ioo hσ
    have hnorm_cont : Continuous (f.khinchinNormalize t) := by
      rw [show f.khinchinNormalize t = fun x ↦ (x - f.tiltedMean t) / f.khinchinStd t from
        funext (khinchinNormalize_def f t)]
      fun_prop
    rw [coe_khinchinNormProbMeasure, khinchinNormMeasure_def, khinchinMeasure_def,
      integral_map hnorm_cont.aemeasurable g.continuous.aestronglyMeasurable]
    change ∫ x : ℝ, (g ∘ f.khinchinNormalize t) x ∂Measure.map Nat.cast
      (f.khinchinPMF R t).toMeasure = 0
    rw [integral_map measurable_from_top.aemeasurable
      (g.continuous.comp hnorm_cont).aestronglyMeasurable]
    have h_eq_zero : ∀ n : ℕ, g (f.khinchinNormalize t n) = 0 := fun n ↦ by
      change gFun (f.khinchinNormalize t n) = 0
      rw [khinchinNormalize_def]
      have hσ_pos : 0 < f.khinchinStd t := khinchinStd_pos hf ht_ioo
      have hm_le : f.tiltedMean t ≤ M := hM_bound t (Set.Ioo_subset_Ico_self ht_ioo)
      have hgt : -1 < ((n : ℝ) - f.tiltedMean t) / f.khinchinStd t := by
        rw [lt_div_iff₀ hσ_pos]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have habs : 1 < |((n : ℝ) - f.tiltedMean t) / f.khinchinStd t + 2| :=
        lt_of_lt_of_le (by linarith) (le_abs_self _)
      exact max_eq_left (by linarith)
    simp_rw [Function.comp_apply, h_eq_zero, integral_zero]
  have hlim_zero : ∫ x : ℝ, g x ∂ProbabilityTheory.gaussianReal 0 1 = 0 :=
    tendsto_nhds_unique hweak (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))
  exact integral_bump_gaussianReal_pos.ne' hlim_zero

/-! ### Unique Solvability of the Saddle-Point Equation -/

private lemma exists_mem_Ioo_eq_of_tendsto {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ico 0 R)) (hg_lim : Tendsto g (𝓝[<] R) atTop)
    {y : ℝ} (hy : g 0 < y) :
    ∃ t ∈ Set.Ioo 0 R, g t = y := by
  obtain ⟨b, hb_ge, hb_ioo⟩ := (hg_lim.eventually_ge_atTop y).and (Ioo_mem_nhdsLT hR) |>.exists
  obtain ⟨t, ht_icc, hty⟩ := intermediate_value_Icc hb_ioo.1.le
    (hg_cont.mono (Set.Icc_subset_Ico_right hb_ioo.2)) ⟨hy.le, hb_ge⟩
  refine ⟨t, ⟨?_, ht_icc.2.trans_lt hb_ioo.2⟩, hty⟩
  rcases ht_icc.1.eq_or_lt with rfl | hpos
  · exact absurd hty hy.ne
  · exact hpos

private lemma tendsto_nhdsLT_of_monotoneOn {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ico 0 R)) {τ : ℕ → ℝ}
    (hτ_mem : ∀ᶠ n : ℕ in atTop, τ n ∈ Set.Ico 0 R)
    (hτ_lim : Tendsto (fun n : ℕ ↦ g (τ n)) atTop atTop) :
    Tendsto τ atTop (𝓝[<] R) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, hτ_mem.mono fun _ h ↦ h.2⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let u : ℝ := max 0 (R - ε / 2)
  have hu_mem : u ∈ Set.Ico 0 R := ⟨le_max_left 0 _, max_lt hR (by linarith)⟩
  filter_upwards [hτ_mem, hτ_lim.eventually_gt_atTop (g u)] with n hτ_ico hn_gt
  have hu_lt : u < τ n := by
    by_contra! hle
    exact absurd (hg_mono hτ_ico hu_mem hle) (not_le_of_gt hn_gt)
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ_ico.2), neg_sub]
  linarith [le_max_right 0 (R - ε / 2)]

/-- **Unique solvability of the saddle-point equation**: for a strongly Gaussian Khinchin family
`f` on `[0, R)` and any `y ≥ 0`, there exists a unique `t ∈ Set.Ico 0 R` such that
`f.tiltedMean t = y`. -/
theorem existsUnique_tiltedMean_eq {f : ℝ⟦X⟧} {R y : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) (hy : 0 ≤ y) :
    ∃! t ∈ Set.Ico 0 R, f.tiltedMean t = y := by
  refine existsUnique_of_exists_of_unique ?_ fun t₁ t₂ ht₁ ht₂ ↦
    hf.strictMonoOn_tiltedMean.injOn ht₁.1 ht₂.1 (ht₁.2.trans ht₂.2.symm)
  rcases hy.eq_or_lt with rfl | hy_pos
  · exact ⟨0, ⟨le_rfl, hf.radius_pos⟩, tiltedMean_zero_right f⟩
  · obtain ⟨t, ht_ioo, hty⟩ := exists_mem_Ioo_eq_of_tendsto hf.radius_pos
      hf.continuousOn_tiltedMean (hSG.tiltedMean_tendsto_atTop hf)
      (by rwa [tiltedMean_zero_right])
    exact ⟨t, Set.Ioo_subset_Ico_self ht_ioo, hty⟩

/-- For a strongly Gaussian Khinchin family `f` on `[0, R)` and strictly positive `y > 0`, there
exists a unique `t ∈ Set.Ioo 0 R` such that `f.tiltedMean t = y`. -/
theorem existsUnique_tiltedMean_eq_of_pos {f : ℝ⟦X⟧} {R y : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) (hy : 0 < y) :
    ∃! t ∈ Set.Ioo 0 R, f.tiltedMean t = y := by
  obtain ⟨t, ⟨⟨ht0, htR⟩, hty⟩, huniq⟩ := existsUnique_tiltedMean_eq hf hSG hy.le
  have ht_pos : 0 < t := by
    rcases ht0.eq_or_lt with rfl | hpos
    · rw [tiltedMean_zero_right] at hty
      exact absurd hty.symm hy.ne'
    · exact hpos
  exact ⟨t, ⟨⟨ht_pos, htR⟩, hty⟩, fun s ⟨hs, hsy⟩ ↦ huniq s ⟨⟨hs.1.le, hs.2⟩, hsy⟩⟩

/-- The unique saddle-point radius `t ∈ [0, R)` solving `f.tiltedMean t = y` for a strongly
Gaussian Khinchin family `f` on `[0, R)` and `y ≥ 0` (and `0` outside the domain). -/
noncomputable def saddlePoint (f : ℝ⟦X⟧) (R y : ℝ) : ℝ := by
  classical
  exact if h : IsKhinchin f R ∧ IsStronglyGaussianKhinchin f R ∧ 0 ≤ y then
    (existsUnique_tiltedMean_eq h.1 h.2.1 h.2.2).choose
  else 0

/-- For `IsKhinchin f R`, `IsStronglyGaussianKhinchin f R`, and `0 ≤ y`, `f.saddlePoint R y` lies
in `Set.Ico 0 R`. -/
theorem saddlePoint_mem {f : ℝ⟦X⟧} {R y : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) (hy : 0 ≤ y) :
    f.saddlePoint R y ∈ Set.Ico 0 R := by
  classical
  rw [saddlePoint, dite_eq_left_of_eq_true (eq_true ⟨hf, hSG, hy⟩)]
  exact (existsUnique_tiltedMean_eq hf hSG hy).choose_spec.1.1

/-- For `IsKhinchin f R`, `IsStronglyGaussianKhinchin f R`, and `0 ≤ y`,
`f.tiltedMean (f.saddlePoint R y) = y`. -/
@[simp, grind =]
theorem tiltedMean_saddlePoint {f : ℝ⟦X⟧} {R y : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) (hy : 0 ≤ y) :
    f.tiltedMean (f.saddlePoint R y) = y := by
  classical
  rw [saddlePoint, dite_eq_left_of_eq_true (eq_true ⟨hf, hSG, hy⟩)]
  exact (existsUnique_tiltedMean_eq hf hSG hy).choose_spec.1.2

/-- For `IsKhinchin f R`, `IsStronglyGaussianKhinchin f R`, and `0 < y`, `f.saddlePoint R y` lies
in `Set.Ioo 0 R`. -/
theorem saddlePoint_mem_Ioo {f : ℝ⟦X⟧} {R y : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) (hy : 0 < y) :
    f.saddlePoint R y ∈ Set.Ioo 0 R := by
  have hmem := saddlePoint_mem hf hSG hy.le
  refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
  rintro h0
  have hmean := tiltedMean_saddlePoint hf hSG hy.le
  rw [← h0, tiltedMean_zero_right] at hmean
  exact hy.ne hmean

/-- Uniqueness characterization of `PowerSeries.saddlePoint`: if `t ∈ Set.Ico 0 R` satisfies
`f.tiltedMean t = y`, then `f.saddlePoint R y = t`. -/
theorem saddlePoint_eq_of_tiltedMean_eq {f : ℝ⟦X⟧} {R y t : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) (ht : t ∈ Set.Ico 0 R) (hty : f.tiltedMean t = y) :
    f.saddlePoint R y = t := by
  have hy : 0 ≤ y := by
    rw [← hty]
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · exact (hf.tiltedMean_pos ht_pos ht.2).le
  exact (existsUnique_tiltedMean_eq hf hSG hy).unique
    ⟨saddlePoint_mem hf hSG hy, tiltedMean_saddlePoint hf hSG hy⟩ ⟨ht, hty⟩

/-- At `y = 0`, `f.saddlePoint R 0 = 0`. -/
@[simp, grind =]
theorem saddlePoint_zero {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) :
    f.saddlePoint R 0 = 0 :=
  saddlePoint_eq_of_tiltedMean_eq hf hSG ⟨le_rfl, hf.radius_pos⟩ (tiltedMean_zero_right f)

/-- As `n → ∞`, the saddle-point sequence `n ↦ f.saddlePoint R n` converges to `R` from below
(`𝓝[<] R`). -/
theorem saddlePoint_tendsto {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) :
    Tendsto (fun n : ℕ ↦ f.saddlePoint R n) atTop (𝓝[<] R) :=
  tendsto_nhdsLT_of_monotoneOn hf.radius_pos hf.strictMonoOn_tiltedMean.monotoneOn
    (Eventually.of_forall fun n ↦ saddlePoint_mem hf hSG (Nat.cast_nonneg n))
    (tendsto_natCast_atTop_atTop.congr' (Eventually.of_forall fun n ↦
      (tiltedMean_saddlePoint hf hSG (Nat.cast_nonneg n)).symm))

/-! ### Exact Fourier Inversion and Coefficient Asymptotics -/

private lemma integral_exp_I_mul_int_sub_nat (k n : ℕ) :
    ∫ u in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((k : ℤ) - (n : ℤ)) * (u : ℂ)) =
      if k = n then (2 * Real.pi : ℂ) else 0 := by
  by_cases hkn : k = n
  · subst hkn
    simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · rw [ite_eq_right hkn]
    let m : ℤ := (k : ℤ) - (n : ℤ)
    have hm_ne : m ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hkn)
    have hIm_ne : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm_ne)
    let F : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) u := fun u _ ↦ by
      have hd := (((hasDerivAt_id (u : ℂ)).const_mul (Complex.I * (m : ℂ))).cexp.comp_ofReal)
      refine (hd.div_const (Complex.I * (m : ℂ))).congr_deriv ?_
      simp [mul_div_cancel_right₀ _ hIm_ne]
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hsub_eq : (∫ u in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) = F Real.pi - F (-Real.pi) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hexp_eq : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hsplit : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hF_zero : F Real.pi - F (-Real.pi) = 0 := by simp [F, hexp_eq]
    simpa [m] using hsub_eq.trans hF_zero

/-- **Exact Fourier inversion identity for Khinchin families**: for `IsKhinchin f R`,
`t ∈ Set.Ioo 0 R`, and `n : ℕ`,
`(coeff n f * t ^ n * f.khinchinStd t / f.evalAt t : ℂ)` equals
`(1 / (2 * π)) * ∫ θ in (-π σ_f(t))..(π σ_f(t)), charFun (f.khinchinNormMeasure R t) θ *
  exp (I * θ * ((f.tiltedMean t - n) / σ_f(t)))`. -/
theorem coeff_mul_pow_mul_std_div_evalAt_eq_integral {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ioo 0 R) (n : ℕ) :
    ((coeff n f * t ^ n * f.khinchinStd t / f.evalAt t : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi * f.khinchinStd t)..(Real.pi * f.khinchinStd t),
          charFun (f.khinchinNormMeasure R t) θ *
            Complex.exp (Complex.I * (θ : ℂ) *
              ((f.tiltedMean t - (n : ℝ)) / f.khinchinStd t)) := by
  set σ : ℝ := f.khinchinStd t
  have hσ_pos : 0 < σ := khinchinStd_pos hf ht
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hσ_c_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_ne
  have hfr_pos : 0 < f.evalAt t := hf.evalAt_pos ht.1.le ht.2
  have hfr_c_ne : ((f.evalAt t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfr_pos.ne'
  have hsubst :
      (∫ θ in (-Real.pi * σ)..(Real.pi * σ),
        charFun (f.khinchinNormMeasure R t) θ *
          Complex.exp (Complex.I * (θ : ℂ) * ((f.tiltedMean t - (n : ℝ)) / σ))) =
      (σ : ℂ) * ∫ u in (-Real.pi)..Real.pi,
        charFun (f.khinchinNormMeasure R t) (σ * u) *
          Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ) * ((f.tiltedMean t - (n : ℝ)) / σ)) := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (fun θ ↦ charFun (f.khinchinNormMeasure R t) θ *
        Complex.exp (Complex.I * (θ : ℂ) * ((f.tiltedMean t - (n : ℝ)) / σ))) σ
      (a := -Real.pi) (b := Real.pi)
    rw [show σ * (-Real.pi) = -Real.pi * σ by ring,
      show σ * Real.pi = Real.pi * σ by ring, Complex.real_smul] at hcomp
    exact hcomp.symm
  have hint_simp : ∀ u : ℝ,
      charFun (f.khinchinNormMeasure R t) (σ * u) *
        Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ) * ((f.tiltedMean t - (n : ℝ)) / σ)) =
      ((f.evalAt t : ℝ) : ℂ)⁻¹ *
        ((f.map (algebraMap ℝ ℂ)).evalAt ((t : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ))) := fun u ↦ by
    rw [charFun_khinchinNormMeasure hf (Set.Ioo_subset_Ico_self ht) (σ * u),
      show f.khinchinStd t = σ from rfl]
    have hexp_arg1 : ((σ * u : ℝ) : ℂ) / (σ : ℂ) * Complex.I = (u : ℂ) * Complex.I := by
      push_cast
      rw [mul_div_cancel_left₀ _ hσ_c_ne]
    have hexp_prod :
        Complex.exp (-(((σ * u : ℝ) : ℂ) * ((f.tiltedMean t : ℝ) : ℂ) / (σ : ℂ) * Complex.I)) *
          Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ) * ((f.tiltedMean t - (n : ℝ)) / σ)) =
        Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hexp_arg1, neg_mul]
    calc Complex.exp (-(((σ * u : ℝ) : ℂ) * ((f.tiltedMean t : ℝ) : ℂ) /
            (σ : ℂ) * Complex.I)) *
          ((f.map (algebraMap ℝ ℂ)).evalAt ((t : ℂ) * Complex.exp ((u : ℂ) * Complex.I))) /
          ((f.evalAt t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ) * ((f.tiltedMean t - (n : ℝ)) / σ))
        = ((f.evalAt t : ℝ) : ℂ)⁻¹ *
            ((f.map (algebraMap ℝ ℂ)).evalAt ((t : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) *
              (Complex.exp (-(((σ * u : ℝ) : ℂ) * ((f.tiltedMean t : ℝ) : ℂ) /
                  (σ : ℂ) * Complex.I)) *
                Complex.exp (Complex.I * ((σ * u : ℝ) : ℂ) *
                  ((f.tiltedMean t - (n : ℝ)) / σ)))) := by ring
      _ = ((f.evalAt t : ℝ) : ℂ)⁻¹ *
            ((f.map (algebraMap ℝ ℂ)).evalAt ((t : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) *
              Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ))) := by rw [hexp_prod]
  let F : ℕ → ℝ → ℂ := fun k u ↦
    ((coeff k f : ℝ) : ℂ) * (t : ℂ) ^ k * Complex.exp (Complex.I * ((k : ℤ) - (n : ℤ)) * (u : ℂ))
  have hF_meas : ∀ k : ℕ,
      AEStronglyMeasurable (F k) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hF_bound : ∀ k : ℕ, ∀ᵐ u ∂volume, u ∈ Set.uIoc (-Real.pi) Real.pi →
      ‖F k u‖ ≤ coeff k f * t ^ k := fun k ↦ ae_of_all volume fun u _ ↦ by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hf.coeff_nonneg k), Real.norm_of_nonneg ht.1.le,
      show Complex.I * ((k : ℤ) - (n : ℤ)) * (u : ℂ) =
        (((((k : ℤ) - (n : ℤ)) : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hbound_sum : ∀ᵐ u ∂volume, u ∈ Set.uIoc (-Real.pi) Real.pi →
      Summable fun k : ℕ ↦ coeff k f * t ^ k := by
    have hnorm : ‖t‖ < R := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
    have hsum : Summable fun k : ℕ ↦ coeff k f * t ^ k := by
      simpa only [smul_eq_mul] using (hf.onOpenDisc.hasSum_evalAt hnorm).summable
    exact ae_of_all volume fun _ _ ↦ hsum
  have hbound_int : IntervalIntegrable (fun _ : ℝ ↦ ∑' k : ℕ, coeff k f * t ^ k)
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hF_lim : ∀ᵐ u ∂volume, u ∈ Set.uIoc (-Real.pi) Real.pi →
      HasSum (fun k : ℕ ↦ F k u)
        ((f.map (algebraMap ℝ ℂ)).evalAt ((t : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ))) := by
    refine ae_of_all volume fun u _ ↦ ?_
    let z : ℂ := (t : ℂ) * Complex.exp ((u : ℂ) * Complex.I)
    have hz_norm : ‖z‖ < R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ht.2
    have hsum_z := (hf.onOpenDisc_map_complex.hasSum_evalAt hz_norm).mul_right
      (Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ)))
    refine hsum_z.congr_fun fun k ↦ ?_
    dsimp only [F, z]
    rw [coeff_map, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
      Complex.coe_algebraMap, mul_pow, ← Complex.exp_nat_mul]
    have hexp_prod :
        Complex.exp ((k : ℕ) * ((u : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ)) =
        Complex.exp (Complex.I * ((k : ℤ) - (n : ℤ)) * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((coeff k f : ℝ) : ℂ) * (t : ℂ) ^ k *
          Complex.exp (Complex.I * ((k : ℤ) - (n : ℤ)) * (u : ℂ))
        = ((coeff k f : ℝ) : ℂ) * ((t : ℂ) ^ k *
            (Complex.exp ((k : ℕ) * ((u : ℂ) * Complex.I)) *
              Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ)))) := by
          rw [hexp_prod, mul_assoc]
      _ = ((coeff k f : ℝ) : ℂ) * ((t : ℂ) ^ k *
            Complex.exp ((k : ℕ) * ((u : ℂ) * Complex.I))) *
            Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ)) := by
          ring
  have hhasSum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ coeff k f * t ^ k) hF_meas hF_bound hbound_sum hbound_int hF_lim
  have hterm_int : ∀ k : ℕ, (∫ u in (-Real.pi)..Real.pi, F k u) =
      if k = n then ((coeff n f : ℝ) : ℂ) * (t : ℂ) ^ n * (2 * Real.pi : ℂ) else 0 := fun k ↦ by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int_sub_nat k n]
    split_ifs with hkn
    · subst hkn; rfl
    · simp
  have hint_eval :
      (∫ u in (-Real.pi)..Real.pi,
        (f.map (algebraMap ℝ ℂ)).evalAt ((t : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (n : ℂ) * (u : ℂ))) =
      ((coeff n f : ℝ) : ℂ) * (t : ℂ) ^ n * (2 * Real.pi : ℂ) := by
    rw [← hhasSum_int.tsum_eq]
    simp_rw [hterm_int]
    exact tsum_ite_eq n _
  rw [hsubst]
  simp_rw [hint_simp, intervalIntegral.integral_const_mul, hint_eval]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  push_cast
  field_simp

private lemma integral_gaussian_complex_half :
    ∫ θ : ℝ, Complex.exp (-(θ : ℂ) ^ 2 / 2) = (Real.sqrt (2 * Real.pi) : ℂ) := by
  have heq : (fun θ : ℝ ↦ Complex.exp (-(θ : ℂ) ^ 2 / 2)) =
      fun θ : ℝ ↦ Complex.ofRealCLM (Real.exp (-(1 / 2 : ℝ) * θ ^ 2)) := by
    ext θ
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [heq, Complex.ofRealCLM.integral_comp_comm
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)), integral_gaussian (1 / 2 : ℝ)]
  simp only [Complex.ofRealCLM_apply]
  congr 1
  rw [div_div_eq_mul_div, div_one, mul_comm]

private lemma tendsto_intervalIntegral_gaussian_complex {σ : ℕ → ℝ}
    (hσ : Tendsto σ atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
      Complex.exp (-(θ : ℂ) ^ 2 / 2)) atTop (𝓝 (Real.sqrt (2 * Real.pi) : ℂ)) := by
  rw [← integral_gaussian_complex_half]
  let ψ : ℝ → ℂ := fun θ ↦ Complex.exp (-(θ : ℂ) ^ 2 / 2)
  have hσ_pos : ∀ᶠ n : ℕ in atTop, 0 ≤ σ n := hσ.eventually_ge_atTop 0
  have hev : (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n), ψ θ) =ᶠ[atTop]
      fun n : ℕ ↦ ∫ θ : ℝ, (Set.Ioc (-Real.pi * σ n) (Real.pi * σ n)).indicator ψ θ := by
    filter_upwards [hσ_pos] with n hn
    rw [intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos]),
      integral_indicator measurableSet_Ioc]
  refine Tendsto.congr' hev.symm ?_
  refine tendsto_integral_of_dominated_convergence (fun θ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2))
    ?_ (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)) ?_ ?_
  · intro n
    exact ((by fun_prop : Continuous ψ).measurable.indicator measurableSet_Ioc).aestronglyMeasurable
  · intro n
    refine ae_of_all volume fun θ ↦ ?_
    by_cases hθ : θ ∈ Set.Ioc (-Real.pi * σ n) (Real.pi * σ n)
    · rw [Set.indicator_of_mem hθ, norm_cexp_neg_sq_div_two]
    · rw [Set.indicator_of_notMem hθ, norm_zero]
      exact (Real.exp_pos _).le
  · refine ae_of_all volume fun θ ↦ ?_
    have hlim_pi : Tendsto (fun n : ℕ ↦ Real.pi * σ n) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos hσ
    have hev_mem : ∀ᶠ n : ℕ in atTop, θ ∈ Set.Ioc (-Real.pi * σ n) (Real.pi * σ n) := by
      filter_upwards [hlim_pi.eventually_gt_atTop |θ|] with n hn
      exact ⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩
    exact tendsto_const_nhds.congr' (hev_mem.mono fun n hn ↦ (Set.indicator_of_mem hn ψ).symm)

private lemma tendsto_intervalIntegral_gaussian_mul_exp_sub_one {σ δ : ℕ → ℝ}
    (hσ : ∀ᶠ n : ℕ in atTop, 0 ≤ σ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
      Complex.exp (-(θ : ℂ) ^ 2 / 2) *
        (Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)) - 1)) atTop (𝓝 0) := by
  let g : ℕ → ℝ → ℂ := fun n θ ↦
    Complex.exp (-(θ : ℂ) ^ 2 / 2) * (Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)) - 1)
  have hev : (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n), g n θ) =ᶠ[atTop]
      fun n : ℕ ↦ ∫ θ : ℝ, (Set.Ioc (-Real.pi * σ n) (Real.pi * σ n)).indicator (g n) θ := by
    filter_upwards [hσ] with n hn
    rw [intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos]),
      integral_indicator measurableSet_Ioc]
  refine Tendsto.congr' hev.symm ?_
  have hzero : (0 : ℂ) = ∫ _ : ℝ, (0 : ℂ) := by simp
  rw [hzero]
  refine tendsto_integral_of_dominated_convergence
    (fun θ : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * θ ^ 2))
    ?_ ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2) ?_ ?_
  · intro n
    exact ((by fun_prop : Continuous (g n)).measurable.indicator
      measurableSet_Ioc).aestronglyMeasurable
  · intro n
    refine ae_of_all volume fun θ ↦ ?_
    have hnorm_g : ‖g n θ‖ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * θ ^ 2) := by
      dsimp only [g]
      rw [norm_mul, norm_cexp_neg_sq_div_two]
      have hsub : ‖Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)) - 1‖
            ≤ ‖Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [show Complex.I * (θ : ℂ) * (δ n : ℂ) =
                  ((θ * δ n : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, norm_one]
          _ = 2 := by norm_num
      linarith [mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-(1 / 2 : ℝ) * θ ^ 2)).le]
    by_cases hθ : θ ∈ Set.Ioc (-Real.pi * σ n) (Real.pi * σ n)
    · rw [Set.indicator_of_mem hθ]; exact hnorm_g
    · rw [Set.indicator_of_notMem hθ, norm_zero]
      exact mul_nonneg zero_le_two (Real.exp_pos _).le
  · refine ae_of_all volume fun θ ↦ ?_
    have hg_lim : Tendsto (fun n : ℕ ↦ g n θ) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ ↦ Complex.I * (θ : ℂ) * (δ n : ℂ)) atTop (𝓝 0) := by
        simpa using
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hδ).const_mul (Complex.I * (θ : ℂ))
      have hexp : Tendsto (fun n : ℕ ↦ Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)) - 1)
          atTop (𝓝 0) := by
        simpa using (Complex.continuous_exp.continuousAt.tendsto.comp harg).sub
          (tendsto_const_nhds (x := (1 : ℂ)))
      simpa using hexp.const_mul (Complex.exp (-(θ : ℂ) ^ 2 / 2))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hg_lim)
    by_cases hθ : θ ∈ Set.Ioc (-Real.pi * σ n) (Real.pi * σ n)
    · rw [Set.indicator_of_mem hθ]
    · rw [Set.indicator_of_notMem hθ, norm_zero]; exact norm_nonneg _

/-- **General saddle-point convergence**: for a strongly Gaussian Khinchin family `f` on
`[0, R)` and any sequence `τ : ℕ → ℝ` eventually in `Set.Ioo 0 R` with `τ n → R⁻` and
`(f.tiltedMean (τ n) - n) / f.khinchinStd (τ n) → 0`, the normalized coefficient quotient
`coeff n f * (τ n) ^ n * f.khinchinStd (τ n) / f.evalAt (τ n)` converges to `1 / √(2 * π)`. -/
theorem tendsto_coeff_mul_pow_mul_std_div_evalAt {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) {τ : ℕ → ℝ}
    (hτ_mem : ∀ᶠ n : ℕ in atTop, τ n ∈ Set.Ioo 0 R)
    (hτ_lim : Tendsto τ atTop (𝓝[<] R))
    (hδ : Tendsto (fun n : ℕ ↦ (f.tiltedMean (τ n) - (n : ℝ)) / f.khinchinStd (τ n))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ coeff n f * (τ n) ^ n * f.khinchinStd (τ n) / f.evalAt (τ n))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  let σ : ℕ → ℝ := fun n ↦ f.khinchinStd (τ n)
  let δ : ℕ → ℝ := fun n ↦ (f.tiltedMean (τ n) - (n : ℝ)) / σ n
  let φ : ℕ → ℝ → ℂ := fun n θ ↦ charFun (f.khinchinNormMeasure R (τ n)) θ
  let ψ : ℝ → ℂ := fun θ ↦ Complex.exp (-(θ : ℂ) ^ 2 / 2)
  have hσ_lim : Tendsto σ atTop atTop := hSG.khinchinStd_tendsto_atTop.comp hτ_lim
  have hσ_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ σ n :=
    hτ_mem.mono fun n hn ↦ (khinchinStd_pos hf hn).le
  have hE1 : Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
      (φ n θ - ψ θ) * Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hL1 : Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
        ‖φ n θ - ψ θ‖) atTop (𝓝 0) := hSG.2.comp hτ_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hL1
    filter_upwards [hσ_nonneg] with n hn
    have hle : -Real.pi * σ n ≤ Real.pi * σ n := by nlinarith [Real.pi_pos]
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans_eq ?_
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [norm_mul,
      show Complex.I * (θ : ℂ) * (δ n : ℂ) = ((θ * δ n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hE2 : Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
      ψ θ * (Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)) - 1)) atTop (𝓝 0) :=
    tendsto_intervalIntegral_gaussian_mul_exp_sub_one hσ_nonneg hδ
  have hE3 : Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n), ψ θ)
      atTop (𝓝 (Real.sqrt (2 * Real.pi) : ℂ)) :=
    tendsto_intervalIntegral_gaussian_complex hσ_lim
  have hsplit : (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
      φ n θ * Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ))) =
      fun n : ℕ ↦
        (∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
          (φ n θ - ψ θ) * Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ))) +
        (∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
          ψ θ * (Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)) - 1)) +
        (∫ θ in (-Real.pi * σ n)..(Real.pi * σ n), ψ θ) := by
    ext n
    let a := -Real.pi * σ n
    let b := Real.pi * σ n
    have h1 : IntervalIntegrable
        (fun θ : ℝ ↦ (φ n θ - ψ θ) * Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)))
        volume a b := by
      refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (2 : ℝ)) (by simp)
        ((stronglyMeasurable_charFun.sub (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [norm_mul,
        show Complex.I * (θ : ℂ) * (δ n : ℂ) = ((θ * δ n : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖φ n θ - ψ θ‖
          ≤ ‖φ n θ‖ + ‖ψ θ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one θ) (by
            rw [norm_cexp_neg_sq_div_two]
            exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg θ]))
        _ = 2 := by norm_num
    have h2 : IntervalIntegrable
        (fun θ : ℝ ↦ ψ θ * (Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)) - 1))
        volume a b :=
      ((by fun_prop : Continuous ψ).mul (by fun_prop)).intervalIntegrable _ _
    have h3 : IntervalIntegrable ψ volume a b := (by fun_prop : Continuous ψ).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_add (h1.add h2) h3]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi * σ n)..(Real.pi * σ n),
      φ n θ * Complex.exp (Complex.I * (θ : ℂ) * (δ n : ℂ)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi) : ℂ)) := by
    rw [hsplit]
    simpa only [zero_add] using (hE1.add hE2).add hE3
  have hc_lim : Tendsto (fun n : ℕ ↦
      ((coeff n f * (τ n) ^ n * σ n / f.evalAt (τ n) : ℝ) : ℂ))
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
    have heq_lim : ((1 / (2 * Real.pi : ℂ)) * (Real.sqrt (2 * Real.pi) : ℂ)) =
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      have hreal : (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) = 1 / Real.sqrt (2 * Real.pi) :=
        calc (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi)
            = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
                Real.sqrt (2 * Real.pi) := by rw [hsq]
          _ = 1 / Real.sqrt (2 * Real.pi) := by field_simp
      exact_mod_cast hreal
    rw [← heq_lim]
    refine (hint_lim.const_mul (1 / (2 * Real.pi : ℂ))).congr' ?_
    filter_upwards [hτ_mem] with n hn
    dsimp only [σ, φ, δ]
    simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast] using
      (coeff_mul_pow_mul_std_div_evalAt_eq_integral hf hn n).symm
  exact Complex.continuous_re.continuousAt.tendsto.comp hc_lim

/-- **Asymptotic equivalence along a general saddle-point sequence**: under the hypotheses of
`PowerSeries.tendsto_coeff_mul_pow_mul_std_div_evalAt`,
`coeff n f ~[atTop] f.evalAt (τ n) / (√(2 * π) * (τ n) ^ n * f.khinchinStd (τ n))`. -/
theorem asymptotic_coeff_of_tendsto {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) {τ : ℕ → ℝ}
    (hτ_mem : ∀ᶠ n : ℕ in atTop, τ n ∈ Set.Ioo 0 R)
    (hτ_lim : Tendsto τ atTop (𝓝[<] R))
    (hδ : Tendsto (fun n : ℕ ↦ (f.tiltedMean (τ n) - (n : ℝ)) / f.khinchinStd (τ n))
      atTop (𝓝 0)) :
    (fun n : ℕ ↦ coeff n f) ~[atTop]
      fun n : ℕ ↦ f.evalAt (τ n) /
        (Real.sqrt (2 * Real.pi) * (τ n) ^ n * f.khinchinStd (τ n)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := (tendsto_coeff_mul_pow_mul_std_div_evalAt hf hSG hτ_mem hτ_lim hδ).const_mul
    (Real.sqrt (2 * Real.pi))
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [mul_one_div_cancel hsqrt_ne] at hlim
  refine hlim.congr' ?_
  filter_upwards [hτ_mem] with n hn
  have hτ_ne : τ n ≠ 0 := hn.1.ne'
  have hσ_ne : f.khinchinStd (τ n) ≠ 0 := (khinchinStd_pos hf hn).ne'
  have hfr_ne : f.evalAt (τ n) ≠ 0 := (hf.evalAt_pos hn.1.le hn.2).ne'
  dsimp only [Pi.div_apply]
  field_simp

/-! ### Báez–Duarte Substitution and Hayman's Asymptotic Formula -/

private theorem tendsto_of_baezDuarte_seq {R : ℝ} (hR : 0 < R) {mTilde : ℝ → ℝ}
    (hm_mono : MonotoneOn mTilde (Set.Ico 0 R))
    {τ : ℕ → ℝ} (hτ : ∀ᶠ n : ℕ in atTop, τ n ∈ Set.Ioo 0 R ∧ mTilde (τ n) = n) :
    Tendsto τ atTop (𝓝[<] R) :=
  tendsto_nhdsLT_of_monotoneOn hR hm_mono (hτ.mono fun _ h ↦ Set.Ioo_subset_Ico_self h.1)
    (tendsto_natCast_atTop_atTop.congr' (hτ.mono fun _ h ↦ h.2.symm))

/-- **Existence and convergence of Báez–Duarte approximate saddle-point sequences**: if
`mTilde : ℝ → ℝ` is continuous and monotone nondecreasing on `Set.Ico 0 R` (`0 < R`) with
`mTilde t → +∞` along `𝓝[<] R`, then there exists a sequence `τ : ℕ → ℝ` solving
`mTilde (τ n) = n` with `τ n ∈ Set.Ioo 0 R` for all `n > mTilde 0` and `τ n → R⁻`. -/
theorem exists_baezDuarte_seq {R : ℝ} (hR : 0 < R) {mTilde : ℝ → ℝ}
    (hm_cont : ContinuousOn mTilde (Set.Ico 0 R))
    (hm_mono : MonotoneOn mTilde (Set.Ico 0 R))
    (hm_lim : Tendsto mTilde (𝓝[<] R) atTop) :
    ∃ τ : ℕ → ℝ,
      (∀ n : ℕ, mTilde 0 < (n : ℝ) → τ n ∈ Set.Ioo 0 R ∧ mTilde (τ n) = n) ∧
      (∀ᶠ n : ℕ in atTop, τ n ∈ Set.Ioo 0 R) ∧
      Tendsto τ atTop (𝓝[<] R) := by
  classical
  have hex : ∀ n : ℕ, mTilde 0 < (n : ℝ) → ∃ t : ℝ, t ∈ Set.Ioo 0 R ∧ mTilde t = n :=
    fun n hn ↦ exists_mem_Ioo_eq_of_tendsto hR hm_cont hm_lim hn
  let τ : ℕ → ℝ := fun n ↦ if h : mTilde 0 < (n : ℝ) then (hex n h).choose else R / 2
  have hτ_spec : ∀ n : ℕ, mTilde 0 < (n : ℝ) → τ n ∈ Set.Ioo 0 R ∧ mTilde (τ n) = n := by
    intro n hn
    dsimp only [τ]
    rw [dite_eq_left_of_eq_true (eq_true hn)]
    exact (hex n hn).choose_spec
  have hτ_ev : ∀ᶠ n : ℕ in atTop, τ n ∈ Set.Ioo 0 R ∧ mTilde (τ n) = n :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (mTilde 0)).mono hτ_spec
  exact ⟨τ, hτ_spec, hτ_ev.mono fun _ h ↦ h.1, tendsto_of_baezDuarte_seq hR hm_mono hτ_ev⟩

/-- **Báez–Duarte substitution theorem (mean substitution)**: for a strongly Gaussian Khinchin
family `f` on `[0, R)` and a monotone nondecreasing function `mTilde` on `Set.Ico 0 R` with
`(f.tiltedMean t - mTilde t) / f.khinchinStd t → 0` along `𝓝[<] R`, any sequence `τ : ℕ → ℝ`
eventually solving `τ n ∈ Set.Ioo 0 R` and `mTilde (τ n) = n` satisfies
`coeff n f ~[atTop] f.evalAt (τ n) / (√(2 * π) * (τ n) ^ n * f.khinchinStd (τ n))`. -/
theorem baezDuarte_asymptotic {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) {mTilde : ℝ → ℝ}
    (hm_mono : MonotoneOn mTilde (Set.Ico 0 R))
    (hm_err : Tendsto (fun t ↦ (f.tiltedMean t - mTilde t) / f.khinchinStd t)
      (𝓝[<] R) (𝓝 0))
    {τ : ℕ → ℝ} (hτ : ∀ᶠ n : ℕ in atTop, τ n ∈ Set.Ioo 0 R ∧ mTilde (τ n) = n) :
    (fun n : ℕ ↦ coeff n f) ~[atTop]
      fun n : ℕ ↦ f.evalAt (τ n) /
        (Real.sqrt (2 * Real.pi) * (τ n) ^ n * f.khinchinStd (τ n)) := by
  have hτ_lim := tendsto_of_baezDuarte_seq hf.radius_pos hm_mono hτ
  have hδ : Tendsto (fun n : ℕ ↦ (f.tiltedMean (τ n) - (n : ℝ)) / f.khinchinStd (τ n))
      atTop (𝓝 0) := by
    refine (hm_err.comp hτ_lim).congr' ?_
    filter_upwards [hτ] with n ⟨_, hn⟩
    dsimp only [Function.comp_apply]
    rw [hn]
  exact asymptotic_coeff_of_tendsto hf hSG (hτ.mono fun _ h ↦ h.1) hτ_lim hδ

/-- **Báez–Duarte substitution theorem (simultaneous mean and variance substitution)**: if in
addition to the hypotheses of `PowerSeries.baezDuarte_asymptotic`, `σTilde : ℝ → ℝ` satisfies
`f.khinchinStd ~[𝓝[<] R] σTilde`, then
`coeff n f ~[atTop] f.evalAt (τ n) / (√(2 * π) * (τ n) ^ n * σTilde (τ n))`. -/
theorem baezDuarte_asymptotic_of_std_equiv {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) {mTilde σTilde : ℝ → ℝ}
    (hm_mono : MonotoneOn mTilde (Set.Ico 0 R))
    (hm_err : Tendsto (fun t ↦ (f.tiltedMean t - mTilde t) / f.khinchinStd t)
      (𝓝[<] R) (𝓝 0))
    (hσ : f.khinchinStd ~[𝓝[<] R] σTilde)
    {τ : ℕ → ℝ} (hτ : ∀ᶠ n : ℕ in atTop, τ n ∈ Set.Ioo 0 R ∧ mTilde (τ n) = n) :
    (fun n : ℕ ↦ coeff n f) ~[atTop]
      fun n : ℕ ↦ f.evalAt (τ n) /
        (Real.sqrt (2 * Real.pi) * (τ n) ^ n * σTilde (τ n)) := by
  have hmain := baezDuarte_asymptotic hf hSG hm_mono hm_err hτ
  have hτ_lim := tendsto_of_baezDuarte_seq hf.radius_pos hm_mono hτ
  have hσ_seq : (fun n : ℕ ↦ f.khinchinStd (τ n)) ~[atTop] fun n : ℕ ↦ σTilde (τ n) :=
    Asymptotics.IsLittleO.isEquivalent (hσ.isLittleO.comp_tendsto hτ_lim)
  have hden : (fun n : ℕ ↦ Real.sqrt (2 * Real.pi) * (τ n) ^ n * f.khinchinStd (τ n)) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * Real.pi) * (τ n) ^ n * σTilde (τ n) :=
    Asymptotics.IsEquivalent.refl.mul hσ_seq
  exact hmain.trans (Asymptotics.IsEquivalent.refl.div hden)

/-- **Hayman's asymptotic formula**: for a strongly Gaussian Khinchin family `f` on `[0, R)` with
saddle-point sequence `tₙ = f.saddlePoint R n`,
`coeff n f ~[atTop] f.evalAt (tₙ) / (√(2 * π) * tₙ ^ n * f.khinchinStd (tₙ))`. -/
theorem hayman_asymptotic {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) :
    (fun n : ℕ ↦ coeff n f) ~[atTop]
      fun n : ℕ ↦ f.evalAt (f.saddlePoint R n) /
        (Real.sqrt (2 * Real.pi) * (f.saddlePoint R n) ^ n *
          f.khinchinStd (f.saddlePoint R n)) := by
  have hmem : ∀ᶠ n : ℕ in atTop, f.saddlePoint R n ∈ Set.Ioo 0 R :=
    (eventually_ge_atTop 1).mono fun n hn ↦ saddlePoint_mem_Ioo hf hSG (Nat.cast_pos.mpr hn)
  have hδ : Tendsto (fun n : ℕ ↦
      (f.tiltedMean (f.saddlePoint R n) - (n : ℝ)) / f.khinchinStd (f.saddlePoint R n))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [tiltedMean_saddlePoint hf hSG (Nat.cast_nonneg n), sub_self, zero_div]
  exact asymptotic_coeff_of_tendsto hf hSG hmem (saddlePoint_tendsto hf hSG) hδ

/-- For any strongly Gaussian Khinchin family `f` on `[0, R)`, all sufficiently large Taylor
coefficients `coeff n f` are strictly positive. -/
theorem eventually_coeff_pos {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hSG : IsStronglyGaussianKhinchin f R) :
    ∀ᶠ n : ℕ in atTop, 0 < coeff n f := by
  refine (hayman_asymptotic hf hSG).eventually_pos ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmem := saddlePoint_mem_Ioo hf hSG (Nat.cast_pos.mpr hn)
  have hfr := hf.evalAt_pos hmem.1.le hmem.2
  have hσ := khinchinStd_pos hf hmem
  have hpow := pow_pos hmem.1 n
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-! ### Non-Tautology Witnesses -/

/-- Non-tautology witness: the binomial polynomial `1 + X : ℝ⟦X⟧` on `[0, 1)` is a Khinchin series
that is not strongly Gaussian. -/
theorem not_isStronglyGaussianKhinchin_one_add_X :
    ¬ IsStronglyGaussianKhinchin (1 + X : ℝ⟦X⟧) 1 :=
  fun hSG ↦ not_isGaussianKhinchin_one_add_X (hSG.isGaussianKhinchin isKhinchin_one_add_X)

/-- Non-tautology existential witness: there exist a Khinchin power series `f` and radius `R > 0`
that fail `PowerSeries.IsStronglyGaussianKhinchin`. -/
theorem exists_not_isStronglyGaussianKhinchin :
    ∃ (f : ℝ⟦X⟧) (R : ℝ), IsKhinchin f R ∧ ¬ IsStronglyGaussianKhinchin f R :=
  ⟨1 + X, 1, isKhinchin_one_add_X, not_isStronglyGaussianKhinchin_one_add_X⟩

end PowerSeries
