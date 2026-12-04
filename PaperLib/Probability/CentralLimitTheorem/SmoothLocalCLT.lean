module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Smooth (`C²₀`) Local Central Limit Theorem

Higher-order Fourier inversion regularity (`C^k_0`) for finite measures on `ℝ`, spectral gap
bounds under polynomial characteristic-function decay, and the quantitative `C^2_0` local
central limit theorem for sums of i.i.d. real random variables.

## Main declarations

Higher-order Fourier inversion (`charFunDensityDeriv`, `contDiff_charFunDensity`), spectral
gap (`abs_charFun_lt_one_of_decay`, `exists_norm_charFun_le_lt_one_of_decay`), quantitative
`C^2_0` local CLT (`smooth_local_clt_c2`), and uniform realization.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal FourierTransform Topology

namespace ProbabilityTheory

/-! ### Higher-Order Fourier Inversion and `C^k_0` Regularity -/

/-- Formal `k`-th derivative of `μ.charFunDensity` at `x : ℝ`. -/
noncomputable def charFunDensityDeriv (μ : Measure ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ k *
    Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * charFun μ t).re

/-- Unfolding formula for `ProbabilityTheory.charFunDensityDeriv`. -/
theorem charFunDensityDeriv_def (μ : Measure ℝ) (k : ℕ) (x : ℝ) :
    charFunDensityDeriv μ k x = (2 * Real.pi)⁻¹ * (∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ k *
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * charFun μ t).re := by
  rw [charFunDensityDeriv]

/-- At order `0`, `charFunDensityDeriv` equals `Measure.charFunDensity`. -/
@[simp, grind =]
theorem charFunDensityDeriv_zero (μ : Measure ℝ) (x : ℝ) :
    charFunDensityDeriv μ 0 x = μ.charFunDensity x := by
  rw [charFunDensityDeriv_def, Measure.charFunDensity_def]; congr 2
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [pow_zero, one_mul]; congr 2; ring)

private lemma norm_fourier_deriv_integrand (g : ℝ → ℂ) (k : ℕ) (x t : ℝ) :
    ‖(-Complex.I * (t : ℂ)) ^ k * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * g t‖ =
      |t| ^ k * ‖g t‖ := by
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, show -Complex.I * (t : ℂ) * (x : ℂ) =
      ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Pointwise bound on `|charFunDensityDeriv μ k x|` via the `k`-th weighted `L¹` moment. -/
theorem abs_charFunDensityDeriv_le (μ : Measure ℝ) (k : ℕ) (x : ℝ) :
    |charFunDensityDeriv μ k x| ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, |t| ^ k * ‖charFun μ t‖ := by
  rw [charFunDensityDeriv_def, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun t ↦
      norm_fourier_deriv_integrand _ k x t)))) (by positivity)

/-- Integrability of `t ↦ |t| ^ j * ‖charFun μ t‖` for `j ≤ k` from order `k`. -/
theorem integrable_abs_pow_mul_norm_charFun_of_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k j : ℕ} (hjk : j ≤ k) (hint : Integrable (fun t : ℝ ↦ |t| ^ k * ‖charFun μ t‖)) :
    Integrable (fun t : ℝ ↦ |t| ^ j * ‖charFun μ t‖) := by
  refine ((integrableOn_const (C := μ.real Set.univ) (s := Set.Icc (-1 : ℝ) 1)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc |>.add hint).mono'
    (((continuous_abs.pow j).mul (continuous_charFun (μ := μ)).norm).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
  by_cases ht : |t| ≤ 1
  · rw [Set.indicator_of_mem (abs_le.mp ht)]
    have hmul := mul_le_mul (pow_le_one₀ (n := j) (abs_nonneg t) ht)
      (norm_charFun_le (μ := μ) t) (norm_nonneg _) zero_le_one
    linarith [show 0 ≤ |t| ^ k * ‖charFun μ t‖ by positivity]
  · rw [Set.indicator_of_notMem (fun h ↦ ht (abs_le.mpr h)), zero_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_not_ge ht) hjk) (norm_nonneg _)

/-- Integrability of `charFun μ` from weighted `L¹` decay of order `k`. -/
theorem integrable_charFun_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ] {k : ℕ}
    (hint : Integrable (fun t : ℝ ↦ |t| ^ k * ‖charFun μ t‖)) : Integrable (charFun μ) :=
  (integrable_abs_pow_mul_norm_charFun_of_le (Nat.zero_le k) hint).norm.mono'
    (continuous_charFun (μ := μ)).aestronglyMeasurable (ae_of_all _ fun t ↦ by simp)

/-- Fourier inversion density representation from weighted `L¹` decay of order `k`. -/
theorem eq_withDensity_charFunDensity_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k : ℕ} (hint : Integrable (fun t : ℝ ↦ |t| ^ k * ‖charFun μ t‖)) :
    μ = volume.withDensity fun x ↦ ENNReal.ofReal (μ.charFunDensity x) :=
  Measure.eq_withDensity_charFunDensity (integrable_charFun_of_integrable_abs_pow hint)

private noncomputable def fourierDensityDeriv (g : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ k *
    Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * g t).re

private lemma integrable_pow_norm_scaled (g : ℝ → ℂ) {n : ℕ}
    (hg : Integrable (fun t : ℝ ↦ |t| ^ n * ‖g t‖)) :
    Integrable (fun v : ℝ ↦ ‖v‖ ^ n * ‖g (2 * Real.pi * v)‖) := by
  rw [show (fun v : ℝ ↦ ‖v‖ ^ n * ‖g (2 * Real.pi * v)‖) = fun v ↦ (2 * Real.pi)⁻¹ ^ n *
      (|2 * Real.pi * v| ^ n * ‖g (2 * Real.pi * v)‖) from funext fun v ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow,
      inv_pow]; field_simp [Real.pi_ne_zero]]
  exact (hg.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)).const_mul _

private lemma fourierDensityDeriv_eq_re_fourier (g : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    fourierDensityDeriv g j x = Complex.reCLM
      (𝓕 (fun v : ℝ ↦ (-2 * Real.pi * Complex.I * (v : ℂ)) ^ j • g (2 * Real.pi * v)) x) := by
  rw [fourierDensityDeriv, Real.fourier_real_eq_integral_exp_smul, Complex.reCLM_apply,
    show (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
        ((-2 * Real.pi * Complex.I * (v : ℂ)) ^ j • g (2 * Real.pi * v))) =
      ∫ v : ℝ, (-Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)) ^ j * Complex.exp
        (-Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) * g (2 * Real.pi * v) from
      integral_congr_ae (ae_of_all _ fun v ↦ by
        simp only [smul_eq_mul]; rw [show Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) =
          Complex.exp (-Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) by
            congr 1; push_cast; ring, show (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ j =
          (-Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)) ^ j by congr 1; push_cast; ring]; ring),
    Measure.integral_comp_mul_left (fun t : ℝ ↦ (-Complex.I * (t : ℂ)) ^ j * Complex.exp
      (-Complex.I * (t : ℂ) * (x : ℂ)) * g t) (2 * Real.pi),
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul, Complex.re_ofReal_mul]

private lemma fourierDensityDeriv_props {g : ℝ → ℂ} {k : ℕ}
    (hg : ∀ j ≤ k, Integrable (fun t : ℝ ↦ |t| ^ j * ‖g t‖)) (hg_cont : Continuous g) :
    ContDiff ℝ k (fourierDensityDeriv g 0) ∧ ∀ j ≤ k,
      (∀ x : ℝ, iteratedDeriv j (fourierDensityDeriv g 0) x = fourierDensityDeriv g j x) ∧
      Tendsto (iteratedDeriv j (fourierDensityDeriv g 0)) (cocompact ℝ) (𝓝 0) := by
  let g_s := fun v : ℝ ↦ g (2 * Real.pi * v)
  have hcont : ContDiff ℝ k (𝓕 g_s) := Real.contDiff_fourier (N := k) fun n hn ↦
    integrable_pow_norm_scaled g (hg n (Nat.cast_le.mp hn))
  have h0 : fourierDensityDeriv g 0 = Complex.reCLM ∘ 𝓕 g_s := funext fun x ↦ by
    rw [Function.comp_apply, fourierDensityDeriv_eq_re_fourier g 0 x]; simp [g_s]
  have hsmul (n : ℕ) (hn : n ≤ (k : ℕ∞)) : Integrable (fun v : ℝ ↦ v ^ n • g_s v) :=
    (integrable_pow_norm_scaled g (hg n (Nat.cast_le.mp hn))).mono'
      (((continuous_pow n).smul (hg_cont.comp (continuous_const_mul _))).aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by rw [norm_smul, norm_pow, Real.norm_eq_abs])
  refine ⟨by rw [h0]; exact Complex.reCLM.contDiff.comp hcont, fun j hjk ↦ ?_⟩
  have hderiv : iteratedDeriv j (fourierDensityDeriv g 0) = Complex.reCLM ∘ 𝓕
      (fun v : ℝ ↦ (-2 * Real.pi * Complex.I * (v : ℂ)) ^ j • g_s v) := funext fun x ↦ by
    rw [h0, ContinuousLinearMap.iteratedDeriv_comp_left Complex.reCLM hcont.contDiffAt
      (Nat.cast_le.mpr hjk), Function.comp_apply, Real.iteratedDeriv_fourier hsmul
      (Nat.cast_le.mpr hjk)]
  exact ⟨fun x ↦ by rw [hderiv, Function.comp_apply, fourierDensityDeriv_eq_re_fourier], by
    rw [hderiv]; simpa using (Complex.reCLM.continuous.tendsto 0).comp (Real.zero_at_infty_fourier
      (fun v : ℝ ↦ (-2 * Real.pi * Complex.I * (v : ℂ)) ^ j • g_s v))⟩

private lemma charFunDensity_fourier_props {μ : Measure ℝ} [IsFiniteMeasure μ] {k : ℕ}
    (hint : Integrable (fun t : ℝ ↦ |t| ^ k * ‖charFun μ t‖)) :
    ContDiff ℝ k μ.charFunDensity ∧ ∀ j ≤ k,
      (∀ x : ℝ, iteratedDeriv j μ.charFunDensity x = charFunDensityDeriv μ j x) ∧
      Tendsto (iteratedDeriv j μ.charFunDensity) (cocompact ℝ) (𝓝 0) := by
  have hcf : μ.charFunDensity = fourierDensityDeriv (charFun μ) 0 := funext fun x ↦ by
    rw [← charFunDensityDeriv_zero, charFunDensityDeriv_def, fourierDensityDeriv]
  simpa only [← hcf, charFunDensityDeriv_def, fourierDensityDeriv] using fourierDensityDeriv_props
    (fun j hj ↦ integrable_abs_pow_mul_norm_charFun_of_le hj hint) (continuous_charFun (μ := μ))

/-- `C^k` regularity of `μ.charFunDensity` under order-`k` weighted `L¹` decay. -/
theorem contDiff_charFunDensity {μ : Measure ℝ} [IsFiniteMeasure μ] {k : ℕ}
    (hint : Integrable (fun t : ℝ ↦ |t| ^ k * ‖charFun μ t‖)) : ContDiff ℝ k μ.charFunDensity :=
  (charFunDensity_fourier_props hint).1

/-- Identification `iteratedDeriv j μ.charFunDensity x = charFunDensityDeriv μ j x`. -/
theorem iteratedDeriv_charFunDensity {μ : Measure ℝ} [IsFiniteMeasure μ] {k j : ℕ} (hjk : j ≤ k)
    (hint : Integrable (fun t : ℝ ↦ |t| ^ k * ‖charFun μ t‖)) (x : ℝ) :
    iteratedDeriv j μ.charFunDensity x = charFunDensityDeriv μ j x :=
  ((charFunDensity_fourier_props hint).2 j hjk).1 x

/-- Vanishing at infinity (`cocompact ℝ`) of `iteratedDeriv j μ.charFunDensity`. -/
theorem tendsto_iteratedDeriv_charFunDensity_cocompact {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k j : ℕ} (hjk : j ≤ k) (hint : Integrable (fun t : ℝ ↦ |t| ^ k * ‖charFun μ t‖)) :
    Tendsto (iteratedDeriv j μ.charFunDensity) (cocompact ℝ) (𝓝 0) :=
  ((charFunDensity_fourier_props hint).2 j hjk).2

/-! ### Spectral Gap from Polynomial Characteristic-Function Decay -/

/-- If a probability measure `μ` on `ℝ` satisfies polynomial characteristic-function decay
`‖charFun μ t‖ ≤ C * (1 + |t|) ^ (-α)` with `0 < α`, then `‖charFun μ t‖ < 1` for all `t ≠ 0`. -/
theorem abs_charFun_lt_one_of_decay {μ : Measure ℝ} [IsProbabilityMeasure μ] {C α : ℝ}
    (hα : 0 < α) (hdecay : ∀ t : ℝ, ‖charFun μ t‖ ≤ C * (1 + |t|) ^ (-α))
    {t : ℝ} (ht : t ≠ 0) : ‖charFun μ t‖ < 1 := by
  refine lt_of_le_of_ne (norm_charFun_le_one t) fun hnorm1 ↦ ?_
  set c : ℂ := charFun μ t; have hc_ne : c ≠ 0 := fun hc0 ↦ by simp [hc0] at hnorm1
  let e : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hnorm_z (x : ℝ) : ‖c⁻¹ * e x‖ = 1 := by
    rw [norm_mul, norm_inv, hnorm1, inv_one, one_mul, show e x = Complex.exp
      (((t * x : ℝ) : ℂ) * Complex.I) by dsimp only [e]; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hexp_int : Integrable (fun x : ℝ ↦ c⁻¹ * e x) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ (hnorm_z x).le)
  have hre_int : Integrable (fun x : ℝ ↦ (c⁻¹ * e x).re) μ :=
    Complex.reCLM.integrable_comp hexp_int
  have hg_zero : ∫ x, (1 - (c⁻¹ * e x).re) ∂μ = 0 := by
    have hre1 : (∫ x : ℝ, (c⁻¹ * e x).re ∂μ) = 1 := by
      change (∫ x : ℝ, Complex.reCLM (c⁻¹ * e x) ∂μ) = 1
      rw [Complex.reCLM.integral_comp_comm hexp_int, Complex.reCLM_apply, integral_const_mul,
        ← charFun_apply_real t]; exact congrArg Complex.re (inv_mul_cancel₀ hc_ne)
    rw [integral_sub (integrable_const (1 : ℝ)) hre_int, integral_const, probReal_univ, one_smul,
      hre1, sub_self]
  have hexp_ae : ∀ᵐ (x : ℝ) ∂μ, e x = c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr
      ((Complex.re_le_norm _).trans_eq (hnorm_z x)))
      ((integrable_const (1 : ℝ)).sub hre_int)).mp hg_zero] with x hx
    set z : ℂ := c⁻¹ * e x; have hz_re : z.re = 1 := by dsimp only [Pi.zero_apply] at hx; linarith
    have hsq := Complex.normSq_eq_norm_sq z
    rw [hnorm_z x, one_pow, Complex.normSq_apply, hz_re, one_mul] at hsq
    have hz_im : z.im = 0 := by nlinarith [sq_nonneg z.im]
    rw [show e x = c * z by dsimp only [z]; rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul],
      (Complex.ext (by simp [hz_re]) (by simp [hz_im]) : z = 1), mul_one]
  have hpow_norm (m : ℕ) : ‖charFun μ ((m : ℝ) * t)‖ = 1 := by
    have hae : (fun x : ℝ ↦ Complex.exp (↑((m : ℝ) * t) * (x : ℂ) * Complex.I)) =ᵐ[μ]
        fun _ ↦ c ^ m := hexp_ae.mono fun x hx ↦ by
      dsimp only; rw [show ↑((m : ℝ) * t) * (x : ℂ) * Complex.I =
        (m : ℕ) * ((t : ℂ) * (x : ℂ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul]
      exact congrArg (· ^ m) hx
    rw [charFun_apply_real, integral_congr_ae hae, integral_const, probReal_univ, one_smul,
      norm_pow, hnorm1, one_pow]
  obtain ⟨m, hm⟩ := ((show Tendsto (fun m : ℕ ↦ C * (1 + |(m : ℝ) * t|) ^ (-α)) atTop (𝓝 0) by
    simpa [abs_mul] using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hα).comp
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const
        (abs_pos.mpr ht))))).eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hdecay ((m : ℝ) * t), hpow_norm m]

/-- Under polynomial characteristic-function decay with `0 < α`, for every `ε > 0` there exists
`δ ∈ [0, 1)` such that `‖charFun μ t‖ ≤ δ` whenever `ε ≤ |t|`. -/
theorem exists_norm_charFun_le_lt_one_of_decay {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C α : ℝ} (hα : 0 < α) (hdecay : ∀ t : ℝ, ‖charFun μ t‖ ≤ C * (1 + |t|) ^ (-α))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ t : ℝ, ε ≤ |t| → ‖charFun μ t‖ ≤ δ := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((show Tendsto (fun R : ℝ ↦ C * (1 + R) ^ (-α))
    atTop (𝓝 0) by simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hα).comp
      (tendsto_const_nhds.add_atTop tendsto_id))).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set R : ℝ := max ε R₀
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := ((isCompact_Icc (a := -R) (b := -ε)).union
    (isCompact_Icc (a := ε) (b := R))).exists_isMaxOn ⟨ε, Or.inr ⟨le_rfl, le_max_left _ _⟩⟩
    (continuous_charFun (μ := μ)).norm.continuousOn
  have ht₀_abs : ε ≤ |t₀| := ht₀_mem.elim
    (fun h ↦ (le_neg.mpr h.2).trans (neg_le_abs t₀)) (fun h ↦ h.1.trans (le_abs_self t₀))
  refine ⟨max (1 / 2 : ℝ) ‖charFun μ t₀‖, by positivity, max_lt (by norm_num)
    (abs_charFun_lt_one_of_decay hα hdecay fun h0 ↦ by rw [h0, abs_zero] at ht₀_abs; linarith),
    fun t ht ↦ ?_⟩
  by_cases hleR : |t| ≤ R
  · refine (ht₀_max ?_).trans (le_max_right _ _); rcases le_total 0 t with ht0 | ht0
    · exact Or.inr ⟨by rwa [abs_of_nonneg ht0] at ht, by rwa [abs_of_nonneg ht0] at hleR⟩
    · rw [abs_of_nonpos ht0] at ht hleR; exact Or.inl ⟨by linarith, by linarith⟩
  · exact (hdecay t).trans ((hR₀ |t| ((le_max_right ε R₀).trans
      (lt_of_not_ge hleR).le)).trans (le_max_left _ _))

/-! ### Smooth (`C^2_0`) Local Central Limit Theorem -/

private lemma norm_pow_sub_pow_le {a b : ℂ} {M : ℝ} (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖a - b‖
  | 0 => by simp
  | k + 1 => by
    have h1 : ‖a ^ (k + 1) - b ^ (k + 1)‖ ≤ ‖a‖ * ‖a ^ k - b ^ k‖ + ‖a - b‖ * ‖b ^ k‖ := by
      rw [show a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k by ring]
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    have h2 := add_le_add (mul_le_mul ha (norm_pow_sub_pow_le hM ha hb k) (norm_nonneg _) hM)
      (mul_le_mul_of_nonneg_left ((norm_pow b k).le.trans (pow_le_pow_left₀ (norm_nonneg _) hb k))
        (norm_nonneg (a - b)))
    have hmul1 : M * ((k : ℝ) * M ^ (k - 1) * ‖a - b‖) ≤ (k : ℝ) * M ^ k * ‖a - b‖ :=
      k.casesOn (by simp) fun m ↦ by rw [Nat.succ_sub_one, pow_succ]; exact le_of_eq (by ring)
    simp only [Nat.add_sub_cancel]; push_cast; linarith [mul_comm ‖a - b‖ (M ^ k)]

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ |t| ^ m * Real.exp (-b * t ^ 2)) := by
  let a : ℝ := b / 2; have ha : 0 < a := half_pos hb
  refine ((integrable_exp_neg_mul_sq hb).add ((integrable_exp_neg_mul_sq ha).const_mul
    ((Nat.factorial m : ℝ) / a ^ m))).mono' (((continuous_abs.pow m).mul
    (Real.continuous_exp.comp ((continuous_pow 2).const_mul (-b)))).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have hpow : |t| ^ m ≤ 1 + (t ^ 2) ^ m := (le_or_gt |t| 1).elim
    (fun h ↦ by linarith [pow_le_one₀ (n := m) (abs_nonneg t) h, pow_nonneg (sq_nonneg t) m])
    (fun h ↦ by
      rw [← sq_abs t, ← pow_mul]; linarith [pow_le_pow_right₀ h.le (by omega : m ≤ 2 * m)])
  have h3 : (t ^ 2) ^ m * Real.exp (-b * t ^ 2) ≤
      (Nat.factorial m : ℝ) / a ^ m * Real.exp (-a * t ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr
      (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp (a * t ^ 2) (by positivity) m))
      (Real.exp_pos (-a * t ^ 2)).le
    rw [mul_right_comm (Real.exp _) (Nat.factorial m : ℝ), ← Real.exp_add,
      show a * t ^ 2 + -a * t ^ 2 = 0 by ring, Real.exp_zero, one_mul, mul_pow] at h1
    rw [show -b * t ^ 2 = -a * t ^ 2 + -a * t ^ 2 by dsimp [a]; ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (by linarith))
      (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-b * t ^ 2)).le]

private lemma gaussian_density_fourier_eq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (2 * Real.pi * σ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) =
      fourierDensityDeriv (fun t : ℝ ↦ Complex.exp (-((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))) 0 x := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ; have h2pi : 0 < 2 * Real.pi := by positivity
  have hb : 0 < (((σ ^ 2 / 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; exact half_pos hv
  rw [fourierDensityDeriv, integral_congr_ae (ae_of_all _ fun t : ℝ ↦
      show (-Complex.I * (t : ℂ)) ^ 0 * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        Complex.exp (-((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * (-(x : ℂ)) *
        (t : ℂ)) * Complex.exp (-(((σ ^ 2 / 2 : ℝ) : ℂ)) * (t : ℂ) ^ 2) by
      rw [pow_zero, one_mul]; exact congrArg₂ (· * ·) (congrArg Complex.exp (by ring))
        (congrArg Complex.exp (by push_cast; ring))), fourierIntegral_gaussian hb (-(x : ℂ)),
    show ((Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / σ ^ 2) : ℝ) : ℂ) by
        rw [show ((Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ)) = ((2 * Real.pi / σ ^ 2 : ℝ) : ℂ) by
          push_cast; field_simp [hv.ne'], show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
          push_cast; rfl, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow],
    show Complex.exp (-(-(x : ℂ)) ^ 2 / (4 * ((σ ^ 2 / 2 : ℝ) : ℂ))) =
      ((Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul h2pi.le, Real.sqrt_div h2pi.le]
  field_simp [h2pi.ne', (Real.sqrt_pos.mpr h2pi).ne', (Real.sqrt_pos.mpr hv).ne']
  linarith [Real.mul_self_sqrt h2pi.le]

private lemma integrable_gaussian_pow {σ : ℝ} (hσ : 0 < σ) (j : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ j * ‖Complex.exp (-((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))‖) :=
  (integrable_abs_pow_mul_exp_neg_mul_sq j (half_pos (sq_pos_of_pos hσ))).congr (ae_of_all _
    fun t ↦ by dsimp only; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]; ring_nf)

private lemma iteratedDeriv_gaussian_density_eq {σ : ℝ} (hσ : 0 < σ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ (2 * Real.pi * σ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-y ^ 2 / (2 * σ ^ 2))) x =
      fourierDensityDeriv (fun t : ℝ ↦ Complex.exp (-((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))) j x := by
  rw [show (fun y : ℝ ↦ (2 * Real.pi * σ ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-y ^ 2 / (2 * σ ^ 2))) = fourierDensityDeriv
    (fun t : ℝ ↦ Complex.exp (-((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))) 0 from
      funext (gaussian_density_fourier_eq hσ)]
  exact ((fourierDensityDeriv_props (fun n _ ↦ integrable_gaussian_pow hσ n)
    (by fun_prop)).2 j le_rfl).1 x

private lemma charFun_taylor_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hmean : ∫ ω, X ω ∂P = 0) {σ : ℝ} (hvar : variance X P = σ ^ 2)
    (hmom3 : Integrable (fun ω ↦ |X ω| ^ 3) P) (u : ℝ) :
    ‖charFun (P.map X) u - (1 - ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      ((∫ ω, |X ω| ^ 3 ∂P) / 6) * |u| ^ 3 := by
  have hmem2 : MemLp X 2 P := (memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable).mpr <|
    ((integrable_const (1 : ℝ)).add hmom3).mono' (hX_meas.aestronglyMeasurable.pow 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, ← sq_abs]
        rcases le_or_gt |X ω| 1 with h | h
        · nlinarith [abs_nonneg (X ω), pow_nonneg (abs_nonneg (X ω)) 3]
        · linarith [pow_le_pow_right₀ h.le (by decide : 2 ≤ 3)])
  have hlin_int : Integrable (fun ω ↦ ((u : ℂ) * Complex.I) * (X ω : ℂ)) P :=
    (Complex.ofRealCLM.integrable_comp (hmem2.integrable one_le_two)).const_mul _
  have hsq_int : Integrable (fun ω ↦ ((u ^ 2 / 2 : ℝ) : ℂ) * ((X ω ^ 2 : ℝ) : ℂ)) P :=
    (Complex.ofRealCLM.integrable_comp hmem2.integrable_sq).const_mul _
  have hlin1 : Integrable (fun ω ↦ (1 : ℂ) + ((u : ℂ) * Complex.I) * (X ω : ℂ)) P :=
    (integrable_const (1 : ℂ)).add hlin_int
  have hsub_int : Integrable (fun ω ↦ (1 : ℂ) + ((u : ℂ) * Complex.I) * (X ω : ℂ) -
      ((u ^ 2 / 2 : ℝ) : ℂ) * ((X ω ^ 2 : ℝ) : ℂ)) P := hlin1.sub hsq_int
  have hpoly_val : ∫ ω, ((1 : ℂ) + ((u : ℂ) * Complex.I) * (X ω : ℂ) - ((u ^ 2 / 2 : ℝ) : ℂ) *
      ((X ω ^ 2 : ℝ) : ℂ)) ∂P = 1 - ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) := by
    rw [integral_sub hlin1 hsq_int, integral_add (integrable_const (1 : ℂ)) hlin_int,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_complex_ofReal, hmean,
      Complex.ofReal_zero, mul_zero, add_zero, integral_const_mul, integral_complex_ofReal,
      ← variance_of_integral_eq_zero hX_meas hmean, hvar]; push_cast; ring
  have hexp_int : Integrable (fun ω ↦ Complex.exp ((u * X ω : ℝ) * Complex.I)) P :=
    Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((u * x : ℝ) * Complex.I)).measurable.comp_aemeasurable
      hX_meas).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hcf : charFun (P.map X) u = ∫ ω, Complex.exp ((u * X ω : ℝ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hX_meas (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [Function.comp_def]; push_cast; rfl)
  rw [hcf, ← hpoly_val, ← integral_sub hexp_int hsub_int]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
    norm_nonneg _) (hmom3.const_mul (|u| ^ 3 / 6)) (ae_of_all _ fun ω ↦ by
    have hrem := norm_exp_mul_I_sub_quadratic_le_cube (u * X ω); rw [abs_mul, mul_pow] at hrem
    dsimp only; rw [show (1 : ℂ) + ((u : ℂ) * Complex.I) * (X ω : ℂ) - ((u ^ 2 / 2 : ℝ) : ℂ) *
      ((X ω ^ 2 : ℝ) : ℂ) = 1 + ((u * X ω : ℝ) : ℂ) * Complex.I -
      ((u * X ω : ℝ) : ℂ) ^ 2 / 2 by push_cast; ring]
    simpa [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using hrem)).trans_eq
    (by rw [integral_const_mul]; ring))

private lemma local_charFun_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hmean : ∫ ω, X ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ) (hvar : variance X P = σ ^ 2)
    (hmom3 : Integrable (fun ω ↦ |X ω| ^ 3) P) :
    let ρ₃ := ∫ ω, |X ω| ^ 3 ∂P; let ε := min σ⁻¹ (3 * σ ^ 2 / (2 * (ρ₃ + 1)))
    (∀ u : ℝ, ‖charFun (P.map X) u - Complex.exp (-((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
        (ρ₃ / 6) * |u| ^ 3 + (σ ^ 4 / 8) * u ^ 4) ∧
    (∀ u : ℝ, |u| ≤ ε → ‖charFun (P.map X) u‖ ≤ Real.exp (-(σ ^ 2 * u ^ 2 / 4))) := by
  intro ρ₃ ε; refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (charFun_taylor_bound P hX_meas hmean hvar hmom3 u) ?_)
    have habs := abs_one_sub_sub_exp_neg_le (show 0 ≤ σ ^ 2 * u ^ 2 / 2 by positivity)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [show (σ ^ 2 * u ^ 2 / 2) ^ 2 / 2 = σ ^ 4 / 8 * u ^ 4 by ring]
  · have hsu : σ ^ 2 * u ^ 2 ≤ 1 := by
      rw [← sq_abs u, ← mul_pow]; exact pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (hu.trans (min_le_left _ _)) hσ.le).trans_eq (mul_inv_cancel₀ hσ.ne'))
    have htaylor := charFun_taylor_bound P hX_meas hmean hvar hmom3 u
    have hpos : 0 < ρ₃ + 1 := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ by positivity)
      one_pos
    have hcube : (ρ₃ / 6) * |u| ^ 3 ≤ σ ^ 2 * u ^ 2 / 4 := by
      have h1 : (ρ₃ / 6) * |u| ≤ ((ρ₃ + 1) / 6) * (3 * σ ^ 2 / (2 * (ρ₃ + 1))) :=
        mul_le_mul (by linarith) (hu.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
      rw [show ((ρ₃ + 1) / 6) * (3 * σ ^ 2 / (2 * (ρ₃ + 1))) = σ ^ 2 / 4 by
        field_simp [hpos.ne']; ring] at h1
      rw [show |u| ^ 3 = |u| * u ^ 2 by rw [pow_succ', sq_abs]]
      nlinarith [sq_nonneg u]
    have htri := norm_add_le (1 - ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))
      (charFun (P.map X) u - (1 - ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))); rw [add_sub_cancel] at htri
    have h1norm : ‖1 - ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)‖ = 1 - σ ^ 2 * u ^ 2 / 2 := by
      rw [show (1 - ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) = ((1 - σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [Real.add_one_le_exp (-(σ ^ 2 * u ^ 2 / 4))]

private lemma norm_charFun_pow_tail_le {φ : ℝ → ℂ} {C α : ℝ} (hC_nonneg : 0 ≤ C)
    (hdecay : ∀ t : ℝ, ‖φ t‖ ≤ C * (1 + |t|) ^ (-α)) {k₀ : ℕ}
    (hk₀_alpha : 4 ≤ (k₀ : ℝ) * α) (u : ℝ) : ‖φ u‖ ^ k₀ ≤ C ^ k₀ * (1 + |u|) ^ (-4 : ℝ) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hdecay u) k₀
  rw [mul_pow, ← Real.rpow_natCast ((1 + |u|) ^ (-α)) k₀, ← Real.rpow_mul (by positivity),
    show (-α) * (k₀ : ℝ) = -((k₀ : ℝ) * α) by ring] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith [abs_nonneg u]) (by linarith)) (pow_nonneg hC_nonneg k₀))

private lemma one_add_sq_le_mul_one_add_rpow {n : ℕ} (hn1 : 1 ≤ n) (t : ℝ) :
    1 + |t| ^ 2 ≤ (n : ℝ) * (1 + |t / Real.sqrt (n : ℝ)|) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have ht_sq : |t| ^ 2 = (n : ℝ) * |t / Real.sqrt (n : ℝ)| ^ 2 := by
    rw [abs_div, div_pow, abs_of_pos (Real.sqrt_pos.mpr hn_pos), Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1, abs_nonneg (t / Real.sqrt (n : ℝ))]

private lemma one_add_sq_mul_neg_four_eq (u : ℝ) :
    (1 + |u|) ^ 2 * (1 + |u|) ^ (-4 : ℝ) = (1 + |u|) ^ (-2 : ℝ) := by
  rw [← Real.rpow_natCast (1 + |u|) 2, ← Real.rpow_add (by positivity : 0 < 1 + |u|)]; norm_num

private lemma abs_pow_le_one_add_sq {j : ℕ} (hj : j ≤ 2) (t : ℝ) : |t| ^ j ≤ 1 + |t| ^ 2 :=
  (le_or_gt |t| 1).elim
    (fun h ↦ by linarith [pow_le_one₀ (n := j) (abs_nonneg t) h, sq_nonneg (|t|)])
    (fun h ↦ by linarith [pow_le_pow_right₀ h.le hj, sq_abs t])

private lemma abs_ge_of_not_mem_Icc {a t : ℝ} (ht : t ∉ Set.Icc (-a) a) : a ≤ |t| :=
  le_of_not_gt fun h ↦ ht (abs_le.mp h.le)

private lemma local_clt_inner_bound {ρ₃ σ ε r : ℝ} (hσ : 0 < σ)
    {φ : ℝ → ℂ} (h_diff : ∀ u, ‖φ u - Complex.exp (-((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      (ρ₃ / 6) * |u| ^ 3 + (σ ^ 4 / 8) * u ^ 4)
    (h_norm : ∀ u, |u| ≤ ε → ‖φ u‖ ≤ Real.exp (-(σ ^ 2 * u ^ 2 / 4)))
    {n j : ℕ} (hn2 : 2 ≤ n) (hj : j ≤ 2) (hr : r = Real.sqrt (n : ℝ))
    {t : ℝ} (htI : t ∈ Set.Icc (-ε * r) (ε * r)) :
    |t| ^ j * ‖φ (t / r) ^ n - Complex.exp (-((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.exp (-(σ ^ 2 * t ^ 2 / 8)) *
        ((1 + |t| ^ 2) * ((ρ₃ / 6) * |t| ^ 3 + (σ ^ 4 / 8) * t ^ 4))) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : 0 < r := hr ▸ Real.sqrt_pos.mpr hn_pos
  have hr_sq : r ^ 2 = (n : ℝ) := hr ▸ Real.sq_sqrt hn_pos.le
  have hr_inv : r⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hr, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  let M : ℝ := Real.exp (-(σ ^ 2 * (t / r) ^ 2 / 4))
  let b : ℂ := Complex.exp (-((σ ^ 2 * (t / r) ^ 2 / 2 : ℝ) : ℂ))
  have hbM : ‖b‖ ≤ M := by
    dsimp only [b, M]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (σ * (t / r))])
  have hpow := norm_pow_sub_pow_le (Real.exp_pos _).le (h_norm (t / r) (by
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    exact abs_le.mpr ⟨by linarith [htI.1], htI.2⟩)) hbM n
  rw [show b ^ n = Complex.exp (-((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) by
    dsimp only [b]; rw [← Complex.exp_nat_mul]; congr 1; rw [div_pow, hr_sq]; push_cast
    field_simp [show (n : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]] at hpow
  have hM_pow : M ^ (n - 1) ≤ Real.exp (-(σ ^ 2 * t ^ 2 / 8)) := by
    dsimp only [M]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hfrac : (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one, le_div_iff₀ hn_pos]
      linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
    rw [show ((n - 1 : ℕ) : ℝ) * -(σ ^ 2 * (t / r) ^ 2 / 4) = -(((n - 1 : ℕ) : ℝ) / (n : ℝ) *
      (σ ^ 2 * t ^ 2 / 4)) by rw [div_pow, hr_sq]; field_simp [hn_pos.ne']]
    nlinarith [show 0 ≤ σ ^ 2 * t ^ 2 / 4 by positivity]
  have hlin : (n : ℝ) * ((ρ₃ / 6) * |t / r| ^ 3 + (σ ^ 4 / 8) * (t / r) ^ 4) ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((ρ₃ / 6) * |t| ^ 3 + (σ ^ 4 / 8) * t ^ 4) := by
    rw [mul_add, mul_add, mul_left_comm (n : ℝ) (ρ₃ / 6), mul_left_comm (n : ℝ) (σ ^ 4 / 8),
      mul_left_comm ((n : ℝ) ^ _ : ℝ) (ρ₃ / 6), mul_left_comm ((n : ℝ) ^ _ : ℝ) (σ ^ 4 / 8),
      show (n : ℝ) * |t / r| ^ 3 = (n : ℝ) ^ (-(1 / 2 : ℝ)) * |t| ^ 3 by
        rw [abs_div, abs_of_pos hr_pos, div_pow, ← hr_inv, ← hr_sq]; field_simp [hr_pos.ne']]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_pow, ← hr_inv, ← hr_sq, show r ^ 2 * (t ^ 4 / r ^ 4) = r⁻¹ * (r⁻¹ * t ^ 4) by
      field_simp [hr_pos.ne']]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (hr ▸ Real.one_le_sqrt.mpr (by exact_mod_cast hn1)))) (by positivity)
  exact (((mul_le_mul (abs_pow_le_one_add_sq hj t) hpow (norm_nonneg _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left ((mul_le_mul (mul_le_mul_of_nonneg_left hM_pow hn_pos.le)
      (h_diff (t / r)) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      (by positivity))).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin
        (Real.exp_pos _).le) (by positivity))).trans_eq (by ring)

private lemma integrable_fourier_deriv_integrand {g : ℝ → ℂ} {j : ℕ} (x : ℝ)
    (hg_cont : Continuous g) (hg_int : Integrable (fun t : ℝ ↦ |t| ^ j * ‖g t‖)) :
    Integrable (fun t : ℝ ↦ (-Complex.I * (t : ℂ)) ^ j *
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * g t) :=
  hg_int.mono' (by fun_prop : Continuous fun t : ℝ ↦ (-Complex.I * (t : ℂ)) ^ j *
    Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * g t).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by rw [norm_fourier_deriv_integrand])

/-- **Smooth (`C^2_0`) Local Central Limit Theorem** for sums of i.i.d. centered real RVs with
variance `σ² > 0`, finite third absolute moment, and polynomial characteristic-function decay:
for large `n`, `S_n = n^(-1/2) ∑_{i < n} X_i` has a `C^2_0` density `f_n` whose values and first
two derivatives converge uniformly on `ℝ` at rate `O(n^(-1/2))` to the `N(0, σ²)` density. -/
theorem smooth_local_clt_c2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ n : ℕ, IdentDistrib (X n) (X 0) P P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : variance (X 0) P = σ ^ 2)
    (hmom3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P)
    (hdecay : ∃ C α : ℝ, 0 < α ∧ ∀ t : ℝ, ‖charFun (P.map (X 0)) t‖ ≤ C * (1 + |t|) ^ (-α)) :
    ∃ N₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ f : ℕ → ℝ → ℝ,
      ∀ n : ℕ, N₀ ≤ n →
        P.map (fun ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.range n, X i ω) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (f n x)) ∧
        (∀ x : ℝ, 0 ≤ f n x) ∧ ContDiff ℝ 2 (f n) ∧
        (∀ j ≤ 2, ∀ x : ℝ, |iteratedDeriv j (f n) x - iteratedDeriv j
          (fun y : ℝ ↦ (2 * Real.pi * σ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-y ^ 2 / (2 * σ ^ 2))) x| ≤ K * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        Tendsto (f n) (cocompact ℝ) (𝓝 0) ∧ Tendsto (deriv (f n)) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (iteratedDeriv 2 (f n)) (cocompact ℝ) (𝓝 0) := by
  classical
  rcases hdecay with ⟨C, α, hα, hdecay⟩
  let S : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.range n, X i ω
  have hXn_meas (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  let φ : ℝ → ℂ := charFun (P.map (X 0))
  have hC_nonneg : 0 ≤ C := by simpa using (norm_nonneg (φ 0)).trans (hdecay 0)
  let ρ₃ := ∫ ω, |X 0 ω| ^ 3 ∂P; let ε := min σ⁻¹ (3 * σ ^ 2 / (2 * (ρ₃ + 1)))
  have hρ₃ : 0 ≤ ρ₃ := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (X 0 ω)) 3
  have hε : 0 < ε := lt_min (inv_pos.mpr hσ) (div_pos (by positivity) (by positivity))
  let g_σ : ℝ → ℂ := fun t ↦ Complex.exp (-((σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hXn_meas 0)).mpr inferInstance
  obtain ⟨δ, hδ0, hδ1, hδ_bound⟩ := exists_norm_charFun_le_lt_one_of_decay hα hdecay hε
  let k₀ : ℕ := Nat.ceil (4 / α) + 1
  have hk₀_alpha : 4 ≤ (k₀ : ℝ) * α :=
    (div_le_iff₀ hα).mp ((Nat.le_ceil (4 / α)).trans (by exact_mod_cast Nat.le_succ _))
  have hchar_sum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
      charFun (P.map (S n)) t = (φ (t / Real.sqrt (n : ℝ))) ^ n := by
    rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun i _ ↦ hXn_meas i),
      congrFun (iIndepFun.charFun_map_fun_finsetSum_eq_prod (s := Finset.range n)
        (fun i _ ↦ hXn_meas i) (hindep.restrict (Finset.range n)))
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * t), Finset.prod_apply]
    simp_rw [fun i ↦ (hident i).map_eq, show (n : ℝ) ^ (-(1 / 2 : ℝ)) * t = t / Real.sqrt n by
      rw [Real.rpow_neg (Nat.cast_pos.mpr hn).le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm],
      Finset.prod_const, Finset.card_range]; rfl
  obtain ⟨h_local_diff, h_local_norm⟩ := local_charFun_bounds P (hXn_meas 0) hmean hσ hvar hmom3
  have hjb_int : Integrable (fun u : ℝ ↦ (1 + |u|) ^ (-2 : ℝ)) := by
    simpa [Real.norm_eq_abs] using integrable_one_add_norm (E := ℝ) (μ := volume)
      (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)
  have hint_char_pow2 (n : ℕ) (hn : k₀ ≤ n) :
      Integrable (fun t : ℝ ↦ |t| ^ 2 * ‖charFun (P.map (S n)) t‖) := by
    have hn1 : 1 ≤ n := le_trans (Nat.succ_pos _) hn
    let r := Real.sqrt (n : ℝ); have hr_pos : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    simp_rw [hchar_sum hn1, norm_pow]
    refine ((hjb_int.comp_div hr_pos.ne').const_mul ((n : ℝ) * C ^ k₀)).mono'
      (((continuous_abs.pow 2).mul (((continuous_charFun (μ := P.map (X 0))).comp
        (continuous_id.div_const r)).norm.pow n)).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul ((show |t| ^ 2 ≤ 1 + |t| ^ 2 by linarith).trans
      (one_add_sq_le_mul_one_add_rpow hn1 t)) ((pow_le_pow_of_le_one (norm_nonneg _)
        (norm_charFun_le_one _) hn).trans (norm_charFun_pow_tail_le hC_nonneg hdecay hk₀_alpha
        (t / r))) (pow_nonneg (norm_nonneg _) n) (by positivity)).trans_eq
      (by rw [show Real.sqrt (n : ℝ) = r from rfl, ← one_add_sq_mul_neg_four_eq (t / r)]; ring)
  let G₁ : ℝ → ℝ := fun t ↦ Real.exp (-(σ ^ 2 * t ^ 2 / 8)) *
    ((1 + |t| ^ 2) * ((ρ₃ / 6) * |t| ^ 3 + (σ ^ 4 / 8) * t ^ 4))
  let I8 (m : ℕ) := integrable_abs_pow_mul_exp_neg_mul_sq m (by positivity : 0 < σ ^ 2 / 8)
  have hG₁_int : Integrable G₁ := ((((I8 3).const_mul (ρ₃ / 6)).add
    ((I8 4).const_mul (σ ^ 4 / 8))).add (((I8 5).const_mul (ρ₃ / 6)).add
      ((I8 6).const_mul (σ ^ 4 / 8)))).congr (ae_of_all _ fun t ↦ by
    dsimp [G₁]; rw [show -(σ ^ 2 * t ^ 2 / 8) = -(σ ^ 2 / 8) * t ^ 2 by ring,
      show |t| ^ 5 = |t| ^ 2 * |t| ^ 3 by ring, show |t| ^ 6 = |t| ^ 2 * |t| ^ 4 by ring,
      show t ^ 4 = |t| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]; ring)
  let G₃ : ℝ → ℝ := fun t ↦ ε⁻¹ * (|t| * (1 + |t| ^ 2) * Real.exp (-(σ ^ 2 * t ^ 2 / 2)))
  let I2 (m : ℕ) := integrable_abs_pow_mul_exp_neg_mul_sq m (half_pos (sq_pos_of_pos hσ))
  have hG₃_int : Integrable G₃ := (((I2 1).add (I2 3)).const_mul ε⁻¹).congr (ae_of_all _ fun t ↦
    by dsimp [G₃]; rw [show -(σ ^ 2 * t ^ 2 / 2) = -(σ ^ 2 / 2) * t ^ 2 by ring, pow_one,
      show |t| ^ 3 = |t| * |t| ^ 2 by ring]; ring)
  have hlim_shift : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * δ ^ (n - k₀)) atTop (𝓝 0) := by
    by_cases hδ_zero : δ = 0
    · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀ + 1, fun n hn ↦ by
        simp [hδ_zero, show n - k₀ ≠ 0 by omega]⟩)
    · have h0 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hδ0 hδ1).mul_const (δ ^ k₀)⁻¹
      rw [zero_mul] at h0; exact h0.congr' (eventually_atTop.mpr ⟨k₀, fun n hn ↦ by
        rw [← show δ ^ (n - k₀) * δ ^ k₀ = δ ^ n by rw [← pow_add, Nat.sub_add_cancel hn]]
        field_simp [pow_ne_zero k₀ hδ_zero]⟩)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_shift.eventually (Iic_mem_nhds one_pos))
  let K₁ := ∫ t, G₁ t; let K₃ := ∫ t, G₃ t
  let K₂ := C ^ k₀ * ∫ u, (1 + |u|) ^ (-2 : ℝ); let K := (2 * Real.pi)⁻¹ * (K₁ + K₂ + K₃)
  have hK₂_nonneg : 0 ≤ K₂ := mul_nonneg (pow_nonneg hC_nonneg k₀)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)
  refine ⟨max 2 (max k₀ N₁), K, mul_nonneg (by positivity) (add_nonneg (add_nonneg
    (integral_nonneg fun _ ↦ by dsimp [G₁]; positivity) hK₂_nonneg)
    (integral_nonneg fun _ ↦ by dsimp [G₃]; positivity)),
    fun n ↦ (P.map (S n)).charFunDensity, fun n hnN₀ ↦ ?_⟩
  simp only [max_le_iff] at hnN₀; rcases hnN₀ with ⟨hn2, hnk₀, hnN₁⟩
  have hn1 : 1 ≤ n := le_trans (by decide) hn2; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let r := Real.sqrt (n : ℝ); have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hr_inv_eq : r⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  have hint_n := hint_char_pow2 n hnk₀
  have : IsProbabilityMeasure (P.map (S n)) := (Measure.isProbabilityMeasure_map_iff
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ hXn_meas i).const_mul _)).mpr inferInstance
  refine ⟨eq_withDensity_charFunDensity_of_integrable_abs_pow hint_n,
    fun x ↦ Measure.charFunDensity_nonneg x, contDiff_charFunDensity hint_n, fun j hj x ↦ ?_,
    by simpa using tendsto_iteratedDeriv_charFunDensity_cocompact (by decide : 0 ≤ 2) hint_n,
    by simpa using tendsto_iteratedDeriv_charFunDensity_cocompact (by decide : 1 ≤ 2) hint_n,
    tendsto_iteratedDeriv_charFunDensity_cocompact (j := 2) le_rfl hint_n⟩
  have hg_int : Integrable (fun t : ℝ ↦ |t| ^ j * ‖g_σ t‖) := integrable_gaussian_pow hσ j
  have h_int1 := integrable_fourier_deriv_integrand x (continuous_charFun (μ := P.map (S n)))
    (integrable_abs_pow_mul_norm_charFun_of_le hj hint_n)
  have h_int2 := integrable_fourier_deriv_integrand x (by fun_prop) hg_int
  have hdiff_re : |iteratedDeriv j (P.map (S n)).charFunDensity x - iteratedDeriv j (fun y : ℝ ↦
      (2 * Real.pi * σ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-y ^ 2 / (2 * σ ^ 2))) x| ≤
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, |t| ^ j * ‖φ (t / r) ^ n - g_σ t‖ := by
    rw [iteratedDeriv_charFunDensity hj hint_n x, iteratedDeriv_gaussian_density_eq hσ j x,
      charFunDensityDeriv_def, fourierDensityDeriv, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Complex.sub_re, ← integral_sub h_int1 h_int2]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun t ↦ ?_)))
    dsimp only; rw [← mul_sub,
      norm_fourier_deriv_integrand (fun u ↦ charFun (P.map (S n)) u - g_σ u)]
    dsimp only [r]; rw [hchar_sum hn1 t]
  let I : Set ℝ := Set.Icc (-ε * r) (ε * r)
  have hphi_int : Integrable (fun t : ℝ ↦ |t| ^ j * ‖φ (t / r) ^ n‖) :=
    (integrable_abs_pow_mul_norm_charFun_of_le hj hint_n).congr
      (ae_of_all _ fun t ↦ by dsimp only [r]; rw [hchar_sum hn1 t])
  have hdiff_int : Integrable (fun t : ℝ ↦ |t| ^ j * ‖φ (t / r) ^ n - g_σ t‖) :=
    (h_int1.sub h_int2).norm.congr (ae_of_all _ fun t ↦ by
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, norm_fourier_deriv_integrand (fun u ↦ charFun (P.map (S n)) u - g_σ u)]
      dsimp only [r]; rw [hchar_sum hn1 t])
  have hI1 : ∫ t in I, |t| ^ j * ‖φ (t / r) ^ n - g_σ t‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * K₁ :=
    (setIntegral_mono_on hdiff_int.integrableOn (hG₁_int.const_mul _).integrableOn
      measurableSet_Icc fun t htI ↦ local_clt_inner_bound hσ h_local_diff h_local_norm hn2 hj
        rfl htI).trans ((setIntegral_le_integral (hG₁_int.const_mul _) (ae_of_all _ fun _ ↦
      by dsimp [G₁]; positivity)).trans_eq (integral_const_mul _ _))
  have hI2 : ∫ t in Iᶜ, |t| ^ j * ‖φ (t / r) ^ n‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * K₂ := by
    let A : ℝ := C ^ k₀ * ((n : ℝ) * δ ^ (n - k₀))
    have hbound (t : ℝ) (htIc : t ∈ Iᶜ) :
        |t| ^ j * ‖φ (t / r) ^ n‖ ≤ A * (1 + |t / r|) ^ (-2 : ℝ) := by
      have htr : ε ≤ |t / r| := by
        rw [abs_div, abs_of_pos hr_pos, le_div_iff₀ hr_pos]
        exact abs_ge_of_not_mem_Icc (by simpa [I, neg_mul] using htIc)
      rw [show ‖φ (t / r) ^ n‖ = ‖φ (t / r)‖ ^ (n - k₀) * ‖φ (t / r)‖ ^ k₀ by
        rw [norm_pow, ← pow_add, Nat.sub_add_cancel hnk₀]]
      refine (mul_le_mul ((abs_pow_le_one_add_sq hj t).trans
        (one_add_sq_le_mul_one_add_rpow hn1 t)) (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
        (hδ_bound _ htr) (n - k₀)) (norm_charFun_pow_tail_le hC_nonneg hdecay hk₀_alpha (t / r))
        (by positivity) (pow_nonneg hδ0 (n - k₀))) (by positivity) (by positivity)).trans_eq ?_
      dsimp only [A]; rw [← one_add_sq_mul_neg_four_eq (t / r)]; ring
    have h_n_delta : (n : ℝ) * r * δ ^ (n - k₀) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (n : ℝ) * r = r⁻¹ * (n : ℝ) ^ 2 by
        rw [← show r ^ 2 = (n : ℝ) from Real.sq_sqrt hn_pos.le]; field_simp [hr_pos.ne'],
        hr_inv_eq, mul_assoc]; exact mul_le_of_le_one_right (by positivity) (hN₁ n hnN₁)
    let J := (hjb_int.comp_div hr_pos.ne').const_mul A
    refine ((setIntegral_mono_on hphi_int.integrableOn J.integrableOn measurableSet_Icc.compl
      hbound).trans (setIntegral_le_integral J (ae_of_all _ fun _ ↦ by positivity))).trans ?_
    rw [integral_const_mul, Measure.integral_comp_div (fun u : ℝ ↦ (1 + |u|) ^ (-2 : ℝ)) r,
      abs_of_pos hr_pos, smul_eq_mul, show A * (r * ∫ u : ℝ, (1 + |u|) ^ (-2 : ℝ)) =
        ((n : ℝ) * r * δ ^ (n - k₀)) * K₂ by dsimp only [A, K₂]; ring]
    exact mul_le_mul_of_nonneg_right h_n_delta hK₂_nonneg
  have hI3 : ∫ t in Iᶜ, |t| ^ j * ‖g_σ t‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * K₃ := by
    refine (setIntegral_mono_on hg_int.integrableOn (hG₃_int.const_mul _).integrableOn
      measurableSet_Icc.compl fun t htIc ↦ ?_).trans ((setIntegral_le_integral
      (hG₃_int.const_mul _) (ae_of_all _ fun _ ↦ by dsimp [G₃]; positivity)).trans_eq
      (integral_const_mul _ _))
    have hmarkov : 1 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ε⁻¹ * |t| := by
      rw [← hr_inv_eq, show r⁻¹ * ε⁻¹ * |t| = (ε * r)⁻¹ * |t| by rw [mul_inv]; ring]
      exact (inv_mul_cancel₀ (mul_pos hε hr_pos).ne').symm.trans_le (mul_le_mul_of_nonneg_left
        (abs_ge_of_not_mem_Icc (by simpa [I, neg_mul] using htIc)) (by positivity))
    dsimp only [g_σ]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact (((mul_le_mul_of_nonneg_right (abs_pow_le_one_add_sq hj t) (Real.exp_pos _).le).trans_eq
      (one_mul _).symm).trans (mul_le_mul_of_nonneg_right hmarkov (by positivity))).trans_eq
      (by dsimp [G₃]; ring)
  have hI_tail : ∫ t in Iᶜ, |t| ^ j * ‖φ (t / r) ^ n - g_σ t‖ ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (K₂ + K₃) :=
    ((setIntegral_mono_on hdiff_int.integrableOn (hphi_int.add hg_int).integrableOn
      measurableSet_Icc.compl fun t _ ↦ (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
        (by positivity)).trans_eq (mul_add _ _ _)).trans_eq (integral_add hphi_int.integrableOn
      hg_int.integrableOn)).trans ((add_le_add hI2 hI3).trans_eq (mul_add _ _ _).symm)
  rw [← MeasureTheory.integral_add_compl measurableSet_Icc hdiff_int] at hdiff_re
  exact hdiff_re.trans ((mul_le_mul_of_nonneg_left (add_le_add hI1 hI_tail)
    (by positivity)).trans_eq (by dsimp [K]; ring))

/-! ### Nontrivial Uniform Witness -/

/-- The characteristic function of the uniform probability measure on `(-1, 1]` satisfies
`‖charFun (uniformMeasure (-1) 1) t‖ ≤ 2 * (1 + |t|) ^ (-1 : ℝ)` for all `t : ℝ`. -/
theorem norm_charFun_uniformMeasure_neg_one_one_le (t : ℝ) :
    ‖charFun (TauCeti.Probability.uniformMeasure (-1) 1) t‖ ≤ 2 * (1 + |t|) ^ (-1 : ℝ) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [Real.rpow_neg_one]; rcases le_or_gt |t| 1 with hle | hgt
  · exact (norm_charFun_le_one t).trans
      (by rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith)
  · have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
    have hexp (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℝ) * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (a : ℝ) * (t : ℂ) = ((a * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [TauCeti.Probability.charFun_uniformMeasure (by norm_num : (-1 : ℝ) < 1) ht_ne, norm_div,
      show ‖Complex.I * ((1 - (-1 : ℝ) : ℝ) : ℂ) * (t : ℂ)‖ = 2 * |t| by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, show (1 - (-1 : ℝ) : ℝ) = 2 by norm_num, abs_two]]
    refine ((div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (by rw [hexp 1, hexp (-1)]; norm_num)) (by positivity : 0 ≤ 2 * |t|)).trans_eq
      (by field_simp [abs_pos.mpr ht_ne] : 2 / (2 * |t|) = |t|⁻¹)).trans ?_
    rw [inv_le_iff_one_le_mul₀ (abs_pos.mpr ht_ne), mul_comm, ← mul_assoc, ← div_eq_mul_inv,
      one_le_div (by positivity : 0 < 1 + |t|)]; linarith

/-- Nontrivial i.i.d. uniform `(-1, 1]` realization of `smooth_local_clt_c2` on `ℕ → ℝ`. -/
theorem exists_smooth_local_clt_uniform_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ) (σ : ℝ),
      Nontrivial (ℕ → ℝ) ∧ IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ n : ℕ, IdentDistrib (X n) (X 0) P P) ∧ (∫ ω, X 0 ω ∂P = 0) ∧ 0 < σ ∧
      variance (X 0) P = σ ^ 2 ∧ Integrable (fun ω ↦ |X 0 ω| ^ 3) P ∧
      (∃ C α : ℝ, 0 < α ∧ ∀ t : ℝ, ‖charFun (P.map (X 0)) t‖ ≤ C * (1 + |t|) ^ (-α)) ∧
      ∃ N₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ f : ℕ → ℝ → ℝ, ∀ n : ℕ, N₀ ≤ n →
        P.map (fun ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.range n, X i ω) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (f n x)) ∧
        (∀ x : ℝ, 0 ≤ f n x) ∧ ContDiff ℝ 2 (f n) ∧
        (∀ j ≤ 2, ∀ x : ℝ, |iteratedDeriv j (f n) x - iteratedDeriv j
          (fun y : ℝ ↦ (2 * Real.pi * σ ^ 2) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-y ^ 2 / (2 * σ ^ 2))) x| ≤ K * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        Tendsto (f n) (cocompact ℝ) (𝓝 0) ∧ Tendsto (deriv (f n)) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (iteratedDeriv 2 (f n)) (cocompact ℝ) (𝓝 0) := by
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n; let σ : ℝ := Real.sqrt (1 / 3)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hmp (n : ℕ) : MeasurePreserving (X n) P μ := measurePreserving_eval_infinitePi _ n
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (n : ℕ) : IdentDistrib (X n) (X 0) P P := ⟨(hmp n).measurable.aemeasurable,
    (hmp 0).measurable.aemeasurable, by rw [(hmp n).map_eq, (hmp 0).map_eq]⟩
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    change ∫ ω, id (X 0 ω) ∂P = 0
    rw [← integral_map (hmp 0).measurable.aemeasurable measurable_id.aestronglyMeasurable,
      (hmp 0).map_eq]; dsimp [id, μ]
    rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]; norm_num
  have hvar : variance (X 0) P = σ ^ 2 := by
    rw [show X 0 = id ∘ X 0 from rfl, ← ProbabilityTheory.variance_map
      measurable_id.aemeasurable (hmp 0).measurable.aemeasurable, (hmp 0).map_eq,
      TauCeti.Probability.variance_id_uniformMeasure (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hmom3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P := (hmp 0).integrable_comp_of_integrable
    (TauCeti.Probability.integrable_uniformMeasure
      (((continuous_abs.pow 3).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self))
  have hdecay : ∃ C α : ℝ, 0 < α ∧
      ∀ t : ℝ, ‖charFun (P.map (X 0)) t‖ ≤ C * (1 + |t|) ^ (-α) := ⟨2, 1, one_pos, fun t ↦ by
    rw [(hmp 0).map_eq]; exact norm_charFun_uniformMeasure_neg_one_one_le t⟩
  exact ⟨P, X, σ, inferInstance, inferInstance, hindep, hident, hmean, hσ, hvar, hmom3, hdecay,
    smooth_local_clt_c2 P hindep hident hmean hσ hvar hmom3 hdecay⟩

end ProbabilityTheory
