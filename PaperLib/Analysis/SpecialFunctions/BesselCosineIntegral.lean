module

public import PaperLib.Analysis.Fourier.HankelTransform

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bateman's Bessel-Cosine Integral and Gaussian Approximate-Identity Asymptotics

This module establishes Bateman's Fourier-cosine integral of the order-zero Bessel function with
Gaussian damping,
$$I_{\varepsilon}(\eta, \xi, z)
  = \int_0^{\infty} e^{-\varepsilon b^2} \cos(\xi b) J_0\bigl(\eta \sqrt{z^2 + b^2}\bigr)\,db,$$
its exact representation via the angular Bessel integral, Fubini's theorem, the Gaussian Fourier
transform, and the sine substitution $u = \eta \sin\theta$, together with uniform sub-critical
convergence for $|\xi| < \eta$, uniform super-critical vanishing for $|\xi| > \eta$, and
integrated-family limits on compact intervals.

## Main declarations

* `Real.besselJ_zero_eq_angular_integral`, `Real.besselJ_zero_eq_angular_real_integral`: angular
  representation of $J_0(\eta\sqrt{z^2 + b^2})$ on $[-\pi, \pi]$.
* `Real.integrable_exp_neg_mul_sq_cos_besselJ_zero`,
  `Real.integrableOn_exp_neg_mul_sq_cos_besselJ_zero`,
  `Real.abs_integral_exp_neg_mul_sq_cos_besselJ_zero_le`,
  `Real.continuous_integral_exp_neg_mul_sq_cos_besselJ_zero`: integrability, uniform bound, and
  continuity in $z$ for $\varepsilon > 0$.
* `Real.integrableOn_inv_sqrt_sq_sub_sq`, `Real.integral_inv_sqrt_sq_sub_sq`,
  `Real.integral_exp_neg_mul_sq_cos_besselJ_zero_eq`,
  `Real.integral_exp_neg_mul_sq_cos_besselJ_zero_eq_single`: Chebyshev-weight integral
  $\int_{-\eta}^{\eta} (\eta^2 - u^2)^{-1/2}\,du = \pi$ and Bateman's Gaussian approximate-identity
  formulas.
* `Real.tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt`,
  `Real.tendsto_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt`: uniform convergence on compact
  $z$-intervals $[-Z, Z]$ and pointwise convergence as $\varepsilon \to 0^+$ in the sub-critical
  regime $|\xi| < \eta$ to $\cos(z\sqrt{\eta^2 - \xi^2}) / \sqrt{\eta^2 - \xi^2}$.
* `Real.abs_integral_exp_neg_mul_sq_cos_besselJ_zero_le_of_abs_gt`,
  `Real.tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt`,
  `Real.tendsto_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt`: quantitative bound and
  uniform vanishing on all of $\mathbb{R}$ in the super-critical regime $|\xi| > \eta$.
* `Real.tendsto_integral_Icc_mul_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt`,
  `Real.tendsto_integral_Icc_mul_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt`,
  `Real.tendsto_integral_mul_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt`: integrated-family
  limits against $L^1$ test functions on $[a, b]$ and $\mathbb{R}$.
* `Real.tendsto_integral_exp_neg_mul_sq_besselJ_zero_one`,
  `Real.integral_exp_neg_mul_sq_besselJ_zero_pos`,
  `Real.tendsto_integral_exp_neg_mul_sq_cos_two_besselJ_zero`: concrete Weber--Lipschitz and
  super-critical witnesses.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Real

/-! ### Angular integral representation and basic integrability -/

/-- Complex angular representation of $J_0(\eta \sqrt{z^2 + b^2})$ on $[-\pi, \pi]$. -/
theorem besselJ_zero_eq_angular_integral (η z b : ℝ) :
    (besselJ 0 (η * √(z ^ 2 + b ^ 2)) : ℂ) =
      (2 * (π : ℂ))⁻¹ *
        ∫ θ in (-π)..π, Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ)) := by
  let w : ℂ := (z : ℂ) + (b : ℂ) * Complex.I
  have hw_norm : ‖w‖ = √(z ^ 2 + b ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg w) (sqrt_nonneg _)).mp ?_
    rw [sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq]
    simp [w, Complex.normSq_apply, sq]
  have hcos : √(z ^ 2 + b ^ 2) * cos (Complex.arg w) = z := by
    simpa [w, hw_norm] using Complex.norm_mul_cos_arg w
  have hsin : √(z ^ 2 + b ^ 2) * sin (Complex.arg w) = b := by
    simpa [w, hw_norm] using Complex.norm_mul_sin_arg w
  have htrig (θ : ℝ) :
      z * cos θ + b * sin θ = √(z ^ 2 + b ^ 2) * cos (θ - Complex.arg w) := by
    calc z * cos θ + b * sin θ
        = (√(z ^ 2 + b ^ 2) * cos (Complex.arg w)) * cos θ +
            (√(z ^ 2 + b ^ 2) * sin (Complex.arg w)) * sin θ := by rw [hcos, hsin]
      _ = √(z ^ 2 + b ^ 2) * (cos θ * cos (Complex.arg w) + sin θ * sin (Complex.arg w)) := by ring
      _ = √(z ^ 2 + b ^ 2) * cos (θ - Complex.arg w) := by rw [cos_sub]
  have hcongr :
      (∫ θ in (-π)..π, Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ))) =
        ∫ θ in (-π)..π,
          Complex.exp (Complex.I * (((0 : ℤ) : ℂ) * θ -
            ((η * √(z ^ 2 + b ^ 2) : ℝ) : ℂ) * cos (θ - Complex.arg w))) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [htrig θ]
    congr 1
    push_cast
    ring
  rw [hcongr, Complex.integral_exp_angular_sub_besselJ 0 (Complex.arg w)]
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  have hJ0 : (besselJ 0 (η * √(z ^ 2 + b ^ 2)) : ℂ) =
      Complex.besselJ 0 ((η * √(z ^ 2 + b ^ 2) : ℝ) : ℂ) := by
    simpa using ofReal_besselJ_natCast 0 (η * √(z ^ 2 + b ^ 2))
  simp only [Int.cast_zero, zpow_zero, mul_one]
  rw [show Complex.I * 0 * (Complex.arg w : ℂ) = 0 by ring, Complex.exp_zero, mul_one, ← hJ0,
    inv_mul_cancel_left₀ hpi]

/-- Real angular representation of $J_0(\eta \sqrt{z^2 + b^2})$ on $[-\pi, \pi]$. -/
theorem besselJ_zero_eq_angular_real_integral (η z b : ℝ) :
    besselJ 0 (η * √(z ^ 2 + b ^ 2)) =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, cos (η * (z * cos θ + b * sin θ)) := by
  have hc := congrArg Complex.re (besselJ_zero_eq_angular_integral η z b)
  rw [Complex.ofReal_re] at hc
  have hinv : ((2 * (π : ℂ))⁻¹ : ℂ) = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ)))
      volume (-π) π :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ))).intervalIntegrable _ _
  rw [hc, hinv, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re hint]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have harg : -Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ) =
      ((-(η * (z * cos θ + b * sin θ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [RCLike.re_to_complex, harg, Complex.exp_ofReal_mul_I_re, cos_neg]

private lemma abs_besselJ_zero_le_one (x : ℝ) : |besselJ 0 x| ≤ 1 := by
  simpa using abs_besselJ_natCast_le_one 0 x

private lemma continuous_integrand (ε η ξ z : ℝ) :
    Continuous fun b : ℝ ↦ exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) := by
  have hb1 : Continuous fun b : ℝ ↦ exp (-ε * b ^ 2) * cos (ξ * b) := by fun_prop
  have hb2 : Continuous fun b : ℝ ↦ η * √(z ^ 2 + b ^ 2) :=
    continuous_const.mul (Continuous.sqrt (continuous_const.add (continuous_pow 2)))
  have hb3 : Continuous fun b : ℝ ↦ besselJ 0 (η * √(z ^ 2 + b ^ 2)) := by
    rw [show (fun b : ℝ ↦ besselJ 0 (η * √(z ^ 2 + b ^ 2))) =
        besselJ ((0 : ℕ) : ℝ) ∘ fun b : ℝ ↦ η * √(z ^ 2 + b ^ 2) by ext b; simp]
    exact (continuous_besselJ_natCast 0).comp hb2
  exact hb1.mul hb3

/-- Global Lebesgue integrability on $\mathbb{R}$ of the Gaussian-damped cosine-Bessel integrand. -/
theorem integrable_exp_neg_mul_sq_cos_besselJ_zero {ε : ℝ} (hε : 0 < ε) (η ξ z : ℝ) :
    Integrable fun b : ℝ ↦
      exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) := by
  refine (integrable_exp_neg_mul_sq hε).mono'
    (continuous_integrand ε η ξ z).aestronglyMeasurable (ae_of_all _ fun b ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  calc exp (-ε * b ^ 2) * |cos (ξ * b)| * |besselJ 0 (η * √(z ^ 2 + b ^ 2))|
      ≤ exp (-ε * b ^ 2) * 1 * 1 := by
        gcongr
        · exact abs_cos_le_one _
        · exact abs_besselJ_zero_le_one _
    _ = exp (-ε * b ^ 2) := by ring

/-- Half-line Lebesgue integrability on $(0, \infty)$ of the Gaussian-damped cosine-Bessel
integrand. -/
theorem integrableOn_exp_neg_mul_sq_cos_besselJ_zero {ε : ℝ} (hε : 0 < ε) (η ξ z : ℝ) :
    IntegrableOn (fun b : ℝ ↦
      exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))) (Ioi 0) :=
  (integrable_exp_neg_mul_sq_cos_besselJ_zero hε η ξ z).integrableOn

private lemma integral_exp_neg_mul_sq_Ioi {ε : ℝ} (hε : 0 < ε) :
    ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) = √(π / ε) / 2 := by
  have hint := integrable_exp_neg_mul_sq hε
  have hadd := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := by ext x; simp
  have hneg : ∫ b in Iic (0 : ℝ), exp (-ε * b ^ 2) = ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) := by
    rw [integral_Iic_eq_integral_Iio]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun b : ℝ ↦ exp (-ε * b ^ 2)) (Ioi 0)
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
    change ∫ b in Neg.neg ⁻¹' Ioi (0 : ℝ), exp (-ε * (-b) ^ 2) = _ at hmp
    rw [hpre] at hmp
    simpa [neg_sq] using hmp
  rw [hcompl, hneg, ← two_mul, integral_gaussian ε] at hadd
  linarith

/-- Uniform $z$-independent bound
$|I_\varepsilon(\eta, \xi, z)| \le \frac{1}{2}\sqrt{\pi / \varepsilon}$ for $\varepsilon > 0$. -/
theorem abs_integral_exp_neg_mul_sq_cos_besselJ_zero_le {ε : ℝ} (hε : 0 < ε) (η ξ z : ℝ) :
    |∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))| ≤
      √(π / ε) / 2 := by
  have hle : ‖∫ b in Ioi (0 : ℝ),
      exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))‖ ≤
      ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) := by
    refine norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq hε).integrableOn ?_
    filter_upwards with b
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-ε * b ^ 2) * |cos (ξ * b)| * |besselJ 0 (η * √(z ^ 2 + b ^ 2))|
        ≤ exp (-ε * b ^ 2) * 1 * 1 := by
          gcongr
          · exact abs_cos_le_one _
          · exact abs_besselJ_zero_le_one _
      _ = exp (-ε * b ^ 2) := by ring
  rw [Real.norm_eq_abs, integral_exp_neg_mul_sq_Ioi hε] at hle
  exact hle

/-- Continuity of $z \mapsto I_\varepsilon(\eta, \xi, z)$ on $\mathbb{R}$ for every
$\varepsilon > 0$. -/
theorem continuous_integral_exp_neg_mul_sq_cos_besselJ_zero {ε : ℝ} (hε : 0 < ε) (η ξ : ℝ) :
    Continuous fun z : ℝ ↦
      ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) := by
  refine continuous_of_dominated (F := fun z b ↦
      exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)))
    (fun z ↦ (continuous_integrand ε η ξ z).aestronglyMeasurable)
    (fun z ↦ ae_of_all _ fun b ↦ ?_) (integrable_exp_neg_mul_sq hε).integrableOn
    (ae_of_all _ fun b ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-ε * b ^ 2) * |cos (ξ * b)| * |besselJ 0 (η * √(z ^ 2 + b ^ 2))|
        ≤ exp (-ε * b ^ 2) * 1 * 1 := by
          gcongr
          · exact abs_cos_le_one _
          · exact abs_besselJ_zero_le_one _
      _ = exp (-ε * b ^ 2) := by ring
  · have hz : Continuous fun z : ℝ ↦ η * √(z ^ 2 + b ^ 2) :=
      continuous_const.mul (Continuous.sqrt ((continuous_pow 2).add continuous_const))
    have hcont : Continuous fun z : ℝ ↦ besselJ 0 (η * √(z ^ 2 + b ^ 2)) := by
      rw [show (fun z : ℝ ↦ besselJ 0 (η * √(z ^ 2 + b ^ 2))) =
          besselJ ((0 : ℕ) : ℝ) ∘ fun z : ℝ ↦ η * √(z ^ 2 + b ^ 2) by ext z; simp]
      exact (continuous_besselJ_natCast 0).comp hz
    exact continuous_const.mul hcont

/-! ### Bateman's Gaussian approximate-identity representation -/

private lemma image_mul_sin_Ioo {η : ℝ} (hη : 0 < η) :
    (fun θ : ℝ ↦ η * sin θ) '' Ioo (-(π / 2)) (π / 2) = Ioo (-η) η := by
  ext u
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h1 : -1 < sin θ := by
      simpa using sin_lt_sin_of_lt_of_le_pi_div_two le_rfl (by linarith [hθ.2]) hθ.1
    have h2 : sin θ < 1 := by
      simpa using sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1]) le_rfl hθ.2
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hu
    have hu_div : u / η ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, le_div_iff₀ hη, div_le_iff₀ hη]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨θ, hθ, hsin⟩ := surjOn_sin hu_div
    refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, ?_⟩
    · intro h
      have hs : sin θ = -1 := by rw [← h]; simp
      rw [hs] at hsin
      have : u = -η := by
        calc u = (u / η) * η := (div_mul_cancel₀ u hη.ne').symm
          _ = -η := by rw [← hsin]; ring
      linarith [hu.1]
    · intro h
      have hs : sin θ = 1 := by rw [h]; simp
      rw [hs] at hsin
      have : u = η := by
        calc u = (u / η) * η := (div_mul_cancel₀ u hη.ne').symm
          _ = η := by rw [← hsin]; ring
      linarith [hu.2]
    · exact (mul_div_cancel₀ u hη.ne').symm ▸ congrArg (η * ·) hsin

private lemma injOn_mul_sin_Ioo {η : ℝ} (hη : 0 < η) :
    InjOn (fun θ : ℝ ↦ η * sin θ) (Ioo (-(π / 2)) (π / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ h
  have hs : sin θ₁ = sin θ₂ := mul_left_cancel₀ hη.ne' h
  exact injOn_sin (Ioo_subset_Icc_self hθ₁) (Ioo_subset_Icc_self hθ₂) hs

private lemma hasDerivWithinAt_mul_sin (η θ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ η * sin t) (η * cos θ) (Ioo (-(π / 2)) (π / 2)) θ :=
  ((hasDerivAt_sin θ).const_mul η).hasDerivWithinAt

private lemma sqrt_sq_sub_mul_sin_sq {η θ : ℝ} (hη : 0 < η)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    √(η ^ 2 - (η * sin θ) ^ 2) = η * cos θ := by
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo hθ
  have hid : η ^ 2 - (η * sin θ) ^ 2 = (η * cos θ) ^ 2 := by
    have htrig : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    calc η ^ 2 - (η * sin θ) ^ 2 = η ^ 2 * (1 - sin θ ^ 2) := by ring
      _ = η ^ 2 * cos θ ^ 2 := by rw [htrig]
      _ = (η * cos θ) ^ 2 := by ring
  rw [hid, sqrt_sq (mul_pos hη hcos).le]

/-- Integrability of the Chebyshev arc-length weight $u \mapsto (\eta^2 - u^2)^{-1/2}$ on
$(-\eta, \eta)$ for $\eta > 0$. -/
theorem integrableOn_inv_sqrt_sq_sub_sq {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun u : ℝ ↦ (√(η ^ 2 - u ^ 2))⁻¹) (Ioo (-η) η) := by
  rw [← image_mul_sin_Ioo hη,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ hasDerivWithinAt_mul_sin η θ) (injOn_mul_sin_Ioo hη)]
  have hcongr : EqOn (fun θ : ℝ ↦ |η * cos θ| • (√(η ^ 2 - (η * sin θ) ^ 2))⁻¹)
      (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-(π / 2)) (π / 2)) := by
    intro θ hθ
    dsimp only
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo hθ
    have hpos : 0 < η * cos θ := mul_pos hη hcos
    rw [smul_eq_mul, abs_of_pos hpos, sqrt_sq_sub_mul_sin_sq hη hθ, mul_inv_cancel₀ hpos.ne']
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-(π / 2)) (π / 2)) :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  exact h1.congr_fun (fun θ hθ ↦ (hcongr hθ).symm) measurableSet_Ioo

/-- Exact Chebyshev weight integral $\int_{-\eta}^{\eta} (\eta^2 - u^2)^{-1/2}\,du = \pi$ for
$\eta > 0$. -/
theorem integral_inv_sqrt_sq_sub_sq {η : ℝ} (hη : 0 < η) :
    ∫ u in Ioo (-η) η, (√(η ^ 2 - u ^ 2))⁻¹ = π := by
  rw [← image_mul_sin_Ioo hη,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ hasDerivWithinAt_mul_sin η θ) (injOn_mul_sin_Ioo hη)]
  have hcongr : EqOn (fun θ : ℝ ↦ |η * cos θ| • (√(η ^ 2 - (η * sin θ) ^ 2))⁻¹)
      (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-(π / 2)) (π / 2)) := by
    intro θ hθ
    dsimp only
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo hθ
    have hpos : 0 < η * cos θ := mul_pos hη hcos
    rw [smul_eq_mul, abs_of_pos hpos, sqrt_sq_sub_mul_sin_sq hη hθ, mul_inv_cancel₀ hpos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos]),
    smul_eq_mul, mul_one]
  ring

/-- Integrability on $(-\eta, \eta)$ of the single-Gaussian Bateman kernel integrand. -/
theorem integrableOn_cos_mul_sqrt_div_sqrt_mul_exp {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (ξ z : ℝ) :
    IntegrableOn (fun u : ℝ ↦
      (cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) * exp (-(u - ξ) ^ 2 / (4 * ε)))
      (Ioo (-η) η) := by
  refine (integrableOn_inv_sqrt_sq_sub_sq hη).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hsq : 0 < √(η ^ 2 - u ^ 2) := sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hsq,
      abs_of_pos (exp_pos (-(u - ξ) ^ 2 / (4 * ε))), div_eq_mul_inv]
    have hexp : exp (-(u - ξ) ^ 2 / (4 * ε)) ≤ 1 := by
      rw [exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc |cos (z * √(η ^ 2 - u ^ 2))| * (√(η ^ 2 - u ^ 2))⁻¹ * exp (-(u - ξ) ^ 2 / (4 * ε))
        ≤ 1 * (√(η ^ 2 - u ^ 2))⁻¹ * 1 := by
          gcongr
          exact abs_cos_le_one _
      _ = (√(η ^ 2 - u ^ 2))⁻¹ := by ring

private lemma even_integrand (ε η ξ z b : ℝ) :
    exp (-ε * (-b) ^ 2) * cos (ξ * (-b)) * besselJ 0 (η * √(z ^ 2 + (-b) ^ 2)) =
      exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) := by
  simp only [neg_sq, mul_neg, cos_neg]

private lemma integrable_cexp_fourier_gaussian {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Integrable fun b : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (b : ℂ)) * Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2) := by
  refine (integrable_exp_neg_mul_sq hε).mono' (by fun_prop) (ae_of_all _ fun b ↦ ?_)
  have h1 : ‖Complex.exp (Complex.I * (t : ℂ) * (b : ℂ))‖ = 1 := by
    rw [show Complex.I * (t : ℂ) * (b : ℂ) = ((t * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2)‖ = exp (-ε * b ^ 2) := by
    rw [show -(ε : ℂ) * (b : ℂ) ^ 2 = ((-ε * b ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  rw [norm_mul, h1, h2, one_mul]

private lemma cexp_fourier_gaussian_real {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫ b : ℝ, Complex.exp (Complex.I * (t : ℂ) * (b : ℂ)) *
        Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2) =
      (√(π / ε) : ℂ) * ((exp (-t ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
  have hre : (0 : ℝ) < (ε : ℂ).re := by simpa using hε
  rw [fourierIntegral_gaussian hre (t : ℂ)]
  have hsqrt : ((π : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) = (√(π / ε) : ℂ) := by
    rw [← Complex.ofReal_div, sqrt_eq_rpow,
      Complex.ofReal_cpow (div_pos pi_pos hε).le]
    norm_num
  have hexp : Complex.exp (-(t : ℂ) ^ 2 / (4 * (ε : ℂ))) =
      ((exp (-t ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hsqrt, hexp]

private lemma integral_b_inner {ε : ℝ} (hε : 0 < ε) (η ξ z θ : ℝ) :
    ∫ b : ℝ, (exp (-ε * b ^ 2) * cos (ξ * b) : ℝ) *
        Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) *
        (((1 / 2 : ℝ) * √(π / ε) : ℝ) : ℂ) *
        ((exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) +
          exp (-(η * sin θ + ξ) ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
  have hsplit (b : ℝ) :
      ((exp (-ε * b ^ 2) * cos (ξ * b) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ)) =
        (Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) * (1 / 2 : ℂ)) *
          (Complex.exp (Complex.I * ((ξ - η * sin θ : ℝ) : ℂ) * (b : ℂ)) *
              Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2) +
            Complex.exp (Complex.I * ((-(ξ + η * sin θ) : ℝ) : ℂ) * (b : ℂ)) *
              Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2)) := by
    have hcos : (cos (ξ * b) : ℂ) =
        (Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ)) +
          Complex.exp (-Complex.I * (ξ : ℂ) * (b : ℂ))) / 2 := by
      have h1 : Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ)) =
          (cos (ξ * b) : ℂ) + Complex.I * (sin (ξ * b) : ℂ) := by
        rw [show Complex.I * (ξ : ℂ) * (b : ℂ) = ((ξ * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        push_cast
        ring
      have h2 : Complex.exp (-Complex.I * (ξ : ℂ) * (b : ℂ)) =
          (cos (ξ * b) : ℂ) - Complex.I * (sin (ξ * b) : ℂ) := by
        rw [show -Complex.I * (ξ : ℂ) * (b : ℂ) = ((-(ξ * b) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [h1, h2]
      ring
    have hexp_split :
        Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((η * sin θ : ℝ) : ℂ) * (b : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp_real : ((exp (-ε * b ^ 2) : ℝ) : ℂ) = Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_mul, hcos, hexp_real, hexp_split]
    have he1 : Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ)) *
          Complex.exp (-Complex.I * ((η * sin θ : ℝ) : ℂ) * (b : ℂ)) =
        Complex.exp (Complex.I * ((ξ - η * sin θ : ℝ) : ℂ) * (b : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he2 : Complex.exp (-Complex.I * (ξ : ℂ) * (b : ℂ)) *
          Complex.exp (-Complex.I * ((η * sin θ : ℝ) : ℂ) * (b : ℂ)) =
        Complex.exp (Complex.I * ((-(ξ + η * sin θ) : ℝ) : ℂ) * (b : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2) *
          ((Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ)) +
            Complex.exp (-Complex.I * (ξ : ℂ) * (b : ℂ))) / 2) *
          (Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((η * sin θ : ℝ) : ℂ) * (b : ℂ)))
        = (Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) * (1 / 2 : ℂ)) *
            ((Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ)) *
                Complex.exp (-Complex.I * ((η * sin θ : ℝ) : ℂ) * (b : ℂ))) *
                Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2) +
              (Complex.exp (-Complex.I * (ξ : ℂ) * (b : ℂ)) *
                Complex.exp (-Complex.I * ((η * sin θ : ℝ) : ℂ) * (b : ℂ))) *
                Complex.exp (-(ε : ℂ) * (b : ℂ) ^ 2)) := by ring
      _ = _ := by rw [he1, he2]
  simp_rw [hsplit, integral_const_mul,
    integral_add (integrable_cexp_fourier_gaussian hε _) (integrable_cexp_fourier_gaussian hε _),
    cexp_fourier_gaussian_real hε]
  have hsq1 : (ξ - η * sin θ) ^ 2 = (η * sin θ - ξ) ^ 2 := by ring
  have hsq2 : (-(ξ + η * sin θ)) ^ 2 = (η * sin θ + ξ) ^ 2 := by ring
  rw [hsq1, hsq2]
  push_cast
  ring

private lemma integral_b_eq_angular_gaussian {ε : ℝ} (hε : 0 < ε) (η ξ z : ℝ) :
    ∫ b : ℝ, exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) =
      (2 * π)⁻¹ * ((1 / 2 : ℝ) * √(π / ε)) *
        ∫ θ in (-π)..π, cos (η * z * cos θ) *
          (exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) + exp (-(η * sin θ + ξ) ^ 2 / (4 * ε))) := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    ((exp (-ε * p.1 ^ 2) * cos (ξ * p.1) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((η * (z * cos p.2 + p.1 * sin p.2) : ℝ) : ℂ))
  have hΦ_int : Integrable Φ (volume.prod (volume.restrict (Ioc (-π) π))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ exp (-ε * p.1 ^ 2) * (1 : ℝ))
        (volume.prod (volume.restrict (Ioc (-π) π))) :=
      (integrable_exp_neg_mul_sq hε).mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    have hexp : ‖Complex.exp (-Complex.I * ((η * (z * cos p.2 + p.1 * sin p.2) : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((η * (z * cos p.2 + p.1 * sin p.2) : ℝ) : ℂ) =
          ((-(η * (z * cos p.2 + p.1 * sin p.2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), hexp,
      mul_one, mul_one]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have hint_real : Integrable (fun b : ℝ ↦
      exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))) :=
    integrable_exp_neg_mul_sq_cos_besselJ_zero hε η ξ z
  have hC : ((∫ b : ℝ, exp (-ε * b ^ 2) * cos (ξ * b) *
      besselJ 0 (η * √(z ^ 2 + b ^ 2)) : ℝ) : ℂ) =
      (2 * (π : ℂ))⁻¹ *
        ∫ θ in Ioc (-π) π,
          Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) *
            (((1 / 2 : ℝ) * √(π / ε) : ℝ) : ℂ) *
            ((exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) +
              exp (-(η * sin θ + ξ) ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_real]
    have hstep1 :
        (∫ b : ℝ, Complex.ofRealCLM (exp (-ε * b ^ 2) * cos (ξ * b) *
            besselJ 0 (η * √(z ^ 2 + b ^ 2)))) =
          (2 * (π : ℂ))⁻¹ * ∫ b : ℝ, ∫ θ in Ioc (-π) π, Φ (b, θ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
      rw [besselJ_zero_eq_angular_integral,
        intervalIntegral.integral_of_le (by linarith [pi_pos])]
      calc ((exp (-ε * b ^ 2) : ℝ) : ℂ) * ((cos (ξ * b) : ℝ) : ℂ) *
            ((2 * (π : ℂ))⁻¹ * ∫ θ in Ioc (-π) π,
              Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ)))
          = (2 * (π : ℂ))⁻¹ * (((exp (-ε * b ^ 2) * cos (ξ * b) : ℝ) : ℂ) *
              ∫ θ in Ioc (-π) π,
                Complex.exp (-Complex.I * ((η * (z * cos θ + b * sin θ) : ℝ) : ℂ))) := by
            rw [Complex.ofReal_mul]; ring
        _ = (2 * (π : ℂ))⁻¹ * ∫ θ in Ioc (-π) π, Φ (b, θ) := by
            rw [← integral_const_mul]
    rw [hstep1, integral_integral_swap hΦ_int]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    exact integral_b_inner hε η ξ z θ
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre
  have hθ_int : IntegrableOn (fun θ : ℝ ↦
      Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) *
        (((1 / 2 : ℝ) * √(π / ε) : ℝ) : ℂ) *
        ((exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) +
          exp (-(η * sin θ + ξ) ^ 2 / (4 * ε)) : ℝ) : ℂ)) (Ioc (-π) π) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hre_rhs :
      ((2 * (π : ℂ))⁻¹ *
        ∫ θ in Ioc (-π) π,
          Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) *
            (((1 / 2 : ℝ) * √(π / ε) : ℝ) : ℂ) *
            ((exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) +
              exp (-(η * sin θ + ξ) ^ 2 / (4 * ε)) : ℝ) : ℂ)).re =
        (2 * π)⁻¹ * ((1 / 2 : ℝ) * √(π / ε)) *
          ∫ θ in (-π)..π, cos (η * z * cos θ) *
            (exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) + exp (-(η * sin θ + ξ) ^ 2 / (4 * ε))) := by
    have hinv : ((2 * (π : ℂ))⁻¹ : ℂ) = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hθ_int,
      intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have hfun : (fun θ : ℝ ↦ Complex.reCLM
        (Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ)) *
          (((1 / 2 : ℝ) * √(π / ε) : ℝ) : ℂ) *
          ((exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) +
            exp (-(η * sin θ + ξ) ^ 2 / (4 * ε)) : ℝ) : ℂ))) =
        fun θ : ℝ ↦ ((1 / 2 : ℝ) * √(π / ε)) * (cos (η * z * cos θ) *
          (exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) + exp (-(η * sin θ + ξ) ^ 2 / (4 * ε)))) := by
      ext θ
      simp only [Complex.reCLM_apply]
      have h1 : (Complex.exp (-Complex.I * ((η * z * cos θ : ℝ) : ℂ))).re =
          cos (η * z * cos θ) := by
        rw [show -Complex.I * ((η * z * cos θ : ℝ) : ℂ) =
            ((-(η * z * cos θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, cos_neg]
      rw [mul_assoc, Complex.mul_re, ← Complex.ofReal_mul, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.ofReal_re, h1]
      ring
    rw [hfun, integral_const_mul, ← mul_assoc]
  exact hre.trans hre_rhs

/-- **Bateman's Gaussian approximate-identity representation**: for $\varepsilon > 0$, $\eta > 0$,
and $\xi, z \in \mathbb{R}$,
$$\int_0^\infty e^{-\varepsilon b^2}\cos(\xi b) J_0\bigl(\eta\sqrt{z^2 + b^2}\bigr)\,db
  = \frac{1}{4\sqrt{\pi\varepsilon}} \int_{-\eta}^{\eta}
    \frac{\cos\bigl(z\sqrt{\eta^2 - u^2}\bigr)}{\sqrt{\eta^2 - u^2}}
    \bigl(e^{-(u - \xi)^2 / (4\varepsilon)} + e^{-(u + \xi)^2 / (4\varepsilon)}\bigr)\,du.$$ -/
theorem integral_exp_neg_mul_sq_cos_besselJ_zero_eq {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (ξ z : ℝ) :
    ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) =
      (1 / (4 * √(π * ε))) *
        ∫ u in Ioo (-η) η,
          (cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) *
            (exp (-(u - ξ) ^ 2 / (4 * ε)) + exp (-(u + ξ) ^ 2 / (4 * ε))) := by
  have hhalf :
      ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) =
        (2 : ℝ)⁻¹ *
          ∫ b : ℝ, exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) := by
    have hint := integrable_exp_neg_mul_sq_cos_besselJ_zero hε η ξ z
    have hadd := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := by ext x; simp
    have hneg :
        ∫ b in Iic (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) =
          ∫ b in Ioi (0 : ℝ),
            exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) := by
      rw [integral_Iic_eq_integral_Iio]
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun b : ℝ ↦ exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))) (Ioi 0)
      have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
      change ∫ b in Neg.neg ⁻¹' Ioi (0 : ℝ),
        exp (-ε * (-b) ^ 2) * cos (ξ * (-b)) * besselJ 0 (η * √(z ^ 2 + (-b) ^ 2)) = _ at hmp
      rw [hpre] at hmp
      simpa [even_integrand] using hmp
    rw [hcompl, hneg, ← two_mul] at hadd
    linarith
  let G : ℝ → ℝ := fun θ ↦ cos (η * z * cos θ) *
    (exp (-(η * sin θ - ξ) ^ 2 / (4 * ε)) + exp (-(η * sin θ + ξ) ^ 2 / (4 * ε)))
  have hpi_per : ∀ θ : ℝ, G (θ + π) = G θ := fun θ ↦ by
    dsimp [G]
    rw [cos_add_pi, sin_add_pi, mul_neg, cos_neg]
    congr 1
    have hs1 : (η * -sin θ - ξ) ^ 2 = (η * sin θ + ξ) ^ 2 := by ring
    have hs2 : (η * -sin θ + ξ) ^ 2 = (η * sin θ - ξ) ^ 2 := by ring
    rw [hs1, hs2, add_comm]
  have hper : Function.Periodic G (2 * π) := fun θ ↦ by
    rw [show θ + 2 * π = (θ + π) + π by ring, hpi_per, hpi_per]
  have hshift : (∫ θ in (-π)..π, G θ) = 2 * ∫ θ in (-(π / 2))..(π / 2), G θ := by
    have hcomp := intervalIntegral.integral_comp_add_right (a := -π) (b := π) G (π / 2)
    have hp := hper.intervalIntegral_add_eq (-π) (-π + π / 2)
    rw [show -π + 2 * π = π by ring, show -π + π / 2 + 2 * π = π + π / 2 by ring] at hp
    have hbounds : (-π + π / 2 = -(π / 2)) ∧ (π + π / 2 = 3 * π / 2) := by
      constructor <;> ring
    have hshift1 : (∫ θ in (-π)..π, G θ) = ∫ θ in (-(π / 2))..(3 * π / 2), G θ := by
      rw [hp, ← hbounds.1, ← hbounds.2, ← hcomp]
    have hGint : ∀ a b : ℝ, IntervalIntegrable G volume a b :=
      fun a b ↦ (by fun_prop : Continuous G).intervalIntegrable a b
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hGint (-(π / 2)) (π / 2)) (hGint (π / 2) (3 * π / 2))
    have hsecond : (∫ θ in (π / 2)..(3 * π / 2), G θ) = ∫ θ in (-(π / 2))..(π / 2), G θ := by
      have hc := intervalIntegral.integral_comp_add_right (a := -(π / 2)) (b := π / 2) G π
      rw [show -(π / 2) + π = π / 2 by ring, show π / 2 + π = 3 * π / 2 by ring] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun θ _ ↦ hpi_per θ
    rw [hshift1, ← hsplit, hsecond, two_mul]
  have hsub : (∫ θ in (-(π / 2))..(π / 2), G θ) =
      ∫ u in Ioo (-η) η,
        (cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) *
          (exp (-(u - ξ) ^ 2 / (4 * ε)) + exp (-(u + ξ) ^ 2 / (4 * ε))) := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo,
      ← image_mul_sin_Ioo hη,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun θ _ ↦ hasDerivWithinAt_mul_sin η θ) (injOn_mul_sin_Ioo hη)]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo hθ
    have hpos : 0 < η * cos θ := mul_pos hη hcos
    dsimp only [G]
    rw [smul_eq_mul, abs_of_pos hpos, sqrt_sq_sub_mul_sin_sq hη hθ]
    have harg : z * (η * cos θ) = η * z * cos θ := by ring
    rw [harg]
    field_simp [hpos.ne']
  rw [hhalf, integral_b_eq_angular_gaussian hε η ξ z]
  change (2 : ℝ)⁻¹ * ((2 * π)⁻¹ * ((1 / 2 : ℝ) * √(π / ε)) * ∫ θ in (-π)..π, G θ) = _
  rw [hshift, hsub]
  have hpref : (2 : ℝ)⁻¹ * ((2 * π)⁻¹ * ((1 / 2 : ℝ) * √(π / ε)) * 2) =
      1 / (4 * √(π * ε)) := by
    rw [sqrt_div pi_pos.le, sqrt_mul pi_pos.le]
    have hsqpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have hsqeps_ne : √ε ≠ 0 := (sqrt_pos.mpr hε).ne'
    field_simp [pi_ne_zero, hsqpi_ne, hsqeps_ne]
    rw [sq_sqrt pi_pos.le]
    ring
  calc (2 : ℝ)⁻¹ * ((2 * π)⁻¹ * ((1 / 2 : ℝ) * √(π / ε)) *
        (2 * ∫ u in Ioo (-η) η, (cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) *
          (exp (-(u - ξ) ^ 2 / (4 * ε)) + exp (-(u + ξ) ^ 2 / (4 * ε)))))
      = ((2 : ℝ)⁻¹ * ((2 * π)⁻¹ * ((1 / 2 : ℝ) * √(π / ε)) * 2)) *
          ∫ u in Ioo (-η) η, (cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) *
            (exp (-(u - ξ) ^ 2 / (4 * ε)) + exp (-(u + ξ) ^ 2 / (4 * ε))) := by ring
    _ = _ := by rw [hpref]

/-- Single-Gaussian folded form of Bateman's integral representation, obtained from evenness of
$u \mapsto \cos(z \sqrt{\eta^2 - u^2}) / \sqrt{\eta^2 - u^2}$ on $(-\eta, \eta)$. -/
theorem integral_exp_neg_mul_sq_cos_besselJ_zero_eq_single {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (ξ z : ℝ) :
    ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)) =
      (1 / (2 * √(π * ε))) *
        ∫ u in Ioo (-η) η,
          (cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) * exp (-(u - ξ) ^ 2 / (4 * ε)) := by
  let K : ℝ → ℝ := fun u ↦ cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)
  have hI1 : IntegrableOn (fun u ↦ K u * exp (-(u - ξ) ^ 2 / (4 * ε))) (Ioo (-η) η) :=
    integrableOn_cos_mul_sqrt_div_sqrt_mul_exp hε hη ξ z
  have hI2 : IntegrableOn (fun u ↦ K u * exp (-(u + ξ) ^ 2 / (4 * ε))) (Ioo (-η) η) := by
    simpa [sub_neg_eq_add] using integrableOn_cos_mul_sqrt_div_sqrt_mul_exp hε hη (-ξ) z
  have hneg : ∫ u in Ioo (-η) η, K u * exp (-(u + ξ) ^ 2 / (4 * ε)) =
      ∫ u in Ioo (-η) η, K u * exp (-(u - ξ) ^ 2 / (4 * ε)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun u : ℝ ↦ K u * exp (-(u + ξ) ^ 2 / (4 * ε))) (Ioo (-η) η)
    have hpre : (Neg.neg ⁻¹' Ioo (-η) η) = Ioo (-η) η := by
      ext u
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    change ∫ u in Neg.neg ⁻¹' Ioo (-η) η, K (-u) * exp (-(-u + ξ) ^ 2 / (4 * ε)) = _ at hmp
    rw [hpre] at hmp
    refine hmp.symm.trans (setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_)
    dsimp [K]
    rw [neg_sq]
    congr 2
    ring
  rw [integral_exp_neg_mul_sq_cos_besselJ_zero_eq hε hη ξ z]
  have hsplit : (∫ u in Ioo (-η) η,
      K u * (exp (-(u - ξ) ^ 2 / (4 * ε)) + exp (-(u + ξ) ^ 2 / (4 * ε)))) =
      (∫ u in Ioo (-η) η, K u * exp (-(u - ξ) ^ 2 / (4 * ε))) +
        (∫ u in Ioo (-η) η, K u * exp (-(u + ξ) ^ 2 / (4 * ε))) := by
    simp_rw [mul_add]
    exact integral_add hI1 hI2
  change _ = (1 / (2 * √(π * ε))) * ∫ u in Ioo (-η) η, K u * exp (-(u - ξ) ^ 2 / (4 * ε))
  rw [hsplit, hneg, ← two_mul]
  ring

/-! ### Gaussian approximate-identity bounds and sub-critical / super-critical limits -/

private lemma integral_gaussian_normed {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    (1 / (2 * √(π * ε))) * ∫ u : ℝ, exp (-(u - ξ) ^ 2 / (4 * ε)) = 1 := by
  have hsub : ∫ u : ℝ, exp (-(u - ξ) ^ 2 / (4 * ε)) = ∫ u : ℝ, exp (-(4 * ε)⁻¹ * u ^ 2) := by
    have heq : (fun u : ℝ ↦ exp (-(u - ξ) ^ 2 / (4 * ε))) =
        fun u : ℝ ↦ exp (-(4 * ε)⁻¹ * (u - ξ) ^ 2) := by
      ext u; congr 1; ring
    rw [heq]
    exact integral_sub_right_eq_self (fun u : ℝ ↦ exp (-(4 * ε)⁻¹ * u ^ 2)) ξ
  rw [hsub, integral_gaussian (4 * ε)⁻¹]
  have hsqrt : √(π / (4 * ε)⁻¹) = 2 * √(π * ε) := by
    rw [div_inv_eq_mul, show π * (4 * ε) = 2 ^ 2 * (π * ε) by ring, sqrt_mul (by positivity),
      sqrt_sq zero_le_two]
  rw [hsqrt, one_div_mul_cancel (by positivity)]

private lemma integrable_gaussian_shift {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    Integrable fun u : ℝ ↦ exp (-(u - ξ) ^ 2 / (4 * ε)) := by
  have heq : (fun u : ℝ ↦ exp (-(u - ξ) ^ 2 / (4 * ε))) =
      fun u : ℝ ↦ exp (-(4 * ε)⁻¹ * (u - ξ) ^ 2) := by
    ext u; congr 1; ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < (4 * ε)⁻¹)).comp_sub_right ξ

private lemma integral_gaussian_shift_half {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    (1 / (2 * √(π * ε))) * ∫ u : ℝ, exp (-(u - ξ) ^ 2 / (8 * ε)) = √2 := by
  have hsub : ∫ u : ℝ, exp (-(u - ξ) ^ 2 / (8 * ε)) = ∫ u : ℝ, exp (-(8 * ε)⁻¹ * u ^ 2) := by
    have heq : (fun u : ℝ ↦ exp (-(u - ξ) ^ 2 / (8 * ε))) =
        fun u : ℝ ↦ exp (-(8 * ε)⁻¹ * (u - ξ) ^ 2) := by
      ext u; congr 1; ring
    rw [heq]
    exact integral_sub_right_eq_self (fun u : ℝ ↦ exp (-(8 * ε)⁻¹ * u ^ 2)) ξ
  rw [hsub, integral_gaussian (8 * ε)⁻¹]
  have hsqrt : √(π / (8 * ε)⁻¹) = 2 * √2 * √(π * ε) := by
    rw [div_inv_eq_mul, show π * (8 * ε) = 2 ^ 2 * (2 * (π * ε)) by ring,
      sqrt_mul (by positivity), sqrt_sq zero_le_two, sqrt_mul zero_le_two, mul_assoc]
  rw [hsqrt]
  have hne : √(π * ε) ≠ 0 := (sqrt_pos.mpr (mul_pos pi_pos hε)).ne'
  field_simp [hne]

private lemma integrable_gaussian_shift_half {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    Integrable fun u : ℝ ↦ exp (-(u - ξ) ^ 2 / (8 * ε)) := by
  have heq : (fun u : ℝ ↦ exp (-(u - ξ) ^ 2 / (8 * ε))) =
      fun u : ℝ ↦ exp (-(8 * ε)⁻¹ * (u - ξ) ^ 2) := by
    ext u; congr 1; ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < (8 * ε)⁻¹)).comp_sub_right ξ

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : exp (-x) ≤ x⁻¹ := by
  rw [exp_neg, inv_le_inv₀ (exp_pos x) hx]
  linarith [add_one_le_exp x]

private lemma subcritical_kernel_lipschitz {η ξ Z : ℝ} (hη : 0 < η) (hξ : |ξ| < η) (hZ : 0 ≤ Z) :
    ∃ r₁ > 0, ∃ L > 0, (∀ u ∈ Icc (ξ - r₁) (ξ + r₁), u ∈ Ioo (-η) η) ∧
      ∀ z ∈ Icc (-Z) Z, ∀ u ∈ Icc (ξ - r₁) (ξ + r₁),
        |cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2) -
          cos (z * √(η ^ 2 - ξ ^ 2)) / √(η ^ 2 - ξ ^ 2)| ≤ L * |u - ξ| := by
  let m : ℝ := η - |ξ|
  have hm : 0 < m := sub_pos.mpr hξ
  let r₁ : ℝ := m / 2
  have hr₁ : 0 < r₁ := half_pos hm
  let c₀ : ℝ := √((m / 2) * η)
  have hc₀ : 0 < c₀ := sqrt_pos.mpr (mul_pos (half_pos hm) hη)
  let L : ℝ := (Z * η) / c₀ ^ 2 + η / c₀ ^ 3 + 1
  have hL : 0 < L := by positivity
  refine ⟨r₁, hr₁, L, hL, ?_, ?_⟩
  · intro u hu
    change ξ - (η - |ξ|) / 2 ≤ u ∧ u ≤ ξ + (η - |ξ|) / 2 at hu
    have h1 : -η < ξ - (η - |ξ|) / 2 := by linarith [neg_le.mp (neg_le_abs ξ), abs_lt.mp hξ]
    have h2 : ξ + (η - |ξ|) / 2 < η := by linarith [le_abs_self ξ, abs_lt.mp hξ]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · intro z hz u hu
    have hxi_bnd : -|ξ| ≤ ξ ∧ ξ ≤ |ξ| := ⟨neg_le.mp (neg_le_abs ξ), le_abs_self ξ⟩
    have hu_abs : |u| ≤ η - m / 2 := by
      dsimp [r₁, m] at hu ⊢
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, hxi_bnd.1, hxi_bnd.2]
    have hsq_u : (m / 2) * η ≤ η ^ 2 - u ^ 2 := by
      have : |u| ≤ η := by linarith
      have hsub1 : m / 2 ≤ η - |u| := by linarith
      have hsub2 : η ≤ η + |u| := by linarith [abs_nonneg u]
      have hprod : (m / 2) * η ≤ (η - |u|) * (η + |u|) :=
        mul_le_mul hsub1 hsub2 (by positivity) (by linarith)
      nlinarith [sq_abs u]
    have hsq_xi : (m / 2) * η ≤ η ^ 2 - ξ ^ 2 := by
      have hab : |ξ| = η - m := by simp [m]
      have hsub1 : m / 2 ≤ η - |ξ| := by linarith
      have hsub2 : η ≤ η + |ξ| := by linarith [abs_nonneg ξ]
      have hprod : (m / 2) * η ≤ (η - |ξ|) * (η + |ξ|) :=
        mul_le_mul hsub1 hsub2 (by positivity) (by linarith)
      nlinarith [sq_abs ξ]
    have hphi_u : c₀ ≤ √(η ^ 2 - u ^ 2) := sqrt_le_sqrt hsq_u
    have hphi_xi : c₀ ≤ √(η ^ 2 - ξ ^ 2) := sqrt_le_sqrt hsq_xi
    have hphi_u_pos : 0 < √(η ^ 2 - u ^ 2) := hc₀.trans_le hphi_u
    have hphi_xi_pos : 0 < √(η ^ 2 - ξ ^ 2) := hc₀.trans_le hphi_xi
    have hdiff_sqrt : |√(η ^ 2 - u ^ 2) - √(η ^ 2 - ξ ^ 2)| ≤ (η / c₀) * |u - ξ| := by
      have hid : (√(η ^ 2 - u ^ 2) - √(η ^ 2 - ξ ^ 2)) *
          (√(η ^ 2 - u ^ 2) + √(η ^ 2 - ξ ^ 2)) = ξ ^ 2 - u ^ 2 := by
        have h1 : 0 ≤ η ^ 2 - u ^ 2 := (by positivity : 0 ≤ (m / 2) * η).trans hsq_u
        have h2 : 0 ≤ η ^ 2 - ξ ^ 2 := (by positivity : 0 ≤ (m / 2) * η).trans hsq_xi
        nlinarith [sq_sqrt h1, sq_sqrt h2]
      have hsum : 2 * c₀ ≤ √(η ^ 2 - u ^ 2) + √(η ^ 2 - ξ ^ 2) := by linarith
      have hsum_pos : 0 < √(η ^ 2 - u ^ 2) + √(η ^ 2 - ξ ^ 2) := by linarith
      have heq : |√(η ^ 2 - u ^ 2) - √(η ^ 2 - ξ ^ 2)| =
          |ξ ^ 2 - u ^ 2| / (√(η ^ 2 - u ^ 2) + √(η ^ 2 - ξ ^ 2)) := by
        rw [← abs_of_pos hsum_pos, ← abs_div]
        congr 1
        exact eq_div_of_mul_eq hsum_pos.ne' hid
      have hxi_u : |ξ ^ 2 - u ^ 2| ≤ 2 * η * |u - ξ| := by
        rw [show ξ ^ 2 - u ^ 2 = -(u + ξ) * (u - ξ) by ring, abs_mul, abs_neg]
        have hsum_abs : |u + ξ| ≤ 2 * η := by
          calc |u + ξ| ≤ |u| + |ξ| := abs_add_le u ξ
            _ ≤ η + η := by linarith [hξ.le]
            _ = 2 * η := by ring
        exact mul_le_mul_of_nonneg_right hsum_abs (abs_nonneg _)
      rw [heq]
      calc |ξ ^ 2 - u ^ 2| / (√(η ^ 2 - u ^ 2) + √(η ^ 2 - ξ ^ 2))
          ≤ (2 * η * |u - ξ|) / (2 * c₀) := by
            exact div_le_div₀ (by positivity) hxi_u (by positivity) hsum
        _ = (η / c₀) * |u - ξ| := by ring
    have hsplit : cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2) -
        cos (z * √(η ^ 2 - ξ ^ 2)) / √(η ^ 2 - ξ ^ 2) =
        (cos (z * √(η ^ 2 - u ^ 2)) - cos (z * √(η ^ 2 - ξ ^ 2))) / √(η ^ 2 - u ^ 2) +
        cos (z * √(η ^ 2 - ξ ^ 2)) *
          ((√(η ^ 2 - ξ ^ 2) - √(η ^ 2 - u ^ 2)) / (√(η ^ 2 - u ^ 2) * √(η ^ 2 - ξ ^ 2))) := by
      field_simp [hphi_u_pos.ne', hphi_xi_pos.ne']
      ring
    have hz_abs : |z| ≤ Z := abs_le.mpr ⟨hz.1, hz.2⟩
    have hterm1 : |cos (z * √(η ^ 2 - u ^ 2)) - cos (z * √(η ^ 2 - ξ ^ 2))| / √(η ^ 2 - u ^ 2) ≤
        ((Z * η) / c₀ ^ 2) * |u - ξ| := by
      have hcos_le : |cos (z * √(η ^ 2 - u ^ 2)) - cos (z * √(η ^ 2 - ξ ^ 2))| ≤
          |z| * |√(η ^ 2 - u ^ 2) - √(η ^ 2 - ξ ^ 2)| := by
        simpa [← mul_sub, abs_mul] using
          abs_cos_sub_cos_le (z * √(η ^ 2 - u ^ 2)) (z * √(η ^ 2 - ξ ^ 2))
      have hnum : |cos (z * √(η ^ 2 - u ^ 2)) - cos (z * √(η ^ 2 - ξ ^ 2))| ≤
          Z * ((η / c₀) * |u - ξ|) :=
        hcos_le.trans (mul_le_mul hz_abs hdiff_sqrt (abs_nonneg _) hZ)
      calc |cos (z * √(η ^ 2 - u ^ 2)) - cos (z * √(η ^ 2 - ξ ^ 2))| / √(η ^ 2 - u ^ 2)
          ≤ (Z * ((η / c₀) * |u - ξ|)) / c₀ :=
            div_le_div₀ (by positivity) hnum hc₀ hphi_u
        _ = ((Z * η) / c₀ ^ 2) * |u - ξ| := by ring
    have hterm2 : |cos (z * √(η ^ 2 - ξ ^ 2))| *
        (|√(η ^ 2 - ξ ^ 2) - √(η ^ 2 - u ^ 2)| / (√(η ^ 2 - u ^ 2) * √(η ^ 2 - ξ ^ 2))) ≤
        (η / c₀ ^ 3) * |u - ξ| := by
      have hprod_le : c₀ ^ 2 ≤ √(η ^ 2 - u ^ 2) * √(η ^ 2 - ξ ^ 2) := by
        simpa [sq] using mul_le_mul hphi_u hphi_xi hc₀.le hphi_u_pos.le
      have hfrac : |√(η ^ 2 - ξ ^ 2) - √(η ^ 2 - u ^ 2)| /
          (√(η ^ 2 - u ^ 2) * √(η ^ 2 - ξ ^ 2)) ≤ (η / c₀ ^ 3) * |u - ξ| := by
        rw [abs_sub_comm]
        calc |√(η ^ 2 - u ^ 2) - √(η ^ 2 - ξ ^ 2)| / (√(η ^ 2 - u ^ 2) * √(η ^ 2 - ξ ^ 2))
            ≤ ((η / c₀) * |u - ξ|) / c₀ ^ 2 :=
              div_le_div₀ (by positivity) hdiff_sqrt (by positivity) hprod_le
          _ = (η / c₀ ^ 3) * |u - ξ| := by ring
      calc |cos (z * √(η ^ 2 - ξ ^ 2))| *
            (|√(η ^ 2 - ξ ^ 2) - √(η ^ 2 - u ^ 2)| / (√(η ^ 2 - u ^ 2) * √(η ^ 2 - ξ ^ 2)))
          ≤ 1 * ((η / c₀ ^ 3) * |u - ξ|) :=
            mul_le_mul (abs_cos_le_one _) hfrac (by positivity) zero_le_one
        _ = (η / c₀ ^ 3) * |u - ξ| := by ring
    rw [hsplit]
    calc |((cos (z * √(η ^ 2 - u ^ 2)) - cos (z * √(η ^ 2 - ξ ^ 2))) / √(η ^ 2 - u ^ 2) +
            cos (z * √(η ^ 2 - ξ ^ 2)) *
              ((√(η ^ 2 - ξ ^ 2) - √(η ^ 2 - u ^ 2)) / (√(η ^ 2 - u ^ 2) * √(η ^ 2 - ξ ^ 2))))|
        ≤ |cos (z * √(η ^ 2 - u ^ 2)) - cos (z * √(η ^ 2 - ξ ^ 2))| / √(η ^ 2 - u ^ 2) +
            |cos (z * √(η ^ 2 - ξ ^ 2))| *
              (|√(η ^ 2 - ξ ^ 2) - √(η ^ 2 - u ^ 2)| / (√(η ^ 2 - u ^ 2) * √(η ^ 2 - ξ ^ 2))) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, abs_of_pos hphi_u_pos]
          · rw [abs_mul, abs_div, abs_of_pos (mul_pos hphi_u_pos hphi_xi_pos)]
      _ ≤ ((Z * η) / c₀ ^ 2 + η / c₀ ^ 3) * |u - ξ| := by linarith
      _ ≤ L * |u - ξ| := by
          gcongr
          simp [L]

private lemma tendsto_nhdsWithin_zero_of_bound {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, |f ε - L| < δ) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨ε₀, hε₀, hbound⟩ := h δ hδ
  refine ⟨ε₀, hε₀, fun {ε} hε_mem hε_dist ↦ ?_⟩
  have hε_pos : 0 < ε := hε_mem
  have hε_lt : ε < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
    exact hε_dist
  rw [Real.dist_eq]
  exact hbound ε ⟨hε_pos, hε_lt⟩

/-- **Uniform sub-critical convergence** on compact $z$-intervals $[-Z, Z]$: when $|\xi| < \eta$
and $Z \ge 0$, Bateman's integral $I_\varepsilon(\eta, \xi, z)$ converges as $\varepsilon \to 0^+$
uniformly in $z \in [-Z, Z]$ to $\cos(z\sqrt{\eta^2 - \xi^2}) / \sqrt{\eta^2 - \xi^2}$. -/
theorem tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt {η ξ Z : ℝ}
    (hη : 0 < η) (hξ : |ξ| < η) (hZ : 0 ≤ Z) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ z ∈ Icc (-Z) Z,
      |(∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))) -
        cos (z * √(η ^ 2 - ξ ^ 2)) / √(η ^ 2 - ξ ^ 2)| < δ := by
  intro δ hδ
  obtain ⟨r₁, hr₁, L, hL, hsub_r₁, hLip⟩ := subcritical_kernel_lipschitz hη hξ hZ
  let m : ℝ := η - |ξ|
  have hm : 0 < m := sub_pos.mpr hξ
  have hphi_xi_pos : 0 < √(η ^ 2 - ξ ^ 2) := sqrt_pos.mpr (by nlinarith [abs_lt.mp hξ])
  let r : ℝ := min r₁ (δ / (3 * L))
  have hr : 0 < r := lt_min hr₁ (by positivity)
  let C_mid : ℝ := π + 2 * η / √(η ^ 2 - ξ ^ 2)
  have hC_mid : 0 < C_mid := by positivity
  let C_tail : ℝ := √2 / √(η ^ 2 - ξ ^ 2)
  have hC_tail : 0 < C_tail := by positivity
  let ε₁ : ℝ := (δ * √π * r ^ 2 / (6 * C_mid)) ^ 2
  let ε₂ : ℝ := δ * m ^ 2 / (24 * C_tail)
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min (sq_pos_of_pos (by positivity)) (by positivity)
  refine ⟨ε₀, hε₀, fun ε hε z hz ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt₁ : ε < ε₁ := hε.2.trans_le (min_le_left _ _)
  have hε_lt₂ : ε < ε₂ := hε.2.trans_le (min_le_right _ _)
  rw [integral_exp_neg_mul_sq_cos_besselJ_zero_eq_single hε_pos hη ξ z]
  let K : ℝ → ℝ := fun u ↦ cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)
  let G : ℝ → ℝ := fun u ↦ (1 / (2 * √(π * ε))) * exp (-(u - ξ) ^ 2 / (4 * ε))
  have hG_nonneg (u : ℝ) : 0 ≤ G u := by positivity
  have hG_int : Integrable G := (integrable_gaussian_shift hε_pos ξ).const_mul _
  have hG_tot : ∫ u : ℝ, G u = 1 := by
    dsimp [G]
    rw [integral_const_mul]
    exact integral_gaussian_normed hε_pos ξ
  have hG_split : (∫ u in Ioo (-η) η, G u) + ∫ u in (Ioo (-η) η)ᶜ, G u = 1 := by
    rw [integral_add_compl measurableSet_Ioo hG_int, hG_tot]
  have hK_int : IntegrableOn (fun u ↦ K u * G u) (Ioo (-η) η) := by
    have hK_eq : (fun u : ℝ ↦ K u * G u) =
        fun u : ℝ ↦ (1 / (2 * √(π * ε))) * (K u * exp (-(u - ξ) ^ 2 / (4 * ε))) := by
      ext u; dsimp [G]; ring
    rw [hK_eq]
    exact (integrableOn_cos_mul_sqrt_div_sqrt_mul_exp hε_pos hη ξ z).const_mul _
  have hcG_int : IntegrableOn (fun u ↦ K ξ * G u) (Ioo (-η) η) :=
    hG_int.integrableOn.const_mul (K ξ)
  have hdiff_eq :
      (1 / (2 * √(π * ε))) * (∫ u in Ioo (-η) η,
          (cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) * exp (-(u - ξ) ^ 2 / (4 * ε))) -
        K ξ =
        (∫ u in Ioo (-η) η, (K u - K ξ) * G u) - K ξ * ∫ u in (Ioo (-η) η)ᶜ, G u := by
    have hmul :
        (1 / (2 * √(π * ε))) * (∫ u in Ioo (-η) η, K u * exp (-(u - ξ) ^ 2 / (4 * ε))) =
          ∫ u in Ioo (-η) η, K u * G u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      dsimp [G]; ring
    have hsub_int :
        ∫ u in Ioo (-η) η, (K u - K ξ) * G u =
          (∫ u in Ioo (-η) η, K u * G u) - K ξ * ∫ u in Ioo (-η) η, G u := by
      simp_rw [sub_mul, integral_sub hK_int hcG_int, integral_const_mul]
    calc (1 / (2 * √(π * ε))) * (∫ u in Ioo (-η) η, K u * exp (-(u - ξ) ^ 2 / (4 * ε))) - K ξ
        = (∫ u in Ioo (-η) η, K u * G u) -
            K ξ * ((∫ u in Ioo (-η) η, G u) + ∫ u in (Ioo (-η) η)ᶜ, G u) := by
          rw [hmul, hG_split, mul_one]
      _ = ((∫ u in Ioo (-η) η, K u * G u) - K ξ * ∫ u in Ioo (-η) η, G u) -
            K ξ * ∫ u in (Ioo (-η) η)ᶜ, G u := by ring
      _ = (∫ u in Ioo (-η) η, (K u - K ξ) * G u) - K ξ * ∫ u in (Ioo (-η) η)ᶜ, G u := by
          rw [← hsub_int]
  let S₁ : Set ℝ := Ioo (-η) η ∩ Icc (ξ - r) (ξ + r)
  let S₂ : Set ℝ := Ioo (-η) η \ Icc (ξ - r) (ξ + r)
  have hS₁ : MeasurableSet S₁ := measurableSet_Ioo.inter measurableSet_Icc
  have hS₂ : MeasurableSet S₂ := measurableSet_Ioo.diff measurableSet_Icc
  have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hunion : S₁ ∪ S₂ = Ioo (-η) η := inter_union_sdiff _ _
  have hIoo_sub : IntegrableOn (fun u ↦ (K u - K ξ) * G u) (Ioo (-η) η) := by
    have heq : (fun u ↦ (K u - K ξ) * G u) = fun u ↦ K u * G u - K ξ * G u := by ext u; ring
    rw [heq]
    exact hK_int.sub hcG_int
  have hsplit_Ioo :
      ∫ u in Ioo (-η) η, (K u - K ξ) * G u =
        (∫ u in S₁, (K u - K ξ) * G u) + ∫ u in S₂, (K u - K ξ) * G u := by
    rw [← hunion, setIntegral_union hdisj hS₂ (hIoo_sub.mono_set (hunion ▸ subset_union_left))
      (hIoo_sub.mono_set (hunion ▸ subset_union_right))]
  have hB₁ : |∫ u in S₁, (K u - K ξ) * G u| ≤ δ / 3 := by
    have hpt : ∀ u ∈ S₁, ‖(K u - K ξ) * G u‖ ≤ (δ / 3) * G u := by
      intro u hu
      have hu_r₁ : u ∈ Icc (ξ - r₁) (ξ + r₁) :=
        ⟨by linarith [hu.2.1, min_le_left r₁ (δ / (3 * L))],
         by linarith [hu.2.2, min_le_left r₁ (δ / (3 * L))]⟩
      have hu_dist : |u - ξ| ≤ δ / (3 * L) := by
        rw [abs_le]
        exact ⟨by linarith [hu.2.1, min_le_right r₁ (δ / (3 * L))],
          by linarith [hu.2.2, min_le_right r₁ (δ / (3 * L))]⟩
      have hK_le : |K u - K ξ| ≤ δ / 3 := by
        calc |K u - K ξ| ≤ L * |u - ξ| := hLip z hz u hu_r₁
          _ ≤ L * (δ / (3 * L)) := mul_le_mul_of_nonneg_left hu_dist hL.le
          _ = δ / 3 := by field_simp [hL.ne']
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nonneg u)]
      exact mul_le_mul_of_nonneg_right hK_le (hG_nonneg u)
    have hnorm := norm_integral_le_of_norm_le (hG_int.integrableOn.const_mul (δ / 3))
      (ae_restrict_of_forall_mem hS₁ hpt)
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm
    refine hnorm.trans (mul_le_of_le_one_right (by positivity) ?_)
    calc ∫ u in S₁, G u ≤ ∫ u : ℝ, G u :=
          setIntegral_le_integral hG_int (ae_of_all _ hG_nonneg)
      _ = 1 := hG_tot
  have hB₂ : |∫ u in S₂, (K u - K ξ) * G u| < δ / 3 := by
    let Mε : ℝ := (1 / (2 * √(π * ε))) * exp (-r ^ 2 / (4 * ε))
    have hMε_nonneg : 0 ≤ Mε := by positivity
    have hMε_lt : Mε * C_mid < δ / 3 := by
      have hexp_r : exp (-r ^ 2 / (4 * ε)) ≤ 4 * ε / r ^ 2 := by
        simpa [neg_div, inv_div] using exp_neg_le_inv (by positivity : 0 < r ^ 2 / (4 * ε))
      have hle_M : Mε ≤ 2 * √ε / (√π * r ^ 2) := by
        have hstep : Mε ≤ (1 / (2 * √(π * ε))) * (4 * ε / r ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_r (by positivity)
        refine hstep.trans_eq ?_
        rw [sqrt_mul pi_pos.le]
        have hsqpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
        have hsqeps_ne : √ε ≠ 0 := (sqrt_pos.mpr hε_pos).ne'
        field_simp [hsqpi_ne, hsqeps_ne, hr.ne']
        rw [sq_sqrt hε_pos.le]
        ring
      have hsq_rt : √ε < δ * √π * r ^ 2 / (6 * C_mid) := by
        simpa [ε₁, sqrt_sq (by positivity : 0 ≤ δ * √π * r ^ 2 / (6 * C_mid))] using
          sqrt_lt_sqrt hε_pos.le hε_lt₁
      calc Mε * C_mid ≤ (2 * √ε / (√π * r ^ 2)) * C_mid := by gcongr
        _ < (2 * (δ * √π * r ^ 2 / (6 * C_mid)) / (√π * r ^ 2)) * C_mid := by gcongr
        _ = δ / 3 := by
          have hsqpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
          field_simp [hsqpi_ne, hr.ne', hC_mid.ne']
          ring
    let D : ℝ → ℝ := fun u ↦ (√(η ^ 2 - u ^ 2))⁻¹ + (√(η ^ 2 - ξ ^ 2))⁻¹
    have hD_int : IntegrableOn D (Ioo (-η) η) :=
      (integrableOn_inv_sqrt_sq_sub_sq hη).add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have hD_val : ∫ u in Ioo (-η) η, D u = C_mid := by
      have hc : ∫ _ in Ioo (-η) η, (√(η ^ 2 - ξ ^ 2))⁻¹ = 2 * η / √(η ^ 2 - ξ ^ 2) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring
      rw [integral_add (integrableOn_inv_sqrt_sq_sub_sq hη)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
        integral_inv_sqrt_sq_sub_sq hη, hc]
    have hpt : ∀ u ∈ S₂, ‖(K u - K ξ) * G u‖ ≤ Mε * D u := by
      intro u hu
      have hu_Ioo : u ∈ Ioo (-η) η := hu.1
      have hsqrt_pos : 0 < √(η ^ 2 - u ^ 2) := sqrt_pos.mpr (by nlinarith [hu_Ioo.1, hu_Ioo.2])
      have hK_bound : |K u - K ξ| ≤ D u := by
        have h1 : |K u| ≤ (√(η ^ 2 - u ^ 2))⁻¹ := by
          dsimp [K]
          rw [abs_div, abs_of_pos hsqrt_pos, div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hsqrt_pos.le) (abs_cos_le_one _)
        have h2 : |K ξ| ≤ (√(η ^ 2 - ξ ^ 2))⁻¹ := by
          dsimp [K]
          rw [abs_div, abs_of_pos hphi_xi_pos, div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hphi_xi_pos.le) (abs_cos_le_one _)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      have hur : r < |u - ξ| := by
        by_contra! hle
        rw [abs_le] at hle
        exact hu.2 ⟨by linarith, by linarith⟩
      have hsq_r : r ^ 2 ≤ (u - ξ) ^ 2 := by nlinarith [sq_abs (u - ξ)]
      have hG_le : G u ≤ Mε := by
        dsimp [G, Mε]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        exact div_le_div_of_nonneg_right (neg_le_neg hsq_r) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nonneg u), mul_comm Mε]
      exact mul_le_mul hK_bound hG_le (hG_nonneg u) (by positivity)
    have hnorm := norm_integral_le_of_norm_le ((hD_int.mono_set sdiff_subset).const_mul Mε)
      (ae_restrict_of_forall_mem hS₂ hpt)
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm
    have hle_Ioo : ∫ u in S₂, D u ≤ ∫ u in Ioo (-η) η, D u := by
      refine setIntegral_mono_set hD_int (ae_of_all _ fun u ↦ by positivity)
        sdiff_subset.eventuallySubset
    calc |∫ u in S₂, (K u - K ξ) * G u| ≤ Mε * ∫ u in S₂, D u := hnorm
      _ ≤ Mε * C_mid := by
        rw [← hD_val]
        exact mul_le_mul_of_nonneg_left hle_Ioo hMε_nonneg
      _ < δ / 3 := hMε_lt
  have hB₃ : |K ξ * ∫ u in (Ioo (-η) η)ᶜ, G u| < δ / 3 := by
    have hcompl_bound : ∫ u in (Ioo (-η) η)ᶜ, G u ≤ √2 * exp (-m ^ 2 / (8 * ε)) := by
      let H : ℝ → ℝ := fun u ↦ exp (-m ^ 2 / (8 * ε)) * ((1 / (2 * √(π * ε))) *
        exp (-(u - ξ) ^ 2 / (8 * ε)))
      have hH_int : Integrable H :=
        ((integrable_gaussian_shift_half hε_pos ξ).const_mul _).const_mul _
      have hpt : ∀ u ∈ (Ioo (-η) η)ᶜ, G u ≤ H u := by
        intro u hu
        have hu_abs : η ≤ |u| := by
          simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hu
          rcases hu with h1 | h2
          · exact le_trans (by linarith) (neg_le_abs u)
          · exact le_trans h2 (le_abs_self u)
        have hdist : m ≤ |u - ξ| := by
          have htri := abs_add_le (u - ξ) ξ
          rw [sub_add_cancel] at htri
          linarith
        have hsq : m ^ 2 ≤ (u - ξ) ^ 2 := by nlinarith [sq_abs (u - ξ)]
        have hexp_split : exp (-(u - ξ) ^ 2 / (4 * ε)) =
            exp (-(u - ξ) ^ 2 / (8 * ε)) * exp (-(u - ξ) ^ 2 / (8 * ε)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_m : exp (-(u - ξ) ^ 2 / (8 * ε)) ≤ exp (-m ^ 2 / (8 * ε)) := by
          gcongr
        dsimp [G, H]
        rw [hexp_split]
        calc (1 / (2 * √(π * ε))) * (exp (-(u - ξ) ^ 2 / (8 * ε)) * exp (-(u - ξ) ^ 2 / (8 * ε)))
            ≤ (1 / (2 * √(π * ε))) * (exp (-m ^ 2 / (8 * ε)) * exp (-(u - ξ) ^ 2 / (8 * ε))) := by
              gcongr
          _ = exp (-m ^ 2 / (8 * ε)) *
                ((1 / (2 * √(π * ε))) * exp (-(u - ξ) ^ 2 / (8 * ε))) := by ring
      have hmono := setIntegral_mono_on hG_int.integrableOn hH_int.integrableOn
        measurableSet_Ioo.compl hpt
      have hset_le : ∫ u in (Ioo (-η) η)ᶜ, H u ≤ ∫ u : ℝ, H u :=
        setIntegral_le_integral hH_int (ae_of_all _ fun u ↦ by positivity)
      have hH_val : ∫ u : ℝ, H u = √2 * exp (-m ^ 2 / (8 * ε)) := by
        dsimp [H]
        rw [integral_const_mul, integral_const_mul, integral_gaussian_shift_half hε_pos ξ,
          mul_comm]
      exact hmono.trans (hset_le.trans hH_val.le)
    have hK_xi : |K ξ| ≤ (√(η ^ 2 - ξ ^ 2))⁻¹ := by
      dsimp [K]
      rw [abs_div, abs_of_pos hphi_xi_pos, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hphi_xi_pos.le) (abs_cos_le_one _)
    have hexp_m : exp (-m ^ 2 / (8 * ε)) ≤ 8 * ε / m ^ 2 := by
      simpa [neg_div, inv_div] using exp_neg_le_inv (by positivity : 0 < m ^ 2 / (8 * ε))
    have hnonneg_tail : 0 ≤ ∫ u in (Ioo (-η) η)ᶜ, G u :=
      setIntegral_nonneg measurableSet_Ioo.compl fun u _ ↦ hG_nonneg u
    rw [abs_mul, abs_of_nonneg hnonneg_tail]
    calc |K ξ| * ∫ u in (Ioo (-η) η)ᶜ, G u
        ≤ (√(η ^ 2 - ξ ^ 2))⁻¹ * (√2 * exp (-m ^ 2 / (8 * ε))) :=
          mul_le_mul hK_xi hcompl_bound hnonneg_tail (by positivity)
      _ = C_tail * exp (-m ^ 2 / (8 * ε)) := by dsimp [C_tail]; ring
      _ ≤ C_tail * (8 * ε / m ^ 2) := by gcongr
      _ < C_tail * (8 * ε₂ / m ^ 2) := by gcongr
      _ = δ / 3 := by dsimp [ε₂]; field_simp [hm.ne', hC_tail.ne']; ring
  rw [hdiff_eq, hsplit_Ioo]
  calc |(∫ u in S₁, (K u - K ξ) * G u) + (∫ u in S₂, (K u - K ξ) * G u) -
        K ξ * ∫ u in (Ioo (-η) η)ᶜ, G u|
      ≤ |∫ u in S₁, (K u - K ξ) * G u| + |∫ u in S₂, (K u - K ξ) * G u| +
          |K ξ * ∫ u in (Ioo (-η) η)ᶜ, G u| := by
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < δ / 3 + δ / 3 + δ / 3 := by linarith
    _ = δ := by ring

/-- **Pointwise sub-critical convergence**: for $\eta > 0$, $|\xi| < \eta$, and $z \in \mathbb{R}$,
$$I_\varepsilon(\eta, \xi, z) \xrightarrow[\varepsilon \to 0^+]{}
  \frac{\cos\bigl(z\sqrt{\eta^2 - \xi^2}\bigr)}{\sqrt{\eta^2 - \xi^2}}.$$ -/
theorem tendsto_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt {η ξ : ℝ}
    (hη : 0 < η) (hξ : |ξ| < η) (z : ℝ) :
    Tendsto (fun ε : ℝ ↦
        ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)))
      (𝓝[>] 0) (𝓝 (cos (z * √(η ^ 2 - ξ ^ 2)) / √(η ^ 2 - ξ ^ 2))) := by
  refine tendsto_nhdsWithin_zero_of_bound fun δ hδ ↦ ?_
  obtain ⟨ε₀, hε₀, hbound⟩ := tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt
    hη hξ (abs_nonneg z) δ hδ
  exact ⟨ε₀, hε₀, fun ε hε ↦ hbound ε hε z (abs_le.mp le_rfl)⟩

/-- **Quantitative uniform super-critical bound**: when $\eta > 0$ and $\eta < |\xi|$,
$$|I_\varepsilon(\eta, \xi, z)| \le \frac{2 \sqrt{\pi \varepsilon}}{(|\xi| - \eta)^2}$$
uniformly for every $\varepsilon > 0$ and every $z \in \mathbb{R}$. -/
theorem abs_integral_exp_neg_mul_sq_cos_besselJ_zero_le_of_abs_gt {ε η ξ : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hξ : η < |ξ|) (z : ℝ) :
    |∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))| ≤
      2 * √π * √ε / (|ξ| - η) ^ 2 := by
  let m : ℝ := |ξ| - η
  have hm : 0 < m := sub_pos.mpr hξ
  rw [integral_exp_neg_mul_sq_cos_besselJ_zero_eq_single hε hη ξ z, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (2 * √(π * ε)))]
  have hpt : ∀ u ∈ Ioo (-η) η,
      ‖(cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) * exp (-(u - ξ) ^ 2 / (4 * ε))‖ ≤
        exp (-m ^ 2 / (4 * ε)) * (√(η ^ 2 - u ^ 2))⁻¹ := by
    intro u hu
    have hsqrt_pos : 0 < √(η ^ 2 - u ^ 2) := sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
    have hu_abs : |u| < η := abs_lt.mpr hu
    have hdist : m ≤ |u - ξ| := by
      have : |ξ| - |u| ≤ |u - ξ| := by
        have := abs_add_le (ξ - u) u
        rw [sub_add_cancel, abs_sub_comm] at this
        linarith
      linarith
    have hsq : m ^ 2 ≤ (u - ξ) ^ 2 := by nlinarith [sq_abs (u - ξ)]
    have hexp : exp (-(u - ξ) ^ 2 / (4 * ε)) ≤ exp (-m ^ 2 / (4 * ε)) := by gcongr
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hsqrt_pos,
      abs_of_pos (exp_pos (-(u - ξ) ^ 2 / (4 * ε))), div_eq_mul_inv]
    calc |cos (z * √(η ^ 2 - u ^ 2))| * (√(η ^ 2 - u ^ 2))⁻¹ * exp (-(u - ξ) ^ 2 / (4 * ε))
        ≤ 1 * (√(η ^ 2 - u ^ 2))⁻¹ * exp (-m ^ 2 / (4 * ε)) := by gcongr; exact abs_cos_le_one _
      _ = exp (-m ^ 2 / (4 * ε)) * (√(η ^ 2 - u ^ 2))⁻¹ := by ring
  have hnorm := norm_integral_le_of_norm_le ((integrableOn_inv_sqrt_sq_sub_sq hη).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
  rw [Real.norm_eq_abs, integral_const_mul, integral_inv_sqrt_sq_sub_sq hη] at hnorm
  have hexp_inv : exp (-m ^ 2 / (4 * ε)) ≤ 4 * ε / m ^ 2 := by
    simpa [neg_div, inv_div] using exp_neg_le_inv (by positivity : 0 < m ^ 2 / (4 * ε))
  calc (1 / (2 * √(π * ε))) * |∫ u in Ioo (-η) η,
        (cos (z * √(η ^ 2 - u ^ 2)) / √(η ^ 2 - u ^ 2)) * exp (-(u - ξ) ^ 2 / (4 * ε))|
      ≤ (1 / (2 * √(π * ε))) * (exp (-m ^ 2 / (4 * ε)) * π) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ (1 / (2 * √(π * ε))) * ((4 * ε / m ^ 2) * π) := by gcongr
    _ = 2 * √π * √ε / m ^ 2 := by
      rw [sqrt_mul pi_pos.le]
      have hsqpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have hsqeps_ne : √ε ≠ 0 := (sqrt_pos.mpr hε).ne'
      field_simp [hsqpi_ne, hsqeps_ne, hm.ne']
      rw [sq_sqrt pi_pos.le, sq_sqrt hε.le]
      ring

/-- **Uniform super-critical vanishing** on all of $\mathbb{R}$: when $\eta > 0$ and
$\eta < |\xi|$, $I_\varepsilon(\eta, \xi, z) \to 0$ as $\varepsilon \to 0^+$ uniformly in
$z \in \mathbb{R}$. -/
theorem tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt {η ξ : ℝ}
    (hη : 0 < η) (hξ : η < |ξ|) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ z : ℝ,
      |∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))| <
        δ := by
  intro δ hδ
  let m : ℝ := |ξ| - η
  have hm : 0 < m := sub_pos.mpr hξ
  let ε₀ : ℝ := (δ * m ^ 2 / (4 * √π)) ^ 2
  have hε₀ : 0 < ε₀ := sq_pos_of_pos (by positivity)
  refine ⟨ε₀, hε₀, fun ε hε z ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hbound := abs_integral_exp_neg_mul_sq_cos_besselJ_zero_le_of_abs_gt hε_pos hη hξ z
  have hsqrt : √ε < δ * m ^ 2 / (4 * √π) := by
    simpa [ε₀, sqrt_sq (by positivity : 0 ≤ δ * m ^ 2 / (4 * √π))] using
      sqrt_lt_sqrt hε_pos.le hε.2
  calc |∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2))|
      ≤ 2 * √π * √ε / m ^ 2 := hbound
    _ < 2 * √π * (δ * m ^ 2 / (4 * √π)) / m ^ 2 := by gcongr
    _ = δ / 2 := by
      have hsqpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      field_simp [hsqpi_ne, hm.ne']
      ring
    _ < δ := half_lt_self hδ

/-- **Pointwise super-critical vanishing**: for $\eta > 0$, $\eta < |\xi|$, and $z \in \mathbb{R}$,
$I_\varepsilon(\eta, \xi, z) \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt {η ξ : ℝ}
    (hη : 0 < η) (hξ : η < |ξ|) (z : ℝ) :
    Tendsto (fun ε : ℝ ↦
        ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (ξ * b) * besselJ 0 (η * √(z ^ 2 + b ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_nhdsWithin_zero_of_bound fun δ hδ ↦ ?_
  obtain ⟨ε₀, hε₀, hbound⟩ := tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt
    hη hξ δ hδ
  exact ⟨ε₀, hε₀, fun ε hε ↦ by simpa only [sub_zero] using hbound ε hε z⟩

/-! ### Integrated family limits against $L^1$ test functions -/

/-- **Integrated sub-critical family limit**: for $\eta > 0$, $|\xi| < \eta$, and
$h \in L^1([a, b])$,
$$\int_{[a, b]} h(z)\,I_\varepsilon(\eta, \xi, z)\,dz \xrightarrow[\varepsilon \to 0^+]{}
  \int_{[a, b]} h(z)\,\frac{\cos\bigl(z\sqrt{\eta^2 - \xi^2}\bigr)}{\sqrt{\eta^2 - \xi^2}}\,dz.$$ -/
theorem tendsto_integral_Icc_mul_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt
    {η ξ a b : ℝ} (hη : 0 < η) (hξ : |ξ| < η) {h : ℝ → ℝ} (hh : IntegrableOn h (Icc a b)) :
    Tendsto (fun ε : ℝ ↦ ∫ z in Icc a b, h z * (∫ y in Ioi (0 : ℝ),
        exp (-ε * y ^ 2) * cos (ξ * y) * besselJ 0 (η * √(z ^ 2 + y ^ 2))))
      (𝓝[>] 0)
      (𝓝 (∫ z in Icc a b, h z * cos (z * √(η ^ 2 - ξ ^ 2)) / √(η ^ 2 - ξ ^ 2))) := by
  let Z : ℝ := max |a| |b|
  have hZ : 0 ≤ Z := le_trans (abs_nonneg a) (le_max_left _ _)
  have hsub_Z : Icc a b ⊆ Icc (-Z) Z := fun z hz ↦
    ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hz.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hz.2]⟩
  have hphi_pos : 0 < √(η ^ 2 - ξ ^ 2) := sqrt_pos.mpr (by nlinarith [abs_lt.mp hξ])
  let I_fn : ℝ → ℝ → ℝ := fun ε z ↦
    ∫ y in Ioi (0 : ℝ), exp (-ε * y ^ 2) * cos (ξ * y) * besselJ 0 (η * √(z ^ 2 + y ^ 2))
  let K : ℝ → ℝ := fun z ↦ cos (z * √(η ^ 2 - ξ ^ 2)) / √(η ^ 2 - ξ ^ 2)
  have hK_int : IntegrableOn (fun z ↦ h z * K z) (Icc a b) := by
    refine (hh.norm.const_mul (√(η ^ 2 - ξ ^ 2))⁻¹).mono' ?_ ?_
    · exact hh.aestronglyMeasurable.mul
        ((by fun_prop : Continuous K).aestronglyMeasurable.restrict)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hKz : |K z| ≤ (√(η ^ 2 - ξ ^ 2))⁻¹ := by
        dsimp [K]
        rw [abs_div, abs_of_pos hphi_pos, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hphi_pos.le) (abs_cos_le_one _)
      calc |h z| * |K z| ≤ |h z| * (√(η ^ 2 - ξ ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_left hKz (abs_nonneg _)
        _ = (√(η ^ 2 - ξ ^ 2))⁻¹ * |h z| := mul_comm _ _
  refine tendsto_nhdsWithin_zero_of_bound fun δ hδ ↦ ?_
  let M_h : ℝ := ∫ z in Icc a b, |h z|
  have hM_h : 0 ≤ M_h := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  let δ' : ℝ := δ / (1 + M_h)
  have hδ' : 0 < δ' := by positivity
  obtain ⟨ε₀, hε₀, hbound⟩ := tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt
    hη hξ hZ δ' hδ'
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hI_int : IntegrableOn (fun z ↦ h z * I_fn ε z) (Icc a b) := by
    refine (hh.norm.const_mul (√(π / ε) / 2)).mono' ?_ ?_
    · exact hh.aestronglyMeasurable.mul
        ((continuous_integral_exp_neg_mul_sq_cos_besselJ_zero
          hε_pos η ξ).aestronglyMeasurable.restrict)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc |h z| * |I_fn ε z| ≤ |h z| * (√(π / ε) / 2) :=
            mul_le_mul_of_nonneg_left (abs_integral_exp_neg_mul_sq_cos_besselJ_zero_le hε_pos η ξ z)
              (abs_nonneg _)
        _ = (√(π / ε) / 2) * |h z| := mul_comm _ _
  have hsub :
      (∫ z in Icc a b, h z * I_fn ε z) - (∫ z in Icc a b, h z * K z) =
        ∫ z in Icc a b, h z * (I_fn ε z - K z) := by
    rw [← integral_sub hI_int hK_int]
    refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
    ring
  have hpt : ∀ z ∈ Icc a b, ‖h z * (I_fn ε z - K z)‖ ≤ δ' * |h z| := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hbd : |I_fn ε z - K z| ≤ δ' := (hbound ε hε z (hsub_Z hz)).le
    calc |h z| * |I_fn ε z - K z| ≤ |h z| * δ' :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = δ' * |h z| := mul_comm _ _
  have hnorm := norm_integral_le_of_norm_le (hh.norm.const_mul δ')
    (ae_restrict_of_forall_mem measurableSet_Icc hpt)
  rw [Real.norm_eq_abs, integral_const_mul] at hnorm
  have heq_target : (fun z ↦ h z * cos (z * √(η ^ 2 - ξ ^ 2)) / √(η ^ 2 - ξ ^ 2)) =
      fun z ↦ h z * K z := by
    ext z; dsimp [K]; ring
  rw [heq_target]
  change |(∫ z in Icc a b, h z * I_fn ε z) - ∫ z in Icc a b, h z * K z| < δ
  rw [hsub]
  calc |∫ z in Icc a b, h z * (I_fn ε z - K z)| ≤ δ' * M_h := hnorm
    _ = δ * (M_h / (1 + M_h)) := by dsimp [δ']; ring
    _ < δ * 1 := by
      gcongr
      rw [div_lt_one (by linarith)]
      linarith
    _ = δ := mul_one δ

/-- **Integrated super-critical family vanishing** on $[a, b]$: for $\eta > 0$, $\eta < |\xi|$,
and $h \in L^1([a, b])$,
$$\int_{[a, b]} h(z)\,I_\varepsilon(\eta, \xi, z)\,dz \xrightarrow[\varepsilon \to 0^+]{} 0.$$ -/
theorem tendsto_integral_Icc_mul_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt
    {η ξ a b : ℝ} (hη : 0 < η) (hξ : η < |ξ|) {h : ℝ → ℝ} (hh : IntegrableOn h (Icc a b)) :
    Tendsto (fun ε : ℝ ↦ ∫ z in Icc a b, h z * (∫ y in Ioi (0 : ℝ),
        exp (-ε * y ^ 2) * cos (ξ * y) * besselJ 0 (η * √(z ^ 2 + y ^ 2))))
      (𝓝[>] 0) (𝓝 0) := by
  let I_fn : ℝ → ℝ → ℝ := fun ε z ↦
    ∫ y in Ioi (0 : ℝ), exp (-ε * y ^ 2) * cos (ξ * y) * besselJ 0 (η * √(z ^ 2 + y ^ 2))
  refine tendsto_nhdsWithin_zero_of_bound fun δ hδ ↦ ?_
  let M_h : ℝ := ∫ z in Icc a b, |h z|
  have hM_h : 0 ≤ M_h := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  let δ' : ℝ := δ / (1 + M_h)
  have hδ' : 0 < δ' := by positivity
  obtain ⟨ε₀, hε₀, hbound⟩ := tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt
    hη hξ δ' hδ'
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hpt : ∀ z ∈ Icc a b, ‖h z * I_fn ε z‖ ≤ δ' * |h z| := fun z _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hbd : |I_fn ε z| ≤ δ' := (hbound ε hε z).le
    calc |h z| * |I_fn ε z| ≤ |h z| * δ' :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = δ' * |h z| := mul_comm _ _
  have hnorm := norm_integral_le_of_norm_le (hh.norm.const_mul δ')
    (ae_restrict_of_forall_mem measurableSet_Icc hpt)
  rw [Real.norm_eq_abs, integral_const_mul] at hnorm
  rw [sub_zero]
  change |∫ z in Icc a b, h z * I_fn ε z| < δ
  calc |∫ z in Icc a b, h z * I_fn ε z| ≤ δ' * M_h := hnorm
    _ = δ * (M_h / (1 + M_h)) := by dsimp [δ']; ring
    _ < δ * 1 := by
      gcongr
      rw [div_lt_one (by linarith)]
      linarith
    _ = δ := mul_one δ

/-- **Global integrated super-critical vanishing** on $\mathbb{R}$: for $\eta > 0$,
$\eta < |\xi|$, and $h \in L^1(\mathbb{R})$,
$\int_{\mathbb{R}} h(z)\,I_\varepsilon(\eta, \xi, z)\,dz \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_integral_mul_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt
    {η ξ : ℝ} (hη : 0 < η) (hξ : η < |ξ|) {h : ℝ → ℝ} (hh : Integrable h) :
    Tendsto (fun ε : ℝ ↦ ∫ z : ℝ, h z * (∫ y in Ioi (0 : ℝ),
        exp (-ε * y ^ 2) * cos (ξ * y) * besselJ 0 (η * √(z ^ 2 + y ^ 2))))
      (𝓝[>] 0) (𝓝 0) := by
  let I_fn : ℝ → ℝ → ℝ := fun ε z ↦
    ∫ y in Ioi (0 : ℝ), exp (-ε * y ^ 2) * cos (ξ * y) * besselJ 0 (η * √(z ^ 2 + y ^ 2))
  refine tendsto_nhdsWithin_zero_of_bound fun δ hδ ↦ ?_
  let M_h : ℝ := ∫ z : ℝ, |h z|
  have hM_h : 0 ≤ M_h := integral_nonneg fun _ ↦ abs_nonneg _
  let δ' : ℝ := δ / (1 + M_h)
  have hδ' : 0 < δ' := by positivity
  obtain ⟨ε₀, hε₀, hbound⟩ := tendsto_uniform_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt
    hη hξ δ' hδ'
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hpt : ∀ᵐ z : ℝ, ‖h z * I_fn ε z‖ ≤ δ' * |h z| := ae_of_all _ fun z ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hbd : |I_fn ε z| ≤ δ' := (hbound ε hε z).le
    calc |h z| * |I_fn ε z| ≤ |h z| * δ' :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = δ' * |h z| := mul_comm _ _
  have hnorm := norm_integral_le_of_norm_le (hh.norm.const_mul δ') hpt
  rw [Real.norm_eq_abs, integral_const_mul] at hnorm
  rw [sub_zero]
  change |∫ z : ℝ, h z * I_fn ε z| < δ
  calc |∫ z : ℝ, h z * I_fn ε z| ≤ δ' * M_h := hnorm
    _ = δ * (M_h / (1 + M_h)) := by dsimp [δ']; ring
    _ < δ * 1 := by
      gcongr
      rw [div_lt_one (by linarith)]
      linarith
    _ = δ := mul_one δ

/-! ### Concrete Weber–Lipschitz and super-critical witnesses -/

/-- **Weber–Lipschitz witness** at $z = 0$, $\xi = 0$, $\eta = 1$:
$\int_0^\infty e^{-\varepsilon b^2} J_0(b)\,db \to 1$ as $\varepsilon \to 0^+$. -/
theorem tendsto_integral_exp_neg_mul_sq_besselJ_zero_one :
    Tendsto (fun ε : ℝ ↦ ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * besselJ 0 b) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_lt
    (η := 1) (ξ := 0) one_pos (by norm_num) 0
  have heq : (fun ε : ℝ ↦ ∫ b in Ioi (0 : ℝ),
      exp (-ε * b ^ 2) * cos (0 * b) * besselJ 0 (1 * √(0 ^ 2 + b ^ 2))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * besselJ 0 b) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    refine setIntegral_congr_fun measurableSet_Ioi fun b hb ↦ ?_
    rw [zero_mul, cos_zero, mul_one, zero_pow two_ne_zero, zero_add,
      sqrt_sq (le_of_lt hb), one_mul]
  have hlim : cos (0 * √(1 ^ 2 - 0 ^ 2)) / √(1 ^ 2 - 0 ^ 2) = 1 := by norm_num
  rw [hlim] at h
  exact h.congr' heq

/-- **Finite-$\varepsilon$ positivity witness** at $z = 0$, $\xi = 0$, $\eta = 1$:
$0 < \int_0^\infty e^{-\varepsilon b^2} J_0(b)\,db$ for every $\varepsilon > 0$. -/
theorem integral_exp_neg_mul_sq_besselJ_zero_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * besselJ 0 b := by
  have h := integral_exp_neg_mul_sq_cos_besselJ_zero_eq_single hε one_pos 0 0
  have hlhs : ∫ b in Ioi (0 : ℝ),
      exp (-ε * b ^ 2) * cos (0 * b) * besselJ 0 (1 * √(0 ^ 2 + b ^ 2)) =
      ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * besselJ 0 b := by
    refine setIntegral_congr_fun measurableSet_Ioi fun b hb ↦ ?_
    rw [zero_mul, cos_zero, mul_one, zero_pow two_ne_zero, zero_add,
      sqrt_sq (le_of_lt hb), one_mul]
  rw [hlhs] at h
  rw [h]
  refine mul_pos (by positivity) ?_
  have hint : IntegrableOn
      (fun u : ℝ ↦ (cos (0 * √(1 ^ 2 - u ^ 2)) / √(1 ^ 2 - u ^ 2)) *
        exp (-(u - 0) ^ 2 / (4 * ε))) (Ioo (-1) 1) :=
    integrableOn_cos_mul_sqrt_div_sqrt_mul_exp hε one_pos 0 0
  have hpos_on : ∀ u ∈ Ioo (-1 : ℝ) 1,
      0 < (cos (0 * √(1 ^ 2 - u ^ 2)) / √(1 ^ 2 - u ^ 2)) * exp (-(u - 0) ^ 2 / (4 * ε)) := by
    intro u hu
    have hs : 0 < √(1 ^ 2 - u ^ 2) := sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
    rw [zero_mul, cos_zero]
    positivity
  have hne : 0 < volume (Ioo (-1 : ℝ) 1) := by
    rw [Real.volume_Ioo]
    simp
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ (hpos_on u hu).le) hint).mpr
    (by
      have hsub : Ioo (-1 : ℝ) 1 ⊆ Function.support (fun u : ℝ ↦
          (cos (0 * √(1 ^ 2 - u ^ 2)) / √(1 ^ 2 - u ^ 2)) * exp (-(u - 0) ^ 2 / (4 * ε))) ∩
          Ioo (-1 : ℝ) 1 :=
        fun u hu ↦ ⟨(hpos_on u hu).ne', hu⟩
      exact hne.trans_le (measure_mono hsub))

/-- **Super-critical vanishing witness** at $z = 0$, $\xi = 2$, $\eta = 1$:
$\int_0^\infty e^{-\varepsilon b^2} \cos(2b) J_0(b)\,db \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_integral_exp_neg_mul_sq_cos_two_besselJ_zero :
    Tendsto (fun ε : ℝ ↦ ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (2 * b) * besselJ 0 b)
      (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_integral_exp_neg_mul_sq_cos_besselJ_zero_of_abs_gt
    (η := 1) (ξ := 2) one_pos (by norm_num) 0
  have heq : (fun ε : ℝ ↦ ∫ b in Ioi (0 : ℝ),
      exp (-ε * b ^ 2) * cos (2 * b) * besselJ 0 (1 * √(0 ^ 2 + b ^ 2))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ∫ b in Ioi (0 : ℝ), exp (-ε * b ^ 2) * cos (2 * b) * besselJ 0 b) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    refine setIntegral_congr_fun measurableSet_Ioi fun b hb ↦ ?_
    rw [zero_pow two_ne_zero, zero_add, sqrt_sq (le_of_lt hb), one_mul]
  exact h.congr' heq

end Real

end
