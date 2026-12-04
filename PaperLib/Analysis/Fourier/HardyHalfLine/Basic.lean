module

public import PaperLib.Analysis.Fourier.HardyHalfLine.Factorization
public import PaperLib.Analysis.Fourier.HardyHalfLine.HilbertIntegral
public import PaperLib.Geometry.Convex.Autoconvolution

import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
import PaperLib.Analysis.Fourier.PoissonLittlewoodPaley
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Hardy's $L^1$ Inequality on Half-Lines and Bounded Open Intervals

This module proves Hardy's $L^1$ inequality in Paley–Wiener spaces on half-lines with sharp
constant $\pi$ and on bounded open intervals with explicit constant $2\pi$, together with
autoconvolution formulations and non-vacuity / sharpness witnesses:

1. **Half-line Hardy inequality (`MeasureTheory.IsPaleyWienerOne.hardy_Ioi_zero`,
   `MeasureTheory.IsPaleyWienerOne.hardy_Ioi`, `MeasureTheory.IsPaleyWienerOne.hardy_Iio`,
   `MeasureTheory.IsPaleyWienerOne.hardy_autoconvolution_Ioi_zero`)**:
   for $f \in \mathrm{PW}^1((a, \infty))$, $x \mapsto \|\mathcal{F}f(x)\| / (x - a)$ is integrable
   on $(a, \infty)$ and satisfies $\int_a^\infty \|\mathcal{F}f(x)\| / (x - a)\,\mathrm{d}x \le
   \pi \|f\|_{L^1(\mathbb{R})}$, with the symmetric bound on $(-\infty, b)$ and the
   autoconvolution form on $(0, \infty)$.
2. **Bounded-interval Hardy inequalities (`MeasureTheory.IsPaleyWienerOne.hardy_Ioo`,
   `MeasureTheory.exists_hardy_Ioo`, `MeasureTheory.exists_hardy_Ioo_neg_one_one`,
   `MeasureTheory.exists_hardy_autoconvolution_Ioo_neg_half_half`)**:
   for $f \in \mathrm{PW}^1((a, b))$ ($a < b$),
   $\int_a^b \|\mathcal{F}f(x)\| / \min(x - a, b - x)\,\mathrm{d}x \le
   2\pi \|f\|_{L^1(\mathbb{R})}$,
   specializing on $(-1, 1) = 2 \cdot (-1/2, 1/2)$ to weight
   $1 - |x| = \omega_{(-1/2, 1/2)}(x)$.
3. **Non-vacuity and sharpness witnesses (`MeasureTheory.exists_pos_integral_hardy_Ioi_zero`,
   `MeasureTheory.exists_pos_integral_hardy_Ioo_neg_one_one`,
   `MeasureTheory.not_integrableOn_norm_fourier_div_of_fourier_zero_ne_zero`,
   `MeasureTheory.exists_integrable_not_integrableOn_norm_fourier_div_Ioi_zero`)**.

## Main declarations

* `MeasureTheory.IsPaleyWienerOne.hardy_Ioi_zero`,
  `MeasureTheory.IsPaleyWienerOne.hardy_Ioi`,
  `MeasureTheory.IsPaleyWienerOne.hardy_Iio`,
  `MeasureTheory.IsPaleyWienerOne.hardy_autoconvolution_Ioi_zero`.
* `MeasureTheory.IsPaleyWienerOne.hardy_Ioo`,
  `MeasureTheory.exists_hardy_Ioo`,
  `MeasureTheory.exists_hardy_Ioo_neg_one_one`,
  `MeasureTheory.exists_hardy_autoconvolution_Ioo_neg_half_half`.
* `MeasureTheory.exists_pos_integral_hardy_Ioi_zero`,
  `MeasureTheory.exists_pos_integral_hardy_Ioo_neg_one_one`,
  `MeasureTheory.not_integrableOn_norm_fourier_div_of_fourier_zero_ne_zero`,
  `MeasureTheory.exists_integrable_not_integrableOn_norm_fourier_div_Ioi_zero`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped Convolution ENNReal FourierTransform Pointwise Real SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Hardy's Inequality on `(0, ∞)` via Half-Plane Factorization -/

section HalfPlaneHardyIoiZero

private lemma isOpen_re_gt (σ₀ : ℝ) : IsOpen {s : ℂ | σ₀ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma fourier_poissonKernel_eq_right (ε : ℝ) :
    Fourier.poissonKernel ε = Real.poissonKernelRight ε := funext fun y ↦ by
  rw [Fourier.poissonKernel_def, Real.poissonKernelRight_apply, add_comm, div_div]

private lemma hardy_Ioi_zero_of_monotone_approx {f : ℝ → ℂ} (hf : IsPaleyWienerOne (Ioi 0) f)
    {w : ℕ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_meas : ∀ n : ℕ, Measurable (w n))
    (hw_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ioi (0 : ℝ), w m x ≤ w n x)
    (hw_nn : ∀ n : ℕ, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ w n x)
    (hw_lim : ∀ x ∈ Ioi (0 : ℝ), Tendsto (fun n : ℕ ↦ w n x) atTop (𝓝 1))
    (hw_bd : ∀ n : ℕ,
      IntegrableOn (fun x : ℝ ↦ w n x * ‖𝓕 f x‖ / x) (Ioi 0) volume ∧
      ∫ x in Ioi 0, w n x * ‖𝓕 f x‖ / x ≤ B) :
    IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / x) (Ioi 0) volume ∧
      ∫ x in Ioi 0, ‖𝓕 f x‖ / x ≤ B := by
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    (Ioi (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (w n y * ‖𝓕 f y‖ / y)) x
  have hgn_mono : Monotone gn := fun m n hmn x ↦ by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [gn, indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hw_mono hmn x hx) (norm_nonneg _)) hx.out.le)
    · simp only [gn, indicator_of_notMem hx, le_rfl]
  have hgn_meas : ∀ n : ℕ, Measurable (gn n) := fun n ↦
    (ENNReal.measurable_ofReal.comp
      (((hw_meas n).mul hf.integrable.continuous_fourier.norm.measurable).div
        measurable_id)).indicator measurableSet_Ioi
  have hsup : ∀ x ∈ Ioi (0 : ℝ), ⨆ n : ℕ, gn n x = ENNReal.ofReal (‖𝓕 f x‖ / x) := fun x hx ↦ by
    simp only [gn, indicator_of_mem hx]
    refine iSup_eq_of_tendsto (fun m n hmn ↦ ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hw_mono hmn x hx)
        (norm_nonneg _)) hx.out.le)) ?_
    exact ENNReal.tendsto_ofReal (by
      simpa only [one_mul] using ((hw_lim x hx).mul_const ‖𝓕 f x‖).div_const x)
  have hlin_le : ∫⁻ x in Ioi 0, ENNReal.ofReal (‖𝓕 f x‖ / x) ≤ ENNReal.ofReal B := by
    rw [← setLIntegral_congr_fun measurableSet_Ioi hsup, lintegral_iSup hgn_meas hgn_mono]
    refine iSup_le fun n ↦ ?_
    rw [show (∫⁻ x in Ioi 0, gn n x) = ∫⁻ x in Ioi 0, ENNReal.ofReal (w n x * ‖𝓕 f x‖ / x) from
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp only [gn, indicator_of_mem hx]]
    have hnn : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ w n x * ‖𝓕 f x‖ / x :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
        div_nonneg (mul_nonneg (hw_nn n x hx) (norm_nonneg _)) hx.out.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hw_bd n).1 hnn]
    exact ENNReal.ofReal_le_ofReal (hw_bd n).2
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ ‖𝓕 f x‖ / x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ div_nonneg (norm_nonneg _) hx.out.le
  have hint : IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / x) (Ioi 0) volume :=
    ⟨(hf.integrable.continuous_fourier.norm.measurable.div measurable_id).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (hlin_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlin_le

private lemma l2_fourier_Ioi_zero_le_of_eq {K : ℂ → ℂ} {σ B : ℝ}
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu_eq : (u : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ K ((σ : ℂ) - (t : ℂ) * I))
    (hB : ∫ ω : ℝ, ‖K ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 ≤ B) :
    ∫ η in Ioi 0, ‖(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η‖ ^ 2 ≤ B := by
  calc ∫ η in Ioi 0, ‖(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η‖ ^ 2
      ≤ ∫ η : ℝ, ‖(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η‖ ^ 2 :=
        setIntegral_le_integral
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
          (.of_forall fun _ ↦ sq_nonneg _)
    _ = ‖u‖ ^ 2 := by
        rw [← Lp.norm_fourier_eq u, ← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
    _ = ∫ t : ℝ, ‖(u : ℝ → ℂ) t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
    _ = ∫ ω : ℝ, ‖K ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2 := by
        rw [integral_congr_ae (hu_eq.mono fun t ht ↦ by rw [ht])]
        simpa only [sub_eq_add_neg, Complex.ofReal_neg, neg_mul] using
          integral_neg_eq_self (fun ω : ℝ ↦ ‖K ((σ : ℂ) + (ω : ℂ) * I)‖ ^ 2) volume
    _ ≤ B := hB

private lemma laplace_pw_Ioi_zero_integrable {f : ℝ → ℂ}
    (hf : IsPaleyWienerOne (Ioi 0) f) (hf_hat : Integrable (𝓕 f) volume)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s) * 𝓕 f ξ)
      (Ioi 0) volume := by
  refine hf_hat.norm.integrableOn.mono' (((by fun_prop : Continuous fun ξ : ℝ ↦
    Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s)).mul
      hf.integrable.continuous_fourier).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  rw [norm_mul, Complex.norm_exp,
    show (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s).re = -2 * Real.pi * ξ * s.re by simp]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hξ.out, hs]))

private lemma differentiableOn_laplace_pw_Ioi_zero {f : ℝ → ℂ}
    (hf : IsPaleyWienerOne (Ioi 0) f) (hf_hat : Integrable (𝓕 f) volume) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ ξ in Ioi (0 : ℝ), Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s) * 𝓕 f ξ)
      {s : ℂ | 0 < s.re} := fun s₀ hs₀ ↦ by
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hs₀
  let K : ℂ → ℝ → ℂ := fun s ξ ↦ Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s) * 𝓕 f ξ
  let K' : ℂ → ℝ → ℂ := fun s ξ ↦
    (-2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s)) * 𝓕 f ξ
  have hs_re : ∀ s ∈ Metric.ball s₀ r, r ≤ s.re := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hnorm_re : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
    have h1 : -(s₀.re / 2) ≤ s.re - s₀.re := (abs_le.mp (hnorm_re.trans hs.le)).1
    dsimp only [r]; linarith
  have hK'_meas : AEStronglyMeasurable (K' s₀) (volume.restrict (Ioi 0)) :=
    (((by fun_prop : Continuous fun ξ : ℝ ↦ -2 * (Real.pi : ℂ) * (ξ : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s₀)).mul
      hf.integrable.continuous_fourier).aestronglyMeasurable).restrict
  have hbd : ∀ᵐ ξ ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball s₀ r,
      ‖K' s ξ‖ ≤ r⁻¹ * ‖𝓕 f ξ‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ s hs
    dsimp only [K']; rw [norm_mul, norm_mul, Complex.norm_exp,
      show (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s).re = -2 * Real.pi * ξ * s.re by simp,
      show ‖-2 * (Real.pi : ℂ) * (ξ : ℂ)‖ = 2 * Real.pi * ξ by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ.out]]
    have h1 : 2 * Real.pi * ξ ≤ r⁻¹ * Real.exp (2 * Real.pi * s.re * ξ) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hr]
      have hexp1 : 2 * Real.pi * r * ξ ≤ Real.exp (2 * Real.pi * r * ξ) := by
        linarith [Real.add_one_le_exp (2 * Real.pi * r * ξ)]
      have hexp2 : Real.exp (2 * Real.pi * r * ξ) ≤ Real.exp (2 * Real.pi * s.re * ξ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs_re s hs) (by positivity)) hξ.out.le)
      linarith [hexp1, hexp2, show (2 * Real.pi * ξ) * r = 2 * Real.pi * r * ξ by ring]
    have hfac : 2 * Real.pi * ξ * Real.exp (-2 * Real.pi * ξ * s.re) ≤ r⁻¹ := by
      rw [show -2 * Real.pi * ξ * s.re = -(2 * Real.pi * s.re * ξ) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact h1
    exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have hdiff : ∀ᵐ ξ ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball s₀ r,
      HasDerivAt (fun z : ℂ ↦ K z ξ) (K' s ξ) s := .of_forall fun ξ s _ ↦ by
    refine (((((hasDerivAt_id s).const_mul (-2 * (Real.pi : ℂ) * (ξ : ℂ))).cexp).mul_const
      (𝓕 f ξ))).congr_deriv ?_
    dsimp only [K']; simp only [id_eq, mul_one]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K')
    (Metric.ball_mem_nhds s₀ hr) (.of_forall fun s ↦ (((by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s)).mul
        hf.integrable.continuous_fourier).aestronglyMeasurable.restrict))
    (laplace_pw_Ioi_zero_integrable hf hf_hat hs₀) hK'_meas hbd
    (hf_hat.integrableOn.norm.const_mul r⁻¹) hdiff).2.differentiableAt.differentiableWithinAt

private lemma isRightHalfPlaneHardy_laplace_pw_Ioi_zero {f : ℝ → ℂ}
    (hf : IsPaleyWienerOne (Ioi 0) f) (hf_cont : Continuous f) (hf_hat : Integrable (𝓕 f) volume)
    (hne : ∃ ξ₀ : ℝ, 𝓕 f ξ₀ ≠ 0) :
    let F : ℂ → ℂ := fun s ↦
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s) * 𝓕 f ξ
    Complex.IsRightHalfPlaneHardy F (fun t : ℝ ↦ f (-t)) 0 ∧
      ∃ s₀ : ℂ, 0 < s₀.re ∧ F s₀ ≠ 0 := by
  intro F
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hvan_le : ∀ ξ : ℝ, ξ ≤ 0 → 𝓕 f ξ = 0 := fun ξ hξ ↦
    ((isPaleyWienerOne_iff_forall_notMem_interior_of_convex (convex_Ioi 0)).mp hf).2 ξ
      (by simpa [interior_Ioi, mem_Ioi] using hξ)
  have hinv_f : 𝓕⁻ (𝓕 f) = f := hf_cont.fourierInv_fourier_eq hf.integrable hf_hat
  have hf_eval : ∀ x : ℝ, f x = ∫ ξ in Ioi (0 : ℝ),
      Complex.exp (2 * (Real.pi : ℂ) * I * (x : ℂ) * (ξ : ℂ)) * 𝓕 f ξ := fun x ↦ by
    rw [congrFun hinv_f.symm x, Real.fourierInv_eq, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    by_cases hξ : 0 < ξ
    · rw [indicator_of_mem hξ, Circle.smul_def, Real.fourierChar_apply]
      congr 1; congr 1; simp [RCLike.inner_apply, conj_trivial]; ring
    · rw [indicator_of_notMem hξ, hvan_le ξ (not_lt.mp hξ), smul_zero]
  let M : ℝ := ∫ ξ : ℝ, ‖𝓕 f ξ‖
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M := fun t ↦ by
    rw [congrFun hinv_f.symm t, Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [Circle.norm_smul]))
  have hF_diff := differentiableOn_laplace_pw_Ioi_zero hf hf_hat
  let f_bdy : ℝ → ℂ := fun t ↦ f (-t)
  have hf_bdy_int : Integrable f_bdy volume := hf.integrable.comp_neg
  have hF_conv : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
      F ((ε : ℂ) + (t : ℂ) * I) = ∫ y : ℝ, (Fourier.poissonKernel ε y : ℂ) * f_bdy (t - y) :=
    fun ε hε t ↦ by
      have hc_p : Continuous (Fourier.poissonKernel ε) :=
        fourier_poissonKernel_eq_right ε ▸ Real.continuous_poissonKernelRight hε.ne'
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (Fourier.poissonKernel ε p.1 : ℂ) *
          (Complex.exp (2 * (Real.pi : ℂ) * I * ((p.1 - t : ℝ) : ℂ) * (p.2 : ℂ)) * 𝓕 f p.2))
          (volume.prod (volume.restrict (Ioi 0))) := by
        have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Fourier.poissonKernel ε p.1 : ℂ))
            (volume.prod (volume.restrict (Ioi 0))) :=
          (Complex.continuous_ofReal.comp (hc_p.comp continuous_fst)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
            Complex.exp (2 * (Real.pi : ℂ) * I * ((p.1 - t : ℝ) : ℂ) * (p.2 : ℂ)) * 𝓕 f p.2)
            (volume.prod (volume.restrict (Ioi 0))) :=
          (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * I *
            ((p.1 - t : ℝ) : ℂ) * (p.2 : ℂ))).mul
              (hf.integrable.continuous_fourier.comp continuous_snd))).aestronglyMeasurable
        refine ((Fourier.integrable_poissonKernel hε).mul_prod hf_hat.norm.integrableOn).mono
          (hm1.mul hm2) (.of_forall fun ⟨y, ξ⟩ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (Fourier.poissonKernel_nonneg hε.le _), Complex.norm_exp,
          show (2 * (Real.pi : ℂ) * I * ((y - t : ℝ) : ℂ) * (ξ : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul]
        exact le_abs_self _
      have houter : (∫ y : ℝ, (Fourier.poissonKernel ε y : ℂ) * f_bdy (t - y)) =
          ∫ y : ℝ, ∫ ξ in Ioi (0 : ℝ), (Fourier.poissonKernel ε y : ℂ) *
            (Complex.exp (2 * (Real.pi : ℂ) * I * ((y - t : ℝ) : ℂ) * (ξ : ℂ)) * 𝓕 f ξ) := by
        congr 1 with y
        rw [show f_bdy (t - y) = ∫ ξ in Ioi (0 : ℝ),
          Complex.exp (2 * (Real.pi : ℂ) * I * ((y - t : ℝ) : ℂ) * (ξ : ℂ)) * 𝓕 f ξ from by
            dsimp only [f_bdy]; rw [show -(t - y) = y - t by ring, hf_eval], integral_const_mul]
      rw [houter, integral_integral_swap hprod_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
      have heq_y : ∀ y : ℝ, (Fourier.poissonKernel ε y : ℂ) *
          (Complex.exp (2 * (Real.pi : ℂ) * I * ((y - t : ℝ) : ℂ) * (ξ : ℂ)) * 𝓕 f ξ) =
          (Complex.exp (-2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ)) * 𝓕 f ξ) *
            (Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (y : ℂ)) *
              (Fourier.poissonKernel ε y : ℂ)) := fun y ↦ by
        have hexp : Complex.exp (2 * (Real.pi : ℂ) * I * ((y - t : ℝ) : ℂ) * (ξ : ℂ)) =
            Complex.exp (-2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (y : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      simp_rw [heq_y, integral_const_mul]
      have hF_p : (∫ y : ℝ, Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (y : ℂ)) *
          (Fourier.poissonKernel ε y : ℂ)) = (Real.exp (-2 * Real.pi * ε * ξ) : ℂ) := by
        have hcov := integral_neg_eq_self (fun y : ℝ ↦
          Complex.exp (-2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (y : ℂ)) *
            (Fourier.poissonKernel ε y : ℂ)) volume
        have heven : (fun y : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (y : ℂ)) *
            (Fourier.poissonKernel ε y : ℂ)) =
            fun y : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * I * (ξ : ℂ) * ((-y : ℝ) : ℂ)) *
              (Fourier.poissonKernel ε (-y) : ℂ) := funext fun y ↦ by
          simp only [Fourier.poissonKernel_def, neg_sq, Complex.ofReal_neg]; congr 2; ring
        rw [heven, hcov]
        have hf_p := Fourier.fourier_poissonKernel hε ξ; rw [Real.fourier_eq] at hf_p
        have hf_p' : (∫ y : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (y : ℂ)) *
            (Fourier.poissonKernel ε y : ℂ)) = (Real.exp (-(2 * Real.pi * ε * |ξ|)) : ℂ) := by
          refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) hf_p
          dsimp only; rw [Circle.smul_def, Real.fourierChar_apply]
          congr 1; congr 1; simp [RCLike.inner_apply, conj_trivial]; ring
        rw [hf_p', abs_of_pos hξ.out]; congr 2; ring
      rw [hF_p, Complex.ofReal_exp, show (Complex.exp (-2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ)) *
        𝓕 f ξ) * Complex.exp ((-2 * Real.pi * ε * ξ : ℝ) : ℂ) =
        (Complex.exp (-2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (t : ℂ)) *
          Complex.exp ((-2 * Real.pi * ε * ξ : ℝ) : ℂ)) * 𝓕 f ξ by ring, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hF_bd : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, ‖F ((ε : ℂ) + (t : ℂ) * I)‖ ≤ M := fun ε hε t ↦ by
    calc ‖F ((ε : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ ξ in Ioi (0 : ℝ), ‖Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) *
          ((ε : ℂ) + (t : ℂ) * I)) * 𝓕 f ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Ioi (0 : ℝ), ‖𝓕 f ξ‖ := by
          refine setIntegral_mono_on (laplace_pw_Ioi_zero_integrable hf hf_hat (by simp [hε])).norm
            hf_hat.norm.integrableOn measurableSet_Ioi fun ξ hξ ↦ ?_
          rw [norm_mul, Complex.norm_exp,
            show (-2 * (Real.pi : ℂ) * (ξ : ℂ) * ((ε : ℂ) + (t : ℂ) * I)).re =
              -2 * Real.pi * ξ * ε by simp]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hξ.out, hε]))
      _ ≤ M := setIntegral_le_integral hf_hat.norm (.of_forall fun _ ↦ norm_nonneg _)
  have hF_L1_le : ∀ ε : ℝ, 0 < ε → Integrable (fun t : ℝ ↦ F ((ε : ℂ) + (t : ℂ) * I)) volume ∧
      ∫ t : ℝ, ‖F ((ε : ℂ) + (t : ℂ) * I)‖ ≤ ∫ t : ℝ, ‖f t‖ := fun ε hε ↦ by
    have hc_p : Continuous (Fourier.poissonKernel ε) :=
      fourier_poissonKernel_eq_right ε ▸ Real.continuous_poissonKernelRight hε.ne'
    have hi_p : ∫ y : ℝ, Fourier.poissonKernel ε y = 1 :=
      (fourier_poissonKernel_eq_right ε).symm ▸ Real.integral_poissonKernelRight hε
    have hdom : Integrable (fun p : ℝ × ℝ ↦ Fourier.poissonKernel ε p.2 * ‖f_bdy (p.1 - p.2)‖)
        (volume.prod volume) := by
      have haes : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          Fourier.poissonKernel ε p.2 * ‖f_bdy (p.1 - p.2)‖) (volume.prod volume) :=
        (hc_p.comp continuous_snd).aestronglyMeasurable.mul
          (hf_cont.comp
            (continuous_neg.comp (continuous_fst.sub continuous_snd))).norm.aestronglyMeasurable
      refine ⟨haes, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦
        mul_nonneg (Fourier.poissonKernel_nonneg hε.le _) (norm_nonneg _)),
        lintegral_prod_symm _ haes.aemeasurable.ennreal_ofReal]
      have hfin_f : (∫⁻ s : ℝ, ENNReal.ofReal ‖f s‖) ≠ ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable.norm
          (.of_forall fun _ ↦ norm_nonneg _)]
        exact ENNReal.ofReal_ne_top
      have hin : ∀ y : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal (Fourier.poissonKernel ε y * ‖f_bdy (t - y)‖)) =
          ENNReal.ofReal (Fourier.poissonKernel ε y) * ∫⁻ s : ℝ, ENNReal.ofReal ‖f s‖ := fun y ↦ by
        simp_rw [ENNReal.ofReal_mul (Fourier.poissonKernel_nonneg hε.le _)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun s ↦ ENNReal.ofReal ‖f_bdy s‖) y,
          show (fun s : ℝ ↦ ENNReal.ofReal ‖f_bdy s‖) = fun s ↦ ENNReal.ofReal ‖f (-s)‖ from rfl,
          lintegral_neg_eq_self (fun s ↦ ENNReal.ofReal ‖f s‖)]
      simp_rw [hin, lintegral_mul_const' _ _ hfin_f]
      rw [← ofReal_integral_eq_lintegral_ofReal (Fourier.integrable_poissonKernel hε)
        (.of_forall fun _ ↦ Fourier.poissonKernel_nonneg hε.le _),
        ← ofReal_integral_eq_lintegral_ofReal hf.integrable.norm (.of_forall fun _ ↦ norm_nonneg _)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hprod_p : Integrable (fun p : ℝ × ℝ ↦
        (Fourier.poissonKernel ε p.2 : ℂ) * f_bdy (p.1 - p.2)) (volume.prod volume) :=
      hdom.mono
        (((Complex.continuous_ofReal.comp
          (hc_p.comp continuous_snd)).aestronglyMeasurable).mul
          (hf_cont.comp
            (continuous_neg.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Fourier.poissonKernel_nonneg hε.le _)]
          exact le_abs_self _)
    simp_rw [hF_conv ε hε]
    refine ⟨hprod_p.integral_prod_left, ?_⟩
    calc ∫ t : ℝ, ‖∫ y : ℝ, (Fourier.poissonKernel ε y : ℂ) * f_bdy (t - y)‖
        ≤ ∫ t : ℝ, ∫ y : ℝ, Fourier.poissonKernel ε y * ‖f_bdy (t - y)‖ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom.integral_prod_left
            (.of_forall fun t ↦ (norm_integral_le_integral_norm _).trans_eq
              (integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [norm_mul,
                Complex.norm_real, Real.norm_of_nonneg (Fourier.poissonKernel_nonneg hε.le _)])))
      _ = ∫ y : ℝ, ∫ t : ℝ, Fourier.poissonKernel ε y * ‖f_bdy (t - y)‖ :=
          integral_integral_swap hdom
      _ = (∫ y : ℝ, Fourier.poissonKernel ε y) * ∫ s : ℝ, ‖f s‖ := by
          have hin : ∀ y : ℝ, (∫ t : ℝ, Fourier.poissonKernel ε y * ‖f_bdy (t - y)‖) =
              Fourier.poissonKernel ε y * ∫ s : ℝ, ‖f s‖ := fun y ↦ by
            rw [integral_const_mul, integral_sub_right_eq_self (fun s ↦ ‖f_bdy s‖) y]
            congr 1; exact integral_neg_eq_self (fun s ↦ ‖f s‖) volume
          simp_rw [hin, integral_mul_const]
      _ = ∫ t : ℝ, ‖f t‖ := by rw [hi_p, one_mul]
  have hF_pt : ∀ y : ℝ, Tendsto (fun ε : ℝ ↦ F ((ε : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 (f (-y))) :=
    fun y ↦ by
      rw [hf_eval (-y)]
      refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖𝓕 f ξ‖)
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
          (laplace_pw_Ioi_zero_integrable hf hf_hat (by simp [hε])).aestronglyMeasurable)
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_) hf_hat.norm.integrableOn ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
        rw [norm_mul, Complex.norm_exp,
          show (-2 * (Real.pi : ℂ) * (ξ : ℂ) * ((ε : ℂ) + (y : ℂ) * I)).re =
            -2 * Real.pi * ξ * ε by simp]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hξ.out, hε]))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _
        have hcat : Continuous (fun ε : ℝ ↦
            Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * ((ε : ℂ) + (y : ℂ) * I)) * 𝓕 f ξ) :=
          (by fun_prop : Continuous fun ε : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) *
            ((ε : ℂ) + (y : ℂ) * I))).mul continuous_const
        rw [← show Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * ((0 : ℂ) + (y : ℂ) * I)) * 𝓕 f ξ =
          Complex.exp (2 * (Real.pi : ℂ) * I * ((-y : ℝ) : ℂ) * (ξ : ℂ)) * 𝓕 f ξ by
            congr 2; push_cast; ring]
        exact (hcat.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_⟩
  · rw [Complex.isRightHalfPlaneHardy_iff]
    refine ⟨hF_diff.analyticOnNhd (isOpen_re_gt 0), hf_bdy_int.aestronglyMeasurable, ?_,
      M * ∫ t : ℝ, ‖f t‖, mul_nonneg hM (integral_nonneg fun _ ↦ norm_nonneg _), ?_, ?_⟩
    · intro a b hab
      have hlim : Tendsto (fun ε : ℝ ↦ ∫ t in a..b,
          ‖F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I) - f_bdy t‖ ^ 2) (𝓝[>] 0)
          (𝓝 (∫ _ in a..b, (0 : ℝ))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ 4 * M ^ 2) ?_ ?_ intervalIntegrable_const ?_
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          have hc : Continuous (fun t : ℝ ↦ F ((ε : ℂ) + (t : ℂ) * I) - f_bdy t) :=
            (hF_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simp [hε]).sub
              (hf_cont.comp continuous_neg)
          simpa only [zero_add] using
            (hc.norm.mul hc.norm).aestronglyMeasurable.congr (.of_forall fun _ ↦ (sq _).symm)
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          filter_upwards with t _
          rw [zero_add, Real.norm_of_nonneg (sq_nonneg _)]
          calc ‖F ((ε : ℂ) + (t : ℂ) * I) - f_bdy t‖ ^ 2
              ≤ (‖F ((ε : ℂ) + (t : ℂ) * I)‖ + ‖f_bdy t‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
            _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (by positivity)
                (by linarith [hF_bd ε hε t, hf_bd (-t)]) 2
            _ = 4 * M ^ 2 := by ring
        · filter_upwards with t _
          simpa only [zero_add, f_bdy, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow] using
              ((hF_pt t).sub (tendsto_const_nhds (x := f (-t)))).norm.pow 2
      simpa using hlim
    · intro a
      have hf2_int : Integrable (fun t : ℝ ↦ ‖f_bdy t‖ ^ 2) volume :=
        (hf_bdy_int.norm.const_mul M).mono
          ((hf_cont.comp continuous_neg).norm.pow 2).aestronglyMeasurable
          (.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _),
              Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _)), sq]
            exact mul_le_mul_of_nonneg_right (hf_bd (-t)) (norm_nonneg _))
      refine ⟨hf2_int.integrableOn, ?_⟩
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_le_integral hf2_int (.of_forall fun _ ↦ sq_nonneg _)).trans ?_
      calc ∫ t : ℝ, ‖f_bdy t‖ ^ 2
          ≤ ∫ t : ℝ, M * ‖f_bdy t‖ :=
            integral_mono hf2_int (hf_bdy_int.norm.const_mul M) fun t ↦ by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hf_bd (-t)) (norm_nonneg _)
        _ = M * ∫ t : ℝ, ‖f t‖ := by
            rw [integral_const_mul, integral_neg_eq_self (fun t ↦ ‖f t‖) volume]
    · intro ε hε a
      have hF2_int : Integrable (fun t : ℝ ↦ ‖F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) volume :=
        ((hF_L1_le ε hε).1.norm.const_mul M).mono
          ((hF_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
            simp [hε]).norm.pow 2).aestronglyMeasurable
          (.of_forall fun t ↦ by
            rw [zero_add, Real.norm_of_nonneg (sq_nonneg _),
              Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _)), sq]
            exact mul_le_mul_of_nonneg_right (hF_bd ε hε t) (norm_nonneg _))
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_le_integral hF2_int (.of_forall fun _ ↦ sq_nonneg _)).trans ?_
      calc ∫ t : ℝ, ‖F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2
          ≤ ∫ t : ℝ, M * ‖F ((ε : ℂ) + (t : ℂ) * I)‖ :=
            integral_mono hF2_int ((hF_L1_le ε hε).1.norm.const_mul M) fun t ↦ by
              rw [zero_add, sq]; exact mul_le_mul_of_nonneg_right (hF_bd ε hε t) (norm_nonneg _)
        _ = M * ∫ t : ℝ, ‖F ((ε : ℂ) + (t : ℂ) * I)‖ := integral_const_mul _ _
        _ ≤ M * ∫ t : ℝ, ‖f t‖ := mul_le_mul_of_nonneg_left (hF_L1_le ε hε).2 hM
  · by_contra! hall
    have hf0 : ∀ t : ℝ, f t = 0 := fun t ↦ by
      have h0 : Tendsto (fun ε : ℝ ↦ F ((ε : ℂ) + ((-t : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
          (hall _ (by simp [hε])).symm)
      simpa using tendsto_nhds_unique (hF_pt (-t)) h0
    exact hξ₀ (by
      rw [Real.fourier_eq]
      exact integral_eq_zero_of_ae (.of_forall fun t ↦ by simp [hf0 t]))

private lemma hardy_Ioi_zero_of_continuous_integrable_fourier {f : ℝ → ℂ}
    (hf : IsPaleyWienerOne (Ioi 0) f) (hf_cont : Continuous f) (hf_hat : Integrable (𝓕 f) volume) :
    IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / x) (Ioi 0) volume ∧
      ∫ x in Ioi 0, ‖𝓕 f x‖ / x ≤ Real.pi * ∫ t : ℝ, ‖f t‖ := by
  by_cases hzero : ∀ ξ : ℝ, 𝓕 f ξ = 0
  · have heq0 : EqOn (fun x : ℝ ↦ ‖𝓕 f x‖ / x) 0 (Ioi 0) := fun x _ ↦ by simp [hzero x]
    refine ⟨(integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun
      (fun x hx ↦ (heq0 hx).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq0]; simp only [Pi.zero_apply, integral_zero]
    exact mul_nonneg Real.pi_pos.le (integral_nonneg fun _ ↦ norm_nonneg _)
  push Not at hzero
  let F : ℂ → ℂ := fun s ↦
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-2 * (Real.pi : ℂ) * (ξ : ℂ) * s) * 𝓕 f ξ
  obtain ⟨hHardy, hF_ne⟩ := isRightHalfPlaneHardy_laplace_pw_Ioi_zero hf hf_cont hf_hat hzero
  have hf_bdy_int : Integrable (fun t : ℝ ↦ f (-t)) volume := hf.integrable.comp_neg
  obtain ⟨G, H, hG_diff, hH_diff, hGH, hGH_bd⟩ :=
    exists_halfPlane_factorization_of_isRightHalfPlaneHardy hHardy hf_bdy_int hF_ne
  refine hardy_Ioi_zero_of_monotone_approx hf (mul_nonneg Real.pi_pos.le
    (integral_nonneg fun _ ↦ norm_nonneg _))
    (w := fun n x ↦ Real.exp (-2 * Real.pi * (1 / (n + 1 : ℝ)) * x))
    (fun n ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable)
    (fun m n hmn x hx ↦ Real.exp_le_exp.mpr (by
      have hdiv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      nlinarith [mul_pos Real.pi_pos hx.out]))
    (fun _ _ _ ↦ Real.exp_nonneg _)
    (fun x _ ↦ by
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
      have h0 : Tendsto (fun n : ℕ ↦ -2 * Real.pi * (1 / (n + 1 : ℝ)) * x) atTop (𝓝 0) := by
        simpa only [one_div, mul_zero, zero_mul] using
          (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat).const_mul
            (-2 * Real.pi)).mul_const x
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0)
    fun n ↦ ?_
  set σ : ℝ := 1 / (n + 1 : ℝ)
  have hσ : 0 < σ := by positivity
  obtain ⟨u, hu_eq, hu_pw⟩ := Lp.isPaleyWienerOn_Ioi_zero_of_halfPlane_bound hG_diff
    (fun x hx ↦ ⟨(hGH_bd x hx).1, (hGH_bd x hx).2.2.1⟩) hσ
  obtain ⟨v, hv_eq, hv_pw⟩ := Lp.isPaleyWienerOn_Ioi_zero_of_halfPlane_bound hH_diff
    (fun x hx ↦ ⟨(hGH_bd x hx).2.1, (hGH_bd x hx).2.2.2⟩) hσ
  let w : ℝ → ℂ := fun t ↦ F ((σ : ℂ) - (t : ℂ) * I)
  have hw_eq : w =ᵐ[volume] fun t : ℝ ↦ (u : ℝ → ℂ) t * (v : ℝ → ℂ) t := by
    filter_upwards [hu_eq, hv_eq] with t h1 h2
    dsimp only [w]; rw [h1, h2, hGH ((σ : ℂ) - (t : ℂ) * I) (by simp [hσ])]
  have hw_int : Integrable w volume :=
    (memLp_one_iff_integrable.mp ((Lp.memLp u).mul (Lp.memLp v))).congr hw_eq.symm
  let ψ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun ξ ↦ (Real.exp (-2 * Real.pi * σ * ξ) : ℂ) * 𝓕 f ξ)
  have hψ_int : Integrable ψ volume := by
    refine hf_hat.mono ((((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul
      hf.integrable.continuous_fourier).aestronglyMeasurable).indicator measurableSet_Ioi)
      (.of_forall fun ξ ↦ ?_)
    dsimp only [ψ]; by_cases hξ : ξ ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hξ.out, hσ]))
    · rw [indicator_of_notMem hξ, norm_zero]; exact norm_nonneg _
  have hw_inv : ∀ t : ℝ, w t = 𝓕⁻ ψ t := fun t ↦ by
    dsimp only [w, F]; rw [Real.fourierInv_eq, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    by_cases hξ : ξ ∈ Ioi (0 : ℝ)
    · simp only [ψ, indicator_of_mem hξ, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        Complex.ofReal_exp]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; simp [RCLike.inner_apply, conj_trivial]; ring
    · simp only [ψ, indicator_of_notMem hξ, smul_zero]
  have hFψ_int : Integrable (𝓕 ψ) volume :=
    hw_int.comp_neg.congr (.of_forall fun y ↦ by
      dsimp only; rw [Real.fourier_eq, show w (-y) = 𝓕⁻ ψ (-y) from hw_inv (-y), Real.fourierInv_eq]
      exact integral_congr_ae (.of_forall fun ξ ↦ by simp [RCLike.inner_apply, conj_trivial]))
  have hFw_eq : ∀ ξ : ℝ, 0 < ξ → 𝓕 w ξ = (Real.exp (-2 * Real.pi * σ * ξ) : ℂ) * 𝓕 f ξ :=
    fun ξ hξ ↦ by
      have hcont_at : ContinuousAt ψ ξ :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).mul
          hf.integrable.continuous_fourier).continuousAt.congr
          (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hξ) fun η hη ↦
            (indicator_of_mem hη (f := fun η ↦ (Real.exp (-2 * Real.pi * σ * η) : ℂ) * 𝓕 f η)).symm)
      rw [show w = 𝓕⁻ ψ from funext hw_inv, hψ_int.fourier_fourierInv_eq hFψ_int hcont_at]
      dsimp only [ψ]; rw [indicator_of_mem (mem_Ioi.mpr hξ)]
  have hFu_mem : MemLp (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) 2 (volume.restrict (Ioi 0)) :=
    (Lp.memLp _).restrict _
  have hFv_mem : MemLp (𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) 2 (volume.restrict (Ioi 0)) :=
    (Lp.memLp _).restrict _
  have hpt_le : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-2 * Real.pi * σ * x) * ‖𝓕 f x‖ / x ≤
      (∫ η in Ioo 0 x, ‖(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η‖ *
        ‖(𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) (x - η)‖) / x := fun x hx ↦ by
    refine div_le_div_of_nonneg_right ?_ hx.out.le
    rw [← Real.norm_of_nonneg (Real.exp_nonneg _), ← Complex.norm_real, ← norm_mul,
      ← hFw_eq x hx.out, Lp.fourier_prod_eq_integral_Ioo_of_pw_Ioi_zero hu_pw hv_pw hw_eq x]
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ norm_mul _ _)
  have hcon_int := integrableOn_convolution_div_Ioi_zero hFu_mem hFv_mem
  have hLHS_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * Real.pi * σ * x) * ‖𝓕 f x‖ / x)
      (Ioi 0) volume :=
    hcon_int.mono' ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      hf.integrable.continuous_fourier.norm.measurable).div
      measurable_id).aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
          hx.out.le)]
        exact hpt_le x hx)
  have hu2_le := l2_fourier_Ioi_zero_le_of_eq hu_eq
    ((hGH_bd σ hσ).2.2.1.trans_eq (integral_neg_eq_self (fun t ↦ ‖f t‖) volume))
  have hv2_le := l2_fourier_Ioi_zero_le_of_eq hv_eq
    ((hGH_bd σ hσ).2.2.2.trans_eq (integral_neg_eq_self (fun t ↦ ‖f t‖) volume))
  refine ⟨hLHS_int, ?_⟩
  calc ∫ x in Ioi 0, Real.exp (-2 * Real.pi * σ * x) * ‖𝓕 f x‖ / x
      ≤ ∫ x in Ioi 0, (∫ η in Ioo 0 x, ‖(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η‖ *
          ‖(𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) (x - η)‖) / x :=
        setIntegral_mono_on hLHS_int hcon_int measurableSet_Ioi hpt_le
    _ ≤ Real.pi * Real.sqrt (∫ η in Ioi 0, ‖(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) η‖ ^ 2) *
          Real.sqrt (∫ η in Ioi 0, ‖(𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) η‖ ^ 2) :=
        integral_convolution_div_Ioi_zero_le hFu_mem hFv_mem
    _ ≤ Real.pi * Real.sqrt (∫ t : ℝ, ‖f t‖) * Real.sqrt (∫ t : ℝ, ‖f t‖) := by gcongr
    _ = Real.pi * ∫ t : ℝ, ‖f t‖ := by
        rw [mul_assoc, Real.mul_self_sqrt (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- **Hardy's inequality on `(0, ∞)` with sharp constant `π`.** For every `f ∈ PW¹((0, ∞))`,
`x ↦ ‖𝓕 f x‖ / x` is integrable on `(0, ∞)` and `∫ x in Ioi 0, ‖𝓕 f x‖ / x ≤ π * ∫ t, ‖f t‖`. -/
theorem IsPaleyWienerOne.hardy_Ioi_zero {f : ℝ → ℂ} (hf : IsPaleyWienerOne (Ioi 0) f) :
    IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / x) (Ioi 0) volume ∧
      ∫ x in Ioi 0, ‖𝓕 f x‖ / x ≤ Real.pi * ∫ t : ℝ, ‖f t‖ := by
  let G : ℕ → ℝ → ℂ := fun n x ↦
    ((Real.sqrt (n + 1 : ℝ) * Real.exp (-Real.pi * (n + 1 : ℝ) * x ^ 2) : ℝ) : ℂ)
  have hG_int : ∀ n : ℕ, Integrable (G n) volume := fun n ↦ by
    refine Complex.ofRealCLM.integrable_comp ?_
    convert (integrable_exp_neg_mul_sq
      (by positivity : 0 < Real.pi * (n + 1 : ℝ))).const_mul (Real.sqrt (n + 1 : ℝ)) using 1
    ext x; rw [neg_mul]; rfl
  have hG_norm : ∀ n : ℕ, ∫ x : ℝ, ‖G n x‖ = 1 := fun n ↦ by
    have heq : (fun x : ℝ ↦ ‖G n x‖) =
        fun x : ℝ ↦ Real.sqrt (n + 1 : ℝ) * Real.exp (-(Real.pi * (n + 1 : ℝ)) * x ^ 2) :=
      funext fun x ↦ by
        dsimp only [G]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_mul]
    rw [heq, integral_const_mul, integral_gaussian (Real.pi * (n + 1 : ℝ)),
      div_mul_cancel_left₀ Real.pi_ne_zero, Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
  have hF_G : ∀ n : ℕ, ∀ ξ : ℝ,
      𝓕 (G n) ξ = (Real.exp (-Real.pi / (n + 1 : ℝ) * ξ ^ 2) : ℂ) := fun n ξ ↦ by
    have hGe : G n = (Real.sqrt (n + 1 : ℝ) : ℂ) •
        fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * ((n + 1 : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
      ext x; dsimp only [G, Pi.smul_apply]; rw [smul_eq_mul]; push_cast; ring
    rw [hGe, Real.fourier_const_smul, Pi.smul_apply,
      fourier_gaussian_pi (b := ((n + 1 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity),
      show ((n + 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (n + 1 : ℝ) : ℂ) by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; norm_num,
      smul_eq_mul]
    dsimp only
    rw [one_div, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))),
      one_mul, Complex.ofReal_exp]
    congr 1; push_cast; ring
  refine hardy_Ioi_zero_of_monotone_approx hf
    (mul_nonneg Real.pi_pos.le (integral_nonneg fun _ ↦ norm_nonneg _))
    (w := fun n x ↦ Real.exp (-Real.pi / (n + 1 : ℝ) * x ^ 2))
    (fun n ↦ Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2)))
    (fun m n hmn x _ ↦ Real.exp_le_exp.mpr (by
      have hdiv : Real.pi / (n + 1 : ℝ) ≤ Real.pi / (m + 1 : ℝ) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)
      rw [neg_div, neg_div]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hdiv) (sq_nonneg x)))
    (fun _ _ _ ↦ Real.exp_nonneg _)
    (fun x _ ↦ by
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
      have h0 : Tendsto (fun n : ℕ ↦ -Real.pi / (n + 1 : ℝ) * x ^ 2) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (((tendsto_const_nhds (x := -Real.pi)).div_atTop hnat).mul_const (x ^ 2)).congr
            fun n ↦ by ring
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0)
    fun n ↦ ?_
  let fn : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℂ ℂ] G n
  have hfn_pw : IsPaleyWienerOne (Ioi 0) fn := hf.convolution_right (hG_int n)
  have hGn_cont : Continuous (fun y : ℝ ↦
      ((Real.sqrt (n + 1 : ℝ) * Real.exp (-Real.pi * (n + 1 : ℝ) * y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2))).const_mul (Real.sqrt (n + 1 : ℝ)))
  have hfn_cont : Continuous fn := continuous_iff_continuousAt.mpr fun _ ↦ by
    refine continuousAt_of_dominated (F := fun x t ↦ f t * G n (x - t))
      (bound := fun t ↦ ‖f t‖ * Real.sqrt (n + 1 : ℝ))
      (.of_forall fun x ↦ hf.integrable.aestronglyMeasurable.mul
        (hGn_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (.of_forall fun x ↦ .of_forall fun t ↦ by
        dsimp only [G]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _)
          (Real.exp_le_one_iff.mpr ?_)) (norm_nonneg _)
        rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
      (hf.integrable.norm.mul_const _)
      (.of_forall fun t ↦ (continuous_const.mul
        (hGn_cont.comp (continuous_id.sub continuous_const))).continuousAt)
  have hF_fn : ∀ ξ : ℝ, 𝓕 fn ξ = 𝓕 f ξ * (Real.exp (-Real.pi / (n + 1 : ℝ) * ξ ^ 2) : ℂ) :=
    fun ξ ↦ by
      rw [show fn = f ⋆[ContinuousLinearMap.mul ℂ ℂ] G n from rfl,
        Real.fourier_mul_convolution_eq hf.integrable (hG_int n), hF_G n ξ]
  have hF_fn_int : Integrable (𝓕 fn) volume := by
    have hbd_f : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ ∫ t : ℝ, ‖f t‖ := fun ξ ↦ by
      rw [Real.fourier_eq]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [Circle.norm_smul]))
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi / (n + 1 : ℝ))).const_mul
      (∫ t : ℝ, ‖f t‖)).mono hfn_pw.integrable.continuous_fourier.aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [hF_fn ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.exp_nonneg _)),
      show Real.exp (-Real.pi / (n + 1 : ℝ) * ξ ^ 2) =
        Real.exp (-(Real.pi / (n + 1 : ℝ)) * ξ ^ 2) by ring_nf]
    exact mul_le_mul_of_nonneg_right (hbd_f ξ) (Real.exp_nonneg _)
  obtain ⟨hint_n, hle_n⟩ :=
    hardy_Ioi_zero_of_continuous_integrable_fourier hfn_pw hfn_cont hF_fn_int
  have heq_n : ∀ x : ℝ, Real.exp (-Real.pi / (n + 1 : ℝ) * x ^ 2) * ‖𝓕 f x‖ / x = ‖𝓕 fn x‖ / x :=
    fun x ↦ by
      rw [hF_fn x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  refine ⟨hint_n.congr_fun (fun x _ ↦ (heq_n x).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ heq_n x)]
  calc ∫ x in Ioi 0, ‖𝓕 fn x‖ / x ≤ Real.pi * ∫ t : ℝ, ‖fn t‖ := hle_n
    _ ≤ Real.pi * ((∫ t : ℝ, ‖f t‖) * (∫ t : ℝ, ‖G n t‖)) :=
        mul_le_mul_of_nonneg_left (integral_norm_convolution_mul_le hf.integrable (hG_int n))
          Real.pi_pos.le
    _ = Real.pi * ∫ t : ℝ, ‖f t‖ := by rw [hG_norm n, mul_one]

end HalfPlaneHardyIoiZero

/-! ### 2. Shifted Half-Lines and Autoconvolution Form -/

section ShiftedHalfLines

/-- **Hardy's inequality on a right half-line `(a, ∞)` with sharp constant `π`.** -/
theorem IsPaleyWienerOne.hardy_Ioi (a : ℝ) {f : ℝ → ℂ} (hf : IsPaleyWienerOne (Ioi a) f) :
    IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / (x - a)) (Ioi a) volume ∧
      ∫ x in Ioi a, ‖𝓕 f x‖ / (x - a) ≤ Real.pi * ∫ t : ℝ, ‖f t‖ := by
  let T : ℝ ≃ᵃ[ℝ] ℝ := AffineEquiv.constVAdd ℝ ℝ (-a)
  have himg : T '' Ioi a = Ioi 0 := by
    ext y; simp only [mem_image, mem_Ioi, T, AffineEquiv.constVAdd_apply, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by linarith, fun hy ↦ ⟨y + a, by linarith, by ring⟩⟩
  let g := MeasureTheory.affineFreqPush T f
  obtain ⟨hg_int, hg_le⟩ := (himg ▸ hf.affineFreqPush T).hardy_Ioi_zero
  have hg_ind : Integrable ((Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ‖𝓕 g y‖ / y)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg_int
  have hcomp : (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ‖𝓕 g y‖ / y) (x - a)) =
      (Ioi a).indicator (fun x : ℝ ↦ ‖𝓕 f x‖ / (x - a)) := by
    ext x; by_cases hx : x ∈ Ioi a
    · simp only [indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hx.out)), indicator_of_mem hx]
      dsimp only [g]
      rw [← show T x = x - a by simp [T, vadd_eq_add]; ring,
        fourier_affineFreqPush_apply_image T f x]
    · have hx0 : x - a ∉ Ioi (0 : ℝ) := fun h ↦ hx (by simpa [mem_Ioi, sub_pos] using h)
      simp only [indicator_of_notMem hx0, indicator_of_notMem hx]
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp (hcomp ▸ hg_ind.comp_sub_right a), ?_⟩
  rw [← integral_indicator measurableSet_Ioi, ← hcomp,
    integral_sub_right_eq_self (fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ ‖𝓕 g z‖ / z) y) a,
    integral_indicator measurableSet_Ioi, ← integral_norm_affineFreqPush T f]
  exact hg_le

/-- **Hardy's inequality on a left half-line `(-∞, b)` with sharp constant `π`.** -/
theorem IsPaleyWienerOne.hardy_Iio (b : ℝ) {f : ℝ → ℂ} (hf : IsPaleyWienerOne (Iio b) f) :
    IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / (b - x)) (Iio b) volume ∧
      ∫ x in Iio b, ‖𝓕 f x‖ / (b - x) ≤ Real.pi * ∫ t : ℝ, ‖f t‖ := by
  let T : ℝ ≃ᵃ[ℝ] ℝ :=
    (AffineEquiv.constVAdd ℝ ℝ (-b)).trans (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).toAffineEquiv
  have hT_app : ∀ x : ℝ, T x = b - x := fun x ↦ by simp [T, vadd_eq_add]; ring
  have himg : T '' Iio b = Ioi 0 := by
    ext y; simp only [mem_image, mem_Iio, mem_Ioi, hT_app]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ sub_pos.mpr hx, fun hy ↦ ⟨b - y, by linarith, by ring⟩⟩
  let g := MeasureTheory.affineFreqPush T f
  obtain ⟨hg_int, hg_le⟩ := (himg ▸ hf.affineFreqPush T).hardy_Ioi_zero
  have hg_ind : Integrable ((Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ‖𝓕 g y‖ / y)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg_int
  have hcomp : (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ‖𝓕 g y‖ / y) (b - x)) =
      (Iio b).indicator (fun x : ℝ ↦ ‖𝓕 f x‖ / (b - x)) := by
    ext x; by_cases hx : x ∈ Iio b
    · simp only [indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hx.out)), indicator_of_mem hx]
      dsimp only [g]; rw [← hT_app x, fourier_affineFreqPush_apply_image T f x]
    · have hx0 : b - x ∉ Ioi (0 : ℝ) := fun h ↦ hx (by simpa [mem_Iio, sub_pos] using h)
      simp only [indicator_of_notMem hx0, indicator_of_notMem hx]
  refine ⟨(integrable_indicator_iff measurableSet_Iio).mp (by
    rw [← hcomp]; exact (volume.measurePreserving_sub_left b).integrable_comp_of_integrable hg_ind),
    ?_⟩
  rw [← integral_indicator measurableSet_Iio, ← hcomp,
    integral_sub_left_eq_self (fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ ‖𝓕 g z‖ / z) y)
      volume b,
    integral_indicator measurableSet_Ioi, ← integral_norm_affineFreqPush T f]
  exact hg_le

/-- **Autoconvolution form of Hardy's inequality on `(0, ∞)`** (`autoconvolution (Ioi 0) x = x`). -/
theorem IsPaleyWienerOne.hardy_autoconvolution_Ioi_zero {f : ℝ → ℂ}
    (hf : IsPaleyWienerOne (Ioi 0) f) :
    IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / Convex.autoconvolution (Ioi (0 : ℝ)) x) (Ioi 0) volume ∧
      ∫ x in Ioi 0, ‖𝓕 f x‖ / Convex.autoconvolution (Ioi (0 : ℝ)) x ≤
        Real.pi * ∫ t : ℝ, ‖f t‖ := by
  have heq : EqOn (fun x : ℝ ↦ ‖𝓕 f x‖ / Convex.autoconvolution (Ioi (0 : ℝ)) x)
      (fun x : ℝ ↦ ‖𝓕 f x‖ / x) (Ioi 0) := fun x hx ↦ by
    dsimp only; rw [Convex.autoconvolution_Ioi_zero x, max_eq_left hx.out.le]
  refine ⟨hf.hardy_Ioi_zero.1.congr_fun (fun x hx ↦ (heq hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq]; exact hf.hardy_Ioi_zero.2

end ShiftedHalfLines

/-! ### 3. Hardy's Inequality on Bounded Open Intervals -/

section Intervals

/-- **Hardy's inequality on an arbitrary bounded open interval `(a, b)`** with explicit
constant `2π`. -/
theorem IsPaleyWienerOne.hardy_Ioo {a b : ℝ} {f : ℝ → ℂ}
    (hf : IsPaleyWienerOne (Ioo a b) f) :
    IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / min (x - a) (b - x)) (Ioo a b) volume ∧
      ∫ x in Ioo a b, ‖𝓕 f x‖ / min (x - a) (b - x) ≤ (2 * Real.pi) * ∫ t : ℝ, ‖f t‖ := by
  have h1 := (hf.mono Ioo_subset_Ioi_self).hardy_Ioi a
  have h2 := (hf.mono Ioo_subset_Iio_self).hardy_Iio b
  have h1' := h1.1.mono_set (Ioo_subset_Ioi_self : Ioo a b ⊆ Ioi a)
  have h2' := h2.1.mono_set (Ioo_subset_Iio_self : Ioo a b ⊆ Iio b)
  have hpt : ∀ x ∈ Ioo a b,
      ‖𝓕 f x‖ / min (x - a) (b - x) ≤ ‖𝓕 f x‖ / (x - a) + ‖𝓕 f x‖ / (b - x) :=
    fun x ⟨hxa, hxb⟩ ↦ by
      rcases le_total (x - a) (b - x) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (sub_pos.mpr hxb).le)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (div_nonneg (norm_nonneg _) (sub_pos.mpr hxa).le)
  have hint : IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / min (x - a) (b - x)) (Ioo a b) volume :=
    (h1'.add h2').mono' ((hf.integrable.continuous_fourier.norm.measurable.div
      ((continuous_id.sub continuous_const).min
        (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _)
          (le_min (sub_pos.mpr hx.1).le (sub_pos.mpr hx.2).le))]
        exact hpt x hx)
  refine ⟨hint, ?_⟩
  calc ∫ x in Ioo a b, ‖𝓕 f x‖ / min (x - a) (b - x)
      ≤ ∫ x in Ioo a b, ‖𝓕 f x‖ / (x - a) + ‖𝓕 f x‖ / (b - x) :=
        setIntegral_mono_on hint (h1'.add h2') measurableSet_Ioo hpt
    _ = (∫ x in Ioo a b, ‖𝓕 f x‖ / (x - a)) + ∫ x in Ioo a b, ‖𝓕 f x‖ / (b - x) :=
        integral_add h1' h2'
    _ ≤ (∫ x in Ioi a, ‖𝓕 f x‖ / (x - a)) + ∫ x in Iio b, ‖𝓕 f x‖ / (b - x) :=
        add_le_add
          (setIntegral_mono_set h1.1 ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
            div_nonneg (norm_nonneg _) (sub_pos.mpr hx.out).le)
            Ioo_subset_Ioi_self.eventuallySubset)
          (setIntegral_mono_set h2.1 ((ae_restrict_mem measurableSet_Iio).mono fun x hx ↦
            div_nonneg (norm_nonneg _) (sub_pos.mpr hx.out).le)
            Ioo_subset_Iio_self.eventuallySubset)
    _ ≤ (Real.pi * (∫ t : ℝ, ‖f t‖)) + Real.pi * (∫ t : ℝ, ‖f t‖) := add_le_add h1.2 h2.2
    _ = (2 * Real.pi) * (∫ t : ℝ, ‖f t‖) := by ring

/-- **Existence of a Hardy constant on `(a, b)`**. -/
theorem exists_hardy_Ioo {a b : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, IsPaleyWienerOne (Ioo a b) f →
      IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / min (x - a) (b - x)) (Ioo a b) volume ∧
      ∫ x in Ioo a b, ‖𝓕 f x‖ / min (x - a) (b - x) ≤ C * ∫ t : ℝ, ‖f t‖ :=
  ⟨2 * Real.pi, by positivity, fun _ hf ↦ hf.hardy_Ioo⟩

/-- **Hardy's inequality on `(-1, 1)`** (the unit interval `2 · (-1/2, 1/2)`). -/
theorem exists_hardy_Ioo_neg_one_one :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, IsPaleyWienerOne (Ioo (-1 : ℝ) 1) f →
      IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / (1 - |x|)) (Ioo (-1) 1) volume ∧
      ∫ x in Ioo (-1) 1, ‖𝓕 f x‖ / (1 - |x|) ≤ C * ∫ t : ℝ, ‖f t‖ := by
  refine ⟨2 * Real.pi, by positivity, fun f hf ↦ ?_⟩
  have h := hf.hardy_Ioo (a := -1) (b := 1)
  have heq : EqOn (fun x : ℝ ↦ ‖𝓕 f x‖ / (1 - |x|))
      (fun x : ℝ ↦ ‖𝓕 f x‖ / min (x - -1) (1 - x)) (Ioo (-1) 1) := fun x _ ↦ by
    dsimp only; congr 1; rw [sub_neg_eq_add, add_comm]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact (min_eq_right (by linarith)).symm
    · rw [abs_of_nonpos hx, sub_neg_eq_add]; exact (min_eq_left (by linarith)).symm
  refine ⟨h.1.congr_fun (fun x hx ↦ (heq hx).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq]; exact h.2

/-- **Autoconvolution form of Hardy's inequality on `2 · (-1/2, 1/2)`.** -/
theorem exists_hardy_autoconvolution_Ioo_neg_half_half :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ,
      IsPaleyWienerOne ((2 : ℝ) • Ioo (-1 / 2 : ℝ) (1 / 2)) f →
        IntegrableOn
          (fun x : ℝ ↦ ‖𝓕 f x‖ / Convex.autoconvolution (Ioo (-1 / 2 : ℝ) (1 / 2)) x)
          ((2 : ℝ) • Ioo (-1 / 2 : ℝ) (1 / 2)) volume ∧
        ∫ x in (2 : ℝ) • Ioo (-1 / 2 : ℝ) (1 / 2),
          ‖𝓕 f x‖ / Convex.autoconvolution (Ioo (-1 / 2 : ℝ) (1 / 2)) x ≤ C * ∫ t : ℝ, ‖f t‖ := by
  have himg : (2 : ℝ) • Ioo (-1 / 2 : ℝ) (1 / 2) = Ioo (-1 : ℝ) 1 := by
    ext x; simp only [mem_smul_set, smul_eq_mul, mem_Ioo]
    exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ hyx ▸ ⟨by linarith, by linarith⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨x / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
  obtain ⟨C, hC, hbd⟩ := exists_hardy_Ioo_neg_one_one
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  rw [himg] at hf ⊢; obtain ⟨hint, hle⟩ := hbd f hf
  have heq : EqOn (fun x : ℝ ↦ ‖𝓕 f x‖ / Convex.autoconvolution (Ioo (-1 / 2 : ℝ) (1 / 2)) x)
      (fun x : ℝ ↦ ‖𝓕 f x‖ / (1 - |x|)) (Ioo (-1) 1) := fun x hx ↦ by
    dsimp only; rw [Convex.autoconvolution_Ioo_neg_half_half x,
      max_eq_left (sub_nonneg.mpr (abs_lt.mpr hx).le)]
  refine ⟨hint.congr_fun (fun x hx ↦ (heq hx).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq]; exact hle

end Intervals

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma setIntegral_pos_fourier_div_of_isOpen {Ω : Set ℝ} (hΩ : IsOpen Ω)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ω) {w : ℝ → ℝ} (hw_pos : ∀ x ∈ Ω, 0 < w x)
    {φ : 𝓢(ℝ, ℂ)} (h1 : 𝓕 (φ : ℝ → ℂ) x₀ = 1)
    (hint : IntegrableOn (fun x : ℝ ↦ ‖𝓕 (φ : ℝ → ℂ) x‖ / w x) Ω volume) :
    0 < ∫ x in Ω, ‖𝓕 (φ : ℝ → ℂ) x‖ / w x := by
  have hnn : 0 ≤ᵐ[volume.restrict Ω] fun x : ℝ ↦ ‖𝓕 (φ : ℝ → ℂ) x‖ / w x :=
    (ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦ div_nonneg (norm_nonneg _) (hw_pos x hx).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  let U : Set ℝ := Function.support (𝓕 (φ : ℝ → ℂ)) ∩ Ω
  have hU_open : IsOpen U := (φ.integrable (μ := volume)).continuous_fourier.isOpen_support.inter hΩ
  have hU_sub : U ⊆ Function.support (fun x : ℝ ↦ ‖𝓕 (φ : ℝ → ℂ) x‖ / w x) ∩ Ω := by
    rintro x ⟨hx_supp, hxΩ⟩; refine ⟨?_, hxΩ⟩
    rw [Function.mem_support] at hx_supp ⊢
    exact div_ne_zero (norm_ne_zero_iff.mpr hx_supp) (hw_pos x hxΩ).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hU_sub)
  exact hU_open.measure_pos volume ⟨x₀, by simp [Function.mem_support, h1], hx₀⟩

/-- **Non-vacuity witness on `(0, ∞)`.** There exists `f ∈ PW¹((0, ∞))` with strictly positive
Hardy integral `0 < ∫ x in Ioi 0, ‖𝓕 f x‖ / x`. -/
theorem exists_pos_integral_hardy_Ioi_zero :
    ∃ f : ℝ → ℂ, IsPaleyWienerOne (Ioi 0) f ∧ 0 < ∫ x in Ioi 0, ‖𝓕 f x‖ / x := by
  obtain ⟨φ, _, h1, _, htsupp⟩ := exists_schwartz_fourier_one_on_compact
    (isCompact_singleton (x := (1 : ℝ))) isOpen_Ioi (singleton_subset_iff.mpr one_pos)
  have hpw : IsPaleyWienerOne (Ioi 0) (φ : ℝ → ℂ) :=
    .of_tsupport_fourier_subset (φ.integrable (μ := volume)) htsupp
  exact ⟨(φ : ℝ → ℂ), hpw, setIntegral_pos_fourier_div_of_isOpen isOpen_Ioi one_pos
    (fun _ hx ↦ hx.out) (h1 1 (mem_singleton 1)) hpw.hardy_Ioi_zero.1⟩

/-- **Non-vacuity witness on `(-1, 1)`.** There exists `f ∈ PW¹((-1, 1))` with strictly positive
interval Hardy integral `0 < ∫ x in Ioo (-1) 1, ‖𝓕 f x‖ / (1 - |x|)`. -/
theorem exists_pos_integral_hardy_Ioo_neg_one_one :
    ∃ f : ℝ → ℂ, IsPaleyWienerOne (Ioo (-1 : ℝ) 1) f ∧
      0 < ∫ x in Ioo (-1) 1, ‖𝓕 f x‖ / (1 - |x|) := by
  obtain ⟨φ, _, h1, _, htsupp⟩ := exists_schwartz_fourier_one_on_compact
    (isCompact_singleton (x := (0 : ℝ))) (isOpen_Ioo (a := -1) (b := 1))
    (singleton_subset_iff.mpr (by norm_num))
  have hpw : IsPaleyWienerOne (Ioo (-1 : ℝ) 1) (φ : ℝ → ℂ) :=
    .of_tsupport_fourier_subset (φ.integrable (μ := volume)) htsupp
  obtain ⟨_, _, hbd⟩ := exists_hardy_Ioo_neg_one_one
  exact ⟨(φ : ℝ → ℂ), hpw, setIntegral_pos_fourier_div_of_isOpen isOpen_Ioo
    (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) (fun _ hx ↦ sub_pos.mpr (abs_lt.mpr hx))
    (h1 0 (mem_singleton 0)) (hbd _ hpw).1⟩

/-- **Necessity of spectral vanishing at `0`.** If `f ∈ L¹(ℝ)` satisfies `𝓕 f 0 ≠ 0`, then
`x ↦ ‖𝓕 f x‖ / x` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_norm_fourier_div_of_fourier_zero_ne_zero {f : ℝ → ℂ}
    (hf : Integrable f volume) (hf0 : 𝓕 f 0 ≠ 0) :
    ¬ IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / x) (Ioi 0) volume := by
  intro hint
  have hc0 : 0 < ‖𝓕 f 0‖ / 2 := half_pos (norm_pos_iff.mpr hf0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuous_fourier.continuousAt
    (‖𝓕 f 0‖ / 2) hc0
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 (δ / 2)) volume := by
    refine ((hint.mono_set (show Ioc 0 (δ / 2) ⊆ Ioi 0 from fun _ hx ↦ hx.1)).const_mul
      (‖𝓕 f 0‖ / 2)⁻¹).mono' measurable_id.inv.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
    have hball : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2]
    have hnorm_lb : ‖𝓕 f 0‖ / 2 ≤ ‖𝓕 f x‖ := by
      have htri := norm_sub_norm_le (𝓕 f 0) (𝓕 f x)
      have hdist : ‖𝓕 f x - 𝓕 f 0‖ < ‖𝓕 f 0‖ / 2 := by simpa [dist_eq_norm] using hδ hball
      rw [norm_sub_rev] at htri; linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le)]
    calc x⁻¹ = (‖𝓕 f 0‖ / 2)⁻¹ * ((‖𝓕 f 0‖ / 2) * x⁻¹) := by field_simp [hc0.ne', hx.1.ne']
      _ ≤ (‖𝓕 f 0‖ / 2)⁻¹ * (‖𝓕 f x‖ / x) := by
          rw [div_eq_mul_inv (‖𝓕 f x‖) x]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnorm_lb (inv_nonneg.mpr hx.1.le)) (inv_nonneg.mpr hc0.le)
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 (δ / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hint_iv
  rcases hint_iv with h0 | h0
  · linarith
  · rw [Set.uIcc_of_le (by positivity)] at h0; exact h0 ⟨le_rfl, by positivity⟩

/-- **Sharpness counterexample.** There exists `f ∈ L¹(ℝ)` for which `x ↦ ‖𝓕 f x‖ / x` is not
integrable on `(0, ∞)`. -/
theorem exists_integrable_not_integrableOn_norm_fourier_div_Ioi_zero :
    ∃ f : ℝ → ℂ, Integrable f volume ∧
      ¬ IntegrableOn (fun x : ℝ ↦ ‖𝓕 f x‖ / x) (Ioi 0) volume := by
  obtain ⟨φ, _, h1, _, _⟩ := exists_schwartz_fourier_one_on_compact
    (isCompact_singleton (x := (0 : ℝ))) isOpen_univ (subset_univ _)
  exact ⟨(φ : ℝ → ℂ), φ.integrable (μ := volume),
    not_integrableOn_norm_fourier_div_of_fourier_zero_ne_zero (φ.integrable (μ := volume))
      (by rw [h1 0 (mem_singleton 0)]; exact one_ne_zero)⟩

end Witnesses

end MeasureTheory
