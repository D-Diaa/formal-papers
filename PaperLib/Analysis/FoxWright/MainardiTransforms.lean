module

public import PaperLib.Analysis.FoxWright.Residue
public import PaperLib.Analysis.FoxWright.Subordination
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Integral Transforms, Subordination, and Sine Series of Mainardi's $M$-Wright Function

Establishes the analytic and probabilistic transform theory of Mainardi's auxiliary function
`Real.mainardi` ($M_\nu(x) = W_{-\nu, 1 - \nu}(-x)$ for $0 \le \nu < 1$):

1. **Subordination identification and positivity**: `Real.mainardi_eq_wrightSubordKernel`
   identifies $M_\nu(x) = K_{\nu, 1 - \nu}(x)$ on $(0, \infty)$ for $0 < \nu < 1$ via Mellin
   vertical-line uniqueness (`MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq`) at $\sigma = 1/2$,
   yielding strict positivity on $[0, \infty)$ (`Real.mainardi_pos`) and nonnegativity for
   $0 \le \nu < 1$ (`Real.mainardi_nonneg`).
2. **Real-power moments and normalization**: `Real.integrableOn_rpow_mul_mainardi`,
   `Real.integral_rpow_mul_mainardi` ($\int_0^\infty x^\delta M_\nu(x)\,\mathrm{d}x =
   \Gamma(\delta + 1) / \Gamma(\nu \delta + 1)$ for $\delta > -1$), unit half-line mass
   (`Real.integral_mainardi_Ioi`), and bilateral symmetric PDF mass `2`
   (`Real.integral_mainardi_abs`).
3. **Mellin, Laplace, and Fourier transforms**: `Real.hasMellin_mainardi`,
   `Real.mellin_mainardi` (and $\nu = 0$ specializations), `Real.integral_exp_neg_mul_mainardi`,
   `LaplaceTransform.realLaplaceTransform_mainardi` ($E_\nu(-s)$ for $s \ge 0$),
   `Real.integral_cos_mul_mainardi` ($E_{2\nu}(-k^2)$), `Real.fourierIntegral_mainardi_abs`, and
   `Real.fourier_mainardi_abs`.
4. **Euler-reflection sine series and stable-subordinator density laws**:
   `Real.mainardi_eq_tsum_sin`, `Real.mainardi_eq_tsum_sin_real`,
   `ProbabilityTheory.stableSubDensity_eq_mainardi` ($g_\nu(t) = \nu t^{-\nu - 1} M_\nu(t^{-\nu})$),
   `LaplaceTransform.realLaplaceTransform_inv_rpow_mul_mainardi` ($\mathrm{e}^{-s^\nu}$), and
   `LaplaceTransform.realLaplaceTransform_inv_rpow_mul_mainardi_div`
   ($\mathrm{e}^{-s^\nu} / s^{1 - \nu}$ via parametric differentiation under the integral sign).

## Main declarations

* `Real.mainardi_eq_wrightSubordKernel`, `Real.mainardi_pos`, `Real.mainardi_nonneg`
* `Real.integrableOn_rpow_mul_mainardi`, `Real.integral_rpow_mul_mainardi`,
  `Real.integrableOn_mainardi`, `Real.integrable_mainardi_abs`,
  `Real.integral_mainardi_Ioi`, `Real.integral_mainardi_abs`
* `Real.hasMellin_mainardi`, `Real.mellin_mainardi`, `Real.hasMellin_mainardi_zero`,
  `Real.mellin_mainardi_zero`
* `Real.integrableOn_exp_neg_mul_mainardi`, `Real.integral_exp_neg_mul_mainardi`,
  `Real.integrableOn_exp_neg_mul_mainardi_zero`, `Real.integral_exp_neg_mul_mainardi_zero`
* `Real.integrableOn_cos_mul_mainardi`, `Real.integral_cos_mul_mainardi`,
  `Real.fourierIntegral_mainardi_abs`, `Real.fourier_mainardi_abs`
* `Real.mainardi_eq_tsum_sin`, `Real.mainardi_eq_tsum_sin_real`
* `ProbabilityTheory.stableSubDensity_eq_mainardi`
* `LaplaceTransform.realLaplaceTransform_mainardi`,
  `LaplaceTransform.realLaplaceTransform_mainardi_zero`,
  `LaplaceTransform.integrableOn_inv_rpow_mul_mainardi`,
  `LaplaceTransform.realLaplaceTransform_inv_rpow_mul_mainardi`,
  `LaplaceTransform.integrableOn_inv_rpow_mul_mainardi_div`,
  `LaplaceTransform.realLaplaceTransform_inv_rpow_mul_mainardi_div`
* `Real.mainardi_one_third_pos_witness`
* `LaplaceTransform.realLaplaceTransform_mainardi_half_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform Nat Real Topology

namespace Real

/-! ### 1. Subordination Identification, Positivity, and Real-Power Moments -/

/-- **Subordination kernel identification for `Real.mainardi`**: for `0 < ν < 1` and `0 < x`,
`Real.mainardi ν x = Real.wrightSubordKernel ν (1 - ν) x`, proved via Mellin vertical-line
uniqueness at `σ = 1 / 2`. -/
theorem mainardi_eq_wrightSubordKernel {ν x : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hx : 0 < x) :
    mainardi ν x = wrightSubordKernel ν (1 - ν) x := by
  have hμ : 0 < 1 - ν := sub_pos.mpr hν1
  let f : ℝ → ℂ := fun u ↦ (foxH1110 (1 - ν) ν 0 1 u : ℂ)
  let g : ℝ → ℂ := fun u ↦ (wrightSubordKernel ν (1 - ν) u : ℂ)
  have hf_mellin : ∀ y : ℝ, HasMellin f ((1 / 2 : ℝ) + y * Complex.I)
      (Complex.foxHKernel (1 - ν) ν 0 1 ((1 / 2 : ℝ) + y * Complex.I)) := fun y ↦ by
    refine hasMellin_foxH1110 (a₁ := 1 - ν) (A₁ := ν) (b₁ := 0) (B₁ := 1) hν0 hν1 ?_
    simp
  have hg_mellin : ∀ y : ℝ, HasMellin g ((1 / 2 : ℝ) + y * Complex.I)
      (Complex.Gamma ((1 / 2 : ℝ) + y * Complex.I) /
        Complex.Gamma ((ν : ℂ) * ((1 / 2 : ℝ) + y * Complex.I) + ((1 - ν : ℝ) : ℂ))) :=
    fun y ↦ hasMellin_wrightSubordKernel hν0 hν1 hμ (by simp)
  have hf_conv : MellinConvergent f (1 / 2 : ℝ) := by
    simpa using (hf_mellin 0).1
  have hg_conv : MellinConvergent g (1 / 2 : ℝ) := by
    simpa using (hg_mellin 0).1
  have hf_cont : ContinuousOn f (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_foxH1110 hν0 hν1)
  have hg_cont : ContinuousOn g (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_wrightSubordKernel ν (1 - ν))
  have heq_vert : ∀ y : ℝ,
      mellin f ((1 / 2 : ℝ) + y * Complex.I) = mellin g ((1 / 2 : ℝ) + y * Complex.I) := by
    intro y
    rw [(hf_mellin y).2, (hg_mellin y).2, Complex.foxHKernel_apply]
    push_cast
    simp only [zero_add, one_mul]
    congr 2
    ring
  have heq_c : f x = g x :=
    MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hf_conv hg_conv hf_cont hg_cont heq_vert hx
  rw [← foxH1110_mainardi hν0 hν1 hx]
  exact Complex.ofReal_injective heq_c

/-- **Strict positivity of `Real.mainardi`**: for `0 < ν < 1` and `0 ≤ x`,
`0 < Real.mainardi ν x`. -/
theorem mainardi_pos {ν x : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hx : 0 ≤ x) :
    0 < mainardi ν x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [mainardi_zero]
    exact inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hν1))
  · rw [mainardi_eq_wrightSubordKernel hν0 hν1 hx_pos]
    exact wrightSubordKernel_pos hν0 hν1 (sub_pos.mpr hν1) hx_pos

/-- **Nonnegativity of `Real.mainardi`**: for `0 ≤ ν < 1` and `0 ≤ x`,
`0 ≤ Real.mainardi ν x`. -/
theorem mainardi_nonneg {ν x : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hx : 0 ≤ x) :
    0 ≤ mainardi ν x := by
  rcases hν0.eq_or_lt with rfl | hν_pos
  · rw [mainardi_zero_param]
    exact (Real.exp_pos (-x)).le
  · exact (mainardi_pos hν_pos hν1 hx).le

/-- **Integrability of power-weighted `Real.mainardi`**: for `0 ≤ ν < 1` and `-1 < δ`,
`x ↦ x ^ δ * Real.mainardi ν x` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_mainardi {ν δ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hδ : -1 < δ) :
    IntegrableOn (fun x : ℝ ↦ x ^ δ * mainardi ν x) (Ioi 0) := by
  rcases hν0.eq_or_lt with rfl | hν_pos
  · refine (integrableOn_rpow_mul_exp_neg_rpow hδ one_pos).congr_fun (fun x _ ↦ ?_)
      measurableSet_Ioi
    simp only [mainardi_zero_param, Real.rpow_one]
  · refine (integrableOn_rpow_mul_wrightSubordKernel hν_pos hν1 (sub_pos.mpr hν1) hδ).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [mainardi_eq_wrightSubordKernel hν_pos hν1 hx]

/-- **Real-power moments of `Real.mainardi`**: for `0 ≤ ν < 1` and `-1 < δ`,
`∫ x in Ioi 0, x ^ δ * Real.mainardi ν x = Real.Gamma (δ + 1) / Real.Gamma (ν * δ + 1)`. -/
theorem integral_rpow_mul_mainardi {ν δ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hδ : -1 < δ) :
    (∫ x in Ioi (0 : ℝ), x ^ δ * mainardi ν x) =
      Real.Gamma (δ + 1) / Real.Gamma (ν * δ + 1) := by
  rcases hν0.eq_or_lt with rfl | hν_pos
  · rw [zero_mul, zero_add, Real.Gamma_one, div_one, Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [mainardi_zero_param, add_sub_cancel_right, mul_comm]
  · have h := integral_rpow_mul_wrightSubordKernel hν_pos hν1 (sub_pos.mpr hν1) hδ
    have hcongr : (∫ x in Ioi (0 : ℝ), x ^ δ * mainardi ν x) =
        ∫ x in Ioi (0 : ℝ), x ^ δ * wrightSubordKernel ν (1 - ν) x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [mainardi_eq_wrightSubordKernel hν_pos hν1 hx]
    rw [hcongr, h]
    congr 2
    ring

/-- **Half-line integrability of `Real.mainardi`**: for `0 ≤ ν < 1`, `Real.mainardi ν` is
integrable on `(0, ∞)`. -/
theorem integrableOn_mainardi {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    IntegrableOn (mainardi ν) (Ioi 0) :=
  (integrableOn_rpow_mul_mainardi hν0 hν1 (by norm_num : (-1 : ℝ) < 0)).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

/-- **Bilateral integrability of `x ↦ Real.mainardi ν |x|`**: for `0 ≤ ν < 1`,
`x ↦ Real.mainardi ν |x|` is integrable on `ℝ`. -/
theorem integrable_mainardi_abs {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    Integrable (fun x : ℝ ↦ mainardi ν |x|) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ mainardi ν |x|) (Ioi 0) :=
    (integrableOn_mainardi hν0 hν1).congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ ↦ mainardi ν |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hIoi
  exact integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ hIic.union hIoi)

/-- **Unit half-line mass of `Real.mainardi`**: for `0 ≤ ν < 1`,
`∫ x in Ioi 0, Real.mainardi ν x = 1`. -/
theorem integral_mainardi_Ioi {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    (∫ x in Ioi (0 : ℝ), mainardi ν x) = 1 := by
  have h := integral_rpow_mul_mainardi hν0 hν1 (by norm_num : (-1 : ℝ) < 0)
  have hcongr : (∫ x in Ioi (0 : ℝ), mainardi ν x) =
      ∫ x in Ioi (0 : ℝ), x ^ (0 : ℝ) * mainardi ν x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr, h, zero_add, mul_zero, zero_add, Real.Gamma_one, div_one]

/-- **Bilateral normalization of `x ↦ Real.mainardi ν |x|`**: for `0 ≤ ν < 1`,
`∫ x, Real.mainardi ν |x| = 2`, so `x ↦ (1 / 2) * Real.mainardi ν |x|` is a probability density
on `ℝ`. -/
theorem integral_mainardi_abs {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    (∫ x : ℝ, mainardi ν |x|) = 2 := by
  rw [integral_comp_abs, integral_mainardi_Ioi hν0 hν1, mul_one]

/-- **Positive witness at `ν = 1 / 3`**: `0 < Real.mainardi (1 / 3) x` for all `x ≥ 0`
(which via `Real.mainardi_one_third` also witnesses strict positivity of `Real.airyAi` on
`[0, ∞)`). -/
theorem mainardi_one_third_pos_witness {x : ℝ} (hx : 0 ≤ x) :
    0 < mainardi (1 / 3) x :=
  mainardi_pos (by norm_num) (by norm_num) hx

/-! ### 2. Mellin, Laplace, and Fourier Transforms of `Real.mainardi` -/

/-- **Complex Mellin transform of `Real.mainardi`** (`HasMellin` form): for `0 < ν < 1` and
`0 < z.re`, `HasMellin (fun x ↦ (Real.mainardi ν x : ℂ)) z
(Complex.Gamma z / Complex.Gamma ((ν : ℂ) * (z - 1) + 1))`. -/
theorem hasMellin_mainardi {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun x : ℝ ↦ (mainardi ν x : ℂ)) z
      (Complex.Gamma z / Complex.Gamma ((ν : ℂ) * (z - 1) + 1)) := by
  have hm := hasMellin_wrightSubordKernel hν0 hν1 (sub_pos.mpr hν1) hz
  have harg : (ν : ℂ) * z + ((1 - ν : ℝ) : ℂ) = (ν : ℂ) * (z - 1) + 1 := by
    push_cast; ring
  rw [harg] at hm
  refine ⟨hm.1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi, ?_⟩
  · dsimp only
    rw [mainardi_eq_wrightSubordKernel hν0 hν1 hx]
  · rw [← hm.2, mellin, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [mainardi_eq_wrightSubordKernel hν0 hν1 hx]

/-- **Complex Mellin transform of `Real.mainardi`** (value form): for `0 < ν < 1` and
`0 < z.re`, `mellin (fun x ↦ (Real.mainardi ν x : ℂ)) z =
Complex.Gamma z / Complex.Gamma ((ν : ℂ) * (z - 1) + 1)`. -/
theorem mellin_mainardi {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x : ℝ ↦ (mainardi ν x : ℂ)) z =
      Complex.Gamma z / Complex.Gamma ((ν : ℂ) * (z - 1) + 1) :=
  (hasMellin_mainardi hν0 hν1 hz).2

/-- **Complex Mellin transform of `Real.mainardi 0`** (`HasMellin` form): for `0 < z.re`,
`HasMellin (fun x ↦ (Real.mainardi 0 x : ℂ)) z (Complex.Gamma z)`. -/
theorem hasMellin_mainardi_zero {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun x : ℝ ↦ (mainardi 0 x : ℂ)) z (Complex.Gamma z) := by
  refine ⟨?_, ?_⟩
  · refine (Complex.GammaIntegral_convergent hz).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [mainardi_zero_param, smul_eq_mul, mul_comm]
  · rw [mellin, Complex.Gamma_eq_integral hz, Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp [mainardi_zero_param, mul_comm]

/-- **Complex Mellin transform of `Real.mainardi 0`** (value form): for `0 < z.re`,
`mellin (fun x ↦ (Real.mainardi 0 x : ℂ)) z = Complex.Gamma z`. -/
theorem mellin_mainardi_zero {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x : ℝ ↦ (mainardi 0 x : ℂ)) z = Complex.Gamma z :=
  (hasMellin_mainardi_zero hz).2

/-- **Half-line Laplace integrability of `Real.mainardi`**: for `0 < ν < 1` and `0 ≤ s`,
`x ↦ Real.exp (-s * x) * Real.mainardi ν x` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_mainardi {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * mainardi ν x) (Ioi 0) :=
  (integrableOn_exp_neg_mul_wrightSubordKernel hν0 hν1 (sub_pos.mpr hν1) hs).congr_fun
    (fun x hx ↦ by dsimp only; rw [mainardi_eq_wrightSubordKernel hν0 hν1 hx]) measurableSet_Ioi

/-- **Unilateral Laplace integral of `Real.mainardi`**: for `0 < ν < 1` and `0 ≤ s`,
`∫ x in Ioi 0, Real.exp (-s * x) * Real.mainardi ν x = Real.mittagLefflerOne ν (-s)`. -/
theorem integral_exp_neg_mul_mainardi {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hs : 0 ≤ s) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * mainardi ν x) = Real.mittagLefflerOne ν (-s) := by
  have h := integral_exp_neg_mul_wrightSubordKernel hν0 hν1 (sub_pos.mpr hν1) hs
  have hcongr : (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * mainardi ν x) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * wrightSubordKernel ν (1 - ν) x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [mainardi_eq_wrightSubordKernel hν0 hν1 hx]
  rw [hcongr, h, add_sub_cancel, mittagLefflerOne_def]

/-- **Half-line Laplace integrability of `Real.mainardi 0`**: for `0 ≤ s`,
`x ↦ Real.exp (-s * x) * Real.mainardi 0 x` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_mainardi_zero {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * mainardi 0 x) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -(1 + s)) (by linarith) 0).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mainardi_zero_param, ← Real.exp_add]
  congr 1
  ring

/-- **Unilateral Laplace integral of `Real.mainardi 0`**: for `0 ≤ s`,
`∫ x in Ioi 0, Real.exp (-s * x) * Real.mainardi 0 x = (1 + s)⁻¹`. -/
theorem integral_exp_neg_mul_mainardi_zero {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * mainardi 0 x) = (1 + s)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos (by linarith : 0 < 1 + s)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one,
    one_div] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [mainardi_zero_param, ← Real.exp_add]
  congr 1
  ring

/-- **Cosine integrability of `Real.mainardi`**: for `0 ≤ ν < 1` and `k : ℝ`,
`x ↦ Real.cos (k * x) * Real.mainardi ν x` is integrable on `(0, ∞)`. -/
theorem integrableOn_cos_mul_mainardi {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (k : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.cos (k * x) * mainardi ν x) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.cos (k * x) * mainardi ν x)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (continuous_mainardi hν1)).aestronglyMeasurable
  refine (integrableOn_mainardi hν0 hν1).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hnn : 0 ≤ mainardi ν x := mainardi_nonneg hν0 hν1 (le_of_lt hx)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)

/-- **Half-line cosine transform of `Real.mainardi`**: for `0 < ν < 1` and `k : ℝ`,
`∫ x in Ioi 0, Real.cos (k * x) * Real.mainardi ν x = Real.mittagLefflerOne (2 * ν) (-k ^ 2)`,
proved via `MeasureTheory.integral_tsum_of_summable_integral_norm` on the cosine power series
and the even moments of `Real.mainardi`. -/
theorem integral_cos_mul_mainardi {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (k : ℝ) :
    (∫ x in Ioi (0 : ℝ), Real.cos (k * x) * mainardi ν x) =
      Real.mittagLefflerOne (2 * ν) (-k ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n x ↦
    ((-1 : ℝ) ^ n * k ^ (2 * n) / (((2 * n).factorial : ℝ))) * (x ^ (2 * n) * mainardi ν x)
  have hmom (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ (2 * n) * mainardi ν x) μ ∧
      (∫ x, x ^ (2 * n) * mainardi ν x ∂μ) =
        (((2 * n).factorial : ℝ)) / Real.Gamma ((2 * ν) * (n : ℝ) + 1) := by
    have hδ : (-1 : ℝ) < ((2 * n : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)]
    have hi := integrableOn_rpow_mul_mainardi hν0.le hν1 hδ
    have hv := integral_rpow_mul_mainardi hν0.le hν1 hδ
    refine ⟨hi.congr_fun (fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi, ?_⟩
    have hcongr : (∫ x, x ^ (2 * n) * mainardi ν x ∂μ) =
        ∫ x in Ioi (0 : ℝ), x ^ ((2 * n : ℕ) : ℝ) * mainardi ν x :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [Real.rpow_natCast]
    rw [hcongr, hv, Real.Gamma_nat_eq_factorial]
    congr 2
    push_cast
    ring
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ (hmom n).1.const_mul _
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ) := by
    refine (Real.hasSum_mittagLeffler (by positivity : 0 < 2 * ν) 1 (k ^ 2)).summable.congr
      fun n ↦ ?_
    have hcongr : (∫ x, ‖F n x‖ ∂μ) =
        (k ^ (2 * n) / (((2 * n).factorial : ℝ))) * ∫ x, x ^ (2 * n) * mainardi ν x ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hnn : 0 ≤ x ^ (2 * n) * mainardi ν x :=
        mul_nonneg (pow_nonneg (le_of_lt hx) _) (mainardi_nonneg hν0.le hν1 (le_of_lt hx))
      have hk2n : 0 ≤ k ^ (2 * n) := Even.pow_nonneg (even_two_mul n) k
      have hterm_nn : 0 ≤ k ^ (2 * n) / ((2 * n).factorial : ℝ) * (x ^ (2 * n) * mainardi ν x) :=
        mul_nonneg (div_nonneg hk2n (Nat.cast_nonneg _)) hnn
      rw [show F n x = (-1 : ℝ) ^ n *
            (k ^ (2 * n) / ((2 * n).factorial : ℝ) * (x ^ (2 * n) * mainardi ν x)) by
          dsimp [F]; ring,
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg hterm_nn]
    rw [hcongr, (hmom n).2]
    have hfac : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_mul]
    field_simp [hfac]
  have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum).symm
  have hpt : (∫ x, ∑' n : ℕ, F n x ∂μ) =
      ∫ x in Ioi (0 : ℝ), Real.cos (k * x) * mainardi ν x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have heq : (fun n : ℕ ↦ F n x) =
        fun n : ℕ ↦ ((-1 : ℝ) ^ n * (k * x) ^ (2 * n) / (((2 * n).factorial : ℝ))) *
          mainardi ν x := by
      ext n
      dsimp only [F]
      rw [mul_pow]
      ring
    rw [heq, tsum_mul_right, ← Real.cos_eq_tsum]
  have hterm : (∑' n : ℕ, ∫ x, F n x ∂μ) = Real.mittagLefflerOne (2 * ν) (-k ^ 2) := by
    have hml := (Real.hasSum_mittagLeffler (by positivity : 0 < 2 * ν) 1 (-k ^ 2)).tsum_eq
    rw [← Real.mittagLefflerOne_def] at hml
    rw [← hml]
    congr 1
    ext n
    dsimp only [F]
    rw [integral_const_mul, (hmom n).2]
    have hfac : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (-k ^ 2) ^ n = (-1 : ℝ) ^ n * k ^ (2 * n) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 2 n]
    rw [hpow]
    field_simp [hfac]
  exact (hpt.symm.trans hswap).trans hterm

/-- **Bilateral complex Fourier integral of `x ↦ Real.mainardi ν |x|`**: for `0 < ν < 1` and
`k : ℝ`, `∫ x, Complex.exp (Complex.I * k * x) * Real.mainardi ν |x| =
2 * Real.mittagLefflerOne (2 * ν) (-k ^ 2)`. -/
theorem fourierIntegral_mainardi_abs {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (k : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (mainardi ν |x| : ℂ)) =
      (2 : ℂ) * (Real.mittagLefflerOne (2 * ν) (-k ^ 2) : ℂ) := by
  have hint_m : Integrable (fun x : ℝ ↦ mainardi ν |x|) := integrable_mainardi_abs hν0.le hν1
  have hint_cos : Integrable (fun x : ℝ ↦ Real.cos (k * x) * mainardi ν |x|) := by
    refine hint_m.mono'
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        ((continuous_mainardi hν1).comp continuous_abs)).aestronglyMeasurable) ?_
    filter_upwards with x
    have hnn : 0 ≤ mainardi ν |x| := mainardi_nonneg hν0.le hν1 (abs_nonneg x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hint_sin : Integrable (fun x : ℝ ↦ Real.sin (k * x) * mainardi ν |x|) := by
    refine hint_m.mono'
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        ((continuous_mainardi hν1).comp continuous_abs)).aestronglyMeasurable) ?_
    filter_upwards with x
    have hnn : 0 ≤ mainardi ν |x| := mainardi_nonneg hν0.le hν1 (abs_nonneg x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_sin_le_one _)
  have hint_c1 : Integrable (fun x : ℝ ↦ ((Real.cos (k * x) * mainardi ν |x| : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hint_cos
  have hint_c2 :
      Integrable (fun x : ℝ ↦ ((Real.sin (k * x) * mainardi ν |x| : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.integrable_comp hint_sin).mul_const Complex.I
  have hsplit : (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (mainardi ν |x| : ℂ)) =
      fun x : ℝ ↦ ((Real.cos (k * x) * mainardi ν |x| : ℝ) : ℂ) +
        ((Real.sin (k * x) * mainardi ν |x| : ℝ) : ℂ) * Complex.I := by
    ext x
    rw [show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hsin_zero : (∫ x : ℝ, Real.sin (k * x) * mainardi ν |x|) = 0 := by
    have hcomp := integral_neg_eq_self (fun x : ℝ ↦ Real.sin (k * x) * mainardi ν |x|) volume
    have hneg : (∫ x : ℝ, Real.sin (k * (-x)) * mainardi ν |-x|) =
        -∫ x : ℝ, Real.sin (k * x) * mainardi ν |x| := by
      simp_rw [mul_neg, Real.sin_neg, abs_neg, neg_mul, integral_neg]
    linarith
  have hcos_val : (∫ x : ℝ, Real.cos (k * x) * mainardi ν |x|) =
      2 * Real.mittagLefflerOne (2 * ν) (-k ^ 2) := by
    have heq : (fun x : ℝ ↦ Real.cos (k * x) * mainardi ν |x|) =
        fun x : ℝ ↦ (fun u : ℝ ↦ Real.cos (k * u) * mainardi ν u) |x| := by
      ext x
      dsimp only
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, mul_neg, Real.cos_neg]
    rw [heq, integral_comp_abs (f := fun u : ℝ ↦ Real.cos (k * u) * mainardi ν u),
      integral_cos_mul_mainardi hν0 hν1 k]
  have hc_int : (∫ x : ℝ, ((Real.cos (k * x) * mainardi ν |x| : ℝ) : ℂ)) =
      ((∫ x : ℝ, Real.cos (k * x) * mainardi ν |x| : ℝ) : ℂ) := integral_ofReal
  have hs_int : (∫ x : ℝ, ((Real.sin (k * x) * mainardi ν |x| : ℝ) : ℂ)) =
      ((∫ x : ℝ, Real.sin (k * x) * mainardi ν |x| : ℝ) : ℂ) := integral_ofReal
  rw [hsplit, integral_add hint_c1 hint_c2, integral_mul_const, hc_int, hs_int,
    hsin_zero, hcos_val]
  push_cast
  ring

/-- **Mathlib Fourier transform of `x ↦ Real.mainardi ν |x|`**: for `0 < ν < 1` and `k : ℝ`,
`𝓕 (fun x ↦ (Real.mainardi ν |x| : ℂ)) k =
2 * Real.mittagLefflerOne (2 * ν) (-(2 * Real.pi * k) ^ 2)`. -/
theorem fourier_mainardi_abs {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (k : ℝ) :
    𝓕 (fun x : ℝ ↦ (mainardi ν |x| : ℂ)) k =
      (2 : ℂ) * (Real.mittagLefflerOne (2 * ν) (-(2 * Real.pi * k) ^ 2) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun v : ℝ ↦
        Complex.exp (((-2 * Real.pi * v * k : ℝ) : ℂ) * Complex.I) • (mainardi ν |v| : ℂ)) =
      fun v : ℝ ↦
        Complex.exp (Complex.I * ((-2 * Real.pi * k : ℝ) : ℂ) * (v : ℂ)) *
          (mainardi ν |v| : ℂ) := by
    ext v
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [heq, fourierIntegral_mainardi_abs hν0 hν1 (-2 * Real.pi * k)]
  have hsq : (-2 * Real.pi * k) ^ 2 = (2 * Real.pi * k) ^ 2 := by ring
  rw [hsq]

/-! ### 3. Euler-Reflection Sine Series Representation -/

/-- **Euler-reflection sine series for `Complex.mainardi`**: for `0 < ν < 1` and `z : ℂ`,
`Complex.mainardi ν z = π⁻¹ * ∑' n, (-z)^n / n! * Γ(ν * (n + 1)) * sin(π * ν * (n + 1))`. -/
theorem mainardi_eq_tsum_sin {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (z : ℂ) :
    Complex.mainardi ν z =
      (Real.pi : ℂ)⁻¹ * ∑' n : ℕ, (-z) ^ n / (n.factorial : ℂ) *
        Complex.Gamma ((ν : ℂ) * ((n : ℂ) + 1)) *
        Complex.sin ((Real.pi : ℂ) * (ν : ℂ) * ((n : ℂ) + 1)) := by
  have hsum := Complex.hasSum_wright (by linarith : -1 < -ν) (1 - (ν : ℂ)) (-z)
  rw [Complex.mainardi_def, ← hsum.tsum_eq, ← tsum_mul_left]
  congr 1
  ext n
  let w : ℂ := -(ν : ℂ) * (n : ℂ) + (1 - (ν : ℂ))
  have hw1 : 1 - w = (ν : ℂ) * ((n : ℂ) + 1) := by dsimp [w]; ring
  have hw1_re : 0 < (1 - w).re := by
    rw [hw1]
    have hre : ((ν : ℂ) * ((n : ℂ) + 1)).re = ν * ((n : ℝ) + 1) := by simp
    rw [hre]
    positivity
  have hinv : (Complex.Gamma w)⁻¹ =
      Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ) * Complex.Gamma (1 - w) := by
    by_cases hGw : Complex.Gamma w = 0
    · obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff w).mp hGw
      have hsin : Complex.sin ((Real.pi : ℂ) * -(m : ℂ)) = 0 := by
        rw [mul_neg, Complex.sin_neg, mul_comm, Complex.sin_nat_mul_pi, neg_zero]
      rw [hGw, inv_zero, hm, hsin, zero_div, zero_mul]
    · have hG1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw1_re
      have hrefl := Complex.Gamma_mul_Gamma_one_sub w
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsin : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := fun h0 ↦ by
        rw [h0, div_zero] at hrefl
        exact mul_ne_zero hGw hG1 hrefl
      rw [eq_div_iff hsin] at hrefl
      field_simp [hGw, hpi]
      linear_combination -hrefl
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * w) =
      Complex.sin ((Real.pi : ℂ) * (ν : ℂ) * ((n : ℂ) + 1)) := by
    have harg : (Real.pi : ℂ) * w =
        (Real.pi : ℂ) - (Real.pi : ℂ) * (ν : ℂ) * ((n : ℂ) + 1) := by
      dsimp [w]; ring
    rw [harg, Complex.sin_pi_sub]
  rw [show ((-ν : ℝ) : ℂ) * (n : ℂ) + (1 - (ν : ℂ)) = w by push_cast; rfl,
    div_mul_eq_div_div, div_eq_mul_inv, hinv, hw1, hsin_eq]
  ring

/-- **Euler-reflection sine series for `Real.mainardi`**: for `0 < ν < 1` and `x : ℝ`,
`Real.mainardi ν x = π⁻¹ * ∑' n, (-x)^n / n! * Γ(ν * (n + 1)) * sin(π * ν * (n + 1))`. -/
theorem mainardi_eq_tsum_sin_real {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (x : ℝ) :
    mainardi ν x =
      Real.pi⁻¹ * ∑' n : ℕ, (-x) ^ n / (n.factorial : ℝ) *
        Real.Gamma (ν * ((n : ℝ) + 1)) * Real.sin (Real.pi * ν * ((n : ℝ) + 1)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mainardi, mainardi_eq_tsum_sin hν0 hν1 (x : ℂ), Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_tsum]
  congr 2
  ext n
  have hG : ((Real.Gamma (ν * ((n : ℝ) + 1)) : ℝ) : ℂ) =
      Complex.Gamma ((ν : ℂ) * ((n : ℂ) + 1)) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_natCast, hG, Complex.ofReal_sin]
  push_cast
  rfl

end Real

namespace ProbabilityTheory

/-! ### 4. Stable Subordinator Density Identification -/

/-- **Mainardi representation of the one-sided stable subordinator density**: for `0 < ν < 1` and
`0 < t`, `ProbabilityTheory.stableSubDensity (2 * ν) 1 t = (ν / t ^ (ν + 1)) *
Real.mainardi ν (t ^ (-ν))`, proved via Mellin vertical-line uniqueness at `σ = 1 / 2`. -/
theorem stableSubDensity_eq_mainardi {ν t : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (ht : 0 < t) :
    stableSubDensity (2 * ν) 1 t = (ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν)) := by
  let f : ℝ → ℂ := fun u ↦ (stableSubDensity (2 * ν) 1 u : ℂ)
  let g : ℝ → ℂ := fun u ↦ (((ν / u ^ (ν + 1)) * Real.mainardi ν (u ^ (-ν)) : ℝ) : ℂ)
  have hf_conv : MellinConvergent f (1 / 2 : ℝ) := by
    have hint := integrableOn_rpow_neg_mul_stableSubDensity (α := 2 * ν) (t := 1) (r := 1 / 2)
      (by linarith) (by linarith) one_pos (by norm_num)
    refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hint) (fun u hu ↦ ?_)
      measurableSet_Ioi
    dsimp only [f, Function.comp_apply, Complex.ofRealCLM_apply]
    rw [smul_eq_mul, Complex.ofReal_mul]
    congr 1
    rw [show (((1 / 2 : ℝ) : ℂ) - 1) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num,
      Complex.ofReal_cpow (le_of_lt (mem_Ioi.mp hu))]
  have hg_conv : MellinConvergent g (1 / 2 : ℝ) := by
    let w : ℂ := ((1 / 2 : ℝ) : ℂ) - (((ν + 1 : ℝ) : ℂ))
    have hw_div : 0 < (w / (-ν : ℝ)).re := by
      have hre : (w / ((-ν : ℝ) : ℂ)).re = (ν + 1 / 2) / ν := by
        dsimp [w]
        rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
        field_simp [hν0.ne']
        ring
      rw [show (w / (-ν : ℝ)).re = (w / ((-ν : ℝ) : ℂ)).re by rfl, hre]
      positivity
    have hm := (Real.hasMellin_mainardi hν0 hν1 hw_div).1
    have hcomp := (MellinConvergent.comp_rpow (f := fun u : ℝ ↦ (Real.mainardi ν u : ℂ))
      (a := -ν) (neg_ne_zero.mpr hν0.ne')).mpr hm
    have hcpow := (MellinConvergent.cpow_smul (f := fun u : ℝ ↦ (Real.mainardi ν (u ^ (-ν)) : ℂ))
      (s := (1 / 2 : ℝ)) (a := -((ν + 1 : ℝ) : ℂ))).mpr
      (by simpa [w, sub_eq_add_neg] using hcomp)
    refine (hcpow.const_smul (ν : ℂ)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    have hpow : (u : ℂ) ^ (-((ν + 1 : ℝ) : ℂ)) = (((u ^ (ν + 1))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hu0.le, Real.rpow_neg hu0.le]
    dsimp only [g]
    simp only [smul_eq_mul]
    rw [hpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc (ν : ℝ), ← div_eq_mul_inv]
  have hf_cont : ContinuousOn f (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuous_stableSubDensity (2 * ν) 1).continuousOn
  have hg_cont : ContinuousOn g (Ioi 0) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (continuousOn_const.div
      (continuousOn_id.rpow_const fun _ hu ↦ Or.inl (ne_of_gt hu))
      fun _ hu ↦ (Real.rpow_pos_of_pos hu _).ne').mul ?_
    exact (Real.continuous_mainardi hν1).comp_continuousOn
      (continuousOn_id.rpow_const fun _ hu ↦ Or.inl (ne_of_gt hu))
  have heq_vert : ∀ y : ℝ,
      mellin f ((1 / 2 : ℝ) + y * Complex.I) = mellin g ((1 / 2 : ℝ) + y * Complex.I) := by
    intro y
    let z : ℂ := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hz_re : z.re = 1 / 2 := by simp [z]
    have hf_pt : ∀ u ∈ Ioi (0 : ℝ),
        f u = (u : ℂ) ^ (-1 : ℂ) • (Real.stableInvKernel ν (u ^ (-ν)) : ℂ) := fun u hu ↦ by
      have hu0 : 0 < u := hu
      have hx0 : 0 < u ^ (-ν) := Real.rpow_pos_of_pos hu0 _
      have hback : (u ^ (-ν)) ^ (-ν⁻¹) = u := by
        rw [← Real.rpow_mul hu0.le, neg_mul_neg, mul_inv_cancel₀ hν0.ne', Real.rpow_one]
      have hq := Real.stableInvKernel_of_pos hν0 hν1 hx0
      rw [hback] at hq
      dsimp only [f]
      rw [hq, smul_eq_mul, Complex.cpow_neg_one, Complex.ofReal_mul, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hu0.ne'), one_mul]
    have hf_val : mellin f z =
        ((ν⁻¹ : ℝ) : ℂ) * (Complex.Gamma ((1 - z) / (ν : ℂ)) / Complex.Gamma (1 - z)) := by
      have hm1 : mellin f z =
          mellin (fun u : ℝ ↦ (Real.stableInvKernel ν (u ^ (-ν)) : ℂ)) (z - 1) := by
        have h_eq : mellin f z =
            mellin (fun u : ℝ ↦
              (u : ℂ) ^ (-1 : ℂ) • (Real.stableInvKernel ν (u ^ (-ν)) : ℂ)) z :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hf_pt u hu]
        rw [h_eq, mellin_cpow_smul, sub_eq_add_neg]
      have hm2 : mellin (fun u : ℝ ↦ (Real.stableInvKernel ν (u ^ (-ν)) : ℂ)) (z - 1) =
          (ν⁻¹ : ℂ) * mellin (fun u : ℝ ↦ (Real.stableInvKernel ν u : ℂ)) ((1 - z) / (ν : ℂ)) := by
        rw [mellin_comp_rpow (fun u : ℝ ↦ (Real.stableInvKernel ν u : ℂ)) (z - 1) (-ν),
          abs_neg, abs_of_pos hν0, Complex.real_smul, Complex.ofReal_inv]
        congr 2
        push_cast
        rw [div_neg, ← neg_div, neg_sub]
      have hre_pos : 0 < ((1 - z) / (ν : ℂ)).re := by
        have hre : ((1 - z) / (ν : ℂ)).re = (1 - z.re) / ν := by
          rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
        rw [hre, hz_re]
        positivity
      have hmel := (Real.hasMellin_stableInvKernel hν0 hν1 hre_pos).2
      have hmul_c : (ν : ℂ) * ((1 - z) / (ν : ℂ)) = 1 - z :=
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hν0.ne')
      rw [hm1, hm2, hmel, hmul_c]
      push_cast
      rfl
    have hg_pt : ∀ u ∈ Ioi (0 : ℝ),
        g u = (ν : ℂ) • ((u : ℂ) ^ (-((ν + 1 : ℝ) : ℂ)) •
          (Real.mainardi ν (u ^ (-ν)) : ℂ)) := fun u hu ↦ by
      have hu0 : 0 < u := hu
      have hpow : (u : ℂ) ^ (-((ν + 1 : ℝ) : ℂ)) = (((u ^ (ν + 1))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hu0.le, Real.rpow_neg hu0.le]
      dsimp only [g]
      simp only [smul_eq_mul]
      rw [hpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc (ν : ℝ),
        ← div_eq_mul_inv]
    have hg_val : mellin g z =
        Complex.Gamma ((1 - z) / (ν : ℂ) + 1) / Complex.Gamma ((1 - z) + 1) := by
      have hm1 : mellin g z =
          (ν : ℂ) * mellin (fun u : ℝ ↦ (Real.mainardi ν (u ^ (-ν)) : ℂ))
            (z - ((ν + 1 : ℝ) : ℂ)) := by
        have h_eq : mellin g z =
            mellin (fun u : ℝ ↦ (ν : ℂ) • ((u : ℂ) ^ (-((ν + 1 : ℝ) : ℂ)) •
              (Real.mainardi ν (u ^ (-ν)) : ℂ))) z :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hg_pt u hu]
        rw [h_eq,
          mellin_const_smul (fun u : ℝ ↦ (u : ℂ) ^ (-((ν + 1 : ℝ) : ℂ)) •
            (Real.mainardi ν (u ^ (-ν)) : ℂ)) z (ν : ℂ),
          mellin_cpow_smul (fun u : ℝ ↦ (Real.mainardi ν (u ^ (-ν)) : ℂ)) z
            (-((ν + 1 : ℝ) : ℂ)),
          smul_eq_mul, sub_eq_add_neg]
      have harg : (z - ((ν + 1 : ℝ) : ℂ)) / ((-ν : ℝ) : ℂ) = (1 - z) / (ν : ℂ) + 1 := by
        have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
        push_cast
        field_simp [hνc]
        ring
      have hre_pos : 0 < ((1 - z) / (ν : ℂ) + 1).re := by
        have hre : ((1 - z) / (ν : ℂ) + 1).re = (1 - z.re) / ν + 1 := by
          rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.sub_re,
            Complex.one_re]
        rw [hre, hz_re]
        positivity
      have hm2 : mellin (fun u : ℝ ↦ (Real.mainardi ν (u ^ (-ν)) : ℂ)) (z - ((ν + 1 : ℝ) : ℂ)) =
          (ν⁻¹ : ℂ) * (Complex.Gamma ((1 - z) / (ν : ℂ) + 1) /
            Complex.Gamma ((ν : ℂ) * (((1 - z) / (ν : ℂ) + 1) - 1) + 1)) := by
        rw [mellin_comp_rpow (fun u : ℝ ↦ (Real.mainardi ν u : ℂ))
            (z - ((ν + 1 : ℝ) : ℂ)) (-ν),
          abs_neg, abs_of_pos hν0, Complex.real_smul, Complex.ofReal_inv,
          show ((z - ((ν + 1 : ℝ) : ℂ)) / (-ν : ℝ)) =
            ((z - ((ν + 1 : ℝ) : ℂ)) / ((-ν : ℝ) : ℂ)) from rfl,
          harg, Real.mellin_mainardi hν0 hν1 hre_pos]
      have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
      have harg2 : (ν : ℂ) * (((1 - z) / (ν : ℂ) + 1) - 1) + 1 = (1 - z) + 1 := by
        field_simp [hνc]
        ring
      rw [hm1, hm2, harg2, ← mul_assoc, mul_inv_cancel₀ hνc, one_mul]
    have h1z_ne : 1 - z ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp [hz_re] at hre
      linarith
    have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
    have h1zν_ne : (1 - z) / (ν : ℂ) ≠ 0 := div_ne_zero h1z_ne hνc
    rw [hf_val, hg_val, Complex.Gamma_add_one _ h1zν_ne, Complex.Gamma_add_one _ h1z_ne]
    push_cast
    field_simp [h1z_ne, hνc]
  have heq_c : f t = g t :=
    MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hf_conv hg_conv hf_cont hg_cont heq_vert ht
  exact Complex.ofReal_injective heq_c

end ProbabilityTheory

namespace LaplaceTransform

/-! ### 5. Unilateral Laplace Transforms of `Real.mainardi` and Subordinate Powers -/

/-- **Unilateral real Laplace transform of `Real.mainardi`**: for `0 < ν < 1` and `0 ≤ s`,
`LaplaceTransform.realLaplaceTransform (Real.mainardi ν) s = Real.mittagLefflerOne ν (-s)`. -/
theorem realLaplaceTransform_mainardi {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hs : 0 ≤ s) :
    realLaplaceTransform (Real.mainardi ν) s = Real.mittagLefflerOne ν (-s) := by
  rw [realLaplaceTransform_def]
  exact Real.integral_exp_neg_mul_mainardi hν0 hν1 hs

/-- **Unilateral real Laplace transform of `Real.mainardi 0`**: for `0 ≤ s`,
`LaplaceTransform.realLaplaceTransform (Real.mainardi 0) s = (1 + s)⁻¹`. -/
theorem realLaplaceTransform_mainardi_zero {s : ℝ} (hs : 0 ≤ s) :
    realLaplaceTransform (Real.mainardi 0) s = (1 + s)⁻¹ := by
  rw [realLaplaceTransform_def]
  exact Real.integral_exp_neg_mul_mainardi_zero hs

/-- **Half-line Laplace integrability of `(ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))`**:
for `0 < ν < 1` and `0 ≤ s`, `t ↦ Real.exp (-s * t) * ((ν / t ^ (ν + 1)) *
Real.mainardi ν (t ^ (-ν)))` is integrable on `(0, ∞)`. -/
theorem integrableOn_inv_rpow_mul_mainardi {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hs : 0 ≤ s) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))))
      (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))))
      (volume.restrict (Ioi 0)) := by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_ |>.aestronglyMeasurable measurableSet_Ioi
    refine (continuousOn_const.div
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))
      fun _ ht ↦ (Real.rpow_pos_of_pos ht _).ne').mul ?_
    exact (Real.continuous_mainardi hν1).comp_continuousOn
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))
  refine (ProbabilityTheory.integrableOn_stableSubDensity (2 * ν) 1).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [← ProbabilityTheory.stableSubDensity_eq_mainardi hν0 hν1 ht0]
  have hnn : 0 ≤ ProbabilityTheory.stableSubDensity (2 * ν) 1 t :=
    ProbabilityTheory.stableSubDensity_nonneg _ _ _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
  exact mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr (by nlinarith))

/-- **Stretched-exponential Laplace transform of `Real.mainardi`**: for `0 < ν < 1` and `0 ≤ s`,
`LaplaceTransform.realLaplaceTransform (fun t ↦ (ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))) s
= Real.exp (-s ^ ν)`. -/
theorem realLaplaceTransform_inv_rpow_mul_mainardi {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hs : 0 ≤ s) :
    realLaplaceTransform (fun t : ℝ ↦ (ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))) s =
      Real.exp (-s ^ ν) := by
  rw [realLaplaceTransform_def]
  have hcongr : (∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν)))) =
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-(s * t)) * ProbabilityTheory.stableSubDensity (2 * ν) 1 t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [neg_mul, ProbabilityTheory.stableSubDensity_eq_mainardi hν0 hν1 ht]
  rw [hcongr,
    ProbabilityTheory.laplace_stableSubDensity (by linarith) (by linarith) one_pos hs,
    one_mul, show 2 * ν / 2 = ν by ring]

private lemma integrable_and_hasDerivAt_inv_rpow_mul_mainardi {ν s₀ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hs₀ : 0 < s₀) :
    Integrable
        (fun t : ℝ ↦ -t * Real.exp (-s₀ * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))))
        (volume.restrict (Ioi 0)) ∧
      HasDerivAt
        (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ),
          Real.exp (-s * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))))
        (∫ t in Ioi (0 : ℝ),
          -t * Real.exp (-s₀ * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))))
        s₀ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : ℝ → ℝ := fun t ↦ (ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))
  let F : ℝ → ℝ → ℝ := fun s t ↦ Real.exp (-s * t) * g t
  let F' : ℝ → ℝ → ℝ := fun s t ↦ -t * Real.exp (-s * t) * g t
  let U : Set ℝ := Ioo (s₀ / 2) (2 * s₀)
  have hU_nhds : U ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hg_cont : ContinuousOn g (Ioi 0) := by
    refine (continuousOn_const.div
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))
      fun _ ht ↦ (Real.rpow_pos_of_pos ht _).ne').mul ?_
    exact (Real.continuous_mainardi hν1).comp_continuousOn
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))
  have hg_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht ↦ by
    dsimp only [g]
    exact mul_nonneg (div_nonneg hν0.le (Real.rpow_pos_of_pos ht _).le)
      (Real.mainardi_nonneg hν0.le hν1 (Real.rpow_pos_of_pos ht _).le)
  let bound : ℝ → ℝ := fun t ↦ (4 / s₀) * (Real.exp (-(s₀ / 4) * t) * g t)
  have hbound_int : Integrable bound μ :=
    (integrableOn_inv_rpow_mul_mainardi hν0 hν1 (by positivity : 0 ≤ s₀ / 4)).const_mul (4 / s₀)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (bound := bound) hU_nhds
    (Eventually.of_forall fun s ↦
      ((Continuous.continuousOn (by fun_prop)).mul hg_cont).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_inv_rpow_mul_mainardi hν0 hν1 hs₀.le)
    (((Continuous.continuousOn (by fun_prop)).mul hg_cont).aestronglyMeasurable measurableSet_Ioi)
    (?_) hbound_int (?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht0 : 0 < t := ht
    have hgn : 0 ≤ g t := hg_nn t ht
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos ht0,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hgn]
    rw [← mul_assoc (4 / s₀)]
    refine mul_le_mul_of_nonneg_right ?_ hgn
    have hexp_s : Real.exp (-s * t) ≤ Real.exp (-(s₀ / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have hu_le : (s₀ / 4) * t ≤ Real.exp ((s₀ / 4) * t) := by
      linarith [Real.add_one_le_exp ((s₀ / 4) * t)]
    have ht_le : t ≤ (4 / s₀) * Real.exp ((s₀ / 4) * t) := by
      have h1 : (4 / s₀) * ((s₀ / 4) * t) = t := by field_simp [hs₀.ne']
      calc t = (4 / s₀) * ((s₀ / 4) * t) := h1.symm
        _ ≤ (4 / s₀) * Real.exp ((s₀ / 4) * t) :=
            mul_le_mul_of_nonneg_left hu_le (by positivity)
    calc t * Real.exp (-s * t)
        ≤ ((4 / s₀) * Real.exp ((s₀ / 4) * t)) * Real.exp (-(s₀ / 2) * t) :=
          mul_le_mul ht_le hexp_s (Real.exp_pos _).le (by positivity)
      _ = (4 / s₀) * (Real.exp ((s₀ / 4) * t) * Real.exp (-(s₀ / 2) * t)) := by ring
      _ = (4 / s₀) * Real.exp (-(s₀ / 4) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ s _
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * t)) (-t * Real.exp (-s * t)) s := by
      have hd := ((hasDerivAt_id s).neg.mul_const t).exp
      refine hd.congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]
      ring
    exact h1.mul_const (g t)

/-- **Half-line Laplace integrability of `t ↦ t ^ (-ν) * Real.mainardi ν (t ^ (-ν))`**: for
`0 < ν < 1` and `0 < s`, `t ↦ Real.exp (-s * t) * (t ^ (-ν) * Real.mainardi ν (t ^ (-ν)))` is
integrable on `(0, ∞)`. -/
theorem integrableOn_inv_rpow_mul_mainardi_div {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (-ν) * Real.mainardi ν (t ^ (-ν))))
      (Ioi 0) := by
  have hi := (integrable_and_hasDerivAt_inv_rpow_mul_mainardi hν0 hν1 hs).1
  refine IntegrableOn.congr_fun (hi.const_mul (-ν⁻¹)) (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have hpow : t / t ^ (ν + 1) = t ^ (-ν) := by
    rw [Real.rpow_add ht0, Real.rpow_one, mul_comm (t ^ ν), div_mul_eq_div_div,
      div_self ht0.ne', one_div, Real.rpow_neg ht0.le]
  calc -ν⁻¹ * (-t * Real.exp (-s * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))))
      = (ν⁻¹ * ν) * Real.exp (-s * t) * ((t / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν))) := by
        ring
    _ = Real.exp (-s * t) * (t ^ (-ν) * Real.mainardi ν (t ^ (-ν))) := by
        rw [inv_mul_cancel₀ hν0.ne', one_mul, hpow]

/-- **Laplace transform of `t ↦ t ^ (-ν) * Real.mainardi ν (t ^ (-ν))`**: for `0 < ν < 1` and
`0 < s`, `LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ (-ν) * Real.mainardi ν (t ^ (-ν))) s
= Real.exp (-s ^ ν) / s ^ (1 - ν)`. -/
theorem realLaplaceTransform_inv_rpow_mul_mainardi_div {ν s : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hs : 0 < s) :
    realLaplaceTransform (fun t : ℝ ↦ t ^ (-ν) * Real.mainardi ν (t ^ (-ν))) s =
      Real.exp (-s ^ ν) / s ^ (1 - ν) := by
  have hd_int := (integrable_and_hasDerivAt_inv_rpow_mul_mainardi hν0 hν1 hs).2
  have hd_rhs : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ ν))
      (-(ν * s ^ (ν - 1)) * Real.exp (-s ^ ν)) s :=
    ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).neg).exp.congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have heq : (fun u : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        Real.exp (-u * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν)))) =ᶠ[𝓝 s]
      fun u : ℝ ↦ Real.exp (-u ^ ν) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
    rw [← realLaplaceTransform_def, realLaplaceTransform_inv_rpow_mul_mainardi hν0 hν1 hu.le]
  have hd_eq : (∫ t in Ioi (0 : ℝ),
        -t * Real.exp (-s * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν)))) =
      -(ν * s ^ (ν - 1)) * Real.exp (-s ^ ν) :=
    (hd_int.congr_of_eventuallyEq heq.symm).unique hd_rhs
  have hcongr : (∫ t in Ioi (0 : ℝ),
        -t * Real.exp (-s * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν)))) =
      -ν * realLaplaceTransform (fun t : ℝ ↦ t ^ (-ν) * Real.mainardi ν (t ^ (-ν))) s := by
    rw [realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hpow : t / t ^ (ν + 1) = t ^ (-ν) := by
      rw [Real.rpow_add ht0, Real.rpow_one, mul_comm (t ^ ν), div_mul_eq_div_div,
        div_self ht0.ne', one_div, Real.rpow_neg ht0.le]
    calc -t * Real.exp (-s * t) * ((ν / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν)))
        = -ν * (Real.exp (-s * t) * ((t / t ^ (ν + 1)) * Real.mainardi ν (t ^ (-ν)))) := by ring
      _ = -ν * (Real.exp (-s * t) * (t ^ (-ν) * Real.mainardi ν (t ^ (-ν)))) := by rw [hpow]
  rw [hcongr] at hd_eq
  have hval : realLaplaceTransform (fun t : ℝ ↦ t ^ (-ν) * Real.mainardi ν (t ^ (-ν))) s =
      s ^ (ν - 1) * Real.exp (-s ^ ν) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hν0.ne')
    linear_combination hd_eq
  rw [hval, div_eq_mul_inv, ← Real.rpow_neg hs.le, neg_sub, mul_comm]

/-- **Gaussian Laplace witness at `ν = 1 / 2`**: for all `0 ≤ s`,
`LaplaceTransform.realLaplaceTransform (fun t ↦ π⁻¹/² * exp (-t² / 4)) s =
Real.mittagLefflerOne (1 / 2) (-s)`. -/
theorem realLaplaceTransform_mainardi_half_witness {s : ℝ} (hs : 0 ≤ s) :
    realLaplaceTransform (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2 / 4)) s =
      Real.mittagLefflerOne (1 / 2) (-s) := by
  simpa only [← Real.mainardi_one_half] using
    realLaplaceTransform_mainardi (by norm_num) (by norm_num) hs

end LaplaceTransform
