/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Abel-Regularized Fourier Inversion of Homogeneous Power Distributions

Abel-regularized and Hadamard-subtracted Fourier transforms of the one-dimensional homogeneous
power distributions `|x|^(-α) sgn(x)` and `|x|^(-α)` (`Kammler 2008`). For `ε > 0`, the damped
half-line sine and cosine transforms admit exact closed forms in terms of `Real.Gamma (1 - α)` and
`Real.arctan (z / ε)` on the extended parameter ranges `α < 2` (`α ≠ 1`) for the odd kernel and
`α < 1` (`α ≠ 0`) for the even kernel, while Hadamard subtraction `cos(z u) - 1` extends the even
kernel to `1 < α < 3` (`α ≠ 2`). Passing to the Abel limit `ε → 0⁺` via Euler's reflection formula
recovers the classical distributional Fourier inversion formulas, complemented by quantitative
`O(|z|^(-(p + 1)))` integration-by-parts bounds for `C²` remainders and two-term asymptotic
expansions.

## Main declarations

* `Fourier.abelFourierPowerOdd`, `Fourier.abelFourierPowerEven`,
  `Fourier.hadamardFourierPowerEven`
* `Fourier.integrableOn_exp_neg_mul_rpow_neg`,
  `Fourier.integrableOn_exp_neg_mul_rpow_neg_mul_sin`,
  `Fourier.integrableOn_exp_neg_mul_rpow_neg_mul_cos`
* `Fourier.abelFourierPowerOdd_eq_integral_univ`,
  `Fourier.abelFourierPowerEven_eq_integral_univ`
* `Fourier.integral_Ioi_exp_neg_mul_rpow_neg_mul_cos_of_lt_one`,
  `Fourier.integral_Ioi_exp_neg_mul_rpow_neg_mul_sin_of_lt_one`,
  `Fourier.integral_Ioi_exp_neg_mul_rpow_neg_mul_sin`
* `Fourier.abelFourierPowerOdd_eq`, `Fourier.abelFourierPowerEven_eq`
* `Fourier.tendsto_abelFourierPowerOdd_nhdsGT`, `Fourier.tendsto_abelFourierPowerEven_nhdsGT`,
  `Fourier.tendsto_hadamardFourierPowerEven_nhdsGT`
* `Fourier.norm_integral_Ioi_mul_sin_le_of_rpow_deriv_bound`,
  `Fourier.norm_integral_Ioi_mul_cos_le_of_rpow_deriv_bound`,
  `Fourier.tendsto_abelFourierOdd_two_power_nhdsGT`
* `Fourier.tendsto_abelFourierPowerOdd_half_nhdsGT`,
  `Fourier.tendsto_abelFourierPowerEven_half_nhdsGT`,
  `Fourier.tendsto_abelFourierPowerOdd_three_halves_nhdsGT`,
  `Fourier.tendsto_hadamardFourierPowerEven_three_halves_nhdsGT`
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Fourier

private lemma coe_sign_pos {z : ℝ} (hz : 0 < z) : (SignType.sign z : ℝ) = 1 := by
  simp [sign_pos hz]

private lemma coe_sign_neg {z : ℝ} (hz : z < 0) : (SignType.sign z : ℝ) = -1 := by
  simp [sign_neg hz]

private lemma abs_coe_sign_le_one (z : ℝ) : |(SignType.sign z : ℝ)| ≤ 1 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [sign_neg h]
  · simp
  · simp [sign_pos h]

/-! ### Abel-Regularized and Hadamard-Subtracted Power Kernels -/

/-- Abel-regularized inverse Fourier transform of the odd homogeneous power kernel
`|ξ|^(-α) sgn(ξ)` at frequency `z` with damping `ε > 0`. -/
def abelFourierPowerOdd (α ε z : ℝ) : ℂ :=
  (-Complex.I / Real.pi) *
    ((∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u) : ℝ) : ℂ)

@[simp]
theorem abelFourierPowerOdd_zero_right (α ε : ℝ) : abelFourierPowerOdd α ε 0 = 0 := by
  simp [abelFourierPowerOdd]

theorem abelFourierPowerOdd_neg_right (α ε z : ℝ) :
    abelFourierPowerOdd α ε (-z) = -abelFourierPowerOdd α ε z := by
  simp only [abelFourierPowerOdd, neg_mul, Real.sin_neg, mul_neg, integral_neg,
    Complex.ofReal_neg]

/-- Abel-regularized inverse Fourier transform of the even homogeneous power kernel `|ξ|^(-α)`
at frequency `z` with damping `ε > 0`. -/
def abelFourierPowerEven (α ε z : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.cos (z * u)

theorem abelFourierPowerEven_neg_right (α ε z : ℝ) :
    abelFourierPowerEven α ε (-z) = abelFourierPowerEven α ε z := by
  simp [abelFourierPowerEven]

/-- Hadamard-subtracted Abel-regularized inverse Fourier transform of the even homogeneous power
kernel `|ξ|^(-α)` for `1 < α < 3`, subtracting the `z = 0` Taylor jet `1` from `cos(z u)`. -/
def hadamardFourierPowerEven (α ε z : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * (Real.cos (z * u) - 1)

@[simp]
theorem hadamardFourierPowerEven_zero_right (α ε : ℝ) : hadamardFourierPowerEven α ε 0 = 0 := by
  simp [hadamardFourierPowerEven]

theorem hadamardFourierPowerEven_neg_right (α ε z : ℝ) :
    hadamardFourierPowerEven α ε (-z) = hadamardFourierPowerEven α ε z := by
  simp [hadamardFourierPowerEven]

/-! ### Half-Line Integrability and Symmetric Full-Line Representations -/

private lemma integrableOn_exp_neg_mul_rpow_Ioi_one (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-ε * u) * u ^ (-α)) (Ioi (1 : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-α)
  have hc : 0 < ε / 2 := half_pos hε
  let C : ℝ := (n.factorial : ℝ) / (ε / 2) ^ n
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(ε / 2) * u)) (Ioi (1 : ℝ)) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 1
  refine (hexp.const_mul C).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
  have hu0 : 0 < u := zero_lt_one.trans hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
  have hpow1 : u ^ (-α) ≤ u ^ n := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hu.le hn
  have hpow2 : u ^ n * Real.exp (-(ε / 2) * u) ≤ C := by
    have hfac := Real.pow_div_factorial_le_exp (ε / 2 * u) (mul_nonneg hc.le hu0.le) n
    rw [div_le_iff₀ (by positivity)] at hfac
    dsimp only [C]
    rw [show -(ε / 2) * u = -(ε / 2 * u) by ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc u ^ n * (ε / 2) ^ n = (ε / 2 * u) ^ n := by ring
      _ ≤ Real.exp (ε / 2 * u) * (n.factorial : ℝ) := by linarith
      _ = (n.factorial : ℝ) * Real.exp (ε / 2 * u) := mul_comm _ _
  have hexp_split : Real.exp (-ε * u) = Real.exp (-(ε / 2) * u) * Real.exp (-(ε / 2) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-ε * u) * u ^ (-α)
      ≤ Real.exp (-ε * u) * u ^ n := mul_le_mul_of_nonneg_left hpow1 (Real.exp_pos _).le
    _ = Real.exp (-(ε / 2) * u) * (u ^ n * Real.exp (-(ε / 2) * u)) := by rw [hexp_split]; ring
    _ ≤ Real.exp (-(ε / 2) * u) * C := mul_le_mul_of_nonneg_left hpow2 (Real.exp_pos _).le
    _ = C * Real.exp (-(ε / 2) * u) := mul_comm _ _

/-- For `α < 1` and `ε > 0`, `u ↦ exp (-ε u) u^(-α)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_rpow_neg {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-ε * u) * u ^ (-α)) (Ioi (0 : ℝ)) := by
  have hc := Complex.integrableOn_exp_neg_mul_rpow (α := 1 - α) (by linarith)
    (z := (ε : ℂ)) (by simpa using hε)
  refine hc.re.congr_fun (fun u (_ : 0 < u) ↦ ?_) measurableSet_Ioi
  change (Complex.exp (-((ε : ℂ) * (u : ℂ))) * ((u ^ (1 - α - 1) : ℝ) : ℂ)).re =
    Real.exp (-ε * u) * u ^ (-α)
  rw [show -((ε : ℂ) * (u : ℂ)) = ((-ε * u : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re, show 1 - α - 1 = -α by ring]

/-- For `α < 2` and `ε > 0`, `u ↦ exp (-ε u) u^(-α) sin(z u)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_rpow_neg_mul_sin {α ε : ℝ} (hα : α < 2) (hε : 0 < ε) (z : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u)) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (1 - α)) (Ioc (0 : ℝ) 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    refine (hpow.const_mul |z|).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    have hexp : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsin : |Real.sin (z * u)| ≤ |z| * u := by
      simpa [abs_mul, abs_of_pos hu0] using Real.abs_sin_le_abs (x := z * u)
    calc Real.exp (-ε * u) * u ^ (-α) * |Real.sin (z * u)|
        ≤ 1 * u ^ (-α) * (|z| * u) := by gcongr
      _ = |z| * (u ^ (-α) * u ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = |z| * u ^ (1 - α) := by rw [← Real.rpow_add hu0]; ring_nf
  · refine (integrableOn_exp_neg_mul_rpow_Ioi_one α hε).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _))
      (Real.abs_sin_le_one _)

/-- For `α < 1` and `ε > 0`, `u ↦ exp (-ε u) u^(-α) cos(z u)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_rpow_neg_mul_cos {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) (z : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-ε * u) * u ^ (-α) * Real.cos (z * u)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_neg_mul_rpow_neg hα hε).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg hu.le _)]
  exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
    (Real.abs_cos_le_one _)

private lemma measurable_exp_abs_rpow_neg (α ε : ℝ) :
    Measurable (fun ξ : ℝ ↦ Real.exp (-ε * |ξ|) * |ξ| ^ (-α)) :=
  (Real.measurable_exp.comp (measurable_const.mul measurable_norm)).mul
    (measurable_norm.pow_const (-α))

private lemma measurable_coe_sign : Measurable (fun ξ : ℝ ↦ (SignType.sign ξ : ℝ)) := by
  have heq : (fun ξ : ℝ ↦ (SignType.sign ξ : ℝ)) =
      fun ξ : ℝ ↦ if 0 < ξ then (1 : ℝ) else if ξ < 0 then -1 else 0 := by
    ext ξ
    rcases lt_trichotomy ξ 0 with h | rfl | h
    · simp [sign_neg h, h.not_gt, h]
    · simp
    · simp [sign_pos h, h]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma integrable_symm_exp_neg_abs_mul_rpow {α ε : ℝ} (hα : α < 1) (hε : 0 < ε)
    (g : ℝ → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bound : ∀ ξ : ℝ, ‖g ξ‖ ≤ Real.exp (-ε * |ξ|) * |ξ| ^ (-α)) :
    Integrable g := by
  have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
  have hpos : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ε * |ξ|) * |ξ| ^ (-α)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_rpow_neg hα hε).congr_fun
      (fun ξ (hξ : 0 < ξ) ↦ by rw [abs_of_pos hξ]) measurableSet_Ioi
  have hneg : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ε * |ξ|) * |ξ| ^ (-α)) (Iio (0 : ℝ)) := by
    have hmap := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))).mpr hpos
    rw [hpre] at hmap
    exact hmap.congr_fun (fun ξ _ ↦ by simp [abs_neg]) measurableSet_Iio
  have huniv : Integrable (fun ξ : ℝ ↦ Real.exp (-ε * |ξ|) * |ξ| ^ (-α)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact ((integrableOn_Iic_iff_integrableOn_Iio).mpr hneg).union hpos
  exact huniv.mono' hg_meas (Eventually.of_forall hg_bound)

private lemma integral_univ_eq_Ioi_add_neg (g : ℝ → ℂ) (hg : Integrable g) :
    ∫ ξ : ℝ, g ξ = ∫ u in Ioi (0 : ℝ), (g u + g (-u)) := by
  have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hg
  rw [compl_Ioi, integral_Iic_eq_integral_Iio] at hsplit
  have hneg : ∫ ξ in Iio (0 : ℝ), g ξ = ∫ u in Ioi (0 : ℝ), g (-u) := by
    have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ ↦ g (-x)) (Ioi (0 : ℝ))
    rw [hpre] at hmap
    simpa [neg_neg] using hmap
  have hneg_int : IntegrableOn (fun u : ℝ ↦ g (-u)) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn ((fun u : ℝ ↦ g (-u)) ∘ Neg.neg) (Neg.neg ⁻¹' Ioi (0 : ℝ)) volume := by
      rw [hpre]
      exact hg.integrableOn.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))).mp h1
  rw [← hsplit, hneg, ← integral_add hg.integrableOn hneg_int]

private lemma exp_neg_I_sub_exp_I (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (-Complex.I * ((-t : ℝ) : ℂ)) =
      (-2 * Complex.I) * ((Real.sin t : ℝ) : ℂ) := by
  rw [show -Complex.I * (t : ℂ) = (((-t : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    show -Complex.I * ((-t : ℝ) : ℂ) = ((t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_neg_I_add_exp_I (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) + Complex.exp (-Complex.I * ((-t : ℝ) : ℂ)) =
      (2 : ℂ) * ((Real.cos t : ℝ) : ℂ) := by
  rw [show -Complex.I * (t : ℂ) = (((-t : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    show -Complex.I * ((-t : ℝ) : ℂ) = ((t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- For `α < 1` and `ε > 0`, `abelFourierPowerOdd α ε z` equals the symmetric full-line inverse
Fourier integral `(2π)⁻¹ ∫_ℝ exp (-i z ξ) exp (-ε |ξ|) |ξ|^(-α) sgn(ξ) dξ`. -/
theorem abelFourierPowerOdd_eq_integral_univ {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) (z : ℝ) :
    abelFourierPowerOdd α ε z =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ξ : ℝ, Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
          ((Real.exp (-ε * |ξ|) * |ξ| ^ (-α) * (SignType.sign ξ : ℝ) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun ξ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
    ((Real.exp (-ε * |ξ|) * |ξ| ^ (-α) * (SignType.sign ξ : ℝ) : ℝ) : ℂ)
  have hg_meas : AEStronglyMeasurable g volume :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((measurable_exp_abs_rpow_neg α ε).mul measurable_coe_sign).aestronglyMeasurable)
  have hg_int : Integrable g := by
    refine integrable_symm_exp_neg_abs_mul_rpow hα hε g hg_meas fun ξ ↦ ?_
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      show -Complex.I * (z : ℂ) * (ξ : ℂ) = (((-z * ξ : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_of_le_one_right
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
      (abs_coe_sign_le_one ξ)
  rw [integral_univ_eq_Ioi_add_neg g hg_int]
  have hcongr : ∫ u in Ioi (0 : ℝ), (g u + g (-u)) =
      (-2 * Complex.I) *
        ((∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [g]
    rw [abs_of_pos hu, abs_neg, abs_of_pos hu, coe_sign_pos hu, coe_sign_neg (neg_lt_zero.mpr hu)]
    have he1 : -Complex.I * (z : ℂ) * (u : ℂ) = -Complex.I * ((z * u : ℝ) : ℂ) := by push_cast; ring
    have he2 : -Complex.I * (z : ℂ) * ((-u : ℝ) : ℂ) = -Complex.I * (((-(z * u) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [he1, he2]
    calc _ = (Complex.exp (-Complex.I * ((z * u : ℝ) : ℂ)) -
            Complex.exp (-Complex.I * (((-(z * u) : ℝ) : ℂ)))) *
            ((Real.exp (-ε * u) * u ^ (-α) : ℝ) : ℂ) := by push_cast; ring
      _ = (-2 * Complex.I) *
            ((Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u) : ℝ) : ℂ) := by
            rw [exp_neg_I_sub_exp_I]; push_cast; ring
  rw [hcongr, abelFourierPowerOdd]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  simp only [mul_comm z]

/-- For `α < 1` and `ε > 0`, `abelFourierPowerEven α ε z` equals the symmetric full-line inverse
Fourier integral `(2π)⁻¹ ∫_ℝ exp (-i z ξ) exp (-ε |ξ|) |ξ|^(-α) dξ`. -/
theorem abelFourierPowerEven_eq_integral_univ {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) (z : ℝ) :
    ((abelFourierPowerEven α ε z : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ξ : ℝ, Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
          ((Real.exp (-ε * |ξ|) * |ξ| ^ (-α) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun ξ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
    ((Real.exp (-ε * |ξ|) * |ξ| ^ (-α) : ℝ) : ℂ)
  have hg_meas : AEStronglyMeasurable g volume :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ))).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (measurable_exp_abs_rpow_neg α ε).aestronglyMeasurable)
  have hg_int : Integrable g := by
    refine integrable_symm_exp_neg_abs_mul_rpow hα hε g hg_meas fun ξ ↦ ?_
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)),
      show -Complex.I * (z : ℂ) * (ξ : ℂ) = (((-z * ξ : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_univ_eq_Ioi_add_neg g hg_int]
  have hcongr : ∫ u in Ioi (0 : ℝ), (g u + g (-u)) =
      (2 : ℂ) *
        ((∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.cos (z * u) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [g]
    rw [abs_of_pos hu, abs_neg, abs_of_pos hu]
    have he1 : -Complex.I * (z : ℂ) * (u : ℂ) = -Complex.I * ((z * u : ℝ) : ℂ) := by push_cast; ring
    have he2 : -Complex.I * (z : ℂ) * ((-u : ℝ) : ℂ) = -Complex.I * (((-(z * u) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [he1, he2]
    calc _ = (Complex.exp (-Complex.I * ((z * u : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * (((-(z * u) : ℝ) : ℂ)))) *
            ((Real.exp (-ε * u) * u ^ (-α) : ℝ) : ℂ) := by push_cast; ring
      _ = (2 : ℂ) *
            ((Real.exp (-ε * u) * u ^ (-α) * Real.cos (z * u) : ℝ) : ℂ) := by
            rw [exp_neg_I_add_exp_I]; push_cast; ring
  rw [hcongr, abelFourierPowerEven]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  simp only [mul_comm z]

/-! ### Exact Finite-`ε` Closed Forms -/

private lemma complex_laplace_power_formula {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) (z : ℝ) :
    ∫ u in Ioi (0 : ℝ),
      Complex.exp (-(((ε : ℂ) - Complex.I * (z : ℂ)) * (u : ℂ))) *
        ((u ^ (-α) : ℝ) : ℂ) =
      (((Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
          Real.cos ((1 - α) * Real.arctan (z / ε)) : ℝ) : ℂ) +
        ((Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
          Real.sin ((1 - α) * Real.arctan (z / ε)) : ℝ) : ℂ) * Complex.I) := by
  let w : ℂ := (ε : ℂ) - Complex.I * (z : ℂ)
  have hwre : 0 < w.re := by simp [w, hε]
  have hlap := Complex.integral_exp_neg_mul_rpow_eq (α := 1 - α) (by linarith) hwre
  have hcongr :
      (∫ u in Ioi (0 : ℝ), Complex.exp (-(w * (u : ℂ))) * ((u ^ (-α) : ℝ) : ℂ)) =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(w * (u : ℂ))) * ((u ^ ((1 - α) - 1) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [show (1 - α) - 1 = -α by ring]
  rw [hcongr, hlap]
  let R : ℝ := Real.sqrt (ε ^ 2 + z ^ 2)
  let θ : ℝ := -Real.arctan (z / ε)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hw_exp : Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) = w := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hRpos, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [θ, w]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    have hsq : Real.sqrt (1 + (z / ε) ^ 2) = R / ε := by
      have h1 : 1 + (z / ε) ^ 2 = (ε ^ 2 + z ^ 2) / ε ^ 2 := by field_simp [hε.ne']
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hε.le]
    have hcos : R * (1 / (R / ε)) = ε := by field_simp [hRpos.ne', hε.ne']
    have hsin : R * (-(z / ε / (R / ε))) = -z := by field_simp [hRpos.ne', hε.ne']
    rw [hsq]
    calc (R : ℂ) * (((1 / (R / ε) : ℝ) : ℂ) + (((-(z / ε / (R / ε)) : ℝ) : ℂ)) * Complex.I)
        = ((R * (1 / (R / ε)) : ℝ) : ℂ) + ((R * (-(z / ε / (R / ε))) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
      _ = (ε : ℂ) - Complex.I * (z : ℂ) := by rw [hcos, hsin]; push_cast; ring
  have hlog : Complex.log w = (Real.log R : ℂ) + (θ : ℂ) * Complex.I := by
    rw [← hw_exp]
    refine Complex.log_exp ?_ ?_ <;>
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add]
      linarith [Real.arctan_lt_pi_div_two (z / ε), Real.neg_pi_div_two_lt_arctan (z / ε),
        Real.pi_pos]
  rw [hlog]
  have hre_part : Real.exp (-(1 - α) * Real.log R) = (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) := by
    rw [mul_comm (-(1 - α)), ← Real.rpow_def_of_pos hRpos,
      show R = (ε ^ 2 + z ^ 2) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have him_part : -(1 - α) * θ = (1 - α) * Real.arctan (z / ε) := by dsimp only [θ]; ring
  rw [show -((1 - α : ℝ) : ℂ) * ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) =
      (((-(1 - α) * Real.log R : ℝ) : ℂ)) + (((-(1 - α) * θ : ℝ) : ℂ)) * Complex.I by
        push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, hre_part, Complex.exp_mul_I, him_part,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma complex_exp_neg_mul_rpow_integrand (α ε z u : ℝ) :
    Complex.exp (-(((ε : ℂ) - Complex.I * (z : ℂ)) * (u : ℂ))) * ((u ^ (-α) : ℝ) : ℂ) =
      ((Real.exp (-ε * u) * u ^ (-α) * Real.cos (z * u) : ℝ) : ℂ) +
        ((Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u) : ℝ) : ℂ) * Complex.I := by
  have hexp : Complex.exp (-(((ε : ℂ) - Complex.I * (z : ℂ)) * (u : ℂ))) =
      ((Real.exp (-ε * u) : ℝ) : ℂ) * Complex.exp (((z * u : ℝ) : ℂ) * Complex.I) := by
    rw [show -(((ε : ℂ) - Complex.I * (z : ℂ)) * (u : ℂ)) =
        (((-ε * u : ℝ) : ℂ)) + (((z * u : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.ofReal_exp]
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- For `α < 1` and `ε > 0`, the damped cosine power integral equals
`Γ(1 - α) (ε² + z²)^((α - 1)/2) cos((1 - α) arctan(z / ε))`. -/
theorem integral_Ioi_exp_neg_mul_rpow_neg_mul_cos_of_lt_one {α ε : ℝ} (hα : α < 1) (hε : 0 < ε)
    (z : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.cos (z * u) =
      Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
        Real.cos ((1 - α) * Real.arctan (z / ε)) := by
  let w : ℂ := (ε : ℂ) - Complex.I * (z : ℂ)
  have hint' : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-(w * (u : ℂ))) * ((u ^ (-α) : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    (Complex.integrableOn_exp_neg_mul_rpow (α := 1 - α) (by linarith)
      (z := w) (by simp [w, hε])).congr_fun
      (fun u _ ↦ by rw [show (1 - α) - 1 = -α by ring]) measurableSet_Ioi
  have hre := congr_arg Complex.re (complex_laplace_power_formula hα hε z)
  change RCLike.re (∫ u in Ioi (0 : ℝ), Complex.exp (-(w * (u : ℂ))) * ((u ^ (-α) : ℝ) : ℂ)) =
    _ at hre
  rw [← integral_re hint'] at hre
  have hcongr :
      (∫ u in Ioi (0 : ℝ), RCLike.re (Complex.exp (-(w * (u : ℂ))) * ((u ^ (-α) : ℝ) : ℂ))) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.cos (z * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp only [w]
      rw [complex_exp_neg_mul_rpow_integrand]
      simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [hcongr] at hre
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at hre
  linarith

/-- For `α < 1` and `ε > 0`, the damped sine power integral equals
`Γ(1 - α) (ε² + z²)^((α - 1)/2) sin((1 - α) arctan(z / ε))`. -/
theorem integral_Ioi_exp_neg_mul_rpow_neg_mul_sin_of_lt_one {α ε : ℝ} (hα : α < 1) (hε : 0 < ε)
    (z : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u) =
      Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
        Real.sin ((1 - α) * Real.arctan (z / ε)) := by
  let w : ℂ := (ε : ℂ) - Complex.I * (z : ℂ)
  have hint' : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-(w * (u : ℂ))) * ((u ^ (-α) : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    (Complex.integrableOn_exp_neg_mul_rpow (α := 1 - α) (by linarith)
      (z := w) (by simp [w, hε])).congr_fun
      (fun u _ ↦ by rw [show (1 - α) - 1 = -α by ring]) measurableSet_Ioi
  have him := congr_arg Complex.im (complex_laplace_power_formula hα hε z)
  change RCLike.im (∫ u in Ioi (0 : ℝ), Complex.exp (-(w * (u : ℂ))) * ((u ^ (-α) : ℝ) : ℂ)) =
    _ at him
  rw [← integral_im hint'] at him
  have hcongr :
      (∫ u in Ioi (0 : ℝ), RCLike.im (Complex.exp (-(w * (u : ℂ))) * ((u ^ (-α) : ℝ) : ℂ))) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp only [w]
      rw [complex_exp_neg_mul_rpow_integrand]
      simp only [RCLike.im_to_complex, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [hcongr] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at him
  linarith

private lemma tendsto_setIntegral_Ioi_nhdsGT_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Tendsto (fun a : ℝ ↦ ∫ u in Ioi a, f u) (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in Ioi (0 : ℝ), f u)) := by
  have hzero : Tendsto (fun a : ℝ ↦ ∫ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) a).indicator f u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ ‖f u‖)
      (Eventually.of_forall fun a ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun a ↦ Eventually.of_forall fun u ↦ norm_indicator_le_norm_self _ _)
      hf.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hev : (fun a : ℝ ↦ (Ioc (0 : ℝ) a).indicator f u) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
      filter_upwards [Ioo_mem_nhdsGT hu] with a ha
      exact indicator_of_notMem (fun hmem ↦ by linarith [hmem.2, ha.2]) _
    exact tendsto_const_nhds.congr' hev.symm
  simp only [integral_zero] at hzero
  have hev : (fun a : ℝ ↦ ∫ u in Ioi a, f u) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a : ℝ ↦ (∫ u in Ioi (0 : ℝ), f u) -
        ∫ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) a).indicator f u) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Ioc_subset_Ioi_self, ← Ioc_union_Ioi_eq_Ioi ha.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi ha.le))]
    ring
  simpa using (tendsto_const_nhds.sub hzero).congr' hev.symm

private lemma ibp_rpow_neg_mul_sin_step {α ε : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hε : 0 < ε)
    (z : ℝ) :
    (1 - α) * ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u) =
      -z * (∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-(α - 1)) * Real.cos (z * u)) +
        ε * (∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-(α - 1)) * Real.sin (z * u)) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u)
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-ε * u) * u ^ (-(α - 1)) * (z * Real.cos (z * u) - ε * Real.sin (z * u))
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) := integrableOn_exp_neg_mul_rpow_neg_mul_sin hα2 hε z
  have hcos_int := integrableOn_exp_neg_mul_rpow_neg_mul_cos (by linarith : α - 1 < 1) hε z
  have hsin_int := integrableOn_exp_neg_mul_rpow_neg_mul_sin (by linarith : α - 1 < 2) hε z
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    (IntegrableOn.sub (hcos_int.const_mul z) (hsin_int.const_mul ε)).congr_fun
      (fun u _ ↦ by dsimp only [g, Pi.sub_apply]; ring) measurableSet_Ioi
  have hibp_ab : ∀ a b : ℝ, 0 < a → a ≤ b →
      (1 - α) * (∫ u in a..b, f u) =
        b ^ (1 - α) * (Real.exp (-ε * b) * Real.sin (z * b)) -
          a ^ (1 - α) * (Real.exp (-ε * a) * Real.sin (z * a)) -
          ∫ u in a..b, g u := by
    intro a b ha hab
    have hpos : ∀ u ∈ uIcc a b, 0 < u := fun u hu ↦ by rw [uIcc_of_le hab] at hu; linarith [hu.1]
    have hu_deriv : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * u ^ (-α)) u :=
      fun u hu ↦ by
        have h := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (ne_of_gt (hpos u hu)))
        rwa [show 1 - α - 1 = -α by ring] at h
    have hv_deriv : ∀ u ∈ uIcc a b,
        HasDerivAt (fun t : ℝ ↦ Real.exp (-ε * t) * Real.sin (z * t))
          (Real.exp (-ε * u) * (z * Real.cos (z * u) - ε * Real.sin (z * u))) u :=
      fun u _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-ε * t)) (-ε * Real.exp (-ε * u)) u := by
          simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-ε)).exp
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (z * t)) (z * Real.cos (z * u)) u := by
          simpa [mul_comm] using ((hasDerivAt_id u).const_mul z).sin
        convert h1.mul h2 using 1; ring
    have hu'_int : IntervalIntegrable (fun u : ℝ ↦ (1 - α) * u ^ (-α)) volume a b :=
      (continuousOn_const.mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt (hpos u hu)))).intervalIntegrable
    have hv'_int : IntervalIntegrable
        (fun u : ℝ ↦ Real.exp (-ε * u) * (z * Real.cos (z * u) - ε * Real.sin (z * u)))
        volume a b := (by fun_prop : Continuous _).intervalIntegrable a b
    have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
    have hcongr1 :
        (∫ u in a..b, u ^ (1 - α) *
          (Real.exp (-ε * u) * (z * Real.cos (z * u) - ε * Real.sin (z * u)))) =
        ∫ u in a..b, g u :=
      intervalIntegral.integral_congr fun u _ ↦ by
        dsimp only [g]; rw [show -(α - 1) = 1 - α by ring]; ring
    have hcongr2 :
        (∫ u in a..b, (1 - α) * u ^ (-α) * (Real.exp (-ε * u) * Real.sin (z * u))) =
        (1 - α) * ∫ u in a..b, f u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [f]; ring
    rw [hcongr1, hcongr2] at hmul
    linarith
  have hlim_top : ∀ a : ℝ, 0 < a →
      (1 - α) * ∫ u in Ioi a, f u =
        -(a ^ (1 - α) * (Real.exp (-ε * a) * Real.sin (z * a))) - ∫ u in Ioi a, g u := by
    intro a ha
    have hf_lim := (intervalIntegral_tendsto_integral_Ioi a
      (hf_int.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id).const_mul (1 - α)
    have hg_lim := intervalIntegral_tendsto_integral_Ioi a
      (hg_int.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hexp_lim : Tendsto (fun b : ℝ ↦ Real.exp (-ε * b)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hε tendsto_id)).congr
        fun b ↦ by simp [neg_mul]
    have hbdry_top : Tendsto (fun b : ℝ ↦ b ^ (1 - α) * (Real.exp (-ε * b) * Real.sin (z * b)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_lim
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with b (hb : 1 ≤ b)
      have hb0 : 0 < b := zero_lt_one.trans_le hb
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hb0.le _),
        abs_of_pos (Real.exp_pos _)]
      have hrpow : b ^ (1 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)
      calc b ^ (1 - α) * (Real.exp (-ε * b) * |Real.sin (z * b)|)
          ≤ 1 * (Real.exp (-ε * b) * 1) := by gcongr; exact Real.abs_sin_le_one _
        _ = Real.exp (-ε * b) := by ring
    have hev : (fun b : ℝ ↦ (1 - α) * ∫ u in a..b, f u) =ᶠ[atTop]
        (fun b : ℝ ↦ b ^ (1 - α) * (Real.exp (-ε * b) * Real.sin (z * b)) -
          a ^ (1 - α) * (Real.exp (-ε * a) * Real.sin (z * a)) - ∫ u in a..b, g u) := by
      filter_upwards [eventually_ge_atTop a] with b hab
      exact hibp_ab a b ha hab
    simpa using tendsto_nhds_unique hf_lim
      (((hbdry_top.sub tendsto_const_nhds).sub hg_lim).congr' hev.symm)
  have hf_zero := (tendsto_setIntegral_Ioi_nhdsGT_zero hf_int).const_mul (1 - α)
  have hg_zero := tendsto_setIntegral_Ioi_nhdsGT_zero hg_int
  have hbdry_zero : Tendsto (fun a : ℝ ↦ a ^ (1 - α) * (Real.exp (-ε * a) * Real.sin (z * a)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun a : ℝ ↦ |z| * a ^ (2 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun a : ℝ ↦ a ^ (2 - α)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (2 - α))) :=
        (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 - α)).continuousAt.tendsto
      rw [Real.zero_rpow (by linarith : 2 - α ≠ 0)] at h0
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul |z|
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ha.le _),
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-ε * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsin : |Real.sin (z * a)| ≤ |z| * a := by
      simpa [abs_mul, abs_of_pos ha] using Real.abs_sin_le_abs (x := z * a)
    calc a ^ (1 - α) * (Real.exp (-ε * a) * |Real.sin (z * a)|)
        ≤ a ^ (1 - α) * (1 * (|z| * a)) := by gcongr
      _ = |z| * (a ^ (1 - α) * a ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = |z| * a ^ (2 - α) := by rw [← Real.rpow_add ha]; ring_nf
  have hev0 : (fun a : ℝ ↦ (1 - α) * ∫ u in Ioi a, f u) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a : ℝ ↦ -(a ^ (1 - α) * (Real.exp (-ε * a) * Real.sin (z * a))) -
        ∫ u in Ioi a, g u) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact hlim_top a ha
  have hmain := tendsto_nhds_unique hf_zero
    ((hbdry_zero.neg.sub hg_zero).congr' hev0.symm)
  simp only [neg_zero, zero_sub] at hmain
  have hg_split : ∫ u in Ioi (0 : ℝ), g u =
      z * (∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-(α - 1)) * Real.cos (z * u)) -
        ε * (∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-(α - 1)) * Real.sin (z * u)) := by
    have hcongr : ∫ u in Ioi (0 : ℝ), g u =
        ∫ u in Ioi (0 : ℝ),
          (z * (Real.exp (-ε * u) * u ^ (-(α - 1)) * Real.cos (z * u)) -
            ε * (Real.exp (-ε * u) * u ^ (-(α - 1)) * Real.sin (z * u))) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [g]; ring
    rw [hcongr, integral_sub (hcos_int.const_mul z) (hsin_int.const_mul ε),
      integral_const_mul, integral_const_mul]
  rw [hmain, hg_split]
  ring

/-- For all `α < 2` with `α ≠ 1` and all `ε > 0`, the damped sine power integral equals
`Γ(1 - α) (ε² + z²)^((α - 1)/2) sin((1 - α) arctan(z / ε))`. -/
theorem integral_Ioi_exp_neg_mul_rpow_neg_mul_sin {α ε : ℝ} (hα1 : α ≠ 1) (hα2 : α < 2)
    (hε : 0 < ε) (z : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * Real.sin (z * u) =
      Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
        Real.sin ((1 - α) * Real.arctan (z / ε)) := by
  rcases lt_or_gt_of_ne hα1 with hα_lt | hα_gt
  · exact integral_Ioi_exp_neg_mul_rpow_neg_mul_sin_of_lt_one hα_lt hε z
  · have hibp := ibp_rpow_neg_mul_sin_step hα_gt hα2 hε z
    rw [integral_Ioi_exp_neg_mul_rpow_neg_mul_cos_of_lt_one (by linarith : α - 1 < 1) hε z,
      integral_Ioi_exp_neg_mul_rpow_neg_mul_sin_of_lt_one (by linarith : α - 1 < 1) hε z] at hibp
    let θ : ℝ := Real.arctan (z / ε)
    let R : ℝ := Real.sqrt (ε ^ 2 + z ^ 2)
    have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (1 + (z / ε) ^ 2) = R / ε := by
      have h1 : 1 + (z / ε) ^ 2 = (ε ^ 2 + z ^ 2) / ε ^ 2 := by field_simp [hε.ne']
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hε.le]
    have hcos_θ : ε = R * Real.cos θ := by
      dsimp only [θ]; rw [Real.cos_arctan, hsq]; field_simp [hRpos.ne', hε.ne']
    have hsin_θ : z = R * Real.sin θ := by
      dsimp only [θ]; rw [Real.sin_arctan, hsq]; field_simp [hRpos.ne', hε.ne']
    have htrig :
        -z * Real.cos ((1 - (α - 1)) * θ) + ε * Real.sin ((1 - (α - 1)) * θ) =
          R * Real.sin ((1 - α) * θ) := by
      rw [hcos_θ, hsin_θ]
      have hsub := Real.sin_sub ((1 - (α - 1)) * θ) θ
      rw [show (1 - (α - 1)) * θ - θ = (1 - α) * θ by ring] at hsub
      linear_combination -R * hsub
    have hpow : (ε ^ 2 + z ^ 2) ^ ((α - 1 - 1) / 2) * R =
        (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) := by
      rw [show R = (ε ^ 2 + z ^ 2) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
        ← Real.rpow_add (by positivity)]
      congr 1; ring
    have hgamma : Real.Gamma (1 - (α - 1)) = (1 - α) * Real.Gamma (1 - α) := by
      rw [show 1 - (α - 1) = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_ne_zero.mpr hα1.symm)]
    have hrhs :
        -z * (Real.Gamma (1 - (α - 1)) * (ε ^ 2 + z ^ 2) ^ ((α - 1 - 1) / 2) *
            Real.cos ((1 - (α - 1)) * θ)) +
          ε * (Real.Gamma (1 - (α - 1)) * (ε ^ 2 + z ^ 2) ^ ((α - 1 - 1) / 2) *
            Real.sin ((1 - (α - 1)) * θ)) =
        (1 - α) * (Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
          Real.sin ((1 - α) * θ)) := by
      calc _ = Real.Gamma (1 - (α - 1)) * (ε ^ 2 + z ^ 2) ^ ((α - 1 - 1) / 2) *
              (-z * Real.cos ((1 - (α - 1)) * θ) + ε * Real.sin ((1 - (α - 1)) * θ)) := by ring
        _ = ((1 - α) * Real.Gamma (1 - α)) *
              ((ε ^ 2 + z ^ 2) ^ ((α - 1 - 1) / 2) * R) * Real.sin ((1 - α) * θ) := by
              rw [htrig, hgamma]; ring
        _ = (1 - α) * (Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
              Real.sin ((1 - α) * θ)) := by rw [hpow]; ring
    rw [hrhs] at hibp
    exact mul_left_cancel₀ (sub_ne_zero.mpr hα1.symm) hibp

/-- Closed-form finite-`ε` identity for `abelFourierPowerOdd α ε z` (`α < 2`, `α ≠ 1`, `ε > 0`). -/
theorem abelFourierPowerOdd_eq {α ε : ℝ} (hα1 : α ≠ 1) (hα2 : α < 2) (hε : 0 < ε) (z : ℝ) :
    abelFourierPowerOdd α ε z =
      (-Complex.I / Real.pi) *
        ((Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
          Real.sin ((1 - α) * Real.arctan (z / ε)) : ℝ) : ℂ) := by
  rw [abelFourierPowerOdd, integral_Ioi_exp_neg_mul_rpow_neg_mul_sin hα1 hα2 hε z]

/-- Closed-form finite-`ε` identity for `abelFourierPowerEven α ε z` (`α < 1`, `ε > 0`). -/
theorem abelFourierPowerEven_eq {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) (z : ℝ) :
    abelFourierPowerEven α ε z =
      (1 / Real.pi) * Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
        Real.cos ((1 - α) * Real.arctan (z / ε)) := by
  rw [abelFourierPowerEven, integral_Ioi_exp_neg_mul_rpow_neg_mul_cos_of_lt_one hα hε z]
  ring

/-! ### Abel Limits (`ε → 0⁺`) via Euler's Reflection Formula -/

private lemma tendsto_arctan_div_nhdsGT {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ Real.arctan (z / ε)) (𝓝[>] (0 : ℝ))
      (𝓝 ((SignType.sign z : ℝ) * (Real.pi / 2))) := by
  have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · rw [coe_sign_neg hz_neg, neg_one_mul]
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      ((hinv.const_mul_atTop_of_neg hz_neg).congr fun ε ↦ (div_eq_mul_inv z ε).symm)
  · rw [coe_sign_pos hz_pos, one_mul]
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((hinv.const_mul_atTop hz_pos).congr fun ε ↦ (div_eq_mul_inv z ε).symm)

private lemma tendsto_sq_add_sq_rpow_nhdsGT {z : ℝ} (hz : z ≠ 0) (p : ℝ) :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2 + z ^ 2) ^ (p / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (|z| ^ p)) := by
  have hbase : Tendsto (fun ε : ℝ ↦ ε ^ 2 + z ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (z ^ 2)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2 + z ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2 + z ^ 2)) :=
      (by fun_prop : Continuous fun ε : ℝ ↦ ε ^ 2 + z ^ 2).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hlim := (Real.continuousAt_rpow_const (x := z ^ 2) (q := p / 2)
    (Or.inl (sq_pos_of_ne_zero hz).ne')).tendsto.comp hbase
  have hval : (z ^ 2) ^ (p / 2) = |z| ^ p := by
    rw [← sq_abs z, ← Real.rpow_natCast |z| 2, ← Real.rpow_mul (abs_nonneg z)]
    congr 1; ring
  rwa [hval] at hlim

private lemma reflection_gamma_factor {α : ℝ} (_hα_gt : -1 < α) (_hα_lt : α < 2) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) :
    Real.Gamma (1 - α) =
      Real.pi / (2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) * Real.Gamma α) := by
  have href := Real.Gamma_mul_Gamma_one_sub α
  have hsin_dbl : Real.sin (Real.pi * α) =
      2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) := by
    simpa [show 2 * (Real.pi * α / 2) = Real.pi * α by ring] using
      Real.sin_two_mul (Real.pi * α / 2)
  have hγ : Real.Gamma α ≠ 0 := Real.Gamma_ne_zero fun m h ↦ by
    rcases m with _ | m
    · simp only [CharP.cast_eq_zero, neg_zero] at h; exact hα0 h
    · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
  have hγ1 : Real.Gamma (1 - α) ≠ 0 := Real.Gamma_ne_zero fun m h ↦ by
    rcases m with _ | m
    · simp only [CharP.cast_eq_zero, neg_zero] at h; exact hα1 (by linarith)
    · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
  have hsin_ne_all : Real.sin (Real.pi * α) ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at href; exact mul_ne_zero hγ hγ1 href
  rw [hsin_dbl] at hsin_ne_all href
  have hsin_ne : Real.sin (Real.pi * α / 2) ≠ 0 := fun h0 ↦ by
    apply hsin_ne_all; simp [h0]
  have hcos_ne : Real.cos (Real.pi * α / 2) ≠ 0 := fun h0 ↦ by
    apply hsin_ne_all; simp [h0]
  calc Real.Gamma (1 - α) =
      (Real.Gamma α * Real.Gamma (1 - α)) / Real.Gamma α := by field_simp [hγ]
    _ = Real.pi / (2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) * Real.Gamma α) := by
      rw [href]; field_simp [hγ, hsin_ne, hcos_ne]

private lemma reflection_factors_ne_zero {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 2)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Real.cos (Real.pi * α / 2) ≠ 0 ∧ Real.sin (Real.pi * α / 2) ≠ 0 ∧ Real.Gamma α ≠ 0 := by
  have href := reflection_gamma_factor hα_gt hα_lt hα0 hα1
  have hγ1 : Real.Gamma (1 - α) ≠ 0 := by
    refine Real.Gamma_ne_zero fun m h ↦ ?_
    rcases m with _ | m
    · simp only [CharP.cast_eq_zero, neg_zero] at h; exact hα1 (by linarith)
    · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
  refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;>
    simp only [h0, mul_zero, zero_mul, div_zero] at href <;> exact hγ1 href

/-- Distributional Fourier inversion limit for the odd homogeneous power kernel `|ξ|^(-α) sgn(ξ)`
on `α ∈ (-1, 2) \ {0, 1}`:
`lim_{ε → 0⁺} abelFourierPowerOdd α ε z = |z|^(α - 1) sgn(z) / (2 i sin(π α / 2) Γ(α))`. -/
theorem tendsto_abelFourierPowerOdd_nhdsGT {α z : ℝ} (hα_gt : -1 < α) (hα_lt : α < 2)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ abelFourierPowerOdd α ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (((|z| ^ (α - 1) * (SignType.sign z : ℝ) : ℝ) : ℂ) /
        (2 * Complex.I * ((Real.sin (Real.pi * α / 2) * Real.Gamma α : ℝ) : ℂ)))) := by
  have hcomp :
      Tendsto
        (fun ε : ℝ ↦ (-Complex.I / Real.pi) *
          ((Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
            Real.sin ((1 - α) * Real.arctan (z / ε)) : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((-Complex.I / Real.pi) *
          ((Real.Gamma (1 - α) * |z| ^ (α - 1) *
            Real.sin ((1 - α) * ((SignType.sign z : ℝ) * (Real.pi / 2))) : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.mul (tendsto_sq_add_sq_rpow_nhdsGT hz (α - 1))).mul
        (Real.continuous_sin.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (tendsto_arctan_div_nhdsGT hz)))))
  have hev : (fun ε : ℝ ↦ abelFourierPowerOdd α ε z) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (-Complex.I / Real.pi) *
        ((Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
          Real.sin ((1 - α) * Real.arctan (z / ε)) : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact abelFourierPowerOdd_eq hα1 hα_lt hε z
  have hsin_val :
      Real.sin ((1 - α) * ((SignType.sign z : ℝ) * (Real.pi / 2))) =
        (SignType.sign z : ℝ) * Real.cos (Real.pi * α / 2) := by
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
    · rw [coe_sign_neg hz_neg, neg_one_mul, mul_neg, Real.sin_neg,
        show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
        Real.sin_pi_div_two_sub]
      ring
    · rw [coe_sign_pos hz_pos, one_mul,
        show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
        Real.sin_pi_div_two_sub]
      ring
  obtain ⟨hcos_ne, hsin_ne, hγ⟩ := reflection_factors_ne_zero hα_gt hα_lt hα0 hα1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcos_c : ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
  have hsin_c : ((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  have hγ_c : ((Real.Gamma α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hlim_eq :
      (-Complex.I / Real.pi) *
        ((Real.Gamma (1 - α) * |z| ^ (α - 1) *
          Real.sin ((1 - α) * ((SignType.sign z : ℝ) * (Real.pi / 2))) : ℝ) : ℂ) =
      ((|z| ^ (α - 1) * (SignType.sign z : ℝ) : ℝ) : ℂ) /
        (2 * Complex.I * ((Real.sin (Real.pi * α / 2) * Real.Gamma α : ℝ) : ℂ)) := by
    rw [hsin_val, reflection_gamma_factor hα_gt hα_lt hα0 hα1]
    push_cast at hcos_c hsin_c hγ_c ⊢
    field_simp [hpi, hcos_c, hsin_c, hγ_c]
    rw [Complex.I_sq]
    ring
  rw [← hlim_eq]
  exact Tendsto.congr' hev.symm hcomp

/-- Distributional Fourier inversion limit for the even homogeneous power kernel `|ξ|^(-α)` on
`α ∈ (-1, 1) \ {0}`:
`lim_{ε → 0⁺} abelFourierPowerEven α ε z = |z|^(α - 1) / (2 cos(π α / 2) Γ(α))`. -/
theorem tendsto_abelFourierPowerEven_nhdsGT {α z : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1)
    (hα0 : α ≠ 0) (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ abelFourierPowerEven α ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (|z| ^ (α - 1) / (2 * Real.cos (Real.pi * α / 2) * Real.Gamma α))) := by
  have hcomp :
      Tendsto
        (fun ε : ℝ ↦ (1 / Real.pi) * Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
          Real.cos ((1 - α) * Real.arctan (z / ε)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / Real.pi) * Real.Gamma (1 - α) * |z| ^ (α - 1) *
          Real.cos ((1 - α) * ((SignType.sign z : ℝ) * (Real.pi / 2))))) :=
    (tendsto_const_nhds.mul (tendsto_sq_add_sq_rpow_nhdsGT hz (α - 1))).mul
      (Real.continuous_cos.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_arctan_div_nhdsGT hz)))
  have hev : (fun ε : ℝ ↦ abelFourierPowerEven α ε z) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (1 / Real.pi) * Real.Gamma (1 - α) * (ε ^ 2 + z ^ 2) ^ ((α - 1) / 2) *
        Real.cos ((1 - α) * Real.arctan (z / ε))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact abelFourierPowerEven_eq hα_lt hε z
  have hcos_val :
      Real.cos ((1 - α) * ((SignType.sign z : ℝ) * (Real.pi / 2))) =
        Real.sin (Real.pi * α / 2) := by
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
    · rw [coe_sign_neg hz_neg, neg_one_mul, mul_neg, Real.cos_neg,
        show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
        Real.cos_pi_div_two_sub]
    · rw [coe_sign_pos hz_pos, one_mul,
        show (1 - α) * (Real.pi / 2) = Real.pi / 2 - Real.pi * α / 2 by ring,
        Real.cos_pi_div_two_sub]
  obtain ⟨hcos_ne, hsin_ne, hγ⟩ := reflection_factors_ne_zero hα_gt (by linarith) hα0 hα_lt.ne
  have hlim_eq :
      (1 / Real.pi) * Real.Gamma (1 - α) * |z| ^ (α - 1) *
        Real.cos ((1 - α) * ((SignType.sign z : ℝ) * (Real.pi / 2))) =
      |z| ^ (α - 1) / (2 * Real.cos (Real.pi * α / 2) * Real.Gamma α) := by
    rw [hcos_val, reflection_gamma_factor hα_gt (by linarith) hα0 hα_lt.ne]
    field_simp [Real.pi_ne_zero, hcos_ne, hsin_ne, hγ]
  rw [← hlim_eq]
  exact Tendsto.congr' hev.symm hcomp

/-- Hadamard-subtracted distributional Fourier inversion limit for the even homogeneous power
kernel `|ξ|^(-α)` on `α ∈ (1, 3) \ {2}`:
`lim_{ε → 0⁺} hadamardFourierPowerEven α ε z = |z|^(α - 1) / (2 cos(π α / 2) Γ(α))`. -/
theorem tendsto_hadamardFourierPowerEven_nhdsGT {α z : ℝ} (hα_gt : 1 < α) (hα_lt : α < 3)
    (_hα2 : α ≠ 2) (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ hadamardFourierPowerEven α ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (|z| ^ (α - 1) / (2 * Real.cos (Real.pi * α / 2) * Real.Gamma α))) := by
  let q : ℝ := α - 1
  have hq : 0 < q := sub_pos.mpr hα_gt
  have hq2 : q < 2 := by dsimp only [q]; linarith
  let bound : ℝ → ℝ := fun u ↦ u ^ (-(q + 1)) * (1 - Real.cos (z * u))
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    TauCeti.integrableOn_rpow_neg_mul_one_sub_cos hq hq2
  have haesm : ∀ ε : ℝ, AEStronglyMeasurable
      (fun u : ℝ ↦ Real.exp (-ε * u) * u ^ (-α) * (Real.cos (z * u) - 1))
      (volume.restrict (Ioi (0 : ℝ))) := fun ε ↦
    ContinuousOn.aestronglyMeasurable
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (continuousOn_id.rpow_const fun u (hu : 0 < u) ↦ Or.inl hu.ne')).mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
          continuous_const).continuousOn) measurableSet_Ioi
  have hdom :
      Tendsto
        (fun ε : ℝ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α) * (Real.cos (z * u) - 1))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u in Ioi (0 : ℝ), u ^ (-α) * (Real.cos (z * u) - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall haesm) ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hcos_nonneg : 0 ≤ 1 - Real.cos (z * u) := sub_nonneg.mpr (Real.cos_le_one _)
      have hexp : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Real.rpow_nonneg hu.le _),
        show |Real.cos (z * u) - 1| = 1 - Real.cos (z * u) by
          rw [← abs_neg, neg_sub, abs_of_nonneg hcos_nonneg]]
      dsimp only [bound]
      rw [show -(q + 1) = -α by dsimp only [q]; ring, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hu.le _) hcos_nonneg) hexp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hexp0 : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * u)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * u)) (𝓝 (0 : ℝ)) (𝓝 (Real.exp (-0 * u))) :=
          (by fun_prop : Continuous fun ε : ℝ ↦ Real.exp (-ε * u)).tendsto 0
        simpa using h0.mono_left nhdsWithin_le_nhds
      simpa using (hexp0.mul_const (u ^ (-α))).mul_const (Real.cos (z * u) - 1)
  have hval :
      (1 / Real.pi) * ∫ u in Ioi (0 : ℝ), u ^ (-α) * (Real.cos (z * u) - 1) =
        |z| ^ (α - 1) / (2 * Real.cos (Real.pi * α / 2) * Real.Gamma α) := by
    have hcongr :
        (∫ u in Ioi (0 : ℝ), u ^ (-α) * (Real.cos (z * u) - 1)) =
        -(∫ u in Ioi (0 : ℝ), u ^ (-(q + 1)) * (1 - Real.cos (z * u))) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [q]; rw [show -(α - 1 + 1) = -α by ring]; ring
    rw [hcongr, TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hq hq2 z]
    dsimp only [q]
    rw [show α - 1 + 1 = α by ring,
      show Real.pi * (α - 1) / 2 = Real.pi * α / 2 - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two]
    have hγ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hcos_ne : Real.cos (Real.pi * α / 2) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h0
      have hpi := Real.pi_pos
      have hk_le : k ≤ 0 := by
        by_contra hgt; push Not at hgt
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
      have hk_gt : (0 : ℤ) < k := by
        by_contra hle; push Not at hle
        have : (k : ℝ) ≤ 0 := by exact_mod_cast hle
        nlinarith
      omega
    field_simp [Real.pi_ne_zero, hγ, hcos_ne]
  rw [← hval]
  simpa [hadamardFourierPowerEven] using hdom.const_mul (1 / Real.pi)

/-! ### Quantitative Remainder Decay & Two-Term Asymptotic Expansion -/

private lemma norm_integral_Ioi_mul_trig_le_of_rpow_deriv_bound
    {R R' R'' : ℝ → ℂ} {trig trig1 trig2 : ℝ → ℝ} {p C₀ C₁ C₂ z : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hC0 : 0 ≤ C₀) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hR_int : IntegrableOn R (Ioi (0 : ℝ)))
    (hR_tendsto : Tendsto R atTop (𝓝 0))
    (hR_deriv : ∀ u > 0, HasDerivAt R (R' u) u)
    (hR'_deriv : ∀ u > 0, HasDerivAt R' (R'' u) u)
    (hR''_cont : ContinuousOn R'' (Ioi (0 : ℝ)))
    (hR_bound : ∀ u > 0, ‖R u‖ ≤ C₀ * u ^ p)
    (hR'_bound : ∀ u > 0, ‖R' u‖ ≤ C₁ * u ^ (p - 1))
    (hR''_bound : ∀ u > 0, ‖R'' u‖ ≤ C₂ * u ^ (p - 2))
    (htrig_cont : Continuous trig) (htrig1_cont : Continuous trig1)
    (htrig_le : ∀ u : ℝ, |trig u| ≤ 1)
    (htrig1_le : ∀ u : ℝ, |trig1 u| ≤ 1)
    (htrig2_le : ∀ u : ℝ, |trig2 u| ≤ 1)
    (htrig1_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ ((trig1 t : ℝ) : ℂ) / (z : ℂ))
      ((trig u : ℝ) : ℂ) u)
    (htrig2_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ ((trig2 t : ℝ) : ℂ) / (z : ℂ))
      ((trig1 u : ℝ) : ℂ) u)
    (hz : 1 ≤ |z|) :
    ‖∫ u in Ioi (0 : ℝ), R u * ((trig u : ℝ) : ℂ)‖ ≤
      (C₀ / (p + 1) + C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1)) := by
  have hzne : z ≠ 0 := abs_pos.mp (by linarith)
  have hzpos : 0 < |z| := by linarith
  let a : ℝ := |z|⁻¹
  have ha : 0 < a := inv_pos.mpr hzpos
  have hint_full : IntegrableOn (fun u : ℝ ↦ R u * ((trig u : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
    refine Integrable.mono (μ := volume.restrict (Ioi (0 : ℝ))) hR_int
      (hR_int.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp htrig_cont).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (htrig_le u)
  rw [← Ioc_union_Ioi_eq_Ioi ha.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi ha.le))]
  have hsmall : ‖∫ u in Ioc (0 : ℝ) a, R u * ((trig u : ℝ) : ℂ)‖ ≤
      (C₀ / (p + 1)) * |z| ^ (-(p + 1)) := by
    have hpow_int : IntervalIntegrable (fun u : ℝ ↦ C₀ * u ^ p) volume 0 a :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (by linarith)).const_mul C₀
    have hle : ‖∫ u in (0 : ℝ)..a, R u * ((trig u : ℝ) : ℂ)‖ ≤
        ∫ u in (0 : ℝ)..a, C₀ * u ^ p := by
      refine intervalIntegral.norm_integral_le_of_norm_le ha.le ?_ hpow_int
      filter_upwards with u hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖R u‖ * |trig u| ≤ ‖R u‖ * 1 := mul_le_mul_of_nonneg_left (htrig_le u) (norm_nonneg _)
        _ = ‖R u‖ := mul_one _
        _ ≤ C₀ * u ^ p := hR_bound u hu.1
    rw [intervalIntegral.integral_of_le ha.le] at hle
    have hftc : ∀ u ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun t : ℝ ↦ (C₀ / (p + 1)) * t ^ (p + 1)) (C₀ * u ^ p) u := fun u _ ↦ by
      have h := Real.hasDerivAt_rpow_const (x := u) (p := p + 1)
        (Or.inr (by linarith : (1 : ℝ) ≤ p + 1))
      convert h.const_mul (C₀ / (p + 1)) using 1
      have hpne : p + 1 ≠ 0 := by linarith
      rw [show p + 1 - 1 = p by ring]; field_simp [hpne]
    have hval : ∫ u in (0 : ℝ)..a, C₀ * u ^ p = (C₀ / (p + 1)) * a ^ (p + 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hpow_int]
      simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    have hapow : a ^ (p + 1) = |z| ^ (-(p + 1)) := by
      dsimp only [a]; rw [Real.inv_rpow hzpos.le, Real.rpow_neg hzpos.le]
    calc ‖∫ u in Ioc (0 : ℝ) a, R u * ((trig u : ℝ) : ℂ)‖
        ≤ ∫ u in (0 : ℝ)..a, C₀ * u ^ p := hle
      _ = (C₀ / (p + 1)) * |z| ^ (-(p + 1)) := by rw [hval, hapow]
  have htail : ‖∫ u in Ioi a, R u * ((trig u : ℝ) : ℂ)‖ ≤
      (C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1)) := by
    let B : ℝ → ℂ := fun M ↦
      R M * (((trig1 M : ℝ) : ℂ) / (z : ℂ)) - R a * (((trig1 a : ℝ) : ℂ) / (z : ℂ)) -
        (R' M * (((trig2 M : ℝ) : ℂ) / ((z : ℂ) ^ 2)) -
          R' a * (((trig2 a : ℝ) : ℂ) / ((z : ℂ) ^ 2))) +
        (1 / ((z : ℂ) ^ 2)) * ∫ u in a..M, R'' u * ((trig2 u : ℝ) : ℂ)
    have hibp_M : ∀ M : ℝ, a ≤ M → ∫ u in a..M, R u * ((trig u : ℝ) : ℂ) = B M := by
      intro M hM
      have hpos : ∀ u ∈ uIcc a M, 0 < u := fun u hu ↦ by rw [uIcc_of_le hM] at hu; linarith [hu.1]
      have hR_cont : ContinuousOn R (Ioi (0 : ℝ)) :=
        fun u hu ↦ (hR_deriv u hu).continuousAt.continuousWithinAt
      have hR'_cont : ContinuousOn R' (Ioi (0 : ℝ)) :=
        fun u hu ↦ (hR'_deriv u hu).continuousAt.continuousWithinAt
      have hsub : uIcc a M ⊆ Ioi (0 : ℝ) := fun u hu ↦ hpos u hu
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun u hu ↦ hR_deriv u (hpos u hu)) (fun u _ ↦ htrig1_deriv u)
        ((hR'_cont.mono hsub).intervalIntegrable)
        ((Complex.continuous_ofReal.comp htrig_cont).continuousOn.intervalIntegrable)
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun u hu ↦ hR'_deriv u (hpos u hu)) (fun u _ ↦ htrig2_deriv u)
        ((hR''_cont.mono hsub).intervalIntegrable)
        ((Complex.continuous_ofReal.comp htrig1_cont).continuousOn.intervalIntegrable)
      have hcongr2 :
          (∫ u in a..M, R' u * (((trig1 u : ℝ) : ℂ) / (z : ℂ))) =
          (1 / (z : ℂ)) * ∫ u in a..M, R' u * ((trig1 u : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      have hcongr3 :
          (∫ u in a..M, R'' u * (((trig2 u : ℝ) : ℂ) / (z : ℂ))) =
          (1 / (z : ℂ)) * ∫ u in a..M, R'' u * ((trig2 u : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hcongr2, h2, hcongr3] at h1
      dsimp only [B]; rw [h1]
      have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzne
      field_simp [hzc]; ring
    have hnorm_B : ∀ M : ℝ, a ≤ M →
        ‖B M‖ ≤ ‖R M‖ / |z| + ‖R' M‖ / |z| ^ 2 +
          (C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1)) := by
      intro M hM
      have h1 : ‖R M * (((trig1 M : ℝ) : ℂ) / (z : ℂ))‖ ≤ ‖R M‖ / |z| := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
          Real.norm_eq_abs]
        calc ‖R M‖ * (|trig1 M| / |z|) ≤ ‖R M‖ * (1 / |z|) := by gcongr; exact htrig1_le M
          _ = ‖R M‖ / |z| := by ring
      have h2 : ‖R a * (((trig1 a : ℝ) : ℂ) / (z : ℂ))‖ ≤ C₀ * |z| ^ (-(p + 1)) := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
          Real.norm_eq_abs]
        have hRa : ‖R a‖ * (|trig1 a| / |z|) ≤ (C₀ * a ^ p) * (1 / |z|) := by
          gcongr
          · exact hR_bound a ha
          · exact htrig1_le a
        have hap : (C₀ * a ^ p) * (1 / |z|) = C₀ * |z| ^ (-(p + 1)) := by
          have ha_pow : a ^ p = |z| ^ (-p) := by
            dsimp only [a]; rw [Real.inv_rpow hzpos.le, Real.rpow_neg hzpos.le]
          rw [ha_pow, one_div, ← Real.rpow_neg_one |z|, mul_assoc, ← Real.rpow_add hzpos]
          congr 2; ring
        linarith
      have h3 : ‖R' M * (((trig2 M : ℝ) : ℂ) / ((z : ℂ) ^ 2))‖ ≤ ‖R' M‖ / |z| ^ 2 := by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs]
        calc ‖R' M‖ * (|trig2 M| / |z| ^ 2) ≤ ‖R' M‖ * (1 / |z| ^ 2) := by
              gcongr; exact htrig2_le M
          _ = ‖R' M‖ / |z| ^ 2 := by ring
      have h4 : ‖R' a * (((trig2 a : ℝ) : ℂ) / ((z : ℂ) ^ 2))‖ ≤ C₁ * |z| ^ (-(p + 1)) := by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs]
        have hR'a : ‖R' a‖ * (|trig2 a| / |z| ^ 2) ≤ (C₁ * a ^ (p - 1)) * (1 / |z| ^ 2) := by
          gcongr
          · exact hR'_bound a ha
          · exact htrig2_le a
        have hap : (C₁ * a ^ (p - 1)) * (1 / |z| ^ 2) = C₁ * |z| ^ (-(p + 1)) := by
          have ha_pow : a ^ (p - 1) = |z| ^ (-(p - 1)) := by
            dsimp only [a]; rw [Real.inv_rpow hzpos.le, Real.rpow_neg hzpos.le]
          rw [ha_pow, show (1 : ℝ) / |z| ^ 2 = |z| ^ (-(2 : ℝ)) by
              rw [Real.rpow_neg hzpos.le, Real.rpow_two, one_div],
            mul_assoc, ← Real.rpow_add hzpos]
          congr 2; ring
        linarith
      have h5 : ‖(1 / ((z : ℂ) ^ 2)) * ∫ u in a..M, R'' u * ((trig2 u : ℝ) : ℂ)‖ ≤
          (C₂ / (1 - p)) * |z| ^ (-(p + 1)) := by
        rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hpos : ∀ u ∈ uIcc a M, 0 < u := fun u hu ↦ by rw [uIcc_of_le hM] at hu; linarith [hu.1]
        have hpow_cont : ContinuousOn (fun u : ℝ ↦ C₂ * u ^ (p - 2)) (uIcc a M) :=
          continuousOn_const.mul
            (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt (hpos u hu)))
        have hint_le : ‖∫ u in a..M, R'' u * ((trig2 u : ℝ) : ℂ)‖ ≤
            ∫ u in a..M, C₂ * u ^ (p - 2) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hM ?_ hpow_cont.intervalIntegrable
          filter_upwards with u hu
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc ‖R'' u‖ * |trig2 u| ≤ ‖R'' u‖ * 1 :=
                mul_le_mul_of_nonneg_left (htrig2_le u) (norm_nonneg _)
            _ = ‖R'' u‖ := mul_one _
            _ ≤ C₂ * u ^ (p - 2) := hR''_bound u (ha.trans hu.1)
        have hftc : ∀ u ∈ uIcc a M,
            HasDerivAt (fun t : ℝ ↦ -(C₂ / (1 - p)) * t ^ (p - 1)) (C₂ * u ^ (p - 2)) u :=
          fun u hu ↦ by
            have h := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (ne_of_gt (hpos u hu)))
            convert h.const_mul (-(C₂ / (1 - p))) using 1
            have hpne : 1 - p ≠ 0 := by linarith
            rw [show p - 1 - 1 = p - 2 by ring]; field_simp [hpne]; ring
        have hval : ∫ u in a..M, C₂ * u ^ (p - 2) =
            (C₂ / (1 - p)) * (a ^ (p - 1) - M ^ (p - 1)) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hpow_cont.intervalIntegrable]
          ring
        have hMnonneg : 0 ≤ M ^ (p - 1) := Real.rpow_nonneg (ha.le.trans hM) _
        have hbound5 : ‖∫ u in a..M, R'' u * ((trig2 u : ℝ) : ℂ)‖ ≤
            (C₂ / (1 - p)) * a ^ (p - 1) := by
          have : 0 ≤ C₂ / (1 - p) := div_nonneg hC2 (by linarith)
          nlinarith
        calc (1 / |z| ^ 2) * ‖∫ u in a..M, R'' u * ((trig2 u : ℝ) : ℂ)‖
            ≤ (1 / |z| ^ 2) * ((C₂ / (1 - p)) * a ^ (p - 1)) :=
              mul_le_mul_of_nonneg_left hbound5 (by positivity)
          _ = (C₂ / (1 - p)) * |z| ^ (-(p + 1)) := by
              have ha_pow : a ^ (p - 1) = |z| ^ (-(p - 1)) := by
                dsimp only [a]; rw [Real.inv_rpow hzpos.le, Real.rpow_neg hzpos.le]
              rw [ha_pow, show (1 : ℝ) / |z| ^ 2 = |z| ^ (-(2 : ℝ)) by
                  rw [Real.rpow_neg hzpos.le, Real.rpow_two, one_div],
                show |z| ^ (-(2 : ℝ)) * ((C₂ / (1 - p)) * |z| ^ (-(p - 1))) =
                  (C₂ / (1 - p)) * (|z| ^ (-(2 : ℝ)) * |z| ^ (-(p - 1))) by ring,
                ← Real.rpow_add hzpos]
              congr 2; ring
      dsimp only [B]
      have htri1 :
          ‖R M * (((trig1 M : ℝ) : ℂ) / (z : ℂ)) - R a * (((trig1 a : ℝ) : ℂ) / (z : ℂ)) -
            (R' M * (((trig2 M : ℝ) : ℂ) / ((z : ℂ) ^ 2)) -
              R' a * (((trig2 a : ℝ) : ℂ) / ((z : ℂ) ^ 2)))‖ ≤
          ‖R M * (((trig1 M : ℝ) : ℂ) / (z : ℂ))‖ + ‖R a * (((trig1 a : ℝ) : ℂ) / (z : ℂ))‖ +
            (‖R' M * (((trig2 M : ℝ) : ℂ) / ((z : ℂ) ^ 2))‖ +
              ‖R' a * (((trig2 a : ℝ) : ℂ) / ((z : ℂ) ^ 2))‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
      have htri2 := (norm_add_le
        (R M * (((trig1 M : ℝ) : ℂ) / (z : ℂ)) - R a * (((trig1 a : ℝ) : ℂ) / (z : ℂ)) -
          (R' M * (((trig2 M : ℝ) : ℂ) / ((z : ℂ) ^ 2)) -
            R' a * (((trig2 a : ℝ) : ℂ) / ((z : ℂ) ^ 2))))
        ((1 / ((z : ℂ) ^ 2)) * ∫ u in a..M, R'' u * ((trig2 u : ℝ) : ℂ))).trans
        (add_le_add htri1 h5)
      linarith
    have hR'_tendsto : Tendsto R' atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hpow0 : Tendsto (fun M : ℝ ↦ C₁ * M ^ (p - 1)) atTop (𝓝 0) := by
        simpa [show -(1 - p) = p - 1 by ring] using
          (tendsto_rpow_neg_atTop (sub_pos.mpr hp1)).const_mul C₁
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      exact hR'_bound M hM
    have hlim_rhs :
        Tendsto (fun M : ℝ ↦ ‖R M‖ / |z| + ‖R' M‖ / |z| ^ 2 +
            (C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1))) atTop
          (𝓝 ((C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1)))) := by
      have h1 : Tendsto (fun M : ℝ ↦ ‖R M‖ / |z|) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hR_tendsto).div_const |z|
      have h2 : Tendsto (fun M : ℝ ↦ ‖R' M‖ / |z| ^ 2) atTop (𝓝 0) := by
        have h2' := (tendsto_zero_iff_norm_tendsto_zero.mp hR'_tendsto).div_const (|z| ^ 2)
        rwa [zero_div] at h2'
      have hsum := (h1.add h2).add
        (tendsto_const_nhds (x := (C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1))))
      simpa using hsum
    have hlim_lhs :
        Tendsto (fun M : ℝ ↦ ‖∫ u in a..M, R u * ((trig u : ℝ) : ℂ)‖) atTop
          (𝓝 ‖∫ u in Ioi a, R u * ((trig u : ℝ) : ℂ)‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (intervalIntegral_tendsto_integral_Ioi a (hint_full.mono_set (Ioi_subset_Ioi ha.le))
          tendsto_id)
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [eventually_ge_atTop a] with M hM
    rw [hibp_M M hM]; exact hnorm_B M hM
  calc ‖(∫ u in Ioc (0 : ℝ) a, R u * ((trig u : ℝ) : ℂ)) +
          ∫ u in Ioi a, R u * ((trig u : ℝ) : ℂ)‖
      ≤ ‖∫ u in Ioc (0 : ℝ) a, R u * ((trig u : ℝ) : ℂ)‖ +
          ‖∫ u in Ioi a, R u * ((trig u : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (C₀ / (p + 1)) * |z| ^ (-(p + 1)) +
          (C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1)) := add_le_add hsmall htail
    _ = (C₀ / (p + 1) + C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1)) := by ring

private lemma hasDerivAt_sin_mul_div (z u : ℝ) (hzc : (z : ℂ) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((Real.sin (z * t) : ℝ) : ℂ) / (z : ℂ))
      ((Real.cos (z * u) : ℝ) : ℂ) u := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.sin (z * t)) (z * Real.cos (z * u)) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul z).sin
  convert h.ofReal_comp.div_const (z : ℂ) using 1; push_cast; field_simp [hzc]

private lemma hasDerivAt_neg_cos_mul_div (z u : ℝ) (hzc : (z : ℂ) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((-Real.cos (z * t) : ℝ) : ℂ) / (z : ℂ))
      ((Real.sin (z * u) : ℝ) : ℂ) u := by
  have h : HasDerivAt (fun t : ℝ ↦ -Real.cos (z * t)) (z * Real.sin (z * u)) u := by
    simpa [mul_comm] using (((hasDerivAt_id u).const_mul z).cos).fun_neg
  convert h.ofReal_comp.div_const (z : ℂ) using 1; push_cast; field_simp [hzc]

/-- Quantitative `O(|z|^(-(p + 1)))` integration-by-parts decay bound for half-line sine
transforms of `C²` remainders `R : ℝ → ℂ` with `‖R^(k)(u)‖ ≤ C_k u^(p - k)` (`0 < p < 1`). -/
theorem norm_integral_Ioi_mul_sin_le_of_rpow_deriv_bound
    {R R' R'' : ℝ → ℂ} {p C₀ C₁ C₂ z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC0 : 0 ≤ C₀) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hR_int : IntegrableOn R (Ioi (0 : ℝ)))
    (hR_tendsto : Tendsto R atTop (𝓝 0))
    (hR_deriv : ∀ u > 0, HasDerivAt R (R' u) u)
    (hR'_deriv : ∀ u > 0, HasDerivAt R' (R'' u) u)
    (hR''_cont : ContinuousOn R'' (Ioi (0 : ℝ)))
    (hR_bound : ∀ u > 0, ‖R u‖ ≤ C₀ * u ^ p)
    (hR'_bound : ∀ u > 0, ‖R' u‖ ≤ C₁ * u ^ (p - 1))
    (hR''_bound : ∀ u > 0, ‖R'' u‖ ≤ C₂ * u ^ (p - 2))
    (hz : 1 ≤ |z|) :
    ‖∫ u in Ioi (0 : ℝ), R u * ((Real.sin (z * u) : ℝ) : ℂ)‖ ≤
      (C₀ / (p + 1) + C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1)) := by
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (by linarith))
  refine norm_integral_Ioi_mul_trig_le_of_rpow_deriv_bound
    (trig := fun u ↦ Real.sin (z * u)) (trig1 := fun u ↦ -Real.cos (z * u))
    (trig2 := fun u ↦ -Real.sin (z * u))
    hp0 hp1 hC0 hC1 hC2 hR_int hR_tendsto hR_deriv hR'_deriv hR''_cont
    hR_bound hR'_bound hR''_bound (by fun_prop) (by fun_prop)
    (fun u ↦ Real.abs_sin_le_one _)
    (fun u ↦ by simpa using Real.abs_cos_le_one _)
    (fun u ↦ by simpa using Real.abs_sin_le_one _)
    (fun u ↦ hasDerivAt_neg_cos_mul_div z u hzc)
    (fun u ↦ by
      simpa [Complex.ofReal_neg, neg_div] using (hasDerivAt_sin_mul_div z u hzc).fun_neg) hz

/-- Quantitative `O(|z|^(-(p + 1)))` integration-by-parts decay bound for half-line cosine
transforms of `C²` remainders `R : ℝ → ℂ` with `‖R^(k)(u)‖ ≤ C_k u^(p - k)` (`0 < p < 1`). -/
theorem norm_integral_Ioi_mul_cos_le_of_rpow_deriv_bound
    {R R' R'' : ℝ → ℂ} {p C₀ C₁ C₂ z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC0 : 0 ≤ C₀) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hR_int : IntegrableOn R (Ioi (0 : ℝ)))
    (hR_tendsto : Tendsto R atTop (𝓝 0))
    (hR_deriv : ∀ u > 0, HasDerivAt R (R' u) u)
    (hR'_deriv : ∀ u > 0, HasDerivAt R' (R'' u) u)
    (hR''_cont : ContinuousOn R'' (Ioi (0 : ℝ)))
    (hR_bound : ∀ u > 0, ‖R u‖ ≤ C₀ * u ^ p)
    (hR'_bound : ∀ u > 0, ‖R' u‖ ≤ C₁ * u ^ (p - 1))
    (hR''_bound : ∀ u > 0, ‖R'' u‖ ≤ C₂ * u ^ (p - 2))
    (hz : 1 ≤ |z|) :
    ‖∫ u in Ioi (0 : ℝ), R u * ((Real.cos (z * u) : ℝ) : ℂ)‖ ≤
      (C₀ / (p + 1) + C₀ + C₁ + C₂ / (1 - p)) * |z| ^ (-(p + 1)) := by
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (by linarith))
  refine norm_integral_Ioi_mul_trig_le_of_rpow_deriv_bound
    (trig := fun u ↦ Real.cos (z * u)) (trig1 := fun u ↦ Real.sin (z * u))
    (trig2 := fun u ↦ -Real.cos (z * u))
    hp0 hp1 hC0 hC1 hC2 hR_int hR_tendsto hR_deriv hR'_deriv hR''_cont
    hR_bound hR'_bound hR''_bound (by fun_prop) (by fun_prop)
    (fun u ↦ Real.abs_cos_le_one _)
    (fun u ↦ Real.abs_sin_le_one _)
    (fun u ↦ by simpa using Real.abs_cos_le_one _)
    (fun u ↦ hasDerivAt_sin_mul_div z u hzc)
    (fun u ↦ hasDerivAt_neg_cos_mul_div z u hzc) hz

/-- Two-term Abel-regularized inverse Fourier limit for a half-line profile
`F(u) = c₁ u^(-α₁) + c₂ u^(-α₂) + R(u)` (`α₁, α₂ ∈ (-1, 2) \ {0, 1}`, `R ∈ L¹(0, ∞)`):
as `ε → 0⁺`, `(-i / π) ∫₀^∞ exp (-ε u) F(u) sin(z u) du` converges to the sum of the two
homogeneous power-distribution transforms plus `(-i / π) ∫₀^∞ R(u) sin(z u) du`. -/
theorem tendsto_abelFourierOdd_two_power_nhdsGT
    {F R : ℝ → ℂ} {c₁ c₂ : ℂ} {α₁ α₂ z : ℝ}
    (hα₁_gt : -1 < α₁) (hα₁_lt : α₁ < 2) (hα₁0 : α₁ ≠ 0) (hα₁1 : α₁ ≠ 1)
    (hα₂_gt : -1 < α₂) (hα₂_lt : α₂ < 2) (hα₂0 : α₂ ≠ 0) (hα₂1 : α₂ ≠ 1)
    (hz : z ≠ 0)
    (hF_eq : ∀ u > 0, F u = c₁ * ((u ^ (-α₁) : ℝ) : ℂ) + c₂ * ((u ^ (-α₂) : ℝ) : ℂ) + R u)
    (hR_int : IntegrableOn R (Ioi (0 : ℝ))) :
    Tendsto
      (fun ε : ℝ ↦ (-Complex.I / Real.pi) *
        ∫ u in Ioi (0 : ℝ), ((Real.exp (-ε * u) : ℝ) : ℂ) * F u * ((Real.sin (z * u) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (c₁ * (((|z| ^ (α₁ - 1) * (SignType.sign z : ℝ) : ℝ) : ℂ) /
            (2 * Complex.I * ((Real.sin (Real.pi * α₁ / 2) * Real.Gamma α₁ : ℝ) : ℂ))) +
          c₂ * (((|z| ^ (α₂ - 1) * (SignType.sign z : ℝ) : ℝ) : ℂ) /
            (2 * Complex.I * ((Real.sin (Real.pi * α₂ / 2) * Real.Gamma α₂ : ℝ) : ℂ))) +
          (-Complex.I / Real.pi) * ∫ u in Ioi (0 : ℝ), R u * ((Real.sin (z * u) : ℝ) : ℂ))) := by
  have hR_aesm : ∀ ε : ℝ, AEStronglyMeasurable
      (fun u : ℝ ↦ ((Real.exp (-ε * u) : ℝ) : ℂ) * R u * ((Real.sin (z * u) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := fun ε ↦
    (((Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-ε * u))).aestronglyMeasurable.mul
      hR_int.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun u : ℝ ↦ Real.sin (z * u))).aestronglyMeasurable)
  have hR_bd : ∀ {ε : ℝ}, 0 < ε → ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖((Real.exp (-ε * u) : ℝ) : ℂ) * R u * ((Real.sin (z * u) : ℝ) : ℂ)‖ ≤ ‖R u‖ := by
    intro ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_real, Real.norm_eq_abs]
    have hexp : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-ε * u) * ‖R u‖ * |Real.sin (z * u)|
        ≤ 1 * ‖R u‖ * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = ‖R u‖ := by ring
  have hintR : ∀ ε > 0, IntegrableOn
      (fun u : ℝ ↦ ((Real.exp (-ε * u) : ℝ) : ℂ) * R u * ((Real.sin (z * u) : ℝ) : ℂ))
      (Ioi (0 : ℝ)) := fun ε hε ↦
    Integrable.mono (μ := volume.restrict (Ioi (0 : ℝ))) hR_int (hR_aesm ε) (hR_bd hε)
  have hR_lim :
      Tendsto
        (fun ε : ℝ ↦ ∫ u in Ioi (0 : ℝ),
          ((Real.exp (-ε * u) : ℝ) : ℂ) * R u * ((Real.sin (z * u) : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u in Ioi (0 : ℝ), R u * ((Real.sin (z * u) : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ ‖R u‖)
      (Eventually.of_forall hR_aesm) ?_ hR_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact hR_bd hε
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hexp0 :
          Tendsto (fun ε : ℝ ↦ ((Real.exp (-ε * u) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : Tendsto (fun ε : ℝ ↦ ((Real.exp (-ε * u) : ℝ) : ℂ)) (𝓝 (0 : ℝ))
            (𝓝 ((Real.exp (-0 * u) : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.comp
            (by fun_prop : Continuous fun ε : ℝ ↦ Real.exp (-ε * u))).tendsto 0
        simpa using h0.mono_left nhdsWithin_le_nhds
      simpa using (hexp0.mul_const (R u)).mul_const ((Real.sin (z * u) : ℝ) : ℂ)
  have h1 := (tendsto_abelFourierPowerOdd_nhdsGT hα₁_gt hα₁_lt hα₁0 hα₁1 hz).const_mul c₁
  have h2 := (tendsto_abelFourierPowerOdd_nhdsGT hα₂_gt hα₂_lt hα₂0 hα₂1 hz).const_mul c₂
  have hsum := (h1.add h2).add (hR_lim.const_mul (-Complex.I / Real.pi))
  have hev :
      (fun ε : ℝ ↦ (-Complex.I / Real.pi) *
        ∫ u in Ioi (0 : ℝ), ((Real.exp (-ε * u) : ℝ) : ℂ) * F u * ((Real.sin (z * u) : ℝ) : ℂ))
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ c₁ * abelFourierPowerOdd α₁ ε z + c₂ * abelFourierPowerOdd α₂ ε z +
        (-Complex.I / Real.pi) * ∫ u in Ioi (0 : ℝ),
          ((Real.exp (-ε * u) : ℝ) : ℂ) * R u * ((Real.sin (z * u) : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let f₁ : ℝ → ℂ := fun u ↦ c₁ * ((Real.exp (-ε * u) * u ^ (-α₁) * Real.sin (z * u) : ℝ) : ℂ)
    let f₂ : ℝ → ℂ := fun u ↦ c₂ * ((Real.exp (-ε * u) * u ^ (-α₂) * Real.sin (z * u) : ℝ) : ℂ)
    let fR : ℝ → ℂ := fun u ↦ ((Real.exp (-ε * u) : ℝ) : ℂ) * R u * ((Real.sin (z * u) : ℝ) : ℂ)
    have hint1 := (integrableOn_exp_neg_mul_rpow_neg_mul_sin hα₁_lt hε z).ofReal.const_mul c₁
    have hint2 := (integrableOn_exp_neg_mul_rpow_neg_mul_sin hα₂_lt hε z).ofReal.const_mul c₂
    have hcongr :
        (∫ u in Ioi (0 : ℝ), ((Real.exp (-ε * u) : ℝ) : ℂ) * F u * ((Real.sin (z * u) : ℝ) : ℂ)) =
        ∫ u in Ioi (0 : ℝ), ((f₁ u + f₂ u) + fR u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        dsimp only [f₁, f₂, fR]; rw [hF_eq u hu]; push_cast; ring
    have hsplit :
        (∫ u in Ioi (0 : ℝ), ((f₁ u + f₂ u) + fR u)) =
        (c₁ * ((∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α₁) * Real.sin (z * u) : ℝ) : ℂ) +
          c₂ * ((∫ u in Ioi (0 : ℝ), Real.exp (-ε * u) * u ^ (-α₂) * Real.sin (z * u) : ℝ) : ℂ)) +
        ∫ u in Ioi (0 : ℝ), fR u := by
      rw [integral_add (f := fun u ↦ f₁ u + f₂ u) (g := fR) (hint1.add hint2) (hintR ε hε),
        integral_add (f := f₁) (g := f₂) hint1 hint2]
      dsimp only [f₁, f₂]
      rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    rw [hcongr, hsplit, abelFourierPowerOdd, abelFourierPowerOdd]; ring
  exact Tendsto.congr' hev.symm hsum

/-! ### Non-Vacuity Witnesses (`α = 1 / 2` and `α = 3 / 2`) -/

private lemma gamma_three_halves : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
  rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring

private lemma sqrt_two_mul_sqrt_pi : Real.sqrt 2 * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi) :=
  (Real.sqrt_mul (by norm_num) Real.pi).symm

/-- Square-root odd power witness (`α = 1 / 2`):
`lim_{ε → 0⁺} abelFourierPowerOdd (1 / 2) ε z = |z|^(-1/2) sgn(z) / (i √(2 π))`. -/
theorem tendsto_abelFourierPowerOdd_half_nhdsGT {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ abelFourierPowerOdd (1 / 2) ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (((|z| ^ (-(1 : ℝ) / 2) * (SignType.sign z : ℝ) : ℝ) : ℂ) /
        (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)))) := by
  have h := tendsto_abelFourierPowerOdd_nhdsGT (α := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hz
  have hden : (2 : ℂ) * Complex.I * ((Real.sin (Real.pi / 4) * Real.Gamma (1 / 2) : ℝ) : ℂ) =
      Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have hr : 2 * (Real.sin (Real.pi / 4) * Real.Gamma (1 / 2)) = Real.sqrt (2 * Real.pi) := by
      rw [Real.sin_pi_div_four, Real.Gamma_one_half_eq, ← sqrt_two_mul_sqrt_pi]; ring
    rw [← hr]; push_cast; ring
  rwa [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num,
    show Real.pi * ((1 : ℝ) / 2) / 2 = Real.pi / 4 by ring, hden] at h

/-- Square-root even power witness (`α = 1 / 2`):
`lim_{ε → 0⁺} abelFourierPowerEven (1 / 2) ε z = |z|^(-1/2) / √(2 π)`. -/
theorem tendsto_abelFourierPowerEven_half_nhdsGT {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ abelFourierPowerEven (1 / 2) ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (|z| ^ (-(1 : ℝ) / 2) / Real.sqrt (2 * Real.pi))) := by
  have h := tendsto_abelFourierPowerEven_nhdsGT (α := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) hz
  have hden : 2 * Real.cos (Real.pi / 4) * Real.Gamma (1 / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.cos_pi_div_four, Real.Gamma_one_half_eq, ← sqrt_two_mul_sqrt_pi]; ring
  rwa [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num,
    show Real.pi * ((1 : ℝ) / 2) / 2 = Real.pi / 4 by ring, hden] at h

/-- Super-critical odd power witness (`α = 3 / 2 ∈ (1, 2)`):
`lim_{ε → 0⁺} abelFourierPowerOdd (3 / 2) ε z = 2 |z|^(1/2) sgn(z) / (i √(2 π))`. -/
theorem tendsto_abelFourierPowerOdd_three_halves_nhdsGT {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ abelFourierPowerOdd (3 / 2) ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (((2 * |z| ^ ((1 : ℝ) / 2) * (SignType.sign z : ℝ) : ℝ) : ℂ) /
        (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)))) := by
  have h := tendsto_abelFourierPowerOdd_nhdsGT (α := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hz
  have hsin : Real.sin (Real.pi * ((3 : ℝ) / 2) / 2) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * ((3 : ℝ) / 2) / 2 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
  rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, hsin, gamma_three_halves] at h
  have hpi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hnum_eq :
      (((|z| ^ ((1 : ℝ) / 2) * (SignType.sign z : ℝ) : ℝ) : ℂ) /
        (2 * Complex.I * ((Real.sqrt 2 / 2 * (Real.sqrt Real.pi / 2) : ℝ) : ℂ))) =
      (((2 * |z| ^ ((1 : ℝ) / 2) * (SignType.sign z : ℝ) : ℝ) : ℂ) /
        (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ))) := by
    have hsqrt : Real.sqrt 2 / 2 * (Real.sqrt Real.pi / 2) = Real.sqrt (2 * Real.pi) / 4 := by
      rw [← sqrt_two_mul_sqrt_pi]; ring
    rw [hsqrt]; push_cast; field_simp [hpi]; ring
  rwa [hnum_eq] at h

/-- Hadamard-subtracted super-critical even power witness (`α = 3 / 2 ∈ (1, 3)`):
`lim_{ε → 0⁺} hadamardFourierPowerEven (3 / 2) ε z = -2 |z|^(1/2) / √(2 π)`. -/
theorem tendsto_hadamardFourierPowerEven_three_halves_nhdsGT {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦ hadamardFourierPowerEven (3 / 2) ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (-2 * |z| ^ ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi))) := by
  have h := tendsto_hadamardFourierPowerEven_nhdsGT (α := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num) hz
  have hcos : Real.cos (Real.pi * ((3 : ℝ) / 2) / 2) = -(Real.sqrt 2 / 2) := by
    rw [show Real.pi * ((3 : ℝ) / 2) / 2 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, hcos, gamma_three_halves] at h
  have heq :
      |z| ^ ((1 : ℝ) / 2) / (2 * -(Real.sqrt 2 / 2) * (Real.sqrt Real.pi / 2)) =
        -2 * |z| ^ ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi) := by
    calc |z| ^ ((1 : ℝ) / 2) / (2 * -(Real.sqrt 2 / 2) * (Real.sqrt Real.pi / 2))
        = -2 * |z| ^ ((1 : ℝ) / 2) / (Real.sqrt 2 * Real.sqrt Real.pi) := by ring
      _ = -2 * |z| ^ ((1 : ℝ) / 2) / Real.sqrt (2 * Real.pi) := by rw [sqrt_two_mul_sqrt_pi]
  rwa [heq] at h

end Fourier
