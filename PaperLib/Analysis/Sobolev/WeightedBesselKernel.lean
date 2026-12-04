/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Exact Bessel Potential Kernel

This module constructs and analyzes the exact Bessel potential kernel `G_δ` of order `δ > 0`
on a real inner product space `E`, normalized to match the `(2π)²` Fourier convention of the
Bessel operator `(1 - Δ)^{k/2}`:
$$G_\delta(x) = \Gamma(\delta / 2)^{-1} \int_0^\infty t^{\delta/2 - 1} e^{-t} K_t(x)\, dt,$$
where `K_t` is the heat kernel `TauCeti.heatKernel t`.

## Main declarations

* `WeightedBessel.exactBesselKernel`: the exact Bessel potential kernel `G_δ(x)`.
* `WeightedBessel.exactBesselKernel_neg`, `WeightedBessel.exactBesselKernel_nonneg`,
  `WeightedBessel.exactBesselKernel_zero_eq_zero`: symmetry, nonnegativity, and boundary value.
* `WeightedBessel.measurable_exactBesselKernel`: measurability of `G_δ`.
* `WeightedBessel.integrable_one_add_norm_sq_rpow_mul_exactBesselKernel`: integrability of
  `(1 + ‖x‖²)^{r/2} G_δ(x)` for every `δ > 0` and every `r ≥ 0`.
* `WeightedBessel.integrable_exactBesselKernel` and `WeightedBessel.integral_exactBesselKernel`:
  integrability and unit integral `∫ G_δ = 1` for `δ > 0`.
* `WeightedBessel.fourier_exactBesselKernel`: exact Fourier transform
  `𝓕 G_δ(ξ) = (1 + (2π)² ‖ξ‖²)^{-δ/2}` for `δ > 0`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Filter Function Set
open scoped ENNReal NNReal Real SchwartzMap

namespace WeightedBessel

section ExactBesselKernelBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact Bessel potential kernel `G_δ` of order `δ > 0` on `E`, matching the `(2π)²` Fourier
normalization:
`G_δ(x) = Γ(δ/2)⁻¹ ∫_{(0,∞)} t^{δ/2 - 1} e^{-t} K_t(x) dt`,
whose Fourier transform is `(1 + (2π)² ‖ξ‖²)^{-δ/2}`. -/
def exactBesselKernel (δ : ℝ) (x : E) : ℝ :=
  (Real.Gamma (δ / 2))⁻¹ *
    ∫ t in Ioi (0 : ℝ), t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x

/-- Definitional formula for `exactBesselKernel`. -/
theorem exactBesselKernel_def (δ : ℝ) (x : E) :
    exactBesselKernel δ x =
      (Real.Gamma (δ / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x := by
  rfl

/-- `exactBesselKernel` is an even function. -/
@[simp, grind =]
theorem exactBesselKernel_neg (δ : ℝ) (x : E) :
    exactBesselKernel δ (-x) = exactBesselKernel δ x := by
  simp [exactBesselKernel_def]

/-- For `δ > 0`, `exactBesselKernel δ` is pointwise nonnegative. -/
theorem exactBesselKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (x : E) :
    0 ≤ exactBesselKernel δ x := by
  rw [exactBesselKernel_def]
  have hγ : 0 ≤ (Real.Gamma (δ / 2))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hδ)).le
  refine mul_nonneg hγ (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
  have ht' : 0 < t := ht
  have hK : 0 < TauCeti.heatKernel t x := TauCeti.heatKernel_pos ht' x
  positivity

/-- At `δ = 0`, `exactBesselKernel 0 x = 0`. -/
@[simp]
theorem exactBesselKernel_zero_eq_zero (x : E) : exactBesselKernel 0 x = 0 := by
  simp [exactBesselKernel_def]

end ExactBesselKernelBasic

section ExactBesselKernelAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_weightSymbol (s : ℝ) :
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_one_add_norm_sq_rpow (s : ℝ) :
    Continuous (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
    Or.inl (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)

omit [FiniteDimensional ℝ E] in
private theorem measurable_exactBesselIntegrand (δ : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) := by
  have h1 : Measurable (fun p : ℝ × E ↦ p.1 ^ (δ / 2 - 1) * Real.exp (-p.1)) :=
    (measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)
  have h2 : Measurable (fun p : ℝ × E ↦ TauCeti.heatKernel p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ TauCeti.heatKernel p.1 p.2) =
        fun p : ℝ × E ↦
          (4 * π * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) := by
      ext p; exact TauCeti.heatKernel_apply _ _
    rw [heq]
    have hpre : Measurable (fun p : ℝ × E ↦
        (4 * π * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
      (measurable_const.mul measurable_fst).pow_const _
    have hexp : Measurable (fun p : ℝ × E ↦ Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) :=
      Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
          (measurable_const.mul measurable_fst))
    exact hpre.mul hexp
  exact h1.mul h2

omit [FiniteDimensional ℝ E] in
/-- For every `δ : ℝ`, `exactBesselKernel δ` is measurable on `E`. -/
theorem measurable_exactBesselKernel (δ : ℝ) :
    Measurable (exactBesselKernel δ : E → ℝ) := by
  have heq : (exactBesselKernel δ : E → ℝ) = fun x ↦
      (Real.Gamma (δ / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          Function.uncurry (fun (t : ℝ) (x : E) ↦
            t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) (t, x) := by
    ext x; exact exactBesselKernel_def δ x
  rw [heq]
  exact measurable_const.mul
    (measurable_exactBesselIntegrand (E := E) δ).stronglyMeasurable.integral_prod_left.measurable

omit [FiniteDimensional ℝ E] in
private theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg_nonneg : ∀ᵐ a ∂μ, 0 ≤ g a) :
    ENNReal.ofReal (∫ a, g a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  by_cases hg : Integrable g μ
  · rw [ofReal_integral_eq_lintegral_ofReal hg hg_nonneg]
  · rw [integral_undef hg, ENNReal.ofReal_zero]
    exact zero_le

private theorem integrable_one_add_norm_sq_rpow_mul_heatKernel_one {r : ℝ} :
    Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y) := by
  let g₀ : 𝓢(E, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 / 4 : ℂ).re)
  let g₁ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun y : E ↦ (((1 + ‖y‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) g₀
  have hnorm : ∀ y : E,
      ‖g₁ y‖ = (1 + ‖y‖ ^ 2) ^ (r / 2) * Real.exp (-‖y‖ ^ 2 / 4) := by
    intro y
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_weightSymbol r),
      SchwartzMap.gaussian_apply]
    have hexp : Complex.exp (-(1 / 4 : ℂ) * (‖y‖ : ℂ) ^ 2) =
        ((Real.exp (-‖y‖ ^ 2 / 4) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [smul_eq_mul, hexp, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have heq : (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y) =
      fun y : E ↦ (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖g₁ y‖ := by
    ext y; rw [hnorm, TauCeti.heatKernel_apply 1 y]; simp only [mul_one]; ring
  rw [heq]
  exact g₁.integrable.norm.const_mul _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem integrableOn_rpow_mul_exp_neg_mul_one_add_pow (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ N)
      (Ioi 0) volume := by
  induction N generalizing δ with
  | zero =>
    exact (Real.GammaIntegral_convergent (half_pos hδ)).congr_fun
      (fun t _ ↦ by simp [mul_comm]) measurableSet_Ioi
  | succ N ih =>
    have h0 := ih hδ
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ N * t)
        (Ioi 0) volume := by
      refine (ih (by linarith : 0 < δ + 2)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht' : 0 < t := ht
      have hexp : (δ + 2) / 2 - 1 = (δ / 2 - 1) + 1 := by ring
      dsimp only
      rw [hexp, Real.rpow_add ht', Real.rpow_one]
      ring
    refine (h0.add h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply]
    ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem integrableOn_rpow_mul_exp_neg_mul_one_add_rpow {δ r : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (r / 2))
      (Ioi 0) volume := by
  let N : ℕ := Nat.ceil (r / 2)
  have hpoly := integrableOn_rpow_mul_exp_neg_mul_one_add_pow N hδ
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (r / 2))
      (volume.restrict (Ioi 0)) := by
    have h1 : Measurable (fun t : ℝ ↦ t ^ (δ / 2 - 1) * Real.exp (-t)) :=
      (measurable_id.pow_const (δ / 2 - 1)).mul
        (Real.continuous_exp.measurable.comp measurable_neg)
    have h2 : Measurable (fun t : ℝ ↦ (1 + t) ^ (r / 2)) :=
      (measurable_const.add measurable_id).pow_const _
    exact (h1.mul h2).aestronglyMeasurable
  refine hpoly.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  calc t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (r / 2)
      ≤ t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (N : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)) (by positivity)
    _ = t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ N := by rw [Real.rpow_natCast]

private theorem lintegral_weighted_exactBesselIntegrand_le {δ r : ℝ} (hr : 0 ≤ r)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    ∫⁻ x : E, ENNReal.ofReal
        (t ^ (δ / 2 - 1) * Real.exp (-t) *
          ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x)) ≤
      ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (r / 2)) *
        ∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y) := by
  have ht' : 0 < t := ht
  have hcoeff : 0 ≤ t ^ (δ / 2 - 1) * Real.exp (-t) := by positivity
  rw [ENNReal.ofReal_mul hcoeff]
  simp_rw [ENNReal.ofReal_mul hcoeff]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let g_t : E → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((1 + ‖√t • y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y)
  have hx_eq : ∀ x : E,
      ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x) =
        ENNReal.ofReal ((√t)⁻¹ ^ Module.finrank ℝ E) * g_t ((√t)⁻¹ • x) := by
    intro x
    have hsm : √t • ((√t)⁻¹ • x) = x := smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr ht') x
    rw [TauCeti.heatKernel_eq_mul_heatKernel_one_smul ht'.le x]
    have hmul : (1 + ‖x‖ ^ 2) ^ (r / 2) *
        ((√t)⁻¹ ^ Module.finrank ℝ E * TauCeti.heatKernel 1 ((√t)⁻¹ • x)) =
        (√t)⁻¹ ^ Module.finrank ℝ E *
          ((1 + ‖√t • ((√t)⁻¹ • x)‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 ((√t)⁻¹ • x)) := by
      rw [hsm]; ring
    rw [hmul, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hx_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (volume : Measure E).lintegral_comp_smul g_t (inv_ne_zero (Real.sqrt_ne_zero'.mpr ht'))]
  have hcancel : ENNReal.ofReal ((√t)⁻¹ ^ Module.finrank ℝ E) *
      ENNReal.ofReal |(((√t)⁻¹) ^ Module.finrank ℝ E)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hscale :
      ENNReal.ofReal ((√t)⁻¹ ^ Module.finrank ℝ E) *
        (ENNReal.ofReal |(((√t)⁻¹) ^ Module.finrank ℝ E)⁻¹| * ∫⁻ y : E, g_t y) =
      ∫⁻ y : E, g_t y := by
    rw [← mul_assoc, hcancel, one_mul]
  rw [hscale]
  have hg_bound : ∀ y : E,
      g_t y ≤ ENNReal.ofReal ((1 + t) ^ (r / 2)) *
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y) := by
    intro y
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm_sm : ‖√t • y‖ ^ 2 = t * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht'.le]
    have h1ty : 1 + t * ‖y‖ ^ 2 ≤ (1 + t) * (1 + ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg ‖y‖]
    have hrpow : (1 + ‖√t • y‖ ^ 2) ^ (r / 2) ≤ (1 + t) ^ (r / 2) * (1 + ‖y‖ ^ 2) ^ (r / 2) := by
      rw [hnorm_sm, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h1ty (div_nonneg hr zero_le_two)
    have hK1 : 0 < TauCeti.heatKernel 1 y := TauCeti.heatKernel_pos zero_lt_one y
    calc (1 + ‖√t • y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y
        ≤ ((1 + t) ^ (r / 2) * (1 + ‖y‖ ^ 2) ^ (r / 2)) * TauCeti.heatKernel 1 y :=
          mul_le_mul_of_nonneg_right hrpow hK1.le
      _ = (1 + t) ^ (r / 2) * ((1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y) := by ring
  have hint_g : ∫⁻ y : E, g_t y ≤
      ENNReal.ofReal ((1 + t) ^ (r / 2)) *
        ∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hg_bound
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hint_g zero_le

/-- For every `δ > 0` and every `r ≥ 0`, `(1 + ‖x‖²)^{r/2} * exactBesselKernel δ x` is
integrable on `E`. -/
theorem integrable_one_add_norm_sq_rpow_mul_exactBesselKernel {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (r / 2) * exactBesselKernel δ x) := by
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (r / 2) * exactBesselKernel δ x) volume :=
    (continuous_one_add_norm_sq_rpow r).aestronglyMeasurable.mul
      (measurable_exactBesselKernel δ).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hcongr :
      (∫⁻ x : E, ‖(1 + ‖x‖ ^ 2) ^ (r / 2) * exactBesselKernel δ x‖ₑ) =
      ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (r / 2) * exactBesselKernel δ x) :=
    lintegral_congr fun x ↦
      Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (exactBesselKernel_nonneg hδ x))
  rw [HasFiniteIntegral, hcongr]
  have hpt : ∀ x : E,
      ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (r / 2) * exactBesselKernel δ x) ≤
      ENNReal.ofReal ((Real.Gamma (δ / 2))⁻¹) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
          (t ^ (δ / 2 - 1) * Real.exp (-t) *
            ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x)) := by
    intro x
    have heq : (1 + ‖x‖ ^ 2) ^ (r / 2) * exactBesselKernel δ x =
        (Real.Gamma (δ / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ), t ^ (δ / 2 - 1) * Real.exp (-t) *
            ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x) := by
      rw [exactBesselKernel_def, mul_left_comm, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) fun t _ ↦ ?_
      ring
    rw [heq, ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hδ)).le)]
    refine mul_le_mul_of_nonneg_left (ofReal_integral_le_lintegral_ofReal ?_) zero_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hK := TauCeti.heatKernel_pos (E := E) ht' x
    positivity
  have hswap_meas : Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t) *
        ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x))) := by
    have hm1 := measurable_exactBesselIntegrand (E := E) δ
    have hm2 : Measurable (fun p : ℝ × E ↦ (1 + ‖p.2‖ ^ 2) ^ (r / 2)) :=
      (continuous_one_add_norm_sq_rpow r).measurable.comp measurable_snd
    have hm3 : Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
        t ^ (δ / 2 - 1) * Real.exp (-t) *
          ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x)) := by
      have heq : (Function.uncurry fun (t : ℝ) (x : E) ↦
          t ^ (δ / 2 - 1) * Real.exp (-t) *
            ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x)) =
          fun p : ℝ × E ↦
            (Function.uncurry (fun (t : ℝ) (x : E) ↦
              t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) p) *
            (1 + ‖p.2‖ ^ 2) ^ (r / 2) := by
        ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair]; ring
      rw [heq]; exact hm1.mul hm2
    exact ENNReal.measurable_ofReal.comp hm3
  have ht_int := integrableOn_rpow_mul_exp_neg_mul_one_add_rpow (r := r) hδ
  have hy_int := integrable_one_add_norm_sq_rpow_mul_heatKernel_one (E := E) (r := r)
  have ht_lt : (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (r / 2))) < ⊤ := by
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (r / 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal ht_int hnn]; exact ENNReal.ofReal_lt_top
  have hy_lt :
      (∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y)) < ⊤ := by
    have hnn : ∀ᵐ y ∂(volume : Measure E),
        0 ≤ (1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y := by
      refine .of_forall fun y ↦ ?_
      have hK1 := TauCeti.heatKernel_pos (E := E) zero_lt_one y; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hy_int hnn]; exact ENNReal.ofReal_lt_top
  calc ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (r / 2) * exactBesselKernel δ x)
      ≤ ∫⁻ x : E, ENNReal.ofReal ((Real.Gamma (δ / 2))⁻¹) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
            (t ^ (δ / 2 - 1) * Real.exp (-t) *
              ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((Real.Gamma (δ / 2))⁻¹) *
          ∫⁻ x : E, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
            (t ^ (δ / 2 - 1) * Real.exp (-t) *
              ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((Real.Gamma (δ / 2))⁻¹) *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal
            (t ^ (δ / 2 - 1) * Real.exp (-t) *
              ((1 + ‖x‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel t x)) := by
        rw [← lintegral_lintegral_swap hswap_meas.aemeasurable]
    _ ≤ ENNReal.ofReal ((Real.Gamma (δ / 2))⁻¹) *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (r / 2)) *
              ∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y) := by
        refine mul_le_mul_of_nonneg_left
          (setLIntegral_mono' measurableSet_Ioi fun t ht ↦
            lintegral_weighted_exactBesselIntegrand_le hr ht) zero_le
    _ = ENNReal.ofReal ((Real.Gamma (δ / 2))⁻¹) *
          ((∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t) * (1 + t) ^ (r / 2))) *
            ∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (r / 2) * TauCeti.heatKernel 1 y)) := by
        rw [lintegral_mul_const' _ _ hy_lt.ne]
    _ < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ht_lt hy_lt)

/-- For every `δ > 0`, `exactBesselKernel δ` is integrable on `E`. -/
theorem integrable_exactBesselKernel {δ : ℝ} (hδ : 0 < δ) :
    Integrable (exactBesselKernel δ : E → ℝ) := by
  simpa using integrable_one_add_norm_sq_rpow_mul_exactBesselKernel (E := E) hδ (r := 0) le_rfl

private theorem integrable_exactBesselIntegrand_prod {δ : ℝ} (hδ : 0 < δ) :
    Integrable (Function.uncurry fun (t : ℝ) (x : E) ↦
      t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hmeas := measurable_exactBesselIntegrand (E := E) δ
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hcongr :
      (∫⁻ x : E, ∫⁻ t in Ioi (0 : ℝ),
        ‖t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x‖ₑ) =
      ∫⁻ x : E, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) := by
    refine lintegral_congr fun x ↦ setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 < t := ht
    have hK := TauCeti.heatKernel_pos (E := E) ht' x
    exact Real.eNorm_eq_ofReal (by positivity)
  rw [hcongr]
  have hswap_meas : Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x)) :=
    ENNReal.measurable_ofReal.comp hmeas
  rw [← lintegral_lintegral_swap hswap_meas.aemeasurable]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x : E, ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) =
        ENNReal.ofReal (t ^ (δ / 2 - 1) * Real.exp (-t)) := by
    intro t ht
    have ht' : 0 < t := ht
    have hcoeff : 0 ≤ t ^ (δ / 2 - 1) * Real.exp (-t) := by positivity
    simp_rw [ENNReal.ofReal_mul hcoeff]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel ht')
        (.of_forall fun x ↦ (TauCeti.heatKernel_pos ht' x).le),
      TauCeti.integral_heatKernel ht', ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hγ_int :
      IntegrableOn (fun t : ℝ ↦ t ^ (δ / 2 - 1) * Real.exp (-t)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent (half_pos hδ)).congr_fun (fun t _ ↦ mul_comm _ _)
      measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hγ_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by have ht' : 0 < t := ht; positivity)]
  exact ENNReal.ofReal_lt_top

/-- For `δ > 0`, `exactBesselKernel δ` has unit integral `∫ G_δ = 1`. -/
@[simp]
theorem integral_exactBesselKernel {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : E, exactBesselKernel δ x = 1 := by
  have hγ : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (half_pos hδ)
  simp_rw [exactBesselKernel_def]
  rw [integral_const_mul,
    ← integral_integral_swap (integrable_exactBesselIntegrand_prod (E := E) hδ)]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      (∫ x : E, t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) =
        t ^ (δ / 2 - 1) * Real.exp (-t) := by
    intro t ht
    have ht' : 0 < t := ht
    rw [integral_const_mul, TauCeti.integral_heatKernel ht', mul_one]
  rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hinner]
  have hγeq : ∫ t in Ioi (0 : ℝ), t ^ (δ / 2 - 1) * Real.exp (-t) = Real.Gamma (δ / 2) := by
    rw [Real.Gamma_eq_integral (half_pos hδ)]
    exact setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      fun t _ ↦ mul_comm _ _
  rw [hγeq, inv_mul_cancel₀ hγ.ne']

/-- **Fourier transform of `exactBesselKernel`.** For `δ > 0` and every `ξ : E`,
`𝓕 (exactBesselKernel δ) ξ = (1 + (2π)² ‖ξ‖²) ^ (-δ / 2)`. -/
theorem fourier_exactBesselKernel {δ : ℝ} (hδ : 0 < δ) (ξ : E) :
    𝓕 (fun x : E ↦ (exactBesselKernel δ x : ℂ)) ξ =
      (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ) := by
  have hγ : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (half_pos hδ)
  set F : ℝ → E → ℂ := fun t x ↦
    Real.fourierChar (-(inner ℝ x ξ : ℝ)) •
      ((t ^ (δ / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x : ℝ) : ℂ)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hbase := integrable_exactBesselIntegrand_prod (E := E) hδ
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hchar : Continuous (fun p : ℝ × E ↦ (Real.fourierChar (-(inner ℝ p.2 ξ : ℝ)) : ℂ)) :=
        (continuous_subtype_val.comp Real.continuous_fourierChar).comp
          (continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg
      exact hchar.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hbase.aestronglyMeasurable)
    refine hbase.norm.mono' hmeas (.of_forall fun ⟨t, x⟩ ↦ ?_)
    simp only [F, Function.uncurry_apply_pair, Circle.smul_def, smul_eq_mul, norm_mul,
      Circle.norm_coe, one_mul, Complex.norm_real]
    exact le_rfl
  rw [Real.fourier_eq]
  have hrewrite :
      (∫ x : E, Real.fourierChar (-(inner ℝ x ξ : ℝ)) • (exactBesselKernel δ x : ℂ)) =
      ((Real.Gamma (δ / 2))⁻¹ : ℂ) * ∫ x : E, ∫ t in Ioi (0 : ℝ), F t x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [exactBesselKernel_def, Complex.ofReal_mul, ← mul_smul_comm, ← integral_complex_ofReal,
      Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    simp only [F, Circle.smul_def, smul_eq_mul, Complex.ofReal_inv]
  rw [hrewrite, ← integral_integral_swap hF_int]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      (∫ x : E, F t x) =
        ((t ^ (δ / 2 - 1) * Real.exp (-((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * t)) : ℝ) : ℂ) := by
    intro t ht
    have ht' : 0 < t := ht
    have hfactor : ∀ x : E,
        F t x = ((t ^ (δ / 2 - 1) * Real.exp (-t) : ℝ) : ℂ) *
          (Real.fourierChar (-(inner ℝ x ξ : ℝ)) • (TauCeti.heatKernel t x : ℂ)) := by
      intro x
      simp only [F, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]; ring
    simp_rw [hfactor, integral_const_mul, ← Real.fourier_eq, TauCeti.fourier_heatKernel ht' ξ]
    rw [← Complex.ofReal_mul]; congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hinner]
  have ha : 0 < 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have hreal_int :
      ∫ t in Ioi (0 : ℝ), t ^ (δ / 2 - 1) * Real.exp (-((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * t)) =
        (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) * Real.Gamma (δ / 2) := by
    have hsub : ∀ t ∈ Ioi (0 : ℝ),
        t ^ (δ / 2 - 1) * Real.exp (-((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * t)) =
          (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-(δ / 2 - 1)) *
            (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * t) ^ (δ / 2 - 1) *
              Real.exp (-((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * t))) := by
      intro t ht; have ht' : 0 < t := ht
      rw [Real.mul_rpow ha.le ht'.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha,
        neg_add_cancel, Real.rpow_zero, one_mul]
    rw [setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hsub,
      integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun v : ℝ ↦ v ^ (δ / 2 - 1) * Real.exp (-v)) 0 ha,
      mul_zero, smul_eq_mul, ← mul_assoc]
    have hγeq : ∫ v in Ioi (0 : ℝ), v ^ (δ / 2 - 1) * Real.exp (-v) = Real.Gamma (δ / 2) := by
      rw [Real.Gamma_eq_integral (half_pos hδ)]
      exact setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
        fun v _ ↦ mul_comm _ _
    rw [hγeq, ← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 2; ring
  rw [integral_complex_ofReal, hreal_int, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1; field_simp [hγ.ne']

end ExactBesselKernelAnalysis

end WeightedBessel
