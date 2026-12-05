/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicXsb

import PaperLib.Analysis.BourgainSpace.BracketCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Airy Sharp Time-Indicator Cutoff on Bourgain Spaces

Fourier kernel estimates for $\widehat{\mathbf{1}_{[0, T]}}$ ($0 \le T \le 1$) and sharp
time-indicator cutoffs $\mathbf{1}_{[0, T]}$ ($0 < T \le 1$) and $\mathbf{1}_{[0, 1]}$
acting as bounded linear operators $X^{s, 1/2}_{\alpha, L} \to X^{s, b}_{\alpha, L}$ for
$0 \le b < 1/2$ with universal constants independent of $(\alpha, L, s, T)$, together with
the time-slice integral representation on $Y^s_{\alpha, L}$ and symmetry preservation.

## Main declarations

* `MeasureTheory.sincIntervalKernel`, `MeasureTheory.sincKernel`,
  `MeasureTheory.sincIntervalKernel_zero`, `MeasureTheory.sincIntervalKernel_of_ne_zero`,
  `MeasureTheory.sincIntervalKernel_neg`, `MeasureTheory.norm_sincIntervalKernel_le_max`,
  `MeasureTheory.norm_sincIntervalKernel_le`.
* `MeasureTheory.cutoffIndicatorIntervalCLM`, `MeasureTheory.cutoffIndicatorCLM`,
  `MeasureTheory.exists_cutoffIndicatorInterval_bound`,
  `MeasureTheory.exists_cutoffIndicator_bound`.
* `MeasureTheory.fourier_cutoffIndicatorIntervalCLM_eq`,
  `MeasureTheory.fourier_cutoffIndicatorCLM_eq`,
  `MeasureTheory.hasZeroMean_cutoffIndicatorIntervalCLM`,
  `MeasureTheory.isRealValued_cutoffIndicatorIntervalCLM`,
  `MeasureTheory.hasZeroMean_cutoffIndicatorCLM`, `MeasureTheory.isRealValued_cutoffIndicatorCLM`.
* `MeasureTheory.fourier_cutoffIndicatorIntervalCLM_eq_integral_evalTimeAt`,
  `MeasureTheory.fourier_cutoffIndicatorCLM_eq_integral_evalTimeAt`,
  `MeasureTheory.cutoffIndicatorIntervalCLM_congr_evalTimeAt`,
  `MeasureTheory.exists_cutoffIndicatorIntervalCLM_ne_zero`.
-/

public section
noncomputable section

namespace MeasureTheory
open Complex Filter Real Set Topology
open scoped ENNReal

/-! ### Sharp time-indicator Fourier kernel $\widehat{\mathbf{1}_{[0, T]}}$ -/
section SincKernel

private theorem norm_cexp_neg_I_mul_mul (t τ : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) * (τ : ℂ) = ((-(t * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_cexp_I_mul_mul_cutoff (t τ : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem ofReal_rpow_two {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [ENNReal.ofReal_pow hx, ← ENNReal.rpow_natCast, Nat.cast_ofNat]

/-- Fourier transform of the sharp time-indicator $\mathbf{1}_{[0, T]}$:
$\widehat{\mathbf{1}_{[0, T]}}(\tau) = \int_0^T e^{-i t \tau}\,dt$. -/
def sincIntervalKernel (T τ : ℝ) : ℂ :=
  ∫ t in Set.Icc (0 : ℝ) T, Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ))

/-- Explicit lambda definition of `sincIntervalKernel T`. -/
theorem sincIntervalKernel_def (T : ℝ) :
    sincIntervalKernel T = fun τ : ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) T, Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ)) := by rfl

/-- Pointwise evaluation of `sincIntervalKernel T τ`. -/
@[grind =] theorem sincIntervalKernel_apply (T τ : ℝ) :
    sincIntervalKernel T τ =
      ∫ t in Set.Icc (0 : ℝ) T, Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ)) := by rfl

/-- Fourier transform of the unit-interval indicator $\mathbf{1}_{[0, 1]}$. -/
def sincKernel (τ : ℝ) : ℂ := sincIntervalKernel 1 τ

/-- Explicit lambda definition of `sincKernel`. -/
theorem sincKernel_def : sincKernel = fun τ : ℝ ↦ sincIntervalKernel 1 τ := by rfl

/-- Evaluation of `sincKernel` as `sincIntervalKernel 1`. -/
@[simp, grind =] theorem sincKernel_apply (τ : ℝ) : sincKernel τ = sincIntervalKernel 1 τ := by rfl

/-- At zero frequency, $\widehat{\mathbf{1}_{[0, T]}}(0) = T$ for $T \ge 0$. -/
@[simp] theorem sincIntervalKernel_zero {T : ℝ} (hT : 0 ≤ T) :
    sincIntervalKernel T 0 = (T : ℂ) := by
  rw [sincIntervalKernel_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, setIntegral_const,
    Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT, Complex.real_smul,
    mul_one]

/-- At zero frequency, $\widehat{\mathbf{1}_{[0, 1]}}(0) = 1$. -/
theorem sincKernel_zero : sincKernel 0 = 1 := by
  rw [sincKernel_apply, sincIntervalKernel_zero zero_le_one, Complex.ofReal_one]

/-- Explicit closed form $\widehat{\mathbf{1}_{[0, T]}}(\tau) = (1 - e^{-i T \tau}) / (i \tau)$
for $T \ge 0$ and $\tau \ne 0$. -/
theorem sincIntervalKernel_of_ne_zero {T τ : ℝ} (hT : 0 ≤ T) (hτ : τ ≠ 0) :
    sincIntervalKernel T τ =
      (1 - Complex.exp (-Complex.I * (T : ℂ) * (τ : ℂ))) / (Complex.I * (τ : ℂ)) := by
  rw [sincIntervalKernel_apply, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hden : -Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hτ)
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ)) / (-Complex.I * (τ : ℂ))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt F (Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ))) t := fun t _ ↦ by
    have h1 := (((hasDerivAt_id' t).ofReal_comp).const_mul (-Complex.I)).mul_const (τ : ℂ)
    convert h1.cexp.div_const (-Complex.I * (τ : ℂ)) using 1
    simp only [Complex.ofReal_one, mul_one]
    exact (mul_div_cancel_right₀ _ hden).symm
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  dsimp only [F]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  have hden' : Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hτ)
  field_simp [hden, hden']; ring

/-- Explicit closed form $\widehat{\mathbf{1}_{[0, 1]}}(\tau) = (1 - e^{-i \tau}) / (i \tau)$
for $\tau \ne 0$. -/
theorem sincKernel_of_ne_zero {τ : ℝ} (hτ : τ ≠ 0) :
    sincKernel τ = (1 - Complex.exp (-Complex.I * (τ : ℂ))) / (Complex.I * (τ : ℂ)) := by
  simpa only [sincKernel_apply, Complex.ofReal_one, mul_one] using
    sincIntervalKernel_of_ne_zero zero_le_one hτ

/-- Conjugate-reflection symmetry $\widehat{\mathbf{1}_{[0, T]}}(-\tau) =
\overline{\widehat{\mathbf{1}_{[0, T]}}(\tau)}$. -/
@[simp] theorem sincIntervalKernel_neg (T τ : ℝ) :
    sincIntervalKernel T (-τ) = star (sincIntervalKernel T τ) := by
  rw [sincIntervalKernel_apply, sincIntervalKernel_apply, Complex.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  simp only [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  congr 1; ring

/-- Conjugate-reflection symmetry $\widehat{\mathbf{1}_{[0, 1]}}(-\tau) =
\overline{\widehat{\mathbf{1}_{[0, 1]}}(\tau)}$. -/
theorem sincKernel_neg (τ : ℝ) : sincKernel (-τ) = star (sincKernel τ) :=
  sincIntervalKernel_neg 1 τ

/-- Continuity of $\tau \mapsto \widehat{\mathbf{1}_{[0, T]}}(\tau)$. -/
theorem continuous_sincIntervalKernel (T : ℝ) : Continuous (sincIntervalKernel T) := by
  rw [sincIntervalKernel_def]
  exact continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
    (fun τ ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ))).aestronglyMeasurable)
    (fun τ ↦ .of_forall fun t ↦ by rw [norm_cexp_neg_I_mul_mul])
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
    (.of_forall fun t ↦ by fun_prop)

/-- Continuity of `sincKernel`. -/
theorem continuous_sincKernel : Continuous sincKernel := continuous_sincIntervalKernel 1

/-- Uniform $L^\infty$ bound $|\widehat{\mathbf{1}_{[0, T]}}(\tau)| \le T$ for $T \ge 0$. -/
theorem norm_sincIntervalKernel_le_self {T : ℝ} (hT : 0 ≤ T) (τ : ℝ) :
    ‖sincIntervalKernel T τ‖ ≤ T := by
  rw [sincIntervalKernel_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [setIntegral_congr_fun measurableSet_Icc (fun t _ ↦ norm_cexp_neg_I_mul_mul t τ),
    setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT,
    smul_eq_mul, mul_one]

/-- High-frequency decay bound $|\widehat{\mathbf{1}_{[0, T]}}(\tau)| \le 2 / |\tau|$ for
$T \ge 0$ and $\tau \ne 0$. -/
theorem norm_sincIntervalKernel_le_two_div {T τ : ℝ} (hT : 0 ≤ T) (hτ : τ ≠ 0) :
    ‖sincIntervalKernel T τ‖ ≤ 2 / |τ| := by
  rw [sincIntervalKernel_of_ne_zero hT hτ, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg τ)
  exact (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_cexp_neg_I_mul_mul]; norm_num)

/-- Japanese-bracket decay bound for $\widehat{\mathbf{1}_{[0, T]}}$ for any $T \ge 0$:
$|\widehat{\mathbf{1}_{[0, T]}}(\tau)| \le 4 \max(T, 1) / \langle \tau \rangle$. -/
theorem norm_sincIntervalKernel_le_max {T : ℝ} (hT0 : 0 ≤ T) (τ : ℝ) :
    ‖sincIntervalKernel T τ‖ ≤ 4 * max T 1 / japBracket τ := by
  rw [le_div_iff₀ (japBracket_pos τ)]
  rcases le_or_gt |τ| 1 with hle | hgt
  · have hj : japBracket τ ≤ 2 :=
      (japBracket_le_absBracket τ).trans (by rw [absBracket_apply]; linarith)
    have hnorm : ‖sincIntervalKernel T τ‖ ≤ max T 1 :=
      (norm_sincIntervalKernel_le_self hT0 τ).trans (le_max_left T 1)
    calc ‖sincIntervalKernel T τ‖ * japBracket τ
        ≤ max T 1 * 2 :=
          mul_le_mul hnorm hj (japBracket_nonneg τ) (le_trans zero_le_one (le_max_right T 1))
      _ ≤ 4 * max T 1 := by linarith [le_max_right T 1]
  · have hτ : τ ≠ 0 := fun h0 ↦ by simp [h0] at hgt; linarith
    have habs : 0 < |τ| := abs_pos.2 hτ
    have hj : japBracket τ ≤ 2 * |τ| :=
      (japBracket_le_absBracket τ).trans (by rw [absBracket_apply]; linarith)
    calc ‖sincIntervalKernel T τ‖ * japBracket τ
        ≤ (2 / |τ|) * (2 * |τ|) := mul_le_mul (norm_sincIntervalKernel_le_two_div hT0 hτ) hj
            (japBracket_nonneg τ) (div_nonneg zero_le_two habs.le)
      _ = 4 := by field_simp [habs.ne']; norm_num
      _ ≤ 4 * max T 1 := by linarith [le_max_right T 1]

/-- Uniform Japanese-bracket decay bound for $\widehat{\mathbf{1}_{[0, T]}}$ on $0 \le T \le 1$:
$|\widehat{\mathbf{1}_{[0, T]}}(\tau)| \le 4 / \langle \tau \rangle$. -/
theorem norm_sincIntervalKernel_le {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (τ : ℝ) :
    ‖sincIntervalKernel T τ‖ ≤ 4 / japBracket τ := by
  simpa only [max_eq_right hT1, mul_one] using norm_sincIntervalKernel_le_max hT0 τ

/-- Japanese-bracket decay bound
$|\widehat{\mathbf{1}_{[0, 1]}}(\tau)| \le 4 / \langle \tau \rangle$. -/
theorem norm_sincKernel_le (τ : ℝ) : ‖sincKernel τ‖ ≤ 4 / japBracket τ :=
  norm_sincIntervalKernel_le zero_le_one le_rfl τ

end SincKernel

/-! ### Sharp time-indicator cutoff operator on `PeriodicXsb` -/

section CutoffOperator

/-- Factored $L^2$ Schur's test in `ℝ≥0∞`. -/
private theorem lintegral_sq_lintegral_mul_le
    {k₁ k₂ : ℝ → ℝ → ℝ≥0∞} (hk₁ : Measurable (Function.uncurry k₁))
    (hk₂ : Measurable (Function.uncurry k₂))
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g volume)
    {A B : ℝ≥0∞} (hA : ∀ x : ℝ, ∫⁻ y : ℝ, k₁ x y ^ (2 : ℝ) ≤ A)
    (hB : ∀ y : ℝ, ∫⁻ x : ℝ, k₂ x y ^ (2 : ℝ) ≤ B) :
    ∫⁻ x : ℝ, (∫⁻ y : ℝ, k₁ x y * k₂ x y * g y) ^ (2 : ℝ) ≤
      A * B * ∫⁻ y : ℝ, g y ^ (2 : ℝ) := by
  have hrow (x : ℝ) :
      (∫⁻ y : ℝ, k₁ x y * k₂ x y * g y) ^ (2 : ℝ) ≤
        A * ∫⁻ y : ℝ, k₂ x y ^ (2 : ℝ) * g y ^ (2 : ℝ) := by
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (volume : Measure ℝ))
      Real.HolderConjugate.two_two (hk₁.comp (measurable_prodMk_left (x := x))).aemeasurable
      ((hk₂.comp (measurable_prodMk_left (x := x))).aemeasurable.mul hg)
    have hsq := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    calc (∫⁻ y : ℝ, k₁ x y * k₂ x y * g y) ^ (2 : ℝ)
        = (∫⁻ y : ℝ, k₁ x y * (k₂ x y * g y)) ^ (2 : ℝ) := by congr 2; ext y; ring
      _ ≤ (∫⁻ y : ℝ, k₁ x y ^ (2 : ℝ)) * ∫⁻ y : ℝ, (k₂ x y * g y) ^ (2 : ℝ) := hsq
      _ ≤ A * ∫⁻ y : ℝ, k₂ x y ^ (2 : ℝ) * g y ^ (2 : ℝ) := by
          gcongr
          · exact hA x
          · exact le_of_eq (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))
  have hjoint : AEMeasurable (Function.uncurry fun x y : ℝ ↦ k₂ x y ^ (2 : ℝ) * g y ^ (2 : ℝ))
      (volume.prod volume) :=
    (hk₂.pow_const 2).aemeasurable.mul (hg.pow_const 2).comp_snd
  have hmeas : AEMeasurable (fun x : ℝ ↦ ∫⁻ y : ℝ, k₂ x y ^ (2 : ℝ) * g y ^ (2 : ℝ)) volume :=
    hjoint.lintegral_prod_right'
  calc ∫⁻ x : ℝ, (∫⁻ y : ℝ, k₁ x y * k₂ x y * g y) ^ (2 : ℝ)
      ≤ ∫⁻ x : ℝ, A * ∫⁻ y : ℝ, k₂ x y ^ (2 : ℝ) * g y ^ (2 : ℝ) := lintegral_mono hrow
    _ = A * ∫⁻ y : ℝ, ∫⁻ x : ℝ, k₂ x y ^ (2 : ℝ) * g y ^ (2 : ℝ) := by
        rw [lintegral_const_mul'' A hmeas, lintegral_lintegral_swap hjoint]
    _ = A * ∫⁻ y : ℝ, (∫⁻ x : ℝ, k₂ x y ^ (2 : ℝ)) * g y ^ (2 : ℝ) := by
        congr 1; exact lintegral_congr fun y ↦
          lintegral_mul_const _ ((hk₂.comp (measurable_prodMk_right (y := y))).pow_const 2)
    _ ≤ A * ∫⁻ y : ℝ, B * g y ^ (2 : ℝ) := by gcongr with y; exact hB y
    _ = A * B * ∫⁻ y : ℝ, g y ^ (2 : ℝ) := by
        rw [lintegral_const_mul'' B (hg.pow_const 2), mul_assoc]

private theorem japBracket_rpow_neg_le_absBracket {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    japBracket x ^ (-s) ≤ (Real.sqrt 2) ^ s * absBracket x ^ (-s) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (absBracket_pos x)
    (absBracket_le_sqrt_two_mul_japBracket x) (neg_nonpos.2 hs)
  rw [Real.mul_rpow (Real.sqrt_nonneg 2) (japBracket_nonneg x),
    Real.rpow_neg (Real.sqrt_nonneg 2)] at h1
  have hpos : 0 < (Real.sqrt 2) ^ s := Real.rpow_pos_of_pos (Real.sqrt_pos.2 zero_lt_two) s
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2

private theorem exists_bracket_schur_const {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℝ) (g : ℝ → ℝ≥0∞), AEMeasurable g volume →
      ∫⁻ τ : ℝ, (∫⁻ ξ : ℝ,
        ENNReal.ofReal (japBracket (τ - c) ^ b * (japBracket (τ - ξ))⁻¹ *
          japBracket (ξ - c) ^ (-(1 / 2 : ℝ))) * g ξ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C ^ 2) * ∫⁻ ξ : ℝ, g ξ ^ (2 : ℝ) := by
  set δ : ℝ := (1 / 2 - b) / 4
  set p₁ : ℝ := (1 - 2 * δ) / 2; set p₂ : ℝ := (1 + 2 * δ) / 2
  set q₁ : ℝ := (1 - δ) / 2; set q₂ : ℝ := δ / 2
  have hmax_ne : max (2 * p₁) (2 * q₁) ≠ 1 :=
    (max_lt (by dsimp only [p₁, δ]; linarith) (by dsimp only [q₁, δ]; linarith)).ne
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_lintegral_absBracket_sub_mul_le
    (by dsimp only [p₁, δ]; linarith) (by dsimp only [q₁, δ]; linarith)
    (by dsimp only [p₁, q₁, δ]; linarith) hmax_ne
  have hmin_ge : 2 * b ≤ min (2 * p₁) (min (2 * q₁) (2 * p₁ + 2 * q₁ - 1)) :=
    le_min (by dsimp only [p₁, δ]; linarith)
      (le_min (by dsimp only [q₁, δ]; linarith) (by dsimp only [p₁, q₁, δ]; linarith))
  have h2p2_gt : 1 < 2 * p₂ := by dsimp only [p₂, δ]; linarith
  let C : ℝ := 2 * Real.sqrt (C₁ * (2 / (2 * p₂ - 1)))
  have h2pos : 0 < 2 / (2 * p₂ - 1) := div_pos zero_lt_two (by linarith)
  refine ⟨C, by positivity, fun c g hg ↦ ?_⟩
  let k₁ : ℝ → ℝ → ℝ≥0∞ := fun τ ξ ↦
    ENNReal.ofReal (absBracket (τ - c) ^ b * absBracket (τ - ξ) ^ (-p₁) *
      absBracket (ξ - c) ^ (-q₁))
  let k₂ : ℝ → ℝ → ℝ≥0∞ := fun τ ξ ↦
    ENNReal.ofReal (absBracket (τ - ξ) ^ (-p₂) * absBracket (ξ - c) ^ (-q₂))
  have hk₁_meas : Measurable (Function.uncurry k₁) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact (((continuous_absBracket.comp (continuous_fst.sub continuous_const)).rpow_const
      fun _ ↦ Or.inl (absBracket_ne_zero _)).mul
      ((continuous_absBracket.comp (continuous_fst.sub continuous_snd)).rpow_const
        fun _ ↦ Or.inl (absBracket_ne_zero _))).mul
      ((continuous_absBracket.comp (continuous_snd.sub continuous_const)).rpow_const
        fun _ ↦ Or.inl (absBracket_ne_zero _))
  have hk₂_meas : Measurable (Function.uncurry k₂) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact ((continuous_absBracket.comp (continuous_fst.sub continuous_snd)).rpow_const
      fun _ ↦ Or.inl (absBracket_ne_zero _)).mul
      ((continuous_absBracket.comp (continuous_snd.sub continuous_const)).rpow_const
        fun _ ↦ Or.inl (absBracket_ne_zero _))
  have hpt (τ ξ : ℝ) :
      ENNReal.ofReal (japBracket (τ - c) ^ b * (japBracket (τ - ξ))⁻¹ *
        japBracket (ξ - c) ^ (-(1 / 2 : ℝ))) ≤ ENNReal.ofReal 2 * (k₁ τ ξ * k₂ τ ξ) := by
    have hk1nn : 0 ≤ absBracket (τ - c) ^ b * absBracket (τ - ξ) ^ (-p₁) *
        absBracket (ξ - c) ^ (-q₁) :=
      mul_nonneg (mul_nonneg (absBracket_rpow_nonneg _ _) (absBracket_rpow_nonneg _ _))
        (absBracket_rpow_nonneg _ _)
    have hfac : k₁ τ ξ * k₂ τ ξ = ENNReal.ofReal (absBracket (τ - c) ^ b *
        absBracket (τ - ξ) ^ (-1 : ℝ) * absBracket (ξ - c) ^ (-(1 / 2 : ℝ))) := by
      dsimp only [k₁, k₂]; rw [← ENNReal.ofReal_mul hk1nn]; congr 1
      have h1 : absBracket (τ - ξ) ^ (-p₁) * absBracket (τ - ξ) ^ (-p₂) =
          absBracket (τ - ξ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add (absBracket_pos _)]; congr 1; dsimp only [p₁, p₂]; ring
      have h2 : absBracket (ξ - c) ^ (-q₁) * absBracket (ξ - c) ^ (-q₂) =
          absBracket (ξ - c) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add (absBracket_pos _)]; congr 1; dsimp only [q₁, q₂]; ring
      linear_combination (absBracket (τ - c) ^ b * absBracket (ξ - c) ^ (-q₁) *
        absBracket (ξ - c) ^ (-q₂)) * h1 + (absBracket (τ - c) ^ b *
        absBracket (τ - ξ) ^ (-1 : ℝ)) * h2
    rw [hfac, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb_le : japBracket (τ - c) ^ b ≤ absBracket (τ - c) ^ b :=
      Real.rpow_le_rpow (japBracket_nonneg _) (japBracket_le_absBracket _) hb0
    have h1_le : (japBracket (τ - ξ))⁻¹ ≤ Real.sqrt 2 * absBracket (τ - ξ) ^ (-1 : ℝ) := by
      simpa only [Real.rpow_neg_one, Real.rpow_one] using
        japBracket_rpow_neg_le_absBracket zero_le_one (τ - ξ)
    have h2_le := japBracket_rpow_neg_le_absBracket (by norm_num : (0 : ℝ) ≤ 1 / 2) (ξ - c)
    have hconst : Real.sqrt 2 * (Real.sqrt 2) ^ (1 / 2 : ℝ) ≤ 2 := by
      have hle1 : (Real.sqrt 2) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 :=
        (Real.rpow_le_rpow_of_exponent_le (Real.le_sqrt_of_sq_le (by norm_num))
          (by norm_num)).trans_eq (Real.rpow_one _)
      exact (mul_le_mul_of_nonneg_left hle1 (Real.sqrt_nonneg 2)).trans_eq
        (Real.mul_self_sqrt zero_le_two)
    have hprod_nn : 0 ≤ absBracket (τ - c) ^ b * absBracket (τ - ξ) ^ (-1 : ℝ) *
        absBracket (ξ - c) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (absBracket_rpow_nonneg _ _) (absBracket_rpow_nonneg _ _))
        (absBracket_rpow_nonneg _ _)
    calc japBracket (τ - c) ^ b * (japBracket (τ - ξ))⁻¹ * japBracket (ξ - c) ^ (-(1 / 2 : ℝ))
        ≤ absBracket (τ - c) ^ b * (Real.sqrt 2 * absBracket (τ - ξ) ^ (-1 : ℝ)) *
            ((Real.sqrt 2) ^ (1 / 2 : ℝ) * absBracket (ξ - c) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (mul_le_mul hb_le h1_le (inv_nonneg.2 (japBracket_nonneg _))
            (absBracket_rpow_nonneg _ _)) h2_le (japBracket_rpow_nonneg _ _)
            (mul_nonneg (absBracket_rpow_nonneg _ _)
              (mul_nonneg (Real.sqrt_nonneg 2) (absBracket_rpow_nonneg _ _)))
      _ = (Real.sqrt 2 * (Real.sqrt 2) ^ (1 / 2 : ℝ)) *
            (absBracket (τ - c) ^ b * absBracket (τ - ξ) ^ (-1 : ℝ) *
              absBracket (ξ - c) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst hprod_nn
  have hA (τ : ℝ) : ∫⁻ ξ : ℝ, k₁ τ ξ ^ (2 : ℝ) ≤ ENNReal.ofReal C₁ := by
    have hsq (ξ : ℝ) : k₁ τ ξ ^ (2 : ℝ) =
        ENNReal.ofReal (absBracket (τ - c) ^ (2 * b)) *
          ENNReal.ofReal (absBracket (ξ - τ) ^ (-(2 * p₁)) * absBracket (ξ - c) ^ (-(2 * q₁))) := by
      have hk1nn : 0 ≤ absBracket (τ - c) ^ b * absBracket (τ - ξ) ^ (-p₁) *
          absBracket (ξ - c) ^ (-q₁) :=
        mul_nonneg (mul_nonneg (absBracket_rpow_nonneg _ _) (absBracket_rpow_nonneg _ _))
          (absBracket_rpow_nonneg _ _)
      dsimp only [k₁]
      rw [ofReal_rpow_two hk1nn, ← ENNReal.ofReal_mul (absBracket_rpow_nonneg _ _)]
      congr 1
      rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (absBracket_nonneg _), ← Real.rpow_mul (absBracket_nonneg _),
        ← Real.rpow_mul (absBracket_nonneg _), absBracket_sub_comm τ ξ, mul_assoc]
      push_cast; congr 2 <;> ring_nf
    simp_rw [hsq]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left (hC₁ τ c) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (absBracket_rpow_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc absBracket (τ - c) ^ (2 * b) *
          (C₁ * absBracket (τ - c) ^ (-min (2 * p₁) (min (2 * q₁) (2 * p₁ + 2 * q₁ - 1))))
        = C₁ * absBracket (τ - c) ^
            (2 * b - min (2 * p₁) (min (2 * q₁) (2 * p₁ + 2 * q₁ - 1))) := by
          rw [mul_left_comm, ← Real.rpow_add (absBracket_pos _), ← sub_eq_add_neg]
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_absBracket _) (by linarith)) hC₁_pos.le
      _ = C₁ := mul_one C₁
  have hB (ξ : ℝ) : ∫⁻ τ : ℝ, k₂ τ ξ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 / (2 * p₂ - 1)) := by
    have hle (τ : ℝ) : k₂ τ ξ ^ (2 : ℝ) ≤ ENNReal.ofReal (absBracket (τ - ξ) ^ (-(2 * p₂))) := by
      dsimp only [k₂]
      rw [ofReal_rpow_two (mul_nonneg (absBracket_rpow_nonneg _ _) (absBracket_rpow_nonneg _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (absBracket_nonneg _), ← Real.rpow_mul (absBracket_nonneg _)]
      push_cast
      rw [show -p₂ * 2 = -(2 * p₂) by ring, show -q₂ * 2 = -(2 * q₂) by ring]
      exact mul_le_of_le_one_right (absBracket_rpow_nonneg _ _)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_absBracket _)
          (by dsimp only [q₂, δ]; linarith))
    exact (lintegral_mono hle).trans_eq (lintegral_absBracket_rpow_neg h2p2_gt ξ)
  have hCsq : ENNReal.ofReal (C ^ 2) =
      ENNReal.ofReal 2 ^ (2 : ℝ) * (ENNReal.ofReal C₁ * ENNReal.ofReal (2 / (2 * p₂ - 1))) := by
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₁_pos.le h2pos.le), ofReal_rpow_two zero_le_two,
      ENNReal.ofReal_mul (sq_nonneg 2), ENNReal.ofReal_mul hC₁_pos.le]
  calc ∫⁻ τ : ℝ, (∫⁻ ξ : ℝ,
        ENNReal.ofReal (japBracket (τ - c) ^ b * (japBracket (τ - ξ))⁻¹ *
          japBracket (ξ - c) ^ (-(1 / 2 : ℝ))) * g ξ) ^ (2 : ℝ)
      ≤ ∫⁻ τ : ℝ, (∫⁻ ξ : ℝ, ENNReal.ofReal 2 * (k₁ τ ξ * k₂ τ ξ * g ξ)) ^ (2 : ℝ) := by
        refine lintegral_mono fun τ ↦ ENNReal.rpow_le_rpow (lintegral_mono fun ξ ↦ ?_) (by norm_num)
        rw [← mul_assoc]; gcongr; exact hpt τ ξ
    _ = ENNReal.ofReal 2 ^ (2 : ℝ) *
          ∫⁻ τ : ℝ, (∫⁻ ξ : ℝ, k₁ τ ξ * k₂ τ ξ * g ξ) ^ (2 : ℝ) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal 2 ^ (2 : ℝ) *
          (ENNReal.ofReal C₁ * ENNReal.ofReal (2 / (2 * p₂ - 1)) * ∫⁻ ξ : ℝ, g ξ ^ (2 : ℝ)) := by
        gcongr; exact lintegral_sq_lintegral_mul_le hk₁_meas hk₂_meas hg hA hB
    _ = ENNReal.ofReal (C ^ 2) * ∫⁻ ξ : ℝ, g ξ ^ (2 : ℝ) := by rw [← mul_assoc, hCsq]

private theorem memLp_two_japBracket_mul_norm_fourier {α L s b : ℝ}
    (u : PeriodicXsb α L s b) (k : ℤ) :
    MemLp (fun ξ : ℝ ↦ japBracket (airyMod α L k ξ) ^ b * ‖u.fourier k ξ‖) 2 volume := by
  have hm : AEStronglyMeasurable
      (fun ξ : ℝ ↦ japBracket (airyMod α L k ξ) ^ b * ‖u.fourier k ξ‖) volume :=
    ((continuous_japBracket.comp (continuous_airyMod α L k)).rpow_const fun _ ↦
      Or.inl (japBracket_pos _).ne').aestronglyMeasurable.mul
      (u.aestronglyMeasurable_fourier k).norm
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    ENNReal.toReal_ofNat]
  have hfin : periodicXsbENorm α L s b u.fourier ≠ ⊤ := by
    rw [PeriodicXsb.periodicXsbENorm_fourier]; exact ENNReal.ofReal_ne_top
  rw [periodicXsbENorm_def] at hfin
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  have htsum : ∑' j : ℤ, ∫⁻ ξ : ℝ,
      (ENNReal.ofReal (periodicXsbWeight α L s b j ξ) * ‖u.fourier j ξ‖ₑ) ^ (2 : ℝ) ≠ ⊤ :=
    fun htop ↦ hfin (by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 h2pi)).ne',
        ENNReal.top_rpow_of_pos (by norm_num)])
  have hk := ne_top_of_le_ne_top htsum (le_tsum (fun j : ℤ ↦ ∫⁻ ξ : ℝ,
      (ENNReal.ofReal (periodicXsbWeight α L s b j ξ) * ‖u.fourier j ξ‖ₑ) ^ (2 : ℝ)) k)
  have hfactor :
      ∫⁻ ξ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b k ξ) * ‖u.fourier k ξ‖ₑ) ^ (2 : ℝ) =
        ENNReal.ofReal (scaledFreqWeight L s k) ^ (2 : ℝ) *
          ∫⁻ ξ : ℝ, ‖japBracket (airyMod α L k ξ) ^ b * ‖u.fourier k ξ‖‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun ξ ↦ ?_
    rw [periodicXsbWeight_apply, ENNReal.ofReal_mul (scaledFreqWeight_nonneg L s k), mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      Real.eNorm_of_nonneg (mul_nonneg (japBracket_rpow_nonneg _ _) (norm_nonneg _)),
      ENNReal.ofReal_mul (japBracket_rpow_nonneg _ _), ofReal_norm]
  rw [hfactor] at hk
  have hsf : ENNReal.ofReal (scaledFreqWeight L s k) ^ (2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (scaledFreqWeight_pos L s k)) ENNReal.ofReal_ne_top).ne'
  exact lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    fun htop ↦ hk (by rw [htop, ENNReal.mul_top hsf]))

private theorem integrable_sincIntervalKernel_mul_fourier {α L s T : ℝ}
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (u : PeriodicXsb α L s (1 / 2)) (k : ℤ) (τ : ℝ) :
    Integrable (fun ξ : ℝ ↦ sincIntervalKernel T (τ - ξ) * u.fourier k ξ) volume := by
  have hφ : MemLp (fun ξ : ℝ ↦ 4 * (japBracket (τ - ξ))⁻¹) 2 volume := by
    have hcont : Continuous (fun ξ : ℝ ↦ 4 * (japBracket (τ - ξ))⁻¹) :=
      continuous_const.mul ((continuous_japBracket.comp (continuous_const.sub continuous_id)).inv₀
        fun _ ↦ (japBracket_pos _).ne')
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    refine ((integrable_absBracket_rpow_neg (p := 2) (by norm_num) τ).const_mul 32).mono'
      (hcont.pow 2).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, inv_pow]
    have hsq : absBracket (ξ - τ) ^ 2 ≤ 2 * japBracket (τ - ξ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (absBracket_nonneg _)
        (absBracket_le_sqrt_two_mul_japBracket (τ - ξ)) 2
      rwa [mul_pow, Real.sq_sqrt zero_le_two, absBracket_sub_comm] at h2
    have h3 := inv_anti₀ (pow_pos (absBracket_pos _) 2) hsq
    rw [mul_inv] at h3
    rw [Real.rpow_neg (absBracket_nonneg _), Real.rpow_two]; linarith
  refine (hφ.integrable_mul (memLp_two_japBracket_mul_norm_fourier u k)).mono'
    (((continuous_sincIntervalKernel T).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (u.aestronglyMeasurable_fourier k)) (.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.mul_apply]; rw [norm_mul]
  have h1 : 1 ≤ japBracket (airyMod α L k ξ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (one_le_japBracket _) (by norm_num)
  calc ‖sincIntervalKernel T (τ - ξ)‖ * ‖u.fourier k ξ‖
      ≤ (4 / japBracket (τ - ξ)) * ‖u.fourier k ξ‖ :=
        mul_le_mul_of_nonneg_right (norm_sincIntervalKernel_le hT0 hT1 (τ - ξ)) (norm_nonneg _)
    _ = (4 * (japBracket (τ - ξ))⁻¹) * (1 * ‖u.fourier k ξ‖) := by ring
    _ ≤ (4 * (japBracket (τ - ξ))⁻¹) *
          (japBracket (airyMod α L k ξ) ^ (1 / 2 : ℝ) * ‖u.fourier k ξ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (mul_nonneg zero_le_four (inv_nonneg.2 (japBracket_nonneg _)))

private def cutoffIndicatorRaw (T : ℝ) (u : ℤ → ℝ → ℂ) (k : ℤ) (τ : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, sincIntervalKernel T (τ - ξ) * u k ξ

private theorem aestronglyMeasurable_cutoffIndicatorRaw {α L s : ℝ} (T : ℝ)
    (u : PeriodicXsb α L s (1 / 2)) (k : ℤ) :
    AEStronglyMeasurable (cutoffIndicatorRaw T u.fourier k) volume :=
  (((continuous_sincIntervalKernel T).comp
    (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
    (u.aestronglyMeasurable_fourier k).comp_snd).integral_prod_right'.const_mul _

private theorem exists_periodicXsbENorm_cutoffIndicatorRaw_le {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α L s T : ℝ), 0 ≤ T → T ≤ 1 →
      ∀ u : PeriodicXsb α L s (1 / 2),
        periodicXsbENorm α L s b (cutoffIndicatorRaw T u.fourier) ≤
          ENNReal.ofReal C * periodicXsbENorm α L s (1 / 2) u.fourier := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_bracket_schur_const hb0 hb
  refine ⟨(2 * Real.pi)⁻¹ * 4 * C₀, by positivity, fun α L s T hT0 hT1 u ↦ ?_⟩
  have hmode (k : ℤ) :
      ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
          ‖cutoffIndicatorRaw T u.fourier k τ‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (((2 * Real.pi)⁻¹ * 4 * C₀) ^ 2) *
          ∫⁻ ξ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k ξ) *
            ‖u.fourier k ξ‖ₑ) ^ (2 : ℝ) := by
    let g : ℝ → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k ξ) * ‖u.fourier k ξ‖ₑ
    have hg : AEMeasurable g volume :=
      (ENNReal.measurable_ofReal.comp
        (continuous_periodicXsbWeight α L s (1 / 2) k).measurable).aemeasurable.mul
        (u.aestronglyMeasurable_fourier k).eNorm
    have hpt (τ : ℝ) :
        ENNReal.ofReal (periodicXsbWeight α L s b k τ) * ‖cutoffIndicatorRaw T u.fourier k τ‖ₑ ≤
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * 4) *
            ∫⁻ ξ : ℝ, ENNReal.ofReal (japBracket (τ - α * scaledFreq L k ^ 3) ^ b *
              (japBracket (τ - ξ))⁻¹ *
              japBracket (ξ - α * scaledFreq L k ^ 3) ^ (-(1 / 2 : ℝ))) * g ξ := by
      dsimp only [cutoffIndicatorRaw]
      rw [eNorm_mul, ← ofReal_norm (((2 * Real.pi)⁻¹ : ℝ) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
      calc ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
            (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ‖∫ ξ : ℝ, sincIntervalKernel T (τ - ξ) * u.fourier k ξ‖ₑ)
          ≤ ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
              (ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ ξ : ℝ, ‖sincIntervalKernel T (τ - ξ) * u.fourier k ξ‖ₑ) := by
            gcongr; exact eNorm_integral_le_lintegral_eNorm _
        _ = ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ ξ : ℝ, ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
                ‖sincIntervalKernel T (τ - ξ)‖ₑ * ‖u.fourier k ξ‖ₑ := by
            rw [← mul_assoc, mul_comm (ENNReal.ofReal (periodicXsbWeight α L s b k τ)),
              mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; exact lintegral_congr fun ξ ↦ by rw [eNorm_mul, mul_assoc]
        _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ ξ : ℝ, ENNReal.ofReal 4 *
                (ENNReal.ofReal (japBracket (τ - α * scaledFreq L k ^ 3) ^ b *
                  (japBracket (τ - ξ))⁻¹ *
                  japBracket (ξ - α * scaledFreq L k ^ 3) ^ (-(1 / 2 : ℝ))) * g ξ) := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono fun ξ ↦ ?_) zero_le
            have hker : ‖sincIntervalKernel T (τ - ξ)‖ₑ ≤
                ENNReal.ofReal (4 * (japBracket (τ - ξ))⁻¹) := by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal
                (by simpa only [div_eq_mul_inv] using norm_sincIntervalKernel_le hT0 hT1 (τ - ξ))
            have hle1 : ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
                ‖sincIntervalKernel T (τ - ξ)‖ₑ * ‖u.fourier k ξ‖ₑ ≤
                ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
                  ENNReal.ofReal (4 * (japBracket (τ - ξ))⁻¹) * ‖u.fourier k ξ‖ₑ := by gcongr
            refine hle1.trans_eq ?_
            dsimp only [g]
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (periodicXsbWeight_nonneg ..),
              ← ENNReal.ofReal_mul zero_le_four, ← ENNReal.ofReal_mul
                (mul_nonneg zero_le_four (mul_nonneg (mul_nonneg (japBracket_rpow_nonneg _ _)
                  (inv_nonneg.2 (japBracket_nonneg _))) (japBracket_rpow_nonneg _ _)))]
            congr 2; simp only [periodicXsbWeight_apply, airyMod_apply]
            have hinv : japBracket (ξ - α * scaledFreq L k ^ 3) ^ (-(1 / 2 : ℝ)) *
                japBracket (ξ - α * scaledFreq L k ^ 3) ^ (1 / 2 : ℝ) = 1 := by
              rw [← Real.rpow_add (japBracket_pos _), neg_add_cancel, Real.rpow_zero]
            linear_combination -4 * scaledFreqWeight L s k *
              japBracket (τ - α * scaledFreq L k ^ 3) ^ b * (japBracket (τ - ξ))⁻¹ * hinv
        _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * 4) *
              ∫⁻ ξ : ℝ, ENNReal.ofReal (japBracket (τ - α * scaledFreq L k ^ 3) ^ b *
                (japBracket (τ - ξ))⁻¹ *
                japBracket (ξ - α * scaledFreq L k ^ 3) ^ (-(1 / 2 : ℝ))) * g ξ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
    have hsq_const : ENNReal.ofReal ((2 * Real.pi)⁻¹ * 4) ^ (2 : ℝ) * ENNReal.ofReal (C₀ ^ 2) =
        ENNReal.ofReal (((2 * Real.pi)⁻¹ * 4 * C₀) ^ 2) := by
      rw [ofReal_rpow_two (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    calc ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
            ‖cutoffIndicatorRaw T u.fourier k τ‖ₑ) ^ (2 : ℝ)
        ≤ ∫⁻ τ : ℝ, (ENNReal.ofReal ((2 * Real.pi)⁻¹ * 4) *
            ∫⁻ ξ : ℝ, ENNReal.ofReal (japBracket (τ - α * scaledFreq L k ^ 3) ^ b *
              (japBracket (τ - ξ))⁻¹ *
              japBracket (ξ - α * scaledFreq L k ^ 3) ^ (-(1 / 2 : ℝ))) * g ξ) ^ (2 : ℝ) :=
          lintegral_mono fun τ ↦ ENNReal.rpow_le_rpow (hpt τ) (by norm_num)
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * 4) ^ (2 : ℝ) *
            ∫⁻ τ : ℝ, (∫⁻ ξ : ℝ, ENNReal.ofReal (japBracket (τ - α * scaledFreq L k ^ 3) ^ b *
              (japBracket (τ - ξ))⁻¹ *
              japBracket (ξ - α * scaledFreq L k ^ 3) ^ (-(1 / 2 : ℝ))) * g ξ) ^ (2 : ℝ) := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
            ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * 4) ^ (2 : ℝ) *
            (ENNReal.ofReal (C₀ ^ 2) * ∫⁻ ξ : ℝ, g ξ ^ (2 : ℝ)) := by
          gcongr; exact hC₀ (α * scaledFreq L k ^ 3) g hg
      _ = ENNReal.ofReal (((2 * Real.pi)⁻¹ * 4 * C₀) ^ 2) * ∫⁻ ξ : ℝ, g ξ ^ (2 : ℝ) := by
          rw [← mul_assoc, hsq_const]
  rw [periodicXsbENorm_def, periodicXsbENorm_def]
  have htsum :
      ∑' k : ℤ, ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
          ‖cutoffIndicatorRaw T u.fourier k τ‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (((2 * Real.pi)⁻¹ * 4 * C₀) ^ 2) *
          ∑' k : ℤ, ∫⁻ ξ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k ξ) *
            ‖u.fourier k ξ‖ₑ) ^ (2 : ℝ) := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hmode
  calc (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
          ∑' k : ℤ, ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b k τ) *
            ‖cutoffIndicatorRaw T u.fourier k τ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
          (ENNReal.ofReal (((2 * Real.pi)⁻¹ * 4 * C₀) ^ 2) *
            ∑' k : ℤ, ∫⁻ ξ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k ξ) *
              ‖u.fourier k ξ‖ₑ) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by gcongr
    _ = ENNReal.ofReal (((2 * Real.pi)⁻¹ * 4 * C₀) ^ 2) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
            ∑' k : ℤ, ∫⁻ ξ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k ξ) *
              ‖u.fourier k ξ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * 4 * C₀) *
          (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
            ∑' k : ℤ, ∫⁻ ξ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k ξ) *
              ‖u.fourier k ξ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ofReal_rpow_two (by positivity), ← ENNReal.rpow_mul]; norm_num

private def cutoffIndicatorConst {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) : ℝ :=
  (exists_periodicXsbENorm_cutoffIndicatorRaw_le hb0 hb).choose

private theorem cutoffIndicatorConst_pos {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    0 < cutoffIndicatorConst hb0 hb :=
  (exists_periodicXsbENorm_cutoffIndicatorRaw_le hb0 hb).choose_spec.1

private theorem periodicXsbENorm_cutoffIndicatorRaw_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (α L s T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (u : PeriodicXsb α L s (1 / 2)) :
    periodicXsbENorm α L s b (cutoffIndicatorRaw T u.fourier) ≤
      ENNReal.ofReal (cutoffIndicatorConst hb0 hb) * periodicXsbENorm α L s (1 / 2) u.fourier :=
  (exists_periodicXsbENorm_cutoffIndicatorRaw_le hb0 hb).choose_spec.2 α L s T hT0 hT1 u

private theorem periodicXsbENorm_cutoffIndicatorRaw_ne_top {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (α L s T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (u : PeriodicXsb α L s (1 / 2)) :
    periodicXsbENorm α L s b (cutoffIndicatorRaw T u.fourier) ≠ ⊤ := by
  have hle := periodicXsbENorm_cutoffIndicatorRaw_le hb0 hb α L s T hT0 hT1 u
  rw [PeriodicXsb.periodicXsbENorm_fourier] at hle
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle

/-- Sharp time-indicator cutoff
$\mathbf{1}_{[0, T]} : X^{s, 1/2}_{\alpha, L} \to X^{s, b}_{\alpha, L}$ for $0 \le b < 1/2$ and
$0 < T \le 1$, realized via Fourier-side convolution with $\widehat{\mathbf{1}_{[0, T]}}$. -/
def cutoffIndicatorIntervalCLM (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (T : ℝ) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    PeriodicXsb α L s (1 / 2) →L[ℂ] PeriodicXsb α L s b :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ PeriodicXsb.ofFun (cutoffIndicatorRaw T u.fourier)
        (aestronglyMeasurable_cutoffIndicatorRaw T u)
        (periodicXsbENorm_cutoffIndicatorRaw_ne_top hb0 hb α L s T hT0.le hT1 u)
      map_add' := fun u v ↦ PeriodicXsb.ext_fourier fun k ↦ by
        filter_upwards [PeriodicXsb.fourier_ofFun _ _ _ k,
          PeriodicXsb.fourier_add
            (PeriodicXsb.ofFun (cutoffIndicatorRaw T u.fourier)
              (aestronglyMeasurable_cutoffIndicatorRaw T u)
              (periodicXsbENorm_cutoffIndicatorRaw_ne_top hb0 hb α L s T hT0.le hT1 u))
            (PeriodicXsb.ofFun (cutoffIndicatorRaw T v.fourier)
              (aestronglyMeasurable_cutoffIndicatorRaw T v)
              (periodicXsbENorm_cutoffIndicatorRaw_ne_top hb0 hb α L s T hT0.le hT1 v)) k,
          PeriodicXsb.fourier_ofFun (cutoffIndicatorRaw T u.fourier) _ _ k,
          PeriodicXsb.fourier_ofFun (cutoffIndicatorRaw T v.fourier) _ _ k] with τ h1 h2 h3 h4
        rw [h1, h2, h3, h4]; dsimp only [cutoffIndicatorRaw]
        have hcongr : (fun ξ : ℝ ↦ sincIntervalKernel T (τ - ξ) * (u + v).fourier k ξ) =ᵐ[volume]
            fun ξ : ℝ ↦ sincIntervalKernel T (τ - ξ) * u.fourier k ξ +
              sincIntervalKernel T (τ - ξ) * v.fourier k ξ :=
          (PeriodicXsb.fourier_add u v k).mono fun ξ hξ ↦ by
            change sincIntervalKernel T (τ - ξ) * (u + v).fourier k ξ = _; rw [hξ, mul_add]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_sincIntervalKernel_mul_fourier hT0.le hT1 u k τ)
            (integrable_sincIntervalKernel_mul_fourier hT0.le hT1 v k τ), mul_add]
      map_smul' := fun c u ↦ PeriodicXsb.ext_fourier fun k ↦ by
        filter_upwards [PeriodicXsb.fourier_ofFun _ _ _ k,
          PeriodicXsb.fourier_smul c
            (PeriodicXsb.ofFun (cutoffIndicatorRaw T u.fourier)
              (aestronglyMeasurable_cutoffIndicatorRaw T u)
              (periodicXsbENorm_cutoffIndicatorRaw_ne_top hb0 hb α L s T hT0.le hT1 u)) k,
          PeriodicXsb.fourier_ofFun (cutoffIndicatorRaw T u.fourier) _ _ k] with τ h1 h2 h3
        rw [RingHom.id_apply, h1, h2, h3]; dsimp only [cutoffIndicatorRaw]
        have hcongr : (fun ξ : ℝ ↦ sincIntervalKernel T (τ - ξ) * (c • u).fourier k ξ) =ᵐ[volume]
            fun ξ : ℝ ↦ c * (sincIntervalKernel T (τ - ξ) * u.fourier k ξ) :=
          (PeriodicXsb.fourier_smul c u k).mono fun ξ hξ ↦ by
            change sincIntervalKernel T (τ - ξ) * (c • u).fourier k ξ = _; rw [hξ]; ring
        rw [integral_congr_ae hcongr, integral_const_mul]; ring }
    (cutoffIndicatorConst hb0 hb) fun u ↦ by
      change ‖PeriodicXsb.ofFun (cutoffIndicatorRaw T u.fourier)
        (aestronglyMeasurable_cutoffIndicatorRaw T u)
        (periodicXsbENorm_cutoffIndicatorRaw_ne_top hb0 hb α L s T hT0.le hT1 u)‖ ≤
        cutoffIndicatorConst hb0 hb * ‖u‖
      rw [PeriodicXsb.norm_ofFun]
      have hle := periodicXsbENorm_cutoffIndicatorRaw_le hb0 hb α L s T hT0.le hT1 u
      rw [PeriodicXsb.periodicXsbENorm_fourier,
        ← ENNReal.ofReal_mul (cutoffIndicatorConst_pos hb0 hb).le] at hle
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (cutoffIndicatorConst_pos hb0 hb).le (norm_nonneg u)))

/-- Sharp unit-interval cutoff
$\mathbf{1}_{[0, 1]} : X^{s, 1/2}_{\alpha, L} \to X^{s, b}_{\alpha, L}$ for $0 \le b < 1/2$. -/
def cutoffIndicatorCLM (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    PeriodicXsb α L s (1 / 2) →L[ℂ] PeriodicXsb α L s b :=
  cutoffIndicatorIntervalCLM α L s b hb0 hb 1 zero_lt_one le_rfl

/-- Definition of `cutoffIndicatorCLM` as `cutoffIndicatorIntervalCLM` at $T = 1$. -/
theorem cutoffIndicatorCLM_def (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    cutoffIndicatorCLM α L s b hb0 hb =
      cutoffIndicatorIntervalCLM α L s b hb0 hb 1 zero_lt_one le_rfl := by rfl

/-- Universal norm bound for `cutoffIndicatorIntervalCLM`: the constant depends only on $b$ and is
uniform across all $(\alpha, L, s) \in \mathbb{R}^3$ and $T \in (0, 1]$. -/
theorem exists_cutoffIndicatorInterval_bound {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α L s T : ℝ) (hT0 : 0 < T) (hT1 : T ≤ 1)
      (u : PeriodicXsb α L s (1 / 2)),
      ‖cutoffIndicatorIntervalCLM α L s b hb0 hb T hT0 hT1 u‖ ≤ C * ‖u‖ :=
  ⟨cutoffIndicatorConst hb0 hb, cutoffIndicatorConst_pos hb0 hb,
    fun _ _ _ _ _ _ u ↦ (ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (cutoffIndicatorConst_pos hb0 hb).le _)
        (norm_nonneg u))⟩

/-- Universal norm bound for `cutoffIndicatorCLM` independent of $(\alpha, L, s)$. -/
theorem exists_cutoffIndicator_bound {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α L s : ℝ) (u : PeriodicXsb α L s (1 / 2)),
      ‖cutoffIndicatorCLM α L s b hb0 hb u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_cutoffIndicatorInterval_bound hb0 hb
  exact ⟨C, hC_pos, fun α L s u ↦ hC α L s 1 zero_lt_one le_rfl u⟩

/-- Fourier-side convolution formula for `cutoffIndicatorIntervalCLM`. -/
theorem fourier_cutoffIndicatorIntervalCLM_eq (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (T : ℝ) (hT0 : 0 < T) (hT1 : T ≤ 1) (u : PeriodicXsb α L s (1 / 2)) (k : ℤ) :
    (cutoffIndicatorIntervalCLM α L s b hb0 hb T hT0 hT1 u).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ ξ : ℝ, sincIntervalKernel T (τ - ξ) * u.fourier k ξ :=
  PeriodicXsb.fourier_ofFun ..

/-- Fourier-side convolution formula for `cutoffIndicatorCLM`. -/
theorem fourier_cutoffIndicatorCLM_eq (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (u : PeriodicXsb α L s (1 / 2)) (k : ℤ) :
    (cutoffIndicatorCLM α L s b hb0 hb u).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ ξ : ℝ, sincKernel (τ - ξ) * u.fourier k ξ :=
  fourier_cutoffIndicatorIntervalCLM_eq α L s b hb0 hb 1 zero_lt_one le_rfl u k

/-- Spatial zero-mean preservation under `cutoffIndicatorIntervalCLM`. -/
theorem hasZeroMean_cutoffIndicatorIntervalCLM {α L s b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) {u : PeriodicXsb α L s (1 / 2)} (hu : u.HasZeroMean) :
    (cutoffIndicatorIntervalCLM α L s b hb0 hb T hT0 hT1 u).HasZeroMean := by
  rw [PeriodicXsb.hasZeroMean_iff] at hu ⊢
  refine (fourier_cutoffIndicatorIntervalCLM_eq α L s b hb0 hb T hT0 hT1 u 0).trans
    (.of_forall fun τ ↦ ?_)
  have hz : (fun ξ : ℝ ↦ sincIntervalKernel T (τ - ξ) * u.fourier 0 ξ) =ᵐ[volume] fun _ ↦ 0 :=
    hu.mono fun ξ hξ ↦ by
      change sincIntervalKernel T (τ - ξ) * u.fourier 0 ξ = 0
      rw [hξ, Pi.zero_apply, mul_zero]
  change ((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, sincIntervalKernel T (τ - ξ) * u.fourier 0 ξ = 0
  rw [integral_congr_ae hz, integral_zero, mul_zero]

/-- Spatial zero-mean preservation under `cutoffIndicatorCLM`. -/
theorem hasZeroMean_cutoffIndicatorCLM {α L s b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    {u : PeriodicXsb α L s (1 / 2)} (hu : u.HasZeroMean) :
    (cutoffIndicatorCLM α L s b hb0 hb u).HasZeroMean :=
  hasZeroMean_cutoffIndicatorIntervalCLM hb0 hb zero_lt_one le_rfl hu

/-- Reality preservation under `cutoffIndicatorIntervalCLM`. -/
theorem isRealValued_cutoffIndicatorIntervalCLM {α L s b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) {u : PeriodicXsb α L s (1 / 2)} (hu : u.IsRealValued) :
    (cutoffIndicatorIntervalCLM α L s b hb0 hb T hT0 hT1 u).IsRealValued := by
  rw [PeriodicXsb.isRealValued_iff] at hu ⊢
  intro k
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (fourier_cutoffIndicatorIntervalCLM_eq α L s b hb0 hb T hT0 hT1 u (-k))
  filter_upwards [hneg, fourier_cutoffIndicatorIntervalCLM_eq α L s b hb0 hb T hT0 hT1 u k]
    with τ hτ1 hτ2
  rw [hτ1, hτ2, star_mul', Complex.star_def, Complex.conj_ofReal, ← integral_neg_eq_self]
  congr 1; rw [← integral_conj]
  refine integral_congr_ae ((hu k).mono fun ξ hξ ↦ ?_)
  dsimp only at hξ
  change sincIntervalKernel T (-τ - -ξ) * u.fourier (-k) (-ξ) =
    (starRingEnd ℂ) (sincIntervalKernel T (τ - ξ) * u.fourier k ξ)
  rw [show -τ - -ξ = -(τ - ξ) by ring, sincIntervalKernel_neg, hξ, Complex.star_def, map_mul]

/-- Reality preservation under `cutoffIndicatorCLM`. -/
theorem isRealValued_cutoffIndicatorCLM {α L s b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    {u : PeriodicXsb α L s (1 / 2)} (hu : u.IsRealValued) :
    (cutoffIndicatorCLM α L s b hb0 hb u).IsRealValued :=
  isRealValued_cutoffIndicatorIntervalCLM hb0 hb zero_lt_one le_rfl hu

/-- Time-slice integral identity for `u : PeriodicY α L s`: the Fourier transform of
$\mathbf{1}_{[0, T]} u$ equals $\int_0^T e^{-i t \tau} \widehat{u(t)}(k)\,dt$ a.e. -/
theorem fourier_cutoffIndicatorIntervalCLM_eq_integral_evalTimeAt
    (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2) (T : ℝ) (hT0 : 0 < T) (hT1 : T ≤ 1)
    (u : PeriodicY α L s) (k : ℤ) :
    (cutoffIndicatorIntervalCLM α L s b hb0 hb T hT0 hT1 u.toXsb).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ ∫ t in Set.Icc (0 : ℝ) T,
        Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ)) * (u.evalTimeAt t).coeff k := by
  refine (fourier_cutoffIndicatorIntervalCLM_eq α L s b hb0 hb T hT0 hT1 u.toXsb k).trans
    (.of_forall fun τ ↦ ?_)
  dsimp only
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → ℝ → ℂ := fun ξ t ↦
    Complex.exp (-Complex.I * (t : ℂ) * ((τ - ξ : ℝ) : ℂ)) * u.fourier k ξ
  have hjoint : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        (volume.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (p.2 : ℂ) * ((τ - p.1 : ℝ) : ℂ))).aestronglyMeasurable.mul
        (u.toXsb.aestronglyMeasurable_fourier k).comp_fst
    have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖u.fourier k p.1‖ * (1 : ℝ))
        (volume.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
      (u.integrable_fourier k).norm.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, F]; rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul, mul_one]
  have hlhs : ∫ ξ : ℝ, sincIntervalKernel T (τ - ξ) * u.fourier k ξ =
      ∫ ξ : ℝ, ∫ t in Set.Icc (0 : ℝ) T, F ξ t :=
    integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only [F]; rw [sincIntervalKernel_apply, ← integral_mul_const])
  change ((2 * Real.pi)⁻¹ : ℝ) * ∫ ξ : ℝ, sincIntervalKernel T (τ - ξ) * u.fourier k ξ = _
  rw [hlhs, integral_integral_swap hjoint, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [PeriodicY.coeff_evalTimeAt]
  have hfactor (ξ : ℝ) : F ξ t = Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ)) *
      (Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * u.fourier k ξ) := by
    dsimp only [F]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hfactor]; rw [integral_const_mul]; ring

/-- Time-slice integral identity for `cutoffIndicatorCLM` on `PeriodicY α L s`. -/
theorem fourier_cutoffIndicatorCLM_eq_integral_evalTimeAt
    (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2) (u : PeriodicY α L s) (k : ℤ) :
    (cutoffIndicatorCLM α L s b hb0 hb u.toXsb).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ)) * (u.evalTimeAt t).coeff k :=
  fourier_cutoffIndicatorIntervalCLM_eq_integral_evalTimeAt α L s b hb0 hb 1 zero_lt_one le_rfl u k

/-- Congruence of `cutoffIndicatorIntervalCLM` under time-slice equality on $[0, T]$. -/
theorem cutoffIndicatorIntervalCLM_congr_evalTimeAt
    (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2) (T : ℝ) (hT0 : 0 < T) (hT1 : T ≤ 1)
    {u v : PeriodicY α L s} (h : ∀ t ∈ Set.Icc (0 : ℝ) T, u.evalTimeAt t = v.evalTimeAt t) :
    cutoffIndicatorIntervalCLM α L s b hb0 hb T hT0 hT1 u.toXsb =
      cutoffIndicatorIntervalCLM α L s b hb0 hb T hT0 hT1 v.toXsb := by
  refine PeriodicXsb.ext_fourier fun k ↦
    (fourier_cutoffIndicatorIntervalCLM_eq_integral_evalTimeAt
      α L s b hb0 hb T hT0 hT1 u k).trans ?_
  refine (EventuallyEq.of_eq (funext fun τ ↦ setIntegral_congr_fun measurableSet_Icc
    fun t ht ↦ by rw [h t ht])).trans ?_
  exact (fourier_cutoffIndicatorIntervalCLM_eq_integral_evalTimeAt
    α L s b hb0 hb T hT0 hT1 v k).symm

/-! ### Non-vacuity witness -/

private def cutoffWitnessFun (k : ℤ) (τ : ℝ) : ℂ := if k = 0 ∧ |τ| ≤ 1 then 1 else 0

private theorem aestronglyMeasurable_cutoffWitnessFun (k : ℤ) :
    AEStronglyMeasurable (cutoffWitnessFun k) volume := by
  by_cases hk : k = 0
  · subst hk
    exact (AEStronglyMeasurable.indicator (f := fun _ : ℝ ↦ (1 : ℂ)) (s := Set.Icc (-1 : ℝ) 1)
      aestronglyMeasurable_const measurableSet_Icc).congr (.of_forall fun τ ↦ by
        simp [cutoffWitnessFun, Set.indicator_apply, abs_le])
  · exact (aestronglyMeasurable_const (b := (0 : ℂ))).congr
      (.of_forall fun τ ↦ by simp [cutoffWitnessFun, hk])

private theorem periodicYENorm_cutoffWitnessFun_ne_top (α L s : ℝ) :
    periodicYENorm α L s cutoffWitnessFun ≠ ⊤ := by
  rw [periodicYENorm_def]; refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · rw [periodicXsbENorm_def]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    rw [tsum_eq_single (0 : ℤ) fun k hk ↦ by simp [cutoffWitnessFun, hk]]
    have hint : IntegrableOn (fun τ : ℝ ↦ (periodicXsbWeight α L s (1 / 2) 0 τ) ^ 2)
        (Set.Icc (-1 : ℝ) 1) volume :=
      ((continuous_periodicXsbWeight α L s (1 / 2) 0).pow 2).integrableOn_Icc
    have hle : ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) 0 τ) *
          ‖cutoffWitnessFun 0 τ‖ₑ) ^ (2 : ℝ) ≤
        ∫⁻ τ in Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal ((periodicXsbWeight α L s (1 / 2) 0 τ) ^ 2) := by
      rw [← lintegral_indicator measurableSet_Icc]; refine lintegral_mono fun τ ↦ ?_
      by_cases hτ : |τ| ≤ 1
      · simp only [cutoffWitnessFun, hτ, and_self, ↓reduceIte, eNorm_one, mul_one,
          Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hτ))]
        rw [ofReal_rpow_two (periodicXsbWeight_nonneg ..)]
      · simp [cutoffWitnessFun, hτ]
    exact ne_top_of_le_ne_top (by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_ne_top) hle
  · rw [periodicL2L1ENorm_def]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    rw [tsum_eq_single (0 : ℤ) fun k hk ↦ by simp [cutoffWitnessFun, hk]]
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    have hle : ∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s 0 * 1) * ‖cutoffWitnessFun 0 τ‖ₑ ≤
        ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (scaledFreqWeight L s 0) := by
      rw [← lintegral_indicator measurableSet_Icc]; refine lintegral_mono fun τ ↦ ?_
      by_cases hτ : |τ| ≤ 1
      · simp [cutoffWitnessFun, hτ, Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hτ))]
      · simp [cutoffWitnessFun, hτ]
    exact ne_top_of_le_ne_top (by
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle

private def cutoffWitnessY (α L s : ℝ) : PeriodicY α L s :=
  PeriodicY.ofFun cutoffWitnessFun aestronglyMeasurable_cutoffWitnessFun
    (periodicYENorm_cutoffWitnessFun_ne_top α L s)

private theorem coeff_zero_cutoffWitnessY (α L s t : ℝ) :
    ((cutoffWitnessY α L s).evalTimeAt t).coeff 0 =
      ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ τ in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) := by
  rw [PeriodicY.coeff_evalTimeAt, ← integral_indicator measurableSet_Icc]
  congr 1; refine integral_congr_ae ?_
  refine (PeriodicY.fourier_ofFun cutoffWitnessFun aestronglyMeasurable_cutoffWitnessFun
    (periodicYENorm_cutoffWitnessFun_ne_top α L s) 0).mono fun τ hτ ↦ ?_
  change Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * (cutoffWitnessY α L s).fourier 0 τ = _
  dsimp only [cutoffWitnessY]; rw [hτ]
  by_cases h : |τ| ≤ 1
  · simp [cutoffWitnessFun, h, Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 h))]
  · have hnot : τ ∉ Set.Icc (-1 : ℝ) 1 := fun hm ↦ h (abs_le.2 hm)
    simp [cutoffWitnessFun, h, Set.indicator_of_notMem hnot]

private theorem re_coeff_cutoffWitnessY_ge (α L s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.cos 1 / Real.pi ≤ (((cutoffWitnessY α L s).evalTimeAt t).coeff 0).re := by
  rw [coeff_zero_cutoffWitnessY, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hint : IntegrableOn (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)))
      (Set.Icc (-1 : ℝ) 1) volume :=
    (by fun_prop : Continuous fun τ : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).integrableOn_Icc
  have hre : (∫ τ in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).re =
      ∫ τ in Set.Icc (-1 : ℝ) 1, Real.cos (t * τ) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ ?_
    change (Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).re = Real.cos (t * τ)
    rw [show Complex.I * (t : ℂ) * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hlow : 2 * Real.cos 1 ≤ ∫ τ in Set.Icc (-1 : ℝ) 1, Real.cos (t * τ) := by
    have hconst : 2 * Real.cos 1 = ∫ _ in Set.Icc (-1 : ℝ) 1, Real.cos 1 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_neg_eq_add,
        show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.toReal_ofReal zero_le_two, smul_eq_mul]
    rw [hconst]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (by fun_prop : Continuous fun τ : ℝ ↦ Real.cos (t * τ)).integrableOn_Icc measurableSet_Icc
      fun τ hτ ↦ ?_
    have habs : |t * τ| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (abs_le.2 hτ) (abs_nonneg τ) zero_le_one).trans_eq (one_mul 1)
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [← Real.cos_abs (t * τ)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans hpi⟩ ⟨zero_le_one, hpi⟩ habs
  calc Real.cos 1 / Real.pi = (2 * Real.pi)⁻¹ * (2 * Real.cos 1) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * ∫ τ in Set.Icc (-1 : ℝ) 1, Real.cos (t * τ) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Positive non-vacuity witness for `cutoffIndicatorIntervalCLM`. -/
theorem exists_cutoffIndicatorIntervalCLM_ne_zero (α L s b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (T : ℝ) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    ∃ u : PeriodicXsb α L s (1 / 2),
      cutoffIndicatorIntervalCLM α L s b hb0 hb T hT0 hT1 u ≠ 0 := by
  refine ⟨(cutoffWitnessY α L s).toXsb, fun h0 ↦ ?_⟩
  let g : ℝ → ℂ := fun τ ↦ ∫ t in Set.Icc (0 : ℝ) T,
    Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ)) * ((cutoffWitnessY α L s).evalTimeAt t).coeff 0
  have hae : g =ᵐ[volume] (0 : ℝ → ℂ) :=
    (fourier_cutoffIndicatorIntervalCLM_eq_integral_evalTimeAt
      α L s b hb0 hb T hT0 hT1 (cutoffWitnessY α L s) 0).symm.trans
      (by rw [h0]; exact PeriodicXsb.fourier_zero 0)
  have hcoeff_cont : Continuous (fun t : ℝ ↦ ((cutoffWitnessY α L s).evalTimeAt t).coeff 0) := by
    simp_rw [coeff_zero_cutoffWitnessY]
    refine continuous_const.mul (continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
      (fun t ↦ (by fun_prop : Continuous fun τ : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).aestronglyMeasurable)
      (fun t ↦ .of_forall fun τ ↦ by rw [norm_cexp_I_mul_mul_cutoff])
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (.of_forall fun τ ↦ by fun_prop))
  have hg_cont : Continuous g :=
    continuous_of_dominated (bound := fun t : ℝ ↦ ‖((cutoffWitnessY α L s).evalTimeAt t).coeff 0‖)
      (fun τ ↦ ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (τ : ℂ))).mul hcoeff_cont).aestronglyMeasurable)
      (fun τ ↦ .of_forall fun t ↦ by rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul])
      hcoeff_cont.norm.integrableOn_Icc (.of_forall fun t ↦ by fun_prop)
  have hg0_pos : 0 < (g 0).re := by
    have hg0 : (g 0).re =
        ∫ t in Set.Icc (0 : ℝ) T, (((cutoffWitnessY α L s).evalTimeAt t).coeff 0).re := by
      dsimp only [g]; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hcoeff_cont.integrableOn_Icc]
      rfl
    have hcos_pos : 0 < Real.cos 1 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    refine hg0 ▸ lt_of_lt_of_le (mul_pos hT0 (div_pos hcos_pos Real.pi_pos)) ?_
    rw [show T * (Real.cos 1 / Real.pi) = ∫ _ in Set.Icc (0 : ℝ) T, Real.cos 1 / Real.pi by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hT0.le, smul_eq_mul]]
    exact setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (Complex.continuous_re.comp hcoeff_cont).integrableOn_Icc measurableSet_Icc
      fun t ht ↦ re_coeff_cutoffWitnessY_ge α L s ⟨ht.1, ht.2.trans hT1⟩
  exact ((isOpen_ne_fun hg_cont continuous_const).measure_pos volume
    ⟨0, fun h ↦ by simp [h] at hg0_pos⟩).ne' (measure_mono_null (fun _ h ↦ h) (ae_iff.1 hae))

end CutoffOperator

end MeasureTheory
