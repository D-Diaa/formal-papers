module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hirschman's Strip Density and Complex Strip Interpolation

This module develops the real Hirschman strip kernel density `Real.hirschmanDensity`, its
limiting Cauchy-type density `Real.hirschmanLimitDensity` as `θ → 0⁺`, the approximate-identity
concentration at `θ → 1⁻`, and the scalar Hirschman logarithmic interpolation inequality on the
unit vertical strip `Complex.HadamardThreeLines.verticalStrip 0 1`.

## Main declarations

* `Real.hirschmanDensity`, `Real.hirschmanDensity_def`, `Real.hirschmanDensity_apply`,
  `Real.hirschmanDensity_neg`, `Real.hirschmanDensity_pos`, `Real.hirschmanDensity_nonneg`,
  `Real.continuous_hirschmanDensity`, `Real.integrable_hirschmanDensity`,
  `Real.integral_hirschmanDensity`: the normalized Hirschman kernel density on `ℝ` for
  `θ ∈ Set.Ioo 0 1`.
* `Real.hirschmanLimitDensity`, `Real.hirschmanLimitDensity_def`,
  `Real.hirschmanLimitDensity_apply`, `Real.hirschmanLimitDensity_neg`,
  `Real.hirschmanLimitDensity_pos`, `Real.hirschmanLimitDensity_nonneg`,
  `Real.continuous_hirschmanLimitDensity`, `Real.integrable_hirschmanLimitDensity`,
  `Real.integral_hirschmanLimitDensity`, `Real.hirschmanDensity_le_limit_mul`,
  `Real.tendsto_hirschmanDensity_zero`, `Real.tendsto_integral_hirschmanDensity_mul`,
  `Real.tendsto_integral_hirschmanDensity_mul_of_tendsto`,
  `Real.tendsto_integral_hirschmanDensity_one`: limiting density as `θ → 0⁺`, uniform domination,
  dominated convergence of weighted integrals, and approximate-identity limit as `θ → 1⁻`.
* `Complex.norm_le_exp_hirschman_eps`, `Complex.log_norm_le_hirschman`,
  `Complex.norm_le_exp_hirschman`: scalar Hirschman strip interpolation inequalities for bounded
  holomorphic functions on `Complex.HadamardThreeLines.verticalStrip 0 1`.
-/

public section

open Filter MeasureTheory Set Topology

/-! ### Hirschman strip density and limiting kernel on ℝ -/

namespace Real

/-- The normalized Hirschman strip kernel density at parameter `θ ∈ (0, 1)` and vertical offset
`s : ℝ`, given by `sin (π * θ) / (2 * θ * (cosh (π * s) + cos (π * θ)))`. -/
noncomputable def hirschmanDensity (θ s : ℝ) : ℝ :=
  Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ)))

/-- Definitional formula for `Real.hirschmanDensity`. -/
theorem hirschmanDensity_def :
    hirschmanDensity = fun θ s ↦
      Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ))) := by
  rfl

/-- Pointwise evaluation formula for `Real.hirschmanDensity`. -/
@[simp]
theorem hirschmanDensity_apply (θ s : ℝ) :
    hirschmanDensity θ s =
      Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ))) := by
  rfl

/-- Symmetry of `Real.hirschmanDensity` under negation of the vertical offset `s`. -/
theorem hirschmanDensity_neg (θ s : ℝ) : hirschmanDensity θ (-s) = hirschmanDensity θ s := by
  simp only [hirschmanDensity_apply, mul_neg, Real.cosh_neg]

private lemma neg_one_lt_cos_pi_mul {θ : ℝ} (hθ : θ ∈ Ioo 0 1) : -1 < Real.cos (Real.pi * θ) := by
  have h1 : Real.pi * θ ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le hθ.1.le, mul_le_of_le_one_right Real.pi_pos.le hθ.2.le⟩
  have h2 : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  simpa [Real.cos_pi] using Real.strictAntiOn_cos h1 h2 (mul_lt_of_lt_one_right Real.pi_pos hθ.2)

private lemma cosh_add_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (s : ℝ) :
    0 < Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ) := by
  linarith [Real.one_le_cosh (Real.pi * s), neg_one_lt_cos_pi_mul hθ]

/-- Strict positivity of `Real.hirschmanDensity θ s` for `θ ∈ Set.Ioo 0 1`. -/
theorem hirschmanDensity_pos {θ s : ℝ} (hθ : θ ∈ Ioo 0 1) : 0 < hirschmanDensity θ s := by
  have hsin : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
      (mul_lt_of_lt_one_right Real.pi_pos hθ.2)
  have hden : 0 < 2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ)) :=
    mul_pos (mul_pos two_pos hθ.1) (cosh_add_cos_pos hθ s)
  rw [hirschmanDensity_apply]
  exact div_pos hsin hden

/-- Nonnegativity of `Real.hirschmanDensity θ s` for `θ ∈ Set.Ioo 0 1`. -/
theorem hirschmanDensity_nonneg {θ s : ℝ} (hθ : θ ∈ Ioo 0 1) : 0 ≤ hirschmanDensity θ s :=
  (hirschmanDensity_pos hθ).le

/-- Continuity of `Real.hirschmanDensity θ` on `ℝ` for fixed `θ ∈ Set.Ioo 0 1`. -/
theorem continuous_hirschmanDensity {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Continuous (hirschmanDensity θ) := by
  have hcont : Continuous (fun s ↦ Real.sin (Real.pi * θ) /
      (2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ)))) := by
    refine continuous_const.div ?_ (fun s ↦ ?_)
    · exact continuous_const.mul
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const)
    · exact (mul_pos (mul_pos two_pos hθ.1) (cosh_add_cos_pos hθ s)).ne'
  simpa [hirschmanDensity_def] using hcont

private lemma inv_cosh_pi_le (s : ℝ) :
    (Real.cosh (Real.pi * s))⁻¹ ≤ 2 * Real.exp (-(Real.pi * |s|)) := by
  have h : Real.exp (Real.pi * |s|) ≤ Real.exp (Real.pi * s) + Real.exp (-(Real.pi * s)) := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]; linarith [Real.exp_pos (-(Real.pi * s))]
    · rw [abs_of_nonpos hs, mul_neg]; linarith [Real.exp_pos (Real.pi * s)]
  have hhalf : Real.exp (Real.pi * |s|) ≤ 2 * Real.cosh (Real.pi * s) := by
    rw [Real.cosh_eq]; linarith
  rw [inv_le_iff_one_le_mul₀ (Real.cosh_pos _)]
  calc
    1 = Real.exp (-(Real.pi * |s|)) * Real.exp (Real.pi * |s|) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ Real.exp (-(Real.pi * |s|)) * (2 * Real.cosh (Real.pi * s)) := by gcongr
    _ = 2 * Real.exp (-(Real.pi * |s|)) * Real.cosh (Real.pi * s) := by ring

private lemma integrable_inv_cosh_pi : Integrable (fun s : ℝ ↦ (Real.cosh (Real.pi * s))⁻¹) := by
  refine (TauCeti.integrable_exp_neg_mul_abs Real.pi_pos |>.const_mul 2).mono' ?_ ?_
  · exact (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      (fun s ↦ (Real.cosh_pos _).ne') |>.aestronglyMeasurable
  · filter_upwards with s
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
    exact inv_cosh_pi_le s

private lemma mul_cosh_le_cosh_add (c x : ℝ) (hx : 1 ≤ Real.cosh x) :
    min 1 (1 + c) * Real.cosh x ≤ Real.cosh x + c := by
  rcases le_total 0 c with hc0 | hc0
  · rw [min_eq_left (by linarith)]; linarith
  · rw [min_eq_right (by linarith)]; nlinarith

/-- Integrability of `Real.hirschmanDensity θ` on `ℝ` for `θ ∈ Set.Ioo 0 1`. -/
theorem integrable_hirschmanDensity {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Integrable (hirschmanDensity θ) := by
  set m : ℝ := min 1 (1 + Real.cos (Real.pi * θ))
  have hm : 0 < m := lt_min one_pos (by linarith [neg_one_lt_cos_pi_mul hθ])
  set C : ℝ := Real.sin (Real.pi * θ) / (2 * θ * m)
  refine (integrable_inv_cosh_pi.const_mul C).mono'
    (continuous_hirschmanDensity hθ).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (hirschmanDensity_nonneg hθ), hirschmanDensity_apply]
  have hden : 2 * θ * (m * Real.cosh (Real.pi * s)) ≤
      2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ)) :=
    mul_le_mul_of_nonneg_left
      (mul_cosh_le_cosh_add (Real.cos (Real.pi * θ)) (Real.pi * s) (Real.one_le_cosh _))
      (mul_pos two_pos hθ.1).le
  have hsin : 0 ≤ Real.sin (Real.pi * θ) :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
      (mul_lt_of_lt_one_right Real.pi_pos hθ.2)).le
  calc
    Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ)))
      ≤ Real.sin (Real.pi * θ) / (2 * θ * (m * Real.cosh (Real.pi * s))) :=
        div_le_div_of_nonneg_left hsin (mul_pos (mul_pos two_pos hθ.1)
          (mul_pos hm (Real.cosh_pos _))) hden
    _ = C * (Real.cosh (Real.pi * s))⁻¹ := by simp only [C]; ring

/-- Normalization of `Real.hirschmanDensity θ`: its integral over `ℝ` equals `1` for every
`θ ∈ Set.Ioo 0 1`. -/
theorem integral_hirschmanDensity {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∫ s : ℝ, hirschmanDensity θ s = 1 := by
  set a : ℝ := Real.cos (Real.pi * θ)
  set b : ℝ := Real.sin (Real.pi * θ)
  have hb : 0 < b := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
    (mul_lt_of_lt_one_right Real.pi_pos hθ.2)
  let F : ℝ → ℝ := fun s ↦ (Real.pi * θ)⁻¹ * Real.arctan ((Real.exp (Real.pi * s) + a) / b)
  have hderiv : ∀ s : ℝ, HasDerivAt F (hirschmanDensity θ s) s := by
    intro s
    have h1 : HasDerivAt (fun t ↦ (Real.exp (Real.pi * t) + a) / b)
        ((Real.pi * Real.exp (Real.pi * s)) / b) s := by
      have hexp := (Real.hasDerivAt_exp (Real.pi * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul Real.pi)
      simpa [mul_comm] using (hexp.add_const a).div_const b
    have h3 := ((Real.hasDerivAt_arctan' _).comp s h1).const_mul (Real.pi * θ)⁻¹
    refine h3.congr_deriv ?_
    rw [hirschmanDensity_apply]
    set e : ℝ := Real.exp (Real.pi * s)
    have he : 0 < e := Real.exp_pos _
    have htrig : a ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi * θ)
    have hcosh : Real.cosh (Real.pi * s) = (e + e⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
    have hquad : b ^ 2 + (e + a) ^ 2 = e ^ 2 + 2 * e * a + 1 := by linear_combination htrig
    have hquad_pos : 0 < e ^ 2 + 2 * e * a + 1 := by rw [← hquad]; positivity
    have hden_lhs : (e + e⁻¹) / 2 + a ≠ 0 := by
      rw [← hcosh]; exact (cosh_add_cos_pos hθ s).ne'
    have hL : b / (2 * θ * ((e + e⁻¹) / 2 + a)) =
        (b * e) / (θ * (e ^ 2 + 2 * e * a + 1)) := by
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hθ.1.ne') hden_lhs)
        (mul_ne_zero hθ.1.ne' hquad_pos.ne')]
      field_simp [he.ne']
      ring
    have hR : (Real.pi * θ)⁻¹ * ((1 + ((e + a) / b) ^ 2)⁻¹ * (Real.pi * e / b)) =
        (b * e) / (θ * (e ^ 2 + 2 * e * a + 1)) := by
      have h1 : 1 + ((e + a) / b) ^ 2 = (e ^ 2 + 2 * e * a + 1) / b ^ 2 := by
        rw [← hquad]; field_simp [hb.ne']
      rw [h1]; field_simp [Real.pi_ne_zero, hθ.1.ne', hb.ne', hquad_pos.ne']
    rw [hcosh]
    exact hR.trans hL.symm
  have htop : Tendsto F atTop (𝓝 (1 / (2 * θ))) := by
    have hexp_top : Tendsto (fun s : ℝ ↦ Real.exp (Real.pi * s)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
    have harg_top : Tendsto (fun s : ℝ ↦ (Real.exp (Real.pi * s) + a) / b) atTop atTop :=
      (hexp_top.atTop_add tendsto_const_nhds).atTop_div_const hb
    have harctan_top : Tendsto (fun s : ℝ ↦ Real.arctan ((Real.exp (Real.pi * s) + a) / b))
        atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg_top
    convert harctan_top.const_mul (Real.pi * θ)⁻¹ using 2
    field_simp [Real.pi_ne_zero, hθ.1.ne']
  have hbot : Tendsto F atBot (𝓝 (1 / (2 * θ) - 1)) := by
    have hexp_bot : Tendsto (fun s : ℝ ↦ Real.exp (Real.pi * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
    have harg_bot : Tendsto (fun s : ℝ ↦ (Real.exp (Real.pi * s) + a) / b) atBot (𝓝 (a / b)) := by
      simpa using (hexp_bot.add_const a).div_const b
    have harctan_bot : Tendsto (fun s : ℝ ↦ Real.arctan ((Real.exp (Real.pi * s) + a) / b))
        atBot (𝓝 (Real.arctan (a / b))) :=
      Real.continuous_arctan.continuousAt.tendsto.comp harg_bot
    have harctan_val : Real.arctan (a / b) = Real.pi / 2 - Real.pi * θ := by
      have h1 : -(Real.pi / 2) < Real.pi / 2 - Real.pi * θ := by nlinarith [Real.pi_pos, hθ.2]
      have h2 : Real.pi / 2 - Real.pi * θ < Real.pi / 2 := by nlinarith [Real.pi_pos, hθ.1]
      have htan : Real.tan (Real.pi / 2 - Real.pi * θ) = a / b := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      rw [← htan, Real.arctan_tan h1 h2]
    rw [harctan_val] at harctan_bot
    convert harctan_bot.const_mul (Real.pi * θ)⁻¹ using 2
    field_simp [Real.pi_ne_zero, hθ.1.ne']
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (integrable_hirschmanDensity hθ)
    hbot htop]
  ring

/-- The limiting Hirschman density as `θ → 0⁺`, given by `π / (2 * (cosh (π * s) + 1))`. -/
noncomputable def hirschmanLimitDensity (s : ℝ) : ℝ :=
  Real.pi / (2 * (Real.cosh (Real.pi * s) + 1))

/-- Definitional formula for `Real.hirschmanLimitDensity`. -/
theorem hirschmanLimitDensity_def :
    hirschmanLimitDensity = fun s ↦ Real.pi / (2 * (Real.cosh (Real.pi * s) + 1)) := by
  rfl

/-- Pointwise evaluation formula for `Real.hirschmanLimitDensity`. -/
@[simp]
theorem hirschmanLimitDensity_apply (s : ℝ) :
    hirschmanLimitDensity s = Real.pi / (2 * (Real.cosh (Real.pi * s) + 1)) := by
  rfl

/-- Symmetry of `Real.hirschmanLimitDensity` under negation. -/
theorem hirschmanLimitDensity_neg (s : ℝ) :
    hirschmanLimitDensity (-s) = hirschmanLimitDensity s := by
  simp only [hirschmanLimitDensity_apply, mul_neg, Real.cosh_neg]

/-- Strict positivity of `Real.hirschmanLimitDensity`. -/
theorem hirschmanLimitDensity_pos (s : ℝ) : 0 < hirschmanLimitDensity s := by
  rw [hirschmanLimitDensity_apply]
  exact div_pos Real.pi_pos (by linarith [Real.one_le_cosh (Real.pi * s)])

/-- Nonnegativity of `Real.hirschmanLimitDensity`. -/
theorem hirschmanLimitDensity_nonneg (s : ℝ) : 0 ≤ hirschmanLimitDensity s :=
  (hirschmanLimitDensity_pos s).le

/-- Continuity of `Real.hirschmanLimitDensity` on `ℝ`. -/
theorem continuous_hirschmanLimitDensity : Continuous hirschmanLimitDensity := by
  have hcont : Continuous (fun s ↦ Real.pi / (2 * (Real.cosh (Real.pi * s) + 1))) := by
    refine continuous_const.div ?_ (fun s ↦ ?_)
    · exact continuous_const.mul
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const)
    · linarith [Real.one_le_cosh (Real.pi * s)]
  simpa [hirschmanLimitDensity_def] using hcont

/-- Integrability of `Real.hirschmanLimitDensity` on `ℝ`. -/
theorem integrable_hirschmanLimitDensity : Integrable hirschmanLimitDensity := by
  refine (integrable_inv_cosh_pi.const_mul (Real.pi / 2)).mono'
    continuous_hirschmanLimitDensity.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (hirschmanLimitDensity_nonneg s), hirschmanLimitDensity_apply]
  have hden : 2 * Real.cosh (Real.pi * s) ≤ 2 * (Real.cosh (Real.pi * s) + 1) := by linarith
  calc
    Real.pi / (2 * (Real.cosh (Real.pi * s) + 1))
      ≤ Real.pi / (2 * Real.cosh (Real.pi * s)) :=
        div_le_div_of_nonneg_left Real.pi_pos.le
          (by positivity [Real.cosh_pos (Real.pi * s)]) hden
    _ = (Real.pi / 2) * (Real.cosh (Real.pi * s))⁻¹ := by ring

/-- Normalization of `Real.hirschmanLimitDensity`: its integral over `ℝ` equals `1`. -/
theorem integral_hirschmanLimitDensity : ∫ s : ℝ, hirschmanLimitDensity s = 1 := by
  let G : ℝ → ℝ := fun s ↦ -(Real.exp (Real.pi * s) + 1)⁻¹
  have hderiv : ∀ s : ℝ, HasDerivAt G (hirschmanLimitDensity s) s := by
    intro s
    have hden : HasDerivAt (fun t ↦ Real.exp (Real.pi * t) + 1)
        (Real.pi * Real.exp (Real.pi * s)) s := by
      have hexp := (Real.hasDerivAt_exp (Real.pi * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul Real.pi)
      simpa [mul_comm] using hexp.add_const 1
    convert (hden.inv (by positivity)).neg using 1
    rw [hirschmanLimitDensity_apply]
    have hcosh : Real.cosh (Real.pi * s) =
        (Real.exp (Real.pi * s) + (Real.exp (Real.pi * s))⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (Real.pi * s) := Real.exp_pos _
    have hd1 : Real.exp (Real.pi * s) + 1 ≠ 0 := by positivity
    have hd2 : 2 * (Real.cosh (Real.pi * s) + 1) ≠ 0 := by
      linarith [Real.one_le_cosh (Real.pi * s)]
    rw [hcosh]
    field_simp
    ring
  have htop : Tendsto G atTop (𝓝 0) := by
    have hexp_top : Tendsto (fun s : ℝ ↦ Real.exp (Real.pi * s) + 1) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)).atTop_add
        tendsto_const_nhds
    simpa [G] using (tendsto_inv_atTop_zero.comp hexp_top).neg
  have hbot : Tendsto G atBot (𝓝 (-1)) := by
    have hexp_bot : Tendsto (fun s : ℝ ↦ Real.exp (Real.pi * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
    simpa [G] using ((hexp_bot.add_const 1).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)).neg
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_hirschmanLimitDensity
    hbot htop]
  ring

/-- Uniform domination bound on `Real.hirschmanDensity θ` by `2 * Real.hirschmanLimitDensity`
for `θ ∈ Set.Ioc 0 (1 / 2)`. -/
theorem hirschmanDensity_le_limit_mul {θ : ℝ} (hθ : θ ∈ Ioc 0 (1 / 2)) (s : ℝ) :
    hirschmanDensity θ s ≤ 2 * hirschmanLimitDensity s := by
  have hθ0 : 0 < θ := hθ.1
  have hcos : 0 ≤ Real.cos (Real.pi * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hθ.2]⟩
  have hsin : Real.sin (Real.pi * θ) ≤ Real.pi * θ :=
    Real.sin_le (mul_nonneg Real.pi_pos.le hθ0.le)
  have hcosh1 : Real.cosh (Real.pi * s) + 1 ≤ 2 * Real.cosh (Real.pi * s) := by
    linarith [Real.one_le_cosh (Real.pi * s)]
  have hcosh_cos : Real.cosh (Real.pi * s) ≤ Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ) :=
    le_add_of_nonneg_right hcos
  rw [hirschmanDensity_apply, hirschmanLimitDensity_apply]
  calc
    Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ)))
      ≤ (Real.pi * θ) / (2 * θ * Real.cosh (Real.pi * s)) := by
        refine div_le_div₀ (mul_nonneg Real.pi_pos.le hθ0.le) hsin ?_ ?_
        · exact mul_pos (mul_pos two_pos hθ0) (Real.cosh_pos _)
        · gcongr
    _ = Real.pi / (2 * Real.cosh (Real.pi * s)) := by field_simp [hθ0.ne']
    _ ≤ Real.pi / (Real.cosh (Real.pi * s) + 1) :=
        div_le_div_of_nonneg_left Real.pi_pos.le
          (by positivity [Real.cosh_pos (Real.pi * s)]) hcosh1
    _ = 2 * (Real.pi / (2 * (Real.cosh (Real.pi * s) + 1))) := by
        have hd1 : Real.cosh (Real.pi * s) + 1 ≠ 0 := by linarith [Real.one_le_cosh (Real.pi * s)]
        field_simp

/-- Pointwise convergence of `Real.hirschmanDensity θ s` to `Real.hirschmanLimitDensity s` as
`θ → 0⁺`. -/
theorem tendsto_hirschmanDensity_zero (s : ℝ) :
    Tendsto (fun θ ↦ hirschmanDensity θ s) (𝓝[>] 0) (𝓝 (hirschmanLimitDensity s)) := by
  have hsin_deriv : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hmul_nhds : Tendsto (fun θ : ℝ ↦ Real.pi * θ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun θ : ℝ ↦ Real.pi * θ) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      exact (mul_pos Real.pi_pos hθ).ne'
  have hsin_lim : Tendsto (fun θ : ℝ ↦ Real.sin (Real.pi * θ) / (Real.pi * θ)) (𝓝[>] 0) (𝓝 1) :=
    hsin_deriv.comp hmul_nhds
  have hcos_lim : Tendsto (fun θ : ℝ ↦ Real.pi / (2 * (Real.cosh (Real.pi * s) +
      Real.cos (Real.pi * θ)))) (𝓝[>] 0) (𝓝 (hirschmanLimitDensity s)) := by
    have hcont : ContinuousAt
        (fun θ : ℝ ↦ Real.pi / (2 * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ)))) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact continuousAt_const.mul (continuousAt_const.add
          (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
      · simp only [mul_zero, Real.cos_zero]
        linarith [Real.one_le_cosh (Real.pi * s)]
    simpa [hirschmanLimitDensity_apply] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hsin_lim.mul hcos_lim
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  rw [hirschmanDensity_apply]
  field_simp [Real.pi_ne_zero, hθ.ne']

/-- Dominated convergence of `∫ s, hirschmanDensity θ s • φ θ s` as `θ → 0⁺` for a uniformly
bounded, a.e. strongly measurable family `φ θ` converging pointwise to `ψ`. -/
theorem tendsto_integral_hirschmanDensity_mul_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ → E} {ψ : ℝ → E} {M : ℝ}
    (hφ_meas : ∀ᶠ θ in 𝓝[>] 0, AEStronglyMeasurable (φ θ) volume)
    (hφ_bdd : ∀ᶠ θ in 𝓝[>] 0, ∀ s, ‖φ θ s‖ ≤ M)
    (hφ_lim : ∀ s, Tendsto (fun θ ↦ φ θ s) (𝓝[>] 0) (𝓝 (ψ s))) :
    Tendsto (fun θ ↦ ∫ s : ℝ, hirschmanDensity θ s • φ θ s) (𝓝[>] 0)
      (𝓝 (∫ s : ℝ, hirschmanLimitDensity s • ψ s)) := by
  have hIoc : Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ (2 * M) * hirschmanLimitDensity s) ?_ ?_ ?_ ?_
  · filter_upwards [hIoc, hφ_meas] with θ hθ hmeas
    exact (continuous_hirschmanDensity ⟨hθ.1, lt_of_le_of_lt hθ.2 (by norm_num)⟩)
      |>.aestronglyMeasurable.smul hmeas
  · filter_upwards [hIoc, hφ_bdd] with θ hθ hbdd
    have hθ' : θ ∈ Ioo 0 1 := ⟨hθ.1, lt_of_le_of_lt hθ.2 (by norm_num)⟩
    filter_upwards with s
    rw [norm_smul, Real.norm_of_nonneg (hirschmanDensity_nonneg hθ')]
    calc
      hirschmanDensity θ s * ‖φ θ s‖ ≤ hirschmanDensity θ s * M :=
        mul_le_mul_of_nonneg_left (hbdd s) (hirschmanDensity_nonneg hθ')
      _ ≤ (2 * hirschmanLimitDensity s) * M :=
        mul_le_mul_of_nonneg_right (hirschmanDensity_le_limit_mul hθ s)
          ((norm_nonneg (φ θ 0)).trans (hbdd 0))
      _ = (2 * M) * hirschmanLimitDensity s := by ring
  · exact integrable_hirschmanLimitDensity.const_mul (2 * M)
  · filter_upwards with s
    exact (tendsto_hirschmanDensity_zero s).smul (hφ_lim s)

/-- Convergence of weighted integrals `∫ s, hirschmanDensity θ s • φ s` to
`∫ s, hirschmanLimitDensity s • φ s` as `θ → 0⁺` for bounded measurable `φ : ℝ → E`. -/
theorem tendsto_integral_hirschmanDensity_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_bdd : ∀ s, ‖φ s‖ ≤ M) :
    Tendsto (fun θ ↦ ∫ s : ℝ, hirschmanDensity θ s • φ s) (𝓝[>] 0)
      (𝓝 (∫ s : ℝ, hirschmanLimitDensity s • φ s)) :=
  tendsto_integral_hirschmanDensity_mul_of_tendsto
    (Eventually.of_forall fun _ ↦ hφ_meas)
    (Eventually.of_forall fun _ ↦ hφ_bdd)
    (fun _ ↦ tendsto_const_nhds)

private lemma norm_integral_hirschmanDensity_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {θ r B η : ℝ} {φ : ℝ → E} {v : E}
    (hθ : θ ∈ Ioo (1 / 2 : ℝ) 1) (hr : 0 < r) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_bdd : ∀ s, ‖φ s‖ ≤ B) (hv_bdd : ‖v‖ ≤ B)
    (hφ_near : ∀ s, |s| < r → ‖φ s - v‖ ≤ η) :
    ‖(∫ s : ℝ, hirschmanDensity θ s • φ s) - v‖ ≤
      η + 2 * B * Real.sin (Real.pi * θ) *
        ∫ s : ℝ, ((1 - (Real.cosh (Real.pi * r))⁻¹) * Real.cosh (Real.pi * s))⁻¹ := by
  have hθ01 : θ ∈ Ioo 0 1 := ⟨lt_trans (by norm_num) hθ.1, hθ.2⟩
  set c : ℝ := 1 - (Real.cosh (Real.pi * r))⁻¹
  have hcosh_gt : 1 < Real.cosh (Real.pi * r) := by
    rw [← Real.cosh_zero, Real.cosh_lt_cosh]
    simpa [abs_of_pos (mul_pos Real.pi_pos hr)] using mul_pos Real.pi_pos hr
  have hc_pos : 0 < c := sub_pos.mpr (inv_lt_one_of_one_lt₀ hcosh_gt)
  have hIc_int : Integrable (fun s : ℝ ↦ (c * Real.cosh (Real.pi * s))⁻¹) := by
    simpa [mul_inv_rev, mul_comm] using integrable_inv_cosh_pi.const_mul c⁻¹
  have h_one : ∫ s : ℝ, hirschmanDensity θ s • v = v := by
    rw [integral_smul_const, integral_hirschmanDensity hθ01, one_smul]
  have h_int1 : Integrable (fun s : ℝ ↦ hirschmanDensity θ s • φ s) := by
    refine ((integrable_hirschmanDensity hθ01).const_mul B).mono'
      ((continuous_hirschmanDensity hθ01).aestronglyMeasurable.smul hφ_meas) ?_
    filter_upwards with s
    rw [norm_smul, Real.norm_of_nonneg (hirschmanDensity_nonneg hθ01), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hφ_bdd s) (hirschmanDensity_nonneg hθ01)
  have h_int0 : Integrable (fun s : ℝ ↦ hirschmanDensity θ s • v) :=
    (integrable_hirschmanDensity hθ01).smul_const v
  rw [← h_one, ← integral_sub h_int1 h_int0,
    show (fun s : ℝ ↦ hirschmanDensity θ s • φ s - hirschmanDensity θ s • v) =
      fun s : ℝ ↦ hirschmanDensity θ s • (φ s - v) from funext fun s ↦ (smul_sub _ _ _).symm]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * θ) :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ01.1)
      (mul_lt_of_lt_one_right Real.pi_pos hθ01.2)).le
  have h_maj_int : Integrable (fun s : ℝ ↦ hirschmanDensity θ s * η +
      (2 * B) * Real.sin (Real.pi * θ) * (c * Real.cosh (Real.pi * s))⁻¹) :=
    ((integrable_hirschmanDensity hθ01).mul_const η).add
      (hIc_int.const_mul ((2 * B) * Real.sin (Real.pi * θ)))
  have h_ptwise : ∀ s : ℝ, ‖hirschmanDensity θ s • (φ s - v)‖ ≤
      hirschmanDensity θ s * η +
        (2 * B) * Real.sin (Real.pi * θ) * (c * Real.cosh (Real.pi * s))⁻¹ := fun s ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hirschmanDensity_nonneg hθ01)]
    have htail_nn : 0 ≤ (2 * B) * Real.sin (Real.pi * θ) * (c * Real.cosh (Real.pi * s))⁻¹ :=
      mul_nonneg (mul_nonneg (by positivity) hsin_nonneg)
        (inv_nonneg.mpr (mul_nonneg hc_pos.le (Real.cosh_pos _).le))
    have hhead_nn : 0 ≤ hirschmanDensity θ s * η :=
      mul_nonneg (hirschmanDensity_nonneg hθ01) hη
    rcases lt_or_ge |s| r with hs | hs
    · linarith [mul_le_mul_of_nonneg_left (hφ_near s hs)
        (hirschmanDensity_nonneg (s := s) hθ01)]
    · have hdiff : ‖φ s - v‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by linarith [hφ_bdd s, hv_bdd])
      have hcosh_le : Real.cosh (Real.pi * r) ≤ Real.cosh (Real.pi * s) := by
        rw [Real.cosh_le_cosh, abs_of_pos (mul_pos Real.pi_pos hr), abs_mul,
          abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left hs Real.pi_pos.le
      have hc_le : c * Real.cosh (Real.pi * s) ≤
          Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ) := by
        have h1 : 1 ≤ (Real.cosh (Real.pi * r))⁻¹ * Real.cosh (Real.pi * s) := by
          rw [← div_eq_inv_mul, one_le_div (Real.cosh_pos _)]; exact hcosh_le
        nlinarith [Real.neg_one_le_cos (Real.pi * θ), show c = 1 - (Real.cosh (Real.pi * r))⁻¹
          from rfl]
      have hden_le : c * Real.cosh (Real.pi * s) ≤
          2 * θ * (Real.cosh (Real.pi * s) + Real.cos (Real.pi * θ)) :=
        (le_mul_of_one_le_left (mul_pos hc_pos (Real.cosh_pos _)).le (by linarith [hθ.1])).trans
          (mul_le_mul_of_nonneg_left hc_le (by linarith [hθ.1]))
      have hdens_le : hirschmanDensity θ s ≤
          Real.sin (Real.pi * θ) * (c * Real.cosh (Real.pi * s))⁻¹ := by
        rw [hirschmanDensity_apply, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hsin_nonneg (mul_pos hc_pos (Real.cosh_pos _)) hden_le
      calc
        hirschmanDensity θ s * ‖φ s - v‖
          ≤ (Real.sin (Real.pi * θ) * (c * Real.cosh (Real.pi * s))⁻¹) * (2 * B) :=
            mul_le_mul hdens_le hdiff (norm_nonneg _) (mul_nonneg hsin_nonneg
              (inv_nonneg.mpr (mul_nonneg hc_pos.le (Real.cosh_pos _).le)))
        _ ≤ hirschmanDensity θ s * η +
            (2 * B) * Real.sin (Real.pi * θ) * (c * Real.cosh (Real.pi * s))⁻¹ := by
          linarith
  calc
    ‖∫ s : ℝ, hirschmanDensity θ s • (φ s - v)‖
      ≤ ∫ s : ℝ, ‖hirschmanDensity θ s • (φ s - v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, (hirschmanDensity θ s * η +
          (2 * B) * Real.sin (Real.pi * θ) * (c * Real.cosh (Real.pi * s))⁻¹) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) h_maj_int
          (Eventually.of_forall h_ptwise)
    _ = η + 2 * B * Real.sin (Real.pi * θ) * ∫ s : ℝ, (c * Real.cosh (Real.pi * s))⁻¹ := by
        rw [integral_add ((integrable_hirschmanDensity hθ01).mul_const _) (hIc_int.const_mul _),
          integral_mul_const, integral_const_mul, integral_hirschmanDensity hθ01, one_mul]

/-- Approximate-identity concentration as `θ → 1⁻`: for any bounded measurable `φ : ℝ → E`
continuous at `0`, `∫ s, hirschmanDensity θ s • φ s → φ 0` as `θ → 𝓝[<] 1`. -/
theorem tendsto_integral_hirschmanDensity_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_cont : ContinuousAt φ 0)
    (hφ_bdd : ∀ s, ‖φ s‖ ≤ M) :
    Tendsto (fun θ ↦ ∫ s : ℝ, hirschmanDensity θ s • φ s) (𝓝[<] 1) (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  set I_c : ℝ := ∫ s : ℝ, ((1 - (Real.cosh (Real.pi * δ))⁻¹) * Real.cosh (Real.pi * s))⁻¹
  have hM : 0 ≤ M := (norm_nonneg (φ 0)).trans (hφ_bdd 0)
  have hsin_lim : Tendsto (fun θ : ℝ ↦ (2 * M) * Real.sin (Real.pi * θ) * I_c)
      (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun θ : ℝ ↦ (2 * M) * Real.sin (Real.pi * θ) * I_c) 1 := by
      fun_prop
    simpa [Real.sin_pi] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    hsin_lim.eventually (gt_mem_nhds (half_pos hε))] with θ hθ hθ_sin
  have hbound := norm_integral_hirschmanDensity_sub_le hθ hδ hM (half_pos hε).le hφ_meas hφ_bdd
    (hφ_bdd 0) fun s hs ↦
      (by simpa [dist_eq_norm] using hδ_ball (by simpa [Real.dist_eq] using hs) :
        ‖φ s - φ 0‖ < ε / 2).le
  rw [dist_eq_norm]
  linarith

end Real

/-! ### Scalar Hirschman strip interpolation in ℂ -/

namespace Complex

open scoped Interval

private noncomputable def hirschmanKernel (σ : ℝ) (w : ℂ) : ℂ :=
  Complex.I / (Complex.exp (Complex.I * Real.pi * w) + (σ : ℂ))

private lemma exp_I_pi_mul_im_pos {w : ℂ} (hw : w.re ∈ Ioo 0 1) :
    0 < (Complex.exp (Complex.I * Real.pi * w)).im := by
  have him : (Complex.I * Real.pi * w).im = Real.pi * w.re := by simp [mul_assoc]
  rw [Complex.exp_im, him]
  exact mul_pos (Real.exp_pos _)
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw.1)
      (mul_lt_of_lt_one_right Real.pi_pos hw.2))

private lemma exp_I_pi_mul_add_real_ne_zero (σ : ℝ) {w : ℂ} (hw : w.re ∈ Ioo 0 1) :
    Complex.exp (Complex.I * Real.pi * w) + (σ : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, ofReal_im, zero_im, add_zero] at him
  exact (exp_I_pi_mul_im_pos hw).ne' him

private lemma exp_I_pi_mul_re_im {x y : ℝ} :
    (Complex.exp (Complex.I * Real.pi * (x + Complex.I * y))).re =
      Real.exp (-(Real.pi * y)) * Real.cos (Real.pi * x) ∧
    (Complex.exp (Complex.I * Real.pi * (x + Complex.I * y))).im =
      Real.exp (-(Real.pi * y)) * Real.sin (Real.pi * x) := by
  have hre : (Complex.I * Real.pi * (x + Complex.I * y)).re = -(Real.pi * y) := by
    simp [mul_add, mul_assoc]
  have him : (Complex.I * Real.pi * (x + Complex.I * y)).im = Real.pi * x := by
    simp [mul_add, mul_assoc]
  rw [Complex.exp_re, Complex.exp_im, hre, him]
  exact ⟨rfl, rfl⟩

private lemma hirschmanKernel_re_density {σ x y α : ℝ}
    (hx : x ∈ Ioo 0 1) (hσ : σ ^ 2 = 1) (hα : α ∈ Ioo 0 1)
    (hsin : Real.sin (Real.pi * α) = Real.sin (Real.pi * x))
    (hcos : Real.cos (Real.pi * α) = σ * Real.cos (Real.pi * x)) :
    (hirschmanKernel σ (x + Complex.I * y)).re = α * Real.hirschmanDensity α y := by
  have hwre : ((x : ℂ) + Complex.I * y).re ∈ Ioo 0 1 := by simpa using hx
  have hne := exp_I_pi_mul_add_real_ne_zero σ hwre
  set r : ℝ := Real.exp (-(Real.pi * y))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_inv : r⁻¹ = Real.exp (Real.pi * y) := by simp [r, Real.exp_neg]
  have hcosh : Real.cosh (Real.pi * y) = (r⁻¹ + r) / 2 := by
    rw [Real.cosh_eq, ← hr_inv, add_comm]
  obtain ⟨hre, him⟩ := exp_I_pi_mul_re_im (x := x) (y := y)
  have hnsq : Complex.normSq (Complex.exp (Complex.I * Real.pi * (x + Complex.I * y)) + σ) =
      r ^ 2 + 2 * r * (σ * Real.cos (Real.pi * x)) + 1 := by
    rw [Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero, hre, him]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * x) + hσ
  have hden1 : r ^ 2 + 2 * r * (σ * Real.cos (Real.pi * x)) + 1 ≠ 0 := by
    rw [← hnsq]; exact (Complex.normSq_pos.mpr hne).ne'
  have hden2 : (r⁻¹ + r) / 2 + σ * Real.cos (Real.pi * x) ≠ 0 := by
    rw [← hcosh, ← hcos]; exact (Real.cosh_add_cos_pos hα y).ne'
  rw [hirschmanKernel, Complex.div_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_div, zero_add, add_im, ofReal_im, add_zero, him, hnsq,
    Real.hirschmanDensity_apply, hsin, hcos, hcosh]
  field_simp [hα.1.ne', hr_pos.ne', hden1, hden2]
  ring

private lemma hirschmanKernel_neg_one_re {x y : ℝ} (hx : x ∈ Ioo 0 1) :
    (hirschmanKernel (-1) (x + Complex.I * y)).re =
      (1 - x) * Real.hirschmanDensity (1 - x) y :=
  hirschmanKernel_re_density hx (by norm_num) ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
    (by rw [mul_sub, mul_one, Real.sin_pi_sub])
    (by rw [mul_sub, mul_one, Real.cos_pi_sub, neg_one_mul])

private lemma hirschmanKernel_one_re {x y : ℝ} (hx : x ∈ Ioo 0 1) :
    (hirschmanKernel 1 (x + Complex.I * y)).re = x * Real.hirschmanDensity x y :=
  hirschmanKernel_re_density hx (by norm_num) hx rfl (by ring)

private noncomputable def hirschmanCutoff (R s : ℝ) : ℝ := max 0 (min 1 (R - |s|))

private lemma hirschmanCutoff_nonneg (R s : ℝ) : 0 ≤ hirschmanCutoff R s := le_max_left _ _

private lemma hirschmanCutoff_le_one (R s : ℝ) : hirschmanCutoff R s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma hirschmanCutoff_eq_zero {R s : ℝ} (hs : R ≤ |s|) : hirschmanCutoff R s = 0 := by
  rw [hirschmanCutoff, max_eq_left]
  exact (min_le_right _ _).trans (sub_nonpos.mpr hs)

private lemma hirschmanCutoff_eq_one {R s : ℝ} (hs : |s| ≤ R - 1) : hirschmanCutoff R s = 1 := by
  rw [hirschmanCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma continuous_hirschmanCutoff (R : ℝ) : Continuous (hirschmanCutoff R) := by
  rw [show hirschmanCutoff R = fun s ↦ max 0 (min 1 (R - |s|)) from rfl]
  fun_prop

private lemma abs_integral_mul_hirschmanDensity_le {φ : ℝ → ℝ} {α C : ℝ}
    (hα : α ∈ Ioo 0 1) (hφ_bdd : ∀ s, |φ s| ≤ C) (y : ℝ) :
    |∫ s : ℝ, φ s * Real.hirschmanDensity α (y - s)| ≤ C := by
  calc
    |∫ s : ℝ, φ s * Real.hirschmanDensity α (y - s)|
      = ‖∫ s : ℝ, φ s * Real.hirschmanDensity α (y - s)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s : ℝ, ‖φ s * Real.hirschmanDensity α (y - s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, C * Real.hirschmanDensity α (y - s) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((Real.integrable_hirschmanDensity hα).comp_sub_left y).const_mul C) ?_
        filter_upwards with s
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.hirschmanDensity_nonneg hα)]
        exact mul_le_mul_of_nonneg_right (hφ_bdd s) (Real.hirschmanDensity_nonneg hα)
    _ = C * ∫ u : ℝ, Real.hirschmanDensity α u := by
        rw [integral_const_mul,
          MeasureTheory.integral_sub_left_eq_self (Real.hirschmanDensity α) volume y]
    _ = C := by rw [Real.integral_hirschmanDensity hα, mul_one]

private lemma tendsto_hirschman_conv_zero {φ : ℝ → ℝ} {C : ℝ}
    (hφ_bdd : ∀ s, |φ s| ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ y : ℝ,
      |δ * ∫ s : ℝ, φ s * Real.hirschmanDensity δ (y - s)| < η := by
  have h_lim : Tendsto (fun δ : ℝ ↦ δ * C) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ δ * C) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h_lim.eventually (gt_mem_nhds hη)] with δ hδ hδC y
  rw [abs_mul, abs_of_pos hδ.1]
  exact (mul_le_mul_of_nonneg_left
    (abs_integral_mul_hirschmanDensity_le hδ hφ_bdd y) hδ.1.le).trans_lt hδC

private lemma tendsto_hirschman_conv_one {φ : ℝ → ℝ} {C : ℝ}
    (hφ_uc : UniformContinuous φ) (hφ_bdd : ∀ s, |φ s| ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ y : ℝ,
      |(1 - δ) * (∫ s : ℝ, φ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ y| < η := by
  obtain ⟨r, hr, hr_uc⟩ := Metric.uniformContinuous_iff.mp hφ_uc (η / 3) (by linarith)
  set I_c : ℝ := ∫ u : ℝ, ((1 - (Real.cosh (Real.pi * r))⁻¹) * Real.cosh (Real.pi * u))⁻¹
  have hC : 0 ≤ C := (abs_nonneg (φ 0)).trans (hφ_bdd 0)
  have h_lim : Tendsto (fun δ : ℝ ↦ (2 * C) * Real.sin (Real.pi * δ) * I_c + δ * C)
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt
        (fun δ : ℝ ↦ (2 * C) * Real.sin (Real.pi * δ) * I_c + δ * C) 0 := by fun_prop
    have h0 : (2 * C) * Real.sin (Real.pi * 0) * I_c + 0 * C = 0 := by simp
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hδ_small : ∀ᶠ δ in 𝓝[>] 0,
      (2 * C) * Real.sin (Real.pi * δ) * I_c + δ * C < η / 2 :=
    h_lim.eventually (gt_mem_nhds (half_pos hη))
  have hIoo : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hIoo, hδ_small] with δ hδ hδ_err y
  have h1δ : 1 - δ ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
  have h1δ_le : 1 - δ ≤ 1 := by linarith [hδ.1]
  have h_change : ∫ s : ℝ, φ s * Real.hirschmanDensity (1 - δ) (y - s) =
      ∫ u : ℝ, Real.hirschmanDensity (1 - δ) u • φ (y - u) := by
    have hsub := (MeasureTheory.integral_sub_left_eq_self
      (fun s ↦ φ s * Real.hirschmanDensity (1 - δ) (y - s)) volume y).symm
    simpa [smul_eq_mul, mul_comm] using hsub
  have hbound := Real.norm_integral_hirschmanDensity_sub_le (φ := fun u ↦ φ (y - u))
    h1δ hr hC (by positivity : 0 ≤ η / 3)
    ((hφ_uc.continuous.comp (continuous_const.sub continuous_id) :
      Continuous (fun u ↦ φ (y - u))).aestronglyMeasurable)
    (fun u ↦ by simpa [Real.norm_eq_abs] using hφ_bdd (y - u))
    (by simpa [Real.norm_eq_abs] using hφ_bdd y)
    (fun u hu ↦ by
      have hdist : dist (y - u) y < r := by
        simpa [Real.dist_eq, sub_sub_cancel_left, abs_neg] using hu
      exact (by simpa [Real.norm_eq_abs, Real.dist_eq] using hr_uc hdist :
        |φ (y - u) - φ y| < η / 3).le)
  have hsin_eq : Real.sin (Real.pi * (1 - δ)) = Real.sin (Real.pi * δ) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  rw [← h_change, Real.norm_eq_abs, hsin_eq] at hbound
  calc
    |(1 - δ) * (∫ s : ℝ, φ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ y|
      = |(1 - δ) * ((∫ s : ℝ, φ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ y) -
          δ * φ y| := by ring_nf
    _ ≤ |(1 - δ) * ((∫ s : ℝ, φ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ y)| +
          |δ * φ y| := abs_sub _ _
    _ = (1 - δ) * |(∫ s : ℝ, φ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ y| +
          δ * |φ y| := by rw [abs_mul, abs_of_pos h1δ_pos, abs_mul, abs_of_pos hδ.1]
    _ ≤ 1 * (η / 3 + 2 * C * Real.sin (Real.pi * δ) * I_c) + δ * C :=
        add_le_add (mul_le_mul h1δ_le hbound (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left (hφ_bdd y) hδ.1.le)
    _ = η / 3 + (2 * C * Real.sin (Real.pi * δ) * I_c + δ * C) := by ring
    _ < η / 3 + η / 2 := by linarith
    _ < η := by linarith

private lemma continuousOn_verticalClosedStrip {g : ℂ → ℂ}
    (hd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip 0 1)) :
    ContinuousOn g (HadamardThreeLines.verticalClosedStrip 0 1) := by
  have h_cl : closure (HadamardThreeLines.verticalStrip 0 1) =
      HadamardThreeLines.verticalClosedStrip 0 1 := by
    rw [HadamardThreeLines.verticalClosedStrip, HadamardThreeLines.verticalStrip,
      ← closure_Ioo zero_ne_one, ← closure_preimage_re]
  simpa [h_cl] using hd.continuousOn

private lemma continuous_norm_g_line {g : ℂ → ℂ}
    (hg : ContinuousOn g (HadamardThreeLines.verticalClosedStrip 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Continuous fun s : ℝ ↦ ‖g ((x : ℂ) + Complex.I * s)‖ :=
  continuous_norm.comp (hg.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_ofReal))
    (fun s ↦ by simpa [HadamardThreeLines.verticalClosedStrip] using hx))

private lemma cutoff_log_bdd {f : ℝ → ℝ} {M ε R : ℝ} (hε : 0 < ε)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M) (s : ℝ) :
    |hirschmanCutoff R s * (Real.log (f s + ε) - Real.log (M + ε))| ≤
      Real.log (M + ε) - Real.log ε := by
  have h1 : Real.log ε ≤ Real.log (f s + ε) :=
    Real.log_le_log hε (by linarith [hf_nonneg s])
  have h2 : Real.log (f s + ε) ≤ Real.log (M + ε) :=
    Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) hε) (by linarith [hf_bdd s])
  have hC : 0 ≤ Real.log (M + ε) - Real.log ε := by linarith
  have h3 : -(Real.log (M + ε) - Real.log ε) ≤ Real.log (f s + ε) - Real.log (M + ε) := by
    linarith
  have h4 : Real.log (f s + ε) - Real.log (M + ε) ≤ 0 := by linarith
  have hχ0 := hirschmanCutoff_nonneg R s
  have hχ1 := hirschmanCutoff_le_one R s
  rw [abs_le]
  exact ⟨by nlinarith, (mul_nonpos_of_nonneg_of_nonpos hχ0 h4).trans hC⟩

private lemma hasCompactSupport_cutoff_mul {φ : ℝ → ℝ} (R : ℝ)
    (hsupp : ∀ s, R ≤ |s| → φ s = 0) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) (fun s hs ↦ by
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    exact hs (hsupp s (le_abs.mpr (hnot.elim (fun h ↦ Or.inr (by linarith))
      (fun h ↦ Or.inl h.le)))))

private noncomputable def hirschmanTerm (σ : ℝ) (φ : ℝ → ℝ) (R : ℝ) (z : ℂ) : ℂ :=
  ∫ s in (-R)..R, (φ s : ℂ) * hirschmanKernel σ (z - Complex.I * s)

private lemma continuousOn_hirschman_integrand (σ : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (R : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ (φ p.2 : ℂ) * hirschmanKernel σ (p.1 - Complex.I * p.2))
      (HadamardThreeLines.verticalStrip 0 1 ×ˢ [[-R, R]]) := by
  have harg : Continuous fun p : ℂ × ℝ ↦
      Complex.exp (Complex.I * Real.pi * (p.1 - Complex.I * p.2)) := by fun_prop
  exact ((continuous_ofReal.comp hφ).comp continuous_snd).continuousOn.mul
    (continuousOn_const.div (harg.add continuous_const).continuousOn
      (fun p hp ↦ exp_I_pi_mul_add_real_ne_zero σ (by simpa using hp.1)))

private lemma differentiableOn_hirschmanTerm (σ : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (R : ℝ) :
    DifferentiableOn ℂ (hirschmanTerm σ φ R) (HadamardThreeLines.verticalStrip 0 1) := by
  intro z₀ hz₀
  let F : ℂ → ℝ → ℂ := fun z s ↦ (φ s : ℂ) * hirschmanKernel σ (z - Complex.I * s)
  let D : ℂ → ℝ → ℂ := fun z s ↦ (φ s : ℂ) *
    (-(Complex.I * Real.pi * Complex.I *
      Complex.exp (Complex.I * Real.pi * (z - Complex.I * s))) /
      (Complex.exp (Complex.I * Real.pi * (z - Complex.I * s)) + (σ : ℂ)) ^ 2)
  have hF_deriv : ∀ z ∈ HadamardThreeLines.verticalStrip 0 1, ∀ s : ℝ,
      HasDerivAt (fun w ↦ F w s) (D z s) z := fun z hz s ↦ by
    have hw : (z - Complex.I * s).re ∈ Ioo 0 1 := by simpa using hz
    have hexp : HasDerivAt (fun w ↦ Complex.exp (Complex.I * Real.pi * (w - Complex.I * s)))
        (Complex.exp (Complex.I * Real.pi * (z - Complex.I * s)) * (Complex.I * Real.pi)) z := by
      simpa using (((hasDerivAt_id z).sub_const (Complex.I * s)).const_mul
        (Complex.I * Real.pi)).cexp
    have hK : HasDerivAt (fun w ↦ hirschmanKernel σ (w - Complex.I * s))
        (-(Complex.I * Real.pi * Complex.I *
          Complex.exp (Complex.I * Real.pi * (z - Complex.I * s))) /
          (Complex.exp (Complex.I * Real.pi * (z - Complex.I * s)) + (σ : ℂ)) ^ 2) z :=
      ((hasDerivAt_const z Complex.I).div (hexp.add_const (σ : ℂ))
        (exp_I_pi_mul_add_real_ne_zero σ hw)).congr_deriv (by ring)
    exact hK.const_mul (φ s : ℂ)
  have harg : Continuous fun p : ℂ × ℝ ↦
      Complex.exp (Complex.I * Real.pi * (p.1 - Complex.I * p.2)) := by fun_prop
  have hD_cont : ContinuousOn D.uncurry (HadamardThreeLines.verticalStrip 0 1 ×ˢ [[-R, R]]) :=
    ((continuous_ofReal.comp hφ).comp continuous_snd).continuousOn.mul
      (ContinuousOn.div (continuousOn_const.mul harg.continuousOn).neg
        ((harg.add continuous_const).pow 2).continuousOn
        (fun p hp ↦ pow_ne_zero 2 (exp_I_pi_mul_add_real_ne_zero σ (by simpa using hp.1))))
  have hF_fderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (f := F) (a := -R) (b := R)
    ((TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip 0 1).mem_nhds hz₀)
    (continuousOn_hirschman_integrand σ hφ R)
    (fun s _ z hz ↦ (hF_deriv z hz s).differentiableAt.differentiableWithinAt)
    (((ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1).continuous.comp_continuousOn hD_cont).congr
      (fun p hp ↦ (hF_deriv p.1 hp.1 p.2).hasFDerivAt.fderiv))
  exact hF_fderiv.differentiableAt.differentiableWithinAt

private lemma hirschmanTerm_re (σ : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {R : ℝ} (hR : 0 ≤ R) (hφ_supp : ∀ s, R ≤ |s| → φ s = 0)
    {α : ℝ} {z : ℂ} (hz : z ∈ HadamardThreeLines.verticalStrip 0 1)
    (hK : ∀ y : ℝ, (hirschmanKernel σ ((z.re : ℂ) + Complex.I * y)).re =
      α * Real.hirschmanDensity α y) :
    (hirschmanTerm σ φ R z).re = α * ∫ s : ℝ, φ s * Real.hirschmanDensity α (z.im - s) := by
  have hcont_s : ContinuousOn
      (fun s : ℝ ↦ (φ s : ℂ) * hirschmanKernel σ (z - Complex.I * s)) [[-R, R]] :=
    (continuousOn_hirschman_integrand σ hφ R).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun s hs ↦ ⟨hz, hs⟩)
  have hre_comm : (hirschmanTerm σ φ R z).re =
      ∫ s in (-R)..R, ((φ s : ℂ) * hirschmanKernel σ (z - Complex.I * s)).re := by
    simpa [hirschmanTerm] using
      (Complex.reCLM.intervalIntegral_comp_comm hcont_s.intervalIntegrable).symm
  have h_pt : ∀ s : ℝ, ((φ s : ℂ) * hirschmanKernel σ (z - Complex.I * s)).re =
      α * (φ s * Real.hirschmanDensity α (z.im - s)) := by
    intro s
    have hz_eq : z - Complex.I * s = (z.re : ℂ) + Complex.I * ((z.im - s : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [Complex.re_ofReal_mul, hz_eq, hK (z.im - s)]
    ring
  rw [hre_comm]
  simp_rw [h_pt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  congr 1
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
  simp [hφ_supp s (le_abs.mpr (hs.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl h.le)))]

private lemma hirschman_edge_bound {gz : ℂ} {M ε R η₁ η₂ w Hre : ℝ}
    (hM_nonneg : 0 ≤ M) (hε : 0 < ε) (hη₁_pos : 0 < η₁)
    (hη₂_exp : Real.exp η₂ ≤ 2) (hη₂_M : M * Real.exp η₂ ≤ M + ε / 2)
    (hη₁_eq : η₁ = (ε / 2) * (ε / (2 * (M + ε))))
    (hgz_M : ‖gz‖ ≤ M) (hw_nonneg : 0 ≤ w)
    {y : ℝ} (h_near : |y| ≤ R + 1 → ‖gz‖ ≤ w + η₁)
    (hneg_H : -Hre ≤ -(hirschmanCutoff R y * (Real.log (w + ε) - Real.log (M + ε))) + η₂)
    (hw_M : w ≤ M) :
    ‖gz‖ * Real.exp (-Hre) ≤ M + ε := by
  have hMε_pos : 0 < M + ε := add_pos_of_nonneg_of_pos hM_nonneg hε
  have hwε_pos : 0 < w + ε := add_pos_of_nonneg_of_pos hw_nonneg hε
  rcases le_or_gt |y| (R + 1) with hy | hy
  · have hgnorm : ‖gz‖ ≤ w + η₁ := h_near hy
    set φ : ℝ := hirschmanCutoff R y * (Real.log (w + ε) - Real.log (M + ε))
    have hexp_φ : Real.exp (-φ) ≤ (M + ε) / (w + ε) := by
      have hneg_φ : -φ ≤ Real.log ((M + ε) / (w + ε)) := by
        have hle0 : Real.log (w + ε) - Real.log (M + ε) ≤ 0 :=
          sub_nonpos.mpr (Real.log_le_log hwε_pos (by linarith))
        have hχ1 : hirschmanCutoff R y ≤ 1 := hirschmanCutoff_le_one R y
        have h1 : -φ ≤ -(Real.log (w + ε) - Real.log (M + ε)) := by simp only [φ]; nlinarith
        rw [neg_sub] at h1
        rwa [Real.log_div hMε_pos.ne' hwε_pos.ne']
      calc
        Real.exp (-φ) ≤ Real.exp (Real.log ((M + ε) / (w + ε))) := Real.exp_le_exp.mpr hneg_φ
        _ = (M + ε) / (w + ε) := Real.exp_log (div_pos hMε_pos hwε_pos)
    have hbase : w * ((M + ε) / (w + ε)) ≤ M := by
      rw [mul_div_assoc', div_le_iff₀ hwε_pos]; nlinarith
    have h_rem : η₁ * ((M + ε) / (w + ε)) ≤ ε / 2 / 2 := by
      have hdiv : (M + ε) / (w + ε) ≤ (M + ε) / ε :=
        div_le_div_of_nonneg_left hMε_pos.le hε (by linarith)
      calc
        η₁ * ((M + ε) / (w + ε)) ≤ η₁ * ((M + ε) / ε) := mul_le_mul_of_nonneg_left hdiv hη₁_pos.le
        _ = ε / 2 / 2 := by rw [hη₁_eq]; field_simp [hε.ne', hMε_pos.ne']
    calc
      ‖gz‖ * Real.exp (-Hre)
        ≤ (w + η₁) * (Real.exp (-φ) * Real.exp η₂) := by
          rw [← Real.exp_add]
          exact mul_le_mul hgnorm (Real.exp_le_exp.mpr hneg_H) (Real.exp_pos _).le
            (add_nonneg hw_nonneg hη₁_pos.le)
      _ ≤ (w + η₁) * (((M + ε) / (w + ε)) * Real.exp η₂) := by gcongr
      _ = (w * ((M + ε) / (w + ε)) + η₁ * ((M + ε) / (w + ε))) * Real.exp η₂ := by ring
      _ ≤ (M + ε / 2 / 2) * Real.exp η₂ := by gcongr
      _ = M * Real.exp η₂ + (ε / 2 / 2) * Real.exp η₂ := by ring
      _ ≤ (M + ε / 2) + (ε / 2 / 2) * 2 := by gcongr
      _ = M + ε := by ring
  · have hcut0 : hirschmanCutoff R y = 0 := hirschmanCutoff_eq_zero (by linarith)
    rw [hcut0, zero_mul, neg_zero, zero_add] at hneg_H
    calc
      ‖gz‖ * Real.exp (-Hre) ≤ M * Real.exp η₂ :=
        mul_le_mul hgz_M (Real.exp_le_exp.mpr hneg_H) (Real.exp_pos _).le hM_nonneg
      _ ≤ M + ε / 2 := hη₂_M
      _ ≤ M + ε := by linarith

private lemma strip_norm_boundary_data {g : ℂ → ℂ}
    (hd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1)) :
    (∀ z ∈ HadamardThreeLines.verticalClosedStrip 0 1,
      ‖g z‖ ≤ sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1)) ∧
    0 ≤ sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1) ∧
    (Continuous fun s : ℝ ↦ ‖g (Complex.I * s)‖) ∧
    (Continuous fun s : ℝ ↦ ‖g (1 + Complex.I * s)‖) ∧
    (∀ s : ℝ, ‖g (Complex.I * s)‖ ≤
      sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1)) ∧
    (∀ s : ℝ, ‖g (1 + Complex.I * s)‖ ≤
      sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1)) := by
  have hM_bound : ∀ z ∈ HadamardThreeLines.verticalClosedStrip 0 1,
      ‖g z‖ ≤ sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1) :=
    fun z hz ↦ le_csSup hB ⟨z, hz, rfl⟩
  have hM_nonneg : 0 ≤ sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1) :=
    (norm_nonneg (g 0)).trans (hM_bound 0 (by simp [HadamardThreeLines.verticalClosedStrip]))
  have hg_cont := continuousOn_verticalClosedStrip hd
  refine ⟨hM_bound, hM_nonneg, ?_, continuous_norm_g_line hg_cont ⟨zero_le_one, le_rfl⟩,
    fun s ↦ hM_bound _ (by simp [HadamardThreeLines.verticalClosedStrip]),
    fun s ↦ hM_bound _ (by simp [HadamardThreeLines.verticalClosedStrip])⟩
  simpa using continuous_norm_g_line hg_cont ⟨le_rfl, zero_le_one⟩

private lemma norm_le_exp_hirschman_eps_cutoff {g : ℂ → ℂ}
    (hd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 1 ≤ R) :
    ‖g θ‖ ≤ (sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1) + ε) *
      Real.exp ((1 - θ) * (∫ s : ℝ, hirschmanCutoff R s *
        (Real.log (‖g (Complex.I * s)‖ + ε) -
          Real.log (sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1) + ε)) *
        Real.hirschmanDensity (1 - θ) s) +
      θ * (∫ s : ℝ, hirschmanCutoff R s *
        (Real.log (‖g (1 + Complex.I * s)‖ + ε) -
          Real.log (sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1) + ε)) *
        Real.hirschmanDensity θ s)) := by
  set M : ℝ := sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1)
  obtain ⟨hM_bound, hM_nonneg, hcont0, hcont1, hbdd0, hbdd1⟩ := strip_norm_boundary_data hd hB
  have hMε_pos : 0 < M + ε := add_pos_of_nonneg_of_pos hM_nonneg hε
  let φ₀ : ℝ → ℝ := fun s ↦
    hirschmanCutoff R s * (Real.log (‖g (Complex.I * s)‖ + ε) - Real.log (M + ε))
  let φ₁ : ℝ → ℝ := fun s ↦
    hirschmanCutoff R s * (Real.log (‖g (1 + Complex.I * s)‖ + ε) - Real.log (M + ε))
  have hφ₀_cont : Continuous φ₀ := (continuous_hirschmanCutoff R).mul
    ((Real.continuousOn_log.comp_continuous (hcont0.add continuous_const)
      (fun s ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne')).sub continuous_const)
  have hφ₁_cont : Continuous φ₁ := (continuous_hirschmanCutoff R).mul
    ((Real.continuousOn_log.comp_continuous (hcont1.add continuous_const)
      (fun s ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne')).sub continuous_const)
  set C₀ : ℝ := Real.log (M + ε) - Real.log ε
  have hφ₀_bdd : ∀ s, |φ₀ s| ≤ C₀ := fun s ↦
    cutoff_log_bdd hε (fun _ ↦ norm_nonneg _) hbdd0 s
  have hφ₁_bdd : ∀ s, |φ₁ s| ≤ C₀ := fun s ↦
    cutoff_log_bdd hε (fun _ ↦ norm_nonneg _) hbdd1 s
  have hφ₀_supp : ∀ s, R ≤ |s| → φ₀ s = 0 := fun s hs ↦ by
    simp [φ₀, hirschmanCutoff_eq_zero hs]
  have hφ₁_supp : ∀ s, R ≤ |s| → φ₁ s = 0 := fun s hs ↦ by
    simp [φ₁, hirschmanCutoff_eq_zero hs]
  have hφ₀_uc : UniformContinuous φ₀ :=
    (hasCompactSupport_cutoff_mul R hφ₀_supp).uniformContinuous_of_continuous hφ₀_cont
  have hφ₁_uc : UniformContinuous φ₁ :=
    (hasCompactSupport_cutoff_mul R hφ₁_supp).uniformContinuous_of_continuous hφ₁_cont
  let H : ℂ → ℂ := fun z ↦ hirschmanTerm (-1) φ₀ R z + hirschmanTerm 1 φ₁ R z
  have hH_diffOn : DifferentiableOn ℂ H (HadamardThreeLines.verticalStrip 0 1) :=
    (differentiableOn_hirschmanTerm (-1) hφ₀_cont R).add
      (differentiableOn_hirschmanTerm 1 hφ₁_cont R)
  have hH_re : ∀ z ∈ HadamardThreeLines.verticalStrip 0 1, (H z).re =
      (1 - z.re) * (∫ s : ℝ, φ₀ s * Real.hirschmanDensity (1 - z.re) (z.im - s)) +
        z.re * (∫ s : ℝ, φ₁ s * Real.hirschmanDensity z.re (z.im - s)) := by
    intro z hz
    have h0 := hirschmanTerm_re (-1) hφ₀_cont (by linarith) hφ₀_supp hz
      (fun y ↦ hirschmanKernel_neg_one_re hz)
    have h1 := hirschmanTerm_re 1 hφ₁_cont (by linarith) hφ₁_supp hz
      (fun y ↦ hirschmanKernel_one_re hz)
    simp only [H, add_re, h0, h1]
  obtain ⟨η₂, hη₂_pos, hη₂_exp, hη₂_M⟩ :
      ∃ η₂ > 0, Real.exp η₂ ≤ 2 ∧ M * Real.exp η₂ ≤ M + ε / 2 := by
    have hpos_arg : 0 < min 2 ((M + ε / 2) / (M + ε / 4)) :=
      lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    refine ⟨Real.log (min 2 ((M + ε / 2) / (M + ε / 4))), Real.log_pos (lt_min (by norm_num)
      ((one_lt_div (by linarith)).mpr (by linarith))), ?_, ?_⟩
    · rw [Real.exp_log hpos_arg]; exact min_le_left _ _
    · rw [Real.exp_log hpos_arg]
      calc
        M * min 2 ((M + ε / 2) / (M + ε / 4))
          ≤ M * ((M + ε / 2) / (M + ε / 4)) := by gcongr; exact min_le_right _ _
        _ ≤ (M + ε / 4) * ((M + ε / 2) / (M + ε / 4)) := by gcongr; linarith
        _ = M + ε / 2 := mul_div_cancel₀ _ (by linarith)
  set η₁ : ℝ := (ε / 2) * (ε / (2 * (M + ε)))
  have hη₁_pos : 0 < η₁ := by positivity
  let boxMap : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + Complex.I * p.2
  let K : Set ℂ := boxMap '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1))
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hK_sub : K ⊆ HadamardThreeLines.verticalClosedStrip 0 1 := by
    rintro z ⟨p, hp, rfl⟩
    simpa [boxMap, HadamardThreeLines.verticalClosedStrip] using hp.1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous
      ((continuousOn_verticalClosedStrip hd).mono hK_sub)) η₁ hη₁_pos
  have h_small : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (min (min θ (1 - θ)) (min (1 / 2) δ₁)) :=
    Ioo_mem_nhdsGT (lt_min (lt_min hθ.1 (sub_pos.mpr hθ.2)) (lt_min (by norm_num) hδ₁_pos))
  obtain ⟨δ, hδ_int, hc₀, hc₁, hz₀, hz₁⟩ :=
    (h_small.and ((tendsto_hirschman_conv_one hφ₀_uc hφ₀_bdd (half_pos hη₂_pos)).and
      ((tendsto_hirschman_conv_one hφ₁_uc hφ₁_bdd (half_pos hη₂_pos)).and
        ((tendsto_hirschman_conv_zero hφ₀_bdd (half_pos hη₂_pos)).and
          (tendsto_hirschman_conv_zero hφ₁_bdd (half_pos hη₂_pos)))))).exists
  have hδ0 : 0 < δ := hδ_int.1
  have hδθ : δ < θ := lt_of_lt_of_le hδ_int.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1θ : δ < 1 - θ := lt_of_lt_of_le hδ_int.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hδhalf : δ < 1 / 2 := lt_of_lt_of_le hδ_int.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδ_int.2 ((min_le_right _ _).trans (min_le_right _ _))
  let G : ℂ → ℂ := fun z ↦ g z * Complex.exp (-H z)
  have hsub_closed : HadamardThreeLines.verticalClosedStrip δ (1 - δ) ⊆
      HadamardThreeLines.verticalStrip 0 1 := fun z hz ↦
    ⟨lt_of_lt_of_le hδ0 hz.1, lt_of_le_of_lt hz.2 (by linarith)⟩
  have hcl_sub := TauCeti.Complex.HadamardThreeLines.closure_verticalStrip_subset δ (1 - δ)
  have hstrip_sub := TauCeti.Complex.HadamardThreeLines.verticalStrip_subset_verticalClosedStrip
  have hG_diff : DiffContOnCl ℂ G (HadamardThreeLines.verticalStrip δ (1 - δ)) := by
    have h_cl_01 : closure (HadamardThreeLines.verticalStrip 0 1) =
        HadamardThreeLines.verticalClosedStrip 0 1 := by
      rw [HadamardThreeLines.verticalClosedStrip, HadamardThreeLines.verticalStrip,
        ← closure_Ioo zero_ne_one, ← closure_preimage_re]
    have hcexp : DifferentiableOn ℂ (fun z ↦ Complex.exp (-H z))
        (HadamardThreeLines.verticalStrip 0 1) := fun z hz ↦ (hH_diffOn z hz).neg.cexp
    refine ⟨(hd.1.mono (hsub_closed.trans' (hstrip_sub _ _))).mul
      (hcexp.mono (hsub_closed.trans' (hstrip_sub _ _))),
      (hd.2.mono (by rw [h_cl_01]; exact hcl_sub.trans (hsub_closed.trans (hstrip_sub _ _)))).mul
        (hcexp.continuousOn.mono (hcl_sub.trans hsub_closed))⟩
  have hG_bdd : BddAbove ((norm ∘ G) '' HadamardThreeLines.verticalClosedStrip δ (1 - δ)) := by
    refine ⟨M * Real.exp (2 * C₀), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzs := hsub_closed hz
    have hzre : z.re ∈ Ioo 0 1 := hzs
    have h1z : 1 - z.re ∈ Ioo 0 1 := ⟨sub_pos.mpr hzre.2, sub_lt_self 1 hzre.1⟩
    have hmul_le : ∀ {t I : ℝ}, t ∈ Ioo 0 1 → |I| ≤ C₀ → -(t * I) ≤ C₀ := by
      intro t I ht hI
      calc
        -(t * I) = t * (-I) := by ring
        _ ≤ t * |I| := mul_le_mul_of_nonneg_left (neg_le_abs I) ht.1.le
        _ ≤ 1 * C₀ := mul_le_mul ht.2.le hI (abs_nonneg I) zero_le_one
        _ = C₀ := one_mul C₀
    have hH_bound : -(H z).re ≤ 2 * C₀ := by
      rw [hH_re z hzs]
      linarith [hmul_le h1z (abs_integral_mul_hirschmanDensity_le h1z hφ₀_bdd z.im),
        hmul_le hzre (abs_integral_mul_hirschmanDensity_le hzre hφ₁_bdd z.im)]
    simp only [Function.comp_apply, G, norm_mul, Complex.norm_exp, neg_re]
    exact mul_le_mul (hM_bound z (hstrip_sub _ _ hzs)) (Real.exp_le_exp.mpr hH_bound)
      (Real.exp_pos _).le hM_nonneg
  have hG_left : ∀ z ∈ re ⁻¹' {δ}, ‖G z‖ ≤ M + ε := fun z hz ↦ by
    have hzre : z.re = δ := hz
    set y : ℝ := z.im
    have hzs : z ∈ HadamardThreeLines.verticalStrip 0 1 := by
      rw [HadamardThreeLines.verticalStrip, mem_preimage, hzre]
      exact ⟨hδ0, lt_trans hδhalf (by norm_num)⟩
    have hHy : |(H z).re - φ₀ y| < η₂ := by
      rw [hH_re z hzs, hzre]
      have htri := abs_add_le
        ((1 - δ) * (∫ s : ℝ, φ₀ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ₀ y)
        (δ * (∫ s : ℝ, φ₁ s * Real.hirschmanDensity δ (y - s)))
      have hring : (1 - δ) * (∫ s : ℝ, φ₀ s * Real.hirschmanDensity (1 - δ) (y - s)) +
          δ * (∫ s : ℝ, φ₁ s * Real.hirschmanDensity δ (y - s)) - φ₀ y =
          ((1 - δ) * (∫ s : ℝ, φ₀ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ₀ y) +
            δ * (∫ s : ℝ, φ₁ s * Real.hirschmanDensity δ (y - s)) := by ring
      rw [hring]
      linarith [hc₀ y, hz₁ y]
    simp only [G, norm_mul, Complex.norm_exp, neg_re]
    refine hirschman_edge_bound hM_nonneg hε hη₁_pos hη₂_exp hη₂_M rfl
      (hM_bound z (hstrip_sub _ _ hzs)) (norm_nonneg _) (fun hy ↦ ?_)
      (by linarith [(abs_lt.mp hHy).1]) (hbdd0 y)
    have hz_eq : z = (δ : ℂ) + Complex.I * y := by apply Complex.ext <;> simp [hzre, y]
    have hzK : z ∈ K := ⟨(δ, y), ⟨⟨hδ0.le, by linarith⟩, abs_le.mp hy⟩, hz_eq.symm⟩
    have hyK : Complex.I * y ∈ K :=
      ⟨(0, y), ⟨⟨le_rfl, zero_le_one⟩, abs_le.mp hy⟩, by simp [boxMap]⟩
    have hdist : dist z (Complex.I * y) < δ₁ := by
      rw [dist_eq_norm, hz_eq, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ0]
      exact hδ1
    linarith [norm_sub_norm_le (g z) (g (Complex.I * y)),
      show ‖g z - g (Complex.I * y)‖ < η₁ from
        by simpa [dist_eq_norm] using hδ₁ z hzK _ hyK hdist]
  have hG_right : ∀ z ∈ re ⁻¹' {1 - δ}, ‖G z‖ ≤ M + ε := fun z hz ↦ by
    have hzre : z.re = 1 - δ := hz
    set y : ℝ := z.im
    have hzs : z ∈ HadamardThreeLines.verticalStrip 0 1 := by
      rw [HadamardThreeLines.verticalStrip, mem_preimage, hzre]; exact ⟨by linarith, by linarith⟩
    have hHy : |(H z).re - φ₁ y| < η₂ := by
      rw [hH_re z hzs, hzre, show 1 - (1 - δ) = δ by ring]
      have htri := abs_add_le
        ((1 - δ) * (∫ s : ℝ, φ₁ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ₁ y)
        (δ * (∫ s : ℝ, φ₀ s * Real.hirschmanDensity δ (y - s)))
      have hring : δ * (∫ s : ℝ, φ₀ s * Real.hirschmanDensity δ (y - s)) +
          (1 - δ) * (∫ s : ℝ, φ₁ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ₁ y =
          ((1 - δ) * (∫ s : ℝ, φ₁ s * Real.hirschmanDensity (1 - δ) (y - s)) - φ₁ y) +
            δ * (∫ s : ℝ, φ₀ s * Real.hirschmanDensity δ (y - s)) := by ring
      rw [hring]
      linarith [hc₁ y, hz₀ y]
    simp only [G, norm_mul, Complex.norm_exp, neg_re]
    refine hirschman_edge_bound hM_nonneg hε hη₁_pos hη₂_exp hη₂_M rfl
      (hM_bound z (hstrip_sub _ _ hzs)) (norm_nonneg _) (fun hy ↦ ?_)
      (by linarith [(abs_lt.mp hHy).1]) (hbdd1 y)
    have hz_eq : z = ((1 - δ : ℝ) : ℂ) + Complex.I * y := by
      apply Complex.ext <;> simp [hzre, y]
    have hzK : z ∈ K := ⟨(1 - δ, y), ⟨⟨by linarith, by linarith⟩, abs_le.mp hy⟩, hz_eq.symm⟩
    have hyK : 1 + Complex.I * y ∈ K :=
      ⟨(1, y), ⟨⟨zero_le_one, le_rfl⟩, abs_le.mp hy⟩, by simp [boxMap]⟩
    have hdist : dist z (1 + Complex.I * y) < δ₁ := by
      rw [dist_eq_norm, hz_eq,
        show ((1 - δ : ℝ) : ℂ) + Complex.I * y - (1 + Complex.I * y) = (-δ : ℝ) by
          push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
      exact hδ1
    linarith [norm_sub_norm_le (g z) (g (1 + Complex.I * y)),
      show ‖g z - g (1 + Complex.I * y)‖ < η₁ from
        by simpa [dist_eq_norm] using hδ₁ z hzK _ hyK hdist]
  have hθ_mem : (θ : ℂ) ∈ HadamardThreeLines.verticalClosedStrip δ (1 - δ) := by
    simp only [HadamardThreeLines.verticalClosedStrip, mem_preimage, ofReal_re, mem_Icc]
    exact ⟨hδθ.le, le_sub_comm.mpr hδ1θ.le⟩
  have hHadamard := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (by linarith : δ < 1 - δ) hθ_mem hG_diff hG_bdd hG_left hG_right
  have hrhs_eq : (M + ε) ^ (1 - ((θ : ℂ).re - δ) / (1 - δ - δ)) *
      (M + ε) ^ (((θ : ℂ).re - δ) / (1 - δ - δ)) = M + ε := by
    rw [← Real.rpow_add hMε_pos]; simp
  rw [hrhs_eq] at hHadamard
  have hGθ : ‖G θ‖ = ‖g θ‖ * Real.exp (-(H θ).re) := by simp [G, Complex.norm_exp]
  rw [hGθ, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] at hHadamard
  have hHθ : (H θ).re = (1 - θ) * (∫ s : ℝ, φ₀ s * Real.hirschmanDensity (1 - θ) s) +
      θ * (∫ s : ℝ, φ₁ s * Real.hirschmanDensity θ s) := by
    have h := hH_re θ (by simpa using hθ)
    simp only [ofReal_re, ofReal_im, zero_sub] at h
    have hc0 : (fun s : ℝ ↦ φ₀ s * Real.hirschmanDensity (1 - θ) (-s)) =
        fun s : ℝ ↦ φ₀ s * Real.hirschmanDensity (1 - θ) s := by
      ext s; rw [Real.hirschmanDensity_neg]
    have hc1 : (fun s : ℝ ↦ φ₁ s * Real.hirschmanDensity θ (-s)) =
        fun s : ℝ ↦ φ₁ s * Real.hirschmanDensity θ s := by
      ext s; rw [Real.hirschmanDensity_neg]
    rwa [hc0, hc1] at h
  rwa [← hHθ]

private lemma integrable_hirschmanDensity_mul_log_add_eps {f : ℝ → ℝ} {α M ε : ℝ}
    (hα : α ∈ Ioo 0 1) (hε : 0 < ε) (hf_cont : Continuous f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M) :
    Integrable (fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s + ε)) := by
  have hlog_cont : Continuous fun s : ℝ ↦ Real.log (f s + ε) :=
    Real.continuousOn_log.comp_continuous (hf_cont.add continuous_const)
      (fun s ↦ (add_pos_of_nonneg_of_pos (hf_nonneg s) hε).ne')
  refine ((Real.integrable_hirschmanDensity hα).const_mul
      (max |Real.log ε| |Real.log (M + ε)|)).mono' ?_ ?_
  · exact ((Real.continuous_hirschmanDensity hα).mul hlog_cont).aestronglyMeasurable
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.hirschmanDensity_nonneg hα)]
  have h1 := Real.log_le_log hε (by linarith [hf_nonneg s] : ε ≤ f s + ε)
  have h2 := Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) hε)
    (by linarith [hf_bdd s] : f s + ε ≤ M + ε)
  have habs : |Real.log (f s + ε)| ≤ max |Real.log ε| |Real.log (M + ε)| := by
    refine abs_le.mpr ⟨?_, h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    linarith [neg_le_abs (Real.log ε), le_max_left |Real.log ε| |Real.log (M + ε)|]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right habs (Real.hirschmanDensity_nonneg hα)

private lemma hirschman_eps_cutoff_tendsto {f : ℝ → ℝ} {α M ε : ℝ}
    (hα : α ∈ Ioo 0 1) (hε : 0 < ε) (hf_cont : Continuous f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M) :
    Tendsto (fun n : ℕ ↦ ∫ s : ℝ, hirschmanCutoff ((n : ℝ) + 1) s *
        (Real.log (f s + ε) - Real.log (M + ε)) * Real.hirschmanDensity α s) atTop
      (𝓝 (∫ s : ℝ, (Real.log (f s + ε) - Real.log (M + ε)) * Real.hirschmanDensity α s)) := by
  have hlog_cont : Continuous fun s : ℝ ↦ Real.log (f s + ε) :=
    Real.continuousOn_log.comp_continuous (hf_cont.add continuous_const)
      (fun s ↦ (add_pos_of_nonneg_of_pos (hf_nonneg s) hε).ne')
  set C₀ : ℝ := Real.log (M + ε) - Real.log ε
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun s ↦ C₀ * Real.hirschmanDensity α s)
    (fun n ↦ (((continuous_hirschmanCutoff ((n : ℝ) + 1)).mul
      (hlog_cont.sub continuous_const)).mul
      (Real.continuous_hirschmanDensity hα)).aestronglyMeasurable)
    ((Real.integrable_hirschmanDensity hα).const_mul C₀) (fun n ↦ ?_) ?_
  · filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.hirschmanDensity_nonneg hα)]
    exact mul_le_mul_of_nonneg_right (cutoff_log_bdd hε hf_nonneg hf_bdd s)
      (Real.hirschmanDensity_nonneg hα)
  · filter_upwards with s
    refine Tendsto.mul_const _ ?_
    have h_ev : ∀ᶠ n : ℕ in atTop, hirschmanCutoff ((n : ℝ) + 1) s *
        (Real.log (f s + ε) - Real.log (M + ε)) =
        Real.log (f s + ε) - Real.log (M + ε) := by
      obtain ⟨N, hN⟩ := exists_nat_ge |s|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : |s| ≤ ((n : ℝ) + 1) - 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [hirschmanCutoff_eq_one hle, one_mul]
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ hn ↦ hn.symm)

private lemma hirschman_eps_sub_log_eq {f : ℝ → ℝ} {α M ε : ℝ}
    (hα : α ∈ Ioo 0 1) (hε : 0 < ε) (hf_cont : Continuous f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M) :
    ∫ s : ℝ, (Real.log (f s + ε) - Real.log (M + ε)) * Real.hirschmanDensity α s =
      (∫ s : ℝ, Real.hirschmanDensity α s * Real.log (f s + ε)) - Real.log (M + ε) := by
  have h_bdd := integrable_hirschmanDensity_mul_log_add_eps hα hε hf_cont hf_nonneg hf_bdd
  have h_const : Integrable (fun s : ℝ ↦ Real.log (M + ε) * Real.hirschmanDensity α s) :=
    (Real.integrable_hirschmanDensity hα).const_mul _
  have h_rw : (fun s : ℝ ↦ (Real.log (f s + ε) - Real.log (M + ε)) * Real.hirschmanDensity α s) =
      fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s + ε) -
        Real.log (M + ε) * Real.hirschmanDensity α s := by ext s; ring
  rw [h_rw, integral_sub h_bdd h_const, integral_const_mul, Real.integral_hirschmanDensity hα,
    mul_one]

/-- Epsilon-regularized scalar Hirschman strip interpolation inequality: for any bounded function
`g` continuous on `verticalClosedStrip 0 1` and holomorphic on `verticalStrip 0 1`, any
`θ ∈ Set.Ioo 0 1`, and any `ε > 0`, `‖g θ‖` is bounded by the exponential of the Poisson-Hirschman
weighted average of `log (‖g (I * s)‖ + ε)` and `log (‖g (1 + I * s)‖ + ε)`. -/
theorem norm_le_exp_hirschman_eps {g : ℂ → ℂ}
    (hd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    ‖g θ‖ ≤ Real.exp
      ((1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log (‖g (Complex.I * s)‖ + ε)) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log (‖g (1 + Complex.I * s)‖ + ε))) := by
  set M : ℝ := sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1)
  obtain ⟨_, hM_nonneg, hcont0, hcont1, hbdd0, hbdd1⟩ := strip_norm_boundary_data hd hB
  have hMε_pos : 0 < M + ε := add_pos_of_nonneg_of_pos hM_nonneg hε
  have h1θ : 1 - θ ∈ Ioo 0 1 := ⟨sub_pos.mpr hθ.2, sub_lt_self 1 hθ.1⟩
  have hlim0 := hirschman_eps_cutoff_tendsto h1θ hε hcont0 (fun _ ↦ norm_nonneg _) hbdd0
  have hlim1 := hirschman_eps_cutoff_tendsto hθ hε hcont1 (fun _ ↦ norm_nonneg _) hbdd1
  have h_rhs_lim := (Real.continuous_exp.continuousAt.tendsto.comp
    ((hlim0.const_mul (1 - θ)).add (hlim1.const_mul θ))).const_mul (M + ε)
  have h_pass := le_of_tendsto_of_tendsto' tendsto_const_nhds h_rhs_lim (fun n : ℕ ↦
    norm_le_exp_hirschman_eps_cutoff hd hB hθ hε (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1))
  rw [hirschman_eps_sub_log_eq h1θ hε hcont0 (fun _ ↦ norm_nonneg _) hbdd0,
    hirschman_eps_sub_log_eq hθ hε hcont1 (fun _ ↦ norm_nonneg _) hbdd1] at h_pass
  nth_rw 1 [← Real.exp_log hMε_pos] at h_pass
  rw [← Real.exp_add] at h_pass
  refine h_pass.trans_eq ?_
  congr 1; ring

private lemma integral_hirschmanDensity_mul_sub_log {f : ℝ → ℝ} {α M ε : ℝ}
    (hα : α ∈ Ioo 0 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf_cont : Continuous f) (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M) :
    (0 ≤ ∫ s : ℝ, Real.hirschmanDensity α s * (Real.log (M + 1) - Real.log (f s + ε))) ∧
    ∫ s : ℝ, Real.hirschmanDensity α s * (Real.log (M + 1) - Real.log (f s + ε)) =
      Real.log (M + 1) - ∫ s : ℝ, Real.hirschmanDensity α s * Real.log (f s + ε) := by
  have hint := integrable_hirschmanDensity_mul_log_add_eps hα hε hf_cont hf_nonneg hf_bdd
  refine ⟨integral_nonneg fun s ↦ mul_nonneg (Real.hirschmanDensity_nonneg hα) ?_, ?_⟩
  · exact sub_nonneg.mpr (Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) hε)
      (by linarith [hf_bdd s]))
  · have h_rw :
        (fun s : ℝ ↦ Real.hirschmanDensity α s * (Real.log (M + 1) - Real.log (f s + ε))) =
        fun s : ℝ ↦ Real.log (M + 1) * Real.hirschmanDensity α s -
          Real.hirschmanDensity α s * Real.log (f s + ε) := by ext s; ring
    rw [h_rw, integral_sub ((Real.integrable_hirschmanDensity hα).const_mul _) hint,
      integral_const_mul, Real.integral_hirschmanDensity hα, mul_one]

private lemma log_norm_integrable_and_limit {f : ℝ → ℝ} {α M C : ℝ}
    (hα : α ∈ Ioo 0 1) (hM_nonneg : 0 ≤ M) (hf_cont : Continuous f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (hf_bdd : ∀ s, f s ≤ M)
    (h_eps_bound : ∀ n : ℕ, ∫ s : ℝ, Real.hirschmanDensity α s *
      (Real.log (M + 1) - Real.log (f s + 1 / ((n : ℝ) + 1))) ≤ C) :
    Integrable (fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s)) ∧
    Tendsto (fun n : ℕ ↦ ∫ s : ℝ, Real.hirschmanDensity α s *
      Real.log (f s + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (∫ s : ℝ, Real.hirschmanDensity α s * Real.log (f s))) := by
  let u : ℕ → ℝ → ℝ := fun n s ↦ Real.hirschmanDensity α s *
    (Real.log (M + 1) - Real.log (f s + 1 / ((n : ℝ) + 1)))
  let uLim : ℝ → ℝ := fun s ↦ Real.hirschmanDensity α s * (Real.log (M + 1) - Real.log (f s))
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hε_le_one : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith) (by positivity)
  have hu_nonneg : ∀ n s, 0 ≤ u n s := fun n s ↦ mul_nonneg (Real.hirschmanDensity_nonneg hα)
    (sub_nonneg.mpr (Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) (hε_pos n))
      (by linarith [hf_bdd s, hε_le_one n])))
  have hu_mono : ∀ s, Monotone (fun n ↦ u n s) := by
    intro s m n hmn
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
    have hlog : Real.log (f s + 1 / ((n : ℝ) + 1)) ≤ Real.log (f s + 1 / ((m : ℝ) + 1)) :=
      Real.log_le_log (add_pos_of_nonneg_of_pos (hf_nonneg s) (hε_pos n)) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.hirschmanDensity_nonneg hα)
  have hu_cont : ∀ n : ℕ, Continuous (u n) := fun n ↦
    (Real.continuous_hirschmanDensity hα).mul (continuous_const.sub
      (Real.continuousOn_log.comp_continuous (hf_cont.add continuous_const)
        (fun s ↦ (add_pos_of_nonneg_of_pos (hf_nonneg s) (hε_pos n)).ne')))
  have hu_int : ∀ n : ℕ, Integrable (u n) := fun n ↦ by
    refine ((Real.integrable_hirschmanDensity hα).mul_const
      (Real.log (M + 1) - Real.log (1 / ((n : ℝ) + 1)))).mono'
      (hu_cont n).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (hu_nonneg n s)]
    have hlog : Real.log (1 / ((n : ℝ) + 1)) ≤ Real.log (f s + 1 / ((n : ℝ) + 1)) :=
      Real.log_le_log (hε_pos n) (by linarith [hf_nonneg s])
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.hirschmanDensity_nonneg hα)
  let G : ℕ → ℝ → ENNReal := fun n s ↦ ENNReal.ofReal (u n s)
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦ (hu_cont n).measurable.ennreal_ofReal
  have h_lint_lt_top : ∫⁻ s : ℝ, (⨆ n, G n s) ∂volume < ⊤ := by
    have h_le : ∫⁻ s : ℝ, (⨆ n, G n s) ∂volume ≤ ENNReal.ofReal C := by
      rw [MeasureTheory.lintegral_iSup hG_meas
        (fun _ _ hmn s ↦ ENNReal.ofReal_le_ofReal (hu_mono s hmn))]
      refine iSup_le fun n ↦ ?_
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hu_int n)
        (Eventually.of_forall (hu_nonneg n))]
      exact ENNReal.ofReal_le_ofReal (h_eps_bound n)
    exact lt_of_le_of_lt h_le ENNReal.ofReal_lt_top
  have h_ae_pos : ∀ᵐ s ∂volume, 0 < f s := by
    filter_upwards [MeasureTheory.ae_lt_top (Measurable.iSup hG_meas) h_lint_lt_top.ne] with s hs
    refine lt_of_le_of_ne (hf_nonneg s) (fun h0 ↦ ?_)
    have h_log_nat : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_u_eq : (fun n : ℕ ↦ u n s) = fun n : ℕ ↦
        Real.hirschmanDensity α s * (Real.log ((n : ℝ) + 1) + Real.log (M + 1)) := by
      ext n
      simp only [u, ← h0, zero_add, one_div, Real.log_inv, sub_neg_eq_add, add_comm]
    have h_atTop : Tendsto (fun n ↦ u n s) atTop atTop := by
      rw [h_u_eq]
      exact (h_log_nat.atTop_add tendsto_const_nhds).const_mul_atTop
        (Real.hirschmanDensity_pos hα)
    set B : ℝ := (⨆ n, G n s).toReal + 1
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp h_atTop B).exists
    have hB_le : B ≤ (⨆ m, G m s).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
      calc
        ENNReal.ofReal B ≤ G n s := ENNReal.ofReal_le_ofReal hn
        _ ≤ ⨆ m, G m s := le_iSup (fun m ↦ G m s) n
        _ = ENNReal.ofReal (⨆ m, G m s).toReal := (ENNReal.ofReal_toReal hs.ne).symm
    linarith
  have huLim_nonneg : ∀ s, 0 ≤ uLim s := fun s ↦ by
    have hlog : Real.log (f s) ≤ Real.log (M + 1) := by
      by_cases h0 : f s = 0
      · rw [h0, Real.log_zero]; exact Real.log_nonneg (by linarith)
      · exact Real.log_le_log (lt_of_le_of_ne (hf_nonneg s) (Ne.symm h0)) (by linarith [hf_bdd s])
    exact mul_nonneg (Real.hirschmanDensity_nonneg hα) (sub_nonneg.mpr hlog)
  have hu_lim_pt : ∀ s, 0 < f s → Tendsto (fun n : ℕ ↦ u n s) atTop (𝓝 (uLim s)) := fun s hs ↦ by
    have h_arg : Tendsto (fun n : ℕ ↦ f s + 1 / ((n : ℝ) + 1)) atTop (𝓝 (f s)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_const_nhds.mul
      (tendsto_const_nhds.sub ((Real.continuousAt_log hs.ne').tendsto.comp h_arg))
  have huLim_int : Integrable uLim := by
    refine ⟨((Real.continuous_hirschmanDensity hα).measurable.mul
      (measurable_const.sub (Real.measurable_log.comp hf_cont.measurable))).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have h_ae_le : (fun s ↦ ‖uLim s‖ₑ) ≤ᵐ[volume] (fun s ↦ ⨆ n, G n s) := by
      filter_upwards [h_ae_pos] with s hs
      rw [Real.eNorm_of_nonneg (huLim_nonneg s)]
      exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu_lim_pt s hs))
        (Eventually.of_forall fun n ↦ le_iSup (fun m ↦ G m s) n)
    exact lt_of_le_of_lt (lintegral_mono_ae h_ae_le) h_lint_lt_top
  have h_base_int : Integrable (fun s : ℝ ↦ Real.log (M + 1) * Real.hirschmanDensity α s) :=
    (Real.integrable_hirschmanDensity hα).const_mul _
  have h_flog_eq : (fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s)) =
      fun s : ℝ ↦ Real.log (M + 1) * Real.hirschmanDensity α s - uLim s := by
    ext s; simp only [uLim]; ring
  refine ⟨by rw [h_flog_eq]; exact h_base_int.sub huLim_int, ?_⟩
  have h_lim_u : Tendsto (fun n : ℕ ↦ ∫ s : ℝ, u n s) atTop (𝓝 (∫ s : ℝ, uLim s)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence uLim
      (fun n ↦ (hu_cont n).aestronglyMeasurable) huLim_int (fun n ↦ ?_) ?_
    · filter_upwards [h_ae_pos] with s hs
      rw [Real.norm_of_nonneg (hu_nonneg n s)]
      have hlog := Real.log_le_log hs (by linarith [hε_pos n] : f s ≤ f s + 1 / ((n : ℝ) + 1))
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.hirschmanDensity_nonneg hα)
    · filter_upwards [h_ae_pos] with s hs; exact hu_lim_pt s hs
  have h_int_un : ∀ n : ℕ, ∫ s : ℝ, Real.hirschmanDensity α s *
      Real.log (f s + 1 / ((n : ℝ) + 1)) =
      (∫ s : ℝ, Real.log (M + 1) * Real.hirschmanDensity α s) - ∫ s : ℝ, u n s := fun n ↦ by
    have heq : (fun s : ℝ ↦ Real.hirschmanDensity α s * Real.log (f s + 1 / ((n : ℝ) + 1))) =
        fun s : ℝ ↦ Real.log (M + 1) * Real.hirschmanDensity α s - u n s := by
      ext s; simp only [u]; ring
    rw [heq, integral_sub h_base_int (hu_int n)]
  simp_rw [h_int_un]
  rw [h_flog_eq, integral_sub h_base_int huLim_int]
  exact tendsto_const_nhds.sub h_lim_u

/-- Scalar Hirschman logarithmic strip interpolation inequality: if `g` is bounded and continuous
on `verticalClosedStrip 0 1`, holomorphic on `verticalStrip 0 1`, `θ ∈ Set.Ioo 0 1`, and
`g θ ≠ 0`, then both boundary log-densities are integrable and `Real.log ‖g θ‖` is bounded above
by their convex combination. -/
theorem log_norm_le_hirschman {g : ℂ → ℂ}
    (hd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (hgθ : g θ ≠ 0) :
    Integrable (fun s : ℝ ↦ Real.hirschmanDensity (1 - θ) s *
        Real.log ‖g (Complex.I * s)‖) ∧
      Integrable (fun s : ℝ ↦ Real.hirschmanDensity θ s *
        Real.log ‖g (1 + Complex.I * s)‖) ∧
      Real.log ‖g θ‖ ≤
        (1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
            Real.log ‖g (Complex.I * s)‖) +
          θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
            Real.log ‖g (1 + Complex.I * s)‖) := by
  set M : ℝ := sSup ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1)
  obtain ⟨_, hM_nonneg, hcont0, hcont1, hbdd0, hbdd1⟩ := strip_norm_boundary_data hd hB
  have h1θ : 1 - θ ∈ Ioo 0 1 := ⟨sub_pos.mpr hθ.2, sub_lt_self 1 hθ.1⟩
  have h_eps_log : ∀ n : ℕ, Real.log ‖g θ‖ ≤
      (1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log (‖g (Complex.I * s)‖ + 1 / ((n : ℝ) + 1))) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log (‖g (1 + Complex.I * s)‖ + 1 / ((n : ℝ) + 1))) := fun n ↦ by
    have hnorm := norm_le_exp_hirschman_eps hd hB hθ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    calc
      Real.log ‖g θ‖ ≤ Real.log (Real.exp _) := Real.log_le_log (norm_pos_iff.mpr hgθ) hnorm
      _ = _ := Real.log_exp _
  have hJ0 : ∀ n : ℕ,
      (0 ≤ ∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
        (Real.log (M + 1) - Real.log (‖g (Complex.I * s)‖ + 1 / ((n : ℝ) + 1)))) ∧
      ∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
        (Real.log (M + 1) - Real.log (‖g (Complex.I * s)‖ + 1 / ((n : ℝ) + 1))) =
        Real.log (M + 1) - ∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log (‖g (Complex.I * s)‖ + 1 / ((n : ℝ) + 1)) := fun n ↦
    integral_hirschmanDensity_mul_sub_log h1θ (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity)) hcont0 (fun _ ↦ norm_nonneg _) hbdd0
  have hJ1 : ∀ n : ℕ,
      (0 ≤ ∫ s : ℝ, Real.hirschmanDensity θ s *
        (Real.log (M + 1) - Real.log (‖g (1 + Complex.I * s)‖ + 1 / ((n : ℝ) + 1)))) ∧
      ∫ s : ℝ, Real.hirschmanDensity θ s *
        (Real.log (M + 1) - Real.log (‖g (1 + Complex.I * s)‖ + 1 / ((n : ℝ) + 1))) =
        Real.log (M + 1) - ∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log (‖g (1 + Complex.I * s)‖ + 1 / ((n : ℝ) + 1)) := fun n ↦
    integral_hirschmanDensity_mul_sub_log hθ (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity)) hcont1 (fun _ ↦ norm_nonneg _) hbdd1
  have h_sum_diff : ∀ n : ℕ,
      (1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          (Real.log (M + 1) - Real.log (‖g (Complex.I * s)‖ + 1 / ((n : ℝ) + 1)))) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          (Real.log (M + 1) - Real.log (‖g (1 + Complex.I * s)‖ + 1 / ((n : ℝ) + 1)))) ≤
        Real.log (M + 1) - Real.log ‖g θ‖ := fun n ↦ by
    rw [(hJ0 n).2, (hJ1 n).2]; linarith [h_eps_log n]
  obtain ⟨hInt0, hLim0⟩ := log_norm_integrable_and_limit
    (C := (Real.log (M + 1) - Real.log ‖g θ‖) / (1 - θ)) h1θ hM_nonneg hcont0
    (fun _ ↦ norm_nonneg _) hbdd0 fun n ↦ by
      rw [le_div_iff₀ h1θ.1, mul_comm]; linarith [h_sum_diff n, mul_nonneg hθ.1.le (hJ1 n).1]
  obtain ⟨hInt1, hLim1⟩ := log_norm_integrable_and_limit
    (C := (Real.log (M + 1) - Real.log ‖g θ‖) / θ) hθ hM_nonneg hcont1
    (fun _ ↦ norm_nonneg _) hbdd1 fun n ↦ by
      rw [le_div_iff₀ hθ.1, mul_comm]; linarith [h_sum_diff n, mul_nonneg h1θ.1.le (hJ0 n).1]
  exact ⟨hInt0, hInt1, ge_of_tendsto ((hLim0.const_mul (1 - θ)).add (hLim1.const_mul θ))
    (Eventually.of_forall h_eps_log)⟩

/-- Unconditional exponential Hirschman strip interpolation inequality: for any bounded function
`g` continuous on `verticalClosedStrip 0 1` and holomorphic on `verticalStrip 0 1`, and any
`θ ∈ Set.Ioo 0 1`, `‖g θ‖` is bounded by `Real.exp` of the Hirschman boundary log-integral
average. -/
theorem norm_le_exp_hirschman {g : ℂ → ℂ}
    (hd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ‖g θ‖ ≤ Real.exp
      ((1 - θ) * (∫ s : ℝ, Real.hirschmanDensity (1 - θ) s *
          Real.log ‖g (Complex.I * s)‖) +
        θ * (∫ s : ℝ, Real.hirschmanDensity θ s *
          Real.log ‖g (1 + Complex.I * s)‖)) := by
  by_cases hgθ : g θ = 0
  · rw [hgθ, norm_zero]; exact (Real.exp_pos _).le
  · obtain ⟨_, _, hlog⟩ := log_norm_le_hirschman hd hB hθ hgθ
    exact (Real.exp_log (norm_pos_iff.mpr hgθ)).symm.trans_le (Real.exp_le_exp.mpr hlog)

end Complex
