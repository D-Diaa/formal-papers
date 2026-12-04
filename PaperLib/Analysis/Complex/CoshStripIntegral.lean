module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hyperbolic Secant Strip Integral Formula for Bounded Holomorphic Functions

For a bounded function `f : ℂ → ℂ` that is continuous on the closed vertical strip
`|Re z| ≤ 1 / 4` and holomorphic on the open vertical strip `|Re z| < 1 / 4`, integrating
`f(z) / sin(2πz)` around concentric rectangles `[-a, a] × [-R, R]` (`0 < a < 1 / 4`, `R > 0`)
isolates the residue `(2π)⁻¹ f(0)` at the origin while the horizontal boundary integrals decay
exponentially as `O((sinh(2πR))⁻¹)` and the vertical boundary integrals converge to hyperbolic
secant integrals along `Re z = ±1 / 4`. This establishes the Poisson and Cauchy integral
representation

`f 0 = (1 / 2) * ∫ t : ℝ, (f (1 / 4 + t * I) + f (-1 / 4 + t * I)) * sechTwoPiDensity t`

with normalized probability weight `sechTwoPiDensity t = 2 * (Real.cosh (2 * π * t))⁻¹`.

## Main declarations

* `Complex.sechTwoPiDensity`, `Complex.sechTwoPiDensity_def`, `Complex.sechTwoPiDensity_zero`,
  `Complex.sechTwoPiDensity_neg`, `Complex.sechTwoPiDensity_pos`,
  `Complex.sechTwoPiDensity_nonneg`, `Complex.sechTwoPiDensity_le_two`,
  `Complex.continuous_sechTwoPiDensity`: normalized hyperbolic secant weight
  `t ↦ 2 * (cosh (2πt))⁻¹` and its pointwise properties.
* `Complex.integrable_sechTwoPiDensity`, `Complex.integral_sechTwoPiDensity`: integrability and
  unit normalization `∫ t : ℝ, sechTwoPiDensity t = 1` over `ℝ`.
* `Complex.integrable_add_mul_sechTwoPiDensity`, `Complex.integral_cosh_inv_strip`,
  `Complex.re_integral_cosh_inv_strip`, `Complex.norm_zero_le_integral_sechTwoPiDensity`:
  boundary integrability, complex and real-part strip evaluation formulas at `0`, and the
  resulting hyperbolic-secant triangle bound on `‖f 0‖`.
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Complex

public section

/-! ### 1. Normalized hyperbolic secant density on `ℝ` -/

/-- The normalized hyperbolic secant probability density `t ↦ 2 * (cosh (2πt))⁻¹` on `ℝ`,
arising as the vertical-strip Poisson kernel at the origin on `|Re z| ≤ 1 / 4`. -/
noncomputable def sechTwoPiDensity (t : ℝ) : ℝ := 2 * (Real.cosh (2 * Real.pi * t))⁻¹

/-- Explicit formula for `Complex.sechTwoPiDensity`. -/
theorem sechTwoPiDensity_def (t : ℝ) :
    sechTwoPiDensity t = 2 * (Real.cosh (2 * Real.pi * t))⁻¹ := by rfl

/-- Evaluation of `Complex.sechTwoPiDensity` at `0`. -/
@[simp] theorem sechTwoPiDensity_zero : sechTwoPiDensity 0 = 2 := by simp [sechTwoPiDensity]

/-- Evenness of `Complex.sechTwoPiDensity`. -/
@[simp] theorem sechTwoPiDensity_neg (t : ℝ) : sechTwoPiDensity (-t) = sechTwoPiDensity t := by
  simp [sechTwoPiDensity, Real.cosh_neg]

/-- Strict positivity of `Complex.sechTwoPiDensity` on `ℝ`. -/
theorem sechTwoPiDensity_pos (t : ℝ) : 0 < sechTwoPiDensity t := by
  exact mul_pos zero_lt_two (inv_pos.mpr (Real.cosh_pos (2 * Real.pi * t)))

/-- Nonnegativity of `Complex.sechTwoPiDensity`. -/
theorem sechTwoPiDensity_nonneg (t : ℝ) : 0 ≤ sechTwoPiDensity t := by
  exact (sechTwoPiDensity_pos t).le

/-- Pointwise upper bound `sechTwoPiDensity t ≤ 2`, attained at `t = 0`. -/
theorem sechTwoPiDensity_le_two (t : ℝ) : sechTwoPiDensity t ≤ 2 := by
  rw [sechTwoPiDensity_def]
  have hcosh : 1 ≤ Real.cosh (2 * Real.pi * t) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (2 * Real.pi * t),
      sq_nonneg (Real.sinh (2 * Real.pi * t)), Real.cosh_pos (2 * Real.pi * t)]
  linarith [inv_le_one_of_one_le₀ hcosh]

/-- Continuity of `Complex.sechTwoPiDensity` on `ℝ`. -/
theorem continuous_sechTwoPiDensity : Continuous sechTwoPiDensity :=
  continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
    fun _ ↦ (Real.cosh_pos _).ne')

private noncomputable def sechAntideriv (t : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan (Real.exp (2 * Real.pi * t))

private lemma hasDerivAt_sechAntideriv (t : ℝ) :
    HasDerivAt sechAntideriv (sechTwoPiDensity t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hexp := (Real.hasDerivAt_exp (2 * Real.pi * t)).comp t hlin
  have harc := (Real.hasDerivAt_arctan (Real.exp (2 * Real.pi * t))).scomp t hexp
  have hmul : HasDerivAt sechAntideriv
      ((2 / Real.pi) * ((Real.exp (2 * Real.pi * t) * (2 * Real.pi)) •
        (1 / (1 + Real.exp (2 * Real.pi * t) ^ 2)))) t := harc.const_mul (2 / Real.pi)
  refine hmul.congr_deriv ?_
  simp only [smul_eq_mul]
  rw [sechTwoPiDensity_def, Real.cosh_eq, Real.exp_neg]
  have hexp_ne : Real.exp (2 * Real.pi * t) ≠ 0 := (Real.exp_pos _).ne'
  have hsum_ne : Real.exp (2 * Real.pi * t) + (Real.exp (2 * Real.pi * t))⁻¹ ≠ 0 :=
    (add_pos (Real.exp_pos _) (inv_pos.mpr (Real.exp_pos _))).ne'
  field_simp [Real.pi_ne_zero, hexp_ne, hsum_ne]; ring

private lemma tendsto_sechAntideriv_atTop : Tendsto sechAntideriv atTop (𝓝 1) := by
  have hlin := Tendsto.const_mul_atTop (mul_pos zero_lt_two Real.pi_pos) (tendsto_id (α := ℝ))
  have harc := (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp
    (Real.tendsto_exp_atTop.comp hlin)
  have hmul : Tendsto sechAntideriv atTop (𝓝 ((2 / Real.pi) * (Real.pi / 2))) :=
    harc.const_mul (2 / Real.pi)
  have hone : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rwa [hone] at hmul

private lemma tendsto_sechAntideriv_atBot : Tendsto sechAntideriv atBot (𝓝 0) := by
  have hexp := Real.tendsto_exp_atBot.comp
    ((tendsto_id (α := ℝ)).const_mul_atBot (mul_pos zero_lt_two Real.pi_pos))
  have harc : Tendsto (fun t : ℝ ↦ Real.arctan (Real.exp (2 * Real.pi * t))) atBot (𝓝 0) := by
    rw [← Real.arctan_zero]; exact (Real.continuous_arctan.tendsto 0).comp hexp
  have hmul : Tendsto sechAntideriv atBot (𝓝 ((2 / Real.pi) * 0)) := harc.const_mul (2 / Real.pi)
  simpa using hmul

/-- Integrability of `Complex.sechTwoPiDensity` over `ℝ` with respect to Lebesgue measure. -/
theorem integrable_sechTwoPiDensity : Integrable sechTwoPiDensity := by
  have h_ioi : IntegrableOn sechTwoPiDensity (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_sechAntideriv x)
      (fun x _ ↦ sechTwoPiDensity_nonneg x) tendsto_sechAntideriv_atTop
  have h_iic : IntegrableOn sechTwoPiDensity (Iic 0) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (sechAntideriv 0) 0
      (fun _ ↦ continuous_sechTwoPiDensity.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_id ?_
    have hlim : Tendsto (fun i : ℝ ↦ sechAntideriv 0 - sechAntideriv i)
        atBot (𝓝 (sechAntideriv 0)) := by
      simpa using tendsto_const_nhds.sub tendsto_sechAntideriv_atBot
    refine hlim.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with i _
    dsimp only [id_eq]
    rw [intervalIntegral.integral_congr fun x _ ↦ Real.norm_of_nonneg (sechTwoPiDensity_nonneg x),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_sechAntideriv x)
        (continuous_sechTwoPiDensity.intervalIntegrable i 0)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h_iic.union h_ioi

/-- Unit normalization `∫ t : ℝ, sechTwoPiDensity t = 1` over `ℝ`. -/
theorem integral_sechTwoPiDensity : ∫ t : ℝ, sechTwoPiDensity t = 1 := by
  simpa using integral_of_hasDerivAt_of_tendsto hasDerivAt_sechAntideriv
    integrable_sechTwoPiDensity tendsto_sechAntideriv_atBot tendsto_sechAntideriv_atTop

/-! ### 2. Complex sine bounds and removable singularity kernel on `|Re z| < 1 / 2` -/

private lemma mem_strip_of_Icc {x : ℝ} (hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)) (y : ℝ) :
    (x : ℂ) + (y : ℂ) * I ∈ HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4) := by
  refine ⟨?_, ?_⟩ <;> · simp; linarith [hx.1, hx.2]

private lemma mem_strip_quarter (y : ℝ) :
    ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I ∈
      HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4) :=
  mem_strip_of_Icc ⟨by norm_num, by norm_num⟩ y

private lemma mem_strip_neg_quarter (y : ℝ) :
    ((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I ∈
      HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4) :=
  mem_strip_of_Icc ⟨by norm_num, by norm_num⟩ y

private lemma sq_norm_sin_two_pi (x y : ℝ) :
    ‖Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ^ 2 =
      Real.sin (2 * Real.pi * x) ^ 2 + Real.sinh (2 * Real.pi * y) ^ 2 := by
  have harg : 2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I) =
      ((2 * Real.pi * x : ℝ) : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring
  have hsin : Complex.sin (((2 * Real.pi * x : ℝ) : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) =
      ((Real.sin (2 * Real.pi * x) * Real.cosh (2 * Real.pi * y) : ℝ) : ℂ) +
        ((Real.cos (2 * Real.pi * x) * Real.sinh (2 * Real.pi * y) : ℝ) : ℂ) * I := by
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_cosh, Complex.ofReal_sinh,
      Complex.ofReal_mul]; ring
  rw [harg, hsin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  nlinarith [Real.cosh_sq_sub_sinh_sq (2 * Real.pi * y), Real.sin_sq_add_cos_sq (2 * Real.pi * x)]

private lemma abs_sin_le_norm_sin_two_pi (x y : ℝ) :
    |Real.sin (2 * Real.pi * x)| ≤
      ‖Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ := by
  have hsq : |Real.sin (2 * Real.pi * x)| ^ 2 ≤
      ‖Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ^ 2 := by
    rw [sq_abs, sq_norm_sin_two_pi]; nlinarith [sq_nonneg (Real.sinh (2 * Real.pi * y))]
  nlinarith [abs_nonneg (Real.sin (2 * Real.pi * x)),
    norm_nonneg (Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I)))]

private lemma abs_sinh_le_norm_sin_two_pi (x y : ℝ) :
    |Real.sinh (2 * Real.pi * y)| ≤
      ‖Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ := by
  have hsq : |Real.sinh (2 * Real.pi * y)| ^ 2 ≤
      ‖Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ^ 2 := by
    rw [sq_abs, sq_norm_sin_two_pi]; nlinarith [sq_nonneg (Real.sin (2 * Real.pi * x))]
  nlinarith [abs_nonneg (Real.sinh (2 * Real.pi * y)),
    norm_nonneg (Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I)))]

private lemma sin_two_pi_quarter (y : ℝ) :
    Complex.sin (2 * (Real.pi : ℂ) * (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (Real.cosh (2 * Real.pi * y) : ℂ) := by
  have harg : 2 * (Real.pi : ℂ) * (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) =
      (Real.pi : ℂ) / 2 + ((2 * Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
    Complex.cos_mul_I, Complex.ofReal_cosh]; ring

private lemma sin_two_pi_neg_quarter (y : ℝ) :
    Complex.sin (2 * (Real.pi : ℂ) * (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) =
      -(Real.cosh (2 * Real.pi * y) : ℂ) := by
  have harg : 2 * (Real.pi : ℂ) * (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) =
      -((Real.pi : ℂ) / 2) + ((2 * Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, Complex.sin_add, Complex.sin_neg, Complex.sin_pi_div_two, Complex.cos_neg,
    Complex.cos_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]; ring

private lemma sin_two_pi_ne_zero_of_abs_re_lt_half {z : ℂ} (hz : |z.re| < 1 / 2)
    (hz0 : z ≠ 0) : Complex.sin (2 * (Real.pi : ℂ) * z) ≠ 0 := by
  intro hsin
  rcases Complex.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2z : 2 * z = (k : ℂ) := mul_right_cancel₀ hpi (by linear_combination hk)
  have hre : 2 * z.re = (k : ℝ) := by simpa using congrArg Complex.re h2z
  have habs : |(k : ℝ)| < 1 := by
    rw [← hre, abs_mul, abs_of_pos zero_lt_two]; linarith
  have hk_lt : -1 < k ∧ k < 1 := by
    rw [abs_lt] at habs; exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hk0 : k = 0 := by omega
  exact hz0 (mul_left_cancel₀ (two_ne_zero' ℂ) (by simpa [hk0] using h2z))

private noncomputable def sincTwoPi (z : ℂ) : ℂ :=
  dslope (fun w : ℂ ↦ Complex.sin (2 * (Real.pi : ℂ) * w)) 0 z

private lemma differentiable_sincTwoPi : Differentiable ℂ sincTwoPi := by
  rw [← differentiableOn_univ]
  have hentire : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.sin (2 * (Real.pi : ℂ) * w)) univ :=
    (Complex.differentiable_sin.comp (differentiable_id.const_mul _)).differentiableOn
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hentire

private lemma sincTwoPi_zero : sincTwoPi 0 = 2 * (Real.pi : ℂ) := by
  rw [sincTwoPi, dslope_same]
  have hlin : HasDerivAt (fun w : ℂ ↦ 2 * (Real.pi : ℂ) * w) (2 * (Real.pi : ℂ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * (Real.pi : ℂ))
  have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin (2 * (Real.pi : ℂ) * w))
      ((2 * (Real.pi : ℂ)) • Complex.cos (2 * (Real.pi : ℂ) * 0)) 0 :=
    (Complex.hasDerivAt_sin (2 * (Real.pi : ℂ) * 0)).scomp 0 hlin
  simpa using hsin.deriv

private lemma sincTwoPi_of_ne {z : ℂ} (hz : z ≠ 0) :
    sincTwoPi z = Complex.sin (2 * (Real.pi : ℂ) * z) / z := by
  simp [sincTwoPi, dslope_of_ne _ hz, slope_def_field]

private lemma sincTwoPi_ne_zero {z : ℂ} (hz : |z.re| < 1 / 2) : sincTwoPi z ≠ 0 := by
  by_cases hz0 : z = 0
  · rw [hz0, sincTwoPi_zero]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  · rw [sincTwoPi_of_ne hz0]
    exact div_ne_zero (sin_two_pi_ne_zero_of_abs_re_lt_half hz hz0) hz0

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hpos : 0 < Real.sinh (-x) := sinh_pos_of_pos (neg_pos.mpr hlt)
    rw [Real.sinh_neg] at hpos; linarith
  · exact absurd rfl hx
  · exact (sinh_pos_of_pos hgt).ne'

private lemma tendsto_sinh_atTop_aux : Tendsto Real.sinh atTop atTop := by
  have hlow : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / 2) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1) Real.tendsto_exp_atTop).atTop_div_const zero_lt_two
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.sinh_eq]
  have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma sin_quarter_pi_le_norm_sin {x : ℝ} (hx : |x| ∈ Icc (1 / 8 : ℝ) (1 / 4))
    (y : ℝ) :
    Real.sin (Real.pi / 4) ≤
      ‖Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ := by
  have hpi := Real.pi_pos
  have hpos4 : 0 ≤ Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hmono : Real.sin (Real.pi / 4) ≤ Real.sin (2 * Real.pi * |x|) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by nlinarith [hx.2, hpi]) (by nlinarith [hx.1, hpi])
  have hpos_x : 0 ≤ Real.sin (2 * Real.pi * |x|) := hpos4.trans hmono
  have habs : Real.sin (2 * Real.pi * |x|) = |Real.sin (2 * Real.pi * x)| := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hpos_x ⊢
      exact (abs_of_nonneg hpos_x).symm
    · rw [abs_of_neg h0] at hpos_x ⊢
      have hneg : 2 * Real.pi * -x = -(2 * Real.pi * x) := by ring
      rw [hneg, Real.sin_neg] at hpos_x ⊢
      rw [← abs_neg]
      exact (abs_of_nonneg hpos_x).symm
  exact (hmono.trans_eq habs).trans (abs_sin_le_norm_sin_two_pi x y)

/-! ### 3. Rectangle contour identity and boundary limits -/

private noncomputable def sinTwoPiQuot (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z / Complex.sin (2 * (Real.pi : ℂ) * z)

private lemma rect_contour_sin_two_pi {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (HadamardThreeLines.verticalStrip (-1 / 4) (1 / 4)))
    {a R : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 4) (hR : 0 < R) :
    (∫ x : ℝ in (-a)..a, sinTwoPiQuot f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-a)..a, sinTwoPiQuot f ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, sinTwoPiQuot f ((a : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (-R)..R, sinTwoPiQuot f (((-a : ℝ) : ℂ) + (y : ℂ) * I)) =
      I * f 0 := by
  let F : ℂ → ℂ := fun z ↦ (2 * (Real.pi : ℂ) / sincTwoPi z) * f z
  have hOpen : IsOpen (HadamardThreeLines.verticalStrip (-1 / 4) (1 / 4)) :=
    isOpen_Ioo.preimage Complex.continuous_re
  have hF_diff : ∀ z ∈ Icc (-a) a ×ℂ Icc (-R) R, DifferentiableAt ℂ F z := fun z hz ↦ by
    have hstrip : z ∈ HadamardThreeLines.verticalStrip (-1 / 4) (1 / 4) :=
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have habs : |z.re| < 1 / 2 := abs_lt.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    exact ((differentiableAt_const _).div (differentiable_sincTwoPi z)
      (sincTwoPi_ne_zero habs)).mul (hf_diff.differentiableAt (hOpen.mem_nhds hstrip))
  have hrect := Complex.integral_boundary_rect_sub_inv_smul (F := F) (s₀ := 0)
    (a := -a) (b := a) (c := -R) (d := R)
    (by simp [ha0]) (by simp [ha0]) (by simp [hR]) (by simp [hR]) hF_diff
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hseg : ∀ (u v : ℝ) (γ : ℝ → ℂ), (∀ t, γ t ≠ 0) →
      (∫ t : ℝ in u..v, (γ t - 0)⁻¹ • F (γ t)) =
        (2 * (Real.pi : ℂ)) * ∫ t : ℝ in u..v, sinTwoPiQuot f (γ t) := by
    intro u v γ hne
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hz0 := hne t
    simp only [F, sinTwoPiQuot, sincTwoPi_of_ne hz0, sub_zero, smul_eq_mul]
    field_simp [hz0]
  have hF0 : F 0 = f 0 := by simp [F, sincTwoPi_zero, hpi]
  rw [hseg (-a) a _ (fun x h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith),
    hseg (-a) a _ (fun x h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith),
    hseg (-R) R _ (fun y h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith),
    hseg (-R) R _ (fun y h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith),
    hF0] at hrect
  simp only [smul_eq_mul] at hrect
  exact mul_left_cancel₀ hpi (by linear_combination hrect)

private lemma vert_seg_continuousWithinAt {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4)))
    (hf_bdd : ∀ z ∈ HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4), ‖f z‖ ≤ M)
    (R : ℝ) {ε : ℝ} (hε : |ε| = 1) :
    ContinuousWithinAt
      (fun a : ℝ ↦ ∫ y : ℝ in (-R)..R, sinTwoPiQuot f (((ε * a : ℝ) : ℂ) + (y : ℂ) * I))
      (Icc (1 / 8) (1 / 4)) (1 / 4) := by
  let s : Set ℝ := Icc (1 / 8) (1 / 4)
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have habs_mem : ∀ {a : ℝ}, a ∈ s → |ε * a| ∈ s := fun {a} ha ↦ by
    rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith [ha.1])]; exact ha
  have hstrip_mem : ∀ {a : ℝ}, a ∈ s → ∀ y : ℝ,
      ((ε * a : ℝ) : ℂ) + (y : ℂ) * I ∈
        HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4) := fun ha y ↦ by
    have h1 := abs_le.mp (habs_mem ha).2
    exact mem_strip_of_Icc ⟨by linarith [h1.1], h1.2⟩ y
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ ↦ M / Real.sin (Real.pi / 4)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hemb : Continuous (fun y : ℝ ↦ ((ε * a : ℝ) : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    refine Continuous.aestronglyMeasurable ?_
    refine (hf_cont.comp_continuous hemb (hstrip_mem ha)).div
      (Complex.continuous_sin.comp (continuous_const.mul hemb)) fun y h0 ↦ ?_
    have hle := sin_quarter_pi_le_norm_sin (habs_mem ha) y
    rw [h0, norm_zero] at hle; linarith
  · filter_upwards [self_mem_nhdsWithin] with a ha
    refine Filter.Eventually.of_forall fun y _ ↦ ?_
    rw [sinTwoPiQuot, norm_div]
    exact div_le_div₀ hM (hf_bdd _ (hstrip_mem ha y)) hsin_pos
      (sin_quarter_pi_le_norm_sin (habs_mem ha) y)
  · refine Filter.Eventually.of_forall fun y _ ↦ ?_
    have hemb : Continuous (fun a : ℝ ↦ ((ε * a : ℝ) : ℂ) + (y : ℂ) * I) :=
      (continuous_ofReal.comp (continuous_const.mul continuous_id)).add continuous_const
    have hcont_s : ContinuousOn
        (fun a : ℝ ↦ sinTwoPiQuot f (((ε * a : ℝ) : ℂ) + (y : ℂ) * I)) s := by
      refine (hf_cont.comp hemb.continuousOn fun a ha ↦ hstrip_mem ha y).div
        (Complex.continuous_sin.comp (continuous_const.mul hemb)).continuousOn fun a ha h0 ↦ ?_
      have hle := sin_quarter_pi_le_norm_sin (habs_mem ha) y
      rw [h0, norm_zero] at hle; linarith
    exact hcont_s (1 / 4) ⟨by norm_num, le_rfl⟩

private lemma strip_contour_at_quarter {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4)))
    (hf_diff : DifferentiableOn ℂ f (HadamardThreeLines.verticalStrip (-1 / 4) (1 / 4)))
    (hf_bdd : ∀ z ∈ HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4), ‖f z‖ ≤ M)
    {R : ℝ} (hR : 0 < R) :
    (∫ x : ℝ in (-1 / 4 : ℝ)..(1 / 4), sinTwoPiQuot f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-1 / 4 : ℝ)..(1 / 4), sinTwoPiQuot f ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R,
        (f (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) +
          f (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) *
            ((Real.cosh (2 * Real.pi * y))⁻¹ : ℂ)) =
      I * f 0 := by
  let s : Set ℝ := Icc (1 / 8) (1 / 4)
  have hhoriz : ∀ y₀ : ℝ, y₀ ≠ 0 → ContinuousWithinAt
      (fun a : ℝ ↦ ∫ x : ℝ in (-a)..a, sinTwoPiQuot f ((x : ℂ) + (y₀ : ℂ) * I)) s (1 / 4) := by
    intro y₀ hy₀
    let g : ℝ → ℂ := fun x ↦ sinTwoPiQuot f ((x : ℂ) + (y₀ : ℂ) * I)
    have hg_cont : ContinuousOn g (uIcc (-1 / 4 : ℝ) (1 / 4)) := by
      rw [uIcc_of_le (by norm_num)]
      have hemb : Continuous (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * I) :=
        continuous_ofReal.add continuous_const
      refine (hf_cont.comp hemb.continuousOn fun x hx ↦ mem_strip_of_Icc hx y₀).div
        (Complex.continuous_sin.comp (continuous_const.mul hemb)).continuousOn fun x _ hzero ↦ ?_
      have hsinh : |Real.sinh (2 * Real.pi * y₀)| ≤ 0 := by
        simpa [hzero] using abs_sinh_le_norm_sin_two_pi x y₀
      exact sinh_ne_zero_of_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy₀) (abs_nonpos_iff.mp hsinh)
    have hzero_mem : (0 : ℝ) ∈ uIcc (-1 / 4 : ℝ) (1 / 4) := by
      rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num
    have hprim : ContinuousOn (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, g x)
        (uIcc (-1 / 4 : ℝ) (1 / 4)) :=
      intervalIntegral.continuousOn_primitive_interval' hg_cont.intervalIntegrable hzero_mem
    have hsub1 : MapsTo (fun a : ℝ ↦ a) s (uIcc (-1 / 4 : ℝ) (1 / 4)) := fun a ha ↦ by
      rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [ha.1], ha.2⟩
    have hsub2 : MapsTo (fun a : ℝ ↦ -a) s (uIcc (-1 / 4 : ℝ) (1 / 4)) := fun a ha ↦ by
      rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hsplit : ∀ a ∈ s, (∫ x in (-a)..a, g x) =
        (∫ x in (0 : ℝ)..a, g x) - (∫ x in (0 : ℝ)..(-a), g x) := fun a ha ↦ by
      have hi1 : IntervalIntegrable g volume (-a) 0 :=
        (hg_cont.mono (uIcc_subset_uIcc (hsub2 ha) hzero_mem)).intervalIntegrable
      have hi2 : IntervalIntegrable g volume 0 a :=
        (hg_cont.mono (uIcc_subset_uIcc hzero_mem (hsub1 ha))).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_symm 0 (-a)]; abel
    have hcont_diff : ContinuousOn
        (fun a : ℝ ↦ (∫ x in (0 : ℝ)..a, g x) - (∫ x in (0 : ℝ)..(-a), g x)) s :=
      (hprim.comp continuousOn_id hsub1).sub (hprim.comp continuousOn_neg hsub2)
    exact (hcont_diff.congr hsplit) (1 / 4) ⟨by norm_num, le_rfl⟩
  have hright : ContinuousWithinAt
      (fun a : ℝ ↦ ∫ y : ℝ in (-R)..R, sinTwoPiQuot f ((a : ℂ) + (y : ℂ) * I)) s (1 / 4) := by
    simpa only [one_mul] using vert_seg_continuousWithinAt hM hf_cont hf_bdd R (ε := 1)
      (by norm_num)
  have hleft : ContinuousWithinAt
      (fun a : ℝ ↦ ∫ y : ℝ in (-R)..R, sinTwoPiQuot f (((-a : ℝ) : ℂ) + (y : ℂ) * I))
      s (1 / 4) := by
    simpa only [neg_one_mul] using vert_seg_continuousWithinAt hM hf_cont hf_bdd R (ε := -1)
      (by norm_num)
  let Φ : ℝ → ℂ := fun a ↦
    (∫ x : ℝ in (-a)..a, sinTwoPiQuot f ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-a)..a, sinTwoPiQuot f ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, sinTwoPiQuot f ((a : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (-R)..R, sinTwoPiQuot f (((-a : ℝ) : ℂ) + (y : ℂ) * I))
  have hΦ_cont : ContinuousWithinAt Φ s (1 / 4) :=
    (((hhoriz (-R) (neg_ne_zero.mpr hR.ne')).sub (hhoriz R hR.ne')).add
      (continuousWithinAt_const.mul hright)).sub (continuousWithinAt_const.mul hleft)
  let aseq : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) - 1 / (8 * ((n : ℝ) + 2))
  have haseq_lt : ∀ n : ℕ, 1 / 8 < aseq n ∧ aseq n < 1 / 4 := fun n ↦ by
    have hpos : (8 : ℝ) < 8 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : 0 < 1 / (8 * ((n : ℝ) + 2)) := by positivity
    have hinv_lt : 1 / (8 * ((n : ℝ) + 2)) < 1 / 8 := one_div_lt_one_div_of_lt (by norm_num) hpos
    exact ⟨by dsimp [aseq]; linarith, by dsimp [aseq]; linarith⟩
  have haseq_tendsto : Tendsto aseq atTop (𝓝[s] (1 / 4)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun n ↦ ⟨(haseq_lt n).1.le, (haseq_lt n).2.le⟩)
    have hden := Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hsub : Tendsto aseq atTop (𝓝 ((1 / 4 : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    simpa using hsub
  have hΦ_val : Φ (1 / 4) = I * f 0 :=
    tendsto_nhds_unique (hΦ_cont.tendsto.comp haseq_tendsto)
      (tendsto_const_nhds.congr fun n ↦
        (rect_contour_sin_two_pi hf_diff (by linarith [(haseq_lt n).1]) (haseq_lt n).2 hR).symm)
  let cInv : ℝ → ℂ := fun y ↦ ((Real.cosh (2 * Real.pi * y))⁻¹ : ℂ)
  have hcInv : Continuous cInv :=
    (continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).inv₀
      fun _ ↦ Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hr_eq : (∫ y : ℝ in (-R)..R, sinTwoPiQuot f (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in (-R)..R, f (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) * cInv y :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [sinTwoPiQuot, sin_two_pi_quarter y, div_eq_mul_inv]
  have hl_eq : (∫ y : ℝ in (-R)..R, sinTwoPiQuot f (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) =
      -(∫ y : ℝ in (-R)..R, f (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) * cInv y) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [sinTwoPiQuot, sin_two_pi_neg_quarter y, div_neg, div_eq_mul_inv]
  have hinter := ((hf_cont.comp_continuous
    (continuous_const.add (continuous_ofReal.mul continuous_const)) mem_strip_quarter).mul
      hcInv).intervalIntegrable (μ := volume) (-R) R
  have hintel := ((hf_cont.comp_continuous
    (continuous_const.add (continuous_ofReal.mul continuous_const)) mem_strip_neg_quarter).mul
      hcInv).intervalIntegrable (μ := volume) (-R) R
  have hsum_int : (∫ y : ℝ in (-R)..R,
      (f (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) +
        f (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) * cInv y) =
      (∫ y : ℝ in (-R)..R, f (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) * cInv y) +
        (∫ y : ℝ in (-R)..R, f (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) * cInv y) := by
    simp only [add_mul]; exact intervalIntegral.integral_add hinter hintel
  dsimp [Φ] at hΦ_val
  rw [hr_eq, hl_eq] at hΦ_val
  rw [show (∫ y : ℝ in (-R)..R, (f (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) +
      f (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) * ((Real.cosh (2 * Real.pi * y))⁻¹ : ℂ)) =
      _ from hsum_int, show ((-1 / 4 : ℝ) : ℝ) = -(1 / 4 : ℝ) by norm_num]
  linear_combination hΦ_val

private lemma horiz_seg_tendsto_zero {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ z ∈ HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4), ‖f z‖ ≤ M)
    {ε : ℝ} (hε : |ε| = 1) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ in (-1 / 4 : ℝ)..(1 / 4),
      sinTwoPiQuot f ((x : ℂ) + ((ε * ((n : ℝ) + 1) : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  let Rseq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_top : Tendsto Rseq atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hsinh_top : Tendsto (fun n : ℕ ↦ Real.sinh (2 * Real.pi * Rseq n)) atTop atTop :=
    tendsto_sinh_atTop_aux.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two Real.pi_pos) hR_top)
  have hdecay : Tendsto (fun n : ℕ ↦ M / Real.sinh (2 * Real.pi * Rseq n) * (1 / 2))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hsinh_top).mul_const (1 / 2 : ℝ)
  have hlen : |(1 / 4 : ℝ) - (-1 / 4)| = 1 / 2 := by norm_num
  refine squeeze_zero_norm (fun n ↦ ?_) hdecay
  have hR_pos : 0 < Rseq n := by positivity
  have hpos_sinh : 0 < Real.sinh (2 * Real.pi * Rseq n) :=
    sinh_pos_of_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hR_pos)
  have hbnd : ∀ x ∈ Ι (-1 / 4 : ℝ) (1 / 4),
      ‖sinTwoPiQuot f ((x : ℂ) + ((ε * Rseq n : ℝ) : ℂ) * I)‖ ≤
        M / Real.sinh (2 * Real.pi * Rseq n) := by
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    rw [sinTwoPiQuot, norm_div]
    have hden : Real.sinh (2 * Real.pi * Rseq n) ≤
        ‖Complex.sin (2 * (Real.pi : ℂ) * ((x : ℂ) + ((ε * Rseq n : ℝ) : ℂ) * I))‖ := by
      have h1 := abs_sinh_le_norm_sin_two_pi x (ε * Rseq n)
      have habs_sinh : |Real.sinh (2 * Real.pi * (ε * Rseq n))| =
          Real.sinh (2 * Real.pi * Rseq n) := by
        rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
        · simpa using abs_of_pos hpos_sinh
        · simp [mul_neg, Real.sinh_neg, abs_of_pos hpos_sinh]
      rwa [habs_sinh] at h1
    exact div_le_div₀ hM (hf_bdd _ (mem_strip_of_Icc ⟨hx.1.le, hx.2⟩ _)) hpos_sinh hden
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  rwa [hlen] at h

/-! ### 4. Strip evaluation identity and real-part corollaries -/

/-- Integrability of the hyperbolic-secant-weighted boundary sum
`(f(1 / 4 + t * I) + f(-1 / 4 + t * I)) * sechTwoPiDensity t` for any continuous bounded function
on the closed vertical strip `|Re z| ≤ 1 / 4`. -/
theorem integrable_add_mul_sechTwoPiDensity {f : ℂ → ℂ} {M : ℝ}
    (hf_cont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4)))
    (hf_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4), ‖f z‖ ≤ M) :
    Integrable (fun t : ℝ ↦
      (f ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) +
        f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * Complex.I)) * (sechTwoPiDensity t : ℂ)) := by
  have hcr : Continuous (fun t : ℝ ↦ f (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    hf_cont.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
      mem_strip_quarter
  have hcl : Continuous (fun t : ℝ ↦ f (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    hf_cont.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
      mem_strip_neg_quarter
  have hcont : Continuous (fun t : ℝ ↦
      (f (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        f (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) * (sechTwoPiDensity t : ℂ)) :=
    (hcr.add hcl).mul (continuous_ofReal.comp continuous_sechTwoPiDensity)
  refine (integrable_sechTwoPiDensity.const_mul (2 * M)).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have hbr := hf_bdd _ (mem_strip_quarter t)
  have hbl := hf_bdd _ (mem_strip_neg_quarter t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sechTwoPiDensity_nonneg t)]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith))
    (sechTwoPiDensity_nonneg t)

/-- **Vertical-strip Cauchy and Poisson formula with hyperbolic secant weight**: if `f : ℂ → ℂ`
is continuous and bounded by `M ≥ 0` on the closed strip `|Re z| ≤ 1 / 4` and complex
differentiable on the open strip `|Re z| < 1 / 4`, then `f 0` equals the normalized average of
its boundary values along `Re z = ±1 / 4` against `sechTwoPiDensity`. -/
theorem integral_cosh_inv_strip {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4)))
    (hf_diff : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip (-1 / 4) (1 / 4)))
    (hf_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4), ‖f z‖ ≤ M) :
    f 0 = (1 / 2 : ℂ) * ∫ t : ℝ,
      (f ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) +
        f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * Complex.I)) * (sechTwoPiDensity t : ℂ) := by
  let Rseq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_top : Tendsto Rseq atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have htop_zero : Tendsto (fun n : ℕ ↦ ∫ x : ℝ in (-1 / 4 : ℝ)..(1 / 4),
      sinTwoPiQuot f ((x : ℂ) + (Rseq n : ℂ) * I)) atTop (𝓝 0) := by
    have h := horiz_seg_tendsto_zero hM hf_bdd (ε := 1) (by norm_num)
    simpa only [one_mul, Rseq] using h
  have hbot_zero : Tendsto (fun n : ℕ ↦ ∫ x : ℝ in (-1 / 4 : ℝ)..(1 / 4),
      sinTwoPiQuot f ((x : ℂ) + ((-Rseq n : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    have h := horiz_seg_tendsto_zero hM hf_bdd (ε := -1) (by norm_num)
    simpa only [neg_one_mul, Rseq] using h
  let g : ℝ → ℂ := fun t ↦
    (f ((1 / 4 : ℝ) + (t : ℂ) * I) +
      f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * I)) * ((Real.cosh (2 * Real.pi * t))⁻¹ : ℂ)
  have hg_eq : ∀ t : ℝ, g t = (1 / 2 : ℂ) *
      ((f ((1 / 4 : ℝ) + (t : ℂ) * I) +
        f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * I)) * (sechTwoPiDensity t : ℂ)) := fun t ↦ by
    simp only [g, sechTwoPiDensity_def, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
    ring
  have hg_int : Integrable g :=
    ((integrable_add_mul_sechTwoPiDensity hf_cont hf_bdd).const_mul (1 / 2 : ℂ)).congr
      (Filter.Eventually.of_forall fun t ↦ (hg_eq t).symm)
  have hvert_lim : Tendsto (fun n : ℕ ↦ ∫ y : ℝ in (-Rseq n)..Rseq n, g y)
      atTop (𝓝 (∫ y : ℝ, g y)) :=
    intervalIntegral_tendsto_integral hg_int (tendsto_neg_atTop_atBot.comp hR_top) hR_top
  let Ψ : ℕ → ℂ := fun n ↦
    (∫ x : ℝ in (-1 / 4 : ℝ)..(1 / 4), sinTwoPiQuot f ((x : ℂ) + ((-Rseq n : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-1 / 4 : ℝ)..(1 / 4), sinTwoPiQuot f ((x : ℂ) + (Rseq n : ℂ) * I)) +
      I * (∫ y : ℝ in (-Rseq n)..Rseq n, g y)
  have hlhs_lim : Tendsto Ψ atTop (𝓝 (I * ∫ y : ℝ, g y)) := by
    simpa [Ψ] using (hbot_zero.sub htop_zero).add (tendsto_const_nhds.mul hvert_lim)
  have hconst_lim : Tendsto Ψ atTop (𝓝 (I * f 0)) :=
    tendsto_const_nhds.congr fun n ↦
      (strip_contour_at_quarter hM hf_cont hf_diff hf_bdd (by dsimp [Rseq]; positivity)).symm
  have hI_eq : I * (∫ y : ℝ, g y) = I * f 0 := tendsto_nhds_unique hlhs_lim hconst_lim
  have hf0_eq : f 0 = ∫ t : ℝ, g t := (mul_left_cancel₀ I_ne_zero hI_eq).symm
  rw [hf0_eq, integral_congr_ae (Filter.Eventually.of_forall hg_eq), integral_const_mul]

/-- Real-part version of `Complex.integral_cosh_inv_strip`: for any bounded continuous function on
`|Re z| ≤ 1 / 4` that is holomorphic on `|Re z| < 1 / 4`, `(f 0).re` equals the hyperbolic-secant
average of `(f(1 / 4 + t * I) + f(-1 / 4 + t * I)).re`. In particular, this directly evaluates
`f 0` whenever `f 0` is real or `f(1 / 4 + t * I) + f(-1 / 4 + t * I)` is real-valued. -/
theorem re_integral_cosh_inv_strip {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4)))
    (hf_diff : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip (-1 / 4) (1 / 4)))
    (hf_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4), ‖f z‖ ≤ M) :
    (f 0).re = (1 / 2 : ℝ) * ∫ t : ℝ,
      (f ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) +
        f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * Complex.I)).re * sechTwoPiDensity t := by
  have hint := integrable_add_mul_sechTwoPiDensity hf_cont hf_bdd
  have hre := congrArg Complex.re (integral_cosh_inv_strip hM hf_cont hf_diff hf_bdd)
  let J : ℂ := ∫ t : ℝ, (f ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) +
    f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * Complex.I)) * (sechTwoPiDensity t : ℂ)
  have hcomm : J.re = ∫ t : ℝ,
      (f ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) +
        f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * Complex.I)).re * sechTwoPiDensity t := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Complex.mul_re])
  have hhalf : ((1 / 2 : ℂ) * J).re = (1 / 2 : ℝ) * J.re := by simp [Complex.mul_re]
  rw [hre]; exact hhalf.trans (congrArg ((1 / 2 : ℝ) * ·) hcomm)

/-- Pointwise modulus bound at `0` from the hyperbolic-secant boundary integral on
`|Re z| ≤ 1 / 4`. -/
theorem norm_zero_le_integral_sechTwoPiDensity {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Complex.HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4)))
    (hf_diff : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip (-1 / 4) (1 / 4)))
    (hf_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip (-1 / 4) (1 / 4), ‖f z‖ ≤ M) :
    ‖f 0‖ ≤ (1 / 2 : ℝ) * ∫ t : ℝ,
      (‖f ((1 / 4 : ℝ) + (t : ℂ) * Complex.I)‖ +
        ‖f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * Complex.I)‖) * sechTwoPiDensity t := by
  rw [integral_cosh_inv_strip hM hf_cont hf_diff hf_bdd, norm_mul,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  have hcr := continuous_norm.comp (hf_cont.comp_continuous
    (continuous_const.add (continuous_ofReal.mul continuous_const)) mem_strip_quarter)
  have hcl := continuous_norm.comp (hf_cont.comp_continuous
    (continuous_const.add (continuous_ofReal.mul continuous_const)) mem_strip_neg_quarter)
  have hint_norm : Integrable (fun t : ℝ ↦
      (‖f ((1 / 4 : ℝ) + (t : ℂ) * Complex.I)‖ +
        ‖f ((-(1 / 4 : ℝ) : ℝ) + (t : ℂ) * Complex.I)‖) * sechTwoPiDensity t) := by
    refine (integrable_sechTwoPiDensity.const_mul (2 * M)).mono'
      ((hcr.add hcl).mul continuous_sechTwoPiDensity).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hbr := hf_bdd _ (mem_strip_quarter t); have hbl := hf_bdd _ (mem_strip_neg_quarter t)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sechTwoPiDensity_nonneg t))]
    exact mul_le_mul_of_nonneg_right (by linarith) (sechTwoPiDensity_nonneg t)
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_norm
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sechTwoPiDensity_nonneg t)]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (sechTwoPiDensity_nonneg t)

end

end Complex
