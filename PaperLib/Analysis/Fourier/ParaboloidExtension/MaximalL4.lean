/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.ParaboloidExtension.Scaling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# One-Dimensional Kenig–Ponce–Vega $L^4$ Maximal Schrödinger Estimate

This module establishes the one-dimensional Kenig–Ponce–Vega (1991) maximal $L^4$ inequality for
the free Schrödinger extension operator on bounded frequency intervals $[-1, 1]$ and $[-R, R]$,
globally in both space $x \in \mathbb{R}$ and time $t \in \mathbb{R}$.

For a frequency profile $f : \mathbb{R} \to \mathbb{C}$, the one-dimensional Schrödinger extension
operator on $[-1, 1]$ is defined by
$$E f(x, t) = \int_{-1}^{1} f(\xi)\, e^{2\pi i (\xi x + \xi^2 t)}\, d\xi,$$
which coincides with the frequency-restricted paraboloid Fourier extension operator
`paraboloidExtOn (Set.Icc (-1) 1) f (t / (2π), x)` from
`PaperLib.Analysis.Fourier.ParaboloidExtension.Scaling`.

The proof follows the classical $TT^*$ argument:
* First- and second-derivative Van der Corput bounds from
  `PaperLib.Analysis.Fourier.OscillatoryMonotone` give the uniform kernel decay
  $\left|\int_{-1}^{1} e^{2\pi i (a \xi + b \xi^2)}\, d\xi\right|
  \le \frac{4\sqrt{2}}{\sqrt{\pi}} |a|^{-1/2}$ for all $a \ne 0$ and all $b \in \mathbb{R}$.
* Applying the one-dimensional Hardy–Littlewood–Sobolev inequality with $\alpha = 1/2$,
  $p = 4/3$, $q = 4$ yields the dual estimate
  $\|T_t^* g\|_{L^2([-1, 1])} \le C \|g\|_{L^{4/3}(\mathbb{R})}$ uniformly over all measurable
  stopping times $t : \mathbb{R} \to \mathbb{R}$.
* Testing against truncated cubic dual profiles $g_n = \mathbf{1}_{[-n, n]} |T_t f|^2 T_t f$ and
  passing to the limit $n \to \infty$ gives the linearized $L^4$ maximal estimate
  $\|x \mapsto E f(x, t(x))\|_{L^4(\mathbb{R})} \le C \|f\|_{L^2([-1, 1])}$.
* Exploiting continuity in $t$, density of $\mathbb{Q}$ in $\mathbb{R}$, an explicit recursive
  measurable stopping-time approximation, and monotone convergence lifts the estimate to the
  unlinearized supremum $\sup_{t \in \mathbb{R}} |E f(x, t)|$.
* Parabolic rescaling transfers the inequality to `paraboloidExtOn (Set.Icc (-R) R)` with sharp
  frequency-scale factor $R^{1/4}$, verified against the constant test profile $f \equiv 1$.

## Main declarations

* `MeasureTheory.schrodingerExt1D`, `MeasureTheory.schrodingerExt1DAdj`: the 1D Schrödinger
  extension operator on $[-1, 1]$ and its linearized adjoint $T_t^*$.
* `MeasureTheory.schrodingerExt1D_eq_intervalIntegral`,
  `MeasureTheory.schrodingerExt1D_eq_paraboloidExtOn`,
  `MeasureTheory.paraboloidExtOn_eq_schrodingerExt1D`: bridge identities with interval integrals
  and `paraboloidExtOn`.
* `MeasureTheory.norm_integral_exp_quadratic_phase_le`,
  `MeasureTheory.norm_schrodingerExt1D_kernel_le`,
  `MeasureTheory.enorm_schrodingerExt1D_kernel_le`: uniform $|x - y|^{-1/2}$ oscillatory kernel
  decay.
* `MeasureTheory.exists_eLpNorm_schrodingerExt1DAdj_le`: uniform $L^{4/3}(\mathbb{R}) \to
  L^2([-1, 1])$ dual bound for $T_t^*$.
* `MeasureTheory.exists_eLpNorm_schrodingerExt1D_comp_le`: linearized Kenig–Ponce–Vega $L^4$
  maximal estimate for arbitrary measurable stopping times.
* `MeasureTheory.exists_eLpNorm_iSup_schrodingerExt1D_le`,
  `MeasureTheory.exists_eLpNorm_iSup_schrodingerExt1D_restrict_le`: global and restricted
  unlinearized Kenig–Ponce–Vega $L^4$ maximal estimates.
* `MeasureTheory.exists_eLpNorm_iSup_paraboloidExtOn_le`,
  `MeasureTheory.exists_eLpNorm_iSup_paraboloidExtOn_Icc_le`: maximal $L^4$ bounds for
  `paraboloidExtOn` on $[-1, 1]$ and $[-R, R]$ with scaling factor $R^{1/4}$.
* `MeasureTheory.one_le_eLpNorm_iSup_schrodingerExt1D_const_one`,
  `MeasureTheory.rpow_three_quarters_le_eLpNorm_iSup_paraboloidExtOn_const_one`,
  `MeasureTheory.kpv_exponent_one_quarter_sharp`: non-vacuity and sharpness witnesses for the
  $R^{1/4}$ scaling exponent.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Real Pointwise

namespace MeasureTheory

/-! ### 1D Schrödinger extension operator and adjoint -/

/-- The one-dimensional Schrödinger extension operator on the frequency interval $[-1, 1]$:
`schrodingerExt1D f x t = ∫ ξ in [-1, 1], f ξ * exp(2π i (ξ x + ξ² t))`. -/
def schrodingerExt1D (f : ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∫ ξ in Set.Icc (-1 : ℝ) 1,
    f ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t : ℝ) : ℂ))

theorem schrodingerExt1D_def (f : ℝ → ℂ) (x t : ℝ) :
    schrodingerExt1D f x t =
      ∫ ξ in Set.Icc (-1 : ℝ) 1,
        f ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t : ℝ) : ℂ)) := by
  rfl

/-- Interval-integral form of `schrodingerExt1D`. -/
theorem schrodingerExt1D_eq_intervalIntegral (f : ℝ → ℂ) (x t : ℝ) :
    schrodingerExt1D f x t =
      ∫ ξ in (-1 : ℝ)..1,
        f ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t : ℝ) : ℂ)) := by
  rw [schrodingerExt1D, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

private lemma fourierChar_eq_cexp (r : ℝ) :
    (Real.fourierChar r : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by
  rw [Real.fourierChar_apply]
  congr 1; push_cast; ring

/-- Bridge relating `schrodingerExt1D` to `paraboloidExtOn` from
`PaperLib.Analysis.Fourier.ParaboloidExtension.Scaling`. -/
theorem schrodingerExt1D_eq_paraboloidExtOn (f : ℝ → ℂ) (x t : ℝ) :
    schrodingerExt1D f x t =
      paraboloidExtOn (Set.Icc (-1 : ℝ) 1) f (WithLp.toLp 2 (t / (2 * Real.pi), x)) := by
  rw [schrodingerExt1D, paraboloidExtOn_eq_setIntegral measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
  rw [Circle.smul_def, smul_eq_mul, fourierChar_eq_cexp, paraboloidPhase_def]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hphase : 2 * Real.pi * ξ ^ 2 * (t / (2 * Real.pi)) + x * ξ = ξ * x + ξ ^ 2 * t := by
    field_simp [hpi]; ring
  rw [hphase, mul_comm]

/-- Bridge expressing `paraboloidExtOn` on `[-1, 1]` via `schrodingerExt1D`. -/
theorem paraboloidExtOn_eq_schrodingerExt1D (f : ℝ → ℂ) (τ x : ℝ) :
    paraboloidExtOn (Set.Icc (-1 : ℝ) 1) f (WithLp.toLp 2 (τ, x)) =
      schrodingerExt1D f x (2 * Real.pi * τ) := by
  rw [schrodingerExt1D_eq_paraboloidExtOn, mul_div_cancel_left₀ τ (by positivity)]

/-- Joint continuity of `(x, t) ↦ schrodingerExt1D f x t` for `f` integrable on `[-1, 1]`. -/
theorem continuous_schrodingerExt1D {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume) :
    Continuous fun p : ℝ × ℝ ↦ schrodingerExt1D f p.1 p.2 := by
  have hmap : Continuous fun p : ℝ × ℝ ↦ WithLp.toLp 2 (p.2 / (2 * Real.pi), p.1) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
      ((continuous_snd.div_const (2 * Real.pi)).prodMk continuous_fst)
  convert (continuous_paraboloidExtOn measurableSet_Icc hf).comp hmap using 1
  ext p
  exact schrodingerExt1D_eq_paraboloidExtOn f p.1 p.2

/-- Continuity in time `t ↦ schrodingerExt1D f x t` for `f` integrable on `[-1, 1]`. -/
theorem continuous_schrodingerExt1D_right {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume) (x : ℝ) :
    Continuous (schrodingerExt1D f x) :=
  (continuous_schrodingerExt1D hf).comp (continuous_const.prodMk continuous_id)

/-- Pointwise $L^1 \to L^\infty$ bound for `schrodingerExt1D`. -/
theorem norm_schrodingerExt1D_le (f : ℝ → ℂ) (x t : ℝ) :
    ‖schrodingerExt1D f x t‖ ≤ ∫ ξ in Set.Icc (-1 : ℝ) 1, ‖f ξ‖ := by
  rw [schrodingerExt1D_eq_paraboloidExtOn]
  exact norm_paraboloidExtOn_le measurableSet_Icc f _

/-- The linearized adjoint operator associated to a stopping-time function `t : ℝ → ℝ`:
`schrodingerExt1DAdj t g ξ = ∫ x, g x * exp(-2π i (ξ x + ξ² t x))`. -/
def schrodingerExt1DAdj (t : ℝ → ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t x : ℝ) : ℂ)))

theorem schrodingerExt1DAdj_def (t : ℝ → ℝ) (g : ℝ → ℂ) (ξ : ℝ) :
    schrodingerExt1DAdj t g ξ =
      ∫ x : ℝ, g x *
        Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t x : ℝ) : ℂ))) := by
  rfl

/-! ### Uniform oscillatory kernel decay -/

private lemma norm_cexp_two_pi_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_two_pi_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖ = 1 := by
  have h : -(2 * Real.pi * Complex.I * (r : ℂ)) = ((-(2 * Real.pi * r) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma enorm_conj_complex (z : ℂ) : ‖starRingEnd ℂ z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]

private lemma four_thirds_coe : ((4 / 3 : ℝ≥0) : ℝ≥0∞) = (4 / 3 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0)]; norm_num

private lemma four_thirds_toReal : (4 / 3 : ℝ≥0∞).toReal = (4 / 3 : ℝ) := by
  rw [← four_thirds_coe, ENNReal.coe_toReal]; norm_num

private lemma four_thirds_ne_zero : (4 / 3 : ℝ≥0∞) ≠ 0 := by
  rw [← four_thirds_coe]; exact ENNReal.coe_ne_zero.mpr (by norm_num)

private lemma four_thirds_ne_top : (4 / 3 : ℝ≥0∞) ≠ ∞ := by
  rw [← four_thirds_coe]; exact ENNReal.coe_ne_top

/-- **Uniform quadratic-phase Van der Corput kernel bound**: for every $a \ne 0$ and every
$b \in \mathbb{R}$,
$$\left\|\int_{-1}^{1} e^{2\pi i (a \xi + b \xi^2)}\, d\xi\right\|
  \le \frac{4\sqrt{2}}{\sqrt{\pi}}\, |a|^{-1/2}.$$ -/
theorem norm_integral_exp_quadratic_phase_le {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ‖∫ ξ in (-1 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * ((a * ξ + b * ξ ^ 2 : ℝ) : ℂ))‖ ≤
      (4 * Real.sqrt 2 / Real.sqrt Real.pi) * |a| ^ (-(1 / 2 : ℝ)) := by
  let Φ : ℝ → ℝ := fun ξ ↦ 2 * Real.pi * (a * ξ + b * ξ ^ 2)
  let Φ' : ℝ → ℝ := fun ξ ↦ 2 * Real.pi * (a + 2 * b * ξ)
  let Φ'' : ℝ → ℝ := fun _ ↦ 4 * Real.pi * b
  have hexp_eq : ∀ ξ : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ((a * ξ + b * ξ ^ 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Φ ξ : ℂ)) := fun ξ ↦ by
    congr 1; simp only [Φ]; push_cast; ring
  simp_rw [hexp_eq]
  have hΦ : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt Φ (Φ' ξ) ξ := fun ξ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a ξ := by simpa using (hasDerivAt_id ξ).const_mul a
    have h2 : HasDerivAt (fun s : ℝ ↦ b * s ^ 2) (2 * b * ξ) ξ := by
      convert (by simpa using hasDerivAt_pow 2 ξ : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ) ξ)
        |>.const_mul b using 1; ring
    convert (h1.add h2).const_mul (2 * Real.pi) using 1
  have hΦ' : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt Φ' (Φ'' ξ) ξ := fun ξ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ a + 2 * b * s) (2 * b) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul (2 * b)).const_add a
    convert h1.const_mul (2 * Real.pi) using 1; simp only [Φ'']; ring
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hrpow : |a| ^ (-(1 / 2 : ℝ)) = (Real.sqrt |a|)⁻¹ := by
    rw [Real.rpow_neg ha_pos.le, ← Real.sqrt_eq_rpow]
  by_cases hcase : |a| ≤ 4 * |b|
  · have hb_pos : 0 < |b| := by linarith
    have hcurv : (∀ ξ ∈ Set.Icc (-1 : ℝ) 1, 4 * Real.pi * |b| ≤ Φ'' ξ) ∨
        (∀ ξ ∈ Set.Icc (-1 : ℝ) 1, Φ'' ξ ≤ -(4 * Real.pi * |b|)) := by
      rcases le_or_gt 0 b with hb0 | hb0
      · left; intro ξ _; simp only [Φ'', abs_of_nonneg hb0]; rfl
      · right; intro ξ _; simp only [Φ'', abs_of_neg hb0]; linarith
    refine (norm_integral_exp_I_le_of_deriv2_ge hab (by positivity) hΦ hΦ' hcurv).trans ?_
    rw [hrpow, ← div_eq_mul_inv, div_div, ← Real.sqrt_mul Real.pi_pos.le]
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ha_pos))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  · push Not at hcase
    have hΦ'_lb : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, Real.pi * |a| ≤ |Φ' ξ| := fun ξ hξ ↦ by
      have hξ_abs : |ξ| ≤ 1 := abs_le.mpr hξ
      have h2bξ : |2 * b * ξ| ≤ 2 * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have : 2 * |b| * |ξ| ≤ 2 * |b| * 1 := by gcongr
        linarith
      have htri : |a| - |2 * b * ξ| ≤ |a + 2 * b * ξ| := by
        simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub a (-(2 * b * ξ))
      have hΦ'_abs : |Φ' ξ| = 2 * Real.pi * |a + 2 * b * ξ| := by
        simp only [Φ', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rw [hΦ'_abs]; nlinarith [Real.pi_pos]
    have hΦ'_ne : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, Φ' ξ ≠ 0 := fun ξ hξ h0 ↦ by
      have := hΦ'_lb ξ hξ; rw [h0, abs_zero] at this; nlinarith [Real.pi_pos]
    have hΦ'_cont : ContinuousOn Φ' (Set.Icc (-1 : ℝ) 1) := by unfold Φ'; fun_prop
    have hΦ'_mono : MonotoneOn Φ' (Set.Icc (-1 : ℝ) 1) ∨ AntitoneOn Φ' (Set.Icc (-1 : ℝ) 1) := by
      rcases le_or_gt 0 b with hb0 | hb0
      · left; intro x _ y _ hxy; simp only [Φ']
        have : 0 ≤ 2 * Real.pi * (2 * b) := by positivity
        nlinarith [Real.pi_pos]
      · right; intro x _ y _ hxy; simp only [Φ']
        have : 2 * Real.pi * (2 * b) ≤ 0 := by nlinarith [Real.pi_pos]
        nlinarith [Real.pi_pos]
    have hpi_a_pos : 0 < Real.pi * |a| := mul_pos Real.pi_pos ha_pos
    have hbd1 : ‖∫ ξ in (-1 : ℝ)..1, Complex.exp (Complex.I * (Φ ξ : ℂ))‖ ≤
        2 / (Real.pi * |a|) := by
      refine (norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hab hΦ hΦ'_cont hΦ'_mono
        hΦ'_ne).trans ?_
      rw [div_eq_mul_inv]
      gcongr
      exact max_le (inv_anti₀ hpi_a_pos (hΦ'_lb (-1) ⟨le_rfl, hab⟩))
        (inv_anti₀ hpi_a_pos (hΦ'_lb 1 ⟨hab, le_rfl⟩))
    have hbd2 : ‖∫ ξ in (-1 : ℝ)..1, Complex.exp (Complex.I * (Φ ξ : ℂ))‖ ≤ 2 := by
      have htriv := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := (-1 : ℝ)) (b := 1) (f := fun ξ ↦ Complex.exp (Complex.I * (Φ ξ : ℂ)))
        fun ξ _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      norm_num at htriv; exact htriv
    have hsq : ‖∫ ξ in (-1 : ℝ)..1, Complex.exp (Complex.I * (Φ ξ : ℂ))‖ ^ 2 ≤
        (2 / Real.sqrt (Real.pi * |a|)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hpi_a_pos.le, sq]
      have hmul := mul_le_mul hbd2 hbd1 (norm_nonneg _) zero_le_two
      have hrhs : (2 : ℝ) * (2 / (Real.pi * |a|)) = 2 ^ 2 / (Real.pi * |a|) := by ring
      linarith
    have hgeom : ‖∫ ξ in (-1 : ℝ)..1, Complex.exp (Complex.I * (Φ ξ : ℂ))‖ ≤
        2 / Real.sqrt (Real.pi * |a|) := by
      have h1 : 0 ≤ 2 / Real.sqrt (Real.pi * |a|) := by positivity
      nlinarith [sq_nonneg (‖∫ ξ in (-1 : ℝ)..1, Complex.exp (Complex.I * (Φ ξ : ℂ))‖ -
        2 / Real.sqrt (Real.pi * |a|)),
        norm_nonneg (∫ ξ in (-1 : ℝ)..1, Complex.exp (Complex.I * (Φ ξ : ℂ)))]
    refine hgeom.trans ?_
    rw [hrpow, Real.sqrt_mul Real.pi_pos.le, ← div_eq_mul_inv, div_div]
    have h2le : (2 : ℝ) ≤ 4 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt' one_pos]; norm_num
      linarith
    gcongr

/-- **Uniform $TT^*$ oscillatory kernel decay** for the 1D Schrödinger extension operator:
for all $x \ne y$ and all $s, t \in \mathbb{R}$,
$$\left\|\int_{-1}^{1} e^{2\pi i ((y - x)\xi + (t - s)\xi^2)}\, d\xi\right\|
  \le \frac{4\sqrt{2}}{\sqrt{\pi}}\, |x - y|^{-1/2}.$$ -/
theorem norm_schrodingerExt1D_kernel_le {x y : ℝ} (hxy : x ≠ y) (s t : ℝ) :
    ‖∫ ξ in (-1 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (((y - x) * ξ + (t - s) * ξ ^ 2 : ℝ) : ℂ))‖ ≤
      (4 * Real.sqrt 2 / Real.sqrt Real.pi) * |x - y| ^ (-(1 / 2 : ℝ)) := by
  simpa [abs_sub_comm y x] using
    norm_integral_exp_quadratic_phase_le (sub_ne_zero.mpr hxy.symm) (t - s)

/-- Extended-norm form of the uniform $TT^*$ kernel bound, valid for all $x, y, s, t \in \mathbb{R}$
including the diagonal $x = y$. -/
theorem enorm_schrodingerExt1D_kernel_le (x y s t : ℝ) :
    ‖∫ ξ in Set.Icc (-1 : ℝ) 1,
        Complex.exp (2 * Real.pi * Complex.I * (((y - x) * ξ + (t - s) * ξ ^ 2 : ℝ) : ℂ))‖ₑ ≤
      ENNReal.ofReal (4 * Real.sqrt 2 / Real.sqrt Real.pi) * ‖x - y‖ₑ ^ (-(1 / 2 : ℝ)) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
    rw [ENNReal.mul_top (by positivity)]; exact le_top
  · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← ofReal_norm, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (norm_schrodingerExt1D_kernel_le hxy s t)

/-! ### $TT^*$ adjoint $L^{4/3} \to L^2$ estimate -/

private lemma measurable_phase_neg {t : ℝ → ℝ} (ht : Measurable t) (ξ : ℝ) :
    Measurable fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t x : ℝ) : ℂ))) := by
  have hreal : Measurable fun x : ℝ ↦ ξ * x + ξ ^ 2 * t x :=
    (measurable_const.mul measurable_id).add (measurable_const.mul ht)
  exact Complex.continuous_exp.measurable.comp
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hreal)).neg)

private lemma integrable_schrodingerExt1DAdj_integrand {t : ℝ → ℝ} (ht : Measurable t)
    {g : ℝ → ℂ} (hg : Integrable g volume) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦
      g x * Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t x : ℝ) : ℂ))))
      volume :=
  hg.norm.mono' (hg.aestronglyMeasurable.mul (measurable_phase_neg ht ξ).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [norm_mul, norm_cexp_neg_two_pi_I_mul_ofReal, mul_one])

private lemma continuous_schrodingerExt1DAdj {t : ℝ → ℝ} (ht : Measurable t)
    {g : ℝ → ℂ} (hg : Integrable g volume) :
    Continuous (schrodingerExt1DAdj t g) :=
  continuous_of_dominated
    (F := fun ξ x ↦
      g x * Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t x : ℝ) : ℂ))))
    (bound := fun x ↦ ‖g x‖)
    (fun ξ ↦ (integrable_schrodingerExt1DAdj_integrand ht hg ξ).aestronglyMeasurable)
    (fun ξ ↦ ae_of_all _ fun x ↦ by rw [norm_mul, norm_cexp_neg_two_pi_I_mul_ofReal, mul_one])
    hg.norm (ae_of_all _ fun x ↦ by fun_prop)

private lemma conj_schrodingerExt1DAdj (t : ℝ → ℝ) (g : ℝ → ℂ) (ξ : ℝ) :
    starRingEnd ℂ (schrodingerExt1DAdj t g ξ) =
      ∫ y : ℝ, starRingEnd ℂ (g y) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ * y + ξ ^ 2 * t y : ℝ) : ℂ)) := by
  rw [schrodingerExt1DAdj, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, map_mul, map_mul,
    map_ofNat, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  congr 2; ring

private lemma norm_sq_schrodingerExt1DAdj_eq_integral_prod (t : ℝ → ℝ) (g : ℝ → ℂ) (ξ : ℝ) :
    ((‖schrodingerExt1DAdj t g ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, g p.1 * starRingEnd ℂ (g p.2) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((p.2 - p.1) * ξ + (t p.2 - t p.1) * ξ ^ 2 : ℝ) : ℂ)) := by
  have hsq : ((‖schrodingerExt1DAdj t g ξ‖ ^ 2 : ℝ) : ℂ) =
      schrodingerExt1DAdj t g ξ * starRingEnd ℂ (schrodingerExt1DAdj t g ξ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, conj_schrodingerExt1DAdj, schrodingerExt1DAdj, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hexp :
      Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * p.1 + ξ ^ 2 * t p.1 : ℝ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ * p.2 + ξ ^ 2 * t p.2 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((p.2 - p.1) * ξ + (t p.2 - t p.1) * ξ ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    g p.1 * Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * p.1 + ξ ^ 2 * t p.1 : ℝ) : ℂ))) *
        (starRingEnd ℂ (g p.2) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ * p.2 + ξ ^ 2 * t p.2 : ℝ) : ℂ)))
      = g p.1 * starRingEnd ℂ (g p.2) *
          (Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * p.1 + ξ ^ 2 * t p.1 : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ * p.2 + ξ ^ 2 * t p.2 : ℝ) : ℂ))) := by
        ring
    _ = _ := by rw [hexp]

private lemma lintegral_enorm_sq_schrodingerExt1DAdj_le {t : ℝ → ℝ} (ht : Measurable t)
    {g : ℝ → ℂ} (hg : Integrable g volume) :
    ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (4 * Real.sqrt 2 / Real.sqrt Real.pi) *
        ∫⁻ x : ℝ, ‖g x‖ₑ * TauCeti.rieszPotential volume (1 / 2) g x := by
  let μI : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hint_sq : Integrable (fun ξ : ℝ ↦ ‖schrodingerExt1DAdj t g ξ‖ ^ 2) μI :=
    ((continuous_schrodingerExt1DAdj ht hg).norm.pow 2).integrableOn_Icc
  have hlhs_eq :
      ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ₑ ^ (2 : ℝ) =
        ‖∫ ξ in Set.Icc (-1 : ℝ) 1, ((‖schrodingerExt1DAdj t g ξ‖ ^ 2 : ℝ) : ℂ)‖ₑ := by
    have h1 : ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ξ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    have hofReal : ∫ ξ in Set.Icc (-1 : ℝ) 1, ((‖schrodingerExt1DAdj t g ξ‖ ^ 2 : ℝ) : ℂ) =
        ((∫ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_sq
    rw [h1, hofReal, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  let F : ℝ → ℝ × ℝ → ℂ := fun ξ p ↦
    g p.1 * starRingEnd ℂ (g p.2) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((p.2 - p.1) * ξ + (t p.2 - t p.1) * ξ ^ 2 : ℝ) : ℂ))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μI.prod (volume.prod volume)) := by
    have h1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ g z.2.1)
        (μI.prod (volume.prod volume)) :=
      (hg.aestronglyMeasurable.comp_fst (ν := volume)).comp_snd (μ := μI)
    have h2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ starRingEnd ℂ (g z.2.2))
        (μI.prod (volume.prod volume)) :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable
        ((hg.aestronglyMeasurable.comp_snd (μ := volume)).comp_snd (μ := μI))
    have hphase_real : Measurable fun z : ℝ × (ℝ × ℝ) ↦
        (z.2.2 - z.2.1) * z.1 + (t z.2.2 - t z.2.1) * z.1 ^ 2 := by
      have hm1 : Measurable fun z : ℝ × (ℝ × ℝ) ↦ z.1 := measurable_fst
      have hm2 : Measurable fun z : ℝ × (ℝ × ℝ) ↦ z.2.1 := measurable_fst.comp measurable_snd
      have hm3 : Measurable fun z : ℝ × (ℝ × ℝ) ↦ z.2.2 := measurable_snd.comp measurable_snd
      exact ((hm3.sub hm2).mul hm1).add (((ht.comp hm3).sub (ht.comp hm2)).mul (hm1.pow_const 2))
    have h3 : Measurable fun z : ℝ × (ℝ × ℝ) ↦
        Complex.exp (2 * Real.pi * Complex.I *
          (((z.2.2 - z.2.1) * z.1 + (t z.2.2 - t z.2.1) * z.1 ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hphase_real))
    exact (h1.mul h2).mul h3.aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (μI.prod (volume.prod volume)) := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mul_prod
      (hg.norm.mul_prod hg.norm)).mono' hF_meas (ae_of_all _ fun z ↦ ?_)
    simp only [Function.uncurry, F, norm_mul, Complex.norm_conj,
      norm_cexp_two_pi_I_mul_ofReal, mul_one, one_mul, le_rfl]
  have hswap : ∫ ξ in Set.Icc (-1 : ℝ) 1, ((‖schrodingerExt1DAdj t g ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, g p.1 * starRingEnd ℂ (g p.2) *
        ∫ ξ in Set.Icc (-1 : ℝ) 1,
          Complex.exp (2 * Real.pi * Complex.I *
            (((p.2 - p.1) * ξ + (t p.2 - t p.1) * ξ ^ 2 : ℝ) : ℂ)) := by
    calc
      ∫ ξ in Set.Icc (-1 : ℝ) 1, ((‖schrodingerExt1DAdj t g ξ‖ ^ 2 : ℝ) : ℂ)
          = ∫ ξ, ∫ p : ℝ × ℝ, F ξ p ∂(volume.prod volume) ∂μI :=
        integral_congr_ae (ae_of_all _ fun ξ ↦ norm_sq_schrodingerExt1DAdj_eq_integral_prod t g ξ)
      _ = ∫ p : ℝ × ℝ, ∫ ξ, F ξ p ∂μI ∂(volume.prod volume) := integral_integral_swap hF_int
      _ = _ := integral_congr_ae (ae_of_all _ fun p ↦ integral_const_mul _ _)
  have hprod_meas : AEMeasurable
      (fun p : ℝ × ℝ ↦ ‖g p.1‖ₑ * (‖p.1 - p.2‖ₑ ^ (-(1 / 2 : ℝ)) * ‖g p.2‖ₑ))
      (volume.prod volume) :=
    hg.aestronglyMeasurable.eNorm.comp_fst.mul
      (((by fun_prop : Measurable fun p : ℝ × ℝ ↦ ‖p.1 - p.2‖ₑ ^ (-(1 / 2 : ℝ))).aemeasurable).mul
        hg.aestronglyMeasurable.eNorm.comp_snd)
  have hriesz_eq : ∀ x : ℝ,
      ∫⁻ y : ℝ, ‖x - y‖ₑ ^ (-(1 / 2 : ℝ)) * ‖g y‖ₑ =
        TauCeti.rieszPotential volume (1 / 2) g x := fun x ↦ by
    rw [TauCeti.rieszPotential_def, Module.finrank_self, Nat.cast_one]
    congr 1; ext y; norm_num
  calc
    ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ₑ ^ (2 : ℝ)
        = ‖∫ p : ℝ × ℝ, g p.1 * starRingEnd ℂ (g p.2) *
            ∫ ξ in Set.Icc (-1 : ℝ) 1,
              Complex.exp (2 * Real.pi * Complex.I *
                (((p.2 - p.1) * ξ + (t p.2 - t p.1) * ξ ^ 2 : ℝ) : ℂ))‖ₑ := by
      rw [hlhs_eq, hswap]
    _ ≤ ∫⁻ p : ℝ × ℝ, ‖g p.1 * starRingEnd ℂ (g p.2) *
            ∫ ξ in Set.Icc (-1 : ℝ) 1,
              Complex.exp (2 * Real.pi * Complex.I *
                (((p.2 - p.1) * ξ + (t p.2 - t p.1) * ξ ^ 2 : ℝ) : ℂ))‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (4 * Real.sqrt 2 / Real.sqrt Real.pi) *
            (‖g p.1‖ₑ * (‖p.1 - p.2‖ₑ ^ (-(1 / 2 : ℝ)) * ‖g p.2‖ₑ)) := by
      refine lintegral_mono fun p ↦ ?_
      rw [eNorm_mul, eNorm_mul, enorm_conj_complex]
      calc
        ‖g p.1‖ₑ * ‖g p.2‖ₑ *
            ‖∫ ξ in Set.Icc (-1 : ℝ) 1,
              Complex.exp (2 * Real.pi * Complex.I *
                (((p.2 - p.1) * ξ + (t p.2 - t p.1) * ξ ^ 2 : ℝ) : ℂ))‖ₑ
            ≤ ‖g p.1‖ₑ * ‖g p.2‖ₑ *
              (ENNReal.ofReal (4 * Real.sqrt 2 / Real.sqrt Real.pi) *
                ‖p.1 - p.2‖ₑ ^ (-(1 / 2 : ℝ))) := by
          gcongr
          exact enorm_schrodingerExt1D_kernel_le p.1 p.2 (t p.1) (t p.2)
        _ = _ := by ring
    _ = ENNReal.ofReal (4 * Real.sqrt 2 / Real.sqrt Real.pi) *
          ∫⁻ p : ℝ × ℝ, ‖g p.1‖ₑ * (‖p.1 - p.2‖ₑ ^ (-(1 / 2 : ℝ)) * ‖g p.2‖ₑ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (4 * Real.sqrt 2 / Real.sqrt Real.pi) *
          ∫⁻ x : ℝ, ‖g x‖ₑ * TauCeti.rieszPotential volume (1 / 2) g x := by
      congr 1
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
        lintegral_prod _ hprod_meas]
      refine lintegral_congr fun x ↦ ?_
      dsimp only
      rw [lintegral_const_mul' _ _ eNorm_ne_top, hriesz_eq x]

/-- **Uniform $TT^*$ adjoint estimate**: there exists an absolute constant $C > 0$ such that for
every measurable stopping-time function $t : \mathbb{R} \to \mathbb{R}$ and every integrable
function $g : \mathbb{R} \to \mathbb{C}$,
$$\|T_t^* g\|_{L^2([-1, 1])} \le C \|g\|_{L^{4/3}(\mathbb{R})}.$$ -/
theorem exists_eLpNorm_schrodingerExt1DAdj_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ → ℝ), Measurable t → ∀ (g : ℝ → ℂ), Integrable g volume →
      eLpNorm (schrodingerExt1DAdj t g) 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
        ENNReal.ofReal C * eLpNorm g (4 / 3 : ℝ≥0∞) volume := by
  have hpq : ((4 : ℝ≥0) : ℝ)⁻¹ = ((4 / 3 : ℝ≥0) : ℝ)⁻¹ - (1 / 2 : ℝ) / Module.finrank ℝ ℝ := by
    simp only [Module.finrank_self, Nat.cast_one, NNReal.coe_ofNat, NNReal.coe_div]; norm_num
  obtain ⟨C_hls, hC_hls⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℂ) volume
    (by norm_num : (0 : ℝ) < 1 / 2) (p := (4 / 3 : ℝ≥0)) (q := (4 : ℝ≥0)) (by norm_num) hpq
  let C₀ : ℝ := 4 * Real.sqrt 2 / Real.sqrt Real.pi
  have hC₀_pos : 0 < C₀ := by positivity
  let C : ℝ := Real.sqrt (C₀ * ((C_hls : ℝ) + 1))
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_pos, fun t ht g hg ↦ ?_⟩
  have hcont : Continuous (schrodingerExt1DAdj t g) := continuous_schrodingerExt1DAdj ht hg
  have hconj : Real.HolderConjugate (4 / 3 : ℝ) 4 := by rw [Real.holderConjugate_iff]; norm_num
  have hholder :
      ∫⁻ x : ℝ, ‖g x‖ₑ * TauCeti.rieszPotential volume (1 / 2) g x ≤
        eLpNorm g (4 / 3 : ℝ≥0∞) volume *
          eLpNorm (TauCeti.rieszPotential volume (1 / 2) g) 4 volume := by
    have hriesz_meas : AEMeasurable (TauCeti.rieszPotential volume (1 / 2) g) volume :=
      TauCeti.aemeasurable_rieszPotential hg.aestronglyMeasurable.eNorm
    have hhl := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      hg.aestronglyMeasurable.eNorm hriesz_meas
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal four_thirds_ne_zero four_thirds_ne_top
        hg.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
        (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hriesz_meas.aestronglyMeasurable]
    simpa only [four_thirds_toReal, ENNReal.toReal_ofNat, eNorm_eq_self, Pi.mul_apply] using hhl
  have hhls : eLpNorm (TauCeti.rieszPotential volume (1 / 2) g) 4 volume ≤
      ENNReal.ofReal ((C_hls : ℝ) + 1) * eLpNorm g (4 / 3 : ℝ≥0∞) volume := by
    have h1 := hC_hls g
    rw [four_thirds_coe] at h1
    refine h1.trans ?_
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsq : ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ₑ ^ (2 : ℝ) ≤
      (ENNReal.ofReal C * eLpNorm g (4 / 3 : ℝ≥0∞) volume) ^ (2 : ℝ) := by
    calc
      ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal C₀ *
              ∫⁻ x : ℝ, ‖g x‖ₑ * TauCeti.rieszPotential volume (1 / 2) g x :=
        lintegral_enorm_sq_schrodingerExt1DAdj_le ht hg
      _ ≤ ENNReal.ofReal C₀ *
            (eLpNorm g (4 / 3 : ℝ≥0∞) volume *
              (ENNReal.ofReal ((C_hls : ℝ) + 1) * eLpNorm g (4 / 3 : ℝ≥0∞) volume)) := by
        gcongr; exact hholder.trans (by gcongr)
      _ = ENNReal.ofReal (C ^ 2) * eLpNorm g (4 / 3 : ℝ≥0∞) volume ^ (2 : ℝ) := by
        rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_mul hC₀_pos.le, ENNReal.rpow_two, sq]; ring
      _ = (ENNReal.ofReal C * eLpNorm g (4 / 3 : ℝ≥0∞) volume) ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_rpow_of_nonneg hC_pos.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hcont.aestronglyMeasurable, ENNReal.toReal_ofNat]
  calc
    (∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖schrodingerExt1DAdj t g ξ‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ ((ENNReal.ofReal C * eLpNorm g (4 / 3 : ℝ≥0∞) volume) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_le_rpow hsq (by positivity)
    _ = ENNReal.ofReal C * eLpNorm g (4 / 3 : ℝ≥0∞) volume := by rw [← ENNReal.rpow_mul]; norm_num

/-! ### Linearized and unlinearized Kenig–Ponce–Vega $L^4$ maximal estimates -/

private lemma setLIntegral_rpow_four_schrodingerExt1D_le {C : ℝ}
    (hadj : ∀ (t : ℝ → ℝ), Measurable t → ∀ (g : ℝ → ℂ), Integrable g volume →
      eLpNorm (schrodingerExt1DAdj t g) 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
        ENNReal.ofReal C * eLpNorm g (4 / 3 : ℝ≥0∞) volume)
    {t : ℝ → ℝ} (ht : Measurable t) {f : ℝ → ℂ}
    (hf1 : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume) (n : ℕ) :
    ∫⁻ x in Set.Icc (-(n : ℝ)) (n : ℝ), ‖schrodingerExt1D f x (t x)‖ₑ ^ (4 : ℝ) ≤
      (ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) ^ (4 : ℝ) := by
  let μI : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  let u : ℝ → ℂ := fun x ↦ schrodingerExt1D f x (t x)
  have hu_meas : Measurable u :=
    (continuous_schrodingerExt1D hf1).measurable.comp (measurable_id.prodMk ht)
  let M : ℝ := ∫ ξ in Set.Icc (-1 : ℝ) 1, ‖f ξ‖
  have hu_bdd : ∀ x, ‖u x‖ ≤ M := fun x ↦ norm_schrodingerExt1D_le f x (t x)
  let I : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)
  have hI : MeasurableSet I := measurableSet_Icc
  let g : ℝ → ℂ := I.indicator fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ) * u x
  have hg_meas : Measurable g :=
    ((Complex.continuous_ofReal.measurable.comp (hu_meas.norm.pow_const 2)).mul hu_meas).indicator
      hI
  have hg_int : Integrable g volume := by
    refine ((integrable_indicator_iff hI).mpr (integrableOn_const (C := M ^ 3)
      (hs := measure_Icc_lt_top.ne))).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ I
    · simp only [g, Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖u x‖)]
      rw [show ‖u x‖ ^ 2 * ‖u x‖ = ‖u x‖ ^ 3 by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu_bdd x) 3
    · simp [g, hx]
  let B : ℝ≥0∞ := ∫⁻ x in I, ‖u x‖ₑ ^ (4 : ℝ)
  have hB_lt_top : B < ∞ := by
    have hle : B ≤ ∫⁻ _ in I, ENNReal.ofReal (M ^ 4) := by
      refine setLIntegral_mono' hI fun x _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_ofNat]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hu_bdd x) 4)
    refine hle.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  have hg_lp : eLpNorm g (4 / 3 : ℝ≥0∞) volume = B ^ (3 / 4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal four_thirds_ne_zero four_thirds_ne_top
      hg_meas.aestronglyMeasurable, four_thirds_toReal]
    have hint_eq : ∫⁻ x : ℝ, ‖g x‖ₑ ^ (4 / 3 : ℝ) = B := by
      dsimp only [B]; rw [← lintegral_indicator hI]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ I
      · simp only [g, Set.indicator_of_mem hx, eNorm_mul]
        have hsq : ‖((‖u x‖ ^ 2 : ℝ) : ℂ)‖ₑ = ‖u x‖ₑ ^ (2 : ℝ) := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖u x‖),
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two]
        have hmul3 : ‖u x‖ₑ ^ (2 : ℝ) * ‖u x‖ₑ = ‖u x‖ₑ ^ (3 : ℝ) := by
          conv_lhs => rhs; rw [← ENNReal.rpow_one ‖u x‖ₑ]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
        rw [hsq, hmul3, ← ENNReal.rpow_mul]; norm_num
      · simp [g, hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    rw [hint_eq]; norm_num
  have hpair_lhs : ‖∫ x : ℝ, starRingEnd ℂ (g x) * u x‖ₑ = B := by
    have hpt : ∀ x : ℝ, starRingEnd ℂ (g x) * u x =
        I.indicator (fun x ↦ ((‖u x‖ ^ 4 : ℝ) : ℂ)) x := fun x ↦ by
      by_cases hx : x ∈ I
      · simp only [g, Set.indicator_of_mem hx, map_mul, Complex.conj_ofReal]
        rw [mul_assoc, show starRingEnd ℂ (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq], ← Complex.ofReal_mul]
        congr 1; ring
      · simp [g, hx]
    simp_rw [hpt]
    have hu4_int : Integrable (fun x : ℝ ↦ ‖u x‖ ^ 4) (volume.restrict I) :=
      (integrableOn_const (C := M ^ 4) (hs := measure_Icc_lt_top.ne)).mono'
        (hu_meas.norm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hu_bdd x) 4)
    have hofReal : ∫ x in I, ((‖u x‖ ^ 4 : ℝ) : ℂ) = ((∫ x in I, ‖u x‖ ^ 4 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hu4_int
    rw [integral_indicator hI, hofReal, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal hu4_int (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_ofNat]
  let H : ℝ → ℝ → ℂ := fun x ξ ↦
    starRingEnd ℂ (g x) * f ξ *
      Complex.exp (2 * Real.pi * Complex.I * ((ξ * x + ξ ^ 2 * t x : ℝ) : ℂ))
  have hH_int : Integrable (Function.uncurry H) (volume.prod μI) := by
    have hH_meas : AEStronglyMeasurable (Function.uncurry H) (volume.prod μI) := by
      have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ starRingEnd ℂ (g z.1)) (volume.prod μI) :=
        ((Complex.conjCLE.continuous.measurable.comp hg_meas).comp measurable_fst)
          |>.aestronglyMeasurable
      have h3 : Measurable fun z : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((z.2 * z.1 + z.2 ^ 2 * t z.1 : ℝ) : ℂ)) :=
        Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_snd.mul measurable_fst).add
              ((measurable_snd.pow_const 2).mul (ht.comp measurable_fst)))))
      exact (h1.mul hf1.aestronglyMeasurable.comp_snd).mul h3.aestronglyMeasurable
    refine (hg_int.norm.mul_prod hf1.norm).mono' hH_meas (ae_of_all _ fun z ↦ ?_)
    simp only [Function.uncurry, H, norm_mul, Complex.norm_conj,
      norm_cexp_two_pi_I_mul_ofReal, mul_one, le_rfl]
  have hpair_eq : ∫ x : ℝ, starRingEnd ℂ (g x) * u x =
      ∫ ξ in Set.Icc (-1 : ℝ) 1, f ξ * starRingEnd ℂ (schrodingerExt1DAdj t g ξ) := by
    calc
      ∫ x : ℝ, starRingEnd ℂ (g x) * u x
          = ∫ x : ℝ, ∫ ξ, H x ξ ∂μI := integral_congr_ae (ae_of_all _ fun x ↦ by
            simp only [u, schrodingerExt1D, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun ξ ↦ by simp only [H]; ring))
      _ = ∫ ξ, ∫ x : ℝ, H x ξ ∂volume ∂μI := integral_integral_swap hH_int
      _ = _ := integral_congr_ae (ae_of_all _ fun ξ ↦ by
            dsimp only; rw [conj_schrodingerExt1DAdj, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [H]; ring))
  have hB_le : B ≤ (ENNReal.ofReal C * eLpNorm f 2 μI) * B ^ (3 / 4 : ℝ) := by
    have hadj_meas : AEStronglyMeasurable (schrodingerExt1DAdj t g) μI :=
      (continuous_schrodingerExt1DAdj ht hg_int).aestronglyMeasurable
    have hcs : ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖f ξ‖ₑ * ‖schrodingerExt1DAdj t g ξ‖ₑ ≤
        eLpNorm f 2 μI * eLpNorm (schrodingerExt1DAdj t g) 2 μI := by
      have hhl := ENNReal.lintegral_mul_le_Lp_mul_Lq μI Real.HolderConjugate.two_two
        hf1.aestronglyMeasurable.eNorm hadj_meas.eNorm
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hf1.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hadj_meas]
      simpa only [ENNReal.toReal_ofNat, Pi.mul_apply] using hhl
    calc
      B = ‖∫ ξ in Set.Icc (-1 : ℝ) 1, f ξ * starRingEnd ℂ (schrodingerExt1DAdj t g ξ)‖ₑ := by
        rw [← hpair_eq, hpair_lhs]
      _ ≤ ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖f ξ * starRingEnd ℂ (schrodingerExt1DAdj t g ξ)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ ξ in Set.Icc (-1 : ℝ) 1, ‖f ξ‖ₑ * ‖schrodingerExt1DAdj t g ξ‖ₑ :=
        lintegral_congr fun ξ ↦ by rw [eNorm_mul, enorm_conj_complex]
      _ ≤ eLpNorm f 2 μI * eLpNorm (schrodingerExt1DAdj t g) 2 μI := hcs
      _ ≤ eLpNorm f 2 μI * (ENNReal.ofReal C * eLpNorm g (4 / 3 : ℝ≥0∞) volume) := by
        gcongr; exact hadj t ht g hg_int
      _ = (ENNReal.ofReal C * eLpNorm f 2 μI) * B ^ (3 / 4 : ℝ) := by rw [hg_lp]; ring
  have hB_quarter : B ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal C * eLpNorm f 2 μI := by
    rcases eq_or_ne B 0 with hB0 | hB0
    · rw [hB0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; exact zero_le
    have hB_split : B = B ^ (1 / 4 : ℝ) * B ^ (3 / 4 : ℝ) := by
      rw [← ENNReal.rpow_add _ _ hB0 hB_lt_top.ne]; norm_num
    have hB34_ne0 : B ^ (3 / 4 : ℝ) ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hB0 h
      · norm_num at h
    have hB34_ne_top : B ^ (3 / 4 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) hB_lt_top.ne
    calc
      B ^ (1 / 4 : ℝ) = B ^ (1 / 4 : ℝ) * B ^ (3 / 4 : ℝ) * (B ^ (3 / 4 : ℝ))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hB34_ne0 hB34_ne_top, mul_one]
      _ = B * (B ^ (3 / 4 : ℝ))⁻¹ := by rw [← hB_split]
      _ ≤ (ENNReal.ofReal C * eLpNorm f 2 μI) * B ^ (3 / 4 : ℝ) * (B ^ (3 / 4 : ℝ))⁻¹ := by gcongr
      _ = ENNReal.ofReal C * eLpNorm f 2 μI := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hB34_ne0 hB34_ne_top, mul_one]
  calc
    B = (B ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ (ENNReal.ofReal C * eLpNorm f 2 μI) ^ (4 : ℝ) :=
      ENNReal.rpow_le_rpow hB_quarter (by norm_num : (0 : ℝ) ≤ 4)

private lemma le_mul_eLpNorm_two_of_integrableOn {C : ℝ} (hC : 0 < C) {f : ℝ → ℂ} {lhs : ℝ≥0∞}
    (h : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume →
      lhs ≤ ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    lhs ≤ ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  let μI : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  rcases eq_or_ne (eLpNorm f 2 μI) ∞ with hf_top | hf_ne_top
  · rw [hf_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top
  · have hf2 : MemLp f 2 μI := hf_ne_top.lt_top
    exact h (hf2.integrable one_le_two)

/-- **Linearized Kenig–Ponce–Vega $L^4$ maximal Schrödinger inequality**: there exists an
absolute constant $C > 0$ such that for every measurable stopping-time function
$t : \mathbb{R} \to \mathbb{R}$ and every frequency profile $f : \mathbb{R} \to \mathbb{C}$,
$$\|x \mapsto E f(x, t(x))\|_{L^4(\mathbb{R})} \le C \|f\|_{L^2([-1, 1])}.$$ -/
theorem exists_eLpNorm_schrodingerExt1D_comp_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ → ℝ), Measurable t → ∀ (f : ℝ → ℂ),
      eLpNorm (fun x ↦ schrodingerExt1D f x (t x)) 4 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨C, hC, hadj⟩ := exists_eLpNorm_schrodingerExt1DAdj_le
  refine ⟨C, hC, fun t ht f ↦ le_mul_eLpNorm_two_of_integrableOn hC fun hf1 ↦ ?_⟩
  let μI : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  let u : ℝ → ℂ := fun x ↦ schrodingerExt1D f x (t x)
  have hu_meas : Measurable u :=
    (continuous_schrodingerExt1D hf1).measurable.comp (measurable_id.prodMk ht)
  have hmono : Monotone fun (n : ℕ) (x : ℝ) ↦
      (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun y ↦ ‖u y‖ₑ ^ (4 : ℝ)) x := by
    intro m n hmn x
    by_cases hx : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hx' : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp [hx, hx']
    · simp [hx]
  have hsup_pt : ∀ x : ℝ, ‖u x‖ₑ ^ (4 : ℝ) =
      ⨆ n : ℕ, (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun y ↦ ‖u y‖ₑ ^ (4 : ℝ)) x := fun x ↦ by
    refine le_antisymm ?_ (iSup_le fun n ↦ by by_cases hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) <;>
      simp [hx])
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    have hx : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := abs_le.mp hn
    calc
      ‖u x‖ₑ ^ (4 : ℝ) = (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun y ↦ ‖u y‖ₑ ^ (4 : ℝ)) x := by
        simp [hx]
      _ ≤ _ := le_iSup (fun k : ℕ ↦
        (Set.Icc (-(k : ℝ)) (k : ℝ)).indicator (fun y ↦ ‖u y‖ₑ ^ (4 : ℝ)) x) n
  have hfull : ∫⁻ x : ℝ, ‖u x‖ₑ ^ (4 : ℝ) ≤ (ENNReal.ofReal C * eLpNorm f 2 μI) ^ (4 : ℝ) := by
    have hmeas_ind : ∀ n : ℕ, Measurable fun x : ℝ ↦
        (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun y ↦ ‖u y‖ₑ ^ (4 : ℝ)) x := fun n ↦
      (hu_meas.eNorm.pow_const (4 : ℝ)).indicator measurableSet_Icc
    calc
      ∫⁻ x : ℝ, ‖u x‖ₑ ^ (4 : ℝ)
          = ∫⁻ x : ℝ, ⨆ n : ℕ,
              (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun y ↦ ‖u y‖ₑ ^ (4 : ℝ)) x :=
        lintegral_congr hsup_pt
      _ = ⨆ n : ℕ, ∫⁻ x : ℝ,
            (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun y ↦ ‖u y‖ₑ ^ (4 : ℝ)) x :=
        lintegral_iSup hmeas_ind hmono
      _ = ⨆ n : ℕ, ∫⁻ x in Set.Icc (-(n : ℝ)) (n : ℝ), ‖u x‖ₑ ^ (4 : ℝ) := by
        congr 1; ext n; exact lintegral_indicator measurableSet_Icc _
      _ ≤ (ENNReal.ofReal C * eLpNorm f 2 μI) ^ (4 : ℝ) :=
        iSup_le (setLIntegral_rpow_four_schrodingerExt1D_le hadj ht hf1)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hu_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
  calc
    (∫⁻ x : ℝ, ‖u x‖ₑ ^ (4 : ℝ)) ^ (1 / (4 : ℝ))
        ≤ ((ENNReal.ofReal C * eLpNorm f 2 μI) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) :=
      ENNReal.rpow_le_rpow hfull (by positivity)
    _ = ENNReal.ofReal C * eLpNorm f 2 μI := by rw [← ENNReal.rpow_mul]; norm_num

private def approxStoppingTime (f : ℝ → ℂ) (r : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => r 0
  | m + 1, x =>
      if ‖schrodingerExt1D f x (approxStoppingTime f r m x)‖ₑ ≤
          ‖schrodingerExt1D f x (r (m + 1))‖ₑ then
        r (m + 1)
      else
        approxStoppingTime f r m x

private lemma measurable_approxStoppingTime {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume) (r : ℕ → ℝ) :
    ∀ m : ℕ, Measurable (approxStoppingTime f r m)
  | 0 => measurable_const
  | m + 1 => by
      have ih := measurable_approxStoppingTime hf r m
      have hcont := continuous_schrodingerExt1D hf
      exact Measurable.ite
        (measurableSet_le ((hcont.measurable.comp (measurable_id.prodMk ih)).eNorm)
          ((hcont.measurable.comp (measurable_id.prodMk measurable_const)).eNorm))
        measurable_const ih

private lemma enorm_schrodingerExt1D_approxStoppingTime (f : ℝ → ℂ) (r : ℕ → ℝ) (x : ℝ) :
    ∀ m : ℕ, ‖schrodingerExt1D f x (approxStoppingTime f r m x)‖ₑ =
      ⨆ j ≤ m, ‖schrodingerExt1D f x (r j)‖ₑ
  | 0 => by simp [approxStoppingTime]
  | m + 1 => by
      have ih := enorm_schrodingerExt1D_approxStoppingTime f r x m
      have hstep : ‖schrodingerExt1D f x (approxStoppingTime f r (m + 1) x)‖ₑ =
          ‖schrodingerExt1D f x (approxStoppingTime f r m x)‖ₑ ⊔
            ‖schrodingerExt1D f x (r (m + 1))‖ₑ := by
        dsimp only [approxStoppingTime]
        split_ifs with hle
        · exact (sup_eq_right.mpr hle).symm
        · exact (sup_eq_left.mpr (le_of_not_ge hle)).symm
      rw [hstep, ih]
      refine le_antisymm
        (sup_le (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.le_succ_of_le hj) le_rfl)
          (le_iSup₂_of_le (m + 1) le_rfl le_rfl))
        (iSup₂_le fun j hj ↦ ?_)
      rcases Nat.le_succ_iff.mp hj with hjm | rfl
      · exact le_sup_of_le_left (le_iSup₂_of_le j hjm le_rfl)
      · exact le_sup_right

private lemma iSup_eq_iSup_dense {X : Type*} [TopologicalSpace X] {φ : X → ℝ≥0∞}
    (hφ : Continuous φ) {D : Set X} (hD : Dense D) :
    (⨆ x : X, φ x) = ⨆ d : D, φ d := by
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun d ↦ le_iSup φ d.1)
  have hclosed : IsClosed {y : X | φ y ≤ ⨆ d : D, φ d} := isClosed_Iic.preimage hφ
  have hsub : D ⊆ {y : X | φ y ≤ ⨆ d : D, φ d} := fun y hy ↦ le_iSup (fun d : D ↦ φ d) ⟨y, hy⟩
  have huniv : Set.univ ⊆ {y : X | φ y ≤ ⨆ d : D, φ d} := by
    rw [← hD.closure_eq]; exact hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ x)

private lemma iSup_real_eq_iSup_rat {φ : ℝ → ℝ≥0∞} (hφ : Continuous φ) :
    (⨆ t : ℝ, φ t) = ⨆ q : ℚ, φ (q : ℝ) := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun q ↦ le_iSup φ (q : ℝ))
  have hclosed : IsClosed {s : ℝ | φ s ≤ ⨆ q : ℚ, φ (q : ℝ)} := isClosed_Iic.preimage hφ
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | φ s ≤ ⨆ q : ℚ, φ (q : ℝ)} := by
    rintro _ ⟨q, rfl⟩; exact le_iSup (fun q : ℚ ↦ φ (q : ℝ)) q
  have huniv : Set.univ ⊆ {s : ℝ | φ s ≤ ⨆ q : ℚ, φ (q : ℝ)} := by
    rw [← Rat.denseRange_cast.closure_eq]; exact hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ t)

/-- **Global unlinearized Kenig–Ponce–Vega $L^4$ maximal Schrödinger inequality**: there exists an
absolute constant $C > 0$ such that for every frequency profile $f : \mathbb{R} \to \mathbb{C}$,
$$\left\| x \mapsto \sup_{t \in \mathbb{R}} |E f(x, t)| \right\|_{L^4(\mathbb{R})}
  \le C \|f\|_{L^2([-1, 1])}.$$ -/
theorem exists_eLpNorm_iSup_schrodingerExt1D_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℂ),
      eLpNorm (fun x ↦ ⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ) 4 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨C, hC, hlin⟩ := exists_eLpNorm_schrodingerExt1D_comp_le
  refine ⟨C, hC, fun f ↦ le_mul_eLpNorm_two_of_integrableOn hC fun hf1 ↦ ?_⟩
  let μI : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let r : ℕ → ℝ := fun n ↦ (q n : ℝ)
  let τ : ℕ → ℝ → ℝ := approxStoppingTime f r
  have hτ_meas : ∀ m, Measurable (τ m) := measurable_approxStoppingTime hf1 r
  have hsup_eq : ∀ x : ℝ,
      (⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ) =
        ⨆ m : ℕ, ‖schrodingerExt1D f x (τ m x)‖ₑ := fun x ↦ by
    rw [iSup_real_eq_iSup_rat (continuous_schrodingerExt1D_right hf1 x).eNorm, ← hq.iSup_comp]
    refine le_antisymm (iSup_le fun j ↦ le_iSup_of_le j ?_) (iSup_le fun m ↦ ?_)
    · rw [enorm_schrodingerExt1D_approxStoppingTime]; exact le_iSup₂_of_le j le_rfl le_rfl
    · rw [enorm_schrodingerExt1D_approxStoppingTime]
      exact iSup₂_le fun j _ ↦ le_iSup (fun k : ℕ ↦ ‖schrodingerExt1D f x (r k)‖ₑ) j
  have hmono : Monotone fun (m : ℕ) (x : ℝ) ↦ ‖schrodingerExt1D f x (τ m x)‖ₑ ^ (4 : ℝ) := by
    intro m n hmn x
    refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 4)
    rw [enorm_schrodingerExt1D_approxStoppingTime, enorm_schrodingerExt1D_approxStoppingTime]
    exact iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hj.trans hmn) le_rfl
  have hmeas_m_base : ∀ m : ℕ, Measurable fun x : ℝ ↦ schrodingerExt1D f x (τ m x) :=
    fun m ↦ (continuous_schrodingerExt1D hf1).measurable.comp (measurable_id.prodMk (hτ_meas m))
  have hsup_meas : Measurable fun x : ℝ ↦ ⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ := by
    simp_rw [hsup_eq]; exact Measurable.iSup fun m ↦ (hmeas_m_base m).eNorm
  have hrpow_sup : ∀ x : ℝ,
      (⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ) ^ (4 : ℝ) =
        ⨆ m : ℕ, ‖schrodingerExt1D f x (τ m x)‖ₑ ^ (4 : ℝ) := fun x ↦ by
    rw [hsup_eq x]
    exact (ENNReal.orderIsoRpow 4 (by norm_num : (0 : ℝ) < 4)).map_iSup
      (fun m ↦ ‖schrodingerExt1D f x (τ m x)‖ₑ)
  have hlint_le : ∫⁻ x : ℝ, (⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ) ^ (4 : ℝ) ≤
      (ENNReal.ofReal C * eLpNorm f 2 μI) ^ (4 : ℝ) := by
    calc
      ∫⁻ x : ℝ, (⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ) ^ (4 : ℝ)
          = ∫⁻ x : ℝ, ⨆ m : ℕ, ‖schrodingerExt1D f x (τ m x)‖ₑ ^ (4 : ℝ) :=
        lintegral_congr hrpow_sup
      _ = ⨆ m : ℕ, ∫⁻ x : ℝ, ‖schrodingerExt1D f x (τ m x)‖ₑ ^ (4 : ℝ) :=
        lintegral_iSup (fun m ↦ (hmeas_m_base m).eNorm.pow_const (4 : ℝ)) hmono
      _ ≤ (ENNReal.ofReal C * eLpNorm f 2 μI) ^ (4 : ℝ) := by
        refine iSup_le fun m ↦ ?_
        have hm := hlin (τ m) (hτ_meas m) f
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
            (by norm_num : (4 : ℝ≥0∞) ≠ ∞) (hmeas_m_base m).aestronglyMeasurable,
          ENNReal.toReal_ofNat] at hm
        calc
          ∫⁻ x : ℝ, ‖schrodingerExt1D f x (τ m x)‖ₑ ^ (4 : ℝ)
              = ((∫⁻ x : ℝ, ‖schrodingerExt1D f x (τ m x)‖ₑ ^ (4 : ℝ)) ^ (1 / (4 : ℝ))) ^
                  (4 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
          _ ≤ (ENNReal.ofReal C * eLpNorm f 2 μI) ^ (4 : ℝ) :=
            ENNReal.rpow_le_rpow hm (by norm_num : (0 : ℝ) ≤ 4)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hsup_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [eNorm_eq_self]
  calc
    (∫⁻ x : ℝ, (⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ) ^ (4 : ℝ)) ^ (1 / (4 : ℝ))
        ≤ ((ENNReal.ofReal C * eLpNorm f 2 μI) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) :=
      ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = ENNReal.ofReal C * eLpNorm f 2 μI := by rw [← ENNReal.rpow_mul]; norm_num

/-- **Restricted Kenig–Ponce–Vega $L^4$ maximal estimate**: the global bound implies the same
uniform bound when the time supremum is taken over any subset $S \subseteq \mathbb{R}$ and the
spatial $L^4$-norm is restricted to any subset $\Omega \subseteq \mathbb{R}$. -/
theorem exists_eLpNorm_iSup_schrodingerExt1D_restrict_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S Ω : Set ℝ) (f : ℝ → ℂ),
      eLpNorm (fun x ↦ ⨆ t ∈ S, ‖schrodingerExt1D f x t‖ₑ) 4 (volume.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨C, hC, hglob⟩ := exists_eLpNorm_iSup_schrodingerExt1D_le
  refine ⟨C, hC, fun S Ω f ↦ le_mul_eLpNorm_two_of_integrableOn hC fun hf1 ↦ ?_⟩
  let μI : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  have : Countable D := hD_count.to_subtype
  have hsup_S : ∀ x : ℝ,
      (⨆ t ∈ S, ‖schrodingerExt1D f x t‖ₑ) = ⨆ d : D, ‖schrodingerExt1D f x d.1.1‖ₑ := fun x ↦ by
    rw [iSup_subtype']
    exact iSup_eq_iSup_dense
      (((continuous_schrodingerExt1D_right hf1 x).comp continuous_subtype_val).eNorm) hD_dense
  have hmeas_S : Measurable fun x : ℝ ↦ ⨆ t ∈ S, ‖schrodingerExt1D f x t‖ₑ := by
    simp_rw [hsup_S]
    exact Measurable.iSup fun d ↦
      ((continuous_schrodingerExt1D hf1).measurable.comp
        (measurable_id.prodMk measurable_const)).eNorm
  calc
    eLpNorm (fun x ↦ ⨆ t ∈ S, ‖schrodingerExt1D f x t‖ₑ) 4 (volume.restrict Ω)
        ≤ eLpNorm (fun x ↦ ⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ) 4 (volume.restrict Ω) := by
      refine eLpNorm_mono_eNorm hmeas_S.aestronglyMeasurable fun x ↦ ?_
      simp only [eNorm_eq_self]
      exact iSup₂_le fun t _ ↦ le_iSup (fun s : ℝ ↦ ‖schrodingerExt1D f x s‖ₑ) t
    _ ≤ eLpNorm (fun x ↦ ⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ) 4 volume :=
      eLpNorm_restrict_le _ _ _ _
    _ ≤ ENNReal.ofReal C * eLpNorm f 2 μI := hglob f

/-! ### Bridge to `paraboloidExtOn` and frequency-scale $R^{1/4}$ estimate -/

private lemma iSup_paraboloidExtOn_eq_iSup_schrodingerExt1D (f : ℝ → ℂ) :
    (fun x ↦ ⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-1 : ℝ) 1) f (WithLp.toLp 2 (τ, x))‖ₑ) =
      fun x ↦ ⨆ t : ℝ, ‖schrodingerExt1D f x t‖ₑ := by
  have hsurj : Function.Surjective fun τ : ℝ ↦ 2 * Real.pi * τ := fun t ↦
    ⟨t / (2 * Real.pi), mul_div_cancel₀ t (by positivity)⟩
  ext x
  simp_rw [paraboloidExtOn_eq_schrodingerExt1D]
  exact hsurj.iSup_comp (fun t : ℝ ↦ ‖schrodingerExt1D f x t‖ₑ)

/-- **Kenig–Ponce–Vega $L^4$ maximal estimate for `paraboloidExtOn` on $[-1, 1]$**: there exists
an absolute constant $C > 0$ such that for every frequency profile $f : \mathbb{R} \to \mathbb{C}$,
$$\left\| x \mapsto \sup_{\tau \in \mathbb{R}}
    \bigl|\mathcal{E}_{[-1, 1]} f(\tau, x)\bigr| \right\|_{L^4(\mathbb{R})}
  \le C \|f\|_{L^2([-1, 1])}.$$ -/
theorem exists_eLpNorm_iSup_paraboloidExtOn_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℂ),
      eLpNorm (fun x ↦ ⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-1 : ℝ) 1) f
          (WithLp.toLp 2 (τ, x))‖ₑ) 4 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨C, hC, hkpv⟩ := exists_eLpNorm_iSup_schrodingerExt1D_le
  exact ⟨C, hC, fun f ↦ by rw [iSup_paraboloidExtOn_eq_iSup_schrodingerExt1D]; exact hkpv f⟩

private lemma smul_Icc_neg_one_one {R : ℝ} (hR : 0 < R) :
    R • Set.Icc (-1 : ℝ) 1 = Set.Icc (-R) R := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
  simp only [smul_eq_mul, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have := mul_le_mul_of_nonneg_left h1 hR.le
              rwa [mul_inv_cancel_left₀ hR.ne', mul_neg, mul_one] at this,
           by have := mul_le_mul_of_nonneg_left h2 hR.le
              rwa [mul_inv_cancel_left₀ hR.ne', mul_one] at this⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR.le)
              rwa [mul_neg, inv_mul_cancel₀ hR.ne'] at this,
           by have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hR.le)
              rwa [inv_mul_cancel₀ hR.ne'] at this⟩

private lemma eLpNorm_spatialDilate_restrict_Icc {R : ℝ} (hR : 0 < R) (f : ℝ → ℂ) :
    eLpNorm (spatialDilate R f) 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
      ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) *
        eLpNorm f 2 (volume.restrict (Set.Icc (-R) R)) := by
  have hind : (Set.Icc (-1 : ℝ) 1).indicator (spatialDilate R f) =
      spatialDilate R ((Set.Icc (-R) R).indicator f) := by
    ext ξ
    by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
    · have hRξ : R * ξ ∈ Set.Icc (-R) R := by
        rw [← smul_Icc_neg_one_one hR]; exact Set.smul_mem_smul_set hξ
      simp [spatialDilate_apply, hξ, hRξ]
    · have hRξ : R * ξ ∉ Set.Icc (-R) R := by
        rw [← smul_Icc_neg_one_one hR]
        intro hmem
        have hmem' := (Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne' _ _).mp hmem
        rw [smul_eq_mul, inv_mul_cancel_left₀ hR.ne'] at hmem'
        exact hξ hmem'
      simp [spatialDilate_apply, hξ, hRξ]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet, hind,
    eLpNorm_spatialDilate_of_pos _ hR 2,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
  simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat]
  rw [show -(1 : ℝ) / (2 : ℝ) = -(1 / 2 : ℝ) by ring]

/-- **Frequency-scale Kenig–Ponce–Vega $L^4$ maximal estimate on $[-R, R]$**: there exists an
absolute constant $C > 0$ such that for every frequency scale $R > 0$ and every
$f : \mathbb{R} \to \mathbb{C}$,
$$\left\| x \mapsto \sup_{\tau \in \mathbb{R}}
    \bigl|\mathcal{E}_{[-R, R]} f(\tau, x)\bigr| \right\|_{L^4(\mathbb{R})}
  \le C R^{1/4} \|f\|_{L^2([-R, R])}.$$ -/
theorem exists_eLpNorm_iSup_paraboloidExtOn_Icc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → ∀ (f : ℝ → ℂ),
      eLpNorm (fun x ↦ ⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-R) R) f
          (WithLp.toLp 2 (τ, x))‖ₑ) 4 volume ≤
        ENNReal.ofReal (C * R ^ (1 / 4 : ℝ)) *
          eLpNorm f 2 (volume.restrict (Set.Icc (-R) R)) := by
  obtain ⟨C, hC, hunit⟩ := exists_eLpNorm_iSup_paraboloidExtOn_le
  refine ⟨C, hC, fun {R} hR f ↦ ?_⟩
  let g : ℝ → ℂ := spatialDilate R f
  have hinv : spatialDilate R⁻¹ g = f := by
    rw [← spatialDilate_mul, mul_inv_cancel₀ hR.ne', spatialDilate_one]
  have hpoint : ∀ τ x : ℝ,
      paraboloidExtOn (Set.Icc (-R) R) f (WithLp.toLp 2 (τ, x)) =
        R • paraboloidExtOn (Set.Icc (-1 : ℝ) 1) g (WithLp.toLp 2 (R ^ 2 * τ, R * x)) := by
    intro τ x
    have h := parabolicDilate_paraboloidExtOn_apply (Set.Icc (-1 : ℝ) 1) g hR.ne'
      (WithLp.toLp 2 (τ, x))
    rw [parabolicDilate_apply, WithLp.toLp_fst, WithLp.toLp_snd, smul_eq_mul,
      smul_Icc_neg_one_one hR, hinv, Module.finrank_self, Nat.cast_one, abs_of_pos hR,
      Real.rpow_neg_one] at h
    rw [h, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hsurj : Function.Surjective fun τ : ℝ ↦ R ^ 2 * τ := fun s ↦
    ⟨s / R ^ 2, mul_div_cancel₀ s (pow_ne_zero 2 hR.ne')⟩
  let M₁ : ℝ → ℝ≥0∞ := fun y ↦
    ⨆ s : ℝ, ‖paraboloidExtOn (Set.Icc (-1 : ℝ) 1) g (WithLp.toLp 2 (s, y))‖ₑ
  have hsup_eq : (fun x ↦ ⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-R) R) f
      (WithLp.toLp 2 (τ, x))‖ₑ) = fun x ↦ ENNReal.ofReal R * spatialDilate R M₁ x := by
    ext x
    simp_rw [hpoint, eNorm_smul, Real.eNorm_of_nonneg hR.le]
    rw [← ENNReal.mul_iSup (f := fun i : ℝ ↦
      ‖paraboloidExtOn (Set.Icc (-1 : ℝ) 1) g (WithLp.toLp 2 (R ^ 2 * i, R * x))‖ₑ)]
    congr 1
    rw [spatialDilate_apply, smul_eq_mul]
    exact hsurj.iSup_comp (fun s : ℝ ↦
      ‖paraboloidExtOn (Set.Icc (-1 : ℝ) 1) g (WithLp.toLp 2 (s, R * x))‖ₑ)
  calc
    eLpNorm (fun x ↦ ⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-R) R) f
        (WithLp.toLp 2 (τ, x))‖ₑ) 4 volume
        = eLpNorm (fun x ↦ ENNReal.ofReal R * spatialDilate R M₁ x) 4 volume := by rw [hsup_eq]
    _ = ENNReal.ofReal R * eLpNorm (spatialDilate R M₁) 4 volume :=
      eLpNorm_const_mul_ennreal_of_pos (by norm_num : (0 : ℝ≥0∞) < 4)
    _ = ENNReal.ofReal R * ENNReal.ofReal (R ^ (-(1 / 4 : ℝ))) * eLpNorm M₁ 4 volume := by
      rw [eLpNorm_spatialDilate_of_pos M₁ hR 4, mul_assoc]
      simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat]
      rw [show -(1 : ℝ) / (4 : ℝ) = -(1 / 4 : ℝ) by ring]
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal (R ^ (-(1 / 4 : ℝ))) *
          (ENNReal.ofReal C * eLpNorm g 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) := by
      gcongr; exact hunit g
    _ = ENNReal.ofReal (C * R ^ (1 / 4 : ℝ)) *
          eLpNorm f 2 (volume.restrict (Set.Icc (-R) R)) := by
      rw [eLpNorm_spatialDilate_restrict_Icc hR f]
      have hconst : ENNReal.ofReal R * ENNReal.ofReal (R ^ (-(1 / 4 : ℝ))) *
          ENNReal.ofReal C * ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) =
          ENNReal.ofReal (C * R ^ (1 / 4 : ℝ)) := by
        rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show R * R ^ (-(1 / 4 : ℝ)) * C * R ^ (-(1 / 2 : ℝ)) =
            C * (R ^ (1 : ℝ) * R ^ (-(1 / 4 : ℝ)) * R ^ (-(1 / 2 : ℝ))) by
              rw [Real.rpow_one]; ring,
          ← Real.rpow_add hR, ← Real.rpow_add hR]
        norm_num
      rw [← hconst]; ring

/-! ### Non-vacuity and sharpness witnesses -/

private lemma eLpNorm_const_one_Icc {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Set.Icc (-R) R)) =
      ENNReal.ofReal (Real.sqrt (2 * R)) := by
  have hne : volume (Set.Icc (-R) R) ≠ 0 := by
    rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [eLpNorm_const (1 : ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simpa using hne),
    eNorm_one, one_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num),
    ← Real.sqrt_eq_rpow]
  congr 2; ring

private lemma norm_paraboloidExtOn_const_one_ge {R x : ℝ} (hR : 0 < R)
    (hx : x ∈ Set.Icc (-(1 / (8 * R))) (1 / (8 * R))) :
    Real.sqrt 2 * R ≤
      ‖paraboloidExtOn (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ)) (WithLp.toLp 2 (0, x))‖ := by
  have hval : paraboloidExtOn (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ)) (WithLp.toLp 2 (0, x)) =
      ∫ ξ in Set.Icc (-R) R, Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ)) := by
    rw [paraboloidExtOn_eq_setIntegral measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
    rw [Circle.smul_def, smul_eq_mul, mul_one, fourierChar_eq_cexp, paraboloidPhase_zero_fst]
    simp only [RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
  have hint : IntegrableOn
      (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ)))
      (Set.Icc (-R) R) volume :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ))).integrableOn_Icc
  have hre_eq : (paraboloidExtOn (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))
      (WithLp.toLp 2 (0, x))).re =
      ∫ ξ in Set.Icc (-R) R, Real.cos (2 * Real.pi * ξ * x) := by
    have hre_comm :
        Complex.reCLM (∫ ξ in Set.Icc (-R) R,
          Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ))) =
        ∫ ξ in Set.Icc (-R) R,
          Complex.reCLM (Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ))) :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [hval, ← Complex.reCLM_apply, hre_comm]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
    have harg : 2 * Real.pi * Complex.I * ((ξ * x : ℝ) : ℂ) =
        ((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_ofReal_mul_I_re]
  have hcos_lb : ∀ ξ ∈ Set.Icc (-R) R, Real.sqrt 2 / 2 ≤ Real.cos (2 * Real.pi * ξ * x) := by
    intro ξ hξ
    have hangle : |2 * Real.pi * ξ * x| ≤ Real.pi / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h1 : |ξ| * |x| ≤ R * (1 / (8 * R)) :=
        mul_le_mul (abs_le.mpr hξ) (abs_le.mpr hx) (abs_nonneg _) hR.le
      have h2 : R * (1 / (8 * R)) = 1 / 8 := by field_simp [hR.ne']
      nlinarith [Real.pi_pos]
    rw [← Real.cos_abs (2 * Real.pi * ξ * x), ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hangle.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hangle
  have hint_cos : IntegrableOn (fun ξ : ℝ ↦ Real.cos (2 * Real.pi * ξ * x))
      (Set.Icc (-R) R) volume :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ Real.cos (2 * Real.pi * ξ * x)).integrableOn_Icc
  refine (le_trans ?_ (Complex.re_le_norm _))
  rw [hre_eq]
  calc
    Real.sqrt 2 * R = ∫ _ in Set.Icc (-R) R, (Real.sqrt 2 / 2 : ℝ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    _ ≤ ∫ ξ in Set.Icc (-R) R, Real.cos (2 * Real.pi * ξ * x) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_cos
        measurableSet_Icc hcos_lb

/-- **Lower bound on the constant frequency profile $f \equiv 1$ on $[-R, R]$**: for every $R > 0$,
$$R^{3/4} \le \left\| x \mapsto \sup_{\tau \in \mathbb{R}}
    \bigl|\mathcal{E}_{[-R, R]} \mathbf{1}(\tau, x)\bigr| \right\|_{L^4(\mathbb{R})},
  \qquad \|\mathbf{1}\|_{L^2([-R, R])} = \sqrt{2 R}.$$ -/
theorem rpow_three_quarters_le_eLpNorm_iSup_paraboloidExtOn_const_one {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (R ^ (3 / 4 : ℝ)) ≤
        eLpNorm (fun x ↦ ⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))
          (WithLp.toLp 2 (τ, x))‖ₑ) 4 volume ∧
      eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Set.Icc (-R) R)) =
        ENNReal.ofReal (Real.sqrt (2 * R)) := by
  refine ⟨?_, eLpNorm_const_one_Icc hR⟩
  let J : Set ℝ := Set.Icc (-(1 / (8 * R))) (1 / (8 * R))
  by_cases hm : AEStronglyMeasurable
      (fun x ↦ ⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))
        (WithLp.toLp 2 (τ, x))‖ₑ) volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hm]; exact le_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hm, ENNReal.toReal_ofNat]
  simp only [eNorm_eq_self]
  have hlint : ENNReal.ofReal (R ^ (3 : ℝ)) ≤
      ∫⁻ x : ℝ, (⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))
        (WithLp.toLp 2 (τ, x))‖ₑ) ^ (4 : ℝ) := by
    calc
      ENNReal.ofReal (R ^ (3 : ℝ))
          = ENNReal.ofReal ((Real.sqrt 2 * R) ^ (4 : ℝ)) * volume J := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h4 : (Real.sqrt 2 * R) ^ (4 : ℝ) = (Real.sqrt 2 * R) ^ (4 : ℕ) :=
          Real.rpow_natCast _ 4
        have h3 : R ^ (3 : ℝ) = R ^ (3 : ℕ) := Real.rpow_natCast _ 3
        rw [h4, h3, mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
          Real.sq_sqrt zero_le_two, show 1 / (8 * R) - -(1 / (8 * R)) = 1 / (4 * R) by ring]
        field_simp [hR.ne']; ring
      _ = ∫⁻ _ in J, ENNReal.ofReal (Real.sqrt 2 * R) ^ (4 : ℝ) := by
        rw [setLIntegral_const, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      _ ≤ ∫⁻ x in J, (⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-R) R) (fun _ ↦ (1 : ℂ))
            (WithLp.toLp 2 (τ, x))‖ₑ) ^ (4 : ℝ) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦
          ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 4)
        refine le_iSup_of_le (0 : ℝ) ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_paraboloidExtOn_const_one_ge hR hx)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc
    ENNReal.ofReal (R ^ (3 / 4 : ℝ))
        = (ENNReal.ofReal (R ^ (3 : ℝ))) ^ (1 / (4 : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hR.le]
      norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow hlint (by positivity)

/-- **Non-vacuity witness** on the unit frequency interval $[-1, 1]$: the constant profile
$f \equiv 1$ satisfies $\|f\|_{L^2([-1, 1])} = \sqrt{2}$ and
$1 \le \|\sup_{t \in \mathbb{R}} |E f(\cdot, t)|\|_{L^4(\mathbb{R})}$. -/
theorem one_le_eLpNorm_iSup_schrodingerExt1D_const_one :
    1 ≤ eLpNorm (fun x ↦ ⨆ t : ℝ, ‖schrodingerExt1D (fun _ ↦ (1 : ℂ)) x t‖ₑ) 4 volume ∧
      eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) =
        ENNReal.ofReal (Real.sqrt 2) := by
  obtain ⟨h1, h2⟩ := rpow_three_quarters_le_eLpNorm_iSup_paraboloidExtOn_const_one zero_lt_one
  rw [iSup_paraboloidExtOn_eq_iSup_schrodingerExt1D, Real.one_rpow, ENNReal.ofReal_one] at h1
  rw [mul_one] at h2
  exact ⟨h1, h2⟩

/-- **Sharpness of the frequency-scale exponent $1/4$**: if a maximal $L^4$ estimate of the form
$\|\sup_{\tau \in \mathbb{R}} |\mathcal{E}_{[-R, R]} f(\tau, \cdot)|\|_{L^4(\mathbb{R})}
\le C R^\alpha \|f\|_{L^2([-R, R])}$ holds for all $R \ge 1$ and all
$f : \mathbb{R} \to \mathbb{C}$, then necessarily $\alpha \ge 1/4$. -/
theorem kpv_exponent_one_quarter_sharp {C α : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ {R : ℝ}, 1 ≤ R → ∀ (f : ℝ → ℂ),
      eLpNorm (fun x ↦ ⨆ τ : ℝ, ‖paraboloidExtOn (Set.Icc (-R) R) f
          (WithLp.toLp 2 (τ, x))‖ₑ) 4 volume ≤
        ENNReal.ofReal (C * R ^ α) *
          eLpNorm f 2 (volume.restrict (Set.Icc (-R) R))) :
    (1 / 4 : ℝ) ≤ α := by
  by_contra hlt
  push Not at hlt
  let δ : ℝ := 1 / 4 - α
  have hδ : 0 < δ := sub_pos.mpr hlt
  let R : ℝ := max 1 ((C * Real.sqrt 2 + 1) ^ (1 / δ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  obtain ⟨hlb, hl2⟩ := rpow_three_quarters_le_eLpNorm_iSup_paraboloidExtOn_const_one hRpos
  have hub := hbound hR1 (fun _ : ℝ ↦ (1 : ℂ))
  rw [hl2, ← ENNReal.ofReal_mul (by positivity)] at hub
  have hcomb : R ^ (3 / 4 : ℝ) ≤ C * R ^ α * Real.sqrt (2 * R) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlb.trans hub)
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow R] at hcomb
  have hRδ_le : R ^ δ ≤ C * Real.sqrt 2 := by
    have hsplit : R ^ (3 / 4 : ℝ) = R ^ δ * (R ^ α * R ^ (1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hRpos, ← Real.rpow_add hRpos]; congr 1; simp only [δ]; ring
    rw [hsplit] at hcomb
    exact le_of_mul_le_mul_right (by linarith :
      R ^ δ * (R ^ α * R ^ (1 / 2 : ℝ)) ≤ (C * Real.sqrt 2) * (R ^ α * R ^ (1 / 2 : ℝ)))
      (by positivity)
  have hRδ_ge : C * Real.sqrt 2 + 1 ≤ R ^ δ := by
    calc
      C * Real.sqrt 2 + 1 = ((C * Real.sqrt 2 + 1) ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ R ^ δ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hδ.le
  linarith

end MeasureTheory
