module

public import PaperLib.Analysis.Complex.PoissonKernelUHP
public import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Harmonic Majorization and Reflection on the Upper Half-Plane

This module develops Poisson integral representation, boundary continuity, nonnegative harmonic
majorization, and growth rigidity for harmonic functions on the upper half-plane
$\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$:

1. **Poisson integral of weighted-$L^1$ boundary data**:
   For $u \colon \mathbb{R} \to \mathbb{R}$ with $u(t)/(1+t^2) \in L^1(\mathbb{R})$, the upper
   half-plane Poisson integral $P[u](w) = \int_{\mathbb{R}} P_w(t) u(t)\,dt$ is harmonic on
   $\mathbb{H}$ (`Complex.harmonicOnNhd_poissonIntegralUHP_of_integrable`) and arises as the real
   part of a Cauchy-subtracted holomorphic function on $\mathbb{H}$
   (`Complex.exists_analyticOnNhd_re_eq_poissonIntegralUHP_of_integrable`). At every point
   $x_0 \in \mathbb{R}$ where $u$ is continuous, $P[u](w) \to u(x_0)$ as $w \to x_0$ inside
   $\mathbb{H}$ (`Complex.tendsto_poissonIntegralUHP_of_integrable`).
2. **Nonnegative harmonic majorization**:
   Every function $v$ harmonic on $\mathbb{H}$, continuous on $\overline{\mathbb{H}}$, and
   nonnegative on $\overline{\mathbb{H}}$ satisfies $v(t)/(1+t^2) \in L^1(\mathbb{R})$
   (`Complex.integrable_div_one_add_sq_of_nonneg_harmonicOnNhd`) and majorizes its Poisson integral
   $P[v](w) \le v(w)$ throughout $\mathbb{H}$
   (`Complex.harmonic_sub_poissonIntegral_nonneg_of_nonneg`,
   `Complex.poissonIntegralUHP_le_of_nonneg_harmonicOnNhd`).
3. **Linear imaginary-part rigidity under one-sided arc growth**:
   Any function $h$ harmonic on $\mathbb{H}$, continuous on $\overline{\mathbb{H}}$, vanishing on
   $\mathbb{R}$, and satisfying $\mathcal{B}_{h^+}(r) = O(1)$ (or $\mathcal{B}_{|h|}(r) = O(1)$)
   as $r \to \infty$ must be of the form $h(z) = c\,\mathrm{Im}\,z$ for some $c \in \mathbb{R}$
   (`Complex.harmonic_eq_linear_im_of_eq_zero_ofReal_of_arcAvg_isBigO`,
   `Complex.harmonic_eq_linear_im_of_eq_zero_ofReal_of_arcAvg_abs_isBigO`).

## Main declarations

* `Complex.harmonicOnNhd_poissonIntegralUHP_of_integrable`
* `Complex.exists_analyticOnNhd_re_eq_poissonIntegralUHP_of_integrable`
* `Complex.tendsto_poissonIntegralUHP_of_integrable`
* `Complex.integrable_div_one_add_sq_of_nonneg_harmonicOnNhd`
* `Complex.harmonic_sub_poissonIntegral_nonneg_of_nonneg`
* `Complex.poissonIntegralUHP_le_of_nonneg_harmonicOnNhd`
* `Complex.harmonic_eq_linear_im_of_eq_zero_ofReal_of_arcAvg_isBigO`
* `Complex.harmonic_eq_linear_im_of_eq_zero_ofReal_of_arcAvg_abs_isBigO`

## Source correspondence

* R. Nevanlinna, *Über die Eigenschaften meromorpher Funktionen in einem Winkelraum*, Acta Soc.
  Sci. Fenn. 50 (1925); J. B. Garnett, *Bounded Analytic Functions*, Chapter I (Poisson integrals
  and Herglotz–Riesz representation on $\mathbb{H}$).
-/

open Complex Filter InnerProductSpace MeasureTheory Metric PaperLib.Analysis.Complex Real Set
  Topology
open scoped ENNReal

namespace Complex

public section

/-! ### Section 1: UHP Poisson Integral for $u(t)/(1 + t^2) \in L^1(\mathbb{R})$ -/

private noncomputable def cauchySubKernelUHP (w : ℂ) (t : ℝ) : ℂ :=
  (1 / (Real.pi * Complex.I)) * (((t : ℂ) - w)⁻¹ - (t : ℂ) / ((t : ℂ) ^ 2 + 1))

private noncomputable def cauchySubKernelDerivUHP (w : ℂ) (t : ℝ) : ℂ :=
  (1 / (Real.pi * Complex.I)) * (((t : ℂ) - w) ^ 2)⁻¹

private lemma continuous_cauchySubKernelUHP {w : ℂ} (hw : 0 < w.im) :
    Continuous (cauchySubKernelUHP w) := by
  have hne : ∀ t : ℝ, (t : ℂ) - w ≠ 0 := fun t h ↦ by
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hne2 : ∀ t : ℝ, (t : ℂ) ^ 2 + 1 ≠ 0 := fun t ↦ by
    exact_mod_cast (by positivity : (0 : ℝ) < t ^ 2 + 1).ne'
  refine continuous_const.mul (Continuous.sub ?_ ?_)
  · exact (Complex.continuous_ofReal.sub continuous_const).inv₀ hne
  · exact Complex.continuous_ofReal.div
      ((Complex.continuous_ofReal.pow 2).add continuous_const) hne2

private lemma continuous_cauchySubKernelDerivUHP {w : ℂ} (hw : 0 < w.im) :
    Continuous (cauchySubKernelDerivUHP w) := by
  have hne : ∀ t : ℝ, ((t : ℂ) - w) ^ 2 ≠ 0 := fun t h ↦ by
    have h0 := sq_eq_zero_iff.1 h
    have him := congrArg Complex.im h0
    simp at him
    linarith
  exact continuous_const.mul (((Complex.continuous_ofReal.sub continuous_const).pow 2).inv₀ hne)

private lemma re_cauchySubKernelUHP_mul {w : ℂ} (hw : 0 < w.im) (t : ℝ) (r : ℝ) :
    (cauchySubKernelUHP w t * (r : ℂ)).re = poissonKernelUHP w t * r := by
  have hsq : (0 : ℝ) < (w.re - t) ^ 2 + w.im ^ 2 := by positivity
  have hinv : ((t : ℂ) - w)⁻¹ =
      (((t - w.re) / ((w.re - t) ^ 2 + w.im ^ 2) : ℝ) : ℂ) +
        (((w.im / ((w.re - t) ^ 2 + w.im ^ 2) : ℝ) : ℂ)) * Complex.I := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    apply Complex.ext <;>
      (simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_sub,
        mul_zero, mul_one, add_zero, zero_add]; field_simp; ring)
  have hreal : ((t : ℂ) / ((t : ℂ) ^ 2 + 1)) = ((t / (t ^ 2 + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  have hpiI : (1 : ℂ) / (Real.pi * Complex.I) = ((-Real.pi⁻¹ : ℝ) : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [div_eq_iff (mul_ne_zero hpi Complex.I_ne_zero)]
    push_cast
    calc (1 : ℂ) = -(Complex.I * Complex.I) := by rw [Complex.I_mul_I]; ring
      _ = -(Real.pi : ℂ)⁻¹ * Complex.I * ((Real.pi : ℂ) * Complex.I) := by field_simp
  rw [cauchySubKernelUHP, poissonKernelUHP_def, hinv, hreal, hpiI]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma norm_sub_sq_ge_one_add_sq {w₀ w : ℂ} (hw₀ : 0 < w₀.im)
    (hw : w ∈ Metric.ball w₀ (w₀.im / 2)) (t : ℝ) :
    1 + t ^ 2 ≤ max 8 ((1 + 4 * (‖w₀‖ + w₀.im / 2 + 1) ^ 2) / (w₀.im / 2) ^ 2) *
      ‖(t : ℂ) - w‖ ^ 2 := by
  set r : ℝ := w₀.im / 2
  set M : ℝ := ‖w₀‖ + r + 1
  have hr : 0 < r := by dsimp [r]; linarith
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg w₀]
  have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hw_im : r < w.im := by
    have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have h2 : w₀.im - w.im ≤ |w.im - w₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
    dsimp [r] at hdist ⊢; linarith
  have hw_norm : ‖w‖ ≤ M := by
    have h1 : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by simpa [add_comm] using norm_add_le (w - w₀) w₀
    dsimp [M]; linarith
  by_cases ht : |t| ≤ 2 * M
  · have hnorm : r ≤ ‖(t : ℂ) - w‖ := by
      have h1 : |(t - w).im| ≤ ‖(t : ℂ) - w‖ := Complex.abs_im_le_norm _
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1
      exact hw_im.le.trans ((le_abs_self _).trans h1)
    have ht2 : 1 + t ^ 2 ≤ 1 + 4 * M ^ 2 := by
      have : t ^ 2 ≤ (2 * M) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      nlinarith
    have hK := le_max_right (8 : ℝ) ((1 + 4 * M ^ 2) / r ^ 2)
    calc 1 + t ^ 2 ≤ (1 + 4 * M ^ 2) / r ^ 2 * r ^ 2 := by field_simp; exact ht2
      _ ≤ max 8 ((1 + 4 * M ^ 2) / r ^ 2) * ‖(t : ℂ) - w‖ ^ 2 := by gcongr
  · push Not at ht
    have hnorm : |t| / 2 ≤ ‖(t : ℂ) - w‖ := by
      have h1 := norm_sub_norm_le (t : ℂ) w
      rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith
    have hK := le_max_left (8 : ℝ) ((1 + 4 * M ^ 2) / r ^ 2)
    have ht1 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    have hsq : t ^ 2 / 4 ≤ ‖(t : ℂ) - w‖ ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg t, norm_nonneg ((t : ℂ) - w)]) hnorm
      rw [div_pow, sq_abs] at this; linarith
    calc 1 + t ^ 2 ≤ 8 * (t ^ 2 / 4) := by linarith
      _ ≤ max 8 ((1 + 4 * M ^ 2) / r ^ 2) * ‖(t : ℂ) - w‖ ^ 2 := by gcongr

private lemma norm_cauchySubKernelUHP_le {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    ‖cauchySubKernelUHP w t‖ ≤
      (max ((1 + 2 * (‖w‖ + 1) ^ 2) / w.im) (2 * (1 + (‖w‖ + 1))) / Real.pi) *
        (1 + t ^ 2)⁻¹ := by
  set M : ℝ := ‖w‖ + 1
  set C₁ : ℝ := max ((1 + 2 * M ^ 2) / w.im) (2 * (1 + M))
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg w]
  have hne_w : (t : ℂ) - w ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have ht2 : (t : ℂ) ^ 2 + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < t ^ 2 + 1).ne'
  have hid : ((t : ℂ) - w)⁻¹ - (t : ℂ) / ((t : ℂ) ^ 2 + 1) =
      (1 + (t : ℂ) * w) / (((t : ℂ) - w) * ((t : ℂ) ^ 2 + 1)) := by
    field_simp; ring
  have hnorm_id : ‖((t : ℂ) - w)⁻¹ - (t : ℂ) / ((t : ℂ) ^ 2 + 1)‖ ≤ C₁ * (1 + t ^ 2)⁻¹ := by
    rw [hid, norm_div, norm_mul,
      show (t : ℂ) ^ 2 + 1 = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hw_le : ‖w‖ ≤ M := by dsimp [M]; linarith
    by_cases ht : |t| ≤ 2 * M
    · have hnum : ‖1 + (t : ℂ) * w‖ ≤ 1 + 2 * M ^ 2 := by
        have h1 := norm_add_le (1 : ℂ) ((t : ℂ) * w)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
        nlinarith [norm_nonneg w, abs_nonneg t]
      have hden : w.im ≤ ‖(t : ℂ) - w‖ := by
        have h1 := Complex.abs_im_le_norm ((t : ℂ) - w)
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hw] at h1
        exact h1
      calc ‖1 + (t : ℂ) * w‖ / (‖(t : ℂ) - w‖ * (1 + t ^ 2))
          ≤ (1 + 2 * M ^ 2) / (w.im * (1 + t ^ 2)) := by gcongr
        _ = ((1 + 2 * M ^ 2) / w.im) * (1 + t ^ 2)⁻¹ := by
            rw [div_mul_eq_div_div, div_eq_mul_inv]
        _ ≤ C₁ * (1 + t ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
    · push Not at ht
      have hnum : ‖1 + (t : ℂ) * w‖ ≤ |t| * (1 + M) := by
        have h1 := norm_add_le (1 : ℂ) ((t : ℂ) * w)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
        nlinarith [norm_nonneg w]
      have hden : |t| / 2 ≤ ‖(t : ℂ) - w‖ := by
        have h1 := norm_sub_norm_le (t : ℂ) w
        rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith
      have htpos : 0 < |t| := by linarith
      calc ‖1 + (t : ℂ) * w‖ / (‖(t : ℂ) - w‖ * (1 + t ^ 2))
          ≤ (|t| * (1 + M)) / ((|t| / 2) * (1 + t ^ 2)) := by gcongr
        _ = (2 * (1 + M)) * (1 + t ^ 2)⁻¹ := by field_simp
        _ ≤ C₁ * (1 + t ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
  rw [cauchySubKernelUHP, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc Real.pi⁻¹ * ‖((t : ℂ) - w)⁻¹ - (t : ℂ) / ((t : ℂ) ^ 2 + 1)‖
      ≤ Real.pi⁻¹ * (C₁ * (1 + t ^ 2)⁻¹) := by gcongr
    _ = C₁ / Real.pi * (1 + t ^ 2)⁻¹ := by ring

private lemma integrable_cauchySubUHP {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume)
    {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun t : ℝ ↦ cauchySubKernelUHP w t * (u t : ℂ)) volume := by
  let g : ℝ → ℂ := fun t ↦ ((1 + t ^ 2 : ℝ) : ℂ) * cauchySubKernelUHP w t
  let C : ℝ := max ((1 + 2 * (‖w‖ + 1) ^ 2) / w.im) (2 * (1 + (‖w‖ + 1))) / Real.pi
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))).mul
      (continuous_cauchySubKernelUHP hw)
  have hg_bd : ∀ t : ℝ, ‖g t‖ ≤ C := fun t ↦ by
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 + t ^ 2) * ‖cauchySubKernelUHP w t‖
        ≤ (1 + t ^ 2) * (C * (1 + t ^ 2)⁻¹) := by
          gcongr; exact norm_cauchySubKernelUHP_le hw t
      _ = C := by
          have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
          field_simp [hpos.ne']
  have huC : Integrable (fun t : ℝ ↦ ((u t / (1 + t ^ 2) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hu
  refine (huC.bdd_mul hg_cont.aestronglyMeasurable (.of_forall hg_bd)).congr
    (.of_forall fun t ↦ ?_)
  have hpos : (1 + (t : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  dsimp [g]; push_cast; field_simp [hpos]

private lemma integrable_poissonKernelUHP_mul {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume)
    {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun t : ℝ ↦ poissonKernelUHP w t * u t) volume := by
  refine (Complex.reCLM.integrable_comp (integrable_cauchySubUHP hu hw)).congr
    (.of_forall fun t ↦ ?_)
  exact re_cauchySubKernelUHP_mul hw t (u t)

private lemma analyticOnNhd_cauchySubIntegralUHP {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ t : ℝ, cauchySubKernelUHP w t * (u t : ℂ))
      {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine DifferentiableOn.analyticOnNhd (fun w₀ (hw₀ : 0 < w₀.im) ↦ ?_) hopen
  set r : ℝ := w₀.im / 2
  set M : ℝ := ‖w₀‖ + r + 1
  have hr : 0 < r := by dsimp [r]; linarith
  have hw_im_ball : ∀ w ∈ Metric.ball w₀ r, 0 < w.im := fun w hw ↦ by
    have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have h2 : w₀.im - w.im ≤ |w.im - w₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
    dsimp [r] at hdist; linarith
  have hne : ∀ w ∈ Metric.ball w₀ r, ∀ t : ℝ, (t : ℂ) - w ≠ 0 := fun w hw t h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith [hw_im_ball w hw]
  set K₀ : ℝ := max 8 ((1 + 4 * M ^ 2) / r ^ 2)
  let F : ℂ → ℝ → ℂ := fun w t ↦ cauchySubKernelUHP w t * (u t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ cauchySubKernelDerivUHP w t * (u t : ℂ)
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume := by
    filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
    exact (integrable_cauchySubUHP hu (hw_im_ball w hw)).aestronglyMeasurable
  have hu_meas : AEStronglyMeasurable (fun t : ℝ ↦ (u t : ℂ)) volume := by
    have h1 : AEStronglyMeasurable (fun t : ℝ ↦ ((u t / (1 + t ^ 2) : ℝ) : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp hu).aestronglyMeasurable
    have h2 : Continuous (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))
    refine ((h2.aestronglyMeasurable.mul h1).congr (.of_forall fun t ↦ ?_))
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [Pi.mul_apply, ← Complex.ofReal_mul, mul_div_cancel₀ _ hpos]
  have hF'_meas : AEStronglyMeasurable (F' w₀) volume :=
    (continuous_cauchySubKernelDerivUHP hw₀).aestronglyMeasurable.mul hu_meas
  have hbound : ∀ᵐ t ∂volume, ∀ w ∈ Metric.ball w₀ r,
      ‖F' w t‖ ≤ (K₀ / Real.pi) * |u t / (1 + t ^ 2)| := .of_forall fun t w hw ↦ by
    have hsq : 1 + t ^ 2 ≤ K₀ * ‖(t : ℂ) - w‖ ^ 2 := norm_sub_sq_ge_one_add_sq hw₀ hw t
    have hne_w : 0 < ‖(t : ℂ) - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (hne w hw t))
    have hinv : (‖(t : ℂ) - w‖ ^ 2)⁻¹ ≤ K₀ * (1 + t ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hne_w (by positivity)]
      linarith
    dsimp [F', cauchySubKernelDerivUHP]
    rw [norm_mul, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    calc Real.pi⁻¹ * (‖(t : ℂ) - w‖ ^ 2)⁻¹ * |u t|
        ≤ Real.pi⁻¹ * (K₀ * (1 + t ^ 2)⁻¹) * |u t| := by gcongr
      _ = K₀ / Real.pi * (|u t| / (1 + t ^ 2)) := by ring
  have hderiv : ∀ᵐ t ∂volume, ∀ w ∈ Metric.ball w₀ r,
      HasDerivAt (F · t) (F' w t) w := .of_forall fun t w hw ↦ by
    have h1 : HasDerivAt (fun z : ℂ ↦ (t : ℂ) - z) (-1) w :=
      (hasDerivAt_id w).const_sub (t : ℂ)
    have h2 := h1.inv (hne w hw t)
    have h3 : HasDerivAt (fun z : ℂ ↦ ((t : ℂ) - z)⁻¹ - (t : ℂ) / ((t : ℂ) ^ 2 + 1))
        ((((t : ℂ) - w) ^ 2)⁻¹) w := by
      simpa [one_div] using h2.sub_const ((t : ℂ) / ((t : ℂ) ^ 2 + 1))
    exact ((h3.const_mul (1 / (Real.pi * Complex.I))).mul_const (u t : ℂ))
  have hdom : Integrable (fun t : ℝ ↦ (K₀ / Real.pi) * |u t / (1 + t ^ 2)|) volume :=
    hu.norm.const_mul (K₀ / Real.pi)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr)
    hF_meas (integrable_cauchySubUHP hu hw₀) hF'_meas hbound hdom
    hderiv).2.differentiableAt).differentiableWithinAt

/-- Existence of an analytic function on the upper half-plane whose real part equals the upper
half-plane Poisson integral of `u`, assuming `u t / (1 + t ^ 2)` is integrable on `ℝ`. -/
theorem exists_analyticOnNhd_re_eq_poissonIntegralUHP_of_integrable {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} ∧
      ∀ w : ℂ, 0 < w.im → (F w).re = ∫ t : ℝ, poissonKernelUHP w t * u t := by
  refine ⟨fun w ↦ ∫ t : ℝ, cauchySubKernelUHP w t * (u t : ℂ),
    analyticOnNhd_cauchySubIntegralUHP hu, fun w hw ↦ ?_⟩
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrable_cauchySubUHP hu hw)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  exact re_cauchySubKernelUHP_mul hw t (u t)

/-- The upper half-plane Poisson integral of `u` is harmonic on `{z : ℂ | 0 < z.im}` whenever
`t ↦ u t / (1 + t ^ 2)` is integrable on `ℝ`. -/
theorem harmonicOnNhd_poissonIntegralUHP_of_integrable {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume) :
    HarmonicOnNhd (fun w : ℂ ↦ ∫ t : ℝ, poissonKernelUHP w t * u t) {z : ℂ | 0 < z.im} := by
  obtain ⟨F, hF_an, hF_re⟩ := exists_analyticOnNhd_re_eq_poissonIntegralUHP_of_integrable hu
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro w (hw : 0 < w.im)
  refine (harmonicAt_congr_nhds ?_).1 (hF_an w hw).harmonicAt_re
  filter_upwards [hopen.mem_nhds hw] with z hz
  exact hF_re z hz

/-- Boundary recovery for the upper half-plane Poisson integral of `u` with
`u t / (1 + t ^ 2) ∈ L^1(ℝ)` at any point `x₀ ∈ ℝ` of continuity of `u`. -/
theorem tendsto_poissonIntegralUHP_of_integrable {u : ℝ → ℝ}
    (hu : Integrable (fun t : ℝ ↦ u t / (1 + t ^ 2)) volume)
    {x₀ : ℝ} (hc : ContinuousAt u x₀) :
    Tendsto (fun w : ℂ ↦ ∫ t : ℝ, poissonKernelUHP w t * u t)
      (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) (𝓝 (u x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by linarith)
  set C₀ : ℝ := 2 + (1 + 2 * x₀ ^ 2) / (δ / 2) ^ 2
  have hC₀ : 0 < C₀ := by positivity
  have hu_sub_int : Integrable (fun t : ℝ ↦ |u t - u x₀| / (1 + t ^ 2)) volume := by
    have h1 : Integrable (fun t : ℝ ↦ |u t / (1 + t ^ 2)| + |u x₀| / (1 + t ^ 2)) volume :=
      hu.norm.add ((integrable_inv_one_add_sq.const_mul |u x₀|).congr (.of_forall fun t ↦ by
        simp [div_eq_mul_inv]))
    have hmeas_u : AEStronglyMeasurable u volume := by
      have h2 : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_pow 2)
      refine (hu.aestronglyMeasurable.mul h2.aestronglyMeasurable).congr (.of_forall fun t ↦ ?_)
      have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      exact div_mul_cancel₀ _ hpos
    have hinv_cont : Continuous fun t : ℝ ↦ (1 + t ^ 2)⁻¹ :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun t ↦
        (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
    simp_rw [div_eq_mul_inv] at h1 ⊢
    refine h1.mono' (((hmeas_u.sub aestronglyMeasurable_const).norm).mul
      hinv_cont.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have habs : |u t * (1 + t ^ 2)⁻¹| = |u t| * (1 + t ^ 2)⁻¹ := by
      rw [abs_mul, abs_inv, abs_of_pos hpos]
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hpos, abs_abs, habs]
    have htri : |u t - u x₀| ≤ |u t| + |u x₀| := abs_sub (u t) (u x₀)
    calc |u t - u x₀| * (1 + t ^ 2)⁻¹
        ≤ (|u t| + |u x₀|) * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right htri (inv_nonneg.2 hpos.le)
      _ = |u t| * (1 + t ^ 2)⁻¹ + |u x₀| * (1 + t ^ 2)⁻¹ := add_mul _ _ _
  set M_u : ℝ := ∫ t : ℝ, |u t - u x₀| / (1 + t ^ 2)
  have hM_u : 0 ≤ M_u := integral_nonneg fun t ↦ by positivity
  set η : ℝ := min (δ / 4) (Real.pi * ε / (9 * C₀ * (M_u + 1) + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [inter_mem_nhdsWithin {z : ℂ | 0 < z.im} (Metric.ball_mem_nhds (x₀ : ℂ) hη)]
    with w ⟨(hw_im : 0 < w.im), hw_ball⟩
  have hdist : ‖w - (x₀ : ℂ)‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
  have hre_dist : |w.re - x₀| < δ / 4 :=
    lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - (x₀ : ℂ)))
      (lt_of_lt_of_le hdist (min_le_left _ _))
  have him_lt : w.im < Real.pi * ε / (9 * C₀ * (M_u + 1) + 1) :=
    lt_of_le_of_lt
      (by simpa [Complex.sub_im, abs_of_pos hw_im] using Complex.abs_im_le_norm (w - (x₀ : ℂ)))
      (lt_of_lt_of_le hdist (min_le_right _ _))
  have hint_P := integrable_poissonKernelUHP hw_im
  have hint_Pu := integrable_poissonKernelUHP_mul hu hw_im
  have hint_diff : Integrable (fun t : ℝ ↦ poissonKernelUHP w t * (u t - u x₀)) volume :=
    (hint_Pu.sub (hint_P.mul_const (u x₀))).congr (.of_forall fun t ↦ by dsimp; ring)
  have hsub : (∫ t : ℝ, poissonKernelUHP w t * u t) - u x₀ =
      ∫ t : ℝ, poissonKernelUHP w t * (u t - u x₀) := by
    have hconst : ∫ t : ℝ, poissonKernelUHP w t * u x₀ = u x₀ := by
      rw [integral_mul_const, integral_poissonKernelUHP hw_im, one_mul]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hint_Pu (hint_P.mul_const (u x₀))]
    exact integral_congr_ae (.of_forall fun t ↦ by ring)
  rw [Real.dist_eq, hsub]
  set I := Set.Icc (x₀ - δ / 2) (x₀ + δ / 2)
  have hsplit := integral_add_compl (s := I) measurableSet_Icc hint_diff
  have hnear : ‖∫ t in I, poissonKernelUHP w t * (u t - u x₀)‖ ≤ ε / 2 := by
    calc ‖∫ t in I, poissonKernelUHP w t * (u t - u x₀)‖
        ≤ ∫ t in I, ‖poissonKernelUHP w t * (u t - u x₀)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in I, poissonKernelUHP w t * (ε / 2) := by
          refine setIntegral_mono_on hint_diff.norm.integrableOn
            (hint_P.mul_const (ε / 2)).integrableOn measurableSet_Icc fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw_im t)]
          have ht_near : dist t x₀ < δ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Real.dist_eq] using hcont ht_near))
            (poissonKernelUHP_nonneg hw_im t)
      _ = (∫ t in I, poissonKernelUHP w t) * (ε / 2) := integral_mul_const _ _
      _ ≤ 1 * (ε / 2) := by
          gcongr
          rw [← harmonicMeasureUHP_def]
          exact harmonicMeasureUHP_le_one I hw_im
      _ = ε / 2 := one_mul _
  have hfar : ‖∫ t in Iᶜ, poissonKernelUHP w t * (u t - u x₀)‖ < ε / 2 := by
    have hfar_pt : ∀ t ∈ Iᶜ,
        poissonKernelUHP w t ≤ (4 * C₀ * w.im / Real.pi) / (1 + t ^ 2) := fun t ht ↦ by
      have hgt : δ / 2 < |t - x₀| := by
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have htw : |t - x₀| / 2 ≤ |t - w.re| := by
        have htri := abs_add_le (t - w.re) (w.re - x₀)
        rw [sub_add_sub_cancel] at htri
        linarith
      have hsq_den : (t - x₀) ^ 2 / 4 ≤ (w.re - t) ^ 2 + w.im ^ 2 := by
        have h1 : ((t - x₀) / 2) ^ 2 ≤ (t - w.re) ^ 2 := by
          rw [← sq_abs ((t - x₀) / 2), ← sq_abs (t - w.re), abs_div, abs_two]
          nlinarith [abs_nonneg (t - x₀)]
        have h2 : (t - w.re) ^ 2 = (w.re - t) ^ 2 := by ring
        nlinarith [sq_nonneg w.im]
      have hone_add : 1 + t ^ 2 ≤ C₀ * (t - x₀) ^ 2 := by
        have hsq_t : t ^ 2 ≤ 2 * (t - x₀) ^ 2 + 2 * x₀ ^ 2 := by
          have : 0 ≤ (t - 2 * x₀) ^ 2 := sq_nonneg _
          nlinarith [sq_nonneg t, sq_nonneg x₀]
        have hsq_d : (δ / 2) ^ 2 ≤ (t - x₀) ^ 2 := by
          rw [← sq_abs (t - x₀)]
          nlinarith [abs_nonneg (t - x₀)]
        have h1d : 1 ≤ (t - x₀) ^ 2 / (δ / 2) ^ 2 := by
          rw [le_div_iff₀ (by positivity : 0 < (δ / 2) ^ 2)]; linarith
        have hxd : (1 + 2 * x₀ ^ 2) ≤ ((1 + 2 * x₀ ^ 2) / (δ / 2) ^ 2) * (t - x₀) ^ 2 := by
          calc 1 + 2 * x₀ ^ 2 = (1 + 2 * x₀ ^ 2) * 1 := (mul_one _).symm
            _ ≤ (1 + 2 * x₀ ^ 2) * ((t - x₀) ^ 2 / (δ / 2) ^ 2) := by
                gcongr
            _ = ((1 + 2 * x₀ ^ 2) / (δ / 2) ^ 2) * (t - x₀) ^ 2 := by ring
        dsimp [C₀]; linarith
      have htx_pos : 0 < (t - x₀) ^ 2 := by
        rw [← sq_abs (t - x₀)]
        exact sq_pos_of_pos ((half_pos hδ).trans hgt)
      have hden_pos : 0 < (w.re - t) ^ 2 + w.im ^ 2 := by positivity
      calc poissonKernelUHP w t
          = (1 / Real.pi) * (w.im / ((w.re - t) ^ 2 + w.im ^ 2)) := poissonKernelUHP_def w t
        _ ≤ (1 / Real.pi) * (w.im / ((t - x₀) ^ 2 / 4)) := by gcongr
        _ = (4 * w.im / Real.pi) / (t - x₀) ^ 2 := by field_simp
        _ ≤ (4 * w.im / Real.pi) / ((1 + t ^ 2) / C₀) := by
            gcongr; rw [div_le_iff₀ hC₀]; linarith
        _ = (4 * C₀ * w.im / Real.pi) / (1 + t ^ 2) := by field_simp
    have hbound : ‖∫ t in Iᶜ, poissonKernelUHP w t * (u t - u x₀)‖ ≤
        (4 * C₀ * w.im / Real.pi) * M_u := by
      calc ‖∫ t in Iᶜ, poissonKernelUHP w t * (u t - u x₀)‖
          ≤ ∫ t in Iᶜ, ‖poissonKernelUHP w t * (u t - u x₀)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Iᶜ, (4 * C₀ * w.im / Real.pi) * (|u t - u x₀| / (1 + t ^ 2)) := by
            refine setIntegral_mono_on hint_diff.norm.integrableOn
              (hu_sub_int.const_mul _).integrableOn measurableSet_Icc.compl fun t ht ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw_im t),
              mul_div_assoc']
            exact (mul_le_mul_of_nonneg_right (hfar_pt t ht) (abs_nonneg _)).trans_eq (by ring)
        _ = (4 * C₀ * w.im / Real.pi) * ∫ t in Iᶜ, |u t - u x₀| / (1 + t ^ 2) :=
            integral_const_mul _ _
        _ ≤ (4 * C₀ * w.im / Real.pi) * M_u := by
            gcongr
            exact setIntegral_le_integral hu_sub_int (.of_forall fun t ↦ by positivity)
    have hlt : (4 * C₀ * w.im / Real.pi) * M_u < ε / 2 := by
      have h2 := (lt_div_iff₀ (by positivity : 0 < 9 * C₀ * (M_u + 1) + 1)).1 him_lt
      have hpos1 : 0 ≤ C₀ * (M_u + 1) * w.im + w.im := by positivity
      have hpos2 : 0 ≤ C₀ * w.im := mul_nonneg hC₀.le hw_im.le
      have h1 : 8 * C₀ * (M_u + 1) * w.im < Real.pi * ε := by linarith
      have h3 : 8 * C₀ * M_u * w.im ≤ 8 * C₀ * (M_u + 1) * w.im := by linarith
      rw [show (4 * C₀ * w.im / Real.pi) * M_u = (4 * C₀ * M_u * w.im) / Real.pi by ring,
        div_lt_iff₀ Real.pi_pos]
      linarith
    exact lt_of_le_of_lt hbound hlt
  calc |∫ t : ℝ, poissonKernelUHP w t * (u t - u x₀)|
      = ‖(∫ t in I, poissonKernelUHP w t * (u t - u x₀)) +
          ∫ t in Iᶜ, poissonKernelUHP w t * (u t - u x₀)‖ := by rw [hsplit, Real.norm_eq_abs]
    _ ≤ ‖∫ t in I, poissonKernelUHP w t * (u t - u x₀)‖ +
          ‖∫ t in Iᶜ, poissonKernelUHP w t * (u t - u x₀)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnear hfar
    _ = ε := add_halves ε

/-! ### Section 2: Nonnegative Harmonic Majorization on $\mathbb{H}$ -/

private noncomputable def bumpCutoff (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - |t|))

private lemma bumpCutoff_nonneg (n : ℕ) (t : ℝ) : 0 ≤ bumpCutoff n t :=
  le_max_left _ _

private lemma bumpCutoff_le_one (n : ℕ) (t : ℝ) : bumpCutoff n t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma bumpCutoff_mono {m n : ℕ} (hmn : m ≤ n) (t : ℝ) :
    bumpCutoff m t ≤ bumpCutoff n t := by
  have hm : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

private lemma bumpCutoff_eq_zero_of_ge (n : ℕ) {t : ℝ} (ht : (n : ℝ) + 1 ≤ |t|) :
    bumpCutoff n t = 0 := by
  rw [bumpCutoff, max_eq_left]
  exact min_le_of_right_le (by linarith)

private lemma tendsto_bumpCutoff (t : ℝ) :
    Tendsto (fun n : ℕ ↦ bumpCutoff n t) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |t|)] with n hn
  have hle : |t| ≤ (n : ℝ) := (Nat.le_ceil |t|).trans (Nat.cast_le.2 hn)
  rw [bumpCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma continuous_bumpCutoff (n : ℕ) : Continuous (bumpCutoff n) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma continuous_poissonKernelUHP {w : ℂ} (hw : 0 < w.im) :
    Continuous (poissonKernelUHP w) := by
  have heq : poissonKernelUHP w =
      fun t : ℝ ↦ (1 / Real.pi) * (w.im / ((w.re - t) ^ 2 + w.im ^ 2)) :=
    funext fun t ↦ poissonKernelUHP_def w t
  rw [heq]
  exact continuous_const.mul (continuous_const.div
    (((continuous_const.sub continuous_id).pow 2).add continuous_const)
    fun t ↦ by positivity)

private lemma poissonIntegral_cutoff_le_of_nonneg_harmonicOnNhd {v : ℂ → ℝ}
    (hv_harm : HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hv_cont : ContinuousOn v {z : ℂ | 0 ≤ z.im})
    (hv_nonneg : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ v z)
    (n : ℕ) {w : ℂ} (hw : 0 < w.im) :
    ∫ t : ℝ, poissonKernelUHP w t * (bumpCutoff n t * v (t : ℂ)) ≤ v w := by
  let vn : ℝ → ℝ := fun t ↦ bumpCutoff n t * v (t : ℂ)
  have hvn_cont : Continuous vn :=
    (continuous_bumpCutoff n).mul
      (hv_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp)
  have hvn_nonneg : ∀ t : ℝ, 0 ≤ vn t := fun t ↦
    mul_nonneg (bumpCutoff_nonneg n t) (hv_nonneg (t : ℂ) (by simp))
  have hvn_supp : ∀ t : ℝ, (n : ℝ) + 1 ≤ |t| → vn t = 0 := fun t ht ↦ by
    simp [vn, bumpCutoff_eq_zero_of_ge n ht]
  have hvn_int : Integrable vn volume := by
    have heq : vn = Set.indicator (Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) vn := by
      ext t
      by_cases ht : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · exact hvn_supp t (by rw [abs_of_neg (by linarith)]; linarith)
        · exact hvn_supp t (by rw [abs_of_pos (by linarith)]; linarith)
    rw [heq]
    exact (hvn_cont.continuousOn.integrableOn_Icc (μ := volume)).integrable_indicator
      measurableSet_Icc
  have hvn_weighted : Integrable (fun t : ℝ ↦ vn t / (1 + t ^ 2)) volume := by
    refine hvn_int.mono' ((hvn_cont.div (continuous_const.add (continuous_pow 2))
      fun t ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne').aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_of_nonneg (hvn_nonneg t)]
    exact div_le_self (hvn_nonneg t) (by nlinarith [sq_nonneg t])
  let Pn : ℂ → ℝ := fun z ↦
    if 0 < z.im then ∫ t : ℝ, poissonKernelUHP z t * vn t else vn z.re
  have hPn_harm : HarmonicOnNhd Pn {z : ℂ | 0 < z.im} := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    intro z (hz : 0 < z.im)
    refine (harmonicAt_congr_nhds ?_).1
      (harmonicOnNhd_poissonIntegralUHP_of_integrable hvn_weighted z hz)
    filter_upwards [hopen.mem_nhds hz] with u hu; simp [Pn, hu]
  have hPn_cont : ContinuousOn Pn {z : ℂ | 0 ≤ z.im} := by
    intro z (hz : 0 ≤ z.im)
    by_cases hpos : 0 < z.im
    · exact (hPn_harm z hpos).1.continuousAt.continuousWithinAt
    · have hzero : z.im = 0 := le_antisymm (not_lt.1 hpos) hz
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzero])
      have hsplit : {u : ℂ | 0 ≤ u.im} = {u : ℂ | 0 < u.im} ∪ {u : ℂ | u.im = 0} := by
        ext u; change 0 ≤ u.im ↔ 0 < u.im ∨ u.im = 0; exact le_iff_lt_or_eq.trans (by tauto)
      rw [hsplit]
      refine ContinuousWithinAt.union ?_ ?_
      · have ht := tendsto_poissonIntegralUHP_of_integrable hvn_weighted (x₀ := z.re)
          hvn_cont.continuousAt
        rw [ContinuousWithinAt, show Pn z = vn z.re by simp [Pn, hzero], hz_eq]
        exact ht.congr'
          (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u.im); simp [Pn, hu])
      · rw [ContinuousWithinAt, show Pn z = vn z.re by simp [Pn, hzero]]
        refine ((hvn_cont.comp Complex.continuous_re).continuousAt.continuousWithinAt).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : u.im = 0)
        simp [Pn, hu]
  set Mn : ℝ := ∫ t : ℝ, vn t
  have hMn : 0 ≤ Mn := integral_nonneg hvn_nonneg
  have hPn_far : ∀ z : ℂ, 0 ≤ z.im → 2 * ((n : ℝ) + 1) + 1 ≤ ‖z‖ →
      Pn z ≤ 4 * Mn / (Real.pi * ‖z‖) := fun z hz hnorm ↦ by
    have hz_pos : 0 < ‖z‖ := by linarith
    dsimp [Pn]; split_ifs with him
    · have hpt : ∀ t : ℝ, poissonKernelUHP z t * vn t ≤ (4 / (Real.pi * ‖z‖)) * vn t :=
        fun t ↦ by
          by_cases ht : |t| < (n : ℝ) + 1
          · have hzt : ‖z‖ / 2 ≤ ‖z - (t : ℂ)‖ := by
              have h1 := norm_sub_norm_le z (t : ℂ)
              rw [Complex.norm_real, Real.norm_eq_abs] at h1
              linarith
            have hsq : ‖z‖ ^ 2 / 4 ≤ (z.re - t) ^ 2 + z.im ^ 2 := by
              have hns : ‖z‖ ^ 2 / 4 ≤ ‖z - (t : ℂ)‖ ^ 2 := by
                have := sq_le_sq' (by linarith [norm_nonneg z, norm_nonneg (z - (t : ℂ))]) hzt
                rw [div_pow] at this; linarith
              have hns_eq : ‖z - (t : ℂ)‖ ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply]
                simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
                  Complex.ofReal_im, sub_zero]
                ring
              linarith
            have hzim : z.im ≤ ‖z‖ :=
              (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
            have hk : poissonKernelUHP z t ≤ 4 / (Real.pi * ‖z‖) := by
              calc poissonKernelUHP z t
                  = (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) :=
                    poissonKernelUHP_def z t
                _ ≤ (1 / Real.pi) * (‖z‖ / (‖z‖ ^ 2 / 4)) := by
                    gcongr
                _ = 4 / (Real.pi * ‖z‖) := by field_simp
            exact mul_le_mul_of_nonneg_right hk (hvn_nonneg t)
          · push Not at ht
            simp [hvn_supp t ht]
      have hint_Pvn : Integrable (fun t : ℝ ↦ poissonKernelUHP z t * vn t) volume :=
        integrable_poissonKernelUHP_mul hvn_weighted him
      calc ∫ t : ℝ, poissonKernelUHP z t * vn t
          ≤ ∫ t : ℝ, (4 / (Real.pi * ‖z‖)) * vn t :=
            integral_mono hint_Pvn (hvn_int.const_mul _) hpt
        _ = 4 / (Real.pi * ‖z‖) * Mn := integral_const_mul _ _
        _ = 4 * Mn / (Real.pi * ‖z‖) := by ring
    · have hzero : z.im = 0 := le_antisymm (not_lt.1 him) hz
      have hre : (n : ℝ) + 1 ≤ |z.re| := by
        have hnz : ‖z‖ = |z.re| := by
          rw [Complex.norm_eq_sqrt_sq_add_sq, hzero]
          simp [Real.sqrt_sq_eq_abs]
        linarith
      rw [hvn_supp z.re hre]
      positivity
  have heps_le : ∀ ε : ℝ, 0 < ε → Pn w - ε ≤ v w := fun ε hε ↦ by
    set R : ℝ := max (‖w‖ + 1) (max (2 * ((n : ℝ) + 1) + 1) (4 * Mn / (Real.pi * ε) + 1))
    have hR_w : ‖w‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR_far : 2 * ((n : ℝ) + 1) + 1 ≤ R :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hR_eps : 4 * Mn / (Real.pi * ε) + 1 ≤ R :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hR_pos : 0 < R := by linarith
    let U : Set ℂ := {z : ℂ | 0 < z.im} ∩ Metric.ball (0 : ℂ) R
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
    have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_right
    have hU_cl : closure U ⊆ {z : ℂ | 0 ≤ z.im} ∩ Metric.closedBall (0 : ℂ) R := by
      refine closure_minimal
        (fun z ⟨(hz1 : 0 < z.im), hz2⟩ ↦ ⟨hz1.le, Metric.ball_subset_closedBall hz2⟩) ?_
      exact (isClosed_le continuous_const Complex.continuous_im).inter Metric.isClosed_closedBall
    have hU_fr : ∀ z ∈ frontier U, z.im = 0 ∨ ‖z‖ = R := fun z ⟨hz_cl, hz_int⟩ ↦ by
      have hz := hU_cl hz_cl
      have hz_nU : z ∉ U := fun hzU ↦ hz_int (hU_open.interior_eq.symm ▸ hzU)
      have hz_im : 0 ≤ z.im := hz.1
      have hz_ball : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
      by_contra hneither
      rw [not_or] at hneither
      exact hz_nU ⟨lt_of_le_of_ne hz_im (Ne.symm hneither.1),
        by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_ne hz_ball hneither.2⟩
    have hsub : TauCeti.SubharmonicOn (fun z ↦ Pn z - ε) U :=
      ((hPn_harm.mono Set.inter_subset_left).sub (harmonicOnNhd_const ε)).subharmonicOn
    have hsub_cont : ContinuousOn (fun z ↦ Pn z - ε) (closure U) :=
      (hPn_cont.mono (hU_cl.trans Set.inter_subset_left)).sub continuousOn_const
    have hv_harm_U : HarmonicOnNhd v U := hv_harm.mono Set.inter_subset_left
    have hv_cont_U : ContinuousOn v (closure U) :=
      hv_cont.mono (hU_cl.trans Set.inter_subset_left)
    have hfr_le : ∀ z ∈ frontier U, Pn z - ε ≤ v z := fun z hz ↦ by
      have hz_cl := hU_cl hz.1
      rcases hU_fr z hz with h0 | hR
      · have hvn_le : vn z.re ≤ v z := by
          have hz_eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [h0])
          dsimp [vn]; rw [hz_eq]
          exact mul_le_of_le_one_left (hv_nonneg z hz_cl.1) (bumpCutoff_le_one n z.re)
        have hPn0 : Pn z = vn z.re := by simp [Pn, h0]
        linarith
      · have hPn_far_z := hPn_far z hz_cl.1 (by linarith)
        have hPn_eps : Pn z ≤ ε := by
          rw [hR] at hPn_far_z
          have h1 : 4 * Mn / (Real.pi * R) ≤ ε := by
            rw [div_le_iff₀ (by positivity)]
            have h2 := (div_le_iff₀ (by positivity : 0 < Real.pi * ε)).1 (by linarith :
              4 * Mn / (Real.pi * ε) ≤ R)
            linarith
          linarith
        linarith [hv_nonneg z hz_cl.1]
    exact hsub.le_of_le_frontier hU_open hU_bdd hsub_cont hv_harm_U hv_cont_U hfr_le w
      (subset_closure ⟨hw, by simpa [Metric.mem_ball, dist_eq_norm] using hR_w⟩)
  have hPn_le : Pn w ≤ v w :=
    le_of_forall_pos_lt_add fun ε hε ↦ by linarith [heps_le (ε / 2) (half_pos hε)]
  simpa [Pn, hw, vn] using hPn_le

private lemma integrable_and_poissonIntegralUHP_le_of_nonneg_harmonicOnNhd {v : ℂ → ℝ}
    (hv_harm : HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hv_cont : ContinuousOn v {z : ℂ | 0 ≤ z.im})
    (hv_nonneg : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ v z)
    {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun t : ℝ ↦ poissonKernelUHP w t * v (t : ℂ)) volume ∧
      ∫ t : ℝ, poissonKernelUHP w t * v (t : ℂ) ≤ v w := by
  let g : ℝ → ℝ := fun t ↦ poissonKernelUHP w t * v (t : ℂ)
  let gn : ℕ → ℝ → ℝ := fun n t ↦ poissonKernelUHP w t * (bumpCutoff n t * v (t : ℂ))
  have hv_real_cont : Continuous (fun t : ℝ ↦ v (t : ℂ)) :=
    hv_cont.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp
  have hg_cont : Continuous g := (continuous_poissonKernelUHP hw).mul hv_real_cont
  have hgn_cont : ∀ n : ℕ, Continuous (gn n) := fun n ↦
    (continuous_poissonKernelUHP hw).mul ((continuous_bumpCutoff n).mul hv_real_cont)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    mul_nonneg (poissonKernelUHP_nonneg hw t) (hv_nonneg (t : ℂ) (by simp))
  have hgn_nonneg : ∀ (n : ℕ) (t : ℝ), 0 ≤ gn n t := fun n t ↦
    mul_nonneg (poissonKernelUHP_nonneg hw t)
      (mul_nonneg (bumpCutoff_nonneg n t) (hv_nonneg (t : ℂ) (by simp)))
  have hgn_int : ∀ n : ℕ, Integrable (gn n) volume := fun n ↦ by
    have hP := integrable_poissonKernelUHP hw
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuous_bumpCutoff n).mul hv_real_cont).continuousOn
        (s := Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)))
    refine (hP.const_mul (max 0 C)).mono' (hgn_cont n).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    have hvn_bd : |bumpCutoff n t * v (t : ℂ)| ≤ max 0 C := by
      by_cases ht : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      · exact (hC t ht).trans (le_max_right _ _)
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        have hcut : bumpCutoff n t = 0 := by
          rcases ht with hlt | hgt
          · exact bumpCutoff_eq_zero_of_ge n (by rw [abs_of_neg (by linarith)]; linarith)
          · exact bumpCutoff_eq_zero_of_ge n (by rw [abs_of_pos (by linarith)]; linarith)
        simp [hcut]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw t), mul_comm]
    exact mul_le_mul_of_nonneg_right hvn_bd (poissonKernelUHP_nonneg hw t)
  have hgn_mono : Monotone (fun n t ↦ ENNReal.ofReal (gn n t)) := fun m n hmn t ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (bumpCutoff_mono hmn t) (hv_nonneg (t : ℂ) (by simp)))
      (poissonKernelUHP_nonneg hw t))
  have hgn_sup : ∀ t : ℝ, (⨆ n : ℕ, ENNReal.ofReal (gn n t)) = ENNReal.ofReal (g t) := fun t ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (gn n t)) atTop
        (𝓝 (ENNReal.ofReal (g t))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      dsimp only [g, gn]
      have ht := ((tendsto_bumpCutoff t).mul_const (v (t : ℂ))).const_mul (poissonKernelUHP w t)
      rwa [one_mul] at ht
    have ht_mono : Monotone fun n : ℕ ↦ ENNReal.ofReal (gn n t) := fun _ _ h ↦ hgn_mono h t
    exact tendsto_nhds_unique (tendsto_atTop_iSup ht_mono) hlim
  have hlint_le : ∫⁻ t : ℝ, ENNReal.ofReal (g t) ≤ ENNReal.ofReal (v w) := by
    have hmeas : ∀ n : ℕ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (gn n t)) := fun n ↦
      ENNReal.continuous_ofReal.measurable.comp (hgn_cont n).measurable
    simp_rw [← hgn_sup]
    rw [lintegral_iSup hmeas hgn_mono]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgn_int n) (.of_forall (hgn_nonneg n))]
    exact ENNReal.ofReal_le_ofReal
      (poissonIntegral_cutoff_le_of_nonneg_harmonicOnNhd hv_harm hv_cont hv_nonneg n hw)
  have hg_int : Integrable g volume := by
    refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ t : ℝ, ‖g t‖ₑ ≤ ENNReal.ofReal (v w) := by
      refine (lintegral_mono fun t ↦ ?_).trans hlint_le
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg t)]
    exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (hv_nonneg w hw.le),
    ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nonneg)]
  exact hlint_le

/-- If `v` is harmonic on `{0 < z.im}`, continuous on `{0 ≤ z.im}`, and nonnegative on
`{0 ≤ z.im}`, then `v(t) / (1 + t ^ 2)` is integrable on `ℝ`. -/
theorem integrable_div_one_add_sq_of_nonneg_harmonicOnNhd {v : ℂ → ℝ}
    (hv_harm : HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hv_cont : ContinuousOn v {z : ℂ | 0 ≤ z.im})
    (hv_nonneg : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ v z) :
    Integrable (fun t : ℝ ↦ v (t : ℂ) / (1 + t ^ 2)) volume := by
  have hint := (integrable_and_poissonIntegralUHP_le_of_nonneg_harmonicOnNhd
    hv_harm hv_cont hv_nonneg (w := Complex.I) (by simp)).1
  refine (hint.const_mul Real.pi).congr (.of_forall fun t ↦ ?_)
  have hP : poissonKernelUHP Complex.I t = 1 / (Real.pi * (1 + t ^ 2)) := by
    rw [poissonKernelUHP_def]
    simp only [Complex.I_re, Complex.I_im, zero_sub, neg_sq]
    field_simp
    ring
  dsimp only
  rw [hP]
  field_simp [Real.pi_ne_zero]

/-- Nonnegative harmonic Poisson majorization on $\mathbb{H}$: for `v` harmonic on
`{0 < z.im}`, continuous on `{0 ≤ z.im}`, and nonnegative on `{0 ≤ z.im}`, its Poisson integral
is bounded above by `v w`. -/
theorem poissonIntegralUHP_le_of_nonneg_harmonicOnNhd {v : ℂ → ℝ}
    (hv_harm : HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hv_cont : ContinuousOn v {z : ℂ | 0 ≤ z.im})
    (hv_nonneg : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ v z)
    {w : ℂ} (hw : 0 < w.im) :
    ∫ t : ℝ, poissonKernelUHP w t * v (t : ℂ) ≤ v w :=
  (integrable_and_poissonIntegralUHP_le_of_nonneg_harmonicOnNhd
    hv_harm hv_cont hv_nonneg hw).2

/-- Nonnegative harmonic Poisson majorization in difference form:
`0 ≤ v w - ∫ t, poissonKernelUHP w t * v t`. -/
theorem harmonic_sub_poissonIntegral_nonneg_of_nonneg {v : ℂ → ℝ}
    (hv_harm : HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hv_cont : ContinuousOn v {z : ℂ | 0 ≤ z.im})
    (hv_nonneg : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ v z)
    {w : ℂ} (hw : 0 < w.im) :
    0 ≤ v w - ∫ t : ℝ, poissonKernelUHP w t * v t :=
  sub_nonneg.2 (poissonIntegralUHP_le_of_nonneg_harmonicOnNhd hv_harm hv_cont hv_nonneg hw)

/-! ### Section 3: Growth Rigidity under Schwarz Reflection and Arc Bounds -/

private noncomputable def uhpReflect (h : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 ≤ z.im then h z else -h (starRingEnd ℂ z)

private lemma uhpReflect_of_nonneg {h : ℂ → ℝ} {z : ℂ} (hz : 0 ≤ z.im) :
    uhpReflect h z = h z :=
  ite_eq_left hz

private lemma uhpReflect_conj {h : ℂ → ℝ} (hh_real : ∀ t : ℝ, h (t : ℂ) = 0) (z : ℂ) :
    uhpReflect h (starRingEnd ℂ z) = -uhpReflect h z := by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hpos : 0 ≤ (starRingEnd ℂ z).im := by simp [hz.le]
    rw [uhpReflect, ite_eq_left hpos, uhpReflect, ite_eq_right (not_le.2 hz), neg_neg]
  · have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    rw [hzeq, Complex.conj_ofReal, uhpReflect_of_nonneg (by simp), hh_real z.re, neg_zero]
  · have hneg : ¬ 0 ≤ (starRingEnd ℂ z).im := by simp [hz]
    rw [uhpReflect, ite_eq_right hneg, Complex.conj_conj, uhpReflect_of_nonneg hz.le]

private lemma continuous_uhpReflect {h : ℂ → ℝ}
    (hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.im})
    (hh_real : ∀ t : ℝ, h (t : ℂ) = 0) :
    Continuous (uhpReflect h) := by
  have hs₁ : ContinuousOn (uhpReflect h) {z : ℂ | 0 ≤ z.im} :=
    hh_cont.congr fun z hz ↦ uhpReflect_of_nonneg hz
  have hs₂ : ContinuousOn (uhpReflect h) {z : ℂ | z.im ≤ 0} := by
    have hconj : ContinuousOn (fun z : ℂ ↦ -h (starRingEnd ℂ z)) {z : ℂ | z.im ≤ 0} :=
      (hh_cont.comp Complex.continuous_conj.continuousOn fun z hz ↦ by
        change 0 ≤ (starRingEnd ℂ z).im
        simp only [Complex.conj_im, Left.nonneg_neg_iff]
        exact hz).neg
    refine hconj.congr fun z hz ↦ ?_
    by_cases h0 : 0 ≤ z.im
    · have him : z.im = 0 := le_antisymm hz h0
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [uhpReflect_of_nonneg h0]
      change h z = -h (starRingEnd ℂ z)
      rw [hzeq, Complex.conj_ofReal, hh_real z.re, neg_zero]
    · exact ite_eq_right h0
  have huniv : {z : ℂ | 0 ≤ z.im} ∪ {z : ℂ | z.im ≤ 0} = Set.univ := by
    ext z; simp [le_total 0 z.im]
  have hu := hs₁.union_of_isClosed hs₂
    (isClosed_le continuous_const Complex.continuous_im)
    (isClosed_le Complex.continuous_im continuous_const)
  rw [huniv, continuousOn_univ] at hu
  exact hu

private lemma intervalIntegral_two_pi_eq_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → E} (hcont : Continuous φ)
    (hper : Function.Periodic φ (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, φ θ = ∫ θ in (0 : ℝ)..Real.pi, (φ θ + φ (-θ)) := by
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [zero_add, hpi] at hshift
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
    (b := 0) (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
  have hneg : ∫ θ in (-Real.pi)..0, φ θ = ∫ θ in (0 : ℝ)..Real.pi, φ (-θ) := by simp
  have hneg_cont : Continuous (fun θ : ℝ ↦ φ (-θ)) := hcont.comp continuous_neg
  rw [hneg, add_comm, ← intervalIntegral.integral_add (f := φ) (g := fun θ ↦ φ (-θ))
    (hcont.intervalIntegrable 0 Real.pi) (hneg_cont.intervalIntegrable 0 Real.pi)]

private lemma harmonicOnNhd_uhpReflect {h : ℂ → ℝ}
    (hh_harm : HarmonicOnNhd h {z : ℂ | 0 < z.im})
    (hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.im})
    (hh_real : ∀ t : ℝ, h (t : ℂ) = 0) :
    HarmonicOnNhd (uhpReflect h) Set.univ := by
  classical
  have hcont : Continuous (uhpReflect h) := continuous_uhpReflect hh_cont hh_real
  intro z₀ _
  rcases lt_trichotomy z₀.im 0 with hz₀ | hz₀ | hz₀
  · have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have h_conj : HarmonicAt (fun z ↦ -h (Complex.conjLIE z)) z₀ := by
      have hcomp := (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff Complex.conjLIE).2
        (hh_harm (Complex.conjLIE z₀) (by simp [hz₀]))
      exact hcomp.neg
    refine (harmonicAt_congr_nhds ?_).2 h_conj
    filter_upwards [hopen.mem_nhds hz₀] with z (hz : z.im < 0)
    rw [uhpReflect, ite_eq_right (not_le.2 hz)]
    rfl
  · let P : ℂ → ℝ := TauCeti.planarPoissonIntegral (uhpReflect h) z₀ 1
    let P_cl : ℂ → ℝ := fun z ↦ if z ∈ Metric.ball z₀ 1 then P z else uhpReflect h z
    have hP_ci : CircleIntegrable (uhpReflect h) z₀ 1 :=
      hcont.continuousOn.circleIntegrable'
    have hP_harm : HarmonicOnNhd P (Metric.ball z₀ 1) :=
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hP_ci).mono fun z hz ↦ by
        have h1 : dist z z₀ < 1 := Metric.mem_ball.1 hz
        rw [dist_eq_norm] at h1
        simpa [Metric.mem_sphere, dist_eq_norm] using h1.ne
    have hP_cl_cont : ContinuousOn P_cl (Metric.closedBall z₀ 1) := by
      intro z hz
      by_cases hzb : z ∈ Metric.ball z₀ 1
      · have hev : P_cl =ᶠ[𝓝 z] P := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with w hw
          dsimp only [P_cl]; rw [ite_eq_left hw]
        exact ((hP_harm z hzb).1.continuousAt.congr hev.symm).continuousWithinAt
      · have hzs : z ∈ Metric.sphere z₀ 1 := by
          rw [Metric.mem_sphere]
          rw [Metric.mem_closedBall] at hz
          rw [Metric.mem_ball, not_lt] at hzb
          exact le_antisymm hz hzb
        have hsplit : Metric.closedBall z₀ 1 = Metric.ball z₀ 1 ∪ Metric.sphere z₀ 1 :=
          (Metric.ball_union_sphere (x := z₀) (ε := (1 : ℝ))).symm
        rw [hsplit]
        refine ContinuousWithinAt.union ?_ ?_
        · have ht := TauCeti.tendsto_planarPoissonIntegral (c := z₀) (R := (1 : ℝ))
            hcont.continuousOn (by simpa [abs_of_pos one_pos] using hzs)
          rw [abs_of_pos one_pos] at ht
          rw [ContinuousWithinAt, show P_cl z = uhpReflect h z by
            dsimp only [P_cl]; rw [ite_eq_right hzb]]
          exact ht.congr' (by
            filter_upwards [self_mem_nhdsWithin] with w hw
            dsimp only [P_cl]; rw [ite_eq_left hw])
        · rw [ContinuousWithinAt, show P_cl z = uhpReflect h z by
            dsimp only [P_cl]; rw [ite_eq_right hzb]]
          refine (hcont.continuousAt.continuousWithinAt).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hw_nb : w ∉ Metric.ball z₀ 1 := fun hwb ↦
            (Metric.mem_sphere.1 hw).not_lt (Metric.mem_ball.1 hwb)
          dsimp only [P_cl]; rw [ite_eq_right hw_nb]
    have hP_real_zero : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball z₀ 1 → P (x : ℂ) = 0 := fun x hx ↦ by
      have hz₀_real : starRingEnd ℂ z₀ = z₀ := Complex.ext rfl (by simp [hz₀])
      let φ : ℝ → ℝ := fun θ ↦
        poissonKernel z₀ (x : ℂ) (circleMap z₀ 1 θ) * uhpReflect h (circleMap z₀ 1 θ)
      have hφ_cont : Continuous φ := by
        have hcw : (x : ℂ) ∉ Metric.sphere z₀ |(1 : ℝ)| := by
          have hlt : dist (x : ℂ) z₀ < 1 := Metric.mem_ball.1 hx
          rw [Metric.mem_sphere, abs_of_pos one_pos]
          exact hlt.ne
        have hpk : ContinuousOn (poissonKernel z₀ (x : ℂ)) (Metric.sphere z₀ |(1 : ℝ)|) := by
          rw [poissonKernel_eq_re_herglotzRieszKernel]
          exact Complex.continuous_re.comp_continuousOn
            (continuousOn_herglotzRieszKernel_sphere hcw)
        exact (hpk.comp_continuous (continuous_circleMap z₀ 1)
          fun θ ↦ by simp).mul (hcont.comp (continuous_circleMap z₀ 1))
      have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
        simp only [φ, periodic_circleMap z₀ 1 θ]
      have hφ_odd : ∀ θ : ℝ, φ (-θ) = -φ θ := fun θ ↦ by
        have hcm : circleMap z₀ 1 (-θ) = starRingEnd ℂ (circleMap z₀ 1 θ) := by
          rw [circleMap, circleMap, map_add, hz₀_real, map_mul, Complex.conj_ofReal,
            ← Complex.exp_conj]
          simp [mul_neg]
        have hK : poissonKernel z₀ (x : ℂ) (starRingEnd ℂ (circleMap z₀ 1 θ)) =
            poissonKernel z₀ (x : ℂ) (circleMap z₀ 1 θ) := by
          simp only [poissonKernel_def]
          have h1 : ‖starRingEnd ℂ (circleMap z₀ 1 θ) - z₀‖ = ‖circleMap z₀ 1 θ - z₀‖ := by
            rw [← Complex.norm_conj, map_sub, Complex.conj_conj, hz₀_real]
          have h2 : ‖(starRingEnd ℂ (circleMap z₀ 1 θ) - z₀) - ((x : ℂ) - z₀)‖ =
              ‖(circleMap z₀ 1 θ - z₀) - ((x : ℂ) - z₀)‖ := by
            rw [← Complex.norm_conj]
            simp only [map_sub, Complex.conj_conj, hz₀_real, Complex.conj_ofReal]
          rw [h1, h2]
        dsimp [φ]
        rw [hcm, hK, uhpReflect_conj hh_real, mul_neg]
      have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, φ θ = 0 := by
        rw [intervalIntegral_two_pi_eq_pi hφ_cont hφ_per]
        simp [hφ_odd]
      simpa [P, TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, φ] using hint
    have h_eq_upper : ∀ z ∈ Metric.ball z₀ 1 ∩ {w : ℂ | 0 < w.im}, uhpReflect h z = P z := by
      let U := Metric.ball z₀ 1 ∩ {w : ℂ | 0 < w.im}
      have hU_open : IsOpen U :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
      have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_left
      have hU_cl : closure U ⊆ Metric.closedBall z₀ 1 ∩ {w : ℂ | 0 ≤ w.im} := by
        refine closure_minimal
          (fun z ⟨hz1, (hz2 : 0 < z.im)⟩ ↦ ⟨Metric.ball_subset_closedBall hz1, hz2.le⟩) ?_
        exact Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)
      have hU_fr : ∀ z ∈ frontier U, uhpReflect h z = P_cl z := fun z ⟨hz_cl, hz_int⟩ ↦ by
        have hz := hU_cl hz_cl
        have hz_nU : z ∉ U := fun hzU ↦ hz_int (hU_open.interior_eq.symm ▸ hzU)
        by_cases hzb : z ∈ Metric.ball z₀ 1
        · have h0 : z.im = 0 := le_antisymm (not_lt.1 fun him ↦ hz_nU ⟨hzb, him⟩) hz.2
          have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
          rw [hzeq] at hzb ⊢
          rw [uhpReflect_of_nonneg (by simp), hh_real z.re]
          dsimp only [P_cl]; rw [ite_eq_left hzb, hP_real_zero z.re hzb]
        · dsimp only [P_cl]; rw [ite_eq_right hzb]
      have hU_harm : HarmonicOnNhd (uhpReflect h) U := fun z hz ↦ by
        have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
        refine (harmonicAt_congr_nhds ?_).2 (hh_harm z hz.2)
        filter_upwards [hopen.mem_nhds hz.2] with w hw
        exact uhpReflect_of_nonneg (le_of_lt hw)
      have hPcl_harm : HarmonicOnNhd P_cl U := fun z hz ↦ by
        refine (harmonicAt_congr_nhds ?_).2 (hP_harm z hz.1)
        filter_upwards [Metric.isOpen_ball.mem_nhds hz.1] with w hw
        dsimp only [P_cl]; rw [ite_eq_left hw]
      intro z hz
      have h1 := hU_harm.subharmonicOn.le_of_le_frontier hU_open hU_bdd
        (hcont.continuousOn.mono (hU_cl.trans Set.inter_subset_left)) hPcl_harm
        (hP_cl_cont.mono (hU_cl.trans Set.inter_subset_left))
        (fun w hw ↦ (hU_fr w hw).le) z (subset_closure hz)
      have h2 := hPcl_harm.subharmonicOn.le_of_le_frontier hU_open hU_bdd
        (hP_cl_cont.mono (hU_cl.trans Set.inter_subset_left)) hU_harm
        (hcont.continuousOn.mono (hU_cl.trans Set.inter_subset_left))
        (fun w hw ↦ (hU_fr w hw).symm.le) z (subset_closure hz)
      have hPcl_eq : P_cl z = P z := by dsimp only [P_cl]; rw [ite_eq_left hz.1]
      linarith
    have h_eq_lower : ∀ z ∈ Metric.ball z₀ 1 ∩ {w : ℂ | w.im < 0}, uhpReflect h z = P z := by
      let U := Metric.ball z₀ 1 ∩ {w : ℂ | w.im < 0}
      have hU_open : IsOpen U :=
        Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
      have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_left
      have hU_cl : closure U ⊆ Metric.closedBall z₀ 1 ∩ {w : ℂ | w.im ≤ 0} := by
        refine closure_minimal
          (fun z ⟨hz1, (hz2 : z.im < 0)⟩ ↦ ⟨Metric.ball_subset_closedBall hz1, hz2.le⟩) ?_
        exact Metric.isClosed_closedBall.inter (isClosed_le Complex.continuous_im continuous_const)
      have hU_fr : ∀ z ∈ frontier U, uhpReflect h z = P_cl z := fun z ⟨hz_cl, hz_int⟩ ↦ by
        have hz := hU_cl hz_cl
        have hz_nU : z ∉ U := fun hzU ↦ hz_int (hU_open.interior_eq.symm ▸ hzU)
        by_cases hzb : z ∈ Metric.ball z₀ 1
        · have h0 : z.im = 0 := le_antisymm hz.2 (not_lt.1 fun him ↦ hz_nU ⟨hzb, him⟩)
          have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
          rw [hzeq] at hzb ⊢
          rw [uhpReflect_of_nonneg (by simp), hh_real z.re]
          dsimp only [P_cl]; rw [ite_eq_left hzb, hP_real_zero z.re hzb]
        · dsimp only [P_cl]; rw [ite_eq_right hzb]
      have hU_harm : HarmonicOnNhd (uhpReflect h) U := fun z hz ↦ by
        have hopen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
        have hcomp := (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff Complex.conjLIE).2
          (hh_harm (Complex.conjLIE z) (by simpa [Complex.conjLIE_apply] using hz.2))
        refine (harmonicAt_congr_nhds ?_).2 hcomp.neg
        filter_upwards [hopen.mem_nhds hz.2] with w (hw : w.im < 0)
        rw [uhpReflect, ite_eq_right (not_le.2 hw)]
        rfl
      have hPcl_harm : HarmonicOnNhd P_cl U := fun z hz ↦ by
        refine (harmonicAt_congr_nhds ?_).2 (hP_harm z hz.1)
        filter_upwards [Metric.isOpen_ball.mem_nhds hz.1] with w hw
        dsimp only [P_cl]; rw [ite_eq_left hw]
      intro z hz
      have h1 := hU_harm.subharmonicOn.le_of_le_frontier hU_open hU_bdd
        (hcont.continuousOn.mono (hU_cl.trans Set.inter_subset_left)) hPcl_harm
        (hP_cl_cont.mono (hU_cl.trans Set.inter_subset_left))
        (fun w hw ↦ (hU_fr w hw).le) z (subset_closure hz)
      have h2 := hPcl_harm.subharmonicOn.le_of_le_frontier hU_open hU_bdd
        (hP_cl_cont.mono (hU_cl.trans Set.inter_subset_left)) hU_harm
        (hcont.continuousOn.mono (hU_cl.trans Set.inter_subset_left))
        (fun w hw ↦ (hU_fr w hw).symm.le) z (subset_closure hz)
      have hPcl_eq : P_cl z = P z := by dsimp only [P_cl]; rw [ite_eq_left hz.1]
      linarith
    refine (harmonicAt_congr_nhds ?_).2 (hP_harm z₀ (Metric.mem_ball_self one_pos))
    filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z hz
    rcases lt_trichotomy z.im 0 with him | him | him
    · exact h_eq_lower z ⟨hz, him⟩
    · have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hzeq] at hz ⊢
      rw [uhpReflect_of_nonneg (by simp), hh_real z.re, hP_real_zero z.re hz]
    · exact h_eq_upper z ⟨hz, him⟩
  · have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    refine (harmonicAt_congr_nhds ?_).2 (hh_harm z₀ hz₀)
    filter_upwards [hopen.mem_nhds hz₀] with z (hz : 0 < z.im)
    exact uhpReflect_of_nonneg hz.le

private lemma analyticOnNhd_const_of_re_eq_zero {D : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hD : AnalyticOnNhd ℂ D (Metric.ball (0 : ℂ) R))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) R, (D z).re = 0)
    (h0 : D 0 = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, D z = 0 := by
  let E : ℂ → ℂ := fun z ↦ Complex.exp (D z)
  have hE_diff : DifferentiableOn ℂ E (Metric.ball (0 : ℂ) R) :=
    fun z hz ↦ (hD z hz).differentiableAt.cexp.differentiableWithinAt
  have hE_norm : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖E z‖ = 1 := fun z hz ↦ by
    simp [E, Complex.norm_exp, hre z hz]
  have hE_max : IsMaxOn (norm ∘ E) (Metric.ball (0 : ℂ) R) 0 := fun z hz ↦ by
    change ‖E z‖ ≤ ‖E 0‖
    rw [hE_norm z hz, hE_norm 0 (Metric.mem_ball_self hR)]
  have hE_eq : Set.EqOn E (Function.const ℂ (E 0)) (Metric.ball (0 : ℂ) R) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) R).isPreconnected
      Metric.isOpen_ball hE_diff (Metric.mem_ball_self hR) hE_max
  have hD_deriv : ∀ z ∈ Metric.ball (0 : ℂ) R,
      fderivWithin ℂ D (Metric.ball (0 : ℂ) R) z = 0 := fun z hz ↦ by
    have hev : E =ᶠ[𝓝 z] Function.const ℂ (E 0) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) hE_eq
    have hEd : deriv E z = 0 := by
      rw [hev.deriv_eq]
      exact deriv_const z (E 0)
    have hchain : HasDerivAt E (Complex.exp (D z) * deriv D z) z :=
      (hD z hz).differentiableAt.hasDerivAt.cexp
    have hmul : Complex.exp (D z) * deriv D z = 0 := hchain.deriv.symm.trans hEd
    have hDz : deriv D z = 0 := (mul_eq_zero.1 hmul).resolve_left (Complex.exp_ne_zero _)
    have hfd : fderivWithin ℂ D (Metric.ball (0 : ℂ) R) z = fderiv ℂ D z :=
      fderivWithin_of_isOpen Metric.isOpen_ball hz
    rw [hfd]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 : fderiv ℂ D z 1 = deriv D z := rfl
    calc fderiv ℂ D z v = fderiv ℂ D z (v • (1 : ℂ)) := by simp
      _ = v • fderiv ℂ D z 1 := (fderiv ℂ D z).map_smul v 1
      _ = 0 := by rw [h1, hDz, smul_zero]
  intro z hz
  have hcz := (convex_ball (0 : ℂ) R).is_const_of_fderivWithin_eq_zero hD.differentiableOn
    hD_deriv hz (Metric.mem_ball_self hR)
  exact hcz.trans h0

private lemma herglotzRieszKernel_sub_conj (w ζ : ℂ) (hw₁ : ζ - w ≠ 0)
    (hw₂ : starRingEnd ℂ ζ - w ≠ 0) :
    herglotzRieszKernel 0 w ζ - herglotzRieszKernel 0 w (starRingEnd ℂ ζ) =
      ((-4 : ℂ) * Complex.I * w * (ζ.im : ℂ)) / ((ζ - w) * (starRingEnd ℂ ζ - w)) := by
  simp only [herglotzRieszKernel_def, sub_zero]
  rw [div_sub_div _ _ hw₁ hw₂]
  have hsc : starRingEnd ℂ ζ - ζ = (-2 : ℂ) * (ζ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [sub_eq_add_neg]; ring
  have hnum : (ζ + w) * (starRingEnd ℂ ζ - w) - (ζ - w) * (starRingEnd ℂ ζ + w) =
      (-4 : ℂ) * Complex.I * w * (ζ.im : ℂ) := by
    calc (ζ + w) * (starRingEnd ℂ ζ - w) - (ζ - w) * (starRingEnd ℂ ζ + w)
        = 2 * w * (starRingEnd ℂ ζ - ζ) := by ring
      _ = 2 * w * ((-2 : ℂ) * (ζ.im : ℂ) * Complex.I) := by rw [hsc]
      _ = (-4 : ℂ) * Complex.I * w * (ζ.im : ℂ) := by ring
  rw [hnum]

/-- Rigidity for harmonic functions on $\mathbb{H}$ continuous on $\overline{\mathbb{H}}$ and
vanishing on $\mathbb{R}$: a uniform upper bound on the positive semicircular arc average
$\mathcal{B}_{h^+}(r)$ forces $h(z) = c\,\mathrm{Im}\,z$ for some $c \in \mathbb{R}$. -/
theorem harmonic_eq_linear_im_of_eq_zero_ofReal_of_arcAvg_isBigO {h : ℂ → ℝ}
    (hh_harm : HarmonicOnNhd h {z : ℂ | 0 < z.im})
    (hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.im})
    (hh_real : ∀ t : ℝ, h (t : ℂ) = 0)
    (hh_bdd : ∃ C : ℝ, ∀ᶠ r in atTop,
      ValueDistribution.uhpArcAvg (fun z ↦ max (h z) 0) r ≤ C) :
    ∃ c : ℝ, ∀ z : ℂ, 0 ≤ z.im → h z = c * z.im := by
  obtain ⟨C, hC_ev⟩ := hh_bdd
  rw [Filter.eventually_atTop] at hC_ev
  obtain ⟨R₁, hR₁⟩ := hC_ev
  set R₀ : ℝ := max 1 R₁
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR₀_arc : ∀ r : ℝ, R₀ ≤ r →
      ValueDistribution.uhpArcAvg (fun z ↦ max (h z) 0) r ≤ C := fun r hr ↦
    hR₁ r ((le_max_right 1 R₁).trans hr)
  let hex : ℂ → ℝ := uhpReflect h
  have hex_cont : Continuous hex := continuous_uhpReflect hh_cont hh_real
  have hex_harm : HarmonicOnNhd hex Set.univ := harmonicOnNhd_uhpReflect hh_harm hh_cont hh_real
  have hex_real : ∀ t : ℝ, hex (t : ℂ) = 0 := fun t ↦ by
    dsimp only [hex]; rw [uhpReflect_of_nonneg (by simp), hh_real]
  set K₀ : ℝ := |ValueDistribution.uhpArcAvg hex R₀| +
      (R₀ ^ 3 * |deriv (ValueDistribution.uhpArcAvg hex) R₀|) / 2 * (1 / R₀ ^ 2)
  have hK₀ : 0 ≤ K₀ := by positivity
  have hex_arc_bound : ∀ r : ℝ, R₀ ≤ r → |ValueDistribution.uhpArcAvg hex r| ≤ K₀ :=
    fun r hr ↦ by
      have hcar := ValueDistribution.uhpCarlemanComb_sub_eq_zero_of_harmonicOnNhd isOpen_univ
        hex_harm hR₀_pos hr (fun _ _ _ _ ↦ Set.mem_univ _)
      have hex_neg : ∀ t : ℝ, hex (-↑t) = 0 := fun t ↦ by
        simpa only [Complex.ofReal_neg] using hex_real (-t)
      have hreal0 : ValueDistribution.uhpRealAvg hex R₀ r = 0 := by
        simp [ValueDistribution.uhpRealAvg_def, hex_real, hex_neg]
      rw [ValueDistribution.uhpCarlemanComb_def, hreal0, zero_add] at hcar
      have heq : ValueDistribution.uhpArcAvg hex r = ValueDistribution.uhpArcAvg hex R₀ +
          ((R₀ ^ 3 * deriv (ValueDistribution.uhpArcAvg hex) R₀) / 2) *
            (1 / R₀ ^ 2 - 1 / r ^ 2) := by linarith
      have hr_pos : 0 < r := hR₀_pos.trans_le hr
      have hdiff_le : |1 / R₀ ^ 2 - 1 / r ^ 2| ≤ 1 / R₀ ^ 2 := by
        rw [abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le (sq_pos_of_pos hR₀_pos)
          (pow_le_pow_left₀ hR₀_pos.le hr 2)))]
        linarith [show 0 ≤ 1 / r ^ 2 by positivity]
      rw [heq]
      calc |ValueDistribution.uhpArcAvg hex R₀ +
              ((R₀ ^ 3 * deriv (ValueDistribution.uhpArcAvg hex) R₀) / 2) *
                (1 / R₀ ^ 2 - 1 / r ^ 2)|
          ≤ |ValueDistribution.uhpArcAvg hex R₀| +
              |((R₀ ^ 3 * deriv (ValueDistribution.uhpArcAvg hex) R₀) / 2) *
                (1 / R₀ ^ 2 - 1 / r ^ 2)| := abs_add_le _ _
        _ = |ValueDistribution.uhpArcAvg hex R₀| +
              (R₀ ^ 3 * |deriv (ValueDistribution.uhpArcAvg hex) R₀|) / 2 *
                |1 / R₀ ^ 2 - 1 / r ^ 2| := by
              rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul,
                abs_of_pos (pow_pos hR₀_pos 3)]
        _ ≤ K₀ := by dsimp [K₀]; gcongr
  set K : ℝ := max 0 (2 * C + K₀)
  have hK : 0 ≤ K := le_max_left _ _
  have habs_arc_bound : ∀ r : ℝ, R₀ ≤ r →
      ValueDistribution.uhpArcAvg (fun z ↦ |hex z|) r ≤ K := fun r hr ↦ by
    have hr_pos : 0 < r := hR₀_pos.trans_le hr
    have heq_on : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        |hex ((r : ℂ) * Complex.exp (θ * Complex.I))| * Real.sin θ =
          (2 * max (h ((r : ℂ) * Complex.exp (θ * Complex.I))) 0 -
            hex ((r : ℂ) * Complex.exp (θ * Complex.I))) * Real.sin θ := fun θ hθ ↦ by
      have him : 0 ≤ ((r : ℂ) * Complex.exp (θ * Complex.I)).im := by
        rw [← ValueDistribution.uhpPolarPt_def]
        exact ValueDistribution.uhpPolarPt_im_nonneg hr_pos.le hθ
      dsimp only [hex]
      rw [uhpReflect_of_nonneg him]
      have hid : ∀ x : ℝ, |x| = 2 * max x 0 - x := fun x ↦ by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx, max_eq_left hx]; ring
        · rw [abs_of_nonpos hx, max_eq_right hx]; ring
      rw [hid]
    have hsplit : ValueDistribution.uhpArcAvg (fun z ↦ |hex z|) r =
        2 * ValueDistribution.uhpArcAvg (fun z ↦ max (h z) 0) r -
          ValueDistribution.uhpArcAvg hex r := by
      have hc1 : ContinuousOn (fun θ : ℝ ↦ max (h ((r : ℂ) * Complex.exp (θ * Complex.I))) 0)
          (Set.uIcc 0 Real.pi) := by
        rw [Set.uIcc_of_le Real.pi_pos.le]
        exact (continuous_id.max continuous_const).continuousOn.comp
          (hh_cont.comp (continuous_const.mul
            (Complex.continuous_ofReal.mul continuous_const).cexp).continuousOn
            fun θ hθ ↦ by
              rw [← ValueDistribution.uhpPolarPt_def]
              exact ValueDistribution.uhpPolarPt_im_nonneg hr_pos.le hθ)
          fun _ _ ↦ Set.mem_univ _
      have hc2 : ContinuousOn (fun θ : ℝ ↦ hex ((r : ℂ) * Complex.exp (θ * Complex.I)))
          (Set.uIcc 0 Real.pi) :=
        (hex_cont.comp (continuous_const.mul
          (Complex.continuous_ofReal.mul continuous_const).cexp)).continuousOn
      have hi1 : IntervalIntegrable
          (fun θ : ℝ ↦ 2 * max (h ((r : ℂ) * Complex.exp (θ * Complex.I))) 0 * Real.sin θ)
          volume 0 Real.pi :=
        ((continuousOn_const.mul hc1).mul Real.continuous_sin.continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable
          (fun θ : ℝ ↦ hex ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ)
          volume 0 Real.pi :=
        (hc2.mul Real.continuous_sin.continuousOn).intervalIntegrable
      simp only [ValueDistribution.uhpArcAvg_def]
      rw [intervalIntegral.integral_congr
        (fun θ hθ ↦ heq_on θ (Set.uIcc_of_le Real.pi_pos.le ▸ hθ))]
      have hlin : (fun θ : ℝ ↦ (2 * max (h ((r : ℂ) * Complex.exp (θ * Complex.I))) 0 -
            hex ((r : ℂ) * Complex.exp (θ * Complex.I))) * Real.sin θ) =
          fun θ : ℝ ↦ 2 * max (h ((r : ℂ) * Complex.exp (θ * Complex.I))) 0 * Real.sin θ -
            hex ((r : ℂ) * Complex.exp (θ * Complex.I)) * Real.sin θ := by
        ext θ; ring
      rw [hlin, intervalIntegral.integral_sub hi1 hi2]
      have hmul2 : ∫ θ in (0 : ℝ)..Real.pi,
            2 * max (h ((r : ℂ) * Complex.exp (θ * Complex.I))) 0 * Real.sin θ =
          2 * ∫ θ in (0 : ℝ)..Real.pi,
            max (h ((r : ℂ) * Complex.exp (θ * Complex.I))) 0 * Real.sin θ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by ring
      rw [hmul2]; ring
    rw [hsplit]
    have h1 := hR₀_arc r hr
    have h2 := (abs_le.1 (hex_arc_bound r hr)).1
    exact le_trans (by linarith) (le_max_right 0 (2 * C + K₀))
  obtain ⟨G₀, hG₀_an, hG₀_re⟩ := hex_harm.exists_analyticOnNhd_univ_re_eq
  let G : ℂ → ℂ := fun z ↦ G₀ z - G₀ 0
  have hG_an : AnalyticOnNhd ℂ G Set.univ := fun z _ ↦
    (hG₀_an z (Set.mem_univ z)).sub analyticAt_const
  have hG_re : ∀ z : ℂ, (G z).re = hex z := fun z ↦ by
    have hre0 : (G₀ 0).re = 0 := by rw [congrFun hG₀_re 0, ← Complex.ofReal_zero, hex_real 0]
    simp [G, Complex.sub_re, hre0, ← hG₀_re]
  have hG_zero : G 0 = 0 := sub_self (G₀ 0)
  have hG_bound : ∀ w : ℂ, ‖G w‖ ≤ 4 * K * ‖w‖ := fun w ↦ by
    set R : ℝ := max (2 * ‖w‖ + 1) R₀
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hR_ge : R₀ ≤ R := le_max_right _ _
    have hw_half : ‖w‖ < R / 2 := by
      have h1 : 2 * ‖w‖ + 1 ≤ R := le_max_left _ _
      linarith
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg w]
    have hex_ci : CircleIntegrable hex 0 R := hex_cont.continuousOn.circleIntegrable'
    have hex_ciC : CircleIntegrable (fun ζ : ℂ ↦ (hex ζ : ℂ)) 0 R :=
      (Complex.continuous_ofReal.comp hex_cont).continuousOn.circleIntegrable'
    let H : ℂ → ℂ := fun z ↦
      Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (hex ζ : ℂ)) 0 R
    have hH_an : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) R) :=
      (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hex_ciC).mono fun z hz ↦ by
        have hz_n : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
        simp [abs_of_pos hR_pos, hz_n.ne]
    have hH_re : ∀ z ∈ Metric.ball (0 : ℂ) R, (H z).re = (G z).re := fun z hz ↦ by
      have hz_ns : z ∉ Metric.sphere (0 : ℂ) |R| := by
        have hz_n : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
        simp [abs_of_pos hR_pos, hz_n.ne]
      rw [re_circleAverage_herglotzRieszKernel_smul hex_ci hz_ns, hG_re z]
      have hG_harm : HarmonicOnNhd (fun ζ ↦ (G ζ).re) (Metric.closedBall (0 : ℂ) R) :=
        fun ζ _ ↦ (hG_an ζ (Set.mem_univ ζ)).harmonicAt_re
      simpa only [hG_re] using hG_harm.circleAverage_re_herglotzRieszKernel_smul hz
    have hH_zero : H 0 = 0 := by
      let ψ : ℝ → ℂ := fun θ ↦ (hex (circleMap 0 R θ) : ℂ)
      have hψ_cont : Continuous ψ := Complex.continuous_ofReal.comp
        (hex_cont.comp (continuous_circleMap 0 R))
      have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun θ ↦ by
        dsimp only [ψ]; rw [periodic_circleMap]
      have hψ_odd : ∀ θ : ℝ, ψ (-θ) = -ψ θ := fun θ ↦ by
        have hcm : circleMap (0 : ℂ) R (-θ) = starRingEnd ℂ (circleMap (0 : ℂ) R θ) := by
          rw [circleMap, circleMap, zero_add, zero_add, map_mul, Complex.conj_ofReal,
            ← Complex.exp_conj]
          simp [mul_neg]
        dsimp only [ψ, hex]
        rw [hcm, uhpReflect_conj hh_real]
        push_cast; rfl
      have h_kern : ∀ θ : ℝ,
          herglotzRieszKernel 0 0 (circleMap 0 R θ) • (hex (circleMap 0 R θ) : ℂ) = ψ θ :=
        fun θ ↦ by
          have hne : circleMap (0 : ℂ) R θ ≠ 0 :=
            circleMap_ne_center (c := (0 : ℂ)) hR_pos.ne'
          simp [herglotzRieszKernel_def, div_self hne, ψ]
      simp only [H, Real.circleAverage_def, h_kern]
      rw [intervalIntegral_two_pi_eq_pi hψ_cont hψ_per]
      simp [hψ_odd]
    have hD_an : AnalyticOnNhd ℂ (fun z ↦ G z - H z) (Metric.ball (0 : ℂ) R) := fun z hz ↦
      (hG_an z (Set.mem_univ z)).sub (hH_an z hz)
    have hGH : G w = H w := sub_eq_zero.1 <| analyticOnNhd_const_of_re_eq_zero hR_pos hD_an
      (fun z hz ↦ by simp [Complex.sub_re, hH_re z hz]) (by simp [hG_zero, hH_zero]) w hw_ball
    let φ : ℝ → ℂ := fun θ ↦
      herglotzRieszKernel 0 w (circleMap 0 R θ) • (hex (circleMap 0 R θ) : ℂ)
    have hφ_cont : Continuous φ := by
      have hw_ns : w ∉ Metric.sphere (0 : ℂ) |R| := by
        simp [abs_of_pos hR_pos, (by linarith : ‖w‖ ≠ R)]
      have hK_cont : Continuous (fun θ : ℝ ↦ herglotzRieszKernel 0 w (circleMap 0 R θ)) :=
        (continuousOn_herglotzRieszKernel_sphere hw_ns).comp_continuous
          (continuous_circleMap 0 R) fun θ ↦ circleMap_mem_sphere' 0 R θ
      exact hK_cont.smul (Complex.continuous_ofReal.comp (hex_cont.comp (continuous_circleMap 0 R)))
    have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
      dsimp only [φ]; rw [periodic_circleMap]
    have hfold : H w = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..Real.pi,
        (herglotzRieszKernel 0 w (circleMap 0 R θ) -
          herglotzRieszKernel 0 w (starRingEnd ℂ (circleMap 0 R θ))) *
          (hex (circleMap 0 R θ) : ℂ) := by
      simp only [H, Real.circleAverage_def]
      congr 1
      rw [intervalIntegral_two_pi_eq_pi hφ_cont hφ_per]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hcm : circleMap (0 : ℂ) R (-θ) = starRingEnd ℂ (circleMap (0 : ℂ) R θ) := by
        rw [circleMap, circleMap, zero_add, zero_add, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj]
        simp [mul_neg]
      dsimp only [φ, hex]
      rw [hcm, uhpReflect_conj hh_real, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    have hint_norm : ‖∫ θ in (0 : ℝ)..Real.pi,
        (herglotzRieszKernel 0 w (circleMap 0 R θ) -
          herglotzRieszKernel 0 w (starRingEnd ℂ (circleMap 0 R θ))) *
          (hex (circleMap 0 R θ) : ℂ)‖ ≤
        (16 * ‖w‖ / R) * ∫ θ in (0 : ℝ)..Real.pi,
          |hex ((R : ℂ) * Complex.exp (θ * Complex.I))| * Real.sin θ := by
      have h1 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
          ‖(herglotzRieszKernel 0 w (circleMap 0 R θ) -
            herglotzRieszKernel 0 w (starRingEnd ℂ (circleMap 0 R θ))) *
            (hex (circleMap 0 R θ) : ℂ)‖ ≤
          (16 * ‖w‖ / R) * (|hex ((R : ℂ) * Complex.exp (θ * Complex.I))| * Real.sin θ) := by
        intro θ hθ
        set ζ : ℂ := circleMap 0 R θ
        have hζ_norm : ‖ζ‖ = R := by
          dsimp [ζ]; rw [circleMap, zero_add, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hR_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hζc_norm : ‖starRingEnd ℂ ζ‖ = R := by rw [Complex.norm_conj, hζ_norm]
        have hden1 : R / 2 ≤ ‖ζ - w‖ := by
          have := norm_sub_norm_le ζ w; linarith [hζ_norm, hw_half]
        have hden2 : R / 2 ≤ ‖starRingEnd ℂ ζ - w‖ := by
          have := norm_sub_norm_le (starRingEnd ℂ ζ) w; linarith [hζc_norm, hw_half]
        have hne1 : ζ - w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
        have hne2 : starRingEnd ℂ ζ - w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
        have hζ_im : ζ.im = R * Real.sin θ := by
          dsimp [ζ, circleMap]
          rw [zero_add, Complex.exp_mul_I]
          simp [Complex.sin_ofReal_re]
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
        rw [norm_mul, herglotzRieszKernel_sub_conj w ζ hne1 hne2, norm_div, norm_mul,
          norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          hζ_im, abs_of_nonneg (mul_nonneg hR_pos.le hsin_nn)]
        have hfrac : 4 * ‖w‖ * (R * Real.sin θ) / (‖ζ - w‖ * ‖starRingEnd ℂ ζ - w‖) ≤
            4 * ‖w‖ * (R * Real.sin θ) / ((R / 2) * (R / 2)) := by
          gcongr
        have hrhs : 4 * ‖w‖ * (R * Real.sin θ) / ((R / 2) * (R / 2)) * |hex ζ| =
            (16 * ‖w‖ / R) * (|hex ((R : ℂ) * Complex.exp (θ * Complex.I))| * Real.sin θ) := by
          have hζ_eq : ζ = (R : ℂ) * Complex.exp (θ * Complex.I) := by simp [ζ, circleMap]
          rw [hζ_eq]; field_simp [hR_pos.ne']; ring
        calc 4 * ‖w‖ * (R * Real.sin θ) / (‖ζ - w‖ * ‖starRingEnd ℂ ζ - w‖) * |hex ζ|
            ≤ 4 * ‖w‖ * (R * Real.sin θ) / ((R / 2) * (R / 2)) * |hex ζ| := by gcongr
          _ = (16 * ‖w‖ / R) * (|hex ((R : ℂ) * Complex.exp (θ * Complex.I))| * Real.sin θ) :=
              hrhs
      have hcont_rhs : Continuous (fun θ : ℝ ↦
          |hex ((R : ℂ) * Complex.exp (θ * Complex.I))| * Real.sin θ) :=
        (hex_cont.comp (continuous_const.mul
          (Complex.continuous_ofReal.mul continuous_const).cexp)).abs.mul Real.continuous_sin
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
        (Filter.Eventually.of_forall fun θ hθ ↦ h1 θ (Set.Ioc_subset_Icc_self
          (Set.uIoc_of_le Real.pi_pos.le ▸ hθ)))
        ((hcont_rhs.const_mul (16 * ‖w‖ / R)).intervalIntegrable (μ := volume) 0 Real.pi)
      simpa only [intervalIntegral.integral_const_mul] using hnorm_le
    rw [hGH, hfold, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi,
            (herglotzRieszKernel 0 w (circleMap 0 R θ) -
              herglotzRieszKernel 0 w (starRingEnd ℂ (circleMap 0 R θ))) *
              (hex (circleMap 0 R θ) : ℂ)‖
        ≤ (2 * Real.pi)⁻¹ * ((16 * ‖w‖ / R) * ∫ θ in (0 : ℝ)..Real.pi,
            |hex ((R : ℂ) * Complex.exp (θ * Complex.I))| * Real.sin θ) := by gcongr
      _ = 4 * ‖w‖ * ValueDistribution.uhpArcAvg (fun z ↦ |hex z|) R := by
          rw [ValueDistribution.uhpArcAvg_def]
          have hscalar : (2 * Real.pi)⁻¹ * (16 * ‖w‖ / R) = 4 * ‖w‖ * (2 / (Real.pi * R)) := by
            field_simp [Real.pi_ne_zero, hR_pos.ne']; ring
          rw [← mul_assoc, hscalar, mul_assoc]
      _ ≤ 4 * ‖w‖ * K := by gcongr; exact habs_arc_bound R hR_ge
      _ = 4 * K * ‖w‖ := by ring
  let Q₁ : ℂ → ℂ := dslope G 0
  have hQ₁_diff : Differentiable ℂ Q₁ := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hG_an.differentiableOn
  have hQ₁_bound : ∀ w : ℂ, ‖Q₁ w‖ ≤ 4 * K := by
    have hne0 : ∀ w : ℂ, w ≠ 0 → ‖Q₁ w‖ ≤ 4 * K := fun w hw ↦ by
      dsimp only [Q₁]
      rw [dslope_of_ne G hw, slope_def_field, hG_zero, sub_zero, sub_zero, norm_div]
      exact div_le_of_le_mul₀ (norm_nonneg w) (by positivity) (hG_bound w)
    intro w
    by_cases hw : w = 0
    · subst hw
      have ht : Tendsto (fun t : ℝ ↦ ‖Q₁ (t : ℂ)‖) (𝓝[≠] (0 : ℝ)) (𝓝 ‖Q₁ 0‖) :=
        ((hQ₁_diff.continuous.norm).comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hne_ev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖Q₁ (t : ℂ)‖ ≤ 4 * K := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        exact hne0 (t : ℂ) (Complex.ofReal_ne_zero.2 ht0)
      exact le_of_tendsto ht hne_ev
    · exact hne0 w hw
  have hQ₁_bdd : Bornology.IsBounded (Set.range Q₁) :=
    Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.2
      ⟨4 * K, fun _ ⟨w, hw⟩ ↦ by
        rw [← hw, Metric.mem_closedBall, dist_zero_right]
        exact hQ₁_bound w⟩
  have hQ₁_const : ∀ w : ℂ, Q₁ w = Q₁ 0 := fun w ↦
    hQ₁_diff.apply_eq_apply_of_bounded hQ₁_bdd w 0
  have hG_lin : ∀ w : ℂ, G w = w * Q₁ 0 := fun w ↦ by
    have hs := sub_smul_dslope G 0 w
    rw [sub_zero, smul_eq_mul, hG_zero, sub_zero] at hs
    rw [← hs, show dslope G 0 w = Q₁ 0 from hQ₁_const w]
  have hQ₁_re : (Q₁ 0).re = 0 := by
    have h1 := hG_re 1
    rw [hG_lin 1, one_mul, ← Complex.ofReal_one, hex_real 1] at h1
    exact h1
  refine ⟨-(Q₁ 0).im, fun z hz ↦ ?_⟩
  rw [← uhpReflect_of_nonneg (h := h) hz, show uhpReflect h z = hex z from rfl, ← hG_re z, hG_lin z]
  simp only [Complex.mul_re, hQ₁_re, mul_zero, zero_sub]
  ring

/-- Rigidity under a two-sided semicircular arc bound $\mathcal{B}_{|h|}(r) = O(1)$. -/
theorem harmonic_eq_linear_im_of_eq_zero_ofReal_of_arcAvg_abs_isBigO {h : ℂ → ℝ}
    (hh_harm : HarmonicOnNhd h {z : ℂ | 0 < z.im})
    (hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.im})
    (hh_real : ∀ t : ℝ, h (t : ℂ) = 0)
    (hh_bdd : ∃ C : ℝ, ∀ᶠ r in atTop,
      ValueDistribution.uhpArcAvg (fun z ↦ |h z|) r ≤ C) :
    ∃ c : ℝ, ∀ z : ℂ, 0 ≤ z.im → h z = c * z.im := by
  obtain ⟨C, hC_ev⟩ := hh_bdd
  refine harmonic_eq_linear_im_of_eq_zero_ofReal_of_arcAvg_isBigO hh_harm hh_cont hh_real
    ⟨C, (hC_ev.and (Filter.eventually_gt_atTop (0 : ℝ))).mono fun r ⟨hr, hr_pos⟩ ↦ ?_⟩
  have hle : ValueDistribution.uhpArcAvg (fun z ↦ max (h z) 0) r ≤
      ValueDistribution.uhpArcAvg (fun z ↦ |h z|) r := by
    simp only [ValueDistribution.uhpArcAvg_def]
    have hc0 : ContinuousOn (fun θ : ℝ ↦ h ((r : ℂ) * Complex.exp (θ * Complex.I)))
        (Set.uIcc 0 Real.pi) := by
      rw [Set.uIcc_of_le Real.pi_pos.le]
      exact hh_cont.comp (continuous_const.mul
        (Complex.continuous_ofReal.mul continuous_const).cexp).continuousOn
        fun θ hθ ↦ by
          rw [← ValueDistribution.uhpPolarPt_def]
          exact ValueDistribution.uhpPolarPt_im_nonneg hr_pos.le hθ
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.pi_pos.le ?_ ?_
      fun θ hθ ↦ ?_) (by positivity)
    · exact (((continuous_id.max continuous_const).continuousOn.comp hc0
        fun _ _ ↦ Set.mem_univ _).mul Real.continuous_sin.continuousOn).intervalIntegrable
    · exact (hc0.abs.mul Real.continuous_sin.continuousOn).intervalIntegrable
    · exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
        (Real.sin_nonneg_of_mem_Icc hθ)
  exact hle.trans hr

end

end Complex
