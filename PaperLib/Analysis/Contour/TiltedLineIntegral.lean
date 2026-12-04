module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Tilted-Line Contour Integrals and Complex Gaussian Evaluations

Basic complex-analytic infrastructure for oriented integrals along tilted lines
$t \mapsto t\,\mathrm{e}^{\mathrm{i}\theta} + \mathrm{i} y$ ($t \in \mathbb{R}$) in $\mathbb{C}$:
- unit tilted directions `Contour.tiltedDir`, closed tilted strips `Contour.tiltedStrip`, and
  oriented tilted-line integrals `Contour.tiltedLineIntegral`, together with linearity, reflection,
  imaginary translation, and rotation identities;
- exact complex Gaussian integrals on tilted lines (`Contour.tiltedLineIntegral_cexp_quadratic`),
  including the $\theta = \pi / 4$ Fresnel-type specialization for
  $\exp(-z^2 / (c \mathrm{i}) \pm 2 z w)$ ($c > 0$).

## Main declarations

- `Contour.tiltedDir`, `Contour.tiltedStrip`, `Contour.tiltedLineIntegral`.
- `Contour.tiltedLineIntegral_add`, `Contour.tiltedLineIntegral_sub`,
  `Contour.tiltedLineIntegral_const_mul`, `Contour.tiltedLineIntegral_neg`,
  `Contour.tiltedLineIntegral_finset_sum`, `Contour.tiltedLineIntegral_neg_shift`,
  `Contour.tiltedLineIntegral_neg_comp`, `Contour.tiltedLineIntegral_shift_add`,
  `Contour.tiltedLineIntegral_eq_integral_rotated`.
- `Contour.tiltedLineIntegral_cexp_quadratic`,
  `Contour.tiltedLineIntegral_cexp_neg_div_I_sub`,
  `Contour.tiltedLineIntegral_cexp_neg_div_I_add`,
  `Contour.tiltedLineIntegral_cexp_neg_div_I`,
  `Contour.tiltedLineIntegral_cexp_neg_div_I_one`.
-/

public section

namespace Contour

open Complex Filter MeasureTheory
open scoped BigOperators Real

/-! ### 1. Tilted Direction, Tilted Strip, and Tilted Line Integral API -/

section TiltedLineAPI

/-- The unit complex direction $\mathrm{e}^{\mathrm{i}\theta}$ of a line tilted by angle
$\theta \in \mathbb{R}$. -/
noncomputable def tiltedDir (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- Definitional formula for `Contour.tiltedDir`. -/
theorem tiltedDir_def (θ : ℝ) : tiltedDir θ = Complex.exp ((θ : ℂ) * Complex.I) := by rfl

/-- At inclination $0$, `tiltedDir 0 = 1`. -/
@[simp, grind =] theorem tiltedDir_zero : tiltedDir 0 = 1 := by simp [tiltedDir_def]

/-- `Contour.tiltedDir` is everywhere nonzero. -/
theorem tiltedDir_ne_zero (θ : ℝ) : tiltedDir θ ≠ 0 := by
  rw [tiltedDir_def]; exact Complex.exp_ne_zero _

/-- `Contour.tiltedDir` has unit norm. -/
@[simp, grind =] theorem norm_tiltedDir (θ : ℝ) : ‖tiltedDir θ‖ = 1 := by
  rw [tiltedDir_def]; exact Complex.norm_exp_ofReal_mul_I θ

/-- Real part of `Contour.tiltedDir`. -/
theorem tiltedDir_re (θ : ℝ) : (tiltedDir θ).re = Real.cos θ := by
  rw [tiltedDir_def, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `Contour.tiltedDir`. -/
theorem tiltedDir_im (θ : ℝ) : (tiltedDir θ).im = Real.sin θ := by
  rw [tiltedDir_def, Complex.exp_ofReal_mul_I_im]

/-- At $\theta = \pi / 4$, $(\mathrm{e}^{\mathrm{i}\pi / 4})^2 = \mathrm{i}$. -/
@[simp, grind =] theorem tiltedDir_pi_div_four_sq :
    tiltedDir (Real.pi / 4) ^ 2 = Complex.I := by
  rw [tiltedDir_def, ← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- Algebraic rotation identity expressing $t\,\mathrm{e}^{\mathrm{i}\theta} + \mathrm{i} y$ as
$\mathrm{e}^{\mathrm{i}\theta}\bigl((t + y\sin\theta) + \mathrm{i}(y\cos\theta)\bigr)$. -/
theorem tiltedDir_mul_rotated_coords (θ t y : ℝ) :
    tiltedDir θ * (((t + y * Real.sin θ : ℝ) : ℂ) + ((y * Real.cos θ : ℝ) : ℂ) * Complex.I) =
      (t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I := by
  apply Complex.ext
  · simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, tiltedDir_re,
      tiltedDir_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    ring
  · simp only [mul_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, I_re, I_im, tiltedDir_re,
      tiltedDir_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    linear_combination y * Real.sin_sq_add_cos_sq θ

/-- The closed tilted strip
$\{t\,\mathrm{e}^{\mathrm{i}\theta} + \mathrm{i} y \mid t \in \mathbb{R},\, y \in [y_1, y_2]\}$
between the lines of inclination $\theta$ passing through $\mathrm{i} y_1$ and $\mathrm{i} y_2$. -/
def tiltedStrip (θ y₁ y₂ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, ∃ y ∈ Set.Icc y₁ y₂, z = (t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I}

/-- Definitional formula for `Contour.tiltedStrip`. -/
theorem tiltedStrip_def (θ y₁ y₂ : ℝ) :
    tiltedStrip θ y₁ y₂ =
      {z : ℂ | ∃ t : ℝ, ∃ y ∈ Set.Icc y₁ y₂, z = (t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I} := by
  rfl

/-- Membership characterization for `Contour.tiltedStrip`. -/
@[simp, grind =] theorem mem_tiltedStrip {θ y₁ y₂ : ℝ} {z : ℂ} :
    z ∈ tiltedStrip θ y₁ y₂ ↔
      ∃ t : ℝ, ∃ y ∈ Set.Icc y₁ y₂, z = (t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I := by
  rfl

/-- Under rotation $z = \mathrm{e}^{\mathrm{i}\theta} w$ with $\cos\theta > 0$, the closed tilted
strip corresponds to
$\{w \in \mathbb{C} \mid y_1 \cos\theta \le \mathrm{Im}\,w \le y_2 \cos\theta\}$. -/
theorem tiltedDir_mul_mem_tiltedStrip_iff {θ y₁ y₂ : ℝ} (hcos : 0 < Real.cos θ) {w : ℂ} :
    tiltedDir θ * w ∈ tiltedStrip θ y₁ y₂ ↔
      w.im ∈ Set.Icc (y₁ * Real.cos θ) (y₂ * Real.cos θ) := by
  constructor
  · rintro ⟨t, y, hy, hEq⟩
    have hw : w = ((t + y * Real.sin θ : ℝ) : ℂ) + ((y * Real.cos θ : ℝ) : ℂ) * Complex.I :=
      mul_left_cancel₀ (tiltedDir_ne_zero θ) (by rw [hEq, tiltedDir_mul_rotated_coords])
    have him : w.im = y * Real.cos θ := by
      rw [hw]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
    rw [him]
    exact ⟨mul_le_mul_of_nonneg_right hy.1 hcos.le, mul_le_mul_of_nonneg_right hy.2 hcos.le⟩
  · intro hw
    refine ⟨w.re - (w.im / Real.cos θ) * Real.sin θ, w.im / Real.cos θ,
      ⟨(le_div_iff₀ hcos).mpr hw.1, (div_le_iff₀ hcos).mpr hw.2⟩, ?_⟩
    rw [← tiltedDir_mul_rotated_coords]; congr 1
    apply Complex.ext
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero]; ring
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      exact (div_mul_cancel₀ w.im hcos.ne').symm

/-- The oriented line integral
$\int_{-\infty}^{\infty} f(t\,\mathrm{e}^{\mathrm{i}\theta} + \mathrm{i} y)\,
\mathrm{e}^{\mathrm{i}\theta}\,\mathrm{d}t$ along the line of inclination $\theta$ passing through
$\mathrm{i} y$. -/
noncomputable def tiltedLineIntegral (θ y : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ t : ℝ, f ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I) * tiltedDir θ

/-- Definitional formula for `Contour.tiltedLineIntegral`. -/
theorem tiltedLineIntegral_def (θ y : ℝ) (f : ℂ → ℂ) :
    tiltedLineIntegral θ y f =
      ∫ t : ℝ, f ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I) * tiltedDir θ := by rfl

/-- Integral of the zero function along any tilted line vanishes. -/
@[simp, grind =] theorem tiltedLineIntegral_zero (θ y : ℝ) :
    tiltedLineIntegral θ y (fun _ ↦ 0) = 0 := by simp [tiltedLineIntegral_def]

/-- Congruence of `tiltedLineIntegral` for functions agreeing pointwise on the tilted line. -/
theorem tiltedLineIntegral_congr {θ y : ℝ} {f g : ℂ → ℂ}
    (h : ∀ t : ℝ, f ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I) =
      g ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I)) :
    tiltedLineIntegral θ y f = tiltedLineIntegral θ y g := by
  simp only [tiltedLineIntegral_def]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [h t])

/-- Additivity of `tiltedLineIntegral` for integrable integrands along the tilted line. -/
theorem tiltedLineIntegral_add {θ y : ℝ} {f g : ℂ → ℂ}
    (hf : Integrable (fun t : ℝ ↦ f ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I)))
    (hg : Integrable (fun t : ℝ ↦ g ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I))) :
    tiltedLineIntegral θ y (fun z ↦ f z + g z) =
      tiltedLineIntegral θ y f + tiltedLineIntegral θ y g := by
  simp only [tiltedLineIntegral_def, add_mul]
  exact MeasureTheory.integral_add (hf.mul_const _) (hg.mul_const _)

/-- Subtractivity of `tiltedLineIntegral` for integrable integrands along the tilted line. -/
theorem tiltedLineIntegral_sub {θ y : ℝ} {f g : ℂ → ℂ}
    (hf : Integrable (fun t : ℝ ↦ f ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I)))
    (hg : Integrable (fun t : ℝ ↦ g ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I))) :
    tiltedLineIntegral θ y (fun z ↦ f z - g z) =
      tiltedLineIntegral θ y f - tiltedLineIntegral θ y g := by
  simp only [tiltedLineIntegral_def, sub_mul]
  exact MeasureTheory.integral_sub (hf.mul_const _) (hg.mul_const _)

/-- Scalar linearity of `tiltedLineIntegral`. -/
theorem tiltedLineIntegral_const_mul (θ y : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    tiltedLineIntegral θ y (fun z ↦ c * f z) = c * tiltedLineIntegral θ y f := by
  simp only [tiltedLineIntegral_def, mul_assoc, MeasureTheory.integral_const_mul]

/-- Negation commutes with `tiltedLineIntegral`. -/
theorem tiltedLineIntegral_neg (θ y : ℝ) (f : ℂ → ℂ) :
    tiltedLineIntegral θ y (fun z ↦ -f z) = -tiltedLineIntegral θ y f := by
  simp only [tiltedLineIntegral_def, neg_mul, MeasureTheory.integral_neg]

/-- Finite-sum linearity of `tiltedLineIntegral`. -/
theorem tiltedLineIntegral_finset_sum {ι : Type*} (s : Finset ι) {θ y : ℝ} {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, Integrable (fun t : ℝ ↦ F i ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I))) :
    tiltedLineIntegral θ y (fun z ↦ ∑ i ∈ s, F i z) =
      ∑ i ∈ s, tiltedLineIntegral θ y (F i) := by
  simp only [tiltedLineIntegral_def, Finset.sum_mul]
  exact MeasureTheory.integral_finsetSum s fun i hi ↦ (hF i hi).mul_const _

/-- Negating the argument reflects the vertical intercept $y \mapsto -y$:
$\int_{C_\theta + \mathrm{i} y} f(-z)\,\mathrm{d}z =
\int_{C_\theta - \mathrm{i} y} f(z)\,\mathrm{d}z$. -/
theorem tiltedLineIntegral_neg_shift (θ y : ℝ) (f : ℂ → ℂ) :
    tiltedLineIntegral θ y (fun z ↦ f (-z)) = tiltedLineIntegral θ (-y) f := by
  simp only [tiltedLineIntegral_def]
  rw [← MeasureTheory.integral_neg_eq_self
    (fun t : ℝ ↦ f ((t : ℂ) * tiltedDir θ + ((-y : ℝ) : ℂ) * Complex.I) * tiltedDir θ) volume]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only; congr 2; push_cast; ring)

/-- Negation symmetry along the unshifted tilted line through the origin ($y = 0$). -/
theorem tiltedLineIntegral_neg_comp (θ : ℝ) (f : ℂ → ℂ) :
    tiltedLineIntegral θ 0 (fun z ↦ f (-z)) = tiltedLineIntegral θ 0 f := by
  simpa using tiltedLineIntegral_neg_shift θ 0 f

/-- Purely imaginary translation adds to the vertical intercept:
$\int_{C_\theta + \mathrm{i} y} f(z + \mathrm{i} w)\,\mathrm{d}z =
\int_{C_\theta + \mathrm{i}(y + w)} f(z)\,\mathrm{d}z$. -/
theorem tiltedLineIntegral_shift_add (θ y w : ℝ) (f : ℂ → ℂ) :
    tiltedLineIntegral θ y (fun z ↦ f (z + (w : ℂ) * Complex.I)) =
      tiltedLineIntegral θ (y + w) f := by
  simp only [tiltedLineIntegral_def]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only; congr 2; push_cast; ring)

/-- Rotation identity rewriting `tiltedLineIntegral θ y f` as a horizontal-line integral of the
rotated integrand $w \mapsto f(\mathrm{e}^{\mathrm{i}\theta} w)\,\mathrm{e}^{\mathrm{i}\theta}$ at
height $y \cos\theta$. -/
theorem tiltedLineIntegral_eq_integral_rotated (θ y : ℝ) (f : ℂ → ℂ) :
    tiltedLineIntegral θ y f =
      ∫ u : ℝ, f (tiltedDir θ * ((u : ℂ) + ((y * Real.cos θ : ℝ) : ℂ) * Complex.I)) *
        tiltedDir θ := by
  rw [tiltedLineIntegral_def, ← MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun u : ℝ ↦ f (tiltedDir θ * ((u : ℂ) + ((y * Real.cos θ : ℝ) : ℂ) * Complex.I)) *
      tiltedDir θ) (y * Real.sin θ)]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only; rw [← tiltedDir_mul_rotated_coords])

end TiltedLineAPI

/-! ### 2. Exact Complex Gaussian Integral on a Tilted Line -/

section TiltedGaussian

/-- Exact complex Gaussian integral on the unshifted tilted line $C_\theta$: whenever
$\mathrm{Re}(a\,\mathrm{e}^{2\mathrm{i}\theta}) > 0$,
$\int_{C_\theta} \exp(-a z^2 + b z)\,\mathrm{d}z =
\mathrm{e}^{\mathrm{i}\theta} (\pi / (a\,\mathrm{e}^{2\mathrm{i}\theta}))^{1/2}
\exp(b^2 / (4 a))$. -/
theorem tiltedLineIntegral_cexp_quadratic {θ : ℝ} {a : ℂ} (ha : 0 < (a * tiltedDir θ ^ 2).re)
    (b : ℂ) :
    tiltedLineIntegral θ 0 (fun z ↦ Complex.exp (-a * z ^ 2 + b * z)) =
      tiltedDir θ * ((Real.pi : ℂ) / (a * tiltedDir θ ^ 2)) ^ (1 / 2 : ℂ) *
        Complex.exp (b ^ 2 / (4 * a)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, zero_mul, zero_re] at ha; exact lt_irrefl 0 ha
  rw [tiltedLineIntegral_def, MeasureTheory.integral_mul_const]
  have hrew : (fun t : ℝ ↦
      Complex.exp (-a * ((t : ℂ) * tiltedDir θ + ((0 : ℝ) : ℂ) * Complex.I) ^ 2 +
        b * ((t : ℂ) * tiltedDir θ + ((0 : ℝ) : ℂ) * Complex.I))) =
      fun t : ℝ ↦ Complex.exp ((-(a * tiltedDir θ ^ 2)) * (t : ℂ) ^ 2 +
        (b * tiltedDir θ) * (t : ℂ) + 0) := by
    ext t; congr 1; simp only [ofReal_zero, zero_mul, add_zero]; ring
  rw [hrew, integral_cexp_quadratic (by simpa using ha), neg_neg]
  have hexp : 0 - (b * tiltedDir θ) ^ 2 / (4 * -(a * tiltedDir θ ^ 2)) = b ^ 2 / (4 * a) := by
    field_simp [ha_ne, tiltedDir_ne_zero θ]; ring
  rw [hexp]; ring

/-- Exact Fresnel-type Gaussian integral along $C_{\pi / 4}$ with linear term $-2 z w$: for $c > 0$
and $w \in \mathbb{C}$,
$\int_{C_{\pi/4}} \exp(-z^2 / (c \mathrm{i}) - 2 z w)\,\mathrm{d}z =
\sqrt{\pi c}\,\mathrm{e}^{\mathrm{i}\pi / 4} \exp(c \mathrm{i} w^2)$. -/
theorem tiltedLineIntegral_cexp_neg_div_I_sub {c : ℝ} (hc : 0 < c) (w : ℂ) :
    tiltedLineIntegral (Real.pi / 4) 0
        (fun z ↦ Complex.exp (-(z ^ 2) / ((c : ℂ) * Complex.I) - 2 * z * w)) =
      (Real.sqrt (Real.pi * c) : ℂ) * Complex.exp (Real.pi * Complex.I / 4) *
        Complex.exp ((c : ℂ) * Complex.I * w ^ 2) := by
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  let a : ℂ := ((c : ℂ) * Complex.I)⁻¹
  have ha_mul : a * tiltedDir (Real.pi / 4) ^ 2 = (c : ℂ)⁻¹ := by
    simp only [a, tiltedDir_pi_div_four_sq]; field_simp [hc_ne, Complex.I_ne_zero]
  have ha_re : 0 < (a * tiltedDir (Real.pi / 4) ^ 2).re := by
    rw [ha_mul, ← ofReal_inv, ofReal_re]; exact inv_pos.mpr hc
  have hfun : (fun z : ℂ ↦ Complex.exp (-(z ^ 2) / ((c : ℂ) * Complex.I) - 2 * z * w)) =
      fun z : ℂ ↦ Complex.exp (-a * z ^ 2 + (-2 * w) * z) := by
    ext z; congr 1; simp only [a]; ring
  rw [hfun, tiltedLineIntegral_cexp_quadratic ha_re (-2 * w), ha_mul]
  have hsqrt : ((Real.pi : ℂ) / (c : ℂ)⁻¹) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi * c) : ℂ) := by
    rw [div_inv_eq_mul, ← ofReal_mul, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (mul_pos Real.pi_pos hc).le]
    push_cast; rfl
  have hexp : (-2 * w) ^ 2 / (4 * a) = (c : ℂ) * Complex.I * w ^ 2 := by
    simp only [a]; field_simp [hc_ne, Complex.I_ne_zero]; ring
  have hdir : tiltedDir (Real.pi / 4) = Complex.exp (Real.pi * Complex.I / 4) := by
    rw [tiltedDir_def]; congr 1; push_cast; ring
  rw [hsqrt, hexp, hdir]; ring

/-- Exact Fresnel-type Gaussian integral along $C_{\pi / 4}$ with linear term $+2 z w$. -/
theorem tiltedLineIntegral_cexp_neg_div_I_add {c : ℝ} (hc : 0 < c) (w : ℂ) :
    tiltedLineIntegral (Real.pi / 4) 0
        (fun z ↦ Complex.exp (-(z ^ 2) / ((c : ℂ) * Complex.I) + 2 * z * w)) =
      (Real.sqrt (Real.pi * c) : ℂ) * Complex.exp (Real.pi * Complex.I / 4) *
        Complex.exp ((c : ℂ) * Complex.I * w ^ 2) := by
  simpa [sub_neg_eq_add, mul_neg, neg_sq] using tiltedLineIntegral_cexp_neg_div_I_sub hc (-w)

/-- Pure quadratic Fresnel-type Gaussian integral along $C_{\pi / 4}$: for $c > 0$,
$\int_{C_{\pi/4}} \exp(-z^2 / (c \mathrm{i}))\,\mathrm{d}z =
\sqrt{\pi c}\,\mathrm{e}^{\mathrm{i}\pi / 4}$. -/
theorem tiltedLineIntegral_cexp_neg_div_I {c : ℝ} (hc : 0 < c) :
    tiltedLineIntegral (Real.pi / 4) 0
        (fun z ↦ Complex.exp (-(z ^ 2) / ((c : ℂ) * Complex.I))) =
      (Real.sqrt (Real.pi * c) : ℂ) * Complex.exp (Real.pi * Complex.I / 4) := by
  simpa using tiltedLineIntegral_cexp_neg_div_I_sub hc 0

/-- Concrete tilted Gaussian evaluation at $c = 1, w = 0$:
$\int_{C_{\pi/4}} \exp(-z^2 / \mathrm{i})\,\mathrm{d}z =
\sqrt{\pi}\,\mathrm{e}^{\mathrm{i}\pi / 4}$. -/
theorem tiltedLineIntegral_cexp_neg_div_I_one :
    tiltedLineIntegral (Real.pi / 4) 0 (fun z ↦ Complex.exp (-(z ^ 2) / Complex.I)) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (Real.pi * Complex.I / 4) := by
  simpa using tiltedLineIntegral_cexp_neg_div_I zero_lt_one

end TiltedGaussian

end Contour
