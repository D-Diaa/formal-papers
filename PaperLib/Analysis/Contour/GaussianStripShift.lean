module

public import PaperLib.Analysis.Contour.TiltedLineIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Gaussian Tilted-Strip Contour Shifts and Simple-Pole Jump Evaluations

Complex-analytic contour-shift infrastructure for meromorphic functions along tilted strips
$S_\theta(y_1, y_2)$ (`Contour.tiltedStrip`):
- Cauchy shift invariance (`Contour.tiltedLineIntegral_eq_of_differentiableOn_strip`) across closed
  tilted strips for holomorphic integrands with integrable boundary lines and uniform horizontal
  tail decay;
- the universal simple-pole Gaussian kernel
  `Contour.gaussPoleKernel c p z = exp (-c (z - p)^2 / i) / (z - p)`, its exact $2\pi\mathrm{i}$
  jump across the origin and shifted poles $\mathrm{i} p$, and its $\mp \pi\mathrm{i}$
  half-residue evaluations;
- the general tilted-strip residue shift theorem
  (`Contour.tiltedLineIntegral_shift_eq_add_sum_residues`,
  `Contour.tiltedLineIntegral_shift_eq_sub_sum_residues`) for functions regularized by finitely
  many simple poles on the imaginary axis, together with a Riemann removable-singularity helper.

## Main declarations

- `Contour.tiltedLineIntegral_eq_of_differentiableOn_strip`
- `Contour.gaussPoleKernel`, `Contour.gaussPoleKernel_def`, `Contour.gaussPoleKernel_zero_neg`,
  `Contour.gaussPoleKernel_eq_sub`
- `Contour.integrable_tilted_gaussPoleKernel`, `Contour.tiltedLineIntegral_gaussPoleKernel_sub`,
  `Contour.tiltedLineIntegral_gaussPoleKernel_pos`,
  `Contour.tiltedLineIntegral_gaussPoleKernel_neg`,
  `Contour.tiltedLineIntegral_gaussPoleKernel_shift_sub`
- `Contour.differentiableAt_sub_gaussPoleKernel_of_simple_pole`,
  `Contour.exists_differentiableOn_sub_sum_gaussPoleKernel`,
  `Contour.tiltedLineIntegral_shift_eq_add_sum_residues`,
  `Contour.tiltedLineIntegral_shift_eq_sub_sum_residues`
- `Contour.tiltedLineIntegral_gaussPoleKernel_one_pos`,
  `Contour.tiltedLineIntegral_gaussPoleKernel_one_neg`,
  `Contour.tiltedLineIntegral_gaussPoleKernel_neg_one_ne_one`
-/

public section

namespace Contour

open Complex Filter MeasureTheory Metric Set
open TauCeti.Contour (classicalResidueTheorem_nullHomologous isNullHomologous_rectBoundary
  residue residue_eq_of_tendsto_sub_mul windingNumber_rectBoundary_eq_one)
open scoped BigOperators Interval Real Topology

/-! ### 1. Holomorphic Tilted-Strip Shift Invariance -/

section TiltedStripShift

/-- Holomorphic tilted-strip shift invariance: if $\cos\theta > 0$, $y_1 \le y_2$, and $f$ is
holomorphic on `tiltedStrip θ y₁ y₂` with integrable boundary lines at $y_1, y_2$ and uniform
horizontal tail decay along the strip, then the tilted line integrals at $y_1$ and $y_2$ agree. -/
theorem tiltedLineIntegral_eq_of_differentiableOn_strip {θ y₁ y₂ : ℝ} (hcos : 0 < Real.cos θ)
    (hy : y₁ ≤ y₂) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (tiltedStrip θ y₁ y₂))
    (hint₁ : Integrable (fun t : ℝ ↦ f ((t : ℂ) * tiltedDir θ + (y₁ : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦ f ((t : ℂ) * tiltedDir θ + (y₂ : ℂ) * Complex.I)))
    (hdecay : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ y ∈ Set.Icc y₁ y₂,
      ‖f ((R : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I)‖ ≤ ε ∧
        ‖f (((-R : ℝ) : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I)‖ ≤ ε) :
    tiltedLineIntegral θ y₁ f = tiltedLineIntegral θ y₂ f := by
  let cθ : ℝ := Real.cos θ
  let g : ℂ → ℂ := fun w ↦ f (tiltedDir θ * w) * tiltedDir θ
  have hint_rot : ∀ y : ℝ,
      Integrable (fun t : ℝ ↦ f ((t : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I)) →
      Integrable (fun u : ℝ ↦ g ((u : ℂ) + ((y * cθ : ℝ) : ℂ) * Complex.I)) := fun y hint ↦ by
    refine ((hint.mul_const (tiltedDir θ)).comp_sub_right (y * Real.sin θ)).congr
      (ae_of_all _ fun u ↦ ?_)
    dsimp only [Function.comp_apply, g, cθ]
    rw [← tiltedDir_mul_rotated_coords]; congr 2; push_cast; ring
  have hrect : ∀ R : ℝ,
      (∫ u in -R..R, g ((u : ℂ) + ((y₁ * cθ : ℝ) : ℂ) * Complex.I)) -
          (∫ u in -R..R, g ((u : ℂ) + ((y₂ * cθ : ℝ) : ℂ) * Complex.I)) =
        Complex.I * (∫ s in (y₁ * cθ)..(y₂ * cθ), g (-(R : ℂ) + (s : ℂ) * Complex.I)) -
          Complex.I * (∫ s in (y₁ * cθ)..(y₂ * cθ), g ((R : ℂ) + (s : ℂ) * Complex.I)) := fun R ↦ by
    let z₁ : ℂ := -(R : ℂ) + ((y₁ * cθ : ℝ) : ℂ) * Complex.I
    let z₂ : ℂ := (R : ℂ) + ((y₂ * cθ : ℝ) : ℂ) * Complex.I
    have hdiff : DifferentiableOn ℂ g ([[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]) := by
      refine (hf.comp ((differentiable_const (tiltedDir θ)).mul differentiable_id).differentiableOn
        fun w hw ↦ ?_).mul_const (tiltedDir θ)
      dsimp only [Pi.mul_apply, id_eq]
      rw [tiltedDir_mul_mem_tiltedStrip_iff hcos]
      have him := hw.2
      simp only [z₁, z₂, add_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add, neg_zero] at him
      rwa [uIcc_of_le (mul_le_mul_of_nonneg_right hy hcos.le)] at him
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₁ z₂ hdiff
    simp only [z₁, z₂, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, neg_im, mul_im, zero_add, neg_zero, ofReal_neg, smul_eq_mul] at h0
    linear_combination h0
  let M : ℝ := max |y₁| |y₂|
  have hv_lim : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Tendsto (fun R : ℝ ↦ ∫ s in (y₁ * cθ)..(y₂ * cθ),
        g (((sgn * R : ℝ) : ℂ) + (s : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [Metric.tendsto_atTop]; intro ε hε
    let L : ℝ := |y₂ * cθ - y₁ * cθ|
    have hL1 : 0 < L + 1 := by positivity
    obtain ⟨R₀, hR₀⟩ := hdecay (ε / (L + 1)) (div_pos hε hL1)
    refine ⟨R₀ + M, fun R hR ↦ ?_⟩
    rw [dist_zero_right]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (L + 1))
      fun s hs ↦ ?_).trans_lt ?_
    · rw [uIoc_of_le (mul_le_mul_of_nonneg_right hy hcos.le)] at hs
      let y : ℝ := s / cθ
      have hy_mem : y ∈ Set.Icc y₁ y₂ :=
        ⟨(le_div_iff₀ hcos).mpr hs.1.le, (div_le_iff₀ hcos).mpr hs.2⟩
      have harg : tiltedDir θ * (((sgn * R : ℝ) : ℂ) + (s : ℂ) * Complex.I) =
          ((sgn * R - y * Real.sin θ : ℝ) : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I := by
        rw [← tiltedDir_mul_rotated_coords, show y * Real.cos θ = s from div_mul_cancel₀ s hcos.ne']
        congr 1; apply Complex.ext <;> simp
      have hnorm : ‖g (((sgn * R : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ =
          ‖f (((sgn * R - y * Real.sin θ : ℝ) : ℂ) * tiltedDir θ + (y : ℂ) * Complex.I)‖ := by
        simp only [g, norm_mul, norm_tiltedDir, mul_one, harg]
      have habs : |y| ≤ M := abs_le.mpr
        ⟨by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|, hy_mem.1],
         by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|, hy_mem.2]⟩
      have hsin : |y * Real.sin θ| ≤ M := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg y)).trans
          (by linarith)
      have hsin' := abs_le.mp hsin
      rw [hnorm]
      rcases hsgn with rfl | rfl
      · simpa only [one_mul] using (hR₀ (R - y * Real.sin θ) (by linarith) y hy_mem).1
      · rw [show ((-1 * R - y * Real.sin θ : ℝ) : ℂ) = ((-(R + y * Real.sin θ) : ℝ) : ℂ) by
          congr 1; ring]
        exact (hR₀ (R + y * Real.sin θ) (by linarith) y hy_mem).2
    · calc (ε / (L + 1)) * L < (ε / (L + 1)) * (L + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε hL1)
        _ = ε := div_mul_cancel₀ ε hL1.ne'
  have hv_left : Tendsto (fun R : ℝ ↦
      ∫ s in (y₁ * cθ)..(y₂ * cθ), g (-(R : ℂ) + (s : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [neg_mul, one_mul, ofReal_neg] using hv_lim (-1) (Or.inr rfl)
  have hv_right : Tendsto (fun R : ℝ ↦
      ∫ s in (y₁ * cθ)..(y₂ * cθ), g ((R : ℂ) + (s : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [one_mul] using hv_lim 1 (Or.inl rfl)
  have hdiff_zero : Tendsto (fun R : ℝ ↦
      (∫ u in -R..R, g ((u : ℂ) + ((y₁ * cθ : ℝ) : ℂ) * Complex.I)) -
        (∫ u in -R..R, g ((u : ℂ) + ((y₂ * cθ : ℝ) : ℂ) * Complex.I))) atTop (𝓝 0) := by
    simp_rw [hrect]
    simpa using (hv_left.const_mul Complex.I).sub (hv_right.const_mul Complex.I)
  rw [tiltedLineIntegral_eq_integral_rotated, tiltedLineIntegral_eq_integral_rotated]
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral (hint_rot y₁ hint₁) tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral (hint_rot y₂ hint₂) tendsto_neg_atTop_atBot tendsto_id))
    hdiff_zero)

end TiltedStripShift

/-! ### 2. Universal Simple-Pole Gaussian Kernel and Jump Evaluation -/

section GaussPoleKernel

/-- The universal simple-pole Gaussian kernel
$K_c(p, z) = \frac{\exp(-c (z - p)^2 / \mathrm{i})}{z - p}$, having a simple pole of residue $1$ at
$z = p$ and Gaussian decay along lines of inclination $\pi / 4$. -/
noncomputable def gaussPoleKernel (c : ℝ) (p z : ℂ) : ℂ :=
  Complex.exp (-(c : ℂ) * (z - p) ^ 2 / Complex.I) / (z - p)

/-- Definitional formula for `Contour.gaussPoleKernel`. -/
theorem gaussPoleKernel_def (c : ℝ) (p z : ℂ) :
    gaussPoleKernel c p z = Complex.exp (-(c : ℂ) * (z - p) ^ 2 / Complex.I) / (z - p) := by rfl

/-- Odd symmetry of `gaussPoleKernel c 0`: $K_c(0, -z) = -K_c(0, z)$. -/
theorem gaussPoleKernel_zero_neg (c : ℝ) (z : ℂ) :
    gaussPoleKernel c 0 (-z) = -gaussPoleKernel c 0 z := by
  simp only [gaussPoleKernel_def, sub_zero, neg_sq, div_neg]

/-- Translation identity for `gaussPoleKernel`: $K_c(p, z) = K_c(0, z - p)$. -/
theorem gaussPoleKernel_eq_sub (c : ℝ) (p z : ℂ) :
    gaussPoleKernel c p z = gaussPoleKernel c 0 (z - p) := by
  simp only [gaussPoleKernel_def, sub_zero]

private lemma gaussPoleKernel_zero_mul_tiltedDir (c : ℝ) (w : ℂ) :
    gaussPoleKernel c 0 (tiltedDir (Real.pi / 4) * w) * tiltedDir (Real.pi / 4) =
      Complex.exp (-(c : ℂ) * w ^ 2) / w := by
  rw [gaussPoleKernel_def, sub_zero, mul_pow, tiltedDir_pi_div_four_sq,
    show -(c : ℂ) * (Complex.I * w ^ 2) / Complex.I = -(c : ℂ) * w ^ 2 from (by
      field_simp [Complex.I_ne_zero])]
  by_cases hw : w = 0
  · simp [hw]
  · field_simp [tiltedDir_ne_zero (Real.pi / 4), hw]

private lemma norm_cexp_neg_mul_sq_add_I (c x y : ℝ) :
    ‖Complex.exp (-(c : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)‖ =
      Real.exp (c * y ^ 2) * Real.exp (-c * x ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]; congr 1
  simp only [sq, neg_mul, neg_re, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_mul]; ring

private lemma integrable_cexp_neg_mul_sq_div_add_I {c a : ℝ} (hc : 0 < c) (ha : a ≠ 0) :
    Integrable (fun u : ℝ ↦
      Complex.exp (-(c : ℂ) * ((u : ℂ) + (a : ℂ) * Complex.I) ^ 2) /
        ((u : ℂ) + (a : ℂ) * Complex.I)) := by
  have hne : ∀ u : ℝ, (u : ℂ) + (a : ℂ) * Complex.I ≠ 0 := fun u h ↦
    ha (by simpa using congrArg Complex.im h)
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (-(c : ℂ) * ((u : ℂ) + (a : ℂ) * Complex.I) ^ 2) /
        ((u : ℂ) + (a : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp (by fun_prop)).div (by fun_prop) hne
  refine ((integrable_exp_neg_mul_sq hc).const_mul (Real.exp (c * a ^ 2) / |a|)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [norm_div, norm_cexp_neg_mul_sq_add_I]
  have hden : |a| ≤ ‖(u : ℂ) + (a : ℂ) * Complex.I‖ := by
    have him : ((u : ℂ) + (a : ℂ) * Complex.I).im = a := by simp
    simpa [him] using Complex.abs_im_le_norm ((u : ℂ) + (a : ℂ) * Complex.I)
  calc Real.exp (c * a ^ 2) * Real.exp (-c * u ^ 2) / ‖(u : ℂ) + (a : ℂ) * Complex.I‖
      ≤ Real.exp (c * a ^ 2) * Real.exp (-c * u ^ 2) / |a| :=
        div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr ha) hden
    _ = Real.exp (c * a ^ 2) / |a| * Real.exp (-c * u ^ 2) := by ring

/-- Integrability of `gaussPoleKernel c (p * I)` along any $\pi / 4$-tilted line with vertical
intercept $y \neq p$ when $c > 0$. -/
theorem integrable_tilted_gaussPoleKernel {c : ℝ} (hc : 0 < c) {p y : ℝ} (hpy : y ≠ p) :
    Integrable (fun t : ℝ ↦
      gaussPoleKernel c ((p : ℂ) * Complex.I)
        ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)) := by
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  let d : ℝ := y - p
  have ha : d * Real.cos (Real.pi / 4) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hpy) hcos.ne'
  refine (((integrable_cexp_neg_mul_sq_div_add_I hc ha).comp_add_right
    (d * Real.sin (Real.pi / 4))).mul_const (tiltedDir (Real.pi / 4))⁻¹).congr
    (ae_of_all _ fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  have hz : (t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I - (p : ℂ) * Complex.I =
      tiltedDir (Real.pi / 4) * (((t + d * Real.sin (Real.pi / 4) : ℝ) : ℂ) +
        ((d * Real.cos (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
    rw [tiltedDir_mul_rotated_coords]; simp only [d]; push_cast; ring
  rw [gaussPoleKernel_eq_sub, hz, ← gaussPoleKernel_zero_mul_tiltedDir c, mul_assoc,
    mul_inv_cancel₀ (tiltedDir_ne_zero (Real.pi / 4)), mul_one]

private lemma uniform_decay_gaussPoleKernel {c : ℝ} (hc : 0 < c) (p y₁ y₂ : ℝ) :
    ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ y ∈ Set.Icc y₁ y₂,
      ‖gaussPoleKernel c ((p : ℂ) * Complex.I)
          ((R : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε ∧
        ‖gaussPoleKernel c ((p : ℂ) * Complex.I)
          (((-R : ℝ) : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε := by
  intro ε hε
  let M : ℝ := max |y₁ - p| |y₂ - p|
  have hlim : Tendsto (fun r : ℝ ↦ Real.exp (c * M ^ 2) * Real.exp (-c * (r - M) ^ 2))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ -c * (r - M) ^ 2) atTop atBot :=
      ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_right atTop (-M) tendsto_id)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hc)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.exp (c * M ^ 2))
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max R₁ (M + 1), fun R hR y hy ↦ ?_⟩
  have hdy : |y - p| ≤ M := abs_le.mpr
    ⟨by linarith [neg_abs_le (y₁ - p), le_max_left |y₁ - p| |y₂ - p|, hy.1],
     by linarith [le_abs_self (y₂ - p), le_max_right |y₁ - p| |y₂ - p|, hy.2]⟩
  have hbound_t : ∀ t : ℝ, R ≤ |t| →
      ‖gaussPoleKernel c ((p : ℂ) * Complex.I)
          ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε := fun t ht ↦ by
    let u : ℝ := t + (y - p) * Real.sin (Real.pi / 4)
    let v : ℝ := (y - p) * Real.cos (Real.pi / 4)
    have hv_le : |v| ≤ M := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
        (by linarith)
    have hsin_le : |(y - p) * Real.sin (Real.pi / 4)| ≤ M := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
        (by linarith)
    have hu_ge : R - M ≤ |u| := by
      have htri := abs_sub_abs_le_abs_add t ((y - p) * Real.sin (Real.pi / 4))
      linarith [le_abs_self (|t| - |(y - p) * Real.sin (Real.pi / 4)|)]
    have hden : 1 ≤ ‖(u : ℂ) + (v : ℂ) * Complex.I‖ := by
      have hre : ((u : ℂ) + (v : ℂ) * Complex.I).re = u := by simp
      have habs := Complex.abs_re_le_norm ((u : ℂ) + (v : ℂ) * Complex.I)
      rw [hre] at habs
      linarith [(le_max_right R₁ (M + 1)).trans hR]
    have hz : (t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I - (p : ℂ) * Complex.I =
        tiltedDir (Real.pi / 4) * ((u : ℂ) + (v : ℂ) * Complex.I) := by
      rw [tiltedDir_mul_rotated_coords]; push_cast; ring
    have hnorm : ‖gaussPoleKernel c ((p : ℂ) * Complex.I)
        ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ =
        ‖Complex.exp (-(c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((u : ℂ) + (v : ℂ) * Complex.I)‖ := by
      rw [gaussPoleKernel_eq_sub, hz, ← gaussPoleKernel_zero_mul_tiltedDir c, norm_mul,
        norm_tiltedDir, mul_one]
    have hv_sq : v ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs v, sq_abs M, abs_nonneg v]
    have hu_sq : (R - M) ^ 2 ≤ u ^ 2 := by
      nlinarith [sq_abs u, abs_nonneg u, (le_max_right R₁ (M + 1)).trans hR]
    have hR_lt := hR₁ R ((le_max_left R₁ (M + 1)).trans hR)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hR_lt
    rw [hnorm, norm_div, norm_cexp_neg_mul_sq_add_I]
    exact ((div_le_div_of_nonneg_left (by positivity) zero_lt_one hden).trans_eq (div_one _)).trans
      ((mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (Real.exp_pos _).le).trans hR_lt.le)
  exact ⟨hbound_t R (le_abs_self R), hbound_t (-R) (by rw [abs_neg]; exact le_abs_self R)⟩

/-- Universal simple-pole Gaussian jump across the origin along $\pi / 4$-tilted lines: for
$c, \delta_1, \delta_2 > 0$,
$\int_{C_{\pi/4} - \mathrm{i}\delta_1} K_c(0, z)\,\mathrm{d}z -
\int_{C_{\pi/4} + \mathrm{i}\delta_2} K_c(0, z)\,\mathrm{d}z = 2\pi\mathrm{i}$. -/
theorem tiltedLineIntegral_gaussPoleKernel_sub {c δ₁ δ₂ : ℝ} (hc : 0 < c) (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) :
    tiltedLineIntegral (Real.pi / 4) (-δ₁) (gaussPoleKernel c 0) -
        tiltedLineIntegral (Real.pi / 4) δ₂ (gaussPoleKernel c 0) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  let a₁ : ℝ := δ₁ * Real.cos (Real.pi / 4)
  let a₂ : ℝ := δ₂ * Real.cos (Real.pi / 4)
  have ha₁ : 0 < a₁ := mul_pos hδ₁ hcos
  have ha₂ : 0 < a₂ := mul_pos hδ₂ hcos
  let h : ℂ → ℂ := fun w ↦ Complex.exp (-(c : ℂ) * w ^ 2) / w
  have hrot₁ : tiltedLineIntegral (Real.pi / 4) (-δ₁) (gaussPoleKernel c 0) =
      ∫ u : ℝ, h ((u : ℂ) + -(a₁ : ℂ) * Complex.I) := by
    rw [tiltedLineIntegral_eq_integral_rotated]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [gaussPoleKernel_zero_mul_tiltedDir]; simp only [h, a₁, neg_mul, ofReal_neg])
  have hrot₂ : tiltedLineIntegral (Real.pi / 4) δ₂ (gaussPoleKernel c 0) =
      ∫ u : ℝ, h ((u : ℂ) + (a₂ : ℂ) * Complex.I) := by
    rw [tiltedLineIntegral_eq_integral_rotated]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; exact gaussPoleKernel_zero_mul_tiltedDir c _)
  have hres0 : residue h 0 = 1 := by
    refine residue_eq_of_tendsto_sub_mul (by dsimp only [h]; fun_prop) ?_
    refine Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [h, sub_zero]; exact (mul_div_cancel₀ _ hw).symm) ?_
    simpa using (by fun_prop : ContinuousAt (fun w : ℂ ↦ Complex.exp (-(c : ℂ) * w ^ 2))
      0).tendsto.mono_left nhdsWithin_le_nhds
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ u in -R..R, h ((u : ℂ) + -(a₁ : ℂ) * Complex.I)) -
          (∫ u in -R..R, h ((u : ℂ) + (a₂ : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-a₁)..a₂, h ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-a₁)..a₂, h (-(R : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I := fun R hR ↦ by
    let z₁ : ℂ := -(R : ℂ) + -(a₁ : ℂ) * Complex.I
    let z₂ : ℂ := (R : ℂ) + (a₂ : ℂ) * Complex.I
    have h0_mem : (0 : ℂ) ∈ Ioo z₁.re z₂.re ×ℂ Ioo z₁.im z₂.im := by
      refine ⟨?_, ?_⟩ <;> simp [z₁, z₂, hR, ha₁, ha₂]
    have h0_not_fr : (0 : ℂ) ∉ frontier (Complex.Rectangle z₁ z₂) := by
      have hint := h0_mem
      rw [← Complex.interior_rectangle (by simp [z₁, z₂]; linarith)
        (by simp [z₁, z₂]; linarith)] at hint
      exact disjoint_left.mp disjoint_interior_frontier hint
    have hbdry := Complex.integral_rectBoundary (f := h) (z := z₁) (w := z₂)
      ((Complex.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).continuousOn.div continuousOn_id
        fun w hw hw0 ↦ h0_not_fr (hw0 ▸ hw))
    have hdiff : DifferentiableOn ℂ h (Set.univ \ (↑({0} : Finset ℂ) : Set ℂ)) := fun w hw ↦
      ((Complex.differentiableAt_exp.comp w (by fun_prop)).div differentiableAt_id
        (by simpa using hw.2)).differentiableWithinAt
    have hrt := classicalResidueTheorem_nullHomologous isOpen_univ hdiff
      (fun s hs _ ↦ by rw [Finset.mem_singleton.mp hs]; dsimp only [h]; fun_prop)
      (Complex.isPiecewiseC1On_rectBoundary z₁ z₂) (fun _ _ ↦ trivial) (by simp)
      (fun t _ hmem ↦ h0_not_fr ((by simpa using hmem : Complex.rectBoundary z₁ z₂ t = 0) ▸
        Complex.rectBoundary_mem_frontier t))
      (isNullHomologous_rectBoundary (subset_univ _))
    rw [Finset.sum_singleton, windingNumber_rectBoundary_eq_one h0_mem, hres0, one_mul, mul_one,
      hbdry] at hrt
    simpa only [z₁, z₂, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, neg_im, mul_im, zero_add, neg_zero, ofReal_neg,
      smul_eq_mul] using hrt
  let M : ℝ := max a₁ a₂
  have hv_lim : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Tendsto (fun R : ℝ ↦ ∫ y in (-a₁)..a₂,
        h (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro sgn hsgn
    have hexp_lim : Tendsto (fun R : ℝ ↦
        (Real.exp (c * M ^ 2) * Real.exp (-c * R ^ 2)) * |a₂ - -a₁|) atTop (𝓝 0) := by
      have hsq : Tendsto (fun R : ℝ ↦ -c * R ^ 2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      simpa using ((Real.tendsto_exp_atBot.comp hsq).const_mul (Real.exp (c * M ^ 2))).mul_const
        |a₂ - -a₁|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [uIoc_of_le (by linarith)] at hy
    have hy_sq : y ^ 2 ≤ M ^ 2 := by
      have habs : |y| ≤ M := abs_le.mpr
        ⟨by linarith [le_max_left a₁ a₂, hy.1], by linarith [le_max_right a₁ a₂, hy.2]⟩
      nlinarith [sq_abs y, sq_abs M, abs_nonneg y]
    have hsgn_sq : (sgn * R) ^ 2 = R ^ 2 := by rcases hsgn with rfl | rfl <;> ring
    have hden : 1 ≤ ‖((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
      have hre : (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = sgn * R := by simp
      have habs := Complex.abs_re_le_norm (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      rw [hre] at habs
      rcases hsgn with rfl | rfl <;>
        simp only [one_mul, neg_mul, ofReal_neg, abs_neg] at habs ⊢ <;>
        linarith [le_abs_self R]
    dsimp only [h]; rw [norm_div, norm_cexp_neg_mul_sq_add_I, hsgn_sq]
    exact ((div_le_div_of_nonneg_left (by positivity) zero_lt_one hden).trans_eq (div_one _)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le)
  have hint₁ : Integrable (fun u : ℝ ↦ h ((u : ℂ) + -(a₁ : ℂ) * Complex.I)) := by
    simpa only [h, ofReal_neg] using
      integrable_cexp_neg_mul_sq_div_add_I hc (neg_ne_zero.mpr ha₁.ne')
  have hint₂ : Integrable (fun u : ℝ ↦ h ((u : ℂ) + (a₂ : ℂ) * Complex.I)) :=
    integrable_cexp_neg_mul_sq_div_add_I hc ha₂.ne'
  have hv_right : Tendsto (fun R : ℝ ↦
      ∫ y in (-a₁)..a₂, h ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [one_mul] using hv_lim 1 (Or.inl rfl)
  have hv_left : Tendsto (fun R : ℝ ↦
      ∫ y in (-a₁)..a₂, h (-(R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [neg_mul, one_mul, ofReal_neg] using hv_lim (-1) (Or.inr rfl)
  have hlim_lhs :=
    (((intervalIntegral_tendsto_integral hint₁ tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hint₂ tendsto_neg_atTop_atBot tendsto_id)).add
      (hv_right.const_mul Complex.I)).sub (hv_left.const_mul Complex.I)
  simp only [mul_zero, add_zero, sub_zero] at hlim_lhs
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      (∫ u in -R..R, h ((u : ℂ) + -(a₁ : ℂ) * Complex.I)) -
          (∫ u in -R..R, h ((u : ℂ) + (a₂ : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-a₁)..a₂, h ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-a₁)..a₂, h (-(R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrect R hR).symm)
  rw [hrot₁, hrot₂]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Upper half-plane evaluation of the universal simple-pole Gaussian kernel: for $c, \delta > 0$,
$\int_{C_{\pi/4} + \mathrm{i}\delta} K_c(0, z)\,\mathrm{d}z = -\pi\mathrm{i}$. -/
theorem tiltedLineIntegral_gaussPoleKernel_pos {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    tiltedLineIntegral (Real.pi / 4) δ (gaussPoleKernel c 0) = -((Real.pi : ℂ) * Complex.I) := by
  have hjump := tiltedLineIntegral_gaussPoleKernel_sub hc hδ hδ
  have hsymm : tiltedLineIntegral (Real.pi / 4) (-δ) (gaussPoleKernel c 0) =
      -tiltedLineIntegral (Real.pi / 4) δ (gaussPoleKernel c 0) := by
    rw [← tiltedLineIntegral_neg_shift, ← tiltedLineIntegral_neg]
    exact tiltedLineIntegral_congr fun _ ↦ gaussPoleKernel_zero_neg c _
  rw [hsymm] at hjump
  exact mul_left_cancel₀ two_ne_zero (show (2 : ℂ) * _ = (2 : ℂ) * -((Real.pi : ℂ) * Complex.I) by
    linear_combination -hjump)

/-- Lower half-plane evaluation of the universal simple-pole Gaussian kernel: for $c, \delta > 0$,
$\int_{C_{\pi/4} - \mathrm{i}\delta} K_c(0, z)\,\mathrm{d}z = \pi\mathrm{i}$. -/
theorem tiltedLineIntegral_gaussPoleKernel_neg {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    tiltedLineIntegral (Real.pi / 4) (-δ) (gaussPoleKernel c 0) = (Real.pi : ℂ) * Complex.I := by
  have hjump := tiltedLineIntegral_gaussPoleKernel_sub hc hδ hδ
  rw [tiltedLineIntegral_gaussPoleKernel_pos hc hδ] at hjump
  linear_combination hjump

/-- Shifted simple-pole Gaussian jump: for $c > 0$ and $y_1 < p < y_2$,
$\int_{C_{\pi/4} + \mathrm{i} y_1} K_c(\mathrm{i} p, z)\,\mathrm{d}z -
\int_{C_{\pi/4} + \mathrm{i} y_2} K_c(\mathrm{i} p, z)\,\mathrm{d}z = 2\pi\mathrm{i}$. -/
theorem tiltedLineIntegral_gaussPoleKernel_shift_sub {c p y₁ y₂ : ℝ} (hc : 0 < c)
    (hp₁ : y₁ < p) (hp₂ : p < y₂) :
    tiltedLineIntegral (Real.pi / 4) y₁ (gaussPoleKernel c ((p : ℂ) * Complex.I)) -
        tiltedLineIntegral (Real.pi / 4) y₂ (gaussPoleKernel c ((p : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I := by
  have hrew : ∀ y : ℝ,
      tiltedLineIntegral (Real.pi / 4) y (gaussPoleKernel c ((p : ℂ) * Complex.I)) =
        tiltedLineIntegral (Real.pi / 4) (y + -p) (gaussPoleKernel c 0) := fun y ↦ by
    rw [← tiltedLineIntegral_shift_add]
    exact tiltedLineIntegral_congr fun _ ↦ by rw [gaussPoleKernel_eq_sub]; congr 1; push_cast; ring
  rw [hrew y₁, hrew y₂, show y₁ + -p = -(p - y₁) by ring, show y₂ + -p = y₂ - p by ring]
  exact tiltedLineIntegral_gaussPoleKernel_sub hc (sub_pos.mpr hp₁) (sub_pos.mpr hp₂)

end GaussPoleKernel

/-! ### 3. General Tilted-Strip Residue Shift Theorem -/

section TiltedResidueShift

private lemma differentiableAt_gaussPoleKernel {c : ℝ} {p₀ z : ℂ} (hne : z ≠ p₀) :
    DifferentiableAt ℂ (gaussPoleKernel c p₀) z := by
  have hkeq : gaussPoleKernel c p₀ =
      fun w ↦ Complex.exp (-(c : ℂ) * (w - p₀) ^ 2 / Complex.I) / (w - p₀) :=
    funext fun w ↦ gaussPoleKernel_def c p₀ w
  rw [hkeq]
  exact (Complex.differentiableAt_exp.comp z (by fun_prop)).div
    (differentiableAt_id.sub (differentiableAt_const p₀)) (sub_ne_zero.mpr hne)

/-- Simple-pole removable-singularity helper: if $f$ is complex differentiable on a punctured
neighborhood of $p_0$ and $(z - p_0) f(z) \to r$ as $z \to p_0$ ($z \neq p_0$), then subtracting
$r\,K_c(p_0, z)$ removes the singularity at $p_0$, so its point-updated extension is complex
differentiable at $p_0$. -/
theorem differentiableAt_sub_gaussPoleKernel_of_simple_pole {f : ℂ → ℂ} {p₀ r : ℂ} (c : ℝ)
    (hf : ∀ᶠ z in 𝓝[≠] p₀, DifferentiableAt ℂ f z)
    (hlim : Tendsto (fun z ↦ (z - p₀) * f z) (𝓝[≠] p₀) (𝓝 r)) :
    DifferentiableAt ℂ
      (Function.update (fun z ↦ f z - r * gaussPoleKernel c p₀ z) p₀
        (limUnder (𝓝[≠] p₀) (fun z ↦ f z - r * gaussPoleKernel c p₀ z))) p₀ := by
  let h : ℂ → ℂ := fun z ↦ f z - r * gaussPoleKernel c p₀ z
  rw [eventually_nhdsWithin_iff] at hf
  let s : Set ℂ := {z : ℂ | z ≠ p₀ → DifferentiableAt ℂ f z}
  have hd : DifferentiableOn ℂ h (s \ {p₀}) := fun z hz ↦
    ((hz.1 hz.2).sub ((differentiableAt_gaussPoleKernel hz.2).const_mul r)).differentiableWithinAt
  have hmul_zero : Tendsto (fun z : ℂ ↦ (z - p₀) * h z) (𝓝[≠] p₀) (𝓝 0) := by
    have hcongr : (fun z : ℂ ↦ (z - p₀) * f z -
          r * Complex.exp (-(c : ℂ) * (z - p₀) ^ 2 / Complex.I)) =ᶠ[𝓝[≠] p₀]
        fun z : ℂ ↦ (z - p₀) * h z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : z - p₀ ≠ 0 := sub_ne_zero.mpr hz
      simp only [h, gaussPoleKernel_def]; field_simp [hne]
    refine Tendsto.congr' hcongr ?_
    have hexp_lim : Tendsto (fun z : ℂ ↦ r * Complex.exp (-(c : ℂ) * (z - p₀) ^ 2 / Complex.I))
        (𝓝[≠] p₀) (𝓝 r) := by
      simpa using (by fun_prop : ContinuousAt
        (fun z : ℂ ↦ r * Complex.exp (-(c : ℂ) * (z - p₀) ^ 2 / Complex.I))
        p₀).tendsto.mono_left nhdsWithin_le_nhds
    simpa [sub_self] using hlim.sub hexp_lim
  have ho : (fun z : ℂ ↦ h z - h p₀) =o[𝓝[≠] p₀] (fun z : ℂ ↦ (z - p₀)⁻¹) := by
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with z hz hinv
      exact absurd hinv (inv_ne_zero (sub_ne_zero.mpr hz)))]
    have hrew : (fun z : ℂ ↦ (h z - h p₀) / (z - p₀)⁻¹) =
        fun z : ℂ ↦ (z - p₀) * h z - (z - p₀) * h p₀ := by
      ext z; rw [div_inv_eq_mul, mul_comm, mul_sub]
    rw [hrew]
    have hconst : Tendsto (fun z : ℂ ↦ (z - p₀) * h p₀) (𝓝[≠] p₀) (𝓝 0) := by
      simpa using (by fun_prop : ContinuousAt (fun z : ℂ ↦ (z - p₀) * h p₀)
        p₀).tendsto.mono_left nhdsWithin_le_nhds
    simpa [sub_zero] using hmul_zero.sub hconst
  exact (Complex.differentiableOn_update_limUnder_of_isLittleO hf hd ho).differentiableAt hf

/-- Multi-pole removable-singularity constructor: if $f$ is complex differentiable at every point
of `tiltedStrip (π / 4) y₁ y₂` off $\{\mathrm{i} p \mid p \in S\}$, and at each $p \in S$ is
differentiable on a punctured neighborhood with simple-pole residue limit
$(z - \mathrm{i} p) f(z) \to r(p)$, then $f(z) - \sum_{p \in S} r(p)\,K_c(\mathrm{i} p, z)$
admits a holomorphic extension across the entire closed strip. -/
theorem exists_differentiableOn_sub_sum_gaussPoleKernel {y₁ y₂ : ℝ} (c : ℝ) (S : Finset ℝ)
    {r : ℝ → ℂ} {f : ℂ → ℂ}
    (hf_off : ∀ z ∈ tiltedStrip (Real.pi / 4) y₁ y₂,
      (∀ p ∈ S, z ≠ (p : ℂ) * Complex.I) → DifferentiableAt ℂ f z)
    (hpoles : ∀ p ∈ S,
      (∀ᶠ z in 𝓝[≠] ((p : ℂ) * Complex.I), DifferentiableAt ℂ f z) ∧
        Tendsto (fun z ↦ (z - (p : ℂ) * Complex.I) * f z) (𝓝[≠] ((p : ℂ) * Complex.I))
          (𝓝 (r p))) :
    ∃ gExt : ℂ → ℂ, DifferentiableOn ℂ gExt (tiltedStrip (Real.pi / 4) y₁ y₂) ∧
      ∀ z ∈ tiltedStrip (Real.pi / 4) y₁ y₂, (∀ p ∈ S, z ≠ (p : ℂ) * Complex.I) →
        gExt z = f z - ∑ p ∈ S, r p * gaussPoleKernel c ((p : ℂ) * Complex.I) z := by
  classical
  let g : ℂ → ℂ := fun z ↦ f z - ∑ p ∈ S, r p * gaussPoleKernel c ((p : ℂ) * Complex.I) z
  let P : Finset ℂ := S.image (fun p : ℝ ↦ (p : ℂ) * Complex.I)
  let gExt : ℂ → ℂ := fun z ↦ if z ∈ P then limUnder (𝓝[≠] z) g else g z
  refine ⟨gExt, fun z hz ↦ (DifferentiableAt.differentiableWithinAt ?_), fun z _ hoff ↦ ?_⟩
  · by_cases hzP : z ∈ P
    · obtain ⟨p₀, hp₀S, rfl⟩ := Finset.mem_image.mp hzP
      let p₀I : ℂ := (p₀ : ℂ) * Complex.I
      let tail : ℂ → ℂ := fun w ↦
        ∑ p ∈ S.erase p₀, r p * gaussPoleKernel c ((p : ℂ) * Complex.I) w
      have htail_diff : DifferentiableAt ℂ tail p₀I :=
        DifferentiableAt.fun_sum fun p hp ↦
          (differentiableAt_gaussPoleKernel fun heq ↦ (Finset.mem_erase.mp hp).1
            (by simpa [p₀I] using (congrArg Complex.im heq).symm)).const_mul (r p)
      let h₀ : ℂ → ℂ := fun w ↦ f w - r p₀ * gaussPoleKernel c p₀I w
      have hg_eq : ∀ w : ℂ, g w = h₀ w - tail w := fun w ↦ by
        simp only [g, h₀, tail]; rw [← Finset.add_sum_erase S _ hp₀S]; ring
      have hh₀_diff := differentiableAt_sub_gaussPoleKernel_of_simple_pole c
        (hpoles p₀ hp₀S).1 (hpoles p₀ hp₀S).2
      have hlim_g : limUnder (𝓝[≠] p₀I) g = limUnder (𝓝[≠] p₀I) h₀ - tail p₀I := by
        have ht : Tendsto g (𝓝[≠] p₀I) (𝓝 (limUnder (𝓝[≠] p₀I) h₀ - tail p₀I)) := by
          have h1 : Tendsto h₀ (𝓝[≠] p₀I) (𝓝 (limUnder (𝓝[≠] p₀I) h₀)) :=
            continuousAt_update_same.mp hh₀_diff.continuousAt
          have h2 : Tendsto tail (𝓝[≠] p₀I) (𝓝 (tail p₀I)) :=
            htail_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [show g = fun w ↦ h₀ w - tail w from funext hg_eq]
          exact h1.sub h2
        exact ht.limUnder_eq
      have hopen : IsOpen ((↑(P.erase p₀I) : Set ℂ)ᶜ) :=
        (P.erase p₀I).finite_toSet.isClosed.isOpen_compl
      refine (hh₀_diff.sub htail_diff).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds (by simp : p₀I ∈ (↑(P.erase p₀I) : Set ℂ)ᶜ)] with w hw
      by_cases hwp : w = p₀I
      · subst hwp
        simp only [gExt, ite_eq_left hzP, hlim_g, Pi.sub_apply, Function.update_self, h₀, p₀I]
      · have hwP : w ∉ P := fun hmemP ↦
          hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwp, hmemP⟩))
        simp only [gExt, ite_eq_right hwP, hg_eq, Pi.sub_apply, Function.update_of_ne hwp, h₀, p₀I]
    · have hoff : ∀ p ∈ S, z ≠ (p : ℂ) * Complex.I := fun p hp heq ↦
        hzP (Finset.mem_image.mpr ⟨p, hp, heq.symm⟩)
      have hopen : IsOpen ((↑P : Set ℂ)ᶜ) := P.finite_toSet.isClosed.isOpen_compl
      have hg_diff : DifferentiableAt ℂ g z :=
        (hf_off z hz hoff).sub (DifferentiableAt.fun_sum fun p hp ↦
          (differentiableAt_gaussPoleKernel (hoff p hp)).const_mul (r p))
      refine hg_diff.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hzP] with w hw
      have hwP : w ∉ P := by simpa using hw
      simp [gExt, hwP]
  · have hzP : z ∉ P := fun hmem ↦ by
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hmem; exact hoff p hp heq.symm
    simp [gExt, hzP, g]

/-- General tilted-strip residue shift theorem (upward shift): if $y_1 \le y_2$, $c > 0$,
$S \subset (y_1, y_2)$ is finite, and $f(z) - \sum_{p \in S} r(p)\,K_c(\mathrm{i} p, z)$ extends
holomorphically across `tiltedStrip (π / 4) y₁ y₂`, while $f$ is integrable on the boundary lines
and decays uniformly at $\pm\infty$ across the strip, then
$\int_{C_{\pi/4} + \mathrm{i} y_1} f(z)\,\mathrm{d}z =
\int_{C_{\pi/4} + \mathrm{i} y_2} f(z)\,\mathrm{d}z + 2\pi\mathrm{i} \sum_{p \in S} r(p)$. -/
theorem tiltedLineIntegral_shift_eq_add_sum_residues {y₁ y₂ c : ℝ} (hy : y₁ ≤ y₂) (hc : 0 < c)
    (S : Finset ℝ) (hS : ∀ p ∈ S, y₁ < p ∧ p < y₂) {r : ℝ → ℂ} {f : ℂ → ℂ}
    (hreg : ∃ gExt : ℂ → ℂ, DifferentiableOn ℂ gExt (tiltedStrip (Real.pi / 4) y₁ y₂) ∧
      ∀ z ∈ tiltedStrip (Real.pi / 4) y₁ y₂, (∀ p ∈ S, z ≠ (p : ℂ) * Complex.I) →
        gExt z = f z - ∑ p ∈ S, r p * gaussPoleKernel c ((p : ℂ) * Complex.I) z)
    (hint₁ : Integrable (fun t : ℝ ↦
      f ((t : ℂ) * tiltedDir (Real.pi / 4) + (y₁ : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦
      f ((t : ℂ) * tiltedDir (Real.pi / 4) + (y₂ : ℂ) * Complex.I)))
    (hdecay : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ y ∈ Set.Icc y₁ y₂,
      ‖f ((R : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε ∧
        ‖f (((-R : ℝ) : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε) :
    tiltedLineIntegral (Real.pi / 4) y₁ f =
      tiltedLineIntegral (Real.pi / 4) y₂ f + 2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S, r p := by
  obtain ⟨gExt, hgExt_diff, hgExt_eq⟩ := hreg
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hline_ne : ∀ {t y p : ℝ}, (t ≠ 0 ∨ y ≠ p) →
      (t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I ≠ (p : ℂ) * Complex.I := by
    intro t y p hty heq
    have hre := congrArg Complex.re heq
    simp only [add_re, mul_re, ofReal_re, ofReal_im, tiltedDir_re, tiltedDir_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero] at hre
    have ht0 : t = 0 := (mul_eq_zero.mp hre).resolve_right hcos.ne'
    have him := congrArg Complex.im heq
    simp only [ht0, ofReal_zero, zero_mul, zero_add, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
      I_re, mul_zero, add_zero] at him
    exact hty.elim (fun h ↦ h ht0) (fun h ↦ h him)
  have hline_info : ∀ y ∈ Set.Icc y₁ y₂, (∀ p ∈ S, y ≠ p) →
      Integrable (fun t : ℝ ↦ f ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)) →
      Integrable (fun t : ℝ ↦ gExt ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)) ∧
        tiltedLineIntegral (Real.pi / 4) y gExt =
          tiltedLineIntegral (Real.pi / 4) y f -
            ∑ p ∈ S, r p * tiltedLineIntegral (Real.pi / 4) y
              (gaussPoleKernel c ((p : ℂ) * Complex.I)) := by
    intro y hy_mem hy_ne hint_f
    have hpt : ∀ t : ℝ, gExt ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I) =
        f ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I) -
          ∑ p ∈ S, r p * gaussPoleKernel c ((p : ℂ) * Complex.I)
            ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I) := fun t ↦
      hgExt_eq _ (mem_tiltedStrip.mpr ⟨t, y, hy_mem, rfl⟩) fun p hp ↦ hline_ne (Or.inr (hy_ne p hp))
    have hsum_int : Integrable (fun t : ℝ ↦ ∑ p ∈ S, r p *
        gaussPoleKernel c ((p : ℂ) * Complex.I)
          ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)) :=
      integrable_finsetSum S fun p hp ↦
        (integrable_tilted_gaussPoleKernel hc (hy_ne p hp)).const_mul (r p)
    refine ⟨(hint_f.sub hsum_int).congr (ae_of_all _ fun t ↦ (hpt t).symm), ?_⟩
    rw [tiltedLineIntegral_congr (g := fun z ↦
        f z - ∑ p ∈ S, r p * gaussPoleKernel c ((p : ℂ) * Complex.I) z) hpt,
      tiltedLineIntegral_sub hint_f hsum_int,
      tiltedLineIntegral_finset_sum S fun p hp ↦
        (integrable_tilted_gaussPoleKernel hc (hy_ne p hp)).const_mul (r p)]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ tiltedLineIntegral_const_mul _ _ _ _
  obtain ⟨hgExt_int₁, hexp₁⟩ := hline_info y₁ ⟨le_rfl, hy⟩ (fun p hp ↦ (hS p hp).1.ne) hint₁
  obtain ⟨hgExt_int₂, hexp₂⟩ := hline_info y₂ ⟨hy, le_rfl⟩ (fun p hp ↦ (hS p hp).2.ne') hint₂
  have hgExt_decay : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ y ∈ Set.Icc y₁ y₂,
      ‖gExt ((R : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε ∧
        ‖gExt (((-R : ℝ) : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε := by
    intro ε hε
    obtain ⟨Rf, hRf⟩ := hdecay (ε / 2) (half_pos hε)
    choose Rp hRp using fun p : ℝ ↦ uniform_decay_gaussPoleKernel hc p y₁ y₂
      (ε / (2 * ((S.card : ℝ) + 1) * (‖r p‖ + 1))) (by positivity)
    let Rmax : ℝ := max (max Rf 1) (S.fold max 0 Rp)
    have hRf_le : Rf ≤ Rmax := le_trans (le_max_left _ _) (le_max_left _ _)
    have h1_le : 1 ≤ Rmax := le_trans (le_max_right _ _) (le_max_left _ _)
    have hRp_le : ∀ p ∈ S, Rp p ≤ Rmax := fun p hp ↦
      le_trans ((Finset.le_fold_max _).mpr (Or.inr ⟨p, hp, le_rfl⟩)) (le_max_right _ _)
    refine ⟨Rmax, fun R hR y hy_mem ↦ ?_⟩
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (h1_le.trans hR)
    have hside : ∀ t : ℝ, t ≠ 0 →
        ‖f ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε / 2 →
        (∀ p ∈ S, ‖gaussPoleKernel c ((p : ℂ) * Complex.I)
            ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤
          ε / (2 * ((S.card : ℝ) + 1) * (‖r p‖ + 1))) →
        ‖gExt ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε := by
      intro t ht hf_bd hk_bd
      rw [hgExt_eq _ (mem_tiltedStrip.mpr ⟨t, y, hy_mem, rfl⟩) fun p _ ↦ hline_ne (Or.inl ht)]
      have hsum_le : ∑ p ∈ S, ‖r p * gaussPoleKernel c ((p : ℂ) * Complex.I)
            ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε / 2 := by
        calc ∑ p ∈ S, ‖r p * gaussPoleKernel c ((p : ℂ) * Complex.I)
                ((t : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖
            ≤ ∑ _p ∈ S, ε / (2 * ((S.card : ℝ) + 1)) := Finset.sum_le_sum fun p hp ↦ by
              rw [norm_mul]
              have h1 := mul_le_mul_of_nonneg_left (hk_bd p hp) (norm_nonneg (r p))
              have hfrac : ‖r p‖ / (‖r p‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
              exact h1.trans (by
                calc ‖r p‖ * (ε / (2 * ((S.card : ℝ) + 1) * (‖r p‖ + 1)))
                    = (‖r p‖ / (‖r p‖ + 1)) * (ε / (2 * ((S.card : ℝ) + 1))) := by field_simp
                  _ ≤ 1 * (ε / (2 * ((S.card : ℝ) + 1))) := by gcongr
                  _ = ε / (2 * ((S.card : ℝ) + 1)) := one_mul _)
          _ = ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (ε / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; field_simp
          _ ≤ 1 * (ε / 2) := by
              have : (S.card : ℝ) / ((S.card : ℝ) + 1) ≤ 1 :=
                (div_le_one (by positivity)).mpr (by linarith)
              gcongr
          _ = ε / 2 := one_mul _
      calc ‖f _ - ∑ p ∈ S, r p * gaussPoleKernel c ((p : ℂ) * Complex.I) _‖
          ≤ ‖f _‖ + ∑ p ∈ S, ‖r p * gaussPoleKernel c ((p : ℂ) * Complex.I) _‖ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ ε / 2 + ε / 2 := add_le_add hf_bd hsum_le
        _ = ε := add_halves ε
    exact ⟨hside R hR_pos.ne' (hRf R (hRf_le.trans hR) y hy_mem).1
        (fun p hp ↦ (hRp p R ((hRp_le p hp).trans hR) y hy_mem).1),
      hside (-R) (neg_ne_zero.mpr hR_pos.ne') (hRf R (hRf_le.trans hR) y hy_mem).2
        (fun p hp ↦ (hRp p R ((hRp_le p hp).trans hR) y hy_mem).2)⟩
  have hshift := tiltedLineIntegral_eq_of_differentiableOn_strip hcos hy hgExt_diff hgExt_int₁
    hgExt_int₂ hgExt_decay
  rw [hexp₁, hexp₂] at hshift
  have hsum_diff :
      (∑ p ∈ S, r p * tiltedLineIntegral (Real.pi / 4) y₁
          (gaussPoleKernel c ((p : ℂ) * Complex.I))) -
        (∑ p ∈ S, r p * tiltedLineIntegral (Real.pi / 4) y₂
          (gaussPoleKernel c ((p : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S, r p := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← mul_sub, tiltedLineIntegral_gaussPoleKernel_shift_sub hc (hS p hp).1 (hS p hp).2]; ring
  linear_combination hshift + hsum_diff

/-- General tilted-strip residue shift theorem (downward shift): under the hypotheses of
`tiltedLineIntegral_shift_eq_add_sum_residues`,
$\int_{C_{\pi/4} + \mathrm{i} y_2} f(z)\,\mathrm{d}z =
\int_{C_{\pi/4} + \mathrm{i} y_1} f(z)\,\mathrm{d}z - 2\pi\mathrm{i} \sum_{p \in S} r(p)$. -/
theorem tiltedLineIntegral_shift_eq_sub_sum_residues {y₁ y₂ c : ℝ} (hy : y₁ ≤ y₂) (hc : 0 < c)
    (S : Finset ℝ) (hS : ∀ p ∈ S, y₁ < p ∧ p < y₂) {r : ℝ → ℂ} {f : ℂ → ℂ}
    (hreg : ∃ gExt : ℂ → ℂ, DifferentiableOn ℂ gExt (tiltedStrip (Real.pi / 4) y₁ y₂) ∧
      ∀ z ∈ tiltedStrip (Real.pi / 4) y₁ y₂, (∀ p ∈ S, z ≠ (p : ℂ) * Complex.I) →
        gExt z = f z - ∑ p ∈ S, r p * gaussPoleKernel c ((p : ℂ) * Complex.I) z)
    (hint₁ : Integrable (fun t : ℝ ↦
      f ((t : ℂ) * tiltedDir (Real.pi / 4) + (y₁ : ℂ) * Complex.I)))
    (hint₂ : Integrable (fun t : ℝ ↦
      f ((t : ℂ) * tiltedDir (Real.pi / 4) + (y₂ : ℂ) * Complex.I)))
    (hdecay : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ y ∈ Set.Icc y₁ y₂,
      ‖f ((R : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε ∧
        ‖f (((-R : ℝ) : ℂ) * tiltedDir (Real.pi / 4) + (y : ℂ) * Complex.I)‖ ≤ ε) :
    tiltedLineIntegral (Real.pi / 4) y₂ f =
      tiltedLineIntegral (Real.pi / 4) y₁ f - 2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S, r p := by
  linear_combination -(tiltedLineIntegral_shift_eq_add_sum_residues hy hc S hS hreg hint₁ hint₂
    hdecay)

end TiltedResidueShift

/-! ### 4. Pole-Jump and Strip-Shift Sharpness Witnesses -/

section Witnesses

/-- Concrete upper-line pole-kernel evaluation at $c = 1, \delta = 1$:
$\int_{C_{\pi/4} + \mathrm{i}} K_1(0, z)\,\mathrm{d}z = -\pi\mathrm{i}$. -/
theorem tiltedLineIntegral_gaussPoleKernel_one_pos :
    tiltedLineIntegral (Real.pi / 4) 1 (gaussPoleKernel 1 0) = -((Real.pi : ℂ) * Complex.I) :=
  tiltedLineIntegral_gaussPoleKernel_pos zero_lt_one zero_lt_one

/-- Concrete lower-line pole-kernel evaluation at $c = 1, \delta = 1$:
$\int_{C_{\pi/4} - \mathrm{i}} K_1(0, z)\,\mathrm{d}z = \pi\mathrm{i}$. -/
theorem tiltedLineIntegral_gaussPoleKernel_one_neg :
    tiltedLineIntegral (Real.pi / 4) (-1) (gaussPoleKernel 1 0) = (Real.pi : ℂ) * Complex.I :=
  tiltedLineIntegral_gaussPoleKernel_neg zero_lt_one zero_lt_one

/-- Sharpness witness showing that holomorphicity across the strip in
`tiltedLineIntegral_eq_of_differentiableOn_strip` cannot be dropped: a single simple pole at $0$
separates the tilted line integrals at $y = -1$ and $y = 1$ by $2\pi\mathrm{i} \neq 0$. -/
theorem tiltedLineIntegral_gaussPoleKernel_neg_one_ne_one :
    tiltedLineIntegral (Real.pi / 4) (-1) (gaussPoleKernel 1 0) ≠
      tiltedLineIntegral (Real.pi / 4) 1 (gaussPoleKernel 1 0) := by
  rw [tiltedLineIntegral_gaussPoleKernel_one_neg, tiltedLineIntegral_gaussPoleKernel_one_pos]
  intro h
  exact Complex.two_pi_I_ne_zero (show 2 * (Real.pi : ℂ) * Complex.I = 0 by linear_combination h)

end Witnesses

end Contour
