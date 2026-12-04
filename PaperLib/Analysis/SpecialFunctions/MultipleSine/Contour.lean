module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.Rectangle

/-!
# Shifted Tilted-Line Contour Integrals and Multiple-Sine Kernels

This module develops shifted tilted-line contour integrals for multiple-sine kernels
$s \mapsto e^{z s} / (s \prod_{i=1}^r (e^{\omega_i s} - 1))$, together with pole-height geometry,
canonical tilt angles, uniform exponential decay bounds, Bochner integrability, height
independence, and tilt invariance under standard Lean axioms.

## Main declarations

- `MultipleSine.shiftedLineIntegral`, `MultipleSine.shiftedLineIntegral_def`,
  `MultipleSine.shiftedLineIntegral_zero`, `MultipleSine.shiftedLineIntegral_add`,
  `MultipleSine.shiftedLineIntegral_sub`, `MultipleSine.shiftedLineIntegral_smul`,
  `MultipleSine.shiftedLineIntegral_neg`, `MultipleSine.shiftedLineIntegral_congr`:
  tilted shifted-line contour integral and linearity API
- `MultipleSine.multiSineKernel`, `MultipleSine.multiSineKernel_def`,
  `MultipleSine.multiSineKernel_zero_rank`, `MultipleSine.poleHeight`,
  `MultipleSine.poleHeight_def`, `MultipleSine.poleHeight_pos`, `MultipleSine.canonicalTilt`,
  `MultipleSine.canonicalTilt_def`, `MultipleSine.canonicalTilt_mem_Ioo`,
  `MultipleSine.cos_canonicalTilt_pos`, `MultipleSine.re_div_mul_exp_canonicalTilt`,
  `MultipleSine.re_div_sub_one_mul_exp_canonicalTilt`:
  multiple-sine kernel, pole height, and canonical tilt angle
- `MultipleSine.exp_mul_line_eq_one_iff_im`, `MultipleSine.exp_mul_line_ne_one`,
  `MultipleSine.exists_pos_lower_bound_exp_sub_one_compact`,
  `MultipleSine.exists_exp_decay_multiSineKernel_compact`:
  pole geometry and compact uniform exponential decay bounds
- `MultipleSine.integrable_multiSineKernel_line`,
  `MultipleSine.shiftedLineIntegral_multiSineKernel_eq_of_lt`,
  `MultipleSine.shiftedLineIntegral_multiSineKernel_eq_of_height`,
  `MultipleSine.shiftedLineIntegral_multiSineKernel_tilt_invariance`:
  integrability, height independence, and tilt invariance
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace MultipleSine
/-! ### Shifted Tilted-Line Contour Integral -/

/-- The contour integral of `f : ℂ → ℂ` along the tilted shifted horizontal line
`s(r) = exp (φ * I) * (r + δ * I)` (`r ∈ ℝ`), oriented in the direction `exp (φ * I)`. -/
@[expose] noncomputable def shiftedLineIntegral (f : ℂ → ℂ) (φ δ : ℝ) : ℂ :=
  ∫ r : ℝ, f (Complex.exp (φ * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I)) *
    Complex.exp (φ * Complex.I)

/-- Definitional unfolding of `MultipleSine.shiftedLineIntegral`. -/
theorem shiftedLineIntegral_def (f : ℂ → ℂ) (φ δ : ℝ) :
    shiftedLineIntegral f φ δ =
      ∫ r : ℝ, f (Complex.exp (φ * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I)) *
        Complex.exp (φ * Complex.I) := rfl

/-- Additivity of `MultipleSine.shiftedLineIntegral`. -/
theorem shiftedLineIntegral_add {f g : ℂ → ℂ} {φ δ : ℝ}
    (hf : Integrable (fun r : ℝ ↦
      f (Complex.exp (φ * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I))) volume)
    (hg : Integrable (fun r : ℝ ↦
      g (Complex.exp (φ * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I))) volume) :
    shiftedLineIntegral (fun s ↦ f s + g s) φ δ =
      shiftedLineIntegral f φ δ + shiftedLineIntegral g φ δ := by
  simp only [shiftedLineIntegral_def, add_mul]; exact integral_add (hf.mul_const _) (hg.mul_const _)

/-- Subtraction linearity of `MultipleSine.shiftedLineIntegral`. -/
theorem shiftedLineIntegral_sub {f g : ℂ → ℂ} {φ δ : ℝ}
    (hf : Integrable (fun r : ℝ ↦
      f (Complex.exp (φ * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I))) volume)
    (hg : Integrable (fun r : ℝ ↦
      g (Complex.exp (φ * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I))) volume) :
    shiftedLineIntegral (fun s ↦ f s - g s) φ δ =
      shiftedLineIntegral f φ δ - shiftedLineIntegral g φ δ := by
  simp only [shiftedLineIntegral_def, sub_mul]; exact integral_sub (hf.mul_const _) (hg.mul_const _)

/-- Scalar multiplication linearity of `MultipleSine.shiftedLineIntegral`. -/
theorem shiftedLineIntegral_smul (c : ℂ) (f : ℂ → ℂ) (φ δ : ℝ) :
    shiftedLineIntegral (fun s ↦ c * f s) φ δ = c * shiftedLineIntegral f φ δ := by
  simp only [shiftedLineIntegral_def, mul_assoc]; exact integral_const_mul c _

/-- Zero integrand gives zero `MultipleSine.shiftedLineIntegral`. -/
@[simp]
theorem shiftedLineIntegral_zero (φ δ : ℝ) :
    shiftedLineIntegral (fun _ ↦ 0) φ δ = 0 := by
  simp [shiftedLineIntegral_def]

/-- Negation linearity of `MultipleSine.shiftedLineIntegral`. -/
@[simp]
theorem shiftedLineIntegral_neg (f : ℂ → ℂ) (φ δ : ℝ) :
    shiftedLineIntegral (fun s ↦ -f s) φ δ = -shiftedLineIntegral f φ δ := by
  simp only [shiftedLineIntegral_def, neg_mul]; exact integral_neg _

/-- Congruence of `MultipleSine.shiftedLineIntegral` for functions agreeing along the line. -/
theorem shiftedLineIntegral_congr {f g : ℂ → ℂ} {φ δ : ℝ}
    (h : ∀ r : ℝ, f (Complex.exp (φ * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I)) =
      g (Complex.exp (φ * Complex.I) * ((r : ℂ) + (δ : ℂ) * Complex.I))) :
    shiftedLineIntegral f φ δ = shiftedLineIntegral g φ δ := by
  simp only [shiftedLineIntegral_def]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp only; rw [h r])

/-! ### Multiple-Sine Kernel, Pole Height, and Canonical Tilt -/

/-- The multiple-sine contour kernel
`s ↦ exp (z * s) / ((∏ i, (exp (ω i * s) - 1)) * s)`. -/
@[expose] noncomputable def multiSineKernel {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (z * s) / ((∏ i : Fin r, (Complex.exp (ω i * s) - 1)) * s)

/-- Definitional unfolding of `MultipleSine.multiSineKernel`. -/
theorem multiSineKernel_def {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (s : ℂ) :
    multiSineKernel z ω s =
      Complex.exp (z * s) / ((∏ i : Fin r, (Complex.exp (ω i * s) - 1)) * s) := rfl

/-- At rank zero, `MultipleSine.multiSineKernel` simplifies to `exp (z * s) / s`. -/
@[simp]
theorem multiSineKernel_zero_rank (z : ℂ) (ω : Fin 0 → ℂ) (s : ℂ) :
    multiSineKernel z ω s = Complex.exp (z * s) / s := by
  simp [multiSineKernel_def]

/-- The vertical distance in the rotated coordinate `w = exp (-φ * I) * s` between consecutive
poles `s_k = 2 * π * I * k / ω` of `(exp (ω * s) - 1)⁻¹`. -/
@[expose] noncomputable def poleHeight (ω : ℂ) (φ : ℝ) : ℝ :=
  2 * Real.pi * (ω * Complex.exp (φ * Complex.I)).re / ‖ω‖ ^ 2

/-- Definitional unfolding of `MultipleSine.poleHeight`. -/
theorem poleHeight_def (ω : ℂ) (φ : ℝ) :
    poleHeight ω φ = 2 * Real.pi * (ω * Complex.exp (φ * Complex.I)).re / ‖ω‖ ^ 2 := rfl

/-- Positivity of `MultipleSine.poleHeight` whenever `0 < (ω * exp (φ * I)).re`. -/
theorem poleHeight_pos {ω : ℂ} {φ : ℝ} (hω : 0 < (ω * Complex.exp (φ * Complex.I)).re) :
    0 < poleHeight ω φ := by
  have hω_ne : ω ≠ 0 := by intro h0; subst h0; simp at hω
  rw [poleHeight_def]
  exact div_pos (mul_pos Real.two_pi_pos hω) (sq_pos_of_pos (norm_pos_iff.mpr hω_ne))

/-- The canonical tilt angle `arctan (((z / ω₂).re - 1 / 2) / (z / ω₂).im)` centering
`z / ω₂` symmetrically inside the strip `(0, 1)` after rotation by `exp (φ * I)`. -/
@[expose] noncomputable def canonicalTilt (z ω₂ : ℂ) : ℝ :=
  Real.arctan (((z / ω₂).re - 1 / 2) / (z / ω₂).im)

/-- Definitional unfolding of `MultipleSine.canonicalTilt`. -/
theorem canonicalTilt_def (z ω₂ : ℂ) :
    canonicalTilt z ω₂ = Real.arctan (((z / ω₂).re - 1 / 2) / (z / ω₂).im) := rfl

/-- `MultipleSine.canonicalTilt` always lies in the open interval `(-π / 2, π / 2)`. -/
theorem canonicalTilt_mem_Ioo (z ω₂ : ℂ) :
    canonicalTilt z ω₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- The cosine of `MultipleSine.canonicalTilt` is strictly positive. -/
theorem cos_canonicalTilt_pos (z ω₂ : ℂ) : 0 < Real.cos (canonicalTilt z ω₂) :=
  Real.cos_pos_of_mem_Ioo (canonicalTilt_mem_Ioo z ω₂)

/-- Real part of `(z / ω₂) * exp (canonicalTilt z ω₂ * I)` when `0 < (z / ω₂).im`. -/
theorem re_div_mul_exp_canonicalTilt {z ω₂ : ℂ} (him : 0 < (z / ω₂).im) :
    ((z / ω₂) * Complex.exp ((canonicalTilt z ω₂ : ℂ) * Complex.I)).re =
      Real.cos (canonicalTilt z ω₂) / 2 := by
  set φ : ℝ := canonicalTilt z ω₂
  have hcos : 0 < Real.cos φ := cos_canonicalTilt_pos z ω₂
  have hsin : Real.sin φ = Real.cos φ * (((z / ω₂).re - 1 / 2) / (z / ω₂).im) := by
    have htan : Real.tan φ = ((z / ω₂).re - 1 / 2) / (z / ω₂).im := by
      dsimp only [φ]; rw [canonicalTilt_def, Real.tan_arctan]
    rw [← htan, Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (φ : ℂ)
  rw [hexp]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
  rw [hsin]; field_simp [him.ne']; ring

/-- Real part of `(z / ω₂ - 1) * exp (canonicalTilt z ω₂ * I)` when `0 < (z / ω₂).im`. -/
theorem re_div_sub_one_mul_exp_canonicalTilt {z ω₂ : ℂ} (him : 0 < (z / ω₂).im) :
    (((z / ω₂) - 1) * Complex.exp ((canonicalTilt z ω₂ : ℂ) * Complex.I)).re =
      -(Real.cos (canonicalTilt z ω₂) / 2) := by
  rw [sub_mul, one_mul, Complex.sub_re, re_div_mul_exp_canonicalTilt him,
    show (Complex.exp ((canonicalTilt z ω₂ : ℂ) * Complex.I)).re =
      Real.cos (canonicalTilt z ω₂) by simp]
  ring

/-! ### Pole Geometry, Uniform Decay, Integrability, and Contour Deformation -/

private lemma re_mul_line (a : ℂ) (φ x y : ℝ) :
    (a * (Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I))).re =
      (a * Complex.exp ((φ : ℂ) * Complex.I)).re * x -
      (a * Complex.exp ((φ : ℂ) * Complex.I)).im * y := by
  rw [← mul_assoc]; simp [Complex.mul_re]

private lemma norm_mul_exp_I (a : ℂ) (φ : ℝ) :
    ‖a * Complex.exp ((φ : ℂ) * Complex.I)‖ = ‖a‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Characterization of solutions of `exp (ω * exp (φ * I) * w) = 1` in terms of `poleHeight`. -/
theorem exp_mul_line_eq_one_iff_im {ω : ℂ} {φ : ℝ}
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re) {w : ℂ}
    (h0 : Complex.exp (ω * (Complex.exp ((φ : ℂ) * Complex.I) * w)) = 1) :
    ∃ k : ℤ, w = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) /
        (ω * Complex.exp ((φ : ℂ) * Complex.I)) ∧
      w.im = (k : ℝ) * poleHeight ω φ := by
  rw [Complex.exp_eq_one_iff] at h0
  obtain ⟨k, hk⟩ := h0
  set α : ℂ := ω * Complex.exp ((φ : ℂ) * Complex.I)
  have hα_ne : α ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, Complex.zero_re] at hω)
  have hw : w = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / α := by
    rw [← show α * w = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by simpa [α, mul_assoc] using hk,
      mul_div_cancel_left₀ w hα_ne]
  refine ⟨k, hw, ?_⟩
  rw [hw, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, Complex.normSq_eq_norm_sq, Complex.re_ofNat, Complex.im_ofNat]
  rw [norm_mul_exp_I, poleHeight_def]; ring

/-- Nonvanishing of `exp (ω * exp (φ * I) * w) - 1` strictly below `poleHeight ω φ`. -/
theorem exp_mul_line_ne_one {ω : ℂ} {φ : ℝ}
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re) {w : ℂ}
    (hy0 : 0 < w.im) (hy1 : w.im < poleHeight ω φ) :
    Complex.exp (ω * (Complex.exp ((φ : ℂ) * Complex.I) * w)) - 1 ≠ 0 := by
  intro h0
  obtain ⟨k, _, him⟩ := exp_mul_line_eq_one_iff_im hω (sub_eq_zero.mp h0)
  have hph : 0 < poleHeight ω φ := poleHeight_pos hω
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith)
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
  omega

/-- Uniform positive lower bound on `‖exp (ω * s) - 1‖` over compact pole-avoiding `(φ, δ)`-sets. -/
theorem exists_pos_lower_bound_exp_sub_one_compact {ω : ℂ} {S : Set (ℝ × ℝ)}
    (hS_c : IsCompact S) (hS_ne : S.Nonempty)
    (hS_re : ∀ p ∈ S, 0 < (ω * Complex.exp ((p.1 : ℂ) * Complex.I)).re)
    (hS_av : ∀ p ∈ S, ∀ x : ℝ,
      Complex.exp (ω * (Complex.exp ((p.1 : ℂ) * Complex.I) *
        ((x : ℂ) + (p.2 : ℂ) * Complex.I))) - 1 ≠ 0) :
    ∃ c > 0, ∀ p ∈ S, ∀ x : ℝ,
      c * max 1 (Real.exp ((ω * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) ≤
        ‖Complex.exp (ω * (Complex.exp ((p.1 : ℂ) * Complex.I) *
          ((x : ℂ) + (p.2 : ℂ) * Complex.I))) - 1‖ := by
  obtain ⟨p₁, hp₁S, hp₁min⟩ := hS_c.exists_isMinOn hS_ne
    (show Continuous fun p : ℝ × ℝ ↦ (ω * Complex.exp ((p.1 : ℂ) * Complex.I)).re by
      fun_prop).continuousOn
  obtain ⟨p₂, hp₂S, hp₂max⟩ := hS_c.exists_isMaxOn hS_ne
    (show Continuous fun p : ℝ × ℝ ↦ (ω * Complex.exp ((p.1 : ℂ) * Complex.I)).re by
      fun_prop).continuousOn
  obtain ⟨p₃, hp₃S, hp₃max⟩ := hS_c.exists_isMaxOn hS_ne
    (show Continuous fun p : ℝ × ℝ ↦ |p.2| by fun_prop).continuousOn
  set a_min : ℝ := (ω * Complex.exp ((p₁.1 : ℂ) * Complex.I)).re
  set a_max : ℝ := (ω * Complex.exp ((p₂.1 : ℂ) * Complex.I)).re
  set Y : ℝ := |p₃.2|
  have ha_min : 0 < a_min := hS_re p₁ hp₁S
  have ha_max : 0 < a_max := hS_re p₂ hp₂S
  set M : ℝ := (‖ω‖ * Y + 1) / a_min
  have hM_pos : 0 < M := by positivity
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    ‖Complex.exp (ω * (Complex.exp ((q.1.1 : ℂ) * Complex.I) *
      ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))) - 1‖
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hM_mem : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, by linarith⟩
  obtain ⟨q₀, hq₀K, hq₀min⟩ := (hS_c.prod isCompact_Icc).exists_isMinOn
    (hS_ne.prod ⟨(0 : ℝ), hM_mem⟩) hg_cont.continuousOn
  have hq₀_pos : 0 < g q₀ := norm_pos_iff.mpr (hS_av q₀.1 hq₀K.1 q₀.2)
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  set B_tail : ℝ := Real.exp (-‖ω‖ * Y) * (1 - Real.exp (-1))
  set c : ℝ := min (g q₀ / Real.exp (a_max * M)) (min (1 - Real.exp (-1)) B_tail)
  have hc_pos : 0 < c := lt_min (div_pos hq₀_pos (Real.exp_pos _)) (lt_min h1e (by positivity))
  refine ⟨c, hc_pos, fun p hp x ↦ ?_⟩
  set α : ℂ := ω * Complex.exp ((p.1 : ℂ) * Complex.I)
  have hα_ge : a_min ≤ α.re := hp₁min hp
  have hα_le : α.re ≤ a_max := hp₂max hp
  have him_abs : |α.im * p.2| ≤ ‖ω‖ * Y := by
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_im_le_norm α).trans_eq (norm_mul_exp_I ω p.1))
      (hp₃max hp) (abs_nonneg _) (norm_nonneg _)
  have him_ub : α.im * p.2 ≤ ‖ω‖ * Y := (le_abs_self _).trans him_abs
  have him_lb : -(‖ω‖ * Y) ≤ α.im * p.2 := by linarith [(neg_le_abs _).trans him_abs]
  set u : ℂ := ω * (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))
  have hu_re : u.re = α.re * x - α.im * p.2 := re_mul_line ω p.1 x p.2
  have haM : a_min * M = ‖ω‖ * Y + 1 := mul_div_cancel₀ _ ha_min.ne'
  by_cases hxr : M < x
  · have hre1 : 1 ≤ u.re := by rw [hu_re]; nlinarith
    have hlow : Real.exp u.re - 1 ≤ ‖Complex.exp u - 1‖ := by
      have := norm_sub_norm_le (Complex.exp u) 1; rw [Complex.norm_exp, norm_one] at this; linarith
    rw [max_eq_right (Real.one_le_exp (by nlinarith))]
    have hfac : Real.exp u.re * (1 - Real.exp (-1)) ≤ Real.exp u.re - 1 := by
      have hsub : Real.exp u.re * Real.exp (-u.re) ≤ Real.exp u.re * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hsub; linarith
    have hexp : Real.exp (-‖ω‖ * Y) * Real.exp (α.re * x) ≤ Real.exp u.re := by
      rw [← Real.exp_add, hu_re]; exact Real.exp_le_exp.mpr (by linarith)
    calc c * Real.exp (α.re * x)
        ≤ B_tail * Real.exp (α.re * x) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
            (Real.exp_pos _).le
      _ = (Real.exp (-‖ω‖ * Y) * Real.exp (α.re * x)) * (1 - Real.exp (-1)) := by
          dsimp only [B_tail]; ring
      _ ≤ Real.exp u.re * (1 - Real.exp (-1)) := mul_le_mul_of_nonneg_right hexp h1e.le
      _ ≤ Real.exp u.re - 1 := hfac
      _ ≤ ‖Complex.exp u - 1‖ := hlow
  · by_cases hxl : x < -M
    · have hre_le : u.re ≤ -1 := by rw [hu_re]; nlinarith
      have hlow : 1 - Real.exp u.re ≤ ‖Complex.exp u - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (Complex.exp u)
        rw [norm_sub_rev, Complex.norm_exp, norm_one] at this; linarith
      rw [max_eq_left (Real.exp_le_one_iff.mpr (by nlinarith)), mul_one]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans ((by
        linarith [Real.exp_le_exp.mpr hre_le] : 1 - Real.exp (-1) ≤ 1 - Real.exp u.re).trans hlow)
    · push Not at hxr hxl
      have hmax_le : max 1 (Real.exp (α.re * x)) ≤ Real.exp (a_max * M) := by
        refine max_le (Real.one_le_exp (by positivity)) (Real.exp_le_exp.mpr ?_)
        by_cases hx0 : 0 ≤ x <;> nlinarith
      calc c * max 1 (Real.exp (α.re * x))
          ≤ (g q₀ / Real.exp (a_max * M)) * Real.exp (a_max * M) :=
            mul_le_mul (min_le_left _ _) hmax_le (by positivity)
              (div_nonneg hq₀_pos.le (Real.exp_pos _).le)
        _ = g q₀ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
        _ ≤ g (p, x) := hq₀min ⟨hp, ⟨hxl, hxr⟩⟩

/-- Uniform exponential decay of `multiSineKernel` along tilted lines over compact `(φ, δ)`-sets. -/
theorem exists_exp_decay_multiSineKernel_compact {r : ℕ} {z : ℂ} {ω : Fin r → ℂ}
    {S : Set (ℝ × ℝ)} (hS_c : IsCompact S) (hS_ne : S.Nonempty)
    (hS_ω : ∀ p ∈ S, ∀ i, 0 < (ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re)
    (hS_z0 : ∀ p ∈ S, 0 < (z * Complex.exp ((p.1 : ℂ) * Complex.I)).re)
    (hS_z1 : ∀ p ∈ S, (z * Complex.exp ((p.1 : ℂ) * Complex.I)).re <
      ∑ i, (ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re)
    (hS_y0 : ∀ p ∈ S, 0 < p.2)
    (hS_y1 : ∀ p ∈ S, ∀ i, p.2 < poleHeight (ω i) p.1) :
    ∃ C > 0, ∃ η > 0, ∃ c : Fin r → ℝ, (∀ i, 0 < c i) ∧
      (∀ i, ∀ p ∈ S, ∀ x : ℝ,
        c i * max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) ≤
          ‖Complex.exp (ω i * (Complex.exp ((p.1 : ℂ) * Complex.I) *
            ((x : ℂ) + (p.2 : ℂ) * Complex.I))) - 1‖) ∧
      ∀ p ∈ S, ∀ x : ℝ,
        ‖multiSineKernel z ω
            (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))‖ ≤
          C * Real.exp (-η * |x|) := by
  have hlow : ∀ i : Fin r, ∃ c > 0, ∀ p ∈ S, ∀ x : ℝ,
      c * max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) ≤
        ‖Complex.exp (ω i * (Complex.exp ((p.1 : ℂ) * Complex.I) *
          ((x : ℂ) + (p.2 : ℂ) * Complex.I))) - 1‖ := fun i ↦
    exists_pos_lower_bound_exp_sub_one_compact hS_c hS_ne (fun p hp ↦ hS_ω p hp i)
      (fun p hp x ↦ exp_mul_line_ne_one (hS_ω p hp i) (by simpa using hS_y0 p hp)
        (by simpa using hS_y1 p hp i))
  choose c hc_pos hc_bound using hlow
  let gapFun : ℝ × ℝ → ℝ := fun p ↦ min (z * Complex.exp ((p.1 : ℂ) * Complex.I)).re
      ((∑ i, (ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re) -
        (z * Complex.exp ((p.1 : ℂ) * Complex.I)).re)
  have hgap_cont : Continuous gapFun := by
    have hsum : Continuous fun p : ℝ × ℝ ↦ ∑ i, (ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re := by
      fun_prop
    exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (z * Complex.exp ((p.1 : ℂ) * Complex.I)).re).min (hsum.sub (by fun_prop))
  obtain ⟨pg, hpgS, hpg_min⟩ := hS_c.exists_isMinOn hS_ne hgap_cont.continuousOn
  set η : ℝ := gapFun pg
  have hη_pos : 0 < η := lt_min (hS_z0 pg hpgS) (sub_pos.mpr (hS_z1 pg hpgS))
  obtain ⟨py₁, hpy₁S, hpy₁_min⟩ := hS_c.exists_isMinOn hS_ne continuous_snd.continuousOn
  obtain ⟨py₂, _, hpy₂_max⟩ := hS_c.exists_isMaxOn hS_ne continuous_snd.abs.continuousOn
  set y_min : ℝ := py₁.2
  have hy_min_pos : 0 < y_min := hS_y0 py₁ hpy₁S
  set Y : ℝ := |py₂.2|
  set P : ℝ := ∏ i : Fin r, c i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ hc_pos i
  set C : ℝ := Real.exp (‖z‖ * Y) / (P * y_min)
  refine ⟨C, by positivity, η, hη_pos, c, hc_pos, hc_bound, fun p hp x ↦ ?_⟩
  set s : ℂ := Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I)
  rw [multiSineKernel_def, norm_div, norm_mul, Complex.norm_exp, norm_prod]
  have hs_ge : y_min ≤ ‖s‖ := by
    have hsn : ‖s‖ = ‖(x : ℂ) + (p.2 : ℂ) * Complex.I‖ := by
      dsimp only [s]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hsn]
    calc y_min ≤ p.2 := hpy₁_min hp
      _ ≤ |p.2| := le_abs_self _
      _ = |((x : ℂ) + (p.2 : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖(x : ℂ) + (p.2 : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  have hprod_ge :
      P * ∏ i : Fin r, max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) ≤
      ∏ i : Fin r, ‖Complex.exp (ω i * s) - 1‖ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (hc_pos i).le (le_trans zero_le_one (le_max_left _ _)))
      (fun i _ ↦ hc_bound i p hp x)
  have hnum_le : Real.exp (z * s).re ≤
      Real.exp (‖z‖ * Y) * Real.exp ((z * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x) := by
    rw [re_mul_line z p.1 x p.2, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -((z * Complex.exp ((p.1 : ℂ) * Complex.I)).im * p.2) ≤
        |(z * Complex.exp ((p.1 : ℂ) * Complex.I)).im * p.2| := neg_le_abs _
    rw [abs_mul] at h1
    have h2 : |(z * Complex.exp ((p.1 : ℂ) * Complex.I)).im| * |p.2| ≤ ‖z‖ * Y :=
      mul_le_mul ((Complex.abs_im_le_norm _).trans_eq (norm_mul_exp_I z p.1))
        (hpy₂_max hp) (abs_nonneg _) (norm_nonneg _)
    linarith
  have hprod_pos :
      0 < ∏ i : Fin r, max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) :=
    Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hη_p : η ≤ gapFun p := hpg_min hp
  have hexp_ratio :
      Real.exp ((z * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x) /
        (∏ i : Fin r, max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x))) ≤
      Real.exp (-η * |x|) := by
    rw [div_le_iff₀ hprod_pos]
    by_cases hx : 0 ≤ x
    · have hge_exp : Real.exp ((∑ i, (ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re) * x) ≤
          ∏ i : Fin r, max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) := by
        rw [Finset.sum_mul, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ le_max_right _ _
      calc Real.exp ((z * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)
          = Real.exp (-((∑ i, (ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re) -
              (z * Complex.exp ((p.1 : ℂ) * Complex.I)).re) * x) *
            Real.exp ((∑ i, (ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re) * x) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-η * |x|) *
            Real.exp ((∑ i, (ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re) * x) := by
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            rw [abs_of_nonneg hx]; nlinarith [hη_p.trans (min_le_right _ _)]
        _ ≤ Real.exp (-η * |x|) *
            ∏ i : Fin r, max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) :=
            mul_le_mul_of_nonneg_left hge_exp (Real.exp_pos _).le
    · push Not at hx
      have hge_one : (1 : ℝ) ≤
          ∏ i : Fin r, max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) := by
        simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin r)))
          (f := fun _ ↦ (1 : ℝ))
          (g := fun i ↦ max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)))
          (fun _ _ ↦ zero_le_one) (fun i _ ↦ le_max_left _ _)
      calc Real.exp ((z * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)
          ≤ Real.exp (-η * |x|) := by
            refine Real.exp_le_exp.mpr ?_; rw [abs_of_neg hx]
            nlinarith [hη_p.trans (min_le_left _ _)]
        _ = Real.exp (-η * |x|) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-η * |x|) *
            ∏ i : Fin r, max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) :=
            mul_le_mul_of_nonneg_left hge_one (Real.exp_pos _).le
  calc Real.exp (z * s).re / ((∏ i : Fin r, ‖Complex.exp (ω i * s) - 1‖) * ‖s‖)
      ≤ (Real.exp (‖z‖ * Y) * Real.exp ((z * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)) /
        (P * (∏ i : Fin r,
          max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x))) * y_min) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos (mul_pos hP_pos hprod_pos) hy_min_pos)
          (mul_le_mul hprod_ge hs_ge hy_min_pos.le (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
    _ = C * (Real.exp ((z * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x) /
        (∏ i : Fin r,
          max 1 (Real.exp ((ω i * Complex.exp ((p.1 : ℂ) * Complex.I)).re * x)))) := by
        dsimp only [C]; ring
    _ ≤ C * Real.exp (-η * |x|) := mul_le_mul_of_nonneg_left hexp_ratio (by positivity)

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ Real.exp (-η * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-η * |x|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-η * |x|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic hη 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

private lemma integrable_pow_mul_exp_neg_abs {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (|x| + 1) ^ m * Real.exp (-η * |x|)) volume := by
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-(η / 2) * |x|)) volume :=
    integrable_exp_neg_mul_abs (half_pos hη)
  set K : ℝ := ((m.factorial : ℝ) * (2 / η) ^ m) * Real.exp (η / 2)
  have hcont : Continuous (fun x : ℝ ↦ (|x| + 1) ^ m * Real.exp (-η * |x|)) := by fun_prop
  refine (h0.const_mul K).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ (η / 2) * (|x| + 1) := by positivity
  have hpow : ((η / 2) * (|x| + 1)) ^ m / (m.factorial : ℝ) ≤ Real.exp ((η / 2) * (|x| + 1)) :=
    Real.pow_div_factorial_le_exp _ hnn m
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hbd : (|x| + 1) ^ m ≤
      (m.factorial : ℝ) * (2 / η) ^ m * Real.exp ((η / 2) * (|x| + 1)) := by
    have hmul : ((η / 2) * (|x| + 1)) ^ m ≤
        (m.factorial : ℝ) * Real.exp ((η / 2) * (|x| + 1)) :=
      ((div_le_iff₀ hfac).mp hpow).trans_eq (mul_comm _ _)
    rw [mul_pow] at hmul
    have hinv : (2 / η) ^ m * (η / 2) ^ m = 1 := by
      rw [← mul_pow]; field_simp [hη.ne']; simp
    calc (|x| + 1) ^ m = ((2 / η) ^ m * (η / 2) ^ m) * (|x| + 1) ^ m := by rw [hinv, one_mul]
      _ = (2 / η) ^ m * ((η / 2) ^ m * (|x| + 1) ^ m) := by ring
      _ ≤ (2 / η) ^ m * ((m.factorial : ℝ) * Real.exp ((η / 2) * (|x| + 1))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (m.factorial : ℝ) * (2 / η) ^ m * Real.exp ((η / 2) * (|x| + 1)) := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (|x| + 1) ^ m * Real.exp (-η * |x|)
      ≤ ((m.factorial : ℝ) * (2 / η) ^ m * Real.exp ((η / 2) * (|x| + 1))) *
          Real.exp (-η * |x|) := mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    _ = K * Real.exp (-(η / 2) * |x|) := by
        dsimp only [K]
        rw [mul_assoc _ _ (Real.exp (-η * |x|)), mul_assoc _ (Real.exp _) (Real.exp _),
          ← Real.exp_add, show η / 2 * (|x| + 1) + -η * |x| = η / 2 + -(η / 2) * |x| by ring,
          Real.exp_add]

private lemma differentiableAt_multiSineKernel {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) {s : ℂ}
    (hs : s ≠ 0) (hfac : ∀ i : Fin r, Complex.exp (ω i * s) - 1 ≠ 0) :
    HasDerivAt (multiSineKernel z ω)
      (multiSineKernel z ω s *
        (z - s⁻¹ - ∑ i : Fin r, ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1))) s := by
  have hprod_ne : (∏ i : Fin r, (Complex.exp (ω i * s) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac i
  have hprod_d : HasDerivAt (fun u : ℂ ↦ ∏ i : Fin r, (Complex.exp (ω i * u) - 1))
      (∑ i : Fin r, (∏ j ∈ Finset.univ.erase i, (Complex.exp (ω j * s) - 1)) •
        (Complex.exp (ω i * s) * ω i)) s :=
    HasDerivAt.fun_finsetProd fun i _ ↦ by
      have h1 : HasDerivAt (fun u : ℂ ↦ ω i * u) (ω i) s := by
        simpa using (hasDerivAt_id s).const_mul (ω i)
      exact ((Complex.hasDerivAt_exp (ω i * s)).comp s h1).sub_const 1
  have hprod_d' : HasDerivAt (fun u : ℂ ↦ ∏ i : Fin r, (Complex.exp (ω i * u) - 1))
      ((∏ j : Fin r, (Complex.exp (ω j * s) - 1)) *
        ∑ i : Fin r, ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)) s := by
    refine hprod_d.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : (∏ j : Fin r, (Complex.exp (ω j * s) - 1)) =
        (Complex.exp (ω i * s) - 1) * ∏ j ∈ Finset.univ.erase i, (Complex.exp (ω j * s) - 1) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    rw [hsplit, smul_eq_mul]
    calc (∏ j ∈ Finset.univ.erase i, (Complex.exp (ω j * s) - 1)) *
            (Complex.exp (ω i * s) * ω i)
        = (Complex.exp (ω i * s) - 1) *
            ((∏ j ∈ Finset.univ.erase i, (Complex.exp (ω j * s) - 1)) *
              (ω i * Complex.exp (ω i * s))) / (Complex.exp (ω i * s) - 1) := by
            rw [mul_div_cancel_left₀ _ (hfac i)]; ring
      _ = (Complex.exp (ω i * s) - 1) *
            (∏ j ∈ Finset.univ.erase i, (Complex.exp (ω j * s) - 1)) *
            (ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)) := by ring
  have hden_d : HasDerivAt (fun u : ℂ ↦ (∏ i : Fin r, (Complex.exp (ω i * u) - 1)) * u)
      (((∏ j : Fin r, (Complex.exp (ω j * s) - 1)) *
          ∑ i : Fin r, ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)) * s +
        (∏ i : Fin r, (Complex.exp (ω i * s) - 1)) * 1) s :=
    hprod_d'.mul (hasDerivAt_id s)
  have hnum_d : HasDerivAt (fun u : ℂ ↦ Complex.exp (z * u)) (Complex.exp (z * s) * z) s := by
    have h1 : HasDerivAt (fun u : ℂ ↦ z * u) z s := by simpa using (hasDerivAt_id s).const_mul z
    exact (Complex.hasDerivAt_exp (z * s)).comp s h1
  refine (hnum_d.div hden_d (mul_ne_zero hprod_ne hs)).congr_deriv ?_
  rw [multiSineKernel_def]; field_simp [hprod_ne, hs]; ring

/-- Integrability of `MultipleSine.multiSineKernel z ω` along the shifted tilted line
`r ↦ exp (φ * I) * (r + δ * I)` inside the pole-free convergence strip. -/
theorem integrable_multiSineKernel_line {r : ℕ} {z : ℂ} {ω : Fin r → ℂ} {φ δ : ℝ}
    (hω : ∀ i, 0 < (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      ∑ i, (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : ∀ i, δ < poleHeight (ω i) φ) :
    Integrable (fun x : ℝ ↦
      multiSineKernel z ω
        (Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)))
      volume := by
  obtain ⟨C, _, η, hη, _, _, _, hbound⟩ := exists_exp_decay_multiSineKernel_compact (z := z)
    (ω := ω) (S := {(φ, δ)}) isCompact_singleton (singleton_nonempty _)
    (fun p hp ↦ by rcases hp with rfl; exact hω) (fun p hp ↦ by rcases hp with rfl; exact hz0)
    (fun p hp ↦ by rcases hp with rfl; exact hz1) (fun p hp ↦ by rcases hp with rfl; exact hδ0)
    (fun p hp ↦ by rcases hp with rfl; exact hδ1)
  have hcont : Continuous (fun x : ℝ ↦
      multiSineKernel z ω
        (Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I))) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hs : Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) fun h0 ↦ by
        have him := congrArg Complex.im h0; simp at him; linarith
    have hK := (differentiableAt_multiSineKernel z ω hs fun i ↦
      exp_mul_line_ne_one (hω i) (by simpa using hδ0) (by simpa using hδ1 i)).continuousAt
    have hline : ContinuousAt (fun t : ℝ ↦
        Complex.exp ((φ : ℂ) * Complex.I) * ((t : ℂ) + (δ : ℂ) * Complex.I)) x := by fun_prop
    exact ContinuousAt.comp (g := multiSineKernel z ω) hK hline
  exact ((integrable_exp_neg_mul_abs hη).const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hbound (φ, δ) rfl x)

/-- Height independence of `MultipleSine.shiftedLineIntegral (multiSineKernel z ω) φ δ`:
any two heights `0 < δ₁ ≤ δ₂` strictly below every `poleHeight (ω i) φ` yield the same
contour integral. -/
theorem shiftedLineIntegral_multiSineKernel_eq_of_lt {r : ℕ} {z : ℂ} {ω : Fin r → ℂ}
    {φ δ₁ δ₂ : ℝ}
    (hω : ∀ i, 0 < (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      ∑ i, (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) (hδ₂ : ∀ i, δ₂ < poleHeight (ω i) φ) :
    shiftedLineIntegral (multiSineKernel z ω) φ δ₁ =
      shiftedLineIntegral (multiSineKernel z ω) φ δ₂ := by
  let F : ℂ → ℂ := fun w ↦
    multiSineKernel z ω (Complex.exp ((φ : ℂ) * Complex.I) * w) * Complex.exp ((φ : ℂ) * Complex.I)
  obtain ⟨C, _, η, hη, _, _, _, hbound⟩ := exists_exp_decay_multiSineKernel_compact (z := z)
    (ω := ω) (S := {φ} ×ˢ Icc δ₁ δ₂) (isCompact_singleton.prod isCompact_Icc)
    ⟨(φ, δ₁), rfl, le_rfl, hle⟩
    (fun p hp ↦ by rcases hp.1 with rfl; exact hω) (fun p hp ↦ by rcases hp.1 with rfl; exact hz0)
    (fun p hp ↦ by rcases hp.1 with rfl; exact hz1) (fun p hp ↦ lt_of_lt_of_le hδ₁ hp.2.1)
    (fun p hp i ↦ by rcases hp.1 with rfl; exact lt_of_le_of_lt hp.2.2 (hδ₂ i))
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | δ₁ ≤ w.im ∧ w.im ≤ δ₂} := by
    intro w hw
    have hw_ne : Complex.exp ((φ : ℂ) * Complex.I) * w ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) fun h0 ↦ by
        have him : w.im = 0 := by rw [h0, Complex.zero_im]
        linarith [hw.1]
    have hK := (differentiableAt_multiSineKernel z ω hw_ne fun i ↦
      exp_mul_line_ne_one (hω i) (lt_of_lt_of_le hδ₁ hw.1)
        (lt_of_le_of_lt hw.2 (hδ₂ i))).differentiableAt
    exact ((hK.comp w ((differentiableAt_const _).mul differentiableAt_id)).mul
      (differentiableAt_const _)).differentiableWithinAt
  have hint1 := (integrable_multiSineKernel_line hω hz0 hz1 hδ₁ fun i ↦
    lt_of_le_of_lt hle (hδ₂ i)).mul_const (Complex.exp ((φ : ℂ) * Complex.I))
  have hint2 := (integrable_multiSineKernel_line hω hz0 hz1 (lt_of_lt_of_le hδ₁ hle) hδ₂).mul_const
    (Complex.exp ((φ : ℂ) * Complex.I))
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ x in (-R)..R, F ((x : ℂ) + (δ₁ : ℂ) * Complex.I)) -
        (∫ x in (-R)..R, F ((x : ℂ) + (δ₂ : ℂ) * Complex.I)) +
        Complex.I * (∫ y in δ₁..δ₂, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in δ₁..δ₂, F ((-R : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro R _
    set z₀ : ℂ := (-R : ℂ) + (δ₁ : ℂ) * Complex.I
    set w₀ : ℂ := (R : ℂ) + (δ₂ : ℂ) * Complex.I
    have hsub : ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) ⊆ {w : ℂ | δ₁ ≤ w.im ∧ w.im ≤ δ₂} := by
      intro w hw
      have him : w.im ∈ [[z₀.im, w₀.im]] := hw.2
      rwa [show z₀.im = δ₁ by simp [z₀], show w₀.im = δ₂ by simp [w₀], Set.uIcc_of_le hle] at him
    simpa [z₀, w₀, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z₀ w₀ (hF_diff.mono hsub)
  have hside : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ y in δ₁..δ₂, F (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro σ hσ
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ (C * Real.exp (-η * R)) * (δ₂ - δ₁)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hle' : ‖∫ y in δ₁..δ₂, F (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (C * Real.exp (-η * R)) * |δ₂ - δ₁| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        rw [Set.uIoc_of_le hle] at hy
        have hbd : ‖F (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-η * |σ * R|) := by
          dsimp only [F]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hbound (φ, y) ⟨rfl, hy.1.le, hy.2⟩ (σ * R)
        rwa [abs_mul, hσ, one_mul, abs_of_pos hR] at hbd
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hle'
    · have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (-η * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hη) tendsto_id)
      simpa using (hexp0.const_mul C).mul_const (δ₂ - δ₁)
  have ht1 := intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id
  have ht2 := intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hsr : Tendsto (fun R : ℝ ↦ Complex.I * ∫ y in δ₁..δ₂, F ((R : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by simpa using (hside 1 (by norm_num)).const_mul Complex.I
  have hsl : Tendsto (fun R : ℝ ↦ Complex.I * ∫ y in δ₁..δ₂, F ((-R : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by simpa [neg_one_mul] using (hside (-1) (by norm_num)).const_mul Complex.I
  have heq := tendsto_nhds_unique (((ht1.sub ht2).add hsr).sub hsl)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrect R hR).symm))
  simp only [add_zero, sub_zero, sub_eq_zero] at heq
  exact heq

/-- Symmetric height independence of `MultipleSine.shiftedLineIntegral (multiSineKernel z ω) φ δ`
for any two valid heights `0 < δ₁, δ₂ < min_i poleHeight (ω i) φ`. -/
theorem shiftedLineIntegral_multiSineKernel_eq_of_height {r : ℕ} {z : ℂ} {ω : Fin r → ℂ}
    {φ δ₁ δ₂ : ℝ}
    (hω : ∀ i, 0 < (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      ∑ i, (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ₁0 : 0 < δ₁) (hδ₁1 : ∀ i, δ₁ < poleHeight (ω i) φ)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : ∀ i, δ₂ < poleHeight (ω i) φ) :
    shiftedLineIntegral (multiSineKernel z ω) φ δ₁ =
      shiftedLineIntegral (multiSineKernel z ω) φ δ₂ := by
  rcases le_total δ₁ δ₂ with hle | hle
  · exact shiftedLineIntegral_multiSineKernel_eq_of_lt hω hz0 hz1 hδ₁0 hle hδ₂1
  · exact (shiftedLineIntegral_multiSineKernel_eq_of_lt hω hz0 hz1 hδ₂0 hle hδ₁1).symm

private lemma hasDerivAt_shiftedLineIntegral_multiSineKernel_zero {r : ℕ} {z : ℂ}
    {ω : Fin r → ℂ} {φ₀ δ : ℝ}
    (hω : ∀ i, 0 < (ω i * Complex.exp ((φ₀ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ₀ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ₀ : ℂ) * Complex.I)).re <
      ∑ i, (ω i * Complex.exp ((φ₀ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : ∀ i, δ < poleHeight (ω i) φ₀) :
    HasDerivAt (fun φ : ℝ ↦ shiftedLineIntegral (multiSineKernel z ω) φ δ) 0 φ₀ := by
  set U : Set ℝ :=
    {φ : ℝ | 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re ∧
      (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
        ∑ i, (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re ∧
      ∀ i : Fin r, 0 < (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re ∧ δ < poleHeight (ω i) φ}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {φ : ℝ | 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re} :=
      isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {φ : ℝ | (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
        ∑ i, (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re} := isOpen_lt (by fun_prop) (by fun_prop)
    have h3 : IsOpen (⋂ i : Fin r,
        {φ : ℝ | 0 < (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re} ∩
        {φ : ℝ | δ < poleHeight (ω i) φ}) :=
      isOpen_iInter_of_finite fun i ↦
        (isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_lt continuous_const (by
            change Continuous fun φ : ℝ ↦
              2 * Real.pi * (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re / ‖ω i‖ ^ 2
            fun_prop))
    convert (h1.inter h2).inter h3 using 1
    ext φ; simp only [U, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hU_open φ₀ ⟨hz0, hz1, fun i ↦ ⟨hω i, hδ1 i⟩⟩
  set ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hcb_U : Metric.closedBall φ₀ ε ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [ε]; linarith)).trans hball₀
  obtain ⟨CK, hCK_pos, η, hη_pos, cu, hcu_pos, hcu_bd, hK_bd⟩ :=
    exists_exp_decay_multiSineKernel_compact (z := z) (ω := ω)
      (S := Metric.closedBall φ₀ ε ×ˢ {δ}) ((isCompact_closedBall φ₀ ε).prod isCompact_singleton)
      ⟨(φ₀, δ), Metric.mem_closedBall_self hε_pos.le, rfl⟩
      (fun p hp i ↦ ((hcb_U hp.1).2.2 i).1) (fun p hp ↦ (hcb_U hp.1).1)
      (fun p hp ↦ (hcb_U hp.1).2.1) (fun p hp ↦ by rcases hp.2 with rfl; exact hδ0)
      (fun p hp i ↦ by rcases hp.2 with rfl; exact ((hcb_U hp.1).2.2 i).2)
  set C_log : ℝ := ‖z‖ + 1 / δ + ∑ i : Fin r, ‖ω i‖ * Real.exp (‖ω i‖ * |δ|) / cu i
  have hClog_nn : 0 ≤ C_log := add_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (hcu_pos i).le)
  set C : ℝ := CK * (C_log * max 1 (|δ|) + 1)
  let F : ℝ → ℝ → ℂ := fun φ x ↦
    multiSineKernel z ω (Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)) *
      Complex.exp ((φ : ℂ) * Complex.I)
  let K' : ℂ → ℂ := fun s ↦
    multiSineKernel z ω s *
      (z - s⁻¹ - ∑ i : Fin r, ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1))
  let F' : ℝ → ℝ → ℂ := fun φ x ↦
    let s : ℂ := Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)
    K' s * (Complex.I * s) * Complex.exp ((φ : ℂ) * Complex.I) +
      multiSineKernel z ω s * (Complex.I * Complex.exp ((φ : ℂ) * Complex.I))
  have hs_ne_fn : ∀ φ ∈ Metric.closedBall φ₀ ε, ∀ x : ℝ,
      Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I) ≠ 0 :=
    fun _ _ _ ↦ mul_ne_zero (Complex.exp_ne_zero _) fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
  have hfac_ne_fn : ∀ φ ∈ Metric.closedBall φ₀ ε, ∀ x : ℝ, ∀ i : Fin r,
      Complex.exp (ω i * (Complex.exp ((φ : ℂ) * Complex.I) *
        ((x : ℂ) + (δ : ℂ) * Complex.I))) - 1 ≠ 0 :=
    fun φ hφ _ i ↦ exp_mul_line_ne_one ((hcb_U hφ).2.2 i).1 (by simpa using hδ0)
      (by simpa using ((hcb_U hφ).2.2 i).2)
  have hF_diff : ∀ x : ℝ, ∀ φ ∈ Metric.ball φ₀ ε, HasDerivAt (F · x) (F' φ x) φ := by
    intro x φ hφ
    set w : ℂ := (x : ℂ) + (δ : ℂ) * Complex.I
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) φ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I φ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I
      exact ((Complex.hasDerivAt_exp ((φ : ℂ) * Complex.I)).comp φ h1).congr_deriv (by ring)
    have hs_d : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) * w)
        (Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) * w)) φ := by
      simpa [mul_assoc] using hexp_d.mul_const w
    have hK_d := differentiableAt_multiSineKernel z ω
      (hs_ne_fn φ (Metric.ball_subset_closedBall hφ) x)
      (hfac_ne_fn φ (Metric.ball_subset_closedBall hφ) x)
    exact (HasDerivAt.comp (h₂ := multiSineKernel z ω) φ hK_d hs_d).mul hexp_d
  have hF_meas : ∀ᶠ φ in 𝓝 φ₀, AEStronglyMeasurable (F φ) volume := by
    filter_upwards [Metric.ball_mem_nhds φ₀ hε_pos] with φ hφ
    have hφU := hcb_U (Metric.ball_subset_closedBall hφ)
    exact ((integrable_multiSineKernel_line (fun i ↦ (hφU.2.2 i).1) hφU.1 hφU.2.1 hδ0
      (fun i ↦ (hφU.2.2 i).2)).mul_const _).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' φ₀) volume := by
    have hcont : Continuous (F' φ₀) := continuous_iff_continuousAt.mpr fun x ↦ by
      set s₀ : ℂ := Complex.exp ((φ₀ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)
      have hs0 := hs_ne_fn φ₀ (Metric.mem_closedBall_self hε_pos.le) x
      have hf0 := hfac_ne_fn φ₀ (Metric.mem_closedBall_self hε_pos.le) x
      have hK_c := (differentiableAt_multiSineKernel z ω hs0 hf0).continuousAt
      have hK'_c : ContinuousAt K' s₀ := by
        dsimp only [K']
        refine hK_c.mul ((continuousAt_const.sub (continuousAt_inv₀ hs0)).sub ?_)
        have hsum_c : ∀ t : Finset (Fin r),
            ContinuousAt (fun s : ℂ ↦ ∑ i ∈ t, ω i * Complex.exp (ω i * s) /
              (Complex.exp (ω i * s) - 1)) s₀ := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) s₀)
          | insert a s ha ih =>
            have hterm : ContinuousAt
                (fun u : ℂ ↦ ω a * Complex.exp (ω a * u) / (Complex.exp (ω a * u) - 1)) s₀ :=
              (continuousAt_const.mul (by fun_prop)).div (by fun_prop) (hf0 a)
            exact (hterm.add ih).congr (Eventually.of_forall fun u ↦ by simp [Finset.sum_insert ha])
        exact hsum_c Finset.univ
      have hs_c : ContinuousAt (fun t : ℝ ↦
          Complex.exp ((φ₀ : ℂ) * Complex.I) * ((t : ℂ) + (δ : ℂ) * Complex.I)) x := by fun_prop
      exact (((hK'_c.comp (f := fun t : ℝ ↦
          Complex.exp ((φ₀ : ℂ) * Complex.I) * ((t : ℂ) + (δ : ℂ) * Complex.I)) hs_c).mul
          (continuousAt_const.mul hs_c)).mul continuousAt_const).add
        ((hK_c.comp (f := fun t : ℝ ↦
          Complex.exp ((φ₀ : ℂ) * Complex.I) * ((t : ℂ) + (δ : ℂ) * Complex.I)) hs_c).mul
          continuousAt_const)
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ φ ∈ Metric.ball φ₀ ε,
      ‖F' φ x‖ ≤ C * ((|x| + 1) ^ 1 * Real.exp (-η * |x|)) := by
    refine Eventually.of_forall fun x φ hφ ↦ ?_
    have hφ_cb := Metric.ball_subset_closedBall hφ
    set s : ℂ := Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)
    have hK_norm := hK_bd (φ, δ) ⟨hφ_cb, rfl⟩ x
    have hs_ge : δ ≤ ‖s‖ := by
      have hsn : ‖s‖ = ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ := by
        dsimp only [s]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hsn]
      calc δ ≤ |δ| := le_abs_self _
        _ = |((x : ℂ) + (δ : ℂ) * Complex.I).im| := by simp
        _ ≤ ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    have hlog_norm :
        ‖z - s⁻¹ - ∑ i : Fin r, ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)‖ ≤
        C_log := by
      have hinv : ‖s⁻¹‖ ≤ 1 / δ := by rw [norm_inv, one_div]; exact inv_anti₀ hδ0 hs_ge
      have hterm : ∀ i : Fin r,
          ‖ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)‖ ≤
            ‖ω i‖ * Real.exp (‖ω i‖ * |δ|) / cu i := fun i ↦ by
        rw [norm_div, norm_mul, Complex.norm_exp]
        have hlow := hcu_bd i (φ, δ) ⟨hφ_cb, rfl⟩ x
        have him : -((ω i * Complex.exp ((φ : ℂ) * Complex.I)).im * δ) ≤ ‖ω i‖ * |δ| := by
          have h1 : -((ω i * Complex.exp ((φ : ℂ) * Complex.I)).im * δ) ≤
              |(ω i * Complex.exp ((φ : ℂ) * Complex.I)).im * δ| := neg_le_abs _
          rw [abs_mul] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            ((Complex.abs_im_le_norm _).trans_eq (norm_mul_exp_I (ω i) φ)) (abs_nonneg _))
        have hnum : Real.exp (ω i * s).re ≤
            Real.exp (‖ω i‖ * |δ|) *
              max 1 (Real.exp ((ω i * Complex.exp ((φ : ℂ) * Complex.I)).re * x)) := by
          rw [re_mul_line (ω i) φ x δ,
            show (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re * x -
              (ω i * Complex.exp ((φ : ℂ) * Complex.I)).im * δ =
              -((ω i * Complex.exp ((φ : ℂ) * Complex.I)).im * δ) +
              (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re * x by ring, Real.exp_add]
          exact mul_le_mul (Real.exp_le_exp.mpr him) (le_max_right _ _)
            (Real.exp_pos _).le (Real.exp_pos _).le
        have hm_pos : 0 < max 1 (Real.exp ((ω i * Complex.exp ((φ : ℂ) * Complex.I)).re * x)) :=
          lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        calc ‖ω i‖ * Real.exp (ω i * s).re / ‖Complex.exp (ω i * s) - 1‖
            ≤ (‖ω i‖ * (Real.exp (‖ω i‖ * |δ|) *
                max 1 (Real.exp ((ω i * Complex.exp ((φ : ℂ) * Complex.I)).re * x)))) /
              (cu i * max 1 (Real.exp ((ω i * Complex.exp ((φ : ℂ) * Complex.I)).re * x))) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (norm_nonneg _))
                (mul_pos (hcu_pos i) hm_pos) hlow
          _ = ‖ω i‖ * Real.exp (‖ω i‖ * |δ|) / cu i := by field_simp [hm_pos.ne']
      calc ‖z - s⁻¹ - ∑ i : Fin r, ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)‖
          ≤ (‖z‖ + ‖s⁻¹‖) + ∑ i : Fin r,
              ‖ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
        _ ≤ (‖z‖ + 1 / δ) + ∑ i : Fin r, ‖ω i‖ * Real.exp (‖ω i‖ * |δ|) / cu i :=
            add_le_add (add_le_add_right hinv ‖z‖) (Finset.sum_le_sum fun i _ ↦ hterm i)
    have hs_le : ‖s‖ ≤ max 1 (|δ|) * (|x| + 1) := by
      have hsn : ‖s‖ = ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ := by
        dsimp only [s]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hsn]
      calc ‖(x : ℂ) + (δ : ℂ) * Complex.I‖
          ≤ |x| + |δ| := (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
        _ ≤ max 1 (|δ|) * (|x| + 1) := by
            have h1 : |x| ≤ max 1 (|δ|) * |x| := by
              nlinarith [le_max_left (1 : ℝ) (|δ|), abs_nonneg x]
            linarith [le_max_right (1 : ℝ) (|δ|)]
    dsimp only [F', K']
    rw [pow_one]
    calc ‖multiSineKernel z ω s *
            (z - s⁻¹ - ∑ i : Fin r, ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)) *
            (Complex.I * s) * Complex.exp ((φ : ℂ) * Complex.I) +
          multiSineKernel z ω s * (Complex.I * Complex.exp ((φ : ℂ) * Complex.I))‖
        ≤ ‖multiSineKernel z ω s‖ *
            ‖z - s⁻¹ - ∑ i : Fin r, ω i * Complex.exp (ω i * s) / (Complex.exp (ω i * s) - 1)‖ *
            ‖s‖ + ‖multiSineKernel z ω s‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          simp only [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
      _ ≤ (CK * Real.exp (-η * |x|)) * C_log * (max 1 (|δ|) * (|x| + 1)) +
            CK * Real.exp (-η * |x|) :=
          add_le_add (mul_le_mul (mul_le_mul hK_norm hlog_norm (norm_nonneg _) (by positivity))
            hs_le (norm_nonneg _) (by positivity)) hK_norm
      _ ≤ C * ((|x| + 1) * Real.exp (-η * |x|)) := by
          dsimp only [C]
          have hpos : 0 ≤ CK * Real.exp (-η * |x|) := by positivity
          nlinarith [abs_nonneg x]
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds φ₀ hε_pos) hF_meas
    ((integrable_multiSineKernel_line hω hz0 hz1 hδ0 hδ1).mul_const _) hF'_meas hbound
    ((integrable_pow_mul_exp_neg_abs hη_pos 1).const_mul C) (Eventually.of_forall hF_diff)
  let G : ℝ → ℂ := fun x ↦
    Complex.I * (Complex.exp ((φ₀ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)) *
      multiSineKernel z ω (Complex.exp ((φ₀ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I))
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (F' φ₀ x) x := fun x ↦ by
    have hs_d : HasDerivAt
        (fun t : ℝ ↦ Complex.exp ((φ₀ : ℂ) * Complex.I) * ((t : ℂ) + (δ : ℂ) * Complex.I))
        (Complex.exp ((φ₀ : ℂ) * Complex.I)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (δ : ℂ) * Complex.I) (1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((δ : ℂ) * Complex.I)
      simpa using h1.const_mul (Complex.exp ((φ₀ : ℂ) * Complex.I))
    have hK_d := differentiableAt_multiSineKernel z ω
      (hs_ne_fn φ₀ (Metric.mem_closedBall_self hε_pos.le) x)
      (hfac_ne_fn φ₀ (Metric.mem_closedBall_self hε_pos.le) x)
    exact ((hs_d.const_mul Complex.I).mul
      (HasDerivAt.comp (h₂ := multiSineKernel z ω) x hK_d hs_d)).congr_deriv
      (by dsimp only [F', K', Function.comp_apply]; ring)
  have hG_int : Integrable G volume := by
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x).continuousAt
    refine ((integrable_pow_mul_exp_neg_abs hη_pos 1).const_mul (CK * max 1 (|δ|))).mono'
      hG_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, pow_one]
    have hw : ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ ≤ max 1 (|δ|) * (|x| + 1) := by
      have h1 : ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ ≤ |x| + |δ| :=
        (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
      have h2 : |x| ≤ max 1 (|δ|) * |x| := by nlinarith [le_max_left (1 : ℝ) (|δ|), abs_nonneg x]
      linarith [le_max_right (1 : ℝ) (|δ|)]
    calc ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ *
            ‖multiSineKernel z ω
              (Complex.exp ((φ₀ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I))‖
        ≤ (max 1 (|δ|) * (|x| + 1)) * (CK * Real.exp (-η * |x|)) :=
          mul_le_mul hw (hK_bd (φ₀, δ) ⟨Metric.mem_closedBall_self hε_pos.le, rfl⟩ x)
            (norm_nonneg _) (by positivity)
      _ = CK * max 1 (|δ|) * ((|x| + 1) * Real.exp (-η * |x|)) := by ring
  have hres := hparam.2
  rw [integral_eq_zero_of_hasDerivAt_of_integrable hG_deriv hparam.1 hG_int] at hres
  exact hres

/-- Tilt invariance of `MultipleSine.shiftedLineIntegral (multiSineKernel z ω) φ δ`:
if the convergence-strip inequalities hold for every angle `φ` in the closed interval `[[φ₁, φ₂]]`
and `δ₁`, `δ₂` are valid heights at `φ₁` and `φ₂` respectively, then the tilted contour integrals
coincide. -/
theorem shiftedLineIntegral_multiSineKernel_tilt_invariance {r : ℕ} {z : ℂ} {ω : Fin r → ℂ}
    {φ₁ φ₂ δ₁ δ₂ : ℝ}
    (hω : ∀ φ ∈ [[φ₁, φ₂]], ∀ i, 0 < (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : ∀ φ ∈ [[φ₁, φ₂]], 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : ∀ φ ∈ [[φ₁, φ₂]],
      (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
        ∑ i, (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ₁0 : 0 < δ₁) (hδ₁1 : ∀ i, δ₁ < poleHeight (ω i) φ₁)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : ∀ i, δ₂ < poleHeight (ω i) φ₂) :
    shiftedLineIntegral (multiSineKernel z ω) φ₁ δ₁ =
      shiftedLineIntegral (multiSineKernel z ω) φ₂ δ₂ := by
  by_cases heq : φ₁ = φ₂
  · subst heq
    exact shiftedLineIntegral_multiSineKernel_eq_of_height (hω φ₁ left_mem_uIcc)
      (hz0 φ₁ left_mem_uIcc) (hz1 φ₁ left_mem_uIcc) hδ₁0 hδ₁1 hδ₂0 hδ₂1
  have hδ_exists : ∃ δ > 0, ∀ φ ∈ [[φ₁, φ₂]], ∀ i : Fin r, δ < poleHeight (ω i) φ := by
    have hmin_i : ∀ i : Fin r, ∃ m > 0, ∀ φ ∈ [[φ₁, φ₂]], m ≤ poleHeight (ω i) φ := fun i ↦ by
      obtain ⟨φm, hφm, hmin⟩ := isCompact_uIcc.exists_isMinOn ⟨φ₁, left_mem_uIcc⟩
        (show Continuous fun φ : ℝ ↦ poleHeight (ω i) φ by
          simp only [poleHeight_def]; fun_prop).continuousOn
      exact ⟨poleHeight (ω i) φm, poleHeight_pos (hω φm hφm i), fun φ hφ ↦ hmin hφ⟩
    choose m hm_pos hm_le using hmin_i
    by_cases hr : r = 0
    · subst hr; exact ⟨1, zero_lt_one, fun _ _ i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hr⟩, Finset.mem_univ _⟩
      set M : ℝ := (Finset.univ : Finset (Fin r)).inf' hne m
      have hM : 0 < M := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hm_pos i
      refine ⟨M / 2, half_pos hM, fun φ hφ i ↦ ?_⟩
      linarith [Finset.inf'_le m (Finset.mem_univ i), hm_le i φ hφ]
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ_exists
  rw [shiftedLineIntegral_multiSineKernel_eq_of_height (hω φ₁ left_mem_uIcc)
        (hz0 φ₁ left_mem_uIcc) (hz1 φ₁ left_mem_uIcc) hδ₁0 hδ₁1 hδ_pos (hδ_lt φ₁ left_mem_uIcc),
      shiftedLineIntegral_multiSineKernel_eq_of_height (hω φ₂ right_mem_uIcc)
        (hz0 φ₂ right_mem_uIcc) (hz1 φ₂ right_mem_uIcc) hδ₂0 hδ₂1 hδ_pos
        (hδ_lt φ₂ right_mem_uIcc)]
  let g : ℝ → ℂ := fun φ ↦ shiftedLineIntegral (multiSineKernel z ω) φ δ
  have hg_d : ∀ φ ∈ [[φ₁, φ₂]], HasDerivAt g 0 φ := fun φ hφ ↦
    hasDerivAt_shiftedLineIntegral_multiSineKernel_zero
      (hω φ hφ) (hz0 φ hφ) (hz1 φ hφ) hδ_pos (hδ_lt φ hφ)
  refine (convex_uIcc φ₁ φ₂).is_const_of_fderivWithin_eq_zero
    (fun φ hφ ↦ (hg_d φ hφ).differentiableAt.differentiableWithinAt) ?_ left_mem_uIcc
    right_mem_uIcc
  intro φ hφ
  have hfd : HasFDerivWithinAt g (0 : ℝ →L[ℝ] ℂ) [[φ₁, φ₂]] φ := by
    convert (hg_d φ hφ).hasFDerivAt.hasFDerivWithinAt (s := [[φ₁, φ₂]]) using 1
    ext; simp
  exact hfd.fderivWithin
    ((uniqueDiffOn_Icc (min_lt_max.mpr heq)) φ (by simpa [Set.uIcc] using hφ))


end MultipleSine
