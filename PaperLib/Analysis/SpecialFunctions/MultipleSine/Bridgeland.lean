module

public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Contour
public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Residues
public import PaperLib.NumberTheory.BernoulliPolynomial.Multiple

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Multiple Sine Functions and Bridgeland $H$ and $G$ Functions

Develops endpoint-convex tilt invariance for multiple-sine contour integrals, the Bridgeland
canonical tilt and pole-clearance height, Barnes-type multiple log-sine and multiple sine functions
$\log\sin_r$ and $\sin_r$, the Bridgeland functions $H$ and $G$ with their shift difference
equations, and non-vacuity and sharpness witnesses under standard Lean axioms.

## Main declarations

- **Convex endpoint tilt invariance**: `MultipleSine.re_mul_exp_I_pos_of_mem_uIcc`,
  `MultipleSine.shiftedLineIntegral_multiSineKernel_tilt_invariance_endpoints`.
- **Bridgeland canonical tilt and height**: `MultipleSine.bridgelandTilt`,
  `MultipleSine.bridgelandTilt_def`, `MultipleSine.bridgelandTilt_mem_Ioo`,
  `MultipleSine.bridgelandTilt_one`, `MultipleSine.re_omega_mul_exp_bridgelandTilt`,
  `MultipleSine.re_z_mul_exp_bridgelandTilt`, `MultipleSine.bridgelandHeight`,
  `MultipleSine.bridgelandHeight_def`, `MultipleSine.bridgelandHeight_pos`,
  `MultipleSine.bridgelandHeight_lt_left`, `MultipleSine.bridgelandHeight_lt_right`.
- **Multiple log-sine and multiple sine**: `MultipleSine.multipleLogSin`,
  `MultipleSine.multipleLogSin_def`, `MultipleSine.multipleLogSin_add_eq`,
  `MultipleSine.multipleSin`, `MultipleSine.multipleSin_def`, `MultipleSine.multipleSin_one`,
  `MultipleSine.multipleSin_add_eq`.
- **Bridgeland $H$, $G$, difference equations, and witnesses**:
  `MultipleSine.bridgelandLogH`, `MultipleSine.bridgelandLogH_def`, `MultipleSine.bridgelandH`,
  `MultipleSine.bridgelandH_def`, `MultipleSine.bridgelandLogG`, `MultipleSine.bridgelandLogG_def`,
  `MultipleSine.bridgelandG`, `MultipleSine.bridgelandG_def`,
  `MultipleSine.bridgelandLogH_eq_shiftedLineIntegral_of_tilt`,
  `MultipleSine.bridgelandLogG_eq_shiftedLineIntegral_of_tilt`,
  `MultipleSine.bridgelandLogH_eq_multipleLogSin`, `MultipleSine.bridgelandH_eq_multipleSin`,
  `MultipleSine.bridgelandLogG_eq_multipleLogSin`, `MultipleSine.bridgelandG_eq_multipleSin`,
  `MultipleSine.bridgelandLogH_add_left`, `MultipleSine.bridgelandH_add_left`,
  `MultipleSine.bridgelandLogG_add_left`, `MultipleSine.bridgelandG_add_left`,
  `MultipleSine.bridgelandLogG_second_diff`, `MultipleSine.bridgelandLogG_second_diff_pos`,
  `MultipleSine.bridgelandLogG_second_diff_I_one`, `MultipleSine.multipleSin_half_add_I_ne_zero`,
  `MultipleSine.not_re_mul_exp_I_pos_of_two_pi`, `MultipleSine.re_zero_mul_exp_bridgelandTilt_ne`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace MultipleSine

/-! ### Convex Endpoint Tilt Invariance -/

private lemma sin_sub_mul_exp_I_eq (a φ b : ℝ) :
    (Real.sin (b - a) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
      (Real.sin (b - φ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I) +
        (Real.sin (φ - a) : ℂ) * Complex.exp ((b : ℂ) * Complex.I) := by
  have hexp (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)
  rw [hexp φ, hexp a, hexp b]
  apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one, zero_mul, zero_add]
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring

private lemma re_real_mul_complex (x : ℝ) (z : ℂ) : ((x : ℂ) * z).re = x * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma re_mul_exp_I_pos_of_mem_Icc {c : ℂ} {a b φ : ℝ}
    (hle : a ≤ b) (hdist : b - a < Real.pi) (hφ : φ ∈ Icc a b)
    (ha : 0 < (c * Complex.exp ((a : ℂ) * Complex.I)).re)
    (hb : 0 < (c * Complex.exp ((b : ℂ) * Complex.I)).re) :
    0 < (c * Complex.exp ((φ : ℂ) * Complex.I)).re := by
  rcases eq_or_lt_of_le hφ.1 with rfl | hlt_a; · exact ha
  rcases eq_or_lt_of_le hφ.2 with rfl | hlt_b; · exact hb
  have hsin_ba : 0 < Real.sin (b - a) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hlt_a.trans hlt_b)) hdist
  have hsin_bf : 0 < Real.sin (b - φ) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt_b) (by linarith)
  have hsin_fa : 0 < Real.sin (φ - a) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt_a) (by linarith)
  have hid := congrArg Complex.re (congrArg (c * ·) (sin_sub_mul_exp_I_eq a φ b))
  have hL : (c * ((Real.sin (b - a) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re =
      Real.sin (b - a) * (c * Complex.exp ((φ : ℂ) * Complex.I)).re := by
    rw [mul_left_comm]; exact re_real_mul_complex _ _
  have hR : (c * ((Real.sin (b - φ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I) +
      (Real.sin (φ - a) : ℂ) * Complex.exp ((b : ℂ) * Complex.I))).re =
      Real.sin (b - φ) * (c * Complex.exp ((a : ℂ) * Complex.I)).re +
        Real.sin (φ - a) * (c * Complex.exp ((b : ℂ) * Complex.I)).re := by
    rw [mul_add, Complex.add_re, mul_left_comm, mul_left_comm c (Real.sin (φ - a) : ℂ),
      re_real_mul_complex, re_real_mul_complex]
  rw [hL, hR] at hid
  exact pos_of_mul_pos_right (by rw [hid]; positivity) hsin_ba.le

/-- Positivity of `(a * exp (φ * I)).re` propagates across `[[φ₁, φ₂]]` whenever
`|φ₂ - φ₁| < π` and positivity holds at both endpoints `φ₁` and `φ₂`. -/
theorem re_mul_exp_I_pos_of_mem_uIcc {a : ℂ} {φ₁ φ₂ φ : ℝ}
    (hdist : |φ₂ - φ₁| < Real.pi) (hφ : φ ∈ [[φ₁, φ₂]])
    (h1 : 0 < (a * Complex.exp ((φ₁ : ℂ) * Complex.I)).re)
    (h2 : 0 < (a * Complex.exp ((φ₂ : ℂ) * Complex.I)).re) :
    0 < (a * Complex.exp ((φ : ℂ) * Complex.I)).re := by
  rcases le_total φ₁ φ₂ with hle | hle
  · rw [Set.uIcc_of_le hle] at hφ; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    exact re_mul_exp_I_pos_of_mem_Icc hle hdist hφ h1 h2
  · rw [Set.uIcc_of_ge hle] at hφ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    exact re_mul_exp_I_pos_of_mem_Icc hle hdist hφ h2 h1

/-- Endpoint tilt invariance of `MultipleSine.shiftedLineIntegral (multiSineKernel z ω)`: if
`|φ₂ - φ₁| < π` and the strip bounds hold at both `φ₁` and `φ₂` with valid heights `δ₁` and
`δ₂`, then the two tilted integrals coincide. -/
theorem shiftedLineIntegral_multiSineKernel_tilt_invariance_endpoints {r : ℕ} {z : ℂ}
    {ω : Fin r → ℂ} {φ₁ φ₂ δ₁ δ₂ : ℝ} (hdist : |φ₂ - φ₁| < Real.pi)
    (hω1 : ∀ i, 0 < (ω i * Complex.exp ((φ₁ : ℂ) * Complex.I)).re)
    (hω2 : ∀ i, 0 < (ω i * Complex.exp ((φ₂ : ℂ) * Complex.I)).re)
    (hz1_0 : 0 < (z * Complex.exp ((φ₁ : ℂ) * Complex.I)).re)
    (hz2_0 : 0 < (z * Complex.exp ((φ₂ : ℂ) * Complex.I)).re)
    (hz1_1 : (z * Complex.exp ((φ₁ : ℂ) * Complex.I)).re <
      ∑ i, (ω i * Complex.exp ((φ₁ : ℂ) * Complex.I)).re)
    (hz2_1 : (z * Complex.exp ((φ₂ : ℂ) * Complex.I)).re <
      ∑ i, (ω i * Complex.exp ((φ₂ : ℂ) * Complex.I)).re)
    (hδ₁0 : 0 < δ₁) (hδ₁1 : ∀ i, δ₁ < poleHeight (ω i) φ₁)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : ∀ i, δ₂ < poleHeight (ω i) φ₂) :
    shiftedLineIntegral (multiSineKernel z ω) φ₁ δ₁ =
      shiftedLineIntegral (multiSineKernel z ω) φ₂ δ₂ := by
  have hgap : ∀ φ : ℝ, (((∑ i : Fin r, ω i) - z) * Complex.exp ((φ : ℂ) * Complex.I)).re =
      (∑ i : Fin r, (ω i * Complex.exp ((φ : ℂ) * Complex.I)).re) -
        (z * Complex.exp ((φ : ℂ) * Complex.I)).re := fun φ ↦ by
    rw [sub_mul, Complex.sub_re, Finset.sum_mul, Complex.re_sum]
  refine shiftedLineIntegral_multiSineKernel_tilt_invariance
    (fun φ hφ i ↦ re_mul_exp_I_pos_of_mem_uIcc hdist hφ (hω1 i) (hω2 i))
    (fun φ hφ ↦ re_mul_exp_I_pos_of_mem_uIcc hdist hφ hz1_0 hz2_0)
    (fun φ hφ ↦ sub_pos.mp ?_) hδ₁0 hδ₁1 hδ₂0 hδ₂1
  have hpos := re_mul_exp_I_pos_of_mem_uIcc hdist hφ (a := (∑ i : Fin r, ω i) - z)
    (by rw [hgap]; exact sub_pos.mpr hz1_1) (by rw [hgap]; exact sub_pos.mpr hz2_1)
  rwa [hgap] at hpos

/-! ### Bridgeland Canonical Tilt and Height -/

/-- The Bridgeland canonical tilt angle `canonicalTilt z ω₂ - Complex.arg ω₂`. -/
@[expose] noncomputable def bridgelandTilt (z ω₂ : ℂ) : ℝ :=
  canonicalTilt z ω₂ - Complex.arg ω₂

/-- Definitional unfolding of `MultipleSine.bridgelandTilt`. -/
theorem bridgelandTilt_def (z ω₂ : ℂ) :
    bridgelandTilt z ω₂ = canonicalTilt z ω₂ - Complex.arg ω₂ := rfl

/-- `MultipleSine.bridgelandTilt` always lies in `(-3π / 2, 3π / 2)`. -/
theorem bridgelandTilt_mem_Ioo (z ω₂ : ℂ) :
    bridgelandTilt z ω₂ ∈ Set.Ioo (-(3 * Real.pi / 2)) (3 * Real.pi / 2) := by
  have hcan := canonicalTilt_mem_Ioo z ω₂
  have harg := Complex.arg_mem_Ioc ω₂
  rw [bridgelandTilt_def]
  exact ⟨by linarith [hcan.1, harg.2], by linarith [hcan.2, harg.1]⟩

/-- When `ω₂ = 1`, `MultipleSine.bridgelandTilt` simplifies to `MultipleSine.canonicalTilt`. -/
@[simp]
theorem bridgelandTilt_one (z : ℂ) :
    bridgelandTilt z 1 = canonicalTilt z 1 := by
  simp [bridgelandTilt_def]

private lemma omega_mul_exp_bridgelandTilt_eq {z ω₂ : ℂ} :
    ω₂ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I) =
      (‖ω₂‖ : ℂ) * Complex.exp ((canonicalTilt z ω₂ : ℂ) * Complex.I) := by
  have hdiv : ω₂ / Complex.exp ((Complex.arg ω₂ : ℂ) * Complex.I) = (‖ω₂‖ : ℂ) :=
    div_eq_of_eq_mul (Complex.exp_ne_zero _) (Complex.norm_mul_exp_arg_mul_I ω₂).symm
  rw [bridgelandTilt_def, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    mul_div_left_comm, hdiv, mul_comm]

/-- Strict positivity of `(ω₂ * exp (bridgelandTilt z ω₂ * I)).re` whenever `ω₂ ≠ 0`. -/
theorem re_omega_mul_exp_bridgelandTilt {z ω₂ : ℂ} (hω₂ : ω₂ ≠ 0) :
    0 < (ω₂ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re := by
  rw [omega_mul_exp_bridgelandTilt_eq, re_real_mul_complex,
    show (Complex.exp ((canonicalTilt z ω₂ : ℂ) * Complex.I)).re =
      Real.cos (canonicalTilt z ω₂) by simp]
  exact mul_pos (norm_pos_iff.mpr hω₂) (cos_canonicalTilt_pos z ω₂)

/-- Along `MultipleSine.bridgelandTilt z ω₂`, when `ω₂ ≠ 0` and `0 < (z / ω₂).im`, the real part
of `z * exp (φ * I)` is exactly half the real part of `ω₂ * exp (φ * I)`. -/
theorem re_z_mul_exp_bridgelandTilt {z ω₂ : ℂ} (hω₂ : ω₂ ≠ 0) (him : 0 < (z / ω₂).im) :
    (z * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re =
      (ω₂ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re / 2 := by
  have hz : z * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I) =
      (‖ω₂‖ : ℂ) * ((z / ω₂) * Complex.exp ((canonicalTilt z ω₂ : ℂ) * Complex.I)) := by
    calc z * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)
        = (z / ω₂) * (ω₂ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)) := by
            field_simp [hω₂]
      _ = (‖ω₂‖ : ℂ) * ((z / ω₂) * Complex.exp ((canonicalTilt z ω₂ : ℂ) * Complex.I)) := by
            rw [omega_mul_exp_bridgelandTilt_eq]; ring
  rw [hz, omega_mul_exp_bridgelandTilt_eq, re_real_mul_complex, re_real_mul_complex,
    re_div_mul_exp_canonicalTilt him,
    show (Complex.exp ((canonicalTilt z ω₂ : ℂ) * Complex.I)).re =
      Real.cos (canonicalTilt z ω₂) by simp]
  ring

private lemma re_z_mul_exp_bridgelandTilt_pos {z ω₂ : ℂ} (hω₂ : ω₂ ≠ 0)
    (him : 0 < (z / ω₂).im) :
    0 < (z * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re := by
  rw [re_z_mul_exp_bridgelandTilt hω₂ him]; exact half_pos (re_omega_mul_exp_bridgelandTilt hω₂)

private lemma re_z_mul_exp_bridgelandTilt_lt {z ω₂ : ℂ} (hω₂ : ω₂ ≠ 0)
    (him : 0 < (z / ω₂).im) :
    (z * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re <
      (ω₂ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re := by
  rw [re_z_mul_exp_bridgelandTilt hω₂ him]
  linarith [re_omega_mul_exp_bridgelandTilt (z := z) hω₂]

private lemma abs_bridgelandTilt_sub_lt_pi (z₁ z₂ ω₂ : ℂ) :
    |bridgelandTilt z₁ ω₂ - bridgelandTilt z₂ ω₂| < Real.pi := by
  have h1 := canonicalTilt_mem_Ioo z₁ ω₂
  have h2 := canonicalTilt_mem_Ioo z₂ ω₂
  rw [bridgelandTilt_def, bridgelandTilt_def, sub_sub_sub_cancel_right]
  exact abs_lt.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- The canonical contour shift height `min (poleHeight ω₁ φ) (poleHeight ω₂ φ) / 2`. -/
@[expose] noncomputable def bridgelandHeight (ω₁ ω₂ : ℂ) (φ : ℝ) : ℝ :=
  min (poleHeight ω₁ φ) (poleHeight ω₂ φ) / 2

/-- Definitional unfolding of `MultipleSine.bridgelandHeight`. -/
theorem bridgelandHeight_def (ω₁ ω₂ : ℂ) (φ : ℝ) :
    bridgelandHeight ω₁ ω₂ φ = min (poleHeight ω₁ φ) (poleHeight ω₂ φ) / 2 := rfl

/-- Positivity of `MultipleSine.bridgelandHeight` whenever both step parameters have positive
rotated real part at angle `φ`. -/
theorem bridgelandHeight_pos {ω₁ ω₂ : ℂ} {φ : ℝ}
    (hω₁ : 0 < (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hω₂ : 0 < (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re) :
    0 < bridgelandHeight ω₁ ω₂ φ := by
  rw [bridgelandHeight_def]; exact half_pos (lt_min (poleHeight_pos hω₁) (poleHeight_pos hω₂))

/-- `MultipleSine.bridgelandHeight` is strictly below `poleHeight ω₁ φ`. -/
theorem bridgelandHeight_lt_left {ω₁ ω₂ : ℂ} {φ : ℝ}
    (hω₁ : 0 < (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re) :
    bridgelandHeight ω₁ ω₂ φ < poleHeight ω₁ φ := by
  have hph := poleHeight_pos hω₁
  rw [bridgelandHeight_def]; linarith [min_le_left (poleHeight ω₁ φ) (poleHeight ω₂ φ)]

/-- `MultipleSine.bridgelandHeight` is strictly below `poleHeight ω₂ φ`. -/
theorem bridgelandHeight_lt_right {ω₁ ω₂ : ℂ} {φ : ℝ}
    (hω₂ : 0 < (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re) :
    bridgelandHeight ω₁ ω₂ φ < poleHeight ω₂ φ := by
  have hph := poleHeight_pos hω₂
  rw [bridgelandHeight_def]; linarith [min_le_right (poleHeight ω₁ φ) (poleHeight ω₂ φ)]

/-! ### Multiple Log-Sine, Multiple Sine, and Bridgeland $H$ and $G$ -/

/-- The Barnes-type multiple log-sine function of rank `r` along the tilted shifted contour
`(φ, δ)`: `(-1)^r * (π i / r! * B_{r,r}(z | ω) + shiftedLineIntegral (multiSineKernel z ω) φ δ)`.
-/
@[expose] noncomputable def multipleLogSin {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (φ δ : ℝ) : ℂ :=
  (-1 : ℂ) ^ r * ((Real.pi : ℂ) * Complex.I / (r.factorial : ℂ) *
    Bernoulli.multiBernoulli r r z ω + shiftedLineIntegral (multiSineKernel z ω) φ δ)

/-- Definitional unfolding of `MultipleSine.multipleLogSin`. -/
theorem multipleLogSin_def {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (φ δ : ℝ) :
    multipleLogSin z ω φ δ =
      (-1 : ℂ) ^ r * ((Real.pi : ℂ) * Complex.I / (r.factorial : ℂ) *
        Bernoulli.multiBernoulli r r z ω + shiftedLineIntegral (multiSineKernel z ω) φ δ) := rfl

private lemma multiSineKernel_succ_add_sub {r : ℕ} (z : ℂ) {ω : Fin (r + 1) → ℂ}
    (i : Fin (r + 1)) {φ δ : ℝ}
    (hω : ∀ j, 0 < (ω j * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : ∀ j, δ < poleHeight (ω j) φ) (x : ℝ) :
    multiSineKernel (z + ω i) ω
        (Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)) -
      multiSineKernel z ω
        (Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)) =
      multiSineKernel z (ω ∘ Fin.succAbove i)
        (Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)) := by
  set s : ℂ := Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (δ : ℂ) * Complex.I)
  have hs_ne : s ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hfac_all : ∀ j, Complex.exp (ω j * s) - 1 ≠ 0 := fun j ↦
    exp_mul_line_ne_one (hω j) (by simpa using hδ0) (by simpa using hδ1 j)
  set P : ℂ := ∏ j : Fin r, (Complex.exp ((ω ∘ Fin.succAbove i) j * s) - 1)
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_all (Fin.succAbove i j)
  rw [multiSineKernel_def, multiSineKernel_def, multiSineKernel_def, add_mul, Complex.exp_add,
    Fin.prod_univ_succAbove (fun j ↦ Complex.exp (ω j * s) - 1) i,
    show (∏ j : Fin r, (Complex.exp (ω (Fin.succAbove i j) * s) - 1)) = P from rfl,
    ← sub_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero (hfac_all i) hP_ne) hs_ne)
      (mul_ne_zero hP_ne hs_ne)]
  ring

/-- First-order shift difference equation for `MultipleSine.multipleLogSin`:
`multipleLogSin (z + ω i) ω φ δ - multipleLogSin z ω φ δ = -multipleLogSin z (ω ∘ i.succAbove) φ δ`.
-/
theorem multipleLogSin_add_eq {r : ℕ} (z : ℂ) {ω : Fin (r + 1) → ℂ} (i : Fin (r + 1))
    {φ δ : ℝ} (hω : ∀ j, 0 < (ω j * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      ∑ j : Fin r, ((ω ∘ Fin.succAbove i) j * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : ∀ j, δ < poleHeight (ω j) φ) :
    multipleLogSin (z + ω i) ω φ δ - multipleLogSin z ω φ δ =
      -multipleLogSin z (ω ∘ Fin.succAbove i) φ δ := by
  have hωi_ne : ω i ≠ 0 := fun h0 ↦ by have hre := hω i; simp [h0] at hre
  have hsum_full : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      ∑ j : Fin (r + 1), (ω j * Complex.exp ((φ : ℂ) * Complex.I)).re := by
    rw [Fin.sum_univ_succAbove (fun j ↦ (ω j * Complex.exp ((φ : ℂ) * Complex.I)).re) i]
    dsimp only [Function.comp_apply] at hz1
    linarith [hω i, hz1]
  have hzadd0 : 0 < ((z + ω i) * Complex.exp ((φ : ℂ) * Complex.I)).re := by
    rw [add_mul, Complex.add_re]; exact add_pos hz0 (hω i)
  have hzadd1 : ((z + ω i) * Complex.exp ((φ : ℂ) * Complex.I)).re <
      ∑ j : Fin (r + 1), (ω j * Complex.exp ((φ : ℂ) * Complex.I)).re := by
    rw [add_mul, Complex.add_re,
      Fin.sum_univ_succAbove (fun j ↦ (ω j * Complex.exp ((φ : ℂ) * Complex.I)).re) i]
    dsimp only [Function.comp_apply] at hz1
    linarith [hz1]
  have hker_sub :
      shiftedLineIntegral (multiSineKernel (z + ω i) ω) φ δ -
        shiftedLineIntegral (multiSineKernel z ω) φ δ =
      shiftedLineIntegral (multiSineKernel z (ω ∘ Fin.succAbove i)) φ δ := by
    rw [← shiftedLineIntegral_sub (integrable_multiSineKernel_line hω hzadd0 hzadd1 hδ0 hδ1)
      (integrable_multiSineKernel_line hω hz0 hsum_full hδ0 hδ1)]
    exact shiftedLineIntegral_congr (multiSineKernel_succ_add_sub z i hω hδ0 hδ1)
  have hB_term : (Real.pi : ℂ) * Complex.I / ((r + 1).factorial : ℂ) *
      (Bernoulli.multiBernoulli (r + 1) (r + 1) (z + ω i) ω -
        Bernoulli.multiBernoulli (r + 1) (r + 1) z ω) =
      (Real.pi : ℂ) * Complex.I / (r.factorial : ℂ) *
        Bernoulli.multiBernoulli r r z (ω ∘ Fin.succAbove i) := by
    rw [Bernoulli.multiBernoulli_succ_add_sub r z hωi_ne, Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]
  rw [multipleLogSin_def, multipleLogSin_def, multipleLogSin_def, pow_succ, mul_neg_one]
  linear_combination -((-1 : ℂ) ^ r) * (hB_term + hker_sub)

/-- The multiple sine function `sin_r(z | ω) = exp (multipleLogSin z ω φ δ)`. -/
@[expose] noncomputable def multipleSin {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (φ δ : ℝ) : ℂ :=
  Complex.exp (multipleLogSin z ω φ δ)

/-- Definitional unfolding of `MultipleSine.multipleSin`. -/
theorem multipleSin_def {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (φ δ : ℝ) :
    multipleSin z ω φ δ = Complex.exp (multipleLogSin z ω φ δ) := rfl

private lemma multiBernoulli_one_one {z ω : ℂ} (hω : ω ≠ 0) :
    Bernoulli.multiBernoulli 1 1 z ![ω] = z / ω - 1 / 2 := by
  rw [Bernoulli.multiBernoulli_one]
  simp only [pow_one, Matrix.cons_val_zero, Polynomial.bernoulli_def, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, tsub_zero, Nat.sub_self, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, mul_one, bernoulli_zero, bernoulli_one, map_add,
    Polynomial.aeval_monomial, pow_zero, pow_one, map_div₀, map_neg, map_one, map_ofNat]
  rw [div_self hω, one_mul]; ring

/-- Rank-$1$ evaluation: inside the convergence strip with `0 < (z / ω).im`,
`multipleSin z ![ω] φ δ = 2 * sin (π * z / ω)`. -/
theorem multipleSin_one {z ω : ℂ} {φ δ : ℝ} (him : 0 < (z / ω).im)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : δ < poleHeight ω φ) :
    multipleSin z ![ω] φ δ = 2 * Complex.sin ((Real.pi : ℂ) * z / ω) := by
  have hω_ne : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω
  set q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω)
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]; rw [Complex.norm_exp, Real.exp_lt_one_iff]
    rw [show (2 * (Real.pi : ℂ) * Complex.I * z / ω).re = -2 * Real.pi * (z / ω).im by
      rw [mul_div_assoc]; simp [Complex.mul_re] ]
    nlinarith [Real.pi_pos]
  have h1q : 1 - q ≠ 0 := fun h0 ↦ by
    have hq1 : q = 1 := (sub_eq_zero.mp h0).symm
    rw [hq1, norm_one] at hq_norm; exact lt_irrefl 1 hq_norm
  rw [multipleSin_def, multipleLogSin_def, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    multiBernoulli_one_one hω_ne,
    shiftedLineIntegral_multiSineKernel_one hω_ne him hω hz0 hz1 hδ0 hδ1,
    show (-1 : ℂ) * ((Real.pi : ℂ) * Complex.I * (z / ω - 1 / 2) + -Complex.log (1 - q)) =
      ((Real.pi : ℂ) / 2 * Complex.I - (Real.pi : ℂ) * Complex.I * (z / ω)) +
        Complex.log (1 - q) by ring,
    Complex.exp_add, Complex.exp_log h1q, Complex.exp_sub,
    Complex.exp_pi_div_two_mul_I, Complex.sin]
  have h2q : Complex.exp ((Real.pi : ℂ) * z / ω * Complex.I) ^ 2 = q := by
    rw [← Complex.exp_nat_mul]; dsimp only [q]; congr 1; push_cast; ring
  have hexp_inv : Complex.exp (-((Real.pi : ℂ) * z / ω) * Complex.I) *
      Complex.exp ((Real.pi : ℂ) * z / ω * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -((Real.pi : ℂ) * z / ω) * Complex.I +
      (Real.pi : ℂ) * z / ω * Complex.I = 0 by ring, Complex.exp_zero]
  rw [show (Real.pi : ℂ) * Complex.I * (z / ω) = (Real.pi : ℂ) * z / ω * Complex.I by ring,
    ← h2q, div_eq_mul_inv, mul_assoc, mul_sub, mul_one,
    ← Complex.exp_neg ((Real.pi : ℂ) * z / ω * Complex.I)]
  have hsq : Complex.exp (-((Real.pi : ℂ) * z / ω * Complex.I)) *
      Complex.exp ((Real.pi : ℂ) * z / ω * Complex.I) ^ 2 =
      Complex.exp ((Real.pi : ℂ) * z / ω * Complex.I) := by
    rw [sq, ← mul_assoc, show -((Real.pi : ℂ) * z / ω * Complex.I) =
      -((Real.pi : ℂ) * z / ω) * Complex.I by ring, hexp_inv, one_mul]
  rw [hsq, show -((Real.pi : ℂ) * z / ω * Complex.I) = -((Real.pi : ℂ) * z / ω) * Complex.I by ring]
  ring

/-- Multiplicative shift difference equation for `MultipleSine.multipleSin`:
`multipleSin (z + ω i) ω φ δ / multipleSin z ω φ δ = (multipleSin z (ω ∘ i.succAbove) φ δ)⁻¹`. -/
theorem multipleSin_add_eq {r : ℕ} (z : ℂ) {ω : Fin (r + 1) → ℂ} (i : Fin (r + 1))
    {φ δ : ℝ} (hω : ∀ j, 0 < (ω j * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      ∑ j : Fin r, ((ω ∘ Fin.succAbove i) j * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : ∀ j, δ < poleHeight (ω j) φ) :
    multipleSin (z + ω i) ω φ δ / multipleSin z ω φ δ =
      (multipleSin z (ω ∘ Fin.succAbove i) φ δ)⁻¹ := by
  rw [multipleSin_def, multipleSin_def, multipleSin_def, ← Complex.exp_sub,
    multipleLogSin_add_eq z i hω hz0 hz1 hδ0 hδ1, Complex.exp_neg]

/-- The logarithmic Bridgeland $H$-function at canonical tilt and height. -/
@[expose] noncomputable def bridgelandLogH (t ω₁ ω₂ : ℂ) : ℂ :=
  shiftedLineIntegral (multiSineKernel t ![ω₁, ω₂])
    (bridgelandTilt t ω₂) (bridgelandHeight ω₁ ω₂ (bridgelandTilt t ω₂))

/-- Definitional unfolding of `MultipleSine.bridgelandLogH`. -/
theorem bridgelandLogH_def (t ω₁ ω₂ : ℂ) :
    bridgelandLogH t ω₁ ω₂ =
      shiftedLineIntegral (multiSineKernel t ![ω₁, ω₂])
        (bridgelandTilt t ω₂) (bridgelandHeight ω₁ ω₂ (bridgelandTilt t ω₂)) := rfl

/-- The Bridgeland $H$-function `exp (bridgelandLogH t ω₁ ω₂)`. -/
@[expose] noncomputable def bridgelandH (t ω₁ ω₂ : ℂ) : ℂ :=
  Complex.exp (bridgelandLogH t ω₁ ω₂)

/-- Definitional unfolding of `MultipleSine.bridgelandH`. -/
theorem bridgelandH_def (t ω₁ ω₂ : ℂ) :
    bridgelandH t ω₁ ω₂ = Complex.exp (bridgelandLogH t ω₁ ω₂) := rfl

/-- The logarithmic Bridgeland $G$-function at canonical tilt and height. -/
@[expose] noncomputable def bridgelandLogG (z ω₁ ω₂ : ℂ) : ℂ :=
  -shiftedLineIntegral (multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂])
    (bridgelandTilt z ω₂) (bridgelandHeight ω₁ ω₂ (bridgelandTilt z ω₂))

/-- Definitional unfolding of `MultipleSine.bridgelandLogG`. -/
theorem bridgelandLogG_def (z ω₁ ω₂ : ℂ) :
    bridgelandLogG z ω₁ ω₂ =
      -shiftedLineIntegral (multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂])
        (bridgelandTilt z ω₂) (bridgelandHeight ω₁ ω₂ (bridgelandTilt z ω₂)) := rfl

/-- The Bridgeland $G$-function `exp (bridgelandLogG z ω₁ ω₂)`. -/
@[expose] noncomputable def bridgelandG (z ω₁ ω₂ : ℂ) : ℂ :=
  Complex.exp (bridgelandLogG z ω₁ ω₂)

/-- Definitional unfolding of `MultipleSine.bridgelandG`. -/
theorem bridgelandG_def (z ω₁ ω₂ : ℂ) :
    bridgelandG z ω₁ ω₂ = Complex.exp (bridgelandLogG z ω₁ ω₂) := rfl

/-- Tilt and height invariance for `MultipleSine.bridgelandLogH`. -/
theorem bridgelandLogH_eq_shiftedLineIntegral_of_tilt {t ω₁ ω₂ : ℂ} {φ δ : ℝ}
    (hω₂_ne : ω₂ ≠ 0) (him : 0 < (t / ω₂).im)
    (hω₁_can : 0 < (ω₁ * Complex.exp ((bridgelandTilt t ω₂ : ℂ) * Complex.I)).re)
    (hdist : |φ - bridgelandTilt t ω₂| < Real.pi)
    (hω₁ : 0 < (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hω₂ : 0 < (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (ht0 : 0 < (t * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (ht1 : (t * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re +
        (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : δ < poleHeight ω₁ φ) (hδ2 : δ < poleHeight ω₂ φ) :
    bridgelandLogH t ω₁ ω₂ = shiftedLineIntegral (multiSineKernel t ![ω₁, ω₂]) φ δ := by
  set φ₀ := bridgelandTilt t ω₂
  have hω₂_can := re_omega_mul_exp_bridgelandTilt (z := t) hω₂_ne
  rw [bridgelandLogH_def]
  exact shiftedLineIntegral_multiSineKernel_tilt_invariance_endpoints hdist
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (re_z_mul_exp_bridgelandTilt_pos hω₂_ne him) ht0
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [re_z_mul_exp_bridgelandTilt_lt hω₂_ne him])
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ht1)
    (bridgelandHeight_pos hω₁_can hω₂_can)
    (fun i ↦ by
      fin_cases i
      · exact bridgelandHeight_lt_left hω₁_can
      · exact bridgelandHeight_lt_right hω₂_can)
    hδ0 (fun i ↦ by fin_cases i <;> assumption)

/-- Tilt and height invariance for `MultipleSine.bridgelandLogG`. -/
theorem bridgelandLogG_eq_shiftedLineIntegral_of_tilt {z ω₁ ω₂ : ℂ} {φ δ : ℝ}
    (hω₂_ne : ω₂ ≠ 0) (him : 0 < (z / ω₂).im)
    (hω₁_can : 0 < (ω₁ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re)
    (hdist : |φ - bridgelandTilt z ω₂| < Real.pi)
    (hω₁ : 0 < (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hω₂ : 0 < (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < ((z + ω₁) * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : ((z + ω₁) * Complex.exp ((φ : ℂ) * Complex.I)).re <
      2 * (ω₁ * Complex.exp ((φ : ℂ) * Complex.I)).re +
        (ω₂ * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : δ < poleHeight ω₁ φ) (hδ2 : δ < poleHeight ω₂ φ) :
    bridgelandLogG z ω₁ ω₂ =
      -shiftedLineIntegral (multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂]) φ δ := by
  set φ₀ := bridgelandTilt z ω₂
  have hω₂_can := re_omega_mul_exp_bridgelandTilt (z := z) hω₂_ne
  rw [bridgelandLogG_def]; congr 1
  exact shiftedLineIntegral_multiSineKernel_tilt_invariance_endpoints hdist
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (by
      rw [add_mul, Complex.add_re]
      exact add_pos (re_z_mul_exp_bridgelandTilt_pos hω₂_ne him) hω₁_can)
    hz0
    (by
      rw [Fin.sum_univ_three, add_mul, Complex.add_re]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      linarith [re_z_mul_exp_bridgelandTilt_lt hω₂_ne him])
    (by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      linarith)
    (bridgelandHeight_pos hω₁_can hω₂_can)
    (fun i ↦ by
      fin_cases i
      · exact bridgelandHeight_lt_left hω₁_can
      · exact bridgelandHeight_lt_left hω₁_can
      · exact bridgelandHeight_lt_right hω₂_can)
    hδ0 (fun i ↦ by fin_cases i <;> assumption)

/-- Exact relation between `MultipleSine.bridgelandLogH` and `MultipleSine.multipleLogSin` of
rank-$2$: `bridgelandLogH t ω₁ ω₂ = -(π i / 2) * B_{2,2}(t | ω₁, ω₂) + log sin_2(t | ω₁, ω₂)`. -/
theorem bridgelandLogH_eq_multipleLogSin (t ω₁ ω₂ : ℂ) :
    bridgelandLogH t ω₁ ω₂ =
      -((Real.pi : ℂ) * Complex.I / 2) * Bernoulli.multiBernoulli 2 2 t ![ω₁, ω₂] +
        multipleLogSin t ![ω₁, ω₂]
          (bridgelandTilt t ω₂) (bridgelandHeight ω₁ ω₂ (bridgelandTilt t ω₂)) := by
  rw [multipleLogSin_def, bridgelandLogH_def]; norm_num [Nat.factorial]

/-- Exact relation between `MultipleSine.bridgelandH` and `MultipleSine.multipleSin` of rank-$2$:
`bridgelandH t ω₁ ω₂ = exp (-(π i / 2) * B_{2,2}(t | ω₁, ω₂)) * sin_2(t | ω₁, ω₂)`. -/
theorem bridgelandH_eq_multipleSin (t ω₁ ω₂ : ℂ) :
    bridgelandH t ω₁ ω₂ =
      Complex.exp (-((Real.pi : ℂ) * Complex.I / 2) *
        Bernoulli.multiBernoulli 2 2 t ![ω₁, ω₂]) *
        multipleSin t ![ω₁, ω₂]
          (bridgelandTilt t ω₂) (bridgelandHeight ω₁ ω₂ (bridgelandTilt t ω₂)) := by
  rw [bridgelandH_def, multipleSin_def, ← Complex.exp_add, bridgelandLogH_eq_multipleLogSin]

/-- Exact relation between `MultipleSine.bridgelandLogG` and `MultipleSine.multipleLogSin` of
rank-$3$: `bridgelandLogG z ω₁ ω₂` equals
`(π i / 6) * B_{3,3}(z + ω₁ | ω₁, ω₁, ω₂) + log sin_3(z + ω₁ | ω₁, ω₁, ω₂)`. -/
theorem bridgelandLogG_eq_multipleLogSin (z ω₁ ω₂ : ℂ) :
    bridgelandLogG z ω₁ ω₂ =
      ((Real.pi : ℂ) * Complex.I / 6) * Bernoulli.multiBernoulli 3 3 (z + ω₁) ![ω₁, ω₁, ω₂] +
        multipleLogSin (z + ω₁) ![ω₁, ω₁, ω₂]
          (bridgelandTilt z ω₂) (bridgelandHeight ω₁ ω₂ (bridgelandTilt z ω₂)) := by
  rw [multipleLogSin_def, bridgelandLogG_def]; norm_num [Nat.factorial]

/-- Exact relation between `MultipleSine.bridgelandG` and `MultipleSine.multipleSin` of rank-$3$:
`bridgelandG z ω₁ ω₂` equals
`exp ((π i / 6) * B_{3,3}(z + ω₁ | ω₁, ω₁, ω₂)) * sin_3(z + ω₁ | ω₁, ω₁, ω₂)`. -/
theorem bridgelandG_eq_multipleSin (z ω₁ ω₂ : ℂ) :
    bridgelandG z ω₁ ω₂ =
      Complex.exp (((Real.pi : ℂ) * Complex.I / 6) *
        Bernoulli.multiBernoulli 3 3 (z + ω₁) ![ω₁, ω₁, ω₂]) *
        multipleSin (z + ω₁) ![ω₁, ω₁, ω₂]
          (bridgelandTilt z ω₂) (bridgelandHeight ω₁ ω₂ (bridgelandTilt z ω₂)) := by
  rw [bridgelandG_def, multipleSin_def, ← Complex.exp_add, bridgelandLogG_eq_multipleLogSin]

/-- First-order logarithmic difference equation for `MultipleSine.bridgelandLogH`:
`bridgelandLogH (t + ω₁) ω₁ ω₂ - bridgelandLogH t ω₁ ω₂ = -Complex.log (1 - exp (2π i t / ω₂))`. -/
theorem bridgelandLogH_add_left {t ω₁ ω₂ : ℂ}
    (hω₂_ne : ω₂ ≠ 0) (him_t : 0 < (t / ω₂).im) (him_add : 0 < ((t + ω₁) / ω₂).im)
    (hω₁_t : 0 < (ω₁ * Complex.exp ((bridgelandTilt t ω₂ : ℂ) * Complex.I)).re)
    (hω₁_add : 0 < (ω₁ * Complex.exp ((bridgelandTilt (t + ω₁) ω₂ : ℂ) * Complex.I)).re) :
    bridgelandLogH (t + ω₁) ω₁ ω₂ - bridgelandLogH t ω₁ ω₂ =
      -Complex.log (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t / ω₂)) := by
  set φ₁ := bridgelandTilt t ω₂
  set δ₁ := bridgelandHeight ω₁ ω₂ φ₁
  have hω₂_1 := re_omega_mul_exp_bridgelandTilt (z := t) hω₂_ne
  have ht0_1 := re_z_mul_exp_bridgelandTilt_pos hω₂_ne him_t
  have ht1_1 := re_z_mul_exp_bridgelandTilt_lt hω₂_ne him_t
  have hδ₁0 := bridgelandHeight_pos hω₁_t hω₂_1
  have hδ₁1 := bridgelandHeight_lt_left (ω₂ := ω₂) hω₁_t
  have hδ₁2 := bridgelandHeight_lt_right (ω₁ := ω₁) hω₂_1
  have hshift : bridgelandLogH (t + ω₁) ω₁ ω₂ =
      shiftedLineIntegral (multiSineKernel (t + ω₁) ![ω₁, ω₂]) φ₁ δ₁ :=
    bridgelandLogH_eq_shiftedLineIntegral_of_tilt hω₂_ne him_add hω₁_add
      (by simpa [abs_sub_comm] using abs_bridgelandTilt_sub_lt_pi (t + ω₁) t ω₂)
      hω₁_t hω₂_1 (by rw [add_mul, Complex.add_re]; exact add_pos ht0_1 hω₁_t)
      (by rw [add_mul, Complex.add_re]; linarith) hδ₁0 hδ₁1 hδ₁2
  have hω_vec : ∀ j : Fin 2, 0 < (![ω₁, ω₂] j * Complex.exp ((φ₁ : ℂ) * Complex.I)).re :=
    fun j ↦ by fin_cases j <;> assumption
  have hδ_vec : ∀ j : Fin 2, δ₁ < poleHeight (![ω₁, ω₂] j) φ₁ :=
    fun j ↦ by fin_cases j <;> assumption
  have hint_add : Integrable (fun x : ℝ ↦ multiSineKernel (t + ω₁) ![ω₁, ω₂]
      (Complex.exp ((φ₁ : ℂ) * Complex.I) * ((x : ℂ) + (δ₁ : ℂ) * Complex.I))) volume :=
    integrable_multiSineKernel_line hω_vec
      (by rw [add_mul, Complex.add_re]; exact add_pos ht0_1 hω₁_t)
      (by
        rw [Fin.sum_univ_two, add_mul, Complex.add_re]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith)
      hδ₁0 hδ_vec
  have hint_base : Integrable (fun x : ℝ ↦ multiSineKernel t ![ω₁, ω₂]
      (Complex.exp ((φ₁ : ℂ) * Complex.I) * ((x : ℂ) + (δ₁ : ℂ) * Complex.I))) volume :=
    integrable_multiSineKernel_line hω_vec ht0_1
      (by
        rw [Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith)
      hδ₁0 hδ_vec
  have hsucc : (![ω₁, ω₂] ∘ Fin.succAbove (0 : Fin 2)) = ![ω₂] := by ext j; fin_cases j; rfl
  have hcongr : shiftedLineIntegral (multiSineKernel (t + ω₁) ![ω₁, ω₂]) φ₁ δ₁ -
        shiftedLineIntegral (multiSineKernel t ![ω₁, ω₂]) φ₁ δ₁ =
      shiftedLineIntegral (multiSineKernel t ![ω₂]) φ₁ δ₁ := by
    rw [← shiftedLineIntegral_sub hint_add hint_base]
    exact shiftedLineIntegral_congr fun x ↦ by
      have hsub := multiSineKernel_succ_add_sub (ω := ![ω₁, ω₂]) t (0 : Fin 2) hω_vec hδ₁0 hδ_vec x
      rwa [hsucc] at hsub
  rw [hshift, bridgelandLogH_def, hcongr]
  exact shiftedLineIntegral_multiSineKernel_one hω₂_ne him_t hω₂_1 ht0_1 ht1_1 hδ₁0 hδ₁2

/-- Multiplicative difference equation for `MultipleSine.bridgelandH`:
`bridgelandH (t + ω₁) ω₁ ω₂ / bridgelandH t ω₁ ω₂ = (1 - exp (2π i t / ω₂))⁻¹`. -/
theorem bridgelandH_add_left {t ω₁ ω₂ : ℂ}
    (hω₂_ne : ω₂ ≠ 0) (him_t : 0 < (t / ω₂).im) (him_add : 0 < ((t + ω₁) / ω₂).im)
    (hω₁_t : 0 < (ω₁ * Complex.exp ((bridgelandTilt t ω₂ : ℂ) * Complex.I)).re)
    (hω₁_add : 0 < (ω₁ * Complex.exp ((bridgelandTilt (t + ω₁) ω₂ : ℂ) * Complex.I)).re) :
    bridgelandH (t + ω₁) ω₁ ω₂ / bridgelandH t ω₁ ω₂ =
      (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t / ω₂))⁻¹ := by
  have hq : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t / ω₂)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff,
      show (2 * (Real.pi : ℂ) * Complex.I * t / ω₂).re = -2 * Real.pi * (t / ω₂).im by
        rw [mul_div_assoc]; simp [Complex.mul_re] ]
    nlinarith [Real.pi_pos]
  have hne : 1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t / ω₂) ≠ 0 := fun h0 ↦ by
    have h1 := (sub_eq_zero.mp h0).symm; rw [h1, norm_one] at hq; exact lt_irrefl 1 hq
  rw [bridgelandH_def, bridgelandH_def, ← Complex.exp_sub,
    bridgelandLogH_add_left hω₂_ne him_t him_add hω₁_t hω₁_add, Complex.exp_neg,
    Complex.exp_log hne]

/-- First-order logarithmic difference equation for `MultipleSine.bridgelandLogG`:
`bridgelandLogG (z + ω₁) ω₁ ω₂ - bridgelandLogG z ω₁ ω₂ = -bridgelandLogH (z + ω₁) ω₁ ω₂`. -/
theorem bridgelandLogG_add_left {z ω₁ ω₂ : ℂ}
    (hω₂_ne : ω₂ ≠ 0) (him_z : 0 < (z / ω₂).im) (him_add : 0 < ((z + ω₁) / ω₂).im)
    (hω₁_z : 0 < (ω₁ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re)
    (hω₁_add : 0 < (ω₁ * Complex.exp ((bridgelandTilt (z + ω₁) ω₂ : ℂ) * Complex.I)).re) :
    bridgelandLogG (z + ω₁) ω₁ ω₂ - bridgelandLogG z ω₁ ω₂ =
      -bridgelandLogH (z + ω₁) ω₁ ω₂ := by
  set φ₂ := bridgelandTilt (z + ω₁) ω₂
  set δ₂ := bridgelandHeight ω₁ ω₂ φ₂
  have hω₂_2 := re_omega_mul_exp_bridgelandTilt (z := z + ω₁) hω₂_ne
  have hzadd0 := re_z_mul_exp_bridgelandTilt_pos hω₂_ne him_add
  have hzadd1 := re_z_mul_exp_bridgelandTilt_lt hω₂_ne him_add
  have hδ₂0 := bridgelandHeight_pos hω₁_add hω₂_2
  have hδ₂1 := bridgelandHeight_lt_left (ω₂ := ω₂) hω₁_add
  have hδ₂2 := bridgelandHeight_lt_right (ω₁ := ω₁) hω₂_2
  have hshift_z : bridgelandLogG z ω₁ ω₂ =
      -shiftedLineIntegral (multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂]) φ₂ δ₂ :=
    bridgelandLogG_eq_shiftedLineIntegral_of_tilt hω₂_ne him_z hω₁_z
      (abs_bridgelandTilt_sub_lt_pi (z + ω₁) z ω₂) hω₁_add hω₂_2 hzadd0 (by linarith) hδ₂0 hδ₂1 hδ₂2
  have hω_vec : ∀ j : Fin 3, 0 < (![ω₁, ω₁, ω₂] j * Complex.exp ((φ₂ : ℂ) * Complex.I)).re :=
    fun j ↦ by fin_cases j <;> assumption
  have hδ_vec : ∀ j : Fin 3, δ₂ < poleHeight (![ω₁, ω₁, ω₂] j) φ₂ :=
    fun j ↦ by fin_cases j <;> assumption
  have hint_z2 : Integrable (fun x : ℝ ↦ multiSineKernel ((z + ω₁) + ω₁) ![ω₁, ω₁, ω₂]
      (Complex.exp ((φ₂ : ℂ) * Complex.I) * ((x : ℂ) + (δ₂ : ℂ) * Complex.I))) volume :=
    integrable_multiSineKernel_line hω_vec
      (by rw [add_mul, Complex.add_re]; exact add_pos hzadd0 hω₁_add)
      (by
        rw [Fin.sum_univ_three, add_mul, Complex.add_re]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        linarith)
      hδ₂0 hδ_vec
  have hint_z1 : Integrable (fun x : ℝ ↦ multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂]
      (Complex.exp ((φ₂ : ℂ) * Complex.I) * ((x : ℂ) + (δ₂ : ℂ) * Complex.I))) volume :=
    integrable_multiSineKernel_line hω_vec hzadd0
      (by
        rw [Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        linarith)
      hδ₂0 hδ_vec
  have hsucc : (![ω₁, ω₁, ω₂] ∘ Fin.succAbove (0 : Fin 3)) = ![ω₁, ω₂] := by
    ext j; fin_cases j <;> rfl
  have hcongr : shiftedLineIntegral (multiSineKernel ((z + ω₁) + ω₁) ![ω₁, ω₁, ω₂]) φ₂ δ₂ -
        shiftedLineIntegral (multiSineKernel (z + ω₁) ![ω₁, ω₁, ω₂]) φ₂ δ₂ =
      shiftedLineIntegral (multiSineKernel (z + ω₁) ![ω₁, ω₂]) φ₂ δ₂ := by
    rw [← shiftedLineIntegral_sub hint_z2 hint_z1]
    exact shiftedLineIntegral_congr fun x ↦ by
      have hsub := multiSineKernel_succ_add_sub (ω := ![ω₁, ω₁, ω₂]) (z + ω₁) (0 : Fin 3)
        hω_vec hδ₂0 hδ_vec x
      rwa [hsucc] at hsub
  rw [bridgelandLogG_def, hshift_z, bridgelandLogH_def]; linear_combination -hcongr

/-- Multiplicative difference equation for `MultipleSine.bridgelandG`:
`bridgelandG (z + ω₁) ω₁ ω₂ / bridgelandG z ω₁ ω₂ = (bridgelandH (z + ω₁) ω₁ ω₂)⁻¹`. -/
theorem bridgelandG_add_left {z ω₁ ω₂ : ℂ}
    (hω₂_ne : ω₂ ≠ 0) (him_z : 0 < (z / ω₂).im) (him_add : 0 < ((z + ω₁) / ω₂).im)
    (hω₁_z : 0 < (ω₁ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re)
    (hω₁_add : 0 < (ω₁ * Complex.exp ((bridgelandTilt (z + ω₁) ω₂ : ℂ) * Complex.I)).re) :
    bridgelandG (z + ω₁) ω₁ ω₂ / bridgelandG z ω₁ ω₂ = (bridgelandH (z + ω₁) ω₁ ω₂)⁻¹ := by
  rw [bridgelandG_def, bridgelandG_def, bridgelandH_def, ← Complex.exp_sub,
    bridgelandLogG_add_left hω₂_ne him_z him_add hω₁_z hω₁_add, Complex.exp_neg]

/-- Second-order difference equation for `MultipleSine.bridgelandLogG`. -/
theorem bridgelandLogG_second_diff {z ω₁ ω₂ : ℂ} (hω₂_ne : ω₂ ≠ 0)
    (him_sub : 0 < ((z - ω₁) / ω₂).im) (him_z : 0 < (z / ω₂).im)
    (him_add : 0 < ((z + ω₁) / ω₂).im)
    (hω₁_sub : 0 < (ω₁ * Complex.exp ((bridgelandTilt (z - ω₁) ω₂ : ℂ) * Complex.I)).re)
    (hω₁_z : 0 < (ω₁ * Complex.exp ((bridgelandTilt z ω₂ : ℂ) * Complex.I)).re)
    (hω₁_add : 0 < (ω₁ * Complex.exp ((bridgelandTilt (z + ω₁) ω₂ : ℂ) * Complex.I)).re) :
    bridgelandLogG (z + ω₁) ω₁ ω₂ - 2 * bridgelandLogG z ω₁ ω₂ +
        bridgelandLogG (z - ω₁) ω₁ ω₂ =
      Complex.log (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω₂)) := by
  have hd1 := bridgelandLogG_add_left hω₂_ne him_z him_add hω₁_z hω₁_add
  have hd0 := bridgelandLogG_add_left hω₂_ne him_sub (by simpa using him_z) hω₁_sub
    (by simpa using hω₁_z)
  rw [sub_add_cancel] at hd0
  linear_combination hd1 - hd0 - bridgelandLogH_add_left hω₂_ne him_z him_add hω₁_z hω₁_add

/-- Specialized second-order difference equation for `MultipleSine.bridgelandLogG` when `ω₁ > 0`
is real, `ω₂ = 1`, and `0 < z.im`. -/
theorem bridgelandLogG_second_diff_pos {z : ℂ} {ω₁ : ℝ} (hω₁ : 0 < ω₁) (hz : 0 < z.im) :
    bridgelandLogG (z + (ω₁ : ℂ)) (ω₁ : ℂ) 1 - 2 * bridgelandLogG z (ω₁ : ℂ) 1 +
        bridgelandLogG (z - (ω₁ : ℂ)) (ω₁ : ℂ) 1 =
      Complex.log (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) := by
  have hre : ∀ w : ℂ, 0 < ((ω₁ : ℂ) * Complex.exp ((bridgelandTilt w 1 : ℂ) * Complex.I)).re :=
    fun w ↦ by
      rw [bridgelandTilt_one, re_real_mul_complex,
        show (Complex.exp ((canonicalTilt w 1 : ℂ) * Complex.I)).re = Real.cos (canonicalTilt w 1)
          by simp]
      exact mul_pos hω₁ (cos_canonicalTilt_pos w 1)
  simpa using bridgelandLogG_second_diff (z := z) (ω₁ := (ω₁ : ℂ)) (ω₂ := 1) one_ne_zero
    (by simpa using hz) (by simpa using hz) (by simpa using hz)
    (hre (z - (ω₁ : ℂ))) (hre z) (hre (z + (ω₁ : ℂ)))

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Concrete evaluation witness of `MultipleSine.bridgelandLogG_second_diff_pos` at
`z = I`, `ω₁ = 1`, `ω₂ = 1`. -/
theorem bridgelandLogG_second_diff_I_one :
    bridgelandLogG (Complex.I + 1) 1 1 - 2 * bridgelandLogG Complex.I 1 1 +
        bridgelandLogG (Complex.I - 1) 1 1 =
      Complex.log (1 - Complex.exp (-2 * (Real.pi : ℂ))) := by
  have h := bridgelandLogG_second_diff_pos (z := Complex.I) zero_lt_one (by simp)
  simpa [show 2 * (Real.pi : ℂ) * Complex.I * Complex.I = -2 * (Real.pi : ℂ) by
    rw [mul_assoc, Complex.I_mul_I]; ring] using h

/-- Concrete evaluation and nonvanishing witness for `MultipleSine.multipleSin` in rank `1`
at `z = 1 / 2 + I`, `ω = ![1]`, `φ = 0`, `δ = π / 2`: `sin_1(1 / 2 + I | 1) = 2 * cosh π ≠ 0`. -/
theorem multipleSin_half_add_I_ne_zero :
    multipleSin (1 / 2 + Complex.I) ![1] 0 (Real.pi / 2) = 2 * (Real.cosh Real.pi : ℂ) ∧
      multipleSin (1 / 2 + Complex.I) ![1] 0 (Real.pi / 2) ≠ 0 := by
  have h1 : multipleSin (1 / 2 + Complex.I) ![1] 0 (Real.pi / 2) =
      2 * Complex.sin ((Real.pi : ℂ) * (1 / 2 + Complex.I) / 1) :=
    multipleSin_one (by simp) (by simp) (by norm_num) (by norm_num) (by positivity)
      (by rw [poleHeight_def, norm_one, one_pow, div_one]; simp; linarith [Real.pi_pos])
  have hsin : Complex.sin ((Real.pi : ℂ) * (1 / 2 + Complex.I) / 1) =
      (Real.cosh Real.pi : ℂ) := by
    rw [div_one, mul_add, mul_one_div, add_comm, Complex.sin_add_pi_div_two]
    simp [Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [h1, hsin]
  exact ⟨rfl, mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.cosh_pos Real.pi).ne')⟩

/-- Sharpness witness for `MultipleSine.re_mul_exp_I_pos_of_mem_uIcc`: when `|φ₂ - φ₁| = 2π`,
positivity at `0` and `2π` does not imply positivity at `π ∈ [[0, 2π]]`. -/
theorem not_re_mul_exp_I_pos_of_two_pi :
    0 < ((1 : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)).re ∧
      0 < ((1 : ℂ) * Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I)).re ∧
      Real.pi ∈ [[(0 : ℝ), 2 * Real.pi]] ∧
      ¬ 0 < ((1 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I)).re := by
  refine ⟨by norm_num, by simp [Complex.exp_two_pi_mul_I], ?_, by simp [Complex.exp_pi_mul_I]⟩
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩

/-- Sharpness witness showing that `0 < (z / ω₂).im` cannot be omitted from
`MultipleSine.re_z_mul_exp_bridgelandTilt`: at `z = 0`, `ω₂ = 1`, equality fails. -/
theorem re_zero_mul_exp_bridgelandTilt_ne :
    ((0 : ℂ) * Complex.exp ((bridgelandTilt 0 1 : ℂ) * Complex.I)).re ≠
      ((1 : ℂ) * Complex.exp ((bridgelandTilt 0 1 : ℂ) * Complex.I)).re / 2 := by
  have hpos := re_omega_mul_exp_bridgelandTilt (z := 0) one_ne_zero
  simp only [zero_mul, Complex.zero_re]; linarith

end MultipleSine
