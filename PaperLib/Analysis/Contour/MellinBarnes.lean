module

public import PaperLib.Analysis.MellinTransform.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Mellin--Barnes Contour Integrals and Linear Substitutions

Oriented Banach-space-valued Mellin--Barnes contour integrals $\int_{\Gamma} F(s)\,ds$ along a
three-piece contour $\Gamma = \Gamma(c, \varphi_1, \varphi_2, \theta_1, \theta_2)$ consisting of an
incoming lower ray $r \mapsto (c + i\varphi_1) + r e^{i\theta_1}$, a middle vertical segment
$y \mapsto c + i y$ ($y \in [\varphi_1, \varphi_2]$), and an outgoing upper ray
$r \mapsto (c + i\varphi_2) + r e^{i\theta_2}$ ($r \in (0, \infty)$), together with vertical and
loop specializations, inverse Mellin bridges, linear substitutions ($s \mapsto -s$,
$s \mapsto s + \sigma$, $s \mapsto k s$ for $k > 0$), and concrete evaluation witnesses.

## Main declarations

- `Complex.mellinBarnesRayPoint`, `Complex.mellinBarnesRayTangent`,
  `Complex.mellinBarnesContourIntegral`, `Complex.mellinBarnesVertical`,
  `Complex.mellinBarnesLeftLoop`, `Complex.mellinBarnesRightLoop`, `Complex.mellinBarnesIntegrable`
- `Complex.mellinBarnesIntegrable_period`, `Complex.mellinBarnesContourIntegral_period`,
  `Complex.norm_mellinBarnesContourIntegral_le`,
  `ContinuousLinearMap.map_mellinBarnesContourIntegral`
- `Complex.mellinBarnesIntegrable_vertical_iff`, `Complex.mellinBarnesVertical_eq_integral`,
  `Complex.div_two_pi_I_mellinBarnesVertical_eq_holomorphicMellinInv`,
  `Complex.div_two_pi_I_mellinBarnesVertical_eq_mellinInv`
- `Complex.mellinBarnesIntegrable_comp_neg_iff`, `Complex.mellinBarnesContourIntegral_comp_neg`,
  `Complex.mellinBarnesVertical_comp_neg`, `Complex.mellinBarnesLeftLoop_comp_neg`,
  `Complex.mellinBarnesRightLoop_comp_neg`, `Complex.mellinBarnesIntegrable_comp_add_iff`,
  `Complex.mellinBarnesContourIntegral_comp_add`, `Complex.mellinBarnesVertical_comp_add`,
  `Complex.mellinBarnesLeftLoop_comp_add`, `Complex.mellinBarnesRightLoop_comp_add`,
  `Complex.mellinBarnesIntegrable_comp_mul_iff`,
  `Complex.smul_mellinBarnesContourIntegral_comp_mul`,
  `Complex.smul_mellinBarnesVertical_comp_mul`, `Complex.smul_mellinBarnesLeftLoop_comp_mul`,
  `Complex.smul_mellinBarnesRightLoop_comp_mul`
- `Complex.mellinBarnesIntegrable_vertical_exp_sq`, `Complex.mellinBarnesVertical_exp_sq`,
  `Complex.not_mellinBarnesIntegrable_vertical_const_one`
-/

public section

open MeasureTheory Set Filter Metric
open scoped Interval Real Topology

namespace Complex

/-! ### Parameterizations and contour integral definitions -/

section Definitions

/-- Point $z_0 + r e^{i\theta}$ along the ray from $z_0$ at angle $\theta$. -/
noncomputable def mellinBarnesRayPoint (z₀ : ℂ) (θ r : ℝ) : ℂ :=
  z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- Function-level unfolding of `Complex.mellinBarnesRayPoint`. -/
theorem mellinBarnesRayPoint_def (z₀ : ℂ) (θ : ℝ) :
    mellinBarnesRayPoint z₀ θ = fun r : ℝ ↦ z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

/-- Pointwise evaluation of `Complex.mellinBarnesRayPoint`. -/
@[simp, grind =]
theorem mellinBarnesRayPoint_apply (z₀ : ℂ) (θ r : ℝ) :
    mellinBarnesRayPoint z₀ θ r = z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- Unit direction vector $e^{i\theta}$ of a Mellin--Barnes ray at angle $\theta$. -/
noncomputable def mellinBarnesRayTangent (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

/-- Function-level unfolding of `Complex.mellinBarnesRayTangent`. -/
theorem mellinBarnesRayTangent_def :
    mellinBarnesRayTangent = fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- Pointwise evaluation of `Complex.mellinBarnesRayTangent`. -/
@[simp, grind =]
theorem mellinBarnesRayTangent_apply (θ : ℝ) :
    mellinBarnesRayTangent θ = Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- Starting point of `mellinBarnesRayPoint z₀ θ` at `r = 0`. -/
theorem mellinBarnesRayPoint_zero (z₀ : ℂ) (θ : ℝ) : mellinBarnesRayPoint z₀ θ 0 = z₀ := by simp

/-- Real part of `mellinBarnesRayPoint z₀ θ r`. -/
theorem mellinBarnesRayPoint_re (z₀ : ℂ) (θ r : ℝ) :
    (mellinBarnesRayPoint z₀ θ r).re = z₀.re + r * Real.cos θ := by
  rw [mellinBarnesRayPoint_apply, mul_comm Complex.I]; simp [Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `mellinBarnesRayPoint z₀ θ r`. -/
theorem mellinBarnesRayPoint_im (z₀ : ℂ) (θ r : ℝ) :
    (mellinBarnesRayPoint z₀ θ r).im = z₀.im + r * Real.sin θ := by
  rw [mellinBarnesRayPoint_apply, mul_comm Complex.I]; simp [Complex.exp_ofReal_mul_I_im]

/-- Distance from `z₀` along the ray `mellinBarnesRayPoint z₀ θ r` for `0 ≤ r`. -/
theorem norm_mellinBarnesRayPoint_sub (z₀ : ℂ) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖mellinBarnesRayPoint z₀ θ r - z₀‖ = r := by
  rw [mellinBarnesRayPoint_apply, add_sub_cancel_left, norm_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Continuity of `mellinBarnesRayPoint z₀ θ`. -/
theorem continuous_mellinBarnesRayPoint (z₀ : ℂ) (θ : ℝ) :
    Continuous (mellinBarnesRayPoint z₀ θ) := by rw [mellinBarnesRayPoint_def]; fun_prop

/-- Translation identity for `mellinBarnesRayPoint`. -/
theorem mellinBarnesRayPoint_add (z₀ σ : ℂ) (θ r : ℝ) :
    mellinBarnesRayPoint z₀ θ r + σ = mellinBarnesRayPoint (z₀ + σ) θ r := by
  simp only [mellinBarnesRayPoint_apply]; ring

/-- Real scaling identity for `mellinBarnesRayPoint`. -/
theorem ofReal_mul_mellinBarnesRayPoint (k : ℝ) (z₀ : ℂ) (θ r : ℝ) :
    (k : ℂ) * mellinBarnesRayPoint z₀ θ r = mellinBarnesRayPoint ((k : ℂ) * z₀) θ (k * r) := by
  simp only [mellinBarnesRayPoint_apply]; push_cast; ring

/-- The ray tangent `mellinBarnesRayTangent θ` has unit modulus. -/
theorem norm_mellinBarnesRayTangent (θ : ℝ) : ‖mellinBarnesRayTangent θ‖ = 1 := by
  rw [mellinBarnesRayTangent_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- `mellinBarnesRayTangent θ` is always nonzero. -/
theorem mellinBarnesRayTangent_ne_zero (θ : ℝ) : mellinBarnesRayTangent θ ≠ 0 := by
  rw [mellinBarnesRayTangent_apply]; exact Complex.exp_ne_zero _

/-- Value of `mellinBarnesRayTangent` at `0`. -/
theorem mellinBarnesRayTangent_zero : mellinBarnesRayTangent 0 = 1 := by simp

/-- Value of `mellinBarnesRayTangent` at `π`. -/
theorem mellinBarnesRayTangent_pi : mellinBarnesRayTangent Real.pi = -1 := by
  rw [mellinBarnesRayTangent_apply, mul_comm Complex.I, Complex.exp_pi_mul_I]

/-- Value of `mellinBarnesRayTangent` at `-π`. -/
theorem mellinBarnesRayTangent_neg_pi : mellinBarnesRayTangent (-Real.pi) = -1 := by
  rw [mellinBarnesRayTangent_apply, Complex.ofReal_neg, mul_neg, Complex.exp_neg,
    mul_comm Complex.I, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Value of `mellinBarnesRayTangent` at `π / 2`. -/
theorem mellinBarnesRayTangent_pi_div_two : mellinBarnesRayTangent (Real.pi / 2) = Complex.I := by
  rw [mellinBarnesRayTangent_apply, mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

/-- Value of `mellinBarnesRayTangent` at `-π / 2`. -/
theorem mellinBarnesRayTangent_neg_pi_div_two :
    mellinBarnesRayTangent (-Real.pi / 2) = -Complex.I := by
  rw [mellinBarnesRayTangent_apply, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    show Complex.I * (-(Real.pi : ℂ) / 2) = -(((Real.pi : ℂ) / 2) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Shifting a ray angle by `π` negates `mellinBarnesRayTangent`. -/
theorem mellinBarnesRayTangent_add_pi (θ : ℝ) :
    mellinBarnesRayTangent (θ + Real.pi) = -mellinBarnesRayTangent θ := by
  rw [mellinBarnesRayTangent_apply, mellinBarnesRayTangent_apply]; push_cast
  rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring

/-- Shifting a ray angle by `-π` negates `mellinBarnesRayTangent`. -/
theorem mellinBarnesRayTangent_sub_pi (θ : ℝ) :
    mellinBarnesRayTangent (θ - Real.pi) = -mellinBarnesRayTangent θ := by
  have h := mellinBarnesRayTangent_add_pi (θ - Real.pi)
  rw [sub_add_cancel] at h; rw [h, neg_neg]

/-- Periodicity of `mellinBarnesRayTangent` under `+ 2π`. -/
theorem mellinBarnesRayTangent_add_two_pi (θ : ℝ) :
    mellinBarnesRayTangent (θ + 2 * Real.pi) = mellinBarnesRayTangent θ := by
  rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring,
    mellinBarnesRayTangent_add_pi, mellinBarnesRayTangent_add_pi, neg_neg]

/-- Periodicity of `mellinBarnesRayTangent` under integer multiples of `2π`. -/
theorem mellinBarnesRayTangent_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    mellinBarnesRayTangent (θ + k * (2 * Real.pi)) = mellinBarnesRayTangent θ := by
  rw [mellinBarnesRayTangent_apply, mellinBarnesRayTangent_apply]; push_cast
  rw [show Complex.I * ((θ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ))) =
      Complex.I * (θ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity of `mellinBarnesRayPoint` under `+ 2π`. -/
theorem mellinBarnesRayPoint_add_two_pi (z₀ : ℂ) (θ r : ℝ) :
    mellinBarnesRayPoint z₀ (θ + 2 * Real.pi) r = mellinBarnesRayPoint z₀ θ r := by
  simp only [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply,
    mellinBarnesRayTangent_add_two_pi]

/-- Periodicity of `mellinBarnesRayPoint` under integer multiples of `2π`. -/
theorem mellinBarnesRayPoint_add_int_mul_two_pi (z₀ : ℂ) (θ : ℝ) (k : ℤ) (r : ℝ) :
    mellinBarnesRayPoint z₀ (θ + k * (2 * Real.pi)) r = mellinBarnesRayPoint z₀ θ r := by
  simp only [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply,
    mellinBarnesRayTangent_add_int_mul_two_pi]

/-- Negation identity for `mellinBarnesRayPoint`. -/
theorem neg_mellinBarnesRayPoint (z₀ : ℂ) (θ r : ℝ) :
    -mellinBarnesRayPoint z₀ θ r = mellinBarnesRayPoint (-z₀) (θ + Real.pi) r := by
  simp only [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply,
    mellinBarnesRayTangent_add_pi]; ring

section IntegrableDef
variable {H : Type*} [NormedAddCommGroup H]

/-- Branchwise Bochner integrability along the Mellin--Barnes contour `(c, φ₁, φ₂, θ₁, θ₂)`. -/
def mellinBarnesIntegrable (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) : Prop :=
  IntegrableOn (fun r ↦ F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r))
      (Set.Ioi 0) ∧
    IntervalIntegrable (fun y ↦ F ((c : ℂ) + (y : ℂ) * Complex.I)) volume φ₁ φ₂ ∧
    IntegrableOn (fun r ↦ F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r))
      (Set.Ioi 0)

/-- Definitional characterization of `Complex.mellinBarnesIntegrable`. -/
@[simp, grind =]
theorem mellinBarnesIntegrable_iff (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F ↔
      IntegrableOn (fun r ↦ F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r))
          (Set.Ioi 0) ∧
        IntervalIntegrable (fun y ↦ F ((c : ℂ) + (y : ℂ) * Complex.I)) volume φ₁ φ₂ ∧
        IntegrableOn (fun r ↦ F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r))
          (Set.Ioi 0) := by rfl

end IntegrableDef

section ContourDefs
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Oriented Mellin--Barnes contour integral along `(c, φ₁, φ₂, θ₁, θ₂)`. -/
noncomputable def mellinBarnesContourIntegral (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) : H :=
  (∫ r in Set.Ioi (0 : ℝ), (-mellinBarnesRayTangent θ₁) •
      F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r)) +
    (∫ y in φ₁..φ₂, Complex.I • F ((c : ℂ) + (y : ℂ) * Complex.I)) +
    (∫ r in Set.Ioi (0 : ℝ), mellinBarnesRayTangent θ₂ •
      F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r))

/-- Function-level unfolding of `Complex.mellinBarnesContourIntegral`. -/
theorem mellinBarnesContourIntegral_def (c φ₁ φ₂ θ₁ θ₂ : ℝ) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ = fun F : ℂ → H ↦
      (∫ r in Set.Ioi (0 : ℝ), (-mellinBarnesRayTangent θ₁) •
          F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r)) +
        (∫ y in φ₁..φ₂, Complex.I • F ((c : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ r in Set.Ioi (0 : ℝ), mellinBarnesRayTangent θ₂ •
          F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r)) := by rfl

/-- Evaluation equation for `Complex.mellinBarnesContourIntegral`. -/
@[grind =] theorem mellinBarnesContourIntegral_apply (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F =
      (∫ r in Set.Ioi (0 : ℝ), (-mellinBarnesRayTangent θ₁) •
          F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r)) +
        (∫ y in φ₁..φ₂, Complex.I • F ((c : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ r in Set.Ioi (0 : ℝ), mellinBarnesRayTangent θ₂ •
          F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r)) := by rfl

/-- Upward vertical Mellin--Barnes contour integral along $\mathrm{Re}\,s = c$. -/
noncomputable def mellinBarnesVertical (c : ℝ) (F : ℂ → H) : H :=
  mellinBarnesContourIntegral c 0 0 (-Real.pi / 2) (Real.pi / 2) F

/-- Function-level unfolding of `Complex.mellinBarnesVertical`. -/
theorem mellinBarnesVertical_def (c : ℝ) :
    mellinBarnesVertical c =
      fun F : ℂ → H ↦ mellinBarnesContourIntegral c 0 0 (-Real.pi / 2) (Real.pi / 2) F := by rfl

/-- Evaluation equation for `Complex.mellinBarnesVertical`. -/
@[grind =] theorem mellinBarnesVertical_apply (c : ℝ) (F : ℂ → H) :
    mellinBarnesVertical c F =
      mellinBarnesContourIntegral c 0 0 (-Real.pi / 2) (Real.pi / 2) F := by rfl

/-- Positively oriented left-opening Mellin--Barnes loop contour integral. -/
noncomputable def mellinBarnesLeftLoop (c φ₁ φ₂ : ℝ) (F : ℂ → H) : H :=
  mellinBarnesContourIntegral c φ₁ φ₂ (-Real.pi) Real.pi F

/-- Function-level unfolding of `Complex.mellinBarnesLeftLoop`. -/
theorem mellinBarnesLeftLoop_def (c φ₁ φ₂ : ℝ) :
    mellinBarnesLeftLoop c φ₁ φ₂ =
      fun F : ℂ → H ↦ mellinBarnesContourIntegral c φ₁ φ₂ (-Real.pi) Real.pi F := by rfl

/-- Evaluation equation for `Complex.mellinBarnesLeftLoop`. -/
@[grind =] theorem mellinBarnesLeftLoop_apply (c φ₁ φ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesLeftLoop c φ₁ φ₂ F =
      mellinBarnesContourIntegral c φ₁ φ₂ (-Real.pi) Real.pi F := by rfl

/-- Positively oriented right-opening Mellin--Barnes loop contour integral. -/
noncomputable def mellinBarnesRightLoop (c φ₁ φ₂ : ℝ) (F : ℂ → H) : H :=
  -mellinBarnesContourIntegral c φ₁ φ₂ 0 0 F

/-- Function-level unfolding of `Complex.mellinBarnesRightLoop`. -/
theorem mellinBarnesRightLoop_def (c φ₁ φ₂ : ℝ) :
    mellinBarnesRightLoop c φ₁ φ₂ =
      fun F : ℂ → H ↦ -mellinBarnesContourIntegral c φ₁ φ₂ 0 0 F := by rfl

/-- Evaluation equation for `Complex.mellinBarnesRightLoop`. -/
@[grind =] theorem mellinBarnesRightLoop_apply (c φ₁ φ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesRightLoop c φ₁ φ₂ F = -mellinBarnesContourIntegral c φ₁ φ₂ 0 0 F := by rfl

end ContourDefs
end Definitions

/-! ### Basic integrability, periodicity, linearity, and norm bounds -/

section BasicAPI
section IntegrableAPI
variable {H : Type*} [NormedAddCommGroup H]

/-- Periodicity of `mellinBarnesIntegrable` under integer multiples of `2π`. -/
theorem mellinBarnesIntegrable_period (c φ₁ φ₂ θ₁ θ₂ : ℝ) (k₁ k₂ : ℤ) (F : ℂ → H) :
    mellinBarnesIntegrable c φ₁ φ₂ (θ₁ + k₁ * (2 * Real.pi)) (θ₂ + k₂ * (2 * Real.pi)) F ↔
      mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F := by
  simp only [mellinBarnesIntegrable_iff, mellinBarnesRayPoint_add_int_mul_two_pi]

/-- The zero function is integrable along any Mellin--Barnes contour. -/
theorem mellinBarnesIntegrable_zero (c φ₁ φ₂ θ₁ θ₂ : ℝ) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun _ : ℂ ↦ (0 : H)) := by
  rw [mellinBarnesIntegrable_iff]
  exact ⟨integrableOn_zero, IntervalIntegrable.zero, integrableOn_zero⟩

/-- Negation preserves Mellin--Barnes contour integrability. -/
theorem mellinBarnesIntegrable.neg {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F : ℂ → H}
    (hF : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun s ↦ -F s) := by
  rw [mellinBarnesIntegrable_iff] at hF ⊢; exact ⟨hF.1.neg, hF.2.1.neg, hF.2.2.neg⟩

/-- Addition preserves Mellin--Barnes contour integrability. -/
theorem mellinBarnesIntegrable.add {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₁)
    (h₂ : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₂) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F₁ s + F₂ s) := by
  rw [mellinBarnesIntegrable_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.add h₂.2.2⟩

/-- Subtraction preserves Mellin--Barnes contour integrability. -/
theorem mellinBarnesIntegrable.sub {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₁)
    (h₂ : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₂) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F₁ s - F₂ s) := by
  rw [mellinBarnesIntegrable_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, h₁.2.2.sub h₂.2.2⟩

/-- Congruence along the three contour branches preserves `mellinBarnesIntegrable`. -/
theorem mellinBarnesIntegrable.congr {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F₁ F₂ : ℂ → H}
    (hF : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₁)
    (hlo : ∀ r ∈ Set.Ioi (0 : ℝ),
      F₁ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r) =
        F₂ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r))
    (hmid : ∀ y ∈ Set.uIcc φ₁ φ₂,
      F₁ ((c : ℂ) + (y : ℂ) * Complex.I) = F₂ ((c : ℂ) + (y : ℂ) * Complex.I))
    (hhi : ∀ r ∈ Set.Ioi (0 : ℝ),
      F₁ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r) =
        F₂ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r)) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₂ := by
  rw [mellinBarnesIntegrable_iff] at hF ⊢
  refine ⟨hF.1.congr_fun hlo measurableSet_Ioi, ⟨?_, ?_⟩, hF.2.2.congr_fun hhi measurableSet_Ioi⟩
  · exact hF.2.1.1.congr_fun
      (fun y hy ↦ hmid y (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc hy)) measurableSet_Ioc
  · exact hF.2.1.2.congr_fun
      (fun y hy ↦ hmid y (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc' hy)) measurableSet_Ioc

end IntegrableAPI

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Scalar multiplication preserves Mellin--Barnes contour integrability. -/
theorem mellinBarnesIntegrable.smul {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F : ℂ → H}
    (a : ℂ) (hF : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun s ↦ a • F s) := by
  rw [mellinBarnesIntegrable_iff] at hF ⊢; exact ⟨hF.1.smul a, hF.2.1.smul a, hF.2.2.smul a⟩

/-- Postcomposition by a continuous linear map preserves `mellinBarnesIntegrable`. -/
theorem mellinBarnesIntegrable.continuousLinearMap_comp
    {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    (L : H →L[ℂ] H') {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F : ℂ → H}
    (hF : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun s ↦ L (F s)) := by
  rw [mellinBarnesIntegrable_iff] at hF ⊢
  exact ⟨L.integrable_comp hF.1, ⟨L.integrable_comp hF.2.1.1, L.integrable_comp hF.2.1.2⟩,
    L.integrable_comp hF.2.2⟩

/-- Periodicity of `mellinBarnesContourIntegral` under integer multiples of `2π`. -/
theorem mellinBarnesContourIntegral_period (c φ₁ φ₂ θ₁ θ₂ : ℝ) (k₁ k₂ : ℤ) (F : ℂ → H) :
    mellinBarnesContourIntegral c φ₁ φ₂ (θ₁ + k₁ * (2 * Real.pi)) (θ₂ + k₂ * (2 * Real.pi)) F =
      mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F := by
  simp only [mellinBarnesContourIntegral_apply, mellinBarnesRayTangent_add_int_mul_two_pi,
    mellinBarnesRayPoint_add_int_mul_two_pi]

/-- Evaluation on the zero function vanishes. -/
@[simp]
theorem mellinBarnesContourIntegral_zero (c φ₁ φ₂ θ₁ θ₂ : ℝ) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun _ : ℂ ↦ (0 : H)) = 0 := by
  simp [mellinBarnesContourIntegral_apply]

/-- Negation equivariance of `mellinBarnesContourIntegral`. -/
theorem mellinBarnesContourIntegral_neg (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ -F s) =
      -mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F := by
  simp only [mellinBarnesContourIntegral_apply, smul_neg, integral_neg,
    intervalIntegral.integral_neg]; abel

/-- Scalar homogeneity of `mellinBarnesContourIntegral`. -/
theorem mellinBarnesContourIntegral_smul (c φ₁ φ₂ θ₁ θ₂ : ℝ) (a : ℂ) (F : ℂ → H) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ a • F s) =
      a • mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F := by
  simp only [mellinBarnesContourIntegral_apply, smul_comm _ a, integral_smul,
    intervalIntegral.integral_smul, smul_add]

/-- Additivity of `mellinBarnesContourIntegral` on integrable functions. -/
theorem mellinBarnesContourIntegral_add {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₁)
    (h₂ : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₂) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F₁ s + F₂ s) =
      mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F₁ +
        mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F₂ := by
  rw [mellinBarnesIntegrable_iff] at h₁ h₂
  simp only [mellinBarnesContourIntegral_apply, integral_smul, intervalIntegral.integral_smul]
  rw [integral_add h₁.1 h₂.1, intervalIntegral.integral_add h₁.2.1 h₂.2.1,
    integral_add h₁.2.2 h₂.2.2]
  simp only [smul_add]; abel

/-- Subtraction compatibility of `mellinBarnesContourIntegral` on integrable functions. -/
theorem mellinBarnesContourIntegral_sub {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₁)
    (h₂ : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F₂) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F₁ s - F₂ s) =
      mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F₁ -
        mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F₂ := by
  simp only [sub_eq_add_neg, mellinBarnesContourIntegral_add h₁ h₂.neg,
    mellinBarnesContourIntegral_neg]

/-- Pointwise congruence along the three contour branches for `mellinBarnesContourIntegral`. -/
theorem mellinBarnesContourIntegral_congr {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F₁ F₂ : ℂ → H}
    (hlo : ∀ r ∈ Set.Ioi (0 : ℝ),
      F₁ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r) =
        F₂ (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r))
    (hmid : ∀ y ∈ Set.uIcc φ₁ φ₂,
      F₁ ((c : ℂ) + (y : ℂ) * Complex.I) = F₂ ((c : ℂ) + (y : ℂ) * Complex.I))
    (hhi : ∀ r ∈ Set.Ioi (0 : ℝ),
      F₁ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r) =
        F₂ (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r)) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F₁ =
      mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F₂ := by
  rw [mellinBarnesContourIntegral_apply, mellinBarnesContourIntegral_apply]
  congr 1
  · congr 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hlo r hr]
    · exact intervalIntegral.integral_congr fun y hy ↦ by rw [hmid y hy]
  · exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hhi r hr]

private lemma norm_unit_smul_setIntegral_le (s : Set ℝ) {u : ℂ} (hu : ‖u‖ = 1) (f : ℝ → H) :
    ‖∫ r in s, u • f r‖ ≤ ∫ r in s, ‖f r‖ :=
  (norm_integral_le_integral_norm _).trans_eq <| by congr 1 with r; simp [norm_smul, hu]

/-- Norm-by-arclength bound for `mellinBarnesContourIntegral`. -/
theorem norm_mellinBarnesContourIntegral_le (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    ‖mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F‖ ≤
      (∫ r in Set.Ioi (0 : ℝ),
          ‖F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r)‖) +
        |∫ y in φ₁..φ₂, ‖F ((c : ℂ) + (y : ℂ) * Complex.I)‖| +
        (∫ r in Set.Ioi (0 : ℝ),
          ‖F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r)‖) := by
  rw [mellinBarnesContourIntegral_apply]
  have h1 := norm_unit_smul_setIntegral_le (Set.Ioi (0 : ℝ)) (u := -mellinBarnesRayTangent θ₁)
    (by rw [norm_neg, norm_mellinBarnesRayTangent])
    (fun r ↦ F (mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r))
  have h2 : ‖∫ y in φ₁..φ₂, Complex.I • F ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      |∫ y in φ₁..φ₂, ‖F ((c : ℂ) + (y : ℂ) * Complex.I)‖| :=
    intervalIntegral.norm_integral_le_abs_integral_norm.trans_eq <| by
      congr 2 with y; simp [norm_smul]
  have h3 := norm_unit_smul_setIntegral_le (Set.Ioi (0 : ℝ)) (u := mellinBarnesRayTangent θ₂)
    (norm_mellinBarnesRayTangent θ₂)
    (fun r ↦ F (mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r))
  exact norm_add₃_le.trans (add_le_add_three h1 h2 h3)

/-- Vertical contour integral of the zero function vanishes. -/
@[simp] theorem mellinBarnesVertical_zero (c : ℝ) :
    mellinBarnesVertical c (fun _ : ℂ ↦ (0 : H)) = 0 := by simp [mellinBarnesVertical_apply]

/-- Negation equivariance of `mellinBarnesVertical`. -/
theorem mellinBarnesVertical_neg (c : ℝ) (F : ℂ → H) :
    mellinBarnesVertical c (fun s ↦ -F s) = -mellinBarnesVertical c F := by
  simp only [mellinBarnesVertical_apply, mellinBarnesContourIntegral_neg]

/-- Scalar homogeneity of `mellinBarnesVertical`. -/
theorem mellinBarnesVertical_smul (c : ℝ) (a : ℂ) (F : ℂ → H) :
    mellinBarnesVertical c (fun s ↦ a • F s) = a • mellinBarnesVertical c F := by
  simp only [mellinBarnesVertical_apply, mellinBarnesContourIntegral_smul]

/-- Additivity of `mellinBarnesVertical` on vertically integrable functions. -/
theorem mellinBarnesVertical_add {c : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2) F₁)
    (h₂ : mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2) F₂) :
    mellinBarnesVertical c (fun s ↦ F₁ s + F₂ s) =
      mellinBarnesVertical c F₁ + mellinBarnesVertical c F₂ := by
  simp only [mellinBarnesVertical_apply, mellinBarnesContourIntegral_add h₁ h₂]

/-- Subtraction compatibility of `mellinBarnesVertical` on vertically integrable functions. -/
theorem mellinBarnesVertical_sub {c : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2) F₁)
    (h₂ : mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2) F₂) :
    mellinBarnesVertical c (fun s ↦ F₁ s - F₂ s) =
      mellinBarnesVertical c F₁ - mellinBarnesVertical c F₂ := by
  simp only [mellinBarnesVertical_apply, mellinBarnesContourIntegral_sub h₁ h₂]

/-- Left-loop contour integral of the zero function vanishes. -/
@[simp] theorem mellinBarnesLeftLoop_zero (c φ₁ φ₂ : ℝ) :
    mellinBarnesLeftLoop c φ₁ φ₂ (fun _ : ℂ ↦ (0 : H)) = 0 := by simp [mellinBarnesLeftLoop_apply]

/-- Right-loop contour integral of the zero function vanishes. -/
@[simp] theorem mellinBarnesRightLoop_zero (c φ₁ φ₂ : ℝ) :
    mellinBarnesRightLoop c φ₁ φ₂ (fun _ : ℂ ↦ (0 : H)) = 0 := by
  simp [mellinBarnesRightLoop_apply]

end BasicAPI
end Complex

namespace ContinuousLinearMap
open Complex MeasureTheory

variable {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [NormedSpace ℂ H'] [CompleteSpace H'] (L : H →L[ℂ] H')

/-- Continuous $\mathbb{C}$-linear maps commute with `Complex.mellinBarnesContourIntegral`. -/
theorem map_mellinBarnesContourIntegral {c φ₁ φ₂ θ₁ θ₂ : ℝ} {F : ℂ → H}
    (hF : mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ F) :
    L (mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ F) =
      mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ L (F s)) := by
  rw [mellinBarnesIntegrable_iff] at hF
  simp only [mellinBarnesContourIntegral_apply, integral_smul, intervalIntegral.integral_smul,
    map_add, map_smul, L.integral_comp_comm hF.1, L.intervalIntegral_comp_comm hF.2.1,
    L.integral_comp_comm hF.2.2]

/-- Continuous $\mathbb{C}$-linear maps commute with `Complex.mellinBarnesVertical`. -/
theorem map_mellinBarnesVertical {c : ℝ} {F : ℂ → H}
    (hF : mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2) F) :
    L (mellinBarnesVertical c F) = mellinBarnesVertical c (fun s ↦ L (F s)) := by
  simpa only [mellinBarnesVertical_apply] using L.map_mellinBarnesContourIntegral hF

/-- Continuous $\mathbb{C}$-linear maps commute with `Complex.mellinBarnesLeftLoop`. -/
theorem map_mellinBarnesLeftLoop {c φ₁ φ₂ : ℝ} {F : ℂ → H}
    (hF : mellinBarnesIntegrable c φ₁ φ₂ (-Real.pi) Real.pi F) :
    L (mellinBarnesLeftLoop c φ₁ φ₂ F) = mellinBarnesLeftLoop c φ₁ φ₂ (fun s ↦ L (F s)) := by
  simpa only [mellinBarnesLeftLoop_apply] using L.map_mellinBarnesContourIntegral hF

/-- Continuous $\mathbb{C}$-linear maps commute with `Complex.mellinBarnesRightLoop`. -/
theorem map_mellinBarnesRightLoop {c φ₁ φ₂ : ℝ} {F : ℂ → H}
    (hF : mellinBarnesIntegrable c φ₁ φ₂ 0 0 F) :
    L (mellinBarnesRightLoop c φ₁ φ₂ F) = mellinBarnesRightLoop c φ₁ φ₂ (fun s ↦ L (F s)) := by
  simp only [mellinBarnesRightLoop_apply, map_neg, L.map_mellinBarnesContourIntegral hF]

end ContinuousLinearMap

namespace Complex

/-! ### Vertical integral equivalence and Mellin inversion bridge -/

section VerticalBridge

private lemma rayPoint_neg_pi_div_two_eq (c φ r : ℝ) :
    mellinBarnesRayPoint ((c : ℂ) + (φ : ℂ) * Complex.I) (-Real.pi / 2) r =
      (c : ℂ) + ((φ - r : ℝ) : ℂ) * Complex.I := by
  rw [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply,
    mellinBarnesRayTangent_neg_pi_div_two]; push_cast; ring

private lemma rayPoint_pi_div_two_eq (c φ r : ℝ) :
    mellinBarnesRayPoint ((c : ℂ) + (φ : ℂ) * Complex.I) (Real.pi / 2) r =
      (c : ℂ) + ((φ + r : ℝ) : ℂ) * Complex.I := by
  rw [mellinBarnesRayPoint_apply, ← mellinBarnesRayTangent_apply,
    mellinBarnesRayTangent_pi_div_two]; push_cast; ring

private lemma integrableOn_comp_neg_Ioi_iff {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) :
    IntegrableOn (fun r : ℝ ↦ g (-r)) (Set.Ioi 0) ↔ IntegrableOn g (Set.Iic 0) := by
  have hA : MeasurableEmbedding (fun r : ℝ ↦ -r) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hpre : (fun r : ℝ ↦ -r) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by ext r; simp
  rw [← integrableOn_Ici_iff_integrableOn_Ioi, ← hpre]
  change IntegrableOn (g ∘ fun r : ℝ ↦ -r) ((fun r : ℝ ↦ -r) ⁻¹' Set.Iic 0) volume ↔ _
  rw [← hA.integrableOn_map_iff (μ := volume), Measure.map_neg_eq_self (volume : Measure ℝ)]

section VerticalIntegrable
variable {H : Type*} [NormedAddCommGroup H]

/-- Branchwise vertical Mellin--Barnes integrability is equivalent to whole-line
integrability along `t ↦ F (c + t * I)`. -/
theorem mellinBarnesIntegrable_vertical_iff (c : ℝ) (F : ℂ → H) :
    mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2) F ↔
      Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [mellinBarnesIntegrable_iff]
  have hlo : (fun r : ℝ ↦
      F (mellinBarnesRayPoint ((c : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) (-Real.pi / 2) r)) =
      fun r : ℝ ↦ F ((c : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) := by
    ext r; rw [rayPoint_neg_pi_div_two_eq, zero_sub]
  have hhi : (fun r : ℝ ↦
      F (mellinBarnesRayPoint ((c : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) (Real.pi / 2) r)) =
      fun r : ℝ ↦ F ((c : ℂ) + (r : ℂ) * Complex.I) := by
    ext r; rw [rayPoint_pi_div_two_eq, zero_add]
  rw [hlo, hhi, integrableOn_comp_neg_Ioi_iff (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))]
  refine ⟨fun ⟨hl, _, hr⟩ ↦ ?_, fun h ↦
    ⟨h.integrableOn, IntervalIntegrable.refl, h.integrableOn⟩⟩
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hl.union hr

end VerticalIntegrable

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private lemma setIntegral_comp_sub_left_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (φ : ℝ) :
    (∫ r in Set.Ioi (0 : ℝ), g (φ - r)) = ∫ t in Set.Iic φ, g t := by
  have h := integral_comp_neg_Ioi (0 : ℝ) (fun u : ℝ ↦ g (φ + u))
  simp only [neg_zero, ← sub_eq_add_neg] at h; rw [h]
  have hA : MeasurableEmbedding (fun u : ℝ ↦ φ + u) :=
    (Homeomorph.addLeft φ).isClosedEmbedding.measurableEmbedding
  have hmap := hA.setIntegral_map (μ := volume) g (Set.Iic φ)
  have hpre : (fun u : ℝ ↦ φ + u) ⁻¹' Set.Iic φ = Set.Iic (0 : ℝ) := by ext u; simp
  rw [MeasureTheory.map_add_left_eq_self (volume : Measure ℝ) φ, hpre] at hmap; exact hmap.symm

private lemma setIntegral_comp_add_left_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (φ : ℝ) :
    (∫ r in Set.Ioi (0 : ℝ), g (φ + r)) = ∫ t in Set.Ioi φ, g t := by
  have hA : MeasurableEmbedding (fun u : ℝ ↦ φ + u) :=
    (Homeomorph.addLeft φ).isClosedEmbedding.measurableEmbedding
  have hmap := hA.setIntegral_map (μ := volume) g (Set.Ioi φ)
  have hpre : (fun u : ℝ ↦ φ + u) ⁻¹' Set.Ioi φ = Set.Ioi (0 : ℝ) := by ext u; simp
  rw [MeasureTheory.map_add_left_eq_self (volume : Measure ℝ) φ, hpre] at hmap; exact hmap.symm

/-- Collapsing arbitrary intermediate heights `(φ₁, φ₂)` on a vertical Mellin--Barnes contour
(`θ₁ = -π / 2`, `θ₂ = π / 2`) when `t ↦ F (c + t * I)` is integrable. -/
theorem mellinBarnesContourIntegral_vertical_of_integrable {c : ℝ} (φ₁ φ₂ : ℝ) {F : ℂ → H}
    (hF : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))) :
    mellinBarnesContourIntegral c φ₁ φ₂ (-Real.pi / 2) (Real.pi / 2) F =
      ∫ t : ℝ, Complex.I • F ((c : ℂ) + (t : ℂ) * Complex.I) := by
  let g : ℝ → H := fun t ↦ Complex.I • F ((c : ℂ) + (t : ℂ) * Complex.I)
  have hg : Integrable g := hF.smul Complex.I
  rw [mellinBarnesContourIntegral_apply]
  simp_rw [mellinBarnesRayTangent_neg_pi_div_two, neg_neg, rayPoint_neg_pi_div_two_eq,
    mellinBarnesRayTangent_pi_div_two, rayPoint_pi_div_two_eq]
  change (∫ r in Set.Ioi (0 : ℝ), g (φ₁ - r)) + (∫ y in φ₁..φ₂, g y) +
      (∫ r in Set.Ioi (0 : ℝ), g (φ₂ + r)) = ∫ t : ℝ, g t
  rw [setIntegral_comp_sub_left_Ioi, integral_Iic_eq_integral_Iio,
    setIntegral_comp_add_left_Ioi, ← integral_Ici_eq_integral_Ioi,
    ← intervalIntegral.integral_Iio_sub_Iio' hg.integrableOn hg.integrableOn]
  have hsum : (∫ t in Set.Iio φ₁, g t) +
      ((∫ t in Set.Iio φ₂, g t) - (∫ t in Set.Iio φ₁, g t)) + (∫ t in Set.Ici φ₂, g t) =
      (∫ t in Set.Iio φ₂, g t) + ∫ t in Set.Ici φ₂, g t := by abel
  rw [hsum, intervalIntegral.integral_Iio_add_Ici hg.integrableOn hg.integrableOn]

/-- Exact equivalence between `mellinBarnesVertical c F` and `∫ t : ℝ, I • F (c + t * I)`. -/
theorem mellinBarnesVertical_eq_integral {c : ℝ} {F : ℂ → H}
    (hF : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))) :
    mellinBarnesVertical c F = ∫ t : ℝ, Complex.I • F ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rw [mellinBarnesVertical_apply]; exact mellinBarnesContourIntegral_vertical_of_integrable 0 0 hF

/-- Factored form `mellinBarnesVertical c F = Complex.I • ∫ t : ℝ, F (c + t * I)`. -/
theorem mellinBarnesVertical_eq_I_smul_integral {c : ℝ} {F : ℂ → H}
    (hF : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))) :
    mellinBarnesVertical c F = Complex.I • ∫ t : ℝ, F ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rw [mellinBarnesVertical_eq_integral hF, integral_smul]

/-- Norm bound for `mellinBarnesVertical c F` on vertically integrable functions. -/
theorem norm_mellinBarnesVertical_le {c : ℝ} {F : ℂ → H}
    (hF : Integrable (fun t : ℝ ↦ F ((c : ℂ) + (t : ℂ) * Complex.I))) :
    ‖mellinBarnesVertical c F‖ ≤ ∫ t : ℝ, ‖F ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [mellinBarnesVertical_eq_I_smul_integral hF, norm_smul, Complex.norm_I, one_mul]
  exact norm_integral_le_integral_norm _

/-- Bridge from `mellinBarnesVertical` to `MeasureTheory.holomorphicMellinInv` for `z ≠ 0`. -/
theorem div_two_pi_I_mellinBarnesVertical_eq_holomorphicMellinInv
    {c : ℝ} {φ : ℂ → H} {z : ℂ} (hz : z ≠ 0)
    (hφ : Integrable (fun t : ℝ ↦
      Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
        φ ((c : ℂ) + (t : ℂ) * Complex.I))) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • mellinBarnesVertical c (fun s ↦ z ^ (-s) • φ s) =
      MeasureTheory.holomorphicMellinInv c φ z := by
  have heq : (fun t : ℝ ↦
      z ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) • φ ((c : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
        φ ((c : ℂ) + (t : ℂ) * Complex.I) := by
    ext t; rw [Complex.cpow_def_of_ne_zero hz, mul_comm (Complex.log z)]
  rw [mellinBarnesVertical_eq_I_smul_integral (heq ▸ hφ), smul_smul, heq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = (2 * (Real.pi : ℂ))⁻¹ := by
    field_simp [hpi, Complex.I_ne_zero]
  rw [hcoeff, MeasureTheory.holomorphicMellinInv_apply]

/-- Bridge from `mellinBarnesVertical` to `mellinInv` for `x > 0`. -/
theorem div_two_pi_I_mellinBarnesVertical_eq_mellinInv
    {c x : ℝ} {φ : ℂ → H} (hx : 0 < x) (hφ : Complex.VerticalIntegrable φ c) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        mellinBarnesVertical c (fun s ↦ (x : ℂ) ^ (-s) • φ s) = mellinInv c φ x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hint : Integrable (fun t : ℝ ↦
      Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log (x : ℂ)) •
        φ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    refine (hφ.norm.const_mul (x ^ (-c))).mono'
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.log (x : ℂ))).aestronglyMeasurable.smul hφ.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    rw [mul_comm _ (Complex.log (x : ℂ)), ← Complex.cpow_def_of_ne_zero hx0, norm_smul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
  rw [div_two_pi_I_mellinBarnesVertical_eq_holomorphicMellinInv hx0 hint,
    MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv c φ hx]

end VerticalBridge

/-! ### Linear change of variables: reflection, translation, and positive scaling -/

section LinearTransformations

private lemma neg_verticalPt_eq (c y : ℝ) :
    -((c : ℂ) + (y : ℂ) * Complex.I) = ((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

private lemma add_sigma_verticalPt_eq (c y : ℝ) (σ : ℂ) :
    ((c : ℂ) + (y : ℂ) * Complex.I) + σ =
      ((c + σ.re : ℝ) : ℂ) + ((y + σ.im : ℝ) : ℂ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im σ]
  push_cast; ring

private lemma mul_verticalPt_eq (k c y : ℝ) :
    (k : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I) =
      ((k * c : ℝ) : ℂ) + ((k * y : ℝ) : ℂ) * Complex.I := by push_cast; ring

private lemma integrableOn_Ioi_zero_comp_mul_iff {E : Type*} [NormedAddCommGroup E]
    {k : ℝ} (hk : 0 < k) (g : ℝ → E) :
    IntegrableOn (fun r : ℝ ↦ g (k * r)) (Set.Ioi 0) ↔ IntegrableOn g (Set.Ioi 0) := by
  simpa [mul_zero] using MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0 hk

section LinearIntegrable
variable {H : Type*} [NormedAddCommGroup H]

/-- Integrability equivalence under reflection `s ↦ -s`. -/
theorem mellinBarnesIntegrable_comp_neg_iff (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F (-s)) ↔
      mellinBarnesIntegrable (-c) (-φ₂) (-φ₁) (θ₂ + Real.pi) (θ₁ + Real.pi) F := by
  rw [mellinBarnesIntegrable_iff, mellinBarnesIntegrable_iff]
  simp_rw [neg_mellinBarnesRayPoint, neg_verticalPt_eq]
  let g : ℝ → H := fun u ↦ F (((-c : ℝ) : ℂ) + (u : ℂ) * Complex.I)
  have hmid : IntervalIntegrable (fun y : ℝ ↦ g (-y)) volume φ₁ φ₂ ↔
      IntervalIntegrable g volume (-φ₂) (-φ₁) := by
    have hneg := IntervalIntegrable.iff_comp_neg (f := g) (a := -φ₁) (b := -φ₂)
    simp only [neg_neg] at hneg; exact hneg.symm.trans IntervalIntegrable.symm_iff
  change _ ∧ IntervalIntegrable (fun y : ℝ ↦ g (-y)) volume φ₁ φ₂ ∧ _ ↔
    _ ∧ IntervalIntegrable g volume (-φ₂) (-φ₁) ∧ _
  rw [hmid]; tauto

/-- Integrability equivalence under complex translation `s ↦ s + σ`. -/
theorem mellinBarnesIntegrable_comp_add_iff (c φ₁ φ₂ θ₁ θ₂ : ℝ) (σ : ℂ) (F : ℂ → H) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F (s + σ)) ↔
      mellinBarnesIntegrable (c + σ.re) (φ₁ + σ.im) (φ₂ + σ.im) θ₁ θ₂ F := by
  rw [mellinBarnesIntegrable_iff, mellinBarnesIntegrable_iff]
  simp_rw [mellinBarnesRayPoint_add, add_sigma_verticalPt_eq]
  rw [IntervalIntegrable.comp_add_right_iff
    (f := fun u : ℝ ↦ F (((c + σ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I))]

/-- Integrability equivalence under positive real scaling `s ↦ k * s` (`0 < k`). -/
theorem mellinBarnesIntegrable_comp_mul_iff {k : ℝ} (hk : 0 < k)
    (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesIntegrable c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F ((k : ℂ) * s)) ↔
      mellinBarnesIntegrable (k * c) (k * φ₁) (k * φ₂) θ₁ θ₂ F := by
  rw [mellinBarnesIntegrable_iff, mellinBarnesIntegrable_iff]
  simp_rw [ofReal_mul_mellinBarnesRayPoint, mul_verticalPt_eq]
  have hmid := IntervalIntegrable.comp_mul_left_iff
    (f := fun u : ℝ ↦ F (((k * c : ℝ) : ℂ) + (u : ℂ) * Complex.I))
    (a := k * φ₁) (b := k * φ₂) hk.ne'
  rw [mul_div_cancel_left₀ φ₁ hk.ne', mul_div_cancel_left₀ φ₂ hk.ne'] at hmid
  rw [hmid,
    integrableOn_Ioi_zero_comp_mul_iff hk (fun r ↦
      F (mellinBarnesRayPoint (((k * c : ℝ) : ℂ) + ((k * φ₁ : ℝ) : ℂ) * Complex.I) θ₁ r)),
    integrableOn_Ioi_zero_comp_mul_iff hk (fun r ↦
      F (mellinBarnesRayPoint (((k * c : ℝ) : ℂ) + ((k * φ₂ : ℝ) : ℂ) * Complex.I) θ₂ r))]

end LinearIntegrable

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private lemma ofReal_smul_setIntegral_Ioi_zero_comp_mul {k : ℝ} (hk : 0 < k) (g : ℝ → H) :
    (k : ℂ) • (∫ r in Set.Ioi (0 : ℝ), g (k * r)) = ∫ u in Set.Ioi (0 : ℝ), g u := by
  rw [Complex.coe_smul]; simpa [mul_zero] using MeasureTheory.integral_comp_mul_left_Ioi' g 0 hk

/-- Change of variables `s ↦ -s` in `mellinBarnesContourIntegral`. -/
theorem mellinBarnesContourIntegral_comp_neg (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F (-s)) =
      mellinBarnesContourIntegral (-c) (-φ₂) (-φ₁) (θ₂ - Real.pi) (θ₁ + Real.pi) F := by
  rw [mellinBarnesContourIntegral_apply, mellinBarnesContourIntegral_apply]
  have hlo : (fun r : ℝ ↦ (-mellinBarnesRayTangent θ₁) •
      F (-mellinBarnesRayPoint ((c : ℂ) + (φ₁ : ℂ) * Complex.I) θ₁ r)) =
      fun r : ℝ ↦ mellinBarnesRayTangent (θ₁ + Real.pi) •
        F (mellinBarnesRayPoint (((-c : ℝ) : ℂ) + ((-φ₁ : ℝ) : ℂ) * Complex.I)
          (θ₁ + Real.pi) r) := by
    ext r; rw [mellinBarnesRayTangent_add_pi, neg_mellinBarnesRayPoint, neg_verticalPt_eq]
  have hhi : (fun r : ℝ ↦ mellinBarnesRayTangent θ₂ •
      F (-mellinBarnesRayPoint ((c : ℂ) + (φ₂ : ℂ) * Complex.I) θ₂ r)) =
      fun r : ℝ ↦ (-mellinBarnesRayTangent (θ₂ - Real.pi)) •
        F (mellinBarnesRayPoint (((-c : ℝ) : ℂ) + ((-φ₂ : ℝ) : ℂ) * Complex.I)
          (θ₂ - Real.pi) r) := by
    ext r
    have hθ : θ₂ - Real.pi = (θ₂ + Real.pi) + (-1 : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [mellinBarnesRayTangent_sub_pi, neg_neg, neg_mellinBarnesRayPoint, neg_verticalPt_eq, hθ,
      mellinBarnesRayPoint_add_int_mul_two_pi]
  simp_rw [neg_verticalPt_eq]
  rw [hlo, hhi, intervalIntegral.integral_comp_neg
    (f := fun u : ℝ ↦ Complex.I • F (((-c : ℝ) : ℂ) + (u : ℂ) * Complex.I))]; abel

/-- Variant of `mellinBarnesContourIntegral_comp_neg` using `θ₂ + π` on the incoming ray. -/
theorem mellinBarnesContourIntegral_comp_neg_add_pi (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F (-s)) =
      mellinBarnesContourIntegral (-c) (-φ₂) (-φ₁) (θ₂ + Real.pi) (θ₁ + Real.pi) F := by
  have hp := mellinBarnesContourIntegral_period (-c) (-φ₂) (-φ₁) (θ₂ - Real.pi) (θ₁ + Real.pi)
    1 0 F
  have hθ₁ : θ₂ - Real.pi + (1 : ℤ) * (2 * Real.pi) = θ₂ + Real.pi := by push_cast; ring
  have hθ₂ : θ₁ + Real.pi + (0 : ℤ) * (2 * Real.pi) = θ₁ + Real.pi := by push_cast; ring
  rw [hθ₁, hθ₂] at hp; exact (mellinBarnesContourIntegral_comp_neg c φ₁ φ₂ θ₁ θ₂ F).trans hp.symm

/-- Reflection identity `s ↦ -s` for `mellinBarnesVertical`. -/
theorem mellinBarnesVertical_comp_neg (c : ℝ) (F : ℂ → H) :
    mellinBarnesVertical c (fun s ↦ F (-s)) = mellinBarnesVertical (-c) F := by
  rw [mellinBarnesVertical_apply, mellinBarnesVertical_apply, mellinBarnesContourIntegral_comp_neg]
  congr 1 <;> ring

/-- Reflection identity `s ↦ -s` relating `mellinBarnesLeftLoop` and `mellinBarnesRightLoop`. -/
theorem mellinBarnesLeftLoop_comp_neg (c φ₁ φ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesLeftLoop c φ₁ φ₂ (fun s ↦ F (-s)) =
      -mellinBarnesRightLoop (-c) (-φ₂) (-φ₁) F := by
  rw [mellinBarnesLeftLoop_apply, mellinBarnesRightLoop_apply, neg_neg,
    mellinBarnesContourIntegral_comp_neg]; congr 1 <;> ring

/-- Reflection identity `s ↦ -s` relating `mellinBarnesRightLoop` and `mellinBarnesLeftLoop`. -/
theorem mellinBarnesRightLoop_comp_neg (c φ₁ φ₂ : ℝ) (F : ℂ → H) :
    mellinBarnesRightLoop c φ₁ φ₂ (fun s ↦ F (-s)) =
      -mellinBarnesLeftLoop (-c) (-φ₂) (-φ₁) F := by
  rw [mellinBarnesRightLoop_apply, mellinBarnesLeftLoop_apply,
    mellinBarnesContourIntegral_comp_neg]; congr 2 <;> ring

/-- Change of variables `s ↦ s + σ` in `mellinBarnesContourIntegral`. -/
theorem mellinBarnesContourIntegral_comp_add (c φ₁ φ₂ θ₁ θ₂ : ℝ) (σ : ℂ) (F : ℂ → H) :
    mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F (s + σ)) =
      mellinBarnesContourIntegral (c + σ.re) (φ₁ + σ.im) (φ₂ + σ.im) θ₁ θ₂ F := by
  rw [mellinBarnesContourIntegral_apply, mellinBarnesContourIntegral_apply]
  simp_rw [mellinBarnesRayPoint_add, add_sigma_verticalPt_eq]
  rw [intervalIntegral.integral_comp_add_right
    (f := fun u : ℝ ↦ Complex.I • F (((c + σ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I)) σ.im]

/-- Complex translation identity `s ↦ s + σ` (`σ : ℂ`) for `mellinBarnesVertical` when `F` is
vertically integrable at `c + σ.re`. -/
theorem mellinBarnesVertical_comp_add {c : ℝ} {σ : ℂ} {F : ℂ → H}
    (hF : Integrable (fun t : ℝ ↦ F (((c + σ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :
    mellinBarnesVertical c (fun s ↦ F (s + σ)) = mellinBarnesVertical (c + σ.re) F := by
  rw [mellinBarnesVertical_apply, mellinBarnesContourIntegral_comp_add, zero_add,
    mellinBarnesContourIntegral_vertical_of_integrable σ.im σ.im hF,
    mellinBarnesVertical_eq_integral hF]

/-- Complex translation identity `s ↦ s + σ` for `mellinBarnesLeftLoop`. -/
theorem mellinBarnesLeftLoop_comp_add (c φ₁ φ₂ : ℝ) (σ : ℂ) (F : ℂ → H) :
    mellinBarnesLeftLoop c φ₁ φ₂ (fun s ↦ F (s + σ)) =
      mellinBarnesLeftLoop (c + σ.re) (φ₁ + σ.im) (φ₂ + σ.im) F := by
  simp only [mellinBarnesLeftLoop_apply, mellinBarnesContourIntegral_comp_add]

/-- Complex translation identity `s ↦ s + σ` for `mellinBarnesRightLoop`. -/
theorem mellinBarnesRightLoop_comp_add (c φ₁ φ₂ : ℝ) (σ : ℂ) (F : ℂ → H) :
    mellinBarnesRightLoop c φ₁ φ₂ (fun s ↦ F (s + σ)) =
      mellinBarnesRightLoop (c + σ.re) (φ₁ + σ.im) (φ₂ + σ.im) F := by
  simp only [mellinBarnesRightLoop_apply, mellinBarnesContourIntegral_comp_add]

/-- Positive real scaling identity `s ↦ k * s` (`0 < k`) for `mellinBarnesContourIntegral`. -/
theorem smul_mellinBarnesContourIntegral_comp_mul {k : ℝ} (hk : 0 < k)
    (c φ₁ φ₂ θ₁ θ₂ : ℝ) (F : ℂ → H) :
    (k : ℂ) • mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (fun s ↦ F ((k : ℂ) * s)) =
      mellinBarnesContourIntegral (k * c) (k * φ₁) (k * φ₂) θ₁ θ₂ F := by
  rw [mellinBarnesContourIntegral_apply, mellinBarnesContourIntegral_apply, smul_add, smul_add]
  simp_rw [ofReal_mul_mellinBarnesRayPoint, mul_verticalPt_eq]
  rw [ofReal_smul_setIntegral_Ioi_zero_comp_mul (H := H) hk
      (fun u ↦ (-mellinBarnesRayTangent θ₁) •
        F (mellinBarnesRayPoint (((k * c : ℝ) : ℂ) + ((k * φ₁ : ℝ) : ℂ) * Complex.I) θ₁ u)),
    ofReal_smul_setIntegral_Ioi_zero_comp_mul (H := H) hk
      (fun u ↦ mellinBarnesRayTangent θ₂ •
        F (mellinBarnesRayPoint (((k * c : ℝ) : ℂ) + ((k * φ₂ : ℝ) : ℂ) * Complex.I) θ₂ u)),
    Complex.coe_smul,
    intervalIntegral.smul_integral_comp_mul_left
      (f := fun u : ℝ ↦ Complex.I • F (((k * c : ℝ) : ℂ) + (u : ℂ) * Complex.I)) k]

/-- Positive real scaling identity `s ↦ k * s` (`0 < k`) for `mellinBarnesVertical`. -/
theorem smul_mellinBarnesVertical_comp_mul {k : ℝ} (hk : 0 < k) (c : ℝ) (F : ℂ → H) :
    (k : ℂ) • mellinBarnesVertical c (fun s ↦ F ((k : ℂ) * s)) =
      mellinBarnesVertical (k * c) F := by
  simp only [mellinBarnesVertical_apply, smul_mellinBarnesContourIntegral_comp_mul hk, mul_zero]

/-- Positive real scaling identity `s ↦ k * s` (`0 < k`) for `mellinBarnesLeftLoop`. -/
theorem smul_mellinBarnesLeftLoop_comp_mul {k : ℝ} (hk : 0 < k) (c φ₁ φ₂ : ℝ) (F : ℂ → H) :
    (k : ℂ) • mellinBarnesLeftLoop c φ₁ φ₂ (fun s ↦ F ((k : ℂ) * s)) =
      mellinBarnesLeftLoop (k * c) (k * φ₁) (k * φ₂) F := by
  simp only [mellinBarnesLeftLoop_apply, smul_mellinBarnesContourIntegral_comp_mul hk]

/-- Positive real scaling identity `s ↦ k * s` (`0 < k`) for `mellinBarnesRightLoop`. -/
theorem smul_mellinBarnesRightLoop_comp_mul {k : ℝ} (hk : 0 < k) (c φ₁ φ₂ : ℝ) (F : ℂ → H) :
    (k : ℂ) • mellinBarnesRightLoop c φ₁ φ₂ (fun s ↦ F ((k : ℂ) * s)) =
      mellinBarnesRightLoop (k * c) (k * φ₁) (k * φ₂) F := by
  simp only [mellinBarnesRightLoop_apply, smul_neg, smul_mellinBarnesContourIntegral_comp_mul hk]

end LinearTransformations

/-! ### Non-vacuity and concrete evaluation witnesses -/

section Witnesses

/-- Gaussian integrability witness along every vertical line `Re s = c`. -/
theorem mellinBarnesIntegrable_vertical_exp_sq (c : ℝ) :
    mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2)
      (fun s : ℂ ↦ Complex.exp (s ^ 2)) := by
  rw [mellinBarnesIntegrable_vertical_iff]
  refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (c ^ 2))).mono'
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  have hre : (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2).re = c ^ 2 + (-1 * t ^ 2) := by
    simp [sq]; ring
  rw [Complex.norm_exp, hre, Real.exp_add]

/-- Closed-form vertical evaluation `mellinBarnesVertical 0 (fun s ↦ exp (s ^ 2)) = √π * I`. -/
theorem mellinBarnesVertical_exp_sq :
    mellinBarnesVertical 0 (fun s : ℂ ↦ Complex.exp (s ^ 2)) =
      (Real.sqrt Real.pi : ℂ) * Complex.I := by
  have hF := (mellinBarnesIntegrable_vertical_iff 0 _).mp (mellinBarnesIntegrable_vertical_exp_sq 0)
  rw [mellinBarnesVertical_eq_I_smul_integral hF, smul_eq_mul]
  have heq : (fun t : ℝ ↦ Complex.exp ((((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2)) =
      fun t : ℝ ↦ Complex.ofRealCLM (Real.exp (-1 * t ^ 2)) := by
    ext t; simp only [Complex.ofRealCLM_apply, Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [heq, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq zero_lt_one),
    Complex.ofRealCLM_apply, integral_gaussian 1, div_one, mul_comm]

/-- Non-integrability witness: constant `1` is not integrable along any vertical line `Re s = c`. -/
theorem not_mellinBarnesIntegrable_vertical_const_one (c : ℝ) :
    ¬ mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2) (fun _ : ℂ ↦ (1 : ℂ)) := by
  rw [mellinBarnesIntegrable_vertical_iff, MeasureTheory.integrable_const_iff]
  rintro (h0 | hfin)
  · exact one_ne_zero h0
  · exact measure_ne_top (volume : Measure ℝ) Set.univ Real.volume_univ

end Witnesses
end Complex
