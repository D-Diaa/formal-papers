module

public import PaperLib.Analysis.Matrix.KippenhahnCurve.GeneratingPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Kippenhahn Hessian-Singularity Flat-Portion Criterion and Length Formula

Proves Kippenhahn's second-order (Hessian) criterion for a flat portion on
$\partial W(A)$ along $L(u_0, v_0)$, determines $(s_1, t_1)$ and $(s_2, t_2)$, and derives the
closed-form Euclidean length formula.

## Main definitions

- `PaperLib.Matrix.kippenhahnHessianDiscriminant`: Hessian discriminant `a₁₂ ^ 2 - a₁₁ * a₂₂`
  (with unfolding lemmas `PaperLib.Matrix.kippenhahnHessianDiscriminant_def`,
  `PaperLib.Matrix.kippenhahnHessianDiscriminant_apply`).
- `PaperLib.Matrix.kippenhahnHessianEndpoint₁`: first endpoint `(s₁, t₁)` from the Hessian
  singularity (`PaperLib.Matrix.kippenhahnHessianEndpoint₁_def`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₁_apply`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₁_re`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₁_im`).
- `PaperLib.Matrix.kippenhahnHessianEndpoint₂`: second endpoint `(s₂, t₂)` from the Hessian
  singularity (`PaperLib.Matrix.kippenhahnHessianEndpoint₂_def`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₂_apply`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₂_re`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₂_im`).

## Main results

- `PaperLib.Matrix.kippenhahnHessianEndpoint_dens_ne_zero`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₁_mem_kippenhahnLine`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₂_mem_kippenhahnLine`,
  `PaperLib.Matrix.hessian_flatPortion_length`,
  `PaperLib.Matrix.kippenhahnHessianEndpoint₁_ne_endpoint₂`: dual-line membership, distinctness,
  and closed-form Euclidean flat-portion length formula.
- `PaperLib.Matrix.hasFlatPortionOn_kippenhahnLine_of_hessian_singularity`: Kippenhahn's
  second-order Hessian-singularity criterion for a flat boundary segment on $W(A)$.

## References

- Rudolf Kippenhahn, *Über den Wertevorrat einer Matrix*, Mathematische Nachrichten 6 (1951),
  193--228. DOI `10.1002/mana.19510060306`.
- Dennis S. Keeler, Leiba Rodman, and Ilya M. Spitkovsky, *The numerical range of $3 \times 3$
  matrices*, Linear Algebra and its Applications 252 (1997), 115--139.
  DOI `10.1016/0024-3795(95)00674-5`.
- Ethan S. Brown and Ilya M. Spitkovsky, *On flat portions on the boundary of the numerical range*,
  Linear Algebra and its Applications 391 (2004), 31--51. DOI `10.1016/j.laa.2004.04.009`.
- Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  1991. DOI `10.1017/cbo9780511840371`.
- Rajendra Bhatia, *Matrix Analysis*, Springer, New York, 1997.
  DOI `10.1007/978-1-4612-0653-8`.
-/

public section

noncomputable section

open Set
open _root_.Matrix
open PaperLib.Complex
open scoped InnerProductSpace ComplexStarModule

namespace PaperLib.Matrix

section Endpoints

/-- The Hessian discriminant `a₁₂ ^ 2 - a₁₁ * a₂₂` of second partial derivatives. -/
def kippenhahnHessianDiscriminant (a₁₁ a₁₂ a₂₂ : ℝ) : ℝ := a₁₂ ^ 2 - a₁₁ * a₂₂

/-- Definitional expansion of `PaperLib.Matrix.kippenhahnHessianDiscriminant`. -/
theorem kippenhahnHessianDiscriminant_def :
    kippenhahnHessianDiscriminant = fun a₁₁ a₁₂ a₂₂ : ℝ ↦ a₁₂ ^ 2 - a₁₁ * a₂₂ := (rfl)

/-- Evaluation of `PaperLib.Matrix.kippenhahnHessianDiscriminant`. -/
@[simp, grind =] theorem kippenhahnHessianDiscriminant_apply (a₁₁ a₁₂ a₂₂ : ℝ) :
    kippenhahnHessianDiscriminant a₁₁ a₁₂ a₂₂ = a₁₂ ^ 2 - a₁₁ * a₂₂ := (rfl)

/-- First endpoint `(s₁, t₁)` determined by the Hessian singularity at `(u₀, v₀, 1)`. -/
def kippenhahnHessianEndpoint₁ (u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ) : ℂ :=
  let D := Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂); let den := -a₂₂ * v₀ - (a₁₂ - D) * u₀
  ⟨(a₁₂ - D) / den, a₂₂ / den⟩

/-- Definitional expansion of `PaperLib.Matrix.kippenhahnHessianEndpoint₁`. -/
theorem kippenhahnHessianEndpoint₁_def : kippenhahnHessianEndpoint₁ = fun u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ ↦
    let D := Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂); let den := -a₂₂ * v₀ - (a₁₂ - D) * u₀
    ⟨(a₁₂ - D) / den, a₂₂ / den⟩ := (rfl)

/-- Applied formula for `PaperLib.Matrix.kippenhahnHessianEndpoint₁`. -/
theorem kippenhahnHessianEndpoint₁_apply (u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ) :
    kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂ =
      ⟨(a₁₂ - Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) /
          (-a₂₂ * v₀ - (a₁₂ - Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀),
        a₂₂ / (-a₂₂ * v₀ - (a₁₂ - Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀)⟩ := (rfl)

/-- Real part of `PaperLib.Matrix.kippenhahnHessianEndpoint₁`. -/
@[simp, grind =] theorem kippenhahnHessianEndpoint₁_re (u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ) :
    (kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂).re =
      (a₁₂ - Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) /
        (-a₂₂ * v₀ - (a₁₂ - Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀) := (rfl)

/-- Imaginary part of `PaperLib.Matrix.kippenhahnHessianEndpoint₁`. -/
@[simp, grind =] theorem kippenhahnHessianEndpoint₁_im (u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ) :
    (kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂).im =
      a₂₂ / (-a₂₂ * v₀ - (a₁₂ - Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀) := (rfl)

/-- Second endpoint `(s₂, t₂)` determined by the Hessian singularity at `(u₀, v₀, 1)`. -/
def kippenhahnHessianEndpoint₂ (u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ) : ℂ :=
  let D := Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂); let den := -a₂₂ * v₀ - (a₁₂ + D) * u₀
  ⟨(a₁₂ + D) / den, a₂₂ / den⟩

/-- Definitional expansion of `PaperLib.Matrix.kippenhahnHessianEndpoint₂`. -/
theorem kippenhahnHessianEndpoint₂_def : kippenhahnHessianEndpoint₂ = fun u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ ↦
    let D := Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂); let den := -a₂₂ * v₀ - (a₁₂ + D) * u₀
    ⟨(a₁₂ + D) / den, a₂₂ / den⟩ := (rfl)

/-- Applied formula for `PaperLib.Matrix.kippenhahnHessianEndpoint₂`. -/
theorem kippenhahnHessianEndpoint₂_apply (u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ) :
    kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂ =
      ⟨(a₁₂ + Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) /
          (-a₂₂ * v₀ - (a₁₂ + Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀),
        a₂₂ / (-a₂₂ * v₀ - (a₁₂ + Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀)⟩ := (rfl)

/-- Real part of `PaperLib.Matrix.kippenhahnHessianEndpoint₂`. -/
@[simp, grind =] theorem kippenhahnHessianEndpoint₂_re (u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ) :
    (kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂).re =
      (a₁₂ + Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) /
        (-a₂₂ * v₀ - (a₁₂ + Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀) := (rfl)

/-- Imaginary part of `PaperLib.Matrix.kippenhahnHessianEndpoint₂`. -/
@[simp, grind =] theorem kippenhahnHessianEndpoint₂_im (u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ) :
    (kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂).im =
      a₂₂ / (-a₂₂ * v₀ - (a₁₂ + Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀) := (rfl)

private lemma kippenhahnHessianEndpoint_den_mul {u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ}
    (hdisc : a₁₁ * a₂₂ ≤ a₁₂ ^ 2) :
    (-a₂₂ * v₀ - (a₁₂ - Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀) *
        (-a₂₂ * v₀ - (a₁₂ + Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀) =
      a₂₂ * (a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2) := by
  have hD := Real.sq_sqrt (sub_nonneg.mpr hdisc); linear_combination -u₀ ^ 2 * hD

private lemma uv_sq_ne_zero_of_quad_ne_zero {u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ}
    (hden : a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0) : u₀ ^ 2 + v₀ ^ 2 ≠ 0 :=
  fun h0 ↦ hden (by
    have hu : u₀ = 0 := (by nlinarith [sq_nonneg u₀, sq_nonneg v₀])
    have hv : v₀ = 0 := (by nlinarith [sq_nonneg u₀, sq_nonneg v₀]); simp [hu, hv])

/-- When `a₂₂ ≠ 0`, `a₁₁ * a₂₂ < a₁₂ ^ 2`, and `a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2`
is nonzero, both denominators in the Hessian endpoint formulas are nonzero. -/
theorem kippenhahnHessianEndpoint_dens_ne_zero {u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ}
    (ha22 : a₂₂ ≠ 0) (hdisc : a₁₁ * a₂₂ < a₁₂ ^ 2)
    (hden : a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0) :
    -a₂₂ * v₀ - (a₁₂ - Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀ ≠ 0 ∧
      -a₂₂ * v₀ - (a₁₂ + Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)) * u₀ ≠ 0 :=
  mul_ne_zero_iff.mp <| by
    rw [kippenhahnHessianEndpoint_den_mul hdisc.le]; exact mul_ne_zero ha22 hden

private lemma mem_kippenhahnLine_of_slope {u₀ v₀ a₂₂ k : ℝ} (hkd : -a₂₂ * v₀ - k * u₀ ≠ 0) :
    (⟨k / (-a₂₂ * v₀ - k * u₀), a₂₂ / (-a₂₂ * v₀ - k * u₀)⟩ : ℂ) ∈
      Complex.kippenhahnLine u₀ v₀ := by
  rw [Complex.mem_kippenhahnLine_iff, mul_div_assoc', mul_div_assoc', ← add_div,
    div_add_one hkd, div_eq_zero_iff]; left; ring

/-- The first Hessian endpoint lies on `PaperLib.Complex.kippenhahnLine u₀ v₀`. -/
theorem kippenhahnHessianEndpoint₁_mem_kippenhahnLine {u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ}
    (ha22 : a₂₂ ≠ 0) (hdisc : a₁₁ * a₂₂ < a₁₂ ^ 2)
    (hden : a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0) :
    kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂ ∈ Complex.kippenhahnLine u₀ v₀ := by
  rw [kippenhahnHessianEndpoint₁_apply]
  exact mem_kippenhahnLine_of_slope (kippenhahnHessianEndpoint_dens_ne_zero ha22 hdisc hden).1

/-- The second Hessian endpoint lies on `PaperLib.Complex.kippenhahnLine u₀ v₀`. -/
theorem kippenhahnHessianEndpoint₂_mem_kippenhahnLine {u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ}
    (ha22 : a₂₂ ≠ 0) (hdisc : a₁₁ * a₂₂ < a₁₂ ^ 2)
    (hden : a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0) :
    kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂ ∈ Complex.kippenhahnLine u₀ v₀ := by
  rw [kippenhahnHessianEndpoint₂_apply]
  exact mem_kippenhahnLine_of_slope (kippenhahnHessianEndpoint_dens_ne_zero ha22 hdisc hden).2

/-- **Length formula for the Hessian flat portion**: the distance between the two endpoints equals
`2 * √(a₁₂ ^ 2 - a₁₁ * a₂₂) * √(u₀ ^ 2 + v₀ ^ 2) / |a₁₁ u₀² + 2 a₁₂ u₀ v₀ + a₂₂ v₀²|`. -/
theorem hessian_flatPortion_length {u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ}
    (ha22 : a₂₂ ≠ 0) (hdisc : a₁₁ * a₂₂ < a₁₂ ^ 2)
    (hden : a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0) :
    dist (kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂)
        (kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂) =
      2 * Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂) * Real.sqrt (u₀ ^ 2 + v₀ ^ 2) /
        |a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2| := by
  obtain ⟨hd₁, hd₂⟩ := kippenhahnHessianEndpoint_dens_ne_zero ha22 hdisc hden
  set D := Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂)
  set Q := a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2
  set d₁ := -a₂₂ * v₀ - (a₁₂ - D) * u₀; set d₂ := -a₂₂ * v₀ - (a₁₂ + D) * u₀
  have hmul : d₁ * d₂ = a₂₂ * Q := kippenhahnHessianEndpoint_den_mul hdisc.le
  have hre : (kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂).re -
      (kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂).re = -(2 * D * v₀) / Q := (by
    rw [kippenhahnHessianEndpoint₁_re, kippenhahnHessianEndpoint₂_re]
    change (a₁₂ + D) / d₂ - (a₁₂ - D) / d₁ = -(2 * D * v₀) / Q
    rw [div_sub_div _ _ hd₂ hd₁, mul_comm d₂ d₁, hmul]; field_simp [ha22, hden]; ring)
  have him : (kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂).im -
      (kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂).im = 2 * D * u₀ / Q := (by
    rw [kippenhahnHessianEndpoint₁_im, kippenhahnHessianEndpoint₂_im]
    change a₂₂ / d₂ - a₂₂ / d₁ = 2 * D * u₀ / Q
    rw [div_sub_div _ _ hd₂ hd₁, mul_comm d₂ d₁, hmul]; field_simp [ha22, hden]; ring)
  rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him, ← sq, ← sq,
    show (-(2 * D * v₀) / Q) ^ 2 + (2 * D * u₀ / Q) ^ 2 = (2 * D / Q) ^ 2 * (u₀ ^ 2 + v₀ ^ 2) by
      ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div, abs_mul,
    abs_of_pos zero_lt_two, abs_of_nonneg (Real.sqrt_nonneg _)]; ring

/-- The two Hessian endpoints `kippenhahnHessianEndpoint₁` and `kippenhahnHessianEndpoint₂` are
distinct under `ha22`, `hdisc`, and `hden`. -/
theorem kippenhahnHessianEndpoint₁_ne_endpoint₂ {u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ}
    (ha22 : a₂₂ ≠ 0) (hdisc : a₁₁ * a₂₂ < a₁₂ ^ 2)
    (hden : a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0) :
    kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂ ≠
      kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂ := by
  intro heq; have hlen := hessian_flatPortion_length ha22 hdisc hden; rw [heq, dist_self] at hlen
  have _h1 := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have _h2 := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (by positivity) (uv_sq_ne_zero_of_quad_ne_zero hden).symm)
  have hpos : 0 < 2 * Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂) * Real.sqrt (u₀ ^ 2 + v₀ ^ 2) /
    |a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2| := (by positivity); linarith

private lemma eq_endpoint_of_mem_kippenhahnLine_of_quadratic {u₀ v₀ a₁₁ a₁₂ a₂₂ : ℝ}
    (ha22 : a₂₂ ≠ 0) (hdisc : a₁₁ * a₂₂ < a₁₂ ^ 2)
    (hden : a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0)
    {z : ℂ} (hzL : z ∈ Complex.kippenhahnLine u₀ v₀)
    (hzQ : a₂₂ * z.re ^ 2 - 2 * a₁₂ * z.re * z.im + a₁₁ * z.im ^ 2 = 0) :
    z = kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂ ∨
      z = kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂ := by
  rw [Complex.mem_kippenhahnLine_iff] at hzL
  have hzim : z.im ≠ 0 := fun h0 ↦ by
    simp only [h0, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hzQ
    simp [(sq_eq_zero_iff.mp ((mul_eq_zero.mp hzQ).resolve_left ha22)), h0] at hzL
  set D := Real.sqrt (a₁₂ ^ 2 - a₁₁ * a₂₂); set m := a₂₂ * z.re / z.im
  have hm_sq : (m - a₁₂) ^ 2 = D ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hdisc.le)]
    dsimp only [m]; field_simp [hzim]; linear_combination a₂₂ * hzQ
  obtain ⟨hd₁, hd₂⟩ := kippenhahnHessianEndpoint_dens_ne_zero ha22 hdisc hden
  have of_slope (k : ℝ) (hkd : -a₂₂ * v₀ - k * u₀ ≠ 0) (hs : a₂₂ * z.re = k * z.im) :
      z = ⟨k / (-a₂₂ * v₀ - k * u₀), a₂₂ / (-a₂₂ * v₀ - k * u₀)⟩ := by
    have him : z.im = a₂₂ / (-a₂₂ * v₀ - k * u₀) :=
      (eq_div_iff hkd).mpr (by linear_combination -a₂₂ * hzL + u₀ * hs)
    have hre : z.re = k * z.im / a₂₂ := (eq_div_iff ha22).mpr (by linear_combination hs)
    exact Complex.ext (by rw [hre, him]; field_simp) him
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm_sq with hm1 | hm2
  · right; rw [kippenhahnHessianEndpoint₂_apply]; exact of_slope (a₁₂ + D) hd₂
      (by rw [← eq_add_of_sub_eq' hm1]; exact (div_mul_cancel₀ (a₂₂ * z.re) hzim).symm)
  · left; rw [kippenhahnHessianEndpoint₁_apply]; exact of_slope (a₁₂ - D) hd₁
      (by rw [show a₁₂ - D = m by linear_combination -hm2]; exact (div_mul_cancel₀ _ hzim).symm)

end Endpoints

section SecondPartials

private lemma realPart_conjTranspose_mul_mul_unitary_hf {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (_hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (ℜ (Uᴴ * A * U) : Matrix n n ℂ) = Uᴴ * (ℜ A : Matrix n n ℂ) * U := by
  ext i j; simp [realPart_apply_coe, star_eq_conjTranspose, conjTranspose_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]

private lemma isHermitian_imaginaryPart_hf {n : Type*} (A : Matrix n n ℂ) :
    (ℑ A : Matrix n n ℂ).IsHermitian := by
  simpa only [IsHermitian, ← star_eq_conjTranspose] using (ℑ A).property.star_eq

private lemma hermitian_diag_ofReal_re {n : Type*} {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (i : n) : ((K i i).re : ℂ) = K i i := Complex.ext rfl (by
  have h := congrArg Complex.im (congrFun (congrFun hK.eq i) i); simp at h; simp; linarith)

private lemma hermitian_mul_conj {n : Type*} {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (i j : n) : K i j * K j i = ((‖K i j‖ ^ 2 : ℝ) : ℂ) := by
  have hji : K j i = star (K i j) := by simpa using (congrFun (congrFun hK.eq j) i).symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma deriv_deriv_sq_sub_mul {g : ℝ → ℝ} {a : ℝ} (hg : ContDiff ℝ 1 g) :
    deriv (fun x ↦ deriv (fun y ↦ (y - a) ^ 2 * g y) x) a = 2 * g a := by
  have hg_diff (x : ℝ) := hg.differentiable one_ne_zero x
  have h1 (x : ℝ) : deriv (fun y ↦ (y - a) ^ 2 * g y) x =
      (x - a) * (2 * g x + (x - a) * deriv g x) := (by
    rw [((((hasDerivAt_id' x).sub_const a).fun_pow 2).fun_mul (hg_diff x).hasDerivAt).deriv]
    simp only [mul_one]; ring)
  have hsub : HasDerivAt (fun x ↦ (x - a) * deriv g x) (deriv g a) a := (by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hg.continuous_deriv_one.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, sub_self, zero_mul, sub_zero, div_eq_inv_mul,
      inv_mul_cancel_left₀ (sub_ne_zero.mpr hx)])
  simp_rw [h1]; simpa using (((hasDerivAt_id' a).sub_const a).fun_mul
    (((hg_diff a).hasDerivAt.const_mul 2).add hsub)).deriv

private lemma hasDerivAt_prod_real {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ) (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∏ i ∈ S, f i y) (∑ j ∈ S, f' j * ∏ k ∈ S.erase j, f k x) x := by
  induction S using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.prod_insert ha]; refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_; have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_erase.mp h).2), mul_left_comm]

private lemma hasDerivAt_prod_of_mem_eq_zero {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} {a : ι} (ha : a ∈ S) (hfa : f a x = 0)
    (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∏ i ∈ S, f i y) (f' a * ∏ k ∈ S.erase a, f k x) x := by
  rw [show (fun y ↦ ∏ i ∈ S, f i y) = fun y ↦ f a y * ∏ k ∈ S.erase a, f k y from
    funext fun y ↦ (Finset.mul_prod_erase S (fun i ↦ f i y) ha).symm]
  have hrest := (hasDerivAt_prod_real (S.erase a) f f' x fun i hi ↦
    hf i (Finset.mem_erase.mp hi).2).differentiableAt
  simpa [hfa] using (hf a ha).fun_mul hrest.hasDerivAt

private lemma hasDerivAt_re_prod_erase_two_zero {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    {j₁ j₂ : ι} (hj12 : j₁ ≠ j₂) (hj1 : j₁ ∈ S) (hj2 : j₂ ∈ S) (hf1 : f j₁ 0 = 0)
    (hf2 : f j₂ 0 = 0) (hdiff : ∀ i ∈ S, DifferentiableAt ℝ (f i) 0) (c : ℂ) :
    HasDerivAt (fun v' ↦ (c * ∏ i ∈ S, f i v').re) 0 0 := by
  classical
  have hmem : ∀ i ∈ (S.erase j₁).erase j₂, DifferentiableAt ℝ (f i) 0 :=
    fun i hi ↦ hdiff i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
  have hrest : DifferentiableAt ℝ (fun v' ↦ ∏ k ∈ (S.erase j₁).erase j₂, f k v') 0 :=
    by fun_prop
  have h23 : HasDerivAt (fun v' ↦ f j₂ v' * ∏ k ∈ (S.erase j₁).erase j₂, f k v')
      (deriv (f j₂) 0 * ∏ k ∈ (S.erase j₁).erase j₂, f k 0) 0 :=
    by simpa [hf2] using (hdiff j₂ hj2).hasDerivAt.fun_mul hrest.hasDerivAt
  have hprod : HasDerivAt (fun v' ↦ ∏ i ∈ S, f i v') 0 0 := (by
    rw [show (fun v' ↦ ∏ i ∈ S, f i v') = fun v' ↦ f j₁ v' * (f j₂ v' *
        ∏ k ∈ (S.erase j₁).erase j₂, f k v') from funext fun v' ↦ by
      rw [← Finset.mul_prod_erase S (fun i ↦ f i v') hj1, ← Finset.mul_prod_erase (S.erase j₁)
        (fun i ↦ f i v') (Finset.mem_erase.mpr ⟨hj12.symm, hj2⟩)]]
    simpa [hf1, hf2] using (hdiff j₁ hj1).hasDerivAt.fun_mul h23)
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hprod.const_mul c)).congr_deriv (by simp)

private lemma perm_exists_mem_not_fixed {n : Type*} [Fintype n] [DecidableEq n] {i₁ i₂ : n}
    (hi_ne : i₁ ≠ i₂) {σ : Equiv.Perm n} (h1 : σ ≠ 1) (hswap : σ ≠ Equiv.swap i₁ i₂) :
    ∃ k ∈ (Finset.univ.erase i₁).erase i₂, σ k ≠ k := by
  by_contra hfix; push Not at hfix
  have hfix' (k : n) (hk1 : k ≠ i₁) (hk2 : k ≠ i₂) : σ k = k :=
    hfix k (Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩)
  have h_mem (x : n) (hx : x = i₁ ∨ x = i₂) : σ x = i₁ ∨ σ x = i₂ := (by
    by_contra hnot; push Not at hnot
    have heq := σ.injective (hfix' (σ x) hnot.1 hnot.2); rcases hx with rfl | rfl <;> simp_all)
  rcases h_mem i₁ (Or.inl rfl) with hi1 | hi1
  · have hi2 := (h_mem i₂ (Or.inr rfl)).resolve_left
      fun h ↦ hi_ne.symm (σ.injective (h.trans hi1.symm))
    exact h1 (Equiv.ext fun k ↦ if hk1 : k = i₁ then hk1 ▸ hi1 else
      if hk2 : k = i₂ then hk2 ▸ hi2 else hfix' k hk1 hk2)
  · have hi2 := (h_mem i₂ (Or.inr rfl)).resolve_right
      fun h ↦ hi_ne (σ.injective (hi1.trans h.symm))
    exact hswap (Equiv.ext fun k ↦ if hk1 : k = i₁ then by simp [hk1, hi1] else
      if hk2 : k = i₂ then by simp [hk2, hi2] else by
        simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2, hfix' k hk1 hk2])

private lemma second_partials_diagonal_realPart {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℂ) (lam : n → ℝ)
    (hReC : (ℜ C : Matrix n n ℂ) = Matrix.diagonal (RCLike.ofReal ∘ lam))
    {r d : ℝ} (hrd : r * d = 1) {i₁ i₂ : n} (hi_ne : i₁ ≠ i₂)
    (hi₁ : lam i₁ = d) (hi₂ : lam i₂ = d) :
    let K := (ℑ C : Matrix n n ℂ)
    let P_rest := ∏ k ∈ (Finset.univ.erase i₁).erase i₂, (1 - r * lam k)
    deriv (fun u' ↦ deriv (fun u'' ↦ kippenhahnPolyEval C u'' 0 1) u') (-r) =
        2 * P_rest * d ^ 2 ∧
      deriv (fun u' ↦ deriv (fun v' ↦ kippenhahnPolyEval C u' v' 1) 0) (-r) =
        P_rest * d * ((K i₁ i₁).re + (K i₂ i₂).re) ∧
      deriv (fun v' ↦ deriv (fun v'' ↦ kippenhahnPolyEval C (-r) v'' 1) v') 0 =
        2 * P_rest * ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) := by
  intro K P_rest; have hK : K.IsHermitian := isHermitian_imaginaryPart_hf C
  set S_rest := (Finset.univ.erase i₁).erase i₂
  have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
    Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ _⟩
  have hP_rest_eq : P_rest = ∏ k ∈ S_rest, ((-r) * lam k + 1) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  let Pmat (u' v' : ℝ) : Matrix n n ℂ := (u' : ℂ) • (ℜ C : Matrix n n ℂ) + (v' : ℂ) • K + 1
  have hP_eval (u' v' : ℝ) : kippenhahnPolyEval C u' v' 1 = (Pmat u' v').det.re :=
    by simp [kippenhahnPolyEval_def, Pmat, K]
  have hP_diag (u' v' : ℝ) (k : n) :
      Pmat u' v' k k = (((u' * lam k + 1 : ℝ) : ℂ) + (v' : ℂ) * K k k) :=
    by simp [Pmat, hReC]; ring
  have hP_off (u' v' : ℝ) {j k : n} (hjk : j ≠ k) : Pmat u' v' j k = (v' : ℂ) * K j k :=
    by simp [Pmat, hReC, hjk]
  have hq_uu : deriv (fun u' ↦ deriv (fun u'' ↦ kippenhahnPolyEval C u'' 0 1) u') (-r) =
      2 * P_rest * d ^ 2 := by
    let g_u : ℝ → ℝ := fun u' ↦ d ^ 2 * ∏ k ∈ S_rest, (u' * lam k + 1)
    have hfun : (fun u'' ↦ kippenhahnPolyEval C u'' 0 1) =
        fun u'' ↦ (u'' - (-r)) ^ 2 * g_u u'' := (by
      ext u''; rw [kippenhahnPolyEval_def, Complex.ofReal_zero, zero_smul, add_zero,
        Complex.ofReal_one, one_smul, hReC, show (u'' : ℂ) • Matrix.diagonal (RCLike.ofReal ∘
          lam) + 1 = Matrix.diagonal (fun k ↦ ((u'' * lam k + 1 : ℝ) : ℂ)) from by
            ext i j; by_cases hij : i = j
            · subst hij; simp
            · simp [hij],
        Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase _ _ hi₂_mem, hi₁, hi₂,
        show u'' * d + 1 = d * (u'' - (-r)) by linear_combination -hrd]; dsimp only [g_u]; ring)
    rw [hfun, deriv_deriv_sq_sub_mul (a := -r) (by dsimp only [g_u]; fun_prop)]
    dsimp only [g_u]; rw [← hP_rest_eq]; ring
  have hq_uv : deriv (fun u' ↦ deriv (fun v' ↦ kippenhahnPolyEval C u' v' 1) 0) (-r) =
      P_rest * d * ((K i₁ i₁).re + (K i₂ i₂).re) := by
    have hdv_eq (u' : ℝ) : deriv (fun v' ↦ kippenhahnPolyEval C u' v' 1) 0 =
        ∑ j : n, (K j j).re * ∏ k ∈ Finset.univ.erase j, (u' * lam k + 1) := by
      have hfun_v : (fun v' ↦ kippenhahnPolyEval C u' v' 1) = fun v' ↦ (∏ k : n,
          (u' * lam k + 1 + v' * (K k k).re)) + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm n),
            ((Equiv.Perm.sign σ : ℂ) * ∏ k : n, Pmat u' v' (σ k) k).re := (by
        ext v'; rw [hP_eval, Matrix.det_apply,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm n))]
        have h1 : Equiv.Perm.sign (1 : Equiv.Perm n) • ∏ k : n,
            Pmat u' v' ((1 : Equiv.Perm n) k) k =
            ((∏ k : n, (u' * lam k + 1 + v' * (K k k).re) : ℝ) : ℂ) := (by
          rw [Equiv.Perm.sign_one, one_smul, Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [Equiv.Perm.coe_one, id_eq, hP_diag, ← hermitian_diag_ofReal_re hK k]; norm_cast)
        rw [Complex.add_re, h1, Complex.ofReal_re, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul])
      have hf_hd := hasDerivAt_prod_real Finset.univ (fun k v' ↦ u' * lam k + 1 + v' * (K k k).re)
        (fun k ↦ (K k k).re) 0 fun k _ ↦ by
          simpa using ((hasDerivAt_id' 0).mul_const (K k k).re).const_add (u' * lam k + 1)
      have hsum0 : (∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm n), (0 : ℝ)) = 0 := by simp
      have hrest_hd : HasDerivAt (fun v' ↦ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm n),
          ((Equiv.Perm.sign σ : ℂ) * ∏ k : n, Pmat u' v' (σ k) k).re) 0 0 := by
        refine (HasDerivAt.fun_sum fun σ hσ ↦ ?_).congr_deriv hsum0
        obtain ⟨j₁, hj₁⟩ : ∃ j₁ : n, σ j₁ ≠ j₁ := by
          by_contra h; push Not at h; exact (Finset.mem_erase.mp hσ).1 (Equiv.ext h)
        exact hasDerivAt_re_prod_erase_two_zero Finset.univ (fun k v' ↦ Pmat u' v' (σ k) k)
          hj₁.symm (Finset.mem_univ j₁) (Finset.mem_univ (σ j₁))
          (by rw [hP_off u' 0 hj₁]; simp) (by rw [hP_off u' 0 (fun h ↦ hj₁ (σ.injective h))]; simp)
          (fun k _ ↦ by dsimp only [Pmat]; simp only [Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul]; fun_prop) _
      have hsum_hd : HasDerivAt (fun v' ↦ (∏ k : n, (u' * lam k + 1 + v' * (K k k).re)) +
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm n),
            ((Equiv.Perm.sign σ : ℂ) * ∏ k : n, Pmat u' v' (σ k) k).re)
          (∑ j : n, (K j j).re * ∏ k ∈ Finset.univ.erase j, (u' * lam k + 1)) 0 :=
        (hf_hd.add hrest_hd).congr_deriv (by simp)
      rw [hfun_v, hsum_hd.deriv]
    simp_rw [hdv_eq]; have h0 : (-r) * d + 1 = 0 := by linear_combination -hrd
    have hlin (k : n) : HasDerivAt (fun u' ↦ u' * lam k + 1) (lam k) (-r) :=
      by simpa using ((hasDerivAt_id' (-r)).mul_const (lam k)).add_const 1
    have hterm (j : n) : HasDerivAt (fun u' ↦ (K j j).re * ∏ k ∈ Finset.univ.erase j,
        (u' * lam k + 1)) (if j = i₁ then (K i₁ i₁).re * (d * P_rest) else
          if j = i₂ then (K i₂ i₂).re * (d * P_rest) else 0) (-r) := by
      have mk {a : n} (ha : a ∈ Finset.univ.erase j) (hfa : lam a = d) :=
        hasDerivAt_prod_of_mem_eq_zero ha (by rw [hfa]; exact h0) fun k _ ↦ hlin k
      by_cases hj1 : j = i₁
      · subst hj1; have hp := mk hi₂_mem hi₂; rw [hi₂, ← hP_rest_eq] at hp
        simpa using hp.const_mul (K j j).re
      · by_cases hj2 : j = i₂
        · subst hj2; have hp := mk (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ _⟩) hi₁
          rw [hi₁, Finset.erase_right_comm, ← hP_rest_eq] at hp
          simpa [hj1] using hp.const_mul (K j j).re
        · have hp := mk (Finset.mem_erase.mpr ⟨Ne.symm hj1, Finset.mem_univ _⟩) hi₁
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_erase.mpr
            ⟨Ne.symm hj2, Finset.mem_univ _⟩⟩) (by rw [hi₂]; exact h0), mul_zero] at hp
          simpa [hj1, hj2] using hp.const_mul (K j j).re
    rw [(HasDerivAt.fun_sum fun j _ ↦ hterm j).deriv,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ hi₂_mem, Finset.sum_eq_zero (fun x hx ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]),
      add_zero]; simp [hi_ne.symm]; ring
  have hq_vv : deriv (fun v' ↦ deriv (fun v'' ↦ kippenhahnPolyEval C (-r) v'' 1) v') 0 =
      2 * P_rest * ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) := by
    have hP_col {k : n} (hk : lam k = d) (j : n) (v' : ℝ) :
        Pmat (-r) v' j k = (v' : ℂ) * K j k := by
      by_cases hjk : j = k
      · subst hjk; rw [hP_diag, hk, show (-r) * d + 1 = 0 by linear_combination -hrd]; simp
      · exact hP_off (-r) v' hjk
    let Q (v' : ℝ) : ℂ := ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) *
      (K (σ i₁) i₁ * K (σ i₂) i₂ * ∏ k ∈ S_rest, Pmat (-r) v' (σ k) k)
    have hfun_v : (fun v'' ↦ kippenhahnPolyEval C (-r) v'' 1) =
        fun v'' ↦ (v'' - 0) ^ 2 * (Q v'').re := (by
      ext v''; rw [hP_eval, sub_zero]
      have hdet : (Pmat (-r) v'').det = ((v'' ^ 2 : ℝ) : ℂ) * Q v'' := (by
        rw [Matrix.det_apply]; dsimp only [Q]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl
          fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.mul_prod_erase _ _ hi₂_mem, hP_col hi₁, hP_col hi₂]; push_cast; ring)
      rw [hdet, Complex.re_ofReal_mul])
    have hQ_cd : ContDiff ℝ 1 (fun v' ↦ (Q v').re) := Complex.reCLM.contDiff.comp (by
      dsimp only [Q, Pmat]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [show ∀ x : ℝ, (x : ℂ) = Complex.ofRealCLM x from fun _ ↦ rfl]; fun_prop)
    have hswap_mem : Equiv.swap i₁ i₂ ∈ Finset.univ.erase (1 : Equiv.Perm n) := Finset.mem_erase.mpr
      ⟨fun heq ↦ hi_ne (by simpa using (Equiv.ext_iff.mp heq i₁).symm), Finset.mem_univ _⟩
    have hQ0 : Q 0 = (K i₁ i₁ * K i₂ i₂ - K i₁ i₂ * K i₂ i₁) * (P_rest : ℂ) := (by
      dsimp only [Q]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm n)),
        ← Finset.add_sum_erase _ _ hswap_mem, Finset.sum_eq_zero (fun σ hσ ↦ by
          obtain ⟨k, hkS, hk_ne⟩ := perm_exists_mem_not_fixed hi_ne
            (Finset.mem_erase.mp (Finset.mem_erase.mp hσ).2).1 (Finset.mem_erase.mp hσ).1
          rw [Finset.prod_eq_zero hkS (by rw [hP_off (-r) 0 hk_ne]; simp), mul_zero, mul_zero]),
        add_zero]
      have hP0 (σ : Equiv.Perm n) (hfix : ∀ k ∈ S_rest, σ k = k) :
          ∏ k ∈ S_rest, Pmat (-r) 0 (σ k) k = (P_rest : ℂ) := by
        rw [hP_rest_eq, Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun k hk ↦ by rw [hfix k hk, hP_diag]; simp
      rw [hP0 1 fun _ _ ↦ rfl, hP0 (Equiv.swap i₁ i₂) fun k hk ↦ Equiv.swap_apply_of_ne_of_ne
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
      simp [Equiv.Perm.sign_swap hi_ne]; ring)
    rw [hfun_v, deriv_deriv_sq_sub_mul (a := 0) hQ_cd, hQ0, ← hermitian_diag_ofReal_re hK i₁,
      ← hermitian_diag_ofReal_re hK i₂, hermitian_mul_conj hK i₁ i₂]; norm_cast; ring
  exact ⟨hq_uu, hq_uv, hq_vv⟩

end SecondPartials

section SpectralSegment

private lemma re_inner_hermitian_eq_sum_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (x : EuclideanSpace ℂ m) :
    (⟪x, H.toEuclideanLin x⟫_ℂ).re =
      ∑ j : m, hH.eigenvalues j * ‖hH.eigenvectorBasis.repr x j‖ ^ 2 := by
  let b := hH.eigenvectorBasis
  rw [← b.repr.inner_map_map x (H.toEuclideanLin x), PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : H.toEuclideanLin (b j) = (hH.eigenvalues j : ℂ) • b j :=
    WithLp.ofLp_injective 2 (by simpa [Complex.coe_smul] using hH.mulVec_eigenvectorBasis j)
  have hadj : ⟪b j, H.toEuclideanLin x⟫_ℂ = ⟪H.toEuclideanLin (b j), x⟫_ℂ := (by conv_lhs =>
    rw [← hH.eq, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right])
  have hrepr : b.repr (H.toEuclideanLin x) j = (hH.eigenvalues j : ℂ) * b.repr x j := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, hadj, hbj,
      inner_smul_left, Complex.conj_ofReal]
  rw [RCLike.inner_apply, hrepr]; set c := b.repr x j
  have hsq : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 :=
    by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]; linear_combination hH.eigenvalues j * hsq

private lemma sum_eq_add_of_ne_eq_zero {n F : Type*} [Fintype n] [AddCommMonoid F]
    {i₁ i₂ : n} (hi_ne : i₁ ≠ i₂) (f : n → F) (h0 : ∀ k : n, k ≠ i₁ → k ≠ i₂ → f k = 0) :
    ∑ k : n, f k = f i₁ + f i₂ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ _⟩),
    Finset.sum_eq_zero (fun k hk ↦ h0 k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1), add_zero]

private lemma numericalRange_inter_normalLine_of_diagonal_realPart
    {n : Type*} [Fintype n] [DecidableEq n] (C : Matrix n n ℂ) (lam : n → ℝ)
    (hReC : (ℜ C : Matrix n n ℂ) = Matrix.diagonal (RCLike.ofReal ∘ lam))
    (d : ℝ) (h_le : ∀ k : n, lam k ≤ d) {i₁ i₂ : n} (hi_ne : i₁ ≠ i₂)
    (hi₁ : lam i₁ = d) (hi₂ : lam i₂ = d) (h_lt : ∀ k : n, k ≠ i₁ → k ≠ i₂ → lam k < d)
    (hK_diff : (((ℑ C : Matrix n n ℂ) i₁ i₁).re - ((ℑ C : Matrix n n ℂ) i₂ i₂).re) ^ 2 +
      4 * ‖(ℑ C : Matrix n n ℂ) i₁ i₂‖ ^ 2 ≠ 0) :
    let K := (ℑ C : Matrix n n ℂ)
    ∃ μ₁ μ₂ : ℝ, μ₁ < μ₂ ∧
      μ₁ ^ 2 - ((K i₁ i₁).re + (K i₂ i₂).re) * μ₁ +
        ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) = 0 ∧
      μ₂ ^ 2 - ((K i₁ i₁).re + (K i₂ i₂).re) * μ₂ +
        ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) = 0 ∧
      HasFlatPortionOn C (Complex.normalLine 0 d) ∧
      frontier C.numericalRange ∩ Complex.normalLine 0 d =
        segment ℝ (↑d + Complex.I * ↑μ₁) (↑d + Complex.I * ↑μ₂) ∧
      C.numericalRange ∩ Complex.normalLine 0 d =
        segment ℝ (↑d + Complex.I * ↑μ₁) (↑d + Complex.I * ↑μ₂) := by
  intro K; have hK : K.IsHermitian := isHermitian_imaginaryPart_hf C
  let ι : Fin 2 → n := ![i₁, i₂]; let K2 : Matrix (Fin 2) (Fin 2) ℂ := K.submatrix ι ι
  have hK2 : K2.IsHermitian := hK.submatrix ι
  have hpoly (t : ℝ) : t ^ 2 - ((K i₁ i₁).re + (K i₂ i₂).re) * t +
      ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) =
      (t - hK2.eigenvalues 0) * (t - hK2.eigenvalues 1) := by
    have hchar : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - K2).det =
        ((t - hK2.eigenvalues 0 : ℝ) : ℂ) * ((t - hK2.eigenvalues 1 : ℝ) : ℂ) := (by
      let ev := Polynomial.evalRingHom (t : ℂ)
      have hev : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - K2).det = ev K2.charpoly := (by
        rw [Matrix.charpoly, RingHom.map_det]; congr 1; ext a b
        by_cases hab : a = b <;> simp [ev, Matrix.charmatrix, hab])
      rw [hev, show ev K2.charpoly = Polynomial.eval (t : ℂ) K2.charpoly from rfl,
        hK2.charpoly_eq, Polynomial.eval_prod, Fin.prod_univ_two]; simp)
    have hdet : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - K2).det = ((t ^ 2 - ((K i₁ i₁).re +
        (K i₂ i₂).re) * t + ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      have h00 : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - K2) 0 0 = (t : ℂ) - K i₁ i₁ := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue,
          ↓reduceIte, smul_eq_mul, mul_one]; rfl
      have h11 : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - K2) 1 1 = (t : ℂ) - K i₂ i₂ := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue,
          ↓reduceIte, smul_eq_mul, mul_one]; rfl
      have h01 : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - K2) 0 1 = -K i₁ i₂ := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, mul_zero, zero_sub]; rfl
      have h10 : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - K2) 1 0 = -K i₂ i₁ := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, mul_zero, zero_sub]; rfl
      rw [h00, h11, h01, h10, neg_mul_neg, ← hermitian_diag_ofReal_re hK i₁,
        ← hermitian_diag_ofReal_re hK i₂, hermitian_mul_conj hK i₁ i₂]
      norm_cast; ring
    simpa only [Complex.ofReal_re, ← Complex.ofReal_mul] using
      congrArg Complex.re (hdet.symm.trans hchar)
  have hne_eig : hK2.eigenvalues 0 ≠ hK2.eigenvalues 1 := fun heq ↦ hK_diff (by
    have h0 := hpoly 0; have h1 := hpoly 1
    have hsq : (hK2.eigenvalues 0 - hK2.eigenvalues 1) ^ 2 = ((K i₁ i₁).re - (K i₂ i₂).re) ^ 2 +
        4 * ‖K i₁ i₂‖ ^ 2 := by
      linear_combination
        (hK2.eigenvalues 0 + hK2.eigenvalues 1 + (K i₁ i₁).re + (K i₂ i₂).re) * (h1 - h0) +
          4 * h0
    rw [heq, sub_self, zero_pow two_ne_zero] at hsq; exact hsq.symm)
  let μ₁ := min (hK2.eigenvalues 0) (hK2.eigenvalues 1)
  let μ₂ := max (hK2.eigenvalues 0) (hK2.eigenvalues 1)
  have hμ_lt : μ₁ < μ₂ := min_lt_max.mpr hne_eig
  obtain ⟨j₁, j₂, hj₁, hj₂⟩ : ∃ j₁ j₂ : Fin 2,
      hK2.eigenvalues j₁ = μ₁ ∧ hK2.eigenvalues j₂ = μ₂ := by
    rcases le_total (hK2.eigenvalues 0) (hK2.eigenvalues 1) with h01 | h10
    · exact ⟨0, 1, (min_eq_left h01).symm, (max_eq_right h01).symm⟩
    · exact ⟨1, 0, (min_eq_right h10).symm, (max_eq_left h10).symm⟩
  have hq (μ : ℝ) (j : Fin 2) (hj : hK2.eigenvalues j = μ) : μ ^ 2 - ((K i₁ i₁).re +
      (K i₂ i₂).re) * μ + ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) = 0 :=
    by rw [hpoly μ, ← hj]; fin_cases j <;> simp
  have hC_quad (x : EuclideanSpace ℂ n) : ⟪x, C.toEuclideanLin x⟫_ℂ =
      ((∑ k : n, lam k * ‖x k‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((⟪x, K.toEuclideanLin x⟫_ℂ).re : ℂ) := by
    have hlin : C.toEuclideanLin x = (ℜ C : Matrix n n ℂ).toEuclideanLin x +
        Complex.I • K.toEuclideanLin x := (WithLp.ofLp_injective 2 <| by
      change (C *ᵥ x.ofLp) = ((ℜ C : Matrix n n ℂ) *ᵥ x.ofLp + (Complex.I • K *ᵥ x.ofLp))
      conv_lhs => rw [← realPart_add_I_smul_imaginaryPart C, Matrix.add_mulVec, Matrix.smul_mulVec])
    have hRe_in : ⟪x, (ℜ C : Matrix n n ℂ).toEuclideanLin x⟫_ℂ =
        ((∑ k : n, lam k * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.inner_apply, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [RCLike.inner_apply, toEuclideanLin, toLpLin_apply, hReC, mulVec_diagonal,
        Function.comp_apply]; rw [show RCLike.ofReal (lam k) = (lam k : ℂ) from rfl, mul_assoc,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    have hK_im : (⟪x, K.toEuclideanLin x⟫_ℂ).im = 0 := by
      have hadj : ⟪K.toEuclideanLin x, x⟫_ℂ = ⟪x, K.toEuclideanLin x⟫_ℂ := by conv_lhs =>
        rw [← hK.eq, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      have hconj : star ⟪x, K.toEuclideanLin x⟫_ℂ = ⟪x, K.toEuclideanLin x⟫_ℂ :=
        (inner_conj_symm _ _).trans hadj
      have him := congrArg Complex.im hconj
      rw [Complex.star_def, Complex.conj_im] at him; linarith
    rw [hlin, inner_add_right, inner_smul_right, hRe_in]; apply Complex.ext <;> simp [hK_im]
  let lift (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ n :=
    WithLp.toLp 2 fun k ↦ if k = i₁ then v 0 else if k = i₂ then v 1 else 0
  have hlift_norm (v : EuclideanSpace ℂ (Fin 2)) : ‖lift v‖ = ‖v‖ := by
    have hsq : ‖lift v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        sum_eq_add_of_ne_eq_zero hi_ne (fun k ↦ ‖lift v k‖ ^ 2)
          fun k hk1 hk2 ↦ by simp [lift, hk1, hk2]]
      simp [lift, hi_ne.symm]
    nlinarith [norm_nonneg (lift v), norm_nonneg v]
  have hlift_quad (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1) :
      ⟪lift v, C.toEuclideanLin (lift v)⟫_ℂ =
        (d : ℂ) + Complex.I * ((⟪v, K2.toEuclideanLin v⟫_ℂ).re : ℂ) := by
    have hRe_sum : ∑ k : n, lam k * ‖lift v k‖ ^ 2 = d := by
      rw [sum_eq_add_of_ne_eq_zero hi_ne (fun k ↦ lam k * ‖lift v k‖ ^ 2)
        fun k hk1 hk2 ↦ by simp [lift, hk1, hk2]]
      have hv_sq : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq v
        rw [hv, one_pow, Fin.sum_univ_two] at h; exact h.symm
      simp only [lift, ↓reduceIte, hi_ne.symm, hi₁, hi₂]; linear_combination d * hv_sq
    have hK_eq : ⟪lift v, K.toEuclideanLin (lift v)⟫_ℂ = ⟪v, K2.toEuclideanLin v⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, sum_eq_add_of_ne_eq_zero hi_ne
        (fun k ↦ ⟪lift v k, K.toEuclideanLin (lift v) k⟫_ℂ)
        fun k hk1 hk2 ↦ by simp [lift, hk1, hk2]]
      have hrow (j : n) : (K *ᵥ (lift v).ofLp) j = K j i₁ * v 0 + K j i₂ * v 1 := by
        rw [mulVec, dotProduct, sum_eq_add_of_ne_eq_zero hi_ne (fun k ↦ K j k * (lift v).ofLp k)
          fun k hk1 hk2 ↦ by simp [lift, hk1, hk2]]; simp [lift, hi_ne.symm]
      have hrow2 (a : Fin 2) : (K2 *ᵥ v.ofLp) a = K (ι a) i₁ * v 0 + K (ι a) i₂ * v 1 := by
        rw [mulVec, dotProduct, Fin.sum_univ_two]; rfl
      change ⟪(lift v).ofLp i₁, (K *ᵥ (lift v).ofLp) i₁⟫_ℂ +
          ⟪(lift v).ofLp i₂, (K *ᵥ (lift v).ofLp) i₂⟫_ℂ =
        ⟪v.ofLp 0, (K2 *ᵥ v.ofLp) 0⟫_ℂ + ⟪v.ofLp 1, (K2 *ᵥ v.ofLp) 1⟫_ℂ
      rw [hrow i₁, hrow i₂, hrow2 0, hrow2 1]
      simp [RCLike.inner_apply, lift, hi_ne.symm, ι]
    rw [hC_quad, hRe_sum, hK_eq]
  have hmem_eig (j : Fin 2) : ↑d + Complex.I * ↑(hK2.eigenvalues j) ∈ C.numericalRange := by
    let v := hK2.eigenvectorBasis j; have hv := hK2.eigenvectorBasis.norm_eq_one j
    have hK2v : K2.toEuclideanLin v = (hK2.eigenvalues j : ℂ) • v :=
      WithLp.ofLp_injective 2 (by simpa [Complex.coe_smul] using hK2.mulVec_eigenvectorBasis j)
    refine mem_numericalRange_iff.mpr ⟨lift v, by rw [hlift_norm, hv], ?_⟩
    rw [hlift_quad v hv, hK2v, inner_smul_right, inner_self_eq_norm_sq_to_K, hv,
      RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
  have hseg_sub : segment ℝ (↑d + Complex.I * ↑μ₁) (↑d + Complex.I * ↑μ₂) ⊆
      C.numericalRange ∩ Complex.normalLine 0 d := fun w hw ↦ by
    refine ⟨C.convex_numericalRange.segment_subset (hj₁ ▸ hmem_eig j₁) (hj₂ ▸ hmem_eig j₂) hw, ?_⟩
    rcases hw with ⟨a, b, _, _, hab, rfl⟩
    simp only [Complex.mem_normalLine_iff, Real.cos_zero, mul_one, Real.sin_zero, mul_zero,
      add_zero, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero]; linear_combination d * hab
  have hW_le : ∀ z ∈ C.numericalRange, z.re ≤ d := fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    rw [hC_quad]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero]
    have hx_sq : ∑ k : n, ‖x k‖ ^ 2 = 1 :=
      by have h := EuclideanSpace.norm_sq_eq x; rwa [hx, one_pow, eq_comm] at h
    rw [← mul_one d, ← hx_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h_le k) (sq_nonneg _)
  have hsub_seg : C.numericalRange ∩ Complex.normalLine 0 d ⊆
      segment ℝ (↑d + Complex.I * ↑μ₁) (↑d + Complex.I * ↑μ₂) := by
    rintro z ⟨hzW, hzL⟩; have hz_re : z.re = d := by simpa using hzL
    obtain ⟨x, hx, hx_eq⟩ := mem_numericalRange_iff.mp hzW
    have hx_re : ∑ k : n, lam k * ‖x k‖ ^ 2 = d := by
      have h := congrArg Complex.re hx_eq
      rw [hC_quad] at h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero] at h
      linarith
    have hx_sq : ∑ k : n, ‖x k‖ ^ 2 = 1 :=
      by have h := EuclideanSpace.norm_sq_eq x; rwa [hx, one_pow, eq_comm] at h
    have hdiff0 : ∑ k : n, (d - lam k) * ‖x k‖ ^ 2 = 0 :=
      by simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sq, hx_re, mul_one,
        sub_self]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (h_le k)) (sq_nonneg _)).mp hdiff0
    have hx_zero (k : n) (hk1 : k ≠ i₁) (hk2 : k ≠ i₂) : x k = 0 :=
      (mul_eq_zero.mp (hterm0 k (Finset.mem_univ k))).elim
        (fun hdl ↦ absurd (sub_eq_zero.mp hdl) (h_lt k hk1 hk2).ne')
        (fun hnx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hnx))
    let x2 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![x i₁, x i₂]
    have hlift_x2 : lift x2 = x := WithLp.ofLp_injective 2 <| funext fun k ↦ by
      by_cases hk1 : k = i₁; · subst hk1; simp [lift, x2]
      by_cases hk2 : k = i₂; · subst hk2; simp [lift, x2, hk1]
      simp [lift, hk1, hk2, hx_zero k hk1 hk2]
    have hx2_norm : ‖x2‖ = 1 := by rw [← hlift_norm, hlift_x2, hx]
    have hzim : z.im = (⟪x2, K2.toEuclideanLin x2⟫_ℂ).re := by
      have h := congrArg Complex.im hx_eq; rw [← hlift_x2, hlift_quad x2 hx2_norm] at h
      simpa using h.symm
    have hrep_sq : ∑ j : Fin 2, ‖hK2.eigenvectorBasis.repr x2 j‖ ^ 2 = 1 :=
      by rw [← EuclideanSpace.norm_sq_eq, hK2.eigenvectorBasis.repr.norm_map, hx2_norm, one_pow]
    have hμ₁_le : μ₁ ≤ z.im := by
      have hj (j : Fin 2) : μ₁ ≤ hK2.eigenvalues j := by
        fin_cases j
        · exact min_le_left _ _
        · exact min_le_right _ _
      rw [hzim, re_inner_hermitian_eq_sum_eigenvalues hK2 x2, ← mul_one μ₁, ← hrep_sq,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hj j) (sq_nonneg _)
    have hμ₂_ge : z.im ≤ μ₂ := by
      have hj (j : Fin 2) : hK2.eigenvalues j ≤ μ₂ := by
        fin_cases j
        · exact le_max_left _ _
        · exact le_max_right _ _
      rw [hzim, re_inner_hermitian_eq_sum_eigenvalues hK2 x2, ← mul_one μ₂, ← hrep_sq,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hj j) (sq_nonneg _)
    let θ := (z.im - μ₁) / (μ₂ - μ₁); have hden_pos : 0 < μ₂ - μ₁ := sub_pos.mpr hμ_lt
    refine ⟨1 - θ, θ, ?_, div_nonneg (sub_nonneg.mpr hμ₁_le) hden_pos.le, sub_add_cancel 1 θ, ?_⟩
    · rw [show 1 - θ = (μ₂ - z.im) / (μ₂ - μ₁) by dsimp only [θ]; field_simp [hden_pos.ne']; ring]
      exact div_nonneg (sub_nonneg.mpr hμ₂_ge) hden_pos.le
    · apply Complex.ext <;> simp [hz_re]; · ring
      · dsimp only [θ]; field_simp [hden_pos.ne']; ring
  have hW_eq := Subset.antisymm hsub_seg hseg_sub
  have hfr_eq : frontier C.numericalRange ∩ Complex.normalLine 0 d =
      C.numericalRange ∩ Complex.normalLine 0 d := by
    refine Subset.antisymm (inter_subset_inter_left _ fun _ hz ↦
        C.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hz)
      fun z ⟨hzW, hzL⟩ ↦ ⟨⟨subset_closure hzW, fun hint ↦ ?_⟩, hzL⟩
    obtain ⟨U, hUW, hU_open, hzU⟩ := mem_interior.mp hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
    have hle := hW_le _ (hUW (hball (by rw [Metric.mem_ball, dist_self_add_left,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]; exact half_lt_self hε)))
    have hz_re : z.re = d := by simpa using hzL
    rw [Complex.add_re, Complex.ofReal_re, hz_re] at hle; linarith
  exact ⟨μ₁, μ₂, hμ_lt, hq μ₁ j₁ hj₁, hq μ₂ j₂ hj₂,
    hasFlatPortionOn_iff.mpr ⟨↑d + Complex.I * ↑μ₁, ↑d + Complex.I * ↑μ₂,
      fun heq ↦ hμ_lt.ne (by simpa using congrArg Complex.im heq), by rw [hfr_eq, hW_eq]⟩,
    hfr_eq.trans hW_eq, hW_eq⟩

private def rotCLE (φ : ℝ) : ℂ ≃L[ℝ] ℂ :=
  let α := Complex.exp (Complex.I * φ)
  { toFun := (α * ·), invFun := (α⁻¹ * ·), left_inv := fun _ ↦ by simp [α, Complex.exp_ne_zero],
    right_inv := fun _ ↦ by simp [α, Complex.exp_ne_zero], map_add' := fun x y ↦ mul_add α x y,
    map_smul' := fun t z ↦ by simp [Complex.real_smul]; ring,
    continuous_toFun := continuous_const.mul continuous_id,
    continuous_invFun := continuous_const.mul continuous_id }

private lemma rotCLE_apply (φ : ℝ) (z : ℂ) : rotCLE φ z = Complex.exp (Complex.I * φ) * z := (rfl)

/-- **Kippenhahn's Hessian-singularity criterion for a flat portion**: if `0 ∈ A.numericalRange`,
the gradient of `A.kippenhahnPolyEval` vanishes at `(u₀, v₀, 1)`, the second partial derivatives
`a₁₁`, `a₁₂`, `a₂₂` satisfy `a₂₂ ≠ 0`, `a₁₁ * a₂₂ < a₁₂ ^ 2`, and
`a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0`, and every real root `γ` of
`A.kippenhahnPolyEval u₀ v₀ γ = 0` satisfies `γ ≤ 1`, then `A` has a flat portion on
`PaperLib.Complex.kippenhahnLine u₀ v₀` with endpoints `kippenhahnHessianEndpoint₁` and
`kippenhahnHessianEndpoint₂`. -/
theorem hasFlatPortionOn_kippenhahnLine_of_hessian_singularity
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (u₀ v₀ : ℝ)
    (h0 : (0 : ℂ) ∈ A.numericalRange)
    (hgrad : deriv (fun u' ↦ kippenhahnPolyEval A u' v₀ 1) u₀ = 0 ∧
      deriv (fun v' ↦ kippenhahnPolyEval A u₀ v' 1) v₀ = 0 ∧
      deriv (fun w' ↦ kippenhahnPolyEval A u₀ v₀ w') 1 = 0) :
    let a₁₁ := deriv (fun u' ↦ deriv (fun u'' ↦ kippenhahnPolyEval A u'' v₀ 1) u') u₀
    let a₁₂ := deriv (fun u' ↦ deriv (fun v' ↦ kippenhahnPolyEval A u' v' 1) v₀) u₀
    let a₂₂ := deriv (fun v' ↦ deriv (fun v'' ↦ kippenhahnPolyEval A u₀ v'' 1) v') v₀
    let z₁ := kippenhahnHessianEndpoint₁ u₀ v₀ a₁₁ a₁₂ a₂₂
    let z₂ := kippenhahnHessianEndpoint₂ u₀ v₀ a₁₁ a₁₂ a₂₂
    a₂₂ ≠ 0 → a₁₁ * a₂₂ < a₁₂ ^ 2 → a₁₁ * u₀ ^ 2 + 2 * a₁₂ * u₀ * v₀ + a₂₂ * v₀ ^ 2 ≠ 0 →
      (∀ γ : ℝ, kippenhahnPolyEval A u₀ v₀ γ = 0 → γ ≤ 1) →
      z₁ ≠ z₂ ∧ HasFlatPortionOn A (Complex.kippenhahnLine u₀ v₀) ∧
        frontier A.numericalRange ∩ Complex.kippenhahnLine u₀ v₀ = segment ℝ z₁ z₂ ∧
        A.numericalRange ∩ Complex.kippenhahnLine u₀ v₀ = segment ℝ z₁ z₂ := by
  intro a₁₁ a₁₂ a₂₂ z₁ z₂ ha22 hdisc hden hext
  have hne_n : Nonempty n := A.numericalRange_nonempty_iff.mp ⟨0, h0⟩
  let r := Real.sqrt (u₀ ^ 2 + v₀ ^ 2); let d := 1 / r
  have hr : 0 < r := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (by positivity) (uv_sq_ne_zero_of_quad_ne_zero hden).symm)
  have hd : 0 < d := one_div_pos.mpr hr; have hrd : r * d = 1 := mul_one_div_cancel hr.ne'
  let ζ : ℂ := ⟨-u₀, -v₀⟩; let φ := Complex.arg ζ
  have hζ_norm : ‖ζ‖ = r := by
    rw [← Real.sqrt_sq (norm_nonneg ζ), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact congrArg Real.sqrt (by simp [ζ, pow_two])
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ_norm ▸ hr.ne')
  have hu₀ : -r * Real.cos φ = u₀ :=
    by rw [show Real.cos φ = -u₀ / r from hζ_norm ▸ Complex.cos_arg hζ_ne]; field_simp [hr.ne']
  have hv₀ : -r * Real.sin φ = v₀ := by
    rw [show Real.sin φ = -v₀ / r from hζ_norm ▸ Complex.sin_arg (x := ζ)]
    field_simp [hr.ne']
  let B := Complex.exp (-Complex.I * φ) • A; let H : Matrix n n ℂ := (ℜ B : Matrix n n ℂ)
  have hH : H.IsHermitian :=
    by simpa only [IsHermitian, ← star_eq_conjTranspose] using (ℜ B).property.star_eq
  let U : Matrix n n ℂ := hH.eigenvectorUnitary; let C : Matrix n n ℂ := Uᴴ * B * U
  let lam := hH.eigenvalues
  have hReC : (ℜ C : Matrix n n ℂ) = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    rw [realPart_conjTranspose_mul_mul_unitary_hf hH.eigenvectorUnitary.prop B]
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_conjTranspose, U] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hA_poly (γ : ℝ) : kippenhahnPolyEval A u₀ v₀ γ = ∏ i : n, (γ - r * lam i) := by
    conv_lhs => rw [← hu₀, ← hv₀]
    exact kippenhahnPolyEval_neg_mul_cos_neg_mul_sin_eq_prod_eigenvalues A r φ γ hH
  have h_le : ∀ k : n, lam k ≤ d := fun k ↦ by
    have hle1 : r * lam k ≤ 1 := hext (r * lam k) (by
      rw [hA_poly]; exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _))
    nlinarith [hrd, hr]
  have hval0 : kippenhahnPolyEval A u₀ v₀ 1 = 0 := by
    have heul := euler_kippenhahnPolyEval A u₀ v₀ 1; rw [hgrad.1, hgrad.2.1, hgrad.2.2] at heul
    exact (mul_eq_zero.mp (by linear_combination -heul)).resolve_left
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨i₁, -, hi₁_eq⟩ := Finset.prod_eq_zero_iff.mp (by rw [← hA_poly 1, hval0])
  have hi₁ : lam i₁ = d := by
    have h1 : r * lam i₁ = 1 := (sub_eq_zero.mp hi₁_eq).symm
    linear_combination d * h1 - lam i₁ * hrd
  have hderiv1 : ∏ k ∈ Finset.univ.erase i₁, (1 - r * lam k) = 0 := by
    have hp := (hasDerivAt_prod_of_mem_eq_zero (Finset.mem_univ i₁) (by rw [hi₁, hrd, sub_self])
      fun k _ ↦ ((hasDerivAt_id' 1).sub_const (r * lam k))).deriv
    rw [one_mul] at hp; rw [← hp, show (fun γ ↦ ∏ i : n, (γ - r * lam i)) =
      fun γ ↦ kippenhahnPolyEval A u₀ v₀ γ from funext fun γ ↦ (hA_poly γ).symm]; exact hgrad.2.2
  obtain ⟨i₂, hi₂_mem, hi₂_eq⟩ := Finset.prod_eq_zero_iff.mp hderiv1
  have hi_ne : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_mem).1.symm
  have hi₂ : lam i₂ = d := by
    have h1 : r * lam i₂ = 1 := (sub_eq_zero.mp hi₂_eq).symm
    linear_combination d * h1 - lam i₂ * hrd
  have hBC (u v w : ℝ) : kippenhahnPolyEval C u v w = kippenhahnPolyEval B u v w :=
    kippenhahnPolyEval_conjTranspose_mul_mul_unitary hH.eigenvectorUnitary.prop B u v w
  have hB_exp : B = Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • A :=
    by dsimp only [B]; congr 2; push_cast; ring
  have hru := deriv_deriv_kippenhahnPolyEval_exp_I_smul_uu A (-φ) (-r) 0 1
  have hrv := deriv_deriv_kippenhahnPolyEval_exp_I_smul_uv A (-φ) (-r) 0 1
  have hrw := deriv_deriv_kippenhahnPolyEval_exp_I_smul_vv A (-φ) (-r) 0 1
  have hu_rot : (-r) * Real.cos (-φ) + 0 * Real.sin (-φ) = u₀ := by simp [hu₀]
  have hv_rot : -(-r) * Real.sin (-φ) + 0 * Real.cos (-φ) = v₀ := by simp; linarith [hv₀]
  rw [← hB_exp, hu_rot, hv_rot] at hru hrv hrw
  simp_rw [← hBC, Real.cos_neg, Real.sin_neg] at hru hrv hrw
  obtain ⟨hq_uu, hq_uv, hq_vv⟩ := second_partials_diagonal_realPart C lam hReC hrd hi_ne hi₁ hi₂
  set c := Real.cos φ; set s := Real.sin φ
  set q_uu := c ^ 2 * a₁₁ + 2 * c * s * a₁₂ + s ^ 2 * a₂₂
  set q_uv := -(c * s * a₁₁) + (c ^ 2 - s ^ 2) * a₁₂ + c * s * a₂₂
  set q_vv := s ^ 2 * a₁₁ - 2 * c * s * a₁₂ + c ^ 2 * a₂₂
  set P_rest := ∏ k ∈ (Finset.univ.erase i₁).erase i₂, (1 - r * lam k)
  set K := (ℑ C : Matrix n n ℂ)
  have hq_uu' : 2 * P_rest * d ^ 2 = q_uu :=
    by rw [← hq_uu, hru]; dsimp only [q_uu, a₁₁, a₁₂, a₂₂, c, s]; ring
  have hq_uv' : P_rest * d * ((K i₁ i₁).re + (K i₂ i₂).re) = q_uv :=
    by rw [← hq_uv, hrv]; dsimp only [q_uv, a₁₁, a₁₂, a₂₂, c, s]; ring
  have hq_vv' : 2 * P_rest * ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) = q_vv :=
    by rw [← hq_vv, hrw]; dsimp only [q_vv, a₁₁, a₁₂, a₂₂, c, s]; ring
  have hdet_inv : q_uv ^ 2 - q_uu * q_vv = a₁₂ ^ 2 - a₁₁ * a₂₂ := by
    rw [show q_uv ^ 2 - q_uu * q_vv = (c ^ 2 + s ^ 2) ^ 2 * (a₁₂ ^ 2 - a₁₁ * a₂₂) by
      dsimp only [q_uu, q_uv, q_vv]; ring, Real.cos_sq_add_sin_sq φ, one_pow, one_mul]
  have hdisc_C : (P_rest * d) ^ 2 *
      (((K i₁ i₁).re - (K i₂ i₂).re) ^ 2 + 4 * ‖K i₁ i₂‖ ^ 2) = a₁₂ ^ 2 - a₁₁ * a₂₂ :=
    by rw [← hdet_inv, ← hq_uu', ← hq_uv', ← hq_vv']; ring
  have hP_ne : P_rest ≠ 0 :=
    fun h0_P ↦ by rw [h0_P, zero_mul, zero_pow two_ne_zero, zero_mul] at hdisc_C; linarith [hdisc]
  have hK_diff : ((K i₁ i₁).re - (K i₂ i₂).re) ^ 2 + 4 * ‖K i₁ i₂‖ ^ 2 ≠ 0 :=
    fun h0_K ↦ by rw [h0_K, mul_zero] at hdisc_C; linarith [hdisc]
  have h_lt (k : n) (hk1 : k ≠ i₁) (hk2 : k ≠ i₂) : lam k < d :=
    lt_of_le_of_ne (h_le k) fun heq ↦ hP_ne (Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩)
      (by rw [heq, hrd, sub_self]))
  obtain ⟨μ₁, μ₂, hμ_lt, hq₁, hq₂, hflat_C, hfr_C, hW_C⟩ :=
    numericalRange_inter_normalLine_of_diagonal_realPart
      C lam hReC d h_le hi_ne hi₁ hi₂ h_lt hK_diff
  have hA_eq : A = Complex.exp (Complex.I * φ) • B := (by dsimp only [B]; rw [smul_smul,
    ← Complex.exp_add, show Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 by ring,
    Complex.exp_zero, one_smul])
  have hL_eq : Complex.normalLine φ d = Complex.kippenhahnLine u₀ v₀ := by
    rw [Complex.normalLine_eq_kippenhahnLine hd.ne',
      show -Real.cos φ / d = u₀ by dsimp only [d]; rw [← hu₀]; field_simp [hr.ne']; ring,
      show -Real.sin φ / d = v₀ by dsimp only [d]; rw [← hv₀]; field_simp [hr.ne']; ring]
  have hflat_A : HasFlatPortionOn A (Complex.kippenhahnLine u₀ v₀) := by
    rw [← hL_eq, show Complex.normalLine φ d = Complex.normalLine (0 + φ) d by rw [zero_add],
      hA_eq, hasFlatPortionOn_exp_I_smul_normalLine_iff]
    exact (hasFlatPortionOn_conjTranspose_mul_mul_unitary_iff
      hH.eigenvectorUnitary.prop).mp hflat_C
  let e := rotCLE φ
  have hW_img : A.numericalRange = e '' C.numericalRange := (by
    rw [numericalRange_conjTranspose_mul_mul_unitary hH.eigenvectorUnitary.prop B, hA_eq,
      numericalRange_smul]; simp_rw [← rotCLE_apply φ]; rfl)
  have hfr_img : frontier A.numericalRange = e '' frontier C.numericalRange :=
    by rw [hW_img]; exact (e.toHomeomorph.image_frontier C.numericalRange).symm
  have hL_img : Complex.kippenhahnLine u₀ v₀ = e '' Complex.normalLine 0 d := (by
    rw [← hL_eq, show Complex.normalLine φ d = Complex.normalLine (0 + φ) d by rw [zero_add],
      ← Complex.image_exp_I_mul_normalLine φ 0 d]; simp_rw [← rotCLE_apply φ]; rfl)
  let w₁ := e (↑d + Complex.I * ↑μ₁); let w₂ := e (↑d + Complex.I * ↑μ₂)
  have hseg_img : e '' segment ℝ (↑d + Complex.I * ↑μ₁) (↑d + Complex.I * ↑μ₂) =
      segment ℝ w₁ w₂ := image_segment ℝ e.toLinearEquiv.toLinearMap.toAffineMap _ _
  have hw_end (μ : ℝ) (hμ : μ ^ 2 - ((K i₁ i₁).re + (K i₂ i₂).re) * μ +
        ((K i₁ i₁).re * (K i₂ i₂).re - ‖K i₁ i₂‖ ^ 2) = 0) :
      e (↑d + Complex.I * ↑μ) = z₁ ∨ e (↑d + Complex.I * ↑μ) = z₂ := by
    have hre : (e (↑d + Complex.I * ↑μ)).re = c * d - s * μ := (by
      rw [rotCLE_apply, Complex.mul_re, mul_comm Complex.I (φ : ℂ), Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]; simp [c, s])
    have him : (e (↑d + Complex.I * ↑μ)).im = s * d + c * μ := (by
      rw [rotCLE_apply, Complex.mul_im, mul_comm Complex.I (φ : ℂ), Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]; simp [c, s]; ring)
    have hQ : a₂₂ * (e (↑d + Complex.I * ↑μ)).re ^ 2 -
        2 * a₁₂ * (e (↑d + Complex.I * ↑μ)).re * (e (↑d + Complex.I * ↑μ)).im +
        a₁₁ * (e (↑d + Complex.I * ↑μ)).im ^ 2 = 0 := by
      rw [hre, him, show a₂₂ * (c * d - s * μ) ^ 2 - 2 * a₁₂ * (c * d - s * μ) * (s * d + c * μ) +
          a₁₁ * (s * d + c * μ) ^ 2 = q_vv * d ^ 2 - 2 * q_uv * d * μ + q_uu * μ ^ 2 by
        dsimp only [q_uu, q_uv, q_vv]; ring, ← hq_uu', ← hq_uv', ← hq_vv']
      linear_combination (2 * P_rest * d ^ 2) * hμ
    exact eq_endpoint_of_mem_kippenhahnLine_of_quadratic ha22 hdisc hden
      (by rw [hL_img]; exact ⟨↑d + Complex.I * ↑μ, by simp, rfl⟩) hQ
  have hw_ne : w₁ ≠ w₂ :=
    fun heq ↦ hμ_lt.ne (by simpa using congrArg Complex.im (e.injective heq))
  have hseg_eq : segment ℝ w₁ w₂ = segment ℝ z₁ z₂ := by
    rcases hw_end μ₁ hq₁ with h1 | h1 <;> rcases hw_end μ₂ hq₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hw_ne
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, segment_symm]
    · exact absurd (h1.trans h2.symm) hw_ne
  exact ⟨kippenhahnHessianEndpoint₁_ne_endpoint₂ ha22 hdisc hden, hflat_A,
    by rw [hfr_img, hL_img, ← Set.image_inter e.injective, hfr_C, hseg_img, hseg_eq],
    by rw [hW_img, hL_img, ← Set.image_inter e.injective, hW_C, hseg_img, hseg_eq]⟩

end SpectralSegment

end PaperLib.Matrix
