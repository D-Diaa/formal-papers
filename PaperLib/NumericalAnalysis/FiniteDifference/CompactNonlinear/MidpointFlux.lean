module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sliding-Average Flux Deconvolution and Conservative Divergence Operators

Reusable numerical-analysis theory for sliding-average conservative finite-difference flux
deconvolution (WCNS5) and discrete divergence operators:

1. **Sliding-average implicit flux** (`slidingCellAvg`): sliding-cell integral average
   $h^{-1} \int_{x - h/2}^{x + h/2} H(\xi)\,d\xi$ on normed real spaces, linearity, constant
   preservation, affine change of variables, and the Fundamental Theorem of Calculus.
2. **Five-point explicit WCNS midpoint-to-interface flux deconvolution** (`wcns5Flux`,
   `wcns5GridFlux`): reflection symmetry, linear-map equivariance, norm stability (`301 / 240`),
   exactness on degree `≤ 5` polynomials, exact sixth-degree residual `(225 / 448) * h ^ 6` and
   vanishing seventh-degree residual, quantitative `C^6` Taylor truncation bound, fifth-order
   perturbed interface bound, and 1D/2D conservative divergence operators (`wcns1DDivOp`,
   `wcns2DDivOp`) with rectangular telescoping and periodic zero-sum conservation.

## Main declarations

- `PaperLib.NumericalAnalysis.slidingCellAvg`,
  `PaperLib.NumericalAnalysis.slidingCellAvg_const`,
  `PaperLib.NumericalAnalysis.slidingCellAvg_add`,
  `PaperLib.NumericalAnalysis.slidingCellAvg_smul`,
  `PaperLib.NumericalAnalysis.hasDerivAt_slidingCellAvg`,
  `PaperLib.NumericalAnalysis.deriv_slidingCellAvg`.
- `PaperLib.NumericalAnalysis.wcns5Flux`, `PaperLib.NumericalAnalysis.wcns5GridFlux`,
  `PaperLib.NumericalAnalysis.wcns5Flux_const`, `PaperLib.NumericalAnalysis.wcns5Flux_symm`,
  `PaperLib.NumericalAnalysis.wcns5Flux_map_linear`,
  `PaperLib.NumericalAnalysis.norm_wcns5Flux_le`,
  `PaperLib.NumericalAnalysis.wcns5Flux_slidingCellAvg_poly_eq`,
  `PaperLib.NumericalAnalysis.wcns5Flux_slidingCellAvg_sub_X_pow_six`,
  `PaperLib.NumericalAnalysis.wcns5Flux_slidingCellAvg_sub_X_pow_seven`,
  `PaperLib.NumericalAnalysis.abs_wcns5Flux_slidingCellAvg_sub_le`,
  `PaperLib.NumericalAnalysis.norm_wcns5Flux_perturbed_sub_le`.
- `PaperLib.NumericalAnalysis.wcns1DDivOp`, `PaperLib.NumericalAnalysis.wcns2DDivOp`,
  `PaperLib.NumericalAnalysis.sum_Icc_wcns1DDivOp`,
  `PaperLib.NumericalAnalysis.sum_Icc_wcns1DDivOp_eq_zero_of_periodic`,
  `PaperLib.NumericalAnalysis.sum_Icc_product_wcns2DDivOp`,
  `PaperLib.NumericalAnalysis.sum_Icc_product_wcns2DDivOp_eq_zero_of_periodic`.

## References

* Xiaogang Deng and Hanxin Zhang, *Developing High-Order Weighted Compact Nonlinear Schemes*,
  J. Comput. Phys. (2000), `doi:10.1006/jcph.2000.6594`.
* Taku Nonomura and Kozo Fujii, *Effects of difference scheme type in high-order weighted compact
  nonlinear schemes*, J. Comput. Phys. (2009), `doi:10.1016/j.jcp.2009.02.018`.
* Randall J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, `doi:10.1137/1.9780898717839`.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff Interval Topology

namespace PaperLib.NumericalAnalysis

/-! ### Part A: Sliding-Average Implicit Flux and Five-Point WCNS Deconvolution -/

section SlidingCellAvg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sliding cell average `h⁻¹ • ∫ ξ in (x - h / 2)..(x + h / 2), H ξ`. -/
noncomputable def slidingCellAvg (h : ℝ) (H : ℝ → E) (x : ℝ) : E :=
  h⁻¹ • ∫ ξ in (x - h / 2)..(x + h / 2), H ξ

lemma slidingCellAvg_def (h : ℝ) (H : ℝ → E) :
    slidingCellAvg h H = fun x ↦ h⁻¹ • ∫ ξ in (x - h / 2)..(x + h / 2), H ξ := by rfl

lemma slidingCellAvg_apply (h : ℝ) (H : ℝ → E) (x : ℝ) :
    slidingCellAvg h H x = h⁻¹ • ∫ ξ in (x - h / 2)..(x + h / 2), H ξ := by rfl

@[simp, grind =] lemma slidingCellAvg_zero_step (H : ℝ → E) (x : ℝ) :
    slidingCellAvg 0 H x = 0 := by simp [slidingCellAvg_apply]

@[simp, grind =] lemma slidingCellAvg_zero (h x : ℝ) :
    slidingCellAvg h (fun _ : ℝ ↦ (0 : E)) x = 0 := by simp [slidingCellAvg_apply]

/-- For `h ≠ 0` on a complete normed space `E`, `slidingCellAvg` preserves constants. -/
theorem slidingCellAvg_const [CompleteSpace E] {h : ℝ} (hh : h ≠ 0) (c : E) (x : ℝ) :
    slidingCellAvg h (fun _ ↦ c) x = c := by
  rw [slidingCellAvg_apply, intervalIntegral.integral_const,
    show x + h / 2 - (x - h / 2) = h by ring, smul_smul, inv_mul_cancel₀ hh, one_smul]

/-- Additivity of `slidingCellAvg` for interval-integrable functions on `[x - h/2, x + h/2]`. -/
theorem slidingCellAvg_add {h : ℝ} {H₁ H₂ : ℝ → E} {x : ℝ}
    (h₁ : IntervalIntegrable H₁ volume (x - h / 2) (x + h / 2))
    (h₂ : IntervalIntegrable H₂ volume (x - h / 2) (x + h / 2)) :
    slidingCellAvg h (fun ξ ↦ H₁ ξ + H₂ ξ) x =
      slidingCellAvg h H₁ x + slidingCellAvg h H₂ x := by
  rw [slidingCellAvg_apply, slidingCellAvg_apply, slidingCellAvg_apply,
    intervalIntegral.integral_add h₁ h₂, smul_add]

/-- Homogeneity of `slidingCellAvg` under real scalar multiplication. -/
theorem slidingCellAvg_smul (h c : ℝ) (H : ℝ → E) (x : ℝ) :
    slidingCellAvg h (fun ξ ↦ c • H ξ) x = c • slidingCellAvg h H x := by
  rw [slidingCellAvg_apply, slidingCellAvg_apply, intervalIntegral.integral_smul, smul_comm]

/-- Subtraction linearity for `slidingCellAvg` on interval-integrable functions. -/
theorem slidingCellAvg_sub {h : ℝ} {H₁ H₂ : ℝ → E} {x : ℝ}
    (h₁ : IntervalIntegrable H₁ volume (x - h / 2) (x + h / 2))
    (h₂ : IntervalIntegrable H₂ volume (x - h / 2) (x + h / 2)) :
    slidingCellAvg h (fun ξ ↦ H₁ ξ - H₂ ξ) x =
      slidingCellAvg h H₁ x - slidingCellAvg h H₂ x := by
  rw [slidingCellAvg_apply, slidingCellAvg_apply, slidingCellAvg_apply,
    intervalIntegral.integral_sub h₁ h₂, smul_sub]

/-- Change of variables `slidingCellAvg h H (x₀ + m * h) = ∫ u in (m - 1/2)..(m + 1/2),
H (x₀ + h * u)` for `h ≠ 0`. -/
theorem slidingCellAvg_comp_add_mul {h : ℝ} (hh : h ≠ 0) (H : ℝ → E) (x₀ m : ℝ) :
    slidingCellAvg h H (x₀ + m * h) = ∫ u in (m - 1 / 2)..(m + 1 / 2), H (x₀ + h * u) := by
  rw [slidingCellAvg_apply, intervalIntegral.integral_comp_add_mul H hh x₀]; congr 2 <;> ring

/-- Fundamental Theorem of Calculus for `slidingCellAvg`: for `Continuous H` (`[CompleteSpace E]`,
`h ≠ 0`), `HasDerivAt (slidingCellAvg h H) (h⁻¹ • (H (x + h / 2) - H (x - h / 2))) x`. -/
theorem hasDerivAt_slidingCellAvg [CompleteSpace E] {h : ℝ} (hh : h ≠ 0) {H : ℝ → E}
    (hH : Continuous H) (x : ℝ) :
    HasDerivAt (slidingCellAvg h H) (h⁻¹ • (H (x + h / 2) - H (x - h / 2))) x := by
  have hresc : slidingCellAvg h H =
      fun t : ℝ ↦ ∫ u in (t / h - 1 / 2)..(t / h + 1 / 2), H (h * u) := funext fun t ↦ by
    simpa only [zero_add, div_mul_cancel₀ t hh] using slidingCellAvg_comp_add_mul hh H 0 (t / h)
  have hGc : Continuous (fun u : ℝ ↦ H (h * u)) := hH.comp (continuous_const.mul continuous_id)
  have hsplit : (fun t : ℝ ↦ ∫ u in (t / h - 1 / 2)..(t / h + 1 / 2), H (h * u)) =
      fun t : ℝ ↦ (∫ u in (0 : ℝ)..(t / h + 1 / 2), H (h * u)) -
        (∫ u in (0 : ℝ)..(t / h - 1 / 2), H (h * u)) := funext fun t ↦ by
    rw [intervalIntegral.integral_interval_sub_left (hGc.intervalIntegrable _ _)
      (hGc.intervalIntegrable _ _)]
  have hdR : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(t / h + 1 / 2), H (h * u))
      (h⁻¹ • H (h * (x / h + 1 / 2))) x := by
    simpa [Function.comp_def, one_div, mul_one] using
      ((hGc.integral_hasStrictDerivAt 0 (x / h + 1 / 2)).hasDerivAt).scomp x
        (((hasDerivAt_id x).div_const h).add_const (1 / 2))
  have hdL : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(t / h - 1 / 2), H (h * u))
      (h⁻¹ • H (h * (x / h - 1 / 2))) x := by
    simpa [Function.comp_def, one_div, mul_one] using
      ((hGc.integral_hasStrictDerivAt 0 (x / h - 1 / 2)).hasDerivAt).scomp x
        (((hasDerivAt_id x).div_const h).sub_const (1 / 2))
  have hder_eq : h⁻¹ • (H (x + h / 2) - H (x - h / 2)) =
      h⁻¹ • H (h * (x / h + 1 / 2)) - h⁻¹ • H (h * (x / h - 1 / 2)) := by
    rw [mul_add, mul_sub, mul_div_cancel₀ x hh, mul_one_div, smul_sub]
  rw [hresc, hsplit, hder_eq]; exact hdR.fun_sub hdL

/-- Derivative formula for `slidingCellAvg` under `Continuous H` (`[CompleteSpace E]`, `h ≠ 0`). -/
theorem deriv_slidingCellAvg [CompleteSpace E] {h : ℝ} (hh : h ≠ 0) {H : ℝ → E}
    (hH : Continuous H) (x : ℝ) :
    deriv (slidingCellAvg h H) x = h⁻¹ • (H (x + h / 2) - H (x - h / 2)) :=
  (hasDerivAt_slidingCellAvg hh hH x).deriv
end SlidingCellAvg

section WCNS5Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Five-point explicit WCNS midpoint-to-interface flux deconvolution operator. -/
noncomputable def wcns5Flux (fM2 fM1 f0 fP1 fP2 : E) : E :=
  (3 / 640 : ℝ) • fM2 - (29 / 480 : ℝ) • fM1 + (1067 / 960 : ℝ) • f0 -
    (29 / 480 : ℝ) • fP1 + (3 / 640 : ℝ) • fP2

lemma wcns5Flux_def (fM2 fM1 f0 fP1 fP2 : E) : wcns5Flux fM2 fM1 f0 fP1 fP2 =
    (3 / 640 : ℝ) • fM2 - (29 / 480 : ℝ) • fM1 + (1067 / 960 : ℝ) • f0 -
      (29 / 480 : ℝ) • fP1 + (3 / 640 : ℝ) • fP2 := by rfl

lemma wcns5Flux_apply (fM2 fM1 f0 fP1 fP2 : E) : wcns5Flux fM2 fM1 f0 fP1 fP2 =
    (3 / 640 : ℝ) • fM2 - (29 / 480 : ℝ) • fM1 + (1067 / 960 : ℝ) • f0 -
      (29 / 480 : ℝ) • fP1 + (3 / 640 : ℝ) • fP2 := by rfl

/-- Grid-indexed five-point WCNS interface flux `wcns5GridFlux fHalf i` centered at index `i`. -/
noncomputable def wcns5GridFlux (fHalf : ℤ → E) (i : ℤ) : E :=
  wcns5Flux (fHalf (i - 2)) (fHalf (i - 1)) (fHalf i) (fHalf (i + 1)) (fHalf (i + 2))

lemma wcns5GridFlux_def (fHalf : ℤ → E) (i : ℤ) : wcns5GridFlux fHalf i =
    wcns5Flux (fHalf (i - 2)) (fHalf (i - 1)) (fHalf i) (fHalf (i + 1)) (fHalf (i + 2)) := by rfl

lemma wcns5GridFlux_apply (fHalf : ℤ → E) (i : ℤ) : wcns5GridFlux fHalf i =
    wcns5Flux (fHalf (i - 2)) (fHalf (i - 1)) (fHalf i) (fHalf (i + 1)) (fHalf (i + 2)) := by rfl

@[simp, grind =] lemma wcns5Flux_const (c : E) : wcns5Flux c c c c c = c := by
  rw [wcns5Flux_apply]; module

/-- Constant grid midpoint flux preservation for `wcns5GridFlux`. -/
@[simp] theorem wcns5GridFlux_const (c : E) (i : ℤ) : wcns5GridFlux (fun _ ↦ c) i = c := by
  rw [wcns5GridFlux_apply, wcns5Flux_const]

/-- Reflection symmetry of `wcns5Flux` under reversing its five stencil inputs. -/
theorem wcns5Flux_symm (fM2 fM1 f0 fP1 fP2 : E) :
    wcns5Flux fP2 fP1 f0 fM1 fM2 = wcns5Flux fM2 fM1 f0 fP1 fP2 := by
  rw [wcns5Flux_apply, wcns5Flux_apply]; abel

/-- Additivity of `wcns5Flux`. -/
theorem wcns5Flux_add (fM2 fM1 f0 fP1 fP2 gM2 gM1 g0 gP1 gP2 : E) :
    wcns5Flux (fM2 + gM2) (fM1 + gM1) (f0 + g0) (fP1 + gP1) (fP2 + gP2) =
      wcns5Flux fM2 fM1 f0 fP1 fP2 + wcns5Flux gM2 gM1 g0 gP1 gP2 := by
  rw [wcns5Flux_apply, wcns5Flux_apply, wcns5Flux_apply]; module

/-- Subtraction linearity of `wcns5Flux`. -/
theorem wcns5Flux_sub (fM2 fM1 f0 fP1 fP2 gM2 gM1 g0 gP1 gP2 : E) :
    wcns5Flux (fM2 - gM2) (fM1 - gM1) (f0 - g0) (fP1 - gP1) (fP2 - gP2) =
      wcns5Flux fM2 fM1 f0 fP1 fP2 - wcns5Flux gM2 gM1 g0 gP1 gP2 := by
  rw [wcns5Flux_apply, wcns5Flux_apply, wcns5Flux_apply]; module

/-- Real scalar homogeneity of `wcns5Flux`. -/
theorem wcns5Flux_smul (c : ℝ) (fM2 fM1 f0 fP1 fP2 : E) :
    wcns5Flux (c • fM2) (c • fM1) (c • f0) (c • fP1) (c • fP2) =
      c • wcns5Flux fM2 fM1 f0 fP1 fP2 := by
  rw [wcns5Flux_apply, wcns5Flux_apply]; module

/-- Commutation of `wcns5Flux` with any `ℝ`-linear map `L : E →ₗ[ℝ] F`. -/
theorem wcns5Flux_map_linear {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (fM2 fM1 f0 fP1 fP2 : E) :
    L (wcns5Flux fM2 fM1 f0 fP1 fP2) = wcns5Flux (L fM2) (L fM1) (L f0) (L fP1) (L fP2) := by
  simp only [wcns5Flux_apply, map_add, map_sub, map_smul]
end WCNS5Algebra

section WCNS5Stability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Weighted norm bound for `wcns5Flux` via the triangle inequality. -/
theorem norm_wcns5Flux_le_weighted (fM2 fM1 f0 fP1 fP2 : E) :
    ‖wcns5Flux fM2 fM1 f0 fP1 fP2‖ ≤
      (3 / 640 : ℝ) * ‖fM2‖ + (29 / 480 : ℝ) * ‖fM1‖ + (1067 / 960 : ℝ) * ‖f0‖ +
        (29 / 480 : ℝ) * ‖fP1‖ + (3 / 640 : ℝ) * ‖fP2‖ := by
  rw [wcns5Flux_apply]
  have h1 := norm_add_le ((3 / 640 : ℝ) • fM2 - (29 / 480 : ℝ) • fM1 +
    (1067 / 960 : ℝ) • f0 - (29 / 480 : ℝ) • fP1) ((3 / 640 : ℝ) • fP2)
  have h2 := norm_sub_le ((3 / 640 : ℝ) • fM2 - (29 / 480 : ℝ) • fM1 +
    (1067 / 960 : ℝ) • f0) ((29 / 480 : ℝ) • fP1)
  have h3 := norm_add_le ((3 / 640 : ℝ) • fM2 - (29 / 480 : ℝ) • fM1) ((1067 / 960 : ℝ) • f0)
  have h4 := norm_sub_le ((3 / 640 : ℝ) • fM2) ((29 / 480 : ℝ) • fM1)
  simp only [norm_smul, Real.norm_eq_abs] at h1 h2 h3 h4; norm_num at h1 h2 h3 h4; linarith

/-- Sharp uniform norm stability bound for `wcns5Flux` with constant `149 / 120`. -/
theorem norm_wcns5Flux_le_sharp {fM2 fM1 f0 fP1 fP2 : E} {M : ℝ}
    (hM2 : ‖fM2‖ ≤ M) (hM1 : ‖fM1‖ ≤ M) (h0 : ‖f0‖ ≤ M) (hP1 : ‖fP1‖ ≤ M) (hP2 : ‖fP2‖ ≤ M) :
    ‖wcns5Flux fM2 fM1 f0 fP1 fP2‖ ≤ (149 / 120 : ℝ) * M := by
  have h := norm_wcns5Flux_le_weighted fM2 fM1 f0 fP1 fP2; linarith

/-- Uniform norm stability bound for `wcns5Flux` with constant `301 / 240`. -/
theorem norm_wcns5Flux_le {fM2 fM1 f0 fP1 fP2 : E} {M : ℝ}
    (hM2 : ‖fM2‖ ≤ M) (hM1 : ‖fM1‖ ≤ M) (h0 : ‖f0‖ ≤ M) (hP1 : ‖fP1‖ ≤ M) (hP2 : ‖fP2‖ ≤ M) :
    ‖wcns5Flux fM2 fM1 f0 fP1 fP2‖ ≤ (301 / 240 : ℝ) * M :=
  (norm_wcns5Flux_le_sharp hM2 hM1 h0 hP1 hP2).trans (by nlinarith [(norm_nonneg f0).trans h0])

/-- Difference stability bound for `wcns5Flux` with constant `301 / 240`. -/
theorem norm_wcns5Flux_sub_le {fM2 fM1 f0 fP1 fP2 gM2 gM1 g0 gP1 gP2 : E} {M : ℝ}
    (hM2 : ‖fM2 - gM2‖ ≤ M) (hM1 : ‖fM1 - gM1‖ ≤ M) (h0 : ‖f0 - g0‖ ≤ M)
    (hP1 : ‖fP1 - gP1‖ ≤ M) (hP2 : ‖fP2 - gP2‖ ≤ M) :
    ‖wcns5Flux fM2 fM1 f0 fP1 fP2 - wcns5Flux gM2 gM1 g0 gP1 gP2‖ ≤ (301 / 240 : ℝ) * M := by
  rw [← wcns5Flux_sub]; exact norm_wcns5Flux_le hM2 hM1 h0 hP1 hP2
end WCNS5Stability

section WCNS5ExactnessAndError
private noncomputable def momShift (m : ℝ) (n : ℕ) : ℝ :=
  ((m + 1 / 2 : ℝ) ^ (n + 1) - (m - 1 / 2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1)

private lemma slidingCellAvg_sub_pow {h : ℝ} (hh : h ≠ 0) (xHalf m : ℝ) (n : ℕ) :
    slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf + m * h) = momShift m n * h ^ n := by
  rw [slidingCellAvg_comp_add_mul hh (fun ξ ↦ (ξ - xHalf) ^ n) xHalf m,
    show (fun u : ℝ ↦ (xHalf + h * u - xHalf) ^ n) = fun u : ℝ ↦ h ^ n * u ^ n from
      funext fun u ↦ by rw [add_sub_cancel_left, mul_pow],
    intervalIntegral.integral_const_mul, integral_pow]
  dsimp only [momShift]; ring

private lemma wcns5Flux_slidingCellAvg_sub_pow_eq {h : ℝ} (hh : h ≠ 0) (xHalf : ℝ) (n : ℕ) :
    wcns5Flux (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf - 2 * h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf - h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) xHalf)
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf + h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf + 2 * h)) =
      wcns5Flux (momShift (-2) n * h ^ n) (momShift (-1) n * h ^ n) (momShift 0 n * h ^ n)
        (momShift 1 n * h ^ n) (momShift 2 n * h ^ n) := by
  have hpt : ∀ m : ℝ, slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf + m * h) =
      momShift m n * h ^ n := fun m ↦ slidingCellAvg_sub_pow hh xHalf m n
  have hm2 := hpt (-2); rw [show xHalf + (-2 : ℝ) * h = xHalf - 2 * h by ring] at hm2
  have hm1 := hpt (-1); rw [show xHalf + (-1 : ℝ) * h = xHalf - h by ring] at hm1
  have h0 := hpt 0; rw [show xHalf + (0 : ℝ) * h = xHalf by ring] at h0
  have hp1 := hpt 1; rw [show xHalf + (1 : ℝ) * h = xHalf + h by ring] at hp1
  have hp2 := hpt 2; rw [show xHalf + (2 : ℝ) * h = xHalf + 2 * h by ring] at hp2
  rw [hm2, hm1, h0, hp1, hp2]

private lemma wcns5Flux_slidingCellAvg_sub_pow_odd {h : ℝ} (hh : h ≠ 0) (xHalf : ℝ) (k : ℕ) :
    wcns5Flux (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ (2 * k + 1)) (xHalf - 2 * h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ (2 * k + 1)) (xHalf - h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ (2 * k + 1)) xHalf)
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ (2 * k + 1)) (xHalf + h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ (2 * k + 1)) (xHalf + 2 * h)) = 0 := by
  rw [wcns5Flux_slidingCellAvg_sub_pow_eq hh]
  have hev : ∀ a : ℝ, (-a) ^ (2 * k + 2) = a ^ (2 * k + 2) := fun a ↦ by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, pow_mul, neg_sq]
  have hneg : ∀ m : ℝ, momShift (-m) (2 * k + 1) = -momShift m (2 * k + 1) := fun m ↦ by
    dsimp only [momShift]
    rw [show -m + 1 / 2 = -(m - 1 / 2) by ring, show -m - 1 / 2 = -(m + 1 / 2) by ring,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega, hev, hev]; ring
  have hz : momShift 0 (2 * k + 1) = 0 := by
    dsimp only [momShift]
    rw [zero_add, zero_sub, show 2 * k + 1 + 1 = 2 * k + 2 by omega, hev, sub_self, zero_div]
  rw [hneg 2, hneg 1, hz, zero_mul, wcns5Flux_apply]; simp only [smul_eq_mul]; ring

private lemma wcns5Flux_slidingCellAvg_sub_pow_le_five {h : ℝ} (hh : h ≠ 0) (xHalf : ℝ)
    {n : ℕ} (hn : n ≤ 5) :
    wcns5Flux (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf - 2 * h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf - h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) xHalf)
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf + h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ n) (xHalf + 2 * h)) = if n = 0 then 1 else 0 := by
  interval_cases n
  · simp only [pow_zero, slidingCellAvg_const hh, wcns5Flux_const, ↓reduceIte]
  · simpa using wcns5Flux_slidingCellAvg_sub_pow_odd hh xHalf 0
  · rw [wcns5Flux_slidingCellAvg_sub_pow_eq hh, wcns5Flux_apply]
    simp only [momShift, smul_eq_mul]; norm_num; ring
  · simpa using wcns5Flux_slidingCellAvg_sub_pow_odd hh xHalf 1
  · rw [wcns5Flux_slidingCellAvg_sub_pow_eq hh, wcns5Flux_apply]
    simp only [momShift, smul_eq_mul]; norm_num; ring
  · simpa using wcns5Flux_slidingCellAvg_sub_pow_odd hh xHalf 2

private lemma slidingCellAvg_finset_sum (h : ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (x : ℝ) :
    slidingCellAvg h (fun ξ ↦ ∑ i ∈ s, f i ξ) x = ∑ i ∈ s, slidingCellAvg h (f i) x := by
  rw [slidingCellAvg_apply,
    intervalIntegral.integral_finsetSum (fun i hi ↦ (hf i hi).intervalIntegrable _ _),
    Finset.smul_sum]; rfl

private lemma wcns5Flux_finset_sum {ι : Type*} (s : Finset ι) (a b c d e : ι → ℝ) :
    wcns5Flux (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, d i) (∑ i ∈ s, e i) =
      ∑ i ∈ s, wcns5Flux (a i) (b i) (c i) (d i) (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wcns5Flux_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      Finset.sum_insert hi, wcns5Flux_add, ih, Finset.sum_insert hi]

/-- Polynomial exactness of five-point WCNS deconvolution: for `H : ℝ[X]` of degree `≤ 5` and
`h ≠ 0`, `wcns5Flux` on the five sliding cell averages around `xHalf` equals `H.eval xHalf`. -/
theorem wcns5Flux_slidingCellAvg_poly_eq {H : Polynomial ℝ} (hdeg : H.natDegree ≤ 5) {h : ℝ}
    (hh : h ≠ 0) (xHalf : ℝ) :
    wcns5Flux (slidingCellAvg h (fun ξ ↦ H.eval ξ) (xHalf - 2 * h))
      (slidingCellAvg h (fun ξ ↦ H.eval ξ) (xHalf - h))
      (slidingCellAvg h (fun ξ ↦ H.eval ξ) xHalf)
      (slidingCellAvg h (fun ξ ↦ H.eval ξ) (xHalf + h))
      (slidingCellAvg h (fun ξ ↦ H.eval ξ) (xHalf + 2 * h)) = H.eval xHalf := by
  let Q : Polynomial ℝ := H.comp (Polynomial.X + Polynomial.C xHalf)
  have h1 : (Polynomial.X + Polynomial.C xHalf : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hQ_deg : Q.natDegree < 6 :=
    lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left H.natDegree h1))
      (by omega)
  have hQ_eq : ∀ ξ : ℝ, H.eval ξ = ∑ k ∈ Finset.range 6, Q.coeff k * (ξ - xHalf) ^ k := fun ξ ↦ by
    have hcomp : Q.eval (ξ - xHalf) = H.eval ξ := by
      dsimp only [Q]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        sub_add_cancel]
    rw [← hcomp, Polynomial.eval_eq_sum_range' hQ_deg]
  have hcont : ∀ k ∈ Finset.range 6, Continuous (fun ξ : ℝ ↦ Q.coeff k * (ξ - xHalf) ^ k) :=
    fun _ _ ↦ by fun_prop
  simp_rw [hQ_eq]
  rw [slidingCellAvg_finset_sum h (Finset.range 6) _ hcont,
    slidingCellAvg_finset_sum h (Finset.range 6) _ hcont,
    slidingCellAvg_finset_sum h (Finset.range 6) _ hcont,
    slidingCellAvg_finset_sum h (Finset.range 6) _ hcont,
    slidingCellAvg_finset_sum h (Finset.range 6) _ hcont]
  simp_rw [← smul_eq_mul, slidingCellAvg_smul, smul_eq_mul]
  rw [wcns5Flux_finset_sum]
  have hterm : ∀ k ∈ Finset.range 6, wcns5Flux
      (Q.coeff k * slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) (xHalf - 2 * h))
      (Q.coeff k * slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) (xHalf - h))
      (Q.coeff k * slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) xHalf)
      (Q.coeff k * slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) (xHalf + h))
      (Q.coeff k * slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) (xHalf + 2 * h)) =
      if k = 0 then Q.coeff 0 else 0 := fun k hk ↦ by
    have hsm := wcns5Flux_smul (Q.coeff k)
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) (xHalf - 2 * h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) (xHalf - h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) xHalf)
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) (xHalf + h))
      (slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ k) (xHalf + 2 * h))
    simp only [smul_eq_mul] at hsm
    rw [hsm, wcns5Flux_slidingCellAvg_sub_pow_le_five hh xHalf
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    split_ifs with hk0
    · subst hk0; ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
  rw [Finset.sum_range_succ']; simp

/-- Exact sixth-degree residual for `wcns5Flux` on `(X - C xHalf) ^ 6`: `(225 / 448) * h ^ 6`. -/
theorem wcns5Flux_slidingCellAvg_sub_X_pow_six {h : ℝ} (hh : h ≠ 0) (xHalf : ℝ) :
    let P : Polynomial ℝ := (Polynomial.X - Polynomial.C xHalf) ^ 6
    wcns5Flux (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf - 2 * h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf - h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) xHalf)
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf + h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf + 2 * h)) - P.eval xHalf =
      (225 / 448 : ℝ) * h ^ 6 := by
  dsimp only
  simp_rw [show ∀ ξ : ℝ, ((Polynomial.X - Polynomial.C xHalf) ^ 6).eval ξ = (ξ - xHalf) ^ 6 by
    intro ξ; simp]
  rw [sub_self, zero_pow (by decide : 6 ≠ 0), sub_zero,
    wcns5Flux_slidingCellAvg_sub_pow_eq hh, wcns5Flux_apply]
  simp only [momShift, smul_eq_mul]; norm_num; ring

/-- Non-degeneracy witness: the sixth-degree WCNS residual does not vanish for `h ≠ 0`. -/
theorem wcns5Flux_slidingCellAvg_sub_X_pow_six_ne_zero {h : ℝ} (hh : h ≠ 0) (xHalf : ℝ) :
    let P : Polynomial ℝ := (Polynomial.X - Polynomial.C xHalf) ^ 6
    wcns5Flux (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf - 2 * h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf - h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) xHalf)
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf + h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf + 2 * h)) - P.eval xHalf ≠ 0 := by
  dsimp only; rw [wcns5Flux_slidingCellAvg_sub_X_pow_six hh xHalf]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hh)

/-- Exact vanishing of the seventh-degree WCNS residual on `(X - C xHalf) ^ 7`. -/
theorem wcns5Flux_slidingCellAvg_sub_X_pow_seven {h : ℝ} (hh : h ≠ 0) (xHalf : ℝ) :
    let P : Polynomial ℝ := (Polynomial.X - Polynomial.C xHalf) ^ 7
    wcns5Flux (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf - 2 * h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf - h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) xHalf)
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf + h))
      (slidingCellAvg h (fun ξ ↦ P.eval ξ) (xHalf + 2 * h)) - P.eval xHalf = 0 := by
  dsimp only
  simp_rw [show ∀ ξ : ℝ, ((Polynomial.X - Polynomial.C xHalf) ^ 7).eval ξ = (ξ - xHalf) ^ 7 by
    intro ξ; simp]
  rw [sub_self, zero_pow (by decide : 7 ≠ 0), sub_zero]
  simpa using wcns5Flux_slidingCellAvg_sub_pow_odd hh xHalf 3

private lemma abs_sub_taylor_poly5_le {H : ℝ → ℝ} {xHalf a b M₆ : ℝ}
    (hH : ContDiff ℝ 6 H) (ha : xHalf ∈ Set.Icc a b)
    (hM₆ : ∀ ξ ∈ Set.Icc a b, |iteratedDeriv 6 H ξ| ≤ M₆) {ξ : ℝ} (hξ : ξ ∈ Set.Icc a b) :
    |H ξ - ∑ k ∈ Finset.range 6, (iteratedDeriv k H xHalf / (Nat.factorial k : ℝ)) *
        (ξ - xHalf) ^ k| ≤ (M₆ / 720 : ℝ) * (ξ - xHalf) ^ 6 := by
  rcases eq_or_ne xHalf ξ with rfl | hne
  · simp [Finset.sum_range_succ]
  · obtain ⟨η, hη, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hne
      (hH.contDiffOn (s := Set.uIcc xHalf ξ))
    have hη_mem : η ∈ Set.Icc a b := Set.uIcc_subset_Icc ha hξ (Set.Ioo_subset_Icc_self hη)
    have hpoly : taylorWithinEval H 5 (Set.uIcc xHalf ξ) xHalf ξ =
        ∑ k ∈ Finset.range 6,
          (iteratedDeriv k H xHalf / (Nat.factorial k : ℝ)) * (ξ - xHalf) ^ k := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        ((hH.contDiffAt).of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)) left_mem_uIcc,
        smul_eq_mul]; ring
    rw [show (5 + 1 : ℕ) = 6 by rfl] at hlag
    have hexp : |ξ - xHalf| ^ 6 = (ξ - xHalf) ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← hpoly, hlag, abs_div, abs_mul, abs_pow,
      show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial],
      abs_of_pos (by norm_num : (0 : ℝ) < 720), hexp]
    have hη_bd := hM₆ η hη_mem; have hpow_nn : 0 ≤ (ξ - xHalf) ^ 6 := by positivity
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη_bd hpow_nn)
      (by norm_num)).trans_eq (by ring)

private lemma abs_slidingCellAvg_sub_le_pow6 {R : ℝ → ℝ} {xHalf h M₆ : ℝ}
    (hh : 0 < h) (hR_cont : Continuous R)
    (hR_bd : ∀ ξ ∈ Set.Icc (xHalf - (5 / 2 : ℝ) * h) (xHalf + (5 / 2 : ℝ) * h),
      |R ξ| ≤ (M₆ / 720 : ℝ) * (ξ - xHalf) ^ 6)
    {m : ℝ} (hm : |m| ≤ 2) :
    |slidingCellAvg h R (xHalf + m * h)| ≤ (M₆ / 720 : ℝ) * (momShift m 6 * h ^ 6) := by
  have hm_bd := abs_le.mp hm
  have hlo : xHalf - (5 / 2 : ℝ) * h ≤ (xHalf + m * h) - h / 2 := by nlinarith
  have hhi : (xHalf + m * h) + h / 2 ≤ xHalf + (5 / 2 : ℝ) * h := by nlinarith
  have huv : (xHalf + m * h) - h / 2 ≤ (xHalf + m * h) + h / 2 := by linarith
  have hpow_int : IntervalIntegrable (fun ξ : ℝ ↦ (M₆ / 720 : ℝ) * (ξ - xHalf) ^ 6) volume
      ((xHalf + m * h) - h / 2) ((xHalf + m * h) + h / 2) :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ (M₆ / 720 : ℝ) * (ξ - xHalf) ^ 6).intervalIntegrable _ _
  rw [slidingCellAvg_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hh]
  calc h⁻¹ * |∫ ξ in ((xHalf + m * h) - h / 2)..((xHalf + m * h) + h / 2), R ξ|
      ≤ h⁻¹ * ∫ ξ in ((xHalf + m * h) - h / 2)..((xHalf + m * h) + h / 2), |R ξ| := by
        gcongr; exact intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ h⁻¹ * ∫ ξ in ((xHalf + m * h) - h / 2)..((xHalf + m * h) + h / 2),
          (M₆ / 720 : ℝ) * (ξ - xHalf) ^ 6 := by
        gcongr; exact intervalIntegral.integral_mono_on huv
          (hR_cont.intervalIntegrable _ _).abs hpow_int fun ξ hξ ↦
          hR_bd ξ ⟨hlo.trans hξ.1, hξ.2.trans hhi⟩
    _ = (M₆ / 720 : ℝ) * slidingCellAvg h (fun ξ ↦ (ξ - xHalf) ^ 6) (xHalf + m * h) := by
        rw [intervalIntegral.integral_const_mul, slidingCellAvg_apply, smul_eq_mul]; ring
    _ = (M₆ / 720 : ℝ) * (momShift m 6 * h ^ 6) := by rw [slidingCellAvg_sub_pow hh.ne' xHalf m 6]

/-- Genuine `C^6` Taylor truncation error bound for five-point WCNS deconvolution: for `0 < h`,
`ContDiff ℝ 6 H`, and `|iteratedDeriv 6 H ξ| ≤ M₆` on `[xHalf - (5 / 2) * h, xHalf + (5 / 2) * h]`,
the deconvolution error is at most `(58697 / 38707200) * M₆ * h ^ 6`. -/
theorem abs_wcns5Flux_slidingCellAvg_sub_le {H : ℝ → ℝ} {xHalf h M₆ : ℝ} (hh : 0 < h)
    (hH : ContDiff ℝ 6 H)
    (hM₆ : ∀ ξ ∈ Set.Icc (xHalf - (5 / 2 : ℝ) * h) (xHalf + (5 / 2 : ℝ) * h),
      |iteratedDeriv 6 H ξ| ≤ M₆) :
    |wcns5Flux (slidingCellAvg h H (xHalf - 2 * h)) (slidingCellAvg h H (xHalf - h))
      (slidingCellAvg h H xHalf) (slidingCellAvg h H (xHalf + h))
      (slidingCellAvg h H (xHalf + 2 * h)) - H xHalf| ≤
      (58697 / 38707200 : ℝ) * M₆ * h ^ 6 := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range 6,
    Polynomial.C (iteratedDeriv k H xHalf / (Nat.factorial k : ℝ)) *
      (Polynomial.X - Polynomial.C xHalf) ^ k
  have hP_deg : P.natDegree ≤ 5 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le.trans (by simp)).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hP_eval : ∀ ξ : ℝ, P.eval ξ = ∑ k ∈ Finset.range 6,
      (iteratedDeriv k H xHalf / (Nat.factorial k : ℝ)) * (ξ - xHalf) ^ k := fun ξ ↦ by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
  have hP_exact := (show P.eval xHalf = H xHalf by rw [hP_eval, Finset.sum_range_succ']; simp) ▸
    wcns5Flux_slidingCellAvg_poly_eq hP_deg hh.ne' xHalf
  let R : ℝ → ℝ := fun ξ ↦ H ξ - P.eval ξ
  have hP_cont : Continuous (fun ξ ↦ P.eval ξ) := by
    have heq : (fun ξ ↦ P.eval ξ) = fun ξ ↦ ∑ k ∈ Finset.range 6,
        (iteratedDeriv k H xHalf / (Nat.factorial k : ℝ)) * (ξ - xHalf) ^ k := funext hP_eval
    rw [heq]; fun_prop
  have hR_cont : Continuous R := hH.continuous.sub hP_cont
  have hR_bd : ∀ ξ ∈ Set.Icc (xHalf - (5 / 2 : ℝ) * h) (xHalf + (5 / 2 : ℝ) * h),
      |R ξ| ≤ (M₆ / 720 : ℝ) * (ξ - xHalf) ^ 6 := fun ξ hξ ↦ by
    dsimp only [R]; rw [hP_eval]; exact abs_sub_taylor_poly5_le hH ⟨by linarith, by linarith⟩ hM₆ hξ
  have hsub : ∀ x : ℝ, slidingCellAvg h R x = slidingCellAvg h H x - slidingCellAvg h P.eval x :=
    fun x ↦ slidingCellAvg_sub (hH.continuous.intervalIntegrable _ _)
      (hP_cont.intervalIntegrable _ _)
  have herr : wcns5Flux (slidingCellAvg h H (xHalf - 2 * h)) (slidingCellAvg h H (xHalf - h))
      (slidingCellAvg h H xHalf) (slidingCellAvg h H (xHalf + h))
      (slidingCellAvg h H (xHalf + 2 * h)) - H xHalf =
      wcns5Flux (slidingCellAvg h R (xHalf - 2 * h)) (slidingCellAvg h R (xHalf - h))
        (slidingCellAvg h R xHalf) (slidingCellAvg h R (xHalf + h))
        (slidingCellAvg h R (xHalf + 2 * h)) := by
    simp_rw [hsub]; rw [wcns5Flux_sub, hP_exact]
  rw [herr]
  have hpt : ∀ m : ℝ, |m| ≤ 2 →
      |slidingCellAvg h R (xHalf + m * h)| ≤ (M₆ / 720 : ℝ) * (momShift m 6 * h ^ 6) :=
    fun _ hm ↦ abs_slidingCellAvg_sub_le_pow6 hh hR_cont hR_bd hm
  have hm2 := hpt (-2) (by norm_num); rw [show xHalf + (-2 : ℝ) * h = xHalf - 2 * h by ring] at hm2
  have hm1 := hpt (-1) (by norm_num); rw [show xHalf + (-1 : ℝ) * h = xHalf - h by ring] at hm1
  have h0 := hpt 0 (by norm_num); rw [show xHalf + (0 : ℝ) * h = xHalf by ring] at h0
  have hp1 := hpt 1 (by norm_num); rw [show xHalf + (1 : ℝ) * h = xHalf + h by ring] at hp1
  have hp2 := hpt 2 (by norm_num); rw [show xHalf + (2 : ℝ) * h = xHalf + 2 * h by ring] at hp2
  have hwt := norm_wcns5Flux_le_weighted
    (slidingCellAvg h R (xHalf - 2 * h)) (slidingCellAvg h R (xHalf - h))
    (slidingCellAvg h R xHalf) (slidingCellAvg h R (xHalf + h))
    (slidingCellAvg h R (xHalf + 2 * h))
  simp only [Real.norm_eq_abs] at hwt
  have hcomb : (3 / 640 : ℝ) * ((M₆ / 720 : ℝ) * (momShift (-2) 6 * h ^ 6)) +
      (29 / 480 : ℝ) * ((M₆ / 720 : ℝ) * (momShift (-1) 6 * h ^ 6)) +
      (1067 / 960 : ℝ) * ((M₆ / 720 : ℝ) * (momShift 0 6 * h ^ 6)) +
      (29 / 480 : ℝ) * ((M₆ / 720 : ℝ) * (momShift 1 6 * h ^ 6)) +
      (3 / 640 : ℝ) * ((M₆ / 720 : ℝ) * (momShift 2 6 * h ^ 6)) =
      (58697 / 38707200 : ℝ) * M₆ * h ^ 6 := by simp only [momShift]; norm_num; ring
  linarith

/-- Perturbed fifth-order WCNS interface flux bound: if numerical midpoint fluxes `fHat` match
sliding cell averages within `C_f * h ^ 5` and exact deconvolution has error at most `C_H * h ^ 6`,
then `‖wcns5Flux fHatM2 fHatM1 fHat0 fHatP1 fHatP2 - H xHalf‖ ≤ (301/240)*C_f*h^5 + C_H*h^6`.
-/
theorem norm_wcns5Flux_perturbed_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → E) (xHalf h C_f C_H : ℝ) (fHatM2 fHatM1 fHat0 fHatP1 fHatP2 : E)
    (hm2 : ‖fHatM2 - slidingCellAvg h H (xHalf - 2 * h)‖ ≤ C_f * h ^ 5)
    (hm1 : ‖fHatM1 - slidingCellAvg h H (xHalf - h)‖ ≤ C_f * h ^ 5)
    (h0 : ‖fHat0 - slidingCellAvg h H xHalf‖ ≤ C_f * h ^ 5)
    (hp1 : ‖fHatP1 - slidingCellAvg h H (xHalf + h)‖ ≤ C_f * h ^ 5)
    (hp2 : ‖fHatP2 - slidingCellAvg h H (xHalf + 2 * h)‖ ≤ C_f * h ^ 5)
    (hH : ‖wcns5Flux (slidingCellAvg h H (xHalf - 2 * h)) (slidingCellAvg h H (xHalf - h))
        (slidingCellAvg h H xHalf) (slidingCellAvg h H (xHalf + h))
        (slidingCellAvg h H (xHalf + 2 * h)) - H xHalf‖ ≤ C_H * h ^ 6) :
    ‖wcns5Flux fHatM2 fHatM1 fHat0 fHatP1 fHatP2 - H xHalf‖ ≤
      (301 / 240 : ℝ) * C_f * h ^ 5 + C_H * h ^ 6 := by
  have hsplit : wcns5Flux fHatM2 fHatM1 fHat0 fHatP1 fHatP2 - H xHalf =
      (wcns5Flux fHatM2 fHatM1 fHat0 fHatP1 fHatP2 - wcns5Flux
        (slidingCellAvg h H (xHalf - 2 * h)) (slidingCellAvg h H (xHalf - h))
        (slidingCellAvg h H xHalf) (slidingCellAvg h H (xHalf + h))
        (slidingCellAvg h H (xHalf + 2 * h))) +
      (wcns5Flux (slidingCellAvg h H (xHalf - 2 * h)) (slidingCellAvg h H (xHalf - h))
        (slidingCellAvg h H xHalf) (slidingCellAvg h H (xHalf + h))
        (slidingCellAvg h H (xHalf + 2 * h)) - H xHalf) := by abel
  have hdiff := norm_wcns5Flux_sub_le hm2 hm1 h0 hp1 hp2
  have htri := hsplit ▸ norm_add_le _ _; linarith

/-- Scalar `C^6` specialization of `norm_wcns5Flux_perturbed_sub_le`. -/
theorem abs_wcns5Flux_perturbed_sub_le_of_contDiff {H : ℝ → ℝ} {xHalf h M₆ C_f : ℝ}
    (hh : 0 < h) (hH : ContDiff ℝ 6 H)
    (hM₆ : ∀ ξ ∈ Set.Icc (xHalf - (5 / 2 : ℝ) * h) (xHalf + (5 / 2 : ℝ) * h),
      |iteratedDeriv 6 H ξ| ≤ M₆)
    {fHatM2 fHatM1 fHat0 fHatP1 fHatP2 : ℝ}
    (hm2 : |fHatM2 - slidingCellAvg h H (xHalf - 2 * h)| ≤ C_f * h ^ 5)
    (hm1 : |fHatM1 - slidingCellAvg h H (xHalf - h)| ≤ C_f * h ^ 5)
    (h0 : |fHat0 - slidingCellAvg h H xHalf| ≤ C_f * h ^ 5)
    (hp1 : |fHatP1 - slidingCellAvg h H (xHalf + h)| ≤ C_f * h ^ 5)
    (hp2 : |fHatP2 - slidingCellAvg h H (xHalf + 2 * h)| ≤ C_f * h ^ 5) :
    |wcns5Flux fHatM2 fHatM1 fHat0 fHatP1 fHatP2 - H xHalf| ≤
      (301 / 240 : ℝ) * C_f * h ^ 5 + (58697 / 38707200 : ℝ) * M₆ * h ^ 6 := by
  simpa only [Real.norm_eq_abs] using
    norm_wcns5Flux_perturbed_sub_le H xHalf h C_f ((58697 / 38707200 : ℝ) * M₆)
      fHatM2 fHatM1 fHat0 fHatP1 fHatP2 hm2 hm1 h0 hp1 hp2
      (by simpa [mul_assoc] using abs_wcns5Flux_slidingCellAvg_sub_le hh hH hM₆)
end WCNS5ExactnessAndError

section WCNSDivergence

private lemma sum_Icc_sub_pred {E : Type*} [AddCommGroup E] {F : ℤ → E} {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, (F i - F (i - 1)) = F b - F (a - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc a (a + (n + 1 : ℕ)) =
        insert (a + (n + 1 : ℕ)) (Finset.Icc a (a + n)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + (n + 1 : ℕ) ∉ Finset.Icc a (a + n) := by
      simp only [Finset.mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnot, ih, show a + (n + 1 : ℕ) - 1 = a + n by omega]; abel

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Conservative 1D semi-discrete flux-difference operator `-(h⁻¹ • (hHat i - hHat (i - 1)))`. -/
noncomputable def wcns1DDivOp (h : ℝ) (hHat : ℤ → E) (i : ℤ) : E :=
  -(h⁻¹ • (hHat i - hHat (i - 1)))

lemma wcns1DDivOp_def (h : ℝ) (hHat : ℤ → E) :
    wcns1DDivOp h hHat = fun i ↦ -(h⁻¹ • (hHat i - hHat (i - 1))) := by rfl

lemma wcns1DDivOp_apply (h : ℝ) (hHat : ℤ → E) (i : ℤ) :
    wcns1DDivOp h hHat i = -(h⁻¹ • (hHat i - hHat (i - 1))) := by rfl

/-- A spatially constant numerical flux yields zero 1D semi-discrete divergence. -/
@[simp] theorem wcns1DDivOp_const (h : ℝ) (c : E) (i : ℤ) :
    wcns1DDivOp h (fun _ ↦ c) i = 0 := by simp [wcns1DDivOp_apply]

/-- Exact 1D conservative telescoping sum of `wcns1DDivOp` over `Finset.Icc a b` (`a ≤ b`). -/
theorem sum_Icc_wcns1DDivOp (h : ℝ) (hHat : ℤ → E) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, wcns1DDivOp h hHat i = -(h⁻¹ • (hHat b - hHat (a - 1))) := by
  simp_rw [wcns1DDivOp_apply, Finset.sum_neg_distrib, ← Finset.smul_sum, sum_Icc_sub_pred hab]

/-- Periodic 1D zero-sum conservation corollary for `wcns1DDivOp`. -/
theorem sum_Icc_wcns1DDivOp_eq_zero_of_periodic (h : ℝ) {hHat : ℤ → E} {N : ℤ} (hN : 1 ≤ N)
    (hper : ∀ i : ℤ, hHat (i + N) = hHat i) (a : ℤ) :
    ∑ i ∈ Finset.Icc a (a + N - 1), wcns1DDivOp h hHat i = 0 := by
  rw [sum_Icc_wcns1DDivOp h hHat (by omega), show a + N - 1 = (a - 1) + N by ring,
    hper (a - 1), sub_self, smul_zero, neg_zero]

/-- Conservative 2D semi-discrete flux-difference operator. -/
noncomputable def wcns2DDivOp (hx hy : ℝ) (hHatX hHatY : ℤ × ℤ → E) (ij : ℤ × ℤ) : E :=
  -(hx⁻¹ • (hHatX ij - hHatX (ij.1 - 1, ij.2))) - (hy⁻¹ • (hHatY ij - hHatY (ij.1, ij.2 - 1)))

lemma wcns2DDivOp_def (hx hy : ℝ) (hHatX hHatY : ℤ × ℤ → E) :
    wcns2DDivOp hx hy hHatX hHatY = fun ij ↦ -(hx⁻¹ • (hHatX ij - hHatX (ij.1 - 1, ij.2))) -
      (hy⁻¹ • (hHatY ij - hHatY (ij.1, ij.2 - 1))) := by rfl

lemma wcns2DDivOp_apply (hx hy : ℝ) (hHatX hHatY : ℤ × ℤ → E) (ij : ℤ × ℤ) :
    wcns2DDivOp hx hy hHatX hHatY ij = -(hx⁻¹ • (hHatX ij - hHatX (ij.1 - 1, ij.2))) -
      (hy⁻¹ • (hHatY ij - hHatY (ij.1, ij.2 - 1))) := by rfl

/-- Spatially constant numerical fluxes yield zero 2D semi-discrete divergence. -/
@[simp] theorem wcns2DDivOp_const (hx hy : ℝ) (cx cy : E) (ij : ℤ × ℤ) :
    wcns2DDivOp hx hy (fun _ ↦ cx) (fun _ ↦ cy) ij = 0 := by simp [wcns2DDivOp_apply]

/-- Exact 2D rectangular telescoping conservation law for `wcns2DDivOp`. -/
theorem sum_Icc_product_wcns2DDivOp (hx hy : ℝ) (hHatX hHatY : ℤ × ℤ → E) {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) :
    ∑ ij ∈ Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂, wcns2DDivOp hx hy hHatX hHatY ij =
      -(hx⁻¹ • ∑ j ∈ Finset.Icc a₂ b₂, (hHatX (b₁, j) - hHatX (a₁ - 1, j))) -
        (hy⁻¹ • ∑ i ∈ Finset.Icc a₁ b₁, (hHatY (i, b₂) - hHatY (i, a₂ - 1))) := by
  rw [Finset.sum_product]; simp_rw [wcns2DDivOp_apply]
  have hrow : ∀ i ∈ Finset.Icc a₁ b₁,
      ∑ j ∈ Finset.Icc a₂ b₂, (-(hx⁻¹ • (hHatX (i, j) - hHatX (i - 1, j))) -
        hy⁻¹ • (hHatY (i, j) - hHatY (i, j - 1))) =
      (∑ j ∈ Finset.Icc a₂ b₂, -(hx⁻¹ • (hHatX (i, j) - hHatX (i - 1, j)))) -
        ∑ j ∈ Finset.Icc a₂ b₂, hy⁻¹ • (hHatY (i, j) - hHatY (i, j - 1)) :=
    fun _ _ ↦ Finset.sum_sub_distrib _ _
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib]
  simp_rw [Finset.sum_neg_distrib, ← Finset.smul_sum]; congr 1
  · congr 1; rw [Finset.sum_comm]
    exact congrArg _
      (Finset.sum_congr rfl fun j _ ↦ sum_Icc_sub_pred (F := fun i ↦ hHatX (i, j)) ha₁)
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ sum_Icc_sub_pred (F := fun j ↦ hHatY (i, j)) ha₂

/-- Periodic 2D zero-sum conservation corollary for `wcns2DDivOp`. -/
theorem sum_Icc_product_wcns2DDivOp_eq_zero_of_periodic (hx hy : ℝ) {hHatX hHatY : ℤ × ℤ → E}
    {Nx Ny : ℤ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hperX : ∀ i j : ℤ, hHatX (i + Nx, j) = hHatX (i, j))
    (hperY : ∀ i j : ℤ, hHatY (i, j + Ny) = hHatY (i, j)) (a₁ a₂ : ℤ) :
    ∑ ij ∈ Finset.Icc a₁ (a₁ + Nx - 1) ×ˢ Finset.Icc a₂ (a₂ + Ny - 1),
      wcns2DDivOp hx hy hHatX hHatY ij = 0 := by
  rw [sum_Icc_product_wcns2DDivOp hx hy hHatX hHatY (by omega) (by omega),
    show a₁ + Nx - 1 = (a₁ - 1) + Nx by ring, show a₂ + Ny - 1 = (a₂ - 1) + Ny by ring]
  have hx0 : ∑ j ∈ Finset.Icc a₂ (a₂ - 1 + Ny), (hHatX (a₁ - 1 + Nx, j) - hHatX (a₁ - 1, j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hperX, sub_self]
  have hy0 : ∑ i ∈ Finset.Icc a₁ (a₁ - 1 + Nx), (hHatY (i, a₂ - 1 + Ny) - hHatY (i, a₂ - 1)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hperY, sub_self]
  rw [hx0, hy0, smul_zero, smul_zero, neg_zero, sub_zero]
end WCNSDivergence

end PaperLib.NumericalAnalysis
