module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Clamped
public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Three-Slope $C^2$ Cubic Splines and Clamped / Periodic Unisolvence

Global $C^2$ cubic spline theory on strictly increasing subdivisions $x_0 < x_1 < \dots < x_{N+1}$,
continuing `PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite`:

1. **Ahlberg–Nilson–Walsh three-slope parameters and $C^2$ gluing**:
   two-cell coupling weights `slopeAlpha`, `slopeBeta`, and divided-difference forcing `slopeGamma`
   (signs, exact $\ell^1$ weight sum `1 / 2`, scale covariance, constant vanishing), local two-cell
   $C^2$ gluing equivalence (`List.TFAE` and pairwise `↔`), global subdivision characterization
   (`ContDiff ℝ 2 ↔ ContDiffOn ℝ 2` and `↔` interior three-slope system), and periodic seam
   curvature matching.
2. **Clamped and periodic $C^2$ cubic spline unisolvence**:
   strict row diagonal dominance (margin `≥ 1 / 2`) and invertibility of `clampedSlopeMatrix`,
   `clampedInteriorMatrix`, and `periodicSlopeMatrix` (margin `3 / 2` for `N = 0` and `1 / 2` for
   `N ≥ 1`), existence and uniqueness of `clampedSlopes` / `clampedCubicSpline` and
   `periodicSlopes` / `periodicCubicSpline`, uniqueness among `ContDiffOn ℝ 2` cellwise-cubic
   functions on `[x 0, x (Fin.last (N + 1))]`, cubic polynomial reproduction (`natDegree ≤ 3`), and
   periodic constant reproduction.

## Main declarations

* Three-slope & $C^2$ gluing: `PaperLib.CubicSpline.slopeAlpha`,
  `PaperLib.CubicSpline.slopeBeta`, `PaperLib.CubicSpline.slopeGamma`,
  `PaperLib.CubicSpline.abs_slopeAlpha_add_abs_slopeBeta`,
  `PaperLib.CubicSpline.interiorAlpha`, `PaperLib.CubicSpline.interiorBeta`,
  `PaperLib.CubicSpline.interiorGamma`, `PaperLib.CubicSpline.periodicAlpha`,
  `PaperLib.CubicSpline.periodicBeta`, `PaperLib.CubicSpline.periodicGamma`,
  `PaperLib.CubicSpline.twoCell_contDiff_two_tfae`,
  `PaperLib.CubicSpline.contDiff_two_piecewiseHermite_twoCell_iff`,
  `PaperLib.CubicSpline.contDiff_two_piecewiseHermite_iff`,
  `PaperLib.CubicSpline.contDiffOn_two_piecewiseHermite_iff`,
  `PaperLib.CubicSpline.periodic_contDiffOn_two_and_seam_deriv2_iff`.
* Clamped & periodic unisolvence: `PaperLib.CubicSpline.clampedSlopeMatrix`,
  `PaperLib.CubicSpline.clampedInteriorMatrix`,
  `PaperLib.CubicSpline.half_le_rowDomMargin_clampedSlopeMatrix`,
  `PaperLib.CubicSpline.isStrictlyRowDiagDominant_clampedSlopeMatrix`,
  `PaperLib.CubicSpline.isUnit_clampedSlopeMatrix`,
  `PaperLib.CubicSpline.clampedSlopes`, `PaperLib.CubicSpline.clampedCubicSpline`,
  `PaperLib.CubicSpline.contDiff_two_clampedCubicSpline`,
  `PaperLib.CubicSpline.existsUnique_clampedSlopes`,
  `PaperLib.CubicSpline.eqOn_clampedCubicSpline_of_contDiffOn_two`,
  `PaperLib.CubicSpline.eval_eq_clampedCubicSpline_of_natDegree_le_three`,
  `PaperLib.CubicSpline.periodicSlopeMatrix`,
  `PaperLib.CubicSpline.half_le_rowDomMargin_periodicSlopeMatrix`,
  `PaperLib.CubicSpline.isStrictlyRowDiagDominant_periodicSlopeMatrix`,
  `PaperLib.CubicSpline.isUnit_periodicSlopeMatrix`, `PaperLib.CubicSpline.periodicSlopes`,
  `PaperLib.CubicSpline.periodicCubicSpline`, `PaperLib.CubicSpline.existsUnique_periodicSlopes`,
  `PaperLib.CubicSpline.periodicCubicSpline_const`.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped Matrix Topology

namespace PaperLib.CubicSpline

/-! ### Private Calculus Gluing Helpers -/

private lemma deriv_eq_of_hasDerivWithinAt_Iic_Ici {f : ℝ → ℝ} {c a b : ℝ}
    (hf : DifferentiableAt ℝ f c)
    (hleft : HasDerivWithinAt f a (Iic c) c) (hright : HasDerivWithinAt f b (Ici c) c) :
    a = b := by
  have hd := hf.hasDerivAt
  exact ((hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic c)).symm.trans
    (hleft.derivWithin (uniqueDiffWithinAt_Iic c))).symm.trans
    ((hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici c)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici c)))

private lemma differentiableAt_deriv_hermiteCell (a b f₀ f₁ d₀ d₁ t : ℝ) :
    DifferentiableAt ℝ (deriv (hermiteCell a b f₀ f₁ d₀ d₁)) t :=
  (((contDiff_succ_iff_deriv (n := 1)).mp ((contDiff_hermiteCell a b f₀ f₁ d₀ d₁).of_le
    (show (2 : WithTop ℕ∞) ≤ ⊤ from le_top))).2.2.differentiable one_ne_zero) t

/-! ### 1. Ahlberg–Nilson–Walsh Three-Slope Relations and $C^2$ Gluing -/

/-- Ahlberg–Nilson–Walsh right-neighbor slope coupling weight
$\alpha(\Delta x^L, \Delta x^R) = -\Delta x^L / (2 (\Delta x^R + \Delta x^L))$. -/
@[expose]
def slopeAlpha (dxL dxR : ℝ) : ℝ := -(dxL / (2 * (dxR + dxL)))

theorem slopeAlpha_def (dxL dxR : ℝ) : slopeAlpha dxL dxR = -(dxL / (2 * (dxR + dxL))) := rfl

/-- Ahlberg–Nilson–Walsh left-neighbor slope coupling weight
$\beta(\Delta x^L, \Delta x^R) = -\Delta x^R / (2 (\Delta x^R + \Delta x^L))$. -/
@[expose]
def slopeBeta (dxL dxR : ℝ) : ℝ := -(dxR / (2 * (dxR + dxL)))

theorem slopeBeta_def (dxL dxR : ℝ) : slopeBeta dxL dxR = -(dxR / (2 * (dxR + dxL))) := rfl

/-- Ahlberg–Nilson–Walsh divided-difference forcing term
$\gamma(\Delta x^L, \Delta x^R, f_0, f_1, f_2)$ for $C^2$ cubic Hermite slope coupling. -/
@[expose]
def slopeGamma (dxL dxR f₀ f₁ f₂ : ℝ) : ℝ :=
  (3 / (2 * (dxR + dxL))) * (dxR * ((f₁ - f₀) / dxL) + dxL * ((f₂ - f₁) / dxR))

theorem slopeGamma_def (dxL dxR f₀ f₁ f₂ : ℝ) :
    slopeGamma dxL dxR f₀ f₁ f₂ =
      (3 / (2 * (dxR + dxL))) * (dxR * ((f₁ - f₀) / dxL) + dxL * ((f₂ - f₁) / dxR)) := rfl

/-- Reflection symmetry `slopeBeta dxL dxR = slopeAlpha dxR dxL`. -/
theorem slopeBeta_eq_slopeAlpha_swap (dxL dxR : ℝ) : slopeBeta dxL dxR = slopeAlpha dxR dxL := by
  rw [slopeBeta_def, slopeAlpha_def, add_comm]

/-- Strict negativity `slopeAlpha dxL dxR < 0` for positive cell steps `0 < dxL` and `0 < dxR`. -/
theorem slopeAlpha_neg {dxL dxR : ℝ} (hL : 0 < dxL) (hR : 0 < dxR) : slopeAlpha dxL dxR < 0 := by
  rw [slopeAlpha_def, neg_lt_zero]; exact div_pos hL (by linarith)

/-- Strict negativity `slopeBeta dxL dxR < 0` for positive cell steps `0 < dxL` and `0 < dxR`. -/
theorem slopeBeta_neg {dxL dxR : ℝ} (hL : 0 < dxL) (hR : 0 < dxR) : slopeBeta dxL dxR < 0 := by
  rw [slopeBeta_eq_slopeAlpha_swap]; exact slopeAlpha_neg hR hL

/-- Exact sum `slopeAlpha dxL dxR + slopeBeta dxL dxR = -(1 / 2)` when `dxR + dxL ≠ 0`. -/
theorem slopeAlpha_add_slopeBeta {dxL dxR : ℝ} (hsum : dxR + dxL ≠ 0) :
    slopeAlpha dxL dxR + slopeBeta dxL dxR = -(1 / 2) := by
  rw [slopeAlpha_def, slopeBeta_def]; field_simp [hsum]; ring

/-- Exact $\ell^1$ coupling weight sum `|slopeAlpha dxL dxR| + |slopeBeta dxL dxR| = 1 / 2` for
positive cell lengths `0 < dxL` and `0 < dxR`. -/
theorem abs_slopeAlpha_add_abs_slopeBeta {dxL dxR : ℝ} (hL : 0 < dxL) (hR : 0 < dxR) :
    |slopeAlpha dxL dxR| + |slopeBeta dxL dxR| = 1 / 2 := by
  rw [abs_of_neg (slopeAlpha_neg hL hR), abs_of_neg (slopeBeta_neg hL hR), ← neg_add,
    slopeAlpha_add_slopeBeta (by linarith), neg_neg]

/-- Scale invariance of `slopeAlpha` under nonzero rescaling of both cell lengths. -/
theorem slopeAlpha_mul_left {c : ℝ} (hc : c ≠ 0) (dxL dxR : ℝ) :
    slopeAlpha (c * dxL) (c * dxR) = slopeAlpha dxL dxR := by
  rw [slopeAlpha_def, slopeAlpha_def, show 2 * (c * dxR + c * dxL) = c * (2 * (dxR + dxL)) by ring,
    mul_div_mul_left _ _ hc]

/-- Scale invariance of `slopeBeta` under nonzero rescaling of both cell lengths. -/
theorem slopeBeta_mul_left {c : ℝ} (hc : c ≠ 0) (dxL dxR : ℝ) :
    slopeBeta (c * dxL) (c * dxR) = slopeBeta dxL dxR := by
  rw [slopeBeta_eq_slopeAlpha_swap, slopeAlpha_mul_left hc, slopeBeta_eq_slopeAlpha_swap]

/-- Inverse-step scaling of `slopeGamma` under nonzero rescaling of both cell lengths. -/
theorem slopeGamma_mul_left {c : ℝ} (hc : c ≠ 0) (dxL dxR f₀ f₁ f₂ : ℝ) :
    slopeGamma (c * dxL) (c * dxR) f₀ f₁ f₂ = c⁻¹ * slopeGamma dxL dxR f₀ f₁ f₂ := by
  rw [slopeGamma_def, slopeGamma_def]
  have h1 : (f₁ - f₀) / (c * dxL) = c⁻¹ * ((f₁ - f₀) / dxL) := by
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  have h2 : (f₂ - f₁) / (c * dxR) = c⁻¹ * ((f₂ - f₁) / dxR) := by
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  have h3 : 3 / (2 * (c * dxR + c * dxL)) = c⁻¹ * (3 / (2 * (dxR + dxL))) := by
    rw [show 2 * (c * dxR + c * dxL) = c * (2 * (dxR + dxL)) by ring,
      div_mul_eq_div_div_swap, div_eq_inv_mul]
  have hcancel : ∀ u v : ℝ, c * u * (c⁻¹ * v) = u * v := fun u v ↦ by
    rw [mul_comm c u, mul_assoc, mul_inv_cancel_left₀ hc]
  rw [h1, h2, h3, hcancel, hcancel]; ring

/-- Vanishing of `slopeGamma` on constant nodal data `c, c, c`. -/
@[simp, grind =] theorem slopeGamma_const (dxL dxR c : ℝ) : slopeGamma dxL dxR c c c = 0 := by
  simp [slopeGamma_def]

/-- Additivity of `slopeGamma` in the nodal values `(f₀, f₁, f₂)`. -/
theorem slopeGamma_add (dxL dxR f₀ f₁ f₂ g₀ g₁ g₂ : ℝ) :
    slopeGamma dxL dxR (f₀ + g₀) (f₁ + g₁) (f₂ + g₂) =
      slopeGamma dxL dxR f₀ f₁ f₂ + slopeGamma dxL dxR g₀ g₁ g₂ := by
  simp only [slopeGamma_def]
  rw [show (f₁ + g₁ - (f₀ + g₀)) / dxL = (f₁ - f₀) / dxL + (g₁ - g₀) / dxL by
        rw [← add_div]; congr 1; ring,
      show (f₂ + g₂ - (f₁ + g₁)) / dxR = (f₂ - f₁) / dxR + (g₂ - g₁) / dxR by
        rw [← add_div]; congr 1; ring]
  ring

/-- Scalar homogeneity of `slopeGamma` in the nodal values `(f₀, f₁, f₂)`. -/
theorem slopeGamma_smul (dxL dxR c f₀ f₁ f₂ : ℝ) :
    slopeGamma dxL dxR (c * f₀) (c * f₁) (c * f₂) = c * slopeGamma dxL dxR f₀ f₁ f₂ := by
  simp only [slopeGamma_def]
  rw [show (c * f₁ - c * f₀) / dxL = c * ((f₁ - f₀) / dxL) by rw [← mul_sub, mul_div_assoc],
      show (c * f₂ - c * f₁) / dxR = c * ((f₂ - f₁) / dxR) by rw [← mul_sub, mul_div_assoc]]
  ring

/-- Algebraic second-derivative matching equivalence between the right endpoint of a left cubic
Hermite cell `[a₁, b₁]` and the left endpoint of a right cubic Hermite cell `[a₂, b₂]`. -/
theorem deriv2_hermiteCell_eq_iff_threeSlope {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (f₀ f₁ f₂ d₀ d₁ d₂ : ℝ) :
    deriv (deriv (hermiteCell a₁ b₁ f₀ f₁ d₀ d₁)) b₁ =
        deriv (deriv (hermiteCell a₂ b₂ f₁ f₂ d₁ d₂)) a₂ ↔
      d₁ = slopeGamma (b₁ - a₁) (b₂ - a₂) f₀ f₁ f₂ +
        slopeAlpha (b₁ - a₁) (b₂ - a₂) * d₂ + slopeBeta (b₁ - a₁) (b₂ - a₂) * d₀ := by
  have hL : 0 < b₁ - a₁ := sub_pos.mpr h₁
  have hR : 0 < b₂ - a₂ := sub_pos.mpr h₂
  have hsum : 0 < b₂ - a₂ + (b₁ - a₁) := add_pos hR hL
  rw [deriv2_hermiteCell_right h₁.ne f₀ f₁ d₀ d₁, deriv2_hermiteCell_left a₂ b₂ f₁ f₂ d₁ d₂,
    slopeGamma_def, slopeAlpha_def, slopeBeta_def]
  have hscale : (b₁ - a₁) * (b₂ - a₂) / (4 * (b₂ - a₂ + (b₁ - a₁))) *
      ((6 * f₀ - 6 * f₁ + 2 * (b₁ - a₁) * d₀ + 4 * (b₁ - a₁) * d₁) / (b₁ - a₁) ^ 2 -
        (-6 * f₁ + 6 * f₂ - 4 * (b₂ - a₂) * d₁ - 2 * (b₂ - a₂) * d₂) / (b₂ - a₂) ^ 2) =
      d₁ - (3 / (2 * (b₂ - a₂ + (b₁ - a₁))) *
          ((b₂ - a₂) * ((f₁ - f₀) / (b₁ - a₁)) + (b₁ - a₁) * ((f₂ - f₁) / (b₂ - a₂))) +
        -((b₁ - a₁) / (2 * (b₂ - a₂ + (b₁ - a₁)))) * d₂ +
        -((b₂ - a₂) / (2 * (b₂ - a₂ + (b₁ - a₁)))) * d₀) := by
    field_simp [hL.ne', hR.ne', hsum.ne']; ring
  have hfac_ne : (b₁ - a₁) * (b₂ - a₂) / (4 * (b₂ - a₂ + (b₁ - a₁))) ≠ 0 :=
    div_ne_zero (mul_ne_zero hL.ne' hR.ne') (by linarith)
  constructor
  · intro heq; rw [heq, sub_self, mul_zero] at hscale; linarith
  · intro hd₁
    have hzero : (b₁ - a₁) * (b₂ - a₂) / (4 * (b₂ - a₂ + (b₁ - a₁))) *
        ((6 * f₀ - 6 * f₁ + 2 * (b₁ - a₁) * d₀ + 4 * (b₁ - a₁) * d₁) / (b₁ - a₁) ^ 2 -
          (-6 * f₁ + 6 * f₂ - 4 * (b₂ - a₂) * d₁ - 2 * (b₂ - a₂) * d₂) / (b₂ - a₂) ^ 2) = 0 := by
      rw [hscale, hd₁, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hfac_ne)

/-! #### Subdivision Interior Parameters and Global Gluing Helpers -/

/-- Left cell step $\Delta x_i^L = x_{i+1} - x_i$ at interior node `i.succ.castSucc`. -/
@[expose]
def interiorStepL {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  x i.succ.castSucc - x i.castSucc.castSucc

theorem interiorStepL_def {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) :
    interiorStepL x i = x i.succ.castSucc - x i.castSucc.castSucc := rfl

/-- Right cell step $\Delta x_i^R = x_{i+2} - x_{i+1}$ at interior node `i.succ.castSucc`. -/
@[expose]
def interiorStepR {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  x i.succ.succ - x i.succ.castSucc

theorem interiorStepR_def {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) :
    interiorStepR x i = x i.succ.succ - x i.succ.castSucc := rfl

/-- Right-neighbor slope weight $\alpha_i$ at interior node `i.succ.castSucc`. -/
@[expose]
def interiorAlpha {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  slopeAlpha (interiorStepL x i) (interiorStepR x i)

theorem interiorAlpha_def {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) :
    interiorAlpha x i = slopeAlpha (interiorStepL x i) (interiorStepR x i) := rfl

/-- Left-neighbor slope weight $\beta_i$ at interior node `i.succ.castSucc`. -/
@[expose]
def interiorBeta {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  slopeBeta (interiorStepL x i) (interiorStepR x i)

theorem interiorBeta_def {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N) :
    interiorBeta x i = slopeBeta (interiorStepL x i) (interiorStepR x i) := rfl

/-- Divided-difference forcing $\gamma_i$ at interior node `i.succ.castSucc`. -/
@[expose]
def interiorGamma {N : ℕ} (x f : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  slopeGamma (interiorStepL x i) (interiorStepR x i)
    (f i.castSucc.castSucc) (f i.succ.castSucc) (f i.succ.succ)

theorem interiorGamma_def {N : ℕ} (x f : Fin (N + 2) → ℝ) (i : Fin N) :
    interiorGamma x f i = slopeGamma (interiorStepL x i) (interiorStepR x i)
      (f i.castSucc.castSucc) (f i.succ.castSucc) (f i.succ.succ) := rfl

/-- Exact interior weight sum `|interiorAlpha x i| + |interiorBeta x i| = 1 / 2` for
`StrictMono x`. -/
theorem abs_interiorAlpha_add_abs_interiorBeta {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (i : Fin N) : |interiorAlpha x i| + |interiorBeta x i| = 1 / 2 :=
  abs_slopeAlpha_add_abs_slopeBeta
    (sub_pos.mpr (hx (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)))
    (sub_pos.mpr (hx Fin.castSucc_lt_succ))

private lemma deriv2_hermiteCellPoly_eval (a b f₀ f₁ d₀ d₁ t : ℝ) :
    (hermiteCellPoly a b f₀ f₁ d₀ d₁).derivative.derivative.eval t =
      deriv (deriv (hermiteCell a b f₀ f₁ d₀ d₁)) t := by
  have h1 : deriv (hermiteCell a b f₀ f₁ d₀ d₁) =
      fun s ↦ (hermiteCellPoly a b f₀ f₁ d₀ d₁).derivative.eval s := funext fun s ↦ by
    rw [funext (hermiteCell_eq_eval_hermiteCellPoly a b f₀ f₁ d₀ d₁)]
    exact ((hermiteCellPoly a b f₀ f₁ d₀ d₁).hasDerivAt s).deriv
  rw [h1]
  exact ((hermiteCellPoly a b f₀ f₁ d₀ d₁).derivative.hasDerivAt t).deriv.symm

/-- Global `ContDiff ℝ 2` gluing on a subdivision from interior second-derivative matching. -/
theorem contDiff_two_piecewiseHermite_of_deriv2_eq {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (f d : Fin (N + 2) → ℝ)
    (hcurv : ∀ i : Fin N,
      deriv (deriv (hermiteCell (x i.castSucc.castSucc) (x i.succ.castSucc)
          (f i.castSucc.castSucc) (f i.succ.castSucc)
          (d i.castSucc.castSucc) (d i.succ.castSucc))) (x i.succ.castSucc) =
        deriv (deriv (hermiteCell (x i.succ.castSucc) (x i.succ.succ)
          (f i.succ.castSucc) (f i.succ.succ)
          (d i.succ.castSucc) (d i.succ.succ))) (x i.succ.castSucc)) :
    ContDiff ℝ 2 (piecewiseHermite x f d) := by
  rw [contDiff_two_piecewiseHermite_iff_contDiffOn hx,
    contDiffOn_two_piecewiseHermite_iff_second_deriv_eq hx]
  intro r
  rw [panelHermitePoly_eq_hermiteCellPoly x f d
      (hx (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)).ne,
    panelHermitePoly_eq_hermiteCellPoly x f d (hx Fin.castSucc_lt_succ).ne,
    deriv2_hermiteCellPoly_eval, deriv2_hermiteCellPoly_eval]
  exact hcurv r

private lemma deriv2_eq_of_differentiableAt_deriv {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (f d : Fin (N + 2) → ℝ) (i : Fin N)
    (hdS : DifferentiableAt ℝ (deriv (piecewiseHermite x f d)) (x i.succ.castSucc)) :
    deriv (deriv (hermiteCell (x i.castSucc.castSucc) (x i.succ.castSucc)
        (f i.castSucc.castSucc) (f i.succ.castSucc)
        (d i.castSucc.castSucc) (d i.succ.castSucc))) (x i.succ.castSucc) =
      deriv (deriv (hermiteCell (x i.succ.castSucc) (x i.succ.succ)
        (f i.succ.castSucc) (f i.succ.succ)
        (d i.succ.castSucc) (d i.succ.succ))) (x i.succ.castSucc) := by
  let S := piecewiseHermite x f d
  let c := x i.succ.castSucc
  have hltL : x i.castSucc.castSucc < c :=
    hx (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
  have hltR : c < x i.succ.succ := hx Fin.castSucc_lt_succ
  have hd_c : deriv S c = d i.succ.castSucc := deriv_piecewiseHermite_node hx f d i.succ.castSucc
  have hleft : HasDerivWithinAt (deriv S)
      (deriv (deriv (hermiteCell (x i.castSucc.castSucc) c (f i.castSucc.castSucc)
        (f i.succ.castSucc) (d i.castSucc.castSucc) (d i.succ.castSucc))) c) (Iic c) c := by
    refine (differentiableAt_deriv_hermiteCell _ _ _ _ _ _ c).hasDerivAt.hasDerivWithinAt
      |>.congr_of_eventuallyEq ?_ (hd_c.trans (deriv_hermiteCell_right hltL.ne _ _ _ _).symm)
    filter_upwards [Icc_mem_nhdsLE hltL] with s hs
    have hs' : s ∈ Icc (x i.castSucc.castSucc) (x i.castSucc.succ) := by rwa [Fin.succ_castSucc]
    dsimp only [S, c]; rw [deriv_piecewiseHermite_of_mem_Icc hx f d i.castSucc hs',
      Fin.succ_castSucc]
  have hright : HasDerivWithinAt (deriv S)
      (deriv (deriv (hermiteCell c (x i.succ.succ) (f i.succ.castSucc)
        (f i.succ.succ) (d i.succ.castSucc) (d i.succ.succ))) c) (Ici c) c := by
    refine (differentiableAt_deriv_hermiteCell _ _ _ _ _ _ c).hasDerivAt.hasDerivWithinAt
      |>.congr_of_eventuallyEq ?_ (hd_c.trans (deriv_hermiteCell_left hltR.ne _ _ _ _).symm)
    filter_upwards [Icc_mem_nhdsGE hltR] with s hs
    exact deriv_piecewiseHermite_of_mem_Icc hx f d i.succ hs
  exact deriv_eq_of_hasDerivWithinAt_Iic_Ici hdS hleft hright

/-- **Local Two-Cell $C^2$ Gluing Equivalence (`List.TFAE`)**: for `a < c < b` and the two-cell
piecewise cubic Hermite interpolant `piecewiseHermite ![a, c, b] ![f₀, f₁, f₂] ![d₀, d₁, d₂]`,
global `ContDiff ℝ 2`, local `ContDiffAt ℝ 2` at `c`, differentiability of `deriv` at `c`,
matching second derivatives `C₀''(c) = C₁''(c)`, and the Ahlberg–Nilson–Walsh three-slope relation
are all equivalent. -/
theorem twoCell_contDiff_two_tfae {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (f₀ f₁ f₂ d₀ d₁ d₂ : ℝ) :
    List.TFAE
      [ ContDiff ℝ 2 (piecewiseHermite ![a, c, b] ![f₀, f₁, f₂] ![d₀, d₁, d₂]),
        ContDiffAt ℝ 2 (piecewiseHermite ![a, c, b] ![f₀, f₁, f₂] ![d₀, d₁, d₂]) c,
        DifferentiableAt ℝ (deriv (piecewiseHermite ![a, c, b] ![f₀, f₁, f₂] ![d₀, d₁, d₂])) c,
        deriv (deriv (hermiteCell a c f₀ f₁ d₀ d₁)) c =
          deriv (deriv (hermiteCell c b f₁ f₂ d₁ d₂)) c,
        d₁ = slopeGamma (c - a) (b - c) f₀ f₁ f₂ +
          slopeAlpha (c - a) (b - c) * d₂ + slopeBeta (c - a) (b - c) * d₀ ] := by
  have hx : StrictMono (![a, c, b] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  tfae_have 1 → 2 := fun h ↦ h.contDiffAt
  tfae_have 2 → 3 := fun h ↦ (h.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  tfae_have 3 → 4 := fun hdS ↦
    deriv2_eq_of_differentiableAt_deriv hx ![f₀, f₁, f₂] ![d₀, d₁, d₂] 0 hdS
  tfae_have 4 ↔ 5 := deriv2_hermiteCell_eq_iff_threeSlope hac hcb f₀ f₁ f₂ d₀ d₁ d₂
  tfae_have 4 → 1 := fun h2 ↦
    contDiff_two_piecewiseHermite_of_deriv2_eq hx ![f₀, f₁, f₂] ![d₀, d₁, d₂] fun i ↦ by
      fin_cases i; exact h2
  tfae_finish

/-- Pairwise equivalence between global `ContDiff ℝ 2` of the two-cell Hermite spline and the
Ahlberg–Nilson–Walsh three-slope relation. -/
theorem contDiff_two_piecewiseHermite_twoCell_iff {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (f₀ f₁ f₂ d₀ d₁ d₂ : ℝ) :
    ContDiff ℝ 2 (piecewiseHermite ![a, c, b] ![f₀, f₁, f₂] ![d₀, d₁, d₂]) ↔
      d₁ = slopeGamma (c - a) (b - c) f₀ f₁ f₂ +
        slopeAlpha (c - a) (b - c) * d₂ + slopeBeta (c - a) (b - c) * d₀ :=
  (twoCell_contDiff_two_tfae hac hcb f₀ f₁ f₂ d₀ d₁ d₂).out 1 5

/-- Pairwise equivalence between differentiability of `deriv S` at `c` and the three-slope
relation for a two-cell Hermite spline. -/
theorem differentiableAt_deriv_piecewiseHermite_twoCell_iff {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (f₀ f₁ f₂ d₀ d₁ d₂ : ℝ) :
    DifferentiableAt ℝ (deriv (piecewiseHermite ![a, c, b] ![f₀, f₁, f₂] ![d₀, d₁, d₂])) c ↔
      d₁ = slopeGamma (c - a) (b - c) f₀ f₁ f₂ +
        slopeAlpha (c - a) (b - c) * d₂ + slopeBeta (c - a) (b - c) * d₀ :=
  (twoCell_contDiff_two_tfae hac hcb f₀ f₁ f₂ d₀ d₁ d₂).out 3 5

/-- **Global $C^2$ Cubic Spline Characterization via Three-Slope Equations**: on strictly
increasing breakpoints `x`, `piecewiseHermite x f d` belongs to `ContDiff ℝ 2` if and only if the
Ahlberg–Nilson–Walsh three-slope relation holds at every interior node `i : Fin N`. -/
theorem contDiff_two_piecewiseHermite_iff {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f d : Fin (N + 2) → ℝ) :
    ContDiff ℝ 2 (piecewiseHermite x f d) ↔
      ∀ i : Fin N,
        d i.succ.castSucc = interiorGamma x f i +
          interiorAlpha x i * d i.succ.succ + interiorBeta x i * d i.castSucc.castSucc := by
  rw [contDiff_two_piecewiseHermite_iff_contDiffOn hx,
    contDiffOn_two_piecewiseHermite_iff_second_deriv_eq hx]
  refine forall_congr' fun i ↦ ?_
  rw [panelHermitePoly_eq_hermiteCellPoly x f d
      (hx (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)).ne,
    panelHermitePoly_eq_hermiteCellPoly x f d (hx Fin.castSucc_lt_succ).ne,
    deriv2_hermiteCellPoly_eval, deriv2_hermiteCellPoly_eval]
  exact deriv2_hermiteCell_eq_iff_threeSlope
    (hx (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ))
    (hx Fin.castSucc_lt_succ) _ _ _ _ _ _

/-- Interval `ContDiffOn ℝ 2` version of the global three-slope characterization. -/
theorem contDiffOn_two_piecewiseHermite_iff {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f d : Fin (N + 2) → ℝ) :
    ContDiffOn ℝ 2 (piecewiseHermite x f d) (Icc (x 0) (x (Fin.last (N + 1)))) ↔
      ∀ i : Fin N,
        d i.succ.castSucc = interiorGamma x f i +
          interiorAlpha x i * d i.succ.succ + interiorBeta x i * d i.castSucc.castSucc :=
  (contDiff_two_piecewiseHermite_iff_contDiffOn hx).symm.trans
    (contDiff_two_piecewiseHermite_iff hx f d)

/-- Cellwise second-derivative evaluation: when `piecewiseHermite x f d` is `ContDiff ℝ 2`, its
second derivative on `[x j.castSucc, x j.succ]` coincides with that of the `j`-th `hermiteCell`. -/
theorem deriv2_piecewiseHermite_of_mem_Icc {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    {f d : Fin (N + 2) → ℝ} (hc2 : ContDiff ℝ 2 (piecewiseHermite x f d))
    (j : Fin (N + 1)) {t : ℝ} (ht : t ∈ Icc (x j.castSucc) (x j.succ)) :
    deriv (deriv (piecewiseHermite x f d)) t =
      deriv (deriv (hermiteCell (x j.castSucc) (x j.succ) (f j.castSucc) (f j.succ)
        (d j.castSucc) (d j.succ))) t := by
  have hud := uniqueDiffOn_Icc (hx Fin.castSucc_lt_succ) t ht
  have hdS : DifferentiableAt ℝ (deriv (piecewiseHermite x f d)) t :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2.differentiable one_ne_zero) t
  have h1 := hdS.hasDerivAt.hasDerivWithinAt (s := Icc (x j.castSucc) (x j.succ))
  have h2 := (differentiableAt_deriv_hermiteCell (x j.castSucc) (x j.succ)
    (f j.castSucc) (f j.succ) (d j.castSucc) (d j.succ) t).hasDerivAt.hasDerivWithinAt
    (s := Icc (x j.castSucc) (x j.succ))
  exact (h1.derivWithin hud).symm.trans ((h2.congr
    (fun s hs ↦ deriv_piecewiseHermite_of_mem_Icc hx f d j hs)
    (deriv_piecewiseHermite_of_mem_Icc hx f d j ht)).derivWithin hud)

/-- Cyclic successor `(i + 1) mod (N + 1)` on `Fin (N + 1)`. -/
@[expose]
def periodicNext {N : ℕ} (i : Fin (N + 1)) : Fin (N + 1) :=
  ⟨(i.val + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩

theorem periodicNext_def {N : ℕ} (i : Fin (N + 1)) :
    periodicNext i = ⟨(i.val + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩ := rfl

/-- Cyclic predecessor `(i - 1) mod (N + 1)` on `Fin (N + 1)`. -/
@[expose]
def periodicPrev {N : ℕ} (i : Fin (N + 1)) : Fin (N + 1) :=
  ⟨(i.val + N) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩

theorem periodicPrev_def {N : ℕ} (i : Fin (N + 1)) :
    periodicPrev i = ⟨(i.val + N) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩ := rfl

/-- Cell length $h_m = x_{m+1} - x_m$ on cell `m : Fin (N + 1)`. -/
@[expose]
def cellStep {N : ℕ} (x : Fin (N + 2) → ℝ) (m : Fin (N + 1)) : ℝ := x m.succ - x m.castSucc

theorem cellStep_def {N : ℕ} (x : Fin (N + 2) → ℝ) (m : Fin (N + 1)) :
    cellStep x m = x m.succ - x m.castSucc := rfl

/-- Periodic left step $\Delta x_i^{L,\mathrm{per}} = h_{(i - 1) \bmod (N + 1)}$. -/
@[expose]
def periodicStepL {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin (N + 1)) : ℝ :=
  cellStep x (periodicPrev i)

theorem periodicStepL_def {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    periodicStepL x i = cellStep x (periodicPrev i) := rfl

/-- Periodic right step $\Delta x_i^{R,\mathrm{per}} = h_i$ at `i : Fin (N + 1)`. -/
@[expose]
def periodicStepR {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin (N + 1)) : ℝ := cellStep x i

theorem periodicStepR_def {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    periodicStepR x i = cellStep x i := rfl

/-- Periodic right-neighbor slope weight $\alpha_i^{\mathrm{per}}$. -/
@[expose]
def periodicAlpha {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin (N + 1)) : ℝ :=
  slopeAlpha (periodicStepL x i) (periodicStepR x i)

theorem periodicAlpha_def {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    periodicAlpha x i = slopeAlpha (periodicStepL x i) (periodicStepR x i) := rfl

/-- Periodic left-neighbor slope weight $\beta_i^{\mathrm{per}}$. -/
@[expose]
def periodicBeta {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin (N + 1)) : ℝ :=
  slopeBeta (periodicStepL x i) (periodicStepR x i)

theorem periodicBeta_def {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    periodicBeta x i = slopeBeta (periodicStepL x i) (periodicStepR x i) := rfl

/-- Periodic divided-difference forcing term $\gamma_i^{\mathrm{per}}$. -/
@[expose]
def periodicGamma {N : ℕ} (x f : Fin (N + 2) → ℝ) (i : Fin (N + 1)) : ℝ :=
  slopeGamma (periodicStepL x i) (periodicStepR x i)
    (f (periodicPrev i).castSucc) (f i.castSucc) (f (periodicNext i).castSucc)

theorem periodicGamma_def {N : ℕ} (x f : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    periodicGamma x f i = slopeGamma (periodicStepL x i) (periodicStepR x i)
      (f (periodicPrev i).castSucc) (f i.castSucc) (f (periodicNext i).castSucc) := rfl

/-- Vanishing of `periodicGamma` on constant data. -/
@[simp] theorem periodicGamma_const {N : ℕ} (x : Fin (N + 2) → ℝ) (c : ℝ)
    (i : Fin (N + 1)) : periodicGamma x (fun _ ↦ c) i = 0 := by
  simp [periodicGamma_def]

/-- Exact periodic weight sum `|periodicAlpha x i| + |periodicBeta x i| = 1 / 2` for
`StrictMono x`. -/
theorem abs_periodicAlpha_add_abs_periodicBeta {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (i : Fin (N + 1)) : |periodicAlpha x i| + |periodicBeta x i| = 1 / 2 :=
  abs_slopeAlpha_add_abs_slopeBeta (sub_pos.mpr (hx Fin.castSucc_lt_succ))
    (sub_pos.mpr (hx Fin.castSucc_lt_succ))

private lemma periodicPrev_zero (N : ℕ) : periodicPrev (0 : Fin (N + 1)) = Fin.last N := by
  ext; simp [periodicPrev_def, Nat.mod_eq_of_lt (Nat.lt_succ_self N)]

private lemma periodicPrev_succ {N : ℕ} (i : Fin N) :
    periodicPrev i.succ = i.castSucc := by
  ext; simp only [periodicPrev_def, Fin.val_succ, Fin.val_castSucc]
  rw [show i.val + 1 + N = i.val + (N + 1) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (Nat.lt_succ_self N))]

private lemma periodic_val_next_castSucc {N : ℕ} {v : Fin (N + 2) → ℝ}
    (hv : v 0 = v (Fin.last (N + 1))) (i : Fin (N + 1)) :
    v (periodicNext i).castSucc = v i.succ := by
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
  · have hnext : periodicNext i = ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ := by
      ext; simp [periodicNext_def, Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]
    rw [hnext]; congr 1
  · have hnext : periodicNext i = 0 := by ext; simp [periodicNext_def, heq]
    have hisucc : i.succ = Fin.last (N + 1) := by ext; simp [heq]
    rw [hnext, hisucc, Fin.castSucc_zero, hv]

/-- **Periodic Seam $C^2$ Matching Characterization**: under periodic nodal values
`f 0 = f (Fin.last (N + 1))` and slopes `d 0 = d (Fin.last (N + 1))`, interior `ContDiffOn ℝ 2`
regularity on `[x 0, x (Fin.last (N + 1))]` together with endpoint curvature matching
`C₀''(x 0) = C_N''(x (Fin.last (N + 1)))` is equivalent to the cyclic `(N + 1) × (N + 1)`
three-slope system. -/
theorem periodic_contDiffOn_two_and_seam_deriv2_iff {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (hf : f 0 = f (Fin.last (N + 1))) (hd : d 0 = d (Fin.last (N + 1))) :
    (ContDiffOn ℝ 2 (piecewiseHermite x f d) (Icc (x 0) (x (Fin.last (N + 1)))) ∧
      deriv (deriv (hermiteCell (x 0) (x 1) (f 0) (f 1) (d 0) (d 1))) (x 0) =
        deriv (deriv (hermiteCell (x (Fin.last N).castSucc) (x (Fin.last N).succ)
          (f (Fin.last N).castSucc) (f (Fin.last N).succ)
          (d (Fin.last N).castSucc) (d (Fin.last N).succ))) (x (Fin.last (N + 1)))) ↔
      ∀ i : Fin (N + 1),
        d i.castSucc - periodicAlpha x i * d (periodicNext i).castSucc -
            periodicBeta x i * d (periodicPrev i).castSucc =
          periodicGamma x f i := by
  rw [contDiffOn_two_piecewiseHermite_iff hx f d]
  have hseam :
      deriv (deriv (hermiteCell (x 0) (x 1) (f 0) (f 1) (d 0) (d 1))) (x 0) =
          deriv (deriv (hermiteCell (x (Fin.last N).castSucc) (x (Fin.last N).succ)
            (f (Fin.last N).castSucc) (f (Fin.last N).succ)
            (d (Fin.last N).castSucc) (d (Fin.last N).succ))) (x (Fin.last (N + 1))) ↔
        d (0 : Fin (N + 1)).castSucc -
            periodicAlpha x 0 * d (periodicNext 0).castSucc -
            periodicBeta x 0 * d (periodicPrev 0).castSucc =
          periodicGamma x f 0 := by
    have hlt_last : x (Fin.last N).castSucc < x (Fin.last N).succ := hx Fin.castSucc_lt_succ
    have hlt_zero : x (0 : Fin (N + 2)) < x 1 := hx (Fin.zero_lt_one : (0 : Fin (N + 2)) < 1)
    have hlast_succ : (Fin.last N).succ = Fin.last (N + 1) := Fin.succ_last N
    have hzero_succ : (0 : Fin (N + 1)).succ = (1 : Fin (N + 2)) := rfl
    rw [eq_comm, hlast_succ, ← hf, ← hd]
    have hiff := deriv2_hermiteCell_eq_iff_threeSlope hlt_last hlt_zero
      (f (Fin.last N).castSucc) (f 0) (f 1) (d (Fin.last N).castSucc) (d 0) (d 1)
    rw [hlast_succ] at hiff; rw [hiff]
    simp only [Fin.castSucc_zero, periodicAlpha_def, periodicBeta_def, periodicGamma_def,
      periodicStepL_def, periodicStepR_def, cellStep_def, periodicPrev_zero, hlast_succ,
      periodic_val_next_castSucc hf 0, periodic_val_next_castSucc hd 0, hzero_succ]
    constructor <;> intro h <;> linarith
  have hint : ∀ i : Fin N,
      (d i.succ.castSucc = interiorGamma x f i +
          interiorAlpha x i * d i.succ.succ + interiorBeta x i * d i.castSucc.castSucc) ↔
        (d i.succ.castSucc - periodicAlpha x i.succ * d (periodicNext i.succ).castSucc -
            periodicBeta x i.succ * d (periodicPrev i.succ).castSucc =
          periodicGamma x f i.succ) := fun i ↦ by
    simp only [interiorAlpha_def, interiorBeta_def, interiorGamma_def, interiorStepL_def,
      interiorStepR_def, periodicAlpha_def, periodicBeta_def, periodicGamma_def,
      periodicStepL_def, periodicStepR_def, cellStep_def, periodicPrev_succ,
      periodic_val_next_castSucc hf i.succ, periodic_val_next_castSucc hd i.succ,
      Fin.succ_castSucc]
    constructor <;> intro h <;> linarith
  rw [hseam]
  exact ⟨fun ⟨h1, h0⟩ i ↦ Fin.cases h0 (fun j ↦ (hint j).mp (h1 j)) i,
    fun hall ↦ ⟨fun j ↦ (hint j).mpr (hall j.succ), hall 0⟩⟩

/-! ### 2. Clamped and Periodic $C^2$ Cubic Spline Unisolvence -/

/-- `(N + 2) × (N + 2)` clamped $C^2$ cubic spline slope matrix with identity boundary rows at
`0` and `Fin.last (N + 1)` and interior three-slope tridiagonal rows `1, -β_i, -α_i`. -/
@[expose]
def clampedSlopeMatrix {N : ℕ} (x : Fin (N + 2) → ℝ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  Matrix.of fun r c ↦
    if h0 : r.val = 0 then if c = 0 then 1 else 0
    else if hL : r.val = N + 1 then if c = Fin.last (N + 1) then 1 else 0
    else
      let i : Fin N := ⟨r.val - 1, by omega⟩
      if c = i.succ.castSucc then 1
      else if c = i.castSucc.castSucc then -interiorBeta x i
      else if c = i.succ.succ then -interiorAlpha x i
      else 0

theorem clampedSlopeMatrix_def {N : ℕ} (x : Fin (N + 2) → ℝ) :
    clampedSlopeMatrix x = Matrix.of fun r c ↦
      if h0 : r.val = 0 then if c = 0 then 1 else 0
      else if hL : r.val = N + 1 then if c = Fin.last (N + 1) then 1 else 0
      else
        let i : Fin N := ⟨r.val - 1, by omega⟩
        if c = i.succ.castSucc then 1
        else if c = i.castSucc.castSucc then -interiorBeta x i
        else if c = i.succ.succ then -interiorAlpha x i
        else 0 := rfl

/-- Reduced `N × N` interior tridiagonal block of `clampedSlopeMatrix x`. -/
@[expose]
def clampedInteriorMatrix {N : ℕ} (x : Fin (N + 2) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (clampedSlopeMatrix x).submatrix (fun i ↦ i.succ.castSucc) (fun i ↦ i.succ.castSucc)

theorem clampedInteriorMatrix_def {N : ℕ} (x : Fin (N + 2) → ℝ) :
    clampedInteriorMatrix x =
      (clampedSlopeMatrix x).submatrix (fun i ↦ i.succ.castSucc) (fun i ↦ i.succ.castSucc) := rfl

private lemma clampedSlopeMatrix_zero {N : ℕ} (x : Fin (N + 2) → ℝ) (c : Fin (N + 2)) :
    clampedSlopeMatrix x 0 c = if c = 0 then 1 else 0 := by
  simp [clampedSlopeMatrix_def]

private lemma clampedSlopeMatrix_last {N : ℕ} (x : Fin (N + 2) → ℝ) (c : Fin (N + 2)) :
    clampedSlopeMatrix x (Fin.last (N + 1)) c = if c = Fin.last (N + 1) then 1 else 0 := by
  simp [clampedSlopeMatrix_def]

private lemma clampedSlopeMatrix_interior {N : ℕ} (x : Fin (N + 2) → ℝ) (i : Fin N)
    (c : Fin (N + 2)) :
    clampedSlopeMatrix x i.succ.castSucc c =
      if c = i.succ.castSucc then 1
      else if c = i.castSucc.castSucc then -interiorBeta x i
      else if c = i.succ.succ then -interiorAlpha x i
      else 0 := by
  have hL : (i.succ.castSucc : Fin (N + 2)).val ≠ N + 1 := by simp; omega
  rw [clampedSlopeMatrix_def, Matrix.of_apply, dite_eq_right (by simp), dite_eq_right hL]
  congr 2

private lemma fin_interior_of_ne {N : ℕ} {r : Fin (N + 2)}
    (hr0 : r ≠ 0) (hrL : r ≠ Fin.last (N + 1)) :
    ∃ i : Fin N, r = i.succ.castSucc := by
  have hv0 : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
  have hvL : r.val ≠ N + 1 := fun h ↦ hrL (Fin.ext (h.trans (Fin.val_last (N + 1)).symm))
  exact ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩

@[simp] theorem clampedSlopeMatrix_diag {N : ℕ} (x : Fin (N + 2) → ℝ) (r : Fin (N + 2)) :
    clampedSlopeMatrix x r r = 1 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [clampedSlopeMatrix_zero]
  · rcases eq_or_ne r (Fin.last (N + 1)) with rfl | hrL
    · simp [clampedSlopeMatrix_last]
    · obtain ⟨i, rfl⟩ := fin_interior_of_ne hr0 hrL
      rw [clampedSlopeMatrix_interior]; simp

private lemma clampedSlopeMatrix_offDiagRowSum_interior {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (i : Fin N) :
    (clampedSlopeMatrix x).offDiagRowSum i.succ.castSucc = 1 / 2 := by
  rw [Matrix.offDiagRowSum_def]
  let cL : Fin (N + 2) := i.castSucc.castSucc
  let cM : Fin (N + 2) := i.succ.castSucc
  let cR : Fin (N + 2) := i.succ.succ
  have hLM : cL ≠ cM := fun h ↦ by have := congrArg Fin.val h; simp [cL, cM] at this
  have hRM : cR ≠ cM := fun h ↦ by have := congrArg Fin.val h; simp [cR, cM] at this
  have hLR : cL ≠ cR := fun h ↦ by have := congrArg Fin.val h; simp [cL, cR] at this; omega
  have hsub : ({cL, cR} : Finset (Fin (N + 2))) ⊆ Finset.univ.erase cM := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hLM, hRM]
  rw [← Finset.sum_subset hsub (fun z hz hnot ↦ by
    have hzM : z ≠ cM := (Finset.mem_erase.mp hz).1
    have hzL : z ≠ cL := fun h ↦ hnot (by simp [h])
    have hzR : z ≠ cR := fun h ↦ hnot (by simp [h])
    rw [clampedSlopeMatrix_interior, ite_eq_right hzM, ite_eq_right hzL, ite_eq_right hzR,
      norm_zero]),
    Finset.sum_pair hLR]
  rw [clampedSlopeMatrix_interior, ite_eq_right hLM, ite_eq_left rfl,
    clampedSlopeMatrix_interior, ite_eq_right hRM, ite_eq_right hLR.symm, ite_eq_left rfl,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg, add_comm]
  exact abs_interiorAlpha_add_abs_interiorBeta hx i

/-- Every row of `clampedSlopeMatrix x` has diagonal-dominance margin at least `1 / 2`. -/
theorem half_le_rowDomMargin_clampedSlopeMatrix {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (r : Fin (N + 2)) : 1 / 2 ≤ (clampedSlopeMatrix x).rowDomMargin r := by
  rw [Matrix.rowDomMargin_def, clampedSlopeMatrix_diag, norm_one]
  rcases eq_or_ne r 0 with rfl | hr0
  · have h0 : (clampedSlopeMatrix x).offDiagRowSum 0 = 0 := by
      rw [Matrix.offDiagRowSum_def]
      exact Finset.sum_eq_zero fun c hc ↦ by
        rw [clampedSlopeMatrix_zero, ite_eq_right (Finset.mem_erase.mp hc).1, norm_zero]
    linarith
  · rcases eq_or_ne r (Fin.last (N + 1)) with rfl | hrL
    · have h0 : (clampedSlopeMatrix x).offDiagRowSum (Fin.last (N + 1)) = 0 := by
        rw [Matrix.offDiagRowSum_def]
        exact Finset.sum_eq_zero fun c hc ↦ by
          rw [clampedSlopeMatrix_last, ite_eq_right (Finset.mem_erase.mp hc).1, norm_zero]
      linarith
    · obtain ⟨i, rfl⟩ := fin_interior_of_ne hr0 hrL
      rw [clampedSlopeMatrix_offDiagRowSum_interior hx i]; norm_num

/-- Strict row diagonal dominance of `clampedSlopeMatrix x` for `StrictMono x`. -/
theorem isStrictlyRowDiagDominant_clampedSlopeMatrix {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) : (clampedSlopeMatrix x).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by norm_num)
    (half_le_rowDomMargin_clampedSlopeMatrix hx)

/-- Invertibility (`IsUnit`) of `clampedSlopeMatrix x` for `StrictMono x`. -/
theorem isUnit_clampedSlopeMatrix {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    IsUnit (clampedSlopeMatrix x) :=
  (isStrictlyRowDiagDominant_clampedSlopeMatrix hx).isUnit

/-- Nonvanishing determinant of `clampedSlopeMatrix x` for `StrictMono x`. -/
theorem det_clampedSlopeMatrix_ne_zero {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    (clampedSlopeMatrix x).det ≠ 0 :=
  (isStrictlyRowDiagDominant_clampedSlopeMatrix hx).det_ne_zero

/-- Varah $\ell^\infty$ lower bound `(1 / 2) * ‖v‖ ≤ ‖clampedSlopeMatrix x *ᵥ v‖`. -/
theorem mul_norm_le_clampedSlopeMatrix_mulVec {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (v : Fin (N + 2) → ℝ) : (1 / 2 : ℝ) * ‖v‖ ≤ ‖clampedSlopeMatrix x *ᵥ v‖ :=
  Matrix.mul_norm_le_norm_mulVec_of_le_rowDomMargin (half_le_rowDomMargin_clampedSlopeMatrix hx) v

/-- Varah inverse $\ell^\infty$ stability bound `‖(clampedSlopeMatrix x)⁻¹ *ᵥ y‖ ≤ 2 * ‖y‖`. -/
theorem norm_clampedSlopeMatrix_inv_mulVec_le {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 2) → ℝ) : ‖(clampedSlopeMatrix x)⁻¹ *ᵥ y‖ ≤ 2 * ‖y‖ := by
  simpa using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin (δ := 1 / 2) (by norm_num)
    (half_le_rowDomMargin_clampedSlopeMatrix hx) y

/-- Every row of the reduced `N × N` interior tridiagonal matrix `clampedInteriorMatrix x` has
diagonal-dominance margin at least `1 / 2`. -/
theorem half_le_rowDomMargin_clampedInteriorMatrix {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (i : Fin N) : 1 / 2 ≤ (clampedInteriorMatrix x).rowDomMargin i := by
  let emb : Fin N ↪ Fin (N + 2) :=
    ⟨fun j ↦ j.succ.castSucc, fun _ _ h ↦ Fin.succ_injective _ (Fin.castSucc_injective _ h)⟩
  rw [Matrix.rowDomMargin_def, clampedInteriorMatrix_def, Matrix.submatrix_apply,
    clampedSlopeMatrix_diag, norm_one]
  have hle : (clampedInteriorMatrix x).offDiagRowSum i ≤
      (clampedSlopeMatrix x).offDiagRowSum (emb i) := by
    rw [clampedInteriorMatrix_def, Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
    calc
      ∑ j ∈ Finset.univ.erase i,
          ‖(clampedSlopeMatrix x).submatrix (fun k ↦ k.succ.castSucc)
            (fun k ↦ k.succ.castSucc) i j‖
          = ∑ j ∈ Finset.univ.erase i, ‖clampedSlopeMatrix x (emb i) (emb j)‖ := rfl
      _ = ∑ z ∈ (Finset.univ.erase i).map emb, ‖clampedSlopeMatrix x (emb i) z‖ :=
          (Finset.sum_map _ emb (fun z ↦ ‖clampedSlopeMatrix x (emb i) z‖)).symm
      _ ≤ ∑ z ∈ Finset.univ.erase (emb i), ‖clampedSlopeMatrix x (emb i) z‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦ norm_nonneg _
          rcases Finset.mem_map.mp hz with ⟨j, hj, rfl⟩
          exact Finset.mem_erase.mpr
            ⟨emb.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
  have hrow : (clampedSlopeMatrix x).offDiagRowSum (emb i) = 1 / 2 :=
    clampedSlopeMatrix_offDiagRowSum_interior hx i
  rw [← clampedInteriorMatrix_def]
  linarith

/-- Strict row diagonal dominance of `clampedInteriorMatrix x` for `StrictMono x`. -/
theorem isStrictlyRowDiagDominant_clampedInteriorMatrix {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) : (clampedInteriorMatrix x).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by norm_num)
    (half_le_rowDomMargin_clampedInteriorMatrix hx)

/-- Invertibility (`IsUnit`) of `clampedInteriorMatrix x` for `StrictMono x`. -/
theorem isUnit_clampedInteriorMatrix {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    IsUnit (clampedInteriorMatrix x) :=
  (isStrictlyRowDiagDominant_clampedInteriorMatrix hx).isUnit

/-- Right-hand side `(s₀, γ_1, ..., γ_N, sLast)` of the clamped three-slope system. -/
@[expose]
def clampedSlopeRhs {N : ℕ} (x f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) (r : Fin (N + 2)) : ℝ :=
  if h0 : r.val = 0 then s₀
  else if hL : r.val = N + 1 then sLast
  else interiorGamma x f ⟨r.val - 1, by omega⟩

theorem clampedSlopeRhs_def {N : ℕ} (x f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) (r : Fin (N + 2)) :
    clampedSlopeRhs x f s₀ sLast r =
      if h0 : r.val = 0 then s₀
      else if hL : r.val = N + 1 then sLast
      else interiorGamma x f ⟨r.val - 1, by omega⟩ := rfl

/-- Unique nodal slope vector `(clampedSlopeMatrix x)⁻¹ *ᵥ clampedSlopeRhs x f s₀ sLast` of the
clamped $C^2$ cubic spline. -/
@[expose]
def clampedSlopes {N : ℕ} (x f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) : Fin (N + 2) → ℝ :=
  (clampedSlopeMatrix x)⁻¹ *ᵥ clampedSlopeRhs x f s₀ sLast

theorem clampedSlopes_def {N : ℕ} (x f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    clampedSlopes x f s₀ sLast = (clampedSlopeMatrix x)⁻¹ *ᵥ clampedSlopeRhs x f s₀ sLast := rfl

/-- Clamped (complete) $C^2$ cubic spline `piecewiseHermite x f (clampedSlopes x f s₀ sLast)`. -/
@[expose]
def clampedCubicSpline {N : ℕ} (x f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) : ℝ → ℝ :=
  piecewiseHermite x f (clampedSlopes x f s₀ sLast)

theorem clampedCubicSpline_def {N : ℕ} (x f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    clampedCubicSpline x f s₀ sLast = piecewiseHermite x f (clampedSlopes x f s₀ sLast) := rfl

private lemma clampedSlopeMatrix_mulVec_zero {N : ℕ} (x d : Fin (N + 2) → ℝ) :
    (clampedSlopeMatrix x *ᵥ d) 0 = d 0 := by
  simp [Matrix.mulVec, dotProduct, clampedSlopeMatrix_zero]

private lemma clampedSlopeMatrix_mulVec_last {N : ℕ} (x d : Fin (N + 2) → ℝ) :
    (clampedSlopeMatrix x *ᵥ d) (Fin.last (N + 1)) = d (Fin.last (N + 1)) := by
  simp [Matrix.mulVec, dotProduct, clampedSlopeMatrix_last]

private lemma clampedSlopeMatrix_mulVec_interior {N : ℕ} (x d : Fin (N + 2) → ℝ) (i : Fin N) :
    (clampedSlopeMatrix x *ᵥ d) i.succ.castSucc =
      d i.succ.castSucc - interiorBeta x i * d i.castSucc.castSucc -
        interiorAlpha x i * d i.succ.succ := by
  rw [Matrix.mulVec, dotProduct]
  let cL : Fin (N + 2) := i.castSucc.castSucc
  let cM : Fin (N + 2) := i.succ.castSucc
  let cR : Fin (N + 2) := i.succ.succ
  have hLM : cL ≠ cM := fun h ↦ by have := congrArg Fin.val h; simp [cL, cM] at this
  have hRM : cR ≠ cM := fun h ↦ by have := congrArg Fin.val h; simp [cR, cM] at this
  have hLR : cL ≠ cR := fun h ↦ by have := congrArg Fin.val h; simp [cL, cR] at this; omega
  have hnotMem : cM ∉ ({cL, cR} : Finset (Fin (N + 2))) := by simp [hLM.symm, hRM.symm]
  rw [← Finset.sum_subset (Finset.subset_univ (insert cM {cL, cR})) (fun z _ hnot ↦ by
    have hzM : z ≠ cM := fun h ↦ hnot (by simp [h])
    have hzL : z ≠ cL := fun h ↦ hnot (by simp [h])
    have hzR : z ≠ cR := fun h ↦ hnot (by simp [h])
    rw [clampedSlopeMatrix_interior, ite_eq_right hzM, ite_eq_right hzL, ite_eq_right hzR,
      zero_mul]),
    Finset.sum_insert hnotMem, Finset.sum_pair hLR]
  rw [clampedSlopeMatrix_interior, ite_eq_left rfl,
    clampedSlopeMatrix_interior, ite_eq_right hLM, ite_eq_left rfl,
    clampedSlopeMatrix_interior, ite_eq_right hRM, ite_eq_right hLR.symm, ite_eq_left rfl]
  ring

private lemma clampedSlopeRhs_interior {N : ℕ} (x f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ)
    (i : Fin N) : clampedSlopeRhs x f s₀ sLast i.succ.castSucc = interiorGamma x f i := by
  have hL : (i.succ.castSucc : Fin (N + 2)).val ≠ N + 1 := by simp; omega
  rw [clampedSlopeRhs_def, dite_eq_right (by simp), dite_eq_right hL]
  rfl

private lemma clampedSlopeMatrix_mulVec_eq_rhs_iff {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (f d : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    clampedSlopeMatrix x *ᵥ d = clampedSlopeRhs x f s₀ sLast ↔
      ContDiff ℝ 2 (piecewiseHermite x f d) ∧ d 0 = s₀ ∧ d (Fin.last (N + 1)) = sLast := by
  rw [contDiff_two_piecewiseHermite_iff hx f d]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · have hi := congr_fun h i.succ.castSucc
      rw [clampedSlopeMatrix_mulVec_interior, clampedSlopeRhs_interior] at hi; linarith
    · simpa [clampedSlopeMatrix_mulVec_zero, clampedSlopeRhs_def] using congr_fun h 0
    · simpa [clampedSlopeMatrix_mulVec_last, clampedSlopeRhs_def] using
        congr_fun h (Fin.last (N + 1))
  · rintro ⟨hint, hd0, hdL⟩
    ext r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [clampedSlopeMatrix_mulVec_zero, clampedSlopeRhs_def, hd0]
    · rcases eq_or_ne r (Fin.last (N + 1)) with rfl | hrL
      · simp [clampedSlopeMatrix_mulVec_last, clampedSlopeRhs_def, hdL]
      · obtain ⟨i, rfl⟩ := fin_interior_of_ne hr0 hrL
        rw [clampedSlopeMatrix_mulVec_interior, clampedSlopeRhs_interior]; linarith [hint i]

private lemma eq_clampedSlopes_iff {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f d : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    (ContDiff ℝ 2 (piecewiseHermite x f d) ∧ d 0 = s₀ ∧ d (Fin.last (N + 1)) = sLast) ↔
      d = clampedSlopes x f s₀ sLast := by
  rw [← clampedSlopeMatrix_mulVec_eq_rhs_iff hx f d s₀ sLast, clampedSlopes_def]
  have hdet : IsUnit (clampedSlopeMatrix x).det :=
    (clampedSlopeMatrix x).isUnit_iff_isUnit_det.mp (isUnit_clampedSlopeMatrix hx)
  exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec], fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]⟩

/-- Global `ContDiff ℝ 2` smoothness of `clampedCubicSpline x f s₀ sLast`. -/
theorem contDiff_two_clampedCubicSpline {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) : ContDiff ℝ 2 (clampedCubicSpline x f s₀ sLast) :=
  ((eq_clampedSlopes_iff hx f (clampedSlopes x f s₀ sLast) s₀ sLast).mpr rfl).1

/-- Left boundary slope evaluation `clampedSlopes x f s₀ sLast 0 = s₀`. -/
@[simp] theorem clampedSlopes_zero {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) : clampedSlopes x f s₀ sLast 0 = s₀ :=
  ((eq_clampedSlopes_iff hx f (clampedSlopes x f s₀ sLast) s₀ sLast).mpr rfl).2.1

/-- Right boundary slope evaluation `clampedSlopes x f s₀ sLast (Fin.last (N + 1)) = sLast`. -/
@[simp] theorem clampedSlopes_last {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    clampedSlopes x f s₀ sLast (Fin.last (N + 1)) = sLast :=
  ((eq_clampedSlopes_iff hx f (clampedSlopes x f s₀ sLast) s₀ sLast).mpr rfl).2.2

/-- Nodal value interpolation `clampedCubicSpline x f s₀ sLast (x i) = f i`. -/
@[simp] theorem clampedCubicSpline_node {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) (i : Fin (N + 2)) :
    clampedCubicSpline x f s₀ sLast (x i) = f i :=
  piecewiseHermite_node hx f (clampedSlopes x f s₀ sLast) i

/-- Left clamped derivative `deriv (clampedCubicSpline x f s₀ sLast) (x 0) = s₀`. -/
@[simp] theorem deriv_clampedCubicSpline_zero {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    deriv (clampedCubicSpline x f s₀ sLast) (x 0) = s₀ := by
  rw [clampedCubicSpline_def, deriv_piecewiseHermite_node hx, clampedSlopes_zero hx]

/-- Right clamped derivative
`deriv (clampedCubicSpline x f s₀ sLast) (x (Fin.last (N + 1))) = sLast`. -/
@[simp] theorem deriv_clampedCubicSpline_last {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    deriv (clampedCubicSpline x f s₀ sLast) (x (Fin.last (N + 1))) = sLast := by
  rw [clampedCubicSpline_def, deriv_piecewiseHermite_node hx, clampedSlopes_last hx]

/-- **Clamped $C^2$ Cubic Spline Slope Unisolvence**: there exists a unique slope tuple `d`
such that `piecewiseHermite x f d` is `ContDiff ℝ 2` with `d 0 = s₀` and
`d (Fin.last (N + 1)) = sLast`. -/
theorem existsUnique_clampedSlopes {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    ∃! d : Fin (N + 2) → ℝ,
      ContDiff ℝ 2 (piecewiseHermite x f d) ∧ d 0 = s₀ ∧ d (Fin.last (N + 1)) = sLast :=
  ⟨clampedSlopes x f s₀ sLast, (eq_clampedSlopes_iff hx f _ s₀ sLast).mpr rfl,
    fun _ hd ↦ (eq_clampedSlopes_iff hx f _ s₀ sLast).mp hd⟩

/-- Additivity of `clampedCubicSpline` in `(f, s₀, sLast)`. -/
theorem clampedCubicSpline_add {N : ℕ} (x f₁ f₂ : Fin (N + 2) → ℝ) (a₀ aL b₀ bL t : ℝ) :
    clampedCubicSpline x (f₁ + f₂) (a₀ + b₀) (aL + bL) t =
      clampedCubicSpline x f₁ a₀ aL t + clampedCubicSpline x f₂ b₀ bL t := by
  have hrhs : clampedSlopeRhs x (f₁ + f₂) (a₀ + b₀) (aL + bL) =
      clampedSlopeRhs x f₁ a₀ aL + clampedSlopeRhs x f₂ b₀ bL := by
    ext r; simp only [clampedSlopeRhs_def, Pi.add_apply]
    split_ifs <;> [rfl; rfl; exact slopeGamma_add _ _ _ _ _ _ _ _]
  rw [clampedCubicSpline_def, clampedSlopes_def, hrhs, Matrix.mulVec_add, piecewiseHermite_add,
    ← clampedSlopes_def, ← clampedSlopes_def, ← clampedCubicSpline_def, ← clampedCubicSpline_def]

/-- Scalar homogeneity of `clampedCubicSpline` in `(f, s₀, sLast)`. -/
theorem clampedCubicSpline_smul {N : ℕ} (x : Fin (N + 2) → ℝ) (c : ℝ)
    (f : Fin (N + 2) → ℝ) (s₀ sLast t : ℝ) :
    clampedCubicSpline x (c • f) (c * s₀) (c * sLast) t =
      c * clampedCubicSpline x f s₀ sLast t := by
  have hrhs : clampedSlopeRhs x (c • f) (c * s₀) (c * sLast) =
      c • clampedSlopeRhs x f s₀ sLast := by
    ext r; simp only [clampedSlopeRhs_def, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> [rfl; rfl; exact slopeGamma_smul _ _ _ _ _ _]
  rw [clampedCubicSpline_def, clampedSlopes_def, hrhs, Matrix.mulVec_smul, piecewiseHermite_smul,
    ← clampedSlopes_def, ← clampedCubicSpline_def]

/-- **Uniqueness of Clamped $C^2$ Cubic Splines on `[x 0, x (Fin.last (N + 1))]`**: every
`ContDiffOn ℝ 2` cellwise-cubic function `g` on `[x 0, x (Fin.last (N + 1))]` coincides on
`[x 0, x (Fin.last (N + 1))]` with `clampedCubicSpline` of its nodal values and endpoint
relative derivatives. -/
theorem eqOn_clampedCubicSpline_of_contDiffOn_two {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc (x 0) (x (Fin.last (N + 1)))))
    (hpoly : ∀ j : Fin (N + 1), ∃ p : Polynomial ℝ, p.natDegree ≤ 3 ∧
      EqOn g (fun t ↦ p.eval t) (Icc (x j.castSucc) (x j.succ))) :
    EqOn g
      (clampedCubicSpline x (fun i ↦ g (x i))
        (derivWithin g (Icc (x 0) (x (Fin.last (N + 1)))) (x 0))
        (derivWithin g (Icc (x 0) (x (Fin.last (N + 1)))) (x (Fin.last (N + 1)))))
      (Icc (x 0) (x (Fin.last (N + 1)))) := by
  let I := Icc (x 0) (x (Fin.last (N + 1)))
  let d : Fin (N + 2) → ℝ := fun i ↦ derivWithin g I (x i)
  have heq : EqOn g (piecewiseHermite x (fun i ↦ g (x i)) d) I :=
    eqOn_piecewiseHermite_of_contDiffOn_one hx (hg.of_le (by norm_num)) hpoly
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hc2 : ContDiff ℝ 2 (piecewiseHermite x (fun i ↦ g (x i)) d) :=
    (contDiff_two_piecewiseHermite_iff_contDiffOn hx).mpr (hg.congr heq.symm)
  have hd : d = clampedSlopes x (fun i ↦ g (x i)) (d 0) (d (Fin.last (N + 1))) :=
    (eq_clampedSlopes_iff hx (fun i ↦ g (x i)) d (d 0) (d (Fin.last (N + 1)))).mp
      ⟨hc2, rfl, rfl⟩
  rw [clampedCubicSpline_def, ← hd]
  exact heq

/-- **Clamped Cubic Polynomial Reproduction**: every real polynomial `p` of `natDegree ≤ 3`
coincides globally on `ℝ` with `clampedCubicSpline` of its nodal values and endpoint slopes. -/
theorem eval_eq_clampedCubicSpline_of_natDegree_le_three {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) (t : ℝ) :
    p.eval t =
      clampedCubicSpline x (fun i ↦ p.eval (x i))
        (p.derivative.eval (x 0)) (p.derivative.eval (x (Fin.last (N + 1)))) t := by
  let d : Fin (N + 2) → ℝ := fun i ↦ p.derivative.eval (x i)
  have hS : piecewiseHermite x (fun i ↦ p.eval (x i)) d = fun s ↦ p.eval s :=
    funext fun s ↦ (eval_eq_piecewiseHermite_of_natDegree_le_three hx hp s).symm
  have hc2 : ContDiff ℝ 2 (piecewiseHermite x (fun i ↦ p.eval (x i)) d) := by
    rw [hS]; simpa [Polynomial.aeval_def] using (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ)
      (n := 2) p)
  have hd : d = clampedSlopes x (fun i ↦ p.eval (x i)) (d 0) (d (Fin.last (N + 1))) :=
    (eq_clampedSlopes_iff hx _ d _ _).mp ⟨hc2, rfl, rfl⟩
  rw [clampedCubicSpline_def, ← hd, hS]

open _root_.CubicSpline (splineDerivs eq_splineDerivs_of_contDiffOn_two) in
/-- Bridge identifying `clampedSlopes` with `_root_.CubicSpline.splineDerivs`. -/
theorem clampedSlopes_eq_splineDerivs {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    clampedSlopes x f s₀ sLast = splineDerivs x f s₀ sLast :=
  eq_splineDerivs_of_contDiffOn_two hx (clampedSlopes_zero hx f s₀ sLast)
    (clampedSlopes_last hx f s₀ sLast)
    (contDiff_two_clampedCubicSpline hx f s₀ sLast).contDiffOn

open _root_.CubicSpline (clampedSpline clampedSpline_def) in
/-- Bridge identifying `clampedCubicSpline` with `_root_.CubicSpline.clampedSpline`. -/
theorem clampedCubicSpline_eq_clampedSpline {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (s₀ sLast : ℝ) :
    clampedCubicSpline x f s₀ sLast = clampedSpline x f s₀ sLast := by
  rw [clampedCubicSpline_def, clampedSpline_def, clampedSlopes_eq_splineDerivs hx]

/-! #### Periodic $C^2$ Cubic Spline System and Unisolvence -/

/-- `(N + 1) × (N + 1)` cyclic slope matrix for periodic $C^2$ cubic splines. -/
@[expose]
def periodicSlopeMatrix {N : ℕ} (x : Fin (N + 2) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    (if j = i then 1 else 0) -
      (if j = periodicNext i then periodicAlpha x i else 0) -
      (if j = periodicPrev i then periodicBeta x i else 0)

theorem periodicSlopeMatrix_def {N : ℕ} (x : Fin (N + 2) → ℝ) :
    periodicSlopeMatrix x = Matrix.of fun i j ↦
      (if j = i then 1 else 0) -
        (if j = periodicNext i then periodicAlpha x i else 0) -
        (if j = periodicPrev i then periodicBeta x i else 0) := rfl

/-- Exact action of `periodicSlopeMatrix x` on any slope vector `v : Fin (N + 1) → ℝ`. -/
theorem periodicSlopeMatrix_mulVec {N : ℕ} (x : Fin (N + 2) → ℝ) (v : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    (periodicSlopeMatrix x *ᵥ v) i =
      v i - periodicAlpha x i * v (periodicNext i) - periodicBeta x i * v (periodicPrev i) := by
  simp [Matrix.mulVec, dotProduct, periodicSlopeMatrix_def, sub_mul, Finset.sum_sub_distrib]

/-- When `N = 0` (`1 × 1` periodic system), `periodicSlopeMatrix x` has row dominance margin
`3 / 2`. -/
theorem rowDomMargin_periodicSlopeMatrix_zero {x : Fin 2 → ℝ} (hx : StrictMono x)
    (i : Fin 1) : (periodicSlopeMatrix x).rowDomMargin i = 3 / 2 := by
  have hi : i = 0 := Fin.eq_zero i
  have hnext : periodicNext i = i := Fin.ext (by simp [periodicNext_def])
  have hprev : periodicPrev i = i := Fin.ext (by simp [periodicPrev_def])
  have hoff : (periodicSlopeMatrix x).offDiagRowSum i = 0 := by
    rw [Matrix.offDiagRowSum_def]
    exact Finset.sum_eq_zero fun j hj ↦ absurd (Fin.ext (by omega) : j = i)
      (Finset.mem_erase.mp hj).1
  have hsum : periodicAlpha x i + periodicBeta x i = -(1 / 2) :=
    slopeAlpha_add_slopeBeta (by
      have h0 : 0 < periodicStepL x i := sub_pos.mpr (hx Fin.castSucc_lt_succ)
      have h1 : 0 < periodicStepR x i := sub_pos.mpr (hx Fin.castSucc_lt_succ)
      linarith)
  have hdiag : periodicSlopeMatrix x i i = 3 / 2 := by
    simp only [periodicSlopeMatrix_def, Matrix.of_apply, hnext, hprev, ↓reduceIte]; linarith
  rw [Matrix.rowDomMargin_def, hoff, hdiag, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  norm_num

private lemma periodicNext_ne_self_of_pos {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    periodicNext i ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [periodicNext_def] at hv
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
  · rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)] at hv; omega
  · simp [heq] at hv; omega

private lemma periodicPrev_ne_self_of_pos {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    periodicPrev i ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [periodicPrev_def] at hv
  rcases eq_or_lt_of_le (Nat.zero_le i.val) with heq | hpos
  · simp [← heq, Nat.mod_eq_of_lt (Nat.lt_succ_self N)] at hv; omega
  · rw [show i.val + N = (i.val - 1) + (N + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- When `0 < N` (`N = 1` or `N ≥ 2`), every row of `periodicSlopeMatrix x` has exact
diagonal-dominance margin `1 / 2`. -/
theorem rowDomMargin_periodicSlopeMatrix_of_pos {N : ℕ} (hN : 0 < N) {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (i : Fin (N + 1)) :
    (periodicSlopeMatrix x).rowDomMargin i = 1 / 2 := by
  have hni : periodicNext i ≠ i := periodicNext_ne_self_of_pos hN i
  have hpi : periodicPrev i ≠ i := periodicPrev_ne_self_of_pos hN i
  have hdiag : periodicSlopeMatrix x i i = 1 := by
    simp [periodicSlopeMatrix_def, hni.symm, hpi.symm]
  rw [Matrix.rowDomMargin_def, hdiag, norm_one]
  have hoff : (periodicSlopeMatrix x).offDiagRowSum i = 1 / 2 := by
    rw [Matrix.offDiagRowSum_def]
    by_cases hnp : periodicNext i = periodicPrev i
    · have hsub : ({periodicNext i} : Finset (Fin (N + 1))) ⊆ Finset.univ.erase i := by
        intro z hz; rw [Finset.mem_singleton.mp hz]; simp [hni]
      rw [← Finset.sum_subset hsub (fun z hz hnot ↦ by
        have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
        have hzn : z ≠ periodicNext i := Finset.mem_singleton.not.mp hnot
        have hzp : z ≠ periodicPrev i := hnp ▸ hzn
        simp [periodicSlopeMatrix_def, hzi, hzn, hzp]), Finset.sum_singleton]
      have hent : periodicSlopeMatrix x i (periodicNext i) =
          -(periodicAlpha x i + periodicBeta x i) := by
        simp [periodicSlopeMatrix_def, hni, ← hnp]; ring
      have hsum : periodicAlpha x i + periodicBeta x i = -(1 / 2) :=
        slopeAlpha_add_slopeBeta (by
          have h0 : 0 < periodicStepL x i := sub_pos.mpr (hx Fin.castSucc_lt_succ)
          have h1 : 0 < periodicStepR x i := sub_pos.mpr (hx Fin.castSucc_lt_succ)
          linarith)
      rw [hent, hsum]; norm_num
    · have hsub : ({periodicNext i, periodicPrev i} : Finset (Fin (N + 1))) ⊆
          Finset.univ.erase i := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [hni, hpi]
      rw [← Finset.sum_subset hsub (fun z hz hnot ↦ by
        have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
        have hzn : z ≠ periodicNext i := fun h ↦ hnot (by simp [h])
        have hzp : z ≠ periodicPrev i := fun h ↦ hnot (by simp [h])
        simp [periodicSlopeMatrix_def, hzi, hzn, hzp]), Finset.sum_pair hnp]
      have h1 : periodicSlopeMatrix x i (periodicNext i) = -periodicAlpha x i := by
        simp [periodicSlopeMatrix_def, hni, hnp]
      have h2 : periodicSlopeMatrix x i (periodicPrev i) = -periodicBeta x i := by
        simp [periodicSlopeMatrix_def, hpi, Ne.symm hnp]
      rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg]
      exact abs_periodicAlpha_add_abs_periodicBeta hx i
  rw [hoff]; norm_num

/-- Every row of `periodicSlopeMatrix x` has diagonal-dominance margin at least `1 / 2`. -/
theorem half_le_rowDomMargin_periodicSlopeMatrix {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (i : Fin (N + 1)) : 1 / 2 ≤ (periodicSlopeMatrix x).rowDomMargin i := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [rowDomMargin_periodicSlopeMatrix_zero hx i]; norm_num
  · rw [rowDomMargin_periodicSlopeMatrix_of_pos hpos hx i]

/-- Strict row diagonal dominance of `periodicSlopeMatrix x` for `StrictMono x`. -/
theorem isStrictlyRowDiagDominant_periodicSlopeMatrix {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) : (periodicSlopeMatrix x).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by norm_num)
    (half_le_rowDomMargin_periodicSlopeMatrix hx)

/-- Invertibility (`IsUnit`) of `periodicSlopeMatrix x` for `StrictMono x`. -/
theorem isUnit_periodicSlopeMatrix {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    IsUnit (periodicSlopeMatrix x) :=
  (isStrictlyRowDiagDominant_periodicSlopeMatrix hx).isUnit

/-- Nonvanishing determinant of `periodicSlopeMatrix x` for `StrictMono x`. -/
theorem det_periodicSlopeMatrix_ne_zero {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x) :
    (periodicSlopeMatrix x).det ≠ 0 :=
  (isStrictlyRowDiagDominant_periodicSlopeMatrix hx).det_ne_zero

/-- Nodal slope vector of the periodic $C^2$ cubic spline, extending
`(periodicSlopeMatrix x)⁻¹ *ᵥ periodicGamma x f` periodically by `d (Fin.last (N + 1)) = d 0`. -/
@[expose]
def periodicSlopes {N : ℕ} (x f : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
  let v := (periodicSlopeMatrix x)⁻¹ *ᵥ periodicGamma x f
  Fin.lastCases (v 0) v

theorem periodicSlopes_def {N : ℕ} (x f : Fin (N + 2) → ℝ) :
    periodicSlopes x f =
      let v := (periodicSlopeMatrix x)⁻¹ *ᵥ periodicGamma x f
      Fin.lastCases (v 0) v := rfl

/-- Periodic $C^2$ cubic spline `piecewiseHermite x f (periodicSlopes x f)`. -/
@[expose]
def periodicCubicSpline {N : ℕ} (x f : Fin (N + 2) → ℝ) : ℝ → ℝ :=
  piecewiseHermite x f (periodicSlopes x f)

theorem periodicCubicSpline_def {N : ℕ} (x f : Fin (N + 2) → ℝ) :
    periodicCubicSpline x f = piecewiseHermite x f (periodicSlopes x f) := rfl

/-- Endpoint slope periodicity `periodicSlopes x f 0 = periodicSlopes x f (Fin.last (N + 1))`. -/
@[simp] theorem periodicSlopes_zero_eq_last {N : ℕ} (x f : Fin (N + 2) → ℝ) :
    periodicSlopes x f 0 = periodicSlopes x f (Fin.last (N + 1)) := by
  have h0 : (0 : Fin (N + 2)) = Fin.castSucc 0 := rfl
  rw [periodicSlopes_def, h0]; dsimp only
  rw [Fin.lastCases_castSucc, Fin.lastCases_last]

private lemma eq_periodicSlopes_iff {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (hf : f 0 = f (Fin.last (N + 1))) :
    (d 0 = d (Fin.last (N + 1)) ∧
      ContDiff ℝ 2 (piecewiseHermite x f d) ∧
      deriv (deriv (piecewiseHermite x f d)) (x 0) =
        deriv (deriv (piecewiseHermite x f d)) (x (Fin.last (N + 1)))) ↔
      d = periodicSlopes x f := by
  have hdet : IsUnit (periodicSlopeMatrix x).det :=
    (periodicSlopeMatrix x).isUnit_iff_isUnit_det.mp (isUnit_periodicSlopeMatrix hx)
  constructor
  · rintro ⟨hd, hc2, hcurv⟩
    have hc0 : deriv (deriv (piecewiseHermite x f d)) (x 0) =
        deriv (deriv (hermiteCell (x 0) (x 1) (f 0) (f 1) (d 0) (d 1))) (x 0) :=
      deriv2_piecewiseHermite_of_mem_Icc hx hc2 0
        ⟨le_rfl, (hx (Fin.zero_lt_one : (0 : Fin (N + 2)) < 1)).le⟩
    have hcN : deriv (deriv (piecewiseHermite x f d)) (x (Fin.last (N + 1))) =
        deriv (deriv (hermiteCell (x (Fin.last N).castSucc) (x (Fin.last N).succ)
          (f (Fin.last N).castSucc) (f (Fin.last N).succ)
          (d (Fin.last N).castSucc) (d (Fin.last N).succ))) (x (Fin.last (N + 1))) := by
      have hmem : x (Fin.last (N + 1)) ∈ Icc (x (Fin.last N).castSucc) (x (Fin.last N).succ) := by
        rw [Fin.succ_last]; exact ⟨(hx Fin.castSucc_lt_succ).le, le_rfl⟩
      exact deriv2_piecewiseHermite_of_mem_Icc hx hc2 (Fin.last N) hmem
    rw [hc0, hcN] at hcurv
    have hsys := (periodic_contDiffOn_two_and_seam_deriv2_iff hx hf hd).mp ⟨hc2.contDiffOn, hcurv⟩
    have hmul : periodicSlopeMatrix x *ᵥ (fun i : Fin (N + 1) ↦ d i.castSucc) =
        periodicGamma x f := funext fun i ↦ by
      rw [periodicSlopeMatrix_mulVec]; exact hsys i
    have hv : (fun i : Fin (N + 1) ↦ d i.castSucc) =
        (periodicSlopeMatrix x)⁻¹ *ᵥ periodicGamma x f := by
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [periodicSlopes_def, ← hv]
    refine funext fun r ↦ Fin.lastCases ?_ (fun i ↦ ?_) r
    · rw [Fin.lastCases_last]; exact hd.symm
    · rw [Fin.lastCases_castSucc]
  · rintro rfl
    have hd : periodicSlopes x f 0 = periodicSlopes x f (Fin.last (N + 1)) :=
      periodicSlopes_zero_eq_last x f
    have hv : (fun i : Fin (N + 1) ↦ periodicSlopes x f i.castSucc) =
        (periodicSlopeMatrix x)⁻¹ *ᵥ periodicGamma x f :=
      funext fun i ↦ by rw [periodicSlopes_def]; dsimp only; rw [Fin.lastCases_castSucc]
    have hmul : periodicSlopeMatrix x *ᵥ (fun i : Fin (N + 1) ↦ periodicSlopes x f i.castSucc) =
        periodicGamma x f := by
      rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hsys : ∀ i : Fin (N + 1),
        periodicSlopes x f i.castSucc -
            periodicAlpha x i * periodicSlopes x f (periodicNext i).castSucc -
            periodicBeta x i * periodicSlopes x f (periodicPrev i).castSucc =
          periodicGamma x f i := fun i ↦ by
      rw [← periodicSlopeMatrix_mulVec x (fun j ↦ periodicSlopes x f j.castSucc) i, hmul]
    obtain ⟨hc2_on, hcurv⟩ := (periodic_contDiffOn_two_and_seam_deriv2_iff hx hf hd).mpr hsys
    have hc2 : ContDiff ℝ 2 (piecewiseHermite x f (periodicSlopes x f)) :=
      (contDiff_two_piecewiseHermite_iff_contDiffOn hx).mpr hc2_on
    have hc0 := deriv2_piecewiseHermite_of_mem_Icc hx hc2 0
      ⟨le_rfl, (hx (Fin.zero_lt_one : (0 : Fin (N + 2)) < 1)).le⟩
    have hcN := deriv2_piecewiseHermite_of_mem_Icc hx hc2 (Fin.last N)
      (by rw [Fin.succ_last]; exact ⟨(hx Fin.castSucc_lt_succ).le, le_rfl⟩)
    exact ⟨hd, hc2, hc0.trans (hcurv.trans hcN.symm)⟩

/-- Global `ContDiff ℝ 2` smoothness of `periodicCubicSpline x f` when
`f 0 = f (Fin.last (N + 1))`. -/
theorem contDiff_two_periodicCubicSpline {N : ℕ} {x f : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (hf : f 0 = f (Fin.last (N + 1))) : ContDiff ℝ 2 (periodicCubicSpline x f) :=
  ((eq_periodicSlopes_iff hx hf).mpr rfl).2.1

/-- Nodal value interpolation `periodicCubicSpline x f (x i) = f i`. -/
@[simp] theorem periodicCubicSpline_node {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) (i : Fin (N + 2)) : periodicCubicSpline x f (x i) = f i :=
  piecewiseHermite_node hx f (periodicSlopes x f) i

/-- Periodic endpoint first-derivative matching for `periodicCubicSpline x f`. -/
theorem deriv_periodicCubicSpline_zero_eq_last {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (f : Fin (N + 2) → ℝ) :
    deriv (periodicCubicSpline x f) (x 0) =
      deriv (periodicCubicSpline x f) (x (Fin.last (N + 1))) := by
  rw [periodicCubicSpline_def, deriv_piecewiseHermite_node hx, deriv_piecewiseHermite_node hx,
    periodicSlopes_zero_eq_last]

/-- Periodic endpoint second-derivative matching for `periodicCubicSpline x f`. -/
theorem deriv2_periodicCubicSpline_zero_eq_last {N : ℕ} {x f : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (hf : f 0 = f (Fin.last (N + 1))) :
    deriv (deriv (periodicCubicSpline x f)) (x 0) =
      deriv (deriv (periodicCubicSpline x f)) (x (Fin.last (N + 1))) :=
  ((eq_periodicSlopes_iff hx hf).mpr rfl).2.2

/-- **Periodic $C^2$ Cubic Spline Slope Unisolvence**: for periodic nodal data
`f 0 = f (Fin.last (N + 1))`, there exists a unique slope tuple `d` with
`d 0 = d (Fin.last (N + 1))` such that `piecewiseHermite x f d` is `ContDiff ℝ 2` and has matching
second derivatives at `x 0` and `x (Fin.last (N + 1))`. -/
theorem existsUnique_periodicSlopes {N : ℕ} {x f : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (hf : f 0 = f (Fin.last (N + 1))) :
    ∃! d : Fin (N + 2) → ℝ,
      d 0 = d (Fin.last (N + 1)) ∧
        ContDiff ℝ 2 (piecewiseHermite x f d) ∧
        deriv (deriv (piecewiseHermite x f d)) (x 0) =
          deriv (deriv (piecewiseHermite x f d)) (x (Fin.last (N + 1))) :=
  ⟨periodicSlopes x f, (eq_periodicSlopes_iff hx hf).mpr rfl,
    fun _ hd ↦ (eq_periodicSlopes_iff hx hf).mp hd⟩

/-- **Uniqueness of Periodic $C^2$ Cubic Splines on `[x 0, x (Fin.last (N + 1))]`**: every
`ContDiffOn ℝ 2` cellwise-cubic function `g` on `I := Set.Icc (x 0) (x (Fin.last (N + 1)))` with
`g (x 0) = g (x (Fin.last (N + 1)))` and matching first and second relative derivatives at `x 0` and
`x (Fin.last (N + 1))` coincides on `I` with `periodicCubicSpline x (fun i ↦ g (x i))`. -/
theorem eqOn_periodicCubicSpline_of_contDiffOn_two {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc (x 0) (x (Fin.last (N + 1)))))
    (hpoly : ∀ j : Fin (N + 1), ∃ p : Polynomial ℝ, p.natDegree ≤ 3 ∧
      EqOn g (fun t ↦ p.eval t) (Icc (x j.castSucc) (x j.succ)))
    (hval : g (x 0) = g (x (Fin.last (N + 1))))
    (hd1 : derivWithin g (Icc (x 0) (x (Fin.last (N + 1)))) (x 0) =
      derivWithin g (Icc (x 0) (x (Fin.last (N + 1)))) (x (Fin.last (N + 1))))
    (hd2 : derivWithin (derivWithin g (Icc (x 0) (x (Fin.last (N + 1)))))
        (Icc (x 0) (x (Fin.last (N + 1)))) (x 0) =
      derivWithin (derivWithin g (Icc (x 0) (x (Fin.last (N + 1)))))
        (Icc (x 0) (x (Fin.last (N + 1)))) (x (Fin.last (N + 1)))) :
    EqOn g (periodicCubicSpline x (fun i ↦ g (x i))) (Icc (x 0) (x (Fin.last (N + 1)))) := by
  let I := Icc (x 0) (x (Fin.last (N + 1)))
  let d : Fin (N + 2) → ℝ := fun i ↦ derivWithin g I (x i)
  let S := piecewiseHermite x (fun i ↦ g (x i)) d
  have heq : EqOn g S I :=
    eqOn_piecewiseHermite_of_contDiffOn_one hx (hg.of_le (by norm_num)) hpoly
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hc2 : ContDiff ℝ 2 S := (contDiff_two_piecewiseHermite_iff_contDiffOn hx).mpr
    (hg.congr heq.symm)
  have hlt : x 0 < x (Fin.last (N + 1)) := hx (Fin.lt_def.mpr (by simp))
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hS_diff1 : Differentiable ℝ S := hc2.differentiable (by norm_num)
  have hS_diff2 : Differentiable ℝ (deriv S) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2.differentiable one_ne_zero
  have hderiv1 : EqOn (derivWithin g I) (deriv S) I := fun t ht ↦ by
    rw [derivWithin_congr heq (heq ht)]
    exact (hS_diff1 t).hasDerivAt.hasDerivWithinAt.derivWithin (hud t ht)
  have h0 : x 0 ∈ I := ⟨le_rfl, hlt.le⟩
  have hL : x (Fin.last (N + 1)) ∈ I := ⟨hlt.le, le_rfl⟩
  have hderiv2_at (t : ℝ) (ht : t ∈ I) :
      derivWithin (derivWithin g I) I t = deriv (deriv S) t := by
    rw [derivWithin_congr hderiv1 (hderiv1 ht)]
    exact (hS_diff2 t).hasDerivAt.hasDerivWithinAt.derivWithin (hud t ht)
  have hdd2 : deriv (deriv S) (x 0) = deriv (deriv S) (x (Fin.last (N + 1))) := by
    rw [← hderiv2_at (x 0) h0, ← hderiv2_at (x (Fin.last (N + 1))) hL]; exact hd2
  have hd : d = periodicSlopes x (fun i ↦ g (x i)) :=
    (eq_periodicSlopes_iff hx hval).mp ⟨hd1, hc2, hdd2⟩
  rw [periodicCubicSpline_def, ← hd]
  exact heq

/-- Constant reproduction by `periodicSlopes`: `periodicSlopes x (fun _ ↦ c) = 0`. -/
@[simp] theorem periodicSlopes_const {N : ℕ} (x : Fin (N + 2) → ℝ) (c : ℝ) :
    periodicSlopes x (fun _ ↦ c) = 0 := by
  have hg : periodicGamma x (fun _ ↦ c) = 0 := funext fun i ↦ periodicGamma_const x c i
  rw [periodicSlopes_def, hg, Matrix.mulVec_zero]
  ext r; refine Fin.lastCases ?_ (fun _ ↦ ?_) r
  · simp
  · simp

/-- **Periodic Constant Reproduction**: `periodicCubicSpline x (fun _ ↦ c) = fun _ ↦ c`. -/
@[simp] theorem periodicCubicSpline_const {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (c : ℝ) : periodicCubicSpline x (fun _ ↦ c) = fun _ ↦ c := by
  ext t
  have hrepro := eval_eq_piecewiseHermite_of_natDegree_le_three hx
    (p := Polynomial.C c) (by simp) t
  simp only [eval_C, derivative_C, eval_zero] at hrepro
  rw [periodicCubicSpline_def, periodicSlopes_const]
  exact hrepro.symm

end PaperLib.CubicSpline
