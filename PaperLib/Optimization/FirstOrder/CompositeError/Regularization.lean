/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.CompositeError.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic Tikhonov Regularization under Relative Gradient Error

Coordinate-free regularization theory on real inner product spaces `E` (with Hilbert completeness
for unique minimizer existence), showing that adding `(μ / 2) * ‖x - x₀‖ ^ 2` converts a convex
`L`-smooth objective with purely relative gradient error `α` into a `μ`-strongly convex
`(L + μ)`-smooth objective whose shifted oracle satisfies the `(α, α * μ * R)`-composite
gradient error condition:

- `PaperLib.Optimization.quadRegObj`, `PaperLib.Optimization.quadRegGrad`: regularized objective
  `f_μ(x) = f x + μ / 2 * ‖x - x₀‖ ^ 2` and shifted gradient/oracle field
  `g_μ(x) = g x + μ • (x - x₀)`.
- Regularity & attainment: `PaperLib.Optimization.hasFDerivAt_quadRegObj`,
  `PaperLib.Optimization.gradient_quadRegObj`, `PaperLib.Optimization.strongConvexOn_quadRegObj`,
  `PaperLib.Optimization.hasQuadSmooth_quadRegObj`,
  `PaperLib.Optimization.existsUnique_isMinOn_quadRegObj`.
- Distance & value comparison bounds: `PaperLib.Optimization.norm_quadRegMin_sub_le` (`R_μ ≤ R`),
  `PaperLib.Optimization.sub_le_quadRegObj_sub_add`
  (`f x - f xStar ≤ f_μ x - f_μ xMuStar + μ / 2 * R ^ 2`),
  `PaperLib.Optimization.norm_sub_le_div_norm_grad_of_strongConvexOn`
  (`‖x - zStar‖ ≤ ‖g x‖ / μ`).
- Composite error preservation: `PaperLib.Optimization.isCompositeGradError_quadRegGrad`.
- Sharpness theorem: `PaperLib.Optimization.not_relative_quadRegGrad_of_nonzero_center`.

## Main definitions

- `PaperLib.Optimization.quadRegObj`: quadratically regularized objective
  `f_μ(x) = f x + μ / 2 * ‖x - x₀‖ ^ 2`.
- `PaperLib.Optimization.quadRegGrad`: shifted gradient/oracle field
  `g_μ(x) = g x + μ • (x - x₀)`.

## Main results

- `PaperLib.Optimization.quadRegObj_def`, `PaperLib.Optimization.quadRegObj_self`,
  `PaperLib.Optimization.quadRegGrad_def`, `PaperLib.Optimization.quadRegGrad_self`.
- `PaperLib.Optimization.hasFDerivAt_quadRegObj`, `PaperLib.Optimization.gradient_quadRegObj`,
  `PaperLib.Optimization.strongConvexOn_quadRegObj`,
  `PaperLib.Optimization.hasQuadSmooth_quadRegObj`,
  `PaperLib.Optimization.existsUnique_isMinOn_quadRegObj`.
- `PaperLib.Optimization.norm_quadRegMin_sub_le`,
  `PaperLib.Optimization.sub_le_quadRegObj_sub_add`,
  `PaperLib.Optimization.norm_sub_le_div_norm_grad_of_strongConvexOn`,
  `PaperLib.Optimization.isCompositeGradError_quadRegGrad`.
- `PaperLib.Optimization.not_relative_quadRegGrad_of_nonzero_center`.

## References

- Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018.
  DOI: `10.1007/978-3-319-91578-4`
- Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004.
  DOI: `10.1007/978-1-4419-8853-9`
- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, 2017. DOI: `10.1007/978-3-319-48311-5`
- Olivier Devolder, François Glineur, and Yurii Nesterov, *First-order methods of smooth convex
  optimization with inexact oracle*, Mathematical Programming (2014).
  DOI: `10.1007/s10107-013-0677-5`
- Mark Schmidt, Nicolas Le Roux, and Francis Bach, *Convergence Rates of Inexact Proximal-Gradient
  Methods for Convex Optimization*, arXiv:1109.2415 (2011).
-/

public section

noncomputable section

open Set TauCeti
open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Quadratically regularized objective and shifted gradient field -/

/-- Quadratically regularized objective `f_μ(x) = f x + μ / 2 * ‖x - x₀‖ ^ 2`. -/
def quadRegObj (μ : ℝ) (x₀ : E) (f : E → ℝ) (x : E) : ℝ :=
  f x + μ / 2 * ‖x - x₀‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.quadRegObj`. -/
theorem quadRegObj_def (μ : ℝ) (x₀ : E) (f : E → ℝ) (x : E) :
    quadRegObj μ x₀ f x = f x + μ / 2 * ‖x - x₀‖ ^ 2 := by
  rfl

/-- Evaluation of `quadRegObj` at the regularization center `x₀`. -/
@[simp, grind =]
theorem quadRegObj_self (μ : ℝ) (x₀ : E) (f : E → ℝ) :
    quadRegObj μ x₀ f x₀ = f x₀ := by
  simp [quadRegObj]

/-- Distance bound for the regularized minimizer (`R_μ ≤ R`):
`‖xMuStar - x₀‖ ≤ ‖xStar - x₀‖` whenever `0 < μ`, `xStar` minimizes `f`, and `xMuStar`
minimizes `quadRegObj μ x₀ f`. -/
theorem norm_quadRegMin_sub_le {μ : ℝ} (hμ : 0 < μ) {x₀ xStar xMuStar : E} {f : E → ℝ}
    (hf_min : IsMinOn f univ xStar) (hreg_min : IsMinOn (quadRegObj μ x₀ f) univ xMuStar) :
    ‖xMuStar - x₀‖ ≤ ‖xStar - x₀‖ := by
  have h1 : f xStar ≤ f xMuStar := hf_min (mem_univ xMuStar)
  have h2 : quadRegObj μ x₀ f xMuStar ≤ quadRegObj μ x₀ f xStar := hreg_min (mem_univ xStar)
  dsimp only [quadRegObj] at h2
  have hsq' : ‖xMuStar - x₀‖ ^ 2 ≤ ‖xStar - x₀‖ ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'

/-- Function-value transfer bound:
`f x - f xStar ≤ quadRegObj μ x₀ f x - quadRegObj μ x₀ f xMuStar + μ / 2 * ‖x₀ - xStar‖ ^ 2`. -/
theorem sub_le_quadRegObj_sub_add {μ : ℝ} (hμ : 0 ≤ μ) {x₀ xStar xMuStar : E} {f : E → ℝ}
    (hreg_min : IsMinOn (quadRegObj μ x₀ f) univ xMuStar) (x : E) :
    f x - f xStar ≤
      quadRegObj μ x₀ f x - quadRegObj μ x₀ f xMuStar + μ / 2 * ‖x₀ - xStar‖ ^ 2 := by
  have h1 : f x ≤ quadRegObj μ x₀ f x := by
    dsimp only [quadRegObj]
    have hnn : 0 ≤ μ / 2 * ‖x - x₀‖ ^ 2 := mul_nonneg (div_nonneg hμ two_pos.le) (sq_nonneg _)
    linarith
  have h2 : quadRegObj μ x₀ f xMuStar ≤ quadRegObj μ x₀ f xStar := hreg_min (mem_univ xStar)
  have h3 : quadRegObj μ x₀ f xStar = f xStar + μ / 2 * ‖x₀ - xStar‖ ^ 2 := by
    rw [quadRegObj_def, norm_sub_rev]
  linarith

/-- Shifted gradient / oracle vector field `g_μ(x) = g x + μ • (x - x₀)`. -/
def quadRegGrad [SMul ℝ E] (μ : ℝ) (x₀ : E) (g : E → E) (x : E) : E :=
  g x + μ • (x - x₀)

/-- Definitional unfolding of `PaperLib.Optimization.quadRegGrad`. -/
theorem quadRegGrad_def [SMul ℝ E] (μ : ℝ) (x₀ : E) (g : E → E) (x : E) :
    quadRegGrad μ x₀ g x = g x + μ • (x - x₀) := by
  rfl

/-- Evaluation of `quadRegGrad` at the regularization center `x₀`. -/
@[simp, grind =]
theorem quadRegGrad_self [NormedSpace ℝ E] (μ : ℝ) (x₀ : E) (g : E → E) :
    quadRegGrad μ x₀ g x₀ = g x₀ := by
  simp [quadRegGrad]

end NormedDefs

section Regularization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `quadRegObj μ x₀ f` at `x`. -/
theorem hasFDerivAt_quadRegObj {μ : ℝ} {x₀ : E} {f : E → ℝ} {gx x : E}
    (hf : HasFDerivAt f (innerSL ℝ gx) x) :
    HasFDerivAt (quadRegObj μ x₀ f) (innerSL ℝ (gx + μ • (x - x₀))) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hnsq := ((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hsub).const_mul (μ / 2)
  refine (hf.add hnsq).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
  rw [real_inner_comm v (x - x₀)]
  ring

/-- Hilbert-space gradient formula
`gradient (quadRegObj μ x₀ f) x = quadRegGrad μ x₀ (gradient f) x`. -/
theorem gradient_quadRegObj [CompleteSpace E] (μ : ℝ) (x₀ : E) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    gradient (quadRegObj μ x₀ f) x = quadRegGrad μ x₀ (gradient f) x := by
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hf.hasGradientAt
  have hreg := hasFDerivAt_quadRegObj (μ := μ) (x₀ := x₀) hfd
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hreg).gradient

/-- Quadratic regularization turns any convex objective (`0 ≤ μ` or arbitrary `μ : ℝ`) into a
`μ`-strongly convex objective on `Set.univ`. -/
theorem strongConvexOn_quadRegObj (μ : ℝ) (x₀ : E) {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) :
    StrongConvexOn univ μ (quadRegObj μ x₀ f) := by
  rw [strongConvexOn_iff_convex]
  have hlin : ConvexOn ℝ univ
      (fun x : E ↦ μ / 2 * ‖x₀‖ ^ 2 + (-(innerSL ℝ (μ • x₀)).toLinearMap) x) :=
    (convexOn_const _ convex_univ).add ((-(innerSL ℝ (μ • x₀)).toLinearMap).convexOn convex_univ)
  have hshift : (fun x : E ↦ quadRegObj μ x₀ f x - μ / 2 * ‖x‖ ^ 2) =
      fun x : E ↦ f x + (μ / 2 * ‖x₀‖ ^ 2 + (-(innerSL ℝ (μ • x₀)).toLinearMap) x) := by
    ext x
    dsimp only [quadRegObj, LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
    rw [norm_sub_sq_real, innerSL_apply_apply, real_inner_smul_left, real_inner_comm]
    ring
  rw [hshift]
  exact hf.add hlin

/-- Quadratic regularization preserves `HasQuadSmooth` with constant `L + μ` (`0 ≤ μ`). -/
theorem hasQuadSmooth_quadRegObj {L μ : ℝ} (hμ : 0 ≤ μ) (x₀ : E) {f : E → ℝ} {g : E → E}
    (hs : HasQuadSmooth L f g) :
    HasQuadSmooth (L + μ) (quadRegObj μ x₀ f) (quadRegGrad μ x₀ g) := by
  refine hasQuadSmooth_iff.mpr ⟨add_pos_of_pos_of_nonneg hs.lip_pos hμ,
    fun x ↦ hasFDerivAt_quadRegObj (hs.hasFDerivAt x), fun x y ↦ ?_⟩
  have hle := hs.apply_le x y
  have hq : ‖y - x₀‖ ^ 2 = ‖x - x₀‖ ^ 2 + 2 * ⟪x - x₀, y - x⟫ + ‖x - y‖ ^ 2 := by
    have hsplit : y - x₀ = (x - x₀) + (y - x) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev x y]
  have hid : quadRegObj μ x₀ f y ≤
      quadRegObj μ x₀ f x + ⟪quadRegGrad μ x₀ g x, y - x⟫ + (L + μ) / 2 * ‖x - y‖ ^ 2 := by
    dsimp only [quadRegObj, quadRegGrad]
    rw [inner_add_left, real_inner_smul_left, hq]
    linarith
  exact hid

/-- Existence and uniqueness of the global minimizer of `quadRegObj μ x₀ f` on any real Hilbert
space `E` when `f` is convex and continuous and `0 < μ`. -/
theorem existsUnique_isMinOn_quadRegObj [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ) (x₀ : E)
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f) :
    ∃! xMuStar : E, IsMinOn (quadRegObj μ x₀ f) univ xMuStar := by
  have hsc : StrongConvexOn univ μ (quadRegObj μ x₀ f) :=
    strongConvexOn_quadRegObj μ x₀ hf
  have hcont_reg : ContinuousOn (quadRegObj μ x₀ f) univ :=
    (hcont.add (continuous_const.mul
      ((continuous_id.sub continuous_const).norm.pow 2))).continuousOn
  obtain ⟨z, ⟨_, hmin⟩, huniq⟩ :=
    PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed
      isClosed_univ ⟨x₀, mem_univ x₀⟩ hμ hsc hcont_reg.lowerSemicontinuousOn
  exact ⟨z, hmin, fun y hy ↦ huniq y ⟨mem_univ y, hy⟩⟩

/-! ### Distance-to-gradient bound and composite-error preservation -/

/-- Strong-convexity distance-to-gradient bound: if `h` is `μ`-strongly convex (`0 < μ`) with
Fréchet derivative `innerSL ℝ (gh x)` and global minimizer `zStar`, then
`‖x - zStar‖ ≤ ‖gh x‖ / μ` for every `x : E`. -/
theorem norm_sub_le_div_norm_grad_of_strongConvexOn {μ : ℝ} (hμ : 0 < μ) {h : E → ℝ}
    {gh : E → E} (hsc : StrongConvexOn univ μ h)
    (hd : ∀ z : E, HasFDerivAt h (innerSL ℝ (gh z)) z) {zStar : E}
    (hmin : IsMinOn h univ zStar) (x : E) :
    ‖x - zStar‖ ≤ ‖gh x‖ / μ := by
  have hloc : IsLocalMin h zStar := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc (hd zStar)
  have hg0 : gh zStar = 0 := innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)
  have hlow := hsc.add_inner_add_half_le_of_hasFDerivAt (hd x) zStar
  have hlow2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hd zStar) x
  rw [hg0, inner_zero_left, add_zero] at hlow2
  rw [← neg_sub x zStar, inner_neg_right, norm_neg] at hlow
  have hquad_pos : μ * ‖x - zStar‖ ^ 2 ≤ ⟪gh x, x - zStar⟫ := by linarith
  have hcs : μ * ‖x - zStar‖ ^ 2 ≤ ‖gh x‖ * ‖x - zStar‖ :=
    hquad_pos.trans (real_inner_le_norm _ _)
  rw [le_div_iff₀ hμ]
  by_cases h0 : x = zStar
  · simp [h0]
  · have hpos : 0 < ‖x - zStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- **Regularization composite-error theorem**: if `f` is convex on `Set.univ` with gradient `g`
and global minimizer `xStar`, `0 < μ`, `xMuStar` minimizes `quadRegObj μ x₀ f`, and `gTilde`
satisfies purely relative error `IsCompositeGradError α 0 g gTilde`, then `quadRegGrad μ x₀ gTilde`
satisfies `IsCompositeGradError α (α * μ * ‖x₀ - xStar‖) (quadRegGrad μ x₀ g)`. -/
theorem isCompositeGradError_quadRegGrad {μ α : ℝ} (hμ : 0 < μ) {x₀ xStar xMuStar : E}
    {f : E → ℝ} {g gTilde : E → E} (hf : ConvexOn ℝ univ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hf_min : IsMinOn f univ xStar) (hreg_min : IsMinOn (quadRegObj μ x₀ f) univ xMuStar)
    (herr : IsCompositeGradError α 0 g gTilde) :
    IsCompositeGradError α (α * μ * ‖x₀ - xStar‖)
      (quadRegGrad μ x₀ g) (quadRegGrad μ x₀ gTilde) := by
  have hR_le : ‖xMuStar - x₀‖ ≤ ‖x₀ - xStar‖ := by
    rw [norm_sub_rev x₀ xStar]
    exact norm_quadRegMin_sub_le hμ hf_min hreg_min
  have hδ_nn : 0 ≤ α * μ * ‖x₀ - xStar‖ :=
    mul_nonneg (mul_nonneg herr.alpha_nonneg hμ.le) (norm_nonneg _)
  refine isCompositeGradError_iff.mpr ⟨herr.alpha_nonneg, herr.alpha_lt_one, hδ_nn, fun x ↦ ?_⟩
  have hsc : StrongConvexOn univ μ (quadRegObj μ x₀ f) :=
    strongConvexOn_quadRegObj μ x₀ hf
  have hd_reg : ∀ z : E, HasFDerivAt (quadRegObj μ x₀ f)
      (innerSL ℝ (quadRegGrad μ x₀ g z)) z := fun z ↦
    hasFDerivAt_quadRegObj (hd z)
  have hloc : IsLocalMin (quadRegObj μ x₀ f) xMuStar :=
    Filter.Eventually.of_forall fun y ↦ hreg_min (mem_univ y)
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc (hd_reg xMuStar)
  have hg0 : quadRegGrad μ x₀ g xMuStar = 0 :=
    innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)
  have hmono : μ * ‖x - xMuStar‖ ^ 2 ≤ ⟪quadRegGrad μ x₀ g x, x - xMuStar⟫ := by
    have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hd_reg x) xMuStar
    have h2 := hsc.add_inner_add_half_le_of_hasFDerivAt (hd_reg xMuStar) x
    rw [hg0, inner_zero_left, add_zero] at h2
    rw [← neg_sub x xMuStar, inner_neg_right, norm_neg] at h1
    linarith
  have hshift_sq : ‖quadRegGrad μ x₀ g x - μ • (x - xMuStar)‖ ^ 2 ≤
      ‖quadRegGrad μ x₀ g x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_right, mul_pow]
    nlinarith
  have hshift : ‖quadRegGrad μ x₀ g x - μ • (x - xMuStar)‖ ≤ ‖quadRegGrad μ x₀ g x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hshift_sq
  have hdecomp : g x = (quadRegGrad μ x₀ g x - μ • (x - xMuStar)) + μ • (x₀ - xMuStar) := by
    dsimp only [quadRegGrad]
    module
  have hgx_le : ‖g x‖ ≤ ‖quadRegGrad μ x₀ g x‖ + μ * ‖xMuStar - x₀‖ := by
    rw [hdecomp]
    calc ‖(quadRegGrad μ x₀ g x - μ • (x - xMuStar)) + μ • (x₀ - xMuStar)‖
        ≤ ‖quadRegGrad μ x₀ g x - μ • (x - xMuStar)‖ + ‖μ • (x₀ - xMuStar)‖ :=
          norm_add_le _ _
      _ ≤ ‖quadRegGrad μ x₀ g x‖ + μ * ‖xMuStar - x₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg hμ.le, norm_sub_rev x₀ xMuStar]
          linarith
  have hsub_eq : quadRegGrad μ x₀ gTilde x - quadRegGrad μ x₀ g x = gTilde x - g x := by
    dsimp only [quadRegGrad]
    abel
  rw [hsub_eq]
  have hrel := herr.bound x
  rw [add_zero] at hrel
  have hmul1 : α * ‖g x‖ ≤ α * (‖quadRegGrad μ x₀ g x‖ + μ * ‖xMuStar - x₀‖) :=
    mul_le_mul_of_nonneg_left hgx_le herr.alpha_nonneg
  have hmul2 : α * μ * ‖xMuStar - x₀‖ ≤ α * μ * ‖x₀ - xStar‖ :=
    mul_le_mul_of_nonneg_left hR_le (mul_nonneg herr.alpha_nonneg hμ.le)
  linarith

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness on any nontrivial real inner product space `E`:
`f x = ‖x‖ ^ 2 / 2`, `x₀ = v ≠ 0`, `μ = 1`, and relative oracle `gTilde x = (1 + α) • x`
(`0 ≤ α < 1`) satisfy all hypotheses of `isCompositeGradError_quadRegGrad`. -/
private theorem exists_quadReg_witness [Nontrivial E] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ (f : E → ℝ) (g gTilde : E → E) (x₀ xStar xMuStar : E),
      ConvexOn ℝ univ f ∧ HasQuadSmooth 1 f g ∧
        IsMinOn f univ xStar ∧ IsMinOn (quadRegObj 1 x₀ f) univ xMuStar ∧
        IsCompositeGradError α 0 g gTilde ∧
        IsCompositeGradError α (α * 1 * ‖x₀ - xStar‖)
          (quadRegGrad 1 x₀ g) (quadRegGrad 1 x₀ gTilde) ∧
        x₀ ≠ xStar := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : E → E := id
  let gTilde : E → E := fun x ↦ (1 + α) • x
  have hconv : ConvexOn ℝ univ f := by
    have hsc : StrongConvexOn univ 1 f := by
      rw [strongConvexOn_iff_convex]
      have h0 : (fun x : E ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext x; dsimp only [f]; ring
      rw [h0]
      exact convexOn_const 0 convex_univ
    exact hsc.convexOn fun _ ↦ by positivity
  have hs : HasQuadSmooth 1 f g :=
    HasQuadSmooth.of_hasLipschitzGrad one_pos hasLipschitzGrad_half_norm_sq
  have hf_min : IsMinOn f univ (0 : E) := fun y _ ↦ by
    dsimp only [f]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact div_nonneg (sq_nonneg _) two_pos.le
  have hreg_min : IsMinOn (quadRegObj 1 v f) univ ((1 / 2 : ℝ) • v) := fun y _ ↦ by
    change f ((1 / 2 : ℝ) • v) + 1 / 2 * ‖(1 / 2 : ℝ) • v - v‖ ^ 2 ≤
      f y + 1 / 2 * ‖y - v‖ ^ 2
    dsimp only [f]
    have hnorm : ‖y‖ ^ 2 + ‖y - v‖ ^ 2 = 2 * ‖y - (1 / 2 : ℝ) • v‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), real_inner_smul_right]
      ring
    have hmin_val : ‖(1 / 2 : ℝ) • v‖ ^ 2 / 2 + 1 / 2 * ‖(1 / 2 : ℝ) • v - v‖ ^ 2 =
        1 / 4 * ‖v‖ ^ 2 := by
      rw [show (1 / 2 : ℝ) • v - v = -((1 / 2 : ℝ) • v) by module, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      ring
    nlinarith [sq_nonneg ‖y - (1 / 2 : ℝ) • v‖]
  have herr : IsCompositeGradError α 0 g gTilde := by
    refine isCompositeGradError_iff.mpr ⟨hα0, hα1, le_rfl, fun x ↦ ?_⟩
    dsimp only [gTilde, g, id]
    rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα0, add_zero]
  refine ⟨f, g, gTilde, v, 0, (1 / 2 : ℝ) • v, hconv, hs, hf_min, hreg_min, herr,
    isCompositeGradError_quadRegGrad one_pos hconv hs.hasFDerivAt hf_min hreg_min herr, hv⟩

/-- Sharpness witness on any nontrivial real inner product space `E`: for `f x = ‖x‖ ^ 2 / 2`,
`x₀ = v ≠ 0`, `μ = 1`, and relative oracle `gTilde x = (1 + α) • x` (`0 < α < 1`), the
regularized oracle `quadRegGrad 1 v gTilde` fails purely relative error `IsCompositeGradError α 0`
at `x = (1 / 2 : ℝ) • v`, showing the additive error term `α * μ * ‖x₀ - xStar‖` is essential. -/
theorem not_relative_quadRegGrad_of_nonzero_center [Nontrivial E] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ (v : E), v ≠ 0 ∧
      IsCompositeGradError α 0 (id : E → E) (fun x ↦ (1 + α) • x) ∧
      ¬ IsCompositeGradError α 0 (quadRegGrad 1 v (id : E → E))
        (quadRegGrad 1 v (fun x ↦ (1 + α) • x)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, hv, isCompositeGradError_iff.mpr ⟨hα0.le, hα1, le_rfl, fun x ↦ ?_⟩, fun hrel ↦ ?_⟩
  · dsimp only [id]
    rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα0.le, add_zero]
  · have hb := hrel.bound ((1 / 2 : ℝ) • v)
    have hgrad0 : quadRegGrad 1 v (id : E → E) ((1 / 2 : ℝ) • v) = 0 := by
      dsimp only [quadRegGrad, id]
      module
    have hsub : quadRegGrad 1 v (fun x ↦ (1 + α) • x) ((1 / 2 : ℝ) • v) = (α / 2) • v := by
      dsimp only [quadRegGrad]
      module
    rw [hgrad0, norm_zero, mul_zero, add_zero, sub_zero, hsub, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hb
    have hpos : 0 < α / 2 * ‖v‖ := mul_pos (half_pos hα0) (norm_pos_iff.mpr hv)
    linarith

end Regularization

end PaperLib.Optimization
