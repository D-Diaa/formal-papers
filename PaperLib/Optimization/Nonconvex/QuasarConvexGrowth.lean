/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quasar-Convexity, Quadratic Growth, and the Polyak–Łojasiewicz Inequality

Coordinate-free foundations on real inner product and normed spaces for three central non-convex
optimization regularity conditions: $\gamma$-quasar-convexity relative to a global minimizer,
single-point $\mu$-quadratic growth, and the global $\mu$-Polyak–Łojasiewicz ($\mathrm{PL}$)
condition.

## Main declarations

* `PaperLib.Optimization.IsQuasarConvexAt`, `PaperLib.Optimization.isQuasarConvexAt_def`,
  `PaperLib.Optimization.isQuasarConvexAt_iff`: $\gamma$-quasar-convexity of `f` with Fréchet
  gradient `gradf` at a global minimizer `xStar` (`0 < γ ≤ 1` and
  `f x + (1 / γ) * ⟪gradf x, xStar - x⟫_ℝ ≤ f xStar`), with inner-product and Cauchy–Schwarz
  suboptimality bounds, global optimality of stationary points, monotonicity in `γ`, and the
  `γ = 1` bridge `PaperLib.Optimization.isQuasarConvexAt_one_of_convexOn_univ` from global
  convexity.
* `PaperLib.Optimization.HasQuadraticGrowthAt`, `PaperLib.Optimization.hasQuadraticGrowthAt_def`,
  `PaperLib.Optimization.hasQuadraticGrowthAt_iff`: single-point $\mu$-quadratic growth
  `μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar` (`0 < μ`), with distance bounds, global-minimizer
  uniqueness, curvature comparison `μ ≤ L` under `TauCeti.HasLipschitzGrad` on nontrivial spaces,
  strong-convexity conversion `PaperLib.Optimization.hasQuadraticGrowthAt_of_strongConvexOn`, and
  coercive attainment of minima on nonempty closed sets in proper spaces
  (`PaperLib.Optimization.HasQuadraticGrowthAt.exists_isMinOn_of_isClosed`) and affine subspaces
  of `EuclideanSpace ℝ (Fin n)`
  (`PaperLib.Optimization.HasQuadraticGrowthAt.exists_isMinOn_affineSubspace`).
* `PaperLib.Optimization.SatisfiesPL`, `PaperLib.Optimization.satisfiesPL_def`,
  `PaperLib.Optimization.satisfiesPL_iff`: the global $\mu$-Polyak–Łojasiewicz condition
  `f x - f xStar ≤ (1 / (2 * μ)) * ‖gradf x‖ ^ 2`, the bridge
  `PaperLib.Optimization.IsQuasarConvexAt.satisfiesPL_of_hasQuadraticGrowthAt` with constant
  `γ ^ 2 * μ / 4`, and the inexact-gradient stopping certificate
  `PaperLib.Optimization.SatisfiesPL.sub_le_of_norm_approx_le`.
* `PaperLib.Optimization.SatisfiesPL.exists_isMinOn_and_half_mul_norm_sub_sq_le`,
  `PaperLib.Optimization.SatisfiesPL.hasQuadraticGrowthAt_of_unique_min`: the
  Karimi–Nutini–Schmidt theorem on proper real inner product spaces proved via discrete
  constant-step gradient trajectories.
* `PaperLib.Optimization.nonconvexQuasarFun`, `PaperLib.Optimization.nonconvexQuasarGrad`,
  `PaperLib.Optimization.not_convexOn_nonconvexQuasarFun`,
  `PaperLib.Optimization.hasLipschitzGrad_nonconvexQuasarFun`,
  `PaperLib.Optimization.isQuasarConvexAt_nonconvexQuasarFun`,
  `PaperLib.Optimization.hasQuadraticGrowthAt_nonconvexQuasarFun`,
  `PaperLib.Optimization.satisfiesPL_nonconvexQuasarFun`,
  `PaperLib.Optimization.not_hasQuadraticGrowthAt_fst_sq_half`: explicit two-dimensional
  non-convex realization and uniqueness-sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Quasar-convexity at a global minimizer -/

section QuasarConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `γ`-quasar-convexity of `f : E → ℝ` with Fréchet gradient field `gradf : E → E` relative to a
global minimizer `xStar : E`: `0 < γ ≤ 1`, `xStar` minimizes `f` globally on `Set.univ`, `f` has
Fréchet derivative `innerSL ℝ (gradf x)` at every `x`, and
`f x + (1 / γ) * ⟪gradf x, xStar - x⟫_ℝ ≤ f xStar` for all `x : E`. -/
@[expose]
def IsQuasarConvexAt (γ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ IsMinOn f Set.univ xStar ∧
    (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
    ∀ x : E, f x + (1 / γ) * ⟪gradf x, xStar - x⟫_ℝ ≤ f xStar

/-- Definitional unfolding of `PaperLib.Optimization.IsQuasarConvexAt`. -/
theorem isQuasarConvexAt_def (γ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) :
    IsQuasarConvexAt γ f gradf xStar =
      (0 < γ ∧ γ ≤ 1 ∧ IsMinOn f Set.univ xStar ∧
        (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        ∀ x : E, f x + (1 / γ) * ⟪gradf x, xStar - x⟫_ℝ ≤ f xStar) := rfl

/-- Characterization of `PaperLib.Optimization.IsQuasarConvexAt`. -/
@[grind =]
theorem isQuasarConvexAt_iff {γ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E} :
    IsQuasarConvexAt γ f gradf xStar ↔
      0 < γ ∧ γ ≤ 1 ∧ IsMinOn f Set.univ xStar ∧
        (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        ∀ x : E, f x + (1 / γ) * ⟪gradf x, xStar - x⟫_ℝ ≤ f xStar := Iff.rfl

namespace IsQuasarConvexAt

variable {γ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}

/-- Positivity `0 < γ` of the quasar-convexity parameter. -/
theorem gamma_pos (h : IsQuasarConvexAt γ f gradf xStar) : 0 < γ := h.1

/-- Upper bound `γ ≤ 1` on the quasar-convexity parameter. -/
theorem gamma_le_one (h : IsQuasarConvexAt γ f gradf xStar) : γ ≤ 1 := h.2.1

/-- The reference point `xStar` is a global minimizer of `f` on `Set.univ`. -/
theorem isMinOn (h : IsQuasarConvexAt γ f gradf xStar) : IsMinOn f Set.univ xStar := h.2.2.1

/-- Global optimality inequality `f xStar ≤ f x` for every `x : E`. -/
theorem apply_xStar_le (h : IsQuasarConvexAt γ f gradf xStar) (x : E) : f xStar ≤ f x :=
  h.isMinOn (mem_univ x)

/-- Nonnegativity `0 ≤ f x - f xStar` of the optimality gap at every `x : E`. -/
theorem sub_nonneg (h : IsQuasarConvexAt γ f gradf xStar) (x : E) : 0 ≤ f x - f xStar :=
  _root_.sub_nonneg.2 (h.apply_xStar_le x)

/-- Fréchet differentiability of `f` with gradient `gradf x` at every `x : E`. -/
theorem hasFDerivAt (h : IsQuasarConvexAt γ f gradf xStar) (x : E) :
    HasFDerivAt f (innerSL ℝ (gradf x)) x := h.2.2.2.1 x

/-- Defining linear underestimation inequality
`f x + (1 / γ) * ⟪gradf x, xStar - x⟫_ℝ ≤ f xStar`. -/
theorem add_div_inner_le (h : IsQuasarConvexAt γ f gradf xStar) (x : E) :
    f x + (1 / γ) * ⟪gradf x, xStar - x⟫_ℝ ≤ f xStar := h.2.2.2.2 x

/-- Suboptimality upper bound `f x - f xStar ≤ (1 / γ) * ⟪gradf x, x - xStar⟫_ℝ`. -/
theorem sub_le_div_inner (h : IsQuasarConvexAt γ f gradf xStar) (x : E) :
    f x - f xStar ≤ (1 / γ) * ⟪gradf x, x - xStar⟫_ℝ := by
  have h1 := h.add_div_inner_le x
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, mul_neg] at h1
  linarith

/-- Scaled inner-product lower bound `γ * (f x - f xStar) ≤ ⟪gradf x, x - xStar⟫_ℝ`. -/
theorem mul_sub_le_inner (h : IsQuasarConvexAt γ f gradf xStar) (x : E) :
    γ * (f x - f xStar) ≤ ⟪gradf x, x - xStar⟫_ℝ := by
  have hpos := h.gamma_pos
  have hle := mul_le_mul_of_nonneg_left (h.sub_le_div_inner x) hpos.le
  rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at hle

/-- Cauchy–Schwarz suboptimality bound `f x - f xStar ≤ (1 / γ) * ‖gradf x‖ * ‖x - xStar‖`. -/
theorem sub_le_div_mul_norm (h : IsQuasarConvexAt γ f gradf xStar) (x : E) :
    f x - f xStar ≤ (1 / γ) * ‖gradf x‖ * ‖x - xStar‖ := by
  calc f x - f xStar ≤ (1 / γ) * ⟪gradf x, x - xStar⟫_ℝ := h.sub_le_div_inner x
    _ ≤ (1 / γ) * (‖gradf x‖ * ‖x - xStar‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (one_div_nonneg.2 h.gamma_pos.le)
    _ = (1 / γ) * ‖gradf x‖ * ‖x - xStar‖ := (mul_assoc _ _ _).symm

/-- Every stationary point (`gradf x = 0`) of a `γ`-quasar-convex function attains `f xStar`. -/
theorem apply_eq_of_grad_eq_zero (h : IsQuasarConvexAt γ f gradf xStar) {x : E}
    (hg : gradf x = 0) : f x = f xStar := by
  have h1 := h.sub_le_div_inner x
  rw [hg, inner_zero_left, mul_zero] at h1
  linarith [h.apply_xStar_le x]

/-- Every stationary point (`gradf x = 0`) of a `γ`-quasar-convex function is a global minimizer on
`Set.univ`. -/
theorem isMinOn_of_grad_eq_zero (h : IsQuasarConvexAt γ f gradf xStar) {x : E}
    (hg : gradf x = 0) : IsMinOn f Set.univ x := by
  intro y hy
  change f x ≤ f y
  rw [h.apply_eq_of_grad_eq_zero hg]
  exact h.isMinOn hy

/-- Downward monotonicity of `IsQuasarConvexAt` in `γ`: `0 < γ' ≤ γ` preserves quasar-convexity at
`xStar`. -/
theorem mono_gamma {γ' : ℝ} (h : IsQuasarConvexAt γ f gradf xStar) (hpos : 0 < γ')
    (hle : γ' ≤ γ) : IsQuasarConvexAt γ' f gradf xStar := by
  refine ⟨hpos, hle.trans h.gamma_le_one, h.isMinOn, h.hasFDerivAt, fun x ↦ ?_⟩
  have hinn : 0 ≤ ⟪gradf x, x - xStar⟫_ℝ :=
    (mul_nonneg h.gamma_pos.le (h.sub_nonneg x)).trans (h.mul_sub_le_inner x)
  have hbound : f x - f xStar ≤ (1 / γ') * ⟪gradf x, x - xStar⟫_ℝ :=
    (h.sub_le_div_inner x).trans
      (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hpos hle) hinn)
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, mul_neg]
  linarith

end IsQuasarConvexAt

/-- Every globally convex Fréchet differentiable function is `1`-quasar-convex at any global
minimizer. -/
theorem isQuasarConvexAt_one_of_convexOn_univ {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ xStar)
    (hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsQuasarConvexAt 1 f gradf xStar :=
  ⟨zero_lt_one, le_rfl, hmin, hderiv, fun x ↦ by
    simpa using hconv.add_inner_le_of_hasFDerivAt (hderiv x) xStar⟩

end QuasarConvex

/-! ### 2. Single-point quadratic growth and coercive attainment -/

section QuadraticGrowth

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Single-point `μ`-quadratic growth of `f : E → ℝ` at `xStar : E`: `0 < μ` and
`μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar` for all `x : E`. -/
@[expose]
def HasQuadraticGrowthAt (μ : ℝ) (f : E → ℝ) (xStar : E) : Prop :=
  0 < μ ∧ ∀ x : E, μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar

/-- Definitional unfolding of `PaperLib.Optimization.HasQuadraticGrowthAt`. -/
theorem hasQuadraticGrowthAt_def (μ : ℝ) (f : E → ℝ) (xStar : E) :
    HasQuadraticGrowthAt μ f xStar =
      (0 < μ ∧ ∀ x : E, μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar) := rfl

/-- Characterization of `PaperLib.Optimization.HasQuadraticGrowthAt`. -/
@[grind =]
theorem hasQuadraticGrowthAt_iff {μ : ℝ} {f : E → ℝ} {xStar : E} :
    HasQuadraticGrowthAt μ f xStar ↔
      0 < μ ∧ ∀ x : E, μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := Iff.rfl

end Seminormed

namespace HasQuadraticGrowthAt

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] {μ : ℝ} {f : E → ℝ} {xStar : E}

/-- Positivity `0 < μ` of the quadratic-growth constant. -/
theorem pos (h : HasQuadraticGrowthAt μ f xStar) : 0 < μ := h.1

/-- Defining quadratic lower bound `μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar`. -/
theorem half_mul_norm_sub_sq_le (h : HasQuadraticGrowthAt μ f xStar) (x : E) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := h.2 x

/-- Distance-to-minimizer bound `‖x - xStar‖ ≤ Real.sqrt (2 * (f x - f xStar) / μ)`. -/
theorem norm_sub_le_sqrt (h : HasQuadraticGrowthAt μ f xStar) (x : E) :
    ‖x - xStar‖ ≤ Real.sqrt (2 * (f x - f xStar) / μ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ h.pos]
  linarith [h.half_mul_norm_sub_sq_le x]

/-- Under single-point quadratic growth, `xStar` is a global minimizer of `f` on `Set.univ`. -/
theorem isMinOn (h : HasQuadraticGrowthAt μ f xStar) : IsMinOn f Set.univ xStar := by
  intro x _
  change f xStar ≤ f x
  have hpos := h.pos
  have hnn : 0 ≤ μ / 2 * ‖x - xStar‖ ^ 2 := by positivity
  linarith [h.half_mul_norm_sub_sq_le x]

/-- Monotonicity of `HasQuadraticGrowthAt` in `μ`: `0 < μ' ≤ μ` preserves quadratic growth. -/
theorem mono {μ' : ℝ} (h : HasQuadraticGrowthAt μ f xStar) (hpos : 0 < μ') (hle : μ' ≤ μ) :
    HasQuadraticGrowthAt μ' f xStar :=
  ⟨hpos, fun x ↦ (by gcongr : μ' / 2 * ‖x - xStar‖ ^ 2 ≤ μ / 2 * ‖x - xStar‖ ^ 2).trans
    (h.half_mul_norm_sub_sq_le x)⟩

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] {μ : ℝ} {f : E → ℝ} {xStar : E}

/-- On a normed additive group, single-point quadratic growth forces `f x = f xStar ↔ x = xStar`. -/
theorem eq_iff_apply_eq (h : HasQuadraticGrowthAt μ f xStar) {x : E} :
    f x = f xStar ↔ x = xStar := by
  refine ⟨fun hfx ↦ ?_, fun hx ↦ hx ▸ rfl⟩
  have hle := h.half_mul_norm_sub_sq_le x
  rw [hfx, sub_self] at hle
  have hsq : ‖x - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (half_pos h.pos)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

/-- Under single-point quadratic growth on a normed additive group, `xStar` is the unique global
minimizer of `f` on `Set.univ`. -/
theorem unique_isMinOn (h : HasQuadraticGrowthAt μ f xStar) {y : E} (hy : IsMinOn f Set.univ y) :
    y = xStar :=
  h.eq_iff_apply_eq.1 (le_antisymm (hy (mem_univ xStar)) (h.isMinOn (mem_univ y)))

end Normed

section InnerProductNontrivial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- On a nontrivial real inner product space, the quadratic-growth constant `μ` cannot exceed the
gradient Lipschitz constant `L`. -/
theorem le_of_hasLipschitzGrad {μ L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hqg : HasQuadraticGrowthAt μ f xStar) (hsmooth : TauCeti.HasLipschitzGrad L f gradf) :
    μ ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne xStar
  have hlow := hqg.half_mul_norm_sub_sq_le v
  have hupp := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hqg.isMinOn v
  have hv2 : 0 < ‖v - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hv))
  nlinarith

end InnerProductNontrivial

section Proper

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- Coercive Weierstrass attainment: on a proper normed additive group, any function `f` with
single-point quadratic growth attains its global minimum on every nonempty closed subset `S` on
which `f` is continuous. -/
theorem exists_isMinOn_of_isClosed {μ : ℝ} {f : E → ℝ} {xStar : E} {S : Set E}
    (hqg : HasQuadraticGrowthAt μ f xStar) (hcont : ContinuousOn f S) (hclosed : IsClosed S)
    (hne : S.Nonempty) : ∃ xHat ∈ S, IsMinOn f S xHat := by
  obtain ⟨x₀, hx₀⟩ := hne
  let R : ℝ := Real.sqrt (2 * (f x₀ - f xStar) / μ)
  let K : Set E := S ∩ closedBall xStar R
  have hx₀K : x₀ ∈ K := ⟨hx₀, mem_closedBall_iff_norm.2 (hqg.norm_sub_le_sqrt x₀)⟩
  obtain ⟨xHat, hxHatK, hminK⟩ := ((isCompact_closedBall xStar R).inter_left hclosed).exists_isMinOn
    ⟨x₀, hx₀K⟩ (hcont.mono inter_subset_left)
  refine ⟨xHat, hxHatK.1, fun y hy ↦ ?_⟩
  by_cases hfy : f y ≤ f x₀
  · have hyR : ‖y - xStar‖ ≤ R := (hqg.norm_sub_le_sqrt y).trans
      (Real.sqrt_le_sqrt (by have := hqg.pos; gcongr))
    exact hminK ⟨hy, mem_closedBall_iff_norm.2 hyR⟩
  · exact (hminK hx₀K).trans (not_le.1 hfy).le

end Proper

section AffineSubspace

/-- Every continuous function on `EuclideanSpace ℝ (Fin n)` with single-point quadratic growth
attains its minimum on any affine subspace `(fun v ↦ x₀ + v) '' V`. -/
theorem exists_isMinOn_affineSubspace {n : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hqg : HasQuadraticGrowthAt μ f xStar) (hcont : Continuous f)
    (x₀ : EuclideanSpace ℝ (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ xHat ∈ (fun v ↦ x₀ + v) '' (V : Set (EuclideanSpace ℝ (Fin n))),
      IsMinOn f ((fun v ↦ x₀ + v) '' (V : Set (EuclideanSpace ℝ (Fin n)))) xHat := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun v ↦ x₀ + v) '' (V : Set (EuclideanSpace ℝ (Fin n)))
  have hSeq : S = (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀) ⁻¹'
      (V : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    simp only [S, mem_image, SetLike.mem_coe, mem_preimage]
    exact ⟨fun ⟨v, hv, hvy⟩ ↦ by rwa [← hvy, add_sub_cancel_left],
      fun hy ↦ ⟨y - x₀, hy, add_sub_cancel x₀ y⟩⟩
  have hclosed : IsClosed S := by
    rw [hSeq]
    exact V.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  exact hqg.exists_isMinOn_of_isClosed hcont.continuousOn hclosed ⟨x₀, 0, V.zero_mem, add_zero x₀⟩

end AffineSubspace

end HasQuadraticGrowthAt

/-- Every `μ`-strongly convex function (`0 < μ`) on a real inner product space satisfies
single-point `μ`-quadratic growth at any global minimizer `xStar`. -/
theorem hasQuadraticGrowthAt_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {f : E → ℝ} {xStar : E}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f) (hmin : IsMinOn f Set.univ xStar) :
    HasQuadraticGrowthAt μ f xStar :=
  ⟨hμ, hconv.half_mul_norm_sub_sq_le_of_isMin hmin⟩

end QuadraticGrowth

/-! ### 3. The Polyak–Łojasiewicz inequality and inexact-gradient stopping -/

section PolyakLojasiewicz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global `μ`-Polyak–Łojasiewicz (`PL`) condition for `f : E → ℝ` with Fréchet gradient field
`gradf : E → E` and reference global minimizer `xStar : E`: `0 < μ`, `xStar` minimizes `f` globally
on `Set.univ`, `f` has Fréchet derivative `innerSL ℝ (gradf x)` at every `x`, and
`f x - f xStar ≤ (1 / (2 * μ)) * ‖gradf x‖ ^ 2` for all `x : E`. -/
@[expose]
def SatisfiesPL (μ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) : Prop :=
  0 < μ ∧ IsMinOn f Set.univ xStar ∧
    (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
    ∀ x : E, f x - f xStar ≤ (1 / (2 * μ)) * ‖gradf x‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.SatisfiesPL`. -/
theorem satisfiesPL_def (μ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) :
    SatisfiesPL μ f gradf xStar =
      (0 < μ ∧ IsMinOn f Set.univ xStar ∧
        (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        ∀ x : E, f x - f xStar ≤ (1 / (2 * μ)) * ‖gradf x‖ ^ 2) := rfl

/-- Characterization of `PaperLib.Optimization.SatisfiesPL`. -/
@[grind =]
theorem satisfiesPL_iff {μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E} :
    SatisfiesPL μ f gradf xStar ↔
      0 < μ ∧ IsMinOn f Set.univ xStar ∧
        (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        ∀ x : E, f x - f xStar ≤ (1 / (2 * μ)) * ‖gradf x‖ ^ 2 := Iff.rfl

namespace SatisfiesPL

variable {μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}

/-- Positivity `0 < μ` of the Polyak–Łojasiewicz constant. -/
theorem pos (h : SatisfiesPL μ f gradf xStar) : 0 < μ := h.1

/-- Global optimality of the reference minimizer `xStar` on `Set.univ`. -/
theorem isMinOn (h : SatisfiesPL μ f gradf xStar) : IsMinOn f Set.univ xStar := h.2.1

/-- Global optimality inequality `f xStar ≤ f x` for every `x : E`. -/
theorem apply_xStar_le (h : SatisfiesPL μ f gradf xStar) (x : E) : f xStar ≤ f x :=
  h.isMinOn (mem_univ x)

/-- Nonnegativity `0 ≤ f x - f xStar` of the optimality gap at every `x : E`. -/
theorem sub_nonneg (h : SatisfiesPL μ f gradf xStar) (x : E) : 0 ≤ f x - f xStar :=
  _root_.sub_nonneg.2 (h.apply_xStar_le x)

/-- Fréchet differentiability of `f` with gradient `gradf x` at every `x : E`. -/
theorem hasFDerivAt (h : SatisfiesPL μ f gradf xStar) (x : E) :
    HasFDerivAt f (innerSL ℝ (gradf x)) x := h.2.2.1 x

/-- Defining Polyak–Łojasiewicz suboptimality bound
`f x - f xStar ≤ (1 / (2 * μ)) * ‖gradf x‖ ^ 2`. -/
theorem sub_le (h : SatisfiesPL μ f gradf xStar) (x : E) :
    f x - f xStar ≤ (1 / (2 * μ)) * ‖gradf x‖ ^ 2 := h.2.2.2 x

/-- Every stationary point (`gradf x = 0`) under `SatisfiesPL` attains `f xStar`. -/
theorem apply_eq_of_grad_eq_zero (h : SatisfiesPL μ f gradf xStar) {x : E} (hg : gradf x = 0) :
    f x = f xStar := by
  have hle := h.sub_le x
  rw [hg, norm_zero, sq, mul_zero, mul_zero] at hle
  linarith [h.apply_xStar_le x]

/-- Downward monotonicity of `SatisfiesPL` in `μ`: `0 < μ' ≤ μ` preserves the `PL` inequality. -/
theorem mono {μ' : ℝ} (h : SatisfiesPL μ f gradf xStar) (hpos : 0 < μ') (hle : μ' ≤ μ) :
    SatisfiesPL μ' f gradf xStar := by
  refine ⟨hpos, h.isMinOn, h.hasFDerivAt, fun x ↦ ?_⟩
  have hdiv : 1 / (2 * μ) ≤ 1 / (2 * μ') :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (h.sub_le x).trans (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _))

/-- Inexact-gradient stopping certificate under `SatisfiesPL`: if an approximate gradient `gx` at
`x` satisfies `‖gx - gradf x‖ ≤ δ₁` and `‖gx‖ ≤ c * δ₁` (`0 ≤ δ₁`, `0 ≤ c`), then
`f x - f xStar ≤ (c + 1) ^ 2 / (2 * μ) * δ₁ ^ 2`. -/
theorem sub_le_of_norm_approx_le {x gx : E} {δ₁ c : ℝ} (h : SatisfiesPL μ f gradf xStar)
    (hδ : 0 ≤ δ₁) (hc : 0 ≤ c) (herr : ‖gx - gradf x‖ ≤ δ₁) (hgx : ‖gx‖ ≤ c * δ₁) :
    f x - f xStar ≤ (c + 1) ^ 2 / (2 * μ) * δ₁ ^ 2 := by
  have hgrad : ‖gradf x‖ ≤ (c + 1) * δ₁ := by
    calc ‖gradf x‖ = ‖(gradf x - gx) + gx‖ := by rw [sub_add_cancel]
      _ ≤ ‖gradf x - gx‖ + ‖gx‖ := norm_add_le _ _
      _ = ‖gx - gradf x‖ + ‖gx‖ := by rw [norm_sub_rev]
      _ ≤ δ₁ + c * δ₁ := add_le_add herr hgx
      _ = (c + 1) * δ₁ := by ring
  have hsq : ‖gradf x‖ ^ 2 ≤ ((c + 1) * δ₁) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by linarith [hc]) hδ)]
    exact hgrad
  have hpos : 0 ≤ 1 / (2 * μ) := by have := h.pos; positivity
  calc f x - f xStar ≤ (1 / (2 * μ)) * ‖gradf x‖ ^ 2 := h.sub_le x
    _ ≤ (1 / (2 * μ)) * ((c + 1) * δ₁) ^ 2 := mul_le_mul_of_nonneg_left hsq hpos
    _ = (c + 1) ^ 2 / (2 * μ) * δ₁ ^ 2 := by ring

end SatisfiesPL

namespace IsQuasarConvexAt

/-- Suboptimality bound `f x - f xStar ≤ 2 / (γ ^ 2 * μ) * ‖gradf x‖ ^ 2` combining
`γ`-quasar-convexity and single-point `μ`-quadratic growth at `xStar`. -/
theorem sub_le_two_div_mul_norm_grad_sq {γ μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hqc : IsQuasarConvexAt γ f gradf xStar) (hqg : HasQuadraticGrowthAt μ f xStar) (x : E) :
    f x - f xStar ≤ 2 / (γ ^ 2 * μ) * ‖gradf x‖ ^ 2 := by
  have hγ := hqc.gamma_pos
  have hμ := hqg.pos
  have hΔ : 0 ≤ f x - f xStar := hqc.sub_nonneg x
  rcases hΔ.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hsq1 : (f x - f xStar) ^ 2 ≤ ((1 / γ) * ‖gradf x‖ * ‖x - xStar‖) ^ 2 :=
      pow_le_pow_left₀ hΔ (hqc.sub_le_div_mul_norm x) 2
    have hqg_sq : ‖x - xStar‖ ^ 2 ≤ 2 / μ * (f x - f xStar) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      linarith [hqg.half_mul_norm_sub_sq_le x]
    have hsq2 : ((1 / γ) * ‖gradf x‖ * ‖x - xStar‖) ^ 2 ≤
        2 / (γ ^ 2 * μ) * ‖gradf x‖ ^ 2 * (f x - f xStar) := by
      calc ((1 / γ) * ‖gradf x‖ * ‖x - xStar‖) ^ 2
          = (1 / γ ^ 2) * ‖gradf x‖ ^ 2 * ‖x - xStar‖ ^ 2 := by ring
        _ ≤ (1 / γ ^ 2) * ‖gradf x‖ ^ 2 * (2 / μ * (f x - f xStar)) :=
            mul_le_mul_of_nonneg_left hqg_sq (by positivity)
        _ = 2 / (γ ^ 2 * μ) * ‖gradf x‖ ^ 2 * (f x - f xStar) := by ring
    exact le_of_mul_le_mul_right (by simpa only [sq] using hsq1.trans hsq2) hpos

/-- Every `γ`-quasar-convex function satisfying single-point `μ`-quadratic growth at `xStar`
satisfies the global Polyak–Łojasiewicz inequality at `xStar` with constant `γ ^ 2 * μ / 4`. -/
theorem satisfiesPL_of_hasQuadraticGrowthAt {γ μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hqc : IsQuasarConvexAt γ f gradf xStar) (hqg : HasQuadraticGrowthAt μ f xStar) :
    SatisfiesPL (γ ^ 2 * μ / 4) f gradf xStar := by
  have hγ := hqc.gamma_pos
  have hμ := hqg.pos
  refine ⟨by positivity, hqc.isMinOn, hqc.hasFDerivAt, fun x ↦ ?_⟩
  have hconst : 1 / (2 * (γ ^ 2 * μ / 4)) = 2 / (γ ^ 2 * μ) := by ring
  rw [hconst]
  exact hqc.sub_le_two_div_mul_norm_grad_sq hqg x

end IsQuasarConvexAt

end PolyakLojasiewicz

/-! ### 4. Karimi–Nutini–Schmidt theorem via discrete gradient trajectories -/

section KarimiNutiniSchmidt

private lemma pl_gd_trajectory_converges {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L μ η : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hPL : SatisfiesPL μ f gradf xStar) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hL : 0 < L) (hη_pos : 0 < η) (hη_lt : η < min (1 / L) (1 / (2 * μ))) (x : E) :
    ∃ zEta : E, f zEta = f xStar ∧
      (1 - L * η / 2) * Real.sqrt (μ / 2) * ‖x - zEta‖ ≤ Real.sqrt (f x - f xStar) := by
  have hμ : 0 < μ := hPL.pos
  have hηL : η < 1 / L := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hημ : η < 1 / (2 * μ) := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hLη : L * η < 1 := by simpa [mul_comm] using (lt_div_iff₀ hL).1 hηL
  have hμη : μ * η < 1 / 2 := by
    have h2 : 2 * μ * η < 1 := by
      simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < 2 * μ)).1 hημ
    linarith
  have hfac_half : 1 / 2 < 1 - L * η / 2 := by linarith
  have hfac_pos : 0 < 1 - L * η / 2 := by linarith
  let z : ℕ → E := fun k ↦ (fun y ↦ y - η • gradf y)^[k] x
  have hz0 : z 0 = x := rfl
  have hz_succ : ∀ k : ℕ, z (k + 1) = z k - η • gradf (z k) := fun k ↦
    Function.iterate_succ_apply' (fun y ↦ y - η • gradf y) k x
  let u : ℕ → ℝ := fun k ↦ f (z k) - f xStar
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦ hPL.sub_nonneg (z k)
  have hdesc : ∀ k : ℕ, η * (1 - L * η / 2) * ‖gradf (z k)‖ ^ 2 ≤ u k - u (k + 1) := by
    intro k
    have hle := hsmooth.apply_le_add_inner_add_div_norm_sq (z k) (z (k + 1))
    have hdiff : z (k + 1) - z k = -(η • gradf (z k)) := by rw [hz_succ]; abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg hη_pos.le] at hle
    dsimp only [u]; nlinarith
  have hu_geom : ∀ k : ℕ, u (k + 1) ≤ (1 - μ * η) * u k := by
    intro k
    have h2μu : 2 * μ * u k ≤ ‖gradf (z k)‖ ^ 2 := by
      have h2μ : 0 < 2 * μ := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hPL.sub_le (z k)) h2μ.le
      rwa [← mul_assoc, mul_one_div_cancel h2μ.ne', one_mul] at hmul
    have h1 : μ * η * u k ≤ η * (1 - L * η / 2) * (2 * μ * u k) := by
      have hnn : 0 ≤ η * (2 * μ * u k) := by have := hu_nonneg k; positivity
      nlinarith
    have h2 : η * (1 - L * η / 2) * (2 * μ * u k) ≤ η * (1 - L * η / 2) * ‖gradf (z k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h2μu (by positivity)
    linarith [hdesc k]
  have hu_pow : ∀ k : ℕ, u k ≤ (1 - μ * η) ^ k * u 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc u (k + 1) ≤ (1 - μ * η) * u k := hu_geom k
        _ ≤ (1 - μ * η) * ((1 - μ * η) ^ k * u 0) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - μ * η) ^ (k + 1) * u 0 := by rw [pow_succ', mul_assoc]
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun k : ℕ ↦ (1 - μ * η) ^ k * u 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by nlinarith)).mul_const
        (u 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0 hu_nonneg hu_pow
  let α : ℝ := (1 - L * η / 2) * Real.sqrt (μ / 2)
  have hα_pos : 0 < α := mul_pos hfac_pos (Real.sqrt_pos.2 (half_pos hμ))
  have hkl : ∀ k : ℕ, α * ‖z (k + 1) - z k‖ ≤ Real.sqrt (u k) - Real.sqrt (u (k + 1)) := by
    intro k
    by_cases hg0 : gradf (z k) = 0
    · have hzeq : z (k + 1) = z k := by rw [hz_succ, hg0, smul_zero, sub_zero]
      simp [hzeq, u]
    · have hgnorm : 0 < ‖gradf (z k)‖ := norm_pos_iff.2 hg0
      have huk_le : u (k + 1) ≤ u k := by
        linarith [hdesc k, show 0 ≤ η * (1 - L * η / 2) * ‖gradf (z k)‖ ^ 2 by positivity]
      have hsqrt_le : Real.sqrt (u (k + 1)) ≤ Real.sqrt (u k) := Real.sqrt_le_sqrt huk_le
      have hsum_bound : Real.sqrt (μ / 2) * (Real.sqrt (u k) + Real.sqrt (u (k + 1))) ≤
          ‖gradf (z k)‖ := by
        have h2μu : μ / 2 * ((2 : ℝ) ^ 2 * u k) ≤ ‖gradf (z k)‖ ^ 2 := by
          have h2μ : 0 < 2 * μ := by positivity
          have hmul := mul_le_mul_of_nonneg_left (hPL.sub_le (z k)) h2μ.le
          rw [← mul_assoc, mul_one_div_cancel h2μ.ne', one_mul] at hmul; linarith
        have hsq_le := Real.sqrt_le_sqrt h2μu
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hsq_le
        nlinarith [Real.sqrt_nonneg (μ / 2)]
      have hdiff_sq : u k - u (k + 1) =
          (Real.sqrt (u k) + Real.sqrt (u (k + 1))) *
            (Real.sqrt (u k) - Real.sqrt (u (k + 1))) := by
        nlinarith [Real.sq_sqrt (hu_nonneg k), Real.sq_sqrt (hu_nonneg (k + 1))]
      have hprod : (α * (η * ‖gradf (z k)‖)) * ‖gradf (z k)‖ ≤
          (Real.sqrt (u k) - Real.sqrt (u (k + 1))) * ‖gradf (z k)‖ := by
        calc (α * (η * ‖gradf (z k)‖)) * ‖gradf (z k)‖
            = Real.sqrt (μ / 2) * (η * (1 - L * η / 2) * ‖gradf (z k)‖ ^ 2) := by
                dsimp only [α]; ring
          _ ≤ Real.sqrt (μ / 2) * (u k - u (k + 1)) :=
              mul_le_mul_of_nonneg_left (hdesc k) (Real.sqrt_nonneg _)
          _ = (Real.sqrt (μ / 2) * (Real.sqrt (u k) + Real.sqrt (u (k + 1)))) *
                (Real.sqrt (u k) - Real.sqrt (u (k + 1))) := by rw [hdiff_sq]; ring
          _ ≤ ‖gradf (z k)‖ * (Real.sqrt (u k) - Real.sqrt (u (k + 1))) :=
              mul_le_mul_of_nonneg_right hsum_bound (_root_.sub_nonneg.2 hsqrt_le)
          _ = (Real.sqrt (u k) - Real.sqrt (u (k + 1))) * ‖gradf (z k)‖ := mul_comm _ _
      rw [hz_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
      exact le_of_mul_le_mul_right hprod hgnorm
  have htel : ∀ m d : ℕ, α * ‖z (m + d) - z m‖ ≤ Real.sqrt (u m) - Real.sqrt (u (m + d)) := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have htri : ‖z (m + d + 1) - z m‖ ≤ ‖z (m + d + 1) - z (m + d)‖ + ‖z (m + d) - z m‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (z (m + d + 1) - z (m + d)) (z (m + d) - z m)
      linarith [mul_le_mul_of_nonneg_left htri hα_pos.le, hkl (m + d)]
  have hcauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hs : Tendsto (fun m : ℕ ↦ Real.sqrt (u m)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hu_tendsto
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (by simpa using hs.div_const α)) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have htel_n := htel N (n - N); rw [Nat.add_sub_cancel' hn] at htel_n
    have hdist : dist (z n) (z N) ≤ Real.sqrt (u N) / α := by
      rw [dist_eq_norm, le_div_iff₀ hα_pos, mul_comm]; linarith [Real.sqrt_nonneg (u n)]
    have hd := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hα_pos.le)] at hd
    exact hdist.trans_lt hd
  obtain ⟨zEta, hzEta⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hf_lim : Tendsto (fun k : ℕ ↦ f (z k) - f xStar) atTop (𝓝 (f zEta - f xStar)) :=
    ((hsmooth.continuous.tendsto zEta).comp hzEta).sub_const (f xStar)
  have hfz : f zEta = f xStar := sub_eq_zero.1 (tendsto_nhds_unique hf_lim hu_tendsto)
  have hbound_k : ∀ k : ℕ, α * ‖x - z k‖ ≤ Real.sqrt (f x - f xStar) := fun k ↦ by
    have h0 := htel 0 k; dsimp only [u] at h0; rw [zero_add, hz0, norm_sub_rev] at h0
    linarith [Real.sqrt_nonneg (f (z k) - f xStar)]
  have hlim_norm : Tendsto (fun k : ℕ ↦ α * ‖x - z k‖) atTop (𝓝 (α * ‖x - zEta‖)) :=
    ((continuous_const.sub continuous_id).norm.const_mul α).tendsto zEta |>.comp hzEta
  exact ⟨zEta, hfz, le_of_tendsto hlim_norm (Eventually.of_forall hbound_k)⟩

namespace SatisfiesPL

/-- **Karimi–Nutini–Schmidt theorem** on proper real inner product spaces: if `f` has `L`-Lipschitz
gradient `gradf` and satisfies `SatisfiesPL μ f gradf xStar`, then for every `x : E` there exists a
global minimizer `xBar` of `f` with `f xBar = f xStar` and
`μ / 2 * ‖x - xBar‖ ^ 2 ≤ f x - f xStar`. -/
theorem exists_isMinOn_and_half_mul_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {L μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hPL : SatisfiesPL μ f gradf xStar) (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (x : E) :
    ∃ xBar : E, IsMinOn f Set.univ xBar ∧ f xBar = f xStar ∧
      μ / 2 * ‖x - xBar‖ ^ 2 ≤ f x - f xStar := by
  have hμ : 0 < μ := hPL.pos
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := hsmooth.lipschitz x xStar
    rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero,
      hsmooth.grad_eq_zero_of_isMin hPL.isMinOn] at hlip
    have hfx : f x = f xStar := hPL.apply_eq_of_grad_eq_zero hlip
    exact ⟨x, fun y hy ↦ hfx ▸ hPL.isMinOn hy, hfx, by simp [hfx]⟩
  · rcases (hPL.sub_nonneg x).eq_or_lt with hfx0 | hfx_pos
    · have hfx : f x = f xStar := sub_eq_zero.1 hfx0.symm
      exact ⟨x, fun y hy ↦ hfx ▸ hPL.isMinOn hy, hfx, by simp [hfx]⟩
    · let η₀ : ℝ := min (1 / (2 * L)) (1 / (4 * μ))
      have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
      let η : ℕ → ℝ := fun j ↦ η₀ / (j + 1 : ℝ)
      have hη_pos : ∀ j : ℕ, 0 < η j := fun j ↦ div_pos hη₀_pos (by positivity)
      have hη_le : ∀ j : ℕ, η j ≤ η₀ := fun j ↦
        div_le_self hη₀_pos.le (by exact_mod_cast Nat.succ_pos j)
      have hη_lt : ∀ j : ℕ, η j < min (1 / L) (1 / (2 * μ)) := fun j ↦
        (hη_le j).trans_lt (lt_min
          ((min_le_left _ _).trans_lt (one_div_lt_one_div_of_lt hLpos (by linarith)))
          ((min_le_right _ _).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))))
      choose w hw_eq hw_bound using fun j ↦
        pl_gd_trajectory_converges hPL hsmooth hLpos (hη_pos j) (hη_lt j) x
      let c : ℝ := 1 / 2 * Real.sqrt (μ / 2)
      have hc_pos : 0 < c := mul_pos (by norm_num) (Real.sqrt_pos.2 (half_pos hμ))
      let R : ℝ := Real.sqrt (f x - f xStar) / c
      have hw_ball : ∀ j : ℕ, w j ∈ closedBall x R := by
        intro j
        rw [mem_closedBall_iff_norm, norm_sub_rev, le_div_iff₀ hc_pos]
        have hηj_L : L * η j ≤ 1 / 2 := by
          have h1 : η j ≤ 1 / (2 * L) := (hη_le j).trans (min_le_left _ _)
          calc L * η j ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left h1 hLpos.le
            _ = 1 / 2 := by field_simp
        have hfac : 1 / 2 ≤ 1 - L * η j / 2 := by linarith
        calc ‖x - w j‖ * c = 1 / 2 * Real.sqrt (μ / 2) * ‖x - w j‖ := by dsimp only [c]; ring
          _ ≤ (1 - L * η j / 2) * Real.sqrt (μ / 2) * ‖x - w j‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)) (norm_nonneg _)
          _ ≤ Real.sqrt (f x - f xStar) := hw_bound j
      obtain ⟨xBar, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_closedBall x R).tendsto_subseq hw_ball
      have hfxBar : f xBar = f xStar := by
        have hflim : Tendsto (fun j : ℕ ↦ f (w (φ j))) atTop (𝓝 (f xBar)) :=
          (hsmooth.continuous.tendsto xBar).comp hφ_lim
        have hfconst : Tendsto (fun j : ℕ ↦ f (w (φ j))) atTop (𝓝 (f xStar)) := by
          simpa only [hw_eq] using (tendsto_const_nhds (x := f xStar))
        exact tendsto_nhds_unique hflim hfconst
      have hη_zero : Tendsto (fun j : ℕ ↦ η (φ j)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hlhs_lim : Tendsto
          (fun j : ℕ ↦ (1 - L * η (φ j) / 2) * Real.sqrt (μ / 2) * ‖x - w (φ j)‖) atTop
          (𝓝 ((1 - L * 0 / 2) * Real.sqrt (μ / 2) * ‖x - xBar‖)) :=
        (((tendsto_const_nhds.sub ((hη_zero.const_mul L).div_const 2)).mul_const
          (Real.sqrt (μ / 2))).mul
          (((continuous_const.sub continuous_id).norm.tendsto xBar).comp hφ_lim))
      have hsqrt_bound : Real.sqrt (μ / 2) * ‖x - xBar‖ ≤ Real.sqrt (f x - f xStar) := by
        simpa using le_of_tendsto hlhs_lim (Eventually.of_forall fun j ↦ hw_bound (φ j))
      have hsq_bound : μ / 2 * ‖x - xBar‖ ^ 2 ≤ f x - f xStar := by
        have hsq := pow_le_pow_left₀ (by positivity) hsqrt_bound 2
        rwa [mul_pow, Real.sq_sqrt (half_pos hμ).le, Real.sq_sqrt hfx_pos.le] at hsq
      exact ⟨xBar, fun y hy ↦ hfxBar ▸ hPL.isMinOn hy, hfxBar, hsq_bound⟩

/-- Single-point Karimi–Nutini–Schmidt corollary: on a proper real inner product space, if `f` has
`L`-Lipschitz gradient, satisfies `SatisfiesPL μ f gradf xStar`, and `xStar` is the unique global
minimizer of `f` on `Set.univ`, then `f` satisfies `HasQuadraticGrowthAt μ f xStar`. -/
theorem hasQuadraticGrowthAt_of_unique_min {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {L μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hPL : SatisfiesPL μ f gradf xStar) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (huniq : ∀ y : E, IsMinOn f Set.univ y → y = xStar) :
    HasQuadraticGrowthAt μ f xStar := by
  refine ⟨hPL.pos, fun x ↦ ?_⟩
  obtain ⟨xBar, hmin, _, hle⟩ := hPL.exists_isMinOn_and_half_mul_norm_sub_sq_le hsmooth x
  rwa [huniq xBar hmin] at hle

end SatisfiesPL

end KarimiNutiniSchmidt

/-! ### 5. Non-convex smooth benchmark and uniqueness sharpness witnesses on `ℝ²` -/

section Witnesses

/-- Smooth non-convex two-dimensional quasar-convex benchmark
`f x = ‖x‖ ^ 2 + (3 / 2) * sin (x 0) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def nonconvexQuasarFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 + (3 / 2) * Real.sin (x 0) ^ 2

/-- Definitional formula for `PaperLib.Optimization.nonconvexQuasarFun`. -/
theorem nonconvexQuasarFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvexQuasarFun x = ‖x‖ ^ 2 + (3 / 2) * Real.sin (x 0) ^ 2 := rfl

/-- Evaluation formula for `PaperLib.Optimization.nonconvexQuasarFun`. -/
@[simp, grind =]
theorem nonconvexQuasarFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvexQuasarFun x = ‖x‖ ^ 2 + (3 / 2) * Real.sin (x 0) ^ 2 := rfl

/-- Exact Fréchet gradient field `(2 : ℝ) • x + ((3 / 2) * sin (2 * x 0)) • single 0 1` of
`PaperLib.Optimization.nonconvexQuasarFun` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def nonconvexQuasarGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • x + ((3 / 2 : ℝ) * Real.sin (2 * x 0)) • EuclideanSpace.single 0 1

/-- Definitional formula for `PaperLib.Optimization.nonconvexQuasarGrad`. -/
theorem nonconvexQuasarGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvexQuasarGrad x =
      (2 : ℝ) • x + ((3 / 2 : ℝ) * Real.sin (2 * x 0)) • EuclideanSpace.single 0 1 := rfl

/-- Evaluation formula for `PaperLib.Optimization.nonconvexQuasarGrad`. -/
@[simp, grind =]
theorem nonconvexQuasarGrad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvexQuasarGrad x =
      (2 : ℝ) • x + ((3 / 2 : ℝ) * Real.sin (2 * x 0)) • EuclideanSpace.single 0 1 := rfl

private lemma inner_single_zero_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ = x 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma norm_single_zero_fin_two :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp

private lemma hasFDerivAt_fst_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))) x := by
  have hlin : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) y)
      (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))) x :=
    (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  change y 0 = ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ
  exact (inner_single_zero_fin_two y).symm

private lemma nonneg_eight_sq_add_sin_two_mul (t : ℝ) :
    0 ≤ 8 * t ^ 2 + 15 / 2 * t * Real.sin (2 * t) - 3 * Real.sin t ^ 2 := by
  suffices hpos : ∀ s : ℝ, 0 ≤ s →
      0 ≤ 8 * s ^ 2 + 15 / 2 * s * Real.sin (2 * s) - 3 * Real.sin s ^ 2 by
    rcases le_total 0 t with ht | ht
    · exact hpos t ht
    · simpa only [even_two.neg_pow, mul_neg, neg_mul, Real.sin_neg, neg_neg] using
        hpos (-t) (neg_nonneg.2 ht)
  intro s hs
  by_cases hs_pi : s ≤ Real.pi / 2
  · have hsin_nn : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_nonneg_of_le_pi hs (hs_pi.trans (by linarith [Real.pi_pos]))
    have hcos_nn : 0 ≤ Real.cos s :=
      Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.2 (by linarith [Real.pi_pos])).trans hs, hs_pi⟩
    have hsin2_nn : 0 ≤ Real.sin (2 * s) := by rw [Real.sin_two_mul]; positivity
    have hsin_sq_le : Real.sin s ^ 2 ≤ s ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := s)) 2
    nlinarith
  · have hs_gt : 3 / 2 < s := by linarith [not_le.1 hs_pi, Real.pi_gt_three]
    have hsin2 : -1 ≤ Real.sin (2 * s) := Real.neg_one_le_sin (2 * s)
    have hsin_sq : Real.sin s ^ 2 ≤ 1 := Real.sin_sq_le_one s
    nlinarith

/-- `PaperLib.Optimization.nonconvexQuasarFun` is strictly non-convex on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_convexOn_nonconvexQuasarFun : ¬ ConvexOn ℝ Set.univ nonconvexQuasarFun := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let a : EuclideanSpace ℝ (Fin 2) := (Real.pi / 3) • e₀
  let b : EuclideanSpace ℝ (Fin 2) := (2 * Real.pi / 3) • e₀
  have hmid := hconv.2 (mem_univ a) (mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (Real.pi / 2) • e₀ := by
    dsimp only [a, b]; rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
  rw [hcomb] at hmid
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin_two
  have hsin_b : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
  have hsin_sq_a : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfa : nonconvexQuasarFun a = (Real.pi / 3) ^ 2 + 9 / 8 := by
    rw [nonconvexQuasarFun_apply, show a 0 = Real.pi / 3 by simp [a, e₀], hsin_sq_a]
    dsimp only [a]; rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hfb : nonconvexQuasarFun b = (2 * Real.pi / 3) ^ 2 + 9 / 8 := by
    rw [nonconvexQuasarFun_apply, show b 0 = 2 * Real.pi / 3 by simp [b, e₀], hsin_b, hsin_sq_a]
    dsimp only [b]; rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have hfm : nonconvexQuasarFun ((Real.pi / 2 : ℝ) • e₀) = (Real.pi / 2) ^ 2 + 3 / 2 := by
    rw [nonconvexQuasarFun_apply, show ((Real.pi / 2 : ℝ) • e₀) 0 = Real.pi / 2 by simp [e₀],
      Real.sin_pi_div_two, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]; ring
  rw [hfm, hfa, hfb] at hmid; simp only [smul_eq_mul] at hmid
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- `PaperLib.Optimization.nonconvexQuasarFun` has `5`-Lipschitz Fréchet gradient
`PaperLib.Optimization.nonconvexQuasarGrad`. -/
theorem hasLipschitzGrad_nonconvexQuasarFun :
    TauCeti.HasLipschitzGrad 5 nonconvexQuasarFun nonconvexQuasarGrad := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin_two
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd_half := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul (2 : ℝ)
    have hd_norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        (innerSL ℝ ((2 : ℝ) • x)) x :=
      (hd_half.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)).congr_fderiv
        (by ext v; simp)
    have hs_mul := HasDerivAt.mul (Real.hasDerivAt_sin (x 0)) (Real.hasDerivAt_sin (x 0))
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2)
        (2 * Real.sin (x 0) * Real.cos (x 0)) (x 0) :=
      (hs_mul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp; ring)).congr_deriv
        (by ring)
    have hd_trig_1d : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.sin t ^ 2)
        ((3 / 2 : ℝ) * Real.sin (2 * x 0)) (x 0) := by
      have hs' := hs.const_mul (3 / 2 : ℝ)
      rwa [← Real.sin_two_mul] at hs'
    have hcomp := HasDerivAt.comp_hasFDerivAt x hd_trig_1d (hasFDerivAt_fst_fin_two x)
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * Real.sin (y 0) ^ 2) _ x
      at hcomp
    have hd_trig : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * Real.sin (y 0) ^ 2)
        (innerSL ℝ (((3 / 2 : ℝ) * Real.sin (2 * x 0)) • e₀)) x :=
      hcomp.congr_fderiv (by ext v; simp [e₀])
    exact (hd_norm.add hd_trig).congr_fderiv (by ext v; simp [nonconvexQuasarGrad_apply, e₀])
  · have hdiff : nonconvexQuasarGrad x - nonconvexQuasarGrad y =
        (2 : ℝ) • (x - y) +
          ((3 / 2 : ℝ) * (Real.sin (2 * x 0) - Real.sin (2 * y 0))) • e₀ := by
      simp only [nonconvexQuasarGrad_apply, e₀]; rw [smul_sub, mul_sub, sub_smul]; abel
    have hsin_lip : |Real.sin (2 * x 0) - Real.sin (2 * y 0)| ≤ 2 * ‖x - y‖ := by
      calc |Real.sin (2 * x 0) - Real.sin (2 * y 0)|
          ≤ |2 * x 0 - 2 * y 0| := Real.abs_sin_sub_sin_le (2 * x 0) (2 * y 0)
        _ = 2 * |(x - y) 0| := by
            rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; rfl
        _ ≤ 2 * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) (by norm_num)
    rw [hdiff]
    calc ‖(2 : ℝ) • (x - y) + ((3 / 2 : ℝ) * (Real.sin (2 * x 0) - Real.sin (2 * y 0))) • e₀‖
        ≤ ‖(2 : ℝ) • (x - y)‖ +
            ‖((3 / 2 : ℝ) * (Real.sin (2 * x 0) - Real.sin (2 * y 0))) • e₀‖ := norm_add_le _ _
      _ = 2 * ‖x - y‖ + (3 / 2 : ℝ) * |Real.sin (2 * x 0) - Real.sin (2 * y 0)| := by
          rw [norm_smul, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by norm_num),
            Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      _ ≤ 2 * ‖x - y‖ + (3 / 2 : ℝ) * (2 * ‖x - y‖) := by gcongr
      _ = 5 * ‖x - y‖ := by ring

/-- `PaperLib.Optimization.nonconvexQuasarFun` is `(2 / 5)`-quasar-convex at `0`. -/
theorem isQuasarConvexAt_nonconvexQuasarFun :
    IsQuasarConvexAt (2 / 5) nonconvexQuasarFun nonconvexQuasarGrad 0 := by
  have hf0 : nonconvexQuasarFun 0 = 0 := by simp
  have hmin : IsMinOn nonconvexQuasarFun Set.univ 0 := fun x _ ↦ by
    change nonconvexQuasarFun 0 ≤ nonconvexQuasarFun x
    rw [hf0, nonconvexQuasarFun_apply]; positivity
  refine ⟨by norm_num, by norm_num, hmin, hasLipschitzGrad_nonconvexQuasarFun.hasFDerivAt,
    fun x ↦ ?_⟩
  have hinn : ⟪nonconvexQuasarGrad x, (0 : EuclideanSpace ℝ (Fin 2)) - x⟫_ℝ =
      -(2 * ‖x‖ ^ 2 + 3 / 2 * x 0 * Real.sin (2 * x 0)) := by
    rw [zero_sub, inner_neg_right, nonconvexQuasarGrad_apply, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_single_zero_fin_two]; ring
  have hx0_sq : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x 0) 2
  rw [hf0, nonconvexQuasarFun_apply, hinn]
  linarith [nonneg_eight_sq_add_sin_two_mul (x 0)]

/-- `PaperLib.Optimization.nonconvexQuasarFun` satisfies single-point `2`-quadratic growth at
`0`. -/
theorem hasQuadraticGrowthAt_nonconvexQuasarFun :
    HasQuadraticGrowthAt 2 nonconvexQuasarFun 0 := by
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [nonconvexQuasarFun_apply, nonconvexQuasarFun_apply]
  simp only [PiLp.zero_apply, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, norm_zero, add_zero, sub_zero]
  have hsin : 0 ≤ (3 / 2 : ℝ) * Real.sin (x 0) ^ 2 := by positivity
  linarith

/-- `PaperLib.Optimization.nonconvexQuasarFun` satisfies the global `(2 / 25)`-Polyak–Łojasiewicz
condition at `0`. -/
theorem satisfiesPL_nonconvexQuasarFun :
    SatisfiesPL (2 / 25) nonconvexQuasarFun nonconvexQuasarGrad 0 := by
  convert isQuasarConvexAt_nonconvexQuasarFun.satisfiesPL_of_hasQuadraticGrowthAt
    hasQuadraticGrowthAt_nonconvexQuasarFun using 1
  norm_num

/-- Sharpness of the unique-minimizer hypothesis in
`PaperLib.Optimization.SatisfiesPL.hasQuadraticGrowthAt_of_unique_min`: on
`EuclideanSpace ℝ (Fin 2)`, the degenerate quadratic `f x = (x 0) ^ 2 / 2` with gradient
`g x = (x 0) • single 0 1` is globally convex, `1`-smooth, `1`-quasar-convex at `0`, and satisfies
`SatisfiesPL 1 f g 0`, yet fails `HasQuadraticGrowthAt μ f 0` for every `μ : ℝ`. -/
theorem not_hasQuadraticGrowthAt_fst_sq_half :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 / 2) ∧
      TauCeti.HasLipschitzGrad 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 / 2)
        (fun x ↦ (x 0) • EuclideanSpace.single 0 1) ∧
      IsQuasarConvexAt 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 / 2)
        (fun x ↦ (x 0) • EuclideanSpace.single 0 1) 0 ∧
      SatisfiesPL 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 / 2)
        (fun x ↦ (x 0) • EuclideanSpace.single 0 1) 0 ∧
      ∀ μ : ℝ, ¬ HasQuadraticGrowthAt μ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 / 2) 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 / 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (x 0) • e₀
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin_two
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * (x 0 ^ 2 / 2) + b * (y 0 ^ 2 / 2) - (a * x 0 + b * y 0) ^ 2 / 2 =
        a * b * (x 0 - y 0) ^ 2 / 2 := by
      calc a * (x 0 ^ 2 / 2) + b * (y 0 ^ 2 / 2) - (a * x 0 + b * y 0) ^ 2 / 2
          = (a + b) * (a * x 0 ^ 2 + b * y 0 ^ 2) / 2 - (a * x 0 + b * y 0) ^ 2 / 2 := by
              rw [hab]; ring
        _ = a * b * (x 0 - y 0) ^ 2 / 2 := by ring
    have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 / 2 := by positivity
    linarith
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hm := (HasDerivAt.mul (hasDerivAt_id (x 0)) (hasDerivAt_id (x 0))).div_const 2
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x 0) (x 0) :=
        (hm.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp; ring)).congr_deriv
          (by simp [id_eq])
      have hcomp := HasDerivAt.comp_hasFDerivAt x hd1 (hasFDerivAt_fst_fin_two x)
      change HasFDerivAt f _ x at hcomp
      exact hcomp.congr_fderiv (by ext v; simp [g, e₀])
    · have hsub : g x - g y = (x 0 - y 0) • e₀ := by simp [g, sub_smul]
      rw [hsub, norm_smul, he₀, mul_one, one_mul, Real.norm_eq_abs]
      exact PiLp.norm_apply_le (x - y) 0
  have hmin : IsMinOn f Set.univ 0 := fun x _ ↦ by
    change f 0 ≤ f x; dsimp only [f]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  have hqc : IsQuasarConvexAt 1 f g 0 :=
    isQuasarConvexAt_one_of_convexOn_univ hconv hmin hsmooth.hasFDerivAt
  have hpl : SatisfiesPL 1 f g 0 := by
    refine ⟨zero_lt_one, hmin, hsmooth.hasFDerivAt, fun x ↦ ?_⟩
    have hgn : ‖g x‖ ^ 2 = (x 0) ^ 2 := by
      dsimp only [g]; rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp only [f]; rw [hgn]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]
    linarith
  have hno_qg : ∀ μ : ℝ, ¬ HasQuadraticGrowthAt μ f 0 := fun μ hqg ↦ by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hle := hqg.half_mul_norm_sub_sq_le e₁
    rw [show ‖e₁ - 0‖ ^ 2 = 1 by simp [e₁], show f e₁ - f 0 = 0 by simp [f, e₁]] at hle
    linarith [hqg.pos]
  exact ⟨hconv, hsmooth, hqc, hpl, hno_qg⟩

end Witnesses

end PaperLib.Optimization

end
