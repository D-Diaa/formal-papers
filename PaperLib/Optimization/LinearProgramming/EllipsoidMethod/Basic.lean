/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.FirstOrder.InexactAcceleratedGradient.ProximalSmoothness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Ellipsoid Method with Approximate Subgradients

Reusable optimization infrastructure for approximate $\delta$-subgradients on real inner product
spaces and the Yudin–Nemirovski–Shor ellipsoid method with inexact subgradient cuts on
`EuclideanSpace ℝ (Fin n)`:

1. **Approximate $\delta$-subgradients (`PaperLib.Optimization.IsApproxSubgradOn`)**: set-relative
   $\delta$-subgradients `f x + ⟪w, y - x⟫_ℝ - δ ≤ f y` with nonnegativity, tolerance and domain
   monotonicity, zero-subgradient optimality, strict half-space separation, exact convex-gradient
   conversion via `ConvexOn.add_inner_le_of_hasFDerivAt`, and inexact-gradient conversion on
   Euclidean closed balls with slack `2 * R * δ₁`.
2. **Yudin–Nemirovski–Shor ellipsoid step geometry**: identification of `Matrix.quadraticEllipsoid`
   with scaled identity matrices as Euclidean closed balls, center and shape-matrix updates
   `PaperLib.Optimization.ellipsoidCenterStep` and `PaperLib.Optimization.ellipsoidMatrixStep`,
   explicit Sherman–Morrison inverse, hereditary positive definiteness for `2 ≤ n`, and
   half-ellipsoid containment.
3. **Determinant contraction and Lebesgue volume**: exact rank-one determinant update
   `PaperLib.Optimization.det_ellipsoidMatrixStep`, strict exponential contraction
   `det H⁺ < exp (-1 / n) * det H` for `2 ≤ n` and `w ≠ 0`, and the Cholesky-based Lebesgue volume
   formula `PaperLib.Optimization.volume_quadraticEllipsoid` via
   `Matrix.quadraticEllipsoid_eq_factorizedEllipsoid` and `Measure.addHaar_image_linearMap`.
4. **Feasibility-cut rollout, convergence rate, and 3D complexity**:
   `PaperLib.Optimization.ellipsoidCut`, `PaperLib.Optimization.ellipsoidIter`,
   `PaperLib.Optimization.ellipsoidBestPoint`, global convergence rate
   `B * exp (-N / (2 * n ^ 2)) + δ` (`PaperLib.Optimization.ellipsoidBestPoint_sub_le`),
   logarithmic 3D complexity `N ≥ max 1 ⌈18 * log (2 * B / ε)⌉₊`
   (`PaperLib.Optimization.ellipsoidBestPoint_fin_three_sub_le_eps`), a concrete
   `EuclideanSpace ℝ (Fin 3)` witness, and sharpness counterexamples for the `+ δ` error floor
   and `2 ≤ n`.

## Main declarations

- `PaperLib.Optimization.IsApproxSubgradOn`, `PaperLib.Optimization.isApproxSubgradOn_def`,
  `PaperLib.Optimization.isApproxSubgradOn_iff`, `PaperLib.Optimization.IsApproxSubgradOn.nonneg`,
  `PaperLib.Optimization.IsApproxSubgradOn.le_apply`,
  `PaperLib.Optimization.IsApproxSubgradOn.mono_delta`,
  `PaperLib.Optimization.IsApproxSubgradOn.mono_set`,
  `PaperLib.Optimization.IsApproxSubgradOn.sub_le_of_zero`,
  `PaperLib.Optimization.IsApproxSubgradOn.halfspace_of_le`,
  `PaperLib.Optimization.IsApproxSubgradOn.halfspace_of_gt`,
  `PaperLib.Optimization.isApproxSubgradOn_of_convexOn_univ_hasFDerivAt`,
  `PaperLib.Optimization.isApproxSubgradOn_of_convexOn_hasFDerivAt`,
  `PaperLib.Optimization.isApproxSubgradOn_of_norm_sub_le`,
  `PaperLib.Optimization.isApproxSubgradOn_closedBall_of_norm_sub_le`.
- `PaperLib.Optimization.quadraticEllipsoid_smul_one`,
  `PaperLib.Optimization.ellipsoidCenterStep`, `PaperLib.Optimization.ellipsoidMatrixStep`,
  `PaperLib.Optimization.inv_ellipsoidMatrixStep`,
  `PaperLib.Optimization.posDef_ellipsoidMatrixStep`,
  `PaperLib.Optimization.mem_quadraticEllipsoid_ellipsoidStep`.
- `PaperLib.Optimization.det_ellipsoidMatrixStep`,
  `PaperLib.Optimization.det_ellipsoidMatrixStep_lt`,
  `PaperLib.Optimization.volume_quadraticEllipsoid`.
- `PaperLib.Optimization.ellipsoidCut`, `PaperLib.Optimization.ellipsoidIter`,
  `PaperLib.Optimization.ellipsoidBestPoint`,
  `PaperLib.Optimization.ellipsoidBestPoint_mem_closedBall`,
  `PaperLib.Optimization.apply_ellipsoidBestPoint_le`,
  `PaperLib.Optimization.apply_ellipsoidBestPoint_le_center`,
  `PaperLib.Optimization.ellipsoidBestPoint_sub_le`,
  `PaperLib.Optimization.ellipsoidBestPoint_fin_three_sub_le_eps`.
- `PaperLib.Optimization.exists_ellipsoidBestPoint_sub_eq_delta_fin_three`,
  `PaperLib.Optimization.not_ellipsoidBestPoint_sub_le_of_lt_delta`,
  `PaperLib.Optimization.not_posDef_ellipsoidMatrixStep_fin_one`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Approximate $\delta$-subgradients on a set -/

section ApproxSubgrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An approximate `δ`-subgradient of `f : E → ℝ` at `x` relative to `Q : Set E`: `0 ≤ δ` and
`f x + ⟪w, y - x⟫_ℝ - δ ≤ f y` for all `y ∈ Q`. -/
@[expose]
def IsApproxSubgradOn (δ : ℝ) (Q : Set E) (f : E → ℝ) (x w : E) : Prop :=
  0 ≤ δ ∧ ∀ y ∈ Q, f x + ⟪w, y - x⟫_ℝ - δ ≤ f y

/-- Definitional unfolding of `PaperLib.Optimization.IsApproxSubgradOn`. -/
lemma isApproxSubgradOn_def (δ : ℝ) (Q : Set E) (f : E → ℝ) (x w : E) :
    IsApproxSubgradOn δ Q f x w = (0 ≤ δ ∧ ∀ y ∈ Q, f x + ⟪w, y - x⟫_ℝ - δ ≤ f y) := rfl

/-- Characterization of `PaperLib.Optimization.IsApproxSubgradOn`. -/
@[grind =]
theorem isApproxSubgradOn_iff {δ : ℝ} {Q : Set E} {f : E → ℝ} {x w : E} :
    IsApproxSubgradOn δ Q f x w ↔ 0 ≤ δ ∧ ∀ y ∈ Q, f x + ⟪w, y - x⟫_ℝ - δ ≤ f y := Iff.rfl

/-- Nonnegativity of `δ` in `IsApproxSubgradOn`. -/
theorem IsApproxSubgradOn.nonneg {δ : ℝ} {Q : Set E} {f : E → ℝ} {x w : E}
    (h : IsApproxSubgradOn δ Q f x w) : 0 ≤ δ := h.1

/-- Evaluation of the approximate supporting hyperplane inequality at `y ∈ Q`. -/
theorem IsApproxSubgradOn.le_apply {δ : ℝ} {Q : Set E} {f : E → ℝ} {x w : E}
    (h : IsApproxSubgradOn δ Q f x w) {y : E} (hy : y ∈ Q) :
    f x + ⟪w, y - x⟫_ℝ - δ ≤ f y := h.2 y hy

/-- Monotonicity of `IsApproxSubgradOn` in the tolerance `δ`. -/
theorem IsApproxSubgradOn.mono_delta {δ₁ δ₂ : ℝ} {Q : Set E} {f : E → ℝ} {x w : E}
    (hδ : δ₁ ≤ δ₂) (h : IsApproxSubgradOn δ₁ Q f x w) : IsApproxSubgradOn δ₂ Q f x w :=
  ⟨h.nonneg.trans hδ, fun y hy ↦ by linarith [h.le_apply hy]⟩

/-- Restriction of `IsApproxSubgradOn` to a subset `Q₁ ⊆ Q₂`. -/
theorem IsApproxSubgradOn.mono_set {δ : ℝ} {Q₁ Q₂ : Set E} {f : E → ℝ} {x w : E}
    (hQ : Q₁ ⊆ Q₂) (h : IsApproxSubgradOn δ Q₂ f x w) : IsApproxSubgradOn δ Q₁ f x w :=
  ⟨h.nonneg, fun _ hy ↦ h.le_apply (hQ hy)⟩

/-- If `w = 0` is a `δ`-subgradient at `x` on `Q`, then `f x - f y ≤ δ` for every `y ∈ Q`. -/
theorem IsApproxSubgradOn.sub_le_of_zero {δ : ℝ} {Q : Set E} {f : E → ℝ} {x w : E}
    (h : IsApproxSubgradOn δ Q f x w) (hw : w = 0) : ∀ y ∈ Q, f x - f y ≤ δ := by
  intro y hy; have hle := h.le_apply hy; rw [hw, inner_zero_left, add_zero] at hle; linarith

/-- Non-strict half-space separation: if `y ∈ Q` and `f y ≤ f x - δ`, then `⟪w, y - x⟫_ℝ ≤ 0`. -/
theorem IsApproxSubgradOn.halfspace_of_le {δ : ℝ} {Q : Set E} {f : E → ℝ} {x w : E}
    (h : IsApproxSubgradOn δ Q f x w) {y : E} (hy : y ∈ Q) (hfy : f y ≤ f x - δ) :
    ⟪w, y - x⟫_ℝ ≤ 0 := by linarith [h.le_apply hy]

/-- Strict half-space separation: if `y ∈ Q` and `f y < f x - δ`, then `⟪w, y - x⟫_ℝ < 0`. -/
theorem IsApproxSubgradOn.halfspace_of_gt {δ : ℝ} {Q : Set E} {f : E → ℝ} {x w : E}
    (h : IsApproxSubgradOn δ Q f x w) {y : E} (hy : y ∈ Q) (hfy : f y < f x - δ) :
    ⟪w, y - x⟫_ℝ < 0 := by linarith [h.le_apply hy]

/-- Exact global Fréchet gradient of a globally convex function as a `0`-subgradient on `Q`. -/
theorem isApproxSubgradOn_of_convexOn_univ_hasFDerivAt (Q : Set E) {f : E → ℝ} {x g : E}
    (hf : ConvexOn ℝ Set.univ f) (hd : HasFDerivAt f (innerSL ℝ g) x) :
    IsApproxSubgradOn 0 Q f x g :=
  ⟨le_rfl, fun y _ ↦ by
    simpa only [sub_zero] using hf.add_inner_le_of_hasFDerivAt (g := fun _ ↦ g) hd y⟩

/-- Exact Fréchet gradient of a convex function on `Q` at `x ∈ Q` as a `0`-subgradient on `Q`. -/
theorem isApproxSubgradOn_of_convexOn_hasFDerivAt {Q : Set E} {f : E → ℝ} {x g : E}
    (hf : ConvexOn ℝ Q f) (hx : x ∈ Q) (hd : HasFDerivAt f (innerSL ℝ g) x) :
    IsApproxSubgradOn 0 Q f x g :=
  ⟨le_rfl, fun y hy ↦ by
    have hle := PaperLib.Optimization.convexOn_apply_add_deriv_le hf hx hy hd.hasFDerivWithinAt
    change f x + ⟪g, y - x⟫_ℝ ≤ f y at hle; linarith⟩

/-- Perturbing a `δ₀`-subgradient by at most `δ₁` on a set where `‖y - x‖ ≤ D` yields a
`(δ₀ + D * δ₁)`-subgradient. -/
theorem isApproxSubgradOn_of_norm_sub_le {δ₀ δ₁ D : ℝ} {Q : Set E} {f : E → ℝ} {x g₀ gx : E}
    (hg₀ : IsApproxSubgradOn δ₀ Q f x g₀) (hD : 0 ≤ D) (hδ₁ : 0 ≤ δ₁)
    (hdiam : ∀ y ∈ Q, ‖y - x‖ ≤ D) (hnorm : ‖gx - g₀‖ ≤ δ₁) :
    IsApproxSubgradOn (δ₀ + D * δ₁) Q f x gx := by
  have hδ₀ := hg₀.nonneg
  refine ⟨by positivity, fun y hy ↦ ?_⟩
  have hbase := hg₀.le_apply hy
  have hcs := (real_inner_le_norm (gx - g₀) (y - x)).trans
    (mul_le_mul hnorm (hdiam y hy) (norm_nonneg _) hδ₁)
  rw [← sub_add_cancel gx g₀, inner_add_left]; linarith

/-- On `Metric.closedBall c₀ R` (`0 ≤ R`), a `δ₁`-accurate gradient approximation `gx` of a
differentiable convex function is a `(2 * R * δ₁)`-subgradient on the ball. -/
theorem isApproxSubgradOn_closedBall_of_norm_sub_le (c₀ : E) {R δ₁ : ℝ} (hR : 0 ≤ R)
    (hδ₁ : 0 ≤ δ₁) {f : E → ℝ} (hf : ConvexOn ℝ (Metric.closedBall c₀ R) f)
    {x gradx gx : E} (hx : x ∈ Metric.closedBall c₀ R)
    (hd : HasFDerivAt f (innerSL ℝ gradx) x) (hnorm : ‖gx - gradx‖ ≤ δ₁) :
    IsApproxSubgradOn (2 * R * δ₁) (Metric.closedBall c₀ R) f x gx := by
  have h0 := isApproxSubgradOn_of_convexOn_hasFDerivAt hf hx hd
  have hdiam : ∀ y ∈ Metric.closedBall c₀ R, ‖y - x‖ ≤ 2 * R := fun y hy ↦ by
    have hxc := mem_closedBall_iff_norm.mp hx; have hyc := mem_closedBall_iff_norm.mp hy
    calc ‖y - x‖ = ‖(y - c₀) - (x - c₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖y - c₀‖ + ‖x - c₀‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  simpa only [zero_add] using
    isApproxSubgradOn_of_norm_sub_le h0 (by positivity) hδ₁ hdiam hnorm

end ApproxSubgrad

/-! ### 2. Quadratic ellipsoids and the Yudin–Nemirovski–Shor step -/

section EllipsoidStep

/-- A quadratic ellipsoid centered at `c₀` with shape matrix `(R ^ 2) • 1` (`0 < R`) coincides
with the Euclidean closed ball `Metric.closedBall c₀ R`. -/
theorem quadraticEllipsoid_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₀ : EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 < R) :
    Matrix.quadraticEllipsoid c₀ ((R ^ 2) • (1 : Matrix ι ι ℝ)) = Metric.closedBall c₀ R := by
  have hinv : ((R ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (R ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_smul]
  ext x
  rw [Matrix.mem_quadraticEllipsoid_iff, hinv, Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one,
    LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    Metric.mem_closedBall, dist_eq_norm, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos hR)]
  exact ⟨fun hx ↦ le_of_sq_le_sq hx hR.le, fun hx ↦ pow_le_pow_left₀ (norm_nonneg _) hx 2⟩

/-- Yudin–Nemirovski–Shor ellipsoid center update along cut direction `w`: returns `c` unchanged
when `w = 0`, and otherwise `c - (1 / (n + 1)) * (H w / √⟪w, H w⟫_ℝ)`. -/
@[expose]
noncomputable def ellipsoidCenterStep {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if w = 0 then c
  else c - (1 / ((n : ℝ) + 1)) • ((1 / Real.sqrt ⟪w, H.toEuclideanLin w⟫_ℝ) • H.toEuclideanLin w)

/-- Definitional unfolding of `PaperLib.Optimization.ellipsoidCenterStep`. -/
lemma ellipsoidCenterStep_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ellipsoidCenterStep c H w =
      if w = 0 then c
      else c - (1 / ((n : ℝ) + 1)) •
        ((1 / Real.sqrt ⟪w, H.toEuclideanLin w⟫_ℝ) • H.toEuclideanLin w) := rfl

/-- Zero cut leaves `ellipsoidCenterStep` unchanged. -/
@[simp, grind =]
theorem ellipsoidCenterStep_zero {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) : ellipsoidCenterStep c H 0 = c := by
  simp [ellipsoidCenterStep_def]

/-- Formula for `ellipsoidCenterStep` when `w ≠ 0`. -/
theorem ellipsoidCenterStep_of_ne_zero {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ellipsoidCenterStep c H w =
      c - (1 / ((n : ℝ) + 1)) •
        ((1 / Real.sqrt ⟪w, H.toEuclideanLin w⟫_ℝ) • H.toEuclideanLin w) := by
  rw [ellipsoidCenterStep_def, ite_eq_right_iff]; exact fun h ↦ absurd h hw

/-- Zero shape matrix leaves `ellipsoidCenterStep` at `c`. -/
@[simp, grind =]
theorem ellipsoidCenterStep_zero_matrix {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) : ellipsoidCenterStep c 0 w = c := by
  by_cases hw : w = 0 <;> simp [ellipsoidCenterStep_def, hw]

/-- Yudin–Nemirovski–Shor ellipsoid shape-matrix update along cut direction `w`: returns `H`
unchanged when `w = 0`, and otherwise
`(n^2 / (n^2 - 1)) • (H - (2 / (n + 1) / ⟪w, H w⟫_ℝ) • vecMulVec (H *ᵥ w) (H *ᵥ w))`. -/
@[expose]
noncomputable def ellipsoidMatrixStep {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  if w = 0 then H
  else ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
    (H - (2 / ((n : ℝ) + 1) / ⟪w, H.toEuclideanLin w⟫_ℝ) •
      Matrix.vecMulVec (H *ᵥ w.ofLp) (H *ᵥ w.ofLp))

/-- Definitional unfolding of `PaperLib.Optimization.ellipsoidMatrixStep`. -/
lemma ellipsoidMatrixStep_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ellipsoidMatrixStep H w =
      if w = 0 then H
      else ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
        (H - (2 / ((n : ℝ) + 1) / ⟪w, H.toEuclideanLin w⟫_ℝ) •
          Matrix.vecMulVec (H *ᵥ w.ofLp) (H *ᵥ w.ofLp)) := rfl

/-- Zero cut leaves `ellipsoidMatrixStep` unchanged. -/
@[simp, grind =]
theorem ellipsoidMatrixStep_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidMatrixStep H 0 = H := by
  simp [ellipsoidMatrixStep_def]

/-- Formula for `ellipsoidMatrixStep` when `w ≠ 0`. -/
theorem ellipsoidMatrixStep_of_ne_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ellipsoidMatrixStep H w =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
        (H - (2 / ((n : ℝ) + 1) / ⟪w, H.toEuclideanLin w⟫_ℝ) •
          Matrix.vecMulVec (H *ᵥ w.ofLp) (H *ᵥ w.ofLp)) := by
  rw [ellipsoidMatrixStep_def, ite_eq_right_iff]; exact fun h ↦ absurd h hw

/-- Zero shape matrix is preserved by `ellipsoidMatrixStep`. -/
@[simp, grind =]
theorem ellipsoidMatrixStep_zero_matrix {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ellipsoidMatrixStep (0 : Matrix (Fin n) (Fin n) ℝ) w = 0 := by
  by_cases hw : w = 0 <;> simp [ellipsoidMatrixStep_def, hw]

/-- `ellipsoidMatrixStep` preserves matrix symmetry. -/
theorem isSymm_ellipsoidMatrixStep {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (w : EuclideanSpace ℝ (Fin n)) : (ellipsoidMatrixStep H w).IsSymm := by
  by_cases hw : w = 0
  · rwa [hw, ellipsoidMatrixStep_zero]
  · rw [ellipsoidMatrixStep_of_ne_zero H hw, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec, hH.eq]

private lemma quad_pos_of_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) : 0 < ⟪w, H.toEuclideanLin w⟫_ℝ := by
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
  have hwo : w.ofLp ≠ 0 := fun h ↦ hw (WithLp.ofLp_injective 2 h)
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hwo

private lemma cauchy_schwarz_posDef_inv {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (w y : EuclideanSpace ℝ (Fin n)) :
    ⟪w, y⟫_ℝ ^ 2 ≤ ⟪w, H.toEuclideanLin w⟫_ℝ * ⟪y, H⁻¹.toEuclideanLin y⟫_ℝ := by
  by_cases hw : w = 0
  · simp only [hw, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    exact mul_nonneg (by positivity)
      (by simpa only [star_trivial] using hH.inv.posSemidef.dotProduct_mulVec_nonneg y.ofLp)
  · have hq : 0 < ⟪w, H.toEuclideanLin w⟫_ℝ := quad_pos_of_posDef hH hw
    set q : ℝ := ⟪w, H.toEuclideanLin w⟫_ℝ
    set t : ℝ := ⟪w, y⟫_ℝ / q
    set z : EuclideanSpace ℝ (Fin n) := y - t • H.toEuclideanLin w
    have hHinvH : H⁻¹.toEuclideanLin (H.toEuclideanLin w) = w := by
      rw [← Matrix.mul_toEuclideanLin_apply,
        Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hquad : 0 ≤ ⟪z, H⁻¹.toEuclideanLin z⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      simpa only [star_trivial] using hH.inv.posSemidef.dotProduct_mulVec_nonneg z.ofLp
    have h1 : ⟪y, t • H⁻¹.toEuclideanLin (H.toEuclideanLin w)⟫_ℝ = t * ⟪w, y⟫_ℝ := by
      rw [real_inner_smul_right, hHinvH, real_inner_comm]
    have h2 : ⟪t • H.toEuclideanLin w, H⁻¹.toEuclideanLin y⟫_ℝ = t * ⟪w, y⟫_ℝ := by
      rw [real_inner_smul_left,
        Matrix.inner_toEuclideanLin_comm_of_isSymm hH.inv.isHermitian.isSymm,
        hHinvH, real_inner_comm]
    have h3 : ⟪t • H.toEuclideanLin w, t • H⁻¹.toEuclideanLin (H.toEuclideanLin w)⟫_ℝ =
        t ^ 2 * q := by
      rw [real_inner_smul_left, real_inner_smul_right, hHinvH, real_inner_comm]
      change t * (t * q) = t ^ 2 * q; ring
    have hexp : ⟪z, H⁻¹.toEuclideanLin z⟫_ℝ =
        ⟪y, H⁻¹.toEuclideanLin y⟫_ℝ - 2 * t * ⟪w, y⟫_ℝ + t ^ 2 * q := by
      dsimp only [z]
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]; ring
    rw [hexp] at hquad
    have hdiv : ⟪w, y⟫_ℝ ^ 2 / q = 2 * t * ⟪w, y⟫_ℝ - t ^ 2 * q := by
      dsimp only [t]; field_simp [hq.ne']; ring
    rw [mul_comm, ← div_le_iff₀ hq, hdiv]; linarith

/-- Explicit Sherman–Morrison inverse of `PaperLib.Optimization.ellipsoidMatrixStep H w` for
`2 ≤ n`, positive definite `H`, and `w ≠ 0`. -/
theorem inv_ellipsoidMatrixStep {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    (ellipsoidMatrixStep H w)⁻¹ =
      (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) • H⁻¹ +
        (2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * ⟪w, H.toEuclideanLin w⟫_ℝ)) •
          Matrix.vecMulVec w.ofLp w.ofLp := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2_sub : (n : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hn_add : (n : ℝ) + 1 ≠ 0 := by positivity
  have hq : 0 < ⟪w, H.toEuclideanLin w⟫_ℝ := quad_pos_of_posDef hH hw
  set q : ℝ := ⟪w, H.toEuclideanLin w⟫_ℝ; set u : Fin n → ℝ := H *ᵥ w.ofLp
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hHHinv := Matrix.mul_nonsing_inv H hH_unit
  have hHinvH := Matrix.nonsing_inv_mul H hH_unit
  have huHinv : u ᵥ* H⁻¹ = w.ofLp := by
    dsimp only [u]; rw [← Matrix.mulVec_transpose, hH.inv.isHermitian.isSymm.eq,
      Matrix.mulVec_mulVec, hHinvH, Matrix.one_mulVec]
  have hu_dot : u ⬝ᵥ w.ofLp = q := by
    dsimp only [q, u]; rw [Matrix.inner_toEuclideanLin_eq_dotProduct, dotProduct_comm]
  refine Matrix.inv_eq_right_inv ?_
  rw [ellipsoidMatrixStep_of_ne_zero H hw, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, hHHinv, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    huHinv, Matrix.vecMulVec_mul_vecMulVec, hu_dot, Matrix.vecMulVec_smul]
  have hc1 : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) = 1 := by
    field_simp [hn2_sub, hn_pos.ne']
  have hc2 : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * q)) -
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
        ((2 / ((n : ℝ) + 1) / q) * (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2)) -
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
        ((2 / ((n : ℝ) + 1) / q) * ((2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * q)) * q)) = 0 := by
    field_simp [hn2_sub, hn_pos.ne', hn_add, hq.ne']; ring
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc _ = (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2)) *
        (1 : Matrix (Fin n) (Fin n) ℝ) i j +
      (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * q)) -
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
          ((2 / ((n : ℝ) + 1) / q) * (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2)) -
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
          ((2 / ((n : ℝ) + 1) / q) * ((2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * q)) * q))) *
        Matrix.vecMulVec u w.ofLp i j := by ring
    _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [hc1, hc2, one_mul, zero_mul, add_zero]

/-- Hereditary positive definiteness of `PaperLib.Optimization.ellipsoidMatrixStep` for
`2 ≤ n`. -/
theorem posDef_ellipsoidMatrixStep {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (w : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidMatrixStep H w).PosDef := by
  by_cases hw : w = 0
  · rwa [hw, ellipsoidMatrixStep_zero]
  · have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq := quad_pos_of_posDef hH hw
    have hc1 : 0 < ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 := by
      have : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    have hc2 : 0 ≤ 2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * ⟪w, H.toEuclideanLin w⟫_ℝ) := by positivity
    have hMinv : ((ellipsoidMatrixStep H w)⁻¹).PosDef := by
      rw [inv_ellipsoidMatrixStep hn hH hw]
      exact (hH.inv.smul hc1).add_posSemidef
        ((Matrix.posSemidef_vecMulVec_self_star w.ofLp).smul hc2)
    have hM_unit : IsUnit (ellipsoidMatrixStep H w).det := by
      by_contra h0
      have hinv0 : (ellipsoidMatrixStep H w)⁻¹ = 0 := by
        rw [Matrix.inv_def, Ring.inverse_non_unit _ h0, zero_smul]
      rw [hinv0] at hMinv
      have hdiag : (0 : ℝ) < (0 : Matrix (Fin n) (Fin n) ℝ) ⟨0, by omega⟩ ⟨0, by omega⟩ :=
        hMinv.diag_pos
      simp at hdiag
    rw [← Matrix.nonsing_inv_nonsing_inv _ hM_unit]; exact hMinv.inv

/-- **Half-ellipsoid containment**: for `2 ≤ n` and `H.PosDef`, every `x ∈ quadraticEllipsoid c H`
in the half-space `⟪w, x - c⟫_ℝ ≤ 0` belongs to
`quadraticEllipsoid (ellipsoidCenterStep c H w) (ellipsoidMatrixStep H w)`. -/
theorem mem_quadraticEllipsoid_ellipsoidStep {n : ℕ} (hn : 2 ≤ n)
    {c x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (w : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Matrix.quadraticEllipsoid c H)
    (hwx : ⟪w, x - c⟫_ℝ ≤ 0) :
    x ∈ Matrix.quadraticEllipsoid (ellipsoidCenterStep c H w) (ellipsoidMatrixStep H w) := by
  by_cases hw : w = 0
  · simpa [hw] using hx
  · have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn_add : (0 : ℝ) < n + 1 := by linarith
    have hq := quad_pos_of_posDef hH hw
    set q : ℝ := ⟪w, H.toEuclideanLin w⟫_ℝ; set sq : ℝ := Real.sqrt q
    have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hq
    have hsq_sq : sq ^ 2 = q := Real.sq_sqrt hq.le
    set y : EuclideanSpace ℝ (Fin n) := x - c; set t : ℝ := ⟪w, y⟫_ℝ / sq
    have ht_nonpos : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hwx hsq_pos.le
    have hy_quad : ⟪y, H⁻¹.toEuclideanLin y⟫_ℝ ≤ 1 := Matrix.mem_quadraticEllipsoid_iff.mp hx
    have hcs := cauchy_schwarz_posDef_inv hH w y
    have ht_sq_le : t ^ 2 ≤ 1 := by
      rw [show t ^ 2 = ⟪w, y⟫_ℝ ^ 2 / q by dsimp only [t]; rw [div_pow, hsq_sq], div_le_one hq]
      nlinarith
    have ht_ge : -1 ≤ t := by
      have habs : |t| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr ht_sq_le
      exact (abs_le.mp habs).1
    set z : EuclideanSpace ℝ (Fin n) := y + (1 / (((n : ℝ) + 1) * sq)) • H.toEuclideanLin w
    have hz_eq : x - ellipsoidCenterStep c H w = z := by
      rw [ellipsoidCenterStep_of_ne_zero c H hw]; dsimp only [z, y, sq, q]
      rw [smul_smul, show (1 / ((n : ℝ) + 1)) * (1 / Real.sqrt ⟪w, H.toEuclideanLin w⟫_ℝ) =
        1 / (((n : ℝ) + 1) * Real.sqrt ⟪w, H.toEuclideanLin w⟫_ℝ) by
          field_simp [hn_add.ne', hsq_pos.ne']]
      abel
    have hHinvH : H⁻¹.toEuclideanLin (H.toEuclideanLin w) = w := by
      rw [← Matrix.mul_toEuclideanLin_apply,
        Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hquad_Hinv : ⟪z, H⁻¹.toEuclideanLin z⟫_ℝ =
        ⟪y, H⁻¹.toEuclideanLin y⟫_ℝ + 2 * t / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2 := by
      have h1 : ⟪y, H⁻¹.toEuclideanLin (H.toEuclideanLin w)⟫_ℝ = ⟪w, y⟫_ℝ := by
        rw [hHinvH, real_inner_comm]
      have h2 : ⟪H.toEuclideanLin w, H⁻¹.toEuclideanLin y⟫_ℝ = ⟪w, y⟫_ℝ := by
        rw [Matrix.inner_toEuclideanLin_comm_of_isSymm hH.inv.isHermitian.isSymm, h1]
      have h3 : ⟪H.toEuclideanLin w, H⁻¹.toEuclideanLin (H.toEuclideanLin w)⟫_ℝ = q := by
        rw [hHinvH, real_inner_comm]
      have hmap : H⁻¹.toEuclideanLin z = H⁻¹.toEuclideanLin y +
          (1 / (((n : ℝ) + 1) * sq)) • H⁻¹.toEuclideanLin (H.toEuclideanLin w) := by
        dsimp only [z]; rw [map_add, map_smul]
      rw [hmap, inner_add_right, real_inner_smul_right]; dsimp only [z]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2, h3]
      dsimp only [t]; field_simp [hn_add.ne', hsq_pos.ne']; rw [← hsq_sq]; ring
    have hinner_wz : ⟪w, z⟫_ℝ = sq * (t + 1 / ((n : ℝ) + 1)) := by
      dsimp only [z]; rw [inner_add_right, real_inner_smul_right]
      change ⟪w, y⟫_ℝ + (1 / (((n : ℝ) + 1) * sq)) * q = _
      dsimp only [t]; rw [← hsq_sq]; field_simp [hn_add.ne', hsq_pos.ne']
    have hvec_eval : ⟪z, (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin z⟫_ℝ = ⟪w, z⟫_ℝ ^ 2 := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
        dotProduct_smul, smul_eq_mul, dotProduct_comm z.ofLp w.ofLp]
      have hdot : w.ofLp ⬝ᵥ z.ofLp = ⟪w, z⟫_ℝ := by
        simpa using (Matrix.inner_toEuclideanLin_eq_dotProduct 1 w z).symm
      rw [hdot, _root_.sq]
    have hquad_step :
        ⟪z, (ellipsoidMatrixStep H w)⁻¹.toEuclideanLin z⟫_ℝ =
          (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) * ⟪z, H⁻¹.toEuclideanLin z⟫_ℝ +
            (2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * q)) *
              ⟪z, (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin z⟫_ℝ := by
      have hlin : (ellipsoidMatrixStep H w)⁻¹.toEuclideanLin z =
          (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) • H⁻¹.toEuclideanLin z +
            (2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * q)) •
              (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin z := by
        rw [inv_ellipsoidMatrixStep hn hH hw]
        simp only [Matrix.toEuclideanLin, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply]
        rfl
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [Matrix.mem_quadraticEllipsoid_iff, hz_eq, hquad_step, hquad_Hinv, hvec_eval, hinner_wz]
    have hc1_nonneg : 0 ≤ ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 := by
      have : 0 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    have hstep1 : ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 *
          (⟪y, H⁻¹.toEuclideanLin y⟫_ℝ + 2 * t / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2) ≤
        ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 *
          (1 + 2 * t / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2) := by gcongr
    have hstep2 : ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 *
          (1 + 2 * t / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) ^ 2) +
        2 * ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * q) * (sq * (t + 1 / ((n : ℝ) + 1))) ^ 2 =
        1 + 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 * (t * (1 + t)) := by
      rw [mul_pow, hsq_sq]; field_simp [hn_pos.ne', hn_add.ne', hq.ne']; ring
    have ht_prod : 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 * (t * (1 + t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg ht_nonpos (by linarith))
    linarith

end EllipsoidStep

/-! ### 3. Determinant contraction and Lebesgue volume -/

section EllipsoidVolume

private lemma strictMonoOn_Ico_zero_one {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < g' t) : StrictMonoOn g (Set.Ico 0 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact (hderiv t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact hpos t ht)

private lemma sq_lt_one_sub_mul_log_add_one_add_mul_log {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t ^ 2 < (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
  let g₁ : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
  let g₁' : ℝ → ℝ := fun x ↦ 2 * x ^ 2 / ((1 + x) * (1 - x))
  have hg₁_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g₁ (g₁' x) x := fun x hx ↦ by
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log h1px
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).log h1mx
    convert (hd1.sub hd2).sub (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) using 1
    dsimp only [g₁']; field_simp [h1px, h1mx]; ring
  have hg₁_mono := strictMonoOn_Ico_zero_one hg₁_deriv fun x hx ↦ by
    have : 0 < 1 + x := by linarith [hx.1]
    have : 0 < 1 - x := by linarith [hx.2]
    have : 0 < x ^ 2 := sq_pos_of_pos hx.1
    dsimp only [g₁']; positivity
  let g₂ : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) - x ^ 2
  have hg₂_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g₂ (g₁ x) x := fun x hx ↦ by
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hm : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hp : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    convert ((hm.mul (by simpa using hm.log h1mx)).add
      (hp.mul (by simpa using hp.log h1px))).sub (by simpa using hasDerivAt_pow 2 x) using 1
    dsimp only [g₁]; field_simp [h1px, h1mx]; ring
  have hg₂_mono := strictMonoOn_Ico_zero_one hg₂_deriv fun x hx ↦ by
    have h0 : g₁ 0 = 0 := by simp [g₁]
    rw [← h0]; exact hg₁_mono ⟨le_rfl, zero_lt_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hg₂0 : g₂ 0 = 0 := by simp [g₂]
  have hlt := hg₂_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
  rw [hg₂0] at hlt; linarith

/-- Exact determinant formula for `PaperLib.Optimization.ellipsoidMatrixStep` when `2 ≤ n`,
`H.PosDef`, and `w ≠ 0`. -/
theorem det_ellipsoidMatrixStep {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    (ellipsoidMatrixStep H w).det =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (1 - 2 / ((n : ℝ) + 1)) * H.det := by
  have hq := quad_pos_of_posDef hH hw; set q := ⟪w, H.toEuclideanLin w⟫_ℝ
  set u := H *ᵥ w.ofLp
  have hH_unit : IsUnit H :=
    (Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hH.det_pos.ne')
  have hHu : H⁻¹ *ᵥ u = w.ofLp := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'), Matrix.one_mulVec]
  have hu_dot : u ⬝ᵥ w.ofLp = q := by
    dsimp only [q, u]; rw [Matrix.inner_toEuclideanLin_eq_dotProduct, dotProduct_comm]
  have hcoeff : 1 + -(2 / ((n : ℝ) + 1) / q) * q = 1 - 2 / ((n : ℝ) + 1) := by
    field_simp [hq.ne']; ring
  rw [ellipsoidMatrixStep_of_ne_zero H hw, Matrix.det_smul, Fintype.card_fin,
    show H - (2 / ((n : ℝ) + 1) / q) • Matrix.vecMulVec u u =
      H + Matrix.vecMulVec ((-(2 / ((n : ℝ) + 1) / q)) • u) u by
      rw [Matrix.smul_vecMulVec, neg_smul, sub_eq_add_neg],
    Matrix.det_add_vecMulVec hH_unit, Matrix.mulVec_smul, hHu, dotProduct_smul, smul_eq_mul,
    hu_dot, hcoeff]
  ring

/-- Strict exponential determinant contraction
`det (ellipsoidMatrixStep H w) < exp (-1 / n) * det H` for `2 ≤ n`, `H.PosDef`, and `w ≠ 0`. -/
theorem det_ellipsoidMatrixStep_lt {n : ℕ} (hn : 2 ≤ n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    (ellipsoidMatrixStep H w).det < Real.exp (-(1 / (n : ℝ))) * H.det := by
  rw [det_ellipsoidMatrixStep hn hH hw]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
  set t : ℝ := 1 / (n : ℝ); have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one hn_pos]; linarith
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1; have h1pt : 0 < 1 + t := by linarith
  have hfac1 : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) = ((1 - t) * (1 + t))⁻¹ := by
    dsimp only [t]; field_simp [hn_pos.ne', hn2_ne]; ring
  have hfac2 : 1 - 2 / ((n : ℝ) + 1) = (1 - t) / (1 + t) := by
    dsimp only [t]; field_simp [hn_pos.ne', hnp1_ne]; ring
  set ρ : ℝ := ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (1 - 2 / ((n : ℝ) + 1))
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; rw [hfac1, hfac2]; positivity
  have hlog_ρ : Real.log ρ < -t := by
    have hlog_eq : Real.log ρ =
        -((n : ℝ) * (Real.log (1 - t) + Real.log (1 + t))) +
          (Real.log (1 - t) - Real.log (1 + t)) := by
      dsimp only [ρ]
      rw [hfac1, hfac2, Real.log_mul (pow_ne_zero _ (inv_ne_zero (mul_pos h1mt h1pt).ne'))
          (div_pos h1mt h1pt).ne', Real.log_pow, Real.log_inv, Real.log_mul h1mt.ne' h1pt.ne',
        Real.log_div h1mt.ne' h1pt.ne']; ring
    have hdiv : t < ((1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t)) / t := by
      rw [lt_div_iff₀ ht0]; simpa only [sq] using sq_lt_one_sub_mul_log_add_one_add_mul_log ht0 ht1
    have hrewrite : -((n : ℝ) * (Real.log (1 - t) + Real.log (1 + t))) +
          (Real.log (1 - t) - Real.log (1 + t)) =
        -(((1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t)) / t) := by
      rw [show (n : ℝ) = 1 / t by dsimp only [t]; rw [one_div_one_div]]; field_simp [ht0.ne']; ring
    rw [hlog_eq, hrewrite]; linarith
  exact mul_lt_mul_of_pos_right ((Real.log_lt_iff_lt_exp hρ_pos).mp hlog_ρ) hH.det_pos

/-- Exact Lebesgue volume of a positive-definite quadratic ellipsoid `Matrix.quadraticEllipsoid c H`
on `EuclideanSpace ℝ (Fin n)`: `√H.det` times the unit closed-ball volume. -/
theorem volume_quadraticEllipsoid {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    MeasureTheory.volume (Matrix.quadraticEllipsoid c H) =
      ENNReal.ofReal (Real.sqrt H.det) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨E, -, -, hE⟩ := hH.posSemidef.exists_isLowerTriangular_mul_transpose_self
  have himg : Matrix.quadraticEllipsoid c H = (fun x ↦ c + x) ''
      ((E.toEuclideanLin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Matrix.quadraticEllipsoid_eq_factorizedEllipsoid c hH hE, Matrix.factorizedEllipsoid_def,
      Set.image_image]
  have hdet_lin :
      LinearMap.det (E.toEuclideanLin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        E.det := by
    change LinearMap.det (Matrix.toLpLin 2 2 E :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = E.det
    exact LinearMap.det_toLpLin 2 E
  have hdet_sqrt : |E.det| = Real.sqrt H.det := by
    rw [show H.det = E.det ^ 2 by rw [hE, Matrix.det_mul, Matrix.det_transpose, sq],
      Real.sqrt_sq_eq_abs]
  rw [himg, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet_lin,
    hdet_sqrt]

end EllipsoidVolume

/-! ### 4. Cut oracle, rollout, best point, and convergence -/

section EllipsoidConvergence

/-- Feasibility-and-subgradient cut oracle on `Metric.closedBall c₀ R`: returns `subgrad c` when
`c ∈ Metric.closedBall c₀ R`, and the radial feasibility cut `c - c₀` otherwise. -/
@[expose]
noncomputable def ellipsoidCut {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @ite _ (c ∈ Metric.closedBall c₀ R) (Classical.propDecidable _) (subgrad c) (c - c₀)

/-- Definitional unfolding of `PaperLib.Optimization.ellipsoidCut`. -/
lemma ellipsoidCut_def {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) :
    ellipsoidCut c₀ R subgrad c =
      @ite _ (c ∈ Metric.closedBall c₀ R) (Classical.propDecidable _) (subgrad c) (c - c₀) := rfl

/-- On `Metric.closedBall c₀ R`, `ellipsoidCut` returns `subgrad c`. -/
theorem ellipsoidCut_of_mem {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ Metric.closedBall c₀ R) :
    ellipsoidCut c₀ R subgrad c = subgrad c := by
  classical
  rw [ellipsoidCut_def, ite_eq_left_iff]; exact fun h ↦ absurd hc h

/-- Outside `Metric.closedBall c₀ R`, `ellipsoidCut` returns the feasibility cut `c - c₀`. -/
theorem ellipsoidCut_of_notMem {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∉ Metric.closedBall c₀ R) :
    ellipsoidCut c₀ R subgrad c = c - c₀ := by
  classical
  rw [ellipsoidCut_def, ite_eq_right_iff]; exact fun h ↦ absurd h hc

/-- Trajectory `(c_k, H_k)` of the ellipsoid method starting at `(c₀, R^2 • 1)` with cut oracle
`ellipsoidCut c₀ R subgrad`. -/
@[expose]
noncomputable def ellipsoidIter {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
  | 0 => (c₀, (R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  | k + 1 =>
    let st := ellipsoidIter c₀ R subgrad k; let w := ellipsoidCut c₀ R subgrad st.1
    (ellipsoidCenterStep st.1 st.2 w, ellipsoidMatrixStep st.2 w)

/-- Initial iterate of `PaperLib.Optimization.ellipsoidIter`. -/
@[simp, grind =]
theorem ellipsoidIter_zero {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ellipsoidIter c₀ R subgrad 0 = (c₀, (R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- Recursive step of `PaperLib.Optimization.ellipsoidIter`. -/
@[simp, grind =]
theorem ellipsoidIter_succ {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ellipsoidIter c₀ R subgrad (k + 1) =
      (ellipsoidCenterStep (ellipsoidIter c₀ R subgrad k).1
        (ellipsoidIter c₀ R subgrad k).2
        (ellipsoidCut c₀ R subgrad (ellipsoidIter c₀ R subgrad k).1),
      ellipsoidMatrixStep (ellipsoidIter c₀ R subgrad k).2
        (ellipsoidCut c₀ R subgrad (ellipsoidIter c₀ R subgrad k).1)) := rfl

/-- When `R = 0`, every iterate of `ellipsoidIter` stays at `(c₀, 0)`. -/
theorem ellipsoidIter_eq_of_zero_radius {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n))
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ellipsoidIter c₀ 0 subgrad k = (c₀, 0) := by
  induction k with | zero => simp | succ k ih => simp [ellipsoidIter_succ, ih]

/-- For `2 ≤ n` and `0 < R`, every shape matrix along `ellipsoidIter` is positive definite. -/
theorem posDef_ellipsoidIter_snd {n : ℕ} (hn : 2 ≤ n) (c₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : (ellipsoidIter c₀ R subgrad k).2.PosDef := by
  induction k with
  | zero => rw [ellipsoidIter_zero]; exact Matrix.PosDef.one.smul (sq_pos_of_pos hR)
  | succ k ih => rw [ellipsoidIter_succ]; exact posDef_ellipsoidMatrixStep hn ih _

/-- Best feasible iterate among `{k ∈ Finset.range (N + 1) | (ellipsoidIter ... k).1 ∈ ball}`,
minimizing `f`, defaulting to `c₀` when no iterate lies in the ball. -/
@[expose]
noncomputable def ellipsoidBestPoint {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let S : Finset ℕ :=
    @Finset.filter ℕ (fun k ↦ (ellipsoidIter c₀ R subgrad k).1 ∈ Metric.closedBall c₀ R)
      (Classical.decPred _) (Finset.range (N + 1))
  if hS : S.Nonempty then
    (ellipsoidIter c₀ R subgrad
      (S.exists_min_image (fun k ↦ f (ellipsoidIter c₀ R subgrad k).1) hS).choose).1
  else c₀

/-- Definitional unfolding of `PaperLib.Optimization.ellipsoidBestPoint`. -/
lemma ellipsoidBestPoint_def {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    ellipsoidBestPoint c₀ R f subgrad N =
      let S : Finset ℕ :=
        @Finset.filter ℕ (fun k ↦ (ellipsoidIter c₀ R subgrad k).1 ∈ Metric.closedBall c₀ R)
          (Classical.decPred _) (Finset.range (N + 1))
      if hS : S.Nonempty then
        (ellipsoidIter c₀ R subgrad
          (S.exists_min_image (fun k ↦ f (ellipsoidIter c₀ R subgrad k).1) hS).choose).1
      else c₀ := rfl

private lemma zero_mem_feasible_filter {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    0 ∈ @Finset.filter ℕ (fun k ↦ (ellipsoidIter c₀ R subgrad k).1 ∈ Metric.closedBall c₀ R)
      (Classical.decPred _) (Finset.range (N + 1)) := by
  rw [@Finset.mem_filter]; exact ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simpa using hR⟩

/-- Whenever `0 ≤ R`, `PaperLib.Optimization.ellipsoidBestPoint` belongs to
`Metric.closedBall c₀ R`. -/
theorem ellipsoidBestPoint_mem_closedBall {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    ellipsoidBestPoint c₀ R f subgrad N ∈ Metric.closedBall c₀ R := by
  rw [ellipsoidBestPoint_def]
  set S : Finset ℕ :=
    @Finset.filter ℕ (fun k ↦ (ellipsoidIter c₀ R subgrad k).1 ∈ Metric.closedBall c₀ R)
      (Classical.decPred _) (Finset.range (N + 1))
  have hS : S.Nonempty := ⟨0, zero_mem_feasible_filter c₀ hR subgrad N⟩
  change (if h : S.Nonempty then _ else _) ∈ _; simp only [hS, ↓reduceDIte]
  have hmem := (S.exists_min_image (fun k ↦ f (ellipsoidIter c₀ R subgrad k).1) hS).choose_spec.1
  rw [@Finset.mem_filter] at hmem; exact hmem.2

/-- Whenever `0 ≤ R`, `f (ellipsoidBestPoint ...)` is at most `f (ellipsoidIter ... k).1` for
every feasible step `k ≤ N`. -/
theorem apply_ellipsoidBestPoint_le {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {N k : ℕ} (hkN : k ≤ N)
    (hk_mem : (ellipsoidIter c₀ R subgrad k).1 ∈ Metric.closedBall c₀ R) :
    f (ellipsoidBestPoint c₀ R f subgrad N) ≤ f (ellipsoidIter c₀ R subgrad k).1 := by
  rw [ellipsoidBestPoint_def]
  set S : Finset ℕ :=
    @Finset.filter ℕ (fun j ↦ (ellipsoidIter c₀ R subgrad j).1 ∈ Metric.closedBall c₀ R)
      (Classical.decPred _) (Finset.range (N + 1))
  have hS : S.Nonempty := ⟨0, zero_mem_feasible_filter c₀ hR subgrad N⟩
  change f (if h : S.Nonempty then _ else _) ≤ _; simp only [hS, ↓reduceDIte]
  have hkS : k ∈ S := by
    rw [@Finset.mem_filter]; exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), hk_mem⟩
  exact (S.exists_min_image (fun j ↦ f (ellipsoidIter c₀ R subgrad j).1) hS).choose_spec.2 k hkS

/-- Whenever `0 ≤ R`, `f (ellipsoidBestPoint ...)` does not exceed the initial value `f c₀`. -/
theorem apply_ellipsoidBestPoint_le_center {n : ℕ} (c₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    f (ellipsoidBestPoint c₀ R f subgrad N) ≤ f c₀ := by
  simpa using apply_ellipsoidBestPoint_le c₀ hR f subgrad (Nat.zero_le N) (by simpa using hR)

private lemma exists_exit_step_of_mem_notMem {α : Type*} {E : ℕ → Set α} {y : α} {N : ℕ}
    (h0 : y ∈ E 0) (hN : y ∉ E N) : ∃ k < N, y ∈ E k ∧ y ∉ E (k + 1) := by
  induction N with
  | zero => exact absurd h0 hN
  | succ N ih =>
    by_cases hEN : y ∈ E N
    · exact ⟨N, Nat.lt_succ_self N, hEN, hN⟩
    · obtain ⟨k, hkN, hk1, hk2⟩ := ih hEN; exact ⟨k, hkN.trans (Nat.lt_succ_self N), hk1, hk2⟩

private lemma image_homothetic_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xStar c₀ : E) {R θ : ℝ} (hθ : 0 < θ) :
    (fun z : E ↦ (1 - θ) • xStar + θ • z) '' Metric.closedBall c₀ R =
      Metric.closedBall ((1 - θ) • xStar + θ • c₀) (θ * R) := by
  ext y; rw [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [mem_closedBall_iff_norm] at hz ⊢
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hθ.le]
    exact mul_le_mul_of_nonneg_left hz hθ.le
  · intro hy; rw [mem_closedBall_iff_norm] at hy
    refine ⟨c₀ + θ⁻¹ • (y - ((1 - θ) • xStar + θ • c₀)), ?_, ?_⟩
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hθ).le]
      exact (inv_mul_le_iff₀ hθ).mpr hy
    · rw [smul_add, smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]; abel

private lemma det_ellipsoidIter_lt {n : ℕ} (hn : 2 ≤ n) (c₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {N : ℕ} (hN : 1 ≤ N)
    (hcut : ∀ k < N, ellipsoidCut c₀ R subgrad (ellipsoidIter c₀ R subgrad k).1 ≠ 0) :
    (ellipsoidIter c₀ R subgrad N).2.det < Real.exp (-((N : ℝ) / (n : ℝ))) * R ^ (2 * n) := by
  have hle : ∀ k ≤ N, (ellipsoidIter c₀ R subgrad k).2.det ≤
      Real.exp (-((k : ℝ) / (n : ℝ))) * R ^ (2 * n) := by
    intro k hkN
    induction k with
    | zero =>
      rw [ellipsoidIter_zero, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, one_mul, pow_mul]
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hkN
      have hstep := det_ellipsoidMatrixStep_lt hn (posDef_ellipsoidIter_snd hn c₀ hR subgrad k)
        (hcut k hk_lt)
      have hcast : -(((k + 1 : ℕ) : ℝ) / (n : ℝ)) = -(1 / (n : ℝ)) + -((k : ℝ) / (n : ℝ)) := by
        push_cast; ring
      rw [ellipsoidIter_succ, hcast, Real.exp_add, mul_assoc]
      exact hstep.le.trans (mul_le_mul_of_nonneg_left (ih hk_lt.le) (Real.exp_pos _).le)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  have hstep := det_ellipsoidMatrixStep_lt hn (posDef_ellipsoidIter_snd hn c₀ hR subgrad m)
    (hcut m (Nat.lt_succ_self m))
  have hcast : -(((m + 1 : ℕ) : ℝ) / (n : ℝ)) = -(1 / (n : ℝ)) + -((m : ℝ) / (n : ℝ)) := by
    push_cast; ring
  rw [ellipsoidIter_succ, hcast, Real.exp_add, mul_assoc]
  exact hstep.trans_le (mul_le_mul_of_nonneg_left (hle m (Nat.le_succ m)) (Real.exp_pos _).le)

/-- **Convergence of the ellipsoid method with approximate $\delta$-subgradients**: for `2 ≤ n`,
`0 ≤ R`, `0 ≤ δ`, `0 ≤ B`, `1 ≤ N`, a convex objective `f` on `Metric.closedBall c₀ R`, a
`δ`-subgradient oracle `subgrad` on `Metric.closedBall c₀ R`, and `xStar ∈ Metric.closedBall c₀ R`
with `∀ x ∈ closedBall c₀ R, f x - f xStar ≤ B`, the best feasible iterate satisfies
`f (ellipsoidBestPoint c₀ R f subgrad N) - f xStar ≤ B * exp (-N / (2 * n ^ 2)) + δ`. -/
theorem ellipsoidBestPoint_sub_le {n : ℕ} (hn : 2 ≤ n) (c₀ : EuclideanSpace ℝ (Fin n))
    {R δ B : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {subgrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ConvexOn ℝ (Metric.closedBall c₀ R) f)
    (hsub : ∀ x ∈ Metric.closedBall c₀ R,
      IsApproxSubgradOn δ (Metric.closedBall c₀ R) f x (subgrad x))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ Metric.closedBall c₀ R)
    (hbound : ∀ x ∈ Metric.closedBall c₀ R, f x - f xStar ≤ B)
    {N : ℕ} (hN : 1 ≤ N) :
    f (ellipsoidBestPoint c₀ R f subgrad N) - f xStar ≤
      B * Real.exp (-(N : ℝ) / (2 * (n : ℝ) ^ 2)) + δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rcases hR.eq_or_lt with rfl | hRpos
  · have hxStar_eq : xStar = c₀ := sub_eq_zero.mp (by simpa using mem_closedBall_iff_norm.mp hxStar)
    have hbest := apply_ellipsoidBestPoint_le_center c₀ le_rfl f subgrad N
    rw [hxStar_eq]; have : 0 ≤ B * Real.exp (-(N : ℝ) / (2 * (n : ℝ) ^ 2)) + δ := by positivity
    linarith
  · by_cases hzero : ∃ k < N, (ellipsoidIter c₀ R subgrad k).1 ∈ Metric.closedBall c₀ R ∧
        subgrad (ellipsoidIter c₀ R subgrad k).1 = 0
    · obtain ⟨k, hkN, hk_mem, hwk⟩ := hzero
      have hbest := apply_ellipsoidBestPoint_le c₀ hR f subgrad hkN.le hk_mem
      have hgap := (hsub _ hk_mem).sub_le_of_zero hwk xStar hxStar
      have hBexp : 0 ≤ B * Real.exp (-(N : ℝ) / (2 * (n : ℝ) ^ 2)) := by positivity
      linarith
    · push Not at hzero
      have hcut_ne : ∀ k < N, ellipsoidCut c₀ R subgrad (ellipsoidIter c₀ R subgrad k).1 ≠ 0 :=
        fun k hkN ↦ by
          by_cases hk_mem : (ellipsoidIter c₀ R subgrad k).1 ∈ Metric.closedBall c₀ R
          · rw [ellipsoidCut_of_mem c₀ subgrad hk_mem]; exact hzero k hkN hk_mem
          · rw [ellipsoidCut_of_notMem c₀ subgrad hk_mem]
            intro h0; apply hk_mem; rw [mem_closedBall_iff_norm, h0, norm_zero]; exact hR
      have hdet_N := det_ellipsoidIter_lt hn c₀ hRpos subgrad hN hcut_ne
      set θ : ℝ := Real.exp (-(N : ℝ) / (2 * (n : ℝ) ^ 2))
      have hθ_pos : 0 < θ := Real.exp_pos _
      have hθ_le : θ ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (N : ℝ) / (2 * (n : ℝ) ^ 2) := by positivity
        linarith [show -(N : ℝ) / (2 * (n : ℝ) ^ 2) = -((N : ℝ) / (2 * (n : ℝ) ^ 2)) by ring])
      set c_θ : EuclideanSpace ℝ (Fin n) := (1 - θ) • xStar + θ • c₀
      set S_θ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall c_θ (θ * R)
      set E_k : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
        Matrix.quadraticEllipsoid (ellipsoidIter c₀ R subgrad k).1 (ellipsoidIter c₀ R subgrad k).2
      have hvol_B1_pos :
          0 < MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        (Metric.isOpen_ball.measure_pos MeasureTheory.volume
          ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
          (measure_mono Metric.ball_subset_closedBall)
      have hvol_B1_ne_top :
          MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top.ne
      have hsqrt_lt : Real.sqrt (ellipsoidIter c₀ R subgrad N).2.det < (θ * R) ^ n := by
        have hpow_sq : ((θ * R) ^ n) ^ 2 = Real.exp (-((N : ℝ) / (n : ℝ))) * R ^ (2 * n) := by
          have htheta : (θ ^ n) ^ 2 = Real.exp (-((N : ℝ) / (n : ℝ))) := by
            rw [← pow_mul, ← Real.exp_nat_mul]; congr 1
            rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn_pos.ne']
          rw [mul_pow, mul_pow, htheta, ← pow_mul, mul_comm n 2]
        rw [← Real.sqrt_sq (pow_nonneg (mul_pos hθ_pos hRpos).le n), hpow_sq]
        exact Real.sqrt_lt_sqrt (posDef_ellipsoidIter_snd hn c₀ hRpos subgrad N).det_pos.le hdet_N
      have hvol_EN : MeasureTheory.volume (E_k N) < MeasureTheory.volume S_θ := by
        have hvolE := volume_quadraticEllipsoid (ellipsoidIter c₀ R subgrad N).1
          (posDef_ellipsoidIter_snd hn c₀ hRpos subgrad N)
        have hvolS : MeasureTheory.volume S_θ = ENNReal.ofReal ((θ * R) ^ n) *
            MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          simpa only [finrank_euclideanSpace_fin] using
            Measure.addHaar_closedBall' MeasureTheory.volume c_θ (mul_pos hθ_pos hRpos).le
        dsimp only [E_k]; rw [hvolE, hvolS]
        exact ENNReal.mul_lt_mul_left hvol_B1_pos.ne' hvol_B1_ne_top
          ((ENNReal.ofReal_lt_ofReal_iff (pow_pos (mul_pos hθ_pos hRpos) n)).mpr hsqrt_lt)
      obtain ⟨y, hyS, hy_not_EN⟩ :=
        Set.not_subset.mp fun hsub_EN ↦ hvol_EN.not_ge (measure_mono hsub_EN)
      have hy_img : y ∈ (fun z ↦ (1 - θ) • xStar + θ • z) '' Metric.closedBall c₀ R := by
        rwa [image_homothetic_closedBall xStar c₀ hθ_pos]
      obtain ⟨z, hz_mem, rfl⟩ := hy_img
      set y_pt : EuclideanSpace ℝ (Fin n) := (1 - θ) • xStar + θ • z
      have hy_mem_ball : y_pt ∈ Metric.closedBall c₀ R := (convex_closedBall c₀ R) hxStar hz_mem
        (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
      have hy_E0 : y_pt ∈ E_k 0 := by
        dsimp only [E_k]; rw [ellipsoidIter_zero, quadraticEllipsoid_smul_one c₀ hRpos]
        exact hy_mem_ball
      obtain ⟨k, hkN, hy_Ek, hy_not_Esucc⟩ := exists_exit_step_of_mem_notMem hy_E0 hy_not_EN
      have hPk := posDef_ellipsoidIter_snd hn c₀ hRpos subgrad k
      have hinner_pos : 0 < ⟪ellipsoidCut c₀ R subgrad (ellipsoidIter c₀ R subgrad k).1,
          y_pt - (ellipsoidIter c₀ R subgrad k).1⟫_ℝ := by
        by_contra hle; push Not at hle
        exact hy_not_Esucc (mem_quadraticEllipsoid_ellipsoidStep hn hPk _ hy_Ek hle)
      have hck_mem : (ellipsoidIter c₀ R subgrad k).1 ∈ Metric.closedBall c₀ R := by
        by_contra hck_not
        rw [ellipsoidCut_of_notMem c₀ subgrad hck_not] at hinner_pos
        set ck := (ellipsoidIter c₀ R subgrad k).1
        have hck_norm : R < ‖ck - c₀‖ :=
          not_le.mp (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hck_not)
        have hy_norm : ‖y_pt - c₀‖ ≤ R := mem_closedBall_iff_norm.mp hy_mem_ball
        have hcs := real_inner_le_norm (ck - c₀) (y_pt - c₀)
        have hinner_eq : ⟪ck - c₀, y_pt - ck⟫_ℝ = ⟪ck - c₀, y_pt - c₀⟫_ℝ - ‖ck - c₀‖ ^ 2 := by
          rw [show y_pt - ck = (y_pt - c₀) - (ck - c₀) by abel, inner_sub_right,
            real_inner_self_eq_norm_sq]
        have hck_pos : 0 < ‖ck - c₀‖ := hR.trans_lt hck_norm
        have hprod_lt : ‖ck - c₀‖ * ‖y_pt - c₀‖ < ‖ck - c₀‖ ^ 2 := by nlinarith
        linarith
      rw [ellipsoidCut_of_mem c₀ subgrad hck_mem] at hinner_pos
      have hsub_y := (hsub _ hck_mem).le_apply hy_mem_ball
      have hfy_conv : f y_pt ≤ (1 - θ) * f xStar + θ * f z := by
        simpa only [smul_eq_mul] using
          hf.2 hxStar hz_mem (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
      have hfz := hbound z hz_mem
      have hbest := apply_ellipsoidBestPoint_le c₀ hR f subgrad hkN.le hck_mem
      have hθB : (1 - θ) * f xStar + θ * f z - f xStar = θ * (f z - f xStar) := by ring
      have hθB_le : θ * (f z - f xStar) ≤ θ * B := mul_le_mul_of_nonneg_left hfz hθ_pos.le
      linarith

private lemma mul_exp_neg_div_eighteen_le {B t : ℝ} (hB : 0 ≤ B) (ht : 0 < t) {N : ℕ}
    (hN : ⌈18 * Real.log (2 * B / t)⌉₊ ≤ N) :
    B * Real.exp (-(N : ℝ) / 18) ≤ t / 2 := by
  rcases hB.eq_or_lt with rfl | hBpos
  · simp only [zero_mul]; positivity
  · have hlog_le : 18 * Real.log (2 * B / t) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have hexp_arg : -(N : ℝ) / 18 ≤ Real.log (t / (2 * B)) := by
      rw [show Real.log (t / (2 * B)) = -Real.log (2 * B / t) by rw [← Real.log_inv, inv_div]]
      linarith
    have hexp_le : Real.exp (-(N : ℝ) / 18) ≤ t / (2 * B) :=
      (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (by positivity))
    calc B * Real.exp (-(N : ℝ) / 18) ≤ B * (t / (2 * B)) :=
          mul_le_mul_of_nonneg_left hexp_le hBpos.le
      _ = t / 2 := by field_simp [hBpos.ne']

/-- **3D logarithmic iteration complexity**: in dimension `n = 3`, with `0 ≤ R`, `0 < ε`,
`0 ≤ δ ≤ ε / 2`, `0 ≤ B`, and `max 1 ⌈18 * Real.log (2 * B / ε)⌉₊ ≤ N`, the ellipsoid method
achieves `f (ellipsoidBestPoint c₀ R f subgrad N) - f xStar ≤ ε`. -/
theorem ellipsoidBestPoint_fin_three_sub_le_eps (c₀ : EuclideanSpace ℝ (Fin 3))
    {R ε δ B : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hδ : 0 ≤ δ) (hδε : δ ≤ ε / 2) (hB : 0 ≤ B)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {subgrad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ConvexOn ℝ (Metric.closedBall c₀ R) f)
    (hsub : ∀ x ∈ Metric.closedBall c₀ R,
      IsApproxSubgradOn δ (Metric.closedBall c₀ R) f x (subgrad x))
    {xStar : EuclideanSpace ℝ (Fin 3)} (hxStar : xStar ∈ Metric.closedBall c₀ R)
    (hbound : ∀ x ∈ Metric.closedBall c₀ R, f x - f xStar ≤ B)
    {N : ℕ} (hN : max 1 ⌈18 * Real.log (2 * B / ε)⌉₊ ≤ N) :
    f (ellipsoidBestPoint c₀ R f subgrad N) - f xStar ≤ ε := by
  have hconv := ellipsoidBestPoint_sub_le (by decide : 2 ≤ 3) c₀ hR hδ hB hf hsub hxStar hbound
    ((le_max_left 1 _).trans hN)
  norm_num at hconv
  have hBexp := mul_exp_neg_div_eighteen_le hB hε ((le_max_right 1 _).trans hN)
  linarith

end EllipsoidConvergence

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness on `EuclideanSpace ℝ (Fin 3)` combining inexact-gradient conversion on
the unit ball (`δ₁ = 1 / 8`, `δ = 1 / 4`) with the 3D logarithmic complexity theorem for
`ε = 1 / 2`. -/
private theorem exists_ellipsoid_fin_three_witness :
    ∃ (c₀ : EuclideanSpace ℝ (Fin 3)) (R ε δ B : ℝ)
      (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (subgrad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (xStar : EuclideanSpace ℝ (Fin 3)) (N : ℕ),
      0 ≤ R ∧ 0 < ε ∧ 0 ≤ δ ∧ δ ≤ ε / 2 ∧ 0 ≤ B ∧
        ConvexOn ℝ (Metric.closedBall c₀ R) f ∧
        (∀ x ∈ Metric.closedBall c₀ R,
          IsApproxSubgradOn δ (Metric.closedBall c₀ R) f x (subgrad x)) ∧
        xStar ∈ Metric.closedBall c₀ R ∧
        (∀ x ∈ Metric.closedBall c₀ R, f x - f xStar ≤ B) ∧
        ellipsoidBestPoint c₀ R f subgrad N ∈ Metric.closedBall c₀ R ∧
        f (ellipsoidBestPoint c₀ R f subgrad N) - f xStar ≤ ε := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let err : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (1 / 8 : ℝ), 0]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ⟪e₀, x⟫_ℝ
  let subgrad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₀ + err
  let N : ℕ := max 1 ⌈18 * Real.log (2 * 2 / (1 / 2 : ℝ))⌉₊
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_three]
  have herr : ‖err‖ = 1 / 8 := by
    have hsq : ‖err‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [err, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg err]
  have hf_conv : ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) f :=
    ⟨convex_closedBall 0 1, fun x _ y _ a b _ _ _ ↦ by
      simp only [f, inner_add_right, real_inner_smul_right, smul_eq_mul]; rfl⟩
  have hsub : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsApproxSubgradOn (1 / 4) (Metric.closedBall 0 1) f x (subgrad x) := fun x hx ↦ by
    simpa only [show (2 : ℝ) * 1 * (1 / 8) = 1 / 4 by norm_num] using
      isApproxSubgradOn_closedBall_of_norm_sub_le (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one
        (by norm_num : (0 : ℝ) ≤ 1 / 8) hf_conv hx ((innerSL ℝ e₀).hasFDerivAt)
        (by simp only [subgrad, add_sub_cancel_left, herr, le_rfl])
  have hxStar : -e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_iff_norm, sub_zero, norm_neg, he₀]
  have hbound : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, f x - f (-e₀) ≤ 2 := by
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 := by simpa only [sub_zero] using mem_closedBall_iff_norm.mp hx
    have hnorm_sum : ‖x + e₀‖ ≤ 2 := (norm_add_le x e₀).trans (by linarith)
    calc f x - f (-e₀) = ⟪e₀, x + e₀⟫_ℝ := by simp [f, inner_add_right, inner_neg_right]
      _ ≤ ‖e₀‖ * ‖x + e₀‖ := real_inner_le_norm e₀ (x + e₀)
      _ ≤ 1 * 2 := by rw [he₀, one_mul]; exact hnorm_sum.trans (by norm_num)
      _ = 2 := one_mul 2
  refine ⟨0, 1, 1 / 2, 1 / 4, 2, f, subgrad, -e₀, N, zero_le_one, by norm_num, by norm_num,
    by norm_num, by norm_num, hf_conv, hsub, hxStar, hbound,
    ellipsoidBestPoint_mem_closedBall 0 zero_le_one f subgrad N, ?_⟩
  exact ellipsoidBestPoint_fin_three_sub_le_eps 0 zero_le_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf_conv hsub hxStar hbound le_rfl

/-- Exact error-floor attainment on `EuclideanSpace ℝ (Fin 3)`: for every `δ > 0`, there exist a
convex function `f` and a `δ`-subgradient oracle `subgrad` on `Metric.closedBall 0 1` satisfying
all hypotheses of `PaperLib.Optimization.ellipsoidBestPoint_sub_le` with `B = 2 * δ` such that
`f (ellipsoidBestPoint 0 1 f subgrad N) - f xStar = δ` for every `N : ℕ`. -/
theorem exists_ellipsoidBestPoint_sub_eq_delta_fin_three {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c₀ : EuclideanSpace ℝ (Fin 3)) (R B : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (subgrad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (xStar : EuclideanSpace ℝ (Fin 3)),
      0 ≤ R ∧ 0 ≤ B ∧ ConvexOn ℝ (Metric.closedBall c₀ R) f ∧
        (∀ x ∈ Metric.closedBall c₀ R,
          IsApproxSubgradOn δ (Metric.closedBall c₀ R) f x (subgrad x)) ∧
        xStar ∈ Metric.closedBall c₀ R ∧
        (∀ x ∈ Metric.closedBall c₀ R, f x - f xStar ≤ B) ∧
        ∀ N : ℕ, f (ellipsoidBestPoint c₀ R f subgrad N) - f xStar = δ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ δ * (1 + ⟪e₀, x⟫_ℝ)
  let subgrad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    if x = 0 then 0 else δ • e₀
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_three]
  have hf_conv : ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) f :=
    ⟨convex_closedBall 0 1, fun x _ y _ a b _ _ hab ↦ by
      simp only [f, inner_add_right, real_inner_smul_right, smul_eq_mul]
      have h1 : δ * (1 + (a * ⟪e₀, x⟫_ℝ + b * ⟪e₀, y⟫_ℝ)) =
          a * (δ * (1 + ⟪e₀, x⟫_ℝ)) + b * (δ * (1 + ⟪e₀, y⟫_ℝ)) := by
        calc δ * (1 + (a * ⟪e₀, x⟫_ℝ + b * ⟪e₀, y⟫_ℝ))
            = δ * (a + b + a * ⟪e₀, x⟫_ℝ + b * ⟪e₀, y⟫_ℝ) := by rw [hab]; ring
          _ = a * (δ * (1 + ⟪e₀, x⟫_ℝ)) + b * (δ * (1 + ⟪e₀, y⟫_ℝ)) := by ring
      exact h1.le⟩
  have hsub : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsApproxSubgradOn δ (Metric.closedBall 0 1) f x (subgrad x) := fun x _ ↦ by
    refine ⟨hδ.le, fun y hy ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ 1 := by simpa only [sub_zero] using mem_closedBall_iff_norm.mp hy
    by_cases hx0 : x = 0
    · have hinner_ge : -1 ≤ ⟪e₀, y⟫_ℝ := by
        have hcs := abs_real_inner_le_norm e₀ y
        rw [he₀, one_mul] at hcs; exact (abs_le.mp (hcs.trans hy_norm)).1
      have hs0 : subgrad 0 = 0 := by simp [subgrad]
      rw [hx0, hs0, inner_zero_left, add_zero]
      simp only [f, inner_zero_right, add_zero, mul_one, sub_self]; nlinarith
    · have hs : subgrad x = δ • e₀ := by
        simp only [subgrad, ite_eq_right_iff]; exact fun h ↦ absurd h hx0
      rw [hs, real_inner_smul_left]; simp only [f, inner_sub_right]; linarith
  have hxStar : -e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_iff_norm, sub_zero, norm_neg, he₀]
  have hfe : f (-e₀) = 0 := by simp [f, inner_neg_right, he₀]
  have hbound : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, f x - f (-e₀) ≤ 2 * δ :=
    fun x hx ↦ by
      have hx_norm : ‖x‖ ≤ 1 := by simpa only [sub_zero] using mem_closedBall_iff_norm.mp hx
      have hinner_le : ⟪e₀, x⟫_ℝ ≤ 1 := by
        simpa [he₀] using
          (real_inner_le_norm e₀ x).trans (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _))
      rw [hfe, sub_zero]; simp only [f]; nlinarith
  have hiter0 : ∀ k : ℕ, (ellipsoidIter (0 : EuclideanSpace ℝ (Fin 3)) 1 subgrad k).1 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcut0 : ellipsoidCut (0 : EuclideanSpace ℝ (Fin 3)) 1 subgrad 0 = 0 := by
        rw [ellipsoidCut_of_mem 0 subgrad (by simp)]; simp [subgrad]
      rw [ellipsoidIter_succ, ih, hcut0, ellipsoidCenterStep_zero]
  refine ⟨0, 1, 2 * δ, f, subgrad, -e₀, zero_le_one, by positivity, hf_conv, hsub, hxStar,
    hbound, fun N ↦ ?_⟩
  have hbest0 : ellipsoidBestPoint 0 1 f subgrad N = 0 := by
    rw [ellipsoidBestPoint_def]
    set S : Finset ℕ :=
      @Finset.filter ℕ (fun k ↦ (ellipsoidIter (0 : EuclideanSpace ℝ (Fin 3)) 1 subgrad k).1 ∈
        Metric.closedBall 0 1) (Classical.decPred _) (Finset.range (N + 1))
    have hS : S.Nonempty := ⟨0, zero_mem_feasible_filter 0 zero_le_one subgrad N⟩
    change (if h : S.Nonempty then _ else _) = 0; simp only [hS, ↓reduceDIte]; exact hiter0 _
  rw [hbest0, hfe, sub_zero]; simp [f]

/-- Sharpness of the `+ δ` error floor: for any `0 < δ` and `δ' < δ`, there exist a 3D instance
satisfying all hypotheses of `PaperLib.Optimization.ellipsoidBestPoint_sub_le` and `N ≥ 1` where
`f (ellipsoidBestPoint c₀ R f subgrad N) - f xStar > B * exp (-N / (2 * 3 ^ 2)) + δ'`. -/
theorem not_ellipsoidBestPoint_sub_le_of_lt_delta {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ' < δ) :
    ∃ (c₀ : EuclideanSpace ℝ (Fin 3)) (R B : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (subgrad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (xStar : EuclideanSpace ℝ (Fin 3)) (N : ℕ),
      0 ≤ R ∧ 0 ≤ B ∧ ConvexOn ℝ (Metric.closedBall c₀ R) f ∧
        (∀ x ∈ Metric.closedBall c₀ R,
          IsApproxSubgradOn δ (Metric.closedBall c₀ R) f x (subgrad x)) ∧
        xStar ∈ Metric.closedBall c₀ R ∧
        (∀ x ∈ Metric.closedBall c₀ R, f x - f xStar ≤ B) ∧
        1 ≤ N ∧
        ¬ (f (ellipsoidBestPoint c₀ R f subgrad N) - f xStar ≤
          B * Real.exp (-(N : ℝ) / (2 * (3 : ℝ) ^ 2)) + δ') := by
  obtain ⟨c₀, R, B, f, subgrad, xStar, hR, hB, hf, hsub, hxStar, hbound, heq⟩ :=
    exists_ellipsoidBestPoint_sub_eq_delta_fin_three hδ
  have hgap : 0 < δ - δ' := sub_pos.mpr hδ'
  let N : ℕ := max 1 ⌈18 * Real.log (2 * B / (δ - δ'))⌉₊
  have hBexp := mul_exp_neg_div_eighteen_le hB hgap (le_max_right 1 _)
  have hlt : B * Real.exp (-(N : ℝ) / (2 * (3 : ℝ) ^ 2)) + δ' < δ := by norm_num; linarith
  refine ⟨c₀, R, B, f, subgrad, xStar, N, hR, hB, hf, hsub, hxStar, hbound, le_max_left 1 _, ?_⟩
  rw [heq N]; exact not_le.mpr hlt

/-- Necessity of `2 ≤ n`: in dimension `n = 1`, `PaperLib.Optimization.ellipsoidMatrixStep`
collapses `1` along the unit vector `![1]` to the zero matrix, which is not positive definite. -/
theorem not_posDef_ellipsoidMatrixStep_fin_one :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (w : EuclideanSpace ℝ (Fin 1)),
      H.PosDef ∧ w ≠ 0 ∧ ¬ (ellipsoidMatrixStep H w).PosDef := by
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hw : w ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [w] at h0
  have hstep : ellipsoidMatrixStep (1 : Matrix (Fin 1) (Fin 1) ℝ) w = 0 := by
    rw [ellipsoidMatrixStep_of_ne_zero (1 : Matrix (Fin 1) (Fin 1) ℝ) hw]; simp
  refine ⟨1, w, Matrix.PosDef.one, hw, fun hpos ↦ ?_⟩
  rw [hstep] at hpos
  have hdiag : (0 : ℝ) < (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := hpos.diag_pos
  simp at hdiag

end Witnesses

end PaperLib.Optimization

