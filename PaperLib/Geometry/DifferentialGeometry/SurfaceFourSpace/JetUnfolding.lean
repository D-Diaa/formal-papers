module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# 3D Cross-Product Invariants, Mond Corank-1 Germs, and Implicit-Curve Jet Extraction

This module provides reusable singularity-theory recognition invariants and implicit-curve
Taylor jet extraction tools for surfaces and corank-1 projections in `ℝ³`:

1. **3D cross product, triple determinant, and parabolic curvature invariants**:
   - `cross3` and `det3` (backed by Mathlib's `crossProduct` and `Matrix.det`), with
     skew-symmetry, orthogonality, Lagrange / Binet–Cauchy identity, and multilinearity.
   - `HasParallelNormals` (`cross3 N₁ N₂ = 0`), single-sheet parabolic curvature numerator
     `gaussianNum`, and two-sheet relative Hessian determinant `relHessDet`.
   - Exact algebraic recognition lemmas for Mond-type corank-1 map germs
     `F(x, y) = (x, y², y · p(x, y²))`: the double-point locus at `(x, ±y)` (`y ≠ 0`) is
     characterized by `p(x, y²) = 0`, parallel tangent planes along the double-point curve
     occur if and only if `p_x = p_Y = 0`, and at such a degenerate tangency the single-sheet
     parabolic numerator `gaussianNum` equals an explicit nonzero multiple of the Hessian
     determinant `p_{xx} p_{YY} - p_{xY}²`.
2. **Implicit curve 1-jet and 2-jet extraction**:
   - `implicit_curve_deriv` and `implicit_curve_deriv_eq`: first-derivative extraction
     `G_x + G_y g'(0) = 0` (`g'(0) = -G_x / G_y`) from `HasFDerivAt` and `HasDerivAt`.
   - `implicit_curve_second_deriv` and `implicit_curve_second_deriv_eq`: second-derivative
     extraction `G_{xx} + 2 G_{xy} g'(0) + G_{yy} g'(0)² + G_y g''(0) = 0` from a 2nd-order
     Taylor expansion of `G` and twice differentiability of `g` at `0`.
   - `exists_implicit_curve_jet2`: full $C^k$ ($k \ge 2$) existence and 2-jet extraction theorem
     built on `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction` (from
     `TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`).
   - `HasOrderTwoContact`, `HasTwoJetAgreement`, and `AreTransverseImplicit` with
     characterization, bridge, and witness lemmas.

## Main declarations

- `SurfaceFourSpace.cross3`, `SurfaceFourSpace.det3`, `SurfaceFourSpace.HasParallelNormals`,
  `SurfaceFourSpace.gaussianNum`, `SurfaceFourSpace.relHessDet`.
- `SurfaceFourSpace.mondMap`, `SurfaceFourSpace.mondMap_double_point_iff`,
  `SurfaceFourSpace.mondMap_tangency_iff`,
  `SurfaceFourSpace.mondMap_gaussianNum_at_tangency`.
- `SurfaceFourSpace.HasSecondOrderTaylorAtZero`, `SurfaceFourSpace.implicit_curve_deriv`,
  `SurfaceFourSpace.implicit_curve_deriv_eq`, `SurfaceFourSpace.implicit_curve_second_deriv`,
  `SurfaceFourSpace.implicit_curve_second_deriv_eq`, `SurfaceFourSpace.exists_implicit_curve_jet2`.
- `SurfaceFourSpace.HasTwoJetAgreement`, `SurfaceFourSpace.HasOrderTwoContact`,
  `SurfaceFourSpace.AreTransverseImplicit`,
  `SurfaceFourSpace.not_hasOrderTwoContact_of_areTransverseImplicit`,
  `SurfaceFourSpace.not_hasTwoJetAgreement_of_areTransverseImplicit`.
-/

@[expose] public section

namespace SurfaceFourSpace

open Filter Matrix
open scoped ContDiff Topology

/-! ### 3D cross product, triple determinant, and parabolic curvature invariants -/

/-- The 3D cross product `u × v` on `Fin 3 → ℝ`, wrapping Mathlib's `crossProduct`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossProduct u v

/-- Defining formula for `SurfaceFourSpace.cross3`. -/
theorem cross3_def (u v : Fin 3 → ℝ) : cross3 u v = crossProduct u v := rfl

/-- Explicit coordinate formula for `cross3 u v`. -/
theorem cross3_eq (u v : Fin 3 → ℝ) :
    cross3 u v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := rfl

@[simp]
theorem cross3_zero_val (u v : Fin 3 → ℝ) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

@[simp]
theorem cross3_one_val (u v : Fin 3 → ℝ) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

@[simp]
theorem cross3_two_val (u v : Fin 3 → ℝ) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Skew-symmetry of `cross3`: `cross3 u v = -cross3 v u`. -/
theorem cross3_anticomm (u v : Fin 3 → ℝ) : cross3 u v = -cross3 v u := by
  rw [cross3, cross3, ← neg_cross]

/-- Self cross product vanishes: `cross3 u u = 0`. -/
@[simp]
theorem cross3_self (u : Fin 3 → ℝ) : cross3 u u = 0 :=
  cross_self u

/-- Orthogonality to the first argument: `u ⬝ᵥ cross3 u v = 0`. -/
@[simp]
theorem dotProduct_self_cross3 (u v : Fin 3 → ℝ) : u ⬝ᵥ cross3 u v = 0 :=
  dot_self_cross u v

/-- Orthogonality to the second argument: `v ⬝ᵥ cross3 u v = 0`. -/
@[simp]
theorem dotProduct_cross3_self (u v : Fin 3 → ℝ) : v ⬝ᵥ cross3 u v = 0 :=
  dot_cross_self u v

/-- Binet–Cauchy identity for `cross3`. -/
theorem cross3_dotProduct_cross3 (u v w z : Fin 3 → ℝ) :
    cross3 u v ⬝ᵥ cross3 w z = (u ⬝ᵥ w) * (v ⬝ᵥ z) - (u ⬝ᵥ z) * (v ⬝ᵥ w) :=
  cross_dot_cross u v w z

/-- Lagrange identity: `‖u × v‖² = ‖u‖² ‖v‖² - (u · v)²`. -/
theorem cross3_dotProduct_self (u v : Fin 3 → ℝ) :
    cross3 u v ⬝ᵥ cross3 u v = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  rw [cross3_dotProduct_cross3, sq, dotProduct_comm v u]

/-- The `3 × 3` determinant `det [u, v, w]` of three row vectors in `Fin 3 → ℝ`. -/
def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  Matrix.det ![u, v, w]

/-- Defining formula for `SurfaceFourSpace.det3`. -/
theorem det3_def (u v w : Fin 3 → ℝ) : det3 u v w = Matrix.det ![u, v, w] := rfl

/-- Triple-product formula `det3 u v w = u ⬝ᵥ cross3 v w`. -/
theorem det3_eq_dotProduct_cross3 (u v w : Fin 3 → ℝ) : det3 u v w = u ⬝ᵥ cross3 v w :=
  (triple_product_eq_det u v w).symm

/-- Triple-product formula `det3 u v w = cross3 u v ⬝ᵥ w`. -/
theorem det3_eq_cross3_dotProduct (u v w : Fin 3 → ℝ) : det3 u v w = cross3 u v ⬝ᵥ w := by
  rw [det3_eq_dotProduct_cross3, cross3, cross3, triple_product_permutation,
    triple_product_permutation, dotProduct_comm]

/-- Explicit expansion of `det3 u v w`. -/
theorem det3_eq (u v w : Fin 3 → ℝ) :
    det3 u v w =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  rw [det3_eq_dotProduct_cross3, vec3_dotProduct]
  simp only [cross3_zero_val, cross3_one_val, cross3_two_val]
  ring

/-- Cyclic invariance of `det3`. -/
theorem det3_cycle (u v w : Fin 3 → ℝ) : det3 u v w = det3 v w u := by
  rw [det3_eq_dotProduct_cross3, det3_eq_dotProduct_cross3]
  exact triple_product_permutation u v w

/-- Swapping the first two arguments negates `det3`. -/
theorem det3_swap_left (u v w : Fin 3 → ℝ) : det3 v u w = -det3 u v w := by
  rw [det3_eq_cross3_dotProduct, det3_eq_cross3_dotProduct, cross3_anticomm, neg_dotProduct]

/-- `det3` vanishes when the first two arguments coincide. -/
@[simp]
theorem det3_self_left (u w : Fin 3 → ℝ) : det3 u u w = 0 := by
  rw [det3_eq_cross3_dotProduct, cross3_self, zero_dotProduct]

/-- Two normal vectors `N₁, N₂ : Fin 3 → ℝ` are parallel when their cross product vanishes. -/
def HasParallelNormals (N₁ N₂ : Fin 3 → ℝ) : Prop :=
  cross3 N₁ N₂ = 0

/-- Defining equivalence for `SurfaceFourSpace.HasParallelNormals`. -/
@[simp]
theorem hasParallelNormals_iff (N₁ N₂ : Fin 3 → ℝ) :
    HasParallelNormals N₁ N₂ ↔ cross3 N₁ N₂ = 0 := Iff.rfl

/-- Parallelism of normals is reflexive. -/
theorem hasParallelNormals_self (N : Fin 3 → ℝ) : HasParallelNormals N N :=
  cross3_self N

/-- Parallelism of normals is symmetric. -/
theorem hasParallelNormals_symm {N₁ N₂ : Fin 3 → ℝ} (h : HasParallelNormals N₁ N₂) :
    HasParallelNormals N₂ N₁ := by
  rw [hasParallelNormals_iff] at h ⊢
  rw [cross3_anticomm, h, neg_zero]

/-- Scalar multiples have parallel normals. -/
theorem hasParallelNormals_smul_right (N : Fin 3 → ℝ) (c : ℝ) :
    HasParallelNormals N (c • N) := by
  rw [hasParallelNormals_iff, cross3]
  simp [map_smul, cross_self]

/-- Single-sheet parabolic curvature numerator
`det(F_x, F_y, F_{xx}) det(F_x, F_y, F_{yy}) - det(F_x, F_y, F_{xy})²`
whose sign agrees with the Gaussian curvature of an immersed surface in `ℝ³`. -/
def gaussianNum (Fx Fy Fxx Fxy Fyy : Fin 3 → ℝ) : ℝ :=
  det3 Fx Fy Fxx * det3 Fx Fy Fyy - (det3 Fx Fy Fxy) ^ 2

/-- Defining formula for `SurfaceFourSpace.gaussianNum`. -/
theorem gaussianNum_def (Fx Fy Fxx Fxy Fyy : Fin 3 → ℝ) :
    gaussianNum Fx Fy Fxx Fxy Fyy =
      det3 Fx Fy Fxx * det3 Fx Fy Fyy - (det3 Fx Fy Fxy) ^ 2 := rfl

/-- Two-sheet relative Hessian determinant for two surfaces sharing a common normal direction
`N : Fin 3 → ℝ`, measuring the relative Gaussian curvature of their difference graph:
`((Fxx₁ - Fxx₂) · N) ((Fyy₁ - Fyy₂) · N) - ((Fxy₁ - Fxy₂) · N)²`. -/
def relHessDet (N Fxx₁ Fxy₁ Fyy₁ Fxx₂ Fxy₂ Fyy₂ : Fin 3 → ℝ) : ℝ :=
  ((Fxx₁ - Fxx₂) ⬝ᵥ N) * ((Fyy₁ - Fyy₂) ⬝ᵥ N) - ((Fxy₁ - Fxy₂) ⬝ᵥ N) ^ 2

/-- Defining formula for `SurfaceFourSpace.relHessDet`. -/
theorem relHessDet_def (N Fxx₁ Fxy₁ Fyy₁ Fxx₂ Fxy₂ Fyy₂ : Fin 3 → ℝ) :
    relHessDet N Fxx₁ Fxy₁ Fyy₁ Fxx₂ Fxy₂ Fyy₂ =
      ((Fxx₁ - Fxx₂) ⬝ᵥ N) * ((Fyy₁ - Fyy₂) ⬝ᵥ N) - ((Fxy₁ - Fxy₂) ⬝ᵥ N) ^ 2 := rfl

/-- `relHessDet` is symmetric in the two sheets. -/
theorem relHessDet_symm (N Fxx₁ Fxy₁ Fyy₁ Fxx₂ Fxy₂ Fyy₂ : Fin 3 → ℝ) :
    relHessDet N Fxx₁ Fxy₁ Fyy₁ Fxx₂ Fxy₂ Fyy₂ =
      relHessDet N Fxx₂ Fxy₂ Fyy₂ Fxx₁ Fxy₁ Fyy₁ := by
  have hsub : ∀ u v : Fin 3 → ℝ, (u - v) ⬝ᵥ N = -((v - u) ⬝ᵥ N) := by
    intro u v
    rw [sub_dotProduct, sub_dotProduct]
    ring
  simp only [relHessDet, hsub Fxx₁ Fxx₂, hsub Fyy₁ Fyy₂, hsub Fxy₁ Fxy₂]
  ring

/-- When the second sheet is flat (`Fxx₂ = Fxy₂ = Fyy₂ = 0`) and `N = cross3 Fx Fy`,
`relHessDet` reduces to `gaussianNum`. -/
theorem relHessDet_zero_right (Fx Fy Fxx Fxy Fyy : Fin 3 → ℝ) :
    relHessDet (cross3 Fx Fy) Fxx Fxy Fyy 0 0 0 = gaussianNum Fx Fy Fxx Fxy Fyy := by
  simp only [relHessDet, gaussianNum, sub_zero, det3_eq_cross3_dotProduct, dotProduct_comm]

/-! ### Mond corank-1 map germs `F(x, y) = (x, y², y · p(x, y²))` -/

/-- The Mond-type corank-1 map germ `F(x, y) = (x, y², y · p(x, y²))` from `ℝ²` to `ℝ³`. -/
def mondMap (p : ℝ → ℝ → ℝ) (x y : ℝ) : Fin 3 → ℝ :=
  ![x, y ^ 2, y * p x (y ^ 2)]

/-- Defining formula for `SurfaceFourSpace.mondMap`. -/
theorem mondMap_def (p : ℝ → ℝ → ℝ) (x y : ℝ) :
    mondMap p x y = ![x, y ^ 2, y * p x (y ^ 2)] := rfl

/-- **Double-point criterion for Mond map germs.** For `y ≠ 0`, the mirror pair `(x, y)` and
`(x, -y)` have the same image under `mondMap p` if and only if `p(x, y²) = 0`. -/
theorem mondMap_double_point_iff (p : ℝ → ℝ → ℝ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    mondMap p x y = mondMap p x (-y) ↔ p x (y ^ 2) = 0 := by
  constructor
  · intro h
    have h2 : y * p x (y ^ 2) = (-y) * p x ((-y) ^ 2) := congrFun h 2
    rw [neg_sq, neg_mul] at h2
    have hmul : 2 * y * p x (y ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hy)
  · intro hp
    ext i
    fin_cases i
    · rfl
    · simp [mondMap]
    · simp [mondMap, hp]

/-- First partial derivative `∂F/∂x` of `F(x, y) = (x, y², y · p(x, y²))` given `p_x`. -/
def mondJetFx (y px : ℝ) : Fin 3 → ℝ := ![1, 0, y * px]

/-- First partial derivative `∂F/∂y` of `F(x, y) = (x, y², y · p(x, y²))` given `p, p_Y`. -/
def mondJetFy (y p0 pY : ℝ) : Fin 3 → ℝ := ![0, 2 * y, p0 + 2 * y ^ 2 * pY]

/-- Second partial derivative `∂²F/∂x²` of `F(x, y) = (x, y², y · p(x, y²))` given `p_{xx}`. -/
def mondJetFxx (y pxx : ℝ) : Fin 3 → ℝ := ![0, 0, y * pxx]

/-- Mixed partial derivative `∂²F/∂x∂y` of `F(x, y) = (x, y², y · p(x, y²))` given `p_x, p_{xY}`. -/
def mondJetFxy (y px pxY : ℝ) : Fin 3 → ℝ := ![0, 0, px + 2 * y ^ 2 * pxY]

/-- Second partial derivative `∂²F/∂y²` of `F(x, y) = (x, y², y · p(x, y²))` given `p_Y, p_{YY}`. -/
def mondJetFyy (y pY pYY : ℝ) : Fin 3 → ℝ := ![0, 2, 6 * y * pY + 4 * y ^ 3 * pYY]

/-- **Tangency criterion along the double-point curve.** At a double point `(x, ±y)` with `y ≠ 0`
and `p(x, y²) = 0`, the two sheets `(x, y)` and `(x, -y)` of `F(x, y) = (x, y², y · p(x, y²))`
have parallel normal vectors if and only if `p_x = 0` and `p_Y = 0`. -/
theorem mondMap_tangency_iff {y px pY : ℝ} (hy : y ≠ 0) :
    HasParallelNormals
      (cross3 (mondJetFx y px) (mondJetFy y 0 pY))
      (cross3 (mondJetFx (-y) px) (mondJetFy (-y) 0 pY)) ↔
      px = 0 ∧ pY = 0 := by
  have hNpos : cross3 (mondJetFx y px) (mondJetFy y 0 pY) =
      ![-2 * y ^ 2 * px, -2 * y ^ 2 * pY, 2 * y] := by
    ext i
    fin_cases i
    · change (mondJetFx y px) 1 * (mondJetFy y 0 pY) 2 -
        (mondJetFx y px) 2 * (mondJetFy y 0 pY) 1 = -2 * y ^ 2 * px
      simp only [mondJetFx, mondJetFy, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    · change (mondJetFx y px) 2 * (mondJetFy y 0 pY) 0 -
        (mondJetFx y px) 0 * (mondJetFy y 0 pY) 2 = -2 * y ^ 2 * pY
      simp only [mondJetFx, mondJetFy, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    · change (mondJetFx y px) 0 * (mondJetFy y 0 pY) 1 -
        (mondJetFx y px) 1 * (mondJetFy y 0 pY) 0 = 2 * y
      simp only [mondJetFx, mondJetFy, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hNneg : cross3 (mondJetFx (-y) px) (mondJetFy (-y) 0 pY) =
      ![-2 * y ^ 2 * px, -2 * y ^ 2 * pY, -2 * y] := by
    ext i
    fin_cases i
    · change (mondJetFx (-y) px) 1 * (mondJetFy (-y) 0 pY) 2 -
        (mondJetFx (-y) px) 2 * (mondJetFy (-y) 0 pY) 1 = -2 * y ^ 2 * px
      simp only [mondJetFx, mondJetFy, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    · change (mondJetFx (-y) px) 2 * (mondJetFy (-y) 0 pY) 0 -
        (mondJetFx (-y) px) 0 * (mondJetFy (-y) 0 pY) 2 = -2 * y ^ 2 * pY
      simp only [mondJetFx, mondJetFy, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    · change (mondJetFx (-y) px) 0 * (mondJetFy (-y) 0 pY) 1 -
        (mondJetFx (-y) px) 1 * (mondJetFy (-y) 0 pY) 0 = -2 * y
      simp only [mondJetFx, mondJetFy, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  rw [hasParallelNormals_iff, hNpos, hNneg]
  constructor
  · intro h
    have h0 : (-2 * y ^ 2 * pY) * (-2 * y) - (2 * y) * (-2 * y ^ 2 * pY) = 0 := congrFun h 0
    have h1 : (2 * y) * (-2 * y ^ 2 * px) - (-2 * y ^ 2 * px) * (-2 * y) = 0 := congrFun h 1
    have hpY : 8 * y ^ 3 * pY = 0 := by linarith
    have hpx : 8 * y ^ 3 * px = 0 := by linarith
    have hy3 : 8 * y ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
    exact ⟨(mul_eq_zero.mp hpx).resolve_left hy3, (mul_eq_zero.mp hpY).resolve_left hy3⟩
  · rintro ⟨hpx, hpY⟩
    ext i
    fin_cases i
    · change (-2 * y ^ 2 * pY) * (-2 * y) - (2 * y) * (-2 * y ^ 2 * pY) = 0
      simp [hpY]
    · change (2 * y) * (-2 * y ^ 2 * px) - (-2 * y ^ 2 * px) * (-2 * y) = 0
      simp [hpx]
    · change (-2 * y ^ 2 * px) * (-2 * y ^ 2 * pY) - (-2 * y ^ 2 * pY) * (-2 * y ^ 2 * px) = 0
      ring

/-- **Order-2 degenerate contact recognition for Mond map germs.** At a tangential double point
where `p = p_x = p_Y = 0`, the single-sheet parabolic curvature numerator `gaussianNum` equals
`16 y⁶ (p_{xx} p_{YY} - p_{xY}²)`. In particular, for `y ≠ 0`, `gaussianNum = 0` if and only
if the Hessian determinant `p_{xx} p_{YY} - p_{xY}² = 0`. -/
theorem mondMap_gaussianNum_at_tangency (y pxx pxY pYY : ℝ) :
    gaussianNum (mondJetFx y 0) (mondJetFy y 0 0) (mondJetFxx y pxx)
      (mondJetFxy y 0 pxY) (mondJetFyy y 0 pYY) =
      16 * y ^ 6 * (pxx * pYY - pxY ^ 2) := by
  simp only [gaussianNum, det3_eq, mondJetFx, mondJetFy, mondJetFxx, mondJetFxy, mondJetFyy,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-- Relative Hessian determinant between the two tangential sheets `(x, y)` and `(x, -y)` in the
`(x, y)` parameterization at a tangential double point (`p = p_x = p_Y = 0`) with shared normal
`N = (0, 0, 1)` equals `16 y⁴ p_{xx} p_{YY}` (because `F_{xy}(x, ±y)` is even in `y` so the
off-diagonal difference cancels, while `F_{xx}` and `F_{yy}` are odd in `y`). -/
theorem mondMap_relHessDet_at_tangency (y pxx pxY pYY : ℝ) :
    relHessDet ![0, 0, 1]
      (mondJetFxx y pxx) (mondJetFxy y 0 pxY) (mondJetFyy y 0 pYY)
      (mondJetFxx (-y) pxx) (mondJetFxy (-y) 0 pxY) (mondJetFyy (-y) 0 pYY) =
      16 * y ^ 4 * pxx * pYY := by
  simp only [relHessDet, mondJetFxx, mondJetFxy, mondJetFyy, vec3_dotProduct, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-- On the reparametrized sheets `F₊(x, Y) = (x, Y, √Y p(x, Y))` and
`F₋(x, Y) = (x, Y, -√Y p(x, Y))` with `y = √Y`, the relative Hessian determinant along the shared
normal `N = (0, 0, 1)` equals `4 y² (p_{xx} p_{YY} - p_{xY}²)`. -/
theorem mondMap_reparam_relHessDet (y pxx pxY pYY : ℝ) :
    relHessDet ![0, 0, 1]
      ![0, 0, y * pxx] ![0, 0, y * pxY] ![0, 0, y * pYY]
      ![0, 0, -y * pxx] ![0, 0, -y * pxY] ![0, 0, -y * pYY] =
      4 * y ^ 2 * (pxx * pYY - pxY ^ 2) := by
  simp only [relHessDet, vec3_dotProduct, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-! ### Implicit curve 1-jet and 2-jet extraction -/

/-- **Implicit curve 1-jet extraction.** If `G : ℝ × ℝ → ℝ` has Fréchet derivative
`(dx, dy) ↦ Gx * dx + Gy * dy` at `(0, 0)`, `g 0 = 0`, `HasDerivAt g g' 0`, and
`G (t, g t) = 0` in a neighborhood of `0`, then `Gx + Gy * g' = 0`. -/
theorem implicit_curve_deriv {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {Gx Gy g' : ℝ}
    (hG : HasFDerivAt G
      (Gx • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hg0 : g 0 = 0) (hg' : HasDerivAt g g' 0)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), G (t, g t) = 0) :
    Gx + Gy * g' = 0 := by
  have hcurve : HasDerivAt (fun t ↦ (t, g t)) (1, g') 0 := (hasDerivAt_id (0 : ℝ)).prodMk hg'
  have hG' : HasFDerivAt G
      (Gx • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, g 0) := by
    simpa only [hg0] using hG
  have hcomp : HasDerivAt (fun t ↦ G (t, g t)) (Gx + Gy * g') 0 := by
    have hc := hG'.comp_hasDerivAt 0 hcurve
    have hval : (Gx • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (1, g') = Gx + Gy * g' := by
      change Gx * 1 + Gy * g' = Gx + Gy * g'
      ring
    rw [hval] at hc
    exact hc
  have hconst : HasDerivAt (fun t ↦ G (t, g t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  exact hcomp.unique hconst

/-- **Solved implicit curve first derivative.** Under the hypotheses of `implicit_curve_deriv`,
if additionally `Gy ≠ 0`, then `g' = -Gx / Gy`. -/
theorem implicit_curve_deriv_eq {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {Gx Gy g' : ℝ}
    (hG : HasFDerivAt G
      (Gx • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hg0 : g 0 = 0) (hg' : HasDerivAt g g' 0)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), G (t, g t) = 0) (hGy : Gy ≠ 0) :
    g' = -Gx / Gy := by
  have hlin := implicit_curve_deriv hG hg0 hg' hzero
  field_simp [hGy]
  linarith

/-- A function `G : ℝ × ℝ → ℝ` has a 2nd-order Taylor expansion at `(0, 0)` with 0-jet `0`,
1-jet `(Gx, Gy)`, and Hessian entries `(Gxx, Gxy, Gyy)` if
`G (x, y) - (Gx x + Gy y + ½ Gxx x² + Gxy x y + ½ Gyy y²) = o(‖(x, y)‖²)` as `(x, y) → (0, 0)`. -/
def HasSecondOrderTaylorAtZero (G : ℝ × ℝ → ℝ) (Gx Gy Gxx Gxy Gyy : ℝ) : Prop :=
  (fun p : ℝ × ℝ ↦
      G p - (Gx * p.1 + Gy * p.2 +
        (1 / 2) * Gxx * p.1 ^ 2 + Gxy * p.1 * p.2 + (1 / 2) * Gyy * p.2 ^ 2))
    =o[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 2

/-- Defining equivalence for `SurfaceFourSpace.HasSecondOrderTaylorAtZero`. -/
theorem hasSecondOrderTaylorAtZero_iff (G : ℝ × ℝ → ℝ) (Gx Gy Gxx Gxy Gyy : ℝ) :
    HasSecondOrderTaylorAtZero G Gx Gy Gxx Gxy Gyy ↔
      (fun p : ℝ × ℝ ↦
          G p - (Gx * p.1 + Gy * p.2 +
            (1 / 2) * Gxx * p.1 ^ 2 + Gxy * p.1 * p.2 + (1 / 2) * Gyy * p.2 ^ 2))
        =o[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 2 := Iff.rfl

/-- Any function with a 2nd-order Taylor expansion at `(0, 0)` has Fréchet derivative
`(dx, dy) ↦ Gx * dx + Gy * dy` at `(0, 0)` (assuming `G (0, 0) = 0`). -/
theorem hasFDerivAt_of_hasSecondOrderTaylorAtZero {G : ℝ × ℝ → ℝ} {Gx Gy Gxx Gxy Gyy : ℝ}
    (hG0 : G (0, 0) = 0) (hT : HasSecondOrderTaylorAtZero G Gx Gy Gxx Gxy Gyy) :
    HasFDerivAt G
      (Gx • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsq : (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) =o[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with p hp
    have hp' : ‖p‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hnn : 0 ≤ ‖p‖ := norm_nonneg p
    rw [Real.norm_of_nonneg (sq_nonneg ‖p‖), Real.norm_of_nonneg hnn, sq]
    nlinarith
  have hrem : (fun p : ℝ × ℝ ↦
      G p - (Gx * p.1 + Gy * p.2 +
        (1 / 2) * Gxx * p.1 ^ 2 + Gxy * p.1 * p.2 + (1 / 2) * Gyy * p.2 ^ 2))
      =o[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ := hT.trans hsq
  have hquad : (fun p : ℝ × ℝ ↦
      (1 / 2) * Gxx * p.1 ^ 2 + Gxy * p.1 * p.2 + (1 / 2) * Gyy * p.2 ^ 2)
      =O[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (|(1 / 2) * Gxx| + |Gxy| + |(1 / 2) * Gyy|) ?_
    filter_upwards with p
    have h1 : |p.1| ≤ ‖p‖ := by
      simpa only [Real.norm_eq_abs] using norm_fst_le p
    have h2 : |p.2| ≤ ‖p‖ := by
      simpa only [Real.norm_eq_abs] using norm_snd_le p
    have h1sq : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [abs_nonneg p.1, sq_abs p.1]
    have h2sq : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [abs_nonneg p.2, sq_abs p.2]
    have h12 : |p.1 * p.2| ≤ ‖p‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul h1 h2 (abs_nonneg p.2) (norm_nonneg p)
    have ha1 : |(1 / 2) * Gxx * p.1 ^ 2| = |(1 / 2) * Gxx| * p.1 ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg p.1)]
    have ha2 : |Gxy * p.1 * p.2| = |Gxy| * |p.1 * p.2| := by
      rw [mul_assoc, abs_mul]
    have ha3 : |(1 / 2) * Gyy * p.2 ^ 2| = |(1 / 2) * Gyy| * p.2 ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg p.2)]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖p‖)]
    calc
      |(1 / 2) * Gxx * p.1 ^ 2 + Gxy * p.1 * p.2 + (1 / 2) * Gyy * p.2 ^ 2|
        ≤ |(1 / 2) * Gxx * p.1 ^ 2 + Gxy * p.1 * p.2| + |(1 / 2) * Gyy * p.2 ^ 2| :=
          abs_add_le _ _
      _ ≤ |(1 / 2) * Gxx * p.1 ^ 2| + |Gxy * p.1 * p.2| + |(1 / 2) * Gyy * p.2 ^ 2| := by
          gcongr
          exact abs_add_le _ _
      _ = |(1 / 2) * Gxx| * p.1 ^ 2 + |Gxy| * |p.1 * p.2| + |(1 / 2) * Gyy| * p.2 ^ 2 := by
          rw [ha1, ha2, ha3]
      _ ≤ |(1 / 2) * Gxx| * ‖p‖ ^ 2 + |Gxy| * ‖p‖ ^ 2 + |(1 / 2) * Gyy| * ‖p‖ ^ 2 := by
          gcongr
      _ = (|(1 / 2) * Gxx| + |Gxy| + |(1 / 2) * Gyy|) * ‖p‖ ^ 2 := by ring
  have hsum := hrem.add (hquad.trans_isLittleO hsq)
  have hsimp : (fun p : ℝ × ℝ ↦
      G ((0, 0) + p) - G (0, 0) -
        (Gx • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy • ContinuousLinearMap.snd ℝ ℝ ℝ) p) =
      fun p : ℝ × ℝ ↦
        (G p - (Gx * p.1 + Gy * p.2 +
          (1 / 2) * Gxx * p.1 ^ 2 + Gxy * p.1 * p.2 + (1 / 2) * Gyy * p.2 ^ 2)) +
          ((1 / 2) * Gxx * p.1 ^ 2 + Gxy * p.1 * p.2 + (1 / 2) * Gyy * p.2 ^ 2) := by
    funext p
    have h0p : ((0, 0) : ℝ × ℝ) + p = p := zero_add p
    have hL : (Gx • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy • ContinuousLinearMap.snd ℝ ℝ ℝ) p =
        Gx * p.1 + Gy * p.2 := rfl
    rw [h0p, hG0, sub_zero, hL]
    ring
  rw [hsimp]
  exact hsum.trans_isBigO (Asymptotics.isBigO_norm_left.mpr (Asymptotics.isBigO_refl _ _))

/-- Helper: if `c * t² = o(t²)` as `t → 0`, then `c = 0`. -/
private lemma eq_zero_of_mul_sq_isLittleO_sq {c : ℝ}
    (h : (fun t : ℝ ↦ c * t ^ 2) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2) : c = 0 := by
  by_contra hc
  have hpos : 0 < |c| / 2 := half_pos (abs_pos.mpr hc)
  have hev := (Asymptotics.isLittleO_iff.mp h) hpos
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  have ht_pos : 0 < δ / 2 := half_pos hδ
  have ht_mem : dist (δ / 2) 0 < δ := by
    rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt ht_pos)]
    linarith
  have hle := hball ht_mem
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (sq_nonneg (δ / 2)),
    abs_of_nonneg (sq_nonneg (δ / 2))] at hle
  have ht2 : 0 < (δ / 2) ^ 2 := sq_pos_of_pos ht_pos
  nlinarith

/-- Helper: a 1D function with `g 0 = 0`, `HasDerivAt g g' 0`, and `HasDerivAt (deriv g) g'' 0`
(with `g` differentiable near `0`) satisfies `g t - (g' * t + ½ g'' * t²) = o(t²)` at `0`. -/
private lemma oneDim_second_order_taylor {g : ℝ → ℝ} {g' g'' : ℝ}
    (hg0 : g 0 = 0) (hg_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t)
    (hg' : HasDerivAt g g' 0) (hg'' : HasDerivAt (deriv g) g'' 0) :
    (fun t : ℝ ↦ g t - (g' * t + (1 / 2) * g'' * t ^ 2)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ g t - (g' * t + (1 / 2) * g'' * t ^ 2)
  have hr0 : r 0 = 0 := by simp [r, hg0]
  have hr_deriv_eq : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt r (deriv g t - g' - g'' * t) t := by
    filter_upwards [hg_diff] with t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ g' * s + (1 / 2) * g'' * s ^ 2) (g' + g'' * t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ g' * s) g' t := by
        simpa using (hasDerivAt_id t).const_mul g'
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * g'' * s ^ 2) (g'' * t) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hp.const_mul ((1 / 2) * g'') using 1
        ring
      exact h1.add h2
    convert ht.hasDerivAt.sub hlin using 1
    ring
  have hd_zero : deriv g 0 = g' := hg'.deriv
  have hd_littleO : (fun t : ℝ ↦ deriv g t - g' - g'' * t) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
    have h := hg''.isLittleO
    simpa only [sub_zero, hd_zero, smul_eq_mul, mul_comm g''] using h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 := (Asymptotics.isLittleO_iff.mp hd_littleO) hc
  rcases Metric.eventually_nhds_iff.mp (h1.and hr_deriv_eq) with ⟨δ, hδ, hball⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hts : |t| < δ := by simpa [dist_zero_right, Real.norm_eq_abs] using ht
  rcases le_or_gt 0 t with ht0 | ht0
  · have ht_lt : t < δ := by rwa [abs_of_nonneg ht0] at hts
    have hbound : ∀ x ∈ Set.Icc (0 : ℝ) t, ‖deriv g x - g' - g'' * x‖ ≤ c * |t| := by
      intro x hx
      have hx_ball : dist x 0 < δ := by
        rw [dist_zero_right, Real.norm_of_nonneg hx.1]
        exact lt_of_le_of_lt hx.2 ht_lt
      have hx_le := (hball hx_ball).1
      rw [Real.norm_of_nonneg hx.1] at hx_le
      calc
        ‖deriv g x - g' - g'' * x‖ ≤ c * x := hx_le
        _ ≤ c * |t| := by
          gcongr
          rw [abs_of_nonneg ht0]
          exact hx.2
    have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt r (deriv g x - g' - g'' * x) x := by
      intro x hx
      have hx_ball : dist x 0 < δ := by
        rw [dist_zero_right, Real.norm_of_nonneg hx.1]
        exact lt_of_le_of_lt hx.2 ht_lt
      exact (hball hx_ball).2
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := r) (f' := fun x ↦ deriv g x - g' - g'' * x) (s := Set.Icc 0 t) (C := c * |t|)
      (fun x hx ↦ (hdiff x hx).hasDerivWithinAt) hbound (convex_Icc 0 t)
      (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0)
    rw [hr0, sub_zero, sub_zero, Real.norm_of_nonneg ht0, abs_of_nonneg ht0] at hmvt
    rw [Real.norm_of_nonneg (sq_nonneg t)]
    have hrt : ‖g t - (g' * t + (1 / 2) * g'' * t ^ 2)‖ = ‖r t‖ := rfl
    rw [hrt]
    calc
      ‖r t‖ ≤ c * t * t := hmvt
      _ = c * t ^ 2 := by ring
  · have hbound : ∀ x ∈ Set.Icc t (0 : ℝ), ‖deriv g x - g' - g'' * x‖ ≤ c * |t| := by
      intro x hx
      have hx_abs : |x| ≤ |t| := by
        rw [abs_of_nonpos hx.2, abs_of_neg ht0]
        linarith [hx.1]
      have hx_ball : dist x 0 < δ := by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact lt_of_le_of_lt hx_abs hts
      have hx_le := (hball hx_ball).1
      calc
        ‖deriv g x - g' - g'' * x‖ ≤ c * ‖x‖ := hx_le
        _ = c * |x| := by rw [Real.norm_eq_abs]
        _ ≤ c * |t| := by gcongr
    have hdiff : ∀ x ∈ Set.Icc t (0 : ℝ), HasDerivAt r (deriv g x - g' - g'' * x) x := by
      intro x hx
      have hx_abs : |x| ≤ |t| := by
        rw [abs_of_nonpos hx.2, abs_of_neg ht0]
        linarith [hx.1]
      have hx_ball : dist x 0 < δ := by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact lt_of_le_of_lt hx_abs hts
      exact (hball hx_ball).2
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := r) (f' := fun x ↦ deriv g x - g' - g'' * x) (s := Set.Icc t 0) (C := c * |t|)
      (fun x hx ↦ (hdiff x hx).hasDerivWithinAt) hbound (convex_Icc t 0)
      (Set.right_mem_Icc.mpr (le_of_lt ht0)) (Set.left_mem_Icc.mpr (le_of_lt ht0))
    rw [hr0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [Real.norm_of_nonneg (sq_nonneg t)]
    have hrt : ‖g t - (g' * t + (1 / 2) * g'' * t ^ 2)‖ = |r t| := Real.norm_eq_abs (r t)
    rw [hrt]
    calc
      |r t| ≤ c * |t| * |t| := hmvt
      _ = c * |t| ^ 2 := by ring
      _ = c * t ^ 2 := by rw [sq_abs]

/-- **Implicit curve 2-jet extraction.** If `G : ℝ × ℝ → ℝ` has a 2nd-order Taylor expansion at
`(0, 0)` with `G (0, 0) = 0`, 1-jet `(Gx, Gy)`, and Hessian entries `(Gxx, Gxy, Gyy)`, and
`g : ℝ → ℝ` is differentiable near `0` with `g 0 = 0`, `HasDerivAt g g' 0`,
`HasDerivAt (deriv g) g'' 0`, and `G (t, g t) = 0` near `0`, then
`Gxx + 2 * Gxy * g' + Gyy * g' ^ 2 + Gy * g'' = 0`. -/
theorem implicit_curve_second_deriv {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    {Gx Gy Gxx Gxy Gyy g' g'' : ℝ}
    (hG0 : G (0, 0) = 0)
    (hT : HasSecondOrderTaylorAtZero G Gx Gy Gxx Gxy Gyy)
    (hg0 : g 0 = 0) (hg_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t)
    (hg' : HasDerivAt g g' 0) (hg'' : HasDerivAt (deriv g) g'' 0)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), G (t, g t) = 0) :
    Gxx + 2 * Gxy * g' + Gyy * g' ^ 2 + Gy * g'' = 0 := by
  have hF := hasFDerivAt_of_hasSecondOrderTaylorAtZero hG0 hT
  have hlin : Gx + Gy * g' = 0 := implicit_curve_deriv hF hg0 hg' hzero
  have hg_tay := oneDim_second_order_taylor hg0 hg_diff hg' hg''
  have hg_bigO : g =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
    have h1 : (fun t : ℝ ↦ g t - g' * t) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
      simpa only [hg0, sub_zero, smul_eq_mul, mul_comm g'] using hg'.isLittleO
    have h2 : (fun t : ℝ ↦ g' * t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t :=
      (Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (𝓝 0)).const_mul_left g'
    have h3 := h1.isBigO.add h2
    simpa only [sub_add_cancel] using h3
  have hcurve_bigO : (fun t : ℝ ↦ ‖(t, g t)‖ ^ 2) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    have hp : (fun t : ℝ ↦ (t, g t)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t :=
      (Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (𝓝 0)).prod_left hg_bigO
    have hsq : (fun t : ℝ ↦ ‖(t, g t)‖ ^ 2) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ ‖t‖ ^ 2 :=
      hp.norm_norm.pow 2
    refine hsq.trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with t
    simp [Real.norm_eq_abs, sq_abs]
  have hcurve_tendsto : Tendsto (fun t : ℝ ↦ (t, g t)) (𝓝 (0 : ℝ)) (𝓝 (0, 0)) := by
    have hcont : ContinuousAt g 0 := hg'.continuousAt
    have hprod : Tendsto (fun t : ℝ ↦ (t, g t)) (𝓝 (0 : ℝ)) (𝓝 (0, g 0)) :=
      tendsto_id.prodMk_nhds hcont.tendsto
    rwa [hg0] at hprod
  have hT_comp : (fun t : ℝ ↦
      G (t, g t) - (Gx * t + Gy * g t +
        (1 / 2) * Gxx * t ^ 2 + Gxy * t * g t + (1 / 2) * Gyy * (g t) ^ 2))
      =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 :=
    (hT.comp_tendsto hcurve_tendsto).trans_isBigO hcurve_bigO
  have hGzero : (fun t : ℝ ↦ G (t, g t)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hzero] with t ht
    exact ht.symm
  have hpoly : (fun t : ℝ ↦
      Gx * t + Gy * g t +
        (1 / 2) * Gxx * t ^ 2 + Gxy * t * g t + (1 / 2) * Gyy * (g t) ^ 2)
      =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    have hsub := hGzero.sub hT_comp
    simpa only [sub_sub_cancel] using hsub
  have hg_lin_o : (fun t : ℝ ↦ g t - g' * t) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
    simpa only [hg0, sub_zero, smul_eq_mul, mul_comm g'] using hg'.isLittleO
  have hterm_xy : (fun t : ℝ ↦ Gxy * t * (g t - g' * t)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    have hm := (Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (𝓝 0)).mul_isLittleO hg_lin_o
    have h2 : (fun t : ℝ ↦ Gxy * (t * (g t - g' * t))) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
      simpa only [sq] using hm.const_mul_left Gxy
    simpa only [mul_assoc] using h2
  have hterm_yy :
      (fun t : ℝ ↦ (1 / 2) * Gyy * ((g t) ^ 2 - (g' * t) ^ 2)) =o[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 2 := by
    have hsum_bigO : (fun t : ℝ ↦ g t + g' * t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t :=
      hg_bigO.add ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (𝓝 0)).const_mul_left g')
    have hm := hsum_bigO.mul_isLittleO hg_lin_o
    have hmul : (fun t : ℝ ↦ (g t) ^ 2 - (g' * t) ^ 2) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
      have heq : (fun t : ℝ ↦ (g t) ^ 2 - (g' * t) ^ 2) =
          fun t ↦ (g t + g' * t) * (g t - g' * t) := by
        funext t
        ring
      rw [heq]
      simpa only [sq] using hm
    exact hmul.const_mul_left ((1 / 2) * Gyy)
  have hterm_y :
      (fun t : ℝ ↦ Gy * (g t - (g' * t + (1 / 2) * g'' * t ^ 2))) =o[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ 2 := hg_tay.const_mul_left Gy
  have hquad_o :
      (fun t : ℝ ↦ ((1 / 2) * (Gxx + 2 * Gxy * g' + Gyy * g' ^ 2 + Gy * g'')) * t ^ 2)
        =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    have hcomb := ((hpoly.sub hterm_y).sub hterm_xy).sub hterm_yy
    have heq : (fun t : ℝ ↦
        (Gx * t + Gy * g t + (1 / 2) * Gxx * t ^ 2 + Gxy * t * g t + (1 / 2) * Gyy * (g t) ^ 2) -
          Gy * (g t - (g' * t + (1 / 2) * g'' * t ^ 2)) -
          Gxy * t * (g t - g' * t) -
          (1 / 2) * Gyy * ((g t) ^ 2 - (g' * t) ^ 2)) =
        fun t : ℝ ↦ ((1 / 2) * (Gxx + 2 * Gxy * g' + Gyy * g' ^ 2 + Gy * g'')) * t ^ 2 := by
      funext t
      have hlin_t : (Gx + Gy * g') * t = 0 := by rw [hlin, zero_mul]
      linarith [hlin_t]
    rw [heq] at hcomb
    exact hcomb
  have hhalf := eq_zero_of_mul_sq_isLittleO_sq hquad_o
  linarith

/-- **Solved implicit curve second derivative.** Under the hypotheses of
`implicit_curve_second_deriv` with `Gy ≠ 0`,
`g'' = -(Gxx + 2 * Gxy * g' + Gyy * g' ^ 2) / Gy`. -/
theorem implicit_curve_second_deriv_eq {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    {Gx Gy Gxx Gxy Gyy g' g'' : ℝ}
    (hG0 : G (0, 0) = 0)
    (hT : HasSecondOrderTaylorAtZero G Gx Gy Gxx Gxy Gyy)
    (hg0 : g 0 = 0) (hg_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t)
    (hg' : HasDerivAt g g' 0) (hg'' : HasDerivAt (deriv g) g'' 0)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), G (t, g t) = 0) (hGy : Gy ≠ 0) :
    g'' = -(Gxx + 2 * Gxy * g' + Gyy * g' ^ 2) / Gy := by
  have h2 := implicit_curve_second_deriv hG0 hT hg0 hg_diff hg' hg'' hzero
  field_simp [hGy]
  linarith

/-- Helper: a continuous linear map `L : ℝ →L[ℝ] ℝ` is invertible iff `L 1 ≠ 0`. -/
private lemma isInvertible_real_clm_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toLinearMap := L.toLinearMap
      invFun := fun y ↦ (L 1)⁻¹ * y
      left_inv := fun x ↦ by
        have hLx : L x = x * L 1 := by
          simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
        change (L 1)⁻¹ * L x = x
        rw [hLx]
        field_simp [hL]
      right_inv := fun y ↦ by
        have hLx : L ((L 1)⁻¹ * y) = ((L 1)⁻¹ * y) * L 1 := by
          simpa only [smul_eq_mul, mul_one] using L.map_smul ((L 1)⁻¹ * y) (1 : ℝ)
        change L ((L 1)⁻¹ * y) = y
        rw [hLx]
        field_simp [hL]
      continuous_toFun := L.continuous
      continuous_invFun := continuous_const.mul continuous_id }
  exact ⟨e, by ext; rfl⟩

/-- **Existence and 2-jet extraction for `C^k` implicit curves ($k \ge 2$).**
Let `G : ℝ × ℝ → ℝ` be `C^n` on an open neighborhood `s` of `(0, 0)` with `2 ≤ n`, `G (0, 0) = 0`,
a 2nd-order Taylor expansion at `(0, 0)` with coefficients `(Gx, Gy, Gxx, Gxy, Gyy)`, and
`Gy ≠ 0`. Then there exist an open neighborhood `U` of `0` and a function `g : ℝ → ℝ` which is
`C^n` on `U` with `g 0 = 0`, `G (t, g t) = 0` near `0`,
`deriv g 0 = -Gx / Gy`, and
`deriv (deriv g) 0 = -(Gxx + 2 * Gxy * (-Gx / Gy) + Gyy * (-Gx / Gy) ^ 2) / Gy`. -/
theorem exists_implicit_curve_jet2 {G : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {n : WithTop ℕ∞}
    {Gx Gy Gxx Gxy Gyy : ℝ}
    (hG : ContDiffOn ℝ n G s) (hs : IsOpen s) (h0s : (0, 0) ∈ s) (hn : (2 : WithTop ℕ∞) ≤ n)
    (hG0 : G (0, 0) = 0)
    (hT : HasSecondOrderTaylorAtZero G Gx Gy Gxx Gxy Gyy)
    (hGy : Gy ≠ 0) :
    ∃ (U : Set ℝ) (g : ℝ → ℝ),
      IsOpen U ∧ (0 : ℝ) ∈ U ∧ ContDiffOn ℝ n g U ∧
      g 0 = 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), G (t, g t) = 0) ∧
      deriv g 0 = -Gx / Gy ∧
      deriv (deriv g) 0 = -(Gxx + 2 * Gxy * (-Gx / Gy) + Gyy * (-Gx / Gy) ^ 2) / Gy := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hn
    exact absurd hn (by decide)
  have hF := hasFDerivAt_of_hasSecondOrderTaylorAtZero hG0 hT
  have hfderiv_eq : fderiv ℝ G (0, 0) =
      Gx • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy • ContinuousLinearMap.snd ℝ ℝ ℝ := hF.fderiv
  have hi : (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply isInvertible_real_clm_of_apply_one_ne_zero
    simp [hfderiv_eq, hGy]
  obtain ⟨U, hU, h0U, hg_cd⟩ :=
    hG.exists_isOpen_contDiffOn_implicitFunction hs h0s hn0 hi
  let hGat : ContDiffAt ℝ n G (0, 0) := hG.contDiffAt (hs.mem_nhds h0s)
  let g : ℝ → ℝ := hGat.implicitFunction hn0 hi
  have hg0 : g 0 = 0 := hGat.implicitFunction_apply_self hn0 hi
  have hzero : ∀ᶠ t in 𝓝 (0 : ℝ), G (t, g t) = 0 := by
    filter_upwards [hGat.eventually_apply_implicitFunction hn0 hi] with t ht
    rw [ht, hG0]
  have hg_cd2 : ContDiffAt ℝ 2 g 0 :=
    (hg_cd.contDiffAt (hU.mem_nhds h0U)).of_le hn
  have hg_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t := by
    filter_upwards [hU.mem_nhds h0U] with t ht
    exact ((hg_cd.contDiffAt (hU.mem_nhds ht)).of_le hn).differentiableAt (by decide)
  have hg' : HasDerivAt g (deriv g 0) 0 :=
    (hg_cd2.differentiableAt (by decide)).hasDerivAt
  have hderiv_diff : DifferentiableAt ℝ (deriv g) 0 := by
    have hcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (deriv g) 0 :=
      hg_cd2.derivWithin (m := 1) (by decide)
    exact hcd1.differentiableAt (by decide)
  have hg'' : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hderiv_diff.hasDerivAt
  have hd1 : deriv g 0 = -Gx / Gy :=
    implicit_curve_deriv_eq hF hg0 hg' hzero hGy
  have hd2 : deriv (deriv g) 0 =
      -(Gxx + 2 * Gxy * (-Gx / Gy) + Gyy * (-Gx / Gy) ^ 2) / Gy := by
    have h := implicit_curve_second_deriv_eq hG0 hT hg0 hg_diff hg' hg'' hzero hGy
    rw [hd1] at h
    exact h
  exact ⟨U, g, hU, h0U, hg_cd, hg0, hzero, hd1, hd2⟩

/-! ### Order-2 contact, 2-jet agreement, and transversality of implicit curves -/

/-- Two curve germs `g₁, g₂ : ℝ → ℝ` at `0` have 2-jet agreement (contact of order at least `3`)
at `0` if they agree in value, first derivative, and second derivative at `0`. -/
def HasTwoJetAgreement (g₁ g₂ : ℝ → ℝ) : Prop :=
  g₁ 0 = g₂ 0 ∧ deriv g₁ 0 = deriv g₂ 0 ∧ deriv (deriv g₁) 0 = deriv (deriv g₂) 0

/-- Defining formula for `SurfaceFourSpace.HasTwoJetAgreement`. -/
theorem hasTwoJetAgreement_def (g₁ g₂ : ℝ → ℝ) :
    HasTwoJetAgreement g₁ g₂ =
      (g₁ 0 = g₂ 0 ∧ deriv g₁ 0 = deriv g₂ 0 ∧ deriv (deriv g₁) 0 = deriv (deriv g₂) 0) := rfl

/-- Defining equivalence for `SurfaceFourSpace.HasTwoJetAgreement`. -/
@[simp] theorem hasTwoJetAgreement_iff (g₁ g₂ : ℝ → ℝ) :
    HasTwoJetAgreement g₁ g₂ ↔
      g₁ 0 = g₂ 0 ∧ deriv g₁ 0 = deriv g₂ 0 ∧ deriv (deriv g₁) 0 = deriv (deriv g₂) 0 := Iff.rfl

/-- `HasTwoJetAgreement` is reflexive. -/
theorem hasTwoJetAgreement_refl (g : ℝ → ℝ) : HasTwoJetAgreement g g := ⟨rfl, rfl, rfl⟩

/-- `HasTwoJetAgreement` is symmetric. -/
theorem hasTwoJetAgreement_symm {g₁ g₂ : ℝ → ℝ} (h : HasTwoJetAgreement g₁ g₂) :
    HasTwoJetAgreement g₂ g₁ := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- `HasTwoJetAgreement` is transitive. -/
theorem hasTwoJetAgreement_trans {g₁ g₂ g₃ : ℝ → ℝ}
    (h₁₂ : HasTwoJetAgreement g₁ g₂) (h₂₃ : HasTwoJetAgreement g₂ g₃) :
    HasTwoJetAgreement g₁ g₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

/-- Two curve germs `g₁, g₂ : ℝ → ℝ` at `0` have exact order-2 contact (ordinary tangency) at `0`
if they agree in value and first derivative at `0` while their second derivatives at `0` differ. -/
def HasOrderTwoContact (g₁ g₂ : ℝ → ℝ) : Prop :=
  g₁ 0 = g₂ 0 ∧ deriv g₁ 0 = deriv g₂ 0 ∧ deriv (deriv g₁) 0 ≠ deriv (deriv g₂) 0

/-- Defining formula for `SurfaceFourSpace.HasOrderTwoContact`. -/
theorem hasOrderTwoContact_def (g₁ g₂ : ℝ → ℝ) :
    HasOrderTwoContact g₁ g₂ =
      (g₁ 0 = g₂ 0 ∧ deriv g₁ 0 = deriv g₂ 0 ∧ deriv (deriv g₁) 0 ≠ deriv (deriv g₂) 0) := rfl

/-- Defining equivalence for `SurfaceFourSpace.HasOrderTwoContact`. -/
@[simp] theorem hasOrderTwoContact_iff (g₁ g₂ : ℝ → ℝ) :
    HasOrderTwoContact g₁ g₂ ↔
      g₁ 0 = g₂ 0 ∧ deriv g₁ 0 = deriv g₂ 0 ∧ deriv (deriv g₁) 0 ≠ deriv (deriv g₂) 0 := Iff.rfl

/-- `HasOrderTwoContact` is symmetric. -/
theorem hasOrderTwoContact_symm {g₁ g₂ : ℝ → ℝ} (h : HasOrderTwoContact g₁ g₂) :
    HasOrderTwoContact g₂ g₁ := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Exact order-2 contact excludes 2-jet agreement. -/
theorem not_hasTwoJetAgreement_of_hasOrderTwoContact {g₁ g₂ : ℝ → ℝ}
    (h : HasOrderTwoContact g₁ g₂) : ¬ HasTwoJetAgreement g₁ g₂ :=
  fun h2 ↦ h.2.2 h2.2.2

/-- Two implicit curves with gradients `(Gx₁, Gy₁)` and `(Gx₂, Gy₂)` are transverse at the origin
when their Jacobian determinant `Gx₁ Gy₂ - Gy₁ Gx₂` is nonzero. -/
def AreTransverseImplicit (Gx₁ Gy₁ Gx₂ Gy₂ : ℝ) : Prop :=
  Gx₁ * Gy₂ - Gy₁ * Gx₂ ≠ 0

/-- Defining equivalence for `SurfaceFourSpace.AreTransverseImplicit`. -/
@[simp] theorem areTransverseImplicit_iff (Gx₁ Gy₁ Gx₂ Gy₂ : ℝ) :
    AreTransverseImplicit Gx₁ Gy₁ Gx₂ Gy₂ ↔ Gx₁ * Gy₂ - Gy₁ * Gx₂ ≠ 0 := Iff.rfl

/-- Transversality is symmetric in the two implicit curves. -/
theorem areTransverseImplicit_symm {Gx₁ Gy₁ Gx₂ Gy₂ : ℝ}
    (h : AreTransverseImplicit Gx₁ Gy₁ Gx₂ Gy₂) :
    AreTransverseImplicit Gx₂ Gy₂ Gx₁ Gy₁ := by
  rw [areTransverseImplicit_iff] at h ⊢
  intro heq; apply h; linarith

/-- Two transverse implicit curves with `Gy₁ ≠ 0` and `Gy₂ ≠ 0` have distinct tangent slopes
`-Gx₁ / Gy₁ ≠ -Gx₂ / Gy₂`. -/
theorem slopes_ne_of_areTransverseImplicit {Gx₁ Gy₁ Gx₂ Gy₂ : ℝ}
    (ht : AreTransverseImplicit Gx₁ Gy₁ Gx₂ Gy₂) (hGy₁ : Gy₁ ≠ 0) (hGy₂ : Gy₂ ≠ 0) :
    -Gx₁ / Gy₁ ≠ -Gx₂ / Gy₂ := by
  intro heq; apply ht
  have hcross : -Gx₁ * Gy₂ = -Gx₂ * Gy₁ := by field_simp [hGy₁, hGy₂] at heq; linarith
  linarith

/-- **Bridge lemma**: two implicit curves whose gradients are transverse cannot have order-2
contact at `0` (they disagree already at order 1). -/
theorem not_hasOrderTwoContact_of_areTransverseImplicit
    {G₁ G₂ : ℝ × ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {Gx₁ Gy₁ Gx₂ Gy₂ : ℝ}
    (hG₁ : HasFDerivAt G₁
      (Gx₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hG₂ : HasFDerivAt G₂
      (Gx₂ • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (hd₁ : DifferentiableAt ℝ g₁ 0) (hd₂ : DifferentiableAt ℝ g₂ 0)
    (hz₁ : ∀ᶠ t in 𝓝 (0 : ℝ), G₁ (t, g₁ t) = 0)
    (hz₂ : ∀ᶠ t in 𝓝 (0 : ℝ), G₂ (t, g₂ t) = 0)
    (hGy₁ : Gy₁ ≠ 0) (hGy₂ : Gy₂ ≠ 0)
    (ht : AreTransverseImplicit Gx₁ Gy₁ Gx₂ Gy₂) :
    ¬ HasOrderTwoContact g₁ g₂ := by
  intro hc
  have hs₁ := implicit_curve_deriv_eq hG₁ hg₁0 hd₁.hasDerivAt hz₁ hGy₁
  have hs₂ := implicit_curve_deriv_eq hG₂ hg₂0 hd₂.hasDerivAt hz₂ hGy₂
  exact slopes_ne_of_areTransverseImplicit ht hGy₁ hGy₂ (hs₁.symm.trans (hc.2.1.trans hs₂))

/-- **Bridge lemma**: two implicit curves whose gradients are transverse cannot have 2-jet
agreement at `0` (they disagree already at order 1). -/
theorem not_hasTwoJetAgreement_of_areTransverseImplicit
    {G₁ G₂ : ℝ × ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {Gx₁ Gy₁ Gx₂ Gy₂ : ℝ}
    (hG₁ : HasFDerivAt G₁
      (Gx₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hG₂ : HasFDerivAt G₂
      (Gx₂ • ContinuousLinearMap.fst ℝ ℝ ℝ + Gy₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    (hd₁ : DifferentiableAt ℝ g₁ 0) (hd₂ : DifferentiableAt ℝ g₂ 0)
    (hz₁ : ∀ᶠ t in 𝓝 (0 : ℝ), G₁ (t, g₁ t) = 0)
    (hz₂ : ∀ᶠ t in 𝓝 (0 : ℝ), G₂ (t, g₂ t) = 0)
    (hGy₁ : Gy₁ ≠ 0) (hGy₂ : Gy₂ ≠ 0)
    (ht : AreTransverseImplicit Gx₁ Gy₁ Gx₂ Gy₂) :
    ¬ HasTwoJetAgreement g₁ g₂ := by
  intro hc
  have hs₁ := implicit_curve_deriv_eq hG₁ hg₁0 hd₁.hasDerivAt hz₁ hGy₁
  have hs₂ := implicit_curve_deriv_eq hG₂ hg₂0 hd₂.hasDerivAt hz₂ hGy₂
  exact slopes_ne_of_areTransverseImplicit ht hGy₁ hGy₂ (hs₁.symm.trans (hc.2.1.trans hs₂))

/-! ### Concrete positive and negative witnesses -/

/-- Positive and negative witnesses for `HasParallelNormals`, `AreTransverseImplicit`,
`HasOrderTwoContact`, and `HasTwoJetAgreement`. -/
theorem jetUnfolding_witnesses :
    HasParallelNormals ![1, 0, 0] ![2, 0, 0] ∧
      ¬ HasParallelNormals ![1, 0, 0] ![0, 1, 0] ∧
      AreTransverseImplicit 1 0 0 1 ∧
      ¬ AreTransverseImplicit 1 1 2 2 ∧
      HasOrderTwoContact (fun t : ℝ ↦ t ^ 2) (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ¬ HasOrderTwoContact (fun t : ℝ ↦ t ^ 3) (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ¬ HasOrderTwoContact (fun t : ℝ ↦ t) (fun _ : ℝ ↦ (0 : ℝ)) ∧
      HasTwoJetAgreement (fun t : ℝ ↦ t ^ 3) (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ¬ HasTwoJetAgreement (fun t : ℝ ↦ t ^ 2) (fun _ : ℝ ↦ (0 : ℝ)) := by
  have hzero_d1 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
    funext t; exact deriv_const t (0 : ℝ)
  have hsq_d1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by funext t; simp
  have hsq_d2 : deriv (fun t : ℝ ↦ (2 : ℝ) * t) 0 = 2 := by
    have h' : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    exact h'.deriv
  have hcub_d1 : deriv (fun t : ℝ ↦ t ^ 3) = fun t : ℝ ↦ 3 * t ^ 2 := by funext t; simp
  have hcub_d2 : deriv (fun t : ℝ ↦ (3 : ℝ) * t ^ 2) 0 = 0 := by
    have h' : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) * t ^ 2) (3 * (2 * (0 : ℝ))) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 : ℝ)
    simp [h'.deriv]
  have hsq : HasOrderTwoContact (fun t : ℝ ↦ t ^ 2) (fun _ : ℝ ↦ (0 : ℝ)) :=
    ⟨by simp, by rw [hsq_d1, hzero_d1]; norm_num,
      by rw [hsq_d1, hsq_d2, hzero_d1, hzero_d1]; norm_num⟩
  have hcub : HasTwoJetAgreement (fun t : ℝ ↦ t ^ 3) (fun _ : ℝ ↦ (0 : ℝ)) :=
    ⟨by simp, by rw [hcub_d1, hzero_d1]; norm_num, by rw [hcub_d1, hcub_d2, hzero_d1, hzero_d1]⟩
  refine ⟨?_, ?_, by simp [AreTransverseImplicit], by simp [AreTransverseImplicit], hsq,
    fun h ↦ h.2.2 hcub.2.2, ?_, hcub, not_hasTwoJetAgreement_of_hasOrderTwoContact hsq⟩
  · ext i; fin_cases i <;> simp [cross3_zero_val, cross3_one_val, cross3_two_val]
  · intro h; have h2 := congrFun h 2; simp [cross3_two_val] at h2
  · intro h; have hd := h.2.1; have hid : deriv (fun t : ℝ ↦ t) 0 = 1 := by simp
    rw [hid, hzero_d1] at hd; exact one_ne_zero hd

end SurfaceFourSpace
