module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumericalAnalysis.Approximation.BezierCurve

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine

/-!
# Vector-Valued Bézier Curves, De Casteljau Subdivision, and $C^2$ Spline Gluing

This module builds on the canonical Bézier evaluation `NumericalAnalysis.bezierEval` and degree
elevation `NumericalAnalysis.degreeElevate` from
`PaperLib.NumericalAnalysis.Approximation.BezierCurve` in arbitrary real vector spaces and real
normed spaces (without finite-dimensionality assumptions), providing algebraic identities, exact
forward-difference first and second derivative formulas, affine parameter rescaling, convex-hull
perturbation bounds, midpoint de Casteljau subdivision (in general degree and specialized to
degrees 2 and 5), explicit cubic-to-quintic degree-elevation coefficients, $C^2$ piecewise curve
gluing across single breakpoints and strictly monotone knot partitions, and a concrete non-flat
spatial cubic witness in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `PaperLib.NumericalAnalysis.bezierEval_zero_deg`,
  `PaperLib.NumericalAnalysis.bezierEval_add`, `PaperLib.NumericalAnalysis.bezierEval_sub`,
  `PaperLib.NumericalAnalysis.bezierEval_neg`, `PaperLib.NumericalAnalysis.bezierEval_smul`,
  `PaperLib.NumericalAnalysis.bezierEval_linear_map`,
  `PaperLib.NumericalAnalysis.bezierEval_flip`: algebraic, linearity, and reversal-symmetry API
  for `NumericalAnalysis.bezierEval`.
- `PaperLib.NumericalAnalysis.contDiff_bezierEval`,
  `PaperLib.NumericalAnalysis.continuous_bezierEval`,
  `PaperLib.NumericalAnalysis.differentiable_bezierEval`,
  `PaperLib.NumericalAnalysis.hasDerivAt_bezierEval_succ`,
  `PaperLib.NumericalAnalysis.deriv_bezierEval_succ`,
  `PaperLib.NumericalAnalysis.hasDerivAt_bezierEval_zero`,
  `PaperLib.NumericalAnalysis.deriv_bezierEval_zero`,
  `PaperLib.NumericalAnalysis.hasDerivAt_bezierEval_one`,
  `PaperLib.NumericalAnalysis.deriv_bezierEval_one`,
  `PaperLib.NumericalAnalysis.hasDerivAt_deriv_bezierEval`,
  `PaperLib.NumericalAnalysis.deriv_deriv_bezierEval`,
  `PaperLib.NumericalAnalysis.deriv_deriv_bezierEval_zero`,
  `PaperLib.NumericalAnalysis.deriv_deriv_bezierEval_one`,
  `PaperLib.NumericalAnalysis.bezierEval_five_deriv_zero`,
  `PaperLib.NumericalAnalysis.bezierEval_five_deriv_one`,
  `PaperLib.NumericalAnalysis.bezierEval_five_secondDeriv_zero`,
  `PaperLib.NumericalAnalysis.bezierEval_five_secondDeriv_one`,
  `PaperLib.NumericalAnalysis.hasDerivAt_bezierEval_affine`,
  `PaperLib.NumericalAnalysis.deriv_bezierEval_affine`,
  `PaperLib.NumericalAnalysis.hasDerivAt_deriv_bezierEval_affine`,
  `PaperLib.NumericalAnalysis.deriv_deriv_bezierEval_affine`,
  `PaperLib.NumericalAnalysis.bezierEval_affine_left`,
  `PaperLib.NumericalAnalysis.bezierEval_affine_right`: regularity, forward-difference
  derivatives, and affine rescaling.
- `PaperLib.NumericalAnalysis.norm_bezierEval_sub_le_max`: convex-hull perturbation bound.
- `PaperLib.NumericalAnalysis.deCasteljauMidpointLeft`,
  `PaperLib.NumericalAnalysis.deCasteljauMidpointRight`,
  `PaperLib.NumericalAnalysis.bezierEval_subdivide_left`,
  `PaperLib.NumericalAnalysis.bezierEval_subdivide_right`,
  `PaperLib.NumericalAnalysis.deCasteljauQuadLeft`,
  `PaperLib.NumericalAnalysis.deCasteljauQuadRight`,
  `PaperLib.NumericalAnalysis.bezierEval_two_subdivide_left`,
  `PaperLib.NumericalAnalysis.bezierEval_two_subdivide_right`,
  `PaperLib.NumericalAnalysis.deCasteljauQuinticLeft`,
  `PaperLib.NumericalAnalysis.deCasteljauQuinticRight`,
  `PaperLib.NumericalAnalysis.bezierEval_five_subdivide_left`,
  `PaperLib.NumericalAnalysis.bezierEval_five_subdivide_right`,
  `PaperLib.NumericalAnalysis.degreeElevate_three_two_eq`: midpoint subdivision and explicit
  cubic-to-quintic degree-elevation coefficients for `NumericalAnalysis.degreeElevate`.
- `PaperLib.NumericalAnalysis.contDiff_piecewise_two_of_deriv_eq`,
  `PaperLib.NumericalAnalysis.contDiffOn_piecewise_two_of_deriv_eq`,
  `PaperLib.NumericalAnalysis.hasDerivAt_piecewise_two_of_deriv_eq`,
  `PaperLib.NumericalAnalysis.hasDerivWithinAt_piecewise_two_of_deriv_eq`,
  `PaperLib.NumericalAnalysis.hasDerivAt_deriv_piecewise_two_of_deriv_eq`,
  `PaperLib.NumericalAnalysis.contDiffOn_piecewise_two_of_iteratedDerivWithin_eq`,
  `PaperLib.NumericalAnalysis.hasDerivWithinAt_piecewise_two_of_iteratedDerivWithin_eq`,
  `PaperLib.NumericalAnalysis.hasDerivAt_piecewise_two_of_iteratedDerivWithin_eq`,
  `PaperLib.NumericalAnalysis.piecewiseSpline`,
  `PaperLib.NumericalAnalysis.contDiff_piecewiseSpline`,
  `PaperLib.NumericalAnalysis.contDiffOn_piecewiseSpline`,
  `PaperLib.NumericalAnalysis.contDiffOn_piecewiseSpline_succ`,
  `PaperLib.NumericalAnalysis.piecewiseSpline_eq_seg`,
  `PaperLib.NumericalAnalysis.deriv_piecewiseSpline_eq`,
  `PaperLib.NumericalAnalysis.deriv_deriv_piecewiseSpline_eq`,
  `PaperLib.NumericalAnalysis.piecewiseSpline_at_start`,
  `PaperLib.NumericalAnalysis.piecewiseSpline_at_end`: $C^2$ two-piece and multi-segment spline
  gluing on intervals and finite partitions.
- `PaperLib.NumericalAnalysis.twistedCubicControlPoints`: concrete non-flat spatial cubic Bézier
  control polygon in `EuclideanSpace ℝ (Fin 3)`.

## References

- R. T. Farouki, *Pythagorean-Hodograph Curves: Algebra and Geometry Inseparable*,
  Springer-Verlag, Berlin, 2008. DOI: `10.1007/978-3-540-73398-0`.
- C. de Boor, K. Höllig, and M. A. Sabin, *High accuracy geometric Hermite interpolation*,
  Computer Aided Geometric Design (1987). DOI: `10.1016/0167-8396(87)90002-1`.
- G. Birkhoff, M. H. Schultz, and R. S. Varga, *Piecewise Hermite interpolation in one and two
  variables with applications to partial differential equations*, Numerische Mathematik (1968).
  DOI: `10.1007/bf02161845`.
-/

public section

namespace PaperLib.NumericalAnalysis

open _root_.NumericalAnalysis
open scoped ContDiff Topology

/-! ### 1. Algebraic Identities for Vector-Valued Bézier Curves -/

section VectorBezier

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A degree-$0$ Bézier curve is constantly equal to its sole control point `q 0`. -/
theorem bezierEval_zero_deg (q : Fin 1 → E) (t : ℝ) : bezierEval 0 q t = q 0 := by
  simp [bezierEval_apply]

/-- Linearity of `bezierEval` with respect to pointwise addition of control points. -/
theorem bezierEval_add (n : ℕ) (q₁ q₂ : Fin (n + 1) → E) (t : ℝ) :
    bezierEval n (q₁ + q₂) t = bezierEval n q₁ t + bezierEval n q₂ t := by
  simp only [bezierEval_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Linearity of `bezierEval` with respect to pointwise subtraction of control points. -/
theorem bezierEval_sub (n : ℕ) (q₁ q₂ : Fin (n + 1) → E) (t : ℝ) :
    bezierEval n (q₁ - q₂) t = bezierEval n q₁ t - bezierEval n q₂ t := by
  simp only [bezierEval_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Linearity of `bezierEval` with respect to negation of control points. -/
theorem bezierEval_neg (n : ℕ) (q : Fin (n + 1) → E) (t : ℝ) :
    bezierEval n (-q) t = -bezierEval n q t := by
  simp only [bezierEval_apply, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- Linearity of `bezierEval` with respect to scalar multiplication of control points. -/
theorem bezierEval_smul (n : ℕ) (c : ℝ) (q : Fin (n + 1) → E) (t : ℝ) :
    bezierEval n (c • q) t = c • bezierEval n q t := by
  simp only [bezierEval_apply, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]

/-- Affine/linear equivariance: any `ℝ`-linear map commutes with `bezierEval`. -/
theorem bezierEval_linear_map {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (n : ℕ) (q : Fin (n + 1) → E) (t : ℝ) :
    L (bezierEval n q t) = bezierEval n (fun j ↦ L (q j)) t := by
  simp only [bezierEval_apply, map_sum, L.map_smul]

/-- Reversal symmetry: reversing the control points and replacing $t$ by $1 - t$ preserves the
Bézier curve. -/
theorem bezierEval_flip (n : ℕ) (q : Fin (n + 1) → E) (t : ℝ) :
    bezierEval n (fun j ↦ q j.rev) (1 - t) = bezierEval n q t := by
  rw [bezierEval_apply, bezierEval_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev, bezierBasis_apply]
  have hle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hsub1 : n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) := by omega
  have hsub2 : n - (n - (j : ℕ)) = (j : ℕ) := Nat.sub_sub_self hle
  rw [hsub1, hsub2, Nat.choose_symm hle, sub_sub_cancel]
  congr 1
  ring

end VectorBezier

/-! ### 2. Calculus, Endpoint Derivatives, and Affine Parameter Rescaling -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every Bézier curve is analytic (`C^⊤`, hence smooth of all orders). -/
theorem contDiff_bezierEval (n : ℕ) (q : Fin (n + 1) → E) :
    ContDiff ℝ ⊤ (bezierEval n q) := by
  rw [bezierEval_def]
  exact ContDiff.sum fun j _ ↦ by
    rw [bezierBasis_def]
    exact (Polynomial.contDiff_aeval (bernsteinPolynomial ℝ n j) ⊤).smul contDiff_const

/-- Every Bézier curve is continuous on `ℝ`. -/
theorem continuous_bezierEval (n : ℕ) (q : Fin (n + 1) → E) : Continuous (bezierEval n q) :=
  (contDiff_bezierEval n q).continuous

/-- Every Bézier curve is everywhere differentiable on `ℝ`. -/
theorem differentiable_bezierEval (n : ℕ) (q : Fin (n + 1) → E) :
    Differentiable ℝ (bezierEval n q) :=
  (contDiff_bezierEval n q).differentiable (by simp)

/-- First derivative of a degree-$(n + 1)$ Bézier curve as a degree-$n$ Bézier curve of forward
differences: $\frac{\mathrm{d}}{\mathrm{d}t}\mathbf{x}(t) = (n + 1) \sum_{j=0}^n B_j^n(t)
(\mathbf{q}_{j+1} - \mathbf{q}_j)$. -/
theorem hasDerivAt_bezierEval_succ (n : ℕ) (q : Fin (n + 2) → E) (t : ℝ) :
    HasDerivAt (bezierEval (n + 1) q)
      (((n + 1 : ℕ) : ℝ) • bezierEval n (fun j ↦ q j.succ - q j.castSucc) t) t := by
  convert hasDerivAt_bezierEval (n + 1) q t using 1
  rw [Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel]
  simp only [lt_self_iff_false, ↓reduceIte, zero_sub, mul_neg, neg_smul, Fin.val_succ,
    Nat.zero_lt_succ, Nat.add_sub_cancel]
  have hsucc :
      ∑ j : Fin (n + 1),
          (((n + 1 : ℕ) : ℝ) * (bezierBasis n j t - bezierBasis n ((j : ℕ) + 1) t)) • q j.succ =
        ((n + 1 : ℕ) : ℝ) • ∑ j : Fin (n + 1),
          (bezierBasis n j t • q j.succ - bezierBasis n ((j : ℕ) + 1) t • q j.succ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, sub_smul, mul_smul, mul_smul, ← smul_sub]
  rw [hsucc, Finset.sum_sub_distrib, smul_sub, mul_smul]
  have hshift :
      ∑ j : Fin (n + 1), bezierBasis n ((j : ℕ) + 1) t • q j.succ +
        bezierBasis n 0 t • q 0 =
      ∑ j : Fin (n + 1), bezierBasis n j t • q j.castSucc := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, bezierBasis_eq_zero_of_lt (Nat.lt_succ_self n) t,
      zero_smul, add_zero, add_comm]
    symm
    rw [Fin.sum_univ_succ, Fin.val_zero, Fin.castSucc_zero]
    congr 1
  rw [bezierEval_apply]
  simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [← hshift]
  simp only [smul_sub, smul_add, Finset.smul_sum]
  abel

/-- First derivative `deriv` formula for a degree-$(n + 1)$ Bézier curve. -/
theorem deriv_bezierEval_succ (n : ℕ) (q : Fin (n + 2) → E) (t : ℝ) :
    deriv (bezierEval (n + 1) q) t =
      ((n + 1 : ℕ) : ℝ) • bezierEval n (fun j ↦ q j.succ - q j.castSucc) t :=
  (hasDerivAt_bezierEval_succ n q t).deriv

/-- Endpoint `HasDerivAt` of a degree-$(n + 1)$ Bézier curve at $t = 0$. -/
theorem hasDerivAt_bezierEval_zero (n : ℕ) (q : Fin (n + 2) → E) :
    HasDerivAt (bezierEval (n + 1) q) (((n + 1 : ℕ) : ℝ) • (q 1 - q 0)) 0 := by
  have h := hasDerivAt_bezierEval_succ n q 0
  rw [bezierEval_zero] at h
  simpa using h

/-- Endpoint first derivative of a degree-$(n + 1)$ Bézier curve at $t = 0$. -/
theorem deriv_bezierEval_zero (n : ℕ) (q : Fin (n + 2) → E) :
    deriv (bezierEval (n + 1) q) 0 = ((n + 1 : ℕ) : ℝ) • (q 1 - q 0) :=
  (hasDerivAt_bezierEval_zero n q).deriv

/-- Endpoint `HasDerivAt` of a degree-$(n + 1)$ Bézier curve at $t = 1$. -/
theorem hasDerivAt_bezierEval_one (n : ℕ) (q : Fin (n + 2) → E) :
    HasDerivAt (bezierEval (n + 1) q)
      (((n + 1 : ℕ) : ℝ) • (q (Fin.last (n + 1)) - q (Fin.last n).castSucc)) 1 := by
  have h := hasDerivAt_bezierEval_succ n q 1
  rw [bezierEval_one, Fin.succ_last] at h
  exact h

/-- Endpoint first derivative of a degree-$(n + 1)$ Bézier curve at $t = 1$. -/
theorem deriv_bezierEval_one (n : ℕ) (q : Fin (n + 2) → E) :
    deriv (bezierEval (n + 1) q) 1 =
      ((n + 1 : ℕ) : ℝ) • (q (Fin.last (n + 1)) - q (Fin.last n).castSucc) :=
  (hasDerivAt_bezierEval_one n q).deriv

/-- Second derivative `HasDerivAt` of a degree-$(n + 2)$ Bézier curve as a degree-$n$ Bézier
curve of second differences: $\mathbf{x}''(t) = (n + 2)(n + 1) \sum_{j=0}^n B_j^n(t)
(\mathbf{q}_{j+2} - 2 \mathbf{q}_{j+1} + \mathbf{q}_j)$. -/
theorem hasDerivAt_deriv_bezierEval (n : ℕ) (q : Fin (n + 3) → E) (t : ℝ) :
    HasDerivAt (deriv (bezierEval (n + 2) q))
      (((n + 2) * (n + 1) : ℝ) • bezierEval n
        (fun j ↦ q j.succ.succ - (2 : ℝ) • q j.succ.castSucc + q j.castSucc.castSucc) t) t := by
  have hfun :
      deriv (bezierEval (n + 2) q) =
        fun s ↦ ((n + 2 : ℕ) : ℝ) • bezierEval (n + 1) (fun k ↦ q k.succ - q k.castSucc) s :=
    funext fun s ↦ deriv_bezierEval_succ (n + 1) q s
  rw [hfun]
  have hd :=
    (hasDerivAt_bezierEval_succ n (fun k ↦ q k.succ - q k.castSucc) t).const_smul
      ((n + 2 : ℕ) : ℝ)
  convert hd using 1
  rw [smul_smul, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  congr 1
  refine congrArg (fun fn ↦ bezierEval n fn t) (funext fun j ↦ ?_)
  rw [Fin.succ_castSucc]
  module

/-- Second derivative `deriv (deriv _)` of a degree-$(n + 2)$ Bézier curve. -/
theorem deriv_deriv_bezierEval (n : ℕ) (q : Fin (n + 3) → E) (t : ℝ) :
    deriv (deriv (bezierEval (n + 2) q)) t =
      ((n + 2) * (n + 1) : ℝ) • bezierEval n
        (fun j ↦ q j.succ.succ - (2 : ℝ) • q j.succ.castSucc + q j.castSucc.castSucc) t :=
  (hasDerivAt_deriv_bezierEval n q t).deriv

/-- Endpoint second derivative of a degree-$(n + 2)$ Bézier curve at $t = 0$. -/
theorem deriv_deriv_bezierEval_zero (n : ℕ) (q : Fin (n + 3) → E) :
    deriv (deriv (bezierEval (n + 2) q)) 0 =
      ((n + 2) * (n + 1) : ℝ) • (q 2 - (2 : ℝ) • q 1 + q 0) := by
  rw [deriv_deriv_bezierEval, bezierEval_zero]
  rfl

/-- Endpoint second derivative of a degree-$(n + 2)$ Bézier curve at $t = 1$. -/
theorem deriv_deriv_bezierEval_one (n : ℕ) (q : Fin (n + 3) → E) :
    deriv (deriv (bezierEval (n + 2) q)) 1 =
      ((n + 2) * (n + 1) : ℝ) •
        (q (Fin.last (n + 2)) - (2 : ℝ) • q (Fin.last (n + 1)).castSucc +
          q (Fin.last n).castSucc.castSucc) := by
  simp only [deriv_deriv_bezierEval, bezierEval_one, Fin.succ_last, Nat.succ_eq_add_one]

/-- Quintic Bézier first derivative at $t = 0$: $\mathbf{x}'(0) = 5 (\mathbf{q}_1 - \mathbf{q}_0)$.
-/
theorem bezierEval_five_deriv_zero (q : Fin 6 → E) :
    deriv (bezierEval 5 q) 0 = (5 : ℝ) • (q 1 - q 0) := by
  simpa using deriv_bezierEval_zero 4 q

/-- Quintic Bézier first derivative at $t = 1$: $\mathbf{x}'(1) = 5 (\mathbf{q}_5 - \mathbf{q}_4)$.
-/
theorem bezierEval_five_deriv_one (q : Fin 6 → E) :
    deriv (bezierEval 5 q) 1 = (5 : ℝ) • (q 5 - q 4) := by
  simpa using deriv_bezierEval_one 4 q

/-- Quintic Bézier second derivative at $t = 0$:
$\mathbf{x}''(0) = 20 (\mathbf{q}_2 - 2 \mathbf{q}_1 + \mathbf{q}_0)$. -/
theorem bezierEval_five_secondDeriv_zero (q : Fin 6 → E) :
    deriv (deriv (bezierEval 5 q)) 0 = (20 : ℝ) • (q 2 - (2 : ℝ) • q 1 + q 0) := by
  simpa [show ((3 : ℝ) + 2) * ((3 : ℝ) + 1) = 20 by norm_num] using
    deriv_deriv_bezierEval_zero 3 q

/-- Quintic Bézier second derivative at $t = 1$:
$\mathbf{x}''(1) = 20 (\mathbf{q}_5 - 2 \mathbf{q}_4 + \mathbf{q}_3)$. -/
theorem bezierEval_five_secondDeriv_one (q : Fin 6 → E) :
    deriv (deriv (bezierEval 5 q)) 1 = (20 : ℝ) • (q 5 - (2 : ℝ) • q 4 + q 3) := by
  simpa [show ((3 : ℝ) + 2) * ((3 : ℝ) + 1) = 20 by norm_num] using
    deriv_deriv_bezierEval_one 3 q

/-- Affine parameter rescaling of a Bézier curve: the first derivative of
$u \mapsto \mathbf{x}\bigl((u - a)/(b - a)\bigr)$ is $\frac{1}{b - a} \mathbf{x}'(t)$ with
$t = (u - a)/(b - a)$. -/
theorem hasDerivAt_bezierEval_affine (n : ℕ) (q : Fin (n + 2) → E) (a b u : ℝ) :
    HasDerivAt (fun s ↦ bezierEval (n + 1) q ((s - a) / (b - a)))
      ((1 / (b - a)) • (((n + 1 : ℕ) : ℝ) •
        bezierEval n (fun j ↦ q j.succ - q j.castSucc) ((u - a) / (b - a)))) u := by
  have hlin : HasDerivAt (fun s ↦ (s - a) / (b - a)) (1 / (b - a)) u :=
    ((hasDerivAt_id u).sub_const a).div_const (b - a)
  exact (hasDerivAt_bezierEval_succ n q ((u - a) / (b - a))).scomp u hlin

/-- First derivative `deriv` under affine parameter rescaling on $[a, b]$. -/
theorem deriv_bezierEval_affine (n : ℕ) (q : Fin (n + 2) → E) (a b u : ℝ) :
    deriv (fun s ↦ bezierEval (n + 1) q ((s - a) / (b - a))) u =
      (1 / (b - a)) • (((n + 1 : ℕ) : ℝ) •
        bezierEval n (fun j ↦ q j.succ - q j.castSucc) ((u - a) / (b - a))) :=
  (hasDerivAt_bezierEval_affine n q a b u).deriv

/-- Second derivative under affine parameter rescaling: the second derivative of
$u \mapsto \mathbf{x}\bigl((u - a)/(b - a)\bigr)$ is $\frac{1}{(b - a)^2} \mathbf{x}''(t)$ with
$t = (u - a)/(b - a)$. -/
theorem hasDerivAt_deriv_bezierEval_affine (n : ℕ) (q : Fin (n + 3) → E) (a b u : ℝ) :
    HasDerivAt (deriv (fun s ↦ bezierEval (n + 2) q ((s - a) / (b - a))))
      ((1 / (b - a) ^ 2) • (((n + 2) * (n + 1) : ℝ) • bezierEval n
        (fun j ↦ q j.succ.succ - (2 : ℝ) • q j.succ.castSucc + q j.castSucc.castSucc)
        ((u - a) / (b - a)))) u := by
  have hfun :
      deriv (fun s ↦ bezierEval (n + 2) q ((s - a) / (b - a))) =
        fun s ↦ (1 / (b - a)) • (((n + 2 : ℕ) : ℝ) •
          bezierEval (n + 1) (fun k ↦ q k.succ - q k.castSucc) ((s - a) / (b - a))) :=
    funext fun s ↦ deriv_bezierEval_affine (n + 1) q a b s
  rw [hfun]
  have hd :=
    ((hasDerivAt_bezierEval_affine n (fun k ↦ q k.succ - q k.castSucc) a b u).const_smul
      ((n + 2 : ℕ) : ℝ)).const_smul (1 / (b - a))
  convert hd using 1
  simp_rw [smul_smul]
  have hcoeff :
      (1 / (b - a)) * (((n + 2 : ℕ) : ℝ) * ((1 / (b - a)) * ((n + 1 : ℕ) : ℝ))) =
        (1 / (b - a) ^ 2) * ((n + 2) * (n + 1) : ℝ) := by
    rw [show (1 / (b - a)) * (((n + 2 : ℕ) : ℝ) * ((1 / (b - a)) * ((n + 1 : ℕ) : ℝ))) =
        (1 / (b - a) * (1 / (b - a))) * (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) by ring,
      one_div_mul_one_div, ← sq]
    push_cast
    ring
  rw [hcoeff]
  congr 1
  refine congrArg (fun fn ↦ bezierEval n fn _) (funext fun j ↦ ?_)
  rw [Fin.succ_castSucc]
  module

/-- Second derivative `deriv (deriv _)` under affine parameter rescaling on $[a, b]$. -/
theorem deriv_deriv_bezierEval_affine (n : ℕ) (q : Fin (n + 3) → E) (a b u : ℝ) :
    deriv (deriv (fun s ↦ bezierEval (n + 2) q ((s - a) / (b - a)))) u =
      (1 / (b - a) ^ 2) • (((n + 2) * (n + 1) : ℝ) • bezierEval n
        (fun j ↦ q j.succ.succ - (2 : ℝ) • q j.succ.castSucc + q j.castSucc.castSucc)
        ((u - a) / (b - a))) :=
  (hasDerivAt_deriv_bezierEval_affine n q a b u).deriv

/-- Left endpoint value of an affinely rescaled Bézier curve on $[a, b]$. -/
theorem bezierEval_affine_left (n : ℕ) (q : Fin (n + 1) → E) (a b : ℝ) :
    bezierEval n q ((a - a) / (b - a)) = q 0 := by
  rw [sub_self, zero_div, bezierEval_zero]

/-- Right endpoint value of an affinely rescaled Bézier curve on $[a, b]$ when $a < b$. -/
theorem bezierEval_affine_right (n : ℕ) (q : Fin (n + 1) → E) {a b : ℝ} (hab : a < b) :
    bezierEval n q ((b - a) / (b - a)) = q (Fin.last n) := by
  rw [div_self (sub_ne_zero.mpr hab.ne'), bezierEval_one]

end Calculus

/-! ### 3. Convex-Hull Perturbation Bound on `[0, 1]` -/

section ConvexHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex-hull difference bound: for $t \in [0, 1]$,
$\|\mathbf{x}_1(t) - \mathbf{x}_2(t)\| \le \max_j \|\mathbf{q}_{1, j} - \mathbf{q}_{2, j}\|$. -/
theorem norm_bezierEval_sub_le_max (n : ℕ) (q₁ q₂ : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ‖bezierEval n q₁ t - bezierEval n q₂ t‖ ≤
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ ‖q₁ j - q₂ j‖) := by
  rw [← bezierEval_sub]
  exact norm_bezierEval_le n (q₁ - q₂) ht0 ht1

end ConvexHull

/-! ### 4. Midpoint De Casteljau Subdivision and Cubic-to-Quintic Degree Elevation -/

section DeCasteljau

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Left half control polygon of a degree-$n$ Bézier curve under midpoint de Casteljau subdivision
at $t = 1 / 2$. -/
noncomputable def deCasteljauMidpointLeft (n : ℕ) (q : Fin (n + 1) → E) : Fin (n + 1) → E :=
  fun i : Fin (n + 1) ↦
    (1 / 2 : ℝ) ^ (i : ℕ) • ∑ j : Fin (n + 1), ((i : ℕ).choose (j : ℕ) : ℝ) • q j

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.deCasteljauMidpointLeft`. -/
theorem deCasteljauMidpointLeft_def (n : ℕ) (q : Fin (n + 1) → E) :
    deCasteljauMidpointLeft n q =
      fun i : Fin (n + 1) ↦
        (1 / 2 : ℝ) ^ (i : ℕ) • ∑ j : Fin (n + 1), ((i : ℕ).choose (j : ℕ) : ℝ) • q j := by rfl

@[grind =]
theorem deCasteljauMidpointLeft_apply (n : ℕ) (q : Fin (n + 1) → E) (i : Fin (n + 1)) :
    deCasteljauMidpointLeft n q i =
      (1 / 2 : ℝ) ^ (i : ℕ) • ∑ j : Fin (n + 1), ((i : ℕ).choose (j : ℕ) : ℝ) • q j := by rfl

/-- Right half control polygon of a degree-$n$ Bézier curve under midpoint de Casteljau subdivision
at $t = 1 / 2$, obtained by control-polygon reversal from the left half. -/
noncomputable def deCasteljauMidpointRight (n : ℕ) (q : Fin (n + 1) → E) : Fin (n + 1) → E :=
  fun i : Fin (n + 1) ↦ deCasteljauMidpointLeft n (fun j ↦ q j.rev) i.rev

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.deCasteljauMidpointRight`. -/
theorem deCasteljauMidpointRight_def (n : ℕ) (q : Fin (n + 1) → E) :
    deCasteljauMidpointRight n q =
      fun i : Fin (n + 1) ↦ deCasteljauMidpointLeft n (fun j ↦ q j.rev) i.rev := by rfl

@[grind =]
theorem deCasteljauMidpointRight_apply (n : ℕ) (q : Fin (n + 1) → E) (i : Fin (n + 1)) :
    deCasteljauMidpointRight n q i = deCasteljauMidpointLeft n (fun j ↦ q j.rev) i.rev := by rfl

/-- General-degree left midpoint de Casteljau subdivision identity on $[0, 1 / 2]$. -/
theorem bezierEval_subdivide_left (n : ℕ) (q : Fin (n + 1) → E) (τ : ℝ) :
    bezierEval n (deCasteljauMidpointLeft n q) τ = bezierEval n q (τ / 2) := by
  rw [bezierEval_apply, bezierEval_apply]
  have hexp :
      ∑ i : Fin (n + 1), bezierBasis n i τ • deCasteljauMidpointLeft n q i =
        ∑ j : Fin (n + 1),
          (∑ i : Fin (n + 1),
            (bezierBasis n i τ * (1 / 2 : ℝ) ^ (i : ℕ) *
              ((i : ℕ).choose (j : ℕ) : ℝ))) • q j := by
    simp only [deCasteljauMidpointLeft_apply, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  rw [hexp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    bezierBasis n i τ * (1 / 2 : ℝ) ^ i * (i.choose (j : ℕ) : ℝ))]
  have hfilt :
      ∑ i ∈ Finset.range (n + 1),
          bezierBasis n i τ * (1 / 2 : ℝ) ^ i * (i.choose (j : ℕ) : ℝ) =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ (j : ℕ) ≤ i),
          bezierBasis n i τ * (1 / 2 : ℝ) ^ i * (i.choose (j : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rfl
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
  have hsplit :
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ (j : ℕ) ≤ i),
          bezierBasis n i τ * (1 / 2 : ℝ) ^ i * (i.choose (j : ℕ) : ℝ) =
        ∑ k ∈ Finset.range (n - (j : ℕ) + 1),
          bezierBasis n ((j : ℕ) + k) τ *
            (1 / 2 : ℝ) ^ ((j : ℕ) + k) * (((j : ℕ) + k).choose (j : ℕ) : ℝ) := by
    have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    refine Finset.sum_bij (fun i _ ↦ i - (j : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨(j : ℕ) + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
        by omega⟩
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [Nat.add_sub_of_le hi.2]
  rw [hfilt, hsplit]
  have hterm : ∀ k ∈ Finset.range (n - (j : ℕ) + 1),
      bezierBasis n ((j : ℕ) + k) τ * (1 / 2 : ℝ) ^ ((j : ℕ) + k) *
          (((j : ℕ) + k).choose (j : ℕ) : ℝ) =
        (n.choose (j : ℕ) : ℝ) * (τ / 2) ^ (j : ℕ) *
          (((n - (j : ℕ)).choose k : ℝ) * (τ / 2) ^ k * (1 - τ) ^ (n - (j : ℕ) - k)) := by
    intro k _
    have hch :
        ((n.choose ((j : ℕ) + k) * ((j : ℕ) + k).choose (j : ℕ) : ℕ) : ℝ) =
          ((n.choose (j : ℕ) * (n - (j : ℕ)).choose k : ℕ) : ℝ) := by
      congr 1
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := n) (Nat.le_add_right (j : ℕ) k)
    push_cast at hch
    simp only [bezierBasis_apply]
    rw [show n - ((j : ℕ) + k) = n - (j : ℕ) - k by rw [Nat.sub_add_eq]]
    simp only [pow_add, div_pow, one_div]
    calc
      (n.choose ((j : ℕ) + k) : ℝ) * (τ ^ (j : ℕ) * τ ^ k) * (1 - τ) ^ (n - (j : ℕ) - k) *
            ((2 : ℝ)⁻¹ ^ (j : ℕ) * (2 : ℝ)⁻¹ ^ k) * (((j : ℕ) + k).choose (j : ℕ) : ℝ)
          = ((n.choose ((j : ℕ) + k) : ℝ) * (((j : ℕ) + k).choose (j : ℕ) : ℝ)) *
              (τ ^ (j : ℕ) * (2 : ℝ)⁻¹ ^ (j : ℕ)) *
              ((τ ^ k * (2 : ℝ)⁻¹ ^ k) * (1 - τ) ^ (n - (j : ℕ) - k)) := by ring
      _ = ((n.choose (j : ℕ) : ℝ) * ((n - (j : ℕ)).choose k : ℝ)) *
            (τ ^ (j : ℕ) * (2 : ℝ)⁻¹ ^ (j : ℕ)) *
            ((τ ^ k * (2 : ℝ)⁻¹ ^ k) * (1 - τ) ^ (n - (j : ℕ) - k)) := by rw [hch]
      _ = (n.choose (j : ℕ) : ℝ) * (τ ^ (j : ℕ) * ((2 : ℝ) ^ (j : ℕ))⁻¹) *
            (((n - (j : ℕ)).choose k : ℝ) * (τ ^ k * ((2 : ℝ) ^ k)⁻¹) *
              (1 - τ) ^ (n - (j : ℕ) - k)) := by simp only [inv_pow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom :
      ∑ k ∈ Finset.range (n - (j : ℕ) + 1),
          ((n - (j : ℕ)).choose k : ℝ) * (τ / 2) ^ k * (1 - τ) ^ (n - (j : ℕ) - k) =
        (1 - τ / 2) ^ (n - (j : ℕ)) := by
    rw [show (1 - τ / 2 : ℝ) = τ / 2 + (1 - τ) by ring, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hbinom, bezierBasis_apply]

/-- General-degree right midpoint de Casteljau subdivision identity on $[1 / 2, 1]$. -/
theorem bezierEval_subdivide_right (n : ℕ) (q : Fin (n + 1) → E) (η : ℝ) :
    bezierEval n (deCasteljauMidpointRight n q) η = bezierEval n q ((1 + η) / 2) := by
  have h1 :
      bezierEval n (deCasteljauMidpointRight n q) η =
        bezierEval n (deCasteljauMidpointLeft n (fun j ↦ q j.rev)) (1 - η) := by
    simpa [deCasteljauMidpointRight_def] using
      bezierEval_flip n (deCasteljauMidpointLeft n (fun j ↦ q j.rev)) (1 - η)
  rw [h1, bezierEval_subdivide_left]
  have h2 :
      bezierEval n (fun j ↦ q j.rev) ((1 - η) / 2) =
        bezierEval n q (1 - (1 - η) / 2) := by
    simpa using bezierEval_flip n q (1 - (1 - η) / 2)
  rw [h2, show (1 - (1 - η) / 2 : ℝ) = (1 + η) / 2 by ring]

/-- Left half control points of a quadratic Bézier curve under midpoint de Casteljau subdivision.
-/
noncomputable def deCasteljauQuadLeft (q : Fin 3 → E) : Fin 3 → E :=
  ![q 0, (1 / 2 : ℝ) • (q 0 + q 1), (1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2)]

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.deCasteljauQuadLeft`. -/
theorem deCasteljauQuadLeft_def (q : Fin 3 → E) :
    deCasteljauQuadLeft q =
      ![q 0, (1 / 2 : ℝ) • (q 0 + q 1), (1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2)] := by rfl

@[simp, grind =] theorem deCasteljauQuadLeft_zero (q : Fin 3 → E) :
    deCasteljauQuadLeft q 0 = q 0 := by rfl

@[simp, grind =] theorem deCasteljauQuadLeft_one (q : Fin 3 → E) :
    deCasteljauQuadLeft q 1 = (1 / 2 : ℝ) • (q 0 + q 1) := by rfl

@[simp, grind =] theorem deCasteljauQuadLeft_two (q : Fin 3 → E) :
    deCasteljauQuadLeft q 2 = (1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2) := by rfl

/-- Right half control points of a quadratic Bézier curve under midpoint de Casteljau subdivision.
-/
noncomputable def deCasteljauQuadRight (q : Fin 3 → E) : Fin 3 → E :=
  ![(1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2), (1 / 2 : ℝ) • (q 1 + q 2), q 2]

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.deCasteljauQuadRight`. -/
theorem deCasteljauQuadRight_def (q : Fin 3 → E) :
    deCasteljauQuadRight q =
      ![(1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2), (1 / 2 : ℝ) • (q 1 + q 2), q 2] := by rfl

@[simp, grind =] theorem deCasteljauQuadRight_zero (q : Fin 3 → E) :
    deCasteljauQuadRight q 0 = (1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2) := by rfl

@[simp, grind =] theorem deCasteljauQuadRight_one (q : Fin 3 → E) :
    deCasteljauQuadRight q 1 = (1 / 2 : ℝ) • (q 1 + q 2) := by rfl

@[simp, grind =] theorem deCasteljauQuadRight_two (q : Fin 3 → E) :
    deCasteljauQuadRight q 2 = q 2 := by rfl

/-- Quadratic midpoint de Casteljau left subdivision:
`bezierEval 2 (deCasteljauQuadLeft q) τ = bezierEval 2 q (τ / 2)`. -/
theorem bezierEval_two_subdivide_left (q : Fin 3 → E) (τ : ℝ) :
    bezierEval 2 (deCasteljauQuadLeft q) τ = bezierEval 2 q (τ / 2) := by
  have hq : deCasteljauQuadLeft q = deCasteljauMidpointLeft 2 q := by
    ext i
    fin_cases i <;>
      simp [deCasteljauMidpointLeft_apply, Fin.sum_univ_three, Nat.choose]
    norm_num
  rw [hq, bezierEval_subdivide_left]

/-- Quadratic midpoint de Casteljau right subdivision:
`bezierEval 2 (deCasteljauQuadRight q) η = bezierEval 2 q ((1 + η) / 2)`. -/
theorem bezierEval_two_subdivide_right (q : Fin 3 → E) (η : ℝ) :
    bezierEval 2 (deCasteljauQuadRight q) η = bezierEval 2 q ((1 + η) / 2) := by
  have hq : deCasteljauQuadRight q = deCasteljauMidpointRight 2 q := by
    ext i
    fin_cases i <;>
      simp [deCasteljauMidpointRight_apply, deCasteljauMidpointLeft_apply,
        Fin.sum_univ_three, Nat.choose]
    all_goals norm_num
    all_goals module
  rw [hq, bezierEval_subdivide_right]

/-- Left half control points of a quintic Bézier curve under midpoint de Casteljau subdivision. -/
noncomputable def deCasteljauQuinticLeft (q : Fin 6 → E) : Fin 6 → E :=
  ![q 0,
    (1 / 2 : ℝ) • (q 0 + q 1),
    (1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2),
    (1 / 8 : ℝ) • (q 0 + (3 : ℝ) • q 1 + (3 : ℝ) • q 2 + q 3),
    (1 / 16 : ℝ) • (q 0 + (4 : ℝ) • q 1 + (6 : ℝ) • q 2 + (4 : ℝ) • q 3 + q 4),
    (1 / 32 : ℝ) • (q 0 + (5 : ℝ) • q 1 + (10 : ℝ) • q 2 + (10 : ℝ) • q 3 + (5 : ℝ) • q 4 + q 5)]

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.deCasteljauQuinticLeft`. -/
theorem deCasteljauQuinticLeft_def (q : Fin 6 → E) :
    deCasteljauQuinticLeft q =
      ![q 0,
        (1 / 2 : ℝ) • (q 0 + q 1),
        (1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2),
        (1 / 8 : ℝ) • (q 0 + (3 : ℝ) • q 1 + (3 : ℝ) • q 2 + q 3),
        (1 / 16 : ℝ) • (q 0 + (4 : ℝ) • q 1 + (6 : ℝ) • q 2 + (4 : ℝ) • q 3 + q 4),
        (1 / 32 : ℝ) •
          (q 0 + (5 : ℝ) • q 1 + (10 : ℝ) • q 2 + (10 : ℝ) • q 3 +
            (5 : ℝ) • q 4 + q 5)] := by rfl

@[simp, grind =] theorem deCasteljauQuinticLeft_zero (q : Fin 6 → E) :
    deCasteljauQuinticLeft q 0 = q 0 := by rfl

@[simp, grind =] theorem deCasteljauQuinticLeft_one (q : Fin 6 → E) :
    deCasteljauQuinticLeft q 1 = (1 / 2 : ℝ) • (q 0 + q 1) := by rfl

@[simp, grind =] theorem deCasteljauQuinticLeft_two (q : Fin 6 → E) :
    deCasteljauQuinticLeft q 2 = (1 / 4 : ℝ) • (q 0 + (2 : ℝ) • q 1 + q 2) := by rfl

@[simp, grind =] theorem deCasteljauQuinticLeft_three (q : Fin 6 → E) :
    deCasteljauQuinticLeft q 3 =
      (1 / 8 : ℝ) • (q 0 + (3 : ℝ) • q 1 + (3 : ℝ) • q 2 + q 3) := by rfl

@[simp, grind =] theorem deCasteljauQuinticLeft_four (q : Fin 6 → E) :
    deCasteljauQuinticLeft q 4 =
      (1 / 16 : ℝ) • (q 0 + (4 : ℝ) • q 1 + (6 : ℝ) • q 2 + (4 : ℝ) • q 3 + q 4) := by rfl

@[simp, grind =] theorem deCasteljauQuinticLeft_five (q : Fin 6 → E) :
    deCasteljauQuinticLeft q 5 =
      (1 / 32 : ℝ) •
        (q 0 + (5 : ℝ) • q 1 + (10 : ℝ) • q 2 + (10 : ℝ) • q 3 + (5 : ℝ) • q 4 + q 5) := by rfl

/-- Right half control points of a quintic Bézier curve under midpoint de Casteljau subdivision. -/
noncomputable def deCasteljauQuinticRight (q : Fin 6 → E) : Fin 6 → E :=
  ![(1 / 32 : ℝ) • (q 0 + (5 : ℝ) • q 1 + (10 : ℝ) • q 2 + (10 : ℝ) • q 3 + (5 : ℝ) • q 4 + q 5),
    (1 / 16 : ℝ) • (q 1 + (4 : ℝ) • q 2 + (6 : ℝ) • q 3 + (4 : ℝ) • q 4 + q 5),
    (1 / 8 : ℝ) • (q 2 + (3 : ℝ) • q 3 + (3 : ℝ) • q 4 + q 5),
    (1 / 4 : ℝ) • (q 3 + (2 : ℝ) • q 4 + q 5),
    (1 / 2 : ℝ) • (q 4 + q 5),
    q 5]

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.deCasteljauQuinticRight`. -/
theorem deCasteljauQuinticRight_def (q : Fin 6 → E) :
    deCasteljauQuinticRight q =
      ![(1 / 32 : ℝ) •
          (q 0 + (5 : ℝ) • q 1 + (10 : ℝ) • q 2 + (10 : ℝ) • q 3 + (5 : ℝ) • q 4 + q 5),
        (1 / 16 : ℝ) • (q 1 + (4 : ℝ) • q 2 + (6 : ℝ) • q 3 + (4 : ℝ) • q 4 + q 5),
        (1 / 8 : ℝ) • (q 2 + (3 : ℝ) • q 3 + (3 : ℝ) • q 4 + q 5),
        (1 / 4 : ℝ) • (q 3 + (2 : ℝ) • q 4 + q 5),
        (1 / 2 : ℝ) • (q 4 + q 5),
        q 5] := by rfl

@[simp, grind =] theorem deCasteljauQuinticRight_zero (q : Fin 6 → E) :
    deCasteljauQuinticRight q 0 =
      (1 / 32 : ℝ) •
        (q 0 + (5 : ℝ) • q 1 + (10 : ℝ) • q 2 + (10 : ℝ) • q 3 + (5 : ℝ) • q 4 + q 5) := by rfl

@[simp, grind =] theorem deCasteljauQuinticRight_one (q : Fin 6 → E) :
    deCasteljauQuinticRight q 1 =
      (1 / 16 : ℝ) • (q 1 + (4 : ℝ) • q 2 + (6 : ℝ) • q 3 + (4 : ℝ) • q 4 + q 5) := by rfl

@[simp, grind =] theorem deCasteljauQuinticRight_two (q : Fin 6 → E) :
    deCasteljauQuinticRight q 2 =
      (1 / 8 : ℝ) • (q 2 + (3 : ℝ) • q 3 + (3 : ℝ) • q 4 + q 5) := by rfl

@[simp, grind =] theorem deCasteljauQuinticRight_three (q : Fin 6 → E) :
    deCasteljauQuinticRight q 3 = (1 / 4 : ℝ) • (q 3 + (2 : ℝ) • q 4 + q 5) := by rfl

@[simp, grind =] theorem deCasteljauQuinticRight_four (q : Fin 6 → E) :
    deCasteljauQuinticRight q 4 = (1 / 2 : ℝ) • (q 4 + q 5) := by rfl

@[simp, grind =] theorem deCasteljauQuinticRight_five (q : Fin 6 → E) :
    deCasteljauQuinticRight q 5 = q 5 := by rfl

/-- Quintic midpoint de Casteljau left subdivision:
`bezierEval 5 (deCasteljauQuinticLeft q) τ = bezierEval 5 q (τ / 2)`. -/
theorem bezierEval_five_subdivide_left (q : Fin 6 → E) (τ : ℝ) :
    bezierEval 5 (deCasteljauQuinticLeft q) τ = bezierEval 5 q (τ / 2) := by
  have hq : deCasteljauQuinticLeft q = deCasteljauMidpointLeft 5 q := by
    ext i
    fin_cases i <;>
      simp [deCasteljauMidpointLeft_apply, Fin.sum_univ_six, Nat.choose_succ_succ]
    all_goals norm_num
  rw [hq, bezierEval_subdivide_left]

/-- Quintic midpoint de Casteljau right subdivision:
`bezierEval 5 (deCasteljauQuinticRight q) η = bezierEval 5 q ((1 + η) / 2)`. -/
theorem bezierEval_five_subdivide_right (q : Fin 6 → E) (η : ℝ) :
    bezierEval 5 (deCasteljauQuinticRight q) η = bezierEval 5 q ((1 + η) / 2) := by
  have hq : deCasteljauQuinticRight q = deCasteljauMidpointRight 5 q := by
    ext i
    fin_cases i <;>
      simp [deCasteljauMidpointRight_apply, deCasteljauMidpointLeft_apply,
        Fin.sum_univ_six, Nat.choose_succ_succ]
    all_goals norm_num
    all_goals module
  rw [hq, bezierEval_subdivide_right]

/-- Explicit control-point formula for degree elevation from cubic to quintic via
`NumericalAnalysis.degreeElevate 3 2`. -/
theorem degreeElevate_three_two_eq (q : Fin 4 → E) :
    degreeElevate 3 2 q =
      ![q 0,
        (2 / 5 : ℝ) • q 0 + (3 / 5 : ℝ) • q 1,
        (1 / 10 : ℝ) • q 0 + (3 / 5 : ℝ) • q 1 + (3 / 10 : ℝ) • q 2,
        (3 / 10 : ℝ) • q 1 + (3 / 5 : ℝ) • q 2 + (1 / 10 : ℝ) • q 3,
        (3 / 5 : ℝ) • q 2 + (2 / 5 : ℝ) • q 3,
        q 3] := by
  ext i
  rw [degreeElevate_def]
  fin_cases i <;> dsimp only
  · simp
  · rw [show Finset.Icc (1 - 2) (min 3 1) = ({0, 1} : Finset ℕ) by decide]
    simp [Nat.choose_succ_succ, smul_add, smul_smul]
    norm_num
  · rw [show Finset.Icc (2 - 2) (min 3 2) = ({0, 1, 2} : Finset ℕ) by decide]
    simp [Finset.sum_insert, Nat.choose_succ_succ, smul_add, smul_smul, add_assoc]
    norm_num
  · rw [show Finset.Icc (3 - 2) (min 3 3) = ({1, 2, 3} : Finset ℕ) by decide]
    simp [Finset.sum_insert, Nat.choose_succ_succ, smul_add, smul_smul, add_assoc]
    norm_num
  · rw [show Finset.Icc (4 - 2) (min 3 4) = ({2, 3} : Finset ℕ) by decide]
    simp [smul_add, smul_smul]
    norm_num
  · rw [show Finset.Icc (5 - 2) (min 3 5) = ({3} : Finset ℕ) by decide]
    simp

theorem degreeElevate_three_two_zero (q : Fin 4 → E) :
    degreeElevate 3 2 q 0 = q 0 :=
  congrFun (degreeElevate_three_two_eq q) 0

theorem degreeElevate_three_two_one (q : Fin 4 → E) :
    degreeElevate 3 2 q 1 = (2 / 5 : ℝ) • q 0 + (3 / 5 : ℝ) • q 1 :=
  congrFun (degreeElevate_three_two_eq q) 1

theorem degreeElevate_three_two_two (q : Fin 4 → E) :
    degreeElevate 3 2 q 2 =
      (1 / 10 : ℝ) • q 0 + (3 / 5 : ℝ) • q 1 + (3 / 10 : ℝ) • q 2 :=
  congrFun (degreeElevate_three_two_eq q) 2

theorem degreeElevate_three_two_three (q : Fin 4 → E) :
    degreeElevate 3 2 q 3 =
      (3 / 10 : ℝ) • q 1 + (3 / 5 : ℝ) • q 2 + (1 / 10 : ℝ) • q 3 :=
  congrFun (degreeElevate_three_two_eq q) 3

theorem degreeElevate_three_two_four (q : Fin 4 → E) :
    degreeElevate 3 2 q 4 = (3 / 5 : ℝ) • q 2 + (2 / 5 : ℝ) • q 3 :=
  congrFun (degreeElevate_three_two_eq q) 4

theorem degreeElevate_three_two_five (q : Fin 4 → E) :
    degreeElevate 3 2 q 5 = q 3 :=
  congrFun (degreeElevate_three_two_eq q) 5

end DeCasteljau

/-! ### 5. Piecewise $C^2$ Curve Gluing on Intervals and Finite Partitions -/

section PiecewiseHelpers

private lemma piecewise_shift_eq {E : Type*} {x₁ x₂ : ℝ → E} {m : ℝ} (h0 : x₁ m = x₂ m) :
    (fun u ↦ if u ≤ m then x₁ u else x₂ u) =
      (fun z ↦ if 0 ≤ z then x₂ (z + m) else x₁ (z + m)) ∘ (fun u ↦ u - m) := by
  ext u
  dsimp [Function.comp_def]
  rw [sub_add_cancel]
  rcases lt_trichotomy u m with hlt | heq | hgt
  · rw [ite_eq_left hlt.le, ite_eq_right (not_le.mpr (sub_neg.mpr hlt))]
  · subst heq; rw [ite_eq_left le_rfl, ite_eq_left (sub_self u).ge, h0]
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left (sub_nonneg.mpr hgt.le)]

private lemma piecewise_eqOn_left {E : Type*} {x₁ x₂ : ℝ → E} {a m : ℝ} :
    Set.EqOn (fun u ↦ if u ≤ m then x₁ u else x₂ u) x₁ (Set.Icc a m) := fun _ hu ↦
  ite_eq_left hu.2

private lemma piecewise_eqOn_right {E : Type*} {x₁ x₂ : ℝ → E} {m b : ℝ} (h0 : x₁ m = x₂ m) :
    Set.EqOn (fun u ↦ if u ≤ m then x₁ u else x₂ u) x₂ (Set.Icc m b) := fun u hu ↦ by
  rcases hu.1.eq_or_lt with rfl | hlt
  · simp [h0]
  · exact ite_eq_right (not_le.mpr hlt)

end PiecewiseHelpers

section PiecewiseC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global $C^2$ gluing across a breakpoint `m`: if `x₁` and `x₂` are `ContDiff ℝ 2` and agree on
value, `deriv`, and `deriv (deriv _)` at `m`, then `fun u ↦ if u ≤ m then x₁ u else x₂ u` is
`ContDiff ℝ 2` everywhere on `ℝ`. -/
theorem contDiff_piecewise_two_of_deriv_eq {x₁ x₂ : ℝ → E} {m : ℝ}
    (hx₁ : ContDiff ℝ 2 x₁) (hx₂ : ContDiff ℝ 2 x₂)
    (h0 : x₁ m = x₂ m) (h1 : deriv x₁ m = deriv x₂ m)
    (h2 : deriv (deriv x₁) m = deriv (deriv x₂) m) :
    ContDiff ℝ 2 (fun u ↦ if u ≤ m then x₁ u else x₂ u) := by
  let f₁ : ℝ → E := fun s ↦ x₁ (s + m)
  let f₂ : ℝ → E := fun s ↦ x₂ (s + m)
  have hf₁ : ContDiff ℝ 2 f₁ := hx₁.comp (contDiff_id.add contDiff_const)
  have hf₂ : ContDiff ℝ 2 f₂ := hx₂.comp (contDiff_id.add contDiff_const)
  have hjet : ∀ i ≤ 2, iteratedDeriv i f₂ 0 = iteratedDeriv i f₁ 0 := by
    intro i hi
    have hshift₁ := congrArg (fun g : ℝ → E ↦ g 0) (iteratedDeriv_comp_add_const (f := x₁) i m)
    have hshift₂ := congrArg (fun g : ℝ → E ↦ g 0) (iteratedDeriv_comp_add_const (f := x₂) i m)
    dsimp [f₁, f₂]
    rw [hshift₁, hshift₂, zero_add]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simpa only [iteratedDeriv_zero] using h0.symm
    · simpa only [iteratedDeriv_one] using h1.symm
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using h2.symm
  have hshift : ContDiff ℝ 2 (fun u : ℝ ↦ u - m) := contDiff_id.sub contDiff_const
  have hglue := (ContDiff.if_nonneg hf₂ hf₁ hjet).comp hshift
  simpa [piecewise_shift_eq h0] using hglue

/-- Closed-interval $C^2$ gluing across an interior or boundary point `m`: if `x₁` and `x₂` are
`ContDiff ℝ 2` and agree on value, `deriv`, and `deriv (deriv _)` at `m`, then
`fun u ↦ if u ≤ m then x₁ u else x₂ u` is `ContDiffOn ℝ 2` on `Set.Icc a b`. -/
theorem contDiffOn_piecewise_two_of_deriv_eq {x₁ x₂ : ℝ → E} {a b m : ℝ}
    (hx₁ : ContDiff ℝ 2 x₁) (hx₂ : ContDiff ℝ 2 x₂)
    (h0 : x₁ m = x₂ m) (h1 : deriv x₁ m = deriv x₂ m)
    (h2 : deriv (deriv x₁) m = deriv (deriv x₂) m) :
    ContDiffOn ℝ 2 (fun u ↦ if u ≤ m then x₁ u else x₂ u) (Set.Icc a b) :=
  (contDiff_piecewise_two_of_deriv_eq hx₁ hx₂ h0 h1 h2).contDiffOn

/-- First derivative (`HasDerivAt`) everywhere on `ℝ` for two glued differentiable curves with
matching value and first derivative at `m`. -/
theorem hasDerivAt_piecewise_two_of_deriv_eq {x₁ x₂ : ℝ → E} {m : ℝ}
    (hx₁ : Differentiable ℝ x₁) (hx₂ : Differentiable ℝ x₂)
    (h0 : x₁ m = x₂ m) (h1 : deriv x₁ m = deriv x₂ m) (t : ℝ) :
    HasDerivAt (fun u ↦ if u ≤ m then x₁ u else x₂ u)
      (if t ≤ m then deriv x₁ t else deriv x₂ t) t := by
  have hd₁ : ∀ s, HasDerivAt (fun z ↦ x₁ (z + m)) (deriv x₁ (s + m)) s := fun s ↦
    (hx₁ (s + m)).hasDerivAt.comp_add_const s m
  have hd₂ : ∀ s, HasDerivAt (fun z ↦ x₂ (z + m)) (deriv x₂ (s + m)) s := fun s ↦
    (hx₂ (s + m)).hasDerivAt.comp_add_const s m
  have hshift :=
    TauCeti.hasDerivAt_if_nonneg hd₂ hd₁ (by simpa using h0.symm) (by simpa using h1.symm) (t - m)
  have hcomp :
      HasDerivAt ((fun z ↦ if 0 ≤ z then x₂ (z + m) else x₁ (z + m)) ∘ (fun u ↦ u - m))
        (if 0 ≤ t - m then deriv x₂ (t - m + m) else deriv x₁ (t - m + m)) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ u - m) 1 t := (hasDerivAt_id t).sub_const m
    simpa [Function.comp_def] using hshift.scomp t hlin
  have hval :
      (if 0 ≤ t - m then deriv x₂ (t - m + m) else deriv x₁ (t - m + m)) =
        (if t ≤ m then deriv x₁ t else deriv x₂ t) := by
    rw [sub_add_cancel]
    rcases lt_trichotomy t m with hlt | heq | hgt
    · rw [ite_eq_right (not_le.mpr (sub_neg.mpr hlt)), ite_eq_left hlt.le]
    · subst heq; rw [ite_eq_left (sub_self t).ge, ite_eq_left le_rfl, h1]
    · rw [ite_eq_left (sub_nonneg.mpr hgt.le), ite_eq_right (not_le.mpr hgt)]
  rwa [← piecewise_shift_eq h0, hval] at hcomp

/-- `HasDerivWithinAt` on `Set.Icc a b` (including endpoints `a, b` and interior points) for two
glued differentiable curves with matching value and first derivative at `m`. -/
theorem hasDerivWithinAt_piecewise_two_of_deriv_eq {x₁ x₂ : ℝ → E} {a b m : ℝ}
    (hx₁ : Differentiable ℝ x₁) (hx₂ : Differentiable ℝ x₂)
    (h0 : x₁ m = x₂ m) (h1 : deriv x₁ m = deriv x₂ m) (t : ℝ) :
    HasDerivWithinAt (fun u ↦ if u ≤ m then x₁ u else x₂ u)
      (if t ≤ m then deriv x₁ t else deriv x₂ t) (Set.Icc a b) t :=
  (hasDerivAt_piecewise_two_of_deriv_eq hx₁ hx₂ h0 h1 t).hasDerivWithinAt

/-- Second derivative (`HasDerivAt`) everywhere on `ℝ` for two glued $C^2$ curves with matching
value, first derivative, and second derivative at `m`. -/
theorem hasDerivAt_deriv_piecewise_two_of_deriv_eq {x₁ x₂ : ℝ → E} {m : ℝ}
    (hx₁ : ContDiff ℝ 2 x₁) (hx₂ : ContDiff ℝ 2 x₂)
    (h0 : x₁ m = x₂ m) (h1 : deriv x₁ m = deriv x₂ m)
    (h2 : deriv (deriv x₁) m = deriv (deriv x₂) m) (t : ℝ) :
    HasDerivAt (deriv (fun u ↦ if u ≤ m then x₁ u else x₂ u))
      (if t ≤ m then deriv (deriv x₁) t else deriv (deriv x₂) t) t := by
  have hfun :
      deriv (fun u ↦ if u ≤ m then x₁ u else x₂ u) =
        fun u ↦ if u ≤ m then deriv x₁ u else deriv x₂ u :=
    funext fun u ↦
      (hasDerivAt_piecewise_two_of_deriv_eq (hx₁.differentiable (by simp))
        (hx₂.differentiable (by simp)) h0 h1 u).deriv
  rw [hfun]
  have hx₁' : Differentiable ℝ (deriv x₁) :=
    (ContDiff.deriv' (hx₁.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable
      (by simp)
  have hx₂' : Differentiable ℝ (deriv x₂) :=
    (ContDiff.deriv' (hx₂.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable
      (by simp)
  exact hasDerivAt_piecewise_two_of_deriv_eq hx₁' hx₂' h1 h2 t

private lemma hasDerivWithinAt_iteratedDerivWithin_Icc {x : ℝ → E} {c d : ℝ} (hcd : c < d)
    (hx : ContDiffOn ℝ 2 x (Set.Icc c d)) {j : ℕ} (hj : j < 2) {y : ℝ} (hy : y ∈ Set.Icc c d) :
    HasDerivWithinAt (iteratedDerivWithin j x (Set.Icc c d))
      (iteratedDerivWithin (j + 1) x (Set.Icc c d) y) (Set.Icc c d) y :=
  TauCeti.hasDerivWithinAt_Icc_of_continuousOn
    (hx.continuousOn_iteratedDerivWithin (by exact_mod_cast hj.le) (uniqueDiffOn_Icc hcd))
    (hx.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hcd))
    (fun _ hz ↦ hx.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hj) (Icc_mem_nhds hz.1 hz.2))
    hy

/-- Local-interval $C^2$ gluing on $[a, m] \cup [m, b]$ ($a < m < b$) using only `ContDiffOn ℝ 2`
on each closed subinterval and matching `iteratedDerivWithin` data at `m`. -/
theorem contDiffOn_piecewise_two_of_iteratedDerivWithin_eq {x₁ x₂ : ℝ → E} {a m b : ℝ}
    (ham : a < m) (hmb : m < b)
    (hx₁ : ContDiffOn ℝ 2 x₁ (Set.Icc a m)) (hx₂ : ContDiffOn ℝ 2 x₂ (Set.Icc m b))
    (h0 : x₁ m = x₂ m)
    (h1 : derivWithin x₁ (Set.Icc a m) m = derivWithin x₂ (Set.Icc m b) m)
    (h2 : iteratedDerivWithin 2 x₁ (Set.Icc a m) m = iteratedDerivWithin 2 x₂ (Set.Icc m b) m) :
    ContDiffOn ℝ 2 (fun u ↦ if u ≤ m then x₁ u else x₂ u) (Set.Icc a b) := by
  let J : ℕ → ℝ → E := fun j u ↦
    if u ≤ m then iteratedDerivWithin j x₁ (Set.Icc a m) u
    else iteratedDerivWithin j x₂ (Set.Icc m b) u
  have hmatch : ∀ j ≤ 2,
      iteratedDerivWithin j x₁ (Set.Icc a m) m = iteratedDerivWithin j x₂ (Set.Icc m b) m := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simpa only [iteratedDerivWithin_zero] using h0
    · simpa only [iteratedDerivWithin_one] using h1
    · exact h2
  have hJ0 : Set.EqOn (J 0) (fun u ↦ if u ≤ m then x₁ u else x₂ u) (Set.Icc a b) := fun u _ ↦ by
    simp only [J, iteratedDerivWithin_zero]
  have hcont : ∀ j ≤ 2, ContinuousOn (J j) (Set.Icc a b) := by
    intro j hj
    rw [← Set.Icc_union_Icc_eq_Icc ham.le hmb.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hx₁.continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
        (uniqueDiffOn_Icc ham)).congr
        (fun u hu ↦ by dsimp only [J]; exact ite_eq_left hu.2)
    · exact (hx₂.continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
        (uniqueDiffOn_Icc hmb)).congr
        (fun u hu ↦ by dsimp only [J]; exact piecewise_eqOn_right (hmatch j hj) hu)
  have hderiv : ∀ j < 2, ∀ u ∈ Set.Ioo a b, HasDerivAt (J j) (J (j + 1) u) u := by
    intro j hj u hu
    have hL : Set.EqOn (J j) (iteratedDerivWithin j x₁ (Set.Icc a m)) (Set.Icc a m) :=
      fun _ h ↦ ite_eq_left h.2
    have hR : Set.EqOn (J j) (iteratedDerivWithin j x₂ (Set.Icc m b)) (Set.Icc m b) :=
      fun _ h ↦ piecewise_eqOn_right (hmatch j (by omega)) h
    have hdL : ∀ y ∈ Set.Icc a m,
        HasDerivWithinAt (J j) (iteratedDerivWithin (j + 1) x₁ (Set.Icc a m) y)
          (Set.Icc a m) y := fun y hy ↦
      (hasDerivWithinAt_iteratedDerivWithin_Icc ham hx₁ hj hy).congr hL (hL hy)
    have hdR : ∀ y ∈ Set.Icc m b,
        HasDerivWithinAt (J j) (iteratedDerivWithin (j + 1) x₂ (Set.Icc m b) y)
          (Set.Icc m b) y := fun y hy ↦
      (hasDerivWithinAt_iteratedDerivWithin_Icc hmb hx₂ hj hy).congr hR (hR hy)
    rcases lt_trichotomy u m with hlt | heq | hgt
    · rw [show J (j + 1) u = iteratedDerivWithin (j + 1) x₁ (Set.Icc a m) u from
        ite_eq_left hlt.le]
      exact (hdL u ⟨hu.1.le, hlt.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hlt)
    · have hleft := hdL u ⟨(ham.trans_eq heq.symm).le, heq.le⟩
      have hright := hdR u ⟨heq.ge, (heq.trans_lt hmb).le⟩
      have hmeq :
          iteratedDerivWithin (j + 1) x₂ (Set.Icc m b) u =
            iteratedDerivWithin (j + 1) x₁ (Set.Icc a m) u := by
        rw [heq, hmatch (j + 1) (by omega)]
      rw [hmeq] at hright
      rw [show J (j + 1) u = iteratedDerivWithin (j + 1) x₁ (Set.Icc a m) u from
        ite_eq_left heq.le]
      exact (hleft.union hright).hasDerivAt
        (by rw [Set.Icc_union_Icc_eq_Icc ham.le hmb.le]; exact Icc_mem_nhds hu.1 hu.2)
    · rw [show J (j + 1) u = iteratedDerivWithin (j + 1) x₂ (Set.Icc m b) u from
        ite_eq_right (not_le.mpr hgt)]
      exact (hdR u ⟨hgt.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hgt hu.2)
  exact TauCeti.contDiffOn_Icc_of_continuous_jet hJ0 hcont hderiv

/-- `HasDerivWithinAt` on `[a, b]` (at endpoints `a, b` and all intermediate points) for the
`ContDiffOn` local-interval $C^2$ gluing. -/
theorem hasDerivWithinAt_piecewise_two_of_iteratedDerivWithin_eq {x₁ x₂ : ℝ → E} {a m b t : ℝ}
    (ham : a < m) (hmb : m < b)
    (hx₁ : ContDiffOn ℝ 2 x₁ (Set.Icc a m)) (hx₂ : ContDiffOn ℝ 2 x₂ (Set.Icc m b))
    (h0 : x₁ m = x₂ m)
    (h1 : derivWithin x₁ (Set.Icc a m) m = derivWithin x₂ (Set.Icc m b) m)
    (h2 : iteratedDerivWithin 2 x₁ (Set.Icc a m) m = iteratedDerivWithin 2 x₂ (Set.Icc m b) m)
    (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun u ↦ if u ≤ m then x₁ u else x₂ u)
      (if t ≤ m then derivWithin x₁ (Set.Icc a m) t else derivWithin x₂ (Set.Icc m b) t)
      (Set.Icc a b) t := by
  have hC2 := contDiffOn_piecewise_two_of_iteratedDerivWithin_eq ham hmb hx₁ hx₂ h0 h1 h2
  have hdw := ((hC2.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hder :
      derivWithin (fun u ↦ if u ≤ m then x₁ u else x₂ u) (Set.Icc a b) t =
        (if t ≤ m then derivWithin x₁ (Set.Icc a m) t else derivWithin x₂ (Set.Icc m b) t) := by
    rcases lt_trichotomy t m with hlt | heq | hgt
    · have hsub : Set.Icc a m ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hmb.le
      rw [ite_eq_left hlt.le]
      have hdwm :
          derivWithin (fun u ↦ if u ≤ m then x₁ u else x₂ u) (Set.Icc a m) t =
            derivWithin x₁ (Set.Icc a m) t :=
        derivWithin_congr piecewise_eqOn_left (piecewise_eqOn_left ⟨ht.1, hlt.le⟩)
      rw [← hdwm]
      exact ((hdw.mono hsub).derivWithin (uniqueDiffOn_Icc ham t ⟨ht.1, hlt.le⟩)).symm
    · have hsubL : Set.Icc a m ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hmb.le
      rw [ite_eq_left heq.le]
      have hdwm :
          derivWithin (fun u ↦ if u ≤ m then x₁ u else x₂ u) (Set.Icc a m) t =
            derivWithin x₁ (Set.Icc a m) t :=
        derivWithin_congr piecewise_eqOn_left (piecewise_eqOn_left ⟨ht.1, heq.le⟩)
      rw [← hdwm]
      exact ((hdw.mono hsubL).derivWithin (uniqueDiffOn_Icc ham t ⟨ht.1, heq.le⟩)).symm
    · have hsubR : Set.Icc m b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left ham.le
      rw [ite_eq_right (not_le.mpr hgt)]
      have hdwm :
          derivWithin (fun u ↦ if u ≤ m then x₁ u else x₂ u) (Set.Icc m b) t =
            derivWithin x₂ (Set.Icc m b) t :=
        derivWithin_congr (piecewise_eqOn_right h0) (piecewise_eqOn_right h0 ⟨hgt.le, ht.2⟩)
      rw [← hdwm]
      exact ((hdw.mono hsubR).derivWithin (uniqueDiffOn_Icc hmb t ⟨hgt.le, ht.2⟩)).symm
  rwa [← hder]

/-- Interior `HasDerivAt` on `(a, b)` for the `ContDiffOn` local-interval $C^2$ gluing. -/
theorem hasDerivAt_piecewise_two_of_iteratedDerivWithin_eq {x₁ x₂ : ℝ → E} {a m b t : ℝ}
    (ham : a < m) (hmb : m < b)
    (hx₁ : ContDiffOn ℝ 2 x₁ (Set.Icc a m)) (hx₂ : ContDiffOn ℝ 2 x₂ (Set.Icc m b))
    (h0 : x₁ m = x₂ m)
    (h1 : derivWithin x₁ (Set.Icc a m) m = derivWithin x₂ (Set.Icc m b) m)
    (h2 : iteratedDerivWithin 2 x₁ (Set.Icc a m) m = iteratedDerivWithin 2 x₂ (Set.Icc m b) m)
    (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun u ↦ if u ≤ m then x₁ u else x₂ u)
      (if t ≤ m then derivWithin x₁ (Set.Icc a m) t else derivWithin x₂ (Set.Icc m b) t) t :=
  (hasDerivWithinAt_piecewise_two_of_iteratedDerivWithin_eq ham hmb hx₁ hx₂ h0 h1 h2
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end PiecewiseC2

/-! #### Multi-Segment $C^2$ Spline Gluing on Strictly Monotone Knot Partitions -/

section PiecewiseSplineDef

variable {E : Type*} [Zero E]

/-- Recursive piecewise spline assembling `N` segment curves `seg : Fin N → ℝ → E` over knot
points `u : Fin (N + 1) → ℝ`. -/
noncomputable def piecewiseSpline : ∀ {N : ℕ}, (Fin (N + 1) → ℝ) → (Fin N → ℝ → E) → ℝ → E
  | 0, _, _, _ => 0
  | 1, _, seg, t => seg 0 t
  | _ + 2, u, seg, t =>
      if t ≤ u 1 then seg 0 t
      else piecewiseSpline (fun j ↦ u j.succ) (fun j ↦ seg j.succ) t

@[simp, grind =] theorem piecewiseSpline_zero (u : Fin 1 → ℝ) (seg : Fin 0 → ℝ → E) (t : ℝ) :
    piecewiseSpline u seg t = 0 := by rfl

@[simp, grind =] theorem piecewiseSpline_one (u : Fin 2 → ℝ) (seg : Fin 1 → ℝ → E) (t : ℝ) :
    piecewiseSpline u seg t = seg 0 t := by rfl

@[simp, grind =] theorem piecewiseSpline_succ_succ (m : ℕ) (u : Fin (m + 3) → ℝ)
    (seg : Fin (m + 2) → ℝ → E) (t : ℝ) :
    piecewiseSpline u seg t =
      if t ≤ u 1 then seg 0 t
      else piecewiseSpline (fun j ↦ u j.succ) (fun j ↦ seg j.succ) t := by rfl

/-- On each knot interval `[u i.castSucc, u i.succ]`, a continuous multi-segment spline equals
`seg i`. -/
theorem piecewiseSpline_eq_seg :
    ∀ {N : ℕ} {u : Fin (N + 1) → ℝ} (_hu : StrictMono u) {seg : Fin N → ℝ → E}
      (_h0 : ∀ j : Fin N, (hj : j.val + 1 < N) →
        seg j (u j.succ) = seg ⟨j.val + 1, hj⟩ (u j.succ))
      (i : Fin N) {t : ℝ}, t ∈ Set.Icc (u i.castSucc) (u i.succ) →
      piecewiseSpline u seg t = seg i t
  | 0, _, _, _, _, i, _, _ => i.elim0
  | 1, _, _, _, _, _, _, _ => by simp [Fin.eq_zero]
  | m + 2, u, hu, seg, h0, i, t, ht => by
      rw [piecewiseSpline_succ_succ]
      refine Fin.cases (fun ht0 ↦ ?_) (fun k htk ↦ ?_) i ht
      · exact ite_eq_left ht0.2
      · have hle : (1 : Fin (m + 3)) ≤ k.succ.castSucc := by simp [Fin.le_def]
        have hu1 : u 1 ≤ t := (hu.monotone hle).trans htk.1
        rcases hu1.eq_or_lt with heq | hlt
        · have hk0 : k = 0 := by
            have hk_eq : k.succ.castSucc = 1 :=
              hu.injective (le_antisymm (heq ▸ htk.1) (hu.monotone hle))
            ext
            simpa using congrArg Fin.val hk_eq
          subst hk0
          rw [ite_eq_left heq.ge, ← heq]
          simpa using h0 0 (by simp)
        · rw [ite_eq_right (not_le.mpr hlt)]
          refine piecewiseSpline_eq_seg (hu.comp Fin.strictMono_succ)
            (fun j hj ↦ h0 j.succ (by simpa using hj)) k ?_
          exact ⟨by dsimp; rw [Fin.succ_castSucc]; exact htk.1, htk.2⟩

/-- Initial-endpoint evaluation of a multi-segment spline (`0 < N`) at `u 0`. -/
theorem piecewiseSpline_at_start {N : ℕ} (hN : 0 < N) {u : Fin (N + 1) → ℝ} (hu : StrictMono u)
    {seg : Fin N → ℝ → E}
    (h0 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      seg j (u j.succ) = seg ⟨j.val + 1, hj⟩ (u j.succ)) :
    piecewiseSpline u seg (u 0) = seg ⟨0, hN⟩ (u 0) :=
  piecewiseSpline_eq_seg hu h0 ⟨0, hN⟩ ⟨le_rfl, (hu (by simp [Fin.lt_def])).le⟩

/-- Final-endpoint evaluation of a multi-segment spline (`0 < N`) at `u (Fin.last N)`. -/
theorem piecewiseSpline_at_end {N : ℕ} (hN : 0 < N) {u : Fin (N + 1) → ℝ} (hu : StrictMono u)
    {seg : Fin N → ℝ → E}
    (h0 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      seg j (u j.succ) = seg ⟨j.val + 1, hj⟩ (u j.succ)) :
    piecewiseSpline u seg (u (Fin.last N)) =
      seg ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (u (Fin.last N)) := by
  let idx : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hlast : idx.succ = Fin.last N := by
    ext
    dsimp [idx]
    omega
  have hmem : u (Fin.last N) ∈ Set.Icc (u idx.castSucc) (u idx.succ) := by
    rw [hlast]
    exact ⟨hu.monotone (Fin.le_last _), le_rfl⟩
  exact piecewiseSpline_eq_seg hu h0 idx hmem

private lemma piecewiseSpline_eventuallyEq_zero :
    ∀ {m : ℕ} {u : Fin (m + 2) → ℝ} (_hu : StrictMono u) (seg : Fin (m + 1) → ℝ → E) {t : ℝ},
      t < u 1 → piecewiseSpline u seg =ᶠ[𝓝 t] seg 0
  | 0, _, _, _, _, _ => Filter.EventuallyEq.rfl
  | _ + 1, u, _, seg, _, ht => by
      filter_upwards [eventually_lt_nhds ht] with s hs
      rw [piecewiseSpline_succ_succ, ite_eq_left hs.le]

end PiecewiseSplineDef

section PiecewiseSplineC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global $C^2$ gluing of `N` segment curves `seg : Fin N → ℝ → E` over strictly monotone knots
`u : Fin (N + 1) → ℝ` with matching `(val, deriv, deriv (deriv _))` at interior knots. -/
theorem contDiff_piecewiseSpline :
    ∀ {N : ℕ} {u : Fin (N + 1) → ℝ} (_hu : StrictMono u) {seg : Fin N → ℝ → E}
      (_hseg : ∀ i, ContDiff ℝ 2 (seg i))
      (_h0 : ∀ j : Fin N, (hj : j.val + 1 < N) →
        seg j (u j.succ) = seg ⟨j.val + 1, hj⟩ (u j.succ))
      (_h1 : ∀ j : Fin N, (hj : j.val + 1 < N) →
        deriv (seg j) (u j.succ) = deriv (seg ⟨j.val + 1, hj⟩) (u j.succ))
      (_h2 : ∀ j : Fin N, (hj : j.val + 1 < N) →
        deriv (deriv (seg j)) (u j.succ) = deriv (deriv (seg ⟨j.val + 1, hj⟩)) (u j.succ)),
      ContDiff ℝ 2 (piecewiseSpline u seg)
  | 0, _, _, _, _, _, _, _ => contDiff_const
  | 1, _, _, _, hseg, _, _, _ => hseg 0
  | m + 2, u, hu, seg, hseg, h0, h1, h2 => by
      let tail :=
        piecewiseSpline (fun j : Fin (m + 2) ↦ u j.succ) (fun j : Fin (m + 1) ↦ seg j.succ)
      have htailC2 : ContDiff ℝ 2 tail :=
        contDiff_piecewiseSpline (hu.comp Fin.strictMono_succ) (fun j ↦ hseg j.succ)
          (fun j hj ↦ h0 j.succ (by simpa using hj))
          (fun j hj ↦ h1 j.succ (by simpa using hj))
          (fun j hj ↦ h2 j.succ (by simpa using hj))
      have hult : u 1 < u 2 := hu (Fin.lt_def.mpr (by
        simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3), Nat.mod_eq_of_lt (by omega : 2 < m + 3)]))
      have hev : tail =ᶠ[𝓝 (u 1)] seg 1 :=
        piecewiseSpline_eventuallyEq_zero (hu.comp Fin.strictMono_succ) (fun j ↦ seg j.succ) hult
      have hev_deriv : deriv tail =ᶠ[𝓝 (u 1)] deriv (seg 1) := by
        filter_upwards [hev.eventuallyEq_nhds] with s hs
        exact hs.deriv_eq
      have ht0 : seg 0 (u 1) = tail (u 1) := by rw [hev.eq_of_nhds]; simpa using h0 0 (by simp)
      have ht1 : deriv (seg 0) (u 1) = deriv tail (u 1) := by
        rw [hev.deriv_eq]; simpa using h1 0 (by simp)
      have ht2 : deriv (deriv (seg 0)) (u 1) = deriv (deriv tail) (u 1) := by
        rw [hev_deriv.deriv_eq]; simpa using h2 0 (by simp)
      have hfun :
          piecewiseSpline u seg = fun t ↦ if t ≤ u 1 then seg 0 t else tail t := by
        ext t; rw [piecewiseSpline_succ_succ]
      rw [hfun]
      exact contDiff_piecewise_two_of_deriv_eq (hseg 0) htailC2 ht0 ht1 ht2

/-- Closed-interval $C^2$ regularity of a multi-segment spline on `[u 0, u (Fin.last N)]`. -/
theorem contDiffOn_piecewiseSpline {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : StrictMono u)
    {seg : Fin N → ℝ → E} (hseg : ∀ i, ContDiff ℝ 2 (seg i))
    (h0 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      seg j (u j.succ) = seg ⟨j.val + 1, hj⟩ (u j.succ))
    (h1 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      deriv (seg j) (u j.succ) = deriv (seg ⟨j.val + 1, hj⟩) (u j.succ))
    (h2 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      deriv (deriv (seg j)) (u j.succ) = deriv (deriv (seg ⟨j.val + 1, hj⟩)) (u j.succ)) :
    ContDiffOn ℝ 2 (piecewiseSpline u seg) (Set.Icc (u 0) (u (Fin.last N))) :=
  (contDiff_piecewiseSpline hu hseg h0 h1 h2).contDiffOn

/-- Multi-segment $C^2$ gluing on `N + 1` segments over strictly monotone knots
`u : Fin (N + 2) → ℝ` with interior knot matching at `u j.succ.castSucc` (`j : Fin N`). -/
theorem contDiffOn_piecewiseSpline_succ {N : ℕ} {u : Fin (N + 2) → ℝ} (hu : StrictMono u)
    {seg : Fin (N + 1) → ℝ → E} (hseg : ∀ i, ContDiff ℝ 2 (seg i))
    (h0 : ∀ j : Fin N, seg j.castSucc (u j.succ.castSucc) = seg j.succ (u j.succ.castSucc))
    (h1 : ∀ j : Fin N,
      deriv (seg j.castSucc) (u j.succ.castSucc) = deriv (seg j.succ) (u j.succ.castSucc))
    (h2 : ∀ j : Fin N,
      deriv (deriv (seg j.castSucc)) (u j.succ.castSucc) =
        deriv (deriv (seg j.succ)) (u j.succ.castSucc)) :
    ContDiffOn ℝ 2 (piecewiseSpline u seg) (Set.Icc (u 0) (u (Fin.last (N + 1)))) := by
  refine contDiffOn_piecewiseSpline hu hseg ?_ ?_ ?_ <;> intro j hj
  · convert h0 ⟨j.val, by omega⟩ <;> simp [Fin.ext_iff]
  · convert h1 ⟨j.val, by omega⟩ <;> simp [Fin.ext_iff]
  · convert h2 ⟨j.val, by omega⟩ <;> simp [Fin.ext_iff]

/-- First derivative equality `deriv (piecewiseSpline u seg) t = deriv (seg i) t` on every closed
knot subinterval `[u i.castSucc, u i.succ]`. -/
theorem deriv_piecewiseSpline_eq {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : StrictMono u)
    {seg : Fin N → ℝ → E} (hseg : ∀ i, ContDiff ℝ 2 (seg i))
    (h0 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      seg j (u j.succ) = seg ⟨j.val + 1, hj⟩ (u j.succ))
    (h1 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      deriv (seg j) (u j.succ) = deriv (seg ⟨j.val + 1, hj⟩) (u j.succ))
    (h2 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      deriv (deriv (seg j)) (u j.succ) = deriv (deriv (seg ⟨j.val + 1, hj⟩)) (u j.succ))
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (u i.castSucc) (u i.succ)) :
    deriv (piecewiseSpline u seg) t = deriv (seg i) t := by
  have hC2 := contDiff_piecewiseSpline hu hseg h0 h1 h2
  have hcontL : Continuous (deriv (piecewiseSpline u seg)) := hC2.continuous_deriv (by simp)
  have hcontR : Continuous (deriv (seg i)) := (hseg i).continuous_deriv (by simp)
  have heq_open :
      Set.EqOn (deriv (piecewiseSpline u seg)) (deriv (seg i))
        (Set.Ioo (u i.castSucc) (u i.succ)) := fun s hs ↦ by
    have hev : piecewiseSpline u seg =ᶠ[𝓝 s] seg i := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
      exact piecewiseSpline_eq_seg hu h0 i (Set.Ioo_subset_Icc_self hy)
    exact hev.deriv_eq
  have hcl : t ∈ closure (Set.Ioo (u i.castSucc) (u i.succ)) := by
    rwa [closure_Ioo (hu i.castSucc_lt_succ).ne]
  exact Set.EqOn.closure heq_open hcontL hcontR hcl

/-- Second derivative equality `deriv (deriv (piecewiseSpline u seg)) t = deriv (deriv (seg i)) t`
on every closed knot subinterval `[u i.castSucc, u i.succ]`. -/
theorem deriv_deriv_piecewiseSpline_eq {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : StrictMono u)
    {seg : Fin N → ℝ → E} (hseg : ∀ i, ContDiff ℝ 2 (seg i))
    (h0 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      seg j (u j.succ) = seg ⟨j.val + 1, hj⟩ (u j.succ))
    (h1 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      deriv (seg j) (u j.succ) = deriv (seg ⟨j.val + 1, hj⟩) (u j.succ))
    (h2 : ∀ j : Fin N, (hj : j.val + 1 < N) →
      deriv (deriv (seg j)) (u j.succ) = deriv (deriv (seg ⟨j.val + 1, hj⟩)) (u j.succ))
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (u i.castSucc) (u i.succ)) :
    deriv (deriv (piecewiseSpline u seg)) t = deriv (deriv (seg i)) t := by
  have hC2 := contDiff_piecewiseSpline hu hseg h0 h1 h2
  have hcontL : Continuous (deriv (deriv (piecewiseSpline u seg))) :=
    (ContDiff.deriv' (hC2.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).continuous_deriv le_rfl
  have hcontR : Continuous (deriv (deriv (seg i))) :=
    (ContDiff.deriv' ((hseg i).of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).continuous_deriv
      le_rfl
  have heq_open :
      Set.EqOn (deriv (deriv (piecewiseSpline u seg))) (deriv (deriv (seg i)))
        (Set.Ioo (u i.castSucc) (u i.succ)) := fun s hs ↦ by
    have hev : deriv (piecewiseSpline u seg) =ᶠ[𝓝 s] deriv (seg i) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
      exact deriv_piecewiseSpline_eq hu hseg h0 h1 h2 i (Set.Ioo_subset_Icc_self hy)
    exact hev.deriv_eq
  have hcl : t ∈ closure (Set.Ioo (u i.castSucc) (u i.succ)) := by
    rwa [closure_Ioo (hu i.castSucc_lt_succ).ne]
  exact Set.EqOn.closure heq_open hcontL hcontR hcl

end PiecewiseSplineC2

/-! ### 6. Concrete Non-Flat Spatial Cubic Bézier Witness -/

section Witness

/-- Control polygon of a non-flat spatial twisted cubic Bézier curve in
`EuclideanSpace ℝ (Fin 3)`, with exact integer control-point norms `0, 1, 3, 7`. -/
noncomputable def twistedCubicControlPoints : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0],
    WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![1, 2, 2],
    WithLp.toLp 2 ![2, 3, 6]]

@[simp, grind =] theorem twistedCubicControlPoints_zero :
    twistedCubicControlPoints 0 = WithLp.toLp 2 ![0, 0, 0] := by rfl

@[simp, grind =] theorem twistedCubicControlPoints_one :
    twistedCubicControlPoints 1 = WithLp.toLp 2 ![1, 0, 0] := by rfl

@[simp, grind =] theorem twistedCubicControlPoints_two :
    twistedCubicControlPoints 2 = WithLp.toLp 2 ![1, 2, 2] := by rfl

@[simp, grind =] theorem twistedCubicControlPoints_three :
    twistedCubicControlPoints 3 = WithLp.toLp 2 ![2, 3, 6] := by rfl

private lemma norm_toLp3_eq (a b c : ℝ) :
    ‖WithLp.toLp 2 ![a, b, c]‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Concrete non-flat spatial cubic Bézier witness in `EuclideanSpace ℝ (Fin 3)`:
verifies endpoint derivatives, nonvanishing initial second derivative, midpoint evaluation
`‖bezierEval 3 twistedCubicControlPoints (1 / 2)‖ = 17 / 8`, and the convex-hull bound `≤ 7`
across `[0, 1]`. -/
private theorem twistedCubic_bezier_witness :
    deriv (bezierEval 3 twistedCubicControlPoints) 0 = WithLp.toLp 2 ![3, 0, 0] ∧
      deriv (bezierEval 3 twistedCubicControlPoints) 1 = WithLp.toLp 2 ![3, 3, 12] ∧
      deriv (deriv (bezierEval 3 twistedCubicControlPoints)) 0 ≠ 0 ∧
      ‖bezierEval 3 twistedCubicControlPoints (1 / 2)‖ = 17 / 8 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖bezierEval 3 twistedCubicControlPoints t‖ ≤ 7 := by
  have hd0 : deriv (bezierEval 3 twistedCubicControlPoints) 0 = WithLp.toLp 2 ![3, 0, 0] := by
    rw [deriv_bezierEval_zero]
    ext i
    fin_cases i <;> simp
  have hd1 : deriv (bezierEval 3 twistedCubicControlPoints) 1 = WithLp.toLp 2 ![3, 3, 12] := by
    rw [deriv_bezierEval_one]
    ext i
    fin_cases i <;> simp <;> norm_num
  have hdd0 : deriv (deriv (bezierEval 3 twistedCubicControlPoints)) 0 ≠ 0 := by
    rw [deriv_deriv_bezierEval_zero]
    intro h
    have hy := congrFun (congrArg WithLp.ofLp h) 1
    simp at hy
    norm_num at hy
  have hmid :
      bezierEval 3 twistedCubicControlPoints (1 / 2) = WithLp.toLp 2 ![1, 9 / 8, 3 / 2] := by
    ext i
    fin_cases i <;>
      · simp [bezierEval_apply, Fin.sum_univ_four, Nat.choose_succ_succ]
        norm_num
  have hmid_norm : ‖bezierEval 3 twistedCubicControlPoints (1 / 2)‖ = 17 / 8 := by
    rw [hmid, norm_toLp3_eq,
      show (1 : ℝ) ^ 2 + (9 / 8) ^ 2 + (3 / 2) ^ 2 = (17 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsup :
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ ‖twistedCubicControlPoints j‖) = 7 := by
    have hn0 : ‖twistedCubicControlPoints 0‖ = 0 := by simp [norm_toLp3_eq]
    have hn1 : ‖twistedCubicControlPoints 1‖ = 1 := by simp [norm_toLp3_eq]
    have hn2 : ‖twistedCubicControlPoints 2‖ = 3 := by
      rw [twistedCubicControlPoints_two, norm_toLp3_eq,
        show (1 : ℝ) ^ 2 + 2 ^ 2 + 2 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hn3 : ‖twistedCubicControlPoints 3‖ = 7 := by
      rw [twistedCubicControlPoints_three, norm_toLp3_eq,
        show (2 : ℝ) ^ 2 + 3 ^ 2 + 6 ^ 2 = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine le_antisymm ?_ (hn3 ▸ Finset.le_sup' (fun j ↦ ‖twistedCubicControlPoints j‖)
      (Finset.mem_univ 3))
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [hn0]; norm_num
    · rw [hn1]; norm_num
    · rw [hn2]; norm_num
    · rw [hn3]
  refine ⟨hd0, hd1, hdd0, hmid_norm, fun t ht ↦ ?_⟩
  exact (norm_bezierEval_le 3 twistedCubicControlPoints ht.1 ht.2).trans_eq hsup

end Witness

end PaperLib.NumericalAnalysis
