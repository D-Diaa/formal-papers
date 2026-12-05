/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.CoonsPatch

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Univariate Cubic Hermite Interpolation and Transfinite Bicubic Hermite Coons Patches

This module develops two-point univariate cubic Hermite interpolation on `[0, 1]` and transfinite
bicubic Hermite Coons surface patches on `[0, 1]²`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Univariate cubic Hermite basis & interpolation**: `hermiteH0`..`hermiteG1`, `hermiteInterp`,
   cardinal endpoint values and derivatives, `ContDiff ℝ k` regularity, linearity, linear Lagrange
   reproduction (`linearInterp_polynomial_eq`, `polynomial_eq_zero_of_natDegree_le_one`), and cubic
   Hermite reproduction and unisolvence (`hermiteInterp_polynomial_eq`,
   `hermiteInterp_polynomial_deriv_eq`, `polynomial_eq_zero_of_natDegree_le_three`).
2. **Bicubic Hermite corner interpolant**: `hermiteBasis`, `hermiteBasisDeriv`, `bicubic`,
   explicit expansions, `ContDiff ℝ k` regularity, partial and mixed derivatives, edge value and
   normal-derivative formulas, all 16 corner-jet interpolation identities, and `bicubic_vecMulVec`.
3. **Transfinite bicubic Hermite Coons patch**: `loftX`, `loftY`, `t1Tilde`..`h4Tilde`,
   `blendingResidual`, `patch`, unconditional Boolean-sum identity `patch_eq_booleanSum`, exact
   8-condition clamped boundary interpolation under `CornerCompatible`, tensor-sum reproduction
   (`patch_eq_tensor_cubic_left`, `patch_eq_tensor_cubic_left_hasDerivAt`,
   `patch_eq_tensor_cubic_sum`, `bilinearPatch_eq_tensor_linear_sum`), `ContDiff ℝ k`
   inheritance, and sharpness counterexamples.

## Main definitions

* `PaperLib.HermiteCoonsPatch.hermiteH0`, `PaperLib.HermiteCoonsPatch.hermiteH1`,
  `PaperLib.HermiteCoonsPatch.hermiteG0`, `PaperLib.HermiteCoonsPatch.hermiteG1`,
  `PaperLib.HermiteCoonsPatch.hermiteInterp`
* `PaperLib.HermiteCoonsPatch.hermiteBasis`, `PaperLib.HermiteCoonsPatch.hermiteBasisDeriv`,
  `PaperLib.HermiteCoonsPatch.bicubic`
* `PaperLib.HermiteCoonsPatch.loftX`, `PaperLib.HermiteCoonsPatch.loftY`,
  `PaperLib.HermiteCoonsPatch.t1Tilde`..`PaperLib.HermiteCoonsPatch.h4Tilde`,
  `PaperLib.HermiteCoonsPatch.blendingResidual`, `PaperLib.HermiteCoonsPatch.patch`
* `PaperLib.HermiteCoonsPatch.CornerCompatible`, `PaperLib.HermiteCoonsPatch.cornerMatrixOf`,
  `PaperLib.HermiteCoonsPatch.patchOf`

## Main results

* `PaperLib.HermiteCoonsPatch.polynomial_eq_zero_of_natDegree_le_one`,
  `PaperLib.HermiteCoonsPatch.linearInterp_polynomial_eq`,
  `PaperLib.HermiteCoonsPatch.polynomial_eq_zero_of_natDegree_le_three`,
  `PaperLib.HermiteCoonsPatch.hermiteInterp_polynomial_eq`,
  `PaperLib.HermiteCoonsPatch.hermiteInterp_polynomial_deriv_eq`
* `PaperLib.HermiteCoonsPatch.bicubic_vecMulVec`, `PaperLib.HermiteCoonsPatch.contDiff_bicubic`
* `PaperLib.HermiteCoonsPatch.patch_eq_booleanSum`,
  `PaperLib.HermiteCoonsPatch.patch_zero_left`..`PaperLib.HermiteCoonsPatch.patch_one_right`,
  `PaperLib.HermiteCoonsPatch.hasDerivAt_patch_zero_left`..
  `PaperLib.HermiteCoonsPatch.hasDerivAt_patch_one_right`
* `PaperLib.HermiteCoonsPatch.patch_eq_tensor_cubic_left`,
  `PaperLib.HermiteCoonsPatch.patch_eq_tensor_cubic_left_hasDerivAt`,
  `PaperLib.HermiteCoonsPatch.patch_eq_tensor_cubic_sum`,
  `PaperLib.HermiteCoonsPatch.bilinearPatch_eq_tensor_linear_sum`
* `PaperLib.HermiteCoonsPatch.contDiff_loftX`, `PaperLib.HermiteCoonsPatch.contDiff_loftY`,
  `PaperLib.HermiteCoonsPatch.contDiff_blendingResidual`,
  `PaperLib.HermiteCoonsPatch.contDiff_patch`
* `PaperLib.HermiteCoonsPatch.patch_pow_four_mul_pow_four_ne`,
  `PaperLib.HermiteCoonsPatch.exists_incompatible_corner_not_hasDerivAt`

## References

* W. J. Gordon and C. A. Hall, *Transfinite element methods: Blending-function interpolation over
  arbitrary curved element domains*, Numer. Math. **21** (1973), 109–129,
  `doi:10.1007/bf01436298`.
* G. Birkhoff, M. H. Schultz, and R. S. Varga, *Piecewise Hermite interpolation in one and two
  variables with applications to partial differential equations*, Numer. Math. **11** (1968),
  232–256, `doi:10.1007/bf02161845`.
* L. L. Schumaker, *Spline Functions: Basic Theory*, Cambridge University Press, 2007,
  `doi:10.1017/cbo9780511618994`.
* C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  1978, `doi:10.1007/978-1-4612-6333-3`.

## Tags

cubic Hermite interpolation, bicubic Hermite patch, Coons patch, Boolean sum, transfinite
interpolation, tensor-sum reproduction
-/

public section

namespace PaperLib.HermiteCoonsPatch

open scoped Matrix

/-! ### 1. Univariate Two-Point Cubic Hermite Basis and Interpolation -/

/-- First cubic Hermite cardinal value basis function $H_0(x) = (1 - x)^2 (1 + 2x)$ on $[0, 1]$. -/
@[expose] def hermiteH0 (x : ℝ) : ℝ := (1 - x) ^ 2 * (1 + 2 * x)

/-- Second cubic Hermite cardinal value basis function $H_1(x) = x^2 (3 - 2x)$ on $[0, 1]$. -/
@[expose] def hermiteH1 (x : ℝ) : ℝ := x ^ 2 * (3 - 2 * x)

/-- First cubic Hermite cardinal slope basis function $G_0(x) = (1 - x)^2 x$ on $[0, 1]$. -/
@[expose] def hermiteG0 (x : ℝ) : ℝ := (1 - x) ^ 2 * x

/-- Second cubic Hermite cardinal slope basis function $G_1(x) = x^2 (x - 1)$ on $[0, 1]$. -/
@[expose] def hermiteG1 (x : ℝ) : ℝ := x ^ 2 * (x - 1)

/-- Definitional expansion of `hermiteH0`. -/
theorem hermiteH0_def (x : ℝ) : hermiteH0 x = (1 - x) ^ 2 * (1 + 2 * x) := rfl

/-- Definitional expansion of `hermiteH1`. -/
theorem hermiteH1_def (x : ℝ) : hermiteH1 x = x ^ 2 * (3 - 2 * x) := rfl

/-- Definitional expansion of `hermiteG0`. -/
theorem hermiteG0_def (x : ℝ) : hermiteG0 x = (1 - x) ^ 2 * x := rfl

/-- Definitional expansion of `hermiteG1`. -/
theorem hermiteG1_def (x : ℝ) : hermiteG1 x = x ^ 2 * (x - 1) := rfl

/-- Cardinal value `hermiteH0 0 = 1`. -/
@[simp, grind =] theorem hermiteH0_zero : hermiteH0 0 = 1 := by norm_num [hermiteH0]

/-- Cardinal value `hermiteH0 1 = 0`. -/
@[simp, grind =] theorem hermiteH0_one : hermiteH0 1 = 0 := by norm_num [hermiteH0]

/-- Cardinal value `hermiteH1 0 = 0`. -/
@[simp, grind =] theorem hermiteH1_zero : hermiteH1 0 = 0 := by norm_num [hermiteH1]

/-- Cardinal value `hermiteH1 1 = 1`. -/
@[simp, grind =] theorem hermiteH1_one : hermiteH1 1 = 1 := by norm_num [hermiteH1]

/-- Cardinal value `hermiteG0 0 = 0`. -/
@[simp, grind =] theorem hermiteG0_zero : hermiteG0 0 = 0 := by norm_num [hermiteG0]

/-- Cardinal value `hermiteG0 1 = 0`. -/
@[simp, grind =] theorem hermiteG0_one : hermiteG0 1 = 0 := by norm_num [hermiteG0]

/-- Cardinal value `hermiteG1 0 = 0`. -/
@[simp, grind =] theorem hermiteG1_zero : hermiteG1 0 = 0 := by norm_num [hermiteG1]

/-- Cardinal value `hermiteG1 1 = 0`. -/
@[simp, grind =] theorem hermiteG1_one : hermiteG1 1 = 0 := by norm_num [hermiteG1]

/-- Partition of unity $H_0(x) + H_1(x) = 1$ for all $x \in \mathbb{R}$. -/
theorem hermiteH0_add_hermiteH1 (x : ℝ) : hermiteH0 x + hermiteH1 x = 1 := by
  simp only [hermiteH0, hermiteH1]; ring

/-- Affine coordinate identity $H_1(x) + G_0(x) + G_1(x) = x$ for all $x \in \mathbb{R}$. -/
theorem hermiteH1_add_hermiteG0_add_hermiteG1 (x : ℝ) :
    hermiteH1 x + hermiteG0 x + hermiteG1 x = x := by
  simp only [hermiteH1, hermiteG0, hermiteG1]; ring

private lemma hasDerivAt_cubic_aux {f : ℝ → ℝ} (c0 c1 c2 c3 x d : ℝ)
    (hf : ∀ t, f t = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)
    (hd : d = c1 + 2 * c2 * x + 3 * c3 * x ^ 2) : HasDerivAt f d x := by
  subst hd
  convert ((((hasDerivAt_id x).const_mul c1).const_add c0).add
    ((hasDerivAt_pow 2 x).const_mul c2)).add ((hasDerivAt_pow 3 x).const_mul c3) using 1
  · funext t; exact hf t
  · ring

/-- Exact derivative `HasDerivAt hermiteH0 (-6 * x * (1 - x)) x`. -/
theorem hasDerivAt_hermiteH0 (x : ℝ) : HasDerivAt hermiteH0 (-6 * x * (1 - x)) x :=
  hasDerivAt_cubic_aux 1 0 (-3) 2 x _ (fun t ↦ by simp only [hermiteH0]; ring) (by ring)

/-- Exact derivative `HasDerivAt hermiteH1 (6 * x * (1 - x)) x`. -/
theorem hasDerivAt_hermiteH1 (x : ℝ) : HasDerivAt hermiteH1 (6 * x * (1 - x)) x :=
  hasDerivAt_cubic_aux 0 0 3 (-2) x _ (fun t ↦ by simp only [hermiteH1]; ring) (by ring)

/-- Exact derivative `HasDerivAt hermiteG0 ((1 - x) * (1 - 3 * x)) x`. -/
theorem hasDerivAt_hermiteG0 (x : ℝ) : HasDerivAt hermiteG0 ((1 - x) * (1 - 3 * x)) x :=
  hasDerivAt_cubic_aux 0 1 (-2) 1 x _ (fun t ↦ by simp only [hermiteG0]; ring) (by ring)

/-- Exact derivative `HasDerivAt hermiteG1 (x * (3 * x - 2)) x`. -/
theorem hasDerivAt_hermiteG1 (x : ℝ) : HasDerivAt hermiteG1 (x * (3 * x - 2)) x :=
  hasDerivAt_cubic_aux 0 0 (-1) 1 x _ (fun t ↦ by simp only [hermiteG1]; ring) (by ring)

/-- Explicit `deriv` formula for `hermiteH0`. -/
theorem deriv_hermiteH0 (x : ℝ) : deriv hermiteH0 x = -6 * x * (1 - x) :=
  (hasDerivAt_hermiteH0 x).deriv

/-- Explicit `deriv` formula for `hermiteH1`. -/
theorem deriv_hermiteH1 (x : ℝ) : deriv hermiteH1 x = 6 * x * (1 - x) :=
  (hasDerivAt_hermiteH1 x).deriv

/-- Explicit `deriv` formula for `hermiteG0`. -/
theorem deriv_hermiteG0 (x : ℝ) : deriv hermiteG0 x = (1 - x) * (1 - 3 * x) :=
  (hasDerivAt_hermiteG0 x).deriv

/-- Explicit `deriv` formula for `hermiteG1`. -/
theorem deriv_hermiteG1 (x : ℝ) : deriv hermiteG1 x = x * (3 * x - 2) :=
  (hasDerivAt_hermiteG1 x).deriv

/-- Cardinal endpoint derivative `deriv hermiteH0 0 = 0`. -/
@[simp, grind =] theorem deriv_hermiteH0_zero : deriv hermiteH0 0 = 0 := by
  rw [deriv_hermiteH0]; norm_num

/-- Cardinal endpoint derivative `deriv hermiteH0 1 = 0`. -/
@[simp, grind =] theorem deriv_hermiteH0_one : deriv hermiteH0 1 = 0 := by
  rw [deriv_hermiteH0]; norm_num

/-- Cardinal endpoint derivative `deriv hermiteH1 0 = 0`. -/
@[simp, grind =] theorem deriv_hermiteH1_zero : deriv hermiteH1 0 = 0 := by
  rw [deriv_hermiteH1]; norm_num

/-- Cardinal endpoint derivative `deriv hermiteH1 1 = 0`. -/
@[simp, grind =] theorem deriv_hermiteH1_one : deriv hermiteH1 1 = 0 := by
  rw [deriv_hermiteH1]; norm_num

/-- Cardinal endpoint derivative `deriv hermiteG0 0 = 1`. -/
@[simp, grind =] theorem deriv_hermiteG0_zero : deriv hermiteG0 0 = 1 := by
  rw [deriv_hermiteG0]; norm_num

/-- Cardinal endpoint derivative `deriv hermiteG0 1 = 0`. -/
@[simp, grind =] theorem deriv_hermiteG0_one : deriv hermiteG0 1 = 0 := by
  rw [deriv_hermiteG0]; norm_num

/-- Cardinal endpoint derivative `deriv hermiteG1 0 = 0`. -/
@[simp, grind =] theorem deriv_hermiteG1_zero : deriv hermiteG1 0 = 0 := by
  rw [deriv_hermiteG1]; norm_num

/-- Cardinal endpoint derivative `deriv hermiteG1 1 = 1`. -/
@[simp, grind =] theorem deriv_hermiteG1_one : deriv hermiteG1 1 = 1 := by
  rw [deriv_hermiteG1]; norm_num

/-- `C^k` smoothness of `hermiteH0` for all `k : WithTop ℕ∞`. -/
theorem contDiff_hermiteH0 (k : WithTop ℕ∞) : ContDiff ℝ k hermiteH0 := by
  unfold hermiteH0; fun_prop

/-- `C^k` smoothness of `hermiteH1` for all `k : WithTop ℕ∞`. -/
theorem contDiff_hermiteH1 (k : WithTop ℕ∞) : ContDiff ℝ k hermiteH1 := by
  unfold hermiteH1; fun_prop

/-- `C^k` smoothness of `hermiteG0` for all `k : WithTop ℕ∞`. -/
theorem contDiff_hermiteG0 (k : WithTop ℕ∞) : ContDiff ℝ k hermiteG0 := by
  unfold hermiteG0; fun_prop

/-- `C^k` smoothness of `hermiteG1` for all `k : WithTop ℕ∞`. -/
theorem contDiff_hermiteG1 (k : WithTop ℕ∞) : ContDiff ℝ k hermiteG1 := by
  unfold hermiteG1; fun_prop

/-- Two-point univariate cubic Hermite interpolant on `[0, 1]` with endpoint values `v0, v1` and
endpoint first derivatives `d0, d1`. -/
@[expose] def hermiteInterp (v0 v1 d0 d1 : ℝ) (x : ℝ) : ℝ :=
  hermiteH0 x * v0 + hermiteH1 x * v1 + hermiteG0 x * d0 + hermiteG1 x * d1

/-- Definitional expansion of `hermiteInterp`. -/
theorem hermiteInterp_def (v0 v1 d0 d1 : ℝ) (x : ℝ) :
    hermiteInterp v0 v1 d0 d1 x =
      hermiteH0 x * v0 + hermiteH1 x * v1 + hermiteG0 x * d0 + hermiteG1 x * d1 := rfl

/-- Left endpoint value interpolation `hermiteInterp v0 v1 d0 d1 0 = v0`. -/
@[simp, grind =] theorem hermiteInterp_zero (v0 v1 d0 d1 : ℝ) :
    hermiteInterp v0 v1 d0 d1 0 = v0 := by simp [hermiteInterp]

/-- Right endpoint value interpolation `hermiteInterp v0 v1 d0 d1 1 = v1`. -/
@[simp, grind =] theorem hermiteInterp_one (v0 v1 d0 d1 : ℝ) :
    hermiteInterp v0 v1 d0 d1 1 = v1 := by simp [hermiteInterp]

private lemma hasDerivAt_four_lin {f0 f1 f2 f3 : ℝ → ℝ} {d0 d1 d2 d3 x : ℝ} (c0 c1 c2 c3 : ℝ)
    (h0 : HasDerivAt f0 d0 x) (h1 : HasDerivAt f1 d1 x)
    (h2 : HasDerivAt f2 d2 x) (h3 : HasDerivAt f3 d3 x) :
    HasDerivAt (fun t ↦ f0 t * c0 + f1 t * c1 + f2 t * c2 + f3 t * c3)
      (d0 * c0 + d1 * c1 + d2 * c2 + d3 * c3) x := by
  convert (((h0.mul_const c0).add (h1.mul_const c1)).add
    (h2.mul_const c2)).add (h3.mul_const c3) using 1

/-- Exact derivative of `hermiteInterp` at any `x : ℝ`. -/
theorem hasDerivAt_hermiteInterp (v0 v1 d0 d1 x : ℝ) :
    HasDerivAt (hermiteInterp v0 v1 d0 d1)
      (deriv hermiteH0 x * v0 + deriv hermiteH1 x * v1 +
        deriv hermiteG0 x * d0 + deriv hermiteG1 x * d1) x := by
  rw [deriv_hermiteH0, deriv_hermiteH1, deriv_hermiteG0, deriv_hermiteG1]
  exact hasDerivAt_four_lin v0 v1 d0 d1 (hasDerivAt_hermiteH0 x) (hasDerivAt_hermiteH1 x)
    (hasDerivAt_hermiteG0 x) (hasDerivAt_hermiteG1 x)

/-- Explicit `deriv` formula for `hermiteInterp`. -/
theorem deriv_hermiteInterp (v0 v1 d0 d1 x : ℝ) :
    deriv (hermiteInterp v0 v1 d0 d1) x =
      deriv hermiteH0 x * v0 + deriv hermiteH1 x * v1 +
        deriv hermiteG0 x * d0 + deriv hermiteG1 x * d1 :=
  (hasDerivAt_hermiteInterp v0 v1 d0 d1 x).deriv

/-- Endpoint derivative `HasDerivAt (hermiteInterp v0 v1 d0 d1) d0 0` at `x = 0`. -/
theorem hasDerivAt_hermiteInterp_zero (v0 v1 d0 d1 : ℝ) :
    HasDerivAt (hermiteInterp v0 v1 d0 d1) d0 0 := by
  simpa using hasDerivAt_hermiteInterp v0 v1 d0 d1 0

/-- Endpoint derivative `HasDerivAt (hermiteInterp v0 v1 d0 d1) d1 1` at `x = 1`. -/
theorem hasDerivAt_hermiteInterp_one (v0 v1 d0 d1 : ℝ) :
    HasDerivAt (hermiteInterp v0 v1 d0 d1) d1 1 := by
  simpa using hasDerivAt_hermiteInterp v0 v1 d0 d1 1

/-- Left endpoint derivative interpolation `deriv (hermiteInterp v0 v1 d0 d1) 0 = d0`. -/
@[simp, grind =] theorem deriv_hermiteInterp_zero (v0 v1 d0 d1 : ℝ) :
    deriv (hermiteInterp v0 v1 d0 d1) 0 = d0 := (hasDerivAt_hermiteInterp_zero v0 v1 d0 d1).deriv

/-- Right endpoint derivative interpolation `deriv (hermiteInterp v0 v1 d0 d1) 1 = d1`. -/
@[simp, grind =] theorem deriv_hermiteInterp_one (v0 v1 d0 d1 : ℝ) :
    deriv (hermiteInterp v0 v1 d0 d1) 1 = d1 := (hasDerivAt_hermiteInterp_one v0 v1 d0 d1).deriv

/-- `C^k` smoothness of `hermiteInterp` for all `k : WithTop ℕ∞`. -/
theorem contDiff_hermiteInterp (k : WithTop ℕ∞) (v0 v1 d0 d1 : ℝ) :
    ContDiff ℝ k (hermiteInterp v0 v1 d0 d1) :=
  ((((contDiff_hermiteH0 k).mul contDiff_const).add
    ((contDiff_hermiteH1 k).mul contDiff_const)).add
    ((contDiff_hermiteG0 k).mul contDiff_const)).add
    ((contDiff_hermiteG1 k).mul contDiff_const)

/-- Zero boundary data produces the identically zero cubic Hermite interpolant. -/
@[simp] theorem hermiteInterp_zero_data (x : ℝ) : hermiteInterp 0 0 0 0 x = 0 := by
  simp [hermiteInterp]

/-- Additivity of `hermiteInterp` in `(v0, v1, d0, d1)`. -/
theorem hermiteInterp_add (v0 v1 d0 d1 v0' v1' d0' d1' x : ℝ) :
    hermiteInterp (v0 + v0') (v1 + v1') (d0 + d0') (d1 + d1') x =
      hermiteInterp v0 v1 d0 d1 x + hermiteInterp v0' v1' d0' d1' x := by
  simp only [hermiteInterp]; ring

/-- Subtraction linearity of `hermiteInterp` in `(v0, v1, d0, d1)`. -/
theorem hermiteInterp_sub (v0 v1 d0 d1 v0' v1' d0' d1' x : ℝ) :
    hermiteInterp (v0 - v0') (v1 - v1') (d0 - d0') (d1 - d1') x =
      hermiteInterp v0 v1 d0 d1 x - hermiteInterp v0' v1' d0' d1' x := by
  simp only [hermiteInterp]; ring

/-- Scalar homogeneity of `hermiteInterp` in `(v0, v1, d0, d1)`. -/
theorem hermiteInterp_smul (c v0 v1 d0 d1 x : ℝ) :
    hermiteInterp (c * v0) (c * v1) (c * d0) (c * d1) x =
      c * hermiteInterp v0 v1 d0 d1 x := by
  simp only [hermiteInterp]; ring

/-! #### Exact Univariate Polynomial Reproduction and Unisolvence -/

private lemma polynomial_eq_of_natDegree_le_one {p : Polynomial ℝ} (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
  ext n; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_ite,
    mul_one, mul_zero]
  rcases n with _ | _ | n <;> [simp; simp;
    (rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp)]

private lemma polynomial_eq_of_natDegree_le_three {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (p.coeff 3) * Polynomial.X ^ 3 := by
  ext n; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, mul_ite, mul_one, mul_zero]
  rcases n with _ | _ | _ | _ | n <;> [simp; simp; simp; simp;
    (rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp)]

/-- **Linear unisolvence on `{0, 1}`**: a real polynomial of degree at most `1` vanishing at `0`
and `1` is identically zero. -/
theorem polynomial_eq_zero_of_natDegree_le_one {p : Polynomial ℝ} (hp : p.natDegree ≤ 1)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) : p = 0 := by
  rw [polynomial_eq_of_natDegree_le_one hp] at h0 h1 ⊢
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, add_zero, mul_one] at h0 h1
  have hc1 : p.coeff 1 = 0 := by linarith
  simp [h0, hc1]

/-- **Exact linear Lagrange reproduction**: for any real polynomial `p` with `p.natDegree ≤ 1`,
`(1 - x) * p.eval 0 + x * p.eval 1 = p.eval x` for all `x : ℝ`. -/
theorem linearInterp_polynomial_eq {p : Polynomial ℝ} (hp : p.natDegree ≤ 1) (x : ℝ) :
    (1 - x) * p.eval 0 + x * p.eval 1 = p.eval x := by
  have hpeq := polynomial_eq_of_natDegree_le_one hp
  have h0 : p.eval 0 = p.coeff 0 := by rw [hpeq]; simp
  have h1 : p.eval 1 = p.coeff 0 + p.coeff 1 := by rw [hpeq]; simp
  rw [h0, h1]; conv_rhs => rw [hpeq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring

/-- **Cubic Hermite unisolvence on `{0, 1}`**: a real polynomial of degree at most `3` whose values
and formal derivatives vanish at `0` and `1` is identically zero. -/
theorem polynomial_eq_zero_of_natDegree_le_three {p : Polynomial ℝ} (hp : p.natDegree ≤ 3)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0)
    (hd0 : p.derivative.eval 0 = 0) (hd1 : p.derivative.eval 1 = 0) : p = 0 := by
  have hpeq := polynomial_eq_of_natDegree_le_three hp
  have hv0 : p.eval 0 = p.coeff 0 := by rw [hpeq]; simp
  have hv1 : p.eval 1 = p.coeff 0 + p.coeff 1 + p.coeff 2 + p.coeff 3 := by rw [hpeq]; simp
  have hdv0 : p.derivative.eval 0 = p.coeff 1 := by rw [hpeq]; simp
  have hdv1 : p.derivative.eval 1 = p.coeff 1 + 2 * p.coeff 2 + 3 * p.coeff 3 := by
    rw [hpeq]; simp; ring
  rw [hv0] at h0; rw [hv1] at h1; rw [hdv0] at hd0; rw [hdv1] at hd1
  have hc2 : p.coeff 2 = 0 := by linarith
  have hc3 : p.coeff 3 = 0 := by linarith
  rw [hpeq, h0, hd0, hc2, hc3]; simp

/-- **Exact cubic Hermite polynomial reproduction**: for any real polynomial `p` with
`p.natDegree ≤ 3`, `hermiteInterp` applied to its endpoint values and formal derivatives at `0`
and `1` reproduces `p.eval x` for all `x : ℝ`. -/
theorem hermiteInterp_polynomial_eq {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) (x : ℝ) :
    hermiteInterp (p.eval 0) (p.eval 1) (p.derivative.eval 0) (p.derivative.eval 1) x =
      p.eval x := by
  have hpeq := polynomial_eq_of_natDegree_le_three hp
  have hv0 : p.eval 0 = p.coeff 0 := by rw [hpeq]; simp
  have hv1 : p.eval 1 = p.coeff 0 + p.coeff 1 + p.coeff 2 + p.coeff 3 := by rw [hpeq]; simp
  have hdv0 : p.derivative.eval 0 = p.coeff 1 := by rw [hpeq]; simp
  have hdv1 : p.derivative.eval 1 = p.coeff 1 + 2 * p.coeff 2 + 3 * p.coeff 3 := by
    rw [hpeq]; simp; ring
  rw [hv0, hv1, hdv0, hdv1]; conv_rhs => rw [hpeq]
  simp only [hermiteInterp, hermiteH0, hermiteH1, hermiteG0, hermiteG1, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Analytic-derivative variant of `hermiteInterp_polynomial_eq` using `deriv` at `0` and `1`. -/
theorem hermiteInterp_polynomial_deriv_eq {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) (x : ℝ) :
    hermiteInterp (p.eval 0) (p.eval 1)
      (deriv (fun t ↦ p.eval t) 0) (deriv (fun t ↦ p.eval t) 1) x = p.eval x := by
  rw [Polynomial.deriv, Polynomial.deriv]; exact hermiteInterp_polynomial_eq hp x

/-! ### 2. Bivariate Bicubic Hermite Corner Interpolant -/

/-- Column vector `![H₀(x), H₁(x), G₀(x), G₁(x)]` of cubic Hermite basis functions at `x`. -/
@[expose] def hermiteBasis (x : ℝ) : Fin 4 → ℝ :=
  ![hermiteH0 x, hermiteH1 x, hermiteG0 x, hermiteG1 x]

/-- Definitional expansion of `hermiteBasis`. -/
theorem hermiteBasis_def (x : ℝ) :
    hermiteBasis x = ![hermiteH0 x, hermiteH1 x, hermiteG0 x, hermiteG1 x] := rfl

/-- Entry `0` of `hermiteBasis x` is `hermiteH0 x`. -/
@[simp, grind =] theorem hermiteBasis_apply_zero (x : ℝ) : hermiteBasis x 0 = hermiteH0 x := rfl

/-- Entry `1` of `hermiteBasis x` is `hermiteH1 x`. -/
@[simp, grind =] theorem hermiteBasis_apply_one (x : ℝ) : hermiteBasis x 1 = hermiteH1 x := rfl

/-- Entry `2` of `hermiteBasis x` is `hermiteG0 x`. -/
@[simp, grind =] theorem hermiteBasis_apply_two (x : ℝ) : hermiteBasis x 2 = hermiteG0 x := rfl

/-- Entry `3` of `hermiteBasis x` is `hermiteG1 x`. -/
@[simp, grind =] theorem hermiteBasis_apply_three (x : ℝ) : hermiteBasis x 3 = hermiteG1 x := rfl

/-- Column vector `![H₀'(x), H₁'(x), G₀'(x), G₁'(x)]` of cubic Hermite basis derivatives at `x`. -/
@[expose] noncomputable def hermiteBasisDeriv (x : ℝ) : Fin 4 → ℝ :=
  ![deriv hermiteH0 x, deriv hermiteH1 x, deriv hermiteG0 x, deriv hermiteG1 x]

/-- Definitional expansion of `hermiteBasisDeriv`. -/
theorem hermiteBasisDeriv_def (x : ℝ) :
    hermiteBasisDeriv x =
      ![deriv hermiteH0 x, deriv hermiteH1 x, deriv hermiteG0 x, deriv hermiteG1 x] := rfl

/-- Entry `0` of `hermiteBasisDeriv x` is `deriv hermiteH0 x`. -/
@[simp, grind =] theorem hermiteBasisDeriv_apply_zero (x : ℝ) :
    hermiteBasisDeriv x 0 = deriv hermiteH0 x := rfl

/-- Entry `1` of `hermiteBasisDeriv x` is `deriv hermiteH1 x`. -/
@[simp, grind =] theorem hermiteBasisDeriv_apply_one (x : ℝ) :
    hermiteBasisDeriv x 1 = deriv hermiteH1 x := rfl

/-- Entry `2` of `hermiteBasisDeriv x` is `deriv hermiteG0 x`. -/
@[simp, grind =] theorem hermiteBasisDeriv_apply_two (x : ℝ) :
    hermiteBasisDeriv x 2 = deriv hermiteG0 x := rfl

/-- Entry `3` of `hermiteBasisDeriv x` is `deriv hermiteG1 x`. -/
@[simp, grind =] theorem hermiteBasisDeriv_apply_three (x : ℝ) :
    hermiteBasisDeriv x 3 = deriv hermiteG1 x := rfl

private lemma hasDerivAt_hermiteBasis (i : Fin 4) (x : ℝ) :
    HasDerivAt (fun t ↦ hermiteBasis t i) (hermiteBasisDeriv x i) x := by
  fin_cases i
  · simpa [hermiteBasis, hermiteBasisDeriv, deriv_hermiteH0] using hasDerivAt_hermiteH0 x
  · simpa [hermiteBasis, hermiteBasisDeriv, deriv_hermiteH1] using hasDerivAt_hermiteH1 x
  · simpa [hermiteBasis, hermiteBasisDeriv, deriv_hermiteG0] using hasDerivAt_hermiteG0 x
  · simpa [hermiteBasis, hermiteBasisDeriv, deriv_hermiteG1] using hasDerivAt_hermiteG1 x

private lemma contDiff_hermiteBasis (k : WithTop ℕ∞) (i : Fin 4) :
    ContDiff ℝ k (fun x ↦ hermiteBasis x i) := by
  fin_cases i <;> [exact contDiff_hermiteH0 k; exact contDiff_hermiteH1 k;
    exact contDiff_hermiteG0 k; exact contDiff_hermiteG1 k]

/-- Dot-product representation of `hermiteInterp`. -/
theorem dotProduct_hermiteBasis (v : Fin 4 → ℝ) (x : ℝ) :
    dotProduct (hermiteBasis x) v = hermiteInterp (v 0) (v 1) (v 2) (v 3) x := by
  simp [dotProduct, Fin.sum_univ_four, hermiteBasis, hermiteInterp]

private lemma hasDerivAt_dotProduct_hermiteBasis (v : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ dotProduct (hermiteBasis t) v) (dotProduct (hermiteBasisDeriv x) v) x := by
  convert hasDerivAt_four_lin (v 0) (v 1) (v 2) (v 3)
    (hasDerivAt_hermiteBasis 0 x) (hasDerivAt_hermiteBasis 1 x)
    (hasDerivAt_hermiteBasis 2 x) (hasDerivAt_hermiteBasis 3 x) using 1
  · ext t; simp [dotProduct, Fin.sum_univ_four]
  · simp [dotProduct, Fin.sum_univ_four]

/-- Bivariate bicubic Hermite corner interpolant `b(x)ᵀ M b(y)` on `[0, 1]²` parameterized by a
`4 × 4` corner-jet matrix `M`. -/
@[expose] def bicubic (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) : ℝ :=
  dotProduct (hermiteBasis x) (M.mulVec (hermiteBasis y))

/-- Definitional expansion of `bicubic`. -/
theorem bicubic_def (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    bicubic M x y = dotProduct (hermiteBasis x) (M.mulVec (hermiteBasis y)) := rfl

/-- Explicit double-sum expansion of `bicubic`. -/
theorem bicubic_eq_sum (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    bicubic M x y = ∑ i : Fin 4, ∑ j : Fin 4, hermiteBasis x i * M i j * hermiteBasis y j := by
  simp only [bicubic, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit nested `hermiteInterp` expansion of `bicubic`. -/
theorem bicubic_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    bicubic M x y =
      hermiteInterp
        (hermiteInterp (M 0 0) (M 0 1) (M 0 2) (M 0 3) y)
        (hermiteInterp (M 1 0) (M 1 1) (M 1 2) (M 1 3) y)
        (hermiteInterp (M 2 0) (M 2 1) (M 2 2) (M 2 3) y)
        (hermiteInterp (M 3 0) (M 3 1) (M 3 2) (M 3 3) y) x := by
  rw [bicubic_def, dotProduct_hermiteBasis]
  congr 1 <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hermiteInterp, mul_comm]

/-- Symmetry of `bicubic` under matrix transposition and `(x, y)` swap. -/
theorem bicubic_transpose (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    bicubic Mᵀ y x = bicubic M x y := by
  rw [bicubic_eq_sum, bicubic_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply]; ring

/-- Additivity of `bicubic` in the corner-jet matrix `M`. -/
theorem bicubic_add (M N : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    bicubic (M + N) x y = bicubic M x y + bicubic N x y := by
  simp only [bicubic_eq_sum, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vanishing of `bicubic` for the zero corner-jet matrix. -/
@[simp] theorem bicubic_zero (x y : ℝ) : bicubic 0 x y = 0 := by simp [bicubic]

/-- Joint `ContDiff ℝ k` smoothness of `Function.uncurry (bicubic M)` for all `k : WithTop ℕ∞`. -/
theorem contDiff_bicubic (k : WithTop ℕ∞) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ContDiff ℝ k (Function.uncurry (bicubic M)) := by
  have hEq : Function.uncurry (bicubic M) = fun p : ℝ × ℝ ↦
      ∑ i : Fin 4, ∑ j : Fin 4, hermiteBasis p.1 i * M i j * hermiteBasis p.2 j := by
    ext ⟨x, y⟩; exact bicubic_eq_sum M x y
  rw [hEq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (((contDiff_hermiteBasis k i).comp contDiff_fst).mul contDiff_const).mul
      ((contDiff_hermiteBasis k j).comp contDiff_snd)

/-- Partial derivative `HasDerivAt` of `bicubic M` with respect to `x`. -/
theorem hasDerivAt_bicubic_left (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    HasDerivAt (fun t ↦ bicubic M t y)
      (dotProduct (hermiteBasisDeriv x) (M.mulVec (hermiteBasis y))) x :=
  hasDerivAt_dotProduct_hermiteBasis (M.mulVec (hermiteBasis y)) x

/-- Partial `deriv` of `bicubic M` with respect to `x`. -/
theorem deriv_bicubic_left (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    deriv (fun t ↦ bicubic M t y) x =
      dotProduct (hermiteBasisDeriv x) (M.mulVec (hermiteBasis y)) :=
  (hasDerivAt_bicubic_left M x y).deriv

private lemma dotProduct_transpose_mulVec (u v : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    dotProduct u (Mᵀ.mulVec v) = dotProduct v (M.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Partial derivative `HasDerivAt` of `bicubic M` with respect to `y`. -/
theorem hasDerivAt_bicubic_right (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    HasDerivAt (fun t ↦ bicubic M x t)
      (dotProduct (hermiteBasis x) (M.mulVec (hermiteBasisDeriv y))) y := by
  have h := hasDerivAt_bicubic_left Mᵀ y x
  simpa only [bicubic_transpose, dotProduct_transpose_mulVec] using h

/-- Partial `deriv` of `bicubic M` with respect to `y`. -/
theorem deriv_bicubic_right (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    deriv (fun t ↦ bicubic M x t) y =
      dotProduct (hermiteBasis x) (M.mulVec (hermiteBasisDeriv y)) :=
  (hasDerivAt_bicubic_right M x y).deriv

/-- Mixed partial derivative `∂_x ∂_y` of `bicubic M`. -/
theorem deriv_deriv_bicubic_left_right (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ bicubic M s t) y) x =
      dotProduct (hermiteBasisDeriv x) (M.mulVec (hermiteBasisDeriv y)) := by
  simp only [deriv_bicubic_right]
  exact (hasDerivAt_dotProduct_hermiteBasis (M.mulVec (hermiteBasisDeriv y)) x).deriv

/-- Mixed partial derivative `∂_y ∂_x` of `bicubic M`. -/
theorem deriv_deriv_bicubic_right_left (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ bicubic M s t) x) y =
      dotProduct (hermiteBasisDeriv x) (M.mulVec (hermiteBasisDeriv y)) := by
  have h := deriv_deriv_bicubic_left_right Mᵀ y x
  simpa only [bicubic_transpose, dotProduct_transpose_mulVec] using h

/-! #### Edge Value, Edge Normal-Derivative, and 16 Corner-Jet Identities -/

/-- Trace of `bicubic M` along the left edge `x = 0`. -/
@[simp, grind =] theorem bicubic_zero_left (M : Matrix (Fin 4) (Fin 4) ℝ) (y : ℝ) :
    bicubic M 0 y = hermiteInterp (M 0 0) (M 0 1) (M 0 2) (M 0 3) y := by
  rw [bicubic_eq, hermiteInterp_zero]

/-- Trace of `bicubic M` along the right edge `x = 1`. -/
@[simp, grind =] theorem bicubic_one_left (M : Matrix (Fin 4) (Fin 4) ℝ) (y : ℝ) :
    bicubic M 1 y = hermiteInterp (M 1 0) (M 1 1) (M 1 2) (M 1 3) y := by
  rw [bicubic_eq, hermiteInterp_one]

/-- Trace of `bicubic M` along the bottom edge `y = 0`. -/
@[simp, grind =] theorem bicubic_zero_right (M : Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) :
    bicubic M x 0 = hermiteInterp (M 0 0) (M 1 0) (M 2 0) (M 3 0) x := by
  rw [← bicubic_transpose, bicubic_zero_left]; rfl

/-- Trace of `bicubic M` along the top edge `y = 1`. -/
@[simp, grind =] theorem bicubic_one_right (M : Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) :
    bicubic M x 1 = hermiteInterp (M 0 1) (M 1 1) (M 2 1) (M 3 1) x := by
  rw [← bicubic_transpose, bicubic_one_left]; rfl

/-- Normal derivative trace `∂_x` of `bicubic M` along the left edge `x = 0`. -/
@[simp] theorem deriv_bicubic_zero_left (M : Matrix (Fin 4) (Fin 4) ℝ) (y : ℝ) :
    deriv (fun t ↦ bicubic M t y) 0 = hermiteInterp (M 2 0) (M 2 1) (M 2 2) (M 2 3) y := by
  simp [deriv_bicubic_left, dotProduct, Fin.sum_univ_four, hermiteBasisDeriv, Matrix.mulVec,
    hermiteInterp, mul_comm]

/-- Normal derivative trace `∂_x` of `bicubic M` along the right edge `x = 1`. -/
@[simp] theorem deriv_bicubic_one_left (M : Matrix (Fin 4) (Fin 4) ℝ) (y : ℝ) :
    deriv (fun t ↦ bicubic M t y) 1 = hermiteInterp (M 3 0) (M 3 1) (M 3 2) (M 3 3) y := by
  simp [deriv_bicubic_left, dotProduct, Fin.sum_univ_four, hermiteBasisDeriv, Matrix.mulVec,
    hermiteInterp, mul_comm]

/-- Normal derivative trace `∂_y` of `bicubic M` along the bottom edge `y = 0`. -/
@[simp] theorem deriv_bicubic_zero_right (M : Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) :
    deriv (fun t ↦ bicubic M x t) 0 = hermiteInterp (M 0 2) (M 1 2) (M 2 2) (M 3 2) x := by
  have h := deriv_bicubic_zero_left Mᵀ x; simpa [bicubic_transpose] using h

/-- Normal derivative trace `∂_y` of `bicubic M` along the top edge `y = 1`. -/
@[simp] theorem deriv_bicubic_one_right (M : Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) :
    deriv (fun t ↦ bicubic M x t) 1 = hermiteInterp (M 0 3) (M 1 3) (M 2 3) (M 3 3) x := by
  have h := deriv_bicubic_one_left Mᵀ x; simpa [bicubic_transpose] using h

/-- Corner value interpolation `bicubic M 0 0 = M 0 0`. -/
theorem bicubic_zero_zero (M : Matrix (Fin 4) (Fin 4) ℝ) : bicubic M 0 0 = M 0 0 := by simp

/-- Corner value interpolation `bicubic M 0 1 = M 0 1`. -/
theorem bicubic_zero_one (M : Matrix (Fin 4) (Fin 4) ℝ) : bicubic M 0 1 = M 0 1 := by simp

/-- Corner value interpolation `bicubic M 1 0 = M 1 0`. -/
theorem bicubic_one_zero (M : Matrix (Fin 4) (Fin 4) ℝ) : bicubic M 1 0 = M 1 0 := by simp

/-- Corner value interpolation `bicubic M 1 1 = M 1 1`. -/
theorem bicubic_one_one (M : Matrix (Fin 4) (Fin 4) ℝ) : bicubic M 1 1 = M 1 1 := by simp

/-- Corner `∂_x` derivative interpolation at `(0, 0)`. -/
theorem deriv_bicubic_left_zero_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ bicubic M t 0) 0 = M 2 0 := by simp

/-- Corner `∂_x` derivative interpolation at `(0, 1)`. -/
theorem deriv_bicubic_left_zero_one (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ bicubic M t 1) 0 = M 2 1 := by simp

/-- Corner `∂_x` derivative interpolation at `(1, 0)`. -/
theorem deriv_bicubic_left_one_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ bicubic M t 0) 1 = M 3 0 := by simp

/-- Corner `∂_x` derivative interpolation at `(1, 1)`. -/
theorem deriv_bicubic_left_one_one (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ bicubic M t 1) 1 = M 3 1 := by simp

/-- Corner `∂_y` derivative interpolation at `(0, 0)`. -/
theorem deriv_bicubic_right_zero_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ bicubic M 0 t) 0 = M 0 2 := by simp

/-- Corner `∂_y` derivative interpolation at `(0, 1)`. -/
theorem deriv_bicubic_right_zero_one (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ bicubic M 0 t) 1 = M 0 3 := by simp

/-- Corner `∂_y` derivative interpolation at `(1, 0)`. -/
theorem deriv_bicubic_right_one_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ bicubic M 1 t) 0 = M 1 2 := by simp

/-- Corner `∂_y` derivative interpolation at `(1, 1)`. -/
theorem deriv_bicubic_right_one_one (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ bicubic M 1 t) 1 = M 1 3 := by simp

/-- Corner twist `∂_x ∂_y` interpolation at `(0, 0)`. -/
theorem deriv_deriv_bicubic_left_right_zero_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ bicubic M s t) 0) 0 = M 2 2 := by simp

/-- Corner twist `∂_x ∂_y` interpolation at `(0, 1)`. -/
theorem deriv_deriv_bicubic_left_right_zero_one (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ bicubic M s t) 1) 0 = M 2 3 := by simp

/-- Corner twist `∂_x ∂_y` interpolation at `(1, 0)`. -/
theorem deriv_deriv_bicubic_left_right_one_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ bicubic M s t) 0) 1 = M 3 2 := by simp

/-- Corner twist `∂_x ∂_y` interpolation at `(1, 1)`. -/
theorem deriv_deriv_bicubic_left_right_one_one (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ bicubic M s t) 1) 1 = M 3 3 := by simp

/-- Corner twist `∂_y ∂_x` interpolation at `(0, 0)`. -/
theorem deriv_deriv_bicubic_right_left_zero_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ bicubic M s t) 0) 0 = M 2 2 := by simp

/-- Corner twist `∂_y ∂_x` interpolation at `(0, 1)`. -/
theorem deriv_deriv_bicubic_right_left_zero_one (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ bicubic M s t) 0) 1 = M 2 3 := by simp

/-- Corner twist `∂_y ∂_x` interpolation at `(1, 0)`. -/
theorem deriv_deriv_bicubic_right_left_one_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ bicubic M s t) 1) 0 = M 3 2 := by simp

/-- Corner twist `∂_y ∂_x` interpolation at `(1, 1)`. -/
theorem deriv_deriv_bicubic_right_left_one_one (M : Matrix (Fin 4) (Fin 4) ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ bicubic M s t) 1) 1 = M 3 3 := by simp

/-- **Rank-one outer-product factorization of `bicubic`**: `bicubic (Matrix.vecMulVec a b) x y`
factors into the product of the two univariate cubic Hermite interpolants of `a` and `b`. -/
theorem bicubic_vecMulVec (a b : Fin 4 → ℝ) (x y : ℝ) :
    bicubic (Matrix.vecMulVec a b) x y =
      hermiteInterp (a 0) (a 1) (a 2) (a 3) x * hermiteInterp (b 0) (b 1) (b 2) (b 3) y := by
  rw [bicubic_eq_sum, ← dotProduct_hermiteBasis, ← dotProduct_hermiteBasis]
  simp only [dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 3. Bicubic Hermite Coons Transfinite Patch -/

/-- Directional cubic Hermite lofting in `x` from `t1, t2` and normal derivatives `h1, h2`. -/
@[expose] def loftX (t1 t2 h1 h2 : ℝ → ℝ) (x y : ℝ) : ℝ :=
  hermiteH0 x * t1 y + hermiteH1 x * t2 y + hermiteG0 x * h1 y + hermiteG1 x * h2 y

/-- Directional cubic Hermite lofting in `y` from `t3, t4` and normal derivatives `h3, h4`. -/
@[expose] def loftY (t3 t4 h3 h4 : ℝ → ℝ) (x y : ℝ) : ℝ :=
  hermiteH0 y * t3 x + hermiteH1 y * t4 x + hermiteG0 y * h3 x + hermiteG1 y * h4 x

/-- Definitional expansion of `loftX`. -/
theorem loftX_def (t1 t2 h1 h2 : ℝ → ℝ) (x y : ℝ) :
    loftX t1 t2 h1 h2 x y =
      hermiteH0 x * t1 y + hermiteH1 x * t2 y + hermiteG0 x * h1 y + hermiteG1 x * h2 y := rfl

/-- Definitional expansion of `loftY`. -/
theorem loftY_def (t3 t4 h3 h4 : ℝ → ℝ) (x y : ℝ) :
    loftY t3 t4 h3 h4 x y =
      hermiteH0 y * t3 x + hermiteH1 y * t4 x + hermiteG0 y * h3 x + hermiteG1 y * h4 x := rfl

/-- Expresses `loftX` at `(x, y)` as a univariate `hermiteInterp` in `x`. -/
theorem loftX_eq_hermiteInterp (t1 t2 h1 h2 : ℝ → ℝ) (x y : ℝ) :
    loftX t1 t2 h1 h2 x y = hermiteInterp (t1 y) (t2 y) (h1 y) (h2 y) x := rfl

/-- Expresses `loftY` at `(x, y)` as a univariate `hermiteInterp` in `y`. -/
theorem loftY_eq_hermiteInterp (t3 t4 h3 h4 : ℝ → ℝ) (x y : ℝ) :
    loftY t3 t4 h3 h4 x y = hermiteInterp (t3 x) (t4 x) (h3 x) (h4 x) y := rfl

/-- Expresses `loftY` in terms of `loftX` with swapped coordinates. -/
theorem loftY_eq_loftX_swap (t3 t4 h3 h4 : ℝ → ℝ) (x y : ℝ) :
    loftY t3 t4 h3 h4 x y = loftX t3 t4 h3 h4 y x := rfl

/-- Left edge evaluation `loftX t1 t2 h1 h2 0 y = t1 y`. -/
@[simp, grind =] theorem loftX_zero_left (t1 t2 h1 h2 : ℝ → ℝ) (y : ℝ) :
    loftX t1 t2 h1 h2 0 y = t1 y := by simp [loftX]

/-- Right edge evaluation `loftX t1 t2 h1 h2 1 y = t2 y`. -/
@[simp, grind =] theorem loftX_one_left (t1 t2 h1 h2 : ℝ → ℝ) (y : ℝ) :
    loftX t1 t2 h1 h2 1 y = t2 y := by simp [loftX]

/-- Bottom edge evaluation `loftY t3 t4 h3 h4 x 0 = t3 x`. -/
@[simp, grind =] theorem loftY_zero_right (t3 t4 h3 h4 : ℝ → ℝ) (x : ℝ) :
    loftY t3 t4 h3 h4 x 0 = t3 x := by simp [loftY]

/-- Top edge evaluation `loftY t3 t4 h3 h4 x 1 = t4 x`. -/
@[simp, grind =] theorem loftY_one_right (t3 t4 h3 h4 : ℝ → ℝ) (x : ℝ) :
    loftY t3 t4 h3 h4 x 1 = t4 x := by simp [loftY]

/-- Residual value trace at `x = 0` relative to `bicubic M`. -/
@[expose] def t1Tilde (M : Matrix (Fin 4) (Fin 4) ℝ) (t1 : ℝ → ℝ) (y : ℝ) : ℝ :=
  t1 y - bicubic M 0 y

/-- Residual value trace at `x = 1` relative to `bicubic M`. -/
@[expose] def t2Tilde (M : Matrix (Fin 4) (Fin 4) ℝ) (t2 : ℝ → ℝ) (y : ℝ) : ℝ :=
  t2 y - bicubic M 1 y

/-- Residual value trace at `y = 0` relative to `bicubic M`. -/
@[expose] def t3Tilde (M : Matrix (Fin 4) (Fin 4) ℝ) (t3 : ℝ → ℝ) (x : ℝ) : ℝ :=
  t3 x - bicubic M x 0

/-- Residual value trace at `y = 1` relative to `bicubic M`. -/
@[expose] def t4Tilde (M : Matrix (Fin 4) (Fin 4) ℝ) (t4 : ℝ → ℝ) (x : ℝ) : ℝ :=
  t4 x - bicubic M x 1

/-- Residual `∂_x` normal-derivative trace at `x = 0` relative to `bicubic M`. -/
@[expose] noncomputable def h1Tilde (M : Matrix (Fin 4) (Fin 4) ℝ) (h1 : ℝ → ℝ) (y : ℝ) : ℝ :=
  h1 y - deriv (fun t ↦ bicubic M t y) 0

/-- Residual `∂_x` normal-derivative trace at `x = 1` relative to `bicubic M`. -/
@[expose] noncomputable def h2Tilde (M : Matrix (Fin 4) (Fin 4) ℝ) (h2 : ℝ → ℝ) (y : ℝ) : ℝ :=
  h2 y - deriv (fun t ↦ bicubic M t y) 1

/-- Residual `∂_y` normal-derivative trace at `y = 0` relative to `bicubic M`. -/
@[expose] noncomputable def h3Tilde (M : Matrix (Fin 4) (Fin 4) ℝ) (h3 : ℝ → ℝ) (x : ℝ) : ℝ :=
  h3 x - deriv (fun t ↦ bicubic M x t) 0

/-- Residual `∂_y` normal-derivative trace at `y = 1` relative to `bicubic M`. -/
@[expose] noncomputable def h4Tilde (M : Matrix (Fin 4) (Fin 4) ℝ) (h4 : ℝ → ℝ) (x : ℝ) : ℝ :=
  h4 x - deriv (fun t ↦ bicubic M x t) 1

/-- Definitional expansion of `t1Tilde`. -/
theorem t1Tilde_def (M : Matrix (Fin 4) (Fin 4) ℝ) (t1 : ℝ → ℝ) (y : ℝ) :
    t1Tilde M t1 y = t1 y - bicubic M 0 y := rfl

/-- Definitional expansion of `t2Tilde`. -/
theorem t2Tilde_def (M : Matrix (Fin 4) (Fin 4) ℝ) (t2 : ℝ → ℝ) (y : ℝ) :
    t2Tilde M t2 y = t2 y - bicubic M 1 y := rfl

/-- Definitional expansion of `t3Tilde`. -/
theorem t3Tilde_def (M : Matrix (Fin 4) (Fin 4) ℝ) (t3 : ℝ → ℝ) (x : ℝ) :
    t3Tilde M t3 x = t3 x - bicubic M x 0 := rfl

/-- Definitional expansion of `t4Tilde`. -/
theorem t4Tilde_def (M : Matrix (Fin 4) (Fin 4) ℝ) (t4 : ℝ → ℝ) (x : ℝ) :
    t4Tilde M t4 x = t4 x - bicubic M x 1 := rfl

/-- Definitional expansion of `h1Tilde`. -/
theorem h1Tilde_def (M : Matrix (Fin 4) (Fin 4) ℝ) (h1 : ℝ → ℝ) (y : ℝ) :
    h1Tilde M h1 y = h1 y - deriv (fun t ↦ bicubic M t y) 0 := rfl

/-- Definitional expansion of `h2Tilde`. -/
theorem h2Tilde_def (M : Matrix (Fin 4) (Fin 4) ℝ) (h2 : ℝ → ℝ) (y : ℝ) :
    h2Tilde M h2 y = h2 y - deriv (fun t ↦ bicubic M t y) 1 := rfl

/-- Definitional expansion of `h3Tilde`. -/
theorem h3Tilde_def (M : Matrix (Fin 4) (Fin 4) ℝ) (h3 : ℝ → ℝ) (x : ℝ) :
    h3Tilde M h3 x = h3 x - deriv (fun t ↦ bicubic M x t) 0 := rfl

/-- Definitional expansion of `h4Tilde`. -/
theorem h4Tilde_def (M : Matrix (Fin 4) (Fin 4) ℝ) (h4 : ℝ → ℝ) (x : ℝ) :
    h4Tilde M h4 x = h4 x - deriv (fun t ↦ bicubic M x t) 1 := rfl

/-- Blending residual summing the `x`- and `y`-Hermite loftings of the eight residual boundary
traces relative to `bicubic M`. -/
@[expose] noncomputable def blendingResidual (M : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ) (x y : ℝ) : ℝ :=
  loftX (t1Tilde M t1) (t2Tilde M t2) (h1Tilde M h1) (h2Tilde M h2) x y +
    loftY (t3Tilde M t3) (t4Tilde M t4) (h3Tilde M h3) (h4Tilde M h4) x y

/-- Definitional expansion of `blendingResidual`. -/
theorem blendingResidual_def (M : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ) (x y : ℝ) :
    blendingResidual M t1 t2 t3 t4 h1 h2 h3 h4 x y =
      loftX (t1Tilde M t1) (t2Tilde M t2) (h1Tilde M h1) (h2Tilde M h2) x y +
        loftY (t3Tilde M t3) (t4Tilde M t4) (h3Tilde M h3) (h4Tilde M h4) x y := rfl

/-- Transfinite bicubic Hermite Coons patch on `[0, 1]²`, formed by adding `bicubic M` to
`blendingResidual M t1 t2 t3 t4 h1 h2 h3 h4`. -/
@[expose] noncomputable def patch (M : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ) (x y : ℝ) : ℝ :=
  blendingResidual M t1 t2 t3 t4 h1 h2 h3 h4 x y + bicubic M x y

/-- Definitional expansion of `patch`. -/
theorem patch_def (M : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ) (x y : ℝ) :
    patch M t1 t2 t3 t4 h1 h2 h3 h4 x y =
      blendingResidual M t1 t2 t3 t4 h1 h2 h3 h4 x y + bicubic M x y := rfl

private lemma loftX_bicubic (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    loftX (fun s ↦ bicubic M 0 s) (fun s ↦ bicubic M 1 s)
      (fun s ↦ deriv (fun t ↦ bicubic M t s) 0)
      (fun s ↦ deriv (fun t ↦ bicubic M t s) 1) x y = bicubic M x y := by
  rw [loftX_eq_hermiteInterp, bicubic_zero_left, bicubic_one_left, deriv_bicubic_zero_left,
    deriv_bicubic_one_left, ← bicubic_eq]

private lemma loftY_bicubic (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    loftY (fun s ↦ bicubic M s 0) (fun s ↦ bicubic M s 1)
      (fun s ↦ deriv (fun t ↦ bicubic M s t) 0)
      (fun s ↦ deriv (fun t ↦ bicubic M s t) 1) x y = bicubic M x y := by
  have h := loftX_bicubic Mᵀ y x; simpa [loftY_eq_loftX_swap, bicubic_transpose] using h

/-- **Unconditional Boolean-sum identity for `patch`**: for every matrix `M`, arbitrary functions
`t1..h4` (zero regularity/compatibility assumptions), and all `x, y : ℝ`,
`patch = loftX + loftY - bicubic`. -/
theorem patch_eq_booleanSum (M : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ) (x y : ℝ) :
    patch M t1 t2 t3 t4 h1 h2 h3 h4 x y =
      loftX t1 t2 h1 h2 x y + loftY t3 t4 h3 h4 x y - bicubic M x y := by
  -- Step 1: Expand residual `x`-lofting via `hermiteInterp` linearity and `loftX_bicubic`.
  have hx : loftX (t1Tilde M t1) (t2Tilde M t2) (h1Tilde M h1) (h2Tilde M h2) x y =
      loftX t1 t2 h1 h2 x y - bicubic M x y := by
    rw [loftX_eq_hermiteInterp, t1Tilde_def, t2Tilde_def, h1Tilde_def, h2Tilde_def,
      hermiteInterp_sub, ← loftX_eq_hermiteInterp]
    exact congrArg (loftX t1 t2 h1 h2 x y - ·) (loftX_bicubic M x y)
  -- Step 2: Expand residual `y`-lofting symmetrically via `loftY_bicubic`.
  have hy : loftY (t3Tilde M t3) (t4Tilde M t4) (h3Tilde M h3) (h4Tilde M h4) x y =
      loftY t3 t4 h3 h4 x y - bicubic M x y := by
    rw [loftY_eq_hermiteInterp, t3Tilde_def, t4Tilde_def, h3Tilde_def, h4Tilde_def,
      hermiteInterp_sub, ← loftY_eq_hermiteInterp]
    exact congrArg (loftY t3 t4 h3 h4 x y - ·) (loftY_bicubic M x y)
  -- Step 3: Combine the residual loftings with `+ bicubic M x y`.
  rw [patch_def, blendingResidual_def, hx, hy]; ring

/-- Symmetry of `patch` under matrix transposition and swapping `(x, y)`. -/
theorem patch_transpose (M : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ) (x y : ℝ) :
    patch Mᵀ t3 t4 t1 t2 h3 h4 h1 h2 y x = patch M t1 t2 t3 t4 h1 h2 h3 h4 x y := by
  rw [patch_eq_booleanSum, patch_eq_booleanSum, bicubic_transpose]
  simp only [loftX_def, loftY_def]; ring

/-- Additivity of `patch` in `(M, t1, t2, t3, t4, h1, h2, h3, h4)`. -/
theorem patch_add (M N : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 t1' t2' t3' t4' h1' h2' h3' h4' : ℝ → ℝ) (x y : ℝ) :
    patch (M + N) (t1 + t1') (t2 + t2') (t3 + t3') (t4 + t4')
      (h1 + h1') (h2 + h2') (h3 + h3') (h4 + h4') x y =
      patch M t1 t2 t3 t4 h1 h2 h3 h4 x y +
        patch N t1' t2' t3' t4' h1' h2' h3' h4' x y := by
  simp only [patch_eq_booleanSum, bicubic_add, loftX_def, loftY_def, Pi.add_apply]; ring

/-! #### Corner-Jet Compatibility and Exact 8-Condition Clamped Boundary Interpolation -/

/-- Exact corner-jet compatibility between a `4 × 4` corner-jet matrix `M` and the eight boundary
value and normal-derivative traces `t1, t2, t3, t4, h1, h2, h3, h4` on `[0, 1]²`. -/
@[expose] def CornerCompatible (M : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ) : Prop :=
  (t1 0 = M 0 0 ∧ t1 1 = M 0 1 ∧ t2 0 = M 1 0 ∧ t2 1 = M 1 1 ∧
    t3 0 = M 0 0 ∧ t3 1 = M 1 0 ∧ t4 0 = M 0 1 ∧ t4 1 = M 1 1) ∧
  (HasDerivAt t1 (M 0 2) 0 ∧ HasDerivAt t1 (M 0 3) 1 ∧
    HasDerivAt t2 (M 1 2) 0 ∧ HasDerivAt t2 (M 1 3) 1 ∧
    HasDerivAt t3 (M 2 0) 0 ∧ HasDerivAt t3 (M 3 0) 1 ∧
    HasDerivAt t4 (M 2 1) 0 ∧ HasDerivAt t4 (M 3 1) 1 ∧
    h1 0 = M 2 0 ∧ h1 1 = M 2 1 ∧ h2 0 = M 3 0 ∧ h2 1 = M 3 1 ∧
    h3 0 = M 0 2 ∧ h3 1 = M 1 2 ∧ h4 0 = M 0 3 ∧ h4 1 = M 1 3) ∧
  (HasDerivAt h1 (M 2 2) 0 ∧ HasDerivAt h1 (M 2 3) 1 ∧
    HasDerivAt h2 (M 3 2) 0 ∧ HasDerivAt h2 (M 3 3) 1 ∧
    HasDerivAt h3 (M 2 2) 0 ∧ HasDerivAt h3 (M 3 2) 1 ∧
    HasDerivAt h4 (M 2 3) 0 ∧ HasDerivAt h4 (M 3 3) 1)

/-- Characterization of `CornerCompatible` in terms of corner values, first-order derivatives, and
mixed corner twist derivatives. -/
theorem cornerCompatible_iff (M : Matrix (Fin 4) (Fin 4) ℝ)
    (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ) :
    CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4 ↔
      (t1 0 = M 0 0 ∧ t1 1 = M 0 1 ∧ t2 0 = M 1 0 ∧ t2 1 = M 1 1 ∧
        t3 0 = M 0 0 ∧ t3 1 = M 1 0 ∧ t4 0 = M 0 1 ∧ t4 1 = M 1 1) ∧
      (HasDerivAt t1 (M 0 2) 0 ∧ HasDerivAt t1 (M 0 3) 1 ∧
        HasDerivAt t2 (M 1 2) 0 ∧ HasDerivAt t2 (M 1 3) 1 ∧
        HasDerivAt t3 (M 2 0) 0 ∧ HasDerivAt t3 (M 3 0) 1 ∧
        HasDerivAt t4 (M 2 1) 0 ∧ HasDerivAt t4 (M 3 1) 1 ∧
        h1 0 = M 2 0 ∧ h1 1 = M 2 1 ∧ h2 0 = M 3 0 ∧ h2 1 = M 3 1 ∧
        h3 0 = M 0 2 ∧ h3 1 = M 1 2 ∧ h4 0 = M 0 3 ∧ h4 1 = M 1 3) ∧
      (HasDerivAt h1 (M 2 2) 0 ∧ HasDerivAt h1 (M 2 3) 1 ∧
        HasDerivAt h2 (M 3 2) 0 ∧ HasDerivAt h2 (M 3 3) 1 ∧
        HasDerivAt h3 (M 2 2) 0 ∧ HasDerivAt h3 (M 3 2) 1 ∧
        HasDerivAt h4 (M 2 3) 0 ∧ HasDerivAt h4 (M 3 3) 1) := Iff.rfl

private lemma cornerCompatible_transpose {M : Matrix (Fin 4) (Fin 4) ℝ}
    {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ} (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) :
    CornerCompatible Mᵀ t3 t4 t1 t2 h3 h4 h1 h2 := by
  rcases hc with ⟨⟨ht10, ht11, ht20, ht21, ht30, ht31, ht40, ht41⟩,
    ⟨hdt10, hdt11, hdt20, hdt21, hdt30, hdt31, hdt40, hdt41,
      hh10, hh11, hh20, hh21, hh30, hh31, hh40, hh41⟩,
    ⟨hdh10, hdh11, hdh20, hdh21, hdh30, hdh31, hdh40, hdh41⟩⟩
  exact ⟨⟨ht30, ht31, ht40, ht41, ht10, ht11, ht20, ht21⟩,
    ⟨hdt30, hdt31, hdt40, hdt41, hdt10, hdt11, hdt20, hdt21,
      hh30, hh31, hh40, hh41, hh10, hh11, hh20, hh21⟩,
    ⟨hdh30, hdh31, hdh40, hdh41, hdh10, hdh11, hdh20, hdh21⟩⟩

/-- Exact boundary value interpolation at `x = 0` under `CornerCompatible`. -/
theorem patch_zero_left {M : Matrix (Fin 4) (Fin 4) ℝ} {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (y : ℝ) :
    patch M t1 t2 t3 t4 h1 h2 h3 h4 0 y = t1 y := by
  rcases hc with ⟨⟨_, _, _, _, ht30, _, ht40, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hh30, _, hh40, _⟩, _⟩
  rw [patch_eq_booleanSum, loftX_zero_left, loftY_eq_hermiteInterp, ht30, ht40, hh30, hh40,
    bicubic_zero_left, add_sub_cancel_right]

/-- Exact boundary value interpolation at `x = 1` under `CornerCompatible`. -/
theorem patch_one_left {M : Matrix (Fin 4) (Fin 4) ℝ} {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (y : ℝ) :
    patch M t1 t2 t3 t4 h1 h2 h3 h4 1 y = t2 y := by
  rcases hc with ⟨⟨_, _, _, _, _, ht31, _, ht41⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hh31, _, hh41⟩, _⟩
  rw [patch_eq_booleanSum, loftX_one_left, loftY_eq_hermiteInterp, ht31, ht41, hh31, hh41,
    bicubic_one_left, add_sub_cancel_right]

/-- Exact boundary value interpolation at `y = 0` under `CornerCompatible`. -/
theorem patch_zero_right {M : Matrix (Fin 4) (Fin 4) ℝ} {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (x : ℝ) :
    patch M t1 t2 t3 t4 h1 h2 h3 h4 x 0 = t3 x := by
  rw [← patch_transpose]; exact patch_zero_left (cornerCompatible_transpose hc) x

/-- Exact boundary value interpolation at `y = 1` under `CornerCompatible`. -/
theorem patch_one_right {M : Matrix (Fin 4) (Fin 4) ℝ} {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (x : ℝ) :
    patch M t1 t2 t3 t4 h1 h2 h3 h4 x 1 = t4 x := by
  rw [← patch_transpose]; exact patch_one_left (cornerCompatible_transpose hc) x

private lemma hasDerivAt_loftY_left {t3 t4 h3 h4 : ℝ → ℝ} {x dt3 dt4 dh3 dh4 : ℝ}
    (ht3 : HasDerivAt t3 dt3 x) (ht4 : HasDerivAt t4 dt4 x)
    (hh3 : HasDerivAt h3 dh3 x) (hh4 : HasDerivAt h4 dh4 x) (y : ℝ) :
    HasDerivAt (fun s ↦ loftY t3 t4 h3 h4 s y) (hermiteInterp dt3 dt4 dh3 dh4 y) x := by
  convert (((ht3.const_mul (hermiteH0 y)).add (ht4.const_mul (hermiteH1 y))).add
    (hh3.const_mul (hermiteG0 y))).add (hh4.const_mul (hermiteG1 y)) using 1 <;> rfl

/-- Exact `HasDerivAt` normal-derivative interpolation at `x = 0` under `CornerCompatible`. -/
theorem hasDerivAt_patch_zero_left {M : Matrix (Fin 4) (Fin 4) ℝ}
    {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ} (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (y : ℝ) :
    HasDerivAt (fun x ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x y) (h1 y) 0 := by
  rcases hc with ⟨_, ⟨_, _, _, _, hdt30, _, hdt40, _, _⟩, ⟨_, _, _, _, hdh30, _, hdh40, _⟩⟩
  -- Step 1: Differentiate `loftX`, `loftY`, and `bicubic` at `x = 0`.
  have hx : HasDerivAt (fun x ↦ loftX t1 t2 h1 h2 x y) (h1 y) 0 := by
    simpa [loftX_eq_hermiteInterp] using hasDerivAt_hermiteInterp_zero (t1 y) (t2 y) (h1 y) (h2 y)
  have hy : HasDerivAt (fun x ↦ loftY t3 t4 h3 h4 x y)
      (hermiteInterp (M 2 0) (M 2 1) (M 2 2) (M 2 3) y) 0 :=
    hasDerivAt_loftY_left hdt30 hdt40 hdh30 hdh40 y
  have hb : HasDerivAt (fun x ↦ bicubic M x y)
      (hermiteInterp (M 2 0) (M 2 1) (M 2 2) (M 2 3) y) 0 := by
    rw [← deriv_bicubic_zero_left M y, deriv_bicubic_left]; exact hasDerivAt_bicubic_left M 0 y
  -- Step 2: Combine via the Boolean-sum identity `patch = loftX + loftY - bicubic`.
  convert (hx.add hy).sub hb using 1
  · ext x; exact patch_eq_booleanSum M t1 t2 t3 t4 h1 h2 h3 h4 x y
  · ring

/-- Exact `HasDerivAt` normal-derivative interpolation at `x = 1` under `CornerCompatible`. -/
theorem hasDerivAt_patch_one_left {M : Matrix (Fin 4) (Fin 4) ℝ}
    {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ} (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (y : ℝ) :
    HasDerivAt (fun x ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x y) (h2 y) 1 := by
  rcases hc with ⟨_, ⟨_, _, _, _, _, hdt31, _, hdt41, _⟩, ⟨_, _, _, _, _, hdh31, _, hdh41⟩⟩
  -- Step 1: Differentiate `loftX`, `loftY`, and `bicubic` at `x = 1`.
  have hx : HasDerivAt (fun x ↦ loftX t1 t2 h1 h2 x y) (h2 y) 1 := by
    simpa [loftX_eq_hermiteInterp] using hasDerivAt_hermiteInterp_one (t1 y) (t2 y) (h1 y) (h2 y)
  have hy : HasDerivAt (fun x ↦ loftY t3 t4 h3 h4 x y)
      (hermiteInterp (M 3 0) (M 3 1) (M 3 2) (M 3 3) y) 1 :=
    hasDerivAt_loftY_left hdt31 hdt41 hdh31 hdh41 y
  have hb : HasDerivAt (fun x ↦ bicubic M x y)
      (hermiteInterp (M 3 0) (M 3 1) (M 3 2) (M 3 3) y) 1 := by
    rw [← deriv_bicubic_one_left M y, deriv_bicubic_left]; exact hasDerivAt_bicubic_left M 1 y
  -- Step 2: Combine via the Boolean-sum identity `patch = loftX + loftY - bicubic`.
  convert (hx.add hy).sub hb using 1
  · ext x; exact patch_eq_booleanSum M t1 t2 t3 t4 h1 h2 h3 h4 x y
  · ring

/-- Exact `HasDerivAt` normal-derivative interpolation at `y = 0` under `CornerCompatible`. -/
theorem hasDerivAt_patch_zero_right {M : Matrix (Fin 4) (Fin 4) ℝ}
    {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ} (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (x : ℝ) :
    HasDerivAt (fun y ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x y) (h3 x) 0 := by
  simpa [patch_transpose] using hasDerivAt_patch_zero_left (cornerCompatible_transpose hc) x

/-- Exact `HasDerivAt` normal-derivative interpolation at `y = 1` under `CornerCompatible`. -/
theorem hasDerivAt_patch_one_right {M : Matrix (Fin 4) (Fin 4) ℝ}
    {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ} (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (x : ℝ) :
    HasDerivAt (fun y ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x y) (h4 x) 1 := by
  simpa [patch_transpose] using hasDerivAt_patch_one_left (cornerCompatible_transpose hc) x

/-- Exact `deriv` normal-derivative interpolation at `x = 0` under `CornerCompatible`. -/
theorem deriv_patch_zero_left {M : Matrix (Fin 4) (Fin 4) ℝ} {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (y : ℝ) :
    deriv (fun x ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x y) 0 = h1 y :=
  (hasDerivAt_patch_zero_left hc y).deriv

/-- Exact `deriv` normal-derivative interpolation at `x = 1` under `CornerCompatible`. -/
theorem deriv_patch_one_left {M : Matrix (Fin 4) (Fin 4) ℝ} {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (y : ℝ) :
    deriv (fun x ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x y) 1 = h2 y :=
  (hasDerivAt_patch_one_left hc y).deriv

/-- Exact `deriv` normal-derivative interpolation at `y = 0` under `CornerCompatible`. -/
theorem deriv_patch_zero_right {M : Matrix (Fin 4) (Fin 4) ℝ} {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (x : ℝ) :
    deriv (fun y ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x y) 0 = h3 x :=
  (hasDerivAt_patch_zero_right hc x).deriv

/-- Exact `deriv` normal-derivative interpolation at `y = 1` under `CornerCompatible`. -/
theorem deriv_patch_one_right {M : Matrix (Fin 4) (Fin 4) ℝ} {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (hc : CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4) (x : ℝ) :
    deriv (fun y ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x y) 1 = h4 x :=
  (hasDerivAt_patch_one_right hc x).deriv

/-! #### Exact Tensor-Sum Reproduction -/

/-- Exact corner-jet `4 × 4` matrix extracted from `u : ℝ → ℝ → ℝ` on `[0, 1]²`. -/
@[expose] noncomputable def cornerMatrixOf (u : ℝ → ℝ → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![u 0 0, u 0 1, deriv (fun t ↦ u 0 t) 0, deriv (fun t ↦ u 0 t) 1],
    ![u 1 0, u 1 1, deriv (fun t ↦ u 1 t) 0, deriv (fun t ↦ u 1 t) 1],
    ![deriv (fun s ↦ u s 0) 0, deriv (fun s ↦ u s 1) 0,
      deriv (fun s ↦ deriv (fun t ↦ u s t) 0) 0, deriv (fun s ↦ deriv (fun t ↦ u s t) 1) 0],
    ![deriv (fun s ↦ u s 0) 1, deriv (fun s ↦ u s 1) 1,
      deriv (fun s ↦ deriv (fun t ↦ u s t) 0) 1, deriv (fun s ↦ deriv (fun t ↦ u s t) 1) 1]]

/-- Definitional expansion of `cornerMatrixOf`. -/
theorem cornerMatrixOf_def (u : ℝ → ℝ → ℝ) :
    cornerMatrixOf u = Matrix.of ![
      ![u 0 0, u 0 1, deriv (fun t ↦ u 0 t) 0, deriv (fun t ↦ u 0 t) 1],
      ![u 1 0, u 1 1, deriv (fun t ↦ u 1 t) 0, deriv (fun t ↦ u 1 t) 1],
      ![deriv (fun s ↦ u s 0) 0, deriv (fun s ↦ u s 1) 0,
        deriv (fun s ↦ deriv (fun t ↦ u s t) 0) 0, deriv (fun s ↦ deriv (fun t ↦ u s t) 1) 0],
      ![deriv (fun s ↦ u s 0) 1, deriv (fun s ↦ u s 1) 1,
        deriv (fun s ↦ deriv (fun t ↦ u s t) 0) 1, deriv (fun s ↦ deriv (fun t ↦ u s t) 1) 1]] :=
  rfl

/-- Transfinite bicubic Hermite Coons patch applied to the exact corner jets and boundary traces of
a bivariate function `u : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def patchOf (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  patch (cornerMatrixOf u)
    (fun y ↦ u 0 y) (fun y ↦ u 1 y) (fun x ↦ u x 0) (fun x ↦ u x 1)
    (fun y ↦ deriv (fun s ↦ u s y) 0) (fun y ↦ deriv (fun s ↦ u s y) 1)
    (fun x ↦ deriv (fun t ↦ u x t) 0) (fun x ↦ deriv (fun t ↦ u x t) 1) x y

/-- Definitional expansion of `patchOf`. -/
theorem patchOf_def (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    patchOf u x y =
      patch (cornerMatrixOf u)
        (fun y ↦ u 0 y) (fun y ↦ u 1 y) (fun x ↦ u x 0) (fun x ↦ u x 1)
        (fun y ↦ deriv (fun s ↦ u s y) 0) (fun y ↦ deriv (fun s ↦ u s y) 1)
        (fun x ↦ deriv (fun t ↦ u x t) 0) (fun x ↦ deriv (fun t ↦ u x t) 1) x y := rfl

private lemma cornerMatrixOf_mul_eq_vecMulVec (f g : ℝ → ℝ) :
    cornerMatrixOf (fun x y ↦ f x * g y) =
      Matrix.vecMulVec ![f 0, f 1, deriv f 0, deriv f 1] ![g 0, g 1, deriv g 0, deriv g 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cornerMatrixOf, Matrix.vecMulVec_apply, deriv_mul_const_field, deriv_const_mul_field]

private lemma patchOf_add_of_diff {u1 u2 : ℝ → ℝ → ℝ}
    (hx0 : ∀ y, DifferentiableAt ℝ (fun s ↦ u1 s y) 0 ∧ DifferentiableAt ℝ (fun s ↦ u2 s y) 0)
    (hx1 : ∀ y, DifferentiableAt ℝ (fun s ↦ u1 s y) 1 ∧ DifferentiableAt ℝ (fun s ↦ u2 s y) 1)
    (hy0 : ∀ x, DifferentiableAt ℝ (fun t ↦ u1 x t) 0 ∧ DifferentiableAt ℝ (fun t ↦ u2 x t) 0)
    (hy1 : ∀ x, DifferentiableAt ℝ (fun t ↦ u1 x t) 1 ∧ DifferentiableAt ℝ (fun t ↦ u2 x t) 1)
    (hm : ∀ a b : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ u1 s t) b) a ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ u2 s t) b) a)
    (x y : ℝ) :
    patchOf (fun x y ↦ u1 x y + u2 x y) x y = patchOf u1 x y + patchOf u2 x y := by
  -- Step 1: Distribute `deriv` across `u1 + u2` along all boundary edges and corner twists.
  have hdx0 : ∀ y, deriv (fun s ↦ u1 s y + u2 s y) 0 =
      deriv (fun s ↦ u1 s y) 0 + deriv (fun s ↦ u2 s y) 0 := fun y ↦ deriv_add (hx0 y).1 (hx0 y).2
  have hdx1 : ∀ y, deriv (fun s ↦ u1 s y + u2 s y) 1 =
      deriv (fun s ↦ u1 s y) 1 + deriv (fun s ↦ u2 s y) 1 := fun y ↦ deriv_add (hx1 y).1 (hx1 y).2
  have hdy0 : ∀ x, deriv (fun t ↦ u1 x t + u2 x t) 0 =
      deriv (fun t ↦ u1 x t) 0 + deriv (fun t ↦ u2 x t) 0 := fun x ↦ deriv_add (hy0 x).1 (hy0 x).2
  have hdy1 : ∀ x, deriv (fun t ↦ u1 x t + u2 x t) 1 =
      deriv (fun t ↦ u1 x t) 1 + deriv (fun t ↦ u2 x t) 1 := fun x ↦ deriv_add (hy1 x).1 (hy1 x).2
  have hdm : ∀ a b : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      deriv (fun s ↦ deriv (fun t ↦ u1 s t) b + deriv (fun t ↦ u2 s t) b) a =
      deriv (fun s ↦ deriv (fun t ↦ u1 s t) b) a +
        deriv (fun s ↦ deriv (fun t ↦ u2 s t) b) a :=
    fun a b ha hb ↦ deriv_add (hm a b ha hb).1 (hm a b ha hb).2
  -- Step 2: Express `cornerMatrixOf (u1 + u2)` as `cornerMatrixOf u1 + cornerMatrixOf u2`.
  have hM : cornerMatrixOf (fun x y ↦ u1 x y + u2 x y) = cornerMatrixOf u1 + cornerMatrixOf u2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cornerMatrixOf, hdx0, hdx1, hdy0, hdy1, hdm 0 0, hdm 0 1, hdm 1 0, hdm 1 1]
  -- Step 3: Apply `patch_add`.
  rw [patchOf_def, patchOf_def, patchOf_def, hM]
  convert patch_add (cornerMatrixOf u1) (cornerMatrixOf u2)
    (fun y ↦ u1 0 y) (fun y ↦ u1 1 y) (fun x ↦ u1 x 0) (fun x ↦ u1 x 1)
    (fun y ↦ deriv (fun s ↦ u1 s y) 0) (fun y ↦ deriv (fun s ↦ u1 s y) 1)
    (fun x ↦ deriv (fun t ↦ u1 x t) 0) (fun x ↦ deriv (fun t ↦ u1 x t) 1)
    (fun y ↦ u2 0 y) (fun y ↦ u2 1 y) (fun x ↦ u2 x 0) (fun x ↦ u2 x 1)
    (fun y ↦ deriv (fun s ↦ u2 s y) 0) (fun y ↦ deriv (fun s ↦ u2 s y) 1)
    (fun x ↦ deriv (fun t ↦ u2 x t) 0) (fun x ↦ deriv (fun t ↦ u2 x t) 1) x y using 2 <;>
    (ext t; first | exact hdx0 t | exact hdx1 t | exact hdy0 t | exact hdy1 t)

/-- **Exact reproduction of a left-factor / right-cubic tensor product**: for any `f1 : ℝ → ℝ`
and `p1 : Polynomial ℝ` with `p1.natDegree ≤ 3`, `patchOf` on `u x y = f1 x * p1.eval y`
reproduces `u x y` identically for all `x, y : ℝ`. -/
theorem patch_eq_tensor_cubic_left (f1 : ℝ → ℝ) {p1 : Polynomial ℝ}
    (hp1 : p1.natDegree ≤ 3) (x y : ℝ) :
    patchOf (fun x y ↦ f1 x * p1.eval y) x y = f1 x * p1.eval y := by
  -- Step 1: Factor `cornerMatrixOf` and `bicubic` into rank-one outer products.
  rw [patchOf_def, cornerMatrixOf_mul_eq_vecMulVec, patch_eq_booleanSum, bicubic_vecMulVec]
  -- Step 2: Evaluate `loftX`, `loftY`, and the right factor of `bicubic` via cubic reproduction.
  have hx : loftX (fun y ↦ f1 0 * p1.eval y) (fun y ↦ f1 1 * p1.eval y)
      (fun y ↦ deriv (fun s ↦ f1 s * p1.eval y) 0)
      (fun y ↦ deriv (fun s ↦ f1 s * p1.eval y) 1) x y =
      hermiteInterp (f1 0) (f1 1) (deriv f1 0) (deriv f1 1) x * p1.eval y := by
    simp only [loftX_def, hermiteInterp_def, deriv_mul_const_field]; ring
  have hy : loftY (fun x ↦ f1 x * p1.eval 0) (fun x ↦ f1 x * p1.eval 1)
      (fun x ↦ deriv (fun t ↦ f1 x * p1.eval t) 0)
      (fun x ↦ deriv (fun t ↦ f1 x * p1.eval t) 1) x y = f1 x * p1.eval y := by
    simp only [loftY_eq_hermiteInterp, deriv_const_mul_field, hermiteInterp_smul,
      hermiteInterp_polynomial_deriv_eq hp1]
  have hb : hermiteInterp (p1.eval 0) (p1.eval 1)
      (deriv (fun t ↦ p1.eval t) 0) (deriv (fun t ↦ p1.eval t) 1) y = p1.eval y :=
    hermiteInterp_polynomial_deriv_eq hp1 y
  -- Step 3: Cancel `loftX` against `bicubic`.
  rw [hx, hy]
  change _ + _ - hermiteInterp (f1 0) (f1 1) (deriv f1 0) (deriv f1 1) x *
    hermiteInterp (p1.eval 0) (p1.eval 1)
      (deriv (fun t ↦ p1.eval t) 0) (deriv (fun t ↦ p1.eval t) 1) y = _
  rw [hb]; ring

/-- Explicit `HasDerivAt`-parameterized reproduction of `u x y = f1 x * p1.eval y`. -/
theorem patch_eq_tensor_cubic_left_hasDerivAt {f1 : ℝ → ℝ} {df0 df1 : ℝ} {p1 : Polynomial ℝ}
    (hf0 : HasDerivAt f1 df0 0) (hf1 : HasDerivAt f1 df1 1) (hp1 : p1.natDegree ≤ 3) (x y : ℝ) :
    patch
      (Matrix.vecMulVec ![f1 0, f1 1, df0, df1]
        ![p1.eval 0, p1.eval 1, p1.derivative.eval 0, p1.derivative.eval 1])
      (fun y ↦ f1 0 * p1.eval y) (fun y ↦ f1 1 * p1.eval y)
      (fun x ↦ f1 x * p1.eval 0) (fun x ↦ f1 x * p1.eval 1)
      (fun y ↦ df0 * p1.eval y) (fun y ↦ df1 * p1.eval y)
      (fun x ↦ f1 x * p1.derivative.eval 0) (fun x ↦ f1 x * p1.derivative.eval 1) x y =
      f1 x * p1.eval y := by
  have h := patch_eq_tensor_cubic_left f1 hp1 x y
  rw [patchOf_def, cornerMatrixOf_mul_eq_vecMulVec] at h
  simpa only [hf0.deriv, hf1.deriv, Polynomial.deriv, deriv_mul_const_field,
    deriv_const_mul_field] using h

private lemma patch_eq_tensor_cubic_right (f2 : ℝ → ℝ) {p2 : Polynomial ℝ}
    (hp2 : p2.natDegree ≤ 3) (x y : ℝ) :
    patchOf (fun x y ↦ f2 y * p2.eval x) x y = f2 y * p2.eval x := by
  have h := patch_eq_tensor_cubic_left f2 hp2 y x
  rw [patchOf_def, ← patch_transpose] at h; rw [patchOf_def, ← h]; congr 1
  have hM2 : cornerMatrixOf (fun x y ↦ f2 y * p2.eval x) =
      cornerMatrixOf (fun x y ↦ p2.eval x * f2 y) := by congr 1; ext s t; ring
  rw [hM2, cornerMatrixOf_mul_eq_vecMulVec, cornerMatrixOf_mul_eq_vecMulVec]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, mul_comm]

/-- **Exact bicubic Hermite Coons reproduction of tensor-sum functions**: if `f1, f2 : ℝ → ℝ` are
differentiable at `0` and `1` and `p1, p2 : Polynomial ℝ` satisfy `p1.natDegree ≤ 3` and
`p2.natDegree ≤ 3`, then `patchOf` of `u x y := f1 x * p1.eval y + f2 y * p2.eval x` equals
`u x y` identically for all `x, y : ℝ`. -/
theorem patch_eq_tensor_cubic_sum {f1 f2 : ℝ → ℝ} {p1 p2 : Polynomial ℝ}
    (hf1_0 : DifferentiableAt ℝ f1 0) (hf1_1 : DifferentiableAt ℝ f1 1)
    (hf2_0 : DifferentiableAt ℝ f2 0) (hf2_1 : DifferentiableAt ℝ f2 1)
    (hp1 : p1.natDegree ≤ 3) (hp2 : p2.natDegree ≤ 3) (x y : ℝ) :
    patchOf (fun x y ↦ f1 x * p1.eval y + f2 y * p2.eval x) x y =
      f1 x * p1.eval y + f2 y * p2.eval x := by
  -- Step 1: Split `patchOf` linearly using boundary and mixed-twist differentiability.
  rw [patchOf_add_of_diff
    (fun _ ↦ ⟨hf1_0.mul_const _, p2.differentiableAt.const_mul _⟩)
    (fun _ ↦ ⟨hf1_1.mul_const _, p2.differentiableAt.const_mul _⟩)
    (fun _ ↦ ⟨p1.differentiableAt.const_mul _, hf2_0.mul_const _⟩)
    (fun _ ↦ ⟨p1.differentiableAt.const_mul _, hf2_1.mul_const _⟩)
    (fun a b ha _ ↦ by
      have h1 : (fun s ↦ deriv (fun t ↦ f1 s * p1.eval t) b) =
          fun s ↦ f1 s * deriv (fun t ↦ p1.eval t) b := by ext s; simp [deriv_const_mul_field]
      have h2 : (fun s ↦ deriv (fun t ↦ f2 t * p2.eval s) b) =
          fun s ↦ deriv f2 b * p2.eval s := by ext s; simp [deriv_mul_const_field]
      rw [h1, h2]; rcases ha with rfl | rfl
      · exact ⟨hf1_0.mul_const _, p2.differentiableAt.const_mul _⟩
      · exact ⟨hf1_1.mul_const _, p2.differentiableAt.const_mul _⟩) x y,
    -- Step 2: Reproduce each tensor summand via `patch_eq_tensor_cubic_left` and `_right`.
    patch_eq_tensor_cubic_left f1 hp1, patch_eq_tensor_cubic_right f2 hp2]

/-- **Exact bilinear Coons reproduction of tensor-sum functions**: for ANY `f1 f2 : ℝ → ℝ` and
`p1 p2 : Polynomial ℝ` with `p1.natDegree ≤ 1` and `p2.natDegree ≤ 1`, if
`u x y := f1 x * p1.eval y + f2 y * p2.eval x`, then `CoonsPatch.patch` reproduces `u x y`
identically for all `x, y : ℝ`. -/
theorem bilinearPatch_eq_tensor_linear_sum (f1 f2 : ℝ → ℝ) {p1 p2 : Polynomial ℝ}
    (hp1 : p1.natDegree ≤ 1) (hp2 : p2.natDegree ≤ 1) (x y : ℝ) :
    CoonsPatch.patch
      (fun x ↦ f1 x * p1.eval 0 + f2 0 * p2.eval x)
      (fun x ↦ f1 x * p1.eval 1 + f2 1 * p2.eval x)
      (fun y ↦ f1 0 * p1.eval y + f2 y * p2.eval 0)
      (fun y ↦ f1 1 * p1.eval y + f2 y * p2.eval 1) x y =
      f1 x * p1.eval y + f2 y * p2.eval x := by
  rw [CoonsPatch.patch_def, CoonsPatch.ruledU_def, CoonsPatch.ruledV_def, CoonsPatch.bilinear_def]
  simp only [smul_eq_mul]
  have hy1 := linearInterp_polynomial_eq hp1 y; have hx2 := linearInterp_polynomial_eq hp2 x
  calc
    (1 - y) * (f1 x * p1.eval 0 + f2 0 * p2.eval x) +
        y * (f1 x * p1.eval 1 + f2 1 * p2.eval x) +
        ((1 - x) * (f1 0 * p1.eval y + f2 y * p2.eval 0) +
          x * (f1 1 * p1.eval y + f2 y * p2.eval 1)) -
        ((1 - x) * ((1 - y) * (f1 0 * p1.eval 0 + f2 0 * p2.eval 0) +
            y * (f1 0 * p1.eval 1 + f2 1 * p2.eval 0)) +
          x * ((1 - y) * (f1 1 * p1.eval 0 + f2 0 * p2.eval 1) +
            y * (f1 1 * p1.eval 1 + f2 1 * p2.eval 1)))
      = f1 x * ((1 - y) * p1.eval 0 + y * p1.eval 1) +
        f2 y * ((1 - x) * p2.eval 0 + x * p2.eval 1) +
        ((1 - x) * f1 0 + x * f1 1) * (p1.eval y - ((1 - y) * p1.eval 0 + y * p1.eval 1)) +
        ((1 - y) * f2 0 + y * f2 1) * (p2.eval x - ((1 - x) * p2.eval 0 + x * p2.eval 1)) := by
      ring
    _ = f1 x * p1.eval y + f2 y * p2.eval x := by rw [hy1, hx2]; ring

/-! ### 4. Smoothness Inheritance (`ContDiff ℝ k`) -/

/-- Joint `ContDiff ℝ k` smoothness inheritance for `loftX`. -/
theorem contDiff_loftX {k : WithTop ℕ∞} {t1 t2 h1 h2 : ℝ → ℝ}
    (ht1 : ContDiff ℝ k t1) (ht2 : ContDiff ℝ k t2)
    (hh1 : ContDiff ℝ k h1) (hh2 : ContDiff ℝ k h2) :
    ContDiff ℝ k (Function.uncurry (loftX t1 t2 h1 h2)) := by
  change ContDiff ℝ k fun p : ℝ × ℝ ↦
    hermiteH0 p.1 * t1 p.2 + hermiteH1 p.1 * t2 p.2 +
      hermiteG0 p.1 * h1 p.2 + hermiteG1 p.1 * h2 p.2
  exact (((((contDiff_hermiteH0 k).comp contDiff_fst).mul (ht1.comp contDiff_snd)).add
    (((contDiff_hermiteH1 k).comp contDiff_fst).mul (ht2.comp contDiff_snd))).add
    (((contDiff_hermiteG0 k).comp contDiff_fst).mul (hh1.comp contDiff_snd))).add
    (((contDiff_hermiteG1 k).comp contDiff_fst).mul (hh2.comp contDiff_snd))

/-- Joint `ContDiff ℝ k` smoothness inheritance for `loftY`. -/
theorem contDiff_loftY {k : WithTop ℕ∞} {t3 t4 h3 h4 : ℝ → ℝ}
    (ht3 : ContDiff ℝ k t3) (ht4 : ContDiff ℝ k t4)
    (hh3 : ContDiff ℝ k h3) (hh4 : ContDiff ℝ k h4) :
    ContDiff ℝ k (Function.uncurry (loftY t3 t4 h3 h4)) := by
  change ContDiff ℝ k fun p : ℝ × ℝ ↦
    hermiteH0 p.2 * t3 p.1 + hermiteH1 p.2 * t4 p.1 +
      hermiteG0 p.2 * h3 p.1 + hermiteG1 p.2 * h4 p.1
  exact (((((contDiff_hermiteH0 k).comp contDiff_snd).mul (ht3.comp contDiff_fst)).add
    (((contDiff_hermiteH1 k).comp contDiff_snd).mul (ht4.comp contDiff_fst))).add
    (((contDiff_hermiteG0 k).comp contDiff_snd).mul (hh3.comp contDiff_fst))).add
    (((contDiff_hermiteG1 k).comp contDiff_snd).mul (hh4.comp contDiff_fst))

/-- **Joint `ContDiff ℝ k` smoothness inheritance for `patch`**. -/
theorem contDiff_patch {k : WithTop ℕ∞} (M : Matrix (Fin 4) (Fin 4) ℝ)
    {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (ht1 : ContDiff ℝ k t1) (ht2 : ContDiff ℝ k t2) (ht3 : ContDiff ℝ k t3) (ht4 : ContDiff ℝ k t4)
    (hh1 : ContDiff ℝ k h1) (hh2 : ContDiff ℝ k h2)
    (hh3 : ContDiff ℝ k h3) (hh4 : ContDiff ℝ k h4) :
    ContDiff ℝ k (Function.uncurry (patch M t1 t2 t3 t4 h1 h2 h3 h4)) := by
  have hEq : Function.uncurry (patch M t1 t2 t3 t4 h1 h2 h3 h4) = fun p : ℝ × ℝ ↦
      loftX t1 t2 h1 h2 p.1 p.2 + loftY t3 t4 h3 h4 p.1 p.2 - bicubic M p.1 p.2 := by
    ext ⟨x, y⟩; exact patch_eq_booleanSum M t1 t2 t3 t4 h1 h2 h3 h4 x y
  rw [hEq]
  exact ((contDiff_loftX ht1 ht2 hh1 hh2).add (contDiff_loftY ht3 ht4 hh3 hh4)).sub
    (contDiff_bicubic k M)

/-- Joint `ContDiff ℝ k` smoothness inheritance for `blendingResidual`. -/
theorem contDiff_blendingResidual {k : WithTop ℕ∞} (M : Matrix (Fin 4) (Fin 4) ℝ)
    {t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ}
    (ht1 : ContDiff ℝ k t1) (ht2 : ContDiff ℝ k t2) (ht3 : ContDiff ℝ k t3) (ht4 : ContDiff ℝ k t4)
    (hh1 : ContDiff ℝ k h1) (hh2 : ContDiff ℝ k h2)
    (hh3 : ContDiff ℝ k h3) (hh4 : ContDiff ℝ k h4) :
    ContDiff ℝ k (Function.uncurry (blendingResidual M t1 t2 t3 t4 h1 h2 h3 h4)) := by
  have hEq : Function.uncurry (blendingResidual M t1 t2 t3 t4 h1 h2 h3 h4) = fun p : ℝ × ℝ ↦
      patch M t1 t2 t3 t4 h1 h2 h3 h4 p.1 p.2 - bicubic M p.1 p.2 := by
    ext ⟨x, y⟩; simp [patch_def]
  rw [hEq]
  exact (contDiff_patch M ht1 ht2 ht3 ht4 hh1 hh2 hh3 hh4).sub (contDiff_bicubic k M)

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

-- Positive non-polynomial tensor-sum witness: the smooth function
-- `u x y = x ^ 10 + y ^ 10 + x ^ 3 * Real.sin y + y ^ 3 * Real.cos x` is reproduced identically on
-- `ℝ × ℝ` by `patchOf`.
example (x y : ℝ) :
    patchOf (fun x y ↦ x ^ 10 + y ^ 10 + x ^ 3 * Real.sin y + y ^ 3 * Real.cos x) x y =
      x ^ 10 + y ^ 10 + x ^ 3 * Real.sin y + y ^ 3 * Real.cos x := by
  -- Step 1: Decompose `u` into two tensor-sum pieces `u1` and `u2`.
  let u1 : ℝ → ℝ → ℝ := fun x y ↦ x ^ 10 + Real.sin y * x ^ 3
  let u2 : ℝ → ℝ → ℝ := fun x y ↦ Real.cos x * y ^ 3 + y ^ 10
  have hu : (fun x y ↦ x ^ 10 + y ^ 10 + x ^ 3 * Real.sin y + y ^ 3 * Real.cos x) =
      fun x y ↦ u1 x y + u2 x y := by ext s t; simp only [u1, u2]; ring
  have hu1_poly : u1 = fun x y ↦ x ^ 10 * (1 : Polynomial ℝ).eval y +
      Real.sin y * (Polynomial.X ^ 3 : Polynomial ℝ).eval x := by ext s t; simp [u1]
  have hu2_poly : u2 = fun x y ↦ Real.cos x * (Polynomial.X ^ 3 : Polynomial ℝ).eval y +
      y ^ 10 * (1 : Polynomial ℝ).eval x := by ext s t; simp [u2]
  -- Step 2: Reproduce each tensor-sum piece by `patch_eq_tensor_cubic_sum`.
  have hu1_eq : patchOf u1 x y = u1 x y := by
    rw [hu1_poly]; exact patch_eq_tensor_cubic_sum (differentiableAt_pow 10)
      (differentiableAt_pow 10) Real.differentiableAt_sin Real.differentiableAt_sin
      (by simp) (by simp) x y
  have hu2_eq : patchOf u2 x y = u2 x y := by
    rw [hu2_poly]; exact patch_eq_tensor_cubic_sum Real.differentiableAt_cos
      Real.differentiableAt_cos (differentiableAt_pow 10) (differentiableAt_pow 10)
      (by simp) (by simp) x y
  -- Step 3: Compute `y`-derivatives along boundaries and combine via `patchOf_add_of_diff`.
  have hdy_u1 : ∀ b, (fun s ↦ deriv (fun t ↦ u1 s t) b) = fun s ↦ Real.cos b * s ^ 3 := by
    intro b; ext s
    have hd : HasDerivAt (fun t ↦ s ^ 10 + Real.sin t * s ^ 3) (0 + Real.cos b * s ^ 3) b :=
      (hasDerivAt_const b (s ^ 10)).add ((Real.hasDerivAt_sin b).mul_const (s ^ 3))
    rw [zero_add] at hd; exact hd.deriv
  have hdy_u2 : ∀ b, (fun s ↦ deriv (fun t ↦ u2 s t) b) =
      fun s ↦ Real.cos s * (3 * b ^ 2) + 10 * b ^ 9 := by
    intro b; ext s
    have hd : HasDerivAt (fun t ↦ Real.cos s * t ^ 3 + t ^ 10)
        (Real.cos s * (3 * b ^ 2) + 10 * b ^ 9) b := by
      convert ((hasDerivAt_pow 3 b).const_mul (Real.cos s)).add (hasDerivAt_pow 10 b) using 1
    exact hd.deriv
  rw [hu, patchOf_add_of_diff
    (fun _ ↦ ⟨by dsimp [u1]; fun_prop, by dsimp [u2]; fun_prop⟩)
    (fun _ ↦ ⟨by dsimp [u1]; fun_prop, by dsimp [u2]; fun_prop⟩)
    (fun _ ↦ ⟨by dsimp [u1]; fun_prop, by dsimp [u2]; fun_prop⟩)
    (fun _ ↦ ⟨by dsimp [u1]; fun_prop, by dsimp [u2]; fun_prop⟩)
    (fun a b _ _ ↦ ⟨by rw [hdy_u1 b]; fun_prop, by rw [hdy_u2 b]; fun_prop⟩) x y,
    hu1_eq, hu2_eq]
  simp only [u1, u2]; ring

/-- **Negative sharpness witness 1 (quartic tensor product)**: `u x y = x ^ 4 * y ^ 4` is NOT
reproduced by `patch` at `(1 / 2, 1 / 2)` (`patchOf` evaluates to `0 ≠ 1 / 256`). -/
theorem patch_pow_four_mul_pow_four_ne :
    patchOf (fun x y : ℝ ↦ x ^ 4 * y ^ 4) (1 / 2) (1 / 2) ≠
      (1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 4 := by
  have hd0 : deriv (fun s : ℝ ↦ s ^ 4) 0 = 0 := by simp
  have hd1 : deriv (fun s : ℝ ↦ s ^ 4) 1 = 4 := by simp
  have hval : patchOf (fun x y : ℝ ↦ x ^ 4 * y ^ 4) (1 / 2) (1 / 2) = 0 := by
    rw [patchOf_def, cornerMatrixOf_mul_eq_vecMulVec, patch_eq_booleanSum, bicubic_vecMulVec]
    have hdx0 : deriv (fun s : ℝ ↦ s ^ 4 * (1 / 2 : ℝ) ^ 4) 0 = 0 := by
      rw [deriv_mul_const_field, hd0, zero_mul]
    have hdx1 : deriv (fun s : ℝ ↦ s ^ 4 * (1 / 2 : ℝ) ^ 4) 1 = 4 * (1 / 2 : ℝ) ^ 4 := by
      rw [deriv_mul_const_field, hd1]
    have hdy0 : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) ^ 4 * t ^ 4) 0 = 0 := by
      rw [deriv_const_mul_field, hd0, mul_zero]
    have hdy1 : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) ^ 4 * t ^ 4) 1 = (1 / 2 : ℝ) ^ 4 * 4 := by
      rw [deriv_const_mul_field, hd1]
    simp only [loftX_def, loftY_def, hermiteInterp_def, hermiteH0_def, hermiteH1_def,
      hermiteG0_def, hermiteG1_def, hdx0, hdx1, hdy0, hdy1, hd0, hd1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  rw [hval]; norm_num

/-- **Negative sharpness witness 2 (incompatible corner derivatives)**: without
`CornerCompatible`, smooth boundary inputs can violate `HasDerivAt` normal derivative
interpolation at `x = 0`. -/
theorem exists_incompatible_corner_not_hasDerivAt :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (t1 t2 t3 t4 h1 h2 h3 h4 : ℝ → ℝ),
      ¬ CornerCompatible M t1 t2 t3 t4 h1 h2 h3 h4 ∧
      ¬ HasDerivAt (fun x ↦ patch M t1 t2 t3 t4 h1 h2 h3 h4 x 0) (h1 0) 0 := by
  refine ⟨0, 0, 0, id, 0, 0, 0, 0, 0, ?_, ?_⟩
  · intro hc; rcases hc with ⟨_, ⟨_, _, _, _, hdt30, _⟩, _⟩
    have h1 : (0 : ℝ) = 1 := by simpa using hdt30.unique (hasDerivAt_id (0 : ℝ))
    norm_num at h1
  · intro hd
    have hEq : (fun x ↦ patch 0 0 0 id 0 0 0 0 0 x 0) = id := by
      ext x; simp [patch_eq_booleanSum, loftX_def, loftY_def]
    rw [hEq] at hd
    have h1 : (0 : ℝ) = 1 := by simpa using hd.unique (hasDerivAt_id (0 : ℝ))
    norm_num at h1

end PaperLib.HermiteCoonsPatch
