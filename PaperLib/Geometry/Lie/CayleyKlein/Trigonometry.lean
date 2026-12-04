module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Generalized Cayley–Klein Trigonometric Functions and Planar Rotations

This module develops the power-series foundations, closed-form regime specializations, algebraic
addition laws, real-variable calculus, conic parameterization, and $2 \times 2$ planar rotation
groups of generalized real Cayley–Klein trigonometry parameterized by $k \in \mathbb{R}$:

- Entire power-series definitions `PaperLib.CayleyKlein.cosK`, `PaperLib.CayleyKlein.sinK`, and
  quotient `PaperLib.CayleyKlein.tanK`, with unconditional summability
  (`PaperLib.CayleyKlein.summable_cosKTerm`, `PaperLib.CayleyKlein.summable_sinKTerm`).
- Piecewise closed-form evaluations in the elliptic ($k > 0$), parabolic ($k = 0$), and hyperbolic
  ($k < 0$) regimes, specializations at $k \in \{1, 0, -1\}$ and $x = 0$, and rescaling covariance.
- Uniform quadratic identity $C(x; k)^2 + k S(x; k)^2 = 1$, parity, angle-addition and subtraction
  identities, and secant-tangent relation.
- Smooth derivatives of `PaperLib.CayleyKlein.cosK`, `PaperLib.CayleyKlein.sinK`, and
  `PaperLib.CayleyKlein.tanK`, strict monotonicity of `PaperLib.CayleyKlein.sinK`, positivity of
  `PaperLib.CayleyKlein.cosK` for $k \le 0$, and surjective parameterization of the conic
  $x^2 + k y^2 = 1$ (with $x > 0$ when $k \le 0$).
- Planar generalized rotation matrices `PaperLib.CayleyKlein.planarRot` on
  `Matrix (Fin 2) (Fin 2) ℝ` and their group homomorphism `PaperLib.CayleyKlein.planarRotSL` into
  $\mathrm{SL}_2(\mathbb{R})$, preserving the Cayley–Klein quadratic form $v_0^2 + k v_1^2$,
  together with regime-separation witnesses across $k \in \{1, 0, -1\}$.

## Main definitions

- `PaperLib.CayleyKlein.cosK`, `PaperLib.CayleyKlein.sinK`, `PaperLib.CayleyKlein.tanK`:
  generalized cosine, sine, and tangent power series with parameter $k \in \mathbb{R}$.
- `PaperLib.CayleyKlein.planarRot`: $2 \times 2$ planar Cayley–Klein rotation matrix.
- `PaperLib.CayleyKlein.planarRotSL`: group homomorphism from `Multiplicative ℝ` into
  `Matrix.SpecialLinearGroup (Fin 2) ℝ`.

## Main results

- `PaperLib.CayleyKlein.summable_cosKTerm`, `PaperLib.CayleyKlein.summable_sinKTerm`: global
  summability of the defining power series for all $k, x \in \mathbb{R}$.
- `PaperLib.CayleyKlein.cosK_of_pos`, `PaperLib.CayleyKlein.sinK_of_pos`,
  `PaperLib.CayleyKlein.cosK_zero_left`, `PaperLib.CayleyKlein.sinK_zero_left`,
  `PaperLib.CayleyKlein.cosK_of_neg`, `PaperLib.CayleyKlein.sinK_of_neg`: closed-form
  representations for $k > 0$, $k = 0$, and $k < 0$.
- `PaperLib.CayleyKlein.cosK_sq_add_mul_sinK_sq`, `PaperLib.CayleyKlein.cosK_add`,
  `PaperLib.CayleyKlein.sinK_add`, `PaperLib.CayleyKlein.cosK_sub`,
  `PaperLib.CayleyKlein.sinK_sub`, `PaperLib.CayleyKlein.one_add_mul_tanK_sq`: Pythagorean,
  addition/subtraction, and secant-tangent identities.
- `PaperLib.CayleyKlein.hasDerivAt_cosK`, `PaperLib.CayleyKlein.hasDerivAt_sinK`,
  `PaperLib.CayleyKlein.hasDerivAt_tanK`, `PaperLib.CayleyKlein.strictMono_sinK_of_nonpos`,
  `PaperLib.CayleyKlein.strictMonoOn_sinK_of_pos`,
  `PaperLib.CayleyKlein.exists_cosK_eq_and_sinK_eq`: derivatives, monotonicity, and conic
  parameterization.
- `PaperLib.CayleyKlein.planarRot_mul`, `PaperLib.CayleyKlein.det_planarRot`,
  `PaperLib.CayleyKlein.inv_planarRot`, `PaperLib.CayleyKlein.planarRot_preserves_quadForm`:
  $2 \times 2$ planar Cayley–Klein rotations and their quadratic-form invariance.

## References

- F. J. Herranz, R. Ortega, and M. Santander, *Trigonometry of spacetimes: a new self-dual approach
  to a curvature/signature (in)dependent trigonometry*, J. Phys. A: Math. Gen. **33** (2000),
  4525--4551, doi:10.1088/0305-4470/33/24/309.
- I. M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer-Verlag,
  New York, 1979, doi:10.1007/978-1-4612-6135-3.
- H. Struve and R. Struve, *Non-euclidean geometries: the Cayley-Klein approach*, J. Geom. **98**
  (2010), 151--170, doi:10.1007/s00022-010-0053-z.
- B. Rosenfeld, *Geometry of Lie Groups*, Springer, Dordrecht, 1997,
  doi:10.1007/978-1-4757-5325-7.
-/

public section

open scoped Matrix

namespace PaperLib.CayleyKlein

section PowerSeriesAndClosedForms

/-- Generalized Cayley–Klein cosine $C(x; k) = \sum_{n=0}^{\infty} (-k)^n \frac{x^{2n}}{(2n)!}$
for curvature-signature parameter $k \in \mathbb{R}$ and argument $x \in \mathbb{R}$. -/
noncomputable def cosK (k x : ℝ) : ℝ :=
  ∑' n : ℕ, (-k) ^ n * x ^ (2 * n) / (2 * n).factorial

/-- Generalized Cayley–Klein sine
$S(x; k) = \sum_{n=0}^{\infty} (-k)^n \frac{x^{2n+1}}{(2n+1)!}$ for curvature-signature parameter
$k \in \mathbb{R}$ and argument $x \in \mathbb{R}$. -/
noncomputable def sinK (k x : ℝ) : ℝ :=
  ∑' n : ℕ, (-k) ^ n * x ^ (2 * n + 1) / (2 * n + 1).factorial

/-- Generalized Cayley–Klein tangent $T(x; k) = S(x; k) / C(x; k)$. -/
noncomputable def tanK (k x : ℝ) : ℝ :=
  sinK k x / cosK k x

/-- Definitional power-series unfolding of `PaperLib.CayleyKlein.cosK`. -/
theorem cosK_def (k x : ℝ) :
    cosK k x = ∑' n : ℕ, (-k) ^ n * x ^ (2 * n) / (2 * n).factorial := by
  rfl

/-- Definitional power-series unfolding of `PaperLib.CayleyKlein.sinK`. -/
theorem sinK_def (k x : ℝ) :
    sinK k x = ∑' n : ℕ, (-k) ^ n * x ^ (2 * n + 1) / (2 * n + 1).factorial := by
  rfl

/-- Definitional quotient unfolding of `PaperLib.CayleyKlein.tanK`. -/
theorem tanK_def (k x : ℝ) : tanK k x = sinK k x / cosK k x := by
  rfl

private lemma hasSum_cosK_of_pos {k : ℝ} (hk : 0 < k) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (-k) ^ n * x ^ (2 * n) / (2 * n).factorial)
      (Real.cos (Real.sqrt k * x)) := by
  refine (Real.hasSum_cos (Real.sqrt k * x)).congr_fun fun n ↦ ?_
  simp_rw [mul_pow, pow_mul, Real.sq_sqrt hk.le]
  ring

private lemma hasSum_sinK_of_pos {k : ℝ} (hk : 0 < k) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (-k) ^ n * x ^ (2 * n + 1) / (2 * n + 1).factorial)
      (Real.sin (Real.sqrt k * x) / Real.sqrt k) := by
  have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  refine ((Real.hasSum_sin (Real.sqrt k * x)).div_const (Real.sqrt k)).congr_fun fun n ↦ ?_
  simp_rw [mul_pow, pow_succ, pow_mul, Real.sq_sqrt hk.le]
  field_simp [hs]
  rw [neg_eq_neg_one_mul k, mul_pow]
  ring

/-- Global summability of the `PaperLib.CayleyKlein.cosK` power series for all
$k, x \in \mathbb{R}$. -/
theorem summable_cosKTerm (k x : ℝ) :
    Summable fun n : ℕ ↦ (-k) ^ n * x ^ (2 * n) / (2 * n).factorial := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h := Real.hasSum_cosh (Real.sqrt (-k) * x)
    refine h.summable.congr fun n ↦ ?_
    simp_rw [mul_pow, pow_mul, Real.sq_sqrt (neg_pos.mpr hk).le]
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [zero_pow hn0]
  · exact (hasSum_cosK_of_pos hk x).summable

/-- Global summability of the `PaperLib.CayleyKlein.sinK` power series for all
$k, x \in \mathbb{R}$. -/
theorem summable_sinKTerm (k x : ℝ) :
    Summable fun n : ℕ ↦ (-k) ^ n * x ^ (2 * n + 1) / (2 * n + 1).factorial := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hs : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne'
    refine ((Real.hasSum_sinh (Real.sqrt (-k) * x)).div_const (Real.sqrt (-k))).summable.congr
      fun n ↦ ?_
    simp_rw [mul_pow, pow_succ, pow_mul, Real.sq_sqrt (neg_pos.mpr hk).le]
    field_simp [hs]
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [zero_pow hn0]
  · exact (hasSum_sinK_of_pos hk x).summable

/-- Closed-form evaluation of `PaperLib.CayleyKlein.cosK` in the elliptic regime $k > 0$. -/
theorem cosK_of_pos {k : ℝ} (hk : 0 < k) (x : ℝ) :
    cosK k x = Real.cos (Real.sqrt k * x) :=
  (hasSum_cosK_of_pos hk x).tsum_eq

/-- Closed-form evaluation of `PaperLib.CayleyKlein.sinK` in the elliptic regime $k > 0$. -/
theorem sinK_of_pos {k : ℝ} (hk : 0 < k) (x : ℝ) :
    sinK k x = Real.sin (Real.sqrt k * x) / Real.sqrt k :=
  (hasSum_sinK_of_pos hk x).tsum_eq

/-- Closed-form evaluation of `PaperLib.CayleyKlein.tanK` in the elliptic regime $k > 0$. -/
theorem tanK_of_pos {k : ℝ} (hk : 0 < k) (x : ℝ) :
    tanK k x = Real.tan (Real.sqrt k * x) / Real.sqrt k := by
  rw [tanK, sinK_of_pos hk, cosK_of_pos hk, Real.tan_eq_sin_div_cos, div_right_comm]

/-- Parabolic evaluation $C(x; 0) = 1$ at $k = 0$. -/
@[simp, grind =]
theorem cosK_zero_left (x : ℝ) : cosK 0 x = 1 := by
  rw [cosK, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Parabolic evaluation $S(x; 0) = x$ at $k = 0$. -/
@[simp, grind =]
theorem sinK_zero_left (x : ℝ) : sinK 0 x = x := by
  rw [sinK, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Parabolic evaluation $T(x; 0) = x$ at $k = 0$. -/
@[simp, grind =]
theorem tanK_zero_left (x : ℝ) : tanK 0 x = x := by
  simp [tanK]

/-- Closed-form evaluation of `PaperLib.CayleyKlein.cosK` in the hyperbolic regime $k < 0$. -/
theorem cosK_of_neg {k : ℝ} (hk : k < 0) (x : ℝ) :
    cosK k x = Real.cosh (Real.sqrt (-k) * x) := by
  have h : HasSum (fun n : ℕ ↦ (-k) ^ n * x ^ (2 * n) / (2 * n).factorial)
      (Real.cosh (Real.sqrt (-k) * x)) := by
    refine (Real.hasSum_cosh (Real.sqrt (-k) * x)).congr_fun fun n ↦ ?_
    simp_rw [mul_pow, pow_mul, Real.sq_sqrt (neg_pos.mpr hk).le]
  exact h.tsum_eq

/-- Closed-form evaluation of `PaperLib.CayleyKlein.sinK` in the hyperbolic regime $k < 0$. -/
theorem sinK_of_neg {k : ℝ} (hk : k < 0) (x : ℝ) :
    sinK k x = Real.sinh (Real.sqrt (-k) * x) / Real.sqrt (-k) := by
  have hs : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne'
  have h : HasSum (fun n : ℕ ↦ (-k) ^ n * x ^ (2 * n + 1) / (2 * n + 1).factorial)
      (Real.sinh (Real.sqrt (-k) * x) / Real.sqrt (-k)) := by
    refine ((Real.hasSum_sinh (Real.sqrt (-k) * x)).div_const (Real.sqrt (-k))).congr_fun
      fun n ↦ ?_
    simp_rw [mul_pow, pow_succ, pow_mul, Real.sq_sqrt (neg_pos.mpr hk).le]
    field_simp [hs]
  exact h.tsum_eq

/-- Closed-form evaluation of `PaperLib.CayleyKlein.tanK` in the hyperbolic regime $k < 0$. -/
theorem tanK_of_neg {k : ℝ} (hk : k < 0) (x : ℝ) :
    tanK k x = Real.tanh (Real.sqrt (-k) * x) / Real.sqrt (-k) := by
  rw [tanK, sinK_of_neg hk, cosK_of_neg hk, Real.tanh_eq_sinh_div_cosh, div_right_comm]

/-- Specialization of `PaperLib.CayleyKlein.cosK` to circular cosine at $k = 1$. -/
@[simp, grind =]
theorem cosK_one_left (x : ℝ) : cosK 1 x = Real.cos x := by
  simp [cosK_of_pos zero_lt_one]

/-- Specialization of `PaperLib.CayleyKlein.sinK` to circular sine at $k = 1$. -/
@[simp, grind =]
theorem sinK_one_left (x : ℝ) : sinK 1 x = Real.sin x := by
  simp [sinK_of_pos zero_lt_one]

/-- Specialization of `PaperLib.CayleyKlein.tanK` to circular tangent at $k = 1$. -/
@[simp, grind =]
theorem tanK_one_left (x : ℝ) : tanK 1 x = Real.tan x := by
  simp [tanK, Real.tan_eq_sin_div_cos]

/-- Specialization of `PaperLib.CayleyKlein.cosK` to hyperbolic cosine at $k = -1$. -/
@[simp, grind =]
theorem cosK_neg_one_left (x : ℝ) : cosK (-1) x = Real.cosh x := by
  simp [cosK_of_neg neg_one_lt_zero]

/-- Specialization of `PaperLib.CayleyKlein.sinK` to hyperbolic sine at $k = -1$. -/
@[simp, grind =]
theorem sinK_neg_one_left (x : ℝ) : sinK (-1) x = Real.sinh x := by
  simp [sinK_of_neg neg_one_lt_zero]

/-- Specialization of `PaperLib.CayleyKlein.tanK` to hyperbolic tangent at $k = -1$. -/
@[simp, grind =]
theorem tanK_neg_one_left (x : ℝ) : tanK (-1) x = Real.tanh x := by
  simp [tanK, Real.tanh_eq_sinh_div_cosh]

/-- Evaluation $C(0; k) = 1$ at argument $x = 0$. -/
@[simp, grind =]
theorem cosK_zero_right (k : ℝ) : cosK k 0 = 1 := by
  rw [cosK, tsum_eq_single 0]
  · simp
  · intro n hn
    have h2n : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
    simp [zero_pow h2n]

/-- Evaluation $S(0; k) = 0$ at argument $x = 0$. -/
@[simp, grind =]
theorem sinK_zero_right (k : ℝ) : sinK k 0 = 0 := by
  simp [sinK]

/-- Evaluation $T(0; k) = 0$ at argument $x = 0$. -/
@[simp, grind =]
theorem tanK_zero_right (k : ℝ) : tanK k 0 = 0 := by
  simp [tanK]

/-- Multiplicative scale covariance $C(r x; k) = C(x; k r^2)$ for all $k, r, x \in \mathbb{R}$. -/
theorem cosK_mul_right (k r x : ℝ) : cosK k (r * x) = cosK (k * r ^ 2) x := by
  simp only [cosK]
  congr 1
  ext n
  ring

/-- Multiplicative scale covariance $S(r x; k) = r S(x; k r^2)$ for all $k, r, x \in \mathbb{R}$. -/
theorem sinK_mul_right (k r x : ℝ) : sinK k (r * x) = r * sinK (k * r ^ 2) x := by
  rw [sinK, sinK, ← tsum_mul_left]
  congr 1
  ext n
  ring

/-- Division scale covariance $C(x / r; k) = C(x; k / r^2)$ for all $k, r, x \in \mathbb{R}$. -/
theorem cosK_div_right (k r x : ℝ) : cosK k (x / r) = cosK (k / r ^ 2) x := by
  rw [div_eq_inv_mul, cosK_mul_right, div_eq_mul_inv, inv_pow]

/-- Division scale covariance $S(x / r; k) = S(x; k / r^2) / r$ for all $k, r, x \in \mathbb{R}$. -/
theorem sinK_div_right (k r x : ℝ) : sinK k (x / r) = sinK (k / r ^ 2) x / r := by
  rw [div_eq_inv_mul x r, sinK_mul_right, inv_pow, ← div_eq_mul_inv, div_eq_inv_mul _ r]

/-- Division scale covariance $T(x / r; k) = T(x; k / r^2) / r$ for all $k, r, x \in \mathbb{R}$. -/
theorem tanK_div_right (k r x : ℝ) : tanK k (x / r) = tanK (k / r ^ 2) x / r := by
  rw [tanK, tanK, div_eq_inv_mul x r, sinK_mul_right, cosK_mul_right, inv_pow, ← div_eq_mul_inv,
    mul_div_assoc, div_eq_inv_mul _ r]

end PowerSeriesAndClosedForms

section AlgebraicIdentities

/-- Even parity $C(-x; k) = C(x; k)$ of generalized cosine. -/
@[simp, grind =]
theorem cosK_neg (k x : ℝ) : cosK k (-x) = cosK k x := by
  simp only [cosK, pow_mul, neg_sq]

/-- Odd parity $S(-x; k) = -S(x; k)$ of generalized sine. -/
@[simp, grind =]
theorem sinK_neg (k x : ℝ) : sinK k (-x) = -sinK k x := by
  rw [sinK, sinK, ← tsum_neg]
  congr 1
  ext n
  rw [pow_succ, pow_mul, neg_sq]
  ring

/-- Odd parity $T(-x; k) = -T(x; k)$ of generalized tangent. -/
@[simp, grind =]
theorem tanK_neg (k x : ℝ) : tanK k (-x) = -tanK k x := by
  simp [tanK, neg_div]

/-- Fundamental Cayley–Klein Pythagorean identity $C(x; k)^2 + k S(x; k)^2 = 1$. -/
theorem cosK_sq_add_mul_sinK_sq (k x : ℝ) : cosK k x ^ 2 + k * sinK k x ^ 2 = 1 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk0 : k ≠ 0 := hk.ne
    rw [cosK_of_neg hk, sinK_of_neg hk, div_pow, Real.sq_sqrt (neg_pos.mpr hk).le,
      div_neg, mul_neg, mul_div_cancel₀ _ hk0, ← sub_eq_add_neg]
    exact Real.cosh_sq_sub_sinh_sq (Real.sqrt (-k) * x)
  · simp
  · have hk0 : k ≠ 0 := hk.ne'
    rw [cosK_of_pos hk, sinK_of_pos hk, div_pow, Real.sq_sqrt hk.le, mul_div_cancel₀ _ hk0]
    exact Real.cos_sq_add_sin_sq (Real.sqrt k * x)

/-- Angle-addition identity for generalized cosine:
$C(x + y; k) = C(x; k) C(y; k) - k S(x; k) S(y; k)$. -/
theorem cosK_add (k x y : ℝ) :
    cosK k (x + y) = cosK k x * cosK k y - k * sinK k x * sinK k y := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hs : Real.sqrt (-k) ^ 2 = -k := Real.sq_sqrt (neg_pos.mpr hk).le
    rw [cosK_of_neg hk, cosK_of_neg hk, cosK_of_neg hk, sinK_of_neg hk, sinK_of_neg hk,
      mul_add, Real.cosh_add]
    field_simp [(Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne']
    linear_combination Real.sinh (Real.sqrt (-k) * x) * Real.sinh (Real.sqrt (-k) * y) * hs
  · simp
  · have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    rw [cosK_of_pos hk, cosK_of_pos hk, cosK_of_pos hk, sinK_of_pos hk, sinK_of_pos hk,
      mul_add, Real.cos_add]
    field_simp [(Real.sqrt_pos.mpr hk).ne']
    linear_combination -Real.sin (Real.sqrt k * x) * Real.sin (Real.sqrt k * y) * hs

/-- Angle-addition identity for generalized sine:
$S(x + y; k) = S(x; k) C(y; k) + C(x; k) S(y; k)$. -/
theorem sinK_add (k x y : ℝ) :
    sinK k (x + y) = sinK k x * cosK k y + cosK k x * sinK k y := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [sinK_of_neg hk, sinK_of_neg hk, sinK_of_neg hk, cosK_of_neg hk, cosK_of_neg hk,
      mul_add, Real.sinh_add]
    ring
  · simp
  · rw [sinK_of_pos hk, sinK_of_pos hk, sinK_of_pos hk, cosK_of_pos hk, cosK_of_pos hk,
      mul_add, Real.sin_add]
    ring

/-- Angle-subtraction identity for generalized cosine:
$C(x - y; k) = C(x; k) C(y; k) + k S(x; k) S(y; k)$. -/
theorem cosK_sub (k x y : ℝ) :
    cosK k (x - y) = cosK k x * cosK k y + k * sinK k x * sinK k y := by
  rw [sub_eq_add_neg, cosK_add, cosK_neg, sinK_neg]
  ring

/-- Angle-subtraction identity for generalized sine:
$S(x - y; k) = S(x; k) C(y; k) - C(x; k) S(y; k)$. -/
theorem sinK_sub (k x y : ℝ) :
    sinK k (x - y) = sinK k x * cosK k y - cosK k x * sinK k y := by
  rw [sub_eq_add_neg, sinK_add, cosK_neg, sinK_neg]
  ring

/-- Clearing denominators in $T(x; k)^2 C(x; k)^2 = S(x; k)^2$ when $C(x; k) \neq 0$. -/
theorem tanK_sq_mul_cosK_sq {k x : ℝ} (h : cosK k x ≠ 0) :
    tanK k x ^ 2 * cosK k x ^ 2 = sinK k x ^ 2 := by
  rw [tanK, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h)]

/-- Generalized secant-tangent identity $1 + k T(x; k)^2 = 1 / C(x; k)^2$ when $C(x; k) \neq 0$. -/
theorem one_add_mul_tanK_sq {k x : ℝ} (h : cosK k x ≠ 0) :
    1 + k * tanK k x ^ 2 = 1 / cosK k x ^ 2 := by
  have hsq : cosK k x ^ 2 ≠ 0 := pow_ne_zero 2 h
  rw [tanK, div_pow]
  field_simp [hsq]
  exact cosK_sq_add_mul_sinK_sq k x

end AlgebraicIdentities

section CalculusAndParameterization

/-- Derivative of generalized cosine: $\frac{d}{dx} C(x; k) = -k S(x; k)$. -/
theorem hasDerivAt_cosK (k x : ℝ) : HasDerivAt (cosK k) (-k * sinK k x) x := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hfun : cosK k = fun y ↦ Real.cosh (Real.sqrt (-k) * y) := funext (cosK_of_neg hk)
    have hs : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne'
    have hsq : Real.sqrt (-k) ^ 2 = -k := Real.sq_sqrt (neg_pos.mpr hk).le
    rw [hfun, sinK_of_neg hk]
    have hd := ((hasDerivAt_id' x).const_mul (Real.sqrt (-k))).cosh
    refine hd.congr_deriv ?_
    field_simp [hs]
    linear_combination Real.sinh (Real.sqrt (-k) * x) * hsq
  · have hfun : cosK 0 = fun _ ↦ (1 : ℝ) := funext cosK_zero_left
    rw [hfun]
    simpa using hasDerivAt_const x (1 : ℝ)
  · have hfun : cosK k = fun y ↦ Real.cos (Real.sqrt k * y) := funext (cosK_of_pos hk)
    have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    rw [hfun, sinK_of_pos hk]
    have hd := ((hasDerivAt_id' x).const_mul (Real.sqrt k)).cos
    refine hd.congr_deriv ?_
    field_simp [hs]
    linear_combination -Real.sin (Real.sqrt k * x) * hsq

/-- Derivative of generalized sine: $\frac{d}{dx} S(x; k) = C(x; k)$. -/
theorem hasDerivAt_sinK (k x : ℝ) : HasDerivAt (sinK k) (cosK k x) x := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hfun : sinK k = fun y ↦ Real.sinh (Real.sqrt (-k) * y) / Real.sqrt (-k) :=
      funext (sinK_of_neg hk)
    have hs : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne'
    rw [hfun, cosK_of_neg hk]
    have hd := (((hasDerivAt_id' x).const_mul (Real.sqrt (-k))).sinh).div_const (Real.sqrt (-k))
    refine hd.congr_deriv ?_
    field_simp [hs]
  · have hfun : sinK 0 = fun y ↦ y := funext sinK_zero_left
    rw [hfun, cosK_zero_left]
    exact hasDerivAt_id' x
  · have hfun : sinK k = fun y ↦ Real.sin (Real.sqrt k * y) / Real.sqrt k :=
      funext (sinK_of_pos hk)
    have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    rw [hfun, cosK_of_pos hk]
    have hd := (((hasDerivAt_id' x).const_mul (Real.sqrt k)).sin).div_const (Real.sqrt k)
    refine hd.congr_deriv ?_
    field_simp [hs]

/-- Derivative of generalized tangent: $\frac{d}{dx} T(x; k) = 1 / C(x; k)^2$ when
$C(x; k) \neq 0$. -/
theorem hasDerivAt_tanK {k x : ℝ} (h : cosK k x ≠ 0) :
    HasDerivAt (tanK k) (1 / cosK k x ^ 2) x := by
  have hd := (hasDerivAt_sinK k x).div (hasDerivAt_cosK k x) h
  refine hd.congr_deriv ?_
  have hpyth := cosK_sq_add_mul_sinK_sq k x
  congr 1
  linarith

/-- Global differentiability of $x \mapsto C(x; k)$. -/
theorem differentiable_cosK (k : ℝ) : Differentiable ℝ (cosK k) :=
  fun x ↦ (hasDerivAt_cosK k x).differentiableAt

/-- Global differentiability of $x \mapsto S(x; k)$. -/
theorem differentiable_sinK (k : ℝ) : Differentiable ℝ (sinK k) :=
  fun x ↦ (hasDerivAt_sinK k x).differentiableAt

/-- Evaluation of `deriv (cosK k)`. -/
@[simp, grind =]
theorem deriv_cosK (k x : ℝ) : deriv (cosK k) x = -k * sinK k x :=
  (hasDerivAt_cosK k x).deriv

/-- Evaluation of `deriv (sinK k)`. -/
@[simp, grind =]
theorem deriv_sinK (k x : ℝ) : deriv (sinK k) x = cosK k x :=
  (hasDerivAt_sinK k x).deriv

/-- Evaluation of `deriv (tanK k)` when $C(x; k) \neq 0$. -/
theorem deriv_tanK {k x : ℝ} (h : cosK k x ≠ 0) : deriv (tanK k) x = 1 / cosK k x ^ 2 :=
  (hasDerivAt_tanK h).deriv

/-- Continuity of $x \mapsto C(x; k)$ on $\mathbb{R}$. -/
theorem continuous_cosK (k : ℝ) : Continuous (cosK k) :=
  (differentiable_cosK k).continuous

/-- Continuity of $x \mapsto S(x; k)$ on $\mathbb{R}$. -/
theorem continuous_sinK (k : ℝ) : Continuous (sinK k) :=
  (differentiable_sinK k).continuous

/-- Lower bound $1 \le C(x; k)$ in the nonpositive regime $k \le 0$. -/
theorem one_le_cosK_of_nonpos {k : ℝ} (hk : k ≤ 0) (x : ℝ) : 1 ≤ cosK k x := by
  rcases hk.lt_or_eq with hklt | rfl
  · rw [cosK_of_neg hklt]
    exact Real.one_le_cosh (Real.sqrt (-k) * x)
  · simp

/-- Strict positivity $0 < C(x; k)$ in the nonpositive regime $k \le 0$. -/
theorem cosK_pos_of_nonpos {k : ℝ} (hk : k ≤ 0) (x : ℝ) : 0 < cosK k x :=
  zero_lt_one.trans_le (one_le_cosK_of_nonpos hk x)

/-- Global strict monotonicity of $x \mapsto S(x; k)$ when $k \le 0$. -/
theorem strictMono_sinK_of_nonpos {k : ℝ} (hk : k ≤ 0) : StrictMono (sinK k) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [deriv_sinK]
  exact cosK_pos_of_nonpos hk x

/-- Strict monotonicity of $x \mapsto S(x; k)$ on
$[-\frac{\pi}{2\sqrt{k}}, \frac{\pi}{2\sqrt{k}}]$ in the elliptic regime $k > 0$. -/
theorem strictMonoOn_sinK_of_pos {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (sinK k)
      (Set.Icc (-(Real.pi / (2 * Real.sqrt k))) (Real.pi / (2 * Real.sqrt k))) := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  intro x hx y hy hxy
  rw [sinK_of_pos hk, sinK_of_pos hk]
  refine div_lt_div_of_pos_right ?_ hs
  refine Real.strictMonoOn_sin ?_ ?_ (mul_lt_mul_of_pos_left hxy hs)
  · constructor
    · have h1 := mul_le_mul_of_nonneg_left hx.1 hs.le
      have h2 : Real.sqrt k * -(Real.pi / (2 * Real.sqrt k)) = -(Real.pi / 2) := by
        field_simp [hs.ne']
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hx.2 hs.le
      have h2 : Real.sqrt k * (Real.pi / (2 * Real.sqrt k)) = Real.pi / 2 := by
        field_simp [hs.ne']
      linarith
  · constructor
    · have h1 := mul_le_mul_of_nonneg_left hy.1 hs.le
      have h2 : Real.sqrt k * -(Real.pi / (2 * Real.sqrt k)) = -(Real.pi / 2) := by
        field_simp [hs.ne']
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hy.2 hs.le
      have h2 : Real.sqrt k * (Real.pi / (2 * Real.sqrt k)) = Real.pi / 2 := by
        field_simp [hs.ne']
      linarith

/-- Conic parameterization: every point $(x, y) \in \mathbb{R}^2$ on $x^2 + k y^2 = 1$ (with
$x > 0$ when $k \le 0$) is realized as $(C(a; k), S(a; k))$ for some $a \in \mathbb{R}$. -/
theorem exists_cosK_eq_and_sinK_eq {k x y : ℝ} (hxy : x ^ 2 + k * y ^ 2 = 1)
    (hx : k ≤ 0 → 0 < x) : ∃ a : ℝ, cosK k a = x ∧ sinK k a = y := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hxpos : 0 < x := hx hk.le
    set s := Real.sqrt (-k)
    have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hk)
    have hssq : s ^ 2 = -k := Real.sq_sqrt (neg_pos.mpr hk).le
    have hhyp : x ^ 2 - (s * y) ^ 2 = 1 := by
      calc
        x ^ 2 - (s * y) ^ 2 = x ^ 2 - s ^ 2 * y ^ 2 := by ring
        _ = x ^ 2 + k * y ^ 2 := by rw [hssq]; ring
        _ = 1 := hxy
    have hu_pos : 0 < x + s * y := by
      by_contra hle
      push Not at hle
      have hsq_le : x ^ 2 ≤ (s * y) ^ 2 := by
        nlinarith [hxpos, hle]
      linarith
    have hu_mul : (x + s * y) * (x - s * y) = 1 := by linear_combination hhyp
    refine ⟨Real.log (x + s * y) / s, ?_, ?_⟩
    · rw [cosK_of_neg hk, mul_div_cancel₀ _ hs.ne', Real.cosh_eq, Real.exp_neg,
        Real.exp_log hu_pos]
      have hinv : (x + s * y)⁻¹ = x - s * y := eq_inv_of_mul_eq_one_right hu_mul |>.symm
      rw [hinv]
      ring
    · rw [sinK_of_neg hk]
      change Real.sinh (s * (Real.log (x + s * y) / s)) / s = y
      rw [mul_div_cancel₀ _ hs.ne', Real.sinh_eq, Real.exp_neg, Real.exp_log hu_pos]
      have hinv : (x + s * y)⁻¹ = x - s * y := eq_inv_of_mul_eq_one_right hu_mul |>.symm
      rw [hinv]
      field_simp [hs.ne']
      ring
  · have hxpos : 0 < x := hx le_rfl
    have hx1 : x = 1 := by nlinarith
    exact ⟨y, by simp [hx1], by simp⟩
  · set s := Real.sqrt k
    have hs : 0 < s := Real.sqrt_pos.mpr hk
    have hssq : s ^ 2 = k := Real.sq_sqrt hk.le
    have hcirc : x ^ 2 + (s * y) ^ 2 = 1 := by
      calc
        x ^ 2 + (s * y) ^ 2 = x ^ 2 + s ^ 2 * y ^ 2 := by ring
        _ = x ^ 2 + k * y ^ 2 := by rw [hssq]
        _ = 1 := hxy
    have hx_le : x ≤ 1 := by nlinarith [sq_nonneg (s * y), sq_nonneg (x - 1)]
    have hx_ge : -1 ≤ x := by nlinarith [sq_nonneg (s * y), sq_nonneg (x + 1)]
    have hsin_sq : Real.sqrt (1 - x ^ 2) = |s * y| := by
      have h1 : 1 - x ^ 2 = (s * y) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (s * y) with hsy | hsy
    · refine ⟨Real.arccos x / s, ?_, ?_⟩
      · rw [cosK_of_pos hk, mul_div_cancel₀ _ hs.ne', Real.cos_arccos hx_ge hx_le]
      · rw [sinK_of_pos hk, mul_div_cancel₀ _ hs.ne', Real.sin_arccos, hsin_sq,
          abs_of_nonneg hsy, mul_div_cancel_left₀ _ hs.ne']
    · refine ⟨-Real.arccos x / s, ?_, ?_⟩
      · rw [cosK_of_pos hk, mul_div_cancel₀ _ hs.ne', Real.cos_neg, Real.cos_arccos hx_ge hx_le]
      · rw [sinK_of_pos hk, mul_div_cancel₀ _ hs.ne', Real.sin_neg, Real.sin_arccos, hsin_sq,
          abs_of_neg hsy]
        field_simp [hs.ne']
        ring

end CalculusAndParameterization

section PlanarRotations

/-- Planar Cayley–Klein rotation matrix $\mathfrak{R}(\varphi; k) =
\begin{pmatrix} C(\varphi; k) & -k S(\varphi; k) \\ S(\varphi; k) & C(\varphi; k) \end{pmatrix}$
on $\mathbb{R}^2$. -/
noncomputable def planarRot (k φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => cosK k φ
    | ⟨0, _⟩, ⟨1, _⟩ => -k * sinK k φ
    | ⟨1, _⟩, ⟨0, _⟩ => sinK k φ
    | ⟨1, _⟩, ⟨1, _⟩ => cosK k φ

/-- Definitional unfolding of `PaperLib.CayleyKlein.planarRot`. -/
theorem planarRot_def (k φ : ℝ) :
    planarRot k φ = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => cosK k φ
      | ⟨0, _⟩, ⟨1, _⟩ => -k * sinK k φ
      | ⟨1, _⟩, ⟨0, _⟩ => sinK k φ
      | ⟨1, _⟩, ⟨1, _⟩ => cosK k φ := by
  rfl

@[simp, grind =]
theorem planarRot_apply_zero_zero (k φ : ℝ) : planarRot k φ 0 0 = cosK k φ := by
  rfl

@[simp, grind =]
theorem planarRot_apply_zero_one (k φ : ℝ) : planarRot k φ 0 1 = -k * sinK k φ := by
  rfl

@[simp, grind =]
theorem planarRot_apply_one_zero (k φ : ℝ) : planarRot k φ 1 0 = sinK k φ := by
  rfl

@[simp, grind =]
theorem planarRot_apply_one_one (k φ : ℝ) : planarRot k φ 1 1 = cosK k φ := by
  rfl

/-- At $\varphi = 0$, the planar Cayley–Klein rotation is the $2 \times 2$ identity matrix. -/
@[simp, grind =]
theorem planarRot_zero (k : ℝ) : planarRot k 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Composition law $\mathfrak{R}(\varphi; k) \mathfrak{R}(\psi; k) =
\mathfrak{R}(\varphi + \psi; k)$ for planar Cayley–Klein rotations. -/
theorem planarRot_mul (k φ ψ : ℝ) :
    planarRot k φ * planarRot k ψ = planarRot k (φ + ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      planarRot_apply_zero_zero, planarRot_apply_zero_one, planarRot_apply_one_zero,
      planarRot_apply_one_one, cosK_add, sinK_add] <;>
    ring

/-- Commutativity of planar Cayley–Klein rotations with the same parameter $k$. -/
theorem planarRot_comm (k φ ψ : ℝ) : Commute (planarRot k φ) (planarRot k ψ) := by
  rw [Commute, SemiconjBy, planarRot_mul, planarRot_mul, add_comm]

/-- Every planar Cayley–Klein rotation matrix has determinant $1$. -/
@[simp, grind =]
theorem det_planarRot (k φ : ℝ) : (planarRot k φ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [planarRot_apply_zero_zero, planarRot_apply_one_one, planarRot_apply_zero_one,
    planarRot_apply_one_zero]
  linarith [cosK_sq_add_mul_sinK_sq k φ]

/-- Every planar Cayley–Klein rotation matrix is invertible in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isUnit_planarRot (k φ : ℝ) : IsUnit (planarRot k φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_planarRot]
  exact isUnit_one

/-- The inverse of $\mathfrak{R}(\varphi; k)$ is $\mathfrak{R}(-\varphi; k)$. -/
@[simp, grind =]
theorem inv_planarRot (k φ : ℝ) : (planarRot k φ)⁻¹ = planarRot k (-φ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [planarRot_mul, add_neg_cancel, planarRot_zero]

/-- Bundled one-parameter group homomorphism from $(\mathbb{R}, +)$ (via `Multiplicative ℝ`) into
$\mathrm{SL}_2(\mathbb{R})$ sending $\varphi$ to $\mathfrak{R}(\varphi; k)$. -/
noncomputable def planarRotSL (k : ℝ) :
    Multiplicative ℝ →* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun φ := ⟨planarRot k φ.toAdd, det_planarRot k φ.toAdd⟩
  map_one' := Subtype.ext (planarRot_zero k)
  map_mul' φ ψ := Subtype.ext (planarRot_mul k φ.toAdd ψ.toAdd).symm

/-- Definitional unfolding of `PaperLib.CayleyKlein.planarRotSL`. -/
theorem planarRotSL_def (k : ℝ) (φ : Multiplicative ℝ) :
    planarRotSL k φ = ⟨planarRot k φ.toAdd, det_planarRot k φ.toAdd⟩ := by
  rfl

@[simp, grind =]
theorem coe_planarRotSL (k : ℝ) (φ : Multiplicative ℝ) :
    (planarRotSL k φ : Matrix (Fin 2) (Fin 2) ℝ) = planarRot k φ.toAdd := by
  rfl

@[simp, grind =]
theorem planarRot_mulVec_zero (k φ : ℝ) (v : Fin 2 → ℝ) :
    (planarRot k φ *ᵥ v) 0 = cosK k φ * v 0 - k * sinK k φ * v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, planarRot_apply_zero_zero,
    planarRot_apply_zero_one]
  ring

@[simp, grind =]
theorem planarRot_mulVec_one (k φ : ℝ) (v : Fin 2 → ℝ) :
    (planarRot k φ *ᵥ v) 1 = sinK k φ * v 0 + cosK k φ * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Planar Cayley–Klein rotations preserve the symmetric bilinear form
$u_0 v_0 + k u_1 v_1$ on $\mathbb{R}^2$. -/
theorem planarRot_preserves_bilinForm (k φ : ℝ) (u v : Fin 2 → ℝ) :
    (planarRot k φ *ᵥ u) 0 * (planarRot k φ *ᵥ v) 0 +
        k * ((planarRot k φ *ᵥ u) 1 * (planarRot k φ *ᵥ v) 1) =
      u 0 * v 0 + k * (u 1 * v 1) := by
  rw [planarRot_mulVec_zero, planarRot_mulVec_zero, planarRot_mulVec_one, planarRot_mulVec_one]
  linear_combination (u 0 * v 0 + k * (u 1 * v 1)) * cosK_sq_add_mul_sinK_sq k φ

/-- Planar Cayley–Klein rotations preserve the quadratic form $v_0^2 + k v_1^2$ on
$\mathbb{R}^2$. -/
theorem planarRot_preserves_quadForm (k φ : ℝ) (v : Fin 2 → ℝ) :
    (planarRot k φ *ᵥ v) 0 ^ 2 + k * (planarRot k φ *ᵥ v) 1 ^ 2 = v 0 ^ 2 + k * v 1 ^ 2 := by
  simpa only [sq] using planarRot_preserves_bilinForm k φ v v

/-- Orbit of the base vector $(1, 0)$ under `PaperLib.CayleyKlein.planarRot`. -/
@[simp, grind =]
theorem planarRot_mulVec_e₀ (k φ : ℝ) :
    planarRot k φ *ᵥ ![1, 0] = ![cosK k φ, sinK k φ] := by
  ext i
  fin_cases i <;> simp

/-- Parabolic regime witness ($k = 0$): every Galilean planar rotation fixes the isotropic basis
vector $(0, 1)$ pointwise. -/
theorem planarRot_zero_left_fixes_e₁ (φ : ℝ) :
    planarRot 0 φ *ᵥ ![0, 1] = ![0, 1] := by
  ext i
  fin_cases i <;> simp

/-- Elliptic regime separation witness ($k = 1$): the quarter-turn planar rotation moves $(0, 1)$
to $(-1, 0) \neq (0, 1)$. -/
theorem planarRot_one_pi_div_two_e₁_ne :
    planarRot 1 (Real.pi / 2) *ᵥ ![0, 1] ≠ ![0, 1] := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Hyperbolic regime separation witness ($k = -1$): no nontrivial Lorentz boost fixes $(0, 1)$. -/
theorem planarRot_neg_one_e₁_ne {φ : ℝ} (hφ : φ ≠ 0) :
    planarRot (-1) φ *ᵥ ![0, 1] ≠ ![0, 1] := by
  intro h
  have h0 : sinK (-1) φ = 0 := by
    have hc := congrFun h 0
    simp only [planarRot_mulVec_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    linarith
  have hmono := strictMono_sinK_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
  exact hφ (hmono.injective (h0.trans (sinK_zero_right (-1)).symm))

/-- Hyperbolic null-cone eigenvector witness ($k = -1$): the null vector $(1, 1)$ is scaled by
$e^{\varphi}$ under $\mathfrak{R}(\varphi; -1)$. -/
theorem planarRot_neg_one_nullVec (φ : ℝ) :
    planarRot (-1) φ *ᵥ ![1, 1] = Real.exp φ • ![1, 1] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, planarRot_mulVec_zero, cosK_neg_one_left,
      sinK_neg_one_left, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      Real.cosh_eq, Real.sinh_eq]
    ring
  · simp only [Fin.mk_one, Fin.isValue, planarRot_mulVec_one, cosK_neg_one_left,
      sinK_neg_one_left, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      Real.cosh_eq, Real.sinh_eq]
    ring

end PlanarRotations

end PaperLib.CayleyKlein
