module

public import PaperLib.Analysis.SpecialFunctions.BesselProduct

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Entire Normalized Bessel Functions `A_ν` and `B_ν`

Complex and real entire normalized Bessel functions `PaperLib.Complex.besselA`,
`PaperLib.Complex.besselB`, `PaperLib.Real.besselA`, and `PaperLib.Real.besselB` built from
`Complex.besselJNormalized`, together with their basic analytic, differential, canonical-product,
and exponential-type properties:

1. **Definitions, parity, special values, and `besselJ` compatibility**:
   `A_ν(z) = F_ν(z^2)` and `B_ν(z) = z / (2 (ν + 1)) * F_{ν + 1}(z^2)`, real counterparts
   `PaperLib.Real.besselA` and `PaperLib.Real.besselB`, even/odd parity, values at `0` and
   `ν = -1/2`, Schwarz reflection, power series, and compatibility with `Complex.besselJ` and
   `Real.besselJ` on `Complex.slitPlane` and `(0, ∞)`.
2. **Entirety, derivative relations, and second-order ODEs**: global complex analyticity and
   differentiability, real `C^∞` smoothness, first-derivative relation `A_ν'(z) = -B_ν(z)`,
   second-order differential equations for `A_ν` and `B_ν`, and second-derivative `besselJ`
   expression on `Complex.slitPlane` / `(0, ∞)`.
3. **Canonical Hadamard products, zero sets, and simplicity**: `PaperLib.Complex.besselA_eq_tprod`
   and `PaperLib.Complex.besselB_eq_tprod` with exact leading `z / (2 (ν + 1))`, complete
   characterization of complex and real zeros for `ν > -1`, and nonvanishing of first derivatives
   at all zeros.
4. **Complex Poisson integral, shift identity, and exponential-type bounds**: complex Poisson
   integral representation of `A_ν(z)` for `ν > -1 / 2` (extending
   `Real.besselJ_eq_poisson_integral` by analytic continuation), the shift identity relating `A_ν`
   to `A_{ν + 1}` and `A_{ν + 2}`, the sharp strip-growth estimate
   `‖f z‖ ≤ C (1 + ‖z‖^2) exp |Im z|`, and exponential-type bounds
   `‖f z‖ ≤ C exp ((1 + ε) ‖z‖)` for both `A_ν` and `B_ν` for every `ν > -1`.

## Main definitions

* `PaperLib.Complex.besselA`, `PaperLib.Complex.besselB`: complex entire normalized Bessel
  functions `A_ν` and `B_ν`.
* `PaperLib.Real.besselA`, `PaperLib.Real.besselB`: real entire normalized Bessel functions
  `A_ν` and `B_ν`.

## Main results

* `PaperLib.Complex.besselA_eq_mul_besselJ`, `PaperLib.Complex.besselB_eq_mul_besselJ`,
  `PaperLib.Real.besselA_eq_mul_besselJ`, `PaperLib.Real.besselB_eq_mul_besselJ`: compatibility
  with `Complex.besselJ` and `Real.besselJ` on `Complex.slitPlane` and `(0, ∞)`.
* `PaperLib.Complex.besselA_neg`, `PaperLib.Complex.besselB_neg`,
  `PaperLib.Complex.besselA_zero`, `PaperLib.Complex.besselB_zero`,
  `PaperLib.Complex.besselA_neg_one_half`, `PaperLib.Complex.besselB_neg_one_half`: parity,
  origin values, and trigonometric closed forms at `ν = -1 / 2`.
* `PaperLib.Complex.analyticAt_besselA`, `PaperLib.Complex.differentiable_besselA`,
  `PaperLib.Complex.analyticAt_besselB`, `PaperLib.Complex.differentiable_besselB`,
  `PaperLib.Complex.hasDerivAt_besselA`, `PaperLib.Complex.besselA_ode`,
  `PaperLib.Complex.deriv_deriv_besselA_eq_besselJ`, `PaperLib.Complex.besselB_ode`: entirety,
  derivatives, and second-order ODEs.
* `PaperLib.Complex.besselA_eq_tprod`, `PaperLib.Complex.besselB_eq_tprod`,
  `PaperLib.Complex.besselA_eq_zero_iff`, `PaperLib.Complex.besselB_eq_zero_iff`,
  `PaperLib.Complex.deriv_besselA_ne_zero_of_eq_zero`,
  `PaperLib.Complex.deriv_besselB_ne_zero_of_eq_zero`: canonical infinite products, zero sets,
  and simplicity of zeros for `ν > -1`.
* `PaperLib.Complex.besselA_eq_poisson_integral`, `PaperLib.Complex.besselA_shift_identity`,
  `PaperLib.Complex.norm_besselA_le_exp_abs_im`,
  `PaperLib.Complex.exists_norm_besselA_le_mul_exp_abs_im`,
  `PaperLib.Complex.exists_norm_besselB_le_mul_exp_abs_im`,
  `PaperLib.Complex.exists_norm_besselA_le_exp_type`,
  `PaperLib.Complex.exists_norm_besselB_le_exp_type`: Poisson representation, shift identity, and
  exponential-type bounds for all `ν > -1`.

## References

* W. Magnus, F. Oberhettinger, and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, Springer, 1966. DOI: `10.1007/978-3-662-11761-3`.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9781107325937`.
* L. de Branges, *Some Hilbert spaces of entire functions*, Trans. Amer. Math. Soc. **96**
  (1960), no. 2, 259–295. DOI: `10.1090/s0002-9947-1960-0133455-x`.
* Á. Elbert, *Some recent results on the zeros of Bessel functions and orthogonal polynomials*,
  J. Comput. Appl. Math. **133** (2001), no. 1–2, 65–83.
  DOI: `10.1016/s0377-0427(00)00635-x`.
* Á. Elbert and A. Laforgia, *On the Square of the Zeros of Bessel Functions*, SIAM J. Math.
  Anal. **15** (1984), no. 1, 206–212. DOI: `10.1137/0515017`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

/-! ### 1. Definitions, parity, special values, and `besselJ` compatibility -/

namespace PaperLib.Complex

open _root_.Complex

/-- Normalized entire even Bessel function `A_ν(z) = besselJNormalized ν (z ^ 2)`. -/
def besselA (ν z : ℂ) : ℂ :=
  besselJNormalized ν (z ^ 2)

/-- Unfolding formula for `PaperLib.Complex.besselA`. -/
lemma besselA_def (ν z : ℂ) : besselA ν z = besselJNormalized ν (z ^ 2) := by rfl

/-- Normalized entire odd Bessel companion
`B_ν(z) = z / (2 * (ν + 1)) * besselJNormalized (ν + 1) (z ^ 2)`. -/
def besselB (ν z : ℂ) : ℂ :=
  z / (2 * (ν + 1)) * besselJNormalized (ν + 1) (z ^ 2)

/-- Unfolding formula for `PaperLib.Complex.besselB`. -/
lemma besselB_def (ν z : ℂ) :
    besselB ν z = z / (2 * (ν + 1)) * besselJNormalized (ν + 1) (z ^ 2) := by rfl

/-- Relation `B_ν(z) = z / (2 * (ν + 1)) * A_{ν + 1}(z)`. -/
theorem besselB_eq_mul_besselA (ν z : ℂ) :
    besselB ν z = z / (2 * (ν + 1)) * besselA (ν + 1) z := by rfl

/-- Even parity `A_ν(-z) = A_ν(z)`. -/
@[simp, grind =]
theorem besselA_neg (ν z : ℂ) : besselA ν (-z) = besselA ν z := by
  simp only [besselA_def, neg_sq]

/-- Odd parity `B_ν(-z) = -B_ν(z)`. -/
@[simp, grind =]
theorem besselB_neg (ν z : ℂ) : besselB ν (-z) = -besselB ν z := by
  simp only [besselB_def, neg_sq, neg_div, neg_mul]

/-- Evenness predicate `Function.Even (PaperLib.Complex.besselA ν)`. -/
theorem even_besselA (ν : ℂ) : Function.Even (besselA ν) := fun z ↦ besselA_neg ν z

/-- Oddness predicate `Function.Odd (PaperLib.Complex.besselB ν)`. -/
theorem odd_besselB (ν : ℂ) : Function.Odd (besselB ν) := fun z ↦ besselB_neg ν z

/-- Value at the origin: `A_ν(0) = 1` whenever `ν + 1 ∉ -ℕ`. -/
theorem besselA_zero {ν : ℂ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℂ)) : besselA ν 0 = 1 := by
  rw [besselA_def, sq, mul_zero, besselJNormalized_zero hν]

/-- Value at the origin: `A_ν(0) = 1` for `-1 < ν.re`. -/
@[simp, grind =]
theorem besselA_zero_of_neg_one_lt {ν : ℂ} (hν : -1 < ν.re) : besselA ν 0 = 1 := by
  rw [besselA_def, sq, mul_zero, besselJNormalized_zero_of_neg_one_lt hν]

/-- Value at the origin: `B_ν(0) = 0`. -/
@[simp, grind =]
theorem besselB_zero (ν : ℂ) : besselB ν 0 = 0 := by
  simp only [besselB_def, zero_div, zero_mul]

/-- Boundary degeneration at `ν = -1`: `A_{-1}(z) = 0`. -/
@[simp, grind =]
theorem besselA_neg_one (z : ℂ) : besselA (-1) z = 0 := by
  simp only [besselA_def, besselJNormalized_neg_one]

/-- Boundary degeneration at `ν = -1`: `B_{-1}(z) = 0`. -/
@[simp, grind =]
theorem besselB_neg_one (z : ℂ) : besselB (-1) z = 0 := by
  simp only [besselB_def, neg_add_cancel, mul_zero, div_zero, zero_mul]

/-- Schwarz reflection for `PaperLib.Complex.besselA` at a real order `ν : ℝ`. -/
theorem besselA_conj (ν : ℝ) (z : ℂ) :
    besselA (ν : ℂ) (starRingEnd ℂ z) = starRingEnd ℂ (besselA (ν : ℂ) z) := by
  simp only [besselA_def, ← map_pow, besselJNormalized_conj]

/-- Schwarz reflection for `PaperLib.Complex.besselB` at a real order `ν : ℝ`. -/
theorem besselB_conj (ν : ℝ) (z : ℂ) :
    besselB (ν : ℂ) (starRingEnd ℂ z) = starRingEnd ℂ (besselB (ν : ℂ) z) := by
  simp only [besselB_def, ← map_pow]
  rw [map_mul, map_div₀, map_mul, map_ofNat, map_add, map_one, conj_ofReal,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, besselJNormalized_conj]

/-- Real-axis value of `PaperLib.Complex.besselA`: `Im(A_ν(x)) = 0` for `ν, x : ℝ`. -/
@[simp]
theorem besselA_ofReal_im (ν x : ℝ) : (besselA (ν : ℂ) (x : ℂ)).im = 0 := by
  rw [besselA_def, ← ofReal_pow, besselJNormalized_ofReal_im]

/-- Real-axis value of `PaperLib.Complex.besselB`: `Im(B_ν(x)) = 0` for `ν, x : ℝ`. -/
@[simp]
theorem besselB_ofReal_im (ν x : ℝ) : (besselB (ν : ℂ) (x : ℂ)).im = 0 := by
  rw [besselB_def, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    show (x : ℂ) / (2 * ((ν + 1 : ℝ) : ℂ)) = ((x / (2 * (ν + 1)) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_pow, mul_im, ofReal_re, ofReal_im, besselJNormalized_ofReal_im, mul_zero, zero_mul,
    add_zero]

/-- Power-series expansion of `PaperLib.Complex.besselA ν z`. -/
theorem hasSum_besselA (ν z : ℂ) :
    HasSum (fun k : ℕ ↦ Gamma (ν + 1) / (k ! * Gamma (ν + 1 + k)) * (-z ^ 2 / 4) ^ k)
      (besselA ν z) :=
  hasSum_besselJNormalized ν (z ^ 2)

/-- Compatibility `A_ν(z) = Γ(ν + 1) * (z / 2)^(-ν) * J_ν(z)` on `Complex.slitPlane`. -/
theorem besselA_eq_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselA ν z = Gamma (ν + 1) * (z / 2) ^ (-ν) * besselJ ν z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  rw [besselA_def, besselJNormalized_def, besselJ_def,
    show -z ^ 2 / 4 = -(z / 2) ^ 2 by ring,
    show Gamma (ν + 1) * (z / 2) ^ (-ν) * ((z / 2) ^ ν *
      regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)) =
      Gamma (ν + 1) * ((z / 2) ^ (-ν) * (z / 2) ^ ν) *
        regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) by ring,
    ← cpow_add _ _ hz2, neg_add_cancel, cpow_zero, mul_one]

/-- Compatibility `B_ν(z) = Γ(ν + 1) * (z / 2)^(-ν) * J_{ν + 1}(z)` on `Complex.slitPlane`. -/
theorem besselB_eq_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselB ν z = Gamma (ν + 1) * (z / 2) ^ (-ν) * besselJ (ν + 1) z := by
  by_cases hν : ν + 1 = 0
  · have hν_eq : ν = -1 := eq_neg_of_add_eq_zero_left hν
    subst hν_eq
    simp [besselB_neg_one]
  · have hz0 : z ≠ 0 := slitPlane_ne_zero hz
    have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
    rw [besselB_eq_mul_besselA, besselA_eq_mul_besselJ (ν + 1) hz,
      show ν + 1 + 1 = (ν + 1) + 1 by ring, Gamma_add_one _ hν,
      show -(ν + 1) = (-ν) + (-1) by ring, cpow_add _ _ hz2, cpow_neg_one]
    field_simp [hν, hz0, hz2]

/-- Inverse compatibility `J_ν(z) = (z / 2)^ν / Γ(ν + 1) * A_ν(z)` on `Complex.slitPlane`. -/
theorem besselJ_eq_mul_besselA {ν : ℂ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℂ)) {z : ℂ}
    (hz : z ∈ slitPlane) :
    besselJ ν z = (z / 2) ^ ν / Gamma (ν + 1) * besselA ν z := by
  have hG : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero hν
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  rw [besselA_eq_mul_besselJ ν hz,
    show (z / 2) ^ ν / Gamma (ν + 1) * (Gamma (ν + 1) * (z / 2) ^ (-ν) * besselJ ν z) =
      (Gamma (ν + 1) / Gamma (ν + 1)) * ((z / 2) ^ ν * (z / 2) ^ (-ν)) * besselJ ν z by ring,
    div_self hG, ← cpow_add _ _ hz2, add_neg_cancel, cpow_zero, one_mul, one_mul]

/-- Inverse compatibility `J_{ν + 1}(z) = (z / 2)^ν / Γ(ν + 1) * B_ν(z)` on `Complex.slitPlane`. -/
theorem besselJ_add_one_eq_mul_besselB {ν : ℂ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℂ)) {z : ℂ}
    (hz : z ∈ slitPlane) :
    besselJ (ν + 1) z = (z / 2) ^ ν / Gamma (ν + 1) * besselB ν z := by
  have hG : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero hν
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  rw [besselB_eq_mul_besselJ ν hz,
    show (z / 2) ^ ν / Gamma (ν + 1) * (Gamma (ν + 1) * (z / 2) ^ (-ν) * besselJ (ν + 1) z) =
      (Gamma (ν + 1) / Gamma (ν + 1)) * ((z / 2) ^ ν * (z / 2) ^ (-ν)) *
        besselJ (ν + 1) z by ring,
    div_self hG, ← cpow_add _ _ hz2, add_neg_cancel, cpow_zero, one_mul, one_mul]

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- Real normalized entire even Bessel function `A_ν(x) = Re(PaperLib.Complex.besselA ν x)`. -/
def besselA (ν x : ℝ) : ℝ :=
  (Complex.besselA (ν : ℂ) (x : ℂ)).re

/-- Unfolding formula for `PaperLib.Real.besselA`. -/
lemma besselA_def (ν x : ℝ) : besselA ν x = (Complex.besselA (ν : ℂ) (x : ℂ)).re := by rfl

/-- Real normalized entire odd Bessel companion `B_ν(x) = Re(PaperLib.Complex.besselB ν x)`. -/
def besselB (ν x : ℝ) : ℝ :=
  (Complex.besselB (ν : ℂ) (x : ℂ)).re

/-- Unfolding formula for `PaperLib.Real.besselB`. -/
lemma besselB_def (ν x : ℝ) : besselB ν x = (Complex.besselB (ν : ℂ) (x : ℂ)).re := by rfl

/-- Coercion bridge `(PaperLib.Real.besselA ν x : ℂ) = PaperLib.Complex.besselA ν x`. -/
theorem ofReal_besselA (ν x : ℝ) : (besselA ν x : ℂ) = Complex.besselA (ν : ℂ) (x : ℂ) :=
  Complex.ext rfl (Complex.besselA_ofReal_im ν x).symm

/-- Coercion bridge `(PaperLib.Real.besselB ν x : ℂ) = PaperLib.Complex.besselB ν x`. -/
theorem ofReal_besselB (ν x : ℝ) : (besselB ν x : ℂ) = Complex.besselB (ν : ℂ) (x : ℂ) :=
  Complex.ext rfl (Complex.besselB_ofReal_im ν x).symm

/-- Relation `PaperLib.Real.besselA ν x = Real.besselJNormalized ν (x ^ 2)`. -/
theorem besselA_eq_besselJNormalized (ν x : ℝ) :
    besselA ν x = besselJNormalized ν (x ^ 2) := by
  rw [besselA_def, Complex.besselA_def, besselJNormalized_eq_re, ← Complex.ofReal_pow]

/-- Relation
`PaperLib.Real.besselB ν x = x / (2 * (ν + 1)) * Real.besselJNormalized (ν + 1) (x ^ 2)`. -/
theorem besselB_eq_mul_besselJNormalized (ν x : ℝ) :
    besselB ν x = x / (2 * (ν + 1)) * besselJNormalized (ν + 1) (x ^ 2) := by
  rw [besselB_def, Complex.besselB_def, besselJNormalized_eq_re,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    show (x : ℂ) / (2 * ((ν + 1 : ℝ) : ℂ)) = ((x / (2 * (ν + 1)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- Relation `PaperLib.Real.besselB ν x = x / (2 * (ν + 1)) * PaperLib.Real.besselA (ν + 1) x`. -/
theorem besselB_eq_mul_besselA (ν x : ℝ) :
    besselB ν x = x / (2 * (ν + 1)) * besselA (ν + 1) x := by
  rw [besselB_eq_mul_besselJNormalized, besselA_eq_besselJNormalized]

/-- Even parity `PaperLib.Real.besselA ν (-x) = PaperLib.Real.besselA ν x`. -/
@[simp, grind =]
theorem besselA_neg (ν x : ℝ) : besselA ν (-x) = besselA ν x := by
  simp only [besselA_def, Complex.ofReal_neg, Complex.besselA_neg]

/-- Odd parity `PaperLib.Real.besselB ν (-x) = -PaperLib.Real.besselB ν x`. -/
@[simp, grind =]
theorem besselB_neg (ν x : ℝ) : besselB ν (-x) = -besselB ν x := by
  simp only [besselB_def, Complex.ofReal_neg, Complex.besselB_neg, Complex.neg_re]

/-- Evenness predicate `Function.Even (PaperLib.Real.besselA ν)`. -/
theorem even_besselA (ν : ℝ) : Function.Even (besselA ν) := fun x ↦ besselA_neg ν x

/-- Oddness predicate `Function.Odd (PaperLib.Real.besselB ν)`. -/
theorem odd_besselB (ν : ℝ) : Function.Odd (besselB ν) := fun x ↦ besselB_neg ν x

/-- Value at the origin: `PaperLib.Real.besselA ν 0 = 1` for `-1 < ν`. -/
@[simp, grind =]
theorem besselA_zero {ν : ℝ} (hν : -1 < ν) : besselA ν 0 = 1 := by
  rw [besselA_def, Complex.ofReal_zero, Complex.besselA_zero_of_neg_one_lt (by simpa using hν),
    Complex.one_re]

/-- Value at the origin: `PaperLib.Real.besselB ν 0 = 0`. -/
@[simp, grind =]
theorem besselB_zero (ν : ℝ) : besselB ν 0 = 0 := by
  simp only [besselB_def, Complex.ofReal_zero, Complex.besselB_zero, Complex.zero_re]

/-- Compatibility `PaperLib.Real.besselA ν x = Γ(ν + 1) * (x / 2)^(-ν) * J_ν(x)` for `0 < x`. -/
theorem besselA_eq_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselA ν x = Gamma (ν + 1) * (x / 2) ^ (-ν) * besselJ ν x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hc := Complex.besselA_eq_mul_besselJ (ν : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)
  rw [← ofReal_besselA, ← ofReal_besselJ_of_pos ν hx,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx2.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

/-- Compatibility `PaperLib.Real.besselB ν x = Γ(ν + 1) * (x / 2)^(-ν) * J_{ν + 1}(x)`
for `0 < x`. -/
theorem besselB_eq_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselB ν x = Gamma (ν + 1) * (x / 2) ^ (-ν) * besselJ (ν + 1) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hc := Complex.besselB_eq_mul_besselJ (ν : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)
  rw [← ofReal_besselB, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_besselJ_of_pos (ν + 1) hx, Complex.Gamma_ofReal,
    show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx2.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

/-- Inverse compatibility `J_ν(x) = (x / 2)^ν / Γ(ν + 1) * PaperLib.Real.besselA ν x`
for `-1 < ν`. -/
theorem besselJ_eq_mul_besselA {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    besselJ ν x = (x / 2) ^ ν / Gamma (ν + 1) * besselA ν x := by
  rw [besselA_eq_besselJNormalized, besselJ_eq_rpow_mul_besselJNormalized hν]

/-- Inverse compatibility `J_{ν + 1}(x) = (x / 2)^ν / Γ(ν + 1) * PaperLib.Real.besselB ν x` for
`-1 < ν` and `0 ≤ x`. -/
theorem besselJ_add_one_eq_mul_besselB {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 ≤ x) :
    besselJ (ν + 1) x = (x / 2) ^ ν / Gamma (ν + 1) * besselB ν x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [show ν + 1 ≠ 0 by linarith]
  · have hG : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have hx2 : 0 < x / 2 := half_pos hx_pos
    rw [besselB_eq_mul_besselJ ν hx_pos,
      show (x / 2) ^ ν / Gamma (ν + 1) * (Gamma (ν + 1) * (x / 2) ^ (-ν) * besselJ (ν + 1) x) =
        (Gamma (ν + 1) / Gamma (ν + 1)) * ((x / 2) ^ ν * (x / 2) ^ (-ν)) *
          besselJ (ν + 1) x by ring,
      div_self hG, ← rpow_add hx2, add_neg_cancel, rpow_zero, one_mul, one_mul]

end PaperLib.Real

/-! ### 2. Entirety, smoothness, derivatives, and second-order ODEs -/

namespace PaperLib.Complex

open _root_.Complex

/-- Global complex analyticity of `PaperLib.Complex.besselA ν`. -/
@[fun_prop]
theorem analyticAt_besselA (ν z : ℂ) : AnalyticAt ℂ (besselA ν) z := by
  have hfun : besselA ν = fun w : ℂ ↦ besselJNormalized ν (w ^ 2) := funext (besselA_def ν)
  rw [hfun]
  have hsq : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) z := (analyticAt_id (𝕜 := ℂ)).pow 2
  exact AnalyticAt.comp (g := besselJNormalized ν) (f := fun w : ℂ ↦ w ^ 2)
    (analyticAt_besselJNormalized ν (z ^ 2)) hsq

/-- Entire differentiability of `PaperLib.Complex.besselA ν` on `ℂ`. -/
@[fun_prop]
theorem differentiable_besselA (ν : ℂ) : Differentiable ℂ (besselA ν) :=
  fun z ↦ (analyticAt_besselA ν z).differentiableAt

/-- Global complex analyticity of `PaperLib.Complex.besselB ν`. -/
@[fun_prop]
theorem analyticAt_besselB (ν z : ℂ) : AnalyticAt ℂ (besselB ν) z := by
  have hfun : besselB ν = fun w : ℂ ↦ w / (2 * (ν + 1)) * besselJNormalized (ν + 1) (w ^ 2) :=
    funext (besselB_def ν)
  rw [hfun]
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ w / (2 * (ν + 1))) z :=
    (analyticAt_id (𝕜 := ℂ)).div_const
  have hsq : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) z := (analyticAt_id (𝕜 := ℂ)).pow 2
  exact hlin.mul (AnalyticAt.comp (g := besselJNormalized (ν + 1)) (f := fun w : ℂ ↦ w ^ 2)
    (analyticAt_besselJNormalized (ν + 1) (z ^ 2)) hsq)

/-- Entire differentiability of `PaperLib.Complex.besselB ν` on `ℂ`. -/
@[fun_prop]
theorem differentiable_besselB (ν : ℂ) : Differentiable ℂ (besselB ν) :=
  fun z ↦ (analyticAt_besselB ν z).differentiableAt

/-- First derivative `A_ν'(z) = -B_ν(z)` everywhere on `ℂ`. -/
theorem hasDerivAt_besselA (ν z : ℂ) : HasDerivAt (besselA ν) (-besselB ν z) z := by
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have hcomp := (hasDerivAt_besselJNormalized ν (z ^ 2)).comp z hsq
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  by_cases hν : ν + 1 = 0
  · have hν_eq : ν = -1 := eq_neg_of_add_eq_zero_left hν
    subst hν_eq
    simp [besselB_neg_one]
  · rw [besselB_def, besselJNormalized_def, show ν + 2 = (ν + 1) + 1 by ring,
      Gamma_add_one _ hν, show -z ^ 2 / 4 = -(z ^ 2) / 4 by ring]
    field_simp [hν]; ring

/-- Pointwise derivative `deriv (PaperLib.Complex.besselA ν) z = -PaperLib.Complex.besselB ν z`. -/
theorem deriv_besselA (ν z : ℂ) : deriv (besselA ν) z = -besselB ν z :=
  (hasDerivAt_besselA ν z).deriv

/-- **Second-order differential equation** for `PaperLib.Complex.besselA ν`:
`(2 * ν + 1) * A_ν'(z) + z * A_ν''(z) = -z * A_ν(z)` for all `ν, z : ℂ`. -/
theorem besselA_ode (ν z : ℂ) :
    (2 * ν + 1) * deriv (besselA ν) z + z * deriv (deriv (besselA ν)) z = -z * besselA ν z := by
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have hdF : HasDerivAt (fun w : ℂ ↦ deriv (besselJNormalized ν) (w ^ 2))
      (deriv (deriv (besselJNormalized ν)) (z ^ 2) * (2 * z)) z :=
    (((analyticAt_besselJNormalized ν (z ^ 2)).deriv.differentiableAt.hasDerivAt).comp z hsq
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd1 : deriv (besselA ν) = fun w : ℂ ↦ 2 * w * deriv (besselJNormalized ν) (w ^ 2) := by
    ext w
    have hsq_w : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
    exact (((differentiable_besselJNormalized ν (w ^ 2)).hasDerivAt).comp w hsq_w).congr_deriv
      (by ring) |>.deriv
  have hd2 : HasDerivAt (deriv (besselA ν))
      (2 * deriv (besselJNormalized ν) (z ^ 2) +
        2 * z * (deriv (deriv (besselJNormalized ν)) (z ^ 2) * (2 * z))) z := by
    rw [hd1]
    exact (((hasDerivAt_id' z).const_mul 2).mul hdF).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hode := besselJNormalized_ode ν (z ^ 2)
  rw [hd2.deriv, congrFun hd1 z, besselA_def]
  linear_combination 4 * z * hode

/-- Relation `z * deriv (besselB ν) z = z * besselA ν z - (2 * ν + 1) * besselB ν z`
for all `ν, z : ℂ`. -/
theorem mul_deriv_besselB (ν z : ℂ) :
    z * deriv (besselB ν) z = z * besselA ν z - (2 * ν + 1) * besselB ν z := by
  have hdA : deriv (besselA ν) = fun w : ℂ ↦ -besselB ν w := funext (deriv_besselA ν)
  have hd2 : deriv (deriv (besselA ν)) z = -deriv (besselB ν) z := by
    rw [hdA]; exact deriv.fun_neg
  have hode := besselA_ode ν z
  rw [deriv_besselA ν z, hd2] at hode
  linear_combination -hode

/-- Derivative of `PaperLib.Complex.besselB ν` at the origin: `B_ν'(0) = (2 * (ν + 1))⁻¹` when
`ν + 2 ∉ -ℕ`. -/
theorem deriv_besselB_zero {ν : ℂ} (hν : ∀ k : ℕ, ν + 2 ≠ -(k : ℂ)) :
    deriv (besselB ν) 0 = (2 * (ν + 1))⁻¹ := by
  have hsq : HasDerivAt (fun w : ℂ ↦ besselJNormalized (ν + 1) (w ^ 2))
      (deriv (besselJNormalized (ν + 1)) (0 ^ 2) * (2 * 0)) 0 :=
    ((differentiable_besselJNormalized (ν + 1) (0 ^ 2)).hasDerivAt).comp 0
      (by simpa using hasDerivAt_pow 2 (0 : ℂ))
  have hd : HasDerivAt (besselB ν)
      ((1 / (2 * (ν + 1))) * besselJNormalized (ν + 1) (0 ^ 2) +
        (0 / (2 * (ν + 1))) * (deriv (besselJNormalized (ν + 1)) (0 ^ 2) * (2 * 0))) 0 := by
    have hfun : besselB ν = fun w : ℂ ↦ w / (2 * (ν + 1)) * besselJNormalized (ν + 1) (w ^ 2) :=
      funext (besselB_def ν)
    rw [hfun]
    exact (((hasDerivAt_id' 0).div_const _).mul hsq).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hν1 : ∀ k : ℕ, (ν + 1) + 1 ≠ -(k : ℂ) := fun k hk ↦
    hν k (by linear_combination hk)
  rw [hd.deriv, zero_pow two_ne_zero, besselJNormalized_zero hν1]
  ring

/-- Derivative of `PaperLib.Complex.besselB ν` at the origin for `-1 < ν.re`. -/
theorem deriv_besselB_zero_of_neg_one_lt {ν : ℂ} (hν : -1 < ν.re) :
    deriv (besselB ν) 0 = (2 * (ν + 1))⁻¹ := by
  refine deriv_besselB_zero fun k hk ↦ ?_
  have hre := congrArg Complex.re hk
  simp only [add_re, natCast_re, neg_re] at hre
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Expression for `A_ν''(z)` in terms of `besselJ` on `Complex.slitPlane`. -/
theorem deriv_deriv_besselA_eq_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (deriv (besselA ν)) z =
      Gamma (ν + 1) * (z / 2) ^ (-ν) * ((2 * ν + 1) / z * besselJ (ν + 1) z - besselJ ν z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hode := besselA_ode ν z
  rw [deriv_besselA, besselA_eq_mul_besselJ ν hz, besselB_eq_mul_besselJ ν hz] at hode
  have hmul : z * deriv (deriv (besselA ν)) z =
      z * (Gamma (ν + 1) * (z / 2) ^ (-ν) *
        ((2 * ν + 1) / z * besselJ (ν + 1) z - besselJ ν z)) := by
    field_simp [hz0]; linear_combination hode
  exact mul_left_cancel₀ hz0 hmul

/-- **Second-order differential equation** for `PaperLib.Complex.besselB ν`:
`z^2 * B_ν''(z) + (2 * ν + 1) * z * B_ν'(z) + (z^2 + (ν^2 - (ν + 1)^2)) * B_ν(z) = 0`
for all `ν, z : ℂ`. -/
theorem besselB_ode (ν z : ℂ) :
    z ^ 2 * deriv (deriv (besselB ν)) z + (2 * ν + 1) * z * deriv (besselB ν) z +
      (z ^ 2 + (ν ^ 2 - (ν + 1) ^ 2)) * besselB ν z = 0 := by
  have hfun : (fun w : ℂ ↦ w * deriv (besselB ν) w) =
      fun w : ℂ ↦ w * besselA ν w - (2 * ν + 1) * besselB ν w :=
    funext (mul_deriv_besselB ν)
  have hdL : HasDerivAt (fun w : ℂ ↦ w * deriv (besselB ν) w)
      (deriv (besselB ν) z + z * deriv (deriv (besselB ν)) z) z :=
    (((hasDerivAt_id' z).mul ((analyticAt_besselB ν z).deriv.differentiableAt.hasDerivAt)
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdR : HasDerivAt (fun w : ℂ ↦ w * besselA ν w - (2 * ν + 1) * besselB ν w)
      ((besselA ν z + z * deriv (besselA ν) z) - (2 * ν + 1) * deriv (besselB ν) z) z :=
    ((((hasDerivAt_id' z).mul (hasDerivAt_besselA ν z).differentiableAt.hasDerivAt).congr_deriv
      (by rw [deriv_besselA, one_mul])).sub
      (((differentiable_besselB ν z).hasDerivAt).const_mul (2 * ν + 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have heq := (hdL.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (congrFun hfun w).symm)).unique hdR
  have h1 := mul_deriv_besselB ν z
  rw [deriv_besselA] at heq
  linear_combination z * heq - h1

private lemma tendsto_one_add_inv_nhdsNE_one :
    Tendsto (fun n : ℕ ↦ ((1 + (1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
  have htend : Tendsto (fun n : ℕ ↦ ((1 + (1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have hR : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have ht0 : Tendsto (fun n : ℕ ↦ ((1 + (1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝 ((1 : ℝ) : ℂ)) := (continuous_ofReal.tendsto (1 : ℝ)).comp hR
    rwa [ofReal_one] at ht0
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
    (Eventually.of_forall fun n heq ↦ ?_)
  have hre := congrArg Complex.re heq
  simp only [ofReal_re, one_re] at hre
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- Exact cosine closed form at `ν = -1 / 2`: `A_{-1/2}(z) = cos z` for all `z : ℂ`. -/
theorem besselA_neg_one_half (z : ℂ) : besselA (-1 / 2) z = cos z := by
  have hcos : AnalyticOnNhd ℂ cos univ := fun w _ ↦ differentiable_cos.analyticAt w
  have hA : AnalyticOnNhd ℂ (besselA (-1 / 2)) univ := fun w _ ↦ analyticAt_besselA _ w
  refine congrFun (hA.eq_of_frequently_eq (z₀ := 1) hcos ?_) z
  refine tendsto_one_add_inv_nhdsNE_one.frequently (Eventually.of_forall fun n ↦ ?_).frequently
  set x : ℝ := 1 + (1 : ℝ) / ((n : ℝ) + 1)
  have hx : 0 < x := by positivity
  have hx2 : 0 < x / 2 := half_pos hx
  have hA_real : Real.besselA (-1 / 2) x = Real.cos x := by
    rw [Real.besselA_eq_mul_besselJ (-1 / 2) hx, Real.besselJ_neg_one_half hx,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.Gamma_one_half_eq,
      show -(-1 / 2 : ℝ) = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul Real.pi_pos.le,
      ← mul_assoc (Real.sqrt (Real.pi * (x / 2))),
      ← Real.sqrt_mul (mul_pos Real.pi_pos hx2).le,
      show Real.pi * (x / 2) * (2 / (Real.pi * x)) = 1 by field_simp [Real.pi_ne_zero, hx.ne'],
      Real.sqrt_one, one_mul]
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hA_real
  rw [Real.ofReal_besselA, ofReal_cos] at hC
  simpa [show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by push_cast; ring] using hC

/-- Exact sine closed form at `ν = -1 / 2`: `B_{-1/2}(z) = sin z` for all `z : ℂ`. -/
theorem besselB_neg_one_half (z : ℂ) : besselB (-1 / 2) z = sin z := by
  have hfun : besselA (-1 / 2) = cos := funext besselA_neg_one_half
  have hd := deriv_besselA (-1 / 2) z
  rw [hfun, (hasDerivAt_cos z).deriv] at hd
  linear_combination hd

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- Real analyticity of `PaperLib.Real.besselA ν` everywhere on `ℝ`. -/
theorem analyticAt_besselA (ν x : ℝ) : AnalyticAt ℝ (besselA ν) x := by
  have hfun : besselA ν = fun y : ℝ ↦ Complex.reCLM (Complex.besselA (ν : ℂ) (y : ℂ)) := rfl
  rw [hfun]
  exact (Complex.reCLM.analyticAt _).comp
    (((Complex.analyticAt_besselA (ν : ℂ) (x : ℂ)).restrictScalars).comp
      (Complex.ofRealCLM.analyticAt x))

/-- Smoothness (`C^∞`) of `PaperLib.Real.besselA ν` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselA (ν : ℝ) : ContDiff ℝ ∞ (besselA ν) :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_besselA ν x

/-- Real analyticity of `PaperLib.Real.besselB ν` everywhere on `ℝ`. -/
theorem analyticAt_besselB (ν x : ℝ) : AnalyticAt ℝ (besselB ν) x := by
  have hfun : besselB ν = fun y : ℝ ↦ Complex.reCLM (Complex.besselB (ν : ℂ) (y : ℂ)) := rfl
  rw [hfun]
  exact (Complex.reCLM.analyticAt _).comp
    (((Complex.analyticAt_besselB (ν : ℂ) (x : ℂ)).restrictScalars).comp
      (Complex.ofRealCLM.analyticAt x))

/-- Smoothness (`C^∞`) of `PaperLib.Real.besselB ν` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselB (ν : ℝ) : ContDiff ℝ ∞ (besselB ν) :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_besselB ν x

/-- First derivative: `PaperLib.Real.besselA ν` has derivative `-PaperLib.Real.besselB ν x`
on `ℝ`. -/
theorem hasDerivAt_besselA (ν x : ℝ) : HasDerivAt (besselA ν) (-besselB ν x) x := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_besselA (ν : ℂ) (x : ℂ)).comp_ofReal
  exact hc.congr_deriv (by simp [besselB_def])

/-- Pointwise derivative `deriv (PaperLib.Real.besselA ν) x = -PaperLib.Real.besselB ν x`. -/
theorem deriv_besselA (ν x : ℝ) : deriv (besselA ν) x = -besselB ν x :=
  (hasDerivAt_besselA ν x).deriv

/-- Real derivative:
`deriv (PaperLib.Real.besselB ν) x = (deriv (PaperLib.Complex.besselB ν) x).re`. -/
theorem deriv_besselB_eq_re (ν x : ℝ) :
    deriv (besselB ν) x = (deriv (Complex.besselB (ν : ℂ)) (x : ℂ)).re := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((Complex.differentiable_besselB (ν : ℂ) (x : ℂ)).hasDerivAt).comp_ofReal
  exact hc.deriv

/-- Real second-order differential equation for `PaperLib.Real.besselA ν`:
`(2 * ν + 1) * A_ν'(x) + x * A_ν''(x) = -x * A_ν(x)`. -/
theorem besselA_ode (ν x : ℝ) :
    (2 * ν + 1) * deriv (besselA ν) x + x * deriv (deriv (besselA ν)) x = -x * besselA ν x := by
  have hd1 : deriv (besselA ν) = fun y ↦ -besselB ν y := funext (deriv_besselA ν)
  have hd2 : deriv (deriv (besselA ν)) x = -(deriv (Complex.besselB (ν : ℂ)) (x : ℂ)).re := by
    rw [hd1, deriv.fun_neg, deriv_besselB_eq_re]
  have hc := congrArg Complex.re (Complex.mul_deriv_besselB (ν : ℂ) (x : ℂ))
  rw [show (2 : ℂ) * (ν : ℂ) + 1 = ((2 * ν + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← besselA_def, ← besselB_def] at hc
  rw [deriv_besselA, hd2]
  linear_combination -hc

/-- Relation
`x * deriv (PaperLib.Real.besselB ν) x = x * besselA ν x - (2 * ν + 1) * besselB ν x`. -/
theorem mul_deriv_besselB (ν x : ℝ) :
    x * deriv (besselB ν) x = x * besselA ν x - (2 * ν + 1) * besselB ν x := by
  have hd1 : deriv (besselA ν) = fun y ↦ -besselB ν y := funext (deriv_besselA ν)
  have hd2 : deriv (deriv (besselA ν)) x = -deriv (besselB ν) x := by
    rw [hd1]; exact deriv.fun_neg
  have hode := besselA_ode ν x
  rw [deriv_besselA, hd2] at hode
  linear_combination -hode

/-- Real derivative of `PaperLib.Real.besselB ν` at the origin for `-1 < ν`. -/
theorem deriv_besselB_zero {ν : ℝ} (hν : -1 < ν) :
    deriv (besselB ν) 0 = (2 * (ν + 1))⁻¹ := by
  rw [deriv_besselB_eq_re, Complex.ofReal_zero,
    Complex.deriv_besselB_zero_of_neg_one_lt (by simpa using hν),
    show (2 * ((ν : ℂ) + 1))⁻¹ = (((2 * (ν + 1))⁻¹ : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- Real second-order differential equation for `PaperLib.Real.besselB ν`:
`x^2 * B_ν''(x) + (2 * ν + 1) * x * B_ν'(x) + (x^2 + (ν^2 - (ν + 1)^2)) * B_ν(x) = 0`. -/
theorem besselB_ode (ν x : ℝ) :
    x ^ 2 * deriv (deriv (besselB ν)) x + (2 * ν + 1) * x * deriv (besselB ν) x +
      (x ^ 2 + (ν ^ 2 - (ν + 1) ^ 2)) * besselB ν x = 0 := by
  have hfun : (fun y : ℝ ↦ y * deriv (besselB ν) y) =
      fun y : ℝ ↦ y * besselA ν y - (2 * ν + 1) * besselB ν y :=
    funext (mul_deriv_besselB ν)
  have hdL : HasDerivAt (fun y : ℝ ↦ y * deriv (besselB ν) y)
      (deriv (besselB ν) x + x * deriv (deriv (besselB ν)) x) x :=
    (((hasDerivAt_id' x).mul ((analyticAt_besselB ν x).deriv.differentiableAt.hasDerivAt)
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdR : HasDerivAt (fun y : ℝ ↦ y * besselA ν y - (2 * ν + 1) * besselB ν y)
      ((besselA ν x + x * deriv (besselA ν) x) - (2 * ν + 1) * deriv (besselB ν) x) x :=
    ((((hasDerivAt_id' x).mul (hasDerivAt_besselA ν x).differentiableAt.hasDerivAt).congr_deriv
      (by rw [deriv_besselA, one_mul])).sub
      (((analyticAt_besselB ν x).differentiableAt.hasDerivAt).const_mul (2 * ν + 1))
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have heq := (hdL.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (congrFun hfun y).symm)).unique hdR
  have h1 := mul_deriv_besselB ν x
  rw [deriv_besselA] at heq
  linear_combination x * heq - h1

/-- Exact cosine closed form at `ν = -1 / 2`: `PaperLib.Real.besselA (-1 / 2) x = Real.cos x`. -/
theorem besselA_neg_one_half (x : ℝ) : besselA (-1 / 2) x = cos x := by
  have h := Complex.besselA_neg_one_half (x : ℂ)
  rw [show (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) by push_cast; ring, ← ofReal_besselA,
    ← Complex.ofReal_cos] at h
  exact Complex.ofReal_injective h

/-- Exact sine closed form at `ν = -1 / 2`: `PaperLib.Real.besselB (-1 / 2) x = Real.sin x`. -/
theorem besselB_neg_one_half (x : ℝ) : besselB (-1 / 2) x = sin x := by
  have h := Complex.besselB_neg_one_half (x : ℂ)
  rw [show (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) by push_cast; ring, ← ofReal_besselB,
    ← Complex.ofReal_sin] at h
  exact Complex.ofReal_injective h

end PaperLib.Real

/-! ### 3. Canonical infinite products, zero sets, and simplicity of zeros -/

namespace PaperLib.Complex

open _root_.Complex

/-- Canonical Hadamard product (`HasProd` form) for `PaperLib.Complex.besselA`:
`HasProd (fun k ↦ 1 - z^2 / j_{ν, k+1}^2) (A_ν(z))` for all `-1 < ν`. -/
theorem hasProd_besselA {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    HasProd (fun k : ℕ ↦ 1 - z ^ 2 / ((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2))
      (besselA (ν : ℂ) z) :=
  hasProd_besselJNormalized hν (z ^ 2)

/-- Canonical Hadamard product (`tprod` form) for `PaperLib.Complex.besselA`:
`A_ν(z) = ∏' k, (1 - z^2 / j_{ν, k+1}^2)` for all `-1 < ν`. -/
theorem besselA_eq_tprod {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    besselA (ν : ℂ) z =
      ∏' k : ℕ, (1 - z ^ 2 / ((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2)) :=
  besselJNormalized_eq_tprod hν (z ^ 2)

/-- Canonical Hadamard product (`HasProd` form) for the normalized factor of
`PaperLib.Complex.besselB`:
`HasProd (fun k ↦ 1 - z^2 / j_{ν + 1, k+1}^2) (F_{ν+1}(z^2))` for all `-1 < ν`. -/
theorem hasProd_besselB_factor {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    HasProd (fun k : ℕ ↦ 1 - z ^ 2 / ((Real.besselJOrderZero (ν + 1) (k + 1) : ℂ) ^ 2))
      (besselJNormalized ((ν : ℂ) + 1) (z ^ 2)) := by
  simpa using hasProd_besselJNormalized (ν := ν + 1) (by linarith) (z ^ 2)

/-- Canonical Hadamard product (`tprod` form) for `PaperLib.Complex.besselB`:
`B_ν(z) = z / (2 * (ν + 1)) * ∏' k, (1 - z^2 / j_{ν + 1, k+1}^2)` for all `-1 < ν`. -/
theorem besselB_eq_tprod {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    besselB (ν : ℂ) z = z / (2 * ((ν : ℂ) + 1)) *
      ∏' k : ℕ, (1 - z ^ 2 / ((Real.besselJOrderZero (ν + 1) (k + 1) : ℂ) ^ 2)) := by
  rw [besselB_def, ← (hasProd_besselB_factor hν z).tprod_eq]

/-- Complete complex zero set of `PaperLib.Complex.besselA (ν : ℂ)` for `-1 < ν`. -/
theorem besselA_eq_zero_iff {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    besselA (ν : ℂ) z = 0 ↔
      ∃ k : ℕ, z = (Real.besselJOrderZero ν (k + 1) : ℂ) ∨
        z = -(Real.besselJOrderZero ν (k + 1) : ℂ) := by
  rw [besselA_def, besselJNormalized_eq_zero_iff hν]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, sq_eq_sq_iff_eq_or_eq_neg.mp hk⟩
  · rintro ⟨k, rfl | rfl⟩ <;> exact ⟨k, by simp⟩

/-- Complete complex zero set of `PaperLib.Complex.besselB (ν : ℂ)` for `-1 < ν`. -/
theorem besselB_eq_zero_iff {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    besselB (ν : ℂ) z = 0 ↔
      z = 0 ∨ ∃ k : ℕ, z = (Real.besselJOrderZero (ν + 1) (k + 1) : ℂ) ∨
        z = -(Real.besselJOrderZero (ν + 1) (k + 1) : ℂ) := by
  have hν1 : 2 * ((ν : ℂ) + 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [mul_re, ofReal_re, add_re, one_re, zero_re] at hre
    norm_num at hre
    linarith
  rw [besselB_eq_mul_besselA, mul_eq_zero, div_eq_zero_iff, or_iff_left hν1,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    besselA_eq_zero_iff (by linarith)]

/-- Simplicity of all zeros of `PaperLib.Complex.besselA (ν : ℂ)` for `-1 < ν`. -/
theorem deriv_besselA_ne_zero_of_eq_zero {ν : ℝ} (hν : -1 < ν) {z : ℂ}
    (hz : besselA (ν : ℂ) z = 0) : deriv (besselA (ν : ℂ)) z ≠ 0 := by
  obtain ⟨k, rfl | rfl⟩ := (besselA_eq_zero_iff hν z).mp hz
  · have hj : (Real.besselJOrderZero ν (k + 1) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.besselJOrderZero_pos hν (Nat.succ_pos k)).ne'
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * (Real.besselJOrderZero ν (k + 1) : ℂ))
        (Real.besselJOrderZero ν (k + 1) : ℂ) := by
      simpa using hasDerivAt_pow 2 (Real.besselJOrderZero ν (k + 1) : ℂ)
    have hd := ((differentiable_besselJNormalized (ν : ℂ) _).hasDerivAt.comp _ hsq).deriv
    change deriv (besselA (ν : ℂ)) _ = _ at hd
    rw [hd]
    exact mul_ne_zero (deriv_besselJNormalized_zero_ne_zero hν k) (mul_ne_zero two_ne_zero hj)
  · have hj : (Real.besselJOrderZero ν (k + 1) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.besselJOrderZero_pos hν (Nat.succ_pos k)).ne'
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * -(Real.besselJOrderZero ν (k + 1) : ℂ))
        (-(Real.besselJOrderZero ν (k + 1) : ℂ)) := by
      simpa using hasDerivAt_pow 2 (-(Real.besselJOrderZero ν (k + 1) : ℂ))
    have hd := ((differentiable_besselJNormalized (ν : ℂ) _).hasDerivAt.comp _ hsq).deriv
    change deriv (besselA (ν : ℂ)) _ = _ at hd
    rw [hd, neg_sq]
    exact mul_ne_zero (deriv_besselJNormalized_zero_ne_zero hν k)
      (mul_ne_zero two_ne_zero (neg_ne_zero.mpr hj))

/-- Simplicity of all zeros of `PaperLib.Complex.besselB (ν : ℂ)` for `-1 < ν`. -/
theorem deriv_besselB_ne_zero_of_eq_zero {ν : ℝ} (hν : -1 < ν) {z : ℂ}
    (hz : besselB (ν : ℂ) z = 0) : deriv (besselB (ν : ℂ)) z ≠ 0 := by
  have hν1 : 2 * ((ν : ℂ) + 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [mul_re, ofReal_re, add_re, one_re, zero_re] at hre
    norm_num at hre
    linarith
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [deriv_besselB_zero_of_neg_one_lt (by simpa using hν)]
    exact inv_ne_zero hν1
  · have hz_mul := mul_deriv_besselB (ν : ℂ) z
    rw [hz, mul_zero, sub_zero] at hz_mul
    have hd_eq : deriv (besselB (ν : ℂ)) z = besselA (ν : ℂ) z :=
      mul_left_cancel₀ hz0 hz_mul
    rw [hd_eq]
    intro hA0
    obtain ⟨k, hzk⟩ := (besselA_eq_zero_iff hν z).mp hA0
    obtain ⟨m, hzm⟩ := ((besselB_eq_zero_iff hν z).mp hz).resolve_left hz0
    have hre_k : |z.re| = Real.besselJOrderZero ν (k + 1) := by
      rcases hzk with rfl | rfl
      · simp only [ofReal_re]
        exact abs_of_pos (Real.besselJOrderZero_pos hν (Nat.succ_pos k))
      · simp only [neg_re, ofReal_re, abs_neg]
        exact abs_of_pos (Real.besselJOrderZero_pos hν (Nat.succ_pos k))
    have hre_m : |z.re| = Real.besselJOrderZero (ν + 1) (m + 1) := by
      have hν' : -1 < ν + 1 := by linarith
      rcases hzm with rfl | rfl
      · simp only [ofReal_re]
        exact abs_of_pos (Real.besselJOrderZero_pos hν' (Nat.succ_pos m))
      · simp only [neg_re, ofReal_re, abs_neg]
        exact abs_of_pos (Real.besselJOrderZero_pos hν' (Nat.succ_pos m))
    have heq : Real.besselJOrderZero ν (k + 1) = Real.besselJOrderZero (ν + 1) (m + 1) :=
      hre_k.symm.trans hre_m
    rcases le_or_gt (k + 1) (m + 1) with hkm | hkm
    · exact ((Real.besselJOrderZero_lt_add_one_iff hν (k + 1) (Nat.succ_pos m)).mpr hkm).ne heq
    · have hlt := (Real.besselJOrderZero_lt_add_one_lt_succ hν (Nat.succ_pos m)).2
      have hmono := (Real.strictMono_besselJOrderZero hν).monotone (show m + 2 ≤ k + 1 by omega)
      linarith

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- Complete real zero set of `PaperLib.Real.besselA ν` for `-1 < ν`. -/
theorem besselA_eq_zero_iff {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    besselA ν x = 0 ↔
      ∃ k : ℕ, x = besselJOrderZero ν (k + 1) ∨ x = -besselJOrderZero ν (k + 1) := by
  rw [← Complex.ofReal_inj, ofReal_besselA, Complex.ofReal_zero,
    Complex.besselA_eq_zero_iff hν]
  constructor
  · rintro ⟨k, h | h⟩
    · exact ⟨k, Or.inl (Complex.ofReal_injective h)⟩
    · exact ⟨k, Or.inr (Complex.ofReal_injective (by simpa using h))⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inl rfl⟩
    · exact ⟨k, Or.inr (by simp)⟩

/-- Complete real zero set of `PaperLib.Real.besselB ν` for `-1 < ν`. -/
theorem besselB_eq_zero_iff {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    besselB ν x = 0 ↔
      x = 0 ∨ ∃ k : ℕ, x = besselJOrderZero (ν + 1) (k + 1) ∨
        x = -besselJOrderZero (ν + 1) (k + 1) := by
  rw [← Complex.ofReal_inj, ofReal_besselB, Complex.ofReal_zero,
    Complex.besselB_eq_zero_iff hν]
  constructor
  · rintro (h0 | ⟨k, h | h⟩)
    · exact Or.inl (Complex.ofReal_injective h0)
    · exact Or.inr ⟨k, Or.inl (Complex.ofReal_injective h)⟩
    · exact Or.inr ⟨k, Or.inr (Complex.ofReal_injective (by simpa using h))⟩
  · rintro (rfl | ⟨k, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, Or.inl rfl⟩
    · exact Or.inr ⟨k, Or.inr (by simp)⟩

/-- Simplicity of all zeros of `PaperLib.Real.besselA ν` for `-1 < ν`. -/
theorem deriv_besselA_ne_zero_of_eq_zero {ν : ℝ} (hν : -1 < ν) {x : ℝ}
    (hx : besselA ν x = 0) : deriv (besselA ν) x ≠ 0 := by
  have hxC : Complex.besselA (ν : ℂ) (x : ℂ) = 0 := by
    rw [← ofReal_besselA, hx, Complex.ofReal_zero]
  have hd : deriv (besselA ν) x = (deriv (Complex.besselA (ν : ℂ)) (x : ℂ)).re := by
    rw [deriv_besselA, Complex.deriv_besselA, Complex.neg_re, ← besselB_def]
  have him : (deriv (Complex.besselA (ν : ℂ)) (x : ℂ)).im = 0 := by
    rw [Complex.deriv_besselA, Complex.neg_im, Complex.besselB_ofReal_im, neg_zero]
  intro hd0
  apply Complex.deriv_besselA_ne_zero_of_eq_zero hν hxC
  exact Complex.ext (hd.symm.trans hd0) him

/-- Simplicity of all zeros of `PaperLib.Real.besselB ν` for `-1 < ν`. -/
theorem deriv_besselB_ne_zero_of_eq_zero {ν : ℝ} (hν : -1 < ν) {x : ℝ}
    (hx : besselB ν x = 0) : deriv (besselB ν) x ≠ 0 := by
  have hxC : Complex.besselB (ν : ℂ) (x : ℂ) = 0 := by
    rw [← ofReal_besselB, hx, Complex.ofReal_zero]
  have hd : deriv (besselB ν) x = (deriv (Complex.besselB (ν : ℂ)) (x : ℂ)).re :=
    deriv_besselB_eq_re ν x
  have him : (deriv (Complex.besselB (ν : ℂ)) (x : ℂ)).im = 0 := by
    have hlim : (deriv (Complex.besselB (ν : ℂ)) (x : ℂ)) =
        starRingEnd ℂ (deriv (Complex.besselB (ν : ℂ)) (x : ℂ)) := by
      have hc : HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ (Complex.besselB (ν : ℂ) (starRingEnd ℂ w)))
          (starRingEnd ℂ (deriv (Complex.besselB (ν : ℂ)) (starRingEnd ℂ (x : ℂ)))) (x : ℂ) := by
        have hd0 := (Complex.differentiable_besselB (ν : ℂ) (starRingEnd ℂ (x : ℂ))).hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at hd0 ⊢
        have ht : Tendsto (starRingEnd ℂ) (𝓝[≠] (x : ℂ)) (𝓝[≠] (starRingEnd ℂ (x : ℂ))) :=
          Complex.conjCLE.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun _ hy h ↦
            hy (by simpa using congrArg (starRingEnd ℂ) h)
        have hcomp := (Complex.conjCLE.continuousAt.tendsto.comp hd0).comp ht
        refine hcomp.congr' (eventually_nhdsWithin_of_forall fun y _ ↦ ?_)
        simp [slope_def_field]
      have heq : (fun w : ℂ ↦ starRingEnd ℂ (Complex.besselB (ν : ℂ) (starRingEnd ℂ w))) =
          Complex.besselB (ν : ℂ) := funext fun w ↦ by rw [Complex.besselB_conj]; simp
      rw [heq] at hc
      have hu := hc.unique (Complex.differentiable_besselB (ν : ℂ) (x : ℂ)).hasDerivAt
      simpa using hu.symm
    exact Complex.conj_eq_iff_im.mp hlim.symm
  intro hd0
  apply Complex.deriv_besselB_ne_zero_of_eq_zero hν hxC
  exact Complex.ext (hd.symm.trans hd0) him

end PaperLib.Real

/-! ### 4. Complex Poisson integral, shift identity, and exponential-type bounds -/

namespace PaperLib.Complex

open _root_.Complex

private lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖cos w‖ ≤ Real.exp |w.im| := by
  rw [cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp, mul_re, I_re, I_im, mul_zero, mul_one, zero_sub, Real.exp_le_exp]
    exact neg_le_abs w.im
  have h2 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp, mul_re, neg_re, neg_im, I_re, I_im, mul_zero, mul_one, zero_sub, neg_neg,
      Real.exp_le_exp]
    exact le_abs_self w.im
  calc ‖exp (w * I) + exp (-w * I)‖ / 2
      ≤ (‖exp (w * I)‖ + ‖exp (-w * I)‖) / 2 := by gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by gcongr
    _ = Real.exp |w.im| := by ring

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖sin w‖ ≤ Real.exp |w.im| := by
  rw [sin, norm_div, Complex.norm_ofNat, norm_mul, norm_I, mul_one]
  have h1 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp, mul_re, neg_re, neg_im, I_re, I_im, mul_zero, mul_one, zero_sub, neg_neg,
      Real.exp_le_exp]
    exact le_abs_self w.im
  have h2 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp, mul_re, I_re, I_im, mul_zero, mul_one, zero_sub, Real.exp_le_exp]
    exact neg_le_abs w.im
  calc ‖exp (-w * I) - exp (w * I)‖ / 2
      ≤ (‖exp (-w * I)‖ + ‖exp (w * I)‖) / 2 := by gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by gcongr
    _ = Real.exp |w.im| := by ring

private lemma integrableOn_poissonWeight {ν : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Ioc (-1) 1) := by
  have h := Real.intervalIntegrable_poissonBesselJ hν 0
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
  simpa using h

private lemma integrable_poissonComplex {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    Integrable (fun t : ℝ ↦ (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (z * (t : ℂ)))
      (volume.restrict (Ioc (-1) 1)) := by
  have hw := integrableOn_poissonWeight hν
  have hae : AEStronglyMeasurable
      (fun t : ℝ ↦ (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (z * (t : ℂ)))
      (volume.restrict (Ioc (-1) 1)) :=
    (continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
      (by fun_prop : Continuous fun t : ℝ ↦ cos (z * (t : ℂ))).aestronglyMeasurable
  refine (hw.const_mul (Real.exp |z.im|)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t]
  have hcos := norm_cos_le_exp_abs_im (z * (t : ℂ))
  have him : |(z * (t : ℂ)).im| ≤ |z.im| := by
    rw [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨ht.1.le, ht.2⟩)
  calc (1 - t ^ 2) ^ (ν - 1 / 2) * ‖cos (z * (t : ℂ))‖
      ≤ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.exp |(z * (t : ℂ)).im| :=
        mul_le_mul_of_nonneg_left hcos h1t
    _ ≤ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.exp |z.im| :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) h1t
    _ = Real.exp |z.im| * (1 - t ^ 2) ^ (ν - 1 / 2) := mul_comm _ _

private lemma differentiable_poissonIntegral {ν : ℝ} (hν : -1 / 2 < ν) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (z * (t : ℂ))) := by
  intro z₀
  have hw := integrableOn_poissonWeight hν
  let F : ℂ → ℝ → ℂ := fun z t ↦ (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * (-sin (z * (t : ℂ)) * (t : ℂ))
  let bound : ℝ → ℝ := fun t ↦ Real.exp (‖z₀‖ + 1) * (1 - t ^ 2) ^ (ν - 1 / 2)
  have heq_int : (fun z : ℂ ↦
      ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (z * (t : ℂ))) =
      fun z : ℂ ↦ ∫ t in Ioc (-1 : ℝ) 1, F z t :=
    funext fun z ↦ intervalIntegral.integral_of_le (by norm_num)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (s := Metric.ball z₀ 1) (F := F) (F' := F')
    (bound := bound) (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (integrable_poissonComplex hν z).aestronglyMeasurable)
    (integrable_poissonComplex hν z₀) ?_ ?_ (hw.const_mul (Real.exp (‖z₀‖ + 1))) ?_).2
  · rw [heq_int]
    exact hderiv.differentiableAt
  · exact (continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
      (by fun_prop : Continuous fun t : ℝ ↦ -sin (z₀ * (t : ℂ)) * (t : ℂ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hz1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + 1 := add_comm _ _
    have him : |(z * (t : ℂ)).im| ≤ ‖z₀‖ + 1 := by
      rw [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht1).trans
        ((abs_im_le_norm z).trans hz1)
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg h1t]
    calc (1 - t ^ 2) ^ (ν - 1 / 2) * (‖sin (z * (t : ℂ))‖ * |t|)
        ≤ (1 - t ^ 2) ^ (ν - 1 / 2) * (Real.exp |(z * (t : ℂ)).im| * 1) := by
          gcongr; exact norm_sin_le_exp_abs_im _
      _ ≤ (1 - t ^ 2) ^ (ν - 1 / 2) * (Real.exp (‖z₀‖ + 1) * 1) := by gcongr
      _ = Real.exp (‖z₀‖ + 1) * (1 - t ^ 2) ^ (ν - 1 / 2) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ z _
    have hlin : HasDerivAt (fun w : ℂ ↦ w * (t : ℂ)) (t : ℂ) z := by
      simpa using (hasDerivAt_id' z).mul_const (t : ℂ)
    exact ((hasDerivAt_cos (z * (t : ℂ))).comp z hlin).const_mul _

/-- **Complex Poisson integral representation** of `PaperLib.Complex.besselA ν z` for `-1 / 2 < ν`:
`A_ν(z) = Γ(ν + 1) / (√π Γ(ν + 1/2)) * ∫_{-1}^1 (1 - t^2)^{ν - 1/2} cos(z t) dt`. -/
theorem besselA_eq_poisson_integral {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    besselA (ν : ℂ) z =
      ((Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (z * (t : ℂ)) := by
  let c : ℂ := ((Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ)
  let P : ℂ → ℂ := fun w ↦
    c * ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (w * (t : ℂ))
  have hP_an : AnalyticOnNhd ℂ P univ := fun w _ ↦
    ((differentiable_const c).mul (differentiable_poissonIntegral hν)).analyticAt w
  have hA_an : AnalyticOnNhd ℂ (besselA (ν : ℂ)) univ := fun w _ ↦ analyticAt_besselA _ w
  refine congrFun (hA_an.eq_of_frequently_eq (z₀ := 1) hP_an ?_) z
  refine tendsto_one_add_inv_nhdsNE_one.frequently (Eventually.of_forall fun n ↦ ?_).frequently
  set x : ℝ := 1 + (1 : ℝ) / ((n : ℝ) + 1)
  have hx : 0 < x := by positivity
  have hR : Real.besselA ν x =
      Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t) := by
    rw [Real.besselA_eq_mul_besselJ ν hx, Real.besselJ_eq_poisson_integral hν hx]
    have hx2 : 0 < x / 2 := half_pos hx
    have hpow : (x / 2) ^ (-ν) * (x / 2) ^ ν = 1 := by
      rw [← Real.rpow_add hx2, neg_add_cancel, Real.rpow_zero]
    linear_combination Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)) * hpow
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hR
  rw [Real.ofReal_besselA, ofReal_mul, ← intervalIntegral.integral_ofReal] at hC
  refine hC.trans (congrArg (fun u : ℂ ↦ c * u) ?_)
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [ofReal_mul, show (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos]

/-- Uniform strip bound `‖besselA ν z‖ ≤ exp |z.im|` for all `-1 / 2 < ν` and `z : ℂ`. -/
theorem norm_besselA_le_exp_abs_im {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    ‖besselA (ν : ℂ) z‖ ≤ Real.exp |z.im| := by
  have hν' : -1 < ν := by linarith
  have h1 : (1 : ℝ) = Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) := by
    have h0 := congrArg Complex.re (besselA_eq_poisson_integral hν 0)
    rw [besselA_zero_of_neg_one_lt (by simpa using hν'), one_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at h0
    have hint : (∫ t in (-1 : ℝ)..1,
        (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos ((0 : ℂ) * (t : ℂ))).re =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) := by
      have heq : (fun t : ℝ ↦ (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos ((0 : ℂ) * (t : ℂ))) =
          fun t : ℝ ↦ (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
        ext t; simp
      rw [heq, intervalIntegral.integral_ofReal, ofReal_re]
    rwa [hint] at h0
  have hc_nn : 0 ≤ Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) := by
    have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < ν + 1)
    have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < ν + 1 / 2)
    positivity
  have hint_le : ‖∫ t in (-1 : ℝ)..1,
      (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (z * (t : ℂ))‖ ≤
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.exp |z.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ ?_
    · filter_upwards with t ht
      have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t]
      have him : |(z * (t : ℂ)).im| ≤ |z.im| := by
        rw [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨ht.1.le, ht.2⟩)
      exact mul_le_mul_of_nonneg_left
        ((norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)) h1t
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact (integrableOn_poissonWeight hν).mul_const _
  rw [besselA_eq_poisson_integral hν z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
  calc Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
        ‖∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * cos (z * (t : ℂ))‖
      ≤ Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.exp |z.im| :=
        mul_le_mul_of_nonneg_left hint_le hc_nn
    _ = (Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2)) * Real.exp |z.im| := by
        rw [intervalIntegral.integral_mul_const]; ring
    _ = Real.exp |z.im| := by rw [← h1, one_mul]

/-- **Shift identity** for `PaperLib.Complex.besselA`:
`A_ν(z) = A_{ν + 1}(z) - z^2 / (4 (ν + 1) (ν + 2)) * A_{ν + 2}(z)` whenever `ν + 1 ≠ 0` and
`ν + 2 ≠ 0`. -/
theorem besselA_shift_identity {ν : ℂ} (hν1 : ν + 1 ≠ 0) (hν2 : ν + 2 ≠ 0) (z : ℂ) :
    besselA ν z = besselA (ν + 1) z - z ^ 2 / (4 * (ν + 1) * (ν + 2)) * besselA (ν + 2) z := by
  have hcontig := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) (-z ^ 2 / 4)
  have hG2 : Gamma (ν + 2) = (ν + 1) * Gamma (ν + 1) := by
    rw [show ν + 2 = (ν + 1) + 1 by ring, Gamma_add_one _ hν1]
  have hG3 : Gamma (ν + 3) = (ν + 2) * ((ν + 1) * Gamma (ν + 1)) := by
    rw [show ν + 3 = (ν + 2) + 1 by ring, Gamma_add_one _ hν2, hG2]
  rw [besselA_def, besselA_def, besselA_def, besselJNormalized_def, besselJNormalized_def,
    besselJNormalized_def, show ν + 1 + 1 = ν + 2 by ring,
    show ν + 2 + 1 = ν + 3 by ring, hG2, hG3]
  rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 3 by ring] at hcontig
  rw [hcontig]
  field_simp [hν1, hν2]
  ring

/-- Strip-growth bound for `PaperLib.Complex.besselA`: for every `-1 < ν`, there exists `C > 0`
such that
`‖A_ν(z)‖ ≤ C * (1 + ‖z‖^2) * exp |z.im|` for all `z : ℂ`. -/
theorem exists_norm_besselA_le_mul_exp_abs_im {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ z : ℂ, ‖besselA (ν : ℂ) z‖ ≤ C * (1 + ‖z‖ ^ 2) * Real.exp |z.im| := by
  by_cases hhalf : -1 / 2 < ν
  · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    have hle := norm_besselA_le_exp_abs_im hhalf z
    have h1z : 1 ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    calc ‖besselA (ν : ℂ) z‖ ≤ Real.exp |z.im| := hle
      _ ≤ 1 * (1 + ‖z‖ ^ 2) * Real.exp |z.im| := by
          rw [one_mul]
          exact le_mul_of_one_le_left (Real.exp_pos _).le h1z
  · have hν1 : (ν : ℂ) + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [add_re, ofReal_re, one_re, zero_re] at hre
      linarith
    have hν2 : (ν : ℂ) + 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [add_re, ofReal_re, zero_re] at hre
      norm_num at hre
      linarith
    have hc_pos : 0 < 4 * (ν + 1) * (ν + 2) := by
      have hp1 : 0 < ν + 1 := by linarith
      have hp2 : 0 < ν + 2 := by linarith
      positivity
    set C : ℝ := max 1 (4 * (ν + 1) * (ν + 2))⁻¹
    refine ⟨C, lt_max_of_lt_left zero_lt_one, fun z ↦ ?_⟩
    have h1 := norm_besselA_le_exp_abs_im (ν := ν + 1) (by linarith) z
    have h2 := norm_besselA_le_exp_abs_im (ν := ν + 2) (by linarith) z
    rw [show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring] at h1
    rw [show ((ν + 2 : ℝ) : ℂ) = (ν : ℂ) + 2 by push_cast; ring] at h2
    rw [besselA_shift_identity hν1 hν2 z]
    have hnorm_coef : ‖z ^ 2 / (4 * ((ν : ℂ) + 1) * ((ν : ℂ) + 2))‖ =
        ‖z‖ ^ 2 * (4 * (ν + 1) * (ν + 2))⁻¹ := by
      rw [norm_div, norm_pow, show 4 * ((ν : ℂ) + 1) * ((ν : ℂ) + 2) =
        ((4 * (ν + 1) * (ν + 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le, div_eq_mul_inv]
    calc ‖besselA ((ν : ℂ) + 1) z -
            z ^ 2 / (4 * ((ν : ℂ) + 1) * ((ν : ℂ) + 2)) * besselA ((ν : ℂ) + 2) z‖
        ≤ ‖besselA ((ν : ℂ) + 1) z‖ +
            ‖z ^ 2 / (4 * ((ν : ℂ) + 1) * ((ν : ℂ) + 2))‖ * ‖besselA ((ν : ℂ) + 2) z‖ := by
          exact (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ Real.exp |z.im| + (‖z‖ ^ 2 * (4 * (ν + 1) * (ν + 2))⁻¹) * Real.exp |z.im| := by
          rw [hnorm_coef]
          gcongr
      _ ≤ C * Real.exp |z.im| + ‖z‖ ^ 2 * C * Real.exp |z.im| := by
          have hc1 : 1 ≤ C := le_max_left _ _
          have hc2 : (4 * (ν + 1) * (ν + 2))⁻¹ ≤ C := le_max_right _ _
          calc Real.exp |z.im| + ‖z‖ ^ 2 * (4 * (ν + 1) * (ν + 2))⁻¹ * Real.exp |z.im|
              ≤ 1 * Real.exp |z.im| + ‖z‖ ^ 2 * C * Real.exp |z.im| := by
                rw [one_mul]; gcongr
            _ ≤ C * Real.exp |z.im| + ‖z‖ ^ 2 * C * Real.exp |z.im| := by gcongr
      _ = C * (1 + ‖z‖ ^ 2) * Real.exp |z.im| := by ring

/-- Strip-growth bound for `PaperLib.Complex.besselB`: for every `-1 < ν`, there exists `C > 0`
such that
`‖B_ν(z)‖ ≤ C * (1 + ‖z‖^2) * exp |z.im|` for all `z : ℂ`. -/
theorem exists_norm_besselB_le_mul_exp_abs_im {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ z : ℂ, ‖besselB (ν : ℂ) z‖ ≤ C * (1 + ‖z‖ ^ 2) * Real.exp |z.im| := by
  have hc_pos : 0 < 2 * (ν + 1) := by linarith
  refine ⟨(2 * (ν + 1))⁻¹, inv_pos.mpr hc_pos, fun z ↦ ?_⟩
  have h1 := norm_besselA_le_exp_abs_im (ν := ν + 1) (by linarith) z
  have hz_le : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
  rw [besselB_eq_mul_besselA, norm_mul, norm_div,
    show 2 * ((ν : ℂ) + 1) = ((2 * (ν + 1) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_eq_mul_inv]
  push_cast at h1 ⊢
  calc ‖z‖ * (2 * (ν + 1))⁻¹ * ‖besselA ((ν : ℂ) + 1) z‖
      ≤ (1 + ‖z‖ ^ 2) * (2 * (ν + 1))⁻¹ * Real.exp |z.im| := by gcongr
    _ = (2 * (ν + 1))⁻¹ * (1 + ‖z‖ ^ 2) * Real.exp |z.im| := by ring

private lemma exists_exp_type_of_mul_exp_abs_im {f : ℂ → ℂ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbd : ∀ z : ℂ, ‖f z‖ ≤ C₀ * (1 + ‖z‖ ^ 2) * Real.exp |z.im|) :
    ∀ ε > 0, ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((1 + ε) * ‖z‖) := by
  intro ε hε
  refine ⟨C₀ * (1 + 2 / ε ^ 2), by positivity, fun z ↦ ?_⟩
  have hquad : 1 + ‖z‖ ^ 2 ≤ (1 + 2 / ε ^ 2) * Real.exp (ε * ‖z‖) := by
    have hexp_ge1 : 1 ≤ Real.exp (ε * ‖z‖) := Real.one_le_exp (by positivity)
    have hexp_ge2 : (ε * ‖z‖) ^ 2 / 2 ≤ Real.exp (ε * ‖z‖) := by
      have hpow := Real.pow_div_factorial_le_exp (ε * ‖z‖) (by positivity) 2
      simpa using hpow
    have hsq_le : ‖z‖ ^ 2 ≤ (2 / ε ^ 2) * Real.exp (ε * ‖z‖) := by
      rw [mul_pow] at hexp_ge2
      calc ‖z‖ ^ 2 = (2 / ε ^ 2) * ((ε ^ 2 * ‖z‖ ^ 2) / 2) := by field_simp [hε.ne']
        _ ≤ (2 / ε ^ 2) * Real.exp (ε * ‖z‖) := by gcongr
    linarith
  have him : |z.im| ≤ ‖z‖ := abs_im_le_norm z
  calc ‖f z‖ ≤ C₀ * (1 + ‖z‖ ^ 2) * Real.exp |z.im| := hbd z
    _ ≤ C₀ * ((1 + 2 / ε ^ 2) * Real.exp (ε * ‖z‖)) * Real.exp ‖z‖ := by
        gcongr
    _ = C₀ * (1 + 2 / ε ^ 2) * (Real.exp (ε * ‖z‖) * Real.exp ‖z‖) := by ring
    _ = C₀ * (1 + 2 / ε ^ 2) * Real.exp ((1 + ε) * ‖z‖) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Exponential-type `1` bound for `PaperLib.Complex.besselA`: for `-1 < ν` and every `ε > 0`, there
exists `C > 0` such that `‖A_ν(z)‖ ≤ C * exp ((1 + ε) * ‖z‖)` for all `z : ℂ`. -/
theorem exists_norm_besselA_le_exp_type {ν : ℝ} (hν : -1 < ν) :
    ∀ ε > 0, ∃ C > 0, ∀ z : ℂ, ‖besselA (ν : ℂ) z‖ ≤ C * Real.exp ((1 + ε) * ‖z‖) :=
  let ⟨_, hC₀, hbd⟩ := exists_norm_besselA_le_mul_exp_abs_im hν
  exists_exp_type_of_mul_exp_abs_im hC₀ hbd

/-- Exponential-type `1` bound for `PaperLib.Complex.besselB`: for `-1 < ν` and every `ε > 0`, there
exists `C > 0` such that `‖B_ν(z)‖ ≤ C * exp ((1 + ε) * ‖z‖)` for all `z : ℂ`. -/
theorem exists_norm_besselB_le_exp_type {ν : ℝ} (hν : -1 < ν) :
    ∀ ε > 0, ∃ C > 0, ∀ z : ℂ, ‖besselB (ν : ℂ) z‖ ≤ C * Real.exp ((1 + ε) * ‖z‖) :=
  let ⟨_, hC₀, hbd⟩ := exists_norm_besselB_le_mul_exp_abs_im hν
  exists_exp_type_of_mul_exp_abs_im hC₀ hbd

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-- Real Poisson integral representation of `PaperLib.Real.besselA ν x` for `-1 / 2 < ν`
and `x : ℝ`. -/
theorem besselA_eq_poisson_integral {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    besselA ν x = Real.Gamma (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * cos (x * t) := by
  have hc := congrArg Complex.re (Complex.besselA_eq_poisson_integral hν (x : ℂ))
  have hint : (∫ t in (-1 : ℝ)..1,
      (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * Complex.cos ((x : ℂ) * (t : ℂ))).re =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * cos (x * t) := by
    have heq : (fun t : ℝ ↦
        (((1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) * Complex.cos ((x : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ (((1 - t ^ 2) ^ (ν - 1 / 2) * cos (x * t) : ℝ) : ℂ) := by
      ext t
      rw [show (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
        Complex.ofReal_mul]
    rw [heq, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [← besselA_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hint] at hc
  exact hc

/-- Uniform bound `|PaperLib.Real.besselA ν x| ≤ 1` for `-1 / 2 < ν` and `x : ℝ`. -/
theorem abs_besselA_le_one {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) : |besselA ν x| ≤ 1 := by
  have h := Complex.norm_besselA_le_exp_abs_im hν (x : ℂ)
  rw [← ofReal_besselA, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero,
    Real.exp_zero] at h
  exact h

/-- **Shift identity** for `PaperLib.Real.besselA`: for `-1 < ν` and `x : ℝ`,
`A_ν(x) = A_{ν + 1}(x) - x^2 / (4 (ν + 1) (ν + 2)) * A_{ν + 2}(x)`. -/
theorem besselA_shift_identity {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    besselA ν x = besselA (ν + 1) x - x ^ 2 / (4 * (ν + 1) * (ν + 2)) * besselA (ν + 2) x := by
  have hν1 : (ν : ℂ) + 1 ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  have hν2 : (ν : ℂ) + 2 ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  have hc := Complex.besselA_shift_identity hν1 hν2 (x : ℂ)
  rw [← ofReal_besselA,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 2 = ((ν + 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_besselA, ← ofReal_besselA] at hc
  exact Complex.ofReal_injective (by push_cast at hc ⊢; exact hc)

end PaperLib.Real

end
