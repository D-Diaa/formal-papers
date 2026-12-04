module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normalized Sinc Kernel, Sinc Covariance Matrices, and Principal Square Roots

This module develops the normalized cardinal sine kernel `PaperLib.Real.normalizedSinc`, real and
complex sinc Gram/covariance matrices `PaperLib.Matrix.sincMatrix` and
`PaperLib.Matrix.sincMatrixC`, their spectral integral representations, positive semidefiniteness,
strict positive definiteness on distinct sampling nodes via Vandermonde differentiation at the
origin, principal positive semidefinite square roots via the continuous functional calculus, uniform
linear grids, and `Fin 2` non-vacuity and rank-deficiency witnesses.

## Main declarations

* `PaperLib.Real.normalizedSinc`, `PaperLib.Real.normalizedSinc_def`,
  `PaperLib.Real.normalizedSinc_zero`, `PaperLib.Real.normalizedSinc_of_ne_zero`,
  `PaperLib.Real.normalizedSinc_neg`, `PaperLib.Real.abs_normalizedSinc_le_one`,
  `PaperLib.Real.normalizedSinc_le_one`, `PaperLib.Real.neg_one_le_normalizedSinc`,
  `PaperLib.Real.continuous_normalizedSinc`, `PaperLib.Real.normalizedSinc_pos`,
  `PaperLib.Real.normalizedSinc_lt_one`, `PaperLib.Real.normalizedSinc_int`,
  `PaperLib.Real.normalizedSinc_eq_integral_cos`,
  `PaperLib.Real.normalizedSinc_eq_integral_exp`: normalized sinc function $\mathrm{sinc}(\pi x)$
  and its cosine and complex exponential spectral integral representations on $[-1, 1]$.
* `PaperLib.Matrix.sincKernel`, `PaperLib.Matrix.sincMatrix`,
  `PaperLib.Matrix.sincMatrixC`, `PaperLib.Matrix.isSymm_sincMatrix`,
  `PaperLib.Matrix.isHermitian_sincMatrix`, `PaperLib.Matrix.isHermitian_sincMatrixC`,
  `PaperLib.Matrix.sincMatrix_diag`,
  `PaperLib.Matrix.sincMatrixC_diag`, `PaperLib.Matrix.trace_sincMatrix`,
  `PaperLib.Matrix.trace_sincMatrixC`: real and complex sinc kernel matrices, symmetry/Hermiticity,
  unit diagonal, and trace.
* `PaperLib.Matrix.dotProduct_mulVec_sincMatrix`, `PaperLib.Matrix.dotProduct_mulVec_sincMatrixC`,
  `PaperLib.Matrix.posSemidef_sincMatrix`, `PaperLib.Matrix.posSemidef_sincMatrixC`: quadratic
  form spectral integral formulas and positive semidefiniteness for arbitrary node configurations.
* `PaperLib.Matrix.posDef_sincMatrix`, `PaperLib.Matrix.posDef_sincMatrixC`,
  `PaperLib.Matrix.det_sincMatrix_pos`: strict positive definiteness and determinant positivity for
  nonzero bandwidth `c ≠ 0` and injective nodes `u : ι → ℝ`.
* `PaperLib.Matrix.sincMatrixSqrt`, `PaperLib.Matrix.sincMatrixSqrt_def`,
  `PaperLib.Matrix.posSemidef_sincMatrixSqrt`, `PaperLib.Matrix.isHermitian_sincMatrixSqrt`,
  `PaperLib.Matrix.sincMatrixSqrt_mul_self`,
  `PaperLib.Matrix.conjTranspose_sincMatrixSqrt_mul_self`: principal positive semidefinite square
  root `CFC.sqrt (PaperLib.Matrix.sincMatrixC u c)`.
* `PaperLib.Matrix.uniformGrid`, `PaperLib.Matrix.injective_uniformGrid`,
  `PaperLib.Matrix.posDef_sincMatrix_uniformGrid`,
  `PaperLib.Matrix.posDef_sincMatrixC_uniformGrid`,
  `PaperLib.Matrix.exists_posDef_sincMatrix_finTwo`,
  `PaperLib.Matrix.exists_posSemidef_not_posDef_sincMatrix_finTwo`: uniform linear grids and
  `Fin 2` positive-definite and rank-`1` coincident-node sharpness witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder Interval Matrix Topology

namespace PaperLib

namespace Real

open _root_.Real

/-! ### Normalized sinc function and spectral integral representation -/

/-- The normalized cardinal sine function $\mathrm{sinc}(\pi x)$, equal to $\sin(\pi x)/(\pi x)$
for `x ≠ 0` and `1` at `x = 0`. -/
@[expose, pp_nodot]
noncomputable def normalizedSinc (x : ℝ) : ℝ :=
  sinc (π * x)

/-- Definitional unfolding of `PaperLib.Real.normalizedSinc`. -/
theorem normalizedSinc_def (x : ℝ) : normalizedSinc x = sinc (π * x) := rfl

/-- Value of `Real.normalizedSinc` at `0`. -/
@[simp, grind =]
theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp [normalizedSinc]

/-- Away from `0`, `Real.normalizedSinc x` equals `Real.sin (π * x) / (π * x)`. -/
theorem normalizedSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normalizedSinc x = sin (π * x) / (π * x) :=
  sinc_of_ne_zero (mul_ne_zero pi_ne_zero hx)

/-- `Real.normalizedSinc` is an even function on `ℝ`. -/
@[simp]
theorem normalizedSinc_neg (x : ℝ) : normalizedSinc (-x) = normalizedSinc x := by
  rw [normalizedSinc_def, mul_neg, sinc_neg, ← normalizedSinc_def]

/-- Global modulus bound `|Real.normalizedSinc x| ≤ 1` for all `x : ℝ`. -/
theorem abs_normalizedSinc_le_one (x : ℝ) : |normalizedSinc x| ≤ 1 :=
  abs_sinc_le_one (π * x)

/-- Global upper bound `Real.normalizedSinc x ≤ 1` for all `x : ℝ`. -/
theorem normalizedSinc_le_one (x : ℝ) : normalizedSinc x ≤ 1 :=
  sinc_le_one (π * x)

/-- Global lower bound `-1 ≤ Real.normalizedSinc x` for all `x : ℝ`. -/
theorem neg_one_le_normalizedSinc (x : ℝ) : -1 ≤ normalizedSinc x :=
  neg_one_le_sinc (π * x)

/-- `Real.normalizedSinc` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_normalizedSinc : Continuous normalizedSinc :=
  continuous_sinc.comp (continuous_const.mul continuous_id)

/-- `Real.normalizedSinc` is strictly positive on `(-1, 1)`. -/
theorem normalizedSinc_pos {x : ℝ} (hx : |x| < 1) : 0 < normalizedSinc x := by
  rw [normalizedSinc_def]
  refine sinc_pos ?_
  rw [abs_mul, abs_of_pos pi_pos]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hx pi_pos

/-- Away from `0`, `Real.normalizedSinc x < 1` strictly. -/
theorem normalizedSinc_lt_one {x : ℝ} (hx : x ≠ 0) : normalizedSinc x < 1 := by
  wlog hx0 : 0 < x
  · have hneg : 0 < -x := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hx0) hx)
    simpa only [normalizedSinc_neg] using this (neg_ne_zero.mpr hx) hneg
  have hpx : 0 < π * x := mul_pos pi_pos hx0
  rw [normalizedSinc_of_ne_zero hx, div_lt_one hpx]
  exact sin_lt hpx

/-- At integer points `n : ℤ`, `Real.normalizedSinc n` vanishes for `n ≠ 0` and equals `1` at
`n = 0`. -/
theorem normalizedSinc_int (n : ℤ) :
    normalizedSinc (n : ℝ) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hsin : sin (π * (n : ℝ)) = 0 := by
      rw [mul_comm]
      exact sin_int_mul_pi n
    simp [hn, normalizedSinc_of_ne_zero (Int.cast_ne_zero.mpr hn), hsin]

/-- Spectral cosine integral representation of `Real.normalizedSinc`:
`Real.normalizedSinc x = (1 / 2) * ∫ t in (-1 : ℝ)..1, Real.cos (π * x * t)`. -/
theorem normalizedSinc_eq_integral_cos (x : ℝ) :
    normalizedSinc x = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, cos (π * x * t) := by
  rw [normalizedSinc_def, sinc_eq_half_integral_cos (π * x), one_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_comm]

/-- Spectral complex exponential integral representation of `Real.normalizedSinc`:
`(Real.normalizedSinc x : ℂ) = (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, exp (I * π * x * t)`. -/
theorem normalizedSinc_eq_integral_exp (x : ℝ) :
    (normalizedSinc x : ℂ) =
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * π * x * t) := by
  have hcos : (∫ t in (-1 : ℝ)..1, (cos (π * x * t) : ℂ)) =
      ((∫ t in (-1 : ℝ)..1, cos (π * x * t) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have hsin : ∫ t in (-1 : ℝ)..1, sin (π * x * t) = 0 := by
    by_cases hx : x = 0
    · subst hx
      simp
    · let G : ℝ → ℝ := fun t ↦ -cos (π * x * t) / (π * x)
      have hpx : π * x ≠ 0 := mul_ne_zero pi_ne_zero hx
      have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt G (sin (π * x * t)) t := fun t _ ↦ by
        have h := (((hasDerivAt_id' t).const_mul (π * x)).cos.neg).div_const (π * x)
        convert h using 1
        field_simp [hpx]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ sin (π * x * t)).intervalIntegrable _ _)]
      simp [G, cos_neg]
  have hsinC : (∫ t in (-1 : ℝ)..1, Complex.I * (sin (π * x * t) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hsin,
      Complex.ofReal_zero, mul_zero]
  have heq : (fun t : ℝ ↦ Complex.exp (Complex.I * π * x * t)) =
      fun t : ℝ ↦ (cos (π * x * t) : ℂ) + Complex.I * (sin (π * x * t) : ℂ) := by
    ext t
    rw [show Complex.I * (π : ℂ) * (x : ℂ) * (t : ℂ) = ((π * x * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [heq, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ ↦ (cos (π * x * t) : ℂ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.I * (sin (π * x * t) : ℂ)).intervalIntegrable
      _ _)]
  rw [hcos, hsinC, add_zero, normalizedSinc_eq_integral_cos]
  push_cast
  ring

end Real

namespace Matrix

open _root_.Matrix

/-! ### Sinc kernel and real/complex sinc matrices -/

/-- The normalized sinc kernel `sincKernel c x y = PaperLib.Real.normalizedSinc (c * (x - y))` with
bandwidth scaling parameter `c : ℝ`. -/
@[expose] noncomputable def sincKernel (c x y : ℝ) : ℝ :=
  Real.normalizedSinc (c * (x - y))

/-- Definitional unfolding of `PaperLib.Matrix.sincKernel`. -/
theorem sincKernel_def (c x y : ℝ) :
    sincKernel c x y = Real.normalizedSinc (c * (x - y)) := rfl

/-- Evaluating `PaperLib.Matrix.sincKernel` on the diagonal `x = y` yields `1`. -/
@[simp, grind =]
theorem sincKernel_self (c x : ℝ) : sincKernel c x x = 1 := by
  simp [sincKernel]

/-- Symmetry of `PaperLib.Matrix.sincKernel`: `sincKernel c y x = sincKernel c x y`. -/
theorem sincKernel_symm (c x y : ℝ) : sincKernel c y x = sincKernel c x y := by
  rw [sincKernel_def, sincKernel_def, show c * (y - x) = -(c * (x - y)) by ring,
    Real.normalizedSinc_neg]

/-- Global entrywise bound `|sincKernel c x y| ≤ 1`. -/
theorem abs_sincKernel_le_one (c x y : ℝ) : |sincKernel c x y| ≤ 1 :=
  Real.abs_normalizedSinc_le_one _

/-- Real sinc Gram/covariance matrix associated with sampling nodes `u : ι → ℝ` and bandwidth
parameter `c : ℝ`, with entries `(i, j) ↦ PaperLib.Real.normalizedSinc (c * (u i - u j))`. -/
@[expose] noncomputable def sincMatrix {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    _root_.Matrix ι ι ℝ :=
  _root_.Matrix.of fun i j ↦ sincKernel c (u i) (u j)

/-- Definitional unfolding of `PaperLib.Matrix.sincMatrix`. -/
theorem sincMatrix_def {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    sincMatrix u c = _root_.Matrix.of fun i j ↦ sincKernel c (u i) (u j) := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.sincMatrix`. -/
@[simp, grind =]
theorem sincMatrix_apply {ι : Type*} (u : ι → ℝ) (c : ℝ) (i j : ι) :
    sincMatrix u c i j = sincKernel c (u i) (u j) := rfl

/-- Complex lift of `PaperLib.Matrix.sincMatrix u c` into `Matrix ι ι ℂ`. -/
@[expose] noncomputable def sincMatrixC {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    _root_.Matrix ι ι ℂ :=
  (sincMatrix u c).map Complex.ofReal

/-- Definitional unfolding of `PaperLib.Matrix.sincMatrixC`. -/
theorem sincMatrixC_def {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    sincMatrixC u c = (sincMatrix u c).map Complex.ofReal := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.sincMatrixC`. -/
@[simp, grind =]
theorem sincMatrixC_apply {ι : Type*} (u : ι → ℝ) (c : ℝ) (i j : ι) :
    sincMatrixC u c i j = (sincKernel c (u i) (u j) : ℂ) := rfl

/-- `PaperLib.Matrix.sincMatrix u c` is symmetric for any nodes `u` and parameter `c`. -/
theorem isSymm_sincMatrix {ι : Type*} (u : ι → ℝ) (c : ℝ) : (sincMatrix u c).IsSymm := by
  ext i j
  simp [sincKernel_symm]

/-- `PaperLib.Matrix.sincMatrix u c` is Hermitian for any nodes `u` and parameter `c`. -/
theorem isHermitian_sincMatrix {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    (sincMatrix u c).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_sincMatrix u c)

/-- `PaperLib.Matrix.sincMatrixC u c` is Hermitian for any nodes `u` and parameter `c`. -/
theorem isHermitian_sincMatrixC {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    (sincMatrixC u c).IsHermitian := by
  ext i j
  simp [sincKernel_symm]

/-- Every diagonal entry of `PaperLib.Matrix.sincMatrix u c` equals `1`. -/
theorem sincMatrix_diag {ι : Type*} (u : ι → ℝ) (c : ℝ) (i : ι) :
    sincMatrix u c i i = 1 := by
  simp

/-- Every diagonal entry of `PaperLib.Matrix.sincMatrixC u c` equals `1`. -/
theorem sincMatrixC_diag {ι : Type*} (u : ι → ℝ) (c : ℝ) (i : ι) :
    sincMatrixC u c i i = 1 := by
  simp

/-- The trace of `PaperLib.Matrix.sincMatrix u c` equals `Fintype.card ι`. -/
@[simp]
theorem trace_sincMatrix {ι : Type*} [Fintype ι] (u : ι → ℝ) (c : ℝ) :
    _root_.Matrix.trace (sincMatrix u c) = Fintype.card ι := by
  simp [_root_.Matrix.trace]

/-- The trace of `PaperLib.Matrix.sincMatrixC u c` equals `Fintype.card ι`. -/
@[simp]
theorem trace_sincMatrixC {ι : Type*} [Fintype ι] (u : ι → ℝ) (c : ℝ) :
    _root_.Matrix.trace (sincMatrixC u c) = Fintype.card ι := by
  simp [_root_.Matrix.trace]

/-! ### Spectral quadratic form representations and positive semidefiniteness -/

/-- Spectral exponential integral identity for the complex quadratic form of
`PaperLib.Matrix.sincMatrixC`: `star v ⬝ᵥ (sincMatrixC u c *ᵥ v)` equals
`(1 / 2) * ∫ t in (-1)..1, ‖∑ i, star (v i) * exp (I * π * c * u i * t)‖ ^ 2`. -/
theorem dotProduct_mulVec_sincMatrixC {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (c : ℝ) (v : ι → ℂ) :
    star v ⬝ᵥ (sincMatrixC u c *ᵥ v) =
      ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
        ‖∑ i : ι, star (v i) * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)‖ ^ 2 :
          ℂ) := by
  let φ : ι → ℝ → ℂ := fun i t ↦
    star (v i) * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)
  have hterm : ∀ i j : ι, ∀ t : ℝ,
      φ i t * star (φ j t) =
        star (v i) * v j * Complex.exp (Complex.I * _root_.Real.pi * (c * (u i - u j)) * t) := by
    intro i j t
    have hconj_exp : star (Complex.exp (Complex.I * _root_.Real.pi * c * u j * t)) =
        Complex.exp (-Complex.I * _root_.Real.pi * c * u j * t) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_mul]
    simp only [φ, star_mul, star_star, hconj_exp]
    calc
      star (v i) * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t) *
          (Complex.exp (-Complex.I * _root_.Real.pi * c * u j * t) * v j)
          = star (v i) * v j *
              (Complex.exp (Complex.I * _root_.Real.pi * c * u i * t) *
                Complex.exp (-Complex.I * _root_.Real.pi * c * u j * t)) := by ring
      _ = star (v i) * v j *
            Complex.exp (Complex.I * _root_.Real.pi * (c * (u i - u j)) * t) := by
            rw [← Complex.exp_add]
            congr 2
            ring
  have hnormSq : ∀ t : ℝ,
      ((‖∑ i : ι, φ i t‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι,
          star (v i) * v j * Complex.exp (Complex.I * _root_.Real.pi * (c * (u i - u j)) * t) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact hterm i j t
  have hint : ∀ i j : ι, IntervalIntegrable
      (fun t : ℝ ↦ star (v i) * v j *
        Complex.exp (Complex.I * _root_.Real.pi * (c * (u i - u j)) * t)) volume (-1) 1 :=
    fun i j ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_outer : ∀ i : ι, IntervalIntegrable (fun t : ℝ ↦ ∑ j : ι,
      star (v i) * v j * Complex.exp (Complex.I * _root_.Real.pi * (c * (u i - u j)) * t))
      volume (-1) 1 := fun i ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hR : ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, ‖∑ i : ι, φ i t‖ ^ 2 : ℂ) =
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, ((‖∑ i : ι, φ i t‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    push_cast
    rfl
  rw [hR]
  simp_rw [hnormSq]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_outer i]
  simp_rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint _ j,
    intervalIntegral.integral_const_mul, Finset.mul_sum]
  have hid : ∀ i j : ι,
      (1 / 2 : ℂ) * (star (v i) * v j *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * _root_.Real.pi * (c * (u i - u j)) * t)) =
        star (v i) * (sincMatrixC u c i j * v j) := by
    intro i j
    have hexp := Real.normalizedSinc_eq_integral_exp (c * (u i - u j))
    push_cast at hexp ⊢
    calc
      (1 / 2 : ℂ) * (star (v i) * v j *
          ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * _root_.Real.pi * (c * (u i - u j)) * t))
          = star (v i) * v j * ((1 / 2 : ℂ) *
              ∫ t in (-1 : ℝ)..1,
                Complex.exp (Complex.I * _root_.Real.pi * (c * (u i - u j)) * t)) := by
            ring
      _ = star (v i) * v j * (Real.normalizedSinc (c * (u i - u j)) : ℂ) := by
            rw [← hexp]
      _ = star (v i) * (sincMatrixC u c i j * v j) := by
            simp [sincKernel]
            ring
  simp_rw [hid]
  simp [dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]

/-- Spectral cosine/sine integral identity for the real quadratic form of
`PaperLib.Matrix.sincMatrix`: `star v ⬝ᵥ (sincMatrix u c *ᵥ v)` equals
`(1 / 2) * ∫ t in (-1)..1, ((∑ i, v i * cos (π * c * u i * t)) ^ 2 +`
`(∑ i, v i * sin (π * c * u i * t)) ^ 2)`. -/
theorem dotProduct_mulVec_sincMatrix {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (c : ℝ) (v : ι → ℝ) :
    star v ⬝ᵥ (sincMatrix u c *ᵥ v) =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
        ((∑ i : ι, v i * _root_.Real.cos (_root_.Real.pi * c * u i * t)) ^ 2 +
          (∑ i : ι, v i * _root_.Real.sin (_root_.Real.pi * c * u i * t)) ^ 2) := by
  let vC : ι → ℂ := fun i ↦ (v i : ℂ)
  have hC := dotProduct_mulVec_sincMatrixC u c vC
  have hLHS : ((star v ⬝ᵥ (sincMatrix u c *ᵥ v) : ℝ) : ℂ) = star vC ⬝ᵥ (sincMatrixC u c *ᵥ vC) := by
    simp [vC, dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
  have hintegrand : ∀ t : ℝ,
      ‖∑ i : ι, star (vC i) * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)‖ ^ 2 =
        (∑ i : ι, v i * _root_.Real.cos (_root_.Real.pi * c * u i * t)) ^ 2 +
          (∑ i : ι, v i * _root_.Real.sin (_root_.Real.pi * c * u i * t)) ^ 2 := by
    intro t
    have hsplit :
        (∑ i : ι, star (vC i) * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)) =
          ((∑ i : ι, v i * _root_.Real.cos (_root_.Real.pi * c * u i * t) : ℝ) : ℂ) +
            ((∑ i : ι, v i * _root_.Real.sin (_root_.Real.pi * c * u i * t) : ℝ) : ℂ) *
              Complex.I := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [vC, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      rw [show Complex.I * (_root_.Real.pi : ℂ) * (c : ℂ) * (u i : ℂ) * (t : ℂ) =
        ((_root_.Real.pi * c * u i * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [hsplit, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, pow_two, pow_two]
  rw [← hLHS] at hC
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  rw [hre]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ hintegrand t

private lemma finsupp_sum_sincMatrixC_eq {ι : Type*} (u : ι → ℝ) (c : ℝ) (x : ι →₀ ℂ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * sincMatrixC u c i j * xj) =
      star (fun i : x.support ↦ x i.1) ⬝ᵥ
        (sincMatrixC (fun i : x.support ↦ u i.1) c *ᵥ (fun i : x.support ↦ x i.1)) := by
  simp only [Finsupp.sum, dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sincMatrixC_apply, sincKernel_def, mul_assoc]

private lemma finsupp_sum_sincMatrix_eq {ι : Type*} (u : ι → ℝ) (c : ℝ) (x : ι →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * sincMatrix u c i j * xj) =
      star (fun i : x.support ↦ x i.1) ⬝ᵥ
        (sincMatrix (fun i : x.support ↦ u i.1) c *ᵥ (fun i : x.support ↦ x i.1)) := by
  simp only [Finsupp.sum, dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sincMatrix_apply, sincKernel_def, mul_assoc]

/-- `PaperLib.Matrix.sincMatrixC u c` is positive semidefinite for every node family `u` and
`c : ℝ`. -/
theorem posSemidef_sincMatrixC {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    (sincMatrixC u c).PosSemidef := by
  refine ⟨isHermitian_sincMatrixC u c, fun x ↦ ?_⟩
  rw [finsupp_sum_sincMatrixC_eq, dotProduct_mulVec_sincMatrixC]
  exact_mod_cast mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ sq_nonneg _)

/-- `PaperLib.Matrix.sincMatrix u c` is positive semidefinite for every node family `u` and
`c : ℝ`. -/
theorem posSemidef_sincMatrix {ι : Type*} (u : ι → ℝ) (c : ℝ) :
    (sincMatrix u c).PosSemidef := by
  refine ⟨isHermitian_sincMatrix u c, fun x ↦ ?_⟩
  rw [finsupp_sum_sincMatrix_eq, dotProduct_mulVec_sincMatrix]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ ?_)
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ### Strict positive definiteness on distinct nodes -/

private lemma iteratedDeriv_cexp_const_mul (a : ℂ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ Complex.exp (a * s)) t = a ^ k * Complex.exp (a * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : (iteratedDeriv k fun s : ℝ ↦ Complex.exp (a * s)) =
        fun s : ℝ ↦ a ^ k * Complex.exp (a * s) := funext ih
    rw [hfun]
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (a * s)) (Complex.exp (a * t) * a) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ a * (s : ℂ)) a t := by
        simpa using (hasDerivAt_id' t).ofReal_comp.const_mul a
      simpa using hlin.cexp
    convert (hexp.const_mul (a ^ k)).deriv using 1
    ring

private lemma eq_zero_of_integral_norm_sum_exp_eq_zero {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (c : ℝ) (hc : c ≠ 0) (hu : Function.Injective u) (w : ι → ℂ)
    (hint : ∫ t in (-1 : ℝ)..1,
      ‖∑ i : ι, w i * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)‖ ^ 2 = 0) :
    w = 0 := by
  let g : ℝ → ℂ := fun t ↦ ∑ i : ι, w i * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)
  have hcont : Continuous fun t : ℝ ↦ ‖g t‖ ^ 2 := by fun_prop
  have hg0 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, g t = 0 := by
    intro t ht
    by_contra hgt
    have hpos : 0 < ∫ s in (-1 : ℝ)..1, ‖g s‖ ^ 2 :=
      intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
        (fun _ _ ↦ sq_nonneg _)
        ⟨t, ⟨ht.1.le, ht.2.le⟩, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hgt)⟩
    exact hpos.ne' hint
  have hev : g =ᶠ[𝓝 (0 : ℝ)] 0 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (by norm_num)) hg0
  have hderiv0 : ∀ k : ℕ, iteratedDeriv k g 0 = 0 := fun k ↦ by
    rw [hev.iteratedDeriv_eq k]
    simp
  have hsum_pow : ∀ k : ℕ, ∑ i : ι, w i * (u i : ℂ) ^ k = 0 := by
    intro k
    have hcd : ∀ i ∈ Finset.univ,
        ContDiffAt ℝ k
          (fun s : ℝ ↦
            w i * Complex.exp (Complex.I * _root_.Real.pi * c * u i * Complex.ofRealCLM s))
          0 :=
      fun i _ ↦ (by fun_prop : ContDiff ℝ k _).contDiffAt
    have hiter : iteratedDeriv k g 0 =
        (Complex.I * _root_.Real.pi * c) ^ k * ∑ i : ι, w i * (u i : ℂ) ^ k := by
      change iteratedDeriv k (fun s : ℝ ↦ ∑ i ∈ Finset.univ,
        w i * Complex.exp (Complex.I * _root_.Real.pi * c * u i * Complex.ofRealCLM s)) 0 = _
      rw [iteratedDeriv_fun_sum hcd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDeriv_const_mul_field (w i)
        (fun s : ℝ ↦ Complex.exp (Complex.I * _root_.Real.pi * c * u i * Complex.ofRealCLM s))]
      have hcexp := iteratedDeriv_cexp_const_mul (Complex.I * _root_.Real.pi * c * u i) k 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hcexp
      simpa [Complex.ofRealCLM_apply] using
        congrArg (w i * ·) hcexp |>.trans (by ring)
    have hmul0 : (Complex.I * _root_.Real.pi * c) ^ k * ∑ i : ι, w i * (u i : ℂ) ^ k = 0 :=
      hiter.symm.trans (hderiv0 k)
    have hcoeff : (Complex.I * _root_.Real.pi * c) ^ k ≠ 0 :=
      pow_ne_zero k (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr _root_.Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hc))
    exact (mul_eq_zero.mp hmul0).resolve_left hcoeff
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let u' : Fin (Fintype.card ι) → ℂ := fun m ↦ (u (e.symm m) : ℂ)
  let w' : Fin (Fintype.card ι) → ℂ := fun m ↦ w (e.symm m)
  have hu' : Function.Injective u' :=
    Complex.ofReal_injective.comp (hu.comp e.symm.injective)
  have hw' : w' = 0 := by
    refine eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu' fun k ↦ ?_
    have heqv := Fintype.sum_equiv e.symm
      (fun m ↦ w' m * u' m ^ (k : ℕ)) (fun i ↦ w i * (u i : ℂ) ^ (k : ℕ))
      (fun m ↦ by simp [u', w'])
    exact heqv.trans (hsum_pow k)
  ext i
  have hwi : w' (e i) = 0 := congrFun hw' (e i)
  simpa [w'] using hwi

private theorem posDef_sincMatrixC_finite {ι : Type*} [Finite ι]
    (u : ι → ℝ) (c : ℝ) (hc : c ≠ 0) (hu : Function.Injective u) :
    (sincMatrixC u c).PosDef := by
  have := Fintype.ofFinite ι
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_sincMatrixC u c) fun v hv ↦ ?_
  rw [dotProduct_mulVec_sincMatrixC]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
      ‖∑ i : ι, star (v i) * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)‖ ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ sq_nonneg _)
  have hpos : 0 < (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
      ‖∑ i : ι, star (v i) * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)‖ ^ 2 := by
    refine lt_of_le_of_ne' hnonneg fun hzero ↦ hv ?_
    have hint : ∫ t in (-1 : ℝ)..1,
        ‖∑ i : ι, star (v i) * Complex.exp (Complex.I * _root_.Real.pi * c * u i * t)‖ ^ 2 = 0 := by
      linarith
    have hstar : (fun i ↦ star (v i)) = 0 :=
      eq_zero_of_integral_norm_sum_exp_eq_zero u c hc hu (fun i ↦ star (v i)) hint
    ext i
    exact star_eq_zero.mp (congrFun hstar i)
  exact_mod_cast hpos

/-- For nonzero bandwidth `c ≠ 0` and injective nodes `u : ι → ℝ`, `PaperLib.Matrix.sincMatrixC u c`
is strictly positive definite. -/
theorem posDef_sincMatrixC {ι : Type*}
    (u : ι → ℝ) (c : ℝ) (hc : c ≠ 0) (hu : Function.Injective u) :
    (sincMatrixC u c).PosDef := by
  refine ⟨isHermitian_sincMatrixC u c, fun x hx ↦ ?_⟩
  rw [finsupp_sum_sincMatrixC_eq]
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hv : (fun i : x.support ↦ x i.1) ≠ 0 := fun h ↦
    (Finsupp.mem_support_iff.mp hi₀) (congrFun h ⟨i₀, hi₀⟩)
  exact (posDef_sincMatrixC_finite (fun i : x.support ↦ u i.1) c hc
    (hu.comp Subtype.val_injective)).dotProduct_mulVec_pos hv

/-- For nonzero bandwidth `c ≠ 0` and injective nodes `u : ι → ℝ`, `PaperLib.Matrix.sincMatrix u c`
is strictly positive definite. -/
theorem posDef_sincMatrix {ι : Type*}
    (u : ι → ℝ) (c : ℝ) (hc : c ≠ 0) (hu : Function.Injective u) :
    (sincMatrix u c).PosDef := by
  refine ⟨isHermitian_sincMatrix u c, fun x hx ↦ ?_⟩
  rw [finsupp_sum_sincMatrix_eq]
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hv : (fun i : x.support ↦ x i.1) ≠ 0 := fun h ↦
    (Finsupp.mem_support_iff.mp hi₀) (congrFun h ⟨i₀, hi₀⟩)
  let vC : x.support → ℂ := fun i ↦ (x i.1 : ℂ)
  have hvC : vC ≠ 0 := fun h ↦ hv (funext fun i ↦ Complex.ofReal_injective (congrFun h i))
  have hposC := (posDef_sincMatrixC_finite (fun i : x.support ↦ u i.1) c hc
    (hu.comp Subtype.val_injective)).dotProduct_mulVec_pos hvC
  have hLHS : ((star (fun i : x.support ↦ x i.1) ⬝ᵥ
      (sincMatrix (fun i : x.support ↦ u i.1) c *ᵥ (fun i : x.support ↦ x i.1)) : ℝ) : ℂ) =
      star vC ⬝ᵥ (sincMatrixC (fun i : x.support ↦ u i.1) c *ᵥ vC) := by
    simp [vC, dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
  rw [← hLHS] at hposC
  exact_mod_cast hposC

/-- For nonzero bandwidth `c ≠ 0` and injective nodes `u : ι → ℝ`, the determinant of
`PaperLib.Matrix.sincMatrix u c` is strictly positive. -/
theorem det_sincMatrix_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (c : ℝ) (hc : c ≠ 0) (hu : Function.Injective u) :
    0 < (sincMatrix u c).det :=
  (posDef_sincMatrix u c hc hu).det_pos

/-! ### Principal positive semidefinite square root -/

section SincMatrixSqrt

open scoped MatrixOrder

/-- The principal positive semidefinite square root of `PaperLib.Matrix.sincMatrixC u c`, defined
via the continuous functional calculus `CFC.sqrt (PaperLib.Matrix.sincMatrixC u c)`. -/
@[expose] noncomputable def sincMatrixSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (c : ℝ) : _root_.Matrix ι ι ℂ :=
  CFC.sqrt (sincMatrixC u c)

/-- Definitional unfolding of `PaperLib.Matrix.sincMatrixSqrt`. -/
theorem sincMatrixSqrt_def {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (c : ℝ) :
    sincMatrixSqrt u c = CFC.sqrt (sincMatrixC u c) := rfl

/-- `PaperLib.Matrix.sincMatrixSqrt u c` is positive semidefinite. -/
theorem posSemidef_sincMatrixSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (c : ℝ) :
    (sincMatrixSqrt u c).PosSemidef :=
  _root_.Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (sincMatrixC u c))

/-- `PaperLib.Matrix.sincMatrixSqrt u c` is Hermitian. -/
theorem isHermitian_sincMatrixSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (c : ℝ) :
    (sincMatrixSqrt u c).IsHermitian :=
  (posSemidef_sincMatrixSqrt u c).isHermitian

/-- Squaring `PaperLib.Matrix.sincMatrixSqrt u c` recovers `PaperLib.Matrix.sincMatrixC u c`. -/
theorem sincMatrixSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (c : ℝ) :
    sincMatrixSqrt u c * sincMatrixSqrt u c = sincMatrixC u c :=
  CFC.sqrt_mul_sqrt_self (sincMatrixC u c)
    (_root_.Matrix.nonneg_iff_posSemidef.mpr (posSemidef_sincMatrixC u c))

/-- Gram factorization `(sincMatrixSqrt u c)ᴴ * sincMatrixSqrt u c = sincMatrixC u c`. -/
theorem conjTranspose_sincMatrixSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (c : ℝ) :
    (sincMatrixSqrt u c)ᴴ * sincMatrixSqrt u c = sincMatrixC u c := by
  rw [(isHermitian_sincMatrixSqrt u c).eq, sincMatrixSqrt_mul_self]

end SincMatrixSqrt

/-! ### Uniform linear grids and `Fin 2` witnesses -/

/-- Uniform linear sampling grid `m ↦ (m : ℝ) * d` on `Fin M` with step size `d : ℝ`. -/
@[expose] def uniformGrid (M : ℕ) (d : ℝ) : Fin M → ℝ :=
  fun m ↦ (m.val : ℝ) * d

/-- Definitional unfolding of `PaperLib.Matrix.uniformGrid`. -/
theorem uniformGrid_def (M : ℕ) (d : ℝ) :
    uniformGrid M d = fun m ↦ (m.val : ℝ) * d := rfl

/-- Pointwise evaluation of `PaperLib.Matrix.uniformGrid`. -/
@[simp, grind =]
theorem uniformGrid_apply (M : ℕ) (d : ℝ) (m : Fin M) :
    uniformGrid M d m = (m.val : ℝ) * d := rfl

/-- For any nonzero step `d ≠ 0`, `PaperLib.Matrix.uniformGrid M d` is injective. -/
theorem injective_uniformGrid {M : ℕ} {d : ℝ} (hd : d ≠ 0) :
    Function.Injective (uniformGrid M d) := by
  intro i j hij
  simp only [uniformGrid_apply] at hij
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hd hij))

/-- Toeplitz entry formula for the sinc matrix on `PaperLib.Matrix.uniformGrid M d`. -/
theorem sincMatrix_uniformGrid_apply (M : ℕ) (c d : ℝ) (i j : Fin M) :
    sincMatrix (uniformGrid M d) c i j =
      Real.normalizedSinc (c * d * ((i.val : ℝ) - (j.val : ℝ))) := by
  simp only [sincMatrix_apply, sincKernel_def, uniformGrid_apply]
  ring_nf

/-- For nonzero bandwidth `c ≠ 0` and nonzero grid step `d ≠ 0`, the uniform-grid sinc matrix
`PaperLib.Matrix.sincMatrix (PaperLib.Matrix.uniformGrid M d) c` is strictly positive definite. -/
theorem posDef_sincMatrix_uniformGrid {M : ℕ} {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (sincMatrix (uniformGrid M d) c).PosDef :=
  posDef_sincMatrix (uniformGrid M d) c hc (injective_uniformGrid hd)

/-- For nonzero bandwidth `c ≠ 0` and nonzero grid step `d ≠ 0`, the complex uniform-grid sinc
matrix `PaperLib.Matrix.sincMatrixC (PaperLib.Matrix.uniformGrid M d) c` is strictly positive
definite. -/
theorem posDef_sincMatrixC_uniformGrid {M : ℕ} {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (sincMatrixC (uniformGrid M d) c).PosDef :=
  posDef_sincMatrixC (uniformGrid M d) c hc (injective_uniformGrid hd)

/-- On coincident nodes `u = fun _ ↦ x₀`, `PaperLib.Matrix.sincMatrix u c` is the rank-`≤ 1`
all-ones matrix `Matrix.vecMulVec 1 1`. -/
theorem sincMatrix_const_eq_vecMulVec {ι : Type*} (x₀ c : ℝ) :
    sincMatrix (fun _ : ι ↦ x₀) c = _root_.Matrix.vecMulVec 1 1 := by
  ext i j
  simp [sincKernel, _root_.Matrix.vecMulVec_apply]

/-- Non-vacuity witness on `Fin 2`: `u = uniformGrid 2 (1 / 2)` and `c = 1` yield a strictly
positive-definite `2 × 2` sinc matrix `R = sincMatrix u c` with `0 < R 0 1 < 1`
(specifically `R 0 1 = 2 / π`). -/
theorem exists_posDef_sincMatrix_finTwo :
    ∃ (u : Fin 2 → ℝ) (c : ℝ),
      0 < sincMatrix u c 0 1 ∧ sincMatrix u c 0 1 < 1 ∧ (sincMatrix u c).PosDef := by
  refine ⟨uniformGrid 2 (1 / 2), 1, ?_, ?_,
    posDef_sincMatrix_uniformGrid one_ne_zero (by norm_num)⟩
  · rw [sincMatrix_uniformGrid_apply]
    exact Real.normalizedSinc_pos (by norm_num)
  · rw [sincMatrix_uniformGrid_apply]
    exact Real.normalizedSinc_lt_one (by norm_num)

/-- Sharpness witness on `Fin 2`: coincident grid points `u = 0` and `c = 1` yield a rank-`1`
sinc matrix `R = sincMatrix u c` that is positive semidefinite yet not positive definite. -/
theorem exists_posSemidef_not_posDef_sincMatrix_finTwo :
    ∃ (u : Fin 2 → ℝ) (c : ℝ),
      (sincMatrix u c).PosSemidef ∧ ¬ (sincMatrix u c).PosDef ∧ (sincMatrix u c).rank = 1 := by
  let u : Fin 2 → ℝ := 0
  refine ⟨u, 1, posSemidef_sincMatrix u 1, ?_, ?_⟩
  · intro hpd
    let v : Fin 2 → ℝ := ![1, -1]
    have hv : v ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      norm_num [v] at h00
    have hpos := hpd.dotProduct_mulVec_pos hv
    have hzero : star v ⬝ᵥ (sincMatrix u 1 *ᵥ v) = 0 := by
      simp [u, v, dotProduct, mulVec, Fin.sum_univ_two]
    linarith
  · have heq : sincMatrix u 1 = _root_.Matrix.vecMulVec (1 : Fin 2 → ℝ) 1 :=
      sincMatrix_const_eq_vecMulVec 0 1
    have hle : (sincMatrix u 1).rank ≤ 1 := by
      rw [heq]
      exact _root_.Matrix.rank_vecMulVec_le 1 1
    have hge : 1 ≤ (sincMatrix u 1).rank := by
      rw [_root_.Matrix.rank, Submodule.one_le_finrank_iff]
      intro hbot
      have hmem : (sincMatrix u 1) *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) ∈
          LinearMap.range (sincMatrix u 1).mulVecLin :=
        ⟨fun _ ↦ 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem 0
      simp [u, mulVec] at h0
    exact Nat.le_antisymm hle hge

end Matrix

end PaperLib
