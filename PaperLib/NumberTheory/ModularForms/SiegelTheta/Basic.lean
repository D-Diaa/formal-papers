module

public import PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Siegel–Jacobi Theta Series of Arbitrary Degree

This module introduces the normalized complex exponential `PaperLib.Complex.expTwoPiI`,
characterizes low-degree membership in the Siegel upper half-space (`Fin 1` and `Fin 2`, plus
embedding of `UpperHalfPlane`), defines the general Siegel–Jacobi theta series
`PaperLib.ModularForm.siegelJacobiTheta`, proves unconditional absolute convergence on
`Matrix.PosDef` × `Matrix.IsSiegelUpperHalf` via matrix quadratic coercivity, establishes
characteristic-shift, congruence, scaling, block-diagonal, and Kronecker factorizations, and
bridges to `AlgebraicGeometry.riemannTheta`.

## Main declarations

- `PaperLib.Complex.expTwoPiI`, `PaperLib.Complex.expTwoPiI_def`,
  `PaperLib.Complex.norm_expTwoPiI`: normalized complex exponential `e(x) = exp(2π i x)` and
  algebraic/norm API (`expTwoPiI_zero`, `expTwoPiI_add`, `expTwoPiI_sub`, `expTwoPiI_neg`,
  `expTwoPiI_intCast`, `expTwoPiI_natCast`, `expTwoPiI_one`, `expTwoPiI_ne_zero`,
  `expTwoPiI_mul_natCast`, `expTwoPiI_pow`, `norm_expTwoPiI_ofReal`,
  `expTwoPiI_eq_one_of_intCast`).
- `PaperLib.Matrix.isSiegelUpperHalf_fin_one_iff`,
  `PaperLib.Matrix.isSiegelUpperHalf_fin_two_iff`,
  `PaperLib.Matrix.isSiegelUpperHalf_of_upperHalfPlane`: degree-1 and degree-2 characterizations
  of `Matrix.IsSiegelUpperHalf` and embedding of `UpperHalfPlane`.
- `PaperLib.ModularForm.siegelJacobiThetaTerm`, `PaperLib.ModularForm.siegelJacobiThetaTerm_def`,
  `PaperLib.ModularForm.siegelJacobiTheta`, `PaperLib.ModularForm.siegelJacobiTheta_def`,
  `PaperLib.Matrix.PosDef.exists_pos_trace_mul_transpose_mul_le`,
  `PaperLib.ModularForm.summable_norm_siegelJacobiThetaTerm`,
  `PaperLib.ModularForm.summable_siegelJacobiThetaTerm`: Siegel–Jacobi theta series, quadratic
  trace coercivity, and unconditional absolute convergence.
- `PaperLib.ModularForm.siegelJacobiTheta_add_char`,
  `PaperLib.ModularForm.siegelJacobiTheta_pow_eq_of_add_char`,
  `PaperLib.ModularForm.siegelJacobiTheta_conj_int`,
  `PaperLib.ModularForm.siegelJacobiTheta_smul`,
  `PaperLib.ModularForm.siegelJacobiTheta_kronecker_one`,
  `PaperLib.ModularForm.siegelJacobiTheta_fromBlocks_diag`,
  `PaperLib.ModularForm.siegelJacobiTheta_fin_one_eq_riemannTheta`,
  `PaperLib.ModularForm.siegelJacobiTheta_one_I_smul_one_zero_ne_zero`,
  `PaperLib.ModularForm.not_summable_siegelJacobiThetaTerm_zero`: characteristic shift laws,
  integral congruence invariance, scaling, Kronecker and block-diagonal factorizations, Riemann
  theta bridge, and positive/negative witnesses.
-/

public section

open scoped BigOperators Kronecker Matrix MatrixGroups UpperHalfPlane

/-! ### 1. Normalized Complex Exponential `PaperLib.Complex.expTwoPiI` -/

namespace PaperLib.Complex

open _root_.Complex

/-- Normalized complex exponential `e(x) = exp(2π i x)`. -/
noncomputable def expTwoPiI (x : ℂ) : ℂ :=
  exp (2 * Real.pi * I * x)

/-- Definitional unfolding for `PaperLib.Complex.expTwoPiI`. -/
theorem expTwoPiI_def (x : ℂ) : expTwoPiI x = exp (2 * Real.pi * I * x) := (rfl)

/-- Evaluation `e(0) = 1`. -/
@[simp, grind =]
theorem expTwoPiI_zero : expTwoPiI 0 = 1 := by
  simp [expTwoPiI_def]

/-- Multiplicativity `e(x + y) = e(x) * e(y)`. -/
@[simp, grind =]
theorem expTwoPiI_add (x y : ℂ) : expTwoPiI (x + y) = expTwoPiI x * expTwoPiI y := by
  simp [expTwoPiI_def, mul_add, exp_add]

/-- Quotient law `e(x - y) = e(x) / e(y)`. -/
@[simp, grind =]
theorem expTwoPiI_sub (x y : ℂ) : expTwoPiI (x - y) = expTwoPiI x / expTwoPiI y := by
  simp [expTwoPiI_def, mul_sub, exp_sub]

/-- Inversion law `e(-x) = e(x)⁻¹`. -/
@[simp, grind =]
theorem expTwoPiI_neg (x : ℂ) : expTwoPiI (-x) = (expTwoPiI x)⁻¹ := by
  simp [expTwoPiI_def, exp_neg]

/-- Periodicity at integers: `e(n) = 1` for `n : ℤ`. -/
@[simp, grind =]
theorem expTwoPiI_intCast (n : ℤ) : expTwoPiI (n : ℂ) = 1 := by
  rw [expTwoPiI_def, mul_comm]
  exact exp_int_mul_two_pi_mul_I n

/-- Periodicity at natural numbers: `e(n) = 1` for `n : ℕ`. -/
@[simp, grind =]
theorem expTwoPiI_natCast (n : ℕ) : expTwoPiI (n : ℂ) = 1 := by
  exact_mod_cast expTwoPiI_intCast n

/-- Periodicity at `1`: `e(1) = 1`. -/
@[simp, grind =]
theorem expTwoPiI_one : expTwoPiI 1 = 1 := by
  simpa using expTwoPiI_natCast 1

/-- Nonvanishing of `Complex.expTwoPiI`. -/
@[simp]
theorem expTwoPiI_ne_zero (x : ℂ) : expTwoPiI x ≠ 0 :=
  exp_ne_zero _

/-- Right natural-number scaling `e(x * n) = e(x) ^ n`. -/
@[simp, grind =]
theorem expTwoPiI_mul_natCast (x : ℂ) (n : ℕ) : expTwoPiI (x * n) = expTwoPiI x ^ n := by
  rw [expTwoPiI_def, expTwoPiI_def, ← exp_nat_mul]
  congr 1
  ring

/-- Power law `e(x) ^ n = e(x * n)`. -/
theorem expTwoPiI_pow (x : ℂ) (n : ℕ) : expTwoPiI x ^ n = expTwoPiI (x * n) :=
  (expTwoPiI_mul_natCast x n).symm

/-- Modulus formula `‖e(x)‖ = exp(-2π Im(x))` for `x : ℂ`. -/
theorem norm_expTwoPiI (x : ℂ) : ‖expTwoPiI x‖ = Real.exp (-2 * Real.pi * x.im) := by
  rw [expTwoPiI_def, norm_exp]
  congr 1
  simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, I_im,
    zero_mul, mul_im, add_zero, zero_sub]
  ring

/-- Unit modulus `‖e(x)‖ = 1` for real `x : ℝ`. -/
@[simp, grind =]
theorem norm_expTwoPiI_ofReal (x : ℝ) : ‖expTwoPiI x‖ = 1 := by
  rw [norm_expTwoPiI, ofReal_im, mul_zero, Real.exp_zero]

/-- Vanishing modulo `ℤ`: if `x = (n : ℂ)` for some `n : ℤ`, then `e(x) = 1`. -/
theorem expTwoPiI_eq_one_of_intCast {x : ℂ} {n : ℤ} (hx : x = n) : expTwoPiI x = 1 := by
  rw [hx, expTwoPiI_intCast]

end PaperLib.Complex

/-! ### 2. Low-Degree Siegel Upper Half-Space Characterizations -/

namespace PaperLib.Matrix

open _root_.Matrix

/-- A `1 × 1` complex matrix lies in the Siegel upper half-space iff its single entry has
strictly positive imaginary part. -/
theorem isSiegelUpperHalf_fin_one_iff (τ : Matrix (Fin 1) (Fin 1) ℂ) :
    τ.IsSiegelUpperHalf ↔ 0 < (τ 0 0).im := by
  rw [isSiegelUpperHalf_iff, posDef_fin_one_iff, map_apply]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- Embedding an upper half-plane point `τ : ℍ` as a `1 × 1` complex matrix yields an element of
the degree-`1` Siegel upper half-space. -/
theorem isSiegelUpperHalf_of_upperHalfPlane (τ : ℍ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ (τ : ℂ)).IsSiegelUpperHalf :=
  (isSiegelUpperHalf_fin_one_iff _).mpr τ.im_pos

/-- A `2 × 2` complex matrix `τ` lies in the Siegel upper half-space iff `τ` is symmetric, both
diagonal entries have positive imaginary part, and `Im(τ₀₁)² < Im(τ₀₀) Im(τ₁₁)`. -/
theorem isSiegelUpperHalf_fin_two_iff (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    τ.IsSiegelUpperHalf ↔
      τ.IsSymm ∧ 0 < (τ 0 0).im ∧ 0 < (τ 1 1).im ∧ (τ 0 1).im ^ 2 < (τ 0 0).im * (τ 1 1).im := by
  rw [isSiegelUpperHalf_iff]
  constructor
  · rintro ⟨hsym, hpd⟩
    have h00 : 0 < (τ 0 0).im := hpd.diag_pos (i := 0)
    have h11 : 0 < (τ 1 1).im := hpd.diag_pos (i := 1)
    have hdet : 0 < (τ.map Complex.im).det := hpd.det_pos
    rw [det_fin_two] at hdet
    have h10 : (τ 1 0).im = (τ 0 1).im := (congrArg Complex.im (hsym.apply 1 0)).symm
    simp only [map_apply, h10] at hdet
    exact ⟨hsym, h00, h11, by nlinarith⟩
  · rintro ⟨hsym, h00, h11, hdet⟩
    refine ⟨hsym, PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (hsym.map Complex.im)) fun x hx ↦ ?_⟩
    have h10 : (τ 1 0).im = (τ 0 1).im := (congrArg Complex.im (hsym.apply 1 0)).symm
    have hquad :
        star x ⬝ᵥ (τ.map Complex.im *ᵥ x) =
          (τ 0 0).im * x 0 ^ 2 + 2 * (τ 0 1).im * x 0 * x 1 + (τ 1 1).im * x 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, h10]
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
      simp only [hx1, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    · have hmul :
          (τ 0 0).im * ((τ 0 0).im * x 0 ^ 2 + 2 * (τ 0 1).im * x 0 * x 1 + (τ 1 1).im * x 1 ^ 2) =
            ((τ 0 0).im * x 0 + (τ 0 1).im * x 1) ^ 2 +
              ((τ 0 0).im * (τ 1 1).im - (τ 0 1).im ^ 2) * x 1 ^ 2 := by ring
      have hpos :
          0 < (τ 0 0).im *
            ((τ 0 0).im * x 0 ^ 2 + 2 * (τ 0 1).im * x 0 * x 1 + (τ 1 1).im * x 1 ^ 2) := by
        rw [hmul]
        have hsq1 : 0 ≤ ((τ 0 0).im * x 0 + (τ 0 1).im * x 1) ^ 2 := sq_nonneg _
        have hsq2 : 0 < ((τ 0 0).im * (τ 1 1).im - (τ 0 1).im ^ 2) * x 1 ^ 2 := by
          exact mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hx1)
        linarith
      exact (mul_pos_iff_of_pos_left h00).mp hpos

end PaperLib.Matrix

/-! ### 3. Quadratic Coercivity, Siegel–Jacobi Theta Series, and Absolute Convergence -/

private lemma exists_pos_quadratic_lower_bound_real {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) :
    ∃ c > 0, ∀ x : Fin k → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, fun x ↦ by simp⟩
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let hH := hA.isHermitian
    let ev := hH.eigenvalues
    let U := hH.eigenvectorUnitary
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ev Finset.univ_nonempty
    refine ⟨ev i₀, hA.eigenvalues_pos i₀, fun x ↦ ?_⟩
    let y : Fin k → ℝ := (star (U : Matrix (Fin k) (Fin k) ℝ)) *ᵥ x
    have hy_norm : ∑ i, y i ^ 2 = ∑ i, x i ^ 2 := by
      have hUU : (U : Matrix (Fin k) (Fin k) ℝ) * (U : Matrix (Fin k) (Fin k) ℝ)ᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
      have h1 : y ⬝ᵥ y = x ⬝ᵥ x := by
        change ((U : Matrix (Fin k) (Fin k) ℝ)ᵀ *ᵥ x) ⬝ᵥ
            ((U : Matrix (Fin k) (Fin k) ℝ)ᵀ *ᵥ x) = x ⬝ᵥ x
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
          Matrix.one_mulVec]
      simpa [dotProduct, sq] using h1
    have hA_eq : A = (U : Matrix (Fin k) (Fin k) ℝ) * Matrix.diagonal ev *
        star (U : Matrix (Fin k) (Fin k) ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply, ev, U] using hH.spectral_theorem
    have hquad : x ⬝ᵥ A *ᵥ x = ∑ i, ev i * y i ^ 2 := by
      rw [show A *ᵥ x = (U : Matrix (Fin k) (Fin k) ℝ) *ᵥ (Matrix.diagonal ev *ᵥ y) by
        rw [congrArg (· *ᵥ x) hA_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec],
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [y, Matrix.star_eq_conjTranspose, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    rw [hquad, ← hy_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)

namespace PaperLib.Matrix.PosDef

/-- Uniform Frobenius coercivity for real positive definite matrices `M` and `v`:
`∃ c > 0, ∀ X, c * ∑ i, ∑ j, X i j ^ 2 ≤ Matrix.trace (v * Xᵀ * M * X)`. -/
theorem exists_pos_trace_mul_transpose_mul_le {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) {v : Matrix (Fin n) (Fin n) ℝ} (hv : v.PosDef) :
    ∃ c > 0, ∀ X : Matrix (Fin m) (Fin n) ℝ,
      c * ∑ i, ∑ j, X i j ^ 2 ≤ Matrix.trace (v * Xᵀ * M * X) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun X ↦ by simp⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨cv, hcv, hv_lb⟩ := exists_pos_quadratic_lower_bound_real hv
    let hH := hM.isHermitian
    let ev := hH.eigenvalues
    let U := hH.eigenvectorUnitary
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ev Finset.univ_nonempty
    have hcM : 0 < ev i₀ := hM.eigenvalues_pos i₀
    refine ⟨ev i₀ * cv, mul_pos hcM hcv, fun X ↦ ?_⟩
    let Um : Matrix (Fin m) (Fin m) ℝ := U
    let Y : Matrix (Fin m) (Fin n) ℝ := Umᵀ * X
    have hUU : Um * Umᵀ = 1 := by
      simpa [Um, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
    have hM_eq : M = Um * Matrix.diagonal ev * Umᵀ := by
      simpa [Um, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, ev, U] using
        hH.spectral_theorem
    have hY_norm : ∑ i, ∑ j, Y i j ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
      have hYY : Yᵀ * Y = Xᵀ * X := by
        calc
          Yᵀ * Y = (Xᵀ * Um) * (Umᵀ * X) := by simp [Y, Matrix.transpose_mul]
          _ = Xᵀ * (Um * Umᵀ) * X := by simp only [Matrix.mul_assoc]
          _ = Xᵀ * X := by rw [hUU, Matrix.mul_one]
      have htr : ∀ A : Matrix (Fin m) (Fin n) ℝ,
          Matrix.trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2 := fun A ↦ by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
        rw [Finset.sum_comm]
      rw [← htr Y, ← htr X, hYY]
    have htr_eq : Matrix.trace (v * Xᵀ * M * X) = ∑ i, ev i * (Y i ⬝ᵥ (v *ᵥ Y i)) := by
      have hprod : v * Xᵀ * M * X = (v * Yᵀ) * (Matrix.diagonal ev * Y) := by
        rw [hM_eq]
        simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hprod, Matrix.trace_mul_comm]
      have hassoc : (Matrix.diagonal ev * Y) * (v * Yᵀ) = Matrix.diagonal ev * (Y * v * Yᵀ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      change ∑ i, (Matrix.diagonal ev * (Y * v * Yᵀ)) i i = ∑ i, ev i * (Y i ⬝ᵥ (v *ᵥ Y i))
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diagonal_mul]
      congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [htr_eq, ← hY_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    calc
      ∑ j, ev i₀ * cv * Y i j ^ 2 = ev i₀ * (cv * ∑ j, Y i j ^ 2) := by
        rw [← Finset.mul_sum]; ring
      _ ≤ ev i * (cv * ∑ j, Y i j ^ 2) :=
        mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i))
          (mul_nonneg hcv.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ ≤ ev i * (Y i ⬝ᵥ (v *ᵥ Y i)) :=
        mul_le_mul_of_nonneg_left (hv_lb (Y i)) (hM.eigenvalues_pos i).le

end PaperLib.Matrix.PosDef

namespace PaperLib.ModularForm

/-- Individual lattice term of the Siegel–Jacobi theta series `Θ_{M, n}[a, b](τ, z)`. -/
noncomputable def siegelJacobiThetaTerm {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : Matrix (Fin m) (Fin n) ℝ) (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) (g : Matrix (Fin m) (Fin n) ℤ) : ℂ :=
  Complex.expTwoPiI (Matrix.trace
    ((1 / 2 : ℂ) • (τ * (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal *
        (g.map Int.cast + a.map Complex.ofReal)) +
      (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal *
        (z + b.map Complex.ofReal)))

/-- Definitional unfolding for `ModularForm.siegelJacobiThetaTerm`. -/
theorem siegelJacobiThetaTerm_def {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : Matrix (Fin m) (Fin n) ℝ) (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) (g : Matrix (Fin m) (Fin n) ℤ) :
    siegelJacobiThetaTerm M a b τ z g =
      Complex.expTwoPiI (Matrix.trace
        ((1 / 2 : ℂ) • (τ * (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal *
            (g.map Int.cast + a.map Complex.ofReal)) +
          (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal *
            (z + b.map Complex.ofReal))) := (rfl)

/-- The Siegel–Jacobi theta series `Θ_{M, n}[a, b](τ, z)` over `ℤ^{m × n}`. -/
noncomputable def siegelJacobiTheta {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : Matrix (Fin m) (Fin n) ℝ) (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  ∑' g : Matrix (Fin m) (Fin n) ℤ, siegelJacobiThetaTerm M a b τ z g

/-- Definitional unfolding for `ModularForm.siegelJacobiTheta`. -/
theorem siegelJacobiTheta_def {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : Matrix (Fin m) (Fin n) ℝ) (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) :
    siegelJacobiTheta M a b τ z =
      ∑' g : Matrix (Fin m) (Fin n) ℤ, siegelJacobiThetaTerm M a b τ z g := (rfl)

private lemma summable_exp_neg_quad_add_lin_real {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-a * (k : ℝ) ^ 2 + b * (k : ℝ))) := by
  let M : ℝ := |b| + a / 2
  let C : ℝ := Real.exp (M ^ 2 / (4 * a))
  have hr : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun k : ℕ ↦ Real.exp (-(a / 2) * (k : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hr).congr fun k ↦ by
      rw [← Real.exp_nat_mul]; ring_nf
  have hgeom : Summable (fun k : ℤ ↦ Real.exp (-(a / 2) * |(k : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun k ↦ by simp, hnat.congr fun k ↦ by simp⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_) (hgeom.mul_left C)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin : b * (k : ℝ) ≤ |b| * |(k : ℝ)| := by
    simpa [abs_mul] using le_abs_self (b * (k : ℝ))
  have hsq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs (k : ℝ)).symm
  have hcomplete : 0 ≤ a * (|(k : ℝ)| - M / (2 * a)) ^ 2 := by positivity
  have hexpand :
      a * (|(k : ℝ)| - M / (2 * a)) ^ 2 =
        a * |(k : ℝ)| ^ 2 - M * |(k : ℝ)| + M ^ 2 / (4 * a) := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp
    ring
  have hMmul : M * |(k : ℝ)| = |b| * |(k : ℝ)| + (a / 2) * |(k : ℝ)| := by
    change (|b| + a / 2) * |(k : ℝ)| = _; ring
  rw [hsq]
  linarith [hlin, hcomplete, hexpand, hMmul]

private lemma summable_prod_pi_fin_real {α : Type*} :
    ∀ (d : ℕ) (f : Fin d → α → ℝ),
      (∀ i x, 0 ≤ f i x) → (∀ i, Summable (f i)) →
      Summable (fun n : Fin d → α ↦ ∏ i : Fin d, f i (n i))
  | 0, _, _, _ => Summable.of_finite
  | d + 1, f, hnn, hf => by
      have htail : Summable (fun m : Fin d → α ↦ ∏ i : Fin d, f i.succ (m i)) :=
        summable_prod_pi_fin_real d (fun i ↦ f i.succ) (fun i ↦ hnn i.succ) (fun i ↦ hf i.succ)
      have hprod :
          Summable (fun p : α × (Fin d → α) ↦ f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) :=
        (hf 0).mul_of_nonneg htail (hnn 0)
          (fun m ↦ Finset.prod_nonneg fun i _ ↦ hnn i.succ (m i))
      let e : α × (Fin d → α) ≃ (Fin (d + 1) → α) := Fin.consEquiv (fun _ ↦ α)
      rw [← Equiv.summable_iff e]
      refine hprod.congr fun p ↦ ?_
      change f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i) = ∏ i : Fin (d + 1), f i (e p i)
      rw [Fin.prod_univ_succ]
      simp [e]

private lemma im_trace_siegel_arg {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : Matrix (Fin m) (Fin n) ℝ) (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) (g : Matrix (Fin m) (Fin n) ℤ) :
    (Matrix.trace
      ((1 / 2 : ℂ) • (τ * (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal *
          (g.map Int.cast + a.map Complex.ofReal)) +
        (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal *
          (z + b.map Complex.ofReal))).im =
      (1 / 2 : ℝ) *
          Matrix.trace
            ((τ.map Complex.im) * (g.map (Int.cast : ℤ → ℝ) + a)ᵀ * M *
              (g.map (Int.cast : ℤ → ℝ) + a)) +
        ∑ i : Fin m, ∑ j : Fin n,
          ((g i j : ℝ) + a i j) * (M * z.map Complex.im) i j := by
  let X : Matrix (Fin m) (Fin n) ℝ := g.map (Int.cast : ℤ → ℝ) + a
  have hG : g.map Int.cast + a.map Complex.ofReal = X.map Complex.ofReal := by
    ext i j; simp [X]
  have hQ : (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal *
      (g.map Int.cast + a.map Complex.ofReal) = (Xᵀ * M * X).map Complex.ofReal := by
    rw [hG]
    ext i j
    simp [Matrix.mul_apply, Finset.sum_mul]
  have hL : (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal =
      (Xᵀ * M).map Complex.ofReal := by
    rw [hG]
    ext i j
    simp [Matrix.mul_apply]
  have him1 : (Matrix.trace ((1 / 2 : ℂ) • (τ * (Xᵀ * M * X).map Complex.ofReal))).im =
      (1 / 2 : ℝ) * Matrix.trace ((τ.map Complex.im) * (Xᵀ * M * X)) := by
    have hsm : ((1 / 2 : ℂ) • (τ * (Xᵀ * M * X).map Complex.ofReal)).trace =
        (1 / 2 : ℂ) * (τ * (Xᵀ * M * X).map Complex.ofReal).trace := by
      simp [Matrix.trace, Finset.mul_sum]
    rw [hsm, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum, Matrix.mul_apply, Matrix.map_apply,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have him2 : (Matrix.trace ((Xᵀ * M).map Complex.ofReal * (z + b.map Complex.ofReal))).im =
      ∑ i : Fin m, ∑ j : Fin n, X i j * (M * z.map Complex.im) i j := by
    have htr :
        (Matrix.trace ((Xᵀ * M).map Complex.ofReal * (z + b.map Complex.ofReal))).im =
          Matrix.trace ((Xᵀ * M) * z.map Complex.im) := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum, Matrix.mul_apply,
        Matrix.map_apply, Matrix.add_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.add_im]
    rw [htr, Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hQ_full :
      τ * (g.map Int.cast + a.map Complex.ofReal)ᵀ * M.map Complex.ofReal *
          (g.map Int.cast + a.map Complex.ofReal) =
        τ * (Xᵀ * M * X).map Complex.ofReal := by
    rw [Matrix.mul_assoc τ, Matrix.mul_assoc τ, hQ]
  rw [Matrix.trace_add, Complex.add_im, hQ_full, hL, him1, him2,
    Matrix.mul_assoc (τ.map Complex.im), Matrix.mul_assoc (τ.map Complex.im)]
  rfl

/-- Absolute summability of `siegelJacobiThetaTerm` whenever `M` is positive definite and `τ` lies
in the Siegel upper half-space. -/
theorem summable_norm_siegelJacobiThetaTerm {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (a b : Matrix (Fin m) (Fin n) ℝ) {τ : Matrix (Fin n) (Fin n) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (z : Matrix (Fin m) (Fin n) ℂ) :
    Summable (fun g : Matrix (Fin m) (Fin n) ℤ ↦ ‖siegelJacobiThetaTerm M a b τ z g‖) := by
  obtain ⟨c, hc, hbound⟩ :=
    PaperLib.Matrix.PosDef.exists_pos_trace_mul_transpose_mul_le hM hτ.posDef_im
  let d : ℝ := Real.pi * c
  have hd : 0 < d := mul_pos Real.pi_pos hc
  let L : Matrix (Fin m) (Fin n) ℝ := (-2 * Real.pi) • (M * z.map Complex.im)
  let f : Fin (m * n) → ℤ → ℝ := fun p k ↦
    let ij := finProdFinEquiv.symm p
    Real.exp (L ij.1 ij.2 * a ij.1 ij.2 - d * a ij.1 ij.2 ^ 2) *
      Real.exp (-d * (k : ℝ) ^ 2 + (L ij.1 ij.2 - 2 * d * a ij.1 ij.2) * (k : ℝ))
  have hfin : Summable (fun v : Fin (m * n) → ℤ ↦ ∏ p, f p (v p)) :=
    summable_prod_pi_fin_real (m * n) f
      (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (fun p ↦ (summable_exp_neg_quad_add_lin_real hd _).mul_left _)
  let e : Matrix (Fin m) (Fin n) ℤ ≃ (Fin (m * n) → ℤ) :=
    { toFun := fun g p ↦ g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
      left_inv := fun g ↦ by ext i j; simp
      right_inv := fun v ↦ by ext p; exact congrArg v (finProdFinEquiv.apply_symm_apply p) }
  have hprod : Summable (fun g : Matrix (Fin m) (Fin n) ℤ ↦ ∏ p, f p (e g p)) :=
    (Equiv.summable_iff e).mpr hfin
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) hprod
  rw [siegelJacobiThetaTerm_def, Complex.norm_expTwoPiI, im_trace_siegel_arg]
  have hquad := hbound (g.map (Int.cast : ℤ → ℝ) + a)
  have hexp_prod :
      (∏ p : Fin (m * n), f p (e g p)) =
        Real.exp (∑ i : Fin m, ∑ j : Fin n,
          (-d * ((g i j : ℝ) + a i j) ^ 2 + L i j * ((g i j : ℝ) + a i j))) := by
    have hmul : ∀ p : Fin (m * n), f p (e g p) =
        Real.exp (-d * ((g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℝ) +
            a (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ 2 +
          L (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
            ((g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℝ) +
            a (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) := fun p ↦ by
      change f p (g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) = _
      dsimp only [f]; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hmul, ← Real.exp_sum]
    exact congrArg Real.exp <| (finProdFinEquiv.symm.sum_comp (fun ij : Fin m × Fin n ↦
      -d * ((g ij.1 ij.2 : ℝ) + a ij.1 ij.2) ^ 2 +
        L ij.1 ij.2 * ((g ij.1 ij.2 : ℝ) + a ij.1 ij.2))).trans (Fintype.sum_prod_type _)
  rw [hexp_prod, Real.exp_le_exp]
  have hlin_eq :
      -2 * Real.pi * ∑ i : Fin m, ∑ j : Fin n, ((g i j : ℝ) + a i j) * (M * z.map Complex.im) i j =
        ∑ i : Fin m, ∑ j : Fin n, L i j * ((g i j : ℝ) + a i j) := by
    simp only [L, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hq_eq :
      d * ∑ i : Fin m, ∑ j : Fin n, ((g i j : ℝ) + a i j) ^ 2 ≤
        Real.pi * Matrix.trace
          ((τ.map Complex.im) * (g.map (Int.cast : ℤ → ℝ) + a)ᵀ * M *
            (g.map (Int.cast : ℤ → ℝ) + a)) := by
    simpa [d, mul_assoc] using mul_le_mul_of_nonneg_left hquad Real.pi_pos.le
  have hsplit :
      ∑ i : Fin m, ∑ j : Fin n,
          (-d * ((g i j : ℝ) + a i j) ^ 2 + L i j * ((g i j : ℝ) + a i j)) =
        -(d * ∑ i : Fin m, ∑ j : Fin n, ((g i j : ℝ) + a i j) ^ 2) +
          ∑ i : Fin m, ∑ j : Fin n, L i j * ((g i j : ℝ) + a i j) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit, ← hlin_eq]
  linarith

/-- Unconditional summability of `siegelJacobiThetaTerm` for positive definite `M` and `τ` in
the Siegel upper half-space. -/
theorem summable_siegelJacobiThetaTerm {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (a b : Matrix (Fin m) (Fin n) ℝ) {τ : Matrix (Fin n) (Fin n) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (z : Matrix (Fin m) (Fin n) ℂ) :
    Summable (siegelJacobiThetaTerm M a b τ z) :=
  (summable_norm_siegelJacobiThetaTerm hM a b hτ z).of_norm

/-! ### 4. Characteristic Shifts, Symmetries, Scaling, Factorizations, and Witnesses -/

/-- Characteristic shift formula for `siegelJacobiTheta`: shifting `a` by an integer matrix `k`
and `b` by `M⁻¹ l` multiplies `Θ_{M, n}[a, b](τ, z)` by `e(tr(a₁ᵀ M (b₂ - b₁)))`. -/
theorem siegelJacobiTheta_add_char {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a₁ a₂ b₁ b₂ : Matrix (Fin m) (Fin n) ℝ} (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) {k l : Matrix (Fin m) (Fin n) ℤ}
    (ha : a₂ - a₁ = k.map Int.cast) (hb : M * (b₂ - b₁) = l.map Int.cast) :
    siegelJacobiTheta M a₂ b₂ τ z =
      Complex.expTwoPiI ((Matrix.trace (a₁ᵀ * M * (b₂ - b₁)) : ℝ) : ℂ) *
        siegelJacobiTheta M a₁ b₁ τ z := by
  have ha₂ : a₂ = a₁ + k.map Int.cast := eq_add_of_sub_eq' ha
  have hb₂ : b₂ = b₁ + (b₂ - b₁) := (add_sub_cancel b₁ b₂).symm
  rw [siegelJacobiTheta_def, siegelJacobiTheta_def,
    ← (Equiv.addRight k).tsum_eq (siegelJacobiThetaTerm M a₁ b₁ τ z), ← tsum_mul_left]
  refine tsum_congr fun g ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [siegelJacobiThetaTerm_def, siegelJacobiThetaTerm_def, ← Complex.expTwoPiI_add]
  let G : Matrix (Fin m) (Fin n) ℂ := (g + k).map Int.cast + a₁.map Complex.ofReal
  have hG : g.map Int.cast + a₂.map Complex.ofReal = G := by
    rw [ha₂]; ext i j; simp [G]; ring
  have hz : z + b₂.map Complex.ofReal =
      (z + b₁.map Complex.ofReal) + (b₂ - b₁).map Complex.ofReal := by
    conv_lhs => rw [hb₂]
    ext i j; simp
  have hMdb : M.map Complex.ofReal * (b₂ - b₁).map Complex.ofReal = l.map Int.cast := by
    have h1 : M.map Complex.ofReal * (b₂ - b₁).map Complex.ofReal =
        (M * (b₂ - b₁)).map Complex.ofReal := by ext i j; simp [Matrix.mul_apply]
    rw [h1, hb]; ext i j; simp
  have htail :
      Matrix.trace (Gᵀ * M.map Complex.ofReal * (b₂ - b₁).map Complex.ofReal) =
        ((Matrix.trace (a₁ᵀ * M * (b₂ - b₁)) : ℝ) : ℂ) +
          ((Matrix.trace ((g + k)ᵀ * l) : ℤ) : ℂ) := by
    rw [Matrix.mul_assoc Gᵀ, hMdb]
    dsimp only [G]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    have h1 : Matrix.trace (((g + k).map (Int.cast : ℤ → ℂ))ᵀ * l.map Int.cast) =
        ((Matrix.trace ((g + k)ᵀ * l) : ℤ) : ℂ) := by simp [Matrix.trace, Matrix.mul_apply]
    have h2 : Matrix.trace ((a₁.map Complex.ofReal)ᵀ * l.map Int.cast) =
        ((Matrix.trace (a₁ᵀ * M * (b₂ - b₁)) : ℝ) : ℂ) := by
      rw [← hMdb, ← Matrix.mul_assoc]; simp [Matrix.trace, Matrix.mul_apply, Finset.sum_mul]
    rw [h1, h2, add_comm]
  rw [hG, hz, Matrix.mul_add (Gᵀ * M.map Complex.ofReal), ← add_assoc, Matrix.trace_add,
    Matrix.trace_add, htail, ← add_assoc, Complex.expTwoPiI_add, Complex.expTwoPiI_intCast,
    mul_one, ← Matrix.trace_add, add_comm _ ((Matrix.trace (a₁ᵀ * M * (b₂ - b₁)) : ℝ) : ℂ),
    Complex.expTwoPiI_add]

/-- Invariance of the `N`-th power `Θ_{M, n}[a, b](τ, z) ^ N` under characteristic shifts
`a₂ - a₁ ∈ ℤ^{m × n}`, `M (b₂ - b₁) ∈ ℤ^{m × n}` whenever `N • a₁ ∈ ℤ^{m × n}`. -/
theorem siegelJacobiTheta_pow_eq_of_add_char {m n N : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {a₁ a₂ b₁ b₂ : Matrix (Fin m) (Fin n) ℝ} (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) {k l r : Matrix (Fin m) (Fin n) ℤ}
    (ha : a₂ - a₁ = k.map Int.cast) (hb : M * (b₂ - b₁) = l.map Int.cast)
    (hr : (N : ℝ) • a₁ = r.map Int.cast) :
    siegelJacobiTheta M a₂ b₂ τ z ^ N = siegelJacobiTheta M a₁ b₁ τ z ^ N := by
  rw [siegelJacobiTheta_add_char τ z ha hb, mul_pow, Complex.expTwoPiI_pow]
  have hint : ((Matrix.trace (a₁ᵀ * M * (b₂ - b₁)) : ℝ) : ℂ) * (N : ℂ) =
      ((Matrix.trace (rᵀ * l) : ℤ) : ℂ) := by
    have htr : Matrix.trace (a₁ᵀ * M * (b₂ - b₁)) * (N : ℝ) =
        ((Matrix.trace (rᵀ * l) : ℤ) : ℝ) := by
      calc
        Matrix.trace (a₁ᵀ * M * (b₂ - b₁)) * (N : ℝ)
          = (N : ℝ) * Matrix.trace (a₁ᵀ * (M * (b₂ - b₁))) := by
              rw [mul_comm, Matrix.mul_assoc]
        _ = Matrix.trace ((N : ℝ) • (a₁ᵀ * (M * (b₂ - b₁)))) := by
              rw [Matrix.trace_smul, smul_eq_mul]
        _ = Matrix.trace (((N : ℝ) • a₁)ᵀ * (M * (b₂ - b₁))) := by
              rw [← Matrix.smul_mul, Matrix.transpose_smul]
        _ = Matrix.trace ((r.map (Int.cast : ℤ → ℝ))ᵀ * l.map (Int.cast : ℤ → ℝ)) := by
              rw [hr, hb]
        _ = ((Matrix.trace (rᵀ * l) : ℤ) : ℝ) := by
              simp [Matrix.trace, Matrix.mul_apply]
    exact_mod_cast htr
  rw [hint, Complex.expTwoPiI_intCast, one_mul]

/-- Unimodular invariance of `siegelJacobiTheta` under `R ∈ GL_m(ℤ)` preserving `M` via
`Rᵀ M R = M`. -/
theorem siegelJacobiTheta_conj_int {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (a b : Matrix (Fin m) (Fin n) ℝ) (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) (R : GL (Fin m) ℤ)
    (hR : ((R : Matrix (Fin m) (Fin m) ℤ).map Int.cast)ᵀ * M *
        ((R : Matrix (Fin m) (Fin m) ℤ).map Int.cast) = M) :
    siegelJacobiTheta M (((R : Matrix (Fin m) (Fin m) ℤ).map Int.cast) * a)
        (((R : Matrix (Fin m) (Fin m) ℤ).map Int.cast) * b) τ
        (((R : Matrix (Fin m) (Fin m) ℤ).map Int.cast) * z) =
      siegelJacobiTheta M a b τ z := by
  let Rz : Matrix (Fin m) (Fin m) ℤ := R
  let Rr : Matrix (Fin m) (Fin m) ℝ := Rz.map Int.cast
  let Rc : Matrix (Fin m) (Fin m) ℂ := Rz.map Int.cast
  have hRc : Rcᵀ * M.map Complex.ofReal * Rc = M.map Complex.ofReal := by
    have h1 : Rc = Rr.map Complex.ofReal := by ext i j; simp [Rc, Rr]
    rw [h1]
    ext i j
    have hij := congrFun (congrFun hR i) j
    simpa [Rr, Matrix.mul_apply, Finset.sum_mul] using congrArg Complex.ofReal hij
  let e : Matrix (Fin m) (Fin n) ℤ ≃ Matrix (Fin m) (Fin n) ℤ :=
    { toFun := fun g ↦ Rz * g
      invFun := fun g ↦ (R⁻¹ : GL (Fin m) ℤ).val * g
      left_inv := fun g ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      right_inv := fun g ↦ by
        dsimp only
        rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul] }
  rw [siegelJacobiTheta_def, siegelJacobiTheta_def, ← e.tsum_eq]
  refine tsum_congr fun g ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [siegelJacobiThetaTerm_def, siegelJacobiThetaTerm_def]
  let G : Matrix (Fin m) (Fin n) ℂ := g.map Int.cast + a.map Complex.ofReal
  have hG : (Rz * g).map Int.cast + (Rr * a).map Complex.ofReal = Rc * G := by
    ext i j
    simp [G, Rc, Rr, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
  have hz : Rc * z + (Rr * b).map Complex.ofReal = Rc * (z + b.map Complex.ofReal) := by
    ext i j
    simp [Rc, Rr, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
  have hmul : ∀ V : Matrix (Fin m) (Fin n) ℂ,
      (Rc * G)ᵀ * M.map Complex.ofReal * (Rc * V) = Gᵀ * M.map Complex.ofReal * V := fun V ↦ by
    rw [Matrix.transpose_mul, Matrix.mul_assoc Gᵀ, Matrix.mul_assoc Gᵀ,
      ← Matrix.mul_assoc (Rcᵀ * M.map Complex.ofReal) Rc V, hRc, ← Matrix.mul_assoc]
  rw [hG, hz, Matrix.mul_assoc τ, Matrix.mul_assoc τ, hmul G, ← Matrix.mul_assoc τ,
    ← Matrix.mul_assoc τ, hmul (z + b.map Complex.ofReal)]

/-- Scaling invariance `Θ_{r • M, n}[a, b](τ, z) = Θ_{M, n}[a, r • b](r • τ, r • z)` for any
real scalar `r : ℝ`. -/
theorem siegelJacobiTheta_smul {m n : ℕ} (r : ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : Matrix (Fin m) (Fin n) ℝ) (τ : Matrix (Fin n) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin n) ℂ) :
    siegelJacobiTheta (r • M) a b τ z =
      siegelJacobiTheta M a (r • b) (r • τ) ((r : ℂ) • z) := by
  rw [siegelJacobiTheta_def, siegelJacobiTheta_def]
  refine tsum_congr fun g ↦ ?_
  rw [siegelJacobiThetaTerm_def, siegelJacobiThetaTerm_def]
  have hM : (r • M).map Complex.ofReal = (r : ℂ) • M.map Complex.ofReal := by
    ext i j; simp
  have hb : (r • b).map Complex.ofReal = (r : ℂ) • b.map Complex.ofReal := by
    ext i j; simp
  have hτ : r • τ = (r : ℂ) • τ := by
    ext i j; simp [Complex.real_smul]
  rw [hM, hb, hτ]
  congr 2
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_smul, smul_add]

private lemma tsum_prod_pi_fin_complex {α : Type*} :
    ∀ (μ : ℕ) (f : Fin μ → α → ℂ),
      (∀ i, Summable (fun x : α ↦ ‖f i x‖)) →
      (∑' g : Fin μ → α, ∏ i : Fin μ, f i (g i)) = ∏ i : Fin μ, ∑' x : α, f i x
  | 0, _, _ => by simp [tsum_fintype]
  | μ + 1, f, hf => by
      have htail_norm : Summable (fun m : Fin μ → α ↦ ‖∏ i : Fin μ, f i.succ (m i)‖) :=
        (summable_prod_pi_fin_real μ (fun i x ↦ ‖f i.succ x‖)
          (fun _ _ ↦ norm_nonneg _) (fun i ↦ hf i.succ)).congr fun m ↦
          (norm_prod Finset.univ fun i ↦ f i.succ (m i)).symm
      let e : α × (Fin μ → α) ≃ (Fin (μ + 1) → α) := Fin.consEquiv (fun _ ↦ α)
      rw [← e.tsum_eq]
      have hcongr :
          (∑' p : α × (Fin μ → α), ∏ i : Fin (μ + 1), f i (e p i)) =
            ∑' p : α × (Fin μ → α), f 0 p.1 * ∏ i : Fin μ, f i.succ (p.2 i) := by
        congr 1; ext p; rw [Fin.prod_univ_succ]; simp [e]
      rw [hcongr, ← tsum_mul_tsum_of_summable_norm (hf 0) htail_norm,
        tsum_prod_pi_fin_complex μ (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

/-- Kronecker product factorization: the Siegel–Jacobi theta series attached to `1 ⊗ₖ M`
(reindexed along `finProdFinEquiv`) factors as `∏ i : Fin μ, Θ_{M, n}[a i, b i](τ, z i)`. -/
theorem siegelJacobiTheta_kronecker_one {μ m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (a b : Fin μ → Matrix (Fin m) (Fin n) ℝ) {τ : Matrix (Fin n) (Fin n) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (z : Fin μ → Matrix (Fin m) (Fin n) ℂ) :
    siegelJacobiTheta
        (Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin μ) (Fin μ) ℝ) ⊗ₖ M))
        (Matrix.of fun k j ↦ a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 j)
        (Matrix.of fun k j ↦ b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 j)
        τ
        (Matrix.of fun k j ↦ z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 j) =
      ∏ i : Fin μ, siegelJacobiTheta M (a i) (b i) τ (z i) := by
  let M_kron : Matrix (Fin (μ * m)) (Fin (μ * m)) ℝ :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin μ) (Fin μ) ℝ) ⊗ₖ M)
  let stack : ∀ {α : Type}, (Fin μ → Matrix (Fin m) (Fin n) α) →
      Matrix (Fin (μ * m)) (Fin n) α := fun u ↦
    Matrix.of fun k j ↦ u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 j
  let e : (Fin μ → Matrix (Fin m) (Fin n) ℤ) ≃ Matrix (Fin (μ * m)) (Fin n) ℤ :=
    { toFun := fun G ↦ stack G
      invFun := fun g i r j ↦ g (finProdFinEquiv (i, r)) j
      left_inv := fun G ↦ by
        ext i r j
        change (stack G) (finProdFinEquiv (i, r)) j = G i r j
        dsimp only [stack]
        rw [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
      right_inv := fun g ↦ by
        ext k j
        exact congrArg (fun p ↦ g p j) (finProdFinEquiv.apply_symm_apply k) }
  have hbilin : ∀ (X Y : Fin μ → Matrix (Fin m) (Fin n) ℂ),
      (stack X)ᵀ * M_kron.map Complex.ofReal * stack Y =
        ∑ i : Fin μ, (X i)ᵀ * M.map Complex.ofReal * (Y i) := by
    intro X Y
    ext c d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.sum_apply,
      M_kron, stack]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
    congr 1
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      simp
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
      simp [hi']
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hterm : ∀ G : Fin μ → Matrix (Fin m) (Fin n) ℤ,
      siegelJacobiThetaTerm M_kron (stack a) (stack b) τ (stack z) (e G) =
        ∏ i : Fin μ, siegelJacobiThetaTerm M (a i) (b i) τ (z i) (G i) := by
    intro G
    rw [siegelJacobiThetaTerm_def]
    let X : Fin μ → Matrix (Fin m) (Fin n) ℂ :=
      fun i ↦ (G i).map Int.cast + (a i).map Complex.ofReal
    let Y : Fin μ → Matrix (Fin m) (Fin n) ℂ := fun i ↦ z i + (b i).map Complex.ofReal
    have hGX : (e G).map Int.cast + (stack a).map Complex.ofReal = stack X := by
      ext k j
      change ((G (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 j : ℂ) +
        (a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 j : ℂ)) = _
      simp [stack, X]
    have hGY : stack z + (stack b).map Complex.ofReal = stack Y := by
      ext k j; simp [stack, Y]
    rw [hGX, hGY, Matrix.mul_assoc τ, Matrix.mul_assoc τ, hbilin X X, hbilin X Y]
    have htr :
        Matrix.trace
            ((1 / 2 : ℂ) • (τ * ∑ i : Fin μ, (X i)ᵀ * M.map Complex.ofReal * X i) +
              ∑ i : Fin μ, (X i)ᵀ * M.map Complex.ofReal * Y i) =
          ∑ i : Fin μ, Matrix.trace
            ((1 / 2 : ℂ) • (τ * (X i)ᵀ * M.map Complex.ofReal * X i) +
              (X i)ᵀ * M.map Complex.ofReal * Y i) := by
      simp only [Matrix.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Matrix.trace_sum,
        Matrix.mul_assoc]
    rw [htr]
    have hexp_sum : ∀ (s : Finset (Fin μ)) (φ : Fin μ → ℂ),
        Complex.expTwoPiI (∑ i ∈ s, φ i) = ∏ i ∈ s, Complex.expTwoPiI (φ i) := by
      classical
      intro s φ
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, Complex.expTwoPiI_add, ih]
    exact (hexp_sum _ _).trans (Finset.prod_congr rfl fun _ _ ↦ rfl)
  rw [siegelJacobiTheta_def, ← e.tsum_eq, tsum_congr hterm, tsum_prod_pi_fin_complex μ
    (fun i g ↦ siegelJacobiThetaTerm M (a i) (b i) τ (z i) g)
    (fun i ↦ summable_norm_siegelJacobiThetaTerm hM (a i) (b i) hτ (z i))]
  rfl

/-- Block-diagonal factorization: for positive definite `M₁, M₂`, the Siegel–Jacobi theta series
for `Matrix.fromBlocks M₁ 0 0 M₂` (reindexed along `finSumFinEquiv`) factors into the product of
the theta series for `M₁` and `M₂`. -/
theorem siegelJacobiTheta_fromBlocks_diag {m₁ m₂ n : ℕ} {M₁ : Matrix (Fin m₁) (Fin m₁) ℝ}
    (hM₁ : M₁.PosDef) {M₂ : Matrix (Fin m₂) (Fin m₂) ℝ} (hM₂ : M₂.PosDef)
    (a₁ b₁ : Matrix (Fin m₁) (Fin n) ℝ) (a₂ b₂ : Matrix (Fin m₂) (Fin n) ℝ)
    {τ : Matrix (Fin n) (Fin n) ℂ} (hτ : τ.IsSiegelUpperHalf)
    (z₁ : Matrix (Fin m₁) (Fin n) ℂ) (z₂ : Matrix (Fin m₂) (Fin n) ℂ) :
    siegelJacobiTheta
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂))
        (Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)) (Matrix.fromRows a₁ a₂))
        (Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)) (Matrix.fromRows b₁ b₂))
        τ
        (Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)) (Matrix.fromRows z₁ z₂)) =
      siegelJacobiTheta M₁ a₁ b₁ τ z₁ * siegelJacobiTheta M₂ a₂ b₂ τ z₂ := by
  let M : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂)
  let stack : ∀ {α : Type},
      Matrix (Fin m₁) (Fin n) α → Matrix (Fin m₂) (Fin n) α →
        Matrix (Fin (m₁ + m₂)) (Fin n) α :=
    fun u₁ u₂ ↦ Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)) (Matrix.fromRows u₁ u₂)
  let e : Matrix (Fin m₁) (Fin n) ℤ × Matrix (Fin m₂) (Fin n) ℤ ≃
      Matrix (Fin (m₁ + m₂)) (Fin n) ℤ :=
    { toFun := fun p ↦ stack p.1 p.2
      invFun := fun g ↦
        (Matrix.of fun i j ↦ g (finSumFinEquiv (Sum.inl i)) j,
         Matrix.of fun i j ↦ g (finSumFinEquiv (Sum.inr i)) j)
      left_inv := fun ⟨g₁, g₂⟩ ↦ by
        ext i j
        · change stack g₁ g₂ (finSumFinEquiv (Sum.inl i)) j = g₁ i j; simp [stack]
        · change stack g₁ g₂ (finSumFinEquiv (Sum.inr i)) j = g₂ i j; simp [stack]
      right_inv := fun g ↦ by
        ext i j
        have hi : ∀ x : Fin m₁ ⊕ Fin m₂,
            stack (Matrix.of fun r c ↦ g (finSumFinEquiv (Sum.inl r)) c)
              (Matrix.of fun r c ↦ g (finSumFinEquiv (Sum.inr r)) c)
              (finSumFinEquiv x) j = g (finSumFinEquiv x) j := by
          rintro (i₁ | i₂) <;> simp [stack]
        simpa only [finSumFinEquiv.apply_symm_apply] using hi (finSumFinEquiv.symm i) }
  have hbilin :
      ∀ (X₁ Y₁ : Matrix (Fin m₁) (Fin n) ℂ) (X₂ Y₂ : Matrix (Fin m₂) (Fin n) ℂ),
        (stack X₁ X₂)ᵀ * M.map Complex.ofReal * stack Y₁ Y₂ =
          X₁ᵀ * M₁.map Complex.ofReal * Y₁ + X₂ᵀ * M₂.map Complex.ofReal * Y₂ := by
    intro X₁ Y₁ X₂ Y₂
    ext c d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.add_apply,
      M, stack]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply,
        finSumFinEquiv.symm_apply_apply, Matrix.fromRows_apply_inl]
      congr 1
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply,
        finSumFinEquiv.symm_apply_apply, Matrix.fromRows_apply_inr]
      congr 1
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp
  have hterm : ∀ p : Matrix (Fin m₁) (Fin n) ℤ × Matrix (Fin m₂) (Fin n) ℤ,
      siegelJacobiThetaTerm M (stack a₁ a₂) (stack b₁ b₂) τ (stack z₁ z₂) (e p) =
        siegelJacobiThetaTerm M₁ a₁ b₁ τ z₁ p.1 * siegelJacobiThetaTerm M₂ a₂ b₂ τ z₂ p.2 := by
    intro ⟨g₁, g₂⟩
    rw [siegelJacobiThetaTerm_def]
    let X₁ : Matrix (Fin m₁) (Fin n) ℂ := g₁.map Int.cast + a₁.map Complex.ofReal
    let X₂ : Matrix (Fin m₂) (Fin n) ℂ := g₂.map Int.cast + a₂.map Complex.ofReal
    let Y₁ : Matrix (Fin m₁) (Fin n) ℂ := z₁ + b₁.map Complex.ofReal
    let Y₂ : Matrix (Fin m₂) (Fin n) ℂ := z₂ + b₂.map Complex.ofReal
    have hGX : (e (g₁, g₂)).map Int.cast + (stack a₁ a₂).map Complex.ofReal = stack X₁ X₂ := by
      ext i j; rcases h : finSumFinEquiv.symm i with i₁ | i₂ <;> simp [e, stack, X₁, X₂, h]
    have hGY : stack z₁ z₂ + (stack b₁ b₂).map Complex.ofReal = stack Y₁ Y₂ := by
      ext i j; rcases h : finSumFinEquiv.symm i with i₁ | i₂ <;> simp [stack, Y₁, Y₂, h]
    rw [hGX, hGY, Matrix.mul_assoc τ, Matrix.mul_assoc τ, hbilin X₁ X₁ X₂ X₂,
      hbilin X₁ Y₁ X₂ Y₂, Matrix.mul_add, smul_add, add_add_add_comm, Matrix.trace_add,
      Complex.expTwoPiI_add]
    congr 1 <;> simp [siegelJacobiThetaTerm_def, X₁, X₂, Y₁, Y₂, Matrix.mul_assoc]
  rw [siegelJacobiTheta_def, ← e.tsum_eq, tsum_congr hterm, ← tsum_mul_tsum_of_summable_norm
    (summable_norm_siegelJacobiThetaTerm hM₁ a₁ b₁ hτ z₁)
    (summable_norm_siegelJacobiThetaTerm hM₂ a₂ b₂ hτ z₂)]
  rfl

/-- Bridge to `AlgebraicGeometry.riemannTheta`: when `m = 1`, `M = (1)`, and `a = b = 0`,
`siegelJacobiTheta` coincides with the genus-`n` Riemann theta function. -/
theorem siegelJacobiTheta_fin_one_eq_riemannTheta (n : ℕ) (Ω : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) :
    siegelJacobiTheta (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Ω (Matrix.of fun _ j ↦ z j) =
      AlgebraicGeometry.riemannTheta n Ω z := by
  let e : Matrix (Fin 1) (Fin n) ℤ ≃ (Fin n → ℤ) :=
    { toFun := fun g j ↦ g 0 j
      invFun := fun k ↦ Matrix.of fun _ j ↦ k j
      left_inv := fun g ↦ by ext i j; fin_cases i; rfl
      right_inv := fun k ↦ rfl }
  rw [siegelJacobiTheta_def, AlgebraicGeometry.riemannTheta_def, ← e.symm.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  let G : Matrix (Fin 1) (Fin n) ℂ := (e.symm k).map Int.cast
  have hG : ∀ j : Fin n, G 0 j = (k j : ℂ) := fun j ↦ rfl
  have h1c : (1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp
  have h0c : (0 : Matrix (Fin 1) (Fin n) ℝ).map Complex.ofReal =
      (0 : Matrix (Fin 1) (Fin n) ℂ) := by ext i j; simp
  have htr1 :
      Matrix.trace (Ω * Gᵀ * G) = AlgebraicGeometry.quadOmega n Ω (fun i ↦ (k i : ℂ)) := by
    rw [AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
      AlgebraicGeometry.complexDot_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.mulVec, dotProduct, hG]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htr2 :
      Matrix.trace (Gᵀ * Matrix.of fun _ j ↦ z j) =
        AlgebraicGeometry.complexDot n (fun i ↦ (k i : ℂ)) z := by
    rw [AlgebraicGeometry.complexDot_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.of_apply, hG]
  rw [siegelJacobiThetaTerm_def, Complex.expTwoPiI_def, AlgebraicGeometry.riemannThetaTerm_apply,
    h1c, h0c, add_zero, add_zero, Matrix.mul_one, Matrix.mul_one]
  change Complex.exp (2 * ↑Real.pi * Complex.I *
      ((1 / 2 : ℂ) • (Ω * Gᵀ * G) + Gᵀ * Matrix.of fun _ j ↦ z j).trace) = _
  rw [Matrix.trace_add, show ((1 / 2 : ℂ) • (Ω * Gᵀ * G)).trace = (1 / 2 : ℂ) * (Ω * Gᵀ * G).trace
    by simp [Matrix.trace, Finset.mul_sum], htr1, htr2]
  congr 1
  ring

/-- Positive non-vacuity witness: `Θ_{(1), n}[0, 0](i I_n, 0) ≠ 0` for every degree `n`. -/
theorem siegelJacobiTheta_one_I_smul_one_zero_ne_zero (n : ℕ) :
    siegelJacobiTheta (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 ≠ 0 := by
  rw [show (0 : Matrix (Fin 1) (Fin n) ℂ) = Matrix.of fun _ j ↦ (0 : Fin n → ℂ) j by
    ext i j; rfl, siegelJacobiTheta_fin_one_eq_riemannTheta]
  exact AlgebraicGeometry.riemannTheta_I_smul_one_zero_ne_zero n

/-- Negative non-summability witness: outside `Matrix.IsSiegelUpperHalf` (at `τ = 0` for any
degree `n ≥ 1`), the series terms are identically `1` and therefore fail to be summable. -/
theorem not_summable_siegelJacobiThetaTerm_zero {n : ℕ} [NeZero n] :
    ¬ Summable (siegelJacobiThetaTerm (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      (0 : Matrix (Fin n) (Fin n) ℂ) 0) := by
  intro hsum
  have hconst :
      siegelJacobiThetaTerm (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        (0 : Matrix (Fin n) (Fin n) ℂ) 0 = fun _ ↦ (1 : ℂ) := by
    ext g
    simp [siegelJacobiThetaTerm_def]
  rw [hconst] at hsum
  have hinf : Infinite (Matrix (Fin 1) (Fin n) ℤ) :=
    Infinite.of_injective (fun k : ℤ ↦ Matrix.of fun _ _ ↦ k) fun k₁ k₂ h ↦ by
      simpa using congrFun (congrFun h 0) 0
  have htend : Filter.Tendsto (fun _ : Matrix (Fin 1) (Fin n) ℤ ↦ (1 : ℂ))
      Filter.cofinite (nhds 0) :=
    hsum.tendsto_cofinite_zero
  have hne : Filter.NeBot (Filter.cofinite : Filter (Matrix (Fin 1) (Fin n) ℤ)) :=
    Filter.cofinite_neBot
  have h10 : (1 : ℂ) = 0 := tendsto_const_nhds_iff.mp htend
  exact one_ne_zero h10

end PaperLib.ModularForm
