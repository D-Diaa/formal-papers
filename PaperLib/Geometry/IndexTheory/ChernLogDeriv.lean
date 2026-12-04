/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Top Chern Determinant, Jacobi Derivative, and Logarithmic Derivative $(c'_{\max} / c_{\max})$

This module develops the Chern–Weil top Chern determinant $c_{\max}(\Omega) =
\det(\Omega / (-2\pi i))$, the Jacobi directional derivatives of $\det(B + t A)$ and
$\det(B + t A)^{-1}$ at $t = 0$, and the inverse and logarithmic derivative functionals
$c_{\max}^{-1, \prime}(B) = -\det(B)^{-1} \mathrm{tr}(B^{-1})$ and
$(c'_{\max} / c_{\max})(B) = \mathrm{tr}(B^{-1})$ on complex square matrices.

## Main declarations

* `AlgebraicTopology.chernWeilTopChern`: Chern–Weil normalized top Chern determinant
  $c_{\max}(\Omega) = \det\bigl(\frac{\Omega}{-2\pi i}\bigr)$, with block-diagonal multiplicativity,
  conjugation invariance, and diagonal evaluation.
* `AlgebraicTopology.hasDerivAt_det_add_smul`, `AlgebraicTopology.hasDerivAt_inv_det_add_smul`,
  `AlgebraicTopology.hasDerivAt_inv_det_add_scalar`: Jacobi directional derivative formulas for
  $t \mapsto \det(B + t A)$ and $t \mapsto \det(B + t A)^{-1}$ at $t = 0$ for invertible
  $B \in M_n(\mathbb{C})$.
* `AlgebraicTopology.cMaxInvDeriv`, `AlgebraicTopology.deriv_inv_det_add_scalar_eq_cMaxInvDeriv`,
  `AlgebraicTopology.cMaxInvDeriv_diagonal`: inverse-determinant derivative functional
  $c_{\max}^{-1, \prime}(B) = -\det(B)^{-1} \mathrm{tr}(B^{-1})$ and its exact diagonal formula.
* `AlgebraicTopology.cMaxLogDeriv`, `AlgebraicTopology.deriv_det_add_scalar_div_det`,
  `AlgebraicTopology.cMaxLogDeriv_conj`, `AlgebraicTopology.cMaxLogDeriv_fromBlocks_zero`,
  `AlgebraicTopology.cMaxLogDeriv_diagonal`: logarithmic derivative
  $(c'_{\max} / c_{\max})(B) = \mathrm{tr}(B^{-1})$, conjugation invariance, block-diagonal
  additivity, and diagonal evaluation.
* `AlgebraicTopology.cMaxLogDeriv_diagonal_fin_two_example`: concrete $2 \times 2$ nontrivial
  evaluation witness on $\mathrm{diag}(2, 3) \in M_2(\mathbb{C})$.
-/

@[expose] public section

open scoped Real

namespace AlgebraicTopology

section TopChernDerivative

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Chern–Weil normalized top Chern determinant
$c_{\max}(\Omega) = \det\bigl(\frac{\Omega}{-2\pi i}\bigr)$ of a complex curvature matrix
$\Omega \in M_n(\mathbb{C})$. -/
noncomputable def chernWeilTopChern (Ω : Matrix n n ℂ) : ℂ :=
  ((-1 / (2 * (π : ℂ) * Complex.I)) • Ω).det

/-- Definitional unfolding of `chernWeilTopChern`. -/
theorem chernWeilTopChern_def (Ω : Matrix n n ℂ) :
    chernWeilTopChern Ω = ((-1 / (2 * (π : ℂ) * Complex.I)) • Ω).det :=
  rfl

@[simp, grind =]
theorem chernWeilTopChern_fromBlocks_zero (Ω₁ : Matrix n n ℂ) (Ω₂ : Matrix m m ℂ) :
    chernWeilTopChern (Matrix.fromBlocks Ω₁ 0 0 Ω₂) =
      chernWeilTopChern Ω₁ * chernWeilTopChern Ω₂ := by
  rw [chernWeilTopChern_def, chernWeilTopChern_def, chernWeilTopChern_def,
    Matrix.fromBlocks_smul, smul_zero, smul_zero, Matrix.det_fromBlocks_zero₂₁]

@[simp, grind =]
theorem chernWeilTopChern_diagonal (d : n → ℂ) :
    chernWeilTopChern (Matrix.diagonal d) =
      ∏ i : n, (-1 / (2 * (π : ℂ) * Complex.I)) * d i := by
  rw [chernWeilTopChern_def, Matrix.det_smul, Matrix.det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-- $\mathrm{GL}_n(\mathbb{C})$-conjugation invariance of `chernWeilTopChern`. -/
theorem chernWeilTopChern_conj (g : (Matrix n n ℂ)ˣ) (Ω : Matrix n n ℂ) :
    chernWeilTopChern (g.val * Ω * g⁻¹.val) = chernWeilTopChern Ω := by
  rw [chernWeilTopChern_def, chernWeilTopChern_def, Matrix.det_smul, Matrix.det_smul]
  congr 1
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
    Matrix.det_one, one_mul]

/-- Jacobi directional derivative formula for `t ↦ (B + t • A).det` at `t = 0` when `B` is
invertible: `HasDerivAt (fun t : ℂ ↦ (B + t • A).det) (B.det * Matrix.trace (B⁻¹ * A)) 0`. -/
theorem hasDerivAt_det_add_smul {B A : Matrix n n ℂ} (hB : IsUnit B.det) :
    HasDerivAt (fun t : ℂ ↦ (B + t • A).det)
      (B.det * Matrix.trace (B⁻¹ * A)) 0 := by
  let M : Matrix n n ℂ := B⁻¹ * A
  let p : Polynomial ℂ :=
    B.det • Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)
  have hp_eval : ∀ t : ℂ, (B + t • A).det = p.eval t := fun t ↦ by
    have hmul : B * (1 + t • M) = B + t • A := by
      dsimp only [M]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
    rw [← hmul, Matrix.det_mul]; dsimp only [p]
    rw [Polynomial.eval_smul, smul_eq_mul]; congr 1
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_comm t]
  have hp_deriv : p.derivative.eval 0 = B.det * Matrix.trace (B⁻¹ * A) := by
    dsimp only [p, M]
    rw [Polynomial.derivative_smul, Polynomial.eval_smul, Matrix.derivative_det_one_add_X_smul,
      smul_eq_mul]
  rw [funext hp_eval, ← hp_deriv]
  exact p.hasDerivAt 0

/-- Jacobi derivative formula for the inverse determinant: for invertible $B \in M_n(\mathbb{C})$
and arbitrary perturbation $A \in M_n(\mathbb{C})$,
`HasDerivAt (fun t : ℂ ↦ (B + t • A).det⁻¹) (-B.det⁻¹ * Matrix.trace (B⁻¹ * A)) 0`. -/
theorem hasDerivAt_inv_det_add_smul {B A : Matrix n n ℂ} (hB : IsUnit B.det) :
    HasDerivAt (fun t : ℂ ↦ ((B + t • A).det)⁻¹)
      (-B.det⁻¹ * Matrix.trace (B⁻¹ * A)) 0 := by
  have hd := hasDerivAt_det_add_smul (B := B) (A := A) hB
  have hinv := hd.inv (by simpa using hB.ne_zero)
  simp only [zero_smul, add_zero] at hinv
  exact hinv.congr_deriv (by have hne := hB.ne_zero; field_simp [hne])

/-- Specialization of `hasDerivAt_inv_det_add_smul` to scalar identity perturbations $A = I_n$:
$\frac{d}{db}\big|_{b = 0} \det(B + b I_n)^{-1} = -\det(B)^{-1} \mathrm{tr}(B^{-1})$. -/
theorem hasDerivAt_inv_det_add_scalar {B : Matrix n n ℂ} (hB : IsUnit B.det) :
    HasDerivAt (fun b : ℂ ↦ ((B + b • (1 : Matrix n n ℂ)).det)⁻¹)
      (-B.det⁻¹ * Matrix.trace B⁻¹) 0 := by
  simpa using hasDerivAt_inv_det_add_smul (A := (1 : Matrix n n ℂ)) hB

/-- Inverse-determinant derivative functional
$c_{\max}^{-1, \prime}(B) = -\det(B)^{-1} \mathrm{tr}(B^{-1})$ on $M_n(\mathbb{C})$. -/
noncomputable def cMaxInvDeriv (B : Matrix n n ℂ) : ℂ :=
  -B.det⁻¹ * Matrix.trace B⁻¹

/-- Definitional unfolding of `cMaxInvDeriv`. -/
theorem cMaxInvDeriv_def (B : Matrix n n ℂ) :
    cMaxInvDeriv B = -B.det⁻¹ * Matrix.trace B⁻¹ :=
  rfl

/-- Exact evaluation of $\frac{d}{db}\big|_{b = 0} \det(B + b I_n)^{-1}$ as `cMaxInvDeriv B` for
invertible $B \in M_n(\mathbb{C})$. -/
theorem deriv_inv_det_add_scalar_eq_cMaxInvDeriv {B : Matrix n n ℂ} (hB : IsUnit B.det) :
    deriv (fun b : ℂ ↦ ((B + b • (1 : Matrix n n ℂ)).det)⁻¹) 0 = cMaxInvDeriv B :=
  (hasDerivAt_inv_det_add_scalar hB).deriv

/-- Logarithmic derivative $(c'_{\max} / c_{\max})(B) = \mathrm{tr}(B^{-1})$ of the top Chern
determinant along scalar identity shifts. -/
noncomputable def cMaxLogDeriv (B : Matrix n n ℂ) : ℂ :=
  Matrix.trace B⁻¹

/-- Definitional unfolding of `cMaxLogDeriv`. -/
theorem cMaxLogDeriv_def (B : Matrix n n ℂ) :
    cMaxLogDeriv B = Matrix.trace B⁻¹ :=
  rfl

/-- Exact logarithmic derivative identity
$\frac{d}{db}\big|_{b = 0} \det(B + b I_n) / \det(B) = \mathrm{cMaxLogDeriv}(B)$ for invertible
$B \in M_n(\mathbb{C})$. -/
theorem deriv_det_add_scalar_div_det {B : Matrix n n ℂ} (hB : IsUnit B.det) :
    deriv (fun b : ℂ ↦ (B + b • (1 : Matrix n n ℂ)).det) 0 / B.det = cMaxLogDeriv B := by
  have hd : HasDerivAt (fun b : ℂ ↦ (B + b • (1 : Matrix n n ℂ)).det)
      (B.det * Matrix.trace B⁻¹) 0 := by
    simpa using hasDerivAt_det_add_smul (A := (1 : Matrix n n ℂ)) hB
  rw [hd.deriv, cMaxLogDeriv_def, mul_div_cancel_left₀ _ hB.ne_zero]

/-- Relation $c_{\max}^{-1, \prime}(B) = -\det(B)^{-1} (c'_{\max} / c_{\max})(B)$. -/
@[simp, grind =]
theorem cMaxInvDeriv_eq_neg_inv_det_mul_cMaxLogDeriv (B : Matrix n n ℂ) :
    cMaxInvDeriv B = -B.det⁻¹ * cMaxLogDeriv B :=
  rfl

@[simp, grind =]
theorem cMaxLogDeriv_one : cMaxLogDeriv (1 : Matrix n n ℂ) = Fintype.card n := by
  simp [cMaxLogDeriv_def]

@[grind =]
theorem cMaxInvDeriv_one : cMaxInvDeriv (1 : Matrix n n ℂ) = -(Fintype.card n : ℂ) := by
  simp

/-- $\mathrm{GL}_n(\mathbb{C})$-conjugation invariance of `cMaxLogDeriv`. -/
theorem cMaxLogDeriv_conj (g : (Matrix n n ℂ)ˣ) (B : Matrix n n ℂ) :
    cMaxLogDeriv (g.val * B * g⁻¹.val) = cMaxLogDeriv B := by
  rw [cMaxLogDeriv_def, cMaxLogDeriv_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.coe_units_inv g⁻¹, inv_inv, ← Matrix.coe_units_inv g, ← Matrix.mul_assoc]
  exact Matrix.trace_units_conj g B⁻¹

/-- $\mathrm{GL}_n(\mathbb{C})$-conjugation invariance of `cMaxInvDeriv`. -/
theorem cMaxInvDeriv_conj (g : (Matrix n n ℂ)ˣ) (B : Matrix n n ℂ) :
    cMaxInvDeriv (g.val * B * g⁻¹.val) = cMaxInvDeriv B := by
  rw [cMaxInvDeriv_eq_neg_inv_det_mul_cMaxLogDeriv, cMaxInvDeriv_eq_neg_inv_det_mul_cMaxLogDeriv,
    cMaxLogDeriv_conj, Matrix.det_mul, Matrix.det_mul, mul_comm _ (g⁻¹.val).det, ← mul_assoc,
    ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, one_mul]

/-- Block-diagonal additivity of `cMaxLogDeriv`: for invertible blocks $B_1 \in M_n(\mathbb{C})$
and $B_2 \in M_m(\mathbb{C})$,
`cMaxLogDeriv (Matrix.fromBlocks B₁ 0 0 B₂) = cMaxLogDeriv B₁ + cMaxLogDeriv B₂`. -/
@[grind =]
theorem cMaxLogDeriv_fromBlocks_zero {B₁ : Matrix n n ℂ} {B₂ : Matrix m m ℂ}
    (hB₁ : IsUnit B₁.det) (hB₂ : IsUnit B₂.det) :
    cMaxLogDeriv (Matrix.fromBlocks B₁ 0 0 B₂) = cMaxLogDeriv B₁ + cMaxLogDeriv B₂ := by
  have hu₁ : IsUnit B₁ := (Matrix.isUnit_iff_isUnit_det B₁).mpr hB₁
  have hu₂ : IsUnit B₂ := (Matrix.isUnit_iff_isUnit_det B₂).mpr hB₂
  have hinv : (Matrix.fromBlocks B₁ 0 0 B₂)⁻¹ =
      Matrix.fromBlocks B₁⁻¹ 0 0 B₂⁻¹ := by
    rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff B₁ 0 B₂ ⟨fun _ ↦ hu₂, fun _ ↦ hu₁⟩]
    simp
  rw [cMaxLogDeriv_def, cMaxLogDeriv_def, cMaxLogDeriv_def, hinv]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Block-diagonal Leibniz product rule for `cMaxInvDeriv`: for invertible blocks
$B_1 \in M_n(\mathbb{C})$ and $B_2 \in M_m(\mathbb{C})$,
`cMaxInvDeriv (Matrix.fromBlocks B₁ 0 0 B₂)` equals
`B₂.det⁻¹ * cMaxInvDeriv B₁ + B₁.det⁻¹ * cMaxInvDeriv B₂`. -/
@[grind =]
theorem cMaxInvDeriv_fromBlocks_zero {B₁ : Matrix n n ℂ} {B₂ : Matrix m m ℂ}
    (hB₁ : IsUnit B₁.det) (hB₂ : IsUnit B₂.det) :
    cMaxInvDeriv (Matrix.fromBlocks B₁ 0 0 B₂) =
      B₂.det⁻¹ * cMaxInvDeriv B₁ + B₁.det⁻¹ * cMaxInvDeriv B₂ := by
  rw [cMaxInvDeriv_eq_neg_inv_det_mul_cMaxLogDeriv,
    cMaxInvDeriv_eq_neg_inv_det_mul_cMaxLogDeriv, cMaxInvDeriv_eq_neg_inv_det_mul_cMaxLogDeriv,
    Matrix.det_fromBlocks_zero₂₁, cMaxLogDeriv_fromBlocks_zero hB₁ hB₂, mul_inv]
  ring

/-- Diagonal evaluation of `cMaxLogDeriv`: for invertible $d : n \to \mathbb{C}$ (`∀ i, d i ≠ 0`),
`cMaxLogDeriv (Matrix.diagonal d) = ∑ i : n, (d i)⁻¹`. -/
@[simp, grind =]
theorem cMaxLogDeriv_diagonal {d : n → ℂ} (hd : ∀ i : n, d i ≠ 0) :
    cMaxLogDeriv (Matrix.diagonal d) = ∑ i : n, (d i)⁻¹ := by
  let u : (n → ℂ)ˣ :=
    { val := d
      inv := fun i ↦ (d i)⁻¹
      val_inv := funext fun i ↦ mul_inv_cancel₀ (hd i)
      inv_val := funext fun i ↦ inv_mul_cancel₀ (hd i) }
  rw [cMaxLogDeriv_def, Matrix.inv_diagonal,
    show Ring.inverse d = u⁻¹.val from Ring.inverse_unit u, Matrix.trace_diagonal]
  rfl

/-- Diagonal evaluation of `cMaxInvDeriv`: for invertible $d : n \to \mathbb{C}$ (`∀ i, d i ≠ 0`),
`cMaxInvDeriv (Matrix.diagonal d) = -(∏ i : n, d i)⁻¹ * ∑ i : n, (d i)⁻¹`. -/
@[grind =]
theorem cMaxInvDeriv_diagonal {d : n → ℂ} (hd : ∀ i : n, d i ≠ 0) :
    cMaxInvDeriv (Matrix.diagonal d) = -(∏ i : n, d i)⁻¹ * ∑ i : n, (d i)⁻¹ := by
  rw [cMaxInvDeriv_eq_neg_inv_det_mul_cMaxLogDeriv, Matrix.det_diagonal,
    cMaxLogDeriv_diagonal hd]

end TopChernDerivative

/-! ### Concrete `[Nontrivial]` evaluation witness -/

/-- Explicit $2 \times 2$ diagonal evaluation of `cMaxLogDeriv` and `cMaxInvDeriv` on
$\mathrm{diag}(2, 3) \in M_2(\mathbb{C})$, witnessing `IsUnit det` and nonzero trace values
$5 / 6$ and $-5 / 36$. -/
theorem cMaxLogDeriv_diagonal_fin_two_example :
    IsUnit (Matrix.diagonal ![2, (3 : ℂ)]).det ∧
      cMaxLogDeriv (Matrix.diagonal ![2, (3 : ℂ)]) = 5 / 6 ∧
      cMaxInvDeriv (Matrix.diagonal ![2, (3 : ℂ)]) = -5 / 36 := by
  have hdet : (Matrix.diagonal ![2, (3 : ℂ)]).det = 6 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hlog : cMaxLogDeriv (Matrix.diagonal ![2, (3 : ℂ)]) = 5 / 6 := by
    rw [cMaxLogDeriv_diagonal (fun i ↦ by fin_cases i <;> norm_num), Fin.sum_univ_two]
    norm_num
  refine ⟨hdet ▸ isUnit_iff_ne_zero.mpr (by norm_num), hlog, ?_⟩
  rw [cMaxInvDeriv_eq_neg_inv_det_mul_cMaxLogDeriv, hdet, hlog]; norm_num

end AlgebraicTopology
