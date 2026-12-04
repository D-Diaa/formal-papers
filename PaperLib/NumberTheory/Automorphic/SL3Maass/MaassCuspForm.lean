module

public import PaperLib.NumberTheory.Automorphic.SL3Maass.SpectralTest
public import PaperLib.NumberTheory.Automorphic.SL3Maass.WhittakerForm
public import PaperLib.NumberTheory.DirichletCharacter.QuadraticFamily
public import PaperLib.NumberTheory.LSeries.SelfDual
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass Cusp Forms and Quadratic Twists

This module develops the archimedean Iwasawa–Casimir–Hecke geometry of $\mathrm{SL}_3(\mathbb{R})$,
the analytic class `PaperLib.AutomorphicForm.IsSL3MaassCuspForm` of normalized
$\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp forms, completed $L$-function cards for quadratic
twists $\phi \otimes \chi_{8d}$, and the $2$-removed symmetric-square $L$-function
$L^{\{2\}}(s, \mathrm{sym}^2 \phi)$.

## Main definitions

- `PaperLib.AutomorphicForm.iwasawaDiagSL3`, `PaperLib.AutomorphicForm.sl3IwasawaWave`,
  `PaperLib.AutomorphicForm.sl3VecX1`, `PaperLib.AutomorphicForm.sl3VecX2`,
  `PaperLib.AutomorphicForm.sl3VecX3`, `PaperLib.AutomorphicForm.sl3VecY1`,
  `PaperLib.AutomorphicForm.sl3VecY2`, `PaperLib.AutomorphicForm.sl3Casimir1`,
  `PaperLib.AutomorphicForm.sl3Casimir2`, `PaperLib.AutomorphicForm.sl3CasimirEigenval1`,
  `PaperLib.AutomorphicForm.sl3CasimirEigenval2`, `PaperLib.AutomorphicForm.sl3ArchimedeanPower`,
  `PaperLib.AutomorphicForm.parabolicConstantTerm21`,
  `PaperLib.AutomorphicForm.parabolicConstantTerm12`, `PaperLib.AutomorphicForm.heckeCosetSL3`,
  `PaperLib.AutomorphicForm.sl3HeckeOp`: Iwasawa positive torus, left-invariant differential and
  Casimir operators, parabolic constant terms, and $\mathrm{SL}_3$ Hecke operators.
- `PaperLib.AutomorphicForm.IsSL3MaassCuspForm`: analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass
  cusp form mixin class.
- `PaperLib.AutomorphicForm.sl3QuadTwistCard`, `PaperLib.AutomorphicForm.sl3Sym2InvEulerPoly`,
  `PaperLib.AutomorphicForm.sl3Sym2PolyCoeff`, `PaperLib.AutomorphicForm.sl3Sym2PrimePowCoeff`,
  `PaperLib.AutomorphicForm.sl3Sym2OddCoeff`, `PaperLib.AutomorphicForm.sl3Sym2OddLFunction`:
  quadratic-twist completed $L$-function cards and odd-supported symmetric-square $L$-functions.

## Main results

- `PaperLib.AutomorphicForm.iwasawaDiagSL3_one_one`, `PaperLib.AutomorphicForm.iwasawaDiagSL3_mul`,
  `PaperLib.AutomorphicForm.iwasawaDiagSL3_conj_upperUnipotent`,
  `PaperLib.AutomorphicForm.dualWeylSL3_conj_iwasawaDiagSL3`,
  `PaperLib.AutomorphicForm.sl3Casimir1_sl3ArchimedeanPower`,
  `PaperLib.AutomorphicForm.sl3Casimir2_sl3ArchimedeanPower`,
  `PaperLib.AutomorphicForm.sl3HeckeOp_one`: Iwasawa torus laws, Casimir eigenfunctions, and
  $T_1 = \mathrm{id}$.
- `PaperLib.AutomorphicForm.not_isSL3MaassCuspForm_unit`,
  `PaperLib.AutomorphicForm.not_isSL3MaassCuspForm_zero`,
  `PaperLib.AutomorphicForm.IsSL3MaassCuspForm.coeff_unique_of_waveFn_eq`,
  `PaperLib.AutomorphicForm.HeckeWhittakerForm.ν₁_eq_ν₂_of_dual_eq`,
  `PaperLib.AutomorphicForm.HeckeWhittakerForm.coeff_comm_of_dual_eq`: non-cuspidal witnesses,
  Fourier–Whittaker coefficient uniqueness, and self-duality identities.
- `PaperLib.AutomorphicForm.sl3QuadTwistCard_lFunction_eq_meromorphicContinuation`,
  `PaperLib.AutomorphicForm.sl3QuadTwistCard_lFunction_half_im`,
  `PaperLib.AutomorphicForm.sl3Sym2InvEulerPoly_eq_prod_of_satake`,
  `PaperLib.AutomorphicForm.sum_sl3Sym2PolyCoeff_mul_sl3Sym2PrimePowCoeff`,
  `PaperLib.AutomorphicForm.sl3Sym2OddCoeff_mul_of_coprime`,
  `PaperLib.AutomorphicForm.sl3Sym2OddCoeff_prime_pow`: quadratic-twist continuation and central
  reality, Satake factorization, and symmetric-square coefficient recurrences.

## References

- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge Studies in Advanced Mathematics **99**, Cambridge University Press, 2006.
- D. Bump, *Automorphic Forms on $\mathrm{GL}(3, \mathbb{R})$*, Lecture Notes in Mathematics
  **1083**, Springer, 1984, doi:10.1007/bfb0100147.
- S. D. Miller and W. Schmid, *Automorphic distributions, $L$-functions, and Voronoi summation for
  $\mathrm{GL}(3)$*, Ann. of Math. (2) **164** (2006), 423–488, doi:10.4007/annals.2006.164.423.

## Tags

SL(3, Z), Hecke-Maass cusp forms, Iwasawa coordinates, Casimir operators, quadratic twists
-/

public section

namespace PaperLib.AutomorphicForm

open scoped MatrixGroups Topology
open ComplexConjugate PaperLib.DirichletCharacter PaperLib.LSeries

/-! ### 1. $\mathrm{SL}_3(\mathbb{R})$ Iwasawa–Casimir–Hecke Geometry -/

section SL3IwasawaCasimirHecke

/-- Diagonal Iwasawa torus matrix $a(y_1, y_2) = \mathrm{diag}(y_1^{2/3} y_2^{1/3},
y_1^{-1/3} y_2^{1/3}, y_1^{-1/3} y_2^{-2/3}) \in \mathrm{SL}_3(\mathbb{R})$ for $y_1, y_2 > 0$,
and $1$ outside the positive quadrant. -/
@[expose] noncomputable def iwasawaDiagSL3 (y₁ y₂ : ℝ) : SL(3, ℝ) :=
  if h : 0 < y₁ ∧ 0 < y₂ then
    ⟨Matrix.diagonal ![y₁ ^ (2 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ),
        y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ),
        y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (-2 / 3 : ℝ)], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc (y₁ ^ (2 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ)) * (y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ)) *
            (y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (-2 / 3 : ℝ))
          = (y₁ ^ (2 / 3 : ℝ) * y₁ ^ (-1 / 3 : ℝ) * y₁ ^ (-1 / 3 : ℝ)) *
              (y₂ ^ (1 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ) * y₂ ^ (-2 / 3 : ℝ)) := by ring
        _ = y₁ ^ ((2 / 3 : ℝ) + (-1 / 3 : ℝ) + (-1 / 3 : ℝ)) *
              y₂ ^ ((1 / 3 : ℝ) + (1 / 3 : ℝ) + (-2 / 3 : ℝ)) := by
            rw [← Real.rpow_add h.1, ← Real.rpow_add h.1, ← Real.rpow_add h.2,
              ← Real.rpow_add h.2]
        _ = 1 := by norm_num⟩
  else 1

/-- Definitional formula for `PaperLib.AutomorphicForm.iwasawaDiagSL3` on $y_1, y_2 > 0$. -/
lemma iwasawaDiagSL3_def {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (iwasawaDiagSL3 y₁ y₂ : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal ![y₁ ^ (2 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ),
        y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ),
        y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (-2 / 3 : ℝ)] := by
  simp [iwasawaDiagSL3, hy₁, hy₂]

/-- At $(1, 1)$, `PaperLib.AutomorphicForm.iwasawaDiagSL3` equals the identity matrix in
$\mathrm{SL}_3(\mathbb{R})$. -/
@[simp, grind =] theorem iwasawaDiagSL3_one_one : iwasawaDiagSL3 1 1 = 1 := by
  apply Subtype.ext
  rw [iwasawaDiagSL3_def zero_lt_one zero_lt_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplicativity $a(y_1, y_2)\,a(t_1, t_2) = a(y_1 t_1, y_2 t_2)$ on the positive quadrant. -/
theorem iwasawaDiagSL3_mul {y₁ y₂ t₁ t₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    iwasawaDiagSL3 y₁ y₂ * iwasawaDiagSL3 t₁ t₂ = iwasawaDiagSL3 (y₁ * t₁) (y₂ * t₂) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, iwasawaDiagSL3_def hy₁ hy₂, iwasawaDiagSL3_def ht₁ ht₂,
    iwasawaDiagSL3_def (mul_pos hy₁ ht₁) (mul_pos hy₂ ht₂), Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.mul_rpow hy₁.le ht₁.le, Real.mul_rpow hy₂.le ht₂.le] <;> ring

private lemma iwasawaDiagSL3_inv {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (iwasawaDiagSL3 y₁ y₂)⁻¹ = iwasawaDiagSL3 y₁⁻¹ y₂⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [iwasawaDiagSL3_mul hy₁ hy₂ (inv_pos.mpr hy₁) (inv_pos.mpr hy₂),
    mul_inv_cancel₀ hy₁.ne', mul_inv_cancel₀ hy₂.ne', iwasawaDiagSL3_one_one]

/-- Positive-root scaling $a(y_1, y_2)\,u(x_1, x_2, x_3)\,a(y_1, y_2)^{-1} =
u(y_1 x_1, y_2 x_2, y_1 y_2 x_3)$ for $y_1, y_2 > 0$. -/
theorem iwasawaDiagSL3_conj_upperUnipotent (x₁ x₂ x₃ : ℝ) {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iwasawaDiagSL3 y₁ y₂ * upperUnipotentSL3 x₁ x₂ x₃ * (iwasawaDiagSL3 y₁ y₂)⁻¹ =
      upperUnipotentSL3 (y₁ * x₁) (y₂ * x₂) (y₁ * y₂ * x₃) := by
  rw [iwasawaDiagSL3_inv hy₁ hy₂]
  have hrpow₁ (a b : ℝ) : y₁ ^ a * y₁⁻¹ ^ b = y₁ ^ (a - b) := by
    rw [Real.inv_rpow hy₁.le, ← Real.rpow_neg hy₁.le, ← Real.rpow_add hy₁, sub_eq_add_neg]
  have hrpow₂ (a b : ℝ) : y₂ ^ a * y₂⁻¹ ^ b = y₂ ^ (a - b) := by
    rw [Real.inv_rpow hy₂.le, ← Real.rpow_neg hy₂.le, ← Real.rpow_add hy₂, sub_eq_add_neg]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    iwasawaDiagSL3_def hy₁ hy₂, iwasawaDiagSL3_def (inv_pos.mpr hy₁) (inv_pos.mpr hy₂)]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, upperUnipotentSL3_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
  · calc (y₁ ^ (2 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ)) * (y₁⁻¹ ^ (2 / 3 : ℝ) * y₂⁻¹ ^ (1 / 3 : ℝ))
        = (y₁ ^ (2 / 3 : ℝ) * y₁⁻¹ ^ (2 / 3 : ℝ)) * (y₂ ^ (1 / 3 : ℝ) * y₂⁻¹ ^ (1 / 3 : ℝ)) := by
          ring
      _ = 1 := by rw [hrpow₁, hrpow₂]; norm_num
  · calc (y₁ ^ (2 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ)) * x₁ *
            (y₁⁻¹ ^ (-1 / 3 : ℝ) * y₂⁻¹ ^ (1 / 3 : ℝ))
        = (y₁ ^ (2 / 3 : ℝ) * y₁⁻¹ ^ (-1 / 3 : ℝ)) *
            (y₂ ^ (1 / 3 : ℝ) * y₂⁻¹ ^ (1 / 3 : ℝ)) * x₁ := by ring
      _ = y₁ * x₁ := by rw [hrpow₁, hrpow₂]; norm_num
  · calc (y₁ ^ (2 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ)) * x₃ * (y₁⁻¹ ^ (-1 / 3 : ℝ) * y₂⁻¹ ^ (-2 / 3 : ℝ))
        = (y₁ ^ (2 / 3 : ℝ) * y₁⁻¹ ^ (-1 / 3 : ℝ)) *
            (y₂ ^ (1 / 3 : ℝ) * y₂⁻¹ ^ (-2 / 3 : ℝ)) * x₃ := by ring
      _ = y₁ * y₂ * x₃ := by rw [hrpow₁, hrpow₂]; norm_num
  · calc (y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ)) * (y₁⁻¹ ^ (-1 / 3 : ℝ) * y₂⁻¹ ^ (1 / 3 : ℝ))
        = (y₁ ^ (-1 / 3 : ℝ) * y₁⁻¹ ^ (-1 / 3 : ℝ)) * (y₂ ^ (1 / 3 : ℝ) * y₂⁻¹ ^ (1 / 3 : ℝ)) := by
          ring
      _ = 1 := by rw [hrpow₁, hrpow₂]; norm_num
  · calc (y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (1 / 3 : ℝ)) * x₂ * (y₁⁻¹ ^ (-1 / 3 : ℝ) * y₂⁻¹ ^ (-2 / 3 : ℝ))
        = (y₁ ^ (-1 / 3 : ℝ) * y₁⁻¹ ^ (-1 / 3 : ℝ)) *
            (y₂ ^ (1 / 3 : ℝ) * y₂⁻¹ ^ (-2 / 3 : ℝ)) * x₂ := by ring
      _ = y₂ * x₂ := by rw [hrpow₁, hrpow₂]; norm_num
  · calc (y₁ ^ (-1 / 3 : ℝ) * y₂ ^ (-2 / 3 : ℝ)) * (y₁⁻¹ ^ (-1 / 3 : ℝ) * y₂⁻¹ ^ (-2 / 3 : ℝ))
        = (y₁ ^ (-1 / 3 : ℝ) * y₁⁻¹ ^ (-1 / 3 : ℝ)) *
            (y₂ ^ (-2 / 3 : ℝ) * y₂⁻¹ ^ (-2 / 3 : ℝ)) := by ring
      _ = 1 := by rw [hrpow₁, hrpow₂]; norm_num

/-- Cartan–Weyl coordinate swap $w_0\,\iota(a(y_1, y_2))\,w_0 = a(y_2, y_1)$ for $y_1, y_2 > 0$. -/
theorem dualWeylSL3_conj_iwasawaDiagSL3 {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    dualWeylSL3 * specialLinearOuterInvolution (iwasawaDiagSL3 y₁ y₂) * dualWeylSL3 =
      iwasawaDiagSL3 y₂ y₁ := by
  rw [specialLinearOuterInvolution_apply, iwasawaDiagSL3_inv hy₁ hy₂]
  have hinv₁ (a : ℝ) : y₁⁻¹ ^ a = y₁ ^ (-a) := by
    rw [Real.inv_rpow hy₁.le, ← Real.rpow_neg hy₁.le]
  have hinv₂ (a : ℝ) : y₂⁻¹ ^ a = y₂ ^ (-a) := by
    rw [Real.inv_rpow hy₂.le, ← Real.rpow_neg hy₂.le]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_transpose, iwasawaDiagSL3_def (inv_pos.mpr hy₁) (inv_pos.mpr hy₂),
    iwasawaDiagSL3_def hy₂ hy₁, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, dualWeylSL3_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [hinv₁, hinv₂] <;> ring_nf

/-- Iwasawa coordinate pullback $(x_1, x_2, x_3, y_1, y_2) \mapsto
f(u(x_1, x_2, x_3)\,a(y_1, y_2))$ on $\mathrm{SL}_3(\mathbb{R})$. -/
@[expose] noncomputable def sl3IwasawaWave (f : SL(3, ℝ) → ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  f (upperUnipotentSL3 p.1 p.2.1 p.2.2.1 * iwasawaDiagSL3 p.2.2.2.1 p.2.2.2.2)

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3IwasawaWave`. -/
lemma sl3IwasawaWave_def (f : SL(3, ℝ) → ℂ) : sl3IwasawaWave f = fun p ↦
    f (upperUnipotentSL3 p.1 p.2.1 p.2.2.1 * iwasawaDiagSL3 p.2.2.2.1 p.2.2.2.2) := rfl

@[simp, grind =] lemma sl3IwasawaWave_apply (f : SL(3, ℝ) → ℂ) (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    sl3IwasawaWave f (x₁, x₂, x₃, y₁, y₂) =
      f (upperUnipotentSL3 x₁ x₂ x₃ * iwasawaDiagSL3 y₁ y₂) := rfl

/-- Left-$NA$-invariant vector field $X_1 = y_1 \partial_{x_1}$ in Iwasawa coordinates. -/
@[expose] noncomputable def sl3VecX1 (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ)
    (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  (p.2.2.2.1 : ℂ) * deriv (fun t ↦ F (t, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) p.1

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3VecX1`. -/
lemma sl3VecX1_def (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    sl3VecX1 F p =
      (p.2.2.2.1 : ℂ) * deriv (fun t ↦ F (t, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) p.1 := rfl

@[simp, grind =] lemma sl3VecX1_apply (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    sl3VecX1 F (x₁, x₂, x₃, y₁, y₂) =
      (y₁ : ℂ) * deriv (fun t ↦ F (t, x₂, x₃, y₁, y₂)) x₁ := rfl

/-- Left-$NA$-invariant vector field $X_2 = y_2(\partial_{x_2} + x_1 \partial_{x_3})$ in Iwasawa
coordinates. -/
@[expose] noncomputable def sl3VecX2 (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ)
    (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  (p.2.2.2.2 : ℂ) * (deriv (fun t ↦ F (p.1, t, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) p.2.1 +
    (p.1 : ℂ) * deriv (fun t ↦ F (p.1, p.2.1, t, p.2.2.2.1, p.2.2.2.2)) p.2.2.1)

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3VecX2`. -/
lemma sl3VecX2_def (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    sl3VecX2 F p =
      (p.2.2.2.2 : ℂ) * (deriv (fun t ↦ F (p.1, t, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) p.2.1 +
        (p.1 : ℂ) * deriv (fun t ↦ F (p.1, p.2.1, t, p.2.2.2.1, p.2.2.2.2)) p.2.2.1) := rfl

@[simp, grind =] lemma sl3VecX2_apply (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    sl3VecX2 F (x₁, x₂, x₃, y₁, y₂) =
      (y₂ : ℂ) * (deriv (fun t ↦ F (x₁, t, x₃, y₁, y₂)) x₂ +
        (x₁ : ℂ) * deriv (fun t ↦ F (x₁, x₂, t, y₁, y₂)) x₃) := rfl

/-- Left-$NA$-invariant vector field $X_3 = y_1 y_2 \partial_{x_3}$ in Iwasawa coordinates. -/
@[expose] noncomputable def sl3VecX3 (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ)
    (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  ((p.2.2.2.1 * p.2.2.2.2 : ℝ) : ℂ) *
    deriv (fun t ↦ F (p.1, p.2.1, t, p.2.2.2.1, p.2.2.2.2)) p.2.2.1

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3VecX3`. -/
lemma sl3VecX3_def (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    sl3VecX3 F p = ((p.2.2.2.1 * p.2.2.2.2 : ℝ) : ℂ) *
      deriv (fun t ↦ F (p.1, p.2.1, t, p.2.2.2.1, p.2.2.2.2)) p.2.2.1 := rfl

@[simp, grind =] lemma sl3VecX3_apply (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    sl3VecX3 F (x₁, x₂, x₃, y₁, y₂) =
      ((y₁ * y₂ : ℝ) : ℂ) * deriv (fun t ↦ F (x₁, x₂, t, y₁, y₂)) x₃ := rfl

/-- Left-$NA$-invariant Euler operator $Y_1 = y_1 \partial_{y_1}$ in Iwasawa coordinates. -/
@[expose] noncomputable def sl3VecY1 (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ)
    (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  (p.2.2.2.1 : ℂ) * deriv (fun t ↦ F (p.1, p.2.1, p.2.2.1, t, p.2.2.2.2)) p.2.2.2.1

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3VecY1`. -/
lemma sl3VecY1_def (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    sl3VecY1 F p =
      (p.2.2.2.1 : ℂ) * deriv (fun t ↦ F (p.1, p.2.1, p.2.2.1, t, p.2.2.2.2)) p.2.2.2.1 := rfl

@[simp, grind =] lemma sl3VecY1_apply (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    sl3VecY1 F (x₁, x₂, x₃, y₁, y₂) =
      (y₁ : ℂ) * deriv (fun t ↦ F (x₁, x₂, x₃, t, y₂)) y₁ := rfl

/-- Left-$NA$-invariant Euler operator $Y_2 = y_2 \partial_{y_2}$ in Iwasawa coordinates. -/
@[expose] noncomputable def sl3VecY2 (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ)
    (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  (p.2.2.2.2 : ℂ) * deriv (fun t ↦ F (p.1, p.2.1, p.2.2.1, p.2.2.2.1, t)) p.2.2.2.2

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3VecY2`. -/
lemma sl3VecY2_def (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    sl3VecY2 F p =
      (p.2.2.2.2 : ℂ) * deriv (fun t ↦ F (p.1, p.2.1, p.2.2.1, p.2.2.2.1, t)) p.2.2.2.2 := rfl

@[simp, grind =] lemma sl3VecY2_apply (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    sl3VecY2 F (x₁, x₂, x₃, y₁, y₂) =
      (y₂ : ℂ) * deriv (fun t ↦ F (x₁, x₂, x₃, y₁, t)) y₂ := rfl

/-- Quadratic Casimir differential operator $\Delta_1$ on
$\mathrm{SL}_3(\mathbb{R})/\mathrm{SO}_3(\mathbb{R})$ in Iwasawa coordinates. -/
@[expose] noncomputable def sl3Casimir1 (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ)
    (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  let A₀ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ := fun G q ↦ sl3VecY1 G q - G q
  let A₁ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
    fun G q ↦ sl3VecY2 G q - sl3VecY1 G q
  let A₂ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ := fun G q ↦ -sl3VecY2 G q + G q
  ((1 : ℂ) / 2) * (A₀ (A₀ F) p + A₁ (A₁ F) p + A₂ (A₂ F) p - 2 * F p) +
    sl3VecX1 (sl3VecX1 F) p + sl3VecX2 (sl3VecX2 F) p + sl3VecX3 (sl3VecX3 F) p

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3Casimir1`. -/
lemma sl3Casimir1_def (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    sl3Casimir1 F p =
      let A₀ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
        fun G q ↦ sl3VecY1 G q - G q
      let A₁ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
        fun G q ↦ sl3VecY2 G q - sl3VecY1 G q
      let A₂ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
        fun G q ↦ -sl3VecY2 G q + G q
      ((1 : ℂ) / 2) * (A₀ (A₀ F) p + A₁ (A₁ F) p + A₂ (A₂ F) p - 2 * F p) +
        sl3VecX1 (sl3VecX1 F) p + sl3VecX2 (sl3VecX2 F) p + sl3VecX3 (sl3VecX3 F) p := rfl

/-- Cubic Casimir differential operator $\Delta_2$ on
$\mathrm{SL}_3(\mathbb{R})/\mathrm{SO}_3(\mathbb{R})$ in Iwasawa coordinates. -/
@[expose] noncomputable def sl3Casimir2 (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ)
    (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  let A₀ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ := fun G q ↦ sl3VecY1 G q - G q
  let A₁ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
    fun G q ↦ sl3VecY2 G q - sl3VecY1 G q
  let A₂ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ := fun G q ↦ -sl3VecY2 G q + G q
  A₀ (A₁ (A₂ F)) p + (sl3VecY2 (sl3VecX1 (sl3VecX1 F)) p - sl3VecX1 (sl3VecX1 F) p) +
    (sl3VecX2 (sl3VecX2 F) p - sl3VecY1 (sl3VecX2 (sl3VecX2 F)) p) +
    (sl3VecY1 (sl3VecX3 (sl3VecX3 F)) p - sl3VecY2 (sl3VecX3 (sl3VecX3 F)) p -
      sl3VecX3 (sl3VecX3 F) p) +
    2 * sl3VecX1 (sl3VecX2 (sl3VecX3 F)) p

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3Casimir2`. -/
lemma sl3Casimir2_def (F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    sl3Casimir2 F p =
      let A₀ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
        fun G q ↦ sl3VecY1 G q - G q
      let A₁ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
        fun G q ↦ sl3VecY2 G q - sl3VecY1 G q
      let A₂ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
        fun G q ↦ -sl3VecY2 G q + G q
      A₀ (A₁ (A₂ F)) p + (sl3VecY2 (sl3VecX1 (sl3VecX1 F)) p - sl3VecX1 (sl3VecX1 F) p) +
        (sl3VecX2 (sl3VecX2 F) p - sl3VecY1 (sl3VecX2 (sl3VecX2 F)) p) +
        (sl3VecY1 (sl3VecX3 (sl3VecX3 F)) p - sl3VecY2 (sl3VecX3 (sl3VecX3 F)) p -
          sl3VecX3 (sl3VecX3 F) p) +
        2 * sl3VecX1 (sl3VecX2 (sl3VecX3 F)) p := rfl

/-- Spectral quadratic Casimir eigenvalue $\lambda_{\Delta_1}(\pi) =
\frac{1}{2}\bigl(\sum_{i=0}^2 \alpha_i(\pi)^2 - 2\bigr)$. -/
@[expose] noncomputable def sl3CasimirEigenval1 (π : HeckeWhittakerForm) : ℂ :=
  ((1 : ℂ) / 2) * ((∑ i : Fin 3, (π.langlandsParam i) ^ 2) - 2)

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3CasimirEigenval1`. -/
lemma sl3CasimirEigenval1_def (π : HeckeWhittakerForm) :
    sl3CasimirEigenval1 π = ((1 : ℂ) / 2) * ((∑ i : Fin 3, (π.langlandsParam i) ^ 2) - 2) := rfl

/-- Spectral cubic Casimir eigenvalue $\lambda_{\Delta_2}(\pi) = -\prod_{i=0}^2 \alpha_i(\pi)$. -/
@[expose] noncomputable def sl3CasimirEigenval2 (π : HeckeWhittakerForm) : ℂ :=
  -∏ i : Fin 3, π.langlandsParam i

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3CasimirEigenval2`. -/
lemma sl3CasimirEigenval2_def (π : HeckeWhittakerForm) :
    sl3CasimirEigenval2 π = -∏ i : Fin 3, π.langlandsParam i := rfl

/-- Archimedean Iwasawa power function $I_{\nu_1, \nu_2}(x, y) = y_1^{\nu_1 + 2\nu_2}
y_2^{2\nu_1 + \nu_2}$. -/
@[expose] noncomputable def sl3ArchimedeanPower (ν₁ ν₂ : ℂ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  (p.2.2.2.1 : ℂ) ^ (ν₁ + 2 * ν₂) * (p.2.2.2.2 : ℂ) ^ (2 * ν₁ + ν₂)

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3ArchimedeanPower`. -/
lemma sl3ArchimedeanPower_def (ν₁ ν₂ : ℂ) : sl3ArchimedeanPower ν₁ ν₂ =
    fun p ↦ (p.2.2.2.1 : ℂ) ^ (ν₁ + 2 * ν₂) * (p.2.2.2.2 : ℂ) ^ (2 * ν₁ + ν₂) := rfl

@[simp, grind =] lemma sl3ArchimedeanPower_apply (ν₁ ν₂ : ℂ) (x₁ x₂ x₃ y₁ y₂ : ℝ) :
    sl3ArchimedeanPower ν₁ ν₂ (x₁, x₂, x₃, y₁, y₂) =
      (y₁ : ℂ) ^ (ν₁ + 2 * ν₂) * (y₂ : ℂ) ^ (2 * ν₁ + ν₂) := rfl

private lemma euler_deriv_ofReal_cpow {y : ℝ} (hy : 0 < y) (K r : ℂ) :
    (y : ℂ) * deriv (fun t : ℝ ↦ K * (t : ℂ) ^ r) y = r * (K * (y : ℂ) ^ r) := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hy0 : y ≠ 0 := hy.ne'
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
    have hd : HasDerivAt (fun t : ℝ ↦ K * (t : ℂ) ^ r) (K * (r * (y : ℂ) ^ (r - 1))) y :=
      (hasDerivAt_ofReal_cpow_const hy0 hr).const_mul K
    rw [hd.deriv]
    calc (y : ℂ) * (K * (r * (y : ℂ) ^ (r - 1)))
        = r * (K * ((y : ℂ) ^ (1 : ℂ) * (y : ℂ) ^ (r - 1))) := by rw [Complex.cpow_one]; ring
      _ = r * (K * (y : ℂ) ^ r) := by rw [← Complex.cpow_add _ _ hyc]; ring_nf

private lemma sl3VecY1_on_pos {ν₁ ν₂ c : ℂ} {G : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ}
    (hG : ∀ x₁ x₂ x₃ y₁ y₂ : ℝ, 0 < y₁ → 0 < y₂ →
      G (x₁, x₂, x₃, y₁, y₂) = c * sl3ArchimedeanPower ν₁ ν₂ (x₁, x₂, x₃, y₁, y₂))
    (x₁ x₂ x₃ : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    sl3VecY1 G (x₁, x₂, x₃, y₁, y₂) =
      (c * (ν₁ + 2 * ν₂)) * sl3ArchimedeanPower ν₁ ν₂ (x₁, x₂, x₃, y₁, y₂) := by
  rw [sl3VecY1_apply]
  have hev : (fun t : ℝ ↦ G (x₁, x₂, x₃, t, y₂)) =ᶠ[𝓝 y₁]
      fun t : ℝ ↦ (c * (y₂ : ℂ) ^ (2 * ν₁ + ν₂)) * (t : ℂ) ^ (ν₁ + 2 * ν₂) := by
    filter_upwards [Ioi_mem_nhds hy₁] with t ht
    rw [hG x₁ x₂ x₃ t y₂ ht hy₂, sl3ArchimedeanPower_apply]; ring
  rw [hev.deriv_eq, euler_deriv_ofReal_cpow hy₁, sl3ArchimedeanPower_apply]; ring

private lemma sl3VecY2_on_pos {ν₁ ν₂ c : ℂ} {G : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ}
    (hG : ∀ x₁ x₂ x₃ y₁ y₂ : ℝ, 0 < y₁ → 0 < y₂ →
      G (x₁, x₂, x₃, y₁, y₂) = c * sl3ArchimedeanPower ν₁ ν₂ (x₁, x₂, x₃, y₁, y₂))
    (x₁ x₂ x₃ : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    sl3VecY2 G (x₁, x₂, x₃, y₁, y₂) =
      (c * (2 * ν₁ + ν₂)) * sl3ArchimedeanPower ν₁ ν₂ (x₁, x₂, x₃, y₁, y₂) := by
  rw [sl3VecY2_apply]
  have hev : (fun t : ℝ ↦ G (x₁, x₂, x₃, y₁, t)) =ᶠ[𝓝 y₂]
      fun t : ℝ ↦ (c * (y₁ : ℂ) ^ (ν₁ + 2 * ν₂)) * (t : ℂ) ^ (2 * ν₁ + ν₂) := by
    filter_upwards [Ioi_mem_nhds hy₂] with t ht
    rw [hG x₁ x₂ x₃ y₁ t hy₁ ht, sl3ArchimedeanPower_apply]; ring
  rw [hev.deriv_eq, euler_deriv_ofReal_cpow hy₂, sl3ArchimedeanPower_apply]; ring

private lemma sl3VecX_sl3ArchimedeanPower_zero (ν₁ ν₂ : ℂ) :
    sl3VecX1 (sl3ArchimedeanPower ν₁ ν₂) = 0 ∧
      sl3VecX2 (sl3ArchimedeanPower ν₁ ν₂) = 0 ∧
      sl3VecX3 (sl3ArchimedeanPower ν₁ ν₂) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext ⟨x₁, x₂, x₃, y₁, y₂⟩; simp [sl3ArchimedeanPower_apply])

/-- On $y_1, y_2 > 0$, `sl3ArchimedeanPower π.ν₁ π.ν₂` is an eigenfunction of `sl3Casimir1` with
eigenvalue `sl3CasimirEigenval1 π`. -/
theorem sl3Casimir1_sl3ArchimedeanPower (π : HeckeWhittakerForm) (x₁ x₂ x₃ : ℝ) {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    sl3Casimir1 (sl3ArchimedeanPower π.ν₁ π.ν₂) (x₁, x₂, x₃, y₁, y₂) =
      sl3CasimirEigenval1 π * sl3ArchimedeanPower π.ν₁ π.ν₂ (x₁, x₂, x₃, y₁, y₂) := by
  set F := sl3ArchimedeanPower π.ν₁ π.ν₂
  obtain ⟨hX1, hX2, hX3⟩ := sl3VecX_sl3ArchimedeanPower_zero π.ν₁ π.ν₂
  have hF : ∀ u₁ u₂ u₃ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      F (u₁, u₂, u₃, v₁, v₂) = 1 * F (u₁, u₂, u₃, v₁, v₂) := fun _ _ _ _ _ _ _ ↦ (one_mul _).symm
  let A₀ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ := fun G q ↦ sl3VecY1 G q - G q
  let A₁ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
    fun G q ↦ sl3VecY2 G q - sl3VecY1 G q
  let A₂ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ := fun G q ↦ -sl3VecY2 G q + G q
  have hA₀ : ∀ u₁ u₂ u₃ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      A₀ F (u₁, u₂, u₃, v₁, v₂) = (π.ν₁ + 2 * π.ν₂ - 1) * F (u₁, u₂, u₃, v₁, v₂) := by
    intro u₁ u₂ u₃ v₁ v₂ hv₁ hv₂
    change sl3VecY1 F (u₁, u₂, u₃, v₁, v₂) - F (u₁, u₂, u₃, v₁, v₂) = _
    rw [sl3VecY1_on_pos hF _ _ _ hv₁ hv₂]; ring
  have hA₁ : ∀ u₁ u₂ u₃ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      A₁ F (u₁, u₂, u₃, v₁, v₂) = (π.ν₁ - π.ν₂) * F (u₁, u₂, u₃, v₁, v₂) := by
    intro u₁ u₂ u₃ v₁ v₂ hv₁ hv₂
    change sl3VecY2 F (u₁, u₂, u₃, v₁, v₂) - sl3VecY1 F (u₁, u₂, u₃, v₁, v₂) = _
    rw [sl3VecY2_on_pos hF _ _ _ hv₁ hv₂, sl3VecY1_on_pos hF _ _ _ hv₁ hv₂]; ring
  have hA₂ : ∀ u₁ u₂ u₃ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      A₂ F (u₁, u₂, u₃, v₁, v₂) = (-2 * π.ν₁ - π.ν₂ + 1) * F (u₁, u₂, u₃, v₁, v₂) := by
    intro u₁ u₂ u₃ v₁ v₂ hv₁ hv₂
    change -sl3VecY2 F (u₁, u₂, u₃, v₁, v₂) + F (u₁, u₂, u₃, v₁, v₂) = _
    rw [sl3VecY2_on_pos hF _ _ _ hv₁ hv₂]; ring
  have hA₀₀ : A₀ (A₀ F) (x₁, x₂, x₃, y₁, y₂) =
      (π.ν₁ + 2 * π.ν₂ - 1) ^ 2 * F (x₁, x₂, x₃, y₁, y₂) := by
    change sl3VecY1 (A₀ F) (x₁, x₂, x₃, y₁, y₂) - A₀ F (x₁, x₂, x₃, y₁, y₂) = _
    rw [sl3VecY1_on_pos hA₀ _ _ _ hy₁ hy₂, hA₀ x₁ x₂ x₃ y₁ y₂ hy₁ hy₂]; ring
  have hA₁₁ : A₁ (A₁ F) (x₁, x₂, x₃, y₁, y₂) = (π.ν₁ - π.ν₂) ^ 2 * F (x₁, x₂, x₃, y₁, y₂) := by
    change sl3VecY2 (A₁ F) (x₁, x₂, x₃, y₁, y₂) - sl3VecY1 (A₁ F) (x₁, x₂, x₃, y₁, y₂) = _
    rw [sl3VecY2_on_pos hA₁ _ _ _ hy₁ hy₂, sl3VecY1_on_pos hA₁ _ _ _ hy₁ hy₂]; ring
  have hA₂₂ : A₂ (A₂ F) (x₁, x₂, x₃, y₁, y₂) =
      (-2 * π.ν₁ - π.ν₂ + 1) ^ 2 * F (x₁, x₂, x₃, y₁, y₂) := by
    change -sl3VecY2 (A₂ F) (x₁, x₂, x₃, y₁, y₂) + A₂ F (x₁, x₂, x₃, y₁, y₂) = _
    rw [sl3VecY2_on_pos hA₂ _ _ _ hy₁ hy₂, hA₂ x₁ x₂ x₃ y₁ y₂ hy₁ hy₂]; ring
  have hz1 : sl3VecX1 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁, x₂, x₃, y₁, y₂) = 0 := by simp
  have hz2 : sl3VecX2 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁, x₂, x₃, y₁, y₂) = 0 := by simp
  have hz3 : sl3VecX3 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁, x₂, x₃, y₁, y₂) = 0 := by simp
  rw [sl3Casimir1_def]
  change ((1 : ℂ) / 2) * (A₀ (A₀ F) (x₁, x₂, x₃, y₁, y₂) + A₁ (A₁ F) (x₁, x₂, x₃, y₁, y₂) +
      A₂ (A₂ F) (x₁, x₂, x₃, y₁, y₂) - 2 * F (x₁, x₂, x₃, y₁, y₂)) +
      sl3VecX1 (sl3VecX1 F) (x₁, x₂, x₃, y₁, y₂) + sl3VecX2 (sl3VecX2 F) (x₁, x₂, x₃, y₁, y₂) +
      sl3VecX3 (sl3VecX3 F) (x₁, x₂, x₃, y₁, y₂) = _
  rw [hX1, hX2, hX3, hz1, hz2, hz3, hA₀₀, hA₁₁, hA₂₂, sl3CasimirEigenval1_def, Fin.sum_univ_three,
    π.langlandsParam_zero, π.langlandsParam_one, π.langlandsParam_two, π.langlandsParam0_apply,
    π.langlandsParam1_apply, π.langlandsParam2_apply]
  ring

/-- On $y_1, y_2 > 0$, `sl3ArchimedeanPower π.ν₁ π.ν₂` is an eigenfunction of `sl3Casimir2` with
eigenvalue `sl3CasimirEigenval2 π`. -/
theorem sl3Casimir2_sl3ArchimedeanPower (π : HeckeWhittakerForm) (x₁ x₂ x₃ : ℝ) {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    sl3Casimir2 (sl3ArchimedeanPower π.ν₁ π.ν₂) (x₁, x₂, x₃, y₁, y₂) =
      sl3CasimirEigenval2 π * sl3ArchimedeanPower π.ν₁ π.ν₂ (x₁, x₂, x₃, y₁, y₂) := by
  set F := sl3ArchimedeanPower π.ν₁ π.ν₂
  obtain ⟨hX1, hX2, hX3⟩ := sl3VecX_sl3ArchimedeanPower_zero π.ν₁ π.ν₂
  have hF : ∀ u₁ u₂ u₃ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      F (u₁, u₂, u₃, v₁, v₂) = 1 * F (u₁, u₂, u₃, v₁, v₂) := fun _ _ _ _ _ _ _ ↦ (one_mul _).symm
  let A₀ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ := fun G q ↦ sl3VecY1 G q - G q
  let A₁ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ :=
    fun G q ↦ sl3VecY2 G q - sl3VecY1 G q
  let A₂ : ((ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ := fun G q ↦ -sl3VecY2 G q + G q
  have hA₂ : ∀ u₁ u₂ u₃ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      A₂ F (u₁, u₂, u₃, v₁, v₂) = (-2 * π.ν₁ - π.ν₂ + 1) * F (u₁, u₂, u₃, v₁, v₂) := by
    intro u₁ u₂ u₃ v₁ v₂ hv₁ hv₂
    change -sl3VecY2 F (u₁, u₂, u₃, v₁, v₂) + F (u₁, u₂, u₃, v₁, v₂) = _
    rw [sl3VecY2_on_pos hF _ _ _ hv₁ hv₂]; ring
  have hA₁₂ : ∀ u₁ u₂ u₃ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      A₁ (A₂ F) (u₁, u₂, u₃, v₁, v₂) =
        ((-2 * π.ν₁ - π.ν₂ + 1) * (π.ν₁ - π.ν₂)) * F (u₁, u₂, u₃, v₁, v₂) := by
    intro u₁ u₂ u₃ v₁ v₂ hv₁ hv₂
    change sl3VecY2 (A₂ F) (u₁, u₂, u₃, v₁, v₂) - sl3VecY1 (A₂ F) (u₁, u₂, u₃, v₁, v₂) = _
    rw [sl3VecY2_on_pos hA₂ _ _ _ hv₁ hv₂, sl3VecY1_on_pos hA₂ _ _ _ hv₁ hv₂]; ring
  have hA₀₁₂ : A₀ (A₁ (A₂ F)) (x₁, x₂, x₃, y₁, y₂) =
      ((π.ν₁ + 2 * π.ν₂ - 1) * (π.ν₁ - π.ν₂) * (-2 * π.ν₁ - π.ν₂ + 1)) *
        F (x₁, x₂, x₃, y₁, y₂) := by
    change sl3VecY1 (A₁ (A₂ F)) (x₁, x₂, x₃, y₁, y₂) - A₁ (A₂ F) (x₁, x₂, x₃, y₁, y₂) = _
    rw [sl3VecY1_on_pos hA₁₂ _ _ _ hy₁ hy₂, hA₁₂ x₁ x₂ x₃ y₁ y₂ hy₁ hy₂]; ring
  have hzX1 : sl3VecX1 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) = 0 := by ext ⟨_, _, _, _, _⟩; simp
  have hzX2 : sl3VecX2 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) = 0 := by ext ⟨_, _, _, _, _⟩; simp
  have hzX3 : sl3VecX3 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) = 0 := by ext ⟨_, _, _, _, _⟩; simp
  have hzY1 : sl3VecY1 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) = 0 := by ext ⟨_, _, _, _, _⟩; simp
  have hzY2 : sl3VecY2 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) = 0 := by ext ⟨_, _, _, _, _⟩; simp
  have hzX1_pt : sl3VecX1 (0 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℂ) (x₁, x₂, x₃, y₁, y₂) = 0 := by simp
  rw [sl3Casimir2_def]
  change A₀ (A₁ (A₂ F)) (x₁, x₂, x₃, y₁, y₂) +
      (sl3VecY2 (sl3VecX1 (sl3VecX1 F)) (x₁, x₂, x₃, y₁, y₂) -
        sl3VecX1 (sl3VecX1 F) (x₁, x₂, x₃, y₁, y₂)) +
      (sl3VecX2 (sl3VecX2 F) (x₁, x₂, x₃, y₁, y₂) -
        sl3VecY1 (sl3VecX2 (sl3VecX2 F)) (x₁, x₂, x₃, y₁, y₂)) +
      (sl3VecY1 (sl3VecX3 (sl3VecX3 F)) (x₁, x₂, x₃, y₁, y₂) -
        sl3VecY2 (sl3VecX3 (sl3VecX3 F)) (x₁, x₂, x₃, y₁, y₂) -
        sl3VecX3 (sl3VecX3 F) (x₁, x₂, x₃, y₁, y₂)) +
      2 * sl3VecX1 (sl3VecX2 (sl3VecX3 F)) (x₁, x₂, x₃, y₁, y₂) = _
  rw [hX1, hX2, hX3, hzX1, hzX2, hzX3, hzY1, hzY2, hzX1_pt, hA₀₁₂, sl3CasimirEigenval2_def,
    Fin.prod_univ_three, π.langlandsParam_zero, π.langlandsParam_one, π.langlandsParam_two,
    π.langlandsParam0_apply, π.langlandsParam1_apply, π.langlandsParam2_apply]
  simp only [Pi.zero_apply]; ring

/-- Constant term along the $(2, 1)$ maximal parabolic unipotent radical
$U_{2,1}(\mathbb{Z})\backslash U_{2,1}(\mathbb{R})$. -/
@[expose] noncomputable def parabolicConstantTerm21 (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) : ℂ :=
  ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, f (upperUnipotentSL3 0 u₂ u₃ * g)

/-- Definitional equation for `PaperLib.AutomorphicForm.parabolicConstantTerm21`. -/
lemma parabolicConstantTerm21_def (f : SL(3, ℝ) → ℂ) : parabolicConstantTerm21 f =
    fun g ↦ ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, f (upperUnipotentSL3 0 u₂ u₃ * g) := rfl

@[simp, grind =] lemma parabolicConstantTerm21_apply (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) :
    parabolicConstantTerm21 f g =
      ∫ u₂ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, f (upperUnipotentSL3 0 u₂ u₃ * g) := rfl

/-- Constant term along the $(1, 2)$ maximal parabolic unipotent radical
$U_{1,2}(\mathbb{Z})\backslash U_{1,2}(\mathbb{R})$. -/
@[expose] noncomputable def parabolicConstantTerm12 (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) : ℂ :=
  ∫ u₁ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, f (upperUnipotentSL3 u₁ 0 u₃ * g)

/-- Definitional equation for `PaperLib.AutomorphicForm.parabolicConstantTerm12`. -/
lemma parabolicConstantTerm12_def (f : SL(3, ℝ) → ℂ) : parabolicConstantTerm12 f =
    fun g ↦ ∫ u₁ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, f (upperUnipotentSL3 u₁ 0 u₃ * g) := rfl

@[simp, grind =] lemma parabolicConstantTerm12_apply (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) :
    parabolicConstantTerm12 f g =
      ∫ u₁ in (0 : ℝ)..1, ∫ u₃ in (0 : ℝ)..1, f (upperUnipotentSL3 u₁ 0 u₃ * g) := rfl

private lemma heckeCoset_det_eq_one {a b c : ℕ} (h : 0 < a * b * c) (b₁ b₂ b₃ : ℕ) :
    (let s : ℝ := ((a * b * c : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
    Matrix.of fun (i j : Fin 3) ↦ match i, j with
      | 0, 0 => s * a | 0, 1 => s * b₁ | 0, 2 => s * b₃
      | 1, 0 => 0     | 1, 1 => s * b  | 1, 2 => s * b₂
      | 2, 0 => 0     | 2, 1 => 0      | 2, 2 => s * c).det = 1 := by
  have hpos : (0 : ℝ) < ((a * b * c : ℕ) : ℝ) := Nat.cast_pos.mpr h
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, mul_zero, sub_zero, zero_mul, add_zero]
  set s : ℝ := ((a * b * c : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
  calc (s * a) * (s * b) * (s * c)
      = s * s * s * ((a * b * c : ℕ) : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; push_cast; ring
    _ = ((a * b * c : ℕ) : ℝ) ^ ((-1 / 3 : ℝ) + (-1 / 3 : ℝ) + (-1 / 3 : ℝ) + 1) := by
        dsimp [s]; rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    _ = 1 := by norm_num

/-- Determinant-$1$ rescaled upper-triangular Hecke coset representative
$(a b c)^{-1/3} \begin{pmatrix} a & b_1 & b_3 \\ 0 & b & b_2 \\ 0 & 0 & c \end{pmatrix} \in
\mathrm{SL}_3(\mathbb{R})$ when $a b c > 0$, and $1$ otherwise. -/
@[expose] noncomputable def heckeCosetSL3 (a b c b₁ b₂ b₃ : ℕ) : SL(3, ℝ) :=
  if h : 0 < a * b * c then
    let s : ℝ := ((a * b * c : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
    ⟨Matrix.of fun (i j : Fin 3) ↦ match i, j with
      | 0, 0 => s * a | 0, 1 => s * b₁ | 0, 2 => s * b₃
      | 1, 0 => 0     | 1, 1 => s * b  | 1, 2 => s * b₂
      | 2, 0 => 0     | 2, 1 => 0      | 2, 2 => s * c, by
        exact heckeCoset_det_eq_one h b₁ b₂ b₃⟩
  else 1

/-- Definitional matrix formula for `PaperLib.AutomorphicForm.heckeCosetSL3` when
$a b c > 0$. -/
lemma heckeCosetSL3_def {a b c : ℕ} (h : 0 < a * b * c) (b₁ b₂ b₃ : ℕ) :
    (heckeCosetSL3 a b c b₁ b₂ b₃ : Matrix (Fin 3) (Fin 3) ℝ) =
      let s : ℝ := ((a * b * c : ℕ) : ℝ) ^ (-1 / 3 : ℝ)
      Matrix.of fun (i j : Fin 3) ↦ match i, j with
        | 0, 0 => s * a | 0, 1 => s * b₁ | 0, 2 => s * b₃
        | 1, 0 => 0     | 1, 1 => s * b  | 1, 2 => s * b₂
        | 2, 0 => 0     | 2, 1 => 0      | 2, 2 => s * c := by
  simp [heckeCosetSL3, h]

/-- Upper-triangular $\mathrm{SL}_3(\mathbb{Z})$ Hecke operator $T_n$ for $n \ge 1$ (and $0$ at
$n = 0$). -/
@[expose] noncomputable def sl3HeckeOp (n : ℕ) (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) : ℂ :=
  if n = 0 then 0
  else
    (n : ℂ)⁻¹ *
      ∑ t ∈ (n.divisors ×ˢ n.divisors ×ˢ n.divisors).filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n),
        ∑ b₁ ∈ Finset.range t.2.1, ∑ b₂ ∈ Finset.range t.2.2, ∑ b₃ ∈ Finset.range t.2.2,
          f (heckeCosetSL3 t.1 t.2.1 t.2.2 b₁ b₂ b₃ * g)

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3HeckeOp`. -/
lemma sl3HeckeOp_def (n : ℕ) (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) :
    sl3HeckeOp n f g =
      if n = 0 then 0
      else
        (n : ℂ)⁻¹ *
          ∑ t ∈ (n.divisors ×ˢ n.divisors ×ˢ n.divisors).filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n),
            ∑ b₁ ∈ Finset.range t.2.1, ∑ b₂ ∈ Finset.range t.2.2, ∑ b₃ ∈ Finset.range t.2.2,
              f (heckeCosetSL3 t.1 t.2.1 t.2.2 b₁ b₂ b₃ * g) := rfl

@[simp, grind =] lemma sl3HeckeOp_zero (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) :
    sl3HeckeOp 0 f g = 0 := rfl

/-- Evaluation formula for `PaperLib.AutomorphicForm.sl3HeckeOp` when $n \ge 1$. -/
lemma sl3HeckeOp_apply_of_pos {n : ℕ} (hn : 1 ≤ n) (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) :
    sl3HeckeOp n f g =
      (n : ℂ)⁻¹ *
        ∑ t ∈ (n.divisors ×ˢ n.divisors ×ˢ n.divisors).filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n),
          ∑ b₁ ∈ Finset.range t.2.1, ∑ b₂ ∈ Finset.range t.2.2, ∑ b₃ ∈ Finset.range t.2.2,
            f (heckeCosetSL3 t.1 t.2.1 t.2.2 b₁ b₂ b₃ * g) :=
  ite_eq_right (Nat.pos_iff_ne_zero.mp hn)

/-- At $n = 1$, the Hecke operator $T_1$ is the identity operator. -/
@[simp] theorem sl3HeckeOp_one (f : SL(3, ℝ) → ℂ) (g : SL(3, ℝ)) : sl3HeckeOp 1 f g = f g := by
  rw [sl3HeckeOp_apply_of_pos le_rfl]
  have hdiv : ((1 : ℕ).divisors ×ˢ (1 : ℕ).divisors ×ˢ (1 : ℕ).divisors).filter
      (fun t ↦ t.1 * t.2.1 * t.2.2 = 1) = {(1, 1, 1)} := by decide
  have hcoset : heckeCosetSL3 1 1 1 0 0 0 = 1 := by
    apply Subtype.ext; rw [heckeCosetSL3_def (by decide)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiv, Finset.sum_singleton]; simp [hcoset]

end SL3IwasawaCasimirHecke

/-! ### 2. Analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass Cusp Forms and Self-Duality -/

section IsSL3MaassCuspForm

/-- Analytic-automorphic mixin characterizing a normalized $\mathrm{SL}_3(\mathbb{Z})$
Hecke–Maass cusp form. -/
class IsSL3MaassCuspForm (π : HeckeWhittakerForm) : Prop extends
    IsSL3HeckeMaassCuspForm π where
  /-- Right $\mathrm{SO}_3(\mathbb{R})$-invariance $f_\pi(g k) = f_\pi(g)$. -/
  right_so3_invariant : ∀ (g k : SL(3, ℝ)), k.1.transpose * k.1 = 1 → π.waveFn (g * k) = π.waveFn g
  /-- Smoothness of the Iwasawa pullback on the positive quadrant $\{y_1 > 0,\, y_2 > 0\}$. -/
  smooth_iwasawa :
    ContDiffOn ℝ (⊤ : ℕ∞) (sl3IwasawaWave π.waveFn) {p | 0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2}
  /-- Uniform boundedness of the cuspidal wave function on $\mathrm{SL}_3(\mathbb{R})$. -/
  bounded_waveFn : ∃ B : ℝ, ∀ g : SL(3, ℝ), ‖π.waveFn g‖ ≤ B
  /-- Vanishing of the $(2, 1)$ maximal parabolic constant term. -/
  cuspidal_parabolic21 : ∀ g : SL(3, ℝ), parabolicConstantTerm21 π.waveFn g = 0
  /-- Vanishing of the $(1, 2)$ maximal parabolic constant term. -/
  cuspidal_parabolic12 : ∀ g : SL(3, ℝ), parabolicConstantTerm12 π.waveFn g = 0
  /-- Quadratic Casimir eigenfunction equation on $y_1, y_2 > 0$. -/
  casimir1_eigen : ∀ (x₁ x₂ x₃ y₁ y₂ : ℝ), 0 < y₁ → 0 < y₂ →
    sl3Casimir1 (sl3IwasawaWave π.waveFn) (x₁, x₂, x₃, y₁, y₂) =
      sl3CasimirEigenval1 π * sl3IwasawaWave π.waveFn (x₁, x₂, x₃, y₁, y₂)
  /-- Cubic Casimir eigenfunction equation on $y_1, y_2 > 0$. -/
  casimir2_eigen : ∀ (x₁ x₂ x₃ y₁ y₂ : ℝ), 0 < y₁ → 0 < y₂ →
    sl3Casimir2 (sl3IwasawaWave π.waveFn) (x₁, x₂, x₃, y₁, y₂) =
      sl3CasimirEigenval2 π * sl3IwasawaWave π.waveFn (x₁, x₂, x₃, y₁, y₂)
  /-- Eigenfunction equation for all Hecke operators $T_n$ ($n \ge 1$) on $\pi$. -/
  hecke_eigen : ∀ {n : ℕ}, 1 ≤ n → ∀ g : SL(3, ℝ),
    sl3HeckeOp n π.waveFn g = π.coeff 1 n * π.waveFn g
  /-- Eigenfunction equation for all Hecke operators $T_n$ ($n \ge 1$) on the dual $\tilde{\pi}$. -/
  dual_hecke_eigen : ∀ {n : ℕ}, 1 ≤ n → ∀ g : SL(3, ℝ),
    sl3HeckeOp n π.dual.waveFn g = π.coeff n 1 * π.dual.waveFn g
  /-- Exact prime Hecke recurrence on $\pi$. -/
  hasExactPrimeHeckeRecurrence : HasExactPrimeHeckeRecurrence π
  /-- Exact prime Hecke recurrence on the contragredient dual $\tilde{\pi}$. -/
  hasExactPrimeHeckeRecurrence_dual : HasExactPrimeHeckeRecurrence π.dual
  /-- Iwasawa scaling of the $(m_1, m_2)$ unipotent Fourier–Whittaker integral for $m_1, m_2 \ge 1$
  and $y_1, y_2 > 0$. -/
  whittaker_scaling : ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → 1 ≤ m₂ → ∀ {y₁ y₂ : ℝ}, 0 < y₁ → 0 < y₂ →
    whittakerFourierIntegral π.waveFn (m₁ : ℤ) (m₂ : ℤ) (iwasawaDiagSL3 y₁ y₂) =
      (π.coeff m₁ m₂ / ((m₁ : ℂ) * (m₂ : ℂ))) *
        whittakerFourierIntegral π.waveFn 1 1 (iwasawaDiagSL3 ((m₁ : ℝ) * y₁) ((m₂ : ℝ) * y₂))
  /-- Nonvanishing of the $(1, 1)$ unipotent Fourier–Whittaker integral on the Iwasawa torus. -/
  whittaker_one_one_nonvanishing : ∃ y₁ y₂ : ℝ, 0 < y₁ ∧ 0 < y₂ ∧
    whittakerFourierIntegral π.waveFn 1 1 (iwasawaDiagSL3 y₁ y₂) ≠ 0

/-- The constant unit witness `HeckeWhittakerForm.unit` is not cuspidal and violates
`IsSL3MaassCuspForm`. -/
theorem not_isSL3MaassCuspForm_unit : ¬ IsSL3MaassCuspForm HeckeWhittakerForm.unit := by
  intro h
  have h0 := h.cuspidal_parabolic21 1
  simp only [parabolicConstantTerm21_apply, HeckeWhittakerForm.unit_waveFn,
    intervalIntegral.integral_const, sub_zero, one_smul, one_ne_zero] at h0

/-- The zero witness `HeckeWhittakerForm.zero` violates `IsSL3MaassCuspForm`. -/
theorem not_isSL3MaassCuspForm_zero : ¬ IsSL3MaassCuspForm HeckeWhittakerForm.zero :=
  fun h ↦ not_isSL3HeckeMaassCuspForm_zero h.toIsSL3HeckeMaassCuspForm

/-- Two analytic $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp forms with the same wave function
have identical Fourier–Whittaker coefficients. -/
theorem IsSL3MaassCuspForm.coeff_unique_of_waveFn_eq {π₁ π₂ : HeckeWhittakerForm}
    [h₁ : IsSL3MaassCuspForm π₁] [h₂ : IsSL3MaassCuspForm π₂] (hwave : π₁.waveFn = π₂.waveFn) :
    π₁.coeff = π₂.coeff := by
  ext m₁ m₂
  rcases eq_or_ne m₁ 0 with rfl | hm₁0
  · rw [h₁.coeff_zero_left, h₂.coeff_zero_left]
  rcases eq_or_ne m₂ 0 with rfl | hm₂0
  · rw [h₁.coeff_zero_right, h₂.coeff_zero_right]
  have hm₁ : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr hm₁0
  have hm₂ : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.mpr hm₂0
  obtain ⟨y₁₀, y₂₀, hy₁₀, hy₂₀, hW₀⟩ := h₁.whittaker_one_one_nonvanishing
  have hm₁pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
  have hm₂pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
  have hy₁ : 0 < y₁₀ / (m₁ : ℝ) := div_pos hy₁₀ hm₁pos
  have hy₂ : 0 < y₂₀ / (m₂ : ℝ) := div_pos hy₂₀ hm₂pos
  have hs₁ := h₁.whittaker_scaling hm₁ hm₂ hy₁ hy₂
  have hs₂ := h₂.whittaker_scaling hm₁ hm₂ hy₁ hy₂
  rw [← hwave] at hs₂
  rw [mul_div_cancel₀ _ hm₁pos.ne', mul_div_cancel₀ _ hm₂pos.ne'] at hs₁ hs₂
  have hdiv : π₁.coeff m₁ m₂ / ((m₁ : ℂ) * (m₂ : ℂ)) =
      π₂.coeff m₁ m₂ / ((m₁ : ℂ) * (m₂ : ℂ)) := mul_right_cancel₀ hW₀ (hs₁.symm.trans hs₂)
  have hmn : (m₁ : ℂ) * (m₂ : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm₁0) (Nat.cast_ne_zero.mpr hm₂0)
  exact (div_left_inj₀ hmn).mp hdiv

namespace HeckeWhittakerForm

/-- Self-duality $\tilde{\pi} = \pi$ forces equal spectral parameters $\nu_1 = \nu_2$. -/
theorem ν₁_eq_ν₂_of_dual_eq {π : HeckeWhittakerForm} (h : π.dual = π) : π.ν₁ = π.ν₂ := by
  have h1 := (congr_arg HeckeWhittakerForm.ν₁ h).symm
  simp only [HeckeWhittakerForm.dual_ν₁] at h1
  exact h1

/-- Self-duality $\tilde{\pi} = \pi$ forces symmetric Fourier–Whittaker coefficients
$\lambda(m, n) = \lambda(n, m)$. -/
theorem coeff_comm_of_dual_eq {π : HeckeWhittakerForm} (h : π.dual = π) (m n : ℕ) :
    π.coeff m n = π.coeff n m := by
  have h1 := congr_fun₂ (congr_arg HeckeWhittakerForm.coeff h) n m
  simp only [HeckeWhittakerForm.dual_coeff] at h1
  exact h1

/-- For self-dual $\pi$ ($\tilde{\pi} = \pi$), $\alpha_0(\pi) = 1 - 3\nu_1$. -/
theorem langlandsParam_zero_of_dual_eq {π : HeckeWhittakerForm} (h : π.dual = π) :
    π.langlandsParam 0 = 1 - 3 * π.ν₁ := by
  rw [π.langlandsParam_zero, π.langlandsParam0_apply, ← ν₁_eq_ν₂_of_dual_eq h]; ring

/-- For self-dual $\pi$ ($\tilde{\pi} = \pi$), $\alpha_1(\pi) = 0$. -/
theorem langlandsParam_one_of_dual_eq {π : HeckeWhittakerForm} (h : π.dual = π) :
    π.langlandsParam 1 = 0 := by
  rw [π.langlandsParam_one, π.langlandsParam1_apply, ← ν₁_eq_ν₂_of_dual_eq h]; ring

/-- For self-dual $\pi$ ($\tilde{\pi} = \pi$), $\alpha_2(\pi) = -1 + 3\nu_1$. -/
theorem langlandsParam_two_of_dual_eq {π : HeckeWhittakerForm} (h : π.dual = π) :
    π.langlandsParam 2 = -1 + 3 * π.ν₁ := by
  rw [π.langlandsParam_two, π.langlandsParam2_apply, ← ν₁_eq_ν₂_of_dual_eq h]; ring

end HeckeWhittakerForm

end IsSL3MaassCuspForm

/-! ### 3. Quadratic Twisted $L$-Function Card and $2$-Removed Symmetric-Square $L$-Function -/

section QuadTwistAndSym2

/-- Completed $L$-function card in the analytic normalization attached to the quadratic twist
$\phi \otimes \chi_{8d}$ of an $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Whittaker form $\phi$ by the
primitive even real character $\chi_{8d}$ for odd squarefree $d$. -/
@[expose] noncomputable def sl3QuadTwistCard (ϕ : HeckeWhittakerForm) (d : ℕ)
    (hd : IsOddSquarefree d) :
    TauCeti.LFunctions.AnalyticLFunctionData where
  coeff n := if n = 0 then 0 else ϕ.coeff n 1 * quadraticCharEight ℂ d hd n
  conductor := ⟨(8 * d) ^ 3,
    pow_pos (mul_pos (by norm_num) (pos_of_isOddSquarefree hd)) 3⟩
  gammaR := {-ϕ.langlandsParam 0, -ϕ.langlandsParam 1, -ϕ.langlandsParam 2}
  gammaC := 0
  rootNumber := 1
  completed := TauCeti.meromorphicContinuation 1 (fun s ↦
    (((8 * d) ^ 3 : ℕ) : ℂ) ^ (s / 2) *
      (({-ϕ.langlandsParam 0, -ϕ.langlandsParam 1, -ϕ.langlandsParam 2} : Multiset ℂ).map
        fun μ ↦ Complex.Gammaℝ (s + μ)).prod *
      LSeries (fun n ↦
        if n = 0 then 0 else ϕ.coeff n 1 * quadraticCharEight ℂ d hd n) s)
  polarOrder := 0

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3QuadTwistCard`. -/
lemma sl3QuadTwistCard_def (ϕ : HeckeWhittakerForm) (d : ℕ) (hd : IsOddSquarefree d) :
    sl3QuadTwistCard ϕ d hd =
      { coeff := fun n ↦
          if n = 0 then 0 else ϕ.coeff n 1 * quadraticCharEight ℂ d hd n
        conductor := ⟨(8 * d) ^ 3,
          pow_pos (mul_pos (by norm_num) (pos_of_isOddSquarefree hd)) 3⟩
        gammaR := {-ϕ.langlandsParam 0, -ϕ.langlandsParam 1, -ϕ.langlandsParam 2}
        gammaC := 0
        rootNumber := 1
        completed := TauCeti.meromorphicContinuation 1 (fun s ↦
          (((8 * d) ^ 3 : ℕ) : ℂ) ^ (s / 2) *
            (({-ϕ.langlandsParam 0, -ϕ.langlandsParam 1, -ϕ.langlandsParam 2} : Multiset ℂ).map
              fun μ ↦ Complex.Gammaℝ (s + μ)).prod *
            LSeries (fun n ↦
              if n = 0 then 0
              else ϕ.coeff n 1 * quadraticCharEight ℂ d hd n) s)
        polarOrder := 0 } := rfl

@[simp, grind =] lemma sl3QuadTwistCard_coeff (ϕ : HeckeWhittakerForm) (d : ℕ)
    (hd : IsOddSquarefree d) (n : ℕ) :
    (sl3QuadTwistCard ϕ d hd).coeff n =
      if n = 0 then 0 else ϕ.coeff n 1 * quadraticCharEight ℂ d hd n := rfl

@[simp, grind =] lemma sl3QuadTwistCard_conductor (ϕ : HeckeWhittakerForm) (d : ℕ)
    (hd : IsOddSquarefree d) :
    ((sl3QuadTwistCard ϕ d hd).conductor : ℕ) = (8 * d) ^ 3 := rfl

@[simp, grind =] lemma sl3QuadTwistCard_gammaR (ϕ : HeckeWhittakerForm) (d : ℕ)
    (hd : IsOddSquarefree d) :
    (sl3QuadTwistCard ϕ d hd).gammaR =
      {-ϕ.langlandsParam 0, -ϕ.langlandsParam 1, -ϕ.langlandsParam 2} := rfl

@[simp, grind =] lemma sl3QuadTwistCard_gammaC (ϕ : HeckeWhittakerForm) (d : ℕ)
    (hd : IsOddSquarefree d) :
    (sl3QuadTwistCard ϕ d hd).gammaC = 0 := rfl

@[simp, grind =] lemma sl3QuadTwistCard_rootNumber (ϕ : HeckeWhittakerForm) (d : ℕ)
    (hd : IsOddSquarefree d) :
    (sl3QuadTwistCard ϕ d hd).rootNumber = 1 := rfl

@[simp, grind =] lemma sl3QuadTwistCard_completed (ϕ : HeckeWhittakerForm) (d : ℕ)
    (hd : IsOddSquarefree d) :
    (sl3QuadTwistCard ϕ d hd).completed = TauCeti.meromorphicContinuation 1 (fun s ↦
      (((8 * d) ^ 3 : ℕ) : ℂ) ^ (s / 2) *
        (({-ϕ.langlandsParam 0, -ϕ.langlandsParam 1, -ϕ.langlandsParam 2} : Multiset ℂ).map
          fun μ ↦ Complex.Gammaℝ (s + μ)).prod *
        LSeries (fun n ↦
          if n = 0 then 0 else ϕ.coeff n 1 * quadraticCharEight ℂ d hd n) s) :=
  rfl

@[simp, grind =] lemma sl3QuadTwistCard_polarOrder (ϕ : HeckeWhittakerForm) (d : ℕ)
    (hd : IsOddSquarefree d) :
    (sl3QuadTwistCard ϕ d hd).polarOrder = 0 := rfl

/-- Under `SatisfiesJacquetShalika`, `HasDirichletAgreement`, and `HasMeromorphicContinuation`, the
uncompleted $L$-function of `sl3QuadTwistCard ϕ d hd` equals the whole-plane meromorphic
continuation of its Dirichlet series. -/
theorem sl3QuadTwistCard_lFunction_eq_meromorphicContinuation {ϕ : HeckeWhittakerForm}
    (hjs : SatisfiesJacquetShalika ϕ) {d : ℕ} (hd : IsOddSquarefree d)
    (hD : (sl3QuadTwistCard ϕ d hd).HasDirichletAgreement)
    (hM : (sl3QuadTwistCard ϕ d hd).HasMeromorphicContinuation) (s : ℂ) :
    lFunction (sl3QuadTwistCard ϕ d hd) s =
      TauCeti.meromorphicContinuation 1 (LSeries (sl3QuadTwistCard ϕ d hd).coeff) s := by
  refine congr_fun
    (HasDirichletAgreement.lFunction_eq_meromorphicContinuation hD hM (fun _ _ ↦ by simp) ?_) s
  intro z hz h0
  rw [(sl3QuadTwistCard ϕ d hd).gammaFactor_eq_zero_iff] at h0
  rcases h0 with ⟨μ, hμ, n, hzn⟩ | ⟨ν, hν, -⟩
  · simp only [sl3QuadTwistCard_gammaR, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hμ
    have hre : |(μ.re)| < 1 / 2 := by
      rcases hμ with rfl | rfl | rfl
      · have h0 := (satisfiesJacquetShalika_iff ϕ).mp hjs 0
        rw [ϕ.langlandsParam_zero, ϕ.langlandsParam0_apply] at h0 ⊢
        simpa only [Complex.neg_re, abs_neg] using h0
      · have h1 := (satisfiesJacquetShalika_iff ϕ).mp hjs 1
        rw [ϕ.langlandsParam_one, ϕ.langlandsParam1_apply] at h1 ⊢
        simpa only [Complex.neg_re, abs_neg] using h1
      · have h2 := (satisfiesJacquetShalika_iff ϕ).mp hjs 2
        rw [ϕ.langlandsParam_two, ϕ.langlandsParam2_apply] at h2 ⊢
        simpa only [Complex.neg_re, abs_neg] using h2
    have h1 := congr_arg Complex.re hzn
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at h1
    linarith [(abs_lt.mp hre).1, Nat.cast_nonneg (α := ℝ) n]
  · simp at hν

/-- Under `IsSelfDual`, the central $L$-value `L(1/2, ϕ ⊗ χ_{8d})` is real. -/
theorem sl3QuadTwistCard_lFunction_half_im {ϕ : HeckeWhittakerForm} {d : ℕ}
    (hd : IsOddSquarefree d)
    (hsd : IsSelfDual (sl3QuadTwistCard ϕ d hd)) :
    (lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2)).im = 0 := by
  have h := dual_lFunction (sl3QuadTwistCard ϕ d hd) (1 / 2)
  have hconj : conj ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  have hdual : (sl3QuadTwistCard ϕ d hd).dual = sl3QuadTwistCard ϕ d hd := (isSelfDual_iff _).mp hsd
  rw [hdual, hconj] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- Unramified degree-$6$ symmetric-square inverse Euler polynomial $P_{\mathrm{sym}^2, p}(\phi; X)$
expressed in terms of $\lambda(p, 1)$ and $\lambda(1, p)$. -/
@[expose] noncomputable def sl3Sym2InvEulerPoly (ϕ : HeckeWhittakerForm) (p : ℕ) (X : ℂ) : ℂ :=
  let a₁ := ϕ.coeff p 1
  let a₂ := ϕ.coeff 1 p
  (1 - (a₁ ^ 2 - 2 * a₂) * X + (a₂ ^ 2 - 2 * a₁) * X ^ 2 - X ^ 3) *
    (1 - a₂ * X + a₁ * X ^ 2 - X ^ 3)

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3Sym2InvEulerPoly`. -/
lemma sl3Sym2InvEulerPoly_def (ϕ : HeckeWhittakerForm) (p : ℕ) (X : ℂ) :
    sl3Sym2InvEulerPoly ϕ p X =
      (1 - (ϕ.coeff p 1 ^ 2 - 2 * ϕ.coeff 1 p) * X +
        (ϕ.coeff 1 p ^ 2 - 2 * ϕ.coeff p 1) * X ^ 2 - X ^ 3) *
        (1 - ϕ.coeff 1 p * X + ϕ.coeff p 1 * X ^ 2 - X ^ 3) := rfl

/-- Satake factorization of `PaperLib.AutomorphicForm.sl3Sym2InvEulerPoly` over the six pairwise
products $\alpha_i \alpha_j$ ($1 \le i \le j \le 3$) when $\alpha_1 \alpha_2 \alpha_3 = 1$. -/
theorem sl3Sym2InvEulerPoly_eq_prod_of_satake (ϕ : HeckeWhittakerForm) (p : ℕ) (X : ℂ)
    {α₁ α₂ α₃ : ℂ} (hprod : α₁ * α₂ * α₃ = 1) (hc1 : ϕ.coeff p 1 = α₁ + α₂ + α₃)
    (hc2 : ϕ.coeff 1 p = α₁ * α₂ + α₁ * α₃ + α₂ * α₃) :
    sl3Sym2InvEulerPoly ϕ p X =
      (1 - α₁ ^ 2 * X) * (1 - α₂ ^ 2 * X) * (1 - α₃ ^ 2 * X) *
        (1 - α₁ * α₂ * X) * (1 - α₁ * α₃ * X) * (1 - α₂ * α₃ * X) := by
  rw [sl3Sym2InvEulerPoly_def, hc1, hc2]
  have hf₁ : 1 - ((α₁ + α₂ + α₃) ^ 2 - 2 * (α₁ * α₂ + α₁ * α₃ + α₂ * α₃)) * X +
      ((α₁ * α₂ + α₁ * α₃ + α₂ * α₃) ^ 2 - 2 * (α₁ + α₂ + α₃)) * X ^ 2 - X ^ 3 =
      (1 - α₁ ^ 2 * X) * (1 - α₂ ^ 2 * X) * (1 - α₃ ^ 2 * X) := by
    have hprod2 : α₁ ^ 2 * α₂ ^ 2 * α₃ ^ 2 = 1 := by
      calc α₁ ^ 2 * α₂ ^ 2 * α₃ ^ 2 = (α₁ * α₂ * α₃) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hprod]
        _ = 1 := one_pow 2
    linear_combination (2 * (α₁ + α₂ + α₃) * X ^ 2) * hprod + (X ^ 3) * hprod2
  have hf₂ : 1 - (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) * X + (α₁ + α₂ + α₃) * X ^ 2 - X ^ 3 =
      (1 - α₁ * α₂ * X) * (1 - α₁ * α₃ * X) * (1 - α₂ * α₃ * X) := by
    have hprod2 : α₁ ^ 2 * α₂ ^ 2 * α₃ ^ 2 = 1 := by
      calc α₁ ^ 2 * α₂ ^ 2 * α₃ ^ 2 = (α₁ * α₂ * α₃) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hprod]
        _ = 1 := one_pow 2
    linear_combination (-(α₁ + α₂ + α₃) * X ^ 2) * hprod + (X ^ 3) * hprod2
  rw [hf₁, hf₂]; ring

/-- Degree-$j$ coefficient of `PaperLib.AutomorphicForm.sl3Sym2InvEulerPoly` ($0 \le j \le 6$, and
$0$ for $j \ge 7$). -/
@[expose] noncomputable def sl3Sym2PolyCoeff (ϕ : HeckeWhittakerForm) (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => -(ϕ.coeff p 1 ^ 2 - ϕ.coeff 1 p)
  | 2 => (ϕ.coeff 1 p ^ 2 - 2 * ϕ.coeff p 1) + (ϕ.coeff p 1 ^ 2 - 2 * ϕ.coeff 1 p) * ϕ.coeff 1 p +
      ϕ.coeff p 1
  | 3 => -2 - (ϕ.coeff p 1 ^ 2 - 2 * ϕ.coeff 1 p) * ϕ.coeff p 1 -
      (ϕ.coeff 1 p ^ 2 - 2 * ϕ.coeff p 1) * ϕ.coeff 1 p
  | 4 => (ϕ.coeff 1 p ^ 2 - 2 * ϕ.coeff p 1) * ϕ.coeff p 1 +
      (ϕ.coeff p 1 ^ 2 - 2 * ϕ.coeff 1 p) + ϕ.coeff 1 p
  | 5 => -(ϕ.coeff 1 p ^ 2 - ϕ.coeff p 1)
  | 6 => 1
  | _ + 7 => 0

/-- Expansion of `PaperLib.AutomorphicForm.sl3Sym2InvEulerPoly` in
`PaperLib.AutomorphicForm.sl3Sym2PolyCoeff`. -/
theorem sl3Sym2InvEulerPoly_eq_sum (ϕ : HeckeWhittakerForm) (p : ℕ) (X : ℂ) :
    sl3Sym2InvEulerPoly ϕ p X = ∑ j ∈ Finset.range 7, sl3Sym2PolyCoeff ϕ p j * X ^ j := by
  rw [sl3Sym2InvEulerPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sl3Sym2PolyCoeff]
  ring

/-- Recursive prime-power Dirichlet coefficients of $L_p(s, \mathrm{sym}^2 \phi)$ defined as the
formal power-series inverse of `PaperLib.AutomorphicForm.sl3Sym2InvEulerPoly`. -/
@[expose] noncomputable def sl3Sym2PrimePowCoeff (ϕ : HeckeWhittakerForm) (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | k + 1 =>
    -∑ j ∈ (Finset.Icc 1 (min 6 (k + 1))).attach,
      sl3Sym2PolyCoeff ϕ p j.1 *
        have : k + 1 - j.1 < k + 1 := by have := Finset.mem_Icc.mp j.2; omega
        sl3Sym2PrimePowCoeff ϕ p (k + 1 - j.1)

@[simp, grind =] lemma sl3Sym2PrimePowCoeff_zero (ϕ : HeckeWhittakerForm) (p : ℕ) :
    sl3Sym2PrimePowCoeff ϕ p 0 = 1 := by simp [sl3Sym2PrimePowCoeff]

/-- Six-step linear recurrence for `PaperLib.AutomorphicForm.sl3Sym2PrimePowCoeff`. -/
theorem sl3Sym2PrimePowCoeff_succ (ϕ : HeckeWhittakerForm) (p k : ℕ) :
    sl3Sym2PrimePowCoeff ϕ p (k + 1) =
      -∑ j ∈ Finset.Icc 1 (min 6 (k + 1)),
        sl3Sym2PolyCoeff ϕ p j * sl3Sym2PrimePowCoeff ϕ p (k + 1 - j) := by
  conv_lhs => rw [sl3Sym2PrimePowCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (min 6 (k + 1)))
    (fun j ↦ sl3Sym2PolyCoeff ϕ p j * sl3Sym2PrimePowCoeff ϕ p (k + 1 - j))

/-- Formal inverse power-series Cauchy-product relation between `sl3Sym2PolyCoeff` and
`sl3Sym2PrimePowCoeff`. -/
theorem sum_sl3Sym2PolyCoeff_mul_sl3Sym2PrimePowCoeff (ϕ : HeckeWhittakerForm) (p m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), sl3Sym2PolyCoeff ϕ p j * sl3Sym2PrimePowCoeff ϕ p (m - j)) =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [sl3Sym2PolyCoeff]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Finset.sum_range_succ']
    have h0 : sl3Sym2PolyCoeff ϕ p 0 * sl3Sym2PrimePowCoeff ϕ p (k + 1 - 0) =
        sl3Sym2PrimePowCoeff ϕ p (k + 1) := by
      simp [sl3Sym2PolyCoeff]
    rw [h0, sl3Sym2PrimePowCoeff_succ]
    have hsub : (∑ j ∈ Finset.range (k + 1),
        sl3Sym2PolyCoeff ϕ p (j + 1) * sl3Sym2PrimePowCoeff ϕ p (k + 1 - (j + 1))) =
        ∑ j ∈ Finset.Icc 1 (min 6 (k + 1)),
          sl3Sym2PolyCoeff ϕ p j * sl3Sym2PrimePowCoeff ϕ p (k + 1 - j) := by
      have h1 : (∑ j ∈ Finset.range (k + 1),
          sl3Sym2PolyCoeff ϕ p (j + 1) * sl3Sym2PrimePowCoeff ϕ p (k + 1 - (j + 1))) =
          ∑ j ∈ Finset.Icc 1 (k + 1),
            sl3Sym2PolyCoeff ϕ p j * sl3Sym2PrimePowCoeff ϕ p (k + 1 - j) := by
        refine Finset.sum_nbij' (fun j ↦ j + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_Icc]
          omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          simp only [Finset.mem_range]
          omega
        · intro j _
          omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          omega
        · intro j _
          rfl
      rw [h1]
      symm
      refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
      · simp only [Finset.mem_Icc] at hx ⊢; omega
      · simp only [Finset.mem_Icc] at hx hnot
        have hx7 : 7 ≤ x := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx7
        simp [sl3Sym2PolyCoeff]
    rw [hsub]; ring

/-- Odd-supported multiplicative Dirichlet sequence of $L^{\{2\}}(s, \mathrm{sym}^2 \phi)$. -/
@[expose] noncomputable def sl3Sym2OddCoeff (ϕ : HeckeWhittakerForm) (n : ℕ) : ℂ :=
  if _root_.Odd n then ∏ p ∈ n.primeFactors, sl3Sym2PrimePowCoeff ϕ p (padicValNat p n) else 0

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3Sym2OddCoeff`. -/
lemma sl3Sym2OddCoeff_def (ϕ : HeckeWhittakerForm) (n : ℕ) :
    sl3Sym2OddCoeff ϕ n =
      if _root_.Odd n then ∏ p ∈ n.primeFactors, sl3Sym2PrimePowCoeff ϕ p (padicValNat p n)
      else 0 := rfl

@[simp, grind =] lemma sl3Sym2OddCoeff_zero (ϕ : HeckeWhittakerForm) :
    sl3Sym2OddCoeff ϕ 0 = 0 := by simp [sl3Sym2OddCoeff_def]

@[simp, grind =] lemma sl3Sym2OddCoeff_one (ϕ : HeckeWhittakerForm) :
    sl3Sym2OddCoeff ϕ 1 = 1 := by simp [sl3Sym2OddCoeff_def]

/-- Even arguments have vanishing `PaperLib.AutomorphicForm.sl3Sym2OddCoeff`. -/
theorem sl3Sym2OddCoeff_of_even (ϕ : HeckeWhittakerForm) {n : ℕ} (he : _root_.Even n) :
    sl3Sym2OddCoeff ϕ n = 0 := by
  rw [sl3Sym2OddCoeff_def, ite_eq_right (Nat.not_odd_iff_even.mpr he)]

/-- Coprime multiplicativity of `PaperLib.AutomorphicForm.sl3Sym2OddCoeff`. -/
theorem sl3Sym2OddCoeff_mul_of_coprime (ϕ : HeckeWhittakerForm) {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    sl3Sym2OddCoeff ϕ (m * n) = sl3Sym2OddCoeff ϕ m * sl3Sym2OddCoeff ϕ n := by
  rw [sl3Sym2OddCoeff_def, sl3Sym2OddCoeff_def, sl3Sym2OddCoeff_def]
  by_cases hm : _root_.Odd m <;> by_cases hn : _root_.Odd n
  · have hmn : _root_.Odd (m * n) := hm.mul hn
    simp only [hm, hn, hmn, ↓reduceIte]
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      let _ : Fact p.Prime := ⟨hp_pr⟩
      have hnp : ¬ p ∣ n :=
        hp_pr.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
      exact congr_arg (sl3Sym2PrimePowCoeff ϕ p) (by
        have h1 : padicValNat p (m * n) = (m * n).factorization p := by
          rw [Nat.padicValNat_def, Nat.factorization_def (m * n) hp_pr]
        have h2 : padicValNat p m = m.factorization p := by
          rw [Nat.padicValNat_def, Nat.factorization_def m hp_pr]
        rw [h1, h2, Nat.factorization_mul hm.pos.ne' hn.pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnp, add_zero])
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hmp : ¬ p ∣ m :=
        hp_pr.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
      exact congr_arg (sl3Sym2PrimePowCoeff ϕ p) (by
        have h1 : padicValNat p (m * n) = (m * n).factorization p := by
          rw [Nat.padicValNat_def, Nat.factorization_def (m * n) hp_pr]
        have h2 : padicValNat p n = n.factorization p := by
          rw [Nat.padicValNat_def, Nat.factorization_def n hp_pr]
        rw [h1, h2, Nat.factorization_mul hm.pos.ne' hn.pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hmp, zero_add])
  · simp [hm, hn, Nat.odd_mul]
  · simp [hm, hn, Nat.odd_mul]
  · simp [hm, hn, Nat.odd_mul]

/-- At an odd prime power $p^k$, `sl3Sym2OddCoeff` equals `sl3Sym2PrimePowCoeff`. -/
theorem sl3Sym2OddCoeff_prime_pow (ϕ : HeckeWhittakerForm) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) : sl3Sym2OddCoeff ϕ (p ^ k) = sl3Sym2PrimePowCoeff ϕ p k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hodd : _root_.Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
    have hval : padicValNat p (p ^ k) = k := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def (p ^ k) hp, hp.factorization_pow,
        Finsupp.single_eq_same]
    rw [sl3Sym2OddCoeff_def, ite_eq_left hodd, Nat.primeFactors_pow p hk, hp.primeFactors,
      Finset.prod_singleton, hval]

/-- Canonical $2$-removed meromorphically continued symmetric-square $L$-function
$L^{\{2\}}(s, \mathrm{sym}^2 \phi)$. -/
@[expose] noncomputable def sl3Sym2OddLFunction (ϕ : HeckeWhittakerForm) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation 1 (LSeries (sl3Sym2OddCoeff ϕ))

/-- Definitional equation for `PaperLib.AutomorphicForm.sl3Sym2OddLFunction`. -/
lemma sl3Sym2OddLFunction_def (ϕ : HeckeWhittakerForm) :
    sl3Sym2OddLFunction ϕ = TauCeti.meromorphicContinuation 1 (LSeries (sl3Sym2OddCoeff ϕ)) := rfl

end QuadTwistAndSym2

end PaperLib.AutomorphicForm
