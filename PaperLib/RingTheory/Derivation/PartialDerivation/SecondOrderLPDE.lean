module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Basic

/-!
# Second-Order Linear Partial Differential Equations in Two Variables

This module formalizes the differential-algebraic theory of second-order linear partial
differential equations (LPDEs) in two commuting derivations over a commutative ring or field,
following U. Bekbaev's framework for change-of-variable equivalence, auxiliary differential
rational functions, and the reduction theorem for non-parabolic equations.

## Main definitions

- `PaperLib.Derivation.SecondOrderLPDE`, `equivFin6`, `principalMatrix`, `discriminant`,
  `evalOp`: canonical carrier, symmetric principal symbol matrix, discriminant
  $D\langle V\rangle = B^2 - 4 A C$, and operator evaluation.
- `PaperLib.Derivation.transformDerivPair`, `transformLPDE`: transformed derivation pair
  $\delta = g^{-1}\partial$ and coefficient transformation $\tau^\partial\langle h, g; V\rangle$.
- `PaperLib.Derivation.auxA`, `auxB`, `auxAOverD`, `auxBOverD`, `auxD0`, `auxC`, `auxC1`,
  `auxC2`, `auxGamma`, `auxGamma0`: Bekbaev's auxiliary differential rational functions.

## Main results

- `PaperLib.Derivation.SecondOrderLPDE.principalMatrix_transpose`,
  `PaperLib.Derivation.SecondOrderLPDE.det_principalMatrix`, `principalMatrix_transformLPDE`,
  `discriminant_transformLPDE`, `evalOp_transformLPDE`, `transformLPDE_one`, `transformLPDE_comp`:
  principal determinant identity, operator covariance, and cocycle laws.
- `PaperLib.Derivation.recover_a_of_aux`, `recover_b_of_aux`, `recover_c_of_auxGamma0`,
  `recover_c_of_auxGamma`, `isConst_iff_aux_isConst`: Cramer recovery and constant-coefficient
  equivalence.
- `PaperLib.Derivation.auxABOverD_transformLPDE`, `auxD0_transformLPDE`, `auxC_transformLPDE`,
  `auxC12_transformLPDE`, `auxGamma_transformLPDE`, `auxGamma0_transformLPDE`,
  `transformLPDE_iff_reduced_of_auxC_ne_zero`, `transformLPDE_iff_reduced_of_auxC_eq_zero`:
  transformation laws and Reduction Theorem for non-parabolic LPDEs.

## References

- M. van der Put and M. F. Singer, *Galois Theory of Linear Differential Equations*,
  Grundlehren der mathematischen Wissenschaften, Springer, 2003,
  DOI: 10.1007/978-3-642-55750-7.
- I. Kaplansky, *An Introduction to Differential Algebra*, Hermann, 1957.
- M. Fels and P. J. Olver, *Moving Coframes: II. Regularization and Theoretical Foundations*,
  Acta Applicandae Mathematica (1999), DOI: 10.1023/a:1006195823000.
-/

public section

open scoped Matrix

namespace PaperLib.Derivation

/-! ### Private derivation calculus helpers -/

section PrivateHelpers

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

private lemma map_inv_of_ne_zero (D : Derivation R F F) {x : F} (hx : x ≠ 0) :
    D x⁻¹ = -D x / x ^ 2 := by
  have h1 : D (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, _root_.Derivation.map_one_eq_zero]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h1
  calc D x⁻¹ = x⁻¹ * (x * D x⁻¹) := by field_simp [hx]
    _ = x⁻¹ * -(x⁻¹ * D x) := by rw [eq_neg_of_add_eq_zero_left h1]
    _ = -D x / x ^ 2 := by field_simp [hx]

private lemma map_div_of_ne_zero (D : Derivation R F F) (x : F) {y : F} (hy : y ≠ 0) :
    D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [div_eq_mul_inv, D.leibniz, map_inv_of_ne_zero D hy, smul_eq_mul, smul_eq_mul]
  field_simp [hy]; ring

private lemma map_logDeriv_mul (D : Derivation R F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]; field_simp [hx, hy]; ring

private lemma map_logDeriv_sq (D : Derivation R F F) {x : F} (hx : x ≠ 0) :
    D (x ^ 2) / x ^ 2 = 2 * (D x / x) := by rw [sq, map_logDeriv_mul D hx hx]; ring

private lemma gl2_inv_entries (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 = g.1 1 1 / g.1.det ∧
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 = -g.1 0 1 / g.1.det ∧
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 = -g.1 1 0 / g.1.det ∧
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 = g.1 0 0 / g.1.det := by
  rw [Matrix.coe_units_inv g, Matrix.inv_def, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.smul_apply, Ring.inverse_eq_inv', div_eq_inv_mul]

private lemma gl2_mul_inv_entries (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    g.1 0 0 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 +
        g.1 0 1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 ∧
      g.1 0 0 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 +
        g.1 0 1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 ∧
      g.1 1 0 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 +
        g.1 1 1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      g.1 1 0 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 +
        g.1 1 1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
  have h : (g.1 : Matrix (Fin 2) (Fin 2) F) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 := by simp
  have hE (i j : Fin 2) := congrFun (congrFun h i) j
  exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hE 0 0,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hE 0 1,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hE 1 0,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hE 1 1⟩

private lemma logDeriv_curl_eq {d₁ d₂ : Derivation R F F} (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u))
    {h : F} (hh : h ≠ 0) : d₂ (h⁻¹ * d₁ h) = d₁ (h⁻¹ * d₂ h) := by
  rw [d₂.leibniz, d₁.leibniz, map_inv_of_ne_zero d₂ hh, map_inv_of_ne_zero d₁ hh,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomm h]; field_simp [hh]

end PrivateHelpers

/-! ### Second-order LPDE coefficient carrier -/

/-- Coefficients $(A, B, C, a, b, c) \in F^6$ of $A (\partial^1)^2 u + B \partial^1 \partial^2 u +
C (\partial^2)^2 u + a \partial^1 u + b \partial^2 u + c u = 0$. -/
@[ext]
structure SecondOrderLPDE (F : Type*) where
  /-- Coefficient $A$ of $(\partial^1)^2 u$. -/
  A : F
  /-- Coefficient $B$ of $\partial^1 \partial^2 u$. -/
  B : F
  /-- Coefficient $C$ of $(\partial^2)^2 u$. -/
  C : F
  /-- Coefficient $a$ of $\partial^1 u$. -/
  a : F
  /-- Coefficient $b$ of $\partial^2 u$. -/
  b : F
  /-- Zeroth-order coefficient $c$ of $u$. -/
  c : F

namespace SecondOrderLPDE

/-- Explicit equivalence between `SecondOrderLPDE F` and `Fin 6 → F`. -/
def equivFin6 {F : Type*} : SecondOrderLPDE F ≃ (Fin 6 → F) where
  toFun V := ![V.A, V.B, V.C, V.a, V.b, V.c]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv V := by cases V; rfl
  right_inv v := by funext i; fin_cases i <;> rfl

@[simp, grind =] theorem equivFin6_apply_zero {F : Type*} (V : SecondOrderLPDE F) :
    equivFin6 V 0 = V.A := by rfl

@[simp, grind =] theorem equivFin6_apply_one {F : Type*} (V : SecondOrderLPDE F) :
    equivFin6 V 1 = V.B := by rfl

@[simp, grind =] theorem equivFin6_apply_two {F : Type*} (V : SecondOrderLPDE F) :
    equivFin6 V 2 = V.C := by rfl

@[simp, grind =] theorem equivFin6_apply_three {F : Type*} (V : SecondOrderLPDE F) :
    equivFin6 V 3 = V.a := by rfl

@[simp, grind =] theorem equivFin6_apply_four {F : Type*} (V : SecondOrderLPDE F) :
    equivFin6 V 4 = V.b := by rfl

@[simp, grind =] theorem equivFin6_apply_five {F : Type*} (V : SecondOrderLPDE F) :
    equivFin6 V 5 = V.c := by rfl

@[simp, grind =] theorem equivFin6_symm_apply {F : Type*} (v : Fin 6 → F) :
    equivFin6.symm v = ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩ := by rfl

/-- Symmetric $2 \times 2$ principal symbol matrix
$\begin{pmatrix} A & B/2 \\ B/2 & C \end{pmatrix}$ of a second-order LPDE. -/
def principalMatrix {F : Type*} [Field F] (V : SecondOrderLPDE F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => V.A | 0, 1 => V.B / 2 | 1, 0 => V.B / 2 | 1, 1 => V.C

/-- Definitional unfolding of `SecondOrderLPDE.principalMatrix`. -/
theorem principalMatrix_def {F : Type*} [Field F] (V : SecondOrderLPDE F) :
    V.principalMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => V.A | 0, 1 => V.B / 2 | 1, 0 => V.B / 2 | 1, 1 => V.C := by rfl

@[simp, grind =] theorem principalMatrix_apply_zero_zero {F : Type*} [Field F]
    (V : SecondOrderLPDE F) : V.principalMatrix 0 0 = V.A := by rfl

@[simp, grind =] theorem principalMatrix_apply_zero_one {F : Type*} [Field F]
    (V : SecondOrderLPDE F) : V.principalMatrix 0 1 = V.B / 2 := by rfl

@[simp, grind =] theorem principalMatrix_apply_one_zero {F : Type*} [Field F]
    (V : SecondOrderLPDE F) : V.principalMatrix 1 0 = V.B / 2 := by rfl

@[simp, grind =] theorem principalMatrix_apply_one_one {F : Type*} [Field F]
    (V : SecondOrderLPDE F) : V.principalMatrix 1 1 = V.C := by rfl

/-- The principal symbol matrix of a second-order LPDE is symmetric. -/
@[simp, grind =] theorem principalMatrix_transpose {F : Type*} [Field F] (V : SecondOrderLPDE F) :
    V.principalMatrixᵀ = V.principalMatrix := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The principal discriminant $D\langle V\rangle = B^2 - 4 A C$ of a second-order LPDE. -/
def discriminant {F : Type*} [CommRing F] (V : SecondOrderLPDE F) : F := V.B ^ 2 - 4 * V.A * V.C

/-- Definitional unfolding of `SecondOrderLPDE.discriminant`. -/
theorem discriminant_def {F : Type*} [CommRing F] (V : SecondOrderLPDE F) :
    V.discriminant = V.B ^ 2 - 4 * V.A * V.C := by rfl

/-- Determinant of the principal symbol matrix: $\det = -D\langle V\rangle / 4$ when `2 ≠ 0`. -/
theorem det_principalMatrix {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (V : SecondOrderLPDE F) :
    V.principalMatrix.det = -V.discriminant / 4 := by
  rw [Matrix.det_fin_two, principalMatrix_apply_zero_zero, principalMatrix_apply_zero_one,
    principalMatrix_apply_one_zero, principalMatrix_apply_one_one, discriminant_def]
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  field_simp [h2, h4]; ring

/-- Evaluation of the second-order LPDE operator associated to `V` and `(d₁, d₂)` on `u : F`. -/
def evalOp {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) (u : F) : F :=
  V.A * d₁ (d₁ u) + V.B * d₁ (d₂ u) + V.C * d₂ (d₂ u) + V.a * d₁ u + V.b * d₂ u + V.c * u

/-- Definitional unfolding of `SecondOrderLPDE.evalOp`. -/
theorem evalOp_def {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) (u : F) :
    V.evalOp d₁ d₂ u = V.A * d₁ (d₁ u) + V.B * d₁ (d₂ u) + V.C * d₂ (d₂ u) +
      V.a * d₁ u + V.b * d₂ u + V.c * u := by rfl

@[simp] theorem evalOp_zero {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : V.evalOp d₁ d₂ 0 = 0 := by
  simp [evalOp_def]

theorem evalOp_add {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) (u v : F) :
    V.evalOp d₁ d₂ (u + v) = V.evalOp d₁ d₂ u + V.evalOp d₁ d₂ v := by
  simp only [evalOp_def, map_add]; ring

end SecondOrderLPDE

/-! ### Coefficient transformation over commutative rings -/

section TransformCommRing

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]

/-- Transformed second-order LPDE coefficients $\tau^\partial\langle h, g; V\rangle$ induced
by $u = h v$ and $\delta = g^{-1}\partial$. -/
def transformLPDE (d₁ d₂ : Derivation R F F) (h : F) (g : Matrix (Fin 2) (Fin 2) F)
    (V : SecondOrderLPDE F) : SecondOrderLPDE F where
  A := h * (V.A * g 0 0 ^ 2 + V.B * g 0 0 * g 1 0 + V.C * g 1 0 ^ 2)
  B := h * (2 * V.A * g 0 0 * g 0 1 + V.B * (g 0 0 * g 1 1 + g 0 1 * g 1 0) +
    2 * V.C * g 1 0 * g 1 1)
  C := h * (V.A * g 0 1 ^ 2 + V.B * g 0 1 * g 1 1 + V.C * g 1 1 ^ 2)
  a := h * (V.A * d₁ (g 0 0) + V.B * d₁ (g 1 0) + V.C * d₂ (g 1 0) + V.a * g 0 0 + V.b * g 1 0) +
    2 * V.A * d₁ h * g 0 0 + V.B * (d₁ h * g 1 0 + d₂ h * g 0 0) + 2 * V.C * d₂ h * g 1 0
  b := h * (V.A * d₁ (g 0 1) + V.B * d₁ (g 1 1) + V.C * d₂ (g 1 1) + V.a * g 0 1 + V.b * g 1 1) +
    2 * V.A * d₁ h * g 0 1 + V.B * (d₁ h * g 1 1 + d₂ h * g 0 1) + 2 * V.C * d₂ h * g 1 1
  c := V.A * d₁ (d₁ h) + V.B * d₁ (d₂ h) + V.C * d₂ (d₂ h) + V.a * d₁ h + V.b * d₂ h + V.c * h

/-- Definitional unfolding of `PaperLib.Derivation.transformLPDE`. -/
theorem transformLPDE_def (d₁ d₂ : Derivation R F F) (h : F) (g : Matrix (Fin 2) (Fin 2) F)
    (V : SecondOrderLPDE F) :
    transformLPDE d₁ d₂ h g V =
      ⟨h * (V.A * g 0 0 ^ 2 + V.B * g 0 0 * g 1 0 + V.C * g 1 0 ^ 2),
       h * (2 * V.A * g 0 0 * g 0 1 + V.B * (g 0 0 * g 1 1 + g 0 1 * g 1 0) +
         2 * V.C * g 1 0 * g 1 1),
       h * (V.A * g 0 1 ^ 2 + V.B * g 0 1 * g 1 1 + V.C * g 1 1 ^ 2),
       h * (V.A * d₁ (g 0 0) + V.B * d₁ (g 1 0) + V.C * d₂ (g 1 0) + V.a * g 0 0 + V.b * g 1 0) +
         2 * V.A * d₁ h * g 0 0 + V.B * (d₁ h * g 1 0 + d₂ h * g 0 0) + 2 * V.C * d₂ h * g 1 0,
       h * (V.A * d₁ (g 0 1) + V.B * d₁ (g 1 1) + V.C * d₂ (g 1 1) + V.a * g 0 1 + V.b * g 1 1) +
         2 * V.A * d₁ h * g 0 1 + V.B * (d₁ h * g 1 1 + d₂ h * g 0 1) + 2 * V.C * d₂ h * g 1 1,
       V.A * d₁ (d₁ h) + V.B * d₁ (d₂ h) + V.C * d₂ (d₂ h) + V.a * d₁ h + V.b * d₂ h + V.c * h⟩ :=
  by rfl

@[simp, grind =] theorem transformLPDE_A (d₁ d₂ : Derivation R F F) (h : F)
    (g : Matrix (Fin 2) (Fin 2) F) (V : SecondOrderLPDE F) :
    (transformLPDE d₁ d₂ h g V).A =
      h * (V.A * g 0 0 ^ 2 + V.B * g 0 0 * g 1 0 + V.C * g 1 0 ^ 2) := by rfl

@[simp, grind =] theorem transformLPDE_B (d₁ d₂ : Derivation R F F) (h : F)
    (g : Matrix (Fin 2) (Fin 2) F) (V : SecondOrderLPDE F) :
    (transformLPDE d₁ d₂ h g V).B =
      h * (2 * V.A * g 0 0 * g 0 1 + V.B * (g 0 0 * g 1 1 + g 0 1 * g 1 0) +
        2 * V.C * g 1 0 * g 1 1) := by rfl

@[simp, grind =] theorem transformLPDE_C (d₁ d₂ : Derivation R F F) (h : F)
    (g : Matrix (Fin 2) (Fin 2) F) (V : SecondOrderLPDE F) :
    (transformLPDE d₁ d₂ h g V).C =
      h * (V.A * g 0 1 ^ 2 + V.B * g 0 1 * g 1 1 + V.C * g 1 1 ^ 2) := by rfl

@[simp, grind =] theorem transformLPDE_a (d₁ d₂ : Derivation R F F) (h : F)
    (g : Matrix (Fin 2) (Fin 2) F) (V : SecondOrderLPDE F) :
    (transformLPDE d₁ d₂ h g V).a =
      h * (V.A * d₁ (g 0 0) + V.B * d₁ (g 1 0) + V.C * d₂ (g 1 0) + V.a * g 0 0 + V.b * g 1 0) +
        2 * V.A * d₁ h * g 0 0 + V.B * (d₁ h * g 1 0 + d₂ h * g 0 0) + 2 * V.C * d₂ h * g 1 0 := by
          rfl

@[simp, grind =] theorem transformLPDE_b (d₁ d₂ : Derivation R F F) (h : F)
    (g : Matrix (Fin 2) (Fin 2) F) (V : SecondOrderLPDE F) :
    (transformLPDE d₁ d₂ h g V).b =
      h * (V.A * d₁ (g 0 1) + V.B * d₁ (g 1 1) + V.C * d₂ (g 1 1) + V.a * g 0 1 + V.b * g 1 1) +
        2 * V.A * d₁ h * g 0 1 + V.B * (d₁ h * g 1 1 + d₂ h * g 0 1) + 2 * V.C * d₂ h * g 1 1 := by
          rfl

@[simp, grind =] theorem transformLPDE_c (d₁ d₂ : Derivation R F F) (h : F)
    (g : Matrix (Fin 2) (Fin 2) F) (V : SecondOrderLPDE F) :
    (transformLPDE d₁ d₂ h g V).c = V.evalOp d₁ d₂ h := by rfl

/-- Relative invariance of the discriminant:
$D\langle \tau^\partial\langle h, g; V\rangle\rangle = h^2 (\det g)^2 D\langle V\rangle$. -/
theorem discriminant_transformLPDE (d₁ d₂ : Derivation R F F) (h : F)
    (g : Matrix (Fin 2) (Fin 2) F) (V : SecondOrderLPDE F) :
    (transformLPDE d₁ d₂ h g V).discriminant = h ^ 2 * g.det ^ 2 * V.discriminant := by
  simp only [SecondOrderLPDE.discriminant_def, transformLPDE_A, transformLPDE_B, transformLPDE_C,
    Matrix.det_fin_two]; ring

/-- Identity law for `transformLPDE`: transforming by `h = 1` and `g = 1` fixes `V`. -/
@[simp] theorem transformLPDE_one (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    transformLPDE d₁ d₂ 1 1 V = V := by ext <;> simp [transformLPDE_def]

/-- Bekbaev's first auxiliary polynomial
$a^\partial\langle V\rangle = A C_x - A_x C + B C_y - B_y C - b B + 2 a C$. -/
def auxA (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  V.A * d₁ V.C - d₁ V.A * V.C + V.B * d₂ V.C - d₂ V.B * V.C - V.b * V.B + 2 * V.a * V.C

/-- Definitional unfolding of `PaperLib.Derivation.auxA`. -/
theorem auxA_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxA d₁ d₂ V =
      V.A * d₁ V.C - d₁ V.A * V.C + V.B * d₂ V.C - d₂ V.B * V.C - V.b * V.B + 2 * V.a * V.C := by
        rfl

/-- Bekbaev's second auxiliary polynomial
$b^\partial\langle V\rangle = A_x B - A B_x + A_y C - A C_y - a B + 2 b A$. -/
def auxB (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  d₁ V.A * V.B - V.A * d₁ V.B + d₂ V.A * V.C - V.A * d₂ V.C - V.a * V.B + 2 * V.b * V.A

/-- Definitional unfolding of `PaperLib.Derivation.auxB`. -/
theorem auxB_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxB d₁ d₂ V =
      d₁ V.A * V.B - V.A * d₁ V.B + d₂ V.A * V.C - V.A * d₂ V.C - V.a * V.B + 2 * V.b * V.A := by
        rfl

end TransformCommRing

/-! ### Transformed derivations, covariance, and auxiliary functions over fields -/

section FieldTheory

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

/-- Transformed pair of derivations $\delta = g^{-1}\partial$ for $g \in \mathrm{GL}_2(F)$. -/
def transformDerivPair (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (d₁ d₂ : Derivation R F F) : Derivation R F F × Derivation R F F :=
  ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 • d₁ + (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 • d₂,
   (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 • d₁ + (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 • d₂)

/-- Definitional unfolding of `PaperLib.Derivation.transformDerivPair`. -/
theorem transformDerivPair_def (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (d₁ d₂ : Derivation R F F) :
    transformDerivPair g d₁ d₂ =
      ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 • d₁ + (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 • d₂,
       (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 • d₁ + (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 • d₂) :=
  by rfl

@[simp, grind =] theorem transformDerivPair_fst_apply (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (d₁ d₂ : Derivation R F F) (u : F) :
    (transformDerivPair g d₁ d₂).1 u =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 * d₁ u +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 * d₂ u := by
  simp [transformDerivPair_def, smul_eq_mul]

@[simp, grind =] theorem transformDerivPair_snd_apply (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (d₁ d₂ : Derivation R F F) (u : F) :
    (transformDerivPair g d₁ d₂).2 u =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 * d₁ u +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 * d₂ u := by
  simp [transformDerivPair_def, smul_eq_mul]

@[simp] theorem transformDerivPair_one (d₁ d₂ : Derivation R F F) :
    transformDerivPair (1 : Matrix.GeneralLinearGroup (Fin 2) F) d₁ d₂ = (d₁, d₂) := by
  ext u <;> simp

/-- Recovering `d₁` as the first row of `g` applied to `transformDerivPair g d₁ d₂`. -/
theorem fst_eq_linear_comb_transformDerivPair (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (d₁ d₂ : Derivation R F F) (u : F) :
    d₁ u = g.1 0 0 * (transformDerivPair g d₁ d₂).1 u +
      g.1 0 1 * (transformDerivPair g d₁ d₂).2 u := by
  obtain ⟨h00, h01, _, _⟩ := gl2_mul_inv_entries g
  simp only [transformDerivPair_fst_apply, transformDerivPair_snd_apply]
  linear_combination -(d₁ u) * h00 - (d₂ u) * h01

/-- Recovering `d₂` as the second row of `g` applied to `transformDerivPair g d₁ d₂`. -/
theorem snd_eq_linear_comb_transformDerivPair (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (d₁ d₂ : Derivation R F F) (u : F) :
    d₂ u = g.1 1 0 * (transformDerivPair g d₁ d₂).1 u +
      g.1 1 1 * (transformDerivPair g d₁ d₂).2 u := by
  obtain ⟨_, _, h10, h11⟩ := gl2_mul_inv_entries g
  simp only [transformDerivPair_fst_apply, transformDerivPair_snd_apply]
  linear_combination -(d₁ u) * h10 - (d₂ u) * h11

/-- Commutativity of `transformDerivPair g d₁ d₂` when `d₁, d₂` commute and `g` satisfies the
Jacobian integrability relations $d_1 g_{10} = d_2 g_{00}$ and $d_1 g_{11} = d_2 g_{01}$. -/
theorem transformDerivPair_comm (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (d₁ d₂ : Derivation R F F) (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u))
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1)) (u : F) :
    (transformDerivPair g d₁ d₂).1 ((transformDerivPair g d₁ d₂).2 u) =
      (transformDerivPair g d₁ d₂).2 ((transformDerivPair g d₁ d₂).1 u) := by
  set δ₁ := (transformDerivPair g d₁ d₂).1; set δ₂ := (transformDerivPair g d₁ d₂).2
  have hd12 : d₁ (d₂ u) = d₁ (g.1 1 0) * δ₁ u + d₁ (g.1 1 1) * δ₂ u +
      g.1 1 0 * (g.1 0 0 * δ₁ (δ₁ u) + g.1 0 1 * δ₂ (δ₁ u)) +
      g.1 1 1 * (g.1 0 0 * δ₁ (δ₂ u) + g.1 0 1 * δ₂ (δ₂ u)) := by
    rw [snd_eq_linear_comb_transformDerivPair g d₁ d₂ u, map_add, d₁.leibniz, d₁.leibniz]
    simp only [smul_eq_mul, fst_eq_linear_comb_transformDerivPair g d₁ d₂]; ring
  have hd21 : d₂ (d₁ u) = d₂ (g.1 0 0) * δ₁ u + d₂ (g.1 0 1) * δ₂ u +
      g.1 0 0 * (g.1 1 0 * δ₁ (δ₁ u) + g.1 1 1 * δ₂ (δ₁ u)) +
      g.1 0 1 * (g.1 1 0 * δ₁ (δ₂ u) + g.1 1 1 * δ₂ (δ₂ u)) := by
    rw [fst_eq_linear_comb_transformDerivPair g d₁ d₂ u, map_add, d₂.leibniz, d₂.leibniz]
    simp only [smul_eq_mul, snd_eq_linear_comb_transformDerivPair g d₁ d₂]; ring
  have hdet_mul : g.1.det * (δ₁ (δ₂ u) - δ₂ (δ₁ u)) = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination hd12.symm + hcomm u + hd21 - (δ₁ u) * hjac₀ - (δ₂ u) * hjac₁
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hdet_mul).resolve_left (Matrix.GeneralLinearGroup.det_ne_zero g))

/-- Composition law for `transformDerivPair`: transforming by `g` then `g₁` equals transforming by
`g * g₁`. -/
theorem transformDerivPair_mul (g g₁ : Matrix.GeneralLinearGroup (Fin 2) F)
    (d₁ d₂ : Derivation R F F) :
    transformDerivPair g₁ (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 =
      transformDerivPair (g * g₁) d₁ d₂ := by
  have hmul : (↑(g * g₁)⁻¹ : Matrix (Fin 2) (Fin 2) F) =
      (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
    simp [mul_inv_rev, Units.val_mul]
  ext u <;> · simp only [transformDerivPair_fst_apply, transformDerivPair_snd_apply, hmul,
    Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Transformation law for the symmetric principal symbol matrix:
`(transformLPDE d₁ d₂ h g V).principalMatrix = h • (gᵀ * V.principalMatrix * g)` when `2 ≠ 0`. -/
theorem principalMatrix_transformLPDE (h2 : (2 : F) ≠ 0) (d₁ d₂ : Derivation R F F) (h : F)
    (g : Matrix (Fin 2) (Fin 2) F) (V : SecondOrderLPDE F) :
    (transformLPDE d₁ d₂ h g V).principalMatrix = h • (gᵀ * V.principalMatrix * g) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        SecondOrderLPDE.principalMatrix_apply_zero_zero,
        SecondOrderLPDE.principalMatrix_apply_zero_one,
        SecondOrderLPDE.principalMatrix_apply_one_zero,
        SecondOrderLPDE.principalMatrix_apply_one_one,
        transformLPDE_A, transformLPDE_B, transformLPDE_C,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, smul_eq_mul]; field_simp [h2]; ring

/-- **Operator covariance of `transformLPDE`**: for commuting derivations `d₁, d₂`, an invertible
matrix `g ∈ GL₂(F)` satisfying $d_1 g_{10} = d_2 g_{00}$ and $d_1 g_{11} = d_2 g_{01}$,
`(δ₁, δ₂) = transformDerivPair g d₁ d₂`, and any `h v : F`, evaluating the transformed operator on
`v` equals evaluating `V` on `h * v`. -/
theorem evalOp_transformLPDE (d₁ d₂ : Derivation R F F) (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u))
    (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    (V : SecondOrderLPDE F) (h v : F) :
    (transformLPDE d₁ d₂ h g.1 V).evalOp (transformDerivPair g d₁ d₂).1
      (transformDerivPair g d₁ d₂).2 v = V.evalOp d₁ d₂ (h * v) := by
  have hδcomm := transformDerivPair_comm g d₁ d₂ hcomm hjac₀ hjac₁ v
  simp only [SecondOrderLPDE.evalOp_def, transformLPDE_A, transformLPDE_B, transformLPDE_C,
    transformLPDE_a, transformLPDE_b, transformLPDE_c, d₁.leibniz, d₂.leibniz, map_add,
    smul_eq_mul, fst_eq_linear_comb_transformDerivPair g d₁ d₂ v,
    snd_eq_linear_comb_transformDerivPair g d₁ d₂ v]
  simp only [fst_eq_linear_comb_transformDerivPair g d₁ d₂ ((transformDerivPair g d₁ d₂).1 v),
    fst_eq_linear_comb_transformDerivPair g d₁ d₂ ((transformDerivPair g d₁ d₂).2 v),
    snd_eq_linear_comb_transformDerivPair g d₁ d₂ ((transformDerivPair g d₁ d₂).1 v),
    snd_eq_linear_comb_transformDerivPair g d₁ d₂ ((transformDerivPair g d₁ d₂).2 v), hδcomm]; ring

/-- **Anti-representation cocycle law** for `transformLPDE`: transforming sequentially by `(h, g)`
and `(h₁, g₁)` along `transformDerivPair g d₁ d₂` equals transforming in one step by
`(h * h₁, g * g₁)` when `d₁, d₂` commute and both `g` and `g₁` satisfy Jacobian integrability. -/
theorem transformLPDE_comp (d₁ d₂ : Derivation R F F) (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u))
    (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    (h h₁ : F) (g₁ : Matrix (Fin 2) (Fin 2) F)
    (hjac1₀ : (transformDerivPair g d₁ d₂).1 (g₁ 1 0) = (transformDerivPair g d₁ d₂).2 (g₁ 0 0))
    (hjac1₁ : (transformDerivPair g d₁ d₂).1 (g₁ 1 1) = (transformDerivPair g d₁ d₂).2 (g₁ 0 1))
    (V : SecondOrderLPDE F) :
    transformLPDE (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 h₁ g₁
      (transformLPDE d₁ d₂ h g.1 V) = transformLPDE d₁ d₂ (h * h₁) (g.1 * g₁) V := by
  have hd1 := fun x ↦ fst_eq_linear_comb_transformDerivPair g d₁ d₂ x
  have hd2 := fun x ↦ snd_eq_linear_comb_transformDerivPair g d₁ d₂ x
  ext
  any_goals
    simp only [transformLPDE_A, transformLPDE_B, transformLPDE_C, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  · simp only [transformLPDE_A, transformLPDE_B, transformLPDE_C, transformLPDE_a, transformLPDE_b,
      Matrix.mul_apply, Fin.sum_univ_two, map_add, d₁.leibniz, d₂.leibniz, smul_eq_mul]
    rw [hd1 h₁, hd2 h₁, hd1 (g₁ 0 0), hd1 (g₁ 1 0), hd2 (g₁ 0 0), hd2 (g₁ 1 0),
      hjac₀, hjac₁, hjac1₀]; ring
  · simp only [transformLPDE_A, transformLPDE_B, transformLPDE_C, transformLPDE_a, transformLPDE_b,
      Matrix.mul_apply, Fin.sum_univ_two, map_add, d₁.leibniz, d₂.leibniz, smul_eq_mul]
    rw [hd1 h₁, hd2 h₁, hd1 (g₁ 0 1), hd1 (g₁ 1 1), hd2 (g₁ 0 1), hd2 (g₁ 1 1),
      hjac₀, hjac₁, hjac1₁]; ring
  · exact evalOp_transformLPDE d₁ d₂ hcomm g hjac₀ hjac₁ V h h₁

/-! ### Bekbaev's auxiliary differential rational functions -/

/-- Normalized first auxiliary function $a^\partial\langle V\rangle / D\langle V\rangle$. -/
def auxAOverD (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  auxA d₁ d₂ V / V.discriminant

/-- Definitional unfolding of `PaperLib.Derivation.auxAOverD`. -/
theorem auxAOverD_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxAOverD d₁ d₂ V = auxA d₁ d₂ V / V.discriminant := by rfl

/-- Normalized second auxiliary function $b^\partial\langle V\rangle / D\langle V\rangle$. -/
def auxBOverD (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  auxB d₁ d₂ V / V.discriminant

/-- Definitional unfolding of `PaperLib.Derivation.auxBOverD`. -/
theorem auxBOverD_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxBOverD d₁ d₂ V = auxB d₁ d₂ V / V.discriminant := by rfl

/-- Curl relative invariant $D_0^\partial\langle V\rangle =
\partial^2(a^\partial / D) - \partial^1(b^\partial / D)$. -/
def auxD0 (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  d₂ (auxAOverD d₁ d₂ V) - d₁ (auxBOverD d₁ d₂ V)

/-- Definitional unfolding of `PaperLib.Derivation.auxD0`. -/
theorem auxD0_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxD0 d₁ d₂ V = d₂ (auxAOverD d₁ d₂ V) - d₁ (auxBOverD d₁ d₂ V) := by rfl

/-- Relative invariant $c^\partial\langle V\rangle = (D_0^\partial)^2 D\langle V\rangle$. -/
def auxC (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  auxD0 d₁ d₂ V ^ 2 * V.discriminant

/-- Definitional unfolding of `PaperLib.Derivation.auxC`. -/
theorem auxC_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxC d₁ d₂ V = auxD0 d₁ d₂ V ^ 2 * V.discriminant := by rfl

/-- First logarithmic derivative $c_1^\partial = -\partial^1 c^\partial / (2 c^\partial)$. -/
def auxC1 (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  -d₁ (auxC d₁ d₂ V) / (2 * auxC d₁ d₂ V)

/-- Definitional unfolding of `PaperLib.Derivation.auxC1`. -/
theorem auxC1_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxC1 d₁ d₂ V = -d₁ (auxC d₁ d₂ V) / (2 * auxC d₁ d₂ V) := by rfl

/-- Second logarithmic derivative $c_2^\partial = -\partial^2 c^\partial / (2 c^\partial)$. -/
def auxC2 (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  -d₂ (auxC d₁ d₂ V) / (2 * auxC d₁ d₂ V)

/-- Definitional unfolding of `PaperLib.Derivation.auxC2`. -/
theorem auxC2_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxC2 d₁ d₂ V = -d₂ (auxC d₁ d₂ V) / (2 * auxC d₁ d₂ V) := by rfl

/-- Potential relative invariant $\gamma^\partial\langle V\rangle$ built from `(auxC1, auxC2)`. -/
def auxGamma (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  V.A * (d₁ (auxC1 d₁ d₂ V) + auxC1 d₁ d₂ V ^ 2) +
    V.B * (d₂ (auxC1 d₁ d₂ V) + auxC1 d₁ d₂ V * auxC2 d₁ d₂ V) +
    V.C * (d₂ (auxC2 d₁ d₂ V) + auxC2 d₁ d₂ V ^ 2) +
    V.a * auxC1 d₁ d₂ V + V.b * auxC2 d₁ d₂ V + V.c

/-- Definitional unfolding of `PaperLib.Derivation.auxGamma`. -/
theorem auxGamma_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxGamma d₁ d₂ V = V.A * (d₁ (auxC1 d₁ d₂ V) + auxC1 d₁ d₂ V ^ 2) +
      V.B * (d₂ (auxC1 d₁ d₂ V) + auxC1 d₁ d₂ V * auxC2 d₁ d₂ V) +
      V.C * (d₂ (auxC2 d₁ d₂ V) + auxC2 d₁ d₂ V ^ 2) +
      V.a * auxC1 d₁ d₂ V + V.b * auxC2 d₁ d₂ V + V.c := by rfl

/-- Potential relative invariant $\gamma_0^\partial\langle V\rangle$ built from
`(auxAOverD, auxBOverD)`. -/
def auxGamma0 (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) : F :=
  V.A * (d₁ (auxAOverD d₁ d₂ V) + auxAOverD d₁ d₂ V ^ 2) +
    V.B * (d₂ (auxAOverD d₁ d₂ V) + auxAOverD d₁ d₂ V * auxBOverD d₁ d₂ V) +
    V.C * (d₂ (auxBOverD d₁ d₂ V) + auxBOverD d₁ d₂ V ^ 2) +
    V.a * auxAOverD d₁ d₂ V + V.b * auxBOverD d₁ d₂ V + V.c

/-- Definitional unfolding of `PaperLib.Derivation.auxGamma0`. -/
theorem auxGamma0_def (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    auxGamma0 d₁ d₂ V = V.A * (d₁ (auxAOverD d₁ d₂ V) + auxAOverD d₁ d₂ V ^ 2) +
      V.B * (d₂ (auxAOverD d₁ d₂ V) + auxAOverD d₁ d₂ V * auxBOverD d₁ d₂ V) +
      V.C * (d₂ (auxBOverD d₁ d₂ V) + auxBOverD d₁ d₂ V ^ 2) +
      V.a * auxAOverD d₁ d₂ V + V.b * auxBOverD d₁ d₂ V + V.c := by rfl

/-! ### Cramer recovery and constant-coefficient equivalence -/

/-- Cramer recovery of `V.a` from `V.A, V.B, V.C` and `auxAOverD, auxBOverD`. -/
theorem recover_a_of_aux (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F)
    (hD : V.discriminant ≠ 0) :
    V.a = -2 * V.A * auxAOverD d₁ d₂ V - V.B * auxBOverD d₁ d₂ V +
      (2 * V.A * (V.A * d₁ V.C - d₁ V.A * V.C + V.B * d₂ V.C - d₂ V.B * V.C) +
        V.B * (d₁ V.A * V.B - V.A * d₁ V.B + d₂ V.A * V.C - V.A * d₂ V.C)) / V.discriminant := by
  rw [auxAOverD_def, auxBOverD_def, auxA_def, auxB_def]
  field_simp [hD]; rw [SecondOrderLPDE.discriminant_def]; ring

/-- Cramer recovery of `V.b` from `V.A, V.B, V.C` and `auxAOverD, auxBOverD`. -/
theorem recover_b_of_aux (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F)
    (hD : V.discriminant ≠ 0) :
    V.b = -V.B * auxAOverD d₁ d₂ V - 2 * V.C * auxBOverD d₁ d₂ V +
      (V.B * (V.A * d₁ V.C - d₁ V.A * V.C + V.B * d₂ V.C - d₂ V.B * V.C) +
        2 * V.C * (d₁ V.A * V.B - V.A * d₁ V.B + d₂ V.A * V.C - V.A * d₂ V.C)) /
        V.discriminant := by
  rw [auxAOverD_def, auxBOverD_def, auxA_def, auxB_def]
  field_simp [hD]; rw [SecondOrderLPDE.discriminant_def]; ring

/-- Recovery of the zeroth-order coefficient `V.c` from `auxGamma0`. -/
theorem recover_c_of_auxGamma0 (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    V.c = auxGamma0 d₁ d₂ V -
      (V.A * (d₁ (auxAOverD d₁ d₂ V) + auxAOverD d₁ d₂ V ^ 2) +
        V.B * (d₂ (auxAOverD d₁ d₂ V) + auxAOverD d₁ d₂ V * auxBOverD d₁ d₂ V) +
        V.C * (d₂ (auxBOverD d₁ d₂ V) + auxBOverD d₁ d₂ V ^ 2) +
        V.a * auxAOverD d₁ d₂ V + V.b * auxBOverD d₁ d₂ V) := by rw [auxGamma0_def]; ring

/-- Recovery of the zeroth-order coefficient `V.c` from `auxGamma`. -/
theorem recover_c_of_auxGamma (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F) :
    V.c = auxGamma d₁ d₂ V -
      (V.A * (d₁ (auxC1 d₁ d₂ V) + auxC1 d₁ d₂ V ^ 2) +
        V.B * (d₂ (auxC1 d₁ d₂ V) + auxC1 d₁ d₂ V * auxC2 d₁ d₂ V) +
        V.C * (d₂ (auxC2 d₁ d₂ V) + auxC2 d₁ d₂ V ^ 2) +
        V.a * auxC1 d₁ d₂ V + V.b * auxC2 d₁ d₂ V) := by rw [auxGamma_def]; ring

/-- Constant-coefficient equivalence for non-parabolic LPDEs (`V.discriminant ≠ 0`): all six
coefficients of `V` are `(d₁, d₂)`-constants iff
`(V.A, V.B, V.C, auxAOverD, auxBOverD, auxGamma0)` are `(d₁, d₂)`-constants. -/
theorem isConst_iff_aux_isConst (d₁ d₂ : Derivation R F F) (V : SecondOrderLPDE F)
    (hD : V.discriminant ≠ 0) :
    (d₁ V.A = 0 ∧ d₂ V.A = 0 ∧ d₁ V.B = 0 ∧ d₂ V.B = 0 ∧ d₁ V.C = 0 ∧ d₂ V.C = 0 ∧
      d₁ V.a = 0 ∧ d₂ V.a = 0 ∧ d₁ V.b = 0 ∧ d₂ V.b = 0 ∧ d₁ V.c = 0 ∧ d₂ V.c = 0) ↔
    (d₁ V.A = 0 ∧ d₂ V.A = 0 ∧ d₁ V.B = 0 ∧ d₂ V.B = 0 ∧ d₁ V.C = 0 ∧ d₂ V.C = 0 ∧
      d₁ (auxAOverD d₁ d₂ V) = 0 ∧ d₂ (auxAOverD d₁ d₂ V) = 0 ∧
      d₁ (auxBOverD d₁ d₂ V) = 0 ∧ d₂ (auxBOverD d₁ d₂ V) = 0 ∧
      d₁ (auxGamma0 d₁ d₂ V) = 0 ∧ d₂ (auxGamma0 d₁ d₂ V) = 0) := by
  constructor
  · rintro ⟨hA1, hA2, hB1, hB2, hC1, hC2, ha1, ha2, hb1, hb2, hc1, hc2⟩
    have hD1 : d₁ V.discriminant = 0 := by
      simp [SecondOrderLPDE.discriminant_def, map_sub, d₁.leibniz, d₁.leibniz_pow, hA1, hB1, hC1]
    have hD2 : d₂ V.discriminant = 0 := by
      simp [SecondOrderLPDE.discriminant_def, map_sub, d₂.leibniz, d₂.leibniz_pow, hA2, hB2, hC2]
    have hauxA : auxA d₁ d₂ V = -V.b * V.B + 2 * V.a * V.C := by
      rw [auxA_def, hA1, hB2, hC1, hC2]; ring
    have hauxB : auxB d₁ d₂ V = -V.a * V.B + 2 * V.b * V.A := by
      rw [auxB_def, hA1, hA2, hB1, hC2]; ring
    have hAD1 : d₁ (auxAOverD d₁ d₂ V) = 0 := by
      rw [auxAOverD_def, map_div_of_ne_zero d₁ _ hD, hauxA, hD1]
      simp [map_add, map_neg, d₁.leibniz, hB1, hC1, ha1, hb1]
    have hAD2 : d₂ (auxAOverD d₁ d₂ V) = 0 := by
      rw [auxAOverD_def, map_div_of_ne_zero d₂ _ hD, hauxA, hD2]
      simp [map_add, map_neg, d₂.leibniz, hB2, hC2, ha2, hb2]
    have hBD1 : d₁ (auxBOverD d₁ d₂ V) = 0 := by
      rw [auxBOverD_def, map_div_of_ne_zero d₁ _ hD, hauxB, hD1]
      simp [map_add, map_neg, d₁.leibniz, hA1, hB1, ha1, hb1]
    have hBD2 : d₂ (auxBOverD d₁ d₂ V) = 0 := by
      rw [auxBOverD_def, map_div_of_ne_zero d₂ _ hD, hauxB, hD2]
      simp [map_add, map_neg, d₂.leibniz, hA2, hB2, ha2, hb2]
    have hG0 : auxGamma0 d₁ d₂ V = V.A * auxAOverD d₁ d₂ V ^ 2 +
        V.B * (auxAOverD d₁ d₂ V * auxBOverD d₁ d₂ V) + V.C * auxBOverD d₁ d₂ V ^ 2 +
        V.a * auxAOverD d₁ d₂ V + V.b * auxBOverD d₁ d₂ V + V.c := by
      rw [auxGamma0_def, hAD1, hAD2, hBD2]; ring
    refine ⟨hA1, hA2, hB1, hB2, hC1, hC2, hAD1, hAD2, hBD1, hBD2, ?_, ?_⟩ <;>
      simp [hG0, map_add, d₁.leibniz, d₂.leibniz, d₁.leibniz_pow, d₂.leibniz_pow,
        hA1, hA2, hB1, hB2, hC1, hC2, ha1, ha2, hb1, hb2, hc1, hc2, hAD1, hAD2, hBD1, hBD2]
  · rintro ⟨hA1, hA2, hB1, hB2, hC1, hC2, hAD1, hAD2, hBD1, hBD2, hG01, hG02⟩
    have ha_eq : V.a = -2 * V.A * auxAOverD d₁ d₂ V - V.B * auxBOverD d₁ d₂ V := by
      have hr := recover_a_of_aux d₁ d₂ V hD
      rw [hA1, hA2, hB1, hB2, hC1, hC2] at hr; simpa using hr
    have hb_eq : V.b = -V.B * auxAOverD d₁ d₂ V - 2 * V.C * auxBOverD d₁ d₂ V := by
      have hr := recover_b_of_aux d₁ d₂ V hD
      rw [hA1, hA2, hB1, hB2, hC1, hC2] at hr; simpa using hr
    have ha1 : d₁ V.a = 0 := by rw [ha_eq]; simp [d₁.leibniz, hA1, hB1, hAD1, hBD1]
    have ha2 : d₂ V.a = 0 := by rw [ha_eq]; simp [d₂.leibniz, hA2, hB2, hAD2, hBD2]
    have hb1 : d₁ V.b = 0 := by rw [hb_eq]; simp [d₁.leibniz, hB1, hC1, hAD1, hBD1]
    have hb2 : d₂ V.b = 0 := by rw [hb_eq]; simp [d₂.leibniz, hB2, hC2, hAD2, hBD2]
    have hc_eq : V.c = auxGamma0 d₁ d₂ V - (V.A * auxAOverD d₁ d₂ V ^ 2 +
        V.B * (auxAOverD d₁ d₂ V * auxBOverD d₁ d₂ V) + V.C * auxBOverD d₁ d₂ V ^ 2 +
        V.a * auxAOverD d₁ d₂ V + V.b * auxBOverD d₁ d₂ V) := by
      have hr := recover_c_of_auxGamma0 d₁ d₂ V; rw [hAD1, hAD2, hBD2] at hr; simpa using hr
    refine ⟨hA1, hA2, hB1, hB2, hC1, hC2, ha1, ha2, hb1, hb2, ?_, ?_⟩ <;>
      simp [hc_eq, map_sub, map_add, d₁.leibniz, d₂.leibniz, d₁.leibniz_pow, d₂.leibniz_pow,
        hA1, hA2, hB1, hB2, hC1, hC2, ha1, ha2, hb1, hb2, hAD1, hAD2, hBD1, hBD2, hG01, hG02]

/-! ### Transformation laws for Bekbaev's auxiliary functions -/

private lemma auxAB_transformLPDE_numerators (d₁ d₂ : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    (h : F) (V : SecondOrderLPDE F) :
    auxA (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) =
      h * g.1.det * (g.1 1 1 * (h * auxA d₁ d₂ V - d₁ h * V.discriminant) -
        g.1 0 1 * (h * auxB d₁ d₂ V - d₂ h * V.discriminant)) ∧
    auxB (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) =
      h * g.1.det * (-g.1 1 0 * (h * auxA d₁ d₂ V - d₁ h * V.discriminant) +
        g.1 0 0 * (h * auxB d₁ d₂ V - d₂ h * V.discriminant)) := by
  set δ₁ := (transformDerivPair g d₁ d₂).1; set δ₂ := (transformDerivPair g d₁ d₂).2
  set V₁ := transformLPDE d₁ d₂ h g.1 V
  have hdet : g.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  obtain ⟨hi00, hi01, hi10, hi11⟩ := gl2_inv_entries g
  have hδ1 : ∀ x, g.1.det * δ₁ x = g.1 1 1 * d₁ x - g.1 0 1 * d₂ x := fun x ↦ by
    simp only [δ₁, transformDerivPair_fst_apply, hi00, hi01]; field_simp [hdet]; ring
  have hδ2 : ∀ x, g.1.det * δ₂ x = -g.1 1 0 * d₁ x + g.1 0 0 * d₂ x := fun x ↦ by
    simp only [δ₂, transformDerivPair_snd_apply, hi10, hi11]; field_simp [hdet]
  constructor <;> apply mul_left_cancel₀ hdet
  · have hLHS : g.1.det * auxA δ₁ δ₂ V₁ = V₁.A * (g.1.det * δ₁ V₁.C) - (g.1.det * δ₁ V₁.A) * V₁.C +
        V₁.B * (g.1.det * δ₂ V₁.C) - (g.1.det * δ₂ V₁.B) * V₁.C +
        g.1.det * (-V₁.b * V₁.B + 2 * V₁.a * V₁.C) := by rw [auxA_def]; ring
    rw [hLHS, hδ1 V₁.C, hδ1 V₁.A, hδ2 V₁.C, hδ2 V₁.B]
    simp only [V₁, transformLPDE_A, transformLPDE_B, transformLPDE_C, transformLPDE_a,
      transformLPDE_b, auxA_def, auxB_def, SecondOrderLPDE.discriminant_def, map_add,
      d₁.leibniz, d₂.leibniz, d₁.leibniz_pow, d₂.leibniz_pow, _root_.Derivation.map_ofNat,
        smul_eq_mul,
      Matrix.det_fin_two, hjac₀, hjac₁]; ring
  · have hLHS : g.1.det * auxB δ₁ δ₂ V₁ = (g.1.det * δ₁ V₁.A) * V₁.B - V₁.A * (g.1.det * δ₁ V₁.B) +
        (g.1.det * δ₂ V₁.A) * V₁.C - V₁.A * (g.1.det * δ₂ V₁.C) +
        g.1.det * (-V₁.a * V₁.B + 2 * V₁.b * V₁.A) := by rw [auxB_def]; ring
    rw [hLHS, hδ1 V₁.A, hδ1 V₁.B, hδ2 V₁.A, hδ2 V₁.C]
    simp only [V₁, transformLPDE_A, transformLPDE_B, transformLPDE_C, transformLPDE_a,
      transformLPDE_b, auxA_def, auxB_def, SecondOrderLPDE.discriminant_def, map_add,
      d₁.leibniz, d₂.leibniz, d₁.leibniz_pow, d₂.leibniz_pow, _root_.Derivation.map_ofNat,
        smul_eq_mul,
      Matrix.det_fin_two, hjac₀, hjac₁]; ring

/-- Transformation law for the normalized auxiliary drift pair `(auxAOverD, auxBOverD)`:
under `transformLPDE d₁ d₂ h g.1 V` (with `h ≠ 0`, `V.discriminant ≠ 0`, and Jacobian
integrability of `g`), the column vector `(auxAOverD, auxBOverD)` transforms by `g⁻¹` applied to
`(auxAOverD - h⁻¹ * d₁ h, auxBOverD - h⁻¹ * d₂ h)`. -/
theorem auxABOverD_transformLPDE (d₁ d₂ : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V : SecondOrderLPDE F} (hD : V.discriminant ≠ 0) :
    auxAOverD (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 * (auxAOverD d₁ d₂ V - h⁻¹ * d₁ h) +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 * (auxBOverD d₁ d₂ V - h⁻¹ * d₂ h) ∧
    auxBOverD (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 * (auxAOverD d₁ d₂ V - h⁻¹ * d₁ h) +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 * (auxBOverD d₁ d₂ V - h⁻¹ * d₂ h) := by
  have hdet : g.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  obtain ⟨hi00, hi01, hi10, hi11⟩ := gl2_inv_entries g
  obtain ⟨hnumA, hnumB⟩ := auxAB_transformLPDE_numerators d₁ d₂ g hjac₀ hjac₁ h V
  constructor
  · rw [auxAOverD_def, auxAOverD_def, auxBOverD_def, discriminant_transformLPDE, hnumA, hi00, hi01]
    field_simp [hh, hdet, hD]; ring
  · rw [auxBOverD_def, auxAOverD_def, auxBOverD_def, discriminant_transformLPDE, hnumB, hi10, hi11]
    field_simp [hh, hdet, hD]

/-- Transformation law for Bekbaev's curl relative invariant `auxD0`:
$D_0^\delta\langle V_1\rangle = (\det g)^{-1} D_0^\partial\langle V\rangle$. -/
theorem auxD0_transformLPDE (d₁ d₂ : Derivation R F F) (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u))
    (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V : SecondOrderLPDE F} (hD : V.discriminant ≠ 0) :
    auxD0 (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) =
      g.1.det⁻¹ * auxD0 d₁ d₂ V := by
  set δ₁ := (transformDerivPair g d₁ d₂).1; set δ₂ := (transformDerivPair g d₁ d₂).2
  set V₁ := transformLPDE d₁ d₂ h g.1 V
  set p := auxAOverD d₁ d₂ V - h⁻¹ * d₁ h; set q := auxBOverD d₁ d₂ V - h⁻¹ * d₂ h
  set p₁ := auxAOverD δ₁ δ₂ V₁; set q₁ := auxBOverD δ₁ δ₂ V₁
  obtain ⟨hp₁, hq₁⟩ := auxABOverD_transformLPDE d₁ d₂ g hjac₀ hjac₁ hh hD
  obtain ⟨h00, h01, h10, h11⟩ := gl2_mul_inv_entries g
  have hp : g.1 0 0 * p₁ + g.1 0 1 * q₁ = p := by
    change g.1 0 0 * auxAOverD δ₁ δ₂ V₁ + g.1 0 1 * auxBOverD δ₁ δ₂ V₁ = p
    rw [hp₁, hq₁]; linear_combination p * h00 + q * h01
  have hq : g.1 1 0 * p₁ + g.1 1 1 * q₁ = q := by
    change g.1 1 0 * auxAOverD δ₁ δ₂ V₁ + g.1 1 1 * auxBOverD δ₁ δ₂ V₁ = q
    rw [hp₁, hq₁]; linear_combination p * h10 + q * h11
  have hcurl_pq : d₂ p - d₁ q = auxD0 d₁ d₂ V := by
    simp only [p, q, auxD0_def, map_sub]; linear_combination -logDeriv_curl_eq hcomm hh
  have hdet : g.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have hmul : g.1.det * auxD0 δ₁ δ₂ V₁ = auxD0 d₁ d₂ V := by
    rw [← hcurl_pq, ← hp, ← hq]
    simp only [map_add, d₁.leibniz, d₂.leibniz, smul_eq_mul]
    simp only [snd_eq_linear_comb_transformDerivPair g d₁ d₂ p₁,
      snd_eq_linear_comb_transformDerivPair g d₁ d₂ q₁,
      fst_eq_linear_comb_transformDerivPair g d₁ d₂ p₁,
      fst_eq_linear_comb_transformDerivPair g d₁ d₂ q₁,
      auxD0_def, Matrix.det_fin_two, hjac₀, hjac₁]; ring
  calc auxD0 δ₁ δ₂ V₁ = g.1.det⁻¹ * (g.1.det * auxD0 δ₁ δ₂ V₁) := by field_simp [hdet]
    _ = g.1.det⁻¹ * auxD0 d₁ d₂ V := by rw [hmul]

/-- Relative invariance of Bekbaev's auxiliary invariant `auxC`:
$c^\delta\langle V_1\rangle = h^2 c^\partial\langle V\rangle$. -/
theorem auxC_transformLPDE (d₁ d₂ : Derivation R F F) (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u))
    (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V : SecondOrderLPDE F} (hD : V.discriminant ≠ 0) :
    auxC (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) = h ^ 2 * auxC d₁ d₂ V := by
  have hdet : g.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [auxC_def, auxC_def, auxD0_transformLPDE d₁ d₂ hcomm g hjac₀ hjac₁ hh hD,
    discriminant_transformLPDE]; field_simp [hdet]

/-- Transformation law for the logarithmic-derivative pair `(auxC1, auxC2)` when `auxC ≠ 0` and
`2 ≠ 0`: `(auxC1, auxC2)` transforms by `g⁻¹` applied to `(auxC1 - h⁻¹ * d₁ h, auxC2 - h⁻¹ * d₂ h)`.
-/
theorem auxC12_transformLPDE (h2 : (2 : F) ≠ 0) (d₁ d₂ : Derivation R F F)
    (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u)) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V : SecondOrderLPDE F} (hD : V.discriminant ≠ 0)
    (hC : auxC d₁ d₂ V ≠ 0) :
    auxC1 (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 * (auxC1 d₁ d₂ V - h⁻¹ * d₁ h) +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 * (auxC2 d₁ d₂ V - h⁻¹ * d₂ h) ∧
    auxC2 (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 * (auxC1 d₁ d₂ V - h⁻¹ * d₁ h) +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 * (auxC2 d₁ d₂ V - h⁻¹ * d₂ h) := by
  have hC1 := auxC_transformLPDE d₁ d₂ hcomm g hjac₀ hjac₁ hh hD
  have hlog (D : Derivation R F F) : -D (h ^ 2 * auxC d₁ d₂ V) / (2 * (h ^ 2 * auxC d₁ d₂ V)) =
      -D (auxC d₁ d₂ V) / (2 * auxC d₁ d₂ V) - h⁻¹ * D h := by
    have hmul := map_logDeriv_mul D (pow_ne_zero 2 hh) hC
    rw [map_logDeriv_sq D hh] at hmul
    have hdiv : D (h ^ 2 * auxC d₁ d₂ V) / (2 * (h ^ 2 * auxC d₁ d₂ V)) =
        (D (h ^ 2 * auxC d₁ d₂ V) / (h ^ 2 * auxC d₁ d₂ V)) / 2 := by field_simp [h2, hh, hC]
    rw [neg_div, hdiv, hmul]; field_simp [h2, hh, hC]; ring
  constructor
  · rw [auxC1_def, auxC1_def, auxC2_def, hC1, hlog _,
      transformDerivPair_fst_apply, transformDerivPair_fst_apply]; field_simp [h2, hh, hC]; ring
  · rw [auxC2_def, auxC1_def, auxC2_def, hC1, hlog _,
      transformDerivPair_snd_apply, transformDerivPair_snd_apply]; field_simp [h2, hh, hC]; ring

private lemma riccati_potential_transformLPDE (d₁ d₂ : Derivation R F F)
    (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u)) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) (V : SecondOrderLPDE F) {p q p₁ q₁ : F}
    (hp₁ : p₁ = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 * (p - h⁻¹ * d₁ h) +
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 * (q - h⁻¹ * d₂ h))
    (hq₁ : q₁ = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 * (p - h⁻¹ * d₁ h) +
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 * (q - h⁻¹ * d₂ h))
    (hcurl : d₂ p = d₁ q) :
    let δ₁ := (transformDerivPair g d₁ d₂).1; let δ₂ := (transformDerivPair g d₁ d₂).2
    let V₁ := transformLPDE d₁ d₂ h g.1 V
    V₁.A * (δ₁ p₁ + p₁ ^ 2) + V₁.B * (δ₂ p₁ + p₁ * q₁) + V₁.C * (δ₂ q₁ + q₁ ^ 2) +
        V₁.a * p₁ + V₁.b * q₁ + V₁.c =
      h * (V.A * (d₁ p + p ^ 2) + V.B * (d₂ p + p * q) + V.C * (d₂ q + q ^ 2) +
        V.a * p + V.b * q + V.c) := by
  intro δ₁ δ₂ V₁
  obtain ⟨h00, h01, h10, h11⟩ := gl2_mul_inv_entries g
  have hgp : g.1 0 0 * p₁ + g.1 0 1 * q₁ = p - h⁻¹ * d₁ h := by
    rw [hp₁, hq₁]; linear_combination (p - h⁻¹ * d₁ h) * h00 + (q - h⁻¹ * d₂ h) * h01
  have hgq : g.1 1 0 * p₁ + g.1 1 1 * q₁ = q - h⁻¹ * d₂ h := by
    rw [hp₁, hq₁]; linear_combination (p - h⁻¹ * d₁ h) * h10 + (q - h⁻¹ * d₂ h) * h11
  have hδ1p_eq : d₁ (p - h⁻¹ * d₁ h) = d₁ (g.1 0 0) * p₁ + d₁ (g.1 0 1) * q₁ +
      g.1 0 0 ^ 2 * δ₁ p₁ + g.1 0 0 * g.1 0 1 * (δ₂ p₁ + δ₁ q₁) + g.1 0 1 ^ 2 * δ₂ q₁ := by
    rw [← hgp, map_add, d₁.leibniz, d₁.leibniz]
    simp only [smul_eq_mul, fst_eq_linear_comb_transformDerivPair g d₁ d₂ p₁,
      fst_eq_linear_comb_transformDerivPair g d₁ d₂ q₁]; ring
  have hδ2p_eq : d₂ (p - h⁻¹ * d₁ h) = d₂ (g.1 0 0) * p₁ + d₂ (g.1 0 1) * q₁ +
      g.1 0 0 * g.1 1 0 * δ₁ p₁ + g.1 0 0 * g.1 1 1 * δ₂ p₁ +
      g.1 0 1 * g.1 1 0 * δ₁ q₁ + g.1 0 1 * g.1 1 1 * δ₂ q₁ := by
    rw [← hgp, map_add, d₂.leibniz, d₂.leibniz]
    simp only [smul_eq_mul, snd_eq_linear_comb_transformDerivPair g d₁ d₂ p₁,
      snd_eq_linear_comb_transformDerivPair g d₁ d₂ q₁]; ring
  have hδ1q_eq : d₁ (q - h⁻¹ * d₂ h) = d₁ (g.1 1 0) * p₁ + d₁ (g.1 1 1) * q₁ +
      g.1 0 0 * g.1 1 0 * δ₁ p₁ + g.1 0 1 * g.1 1 0 * δ₂ p₁ +
      g.1 0 0 * g.1 1 1 * δ₁ q₁ + g.1 0 1 * g.1 1 1 * δ₂ q₁ := by
    rw [← hgq, map_add, d₁.leibniz, d₁.leibniz]
    simp only [smul_eq_mul, fst_eq_linear_comb_transformDerivPair g d₁ d₂ p₁,
      fst_eq_linear_comb_transformDerivPair g d₁ d₂ q₁]; ring
  have hδ2q_eq : d₂ (q - h⁻¹ * d₂ h) = d₂ (g.1 1 0) * p₁ + d₂ (g.1 1 1) * q₁ +
      g.1 1 0 ^ 2 * δ₁ p₁ + g.1 1 0 * g.1 1 1 * (δ₂ p₁ + δ₁ q₁) + g.1 1 1 ^ 2 * δ₂ q₁ := by
    rw [← hgq, map_add, d₂.leibniz, d₂.leibniz]
    simp only [smul_eq_mul, snd_eq_linear_comb_transformDerivPair g d₁ d₂ p₁,
      snd_eq_linear_comb_transformDerivPair g d₁ d₂ q₁]; ring
  have hδcurl : δ₂ p₁ = δ₁ q₁ := by
    have h0 : g.1.det * (δ₂ p₁ - δ₁ q₁) = 0 := by
      rw [Matrix.det_fin_two]
      have hsub : d₂ (p - h⁻¹ * d₁ h) - d₁ (q - h⁻¹ * d₂ h) = 0 := by
        rw [map_sub, map_sub, hcurl, logDeriv_curl_eq hcomm hh, sub_self]
      linear_combination hδ2p_eq.symm - hδ1q_eq.symm + hsub + p₁ * hjac₀ + q₁ * hjac₁
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp h0).resolve_left (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hsub (D₁ D₂ : Derivation R F F) (f : F) :
      D₁ (f - h⁻¹ * D₂ h) = D₁ f - (h * D₁ (D₂ h) - D₁ h * D₂ h) / h ^ 2 := by
    rw [map_sub, D₁.leibniz, map_inv_of_ne_zero D₁ hh, smul_eq_mul, smul_eq_mul]
    field_simp [hh]; ring
  have hd1p_val : d₁ p = d₁ (g.1 0 0) * p₁ + d₁ (g.1 0 1) * q₁ + g.1 0 0 ^ 2 * δ₁ p₁ +
      2 * g.1 0 0 * g.1 0 1 * δ₂ p₁ + g.1 0 1 ^ 2 * δ₂ q₁ + (h * d₁ (d₁ h) - d₁ h ^ 2) / h ^ 2 := by
    linear_combination -(hsub d₁ d₁ p) + hδ1p_eq - (g.1 0 0 * g.1 0 1) * hδcurl
  have hd2p_val : d₂ p = d₁ (g.1 1 0) * p₁ + d₁ (g.1 1 1) * q₁ + g.1 0 0 * g.1 1 0 * δ₁ p₁ +
      (g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0) * δ₂ p₁ + g.1 0 1 * g.1 1 1 * δ₂ q₁ +
      (h * d₁ (d₂ h) - d₁ h * d₂ h) / h ^ 2 := by
    have hs := hsub d₂ d₁ p; rw [← hcomm h] at hs
    linear_combination -hs + hδ2p_eq - p₁ * hjac₀ - q₁ * hjac₁ - (g.1 0 1 * g.1 1 0) * hδcurl
  have hd2q_val : d₂ q = d₂ (g.1 1 0) * p₁ + d₂ (g.1 1 1) * q₁ + g.1 1 0 ^ 2 * δ₁ p₁ +
      2 * g.1 1 0 * g.1 1 1 * δ₂ p₁ + g.1 1 1 ^ 2 * δ₂ q₁ + (h * d₂ (d₂ h) - d₂ h ^ 2) / h ^ 2 := by
    linear_combination -(hsub d₂ d₂ q) + hδ2q_eq - (g.1 1 0 * g.1 1 1) * hδcurl
  have hp_eq : p = g.1 0 0 * p₁ + g.1 0 1 * q₁ + h⁻¹ * d₁ h := by linear_combination -hgp
  have hq_eq : q = g.1 1 0 * p₁ + g.1 1 1 * q₁ + h⁻¹ * d₂ h := by linear_combination -hgq
  simp only [V₁, transformLPDE_A, transformLPDE_B, transformLPDE_C, transformLPDE_a,
    transformLPDE_b, transformLPDE_c, SecondOrderLPDE.evalOp_def]
  rw [hd1p_val, hd2p_val, hd2q_val, hp_eq, hq_eq]; field_simp [hh]; ring

/-- Relative invariance of `auxGamma`:
$\gamma^\delta\langle V_1\rangle = h \gamma^\partial\langle V\rangle$. -/
theorem auxGamma_transformLPDE (h2 : (2 : F) ≠ 0) (d₁ d₂ : Derivation R F F)
    (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u)) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V : SecondOrderLPDE F} (hD : V.discriminant ≠ 0)
    (hC : auxC d₁ d₂ V ≠ 0) :
    auxGamma (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) = h * auxGamma d₁ d₂ V := by
  obtain ⟨hc1, hc2⟩ := auxC12_transformLPDE h2 d₁ d₂ hcomm g hjac₀ hjac₁ hh hD hC
  have hcurl : d₂ (auxC1 d₁ d₂ V) = d₁ (auxC2 d₁ d₂ V) := by
    rw [auxC1_def, auxC2_def, map_div_of_ne_zero d₂ _ (mul_ne_zero h2 hC),
      map_div_of_ne_zero d₁ _ (mul_ne_zero h2 hC)]
    simp only [map_neg, d₁.leibniz, d₂.leibniz, _root_.Derivation.map_ofNat, smul_eq_mul, hcomm]
    field_simp [h2, hC]; ring
  simpa only [auxGamma_def] using
    riccati_potential_transformLPDE d₁ d₂ hcomm g hjac₀ hjac₁ hh V hc1 hc2 hcurl

/-- Relative invariance of `auxGamma0` on the curl-free locus `auxC = 0`:
$\gamma_0^\delta\langle V_1\rangle = h \gamma_0^\partial\langle V\rangle$. -/
theorem auxGamma0_transformLPDE (d₁ d₂ : Derivation R F F) (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u))
    (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V : SecondOrderLPDE F} (hD : V.discriminant ≠ 0)
    (hC : auxC d₁ d₂ V = 0) :
    auxGamma0 (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2
        (transformLPDE d₁ d₂ h g.1 V) = h * auxGamma0 d₁ d₂ V := by
  obtain ⟨ha, hb⟩ := auxABOverD_transformLPDE d₁ d₂ g hjac₀ hjac₁ hh hD
  have hD0 : auxD0 d₁ d₂ V = 0 := by
    rw [auxC_def] at hC; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hC).resolve_right hD)
  simpa only [auxGamma0_def] using riccati_potential_transformLPDE d₁ d₂ hcomm g hjac₀ hjac₁ hh V
    ha hb (sub_eq_zero.mp (auxD0_def d₁ d₂ V ▸ hD0))

/-! ### Reduction Theorem for Non-Parabolic LPDEs -/

private lemma reduced_coeffs_eq_of_principalMatrix_and_auxAB (h2 : (2 : F) ≠ 0)
    (d₁ d₂ : Derivation R F F) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V V₁ : SecondOrderLPDE F} (hD : V.discriminant ≠ 0)
    (hM : V₁.principalMatrix = h • (g.1ᵀ * V.principalMatrix * g.1))
    (hA : auxAOverD (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 V₁ =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 * (auxAOverD d₁ d₂ V - h⁻¹ * d₁ h) +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 * (auxBOverD d₁ d₂ V - h⁻¹ * d₂ h))
    (hB : auxBOverD (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 V₁ =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 * (auxAOverD d₁ d₂ V - h⁻¹ * d₁ h) +
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 * (auxBOverD d₁ d₂ V - h⁻¹ * d₂ h)) :
    let δ₁ := (transformDerivPair g d₁ d₂).1; let δ₂ := (transformDerivPair g d₁ d₂).2
    let W := transformLPDE d₁ d₂ h g.1 V
    V₁.A = W.A ∧ V₁.B = W.B ∧ V₁.C = W.C ∧ V₁.a = W.a ∧ V₁.b = W.b ∧
      auxAOverD δ₁ δ₂ V₁ = auxAOverD δ₁ δ₂ W ∧ auxBOverD δ₁ δ₂ V₁ = auxBOverD δ₁ δ₂ W ∧
      V₁.discriminant = W.discriminant := by
  intro δ₁ δ₂ W
  have hMeq := hM.trans (principalMatrix_transformLPDE h2 d₁ d₂ h g.1 V).symm
  have hAeq : V₁.A = W.A := congrFun (congrFun hMeq 0) 0
  have hBeq : V₁.B = W.B := by
    have h01 : V₁.B / 2 = W.B / 2 := congrFun (congrFun hMeq 0) 1
    calc V₁.B = V₁.B / 2 * 2 := by field_simp [h2]
      _ = W.B / 2 * 2 := by rw [h01]
      _ = W.B := by field_simp [h2]
  have hCeq : V₁.C = W.C := congrFun (congrFun hMeq 1) 1
  have hDW : W.discriminant ≠ 0 := by
    rw [discriminant_transformLPDE]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hh)
      (pow_ne_zero 2 (Matrix.GeneralLinearGroup.det_ne_zero g))) hD
  have hD1 : V₁.discriminant = W.discriminant := by
    simp [SecondOrderLPDE.discriminant_def, hAeq, hBeq, hCeq]
  obtain ⟨hAW, hBW⟩ := auxABOverD_transformLPDE d₁ d₂ g hjac₀ hjac₁ hh hD
  have hAOver := hA.trans hAW.symm; have hBOver := hB.trans hBW.symm
  refine ⟨hAeq, hBeq, hCeq, ?_, ?_, hAOver, hBOver, hD1⟩
  · rw [recover_a_of_aux δ₁ δ₂ V₁ (hD1 ▸ hDW), recover_a_of_aux δ₁ δ₂ W hDW,
      hAeq, hBeq, hCeq, hD1, hAOver, hBOver]
  · rw [recover_b_of_aux δ₁ δ₂ V₁ (hD1 ▸ hDW), recover_b_of_aux δ₁ δ₂ W hDW,
      hAeq, hBeq, hCeq, hD1, hAOver, hBOver]

/-- Reduced equivalence characterization on the `auxC ≠ 0` locus: for non-parabolic `V`
(`V.discriminant ≠ 0`) with `auxC d₁ d₂ V ≠ 0`, `V₁ = transformLPDE d₁ d₂ h g.1 V` holds iff the
reduced equations for `principalMatrix`, `(auxAOverD, auxBOverD)`, and `auxGamma` hold. -/
theorem transformLPDE_iff_reduced_of_auxC_ne_zero (h2 : (2 : F) ≠ 0) (d₁ d₂ : Derivation R F F)
    (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u)) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V : SecondOrderLPDE F} (hD : V.discriminant ≠ 0)
    (hC : auxC d₁ d₂ V ≠ 0) (V₁ : SecondOrderLPDE F) :
    V₁ = transformLPDE d₁ d₂ h g.1 V ↔
      V₁.principalMatrix = h • (g.1ᵀ * V.principalMatrix * g.1) ∧
      auxAOverD (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 V₁ =
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 * (auxAOverD d₁ d₂ V - h⁻¹ * d₁ h) +
          (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 * (auxBOverD d₁ d₂ V - h⁻¹ * d₂ h) ∧
      auxBOverD (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 V₁ =
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 * (auxAOverD d₁ d₂ V - h⁻¹ * d₁ h) +
          (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 * (auxBOverD d₁ d₂ V - h⁻¹ * d₂ h) ∧
      auxGamma (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 V₁ =
        h * auxGamma d₁ d₂ V := by
  set δ₁ := (transformDerivPair g d₁ d₂).1; set δ₂ := (transformDerivPair g d₁ d₂).2
  set W := transformLPDE d₁ d₂ h g.1 V
  constructor
  · rintro rfl
    obtain ⟨hA, hB⟩ := auxABOverD_transformLPDE d₁ d₂ g hjac₀ hjac₁ hh hD
    exact ⟨principalMatrix_transformLPDE h2 d₁ d₂ h g.1 V, hA, hB,
      auxGamma_transformLPDE h2 d₁ d₂ hcomm g hjac₀ hjac₁ hh hD hC⟩
  · rintro ⟨hM, hA, hB, hG⟩
    obtain ⟨hAeq, hBeq, hCeq, haeq, hbeq, hAOver, hBOver, hD1⟩ :=
      reduced_coeffs_eq_of_principalMatrix_and_auxAB h2 d₁ d₂ g hjac₀ hjac₁ hh hD hM hA hB
    have hC_eq : auxC δ₁ δ₂ V₁ = auxC δ₁ δ₂ W := by
      rw [auxC_def, auxC_def, auxD0_def, auxD0_def, hAOver, hBOver, hD1]
    have hGeq := hG.trans (auxGamma_transformLPDE h2 d₁ d₂ hcomm g hjac₀ hjac₁ hh hD hC).symm
    refine SecondOrderLPDE.ext hAeq hBeq hCeq haeq hbeq ?_
    rw [recover_c_of_auxGamma δ₁ δ₂ V₁, recover_c_of_auxGamma δ₁ δ₂ W,
      auxC1_def, auxC1_def, auxC2_def, auxC2_def, hC_eq, hAeq, hBeq, hCeq, haeq, hbeq, hGeq]

/-- Reduced equivalence characterization on the `auxC = 0` locus: for non-parabolic `V`
(`V.discriminant ≠ 0`) with `auxC d₁ d₂ V = 0`, `V₁ = transformLPDE d₁ d₂ h g.1 V` holds iff the
reduced equations for `principalMatrix`, `(auxAOverD, auxBOverD)`, and `auxGamma0` hold. -/
theorem transformLPDE_iff_reduced_of_auxC_eq_zero (h2 : (2 : F) ≠ 0) (d₁ d₂ : Derivation R F F)
    (hcomm : ∀ u, d₁ (d₂ u) = d₂ (d₁ u)) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1))
    {h : F} (hh : h ≠ 0) {V : SecondOrderLPDE F} (hD : V.discriminant ≠ 0)
    (hC : auxC d₁ d₂ V = 0) (V₁ : SecondOrderLPDE F) :
    V₁ = transformLPDE d₁ d₂ h g.1 V ↔
      V₁.principalMatrix = h • (g.1ᵀ * V.principalMatrix * g.1) ∧
      auxAOverD (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 V₁ =
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 * (auxAOverD d₁ d₂ V - h⁻¹ * d₁ h) +
          (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 * (auxBOverD d₁ d₂ V - h⁻¹ * d₂ h) ∧
      auxBOverD (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 V₁ =
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 * (auxAOverD d₁ d₂ V - h⁻¹ * d₁ h) +
          (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 * (auxBOverD d₁ d₂ V - h⁻¹ * d₂ h) ∧
      auxGamma0 (transformDerivPair g d₁ d₂).1 (transformDerivPair g d₁ d₂).2 V₁ =
        h * auxGamma0 d₁ d₂ V := by
  set δ₁ := (transformDerivPair g d₁ d₂).1; set δ₂ := (transformDerivPair g d₁ d₂).2
  set W := transformLPDE d₁ d₂ h g.1 V
  constructor
  · rintro rfl
    obtain ⟨hA, hB⟩ := auxABOverD_transformLPDE d₁ d₂ g hjac₀ hjac₁ hh hD
    exact ⟨principalMatrix_transformLPDE h2 d₁ d₂ h g.1 V, hA, hB,
      auxGamma0_transformLPDE d₁ d₂ hcomm g hjac₀ hjac₁ hh hD hC⟩
  · rintro ⟨hM, hA, hB, hG0⟩
    obtain ⟨hAeq, hBeq, hCeq, haeq, hbeq, hAOver, hBOver, _⟩ :=
      reduced_coeffs_eq_of_principalMatrix_and_auxAB h2 d₁ d₂ g hjac₀ hjac₁ hh hD hM hA hB
    have hG0eq := hG0.trans (auxGamma0_transformLPDE d₁ d₂ hcomm g hjac₀ hjac₁ hh hD hC).symm
    refine SecondOrderLPDE.ext hAeq hBeq hCeq haeq hbeq ?_
    rw [recover_c_of_auxGamma0 δ₁ δ₂ V₁, recover_c_of_auxGamma0 δ₁ δ₂ W,
      hAeq, hBeq, hCeq, haeq, hbeq, hAOver, hBOver, hG0eq]

end FieldTheory

end PaperLib.Derivation
