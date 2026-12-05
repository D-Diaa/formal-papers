module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Adjoin.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Affine Yangian $Y_{\epsilon_1, \epsilon_2, \epsilon_3}(\widehat{\mathfrak{gl}}_1)$

This module formalizes the rational structure function, Tsymbaliuk mode presentation, universal
lifting property, counit retraction, central element $\psi_0$, and low-mode Heisenberg--Virasoro
commutation relations with central charge $c = -\sigma_2 \psi_0 - \sigma_3^2 \psi_0^3$ of the
affine Yangian $Y_{\epsilon_1, \epsilon_2, \epsilon_3}(\widehat{\mathfrak{gl}}_1)$ over a
commutative ring $R$ with parameters $\epsilon_1 + \epsilon_2 + \epsilon_3 = 0$.

## Main declarations

- `AffineYangianGl1.sigmaOne`, `AffineYangianGl1.sigmaTwo`, `AffineYangianGl1.sigmaThree`,
  `AffineYangianGl1.structPolyPos`, `AffineYangianGl1.structPolyNeg`,
  `AffineYangianGl1.structFactorPos`, `AffineYangianGl1.structFactorNeg`,
  `AffineYangianGl1.structFunEval`, `AffineYangianGl1.centralChargeElem`: symmetric parameter
  polynomials, rational structure function $\varphi(z)$, and central charge element.
- `AffineYangianGl1.Gen`, `AffineYangianGl1.anticomm`, `AffineYangianGl1.cubicShiftBracket`,
  `AffineYangianGl1.serreSum`, `AffineYangianGl1.IsRealization`, `AffineYangianGl1.Rel`,
  `AffineYangianGl1.AffineYangian`: Tsymbaliuk mode presentation and universal quotient algebra.
- `AffineYangianGl1.eGen`, `AffineYangianGl1.fGen`, `AffineYangianGl1.psiGen`,
  `AffineYangianGl1.isRealization_generators`, `AffineYangianGl1.lift`,
  `AffineYangianGl1.algHom_ext`, `AffineYangianGl1.counit`,
  `AffineYangianGl1.algebraMap_injective`, `AffineYangianGl1.psiGen_zero_mem_center`: generators,
  universal property, counit retraction, faithful scalar embedding, and centrality of $\psi_0$.
- `AffineYangianGl1.IsRealization.psi_three_e`, `AffineYangianGl1.IsRealization.psi_four_e_zero`,
  `AffineYangianGl1.IsRealization.virasoroNegTwo`, `AffineYangianGl1.IsRealization.virasoroTwo`,
  `AffineYangianGl1.IsRealization.lie_virasoroTwo_virasoroNegTwo`: higher Cartan-mode brackets and
  the Prochazka Heisenberg--Virasoro subalgebra relations with central charge formula.
-/

public section

namespace AffineYangianGl1

universe u

/-! ### 1. Structure Functions and Parameter Algebra -/

section StructureFunctions

variable {R : Type*} [CommRing R]

/-- First elementary symmetric polynomial $\sigma_1 = \epsilon_1 + \epsilon_2 + \epsilon_3$. -/
def sigmaOne (ε₁ ε₂ ε₃ : R) : R := ε₁ + ε₂ + ε₃

/-- Definitional equality for `AffineYangianGl1.sigmaOne`. -/
lemma sigmaOne_def (ε₁ ε₂ ε₃ : R) : sigmaOne ε₁ ε₂ ε₃ = ε₁ + ε₂ + ε₃ := by rfl

@[simp] lemma sigmaOne_apply (ε₁ ε₂ ε₃ : R) : sigmaOne ε₁ ε₂ ε₃ = ε₁ + ε₂ + ε₃ := by rfl

/-- Second elementary symmetric polynomial
$\sigma_2 = \epsilon_1 \epsilon_2 + \epsilon_1 \epsilon_3 + \epsilon_2 \epsilon_3$. -/
def sigmaTwo (ε₁ ε₂ ε₃ : R) : R := ε₁ * ε₂ + ε₁ * ε₃ + ε₂ * ε₃

/-- Definitional equality for `AffineYangianGl1.sigmaTwo`. -/
lemma sigmaTwo_def (ε₁ ε₂ ε₃ : R) :
    sigmaTwo ε₁ ε₂ ε₃ = ε₁ * ε₂ + ε₁ * ε₃ + ε₂ * ε₃ := by rfl

@[simp] lemma sigmaTwo_apply (ε₁ ε₂ ε₃ : R) :
    sigmaTwo ε₁ ε₂ ε₃ = ε₁ * ε₂ + ε₁ * ε₃ + ε₂ * ε₃ := by rfl

/-- Third elementary symmetric polynomial $\sigma_3 = \epsilon_1 \epsilon_2 \epsilon_3$. -/
def sigmaThree (ε₁ ε₂ ε₃ : R) : R := ε₁ * ε₂ * ε₃

/-- Definitional equality for `AffineYangianGl1.sigmaThree`. -/
lemma sigmaThree_def (ε₁ ε₂ ε₃ : R) : sigmaThree ε₁ ε₂ ε₃ = ε₁ * ε₂ * ε₃ := by rfl

@[simp] lemma sigmaThree_apply (ε₁ ε₂ ε₃ : R) : sigmaThree ε₁ ε₂ ε₃ = ε₁ * ε₂ * ε₃ := by rfl

/-- Numerator polynomial $\prod_{c=1}^3 (X + \epsilon_c) \in R[X]$ of $\varphi(X)$. -/
noncomputable def structPolyPos (ε₁ ε₂ ε₃ : R) : Polynomial R :=
  (Polynomial.X + Polynomial.C ε₁) * (Polynomial.X + Polynomial.C ε₂) *
    (Polynomial.X + Polynomial.C ε₃)

/-- Definitional equality for `AffineYangianGl1.structPolyPos`. -/
lemma structPolyPos_def (ε₁ ε₂ ε₃ : R) :
    structPolyPos ε₁ ε₂ ε₃ =
      (Polynomial.X + Polynomial.C ε₁) * (Polynomial.X + Polynomial.C ε₂) *
        (Polynomial.X + Polynomial.C ε₃) := by rfl

/-- Denominator polynomial $\prod_{c=1}^3 (X - \epsilon_c) \in R[X]$ of $\varphi(X)$. -/
noncomputable def structPolyNeg (ε₁ ε₂ ε₃ : R) : Polynomial R :=
  (Polynomial.X - Polynomial.C ε₁) * (Polynomial.X - Polynomial.C ε₂) *
    (Polynomial.X - Polynomial.C ε₃)

/-- Definitional equality for `AffineYangianGl1.structPolyNeg`. -/
lemma structPolyNeg_def (ε₁ ε₂ ε₃ : R) :
    structPolyNeg ε₁ ε₂ ε₃ =
      (Polynomial.X - Polynomial.C ε₁) * (Polynomial.X - Polynomial.C ε₂) *
        (Polynomial.X - Polynomial.C ε₃) := by rfl

/-- Depressed cubic expansion $X^3 + \sigma_2 X + \sigma_3$ of `structPolyPos` when
$\sigma_1 = 0$. -/
theorem structPolyPos_eq_expand {ε₁ ε₂ ε₃ : R} (hσ : sigmaOne ε₁ ε₂ ε₃ = 0) :
    structPolyPos ε₁ ε₂ ε₃ =
      Polynomial.X ^ 3 + Polynomial.C (sigmaTwo ε₁ ε₂ ε₃) * Polynomial.X +
        Polynomial.C (sigmaThree ε₁ ε₂ ε₃) := by
  have hC : Polynomial.C ε₁ + Polynomial.C ε₂ + Polynomial.C ε₃ = 0 := by
    rw [← map_add, ← map_add, ← sigmaOne_def, hσ, map_zero]
  rw [structPolyPos_def, sigmaTwo_def, sigmaThree_def]
  simp only [map_add, map_mul]
  linear_combination Polynomial.X ^ 2 * hC

/-- Depressed cubic expansion $X^3 + \sigma_2 X - \sigma_3$ of `structPolyNeg` when
$\sigma_1 = 0$. -/
theorem structPolyNeg_eq_expand {ε₁ ε₂ ε₃ : R} (hσ : sigmaOne ε₁ ε₂ ε₃ = 0) :
    structPolyNeg ε₁ ε₂ ε₃ =
      Polynomial.X ^ 3 + Polynomial.C (sigmaTwo ε₁ ε₂ ε₃) * Polynomial.X -
        Polynomial.C (sigmaThree ε₁ ε₂ ε₃) := by
  have hC : Polynomial.C ε₁ + Polynomial.C ε₂ + Polynomial.C ε₃ = 0 := by
    rw [← map_add, ← map_add, ← sigmaOne_def, hσ, map_zero]
  rw [structPolyNeg_def, sigmaTwo_def, sigmaThree_def]
  simp only [map_add, map_mul]
  linear_combination -(Polynomial.X ^ 2) * hC

/-- Cleared numerator factor $\prod_{c=1}^3 (z - w + \epsilon_c)$. -/
def structFactorPos (ε₁ ε₂ ε₃ w z : R) : R :=
  (z - w + ε₁) * (z - w + ε₂) * (z - w + ε₃)

@[simp] lemma structFactorPos_apply (ε₁ ε₂ ε₃ w z : R) :
    structFactorPos ε₁ ε₂ ε₃ w z = (z - w + ε₁) * (z - w + ε₂) * (z - w + ε₃) := by rfl

/-- Cleared denominator factor $\prod_{c=1}^3 (z - w - \epsilon_c)$. -/
def structFactorNeg (ε₁ ε₂ ε₃ w z : R) : R :=
  (z - w - ε₁) * (z - w - ε₂) * (z - w - ε₃)

@[simp] lemma structFactorNeg_apply (ε₁ ε₂ ε₃ w z : R) :
    structFactorNeg ε₁ ε₂ ε₃ w z = (z - w - ε₁) * (z - w - ε₂) * (z - w - ε₃) := by rfl

/-- Antisymmetry $P_+(z, w) = -P_-(w, z)$ exchanging numerator and denominator factors. -/
theorem structFactorPos_swap (ε₁ ε₂ ε₃ w z : R) :
    structFactorPos ε₁ ε₂ ε₃ z w = -structFactorNeg ε₁ ε₂ ε₃ w z := by
  simp only [structFactorPos_apply, structFactorNeg_apply]; ring

/-- Pointwise rational structure function
$\varphi(z) = \prod_{c=1}^3 (z + \epsilon_c) / \prod_{c=1}^3 (z - \epsilon_c)$ over a field. -/
def structFunEval {K : Type*} [Field K] (ε₁ ε₂ ε₃ z : K) : K :=
  ((z + ε₁) * (z + ε₂) * (z + ε₃)) / ((z - ε₁) * (z - ε₂) * (z - ε₃))

@[simp] lemma structFunEval_apply {K : Type*} [Field K] (ε₁ ε₂ ε₃ z : K) :
    structFunEval ε₁ ε₂ ε₃ z =
      ((z + ε₁) * (z + ε₂) * (z + ε₃)) / ((z - ε₁) * (z - ε₂) * (z - ε₃)) := by rfl

/-- Reflection (associativity) identity $\varphi(z)\varphi(-z) = 1$ away from zeros and poles. -/
theorem structFunEval_mul_neg {K : Type*} [Field K] {ε₁ ε₂ ε₃ z : K}
    (hp1 : z + ε₁ ≠ 0) (hp2 : z + ε₂ ≠ 0) (hp3 : z + ε₃ ≠ 0)
    (hm1 : z - ε₁ ≠ 0) (hm2 : z - ε₂ ≠ 0) (hm3 : z - ε₃ ≠ 0) :
    structFunEval ε₁ ε₂ ε₃ z * structFunEval ε₁ ε₂ ε₃ (-z) = 1 := by
  have hp : (z + ε₁) * (z + ε₂) * (z + ε₃) ≠ 0 := mul_ne_zero (mul_ne_zero hp1 hp2) hp3
  have hm : (z - ε₁) * (z - ε₂) * (z - ε₃) ≠ 0 := mul_ne_zero (mul_ne_zero hm1 hm2) hm3
  have hneg_p : (-z + ε₁) * (-z + ε₂) * (-z + ε₃) = -((z - ε₁) * (z - ε₂) * (z - ε₃)) := by ring
  have hneg_m : (-z - ε₁) * (-z - ε₂) * (-z - ε₃) = -((z + ε₁) * (z + ε₂) * (z + ε₃)) := by ring
  rw [structFunEval_apply, structFunEval_apply, hneg_p, hneg_m, neg_div_neg_eq]
  field_simp [hp, hm]

/-- Scale invariance $\varphi_{\gamma \epsilon}(\gamma z) = \varphi_\epsilon(z)$ for
$\gamma \neq 0$. -/
theorem structFunEval_scale {K : Type*} [Field K] {γ : K} (hγ : γ ≠ 0) (ε₁ ε₂ ε₃ z : K) :
    structFunEval (γ * ε₁) (γ * ε₂) (γ * ε₃) (γ * z) = structFunEval ε₁ ε₂ ε₃ z := by
  have hnum : (γ * z + γ * ε₁) * (γ * z + γ * ε₂) * (γ * z + γ * ε₃) =
      γ ^ 3 * ((z + ε₁) * (z + ε₂) * (z + ε₃)) := by ring
  have hden : (γ * z - γ * ε₁) * (γ * z - γ * ε₂) * (γ * z - γ * ε₃) =
      γ ^ 3 * ((z - ε₁) * (z - ε₂) * (z - ε₃)) := by ring
  rw [structFunEval_apply, structFunEval_apply, hnum, hden,
    mul_div_mul_left _ _ (pow_ne_zero 3 hγ)]

/-- Central charge expression $c(\psi_0) = -\sigma_2 \psi_0 - \sigma_3^2 \psi_0^3$ in any
`R`-algebra `A`. -/
def centralChargeElem {A : Type*} [Ring A] [Algebra R A] (σ₂ σ₃ : R) (ψ₀ : A) : A :=
  -(σ₂ • ψ₀) - (σ₃ ^ 2) • ψ₀ ^ 3

lemma centralChargeElem_def {A : Type*} [Ring A] [Algebra R A] (σ₂ σ₃ : R) (ψ₀ : A) :
    centralChargeElem σ₂ σ₃ ψ₀ = -(σ₂ • ψ₀) - (σ₃ ^ 2) • ψ₀ ^ 3 := by rfl

/-- Product factorization
$c(\psi_0) = 1 - (1 + \epsilon_2 \epsilon_3 \psi_0)(1 + \epsilon_1 \epsilon_3 \psi_0)
(1 + \epsilon_1 \epsilon_2 \psi_0)$ when $\epsilon_1 + \epsilon_2 + \epsilon_3 = 0$. -/
theorem centralChargeElem_eq_one_sub_prod {A : Type*} [Ring A] [Algebra R A]
    {ε₁ ε₂ ε₃ : R} (hσ : sigmaOne ε₁ ε₂ ε₃ = 0) (ψ₀ : A) :
    centralChargeElem (sigmaTwo ε₁ ε₂ ε₃) (sigmaThree ε₁ ε₂ ε₃) ψ₀ =
      1 - ((ε₂ * ε₃) • ψ₀ + 1) * ((ε₁ * ε₃) • ψ₀ + 1) * ((ε₁ * ε₂) • ψ₀ + 1) := by
  have hpoly :
      -(Polynomial.C (sigmaTwo ε₁ ε₂ ε₃) * Polynomial.X) -
          Polynomial.C (sigmaThree ε₁ ε₂ ε₃ ^ 2) * Polynomial.X ^ 3 =
        (1 : Polynomial R) -
          (Polynomial.C (ε₂ * ε₃) * Polynomial.X + 1) *
            (Polynomial.C (ε₁ * ε₃) * Polynomial.X + 1) *
            (Polynomial.C (ε₁ * ε₂) * Polynomial.X + 1) := by
    have hC : Polynomial.C ε₁ + Polynomial.C ε₂ + Polynomial.C ε₃ = 0 := by
      rw [← map_add, ← map_add, ← sigmaOne_def, hσ, map_zero]
    rw [sigmaTwo_def, sigmaThree_def]
    simp only [map_add, map_mul, map_pow]
    linear_combination
      Polynomial.C ε₁ * Polynomial.C ε₂ * Polynomial.C ε₃ * Polynomial.X ^ 2 * hC
  simpa [centralChargeElem_def, Algebra.smul_def] using congrArg (Polynomial.aeval ψ₀) hpoly

end StructureFunctions

/-! ### 2. Tsymbaliuk Mode Presentation and Universal Property -/

section Presentation

/-- Generator index set of $Y_{\epsilon_1, \epsilon_2, \epsilon_3}(\widehat{\mathfrak{gl}}_1)$:
modes $\mathsf{e}_n, \mathsf{f}_n, \psi_n$ ($n \in \mathbb{N}$). -/
inductive Gen : Type
  | E : ℕ → Gen
  | F : ℕ → Gen
  | Psi : ℕ → Gen
  deriving DecidableEq

/-- Anticommutator $\{x, y\} = xy + yx$ in an associative ring. -/
def anticomm {A : Type*} [Ring A] (x y : A) : A := x * y + y * x

@[simp] lemma anticomm_apply {A : Type*} [Ring A] (x y : A) :
    anticomm x y = x * y + y * x := by rfl

lemma map_anticomm {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) (x y : A) : φ (anticomm x y) = anticomm (φ x) (φ y) := by
  simp [anticomm_apply]

/-- Third-order finite-difference commutator operator appearing in the quadratic-cubic mode
relations of $Y_{\epsilon_1, \epsilon_2, \epsilon_3}(\widehat{\mathfrak{gl}}_1)$:
$[x_{m+3}, y_n] - 3[x_{m+2}, y_{n+1}] + 3[x_{m+1}, y_{n+2}] - [x_m, y_{n+3}]
+ \sigma_2 ([x_{m+1}, y_n] - [x_m, y_{n+1}])$. -/
def cubicShiftBracket {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (σ₂ : R) (x y : ℕ → A) (m n : ℕ) : A :=
  ⁅x (m + 3), y n⁆ - (3 : ℤ) • ⁅x (m + 2), y (n + 1)⁆ +
    (3 : ℤ) • ⁅x (m + 1), y (n + 2)⁆ - ⁅x m, y (n + 3)⁆ +
    σ₂ • (⁅x (m + 1), y n⁆ - ⁅x m, y (n + 1)⁆)

lemma cubicShiftBracket_def {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (σ₂ : R) (x y : ℕ → A) (m n : ℕ) :
    cubicShiftBracket σ₂ x y m n =
      ⁅x (m + 3), y n⁆ - (3 : ℤ) • ⁅x (m + 2), y (n + 1)⁆ +
        (3 : ℤ) • ⁅x (m + 1), y (n + 2)⁆ - ⁅x m, y (n + 3)⁆ +
        σ₂ • (⁅x (m + 1), y n⁆ - ⁅x m, y (n + 1)⁆) := by rfl

lemma map_cubicShiftBracket {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (φ : A →ₐ[R] B) (σ₂ : R) (x y : ℕ → A) (m n : ℕ) :
    φ (cubicShiftBracket σ₂ x y m n) = cubicShiftBracket σ₂ (φ ∘ x) (φ ∘ y) m n := by
  simp only [cubicShiftBracket_def, Ring.lie_def, map_add, map_sub, map_zsmul, map_smul, map_mul,
    Function.comp_apply]

/-- Six-term symmetric cubic Serre expression
$\sum_{\pi \in S_3} [x_{m_{\pi(1)}}, [x_{m_{\pi(2)}}, x_{m_{\pi(3)} + 1}]]$. -/
def serreSum {A : Type*} [Ring A] (x : ℕ → A) (m₁ m₂ m₃ : ℕ) : A :=
  ⁅x m₁, ⁅x m₂, x (m₃ + 1)⁆⁆ + ⁅x m₁, ⁅x m₃, x (m₂ + 1)⁆⁆ +
  ⁅x m₂, ⁅x m₁, x (m₃ + 1)⁆⁆ + ⁅x m₂, ⁅x m₃, x (m₁ + 1)⁆⁆ +
  ⁅x m₃, ⁅x m₁, x (m₂ + 1)⁆⁆ + ⁅x m₃, ⁅x m₂, x (m₁ + 1)⁆⁆

lemma serreSum_def {A : Type*} [Ring A] (x : ℕ → A) (m₁ m₂ m₃ : ℕ) :
    serreSum x m₁ m₂ m₃ =
      ⁅x m₁, ⁅x m₂, x (m₃ + 1)⁆⁆ + ⁅x m₁, ⁅x m₃, x (m₂ + 1)⁆⁆ +
      ⁅x m₂, ⁅x m₁, x (m₃ + 1)⁆⁆ + ⁅x m₂, ⁅x m₃, x (m₁ + 1)⁆⁆ +
      ⁅x m₃, ⁅x m₁, x (m₂ + 1)⁆⁆ + ⁅x m₃, ⁅x m₂, x (m₁ + 1)⁆⁆ := by rfl

lemma map_serreSum {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    (φ : F) (x : ℕ → A) (m₁ m₂ m₃ : ℕ) :
    φ (serreSum x m₁ m₂ m₃) = serreSum (φ ∘ x) m₁ m₂ m₃ := by
  simp only [serreSum_def, Ring.lie_def, map_add, map_sub, map_mul, Function.comp_apply]

/-- Predicate asserting that mode sequences `(e, f, psi)` in an `R`-algebra `A` satisfy all
defining Tsymbaliuk mode, boundary, and cubic Serre relations of
$Y_{\epsilon_1, \epsilon_2, \epsilon_3}(\widehat{\mathfrak{gl}}_1)$ with parameters `σ₂, σ₃`. -/
structure IsRealization {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (σ₂ σ₃ : R) (e f psi : ℕ → A) : Prop where
  psi_comm : ∀ m n : ℕ, psi m * psi n = psi n * psi m
  e_e : ∀ m n : ℕ, cubicShiftBracket σ₂ e e m n = σ₃ • anticomm (e m) (e n)
  f_f : ∀ m n : ℕ, cubicShiftBracket σ₂ f f m n = -(σ₃ • anticomm (f m) (f n))
  e_f : ∀ m n : ℕ, ⁅e m, f n⁆ = psi (m + n)
  psi_e : ∀ m n : ℕ, cubicShiftBracket σ₂ psi e m n = σ₃ • anticomm (psi m) (e n)
  psi_f : ∀ m n : ℕ, cubicShiftBracket σ₂ psi f m n = -(σ₃ • anticomm (psi m) (f n))
  psi_zero_e : ∀ m : ℕ, ⁅psi 0, e m⁆ = 0
  psi_one_e : ∀ m : ℕ, ⁅psi 1, e m⁆ = 0
  psi_two_e : ∀ m : ℕ, ⁅psi 2, e m⁆ = (2 : ℤ) • e m
  psi_zero_f : ∀ m : ℕ, ⁅psi 0, f m⁆ = 0
  psi_one_f : ∀ m : ℕ, ⁅psi 1, f m⁆ = 0
  psi_two_f : ∀ m : ℕ, ⁅psi 2, f m⁆ = -((2 : ℤ) • f m)
  serre_e : ∀ m₁ m₂ m₃ : ℕ, serreSum e m₁ m₂ m₃ = 0
  serre_f : ∀ m₁ m₂ m₃ : ℕ, serreSum f m₁ m₂ m₃ = 0

namespace IsRealization

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable {σ₂ σ₃ : R} {e f psi : ℕ → A}

/-- Any `R`-algebra homomorphism preserves `IsRealization`. -/
theorem map (h : IsRealization σ₂ σ₃ e f psi) (φ : A →ₐ[R] B) :
    IsRealization σ₂ σ₃ (φ ∘ e) (φ ∘ f) (φ ∘ psi) where
  psi_comm m n := by simp [← map_mul, h.psi_comm m n]
  e_e m n := by
    simpa only [map_cubicShiftBracket, map_smul, map_anticomm, Function.comp_apply] using
      congrArg φ (h.e_e m n)
  f_f m n := by
    simpa only [map_cubicShiftBracket, map_neg, map_smul, map_anticomm, Function.comp_apply] using
      congrArg φ (h.f_f m n)
  e_f m n := by
    simpa only [Ring.lie_def, map_sub, map_mul, Function.comp_apply] using congrArg φ (h.e_f m n)
  psi_e m n := by
    simpa only [map_cubicShiftBracket, map_smul, map_anticomm, Function.comp_apply] using
      congrArg φ (h.psi_e m n)
  psi_f m n := by
    simpa only [map_cubicShiftBracket, map_neg, map_smul, map_anticomm, Function.comp_apply] using
      congrArg φ (h.psi_f m n)
  psi_zero_e m := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_zero, Function.comp_apply] using
      congrArg φ (h.psi_zero_e m)
  psi_one_e m := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_zero, Function.comp_apply] using
      congrArg φ (h.psi_one_e m)
  psi_two_e m := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_zsmul, map_ofNat, Function.comp_apply] using
      congrArg φ (h.psi_two_e m)
  psi_zero_f m := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_zero, Function.comp_apply] using
      congrArg φ (h.psi_zero_f m)
  psi_one_f m := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_zero, Function.comp_apply] using
      congrArg φ (h.psi_one_f m)
  psi_two_f m := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_neg, map_zsmul, map_ofNat,
      Function.comp_apply] using congrArg φ (h.psi_two_f m)
  serre_e m₁ m₂ m₃ := by
    simpa only [map_serreSum, map_zero] using congrArg φ (h.serre_e m₁ m₂ m₃)
  serre_f m₁ m₂ m₃ := by
    simpa only [map_serreSum, map_zero] using congrArg φ (h.serre_f m₁ m₂ m₃)

/-- Trivial (counit) realization `e = 0, f = 0, psi = 0` in `A`. -/
theorem zero : IsRealization (R := R) (A := A) σ₂ σ₃ 0 0 0 where
  psi_comm _ _ := rfl
  e_e _ _ := by simp [cubicShiftBracket_def, Ring.lie_def, anticomm_apply]
  f_f _ _ := by simp [cubicShiftBracket_def, Ring.lie_def, anticomm_apply]
  e_f _ _ := by simp [Ring.lie_def]
  psi_e _ _ := by simp [cubicShiftBracket_def, Ring.lie_def, anticomm_apply]
  psi_f _ _ := by simp [cubicShiftBracket_def, Ring.lie_def, anticomm_apply]
  psi_zero_e _ := by simp [Ring.lie_def]
  psi_one_e _ := by simp [Ring.lie_def]
  psi_two_e _ := by simp [Ring.lie_def]
  psi_zero_f _ := by simp [Ring.lie_def]
  psi_one_f _ := by simp [Ring.lie_def]
  psi_two_f _ := by simp [Ring.lie_def]
  serre_e _ _ _ := by simp [serreSum_def, Ring.lie_def]
  serre_f _ _ _ := by simp [serreSum_def, Ring.lie_def]

lemma lie_psi_psi (h : IsRealization σ₂ σ₃ e f psi) (m n : ℕ) : ⁅psi m, psi n⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]; exact h.psi_comm m n

lemma psi_zero_comm_e (h : IsRealization σ₂ σ₃ e f psi) (m : ℕ) :
    psi 0 * e m = e m * psi 0 := sub_eq_zero.mp (by simpa [Ring.lie_def] using h.psi_zero_e m)

lemma psi_zero_comm_f (h : IsRealization σ₂ σ₃ e f psi) (m : ℕ) :
    psi 0 * f m = f m * psi 0 := sub_eq_zero.mp (by simpa [Ring.lie_def] using h.psi_zero_f m)

lemma psi_one_comm_e (h : IsRealization σ₂ σ₃ e f psi) (m : ℕ) :
    psi 1 * e m = e m * psi 1 := sub_eq_zero.mp (by simpa [Ring.lie_def] using h.psi_one_e m)

lemma psi_one_comm_f (h : IsRealization σ₂ σ₃ e f psi) (m : ℕ) :
    psi 1 * f m = f m * psi 1 := sub_eq_zero.mp (by simpa [Ring.lie_def] using h.psi_one_f m)

/-- Derived Cartan bracket $[\psi_3, \mathsf{e}_n] = 6\mathsf{e}_{n+1} + 2\sigma_3 \psi_0
\mathsf{e}_n$. -/
theorem psi_three_e (h : IsRealization σ₂ σ₃ e f psi) (n : ℕ) :
    ⁅psi 3, e n⁆ = (6 : ℤ) • e (n + 1) + (2 : ℤ) • (σ₃ • (psi 0 * e n)) := by
  have hrel := h.psi_e 0 n
  rw [cubicShiftBracket_def] at hrel
  simp only [Nat.zero_add, h.psi_two_e (n + 1), h.psi_one_e (n + 2), h.psi_zero_e (n + 3),
    h.psi_one_e n, h.psi_zero_e (n + 1), sub_zero, smul_zero, add_zero, anticomm_apply,
    ← h.psi_zero_comm_e n] at hrel
  have htwo : σ₃ • (psi 0 * e n + psi 0 * e n) = (2 : ℤ) • (σ₃ • (psi 0 * e n)) := by
    rw [smul_add, two_zsmul]
  have hsix : (3 : ℤ) • ((2 : ℤ) • e (n + 1)) = (6 : ℤ) • e (n + 1) := by rw [smul_smul]; norm_num
  rw [hsix, htwo] at hrel
  exact eq_add_of_sub_eq' (by simpa [add_comm] using hrel)

/-- Derived Cartan bracket $[\psi_3, \mathsf{f}_n] = -6\mathsf{f}_{n+1} - 2\sigma_3 \psi_0
\mathsf{f}_n$. -/
theorem psi_three_f (h : IsRealization σ₂ σ₃ e f psi) (n : ℕ) :
    ⁅psi 3, f n⁆ = -((6 : ℤ) • f (n + 1)) - (2 : ℤ) • (σ₃ • (psi 0 * f n)) := by
  have hrel := h.psi_f 0 n
  rw [cubicShiftBracket_def] at hrel
  simp only [Nat.zero_add, h.psi_two_f (n + 1), h.psi_one_f (n + 2), h.psi_zero_f (n + 3),
    h.psi_one_f n, h.psi_zero_f (n + 1), sub_zero, smul_zero, add_zero, anticomm_apply,
    ← h.psi_zero_comm_f n] at hrel
  have htwo : -(σ₃ • (psi 0 * f n + psi 0 * f n)) = -((2 : ℤ) • (σ₃ • (psi 0 * f n))) := by
    rw [smul_add, two_zsmul]
  have hsix : (3 : ℤ) • -((2 : ℤ) • f (n + 1)) = -((6 : ℤ) • f (n + 1)) := by
    rw [smul_neg, smul_smul]; norm_num
  rw [hsix, htwo, sub_neg_eq_add] at hrel
  calc ⁅psi 3, f n⁆
      = (⁅psi 3, f n⁆ + (6 : ℤ) • f (n + 1)) - (6 : ℤ) • f (n + 1) := by abel
    _ = -((6 : ℤ) • f (n + 1)) - (2 : ℤ) • (σ₃ • (psi 0 * f n)) := by rw [hrel]; abel

/-- Derived degree-4 Cartan bracket
$[\psi_4, \mathsf{e}_0] = 12\mathsf{e}_2 + 6\sigma_3 \psi_0 \mathsf{e}_1
- 2\sigma_2 \mathsf{e}_0 + 2\sigma_3 \psi_1 \mathsf{e}_0$. -/
theorem psi_four_e_zero (h : IsRealization σ₂ σ₃ e f psi) :
    ⁅psi 4, e 0⁆ =
      (12 : ℤ) • e 2 + (6 : ℤ) • (σ₃ • (psi 0 * e 1)) - (2 : ℤ) • (σ₂ • e 0) +
        (2 : ℤ) • (σ₃ • (psi 1 * e 0)) := by
  have hrel := h.psi_e 1 0
  rw [cubicShiftBracket_def] at hrel
  simp only [Nat.reduceAdd, h.psi_three_e 1, h.psi_two_e 2, h.psi_one_e 3, h.psi_two_e 0,
    h.psi_one_e 1, sub_zero, anticomm_apply, ← h.psi_one_comm_e 0] at hrel
  have hrhs : σ₃ • (psi 1 * e 0 + psi 1 * e 0) = (2 : ℤ) • (σ₃ • (psi 1 * e 0)) := by
    rw [smul_add, two_zsmul]
  have h3a : (3 : ℤ) • ((6 : ℤ) • e 2 + (2 : ℤ) • (σ₃ • (psi 0 * e 1))) =
      (18 : ℤ) • e 2 + (6 : ℤ) • (σ₃ • (psi 0 * e 1)) := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  have h3b : (3 : ℤ) • ((2 : ℤ) • e 2) = (6 : ℤ) • e 2 := by rw [smul_smul]; norm_num
  have hsig : σ₂ • ((2 : ℤ) • e 0) = (2 : ℤ) • (σ₂ • e 0) := smul_comm σ₂ (2 : ℤ) (e 0)
  rw [h3a, h3b, hsig, hrhs] at hrel
  calc ⁅psi 4, e 0⁆
      = (⁅psi 4, e 0⁆ - ((18 : ℤ) • e 2 + (6 : ℤ) • (σ₃ • (psi 0 * e 1))) + (6 : ℤ) • e 2 +
          (2 : ℤ) • (σ₂ • e 0)) +
        ((12 : ℤ) • e 2 + (6 : ℤ) • (σ₃ • (psi 0 * e 1)) - (2 : ℤ) • (σ₂ • e 0)) := by
          abel_nf
    _ = (12 : ℤ) • e 2 + (6 : ℤ) • (σ₃ • (psi 0 * e 1)) - (2 : ℤ) • (σ₂ • e 0) +
          (2 : ℤ) • (σ₃ • (psi 1 * e 0)) := by rw [hrel]; abel

/-! #### Heisenberg and Virasoro Low-Mode Realization (`ℚ`-Algebras) -/

private lemma mul_zsmul_right (m : ℤ) (x y : A) : x * (m • y) = m • (x * y) := by
  calc x * (m • y) = (x * (m : A)) * y := by rw [zsmul_eq_mul, mul_assoc]
    _ = ((m : A) * x) * y := by rw [(Int.cast_commute m x).eq]
    _ = m • (x * y) := by rw [mul_assoc, ← zsmul_eq_mul]

private lemma zsmul_mul_left (m : ℤ) (x y : A) : (m • x) * y = m • (x * y) := by
  rw [zsmul_eq_mul, mul_assoc, ← zsmul_eq_mul]

private lemma lie_neg_left (x y : A) : ⁅-x, y⁆ = -⁅x, y⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_neg_right (x y : A) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_swap (x y : A) : ⁅x, y⁆ = -⁅y, x⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_add_left (x y z : A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_add_right (x y z : A) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_sub_right (x y z : A) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_jacobi_right (x y z : A) : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_smul_right {S : Type*} [CommRing S] [Algebra S A] (s : S) (x y : A) :
    ⁅x, s • y⁆ = s • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

private lemma lie_smul_left {S : Type*} [CommRing S] [Algebra S A] (s : S) (x y : A) :
    ⁅s • x, y⁆ = s • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma lie_zsmul_right (m : ℤ) (x y : A) : ⁅x, m • y⁆ = m • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_zsmul_right, zsmul_mul_left, zsmul_sub]

private lemma lie_neg_f_lie_e (h : IsRealization σ₂ σ₃ e f psi) (j k : ℕ) :
    ⁅-f j, ⁅e k, e 0⁆⁆ = ⁅psi (k + j), e 0⁆ + ⁅e k, psi j⁆ := by
  have hfk (m : ℕ) : ⁅-f j, e m⁆ = psi (m + j) := by
    rw [lie_neg_left, ← lie_swap (e m) (f j), h.e_f m j]
  rw [lie_jacobi_right, hfk k, hfk 0, Nat.zero_add]

private lemma psi_zero_comm_lie_e (h : IsRealization σ₂ σ₃ e f psi) (k m : ℕ) :
    psi 0 * ⁅e k, e m⁆ = ⁅e k, e m⁆ * psi 0 := by
  have h1 : psi 0 * (e k * e m) = (e k * e m) * psi 0 :=
    (Commute.mul_right (h.psi_zero_comm_e k) (h.psi_zero_comm_e m)).eq
  have h2 : psi 0 * (e m * e k) = (e m * e k) * psi 0 :=
    (Commute.mul_right (h.psi_zero_comm_e m) (h.psi_zero_comm_e k)).eq
  rw [Ring.lie_def, mul_sub, sub_mul, h1, h2]

private lemma lie_comm_left {z x y : A} (hz : z * x = x * z) :
    ⁅x, z * y⁆ = z * ⁅x, y⁆ := by
  calc ⁅x, z * y⁆ = (x * z) * y - z * (y * x) := by simp only [Ring.lie_def]; noncomm_ring
    _ = z * ⁅x, y⁆ := by rw [← hz, Ring.lie_def]; noncomm_ring

/-- Heisenberg commutator $[\mathsf{J}_1, \mathsf{J}_{-1}] = [-\mathsf{f}_0, \mathsf{e}_0] =
\psi_0$. -/
theorem lie_heisenbergOne_negOne (h : IsRealization σ₂ σ₃ e f psi) :
    ⁅-f 0, e 0⁆ = psi 0 := by
  rw [lie_neg_left, ← lie_swap (e 0) (f 0), h.e_f 0 0]

section VirasoroModes

variable [Algebra ℚ A]

/-- Rescaled Virasoro mode $\mathsf{L}_0 = \frac{1}{2}\psi_2$. -/
def virasoroZero (_h : IsRealization σ₂ σ₃ e f psi) : A := (1 / 2 : ℚ) • psi 2

/-- Virasoro mode $\mathsf{L}_{-2} = \frac{1}{2}[\mathsf{e}_2, \mathsf{e}_0]
- \frac{\sigma_3}{2}\psi_0 [\mathsf{e}_1, \mathsf{e}_0]$. -/
def virasoroNegTwo (_h : IsRealization σ₂ σ₃ e f psi) : A :=
  (1 / 2 : ℚ) • ⁅e 2, e 0⁆ - (1 / 2 : ℚ) • (σ₃ • (psi 0 * ⁅e 1, e 0⁆))

/-- Virasoro mode $\mathsf{L}_2 = -\frac{1}{2}[\mathsf{f}_2, \mathsf{f}_0]
+ \frac{\sigma_3}{2}\psi_0 [\mathsf{f}_1, \mathsf{f}_0]$. -/
def virasoroTwo (_h : IsRealization σ₂ σ₃ e f psi) : A :=
  -((1 / 2 : ℚ) • ⁅f 2, f 0⁆) + (1 / 2 : ℚ) • (σ₃ • (psi 0 * ⁅f 1, f 0⁆))

/-- Mixed Virasoro--Heisenberg commutator $[\mathsf{L}_{-2}, \mathsf{J}_1] =
[\mathsf{L}_{-2}, -\mathsf{f}_0] = -\mathsf{e}_0 = -\mathsf{J}_{-1}$. -/
theorem lie_virasoroNegTwo_heisenbergOne (h : IsRealization σ₂ σ₃ e f psi) :
    ⁅h.virasoroNegTwo, -f 0⁆ = -e 0 := by
  have h1 : ⁅-f 0, ⁅e 2, e 0⁆⁆ = (2 : ℤ) • e 0 := by
    rw [lie_neg_f_lie_e h 0 2, Nat.add_zero, h.psi_two_e 0]
    have hc : ⁅e 2, psi 0⁆ = 0 := by rw [lie_swap (e 2) (psi 0), h.psi_zero_e 2, neg_zero]
    rw [hc, add_zero]
  have h2 : ⁅-f 0, ⁅e 1, e 0⁆⁆ = 0 := by
    rw [lie_neg_f_lie_e h 0 1, Nat.add_zero, h.psi_one_e 0]
    have hc0 : ⁅e 1, psi 0⁆ = 0 := by rw [lie_swap (e 1) (psi 0), h.psi_zero_e 1, neg_zero]
    rw [hc0, add_zero]
  have hp0 : psi 0 * (-f 0) = (-f 0) * psi 0 := by simp [h.psi_zero_comm_f 0]
  rw [lie_swap h.virasoroNegTwo (-f 0), virasoroNegTwo, lie_sub_right, lie_smul_right,
    lie_smul_right, lie_smul_right, lie_comm_left hp0, h1, h2, mul_zero, smul_zero, smul_zero,
    sub_zero]
  have hhalf : (1 / 2 : ℚ) • ((2 : ℤ) • e 0) = e 0 := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
  rw [hhalf]

/-- Virasoro commutator $[\mathsf{L}_1, \mathsf{L}_{-2}] = 3\mathsf{L}_{-1} = 3\mathsf{e}_1$. -/
theorem lie_virasoroOne_virasoroNegTwo (h : IsRealization σ₂ σ₃ e f psi) :
    ⁅-f 1, h.virasoroNegTwo⁆ = (3 : ℤ) • e 1 := by
  have hc1 (k : ℕ) : ⁅e k, psi 1⁆ = 0 := by
    rw [lie_swap (e k) (psi 1), h.psi_one_e k, neg_zero]
  have h1 : ⁅-f 1, ⁅e 2, e 0⁆⁆ = (6 : ℤ) • e 1 + (2 : ℤ) • (σ₃ • (psi 0 * e 0)) := by
    rw [lie_neg_f_lie_e h 1 2, hc1 2, add_zero]; exact h.psi_three_e 0
  have h2 : ⁅-f 1, ⁅e 1, e 0⁆⁆ = (2 : ℤ) • e 0 := by
    rw [lie_neg_f_lie_e h 1 1, hc1 1, add_zero]; exact h.psi_two_e 0
  have hp0 : psi 0 * (-f 1) = (-f 1) * psi 0 := by simp [h.psi_zero_comm_f 1]
  rw [virasoroNegTwo, lie_sub_right, lie_smul_right, lie_smul_right, lie_smul_right,
    lie_comm_left hp0, h1, h2, smul_add, mul_zsmul_right, smul_comm σ₃ (2 : ℤ)]
  have h6 : (1 / 2 : ℚ) • ((6 : ℤ) • e 1) = (3 : ℤ) • e 1 := by
    rw [← Int.cast_smul_eq_zsmul ℚ (6 : ℤ), ← Int.cast_smul_eq_zsmul ℚ (3 : ℤ), smul_smul]
    norm_num
  have h2a : (1 / 2 : ℚ) • ((2 : ℤ) • (σ₃ • (psi 0 * e 0))) = σ₃ • (psi 0 * e 0) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
  rw [h6, h2a, add_sub_cancel_right]

/-- Central-charge Virasoro commutator
$[\mathsf{L}_2, \mathsf{L}_{-2}] = 4\mathsf{L}_0 + \frac{1}{2} c(\psi_0)$ where
$c(\psi_0) = -\sigma_2 \psi_0 - \sigma_3^2 \psi_0^3$. -/
theorem lie_virasoroTwo_virasoroNegTwo (h : IsRealization σ₂ σ₃ e f psi) :
    ⁅h.virasoroTwo, h.virasoroNegTwo⁆ =
      (4 : ℤ) • h.virasoroZero + (1 / 2 : ℚ) • centralChargeElem σ₂ σ₃ (psi 0) := by
  have hp0_neg2 : psi 0 * h.virasoroNegTwo = h.virasoroNegTwo * psi 0 := by
    have he2 := psi_zero_comm_lie_e h 2 0
    have he1 := psi_zero_comm_lie_e h 1 0
    rw [virasoroNegTwo, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, he2]
    congr 3
    calc psi 0 * (psi 0 * ⁅e 1, e 0⁆) = psi 0 * (⁅e 1, e 0⁆ * psi 0) := by rw [he1]
      _ = (psi 0 * ⁅e 1, e 0⁆) * psi 0 := by noncomm_ring
  have he_psi2 (k : ℕ) : ⁅e k, psi 2⁆ = -((2 : ℤ) • e k) := by
    rw [lie_swap (e k) (psi 2), h.psi_two_e k]
  have hf2_e2 : ⁅-f 2, ⁅e 2, e 0⁆⁆ =
      (10 : ℤ) • e 2 + (6 : ℤ) • (σ₃ • (psi 0 * e 1)) - (2 : ℤ) • (σ₂ • e 0) +
        (2 : ℤ) • (σ₃ • (psi 1 * e 0)) := by
    rw [lie_neg_f_lie_e h 2 2, h.psi_four_e_zero, he_psi2 2]
    abel_nf
  have hf2_e1 : ⁅-f 2, ⁅e 1, e 0⁆⁆ = (4 : ℤ) • e 1 + (2 : ℤ) • (σ₃ • (psi 0 * e 0)) := by
    rw [lie_neg_f_lie_e h 2 1, h.psi_three_e 0, he_psi2 1]
    abel_nf
  have hp0_f2 : psi 0 * (-f 2) = (-f 2) * psi 0 := by simp [h.psi_zero_comm_f 2]
  have hf2_neg2 : ⁅-f 2, h.virasoroNegTwo⁆ =
      (5 : ℤ) • e 2 + σ₃ • (psi 0 * e 1) - σ₂ • e 0 + σ₃ • (psi 1 * e 0) -
        (σ₃ ^ 2) • (psi 0 ^ 2 * e 0) := by
    rw [virasoroNegTwo, lie_sub_right, lie_smul_right, lie_smul_right, lie_smul_right,
      lie_comm_left hp0_f2, hf2_e2, hf2_e1, mul_add, mul_zsmul_right, mul_zsmul_right,
      Algebra.mul_smul_comm, ← mul_assoc (psi 0), ← pow_two, smul_add σ₃,
      smul_comm σ₃ (4 : ℤ), smul_comm σ₃ (2 : ℤ), smul_smul σ₃ σ₃, ← pow_two]
    simp only [smul_add, smul_sub, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    norm_num
    have h32 : (3 : ℚ) • (σ₃ • (psi 0 * e 1)) =
        (2 : ℚ) • (σ₃ • (psi 0 * e 1)) + σ₃ • (psi 0 * e 1) := by
      rw [show (3 : ℚ) = 2 + 1 by norm_num, add_smul, one_smul]
    rw [h32]
    abel
  have hf0_neg2 : ⁅f 0, h.virasoroNegTwo⁆ = -e 0 := by
    calc ⁅f 0, h.virasoroNegTwo⁆ = -⁅-f 0, h.virasoroNegTwo⁆ := by rw [lie_neg_left, neg_neg]
      _ = ⁅h.virasoroNegTwo, -f 0⁆ := (lie_swap h.virasoroNegTwo (-f 0)).symm
      _ = -e 0 := h.lie_virasoroNegTwo_heisenbergOne
  have hf1_neg2 : ⁅f 1, h.virasoroNegTwo⁆ = -((3 : ℤ) • e 1) := by
    calc ⁅f 1, h.virasoroNegTwo⁆ = -⁅-f 1, h.virasoroNegTwo⁆ := by rw [lie_neg_left, neg_neg]
      _ = -((3 : ℤ) • e 1) := by rw [h.lie_virasoroOne_virasoroNegTwo]
  have hjac (a : ℕ) : ⁅⁅f a, f 0⁆, h.virasoroNegTwo⁆ =
      ⁅f a, ⁅f 0, h.virasoroNegTwo⁆⁆ - ⁅f 0, ⁅f a, h.virasoroNegTwo⁆⁆ := by
    simp only [Ring.lie_def]; noncomm_ring
  have h_f1f0 : ⁅⁅f 1, f 0⁆, h.virasoroNegTwo⁆ = -((2 : ℤ) • psi 1) := by
    rw [hjac 1, hf0_neg2, hf1_neg2, lie_neg_right, lie_neg_right, lie_zsmul_right,
      lie_swap (f 1) (e 0), lie_swap (f 0) (e 1), h.e_f 0 1, h.e_f 1 0, neg_neg, smul_neg, neg_neg]
    abel_nf
  have hf0_e (k : ℕ) : ⁅f 0, e k⁆ = -psi k := by
    rw [lie_swap (f 0) (e k), h.e_f k 0, Nat.add_zero]
  have h_f2f0 : ⁅⁅f 2, f 0⁆, h.virasoroNegTwo⁆ =
      -((4 : ℤ) • psi 2) - (2 : ℤ) • (σ₃ • (psi 0 * psi 1)) + σ₂ • psi 0 +
        (σ₃ ^ 2) • psi 0 ^ 3 := by
    rw [hjac 2, hf0_neg2, lie_neg_right, lie_swap (f 2) (e 0), h.e_f 0 2, neg_neg]
    have hf2p : ⁅f 2, h.virasoroNegTwo⁆ = -⁅-f 2, h.virasoroNegTwo⁆ := by
      rw [lie_neg_left, neg_neg]
    have hp0_c : psi 0 * f 0 = f 0 * psi 0 := h.psi_zero_comm_f 0
    have hp1_c : psi 1 * f 0 = f 0 * psi 1 := h.psi_one_comm_f 0
    have hp02_c : psi 0 ^ 2 * f 0 = f 0 * psi 0 ^ 2 := Commute.pow_left hp0_c 2
    rw [hf2p, lie_neg_right, sub_neg_eq_add, hf2_neg2, lie_sub_right, lie_add_right, lie_sub_right,
      lie_add_right, lie_zsmul_right, lie_smul_right, lie_smul_right, lie_smul_right,
      lie_smul_right, lie_comm_left hp0_c, lie_comm_left hp1_c, lie_comm_left hp02_c,
      hf0_e 2, hf0_e 1, hf0_e 0, mul_neg, mul_neg, mul_neg, smul_neg, smul_neg, smul_neg,
      smul_neg, smul_neg, h.psi_comm 1 0, ← pow_succ, Nat.zero_add]
    abel_nf
  have hp0_mul_lie {u : A} : ⁅psi 0 * u, h.virasoroNegTwo⁆ = psi 0 * ⁅u, h.virasoroNegTwo⁆ := by
    calc ⁅psi 0 * u, h.virasoroNegTwo⁆
        = psi 0 * (u * h.virasoroNegTwo) - (h.virasoroNegTwo * psi 0) * u := by
          simp only [Ring.lie_def]; noncomm_ring
      _ = psi 0 * ⁅u, h.virasoroNegTwo⁆ := by rw [← hp0_neg2, Ring.lie_def]; noncomm_ring
  rw [virasoroTwo, lie_add_left, lie_neg_left, lie_smul_left, lie_smul_left, lie_smul_left,
    hp0_mul_lie, h_f2f0, h_f1f0, virasoroZero, centralChargeElem_def, mul_neg, mul_zsmul_right,
    smul_neg, smul_comm σ₃ (2 : ℤ)]
  simp only [smul_add, smul_sub, smul_neg, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  norm_num
  abel

end VirasoroModes

end IsRealization

section RingQuotPresentation

/-- Defining Tsymbaliuk mode relations on `FreeAlgebra R Gen`. -/
inductive Rel (R : Type u) [CommRing R] (σ₂ σ₃ : R) :
    FreeAlgebra R Gen → FreeAlgebra R Gen → Prop
  | psi_comm (m n : ℕ) : Rel R σ₂ σ₃
      (FreeAlgebra.ι R (Gen.Psi m) * FreeAlgebra.ι R (Gen.Psi n))
      (FreeAlgebra.ι R (Gen.Psi n) * FreeAlgebra.ι R (Gen.Psi m))
  | e_e (m n : ℕ) : Rel R σ₂ σ₃
      (cubicShiftBracket σ₂ (FreeAlgebra.ι R ∘ Gen.E) (FreeAlgebra.ι R ∘ Gen.E) m n)
      (σ₃ • anticomm (FreeAlgebra.ι R (Gen.E m)) (FreeAlgebra.ι R (Gen.E n)))
  | f_f (m n : ℕ) : Rel R σ₂ σ₃
      (cubicShiftBracket σ₂ (FreeAlgebra.ι R ∘ Gen.F) (FreeAlgebra.ι R ∘ Gen.F) m n)
      (-(σ₃ • anticomm (FreeAlgebra.ι R (Gen.F m)) (FreeAlgebra.ι R (Gen.F n))))
  | e_f (m n : ℕ) : Rel R σ₂ σ₃
      ⁅FreeAlgebra.ι R (Gen.E m), FreeAlgebra.ι R (Gen.F n)⁆
      (FreeAlgebra.ι R (Gen.Psi (m + n)))
  | psi_e (m n : ℕ) : Rel R σ₂ σ₃
      (cubicShiftBracket σ₂ (FreeAlgebra.ι R ∘ Gen.Psi) (FreeAlgebra.ι R ∘ Gen.E) m n)
      (σ₃ • anticomm (FreeAlgebra.ι R (Gen.Psi m)) (FreeAlgebra.ι R (Gen.E n)))
  | psi_f (m n : ℕ) : Rel R σ₂ σ₃
      (cubicShiftBracket σ₂ (FreeAlgebra.ι R ∘ Gen.Psi) (FreeAlgebra.ι R ∘ Gen.F) m n)
      (-(σ₃ • anticomm (FreeAlgebra.ι R (Gen.Psi m)) (FreeAlgebra.ι R (Gen.F n))))
  | psi_zero_e (m : ℕ) : Rel R σ₂ σ₃
      ⁅FreeAlgebra.ι R (Gen.Psi 0), FreeAlgebra.ι R (Gen.E m)⁆ 0
  | psi_one_e (m : ℕ) : Rel R σ₂ σ₃
      ⁅FreeAlgebra.ι R (Gen.Psi 1), FreeAlgebra.ι R (Gen.E m)⁆ 0
  | psi_two_e (m : ℕ) : Rel R σ₂ σ₃
      ⁅FreeAlgebra.ι R (Gen.Psi 2), FreeAlgebra.ι R (Gen.E m)⁆
      ((2 : ℤ) • FreeAlgebra.ι R (Gen.E m))
  | psi_zero_f (m : ℕ) : Rel R σ₂ σ₃
      ⁅FreeAlgebra.ι R (Gen.Psi 0), FreeAlgebra.ι R (Gen.F m)⁆ 0
  | psi_one_f (m : ℕ) : Rel R σ₂ σ₃
      ⁅FreeAlgebra.ι R (Gen.Psi 1), FreeAlgebra.ι R (Gen.F m)⁆ 0
  | psi_two_f (m : ℕ) : Rel R σ₂ σ₃
      ⁅FreeAlgebra.ι R (Gen.Psi 2), FreeAlgebra.ι R (Gen.F m)⁆
      (-((2 : ℤ) • FreeAlgebra.ι R (Gen.F m)))
  | serre_e (m₁ m₂ m₃ : ℕ) : Rel R σ₂ σ₃
      (serreSum (FreeAlgebra.ι R ∘ Gen.E) m₁ m₂ m₃) 0
  | serre_f (m₁ m₂ m₃ : ℕ) : Rel R σ₂ σ₃
      (serreSum (FreeAlgebra.ι R ∘ Gen.F) m₁ m₂ m₃) 0

/-- The universal affine Yangian $Y_{\epsilon_1, \epsilon_2, \epsilon_3}(\widehat{\mathfrak{gl}}_1)$
over a commutative ring `R` with symmetric parameter invariants `σ₂, σ₃ : R`. -/
@[expose] def AffineYangian (R : Type u) [CommRing R] (σ₂ σ₃ : R) : Type u :=
  RingQuot (Rel R σ₂ σ₃)

section AlgebraAPI

variable {R : Type u} [CommRing R] {σ₂ σ₃ : R}

instance instRing : Ring (AffineYangian R σ₂ σ₃) :=
  inferInstanceAs (Ring (RingQuot (Rel R σ₂ σ₃)))

instance instAlgebra : Algebra R (AffineYangian R σ₂ σ₃) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R σ₂ σ₃)))

variable (R σ₂ σ₃) in
/-- Canonical quotient `R`-algebra homomorphism from `FreeAlgebra R Gen` onto `AffineYangian`. -/
def mkAlgHom : FreeAlgebra R Gen →ₐ[R] AffineYangian R σ₂ σ₃ :=
  RingQuot.mkAlgHom R (Rel R σ₂ σ₃)

variable (R σ₂ σ₃) in
lemma mkAlgHom_def : mkAlgHom R σ₂ σ₃ = RingQuot.mkAlgHom R (Rel R σ₂ σ₃) := by rfl

variable (R σ₂ σ₃) in
/-- Canonical generator image `genElem g` in `AffineYangian R σ₂ σ₃`. -/
def genElem (g : Gen) : AffineYangian R σ₂ σ₃ := mkAlgHom R σ₂ σ₃ (FreeAlgebra.ι R g)

/-- Raising generator $\mathsf{e}_n$ ($n \in \mathbb{N}$) in `AffineYangian`. -/
def eGen (n : ℕ) : AffineYangian R σ₂ σ₃ := genElem R σ₂ σ₃ (Gen.E n)

/-- Lowering generator $\mathsf{f}_n$ ($n \in \mathbb{N}$) in `AffineYangian`. -/
def fGen (n : ℕ) : AffineYangian R σ₂ σ₃ := genElem R σ₂ σ₃ (Gen.F n)

/-- Cartan generator $\psi_n$ ($n \in \mathbb{N}$) in `AffineYangian`. -/
def psiGen (n : ℕ) : AffineYangian R σ₂ σ₃ := genElem R σ₂ σ₃ (Gen.Psi n)

/-- Surjectivity of `AffineYangianGl1.mkAlgHom`. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R σ₂ σ₃) :=
  RingQuot.mkAlgHom_surjective R (Rel R σ₂ σ₃)

@[simp] theorem mkAlgHom_e (n : ℕ) :
    mkAlgHom R σ₂ σ₃ (FreeAlgebra.ι R (Gen.E n)) = eGen n := by rfl

@[simp] theorem mkAlgHom_f (n : ℕ) :
    mkAlgHom R σ₂ σ₃ (FreeAlgebra.ι R (Gen.F n)) = fGen n := by rfl

@[simp] theorem mkAlgHom_psi (n : ℕ) :
    mkAlgHom R σ₂ σ₃ (FreeAlgebra.ι R (Gen.Psi n)) = psiGen n := by rfl

/-- Quotient compatibility of `AffineYangianGl1.mkAlgHom` with `Rel`. -/
theorem mkAlgHom_rel {x y : FreeAlgebra R Gen} (h : Rel R σ₂ σ₃ x y) :
    mkAlgHom R σ₂ σ₃ x = mkAlgHom R σ₂ σ₃ y :=
  RingQuot.mkAlgHom_rel R h

/-- The canonical generators of `AffineYangian R σ₂ σ₃` form a realization. -/
theorem isRealization_generators :
    IsRealization σ₂ σ₃
      (eGen (R := R) (σ₂ := σ₂) (σ₃ := σ₃)) fGen psiGen :=
  let rel : ∀ {x y}, Rel R σ₂ σ₃ x y → mkAlgHom R σ₂ σ₃ x = mkAlgHom R σ₂ σ₃ y := mkAlgHom_rel
  { psi_comm m n := by simpa [mkAlgHom_psi] using rel (.psi_comm m n)
    e_e m n := by
      simpa [map_cubicShiftBracket, map_anticomm, mkAlgHom_e, Function.comp_def] using
        rel (.e_e m n)
    f_f m n := by
      simpa [map_cubicShiftBracket, map_anticomm, mkAlgHom_f, Function.comp_def] using
        rel (.f_f m n)
    e_f m n := by simpa [Ring.lie_def, mkAlgHom_e, mkAlgHom_f, mkAlgHom_psi] using rel (.e_f m n)
    psi_e m n := by
      simpa [map_cubicShiftBracket, map_anticomm, mkAlgHom_psi, mkAlgHom_e,
        Function.comp_def] using rel (.psi_e m n)
    psi_f m n := by
      simpa [map_cubicShiftBracket, map_anticomm, mkAlgHom_psi, mkAlgHom_f,
        Function.comp_def] using rel (.psi_f m n)
    psi_zero_e m := by simpa [Ring.lie_def, mkAlgHom_psi, mkAlgHom_e] using rel (.psi_zero_e m)
    psi_one_e m := by simpa [Ring.lie_def, mkAlgHom_psi, mkAlgHom_e] using rel (.psi_one_e m)
    psi_two_e m := by
      simpa only [Ring.lie_def, map_sub, map_mul, map_zsmul, mkAlgHom_psi, mkAlgHom_e] using
        rel (.psi_two_e m)
    psi_zero_f m := by simpa [Ring.lie_def, mkAlgHom_psi, mkAlgHom_f] using rel (.psi_zero_f m)
    psi_one_f m := by simpa [Ring.lie_def, mkAlgHom_psi, mkAlgHom_f] using rel (.psi_one_f m)
    psi_two_f m := by
      simpa only [Ring.lie_def, map_sub, map_mul, map_neg, map_zsmul, mkAlgHom_psi,
        mkAlgHom_f] using rel (.psi_two_f m)
    serre_e m₁ m₂ m₃ := by
      simpa [map_serreSum, mkAlgHom_e, Function.comp_def] using rel (.serre_e m₁ m₂ m₃)
    serre_f m₁ m₂ m₃ := by
      simpa [map_serreSum, mkAlgHom_f, Function.comp_def] using rel (.serre_f m₁ m₂ m₃) }

private def genMap {A : Type*} (e f psi : ℕ → A) : Gen → A
  | Gen.E n => e n
  | Gen.F n => f n
  | Gen.Psi n => psi n

/-- Universal `R`-algebra lift from `AffineYangian R σ₂ σ₃`. -/
def lift {A : Type*} [Ring A] [Algebra R A] {e f psi : ℕ → A}
    (h : IsRealization σ₂ σ₃ e f psi) : AffineYangian R σ₂ σ₃ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (genMap e f psi), by
    rintro _ _ (⟨m, n⟩ | ⟨m, n⟩ | ⟨m, n⟩ | ⟨m, n⟩ | ⟨m, n⟩ | ⟨m, n⟩ |
      ⟨m⟩ | ⟨m⟩ | ⟨m⟩ | ⟨m⟩ | ⟨m⟩ | ⟨m⟩ | ⟨m₁, m₂, m₃⟩ | ⟨m₁, m₂, m₃⟩)
    · simpa [genMap] using h.psi_comm m n
    · simpa [genMap, map_cubicShiftBracket (FreeAlgebra.lift R (genMap e f psi)),
        map_anticomm (FreeAlgebra.lift R (genMap e f psi)), Function.comp_def] using h.e_e m n
    · simpa [genMap, map_cubicShiftBracket (FreeAlgebra.lift R (genMap e f psi)),
        map_anticomm (FreeAlgebra.lift R (genMap e f psi)), Function.comp_def] using h.f_f m n
    · simpa [genMap, Ring.lie_def] using h.e_f m n
    · simpa [genMap, map_cubicShiftBracket (FreeAlgebra.lift R (genMap e f psi)),
        map_anticomm (FreeAlgebra.lift R (genMap e f psi)), Function.comp_def] using h.psi_e m n
    · simpa [genMap, map_cubicShiftBracket (FreeAlgebra.lift R (genMap e f psi)),
        map_anticomm (FreeAlgebra.lift R (genMap e f psi)), Function.comp_def] using h.psi_f m n
    · simpa [genMap, Ring.lie_def] using h.psi_zero_e m
    · simpa [genMap, Ring.lie_def] using h.psi_one_e m
    · simpa only [Ring.lie_def, map_sub, map_mul, map_zsmul, FreeAlgebra.lift_ι_apply,
        genMap] using h.psi_two_e m
    · simpa [genMap, Ring.lie_def] using h.psi_zero_f m
    · simpa [genMap, Ring.lie_def] using h.psi_one_f m
    · simpa only [Ring.lie_def, map_sub, map_mul, map_neg, map_zsmul, FreeAlgebra.lift_ι_apply,
        genMap] using h.psi_two_f m
    · simpa [genMap, map_serreSum (FreeAlgebra.lift R (genMap e f psi)),
        Function.comp_def] using h.serre_e m₁ m₂ m₃
    · simpa [genMap, map_serreSum (FreeAlgebra.lift R (genMap e f psi)),
        Function.comp_def] using h.serre_f m₁ m₂ m₃⟩

section LiftSimp

variable {A : Type*} [Ring A] [Algebra R A] {e f psi : ℕ → A}
variable (h : IsRealization σ₂ σ₃ e f psi)

private lemma lift_genElem (g : Gen) :
    lift h (genElem R σ₂ σ₃ g) = genMap e f psi g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ g)

@[simp] lemma lift_eGen (n : ℕ) : lift h (eGen n) = e n := lift_genElem h (Gen.E n)

@[simp] lemma lift_fGen (n : ℕ) : lift h (fGen n) = f n := lift_genElem h (Gen.F n)

@[simp] lemma lift_psiGen (n : ℕ) : lift h (psiGen n) = psi n := lift_genElem h (Gen.Psi n)

end LiftSimp

/-- The generators `genElem g` generate `AffineYangian R σ₂ σ₃` as an `R`-algebra. -/
theorem adjoin_generators_eq_top :
    Algebra.adjoin R (Set.range (genElem R σ₂ σ₃)) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  rcases mkAlgHom_surjective (R := R) (σ₂ := σ₂) (σ₃ := σ₃) x with ⟨y, rfl⟩
  let S := Algebra.adjoin R (Set.range (genElem R σ₂ σ₃))
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | grade1 g => exact Algebra.subset_adjoin ⟨g, rfl⟩
  | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb

/-- Two `R`-algebra homomorphisms out of `AffineYangian` agree iff they agree on all generators. -/
@[ext] theorem algHom_ext {A : Type*} [Ring A] [Algebra R A]
    {φ ψ : AffineYangian R σ₂ σ₃ →ₐ[R] A}
    (he : ∀ n : ℕ, φ (eGen n) = ψ (eGen n))
    (hf : ∀ n : ℕ, φ (fGen n) = ψ (fGen n))
    (hpsi : ∀ n : ℕ, φ (psiGen n) = ψ (psiGen n)) : φ = ψ := by
  apply AlgHom.ext_of_adjoin_eq_top adjoin_generators_eq_top
  rintro _ ⟨g, rfl⟩
  cases g with
  | E n => exact he n
  | F n => exact hf n
  | Psi n => exact hpsi n

/-- Uniqueness of `AffineYangianGl1.lift`. -/
theorem lift_unique {A : Type*} [Ring A] [Algebra R A] {e f psi : ℕ → A}
    (h : IsRealization σ₂ σ₃ e f psi) {φ : AffineYangian R σ₂ σ₃ →ₐ[R] A}
    (he : ∀ n : ℕ, φ (eGen n) = e n) (hf : ∀ n : ℕ, φ (fGen n) = f n)
    (hpsi : ∀ n : ℕ, φ (psiGen n) = psi n) : φ = lift h :=
  algHom_ext (fun n ↦ (he n).trans (lift_eGen h n).symm)
    (fun n ↦ (hf n).trans (lift_fGen h n).symm)
    (fun n ↦ (hpsi n).trans (lift_psiGen h n).symm)

variable (R σ₂ σ₃) in
/-- Canonical counit retraction `AffineYangian R σ₂ σ₃ →ₐ[R] R` sending every mode generator to
`0`. -/
def counit : AffineYangian R σ₂ σ₃ →ₐ[R] R :=
  lift (IsRealization.zero (R := R) (A := R) (σ₂ := σ₂) (σ₃ := σ₃))

@[simp] lemma counit_eGen (n : ℕ) : counit R σ₂ σ₃ (eGen n) = 0 :=
  lift_eGen IsRealization.zero n

@[simp] lemma counit_fGen (n : ℕ) : counit R σ₂ σ₃ (fGen n) = 0 :=
  lift_fGen IsRealization.zero n

@[simp] lemma counit_psiGen (n : ℕ) : counit R σ₂ σ₃ (psiGen n) = 0 :=
  lift_psiGen IsRealization.zero n

/-- The scalar map `algebraMap R (AffineYangian R σ₂ σ₃)` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (AffineYangian R σ₂ σ₃)) := by
  intro r s hrs
  simpa using congrArg (counit R σ₂ σ₃) hrs

instance instNontrivial [Nontrivial R] : Nontrivial (AffineYangian R σ₂ σ₃) :=
  (algebraMap_injective (R := R) (σ₂ := σ₂) (σ₃ := σ₃)).nontrivial

private lemma mem_center_of_comm_gen (z : AffineYangian R σ₂ σ₃)
    (hz : ∀ g : Gen, genElem R σ₂ σ₃ g * z = z * genElem R σ₂ σ₃ g) :
    z ∈ Subalgebra.center R _ := by
  rw [Subalgebra.mem_center_iff]; intro x
  rcases mkAlgHom_surjective (R := R) (σ₂ := σ₂) (σ₃ := σ₃) x with ⟨y, rfl⟩
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r z
  | grade1 g => exact hz g
  | add _ _ ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  | mul _ _ ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- The zero-mode Cartan element $\psi_0$ lies in the center of `AffineYangian R σ₂ σ₃`. -/
theorem psiGen_zero_mem_center :
    (psiGen 0 : AffineYangian R σ₂ σ₃) ∈ Subalgebra.center R _ := by
  let h := isRealization_generators (R := R) (σ₂ := σ₂) (σ₃ := σ₃)
  refine mem_center_of_comm_gen (psiGen 0) (fun g ↦ match g with
    | .E m => (h.psi_zero_comm_e m).symm
    | .F m => (h.psi_zero_comm_f m).symm
    | .Psi n => h.psi_comm n 0)

/-- The Virasoro central charge element $c = -\sigma_2 \psi_0 - \sigma_3^2 \psi_0^3$ lies in the
center of `AffineYangian R σ₂ σ₃`. -/
theorem centralChargeElem_psiGen_zero_mem_center :
    centralChargeElem σ₂ σ₃ (psiGen 0 : AffineYangian R σ₂ σ₃) ∈ Subalgebra.center R _ := by
  let C := Subalgebra.center R (AffineYangian R σ₂ σ₃)
  rw [centralChargeElem_def]
  exact C.sub_mem (C.neg_mem (C.smul_mem psiGen_zero_mem_center σ₂))
    (C.smul_mem (C.pow_mem psiGen_zero_mem_center 3) (σ₃ ^ 2))

end AlgebraAPI

end RingQuotPresentation

end Presentation

end AffineYangianGl1
