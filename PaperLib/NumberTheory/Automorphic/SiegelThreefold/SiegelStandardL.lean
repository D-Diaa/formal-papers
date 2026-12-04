/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSpinorEuler

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-$5$ Standard ($\mathrm{SO}_5$) Euler Factors and Critical Values for $\mathrm{GSp}_4$

Textbook foundations of the degree-$5$ standard (adjoint $\mathrm{SO}_5 \cong \mathrm{PGSp}_4$)
Euler factors
$L_p(s, \pi, \mathrm{std}) = (1 - p^{-s})^{-1} \prod_{i=1}^2 (1 - \alpha_i p^{-s})^{-1}
(1 - \alpha_i^{-1} p^{-s})^{-1}$ for unramified $\mathrm{GSp}_4$ representations:
$\mathrm{SO}_5$ orthogonal matrix realization with projective and $W(C_2)$-invariance,
explicit polynomial and $m$-th Adams trace identities linking the standard representation to
$\Lambda^2(\mathrm{spin}) \otimes \mu^{-1} \cong \mathbf{1} \oplus \mathrm{std}$ and
$\mathrm{Sym}^2(\mathrm{spin}) \otimes \mu^{-1} \cong \Lambda^2(\mathrm{std})$, exact
standard Euler-factor factorizations for Saito--Kurokawa and Yoshida lifts, `HasSum` local
Dirichlet expansion with positivity of coefficients and Euler products in the absolute
convergence region, and Deligne--B\"ocherer--Schmidt critical integer values
$s = 1, \dots, k - 2$ proved directly from `Complex.Gamma` pole-freeness and factorial
evaluations, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `standardUnitRoot`, `standardRoot`, `standardSO5Mat`, `so5SplitForm`: the five
  $\mathrm{SO}_5$ Satake eigenvalues $(1, \gamma_1, \gamma_1^{-1}, \gamma_2, \gamma_2^{-1})$
  and split orthogonal realization.
* `standardEulerPolynomial`, `standardEulerEval`, `standardLocalEuler`: degree-$5$ standard
  Euler polynomial $\det(I_5 - X\,\mathrm{std}(A))$ and local Euler factor
  $L_q(s, A, \mathrm{std})$.
* `spinorExtSqRoots`, `spinorSymSqRoots`, `standardExtSqRoots`, `spinorPowerTrace`,
  `standardPowerTrace`, `spinorExtSqTrace`, `spinorSymSqTrace`: $\Lambda^2 / \mathrm{Sym}^2$
  roots and $m$-th Adams power traces.
* `standardHomogCoeff`, `standardEulerTerm`, `standardLogTerm`: local complete homogeneous
  Dirichlet coefficients and global Euler product terms.
* `archGammaR`, `archGammaC`, `standardArchGamma`, `IsRightCriticalStandard`,
  `IsBochererSchmidtCritical`, `bochererSchmidtPeriodExp`, `HasStandardFuncEq`: archimedean
  Gamma factors, B\"ocherer--Schmidt critical integers $1 \le m \le k - 2$, period exponents,
  and functional equation symmetry.

## Main results

* `standardSO5Mat_orthogonal`, `det_standardSO5Mat`, `standardEulerEval_palindromic`,
  `standardEulerEval_weyl_and_dual`, `standardLocalEuler_ne_zero_and_differentiableAt`.
* `spinorExtSqEulerEval_eq_mul_standard`, `spinorSymSqEulerEval_eq_standardExtSq`,
  `standardEulerEval_expand_via_spinor`, `standard_adams_trace_identities`.
* `standardLocalEuler_saitoKurokawaUnitary`, `standardLocalEuler_yoshida`.
* `standardLocalEuler_hasSum`, `standardHomogCoeff_ge_one_of_pos_real`,
  `standardPowerTrace_ge_five_of_pos_real`, `standardLocalEuler_pos_of_ramanujan`,
  `standardEulerProduct_hasProd_and_ne_zero`, `standardEulerProduct_pos_real_of_ramanujan`.
* `isBochererSchmidtCritical_iff_no_gamma_poles`,
  `standardArchGamma_differentiableAt_and_ne_zero_of_critical`,
  `isBochererSchmidtCritical_reflect_iff`, `standardArchGamma_eval_right_critical`.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin, 1987, doi:10.1007/978-3-642-70341-6.
* S. B\"ocherer, *\"Uber die Funktionalgleichung automorpher $L$-Funktionen zur Siegelschen
  Modulgruppe*, Math. Ann. **271** (1985), 113--134.
* S. B\"ocherer and C.-G. Schmidt, *$p$-adic measures attached to Siegel modular forms*,
  Ann. Inst. Fourier (Grenoble) **50** (2000), 1375--1443.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. **93**,
  Amer. Math. Soc., Providence, RI, 1997, doi:10.1090/cbms/093.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Math.
  **1918**, Springer, Berlin, 2007, doi:10.1007/978-3-540-73324-9.
* H. Jacquet and J. A. Shalika, *A non-vanishing theorem for zeta functions of $\mathrm{GL}_n$*,
  Invent. Math. **38** (1976), 1--16, doi:10.1007/bf01390166.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped Matrix

/-! ### 1. Degree-$5$ Standard ($\mathrm{SO}_5$) Satake Matrix and Euler Factor -/

section StandardEulerSection

/-- Split symmetric orthogonal form $S_5$ on $R^5$ pairing $0 \leftrightarrow 0$,
$1 \leftrightarrow 2$, and $3 \leftrightarrow 4$. -/
def so5SplitForm (R : Type*) [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1 else 0

variable {R : Type*} [CommRing R]

/-- The five unit standard ($\mathrm{SO}_5$) Satake parameters
$(1, \gamma_1, \gamma_1^{-1}, \gamma_2, \gamma_2^{-1})$ where $\gamma_i = \alpha_i \alpha_0^{-1}$.
-/
def standardUnitRoot (A : GSp4Satake R) : Fin 5 → Rˣ
  | 0 => 1
  | 1 => A.ratio1
  | 2 => A.ratio1⁻¹
  | 3 => A.ratio2
  | 4 => A.ratio2⁻¹

/-- The five standard ($\mathrm{SO}_5$) Satake eigenvalues in $R$. -/
def standardRoot (A : GSp4Satake R) (i : Fin 5) : R :=
  (standardUnitRoot A i : R)

/-- Value of `standardRoot` at `0`. -/
@[simp] theorem standardRoot_zero (A : GSp4Satake R) : standardRoot A 0 = 1 := by rfl

/-- Value of `standardRoot` at `1`. -/
@[simp] theorem standardRoot_one (A : GSp4Satake R) : standardRoot A 1 = (A.ratio1 : R) := by rfl

/-- Value of `standardRoot` at `2`. -/
@[simp] theorem standardRoot_two (A : GSp4Satake R) :
    standardRoot A 2 = ((A.ratio1⁻¹ : Rˣ) : R) := by rfl

/-- Value of `standardRoot` at `3`. -/
@[simp] theorem standardRoot_three (A : GSp4Satake R) :
    standardRoot A 3 = (A.ratio2 : R) := by rfl

/-- Value of `standardRoot` at `4`. -/
@[simp] theorem standardRoot_four (A : GSp4Satake R) :
    standardRoot A 4 = ((A.ratio2⁻¹ : Rˣ) : R) := by rfl

/-- Diagonal $\mathrm{SO}_5$ Satake matrix
$\mathrm{std}(A) = \mathrm{diag}(1, \gamma_1, \gamma_1^{-1}, \gamma_2, \gamma_2^{-1})$. -/
def standardSO5Mat (A : GSp4Satake R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.diagonal (standardRoot A)

/-- Symmetry $S_5^T = S_5$ and involution $S_5^2 = I_5$. -/
theorem so5SplitForm_symm_and_sq :
    (so5SplitForm R)ᵀ = so5SplitForm R ∧
      so5SplitForm R * so5SplitForm R = (1 : Matrix (Fin 5) (Fin 5) R) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [so5SplitForm]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [so5SplitForm, Matrix.mul_apply]

/-- Orthogonality $\mathrm{std}(A)^T S_5 \mathrm{std}(A) = S_5$ in $\mathrm{O}_5(R)$. -/
theorem standardSO5Mat_orthogonal (A : GSp4Satake R) :
    (standardSO5Mat A)ᵀ * so5SplitForm R * standardSO5Mat A = so5SplitForm R := by
  have h1 : (A.ratio1 : R) * ((A.ratio1⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A.ratio1
  have h2 : (A.ratio2 : R) * ((A.ratio2⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A.ratio2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [standardSO5Mat, so5SplitForm, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_five] <;>
    simp [h1, h2, mul_comm]

/-- Determinant identity $\det(\mathrm{std}(A)) = 1$, placing
$\mathrm{std}(A) \in \mathrm{SO}_5(R)$. -/
theorem det_standardSO5Mat (A : GSp4Satake R) :
    Matrix.det (standardSO5Mat A) = 1 := by
  rw [standardSO5Mat, Matrix.det_diagonal, Fin.prod_univ_five]
  simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
    standardRoot_four, one_mul]
  rw [mul_assoc ((A.ratio1 : R) * ((A.ratio1⁻¹ : Rˣ) : R)), Units.mul_inv, one_mul, Units.mul_inv]

/-- Projective invariance: character twisting $A \mapsto c A$ leaves all five standard Satake
parameters invariant ($\mathrm{std}$ factors through $\mathrm{PGSp}_4 \cong \mathrm{SO}_5$). -/
@[simp]
theorem standardRoot_twist (A : GSp4Satake R) (c : Rˣ) (i : Fin 5) :
    standardRoot (A.twist c) i = standardRoot A i := by
  obtain ⟨_, hr1, hr2⟩ := A.twist_similitude_and_ratios c
  fin_cases i <;> simp [standardRoot, standardUnitRoot, hr1, hr2]

/-- Degree-$5$ standard Euler polynomial $\prod_{i=0}^4 (1 - \lambda_i X) \in R[X]$. -/
noncomputable def standardEulerPolynomial (A : GSp4Satake R) : Polynomial R :=
  ∏ i : Fin 5, (1 - Polynomial.C (standardRoot A i) * Polynomial.X)

/-- Matrix determinant evaluation $\det(I_5 - X\,\mathrm{std}(A)) \in R$. -/
def standardEulerEval (A : GSp4Satake R) (X : R) : R :=
  Matrix.det ((1 : Matrix (Fin 5) (Fin 5) R) - X • standardSO5Mat A)

/-- Factorization $\det(I_5 - X\,\mathrm{std}(A)) = (1 - X)(1 - \gamma_1 X)(1 - \gamma_1^{-1} X)
(1 - \gamma_2 X)(1 - \gamma_2^{-1} X)$. -/
theorem standardEulerEval_eq_prod (A : GSp4Satake R) (X : R) :
    standardEulerEval A X = ∏ i : Fin 5, (1 - standardRoot A i * X) := by
  have hdiag : (1 : Matrix (Fin 5) (Fin 5) R) - X • standardSO5Mat A =
      Matrix.diagonal (fun i : Fin 5 ↦ 1 - standardRoot A i * X) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [standardSO5Mat, mul_comm]
    · simp [standardSO5Mat, hij]
  rw [standardEulerEval, hdiag, Matrix.det_diagonal]

/-- Agreement between determinant evaluation and polynomial evaluation. -/
theorem standardEulerEval_eq_eval_polynomial (A : GSp4Satake R) (X : R) :
    standardEulerEval A X = (standardEulerPolynomial A).eval X := by
  rw [standardEulerEval_eq_prod, standardEulerPolynomial, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Normalization $\det(I_5 - 0 \cdot \mathrm{std}(A)) = 1$. -/
@[simp]
theorem standardEulerEval_zero (A : GSp4Satake R) : standardEulerEval A 0 = 1 := by
  simp [standardEulerEval_eq_prod]

/-- Projective invariance of the standard Euler polynomial under twisting $A \mapsto c A$. -/
@[simp]
theorem standardEulerEval_twist (A : GSp4Satake R) (c : Rˣ) (X : R) :
    standardEulerEval (A.twist c) X = standardEulerEval A X := by
  rw [standardEulerEval_eq_prod, standardEulerEval_eq_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [standardRoot_twist]

/-- $W(C_2)$-invariance and self-duality of the degree-$5$ standard Euler polynomial. -/
theorem standardEulerEval_weyl_and_dual (A : GSp4Satake R) (X : R) :
    standardEulerEval A.weylS1 X = standardEulerEval A X ∧
      standardEulerEval A.weylS2 X = standardEulerEval A X ∧
      standardEulerEval A.dual X = standardEulerEval A X := by
  obtain ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩ := A.weyl_ratios
  have hd1 := A.dual_laws.2.2.1
  have hd2 := A.dual_laws.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [standardEulerEval_eq_prod, standardEulerEval_eq_prod, Fin.prod_univ_five,
      Fin.prod_univ_five]
    simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
      standardRoot_four, h11, h12]; ring
  · rw [standardEulerEval_eq_prod, standardEulerEval_eq_prod, Fin.prod_univ_five,
      Fin.prod_univ_five]
    simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
      standardRoot_four, h21, h22, inv_inv]; ring
  · rw [standardEulerEval_eq_prod, standardEulerEval_eq_prod, Fin.prod_univ_five,
      Fin.prod_univ_five]
    simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
      standardRoot_four, hd1, hd2, inv_inv]; ring

/-- **Palindromic Anti-Symmetry of the Degree-$5$ Standard Euler Polynomial**:
over any field $K$ and $X \ne 0$, $Q_A(X) = -X^5 Q_A(X^{-1})$. -/
theorem standardEulerEval_palindromic {K : Type*} [Field K] (A : GSp4Satake K) {X : K}
    (hX : X ≠ 0) :
    standardEulerEval A X = -X ^ 5 * standardEulerEval A X⁻¹ := by
  have h1 : (A.ratio1 : K) * ((A.ratio1⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A.ratio1
  have h2 : (A.ratio2 : K) * ((A.ratio2⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A.ratio2
  rw [standardEulerEval_eq_prod, standardEulerEval_eq_prod, Fin.prod_univ_five, Fin.prod_univ_five]
  simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
    standardRoot_four, one_mul]
  have hpair : ∀ (u v : K), u * v = 1 →
      X ^ 2 * ((1 - u * X⁻¹) * (1 - v * X⁻¹)) = (1 - u * X) * (1 - v * X) := fun u v huv ↦ by
    field_simp [hX]
    linear_combination (1 - X ^ 2) * huv
  have h0 : -X * (1 - X⁻¹) = 1 - X := by field_simp [hX]; ring
  calc
    (1 - X) * (1 - (A.ratio1 : K) * X) * (1 - ((A.ratio1⁻¹ : Kˣ) : K) * X) *
        (1 - (A.ratio2 : K) * X) * (1 - ((A.ratio2⁻¹ : Kˣ) : K) * X)
        = (1 - X) * ((1 - (A.ratio1 : K) * X) * (1 - ((A.ratio1⁻¹ : Kˣ) : K) * X)) *
            ((1 - (A.ratio2 : K) * X) * (1 - ((A.ratio2⁻¹ : Kˣ) : K) * X)) := by ring
    _ = (-X * (1 - X⁻¹)) *
          (X ^ 2 * ((1 - (A.ratio1 : K) * X⁻¹) * (1 - ((A.ratio1⁻¹ : Kˣ) : K) * X⁻¹))) *
          (X ^ 2 * ((1 - (A.ratio2 : K) * X⁻¹) * (1 - ((A.ratio2⁻¹ : Kˣ) : K) * X⁻¹))) := by
        rw [h0, hpair _ _ h1, hpair _ _ h2]
    _ = -X ^ 5 * ((1 - X⁻¹) * (1 - (A.ratio1 : K) * X⁻¹) *
          (1 - ((A.ratio1⁻¹ : Kˣ) : K) * X⁻¹) * (1 - (A.ratio2 : K) * X⁻¹) *
          (1 - ((A.ratio2⁻¹ : Kˣ) : K) * X⁻¹)) := by ring

/-- Local degree-$5$ standard Euler factor:
$L_q(s, A, \mathrm{std}) = (1 - q^{-s})^{-1} \prod_{i=1}^2 (1 - \gamma_i q^{-s})^{-1}
  (1 - \gamma_i^{-1} q^{-s})^{-1}$. -/
noncomputable def standardLocalEuler (A : GSp4Satake ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (standardEulerEval A ((q : ℂ) ^ (-s)))⁻¹

/-- Product formula for `standardLocalEuler`. -/
theorem standardLocalEuler_eq_prod (A : GSp4Satake ℂ) (q : ℝ) (s : ℂ) :
    standardLocalEuler A q s = ∏ i : Fin 5, (1 - standardRoot A i * (q : ℂ) ^ (-s))⁻¹ := by
  rw [standardLocalEuler, standardEulerEval_eq_prod, Finset.prod_inv_distrib]

/-- Explicit $5$-factor formula matching
$(1 - q^{-s})^{-1} L_q(s; \gamma_1, \gamma_1^{-1}) L_q(s; \gamma_2, \gamma_2^{-1})$. -/
theorem standardLocalEuler_explicit (A : GSp4Satake ℂ) (q : ℝ) (s : ℂ) :
    standardLocalEuler A q s =
      riemannLocalZeta q s *
        gl2LocalEuler (A.ratio1 : ℂ) ((A.ratio1⁻¹ : ℂˣ) : ℂ) q s *
        gl2LocalEuler (A.ratio2 : ℂ) ((A.ratio2⁻¹ : ℂˣ) : ℂ) q s := by
  rw [standardLocalEuler_eq_prod, Fin.prod_univ_five,
    (localEuler_formulas (A.ratio1 : ℂ) ((A.ratio1⁻¹ : ℂˣ) : ℂ) q s).1,
    (localEuler_formulas (A.ratio1 : ℂ) ((A.ratio1⁻¹ : ℂˣ) : ℂ) q s).2,
    (localEuler_formulas (A.ratio2 : ℂ) ((A.ratio2⁻¹ : ℂˣ) : ℂ) q s).2]
  simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
    standardRoot_four, one_mul, mul_inv]
  ring

/-- Norm bound $|\lambda_i q^{-s}| < 1$ on $\mathrm{Re}(s) > \theta$ when $q > 1$ and
$|\lambda_i| \le q^\theta$ for all $i \in \mathrm{Fin}\,5$. -/
theorem norm_standardRoot_mul_cpow_lt_one (A : GSp4Satake ℂ) {q θ : ℝ} (hq : 1 < q)
    (hbound : ∀ i : Fin 5, ‖standardRoot A i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) (i : Fin 5) :
    ‖standardRoot A i * (q : ℂ) ^ (-s)‖ < 1 := by
  have hqpos : 0 < q := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hqpos, Complex.neg_re]
  calc
    ‖standardRoot A i‖ * q ^ (-s.re) ≤ q ^ θ * q ^ (-s.re) := by gcongr; exact hbound i
    _ = q ^ (θ - s.re) := by rw [← Real.rpow_add hqpos, sub_eq_add_neg]
    _ < q ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
    _ = 1 := Real.rpow_zero q

/-- Nonvanishing and complex differentiability of $s \mapsto L_q(s, A, \mathrm{std})$ on
$\mathrm{Re}(s) > \theta$. -/
theorem standardLocalEuler_ne_zero_and_differentiableAt (A : GSp4Satake ℂ) {q θ : ℝ} (hq : 1 < q)
    (hbound : ∀ i : Fin 5, ‖standardRoot A i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) :
    standardLocalEuler A q s ≠ 0 ∧ DifferentiableAt ℂ (standardLocalEuler A q) s := by
  have hlt := norm_standardRoot_mul_cpow_lt_one A hq hbound hs
  have hne : standardEulerEval A ((q : ℂ) ^ (-s)) ≠ 0 := by
    rw [standardEulerEval_eq_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have h1 : standardRoot A i * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖standardRoot A i * (q : ℂ) ^ (-s)‖ = 1 := by rw [h1, norm_one]
    linarith [hlt i]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hcpow : DifferentiableAt ℂ (fun z : ℂ ↦ (q : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hq0)
  have hfac : ∀ i : Fin 5,
      DifferentiableAt ℂ (fun z : ℂ ↦ 1 - standardRoot A i * (q : ℂ) ^ (-z)) s :=
    fun i ↦ (differentiableAt_const _).sub ((differentiableAt_const _).mul hcpow)
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ standardEulerEval A ((q : ℂ) ^ (-z))) s := by
    have heq : (fun z : ℂ ↦ standardEulerEval A ((q : ℂ) ^ (-z))) =
        fun z : ℂ ↦ (1 - standardRoot A 0 * (q : ℂ) ^ (-z)) *
          (1 - standardRoot A 1 * (q : ℂ) ^ (-z)) *
          (1 - standardRoot A 2 * (q : ℂ) ^ (-z)) *
          (1 - standardRoot A 3 * (q : ℂ) ^ (-z)) *
          (1 - standardRoot A 4 * (q : ℂ) ^ (-z)) := by
      funext z; rw [standardEulerEval_eq_prod, Fin.prod_univ_five]
    rw [heq]
    exact ((((hfac 0).mul (hfac 1)).mul (hfac 2)).mul (hfac 3)).mul (hfac 4)
  exact ⟨inv_ne_zero hne, hden.inv hne⟩

/-- Local functional reflection of the standard Euler factor:
$L_q(s, A, \mathrm{std}) = -q^{5s} L_q(-s, A, \mathrm{std})$. -/
theorem standardLocalEuler_functional_reflect (A : GSp4Satake ℂ) {q : ℝ} (hq : 0 < q) (s : ℂ) :
    standardLocalEuler A q s = -(q : ℂ) ^ (5 * s) * standardLocalEuler A q (-s) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hX : (q : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hpal := standardEulerEval_palindromic A hX
  have hinv : ((q : ℂ) ^ (-s))⁻¹ = (q : ℂ) ^ (-(-s)) := by rw [← Complex.cpow_neg]
  have hpow5 : -((q : ℂ) ^ (-s)) ^ 5 = -((q : ℂ) ^ (-(5 * s))) := by
    rw [← Complex.cpow_nat_mul]; congr 2; push_cast; ring
  rw [hinv, hpow5] at hpal
  rw [standardLocalEuler, standardLocalEuler, hpal, mul_inv, inv_neg, ← Complex.cpow_neg, neg_neg]

end StandardEulerSection

/-! ### 2. Polynomial and Adams Trace Identities via $\Lambda^2(\mathrm{spin})$ and
$\mathrm{Sym}^2(\mathrm{spin})$ -/

section SymExtSquareSection

variable {R : Type*} [CommRing R]

/-- The $6$ eigenvalues of the exterior square $\Lambda^2(\mathrm{spin})$:
$(\alpha_0 \alpha_3, \alpha_1 \alpha_2, \alpha_0 \alpha_1, \alpha_2 \alpha_3,
  \alpha_0 \alpha_2, \alpha_1 \alpha_3)$. -/
def spinorExtSqRoots (A : GSp4Satake R) : Fin 6 → R
  | 0 => (A.a0 : R) * (A.a3 : R)
  | 1 => (A.a1 : R) * (A.a2 : R)
  | 2 => (A.a0 : R) * (A.a1 : R)
  | 3 => (A.a2 : R) * (A.a3 : R)
  | 4 => (A.a0 : R) * (A.a2 : R)
  | 5 => (A.a1 : R) * (A.a3 : R)

/-- The $10$ eigenvalues of the symmetric square $\mathrm{Sym}^2(\mathrm{spin})$:
$\alpha_i \alpha_j$ for $0 \le i \le j \le 3$. -/
def spinorSymSqRoots (A : GSp4Satake R) : Fin 10 → R
  | 0 => (A.a0 : R) * (A.a3 : R)
  | 1 => (A.a1 : R) * (A.a2 : R)
  | 2 => (A.a0 : R) * (A.a1 : R)
  | 3 => (A.a2 : R) * (A.a3 : R)
  | 4 => (A.a0 : R) * (A.a2 : R)
  | 5 => (A.a1 : R) * (A.a3 : R)
  | 6 => (A.a0 : R) ^ 2
  | 7 => (A.a1 : R) ^ 2
  | 8 => (A.a2 : R) ^ 2
  | 9 => (A.a3 : R) ^ 2

/-- The $10$ eigenvalues of $\Lambda^2(\mathrm{std}) \cong \mathrm{Ad}(\mathrm{SO}_5)$:
pairwise products of $(1, \gamma_1, \gamma_1^{-1}, \gamma_2, \gamma_2^{-1})$. -/
def standardExtSqRoots (A : GSp4Satake R) : Fin 10 → R
  | 0 => 1
  | 1 => 1
  | 2 => ((A.ratio2⁻¹ : Rˣ) : R)
  | 3 => (A.ratio2 : R)
  | 4 => ((A.ratio1⁻¹ : Rˣ) : R)
  | 5 => (A.ratio1 : R)
  | 6 => ((A.ratio1⁻¹ * A.ratio2⁻¹ : Rˣ) : R)
  | 7 => ((A.ratio1 * A.ratio2⁻¹ : Rˣ) : R)
  | 8 => ((A.ratio1⁻¹ * A.ratio2 : Rˣ) : R)
  | 9 => ((A.ratio1 * A.ratio2 : Rˣ) : R)

private lemma extSq_quotient_eq (A : GSp4Satake R) :
    (A.a0 : R) * (A.a1 : R) = (A.similitude : R) * ((A.ratio2⁻¹ : Rˣ) : R) ∧
      (A.a2 : R) * (A.a3 : R) = (A.similitude : R) * (A.ratio2 : R) ∧
      (A.a0 : R) * (A.a2 : R) = (A.similitude : R) * ((A.ratio1⁻¹ : Rˣ) : R) ∧
      (A.a1 : R) * (A.a3 : R) = (A.similitude : R) * (A.ratio1 : R) := by
  have hpair := A.symp_pair_val
  have h1 := A.ratio_laws.2.2.1
  have h2 := A.ratio_laws.2.2.2.1
  have hr1i : (A.ratio1 : R) * ((A.ratio1⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A.ratio1
  have hr2i : (A.ratio2 : R) * ((A.ratio2⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A.ratio2
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (A.a0 : R) * (A.a1 : R)
          = (A.a0 : R) * (A.a1 : R) * ((A.ratio2 : R) * ((A.ratio2⁻¹ : Rˣ) : R)) := by
            rw [hr2i, mul_one]
      _ = ((A.a1 : R) * ((A.a0 : R) * (A.ratio2 : R))) * ((A.ratio2⁻¹ : Rˣ) : R) := by ring
      _ = (A.similitude : R) * ((A.ratio2⁻¹ : Rˣ) : R) := by rw [h2, hpair.2]
  · calc
      (A.a2 : R) * (A.a3 : R) = ((A.a0 : R) * (A.ratio2 : R)) * (A.a3 : R) := by rw [h2]
      _ = ((A.a0 : R) * (A.a3 : R)) * (A.ratio2 : R) := by ring
      _ = (A.similitude : R) * (A.ratio2 : R) := by rw [hpair.1]
  · calc
      (A.a0 : R) * (A.a2 : R)
          = (A.a0 : R) * (A.a2 : R) * ((A.ratio1 : R) * ((A.ratio1⁻¹ : Rˣ) : R)) := by
            rw [hr1i, mul_one]
      _ = (((A.a0 : R) * (A.ratio1 : R)) * (A.a2 : R)) * ((A.ratio1⁻¹ : Rˣ) : R) := by ring
      _ = (A.similitude : R) * ((A.ratio1⁻¹ : Rˣ) : R) := by rw [h1, hpair.2]
  · calc
      (A.a1 : R) * (A.a3 : R) = ((A.a0 : R) * (A.ratio1 : R)) * (A.a3 : R) := by rw [h1]
      _ = ((A.a0 : R) * (A.a3 : R)) * (A.ratio1 : R) := by ring
      _ = (A.similitude : R) * (A.ratio1 : R) := by rw [hpair.1]

private lemma symSq_diag_quotient_eq (A : GSp4Satake R) :
    (A.a0 : R) ^ 2 = (A.similitude : R) * ((A.ratio1⁻¹ * A.ratio2⁻¹ : Rˣ) : R) ∧
      (A.a1 : R) ^ 2 = (A.similitude : R) * ((A.ratio1 * A.ratio2⁻¹ : Rˣ) : R) ∧
      (A.a2 : R) ^ 2 = (A.similitude : R) * ((A.ratio1⁻¹ * A.ratio2 : Rˣ) : R) ∧
      (A.a3 : R) ^ 2 = (A.similitude : R) * ((A.ratio1 * A.ratio2 : Rˣ) : R) := by
  have ha3 : (A.a3 : R) = (A.a0 : R) * (A.ratio1 : R) * (A.ratio2 : R) := by
    simpa only [Units.val_mul] using congrArg Units.val A.ratio_laws.2.2.2.2
  have h1 : (A.a1 : R) = (A.a0 : R) * (A.ratio1 : R) := A.ratio_laws.2.2.1.symm
  have h2 : (A.a2 : R) = (A.a0 : R) * (A.ratio2 : R) := A.ratio_laws.2.2.2.1.symm
  have hμ : (A.similitude : R) = (A.a0 : R) ^ 2 * (A.ratio1 : R) * (A.ratio2 : R) := by
    rw [← A.symp_pair_val.1, ha3]; ring
  have hr1 : (A.ratio1 : R) * ((A.ratio1⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A.ratio1
  have hr2 : (A.ratio2 : R) * ((A.ratio2⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A.ratio2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hμ, Units.val_mul]
    calc
      (A.a0 : R) ^ 2 = (A.a0 : R) ^ 2 * ((A.ratio1 : R) * ((A.ratio1⁻¹ : Rˣ) : R)) *
          ((A.ratio2 : R) * ((A.ratio2⁻¹ : Rˣ) : R)) := by rw [hr1, hr2, mul_one, mul_one]
      _ = _ := by ring
  · rw [h1, hμ, Units.val_mul, mul_pow]
    calc
      (A.a0 : R) ^ 2 * (A.ratio1 : R) ^ 2
          = (A.a0 : R) ^ 2 * (A.ratio1 : R) ^ 2 *
              ((A.ratio2 : R) * ((A.ratio2⁻¹ : Rˣ) : R)) := by rw [hr2, mul_one]
      _ = _ := by ring
  · rw [h2, hμ, Units.val_mul, mul_pow]
    calc
      (A.a0 : R) ^ 2 * (A.ratio2 : R) ^ 2
          = (A.a0 : R) ^ 2 * (A.ratio2 : R) ^ 2 *
              ((A.ratio1 : R) * ((A.ratio1⁻¹ : Rˣ) : R)) := by rw [hr1, mul_one]
      _ = _ := by ring
  · rw [ha3, hμ, Units.val_mul]; ring

/-- **Exterior-Square Decomposition $\Lambda^2(\mathrm{spin}) \cong \mu (\mathbf{1} \oplus
\mathrm{std})$**:
$\prod_{i=0}^5 (1 - (\Lambda^2 A)_i X) = (1 - \mu X) \cdot Q_A(\mu X)$. -/
theorem spinorExtSqEulerEval_eq_mul_standard (A : GSp4Satake R) (X : R) :
    (∏ i : Fin 6, (1 - spinorExtSqRoots A i * X)) =
      (1 - (A.similitude : R) * X) * standardEulerEval A ((A.similitude : R) * X) := by
  obtain ⟨h01, h23, h02, h13⟩ := extSq_quotient_eq A
  rw [Fin.prod_univ_six, standardEulerEval_eq_prod, Fin.prod_univ_five]
  simp only [spinorExtSqRoots, A.symp_pair_val.1, A.symp_pair_val.2, h01, h23, h02, h13,
    standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three, standardRoot_four]
  ring

/-- **Symmetric-Square / Adjoint Isomorphism $\mathrm{Sym}^2(\mathrm{spin}) \cong
\mu\,\Lambda^2(\mathrm{std})$**:
$\prod_{i=0}^9 (1 - (\mathrm{Sym}^2 A)_i X) = \prod_{i=0}^9 (1 - (\Lambda^2 \mathrm{std}(A))_i
(\mu X))$. -/
theorem spinorSymSqEulerEval_eq_standardExtSq (A : GSp4Satake R) (X : R) :
    (∏ i : Fin 10, (1 - spinorSymSqRoots A i * X)) =
      ∏ i : Fin 10, (1 - standardExtSqRoots A i * ((A.similitude : R) * X)) := by
  obtain ⟨h01, h23, h02, h13⟩ := extSq_quotient_eq A
  obtain ⟨hd0, hd1, hd2, hd3⟩ := symSq_diag_quotient_eq A
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  fin_cases i <;>
    simp only [spinorSymSqRoots, standardExtSqRoots, A.symp_pair_val.1, A.symp_pair_val.2,
      h01, h23, h02, h13, hd0, hd1, hd2, hd3] <;> ring

/-- **Explicit Degree-$5$ Standard Polynomial via Spinor Invariants $(e_1, e_2, \mu)$**:
with $c_1 = \mu^{-1} e_2 - 1 = \mathrm{tr}(\mathrm{std}(A))$ and
$c_2 = \mu^{-1} (e_1^2 - e_2) = \mathrm{tr}(\Lambda^2(\mathrm{std}(A)))$,
$Q_A(X) = 1 - c_1 X + c_2 X^2 - c_2 X^3 + c_1 X^4 - X^5$. -/
theorem standardEulerEval_expand_via_spinor (A : GSp4Satake R) (X : R) :
    let μi : R := ((A.similitude⁻¹ : Rˣ) : R)
    let c1 : R := μi * A.elemSym2 - 1
    let c2 : R := μi * (A.elemSym1 ^ 2 - A.elemSym2)
    standardEulerEval A X =
      1 - c1 * X + c2 * X ^ 2 - c2 * X ^ 3 + c1 * X ^ 4 - X ^ 5 := by
  intro μi c1 c2
  have hμinv : (A.similitude : R) * μi = 1 := Units.mul_inv A.similitude
  obtain ⟨h01, h23, h02, h13⟩ := extSq_quotient_eq A
  obtain ⟨hd0, hd1, hd2, hd3⟩ := symSq_diag_quotient_eq A
  obtain ⟨he1_eq, he2_eq⟩ := A.elemSym1_and_elemSym2_eq
  set s1 : R := (A.ratio1 : R) + ((A.ratio1⁻¹ : Rˣ) : R)
  set s2 : R := (A.ratio2 : R) + ((A.ratio2⁻¹ : Rˣ) : R)
  have he2 : A.elemSym2 = (A.similitude : R) * (2 + s1 + s2) := by
    rw [he2_eq, A.symp_pair_val.1, A.symp_pair_val.2, h01, h23, h02, h13]
    simp only [s1, s2]; ring
  have hc1 : c1 = 1 + s1 + s2 := by
    simp only [c1, he2]; linear_combination (2 + s1 + s2) * hμinv
  have hsym : A.elemSym1 ^ 2 - A.elemSym2 =
      (A.a0 : R) ^ 2 + (A.a1 : R) ^ 2 + (A.a2 : R) ^ 2 + (A.a3 : R) ^ 2 + A.elemSym2 := by
    rw [he1_eq, he2_eq]; ring
  have hdiag : (A.a0 : R) ^ 2 + (A.a1 : R) ^ 2 + (A.a2 : R) ^ 2 + (A.a3 : R) ^ 2 =
      (A.similitude : R) * (s1 * s2) := by
    rw [hd0, hd1, hd2, hd3]; simp only [Units.val_mul, s1, s2]; ring
  have hc2 : c2 = 2 + s1 + s2 + s1 * s2 := by
    rw [show c2 = μi * (A.elemSym1 ^ 2 - A.elemSym2) from rfl, hsym, hdiag, he2]
    linear_combination (2 + s1 + s2 + s1 * s2) * hμinv
  have hr1 : (A.ratio1 : R) * ((A.ratio1⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A.ratio1
  have hr2 : (A.ratio2 : R) * ((A.ratio2⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A.ratio2
  have hf1 : (1 - (A.ratio1 : R) * X) * (1 - ((A.ratio1⁻¹ : Rˣ) : R) * X) =
      1 - s1 * X + X ^ 2 := by
    simp only [s1]; linear_combination X ^ 2 * hr1
  have hf2 : (1 - (A.ratio2 : R) * X) * (1 - ((A.ratio2⁻¹ : Rˣ) : R) * X) =
      1 - s2 * X + X ^ 2 := by
    simp only [s2]; linear_combination X ^ 2 * hr2
  rw [standardEulerEval_eq_prod, Fin.prod_univ_five, hc1, hc2]
  simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
    standardRoot_four, one_mul]
  calc
    (1 - X) * (1 - (A.ratio1 : R) * X) * (1 - ((A.ratio1⁻¹ : Rˣ) : R) * X) *
        (1 - (A.ratio2 : R) * X) * (1 - ((A.ratio2⁻¹ : Rˣ) : R) * X)
        = (1 - X) * ((1 - (A.ratio1 : R) * X) * (1 - ((A.ratio1⁻¹ : Rˣ) : R) * X)) *
            ((1 - (A.ratio2 : R) * X) * (1 - ((A.ratio2⁻¹ : Rˣ) : R) * X)) := by ring
    _ = (1 - X) * (1 - s1 * X + X ^ 2) * (1 - s2 * X + X ^ 2) := by rw [hf1, hf2]
    _ = _ := by ring

/-- $m$-th spinor power trace $p_m(A) = \mathrm{tr}(A_{\mathrm{spin}}^m) = \sum_{i=0}^3
\alpha_i^m$. -/
def spinorPowerTrace (A : GSp4Satake R) (m : ℕ) : R :=
  ∑ i : Fin 4, (A.root i) ^ m

/-- $m$-th standard power trace $s_m(A) = \mathrm{tr}(\mathrm{std}(A)^m) =
1 + \gamma_1^m + \gamma_1^{-m} + \gamma_2^m + \gamma_2^{-m}$. -/
def standardPowerTrace (A : GSp4Satake R) (m : ℕ) : R :=
  ∑ i : Fin 5, (standardRoot A i) ^ m

/-- $m$-th exterior-square trace $\mathrm{tr}(\Lambda^2(A)^m)$. -/
def spinorExtSqTrace (A : GSp4Satake R) (m : ℕ) : R :=
  ∑ i : Fin 6, (spinorExtSqRoots A i) ^ m

/-- $m$-th symmetric-square trace $\mathrm{tr}(\mathrm{Sym}^2(A)^m)$. -/
def spinorSymSqTrace (A : GSp4Satake R) (m : ℕ) : R :=
  ∑ i : Fin 10, (spinorSymSqRoots A i) ^ m

private lemma sum_fin10 (f : Fin 10 → R) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  ring

/-- **Adams Exterior-Square Identity**: for every $m \in \mathbb{N}$,
$\mathrm{tr}(\Lambda^2(A)^m) = \mu^m (1 + s_m(A))$. -/
theorem spinorExtSqTrace_eq_similitude_mul (A : GSp4Satake R) (m : ℕ) :
    spinorExtSqTrace A m = (A.similitude : R) ^ m * (1 + standardPowerTrace A m) := by
  obtain ⟨h01, h23, h02, h13⟩ := extSq_quotient_eq A
  rw [spinorExtSqTrace, Fin.sum_univ_six, standardPowerTrace, Fin.sum_univ_five]
  simp only [spinorExtSqRoots, A.symp_pair_val.1, A.symp_pair_val.2, h01, h23, h02, h13,
    standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three, standardRoot_four,
    one_pow, mul_pow]
  ring

/-- **Tensor-Square / Adams Trace Identities for $\mathrm{Sym}^2$ and $\Lambda^2$**:
for every $m \in \mathbb{N}$,
1. $\mathrm{tr}(\mathrm{Sym}^2(A)^m) + \mathrm{tr}(\Lambda^2(A)^m) = p_m(A)^2$,
2. $\mathrm{tr}(\mathrm{Sym}^2(A)^m) - \mathrm{tr}(\Lambda^2(A)^m) = p_{2m}(A)$,
3. $2 \mu^m (1 + s_m(A)) = p_m(A)^2 - p_{2m}(A)$,
4. $\mathrm{tr}(\mathrm{Sym}^2(A)^m) = \mu^m \sum_{i=0}^9 (\Lambda^2 \mathrm{std}(A))_i^m$. -/
theorem standard_adams_trace_identities (A : GSp4Satake R) (m : ℕ) :
    spinorSymSqTrace A m + spinorExtSqTrace A m = spinorPowerTrace A m ^ 2 ∧
      spinorSymSqTrace A m - spinorExtSqTrace A m = spinorPowerTrace A (2 * m) ∧
      2 * (A.similitude : R) ^ m * (1 + standardPowerTrace A m) =
        spinorPowerTrace A m ^ 2 - spinorPowerTrace A (2 * m) ∧
      spinorSymSqTrace A m =
        (A.similitude : R) ^ m * ∑ i : Fin 10, (standardExtSqRoots A i) ^ m := by
  have hadd : spinorSymSqTrace A m + spinorExtSqTrace A m = spinorPowerTrace A m ^ 2 := by
    rw [spinorSymSqTrace, sum_fin10, spinorExtSqTrace, Fin.sum_univ_six,
      spinorPowerTrace, Fin.sum_univ_four]
    simp only [spinorSymSqRoots, spinorExtSqRoots, GSp4Satake.root_zero, GSp4Satake.root_one,
      GSp4Satake.root_two, GSp4Satake.root_three, mul_pow]
    ring
  have hsub : spinorSymSqTrace A m - spinorExtSqTrace A m = spinorPowerTrace A (2 * m) := by
    rw [spinorSymSqTrace, sum_fin10, spinorExtSqTrace, Fin.sum_univ_six,
      spinorPowerTrace, Fin.sum_univ_four]
    simp only [spinorSymSqRoots, spinorExtSqRoots, GSp4Satake.root_zero, GSp4Satake.root_one,
      GSp4Satake.root_two, GSp4Satake.root_three, pow_mul, mul_pow]
    ring
  have h2s : 2 * (A.similitude : R) ^ m * (1 + standardPowerTrace A m) =
      spinorPowerTrace A m ^ 2 - spinorPowerTrace A (2 * m) := by
    have hext := spinorExtSqTrace_eq_similitude_mul A m
    linear_combination hadd - hsub - 2 * hext
  have hsym_ext : spinorSymSqTrace A m =
      (A.similitude : R) ^ m * ∑ i : Fin 10, (standardExtSqRoots A i) ^ m := by
    obtain ⟨h01, h23, h02, h13⟩ := extSq_quotient_eq A
    obtain ⟨hd0, hd1, hd2, hd3⟩ := symSq_diag_quotient_eq A
    rw [spinorSymSqTrace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;>
      simp only [spinorSymSqRoots, standardExtSqRoots, A.symp_pair_val.1, A.symp_pair_val.2,
        h01, h23, h02, h13, hd0, hd1, hd2, hd3, one_pow, mul_one, mul_pow]
  exact ⟨hadd, hsub, h2s, hsym_ext⟩

/-- **Exact Standard Euler Factorization for Unitary Saito--Kurokawa Lifts**:
$L_q(s, \mathrm{SK}(\sigma), \mathrm{std}) =
  \zeta_q(s) \, L_q(s - 1/2; \gamma, \gamma^{-1}) \, L_q(s + 1/2; \gamma, \gamma^{-1})$. -/
theorem standardLocalEuler_saitoKurokawaUnitary {q : ℝ} (hq : 0 < q) (γ : ℂˣ) (s : ℂ) :
    let r : ℂˣ := Units.mk0 ((q : ℂ) ^ ((1 : ℂ) / 2))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne')))
    standardLocalEuler (spinorSaitoKurokawaUnitary r γ) q s =
      riemannLocalZeta q s *
        gl2LocalEuler (γ : ℂ) ((γ⁻¹ : ℂˣ) : ℂ) q (s - 1 / 2) *
        gl2LocalEuler (γ : ℂ) ((γ⁻¹ : ℂˣ) : ℂ) q (s + 1 / 2) := by
  intro r
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hr1 : (r : ℂ) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s - 1 / 2)) := by
    simp only [r, Units.val_mk0]; rw [← Complex.cpow_add _ _ hq0]; congr 1; ring
  have hr2 : ((r⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (-(s + 1 / 2)) := by
    have hrinv : ((r⁻¹ : ℂˣ) : ℂ) = (q : ℂ) ^ (-((1 : ℂ) / 2)) := by
      simp only [r, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.cpow_neg]
    rw [hrinv, ← Complex.cpow_add _ _ hq0]; congr 1; ring
  obtain ⟨hsk1, hsk2⟩ := spinorSaitoKurokawaUnitary_ratios r γ
  rw [standardLocalEuler_explicit, hsk1, hsk2,
    (localEuler_formulas _ _ q s).2, (localEuler_formulas _ _ q s).2,
    (localEuler_formulas _ _ q (s - 1 / 2)).2, (localEuler_formulas _ _ q (s + 1 / 2)).2]
  simp only [mul_inv, inv_inv, Units.val_mul]
  rw [mul_assoc (riemannLocalZeta q s), mul_assoc (riemannLocalZeta q s)]
  congr 1
  rw [← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv, ← mul_inv]
  congr 1
  calc
    (1 - (γ : ℂ) * ((r⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-s)) *
        (1 - ((γ⁻¹ : ℂˣ) : ℂ) * (r : ℂ) * (q : ℂ) ^ (-s)) *
        ((1 - ((γ⁻¹ : ℂˣ) : ℂ) * ((r⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-s)) *
          (1 - (γ : ℂ) * (r : ℂ) * (q : ℂ) ^ (-s)))
        = (1 - (γ : ℂ) * ((r : ℂ) * (q : ℂ) ^ (-s))) *
            (1 - ((γ⁻¹ : ℂˣ) : ℂ) * ((r : ℂ) * (q : ℂ) ^ (-s))) *
            ((1 - (γ : ℂ) * (((r⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-s))) *
              (1 - ((γ⁻¹ : ℂˣ) : ℂ) * (((r⁻¹ : ℂˣ) : ℂ) * (q : ℂ) ^ (-s)))) := by ring
    _ = _ := by rw [hr1, hr2]

/-- **Exact Standard Euler Factorization for Unitary Yoshida Lifts**:
$L_q(s, \mathrm{Yosh}(\gamma_1, \gamma_2), \mathrm{std}) =
  \zeta_q(s) \, L_q(s; \gamma_2 \gamma_1^{-1}, \gamma_1 \gamma_2^{-1}) \,
  L_q(s; \gamma_2^{-1} \gamma_1^{-1}, \gamma_1 \gamma_2)$. -/
theorem standardLocalEuler_yoshida (γ₁ γ₂ : ℂˣ) (q : ℝ) (s : ℂ) :
    standardLocalEuler (spinorYoshida γ₁ γ₁⁻¹ γ₂ γ₂⁻¹ (by simp)) q s =
      riemannLocalZeta q s *
        gl2LocalEuler ((γ₂ * γ₁⁻¹ : ℂˣ) : ℂ) ((γ₁ * γ₂⁻¹ : ℂˣ) : ℂ) q s *
        gl2LocalEuler ((γ₂⁻¹ * γ₁⁻¹ : ℂˣ) : ℂ) ((γ₁ * γ₂ : ℂˣ) : ℂ) q s := by
  obtain ⟨hy1, hy2⟩ := spinorYoshida_ratios γ₁ γ₁⁻¹ γ₂ γ₂⁻¹ (by simp)
  rw [standardLocalEuler_explicit, hy1, hy2]
  simp only [mul_inv, inv_inv]
  rw [mul_comm γ₂⁻¹ γ₁, mul_comm γ₂ γ₁]

end SymExtSquareSection

/-! ### 3. Local Dirichlet Series, Positivity, and Global Euler Product Convergence -/

section PositivityAndConvergenceSection

variable {R : Type*} [CommRing R]

/-- Cauchy convolution of two sequences $a, b : \mathbb{N} \to R$. -/
def seqCauchy (a b : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

/-- Complete homogeneous symmetric polynomial $h_n(1, \gamma_1, \gamma_1^{-1}, \gamma_2,
\gamma_2^{-1})$ of degree $n$ in the five standard Satake parameters, constructed via iterated
Cauchy convolution of the five geometric sequences. -/
def standardHomogCoeff (A : GSp4Satake R) (n : ℕ) : R :=
  seqCauchy (fun k ↦ (1 : R) ^ k)
    (seqCauchy (fun k ↦ (standardRoot A 1) ^ k)
      (seqCauchy (fun k ↦ (standardRoot A 2) ^ k)
        (seqCauchy (fun k ↦ (standardRoot A 3) ^ k) (fun k ↦ (standardRoot A 4) ^ k)))) n

private lemma hasSum_seqCauchy {a b : ℕ → ℂ} {A B : ℂ}
    (ha : Summable (fun n ↦ ‖a n‖)) (hb : Summable (fun n ↦ ‖b n‖))
    (hA : HasSum a A) (hB : HasSum b B) :
    HasSum (seqCauchy a b) (A * B) ∧ Summable (fun n ↦ ‖seqCauchy a b n‖) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm ha hb
  have heq : (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) = seqCauchy a b := rfl
  rw [heq, hA.tsum_eq, hB.tsum_eq] at hprod
  have ha' : Summable (fun n ↦ ‖‖a n‖‖) := by simpa only [norm_norm] using ha
  have hb' : Summable (fun n ↦ ‖‖b n‖‖) := by simpa only [norm_norm] using hb
  have hnorm_sum : Summable (fun n ↦ ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖) :=
    (hasSum_sum_range_mul_of_summable_norm ha' hb').summable
  have hnorm : Summable (fun n ↦ ‖seqCauchy a b n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])) hnorm_sum
  exact ⟨hprod, hnorm⟩

private lemma hasSum_geom_norm {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ ∧ Summable (fun n : ℕ ↦ ‖z ^ n‖) :=
  ⟨hasSum_geometric_of_norm_lt_one hz,
    by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz⟩

/-- **Exact `HasSum` Local Dirichlet Expansion of $L_q(s, A, \mathrm{std})$**:
whenever $|\lambda_i X| < 1$ for all $i \in \mathrm{Fin}\,5$,
$\sum_{n=0}^{\infty} h_n(\mathrm{std}(A)) X^n = \det(I_5 - X\,\mathrm{std}(A))^{-1}$. -/
theorem standardEulerEval_inv_hasSum (A : GSp4Satake ℂ) {X : ℂ}
    (hX : ∀ i : Fin 5, ‖standardRoot A i * X‖ < 1) :
    HasSum (fun n : ℕ ↦ standardHomogCoeff A n * X ^ n) (standardEulerEval A X)⁻¹ ∧
      Summable (fun n : ℕ ↦ ‖standardHomogCoeff A n * X ^ n‖) := by
  have hmul : ∀ (f g : ℕ → ℂ) (n : ℕ),
      seqCauchy f g n * X ^ n = seqCauchy (fun k ↦ f k * X ^ k) (fun k ↦ g k * X ^ k) n := by
    intro f g n
    rw [seqCauchy, seqCauchy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      f k * g (n - k) * X ^ n = f k * g (n - k) * (X ^ k * X ^ (n - k)) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = (f k * X ^ k) * (g (n - k) * X ^ (n - k)) := by ring
  have hrew : (fun n : ℕ ↦ standardHomogCoeff A n * X ^ n) =
      seqCauchy (fun k ↦ (standardRoot A 0 * X) ^ k)
        (seqCauchy (fun k ↦ (standardRoot A 1 * X) ^ k)
          (seqCauchy (fun k ↦ (standardRoot A 2 * X) ^ k)
            (seqCauchy (fun k ↦ (standardRoot A 3 * X) ^ k)
              (fun k ↦ (standardRoot A 4 * X) ^ k)))) := by
    funext n; simp only [standardHomogCoeff, hmul, standardRoot_zero, mul_pow]
  obtain ⟨h4, hn4⟩ := hasSum_geom_norm (hX 4)
  obtain ⟨h3, hn3⟩ := hasSum_geom_norm (hX 3)
  obtain ⟨h2, hn2⟩ := hasSum_geom_norm (hX 2)
  obtain ⟨h1, hn1⟩ := hasSum_geom_norm (hX 1)
  obtain ⟨h0, hn0⟩ := hasSum_geom_norm (hX 0)
  obtain ⟨h34, hn34⟩ := hasSum_seqCauchy hn3 hn4 h3 h4
  obtain ⟨h234, hn234⟩ := hasSum_seqCauchy hn2 hn34 h2 h34
  obtain ⟨h1234, hn1234⟩ := hasSum_seqCauchy hn1 hn234 h1 h234
  obtain ⟨h01234, hn01234⟩ := hasSum_seqCauchy hn0 hn1234 h0 h1234
  have hval : (1 - standardRoot A 0 * X)⁻¹ * ((1 - standardRoot A 1 * X)⁻¹ *
      ((1 - standardRoot A 2 * X)⁻¹ * ((1 - standardRoot A 3 * X)⁻¹ *
        (1 - standardRoot A 4 * X)⁻¹))) = (standardEulerEval A X)⁻¹ := by
    rw [standardEulerEval_eq_prod, ← Finset.prod_inv_distrib, Fin.prod_univ_five]
    ring
  rw [hval] at h01234
  rw [← hrew] at h01234
  have hnorm_rew : (fun n : ℕ ↦ ‖standardHomogCoeff A n * X ^ n‖) =
      fun n : ℕ ↦ ‖seqCauchy (fun k ↦ (standardRoot A 0 * X) ^ k)
        (seqCauchy (fun k ↦ (standardRoot A 1 * X) ^ k)
          (seqCauchy (fun k ↦ (standardRoot A 2 * X) ^ k)
            (seqCauchy (fun k ↦ (standardRoot A 3 * X) ^ k)
              (fun k ↦ (standardRoot A 4 * X) ^ k)))) n‖ := by
    funext n; exact congrArg norm (congrFun hrew n)
  exact ⟨h01234, hnorm_rew ▸ hn01234⟩

/-- **Local Standard Dirichlet Series Evaluation**: for $q > 1$, $|\lambda_i| \le q^\theta$,
and $\mathrm{Re}(s) > \theta$,
$\sum_{n=0}^{\infty} h_n(\mathrm{std}(A)) q^{-ns} = L_q(s, A, \mathrm{std})$. -/
theorem standardLocalEuler_hasSum (A : GSp4Satake ℂ) {q θ : ℝ} (hq : 1 < q)
    (hbound : ∀ i : Fin 5, ‖standardRoot A i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasSum (fun n : ℕ ↦ standardHomogCoeff A n * ((q : ℂ) ^ (-s)) ^ n)
      (standardLocalEuler A q s) :=
  (standardEulerEval_inv_hasSum A (norm_standardRoot_mul_cpow_lt_one A hq hbound hs)).1

/-- **Positivity of Standard Traces for Positive-Real Satake Parameters**:
if $\gamma_1, \gamma_2 \in \mathbb{R}_{>0}$, then $s_m(A) \ge 5 > 0$ for every $m \in \mathbb{N}$.
-/
theorem standardPowerTrace_ge_five_of_pos_real (A : GSp4Satake ℝ)
    (h1 : 0 < (A.ratio1 : ℝ)) (h2 : 0 < (A.ratio2 : ℝ)) (m : ℕ) :
    5 ≤ standardPowerTrace A m := by
  have hamgm : ∀ (x y : ℝ), 0 < x → x * y = 1 → 2 ≤ x ^ m + y ^ m := by
    intro x y hx hxy
    have hprod : x ^ m * y ^ m = 1 := by rw [← mul_pow, hxy, one_pow]
    have hxm : 0 < x ^ m := pow_pos hx m
    have hym : 0 < y ^ m := by nlinarith
    nlinarith [sq_nonneg (x ^ m - y ^ m)]
  rw [standardPowerTrace, Fin.sum_univ_five]
  simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
    standardRoot_four, one_pow]
  linarith [hamgm _ _ h1 (Units.mul_inv A.ratio1), hamgm _ _ h2 (Units.mul_inv A.ratio2)]

private lemma seqCauchy_nonneg {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    0 ≤ seqCauchy a b n :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (hb (n - k))

/-- **Strict Positivity of Standard Dirichlet Coefficients**: for positive-real standard Satake
parameters $\gamma_1, \gamma_2 > 0$, every coefficient $h_n(\mathrm{std}(A))$ satisfies
$h_n(\mathrm{std}(A)) \ge 1 > 0$. -/
theorem standardHomogCoeff_ge_one_of_pos_real (A : GSp4Satake ℝ)
    (h1 : 0 < (A.ratio1 : ℝ)) (h2 : 0 < (A.ratio2 : ℝ)) (n : ℕ) :
    1 ≤ standardHomogCoeff A n := by
  have h1i : 0 < ((A.ratio1⁻¹ : ℝˣ) : ℝ) := by nlinarith [Units.mul_inv A.ratio1]
  have h2i : 0 < ((A.ratio2⁻¹ : ℝˣ) : ℝ) := by nlinarith [Units.mul_inv A.ratio2]
  have hp1 : ∀ k, 0 ≤ (standardRoot A 1) ^ k := fun k ↦ pow_nonneg h1.le k
  have hp2 : ∀ k, 0 ≤ (standardRoot A 2) ^ k := fun k ↦ pow_nonneg h1i.le k
  have hp3 : ∀ k, 0 ≤ (standardRoot A 3) ^ k := fun k ↦ pow_nonneg h2.le k
  have hp4 : ∀ k, 0 ≤ (standardRoot A 4) ^ k := fun k ↦ pow_nonneg h2i.le k
  have h1234 := seqCauchy_nonneg hp1 (seqCauchy_nonneg hp2 (seqCauchy_nonneg hp3 hp4))
  set B : ℕ → ℝ := seqCauchy (fun k ↦ (standardRoot A 1) ^ k)
    (seqCauchy (fun k ↦ (standardRoot A 2) ^ k)
      (seqCauchy (fun k ↦ (standardRoot A 3) ^ k) (fun k ↦ (standardRoot A 4) ^ k)))
  have hB0 : B 0 = 1 := by simp [B, seqCauchy]
  rw [standardHomogCoeff, seqCauchy]
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hle := Finset.single_le_sum (f := fun i ↦ (1 : ℝ) ^ i * B (n - i))
    (fun i _ ↦ mul_nonneg (pow_nonneg zero_le_one i) (h1234 (n - i))) hmem
  have hle' : 1 ≤ ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i * B (n - i) := by
    simpa only [one_pow, Nat.sub_self, hB0, one_mul] using hle
  exact hle'

/-- Under Ramanujan at modulus $r$, every standard Satake parameter lies on the unit circle:
$|\lambda_i| = 1$ for all $i \in \mathrm{Fin}\,5$. -/
theorem norm_standardRoot_eq_one_of_ramanujan {A : GSp4Satake ℂ} {r : ℝ}
    (hA : IsRamanujanSatake A r) (i : Fin 5) :
    ‖standardRoot A i‖ = 1 := by
  obtain ⟨hnorm, hr, _⟩ := hA.root_norm_and_similitude
  have hratio : ∀ (u v : ℂˣ), ‖(u : ℂ)‖ = r → ‖(v : ℂ)‖ = r →
      ‖((v * u⁻¹ : ℂˣ) : ℂ)‖ = 1 ∧ ‖(((v * u⁻¹)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
    intro u v hu hv
    have hui : ‖((u⁻¹ : ℂˣ) : ℂ)‖ = r⁻¹ := by
      have hm : ‖(u : ℂ)‖ * ‖((u⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
        rw [← norm_mul, Units.mul_inv, norm_one]
      rw [hu] at hm
      calc
        ‖((u⁻¹ : ℂˣ) : ℂ)‖ = r⁻¹ * (r * ‖((u⁻¹ : ℂˣ) : ℂ)‖) := by field_simp [hr.ne']
        _ = r⁻¹ := by rw [hm, mul_one]
    have hn1 : ‖((v * u⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
      rw [Units.val_mul, norm_mul, hv, hui, mul_inv_cancel₀ hr.ne']
    have hn2 : ‖(((v * u⁻¹)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
      have hm : ‖((v * u⁻¹ : ℂˣ) : ℂ)‖ * ‖(((v * u⁻¹)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
        rw [← norm_mul, Units.mul_inv, norm_one]
      rwa [hn1, one_mul] at hm
    exact ⟨hn1, hn2⟩
  obtain ⟨hr1, hr1i⟩ := hratio A.a0 A.a1 (by simpa using hnorm 0) (by simpa using hnorm 1)
  obtain ⟨hr2, hr2i⟩ := hratio A.a0 A.a2 (by simpa using hnorm 0) (by simpa using hnorm 2)
  rw [← A.ratio_laws.1] at hr1 hr1i
  rw [← A.ratio_laws.2.1] at hr2 hr2i
  fin_cases i
  · simp
  · exact hr1
  · exact hr1i
  · exact hr2
  · exact hr2i

private lemma unit_conj_eq_inv {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) :
    starRingEnd ℂ (u : ℂ) = ((u⁻¹ : ℂˣ) : ℂ) := by
  have hm : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by rw [Complex.mul_conj', hu]; simp
  exact mul_left_cancel₀ u.ne_zero (hm.trans (Units.mul_inv u).symm)

/-- **Strict Real-Ray Positivity of $L_q(\sigma, A, \mathrm{std})$ under Ramanujan**:
if $A$ is Ramanujan, $q > 1$, and $\sigma > 0$, then $L_q(\sigma, A, \mathrm{std})$ is a
strictly positive real number. -/
theorem standardLocalEuler_pos_of_ramanujan {A : GSp4Satake ℂ} {r q σ : ℝ}
    (hA : IsRamanujanSatake A r) (hq : 1 < q) (hσ : 0 < σ) :
    (standardLocalEuler A q (σ : ℂ)).im = 0 ∧ 0 < (standardLocalEuler A q (σ : ℂ)).re := by
  have hqpos : 0 < q := by linarith
  set x : ℝ := q ^ (-σ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hqpos _
  have hx_lt1 : x < 1 := by
    calc
      x = q ^ (-σ) := rfl
      _ < q ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
      _ = 1 := Real.rpow_zero q
  have hcpow : (q : ℂ) ^ (-(σ : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow hqpos.le]
  have hpair_pos : ∀ (u : ℂˣ), ‖(u : ℂ)‖ = 1 →
      (1 - (u : ℂ) * (x : ℂ)) * (1 - ((u⁻¹ : ℂˣ) : ℂ) * (x : ℂ)) =
        ((‖1 - (u : ℂ) * (x : ℂ)‖ ^ 2 : ℝ) : ℂ) ∧ 0 < ‖1 - (u : ℂ) * (x : ℂ)‖ ^ 2 := by
    intro u hu
    have hcf : starRingEnd ℂ (1 - (u : ℂ) * (x : ℂ)) = 1 - ((u⁻¹ : ℂˣ) : ℂ) * (x : ℂ) := by
      rw [map_sub, map_one, map_mul, unit_conj_eq_inv hu, Complex.conj_ofReal]
    have hne : 1 - (u : ℂ) * (x : ℂ) ≠ 0 := by
      intro h0
      have h1 : (u : ℂ) * (x : ℂ) = 1 := (sub_eq_zero.mp h0).symm
      have hn : ‖(u : ℂ) * (x : ℂ)‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hn
      linarith
    exact ⟨by rw [← hcf, Complex.mul_conj', Complex.ofReal_pow],
      sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
  obtain ⟨hp1, hpos1⟩ := hpair_pos A.ratio1 (norm_standardRoot_eq_one_of_ramanujan hA 1)
  obtain ⟨hp2, hpos2⟩ := hpair_pos A.ratio2 (norm_standardRoot_eq_one_of_ramanujan hA 3)
  set d : ℝ := (1 - x) * ‖1 - (A.ratio1 : ℂ) * (x : ℂ)‖ ^ 2 * ‖1 - (A.ratio2 : ℂ) * (x : ℂ)‖ ^ 2
  have hd_pos : 0 < d := mul_pos (mul_pos (by linarith) hpos1) hpos2
  have hden : standardEulerEval A ((q : ℂ) ^ (-(σ : ℂ))) = (d : ℂ) := by
    rw [hcpow, standardEulerEval_eq_prod, Fin.prod_univ_five]
    simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
      standardRoot_four, one_mul]
    calc
      (1 - (x : ℂ)) * (1 - (A.ratio1 : ℂ) * (x : ℂ)) *
          (1 - ((A.ratio1⁻¹ : ℂˣ) : ℂ) * (x : ℂ)) *
          (1 - (A.ratio2 : ℂ) * (x : ℂ)) *
          (1 - ((A.ratio2⁻¹ : ℂˣ) : ℂ) * (x : ℂ))
          = (1 - (x : ℂ)) *
              ((1 - (A.ratio1 : ℂ) * (x : ℂ)) * (1 - ((A.ratio1⁻¹ : ℂˣ) : ℂ) * (x : ℂ))) *
              ((1 - (A.ratio2 : ℂ) * (x : ℂ)) * (1 - ((A.ratio2⁻¹ : ℂˣ) : ℂ) * (x : ℂ))) := by ring
      _ = (d : ℂ) := by rw [hp1, hp2]; simp only [d]; push_cast; rfl
  rw [standardLocalEuler, hden, ← Complex.ofReal_inv]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact inv_pos.mpr hd_pos⟩

/-- **Realness and Rankin--Selberg Square Positivity of Standard Power Traces**:
under Ramanujan, every $s_m(A)$ is real with $|s_m(A)| \le 5$, so $s_m(A)^2 / m \ge 0$. -/
theorem standardPowerTrace_real_and_sq_nonneg {A : GSp4Satake ℂ} {r : ℝ}
    (hA : IsRamanujanSatake A r) (m : ℕ) :
    (standardPowerTrace A m).im = 0 ∧ ‖standardPowerTrace A m‖ ≤ 5 ∧
      0 ≤ (standardPowerTrace A m).re ^ 2 / (m : ℝ) := by
  have hconj : ∀ (u : ℂˣ), ‖(u : ℂ)‖ = 1 →
      ((u : ℂ) ^ m + ((u⁻¹ : ℂˣ) : ℂ) ^ m).im = 0 := fun u hu ↦ by
    rw [← unit_conj_eq_inv hu, ← map_pow, Complex.add_im, Complex.conj_im]; ring
  have him : (standardPowerTrace A m).im = 0 := by
    rw [standardPowerTrace, Fin.sum_univ_five]
    simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
      standardRoot_four, one_pow]
    have h1 := hconj A.ratio1 (norm_standardRoot_eq_one_of_ramanujan hA 1)
    have h2 := hconj A.ratio2 (norm_standardRoot_eq_one_of_ramanujan hA 3)
    have hre : 1 + (A.ratio1 : ℂ) ^ m + ((A.ratio1⁻¹ : ℂˣ) : ℂ) ^ m +
        (A.ratio2 : ℂ) ^ m + ((A.ratio2⁻¹ : ℂˣ) : ℂ) ^ m =
        1 + ((A.ratio1 : ℂ) ^ m + ((A.ratio1⁻¹ : ℂˣ) : ℂ) ^ m) +
        ((A.ratio2 : ℂ) ^ m + ((A.ratio2⁻¹ : ℂˣ) : ℂ) ^ m) := by ring
    rw [hre, Complex.add_im, Complex.add_im, Complex.one_im, h1, h2]; ring
  have hnorm : ‖standardPowerTrace A m‖ ≤ 5 := by
    rw [standardPowerTrace]
    calc
      ‖∑ i : Fin 5, (standardRoot A i) ^ m‖ ≤ ∑ i : Fin 5, ‖(standardRoot A i) ^ m‖ :=
        norm_sum_le _ _
      _ = ∑ _i : Fin 5, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_pow, norm_standardRoot_eq_one_of_ramanujan hA i, one_pow]
      _ = 5 := by norm_num
  exact ⟨him, hnorm, div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)⟩

/-- Prime-indexed factor of the global unramified standard Euler product outside `bad`. -/
noncomputable def standardEulerTerm (bad : Finset ℕ) (A : ℕ → GSp4Satake ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  if n.Prime ∧ n ∉ bad then standardLocalEuler (A n) (n : ℝ) s else 1

/-- Definitional formula for `standardEulerTerm` at every index `n`. -/
theorem standardEulerTerm_eq (bad : Finset ℕ) (A : ℕ → GSp4Satake ℂ) (s : ℂ) (n : ℕ) :
    standardEulerTerm bad A s n =
      if n.Prime ∧ n ∉ bad then standardLocalEuler (A n) (n : ℝ) s else 1 := by
  rfl

/-- Prime-indexed log-Euler summand of the global unramified standard Euler product. -/
noncomputable def standardLogTerm (bad : Finset ℕ) (A : ℕ → GSp4Satake ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  if n.Prime ∧ n ∉ bad then
    ∑ i : Fin 5, -Complex.log (1 - standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s))
  else 0

private lemma exp_standardLogTerm (bad : Finset ℕ) (A : ℕ → GSp4Satake ℂ) {θ : ℝ}
    (hbd : ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i : Fin 5, ‖standardRoot (A p) i‖ ≤ (p : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) (n : ℕ) :
    Complex.exp (standardLogTerm bad A s n) = standardEulerTerm bad A s n := by
  by_cases hn : n.Prime ∧ n ∉ bad
  · have hcond : (n.Prime ∧ n ∉ bad) ↔ True := iff_true_intro hn
    simp only [standardLogTerm, standardEulerTerm, hcond, ↓reduceIte, Complex.exp_sum,
      Complex.exp_neg]
    have hgt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.one_lt
    have hlt := norm_standardRoot_mul_cpow_lt_one (A n) hgt1 (hbd n hn.1 hn.2) hs
    have hterm : ∀ i : Fin 5,
        (Complex.exp (Complex.log (1 - standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s))))⁻¹ =
          (1 - standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s))⁻¹ := fun i ↦ by
      have hne : 1 - standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s) ≠ 0 := by
        intro h0
        have h1 : standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
        have hm := hlt i; rw [h1, norm_one] at hm; exact lt_irrefl 1 hm
      rw [Complex.exp_log hne]
    simp only [hterm, standardLocalEuler_eq_prod]
  · simp only [standardLogTerm, standardEulerTerm, hn, ↓reduceIte, Complex.exp_zero]

/-- **Absolute Convergence of the Standard Log-Euler Series**: under $|\lambda_{p,i}| \le p^\theta$
for all unramified primes $p \notin S_{\mathrm{bad}}$, the log-Euler series converges absolutely
on $\mathrm{Re}(s) > \theta + 1$. -/
theorem standardLogTerm_summable_norm (bad : Finset ℕ) (A : ℕ → GSp4Satake ℂ) {θ : ℝ}
    (hbd : ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i : Fin 5, ‖standardRoot (A p) i‖ ≤ (p : ℝ) ^ θ)
    {s : ℂ} (hs : θ + 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖standardLogTerm bad A s n‖) := by
  have hp_gt1 : 1 < s.re - θ := by linarith
  have hmaj : Summable (fun n : ℕ ↦ (15 / 2 : ℝ) * (((n : ℝ) ^ (s.re - θ))⁻¹)) :=
    (Real.summable_nat_rpow_inv.mpr hp_gt1).mul_left (15 / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  by_cases hn : n.Prime ∧ n ∉ bad
  · have hcond : (n.Prime ∧ n ∉ bad) ↔ True := iff_true_intro hn
    simp only [standardLogTerm, hcond, ↓reduceIte]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.two_le
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hhalf : ((n : ℝ) ^ (s.re - θ))⁻¹ ≤ 1 / 2 := by
      have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (s.re - θ) := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hn2 (by norm_num)
          _ ≤ (n : ℝ) ^ (s.re - θ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp_gt1.le
      rw [one_div]; exact inv_anti₀ (by norm_num) hge2
    have hterm : ∀ i : Fin 5,
        ‖-Complex.log (1 - standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s))‖ ≤
          (3 / 2 : ℝ) * ((n : ℝ) ^ (s.re - θ))⁻¹ := fun i ↦ by
      set z : ℂ := -(standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s))
      have hz_norm : ‖z‖ ≤ ((n : ℝ) ^ (s.re - θ))⁻¹ := by
        rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
        calc
          ‖standardRoot (A n) i‖ * (n : ℝ) ^ (-s.re)
              ≤ (n : ℝ) ^ θ * (n : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (hbd n hn.1 hn.2 i) (Real.rpow_nonneg hn0.le _)
          _ = (n : ℝ) ^ (-(s.re - θ)) := by rw [← Real.rpow_add hn0]; congr 1; ring
          _ = ((n : ℝ) ^ (s.re - θ))⁻¹ := Real.rpow_neg hn0.le _
      have hsub : 1 - standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s) = 1 + z := by
        simp [z, sub_eq_add_neg]
      rw [norm_neg, hsub]
      exact (Complex.norm_log_one_add_half_le_self (hz_norm.trans hhalf)).trans
        (mul_le_mul_of_nonneg_left hz_norm (by norm_num))
    calc
      ‖∑ i : Fin 5, -Complex.log (1 - standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s))‖
          ≤ ∑ i : Fin 5, ‖-Complex.log (1 - standardRoot (A n) i * ((n : ℝ) : ℂ) ^ (-s))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin 5, (3 / 2 : ℝ) * ((n : ℝ) ^ (s.re - θ))⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (15 / 2 : ℝ) * ((n : ℝ) ^ (s.re - θ))⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  · simp only [standardLogTerm, hn, ↓reduceIte, norm_zero]
    positivity

/-- **Global Standard Euler Product Convergence and Non-Vanishing Theorem**:
on the open half-plane $\mathrm{Re}(s) > \theta + 1$ (in particular $\mathrm{Re}(s) > 1$ under
Ramanujan), the infinite Euler product $L^{S_{\mathrm{bad}}}(s, A, \mathrm{std}) =
\prod_{p \notin S_{\mathrm{bad}}} L_p(s, A_p, \mathrm{std})$ converges via `HasProd` and is
strictly nonzero. -/
theorem standardEulerProduct_hasProd_and_ne_zero (bad : Finset ℕ) (A : ℕ → GSp4Satake ℂ) {θ : ℝ}
    (hbd : ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i : Fin 5, ‖standardRoot (A p) i‖ ≤ (p : ℝ) ^ θ)
    {s : ℂ} (hs : θ + 1 < s.re) :
    HasProd (standardEulerTerm bad A s)
        (Complex.exp (∑' n : ℕ, standardLogTerm bad A s n)) ∧
      (∏' n : ℕ, standardEulerTerm bad A s n) =
        Complex.exp (∑' n : ℕ, standardLogTerm bad A s n) ∧
      (∏' n : ℕ, standardEulerTerm bad A s n) ≠ 0 := by
  have hsum : HasSum (standardLogTerm bad A s) (∑' n : ℕ, standardLogTerm bad A s n) :=
    (standardLogTerm_summable_norm bad A hbd hs).of_norm.hasSum
  have hcexp := exp_standardLogTerm bad A hbd (by linarith)
  have hprod : HasProd (standardEulerTerm bad A s)
      (Complex.exp (∑' n : ℕ, standardLogTerm bad A s n)) :=
    ((Complex.continuous_exp.tendsto _).comp hsum).congr fun F ↦ by
      simp only [Function.comp_apply, Complex.exp_sum, hcexp]
  exact ⟨hprod, hprod.tprod_eq, hprod.tprod_eq.symm ▸ Complex.exp_ne_zero _⟩

private lemma standardLog_im_zero_of_ramanujan {A : GSp4Satake ℂ} {r q σ : ℝ}
    (hA : IsRamanujanSatake A r) (hq : 1 < q) (hσ : 0 < σ) :
    (∑ i : Fin 5, -Complex.log (1 - standardRoot A i * (q : ℂ) ^ (-(σ : ℂ)))).im = 0 := by
  have hqpos : 0 < q := by linarith
  set x : ℝ := q ^ (-σ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hqpos _
  have hx_lt1 : x < 1 := by
    calc
      x = q ^ (-σ) := rfl
      _ < q ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
      _ = 1 := Real.rpow_zero _
  have hcpow : (q : ℂ) ^ (-(σ : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow hqpos.le]
  have hpair_im : ∀ (u : ℂˣ), ‖(u : ℂ)‖ = 1 →
      (-Complex.log (1 - (u : ℂ) * (x : ℂ)) +
        -Complex.log (1 - ((u⁻¹ : ℂˣ) : ℂ) * (x : ℂ))).im = 0 := fun u hu ↦ by
    have hcf : starRingEnd ℂ (1 - (u : ℂ) * (x : ℂ)) = 1 - ((u⁻¹ : ℂˣ) : ℂ) * (x : ℂ) := by
      rw [map_sub, map_one, map_mul, unit_conj_eq_inv hu, Complex.conj_ofReal]
    have hre_pos : 0 < (1 - (u : ℂ) * (x : ℂ)).re := by
      have hle : ((u : ℂ) * (x : ℂ)).re ≤ ‖(u : ℂ) * (x : ℂ)‖ := Complex.re_le_norm _
      rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hle
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have harg_ne : (1 - (u : ℂ) * (x : ℂ)).arg ≠ Real.pi := fun hpi ↦
      by linarith [(Complex.arg_eq_pi_iff.mp hpi).1]
    rw [← hcf, Complex.log_conj _ harg_ne]
    simp only [Complex.add_im, Complex.neg_im, Complex.conj_im]; ring
  have h0_im : (-Complex.log (1 - (x : ℂ))).im = 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log (by linarith)]; simp
  rw [Fin.sum_univ_five, hcpow]
  simp only [standardRoot_zero, standardRoot_one, standardRoot_two, standardRoot_three,
    standardRoot_four, one_mul]
  have h1 := hpair_im A.ratio1 (norm_standardRoot_eq_one_of_ramanujan hA 1)
  have h2 := hpair_im A.ratio2 (norm_standardRoot_eq_one_of_ramanujan hA 3)
  have hre : -Complex.log (1 - (x : ℂ)) +
      -Complex.log (1 - (A.ratio1 : ℂ) * (x : ℂ)) +
      -Complex.log (1 - ((A.ratio1⁻¹ : ℂˣ) : ℂ) * (x : ℂ)) +
      -Complex.log (1 - (A.ratio2 : ℂ) * (x : ℂ)) +
      -Complex.log (1 - ((A.ratio2⁻¹ : ℂˣ) : ℂ) * (x : ℂ)) =
      -Complex.log (1 - (x : ℂ)) +
      (-Complex.log (1 - (A.ratio1 : ℂ) * (x : ℂ)) +
        -Complex.log (1 - ((A.ratio1⁻¹ : ℂˣ) : ℂ) * (x : ℂ))) +
      (-Complex.log (1 - (A.ratio2 : ℂ) * (x : ℂ)) +
        -Complex.log (1 - ((A.ratio2⁻¹ : ℂˣ) : ℂ) * (x : ℂ))) := by ring
  rw [hre, Complex.add_im, Complex.add_im, h0_im, h1, h2]; ring

/-- **Strict Positivity of the Global Standard Euler Product on $(1, \infty)$ under Ramanujan**:
if every unramified local parameter $A_p$ is Ramanujan and $\sigma > 1$, then
$\prod_{p \notin S_{\mathrm{bad}}} L_p(\sigma, A_p, \mathrm{std})$ is a strictly positive real
number. -/
theorem standardEulerProduct_pos_real_of_ramanujan (bad : Finset ℕ) (A : ℕ → GSp4Satake ℂ)
    (r : ℕ → ℝ) (hR : ∀ p : ℕ, p.Prime → p ∉ bad → IsRamanujanSatake (A p) (r p))
    {σ : ℝ} (hσ : 1 < σ) :
    (∏' n : ℕ, standardEulerTerm bad A (σ : ℂ) n).im = 0 ∧
      0 < (∏' n : ℕ, standardEulerTerm bad A (σ : ℂ) n).re := by
  have hbd : ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i : Fin 5, ‖standardRoot (A p) i‖ ≤ (p : ℝ) ^ (0 : ℝ) :=
    fun p hp hnb i ↦ by
      rw [Real.rpow_zero, norm_standardRoot_eq_one_of_ramanujan (hR p hp hnb) i]
  have hres := standardEulerProduct_hasProd_and_ne_zero bad A hbd
    (show (0 : ℝ) + 1 < (σ : ℂ).re by simpa using hσ)
  have hreal_log : ∀ n : ℕ, (standardLogTerm bad A (σ : ℂ) n).im = 0 := fun n ↦ by
    by_cases hn : n.Prime ∧ n ∉ bad
    · have hcond : (n.Prime ∧ n ∉ bad) ↔ True := iff_true_intro hn
      simp only [standardLogTerm, hcond, ↓reduceIte]
      exact standardLog_im_zero_of_ramanujan (hR n hn.1 hn.2)
        (show (1 : ℝ) < (n : ℝ) by exact_mod_cast hn.1.one_lt) (by linarith)
    · simp [standardLogTerm, hn]
  have hsum_im : (∑' n : ℕ, standardLogTerm bad A (σ : ℂ) n).im = 0 := by
    have hs := (standardLogTerm_summable_norm bad A hbd
      (show (0 : ℝ) + 1 < (σ : ℂ).re by simpa using hσ)).of_norm
    rw [Complex.im_tsum hs]; simp [hreal_log]
  rw [hres.2.1, Complex.exp_im, Complex.exp_re, hsum_im, Real.sin_zero, Real.cos_zero,
    mul_zero, mul_one]
  exact ⟨rfl, Real.exp_pos _⟩

end PositivityAndConvergenceSection

/-! ### 4. Critical Integer Values $s = 1, \dots, k - 2$ (B\"ocherer--Schmidt) -/

section BochererSchmidtCriticalSection

/-- Real archimedean Gamma factor $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2} \Gamma(s/2)$. -/
noncomputable def archGammaR (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)

/-- Complex archimedean Gamma factor $\Gamma_{\mathbb{C}}(s) = 2 (2\pi)^{-s} \Gamma(s)$. -/
noncomputable def archGammaC (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s

/-- Degree-$5$ standard archimedean Gamma factor for genus-$2$ Siegel cusp forms of weight $k$
and quadratic twist parity $\delta \in \mathrm{Fin}\,2$ ($\chi(-1) = (-1)^\delta$):
$\Gamma_{\mathrm{std}}(s; k, \delta) =
  \Gamma_{\mathbb{R}}(s + \delta)\, \Gamma_{\mathbb{C}}(s + k - 1)\,
  \Gamma_{\mathbb{C}}(s + k - 2)$. -/
noncomputable def standardArchGamma (k : ℤ) (δ : Fin 2) (s : ℂ) : ℂ :=
  archGammaR (s + (δ.val : ℂ)) * archGammaC (s + (k : ℂ) - 1) * archGammaC (s + (k : ℂ) - 2)

/-- Right-half critical integer range $1 \le m \le k - 2$ for genus-$2$ Siegel cusp forms of
weight $k$. -/
def IsRightCriticalStandard (k m : ℤ) : Prop :=
  1 ≤ m ∧ m ≤ k - 2

/-- Equivalence characterizing `IsRightCriticalStandard`. -/
theorem isRightCriticalStandard_iff (k m : ℤ) :
    IsRightCriticalStandard k m ↔ 1 ≤ m ∧ m ≤ k - 2 := by
  rfl

/-- Full Deligne--B\"ocherer--Schmidt critical integer condition for $L(s, F \otimes \chi,
\mathrm{std})$ of weight $k$ and parity $\delta \in \mathrm{Fin}\,2$:
$3 - k \le m \le k - 2$ with $m \equiv \delta \pmod 2$ for $m \ge 1$ and
$m \equiv 1 - \delta \pmod 2$ for $m \le 0$. -/
def IsBochererSchmidtCritical (k : ℤ) (δ : Fin 2) (m : ℤ) : Prop :=
  3 - k ≤ m ∧ m ≤ k - 2 ∧
    ((1 ≤ m ∧ m % 2 = (δ.val : ℤ)) ∨ (m ≤ 0 ∧ m % 2 = 1 - (δ.val : ℤ)))

/-- Equivalence characterizing `IsBochererSchmidtCritical`. -/
theorem isBochererSchmidtCritical_iff (k : ℤ) (δ : Fin 2) (m : ℤ) :
    IsBochererSchmidtCritical k δ m ↔
      3 - k ≤ m ∧ m ≤ k - 2 ∧
        ((1 ≤ m ∧ m % 2 = (δ.val : ℤ)) ∨ (m ≤ 0 ∧ m % 2 = 1 - (δ.val : ℤ))) := by
  rfl

/-- Reflection symmetry $m \leftrightarrow 1 - m$ of the B\"ocherer--Schmidt critical set. -/
theorem isBochererSchmidtCritical_reflect_iff (k : ℤ) (δ : Fin 2) (m : ℤ) :
    IsBochererSchmidtCritical k δ (1 - m) ↔ IsBochererSchmidtCritical k δ m := by
  have hδ : δ.val = 0 ∨ δ.val = 1 := by omega
  simp only [IsBochererSchmidtCritical]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by omega, by omega, ?_⟩ <;>
    rcases h3 with ⟨hm, hmod⟩ | ⟨hm, hmod⟩ <;> rcases hδ with hd | hd
  · right; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩
  · left; exact ⟨by omega, by omega⟩
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩
  · left; exact ⟨by omega, by omega⟩
  · left; exact ⟨by omega, by omega⟩

/-- Every integer $m \in \{1, \dots, k - 2\}$ is B\"ocherer--Schmidt critical for the unique
character parity $\delta = (m \bmod 2) \in \mathrm{Fin}\,2$. -/
theorem exists_unique_parity_of_rightCritical {k m : ℤ} (hm : IsRightCriticalStandard k m) :
    ∃! δ : Fin 2, IsBochererSchmidtCritical k δ m := by
  have hm1 : 1 ≤ m := hm.1
  have hm2 : m ≤ k - 2 := hm.2
  have hlow : 3 - k ≤ m := by omega
  by_cases heven : m % 2 = 0
  · refine ⟨0, ⟨hlow, hm2, Or.inl ⟨hm1, heven⟩⟩, fun δ hδ ↦ ?_⟩
    rcases hδ.2.2 with ⟨_, hmod⟩ | ⟨hle, _⟩
    · ext; omega
    · omega
  · have hodd : m % 2 = 1 := by omega
    refine ⟨1, ⟨hlow, hm2, Or.inl ⟨hm1, hodd⟩⟩, fun δ hδ ↦ ?_⟩
    rcases hδ.2.2 with ⟨_, hmod⟩ | ⟨hle, _⟩
    · ext; omega
    · omega

private lemma int_cast_ne_neg_nat_iff (a : ℤ) :
    (∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ)) ↔ 1 ≤ a := by
  constructor
  · intro h
    by_contra hle; push Not at hle
    specialize h (-a).toNat
    have hi : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    exact h (by exact_mod_cast (show a = -(((-a).toNat : ℤ)) by omega))
  · intro h1 n hEq
    have hi : a = -(n : ℤ) := by exact_mod_cast hEq
    omega

private lemma half_int_ne_neg_nat_iff (a : ℤ) :
    (∀ n : ℕ, (a : ℂ) / 2 ≠ -(n : ℂ)) ↔ (1 ≤ a ∨ a % 2 = 1) := by
  constructor
  · intro h
    by_contra hnot; push Not at hnot
    set t : ℕ := (-a / 2).toNat
    have ht : (t : ℤ) = -a / 2 := Int.toNat_of_nonneg (by omega)
    have haC : (a : ℂ) = -2 * (t : ℂ) := by exact_mod_cast (show a = -2 * (t : ℤ) by omega)
    exact h t (by rw [haC]; ring)
  · intro hor n hEq
    have h2 : (a : ℂ) = -2 * (n : ℂ) := by
      have hmul := congrArg (fun z : ℂ ↦ z * 2) hEq
      simp only [div_mul_cancel₀ _ (show (2 : ℂ) ≠ 0 by norm_num)] at hmul
      linear_combination hmul
    have hi : a = -2 * (n : ℤ) := by exact_mod_cast h2
    omega

/-- **Deligne--B\"ocherer--Schmidt Pole-Freeness Characterization**:
for any weight $k \in \mathbb{Z}$ and twist parity $\delta \in \mathrm{Fin}\,2$, an integer
$m \in \mathbb{Z}$ satisfies `IsBochererSchmidtCritical k δ m` if and only if none of the six
`Complex.Gamma` factors in $\Gamma_{\mathrm{std}}(s; k, \delta)$ and
$\Gamma_{\mathrm{std}}(1 - s; k, \delta)$ has a pole at $s = m$. -/
theorem isBochererSchmidtCritical_iff_no_gamma_poles (k : ℤ) (δ : Fin 2) (m : ℤ) :
    IsBochererSchmidtCritical k δ m ↔
      (∀ n : ℕ, ((m : ℂ) + (δ.val : ℂ)) / 2 ≠ -(n : ℂ)) ∧
        (∀ n : ℕ, (m : ℂ) + (k : ℂ) - 1 ≠ -(n : ℂ)) ∧
        (∀ n : ℕ, (m : ℂ) + (k : ℂ) - 2 ≠ -(n : ℂ)) ∧
        (∀ n : ℕ, ((1 - (m : ℂ)) + (δ.val : ℂ)) / 2 ≠ -(n : ℂ)) ∧
        (∀ n : ℕ, (1 - (m : ℂ)) + (k : ℂ) - 1 ≠ -(n : ℂ)) ∧
        (∀ n : ℕ, (1 - (m : ℂ)) + (k : ℂ) - 2 ≠ -(n : ℂ)) := by
  have hcast1 : ((m : ℂ) + (δ.val : ℂ)) = (((m + (δ.val : ℤ)) : ℤ) : ℂ) := by push_cast; rfl
  have hcast2 : (m : ℂ) + (k : ℂ) - 1 = (((m + k - 1 : ℤ)) : ℂ) := by push_cast; rfl
  have hcast3 : (m : ℂ) + (k : ℂ) - 2 = (((m + k - 2 : ℤ)) : ℂ) := by push_cast; rfl
  have hcast4 : ((1 - (m : ℂ)) + (δ.val : ℂ)) = (((1 - m + (δ.val : ℤ)) : ℤ) : ℂ) := by
    push_cast; rfl
  have hcast5 : (1 - (m : ℂ)) + (k : ℂ) - 1 = (((k - m : ℤ)) : ℂ) := by push_cast; ring
  have hcast6 : (1 - (m : ℂ)) + (k : ℂ) - 2 = (((k - m - 1 : ℤ)) : ℂ) := by push_cast; ring
  rw [hcast1, hcast2, hcast3, hcast4, hcast5, hcast6, half_int_ne_neg_nat_iff,
    int_cast_ne_neg_nat_iff, int_cast_ne_neg_nat_iff, half_int_ne_neg_nat_iff,
    int_cast_ne_neg_nat_iff, int_cast_ne_neg_nat_iff]
  have hδ : δ.val = 0 ∨ δ.val = 1 := by omega
  simp only [IsBochererSchmidtCritical]
  constructor
  · rintro ⟨hlow, hhigh, hpar⟩
    refine ⟨?_, by omega, by omega, ?_, by omega, by omega⟩
    · rcases hpar with ⟨_, hmod⟩ | ⟨_, hmod⟩ <;> rcases hδ with hd | hd <;> omega
    · rcases hpar with ⟨_, hmod⟩ | ⟨_, hmod⟩ <;> rcases hδ with hd | hd <;> omega
  · rintro ⟨hr1, _, hc2, hr2, _, hc4⟩
    refine ⟨by omega, by omega, ?_⟩
    rcases hδ with hd | hd <;> omega

private lemma archGammaR_diff_ne_zero {z : ℂ} (hz : ∀ n : ℕ, z / 2 ≠ -(n : ℂ)) :
    DifferentiableAt ℂ archGammaR z ∧ archGammaR z ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ (-s / 2)) z :=
    ((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)
  have hgam : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s / 2)) z :=
    (Complex.differentiableAt_Gamma (z / 2) hz).comp z (differentiableAt_id.div_const 2)
  exact ⟨hpow.mul hgam, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
    (Complex.Gamma_ne_zero hz)⟩

private lemma archGammaC_diff_ne_zero {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    DifferentiableAt ℂ archGammaC z ∧ archGammaC z ≠ 0 := by
  have h2pi : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-s)) z :=
    (differentiableAt_id.neg).const_cpow (Or.inl h2pi)
  exact ⟨((differentiableAt_const (2 : ℂ)).mul hpow).mul (Complex.differentiableAt_Gamma z hz),
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)))
      (Complex.Gamma_ne_zero hz)⟩

private lemma standardArchGamma_diff_of_poles (k : ℤ) (δ : Fin 2) {z : ℂ}
    (hr : ∀ n : ℕ, (z + (δ.val : ℂ)) / 2 ≠ -(n : ℂ))
    (hc1 : ∀ n : ℕ, z + (k : ℂ) - 1 ≠ -(n : ℂ))
    (hc2 : ∀ n : ℕ, z + (k : ℂ) - 2 ≠ -(n : ℂ)) :
    DifferentiableAt ℂ (standardArchGamma k δ) z ∧ standardArchGamma k δ z ≠ 0 := by
  obtain ⟨hdr, hnr⟩ := archGammaR_diff_ne_zero hr
  obtain ⟨hdc1, hnc1⟩ := archGammaC_diff_ne_zero hc1
  obtain ⟨hdc2, hnc2⟩ := archGammaC_diff_ne_zero hc2
  have ha : DifferentiableAt ℂ (fun s : ℂ ↦ archGammaR (s + (δ.val : ℂ))) z :=
    hdr.comp z (differentiableAt_id.add (differentiableAt_const _))
  have hb : DifferentiableAt ℂ (fun s : ℂ ↦ archGammaC (s + (k : ℂ) - 1)) z :=
    hdc1.comp z ((differentiableAt_id.add (differentiableAt_const _)).sub
      (differentiableAt_const _))
  have hc : DifferentiableAt ℂ (fun s : ℂ ↦ archGammaC (s + (k : ℂ) - 2)) z :=
    hdc2.comp z ((differentiableAt_id.add (differentiableAt_const _)).sub
      (differentiableAt_const _))
  exact ⟨(ha.mul hb).mul hc, mul_ne_zero (mul_ne_zero hnr hnc1) hnc2⟩

/-- **Holomorphicity and Nonvanishing of $\Gamma_{\mathrm{std}}$ at Every Critical Integer**:
at every B\"ocherer--Schmidt critical integer $m$, both $\Gamma_{\mathrm{std}}(s; k, \delta)$
and $\Gamma_{\mathrm{std}}(1 - s; k, \delta)$ are complex differentiable and nonzero at $s = m$.
-/
theorem standardArchGamma_differentiableAt_and_ne_zero_of_critical (k : ℤ) (δ : Fin 2) {m : ℤ}
    (hcrit : IsBochererSchmidtCritical k δ m) :
    DifferentiableAt ℂ (standardArchGamma k δ) (m : ℂ) ∧
      standardArchGamma k δ (m : ℂ) ≠ 0 ∧
      DifferentiableAt ℂ (fun s : ℂ ↦ standardArchGamma k δ (1 - s)) (m : ℂ) ∧
      standardArchGamma k δ (1 - (m : ℂ)) ≠ 0 := by
  obtain ⟨hr1, hc1, hc2, hr2, hc3, hc4⟩ :=
    (isBochererSchmidtCritical_iff_no_gamma_poles k δ m).mp hcrit
  obtain ⟨hd1, hn1⟩ := standardArchGamma_diff_of_poles k δ hr1 hc1 hc2
  obtain ⟨hd2, hn2⟩ := standardArchGamma_diff_of_poles k δ hr2 hc3 hc4
  have hsub : DifferentiableAt ℂ (fun s : ℂ ↦ (1 : ℂ) - s) (m : ℂ) :=
    (differentiableAt_const _).sub differentiableAt_id
  exact ⟨hd1, hn1, hd2.comp (m : ℂ) hsub, hn2⟩

/-- **Explicit Factorial Evaluation of $\Gamma_{\mathrm{std}}(m; k, \delta)$ at Right-Half Critical
Integers**: for $m \in \{1, \dots, k - 2\}$ with $m \equiv \delta \pmod 2$, writing
$a = (m + \delta)/2 - 1$, $b = m + k - 2$, and $c = m + k - 3$,
$\Gamma_{\mathrm{std}}(m; k, \delta) =
  4 \, \pi^{-(a + 1)} (2\pi)^{-(b + 1)} (2\pi)^{-(c + 1)} \, a! \, b! \, c!$. -/
theorem standardArchGamma_eval_right_critical {k m : ℤ} {δ : Fin 2}
    (hm : IsRightCriticalStandard k m) (hpar : m % 2 = (δ.val : ℤ)) :
    let a : ℕ := ((m + (δ.val : ℤ)) / 2 - 1).toNat
    let b : ℕ := (m + k - 2).toNat
    let c : ℕ := (m + k - 3).toNat
    standardArchGamma k δ (m : ℂ) =
      4 * (Real.pi : ℂ) ^ (-((a + 1 : ℕ) : ℂ)) *
        (2 * (Real.pi : ℂ)) ^ (-((b + 1 : ℕ) : ℂ)) *
        (2 * (Real.pi : ℂ)) ^ (-((c + 1 : ℕ) : ℂ)) *
        ((a.factorial : ℂ) * (b.factorial : ℂ) * (c.factorial : ℂ)) := by
  intro a b c
  have hm1 : 1 ≤ m := hm.1
  have hm2 : m ≤ k - 2 := hm.2
  have ha_eq : ((m : ℂ) + (δ.val : ℂ)) / 2 = (a : ℂ) + 1 := by
    have hi : m + (δ.val : ℤ) = 2 * ((a : ℤ) + 1) := by
      have hnn : 0 ≤ (m + (δ.val : ℤ)) / 2 - 1 := by omega
      have hto : (a : ℤ) = (m + (δ.val : ℤ)) / 2 - 1 := Int.toNat_of_nonneg hnn
      omega
    have hC : (m : ℂ) + (δ.val : ℂ) = 2 * ((a : ℂ) + 1) := by exact_mod_cast hi
    rw [hC, mul_div_cancel_left₀ _ (by norm_num)]
  have hb_eq : (m : ℂ) + (k : ℂ) - 1 = (b : ℂ) + 1 := by
    have hto : (b : ℤ) = m + k - 2 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (show m + k - 1 = (b : ℤ) + 1 by omega)
  have hc_eq : (m : ℂ) + (k : ℂ) - 2 = (c : ℂ) + 1 := by
    have hto : (c : ℤ) = m + k - 3 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (show m + k - 2 = (c : ℤ) + 1 by omega)
  have hneg_a : -((m : ℂ) + (δ.val : ℂ)) / 2 = -((a + 1 : ℕ) : ℂ) := by
    rw [neg_div, ha_eq]; push_cast; rfl
  have hneg_b : -((m : ℂ) + (k : ℂ) - 1) = -((b + 1 : ℕ) : ℂ) := by
    rw [hb_eq]; push_cast; rfl
  have hneg_c : -((m : ℂ) + (k : ℂ) - 2) = -((c + 1 : ℕ) : ℂ) := by
    rw [hc_eq]; push_cast; rfl
  rw [standardArchGamma, archGammaR, archGammaC, archGammaC, hneg_a, hneg_b, hneg_c,
    ha_eq, hb_eq, hc_eq, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial]
  ring

/-- B\"ocherer--Schmidt $\pi$-period exponent $2k + 3m - 3$ for the degree-$5$ standard
$L$-value $L(m, F \otimes \chi, \mathrm{std}) / (\pi^{2k + 3m - 3} \langle F, F \rangle)$ at
right-half critical integer $m \in \{1, \dots, k - 2\}$. -/
def bochererSchmidtPeriodExp (k m : ℤ) : ℤ :=
  2 * k + 3 * m - 3

/-- Boundary evaluations of the B\"ocherer--Schmidt period exponent:
$2k$ at $m = 1$ and $5k - 9$ at the rightmost critical integer $m = k - 2$. -/
theorem bochererSchmidtPeriodExp_endpoints (k : ℤ) :
    bochererSchmidtPeriodExp k 1 = 2 * k ∧
      bochererSchmidtPeriodExp k (k - 2) = 5 * k - 9 := by
  constructor <;> (simp only [bochererSchmidtPeriodExp]; ring)

/-- Self-dual $s \leftrightarrow 1 - s$ functional equation predicate for a completed standard
$L$-function $\Lambda(s, F \otimes \chi, \mathrm{std}) = \Gamma_{\mathrm{std}}(s; k, \delta)
L(s, F \otimes \chi, \mathrm{std})$ with conductor $N > 0$ and sign $\varepsilon \in \{\pm 1\}$.
-/
def HasStandardFuncEq (L : ℂ → ℂ) (k : ℤ) (δ : Fin 2) (N : ℝ) (eps : ℂ) : Prop :=
  (eps = 1 ∨ eps = -1) ∧
    ∀ s : ℂ,
      (N : ℂ) ^ (s / 2) * standardArchGamma k δ s * L s =
        eps * (N : ℂ) ^ ((1 - s) / 2) * standardArchGamma k δ (1 - s) * L (1 - s)

/-- Critical-value reflection formula: under `HasStandardFuncEq`, the value $L(1 - m)$ at the
left-half critical integer $1 - m$ is uniquely determined from $L(m)$ by the nonzero ratio of
archimedean Gamma factors. -/
theorem standardFuncEq_critical_value_ratio {L : ℂ → ℂ} {k : ℤ} {δ : Fin 2}
    {N : ℝ} (hN : 0 < N) {eps : ℂ} (hfe : HasStandardFuncEq L k δ N eps)
    {m : ℤ} (hcrit : IsBochererSchmidtCritical k δ m) :
    L (1 - (m : ℂ)) =
      eps * (N : ℂ) ^ ((m : ℂ) - 1 / 2) *
        (standardArchGamma k δ (m : ℂ) / standardArchGamma k δ (1 - (m : ℂ))) * L (m : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hG := (standardArchGamma_differentiableAt_and_ne_zero_of_critical k δ hcrit).2.2.2
  have heps2 : eps * eps = 1 := by rcases hfe.1 with rfl | rfl <;> norm_num
  have hpow : (N : ℂ) ^ ((m : ℂ) / 2) =
      (N : ℂ) ^ ((m : ℂ) - 1 / 2) * (N : ℂ) ^ ((1 - (m : ℂ)) / 2) := by
    rw [← Complex.cpow_add _ _ hN0]; congr 1; ring
  have hN1m : (N : ℂ) ^ ((1 - (m : ℂ)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
  have hmul := congrArg (fun z : ℂ ↦ eps * z) (hfe.2 (m : ℂ))
  have hstep : (N : ℂ) ^ ((1 - (m : ℂ)) / 2) * standardArchGamma k δ (1 - (m : ℂ)) *
      L (1 - (m : ℂ)) =
      eps * (N : ℂ) ^ ((m : ℂ) / 2) * standardArchGamma k δ (m : ℂ) * L (m : ℂ) := by
    linear_combination -hmul - ((N : ℂ) ^ ((1 - (m : ℂ)) / 2) *
      standardArchGamma k δ (1 - (m : ℂ)) * L (1 - (m : ℂ))) * heps2
  rw [hpow] at hstep
  apply mul_left_cancel₀ (mul_ne_zero hN1m hG)
  calc
    (N : ℂ) ^ ((1 - (m : ℂ)) / 2) * standardArchGamma k δ (1 - (m : ℂ)) * L (1 - (m : ℂ))
        = eps * ((N : ℂ) ^ ((m : ℂ) - 1 / 2) * (N : ℂ) ^ ((1 - (m : ℂ)) / 2)) *
            standardArchGamma k δ (m : ℂ) * L (m : ℂ) := hstep
    _ = (N : ℂ) ^ ((1 - (m : ℂ)) / 2) * standardArchGamma k δ (1 - (m : ℂ)) *
          (eps * (N : ℂ) ^ ((m : ℂ) - 1 / 2) *
            (standardArchGamma k δ (m : ℂ) / standardArchGamma k δ (1 - (m : ℂ))) *
            L (m : ℂ)) := by field_simp [hG]

end BochererSchmidtCriticalSection

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
