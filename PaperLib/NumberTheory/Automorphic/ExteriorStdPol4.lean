module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic

/-!
# Degree-5 Standard Euler Polynomials and Trace-Free Exterior Square for GSp(4)

Local algebraic and archimedean theory of the degree-$5$ standard Euler polynomial $Z_{F, p}(X)$
attached to genus-$2$ Siegel modular eigenforms and unramified Satake parameters of
$\mathrm{GSp}_4$, following A. N. Andrianov (*Math. USSR-Sb.* **32**, 1977, 297--348) and
S. Böcherer and R. Schmidt (*Ann. Inst. Fourier* **50**, 2000, 1375--1443, Sections 1--3).

1. **Symplectic spinor matrices and the $6 = 5 \oplus 1$ exterior-square decomposition**:
   The $4 \times 4$ diagonal spinor matrix preserves $J_4$ up to $\mu = \alpha_0^2 \alpha_1
   \alpha_2$ with determinant $\mu^2$, and twisting $\Lambda^2(K^4)$ by $\mu^{-1}$ factors its
   degree-$6$ reverse characteristic polynomial into $(1 - X)\,Z_{F, p}(X)$.
2. **Similitude-twist invariance, Weyl symmetries, and skew-palindromic self-duality**:
   Scaling $\alpha_0 \mapsto c \alpha_0$ and applying hyperoctahedral Weyl reflections preserve
   $Z_{F, p}(X)$, which satisfies $c_{5 - i} = -c_i$ and $X^5 Z_{F, p}(X^{-1}) = -Z_{F, p}(X)$.
3. **Böcherer--Schmidt exterior-square Hecke coefficient formula**:
   Normalized spinor elementary symmetric ratios $(A_1, A_2)$ identify the Böcherer--Schmidt
   quintic with $Z_{F, p}(X)$ and match classical weight-$k$ genus-$2$ Hecke eigenvalues.
4. **Yoshida lift factorization**:
   Embedding $\mathrm{GL}_2 \times \mathrm{GL}_2$ Satake parameters factors $Z_{Y(f_1, f_2), p}(X)
   = (1 - X)\,L_p(X, f_1 \times f_2)^{-1}$, with diagonal $\mathrm{Sym}^2$ specialization.
5. **Archimedean positivity, Cauchy--MacMahon series, ground realizations, and sharpness**:
   Exponent bounds $p^{-\sigma} \le |\alpha_i| \le p^\sigma$ ($0 \le \sigma < s$) yield strict
   positivity and `HasSum`/`Summable` convergence, paired with ground evaluations and sharpness.
-/

@[expose] public section

namespace NumberTheory.Automorphic.ExteriorStdPol4

open Polynomial Matrix Finset

/-! ### Symplectic spinor matrices and the 6 = 5 + 1 exterior-square decomposition -/

/-- Unramified Satake parameters $(\alpha_0, \alpha_1, \alpha_2)$ for $\mathrm{GSp}_4$. -/
structure GSp4SatakeParam (K : Type*) where
  /-- Base spinor root parameter $\alpha_0$. -/
  alpha0 : K
  /-- First symplectic root parameter $\alpha_1$. -/
  alpha1 : K
  /-- Second symplectic root parameter $\alpha_2$. -/
  alpha2 : K

/-- Similitude character eigenvalue $\mu(S) = \alpha_0^2 \alpha_1 \alpha_2$ of $S$. -/
def similitudeChar {K : Type*} [CommRing K] (S : GSp4SatakeParam K) : K :=
  S.alpha0 ^ 2 * S.alpha1 * S.alpha2

/-- Similitude character evaluation on an explicit constructor triple. -/
@[scoped simp] theorem similitudeChar_mk {K : Type*} [CommRing K] (a0 a1 a2 : K) :
    similitudeChar ⟨a0, a1, a2⟩ = a0 ^ 2 * a1 * a2 := rfl

/-- Nonvanishing of the similitude character when all three Satake coordinates are nonzero. -/
theorem similitudeChar_ne_zero {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) : similitudeChar S ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) h1) h2

/-- Standard $4 \times 4$ alternating symplectic matrix $J_4$ pairing $(0, 3)$ and $(1, 2)$. -/
def symplecticForm4 (K : Type*) [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 3 then 1 else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 1 then -1 else if i = 3 ∧ j = 0 then -1 else 0

/-- Skew-symmetry $J_4^{\mathsf{T}} = -J_4$ of the standard $4 \times 4$ symplectic matrix. -/
theorem symplecticForm4_transpose (K : Type*) [CommRing K] :
    (symplecticForm4 K).transpose = -symplecticForm4 K := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [symplecticForm4]

/-- Complex-structure identity $J_4^2 = -I_4$ for the $4 \times 4$ symplectic form. -/
theorem symplecticForm4_sq (K : Type*) [CommRing K] :
    symplecticForm4 K * symplecticForm4 K = -1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i
  all_goals fin_cases j
  all_goals simp [symplecticForm4]

/-- Unit determinant $\det(J_4) = 1$ of the standard $4 \times 4$ symplectic form. -/
theorem det_symplecticForm4 (K : Type*) [CommRing K] :
    (symplecticForm4 K).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h0 : symplecticForm4 K 0 0 = 0 := by simp [symplecticForm4]
  have h1 : symplecticForm4 K 0 1 = 0 := by simp [symplecticForm4]
  have h2 : symplecticForm4 K 0 2 = 0 := by simp [symplecticForm4]
  have h3 : symplecticForm4 K 0 3 = 1 := by simp [symplecticForm4]
  rw [h0, h1, h2, h3]
  simp only [mul_zero, zero_mul, zero_add, mul_one]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  have s1 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have s2 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have g0 : ((symplecticForm4 K).submatrix Fin.succ (Fin.succAbove 3)) 0 0 = 0 := by
    simp [symplecticForm4]
  have g1 : ((symplecticForm4 K).submatrix Fin.succ (Fin.succAbove 3)) 0 1 = 0 := by
    simp [symplecticForm4, s1]
  have g2 : ((symplecticForm4 K).submatrix Fin.succ (Fin.succAbove 3)) 0 2 = 1 := by
    simp [symplecticForm4, s2]
  rw [g0, g1, g2]
  simp only [mul_zero, zero_mul, zero_add, mul_one]
  rw [Matrix.det_fin_two]
  have t1 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
  dsimp [symplecticForm4, s1, t1]
  norm_num

/-- Four-tuple of spinor Satake eigenvalues
$(\alpha_0, \alpha_0 \alpha_1, \alpha_0 \alpha_2, \alpha_0 \alpha_1 \alpha_2)$. -/
def spinorEigenvec {K : Type*} [CommRing K] (S : GSp4SatakeParam K) : Fin 4 → K :=
  ![S.alpha0, S.alpha0 * S.alpha1, S.alpha0 * S.alpha2, S.alpha0 * S.alpha1 * S.alpha2]

/-- Diagonal $4 \times 4$ spinor Satake matrix attached to $S$. -/
def spinorDiagMatrix {K : Type*} [CommRing K] (S : GSp4SatakeParam K) :
    Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal (spinorEigenvec S)

/-- Symplectic similitude relation $D^{\mathsf{T}} J_4 D = \mu(S)\,J_4$ certifying membership of
the diagonal spinor matrix in $\mathrm{GSp}_4(K)$. -/
theorem spinorDiag_mem_gsp4 {K : Type*} [CommRing K] (S : GSp4SatakeParam K) :
    (spinorDiagMatrix S).transpose * symplecticForm4 K * spinorDiagMatrix S =
      similitudeChar S • symplecticForm4 K := by
  rw [spinorDiagMatrix, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i
  all_goals fin_cases j
  all_goals dsimp [symplecticForm4, spinorEigenvec, similitudeChar]
  all_goals ring

/-- Determinant identity $\det(\mathrm{spin}(S)) = \mu(S)^2$ for the spinor Satake matrix. -/
theorem det_spinorDiagMatrix {K : Type*} [CommRing K] (S : GSp4SatakeParam K) :
    (spinorDiagMatrix S).det = similitudeChar S ^ 2 := by
  rw [spinorDiagMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
  dsimp [spinorEigenvec, similitudeChar]
  ring

/-- Trace $e_1(\beta)$ of the $4 \times 4$ spinor Satake matrix. -/
def spinorTrace {K : Type*} [CommRing K] (S : GSp4SatakeParam K) : K :=
  (spinorDiagMatrix S).trace

/-- Factored product formula $\mathrm{tr}(\mathrm{spin}(S)) = \alpha_0 (1 + \alpha_1)(1 + \alpha_2)$
for the spinor trace. -/
theorem spinorTrace_eq {K : Type*} [CommRing K] (S : GSp4SatakeParam K) :
    spinorTrace S = S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2) := by
  rw [spinorTrace, spinorDiagMatrix, Matrix.trace_diagonal, Fin.sum_univ_four]
  dsimp [spinorEigenvec]
  ring

/-- Six-tuple of pairwise wedge eigenvalues $(\beta_0 \beta_1, \beta_0 \beta_2, \beta_0 \beta_3,
\beta_1 \beta_2, \beta_1 \beta_3, \beta_2 \beta_3)$ on $\Lambda^2(K^4)$. -/
def exterior2Eigenvec {K : Type*} [CommRing K] (S : GSp4SatakeParam K) : Fin 6 → K :=
  ![spinorEigenvec S 0 * spinorEigenvec S 1,
    spinorEigenvec S 0 * spinorEigenvec S 2,
    spinorEigenvec S 0 * spinorEigenvec S 3,
    spinorEigenvec S 1 * spinorEigenvec S 2,
    spinorEigenvec S 1 * spinorEigenvec S 3,
    spinorEigenvec S 2 * spinorEigenvec S 3]

/-- Monomial expansion of the $6$ exterior-square eigenvalues in $(\alpha_0, \alpha_1, \alpha_2)$.
-/
theorem exterior2Eigenvec_eq {K : Type*} [CommRing K] (S : GSp4SatakeParam K) :
    exterior2Eigenvec S =
      ![S.alpha0 ^ 2 * S.alpha1,
        S.alpha0 ^ 2 * S.alpha2,
        S.alpha0 ^ 2 * S.alpha1 * S.alpha2,
        S.alpha0 ^ 2 * S.alpha1 * S.alpha2,
        S.alpha0 ^ 2 * S.alpha1 ^ 2 * S.alpha2,
        S.alpha0 ^ 2 * S.alpha1 * S.alpha2 ^ 2] := by
  ext k
  fin_cases k
  all_goals dsimp [exterior2Eigenvec, spinorEigenvec]
  all_goals ring

/-- Diagonal $6 \times 6$ representation matrix of the spinor Satake operator on
$\Lambda^2(K^4)$. -/
def exterior2DiagMatrix {K : Type*} [CommRing K] (S : GSp4SatakeParam K) :
    Matrix (Fin 6) (Fin 6) K :=
  Matrix.diagonal (exterior2Eigenvec S)

/-- Exterior-square Newton identity $2\,\mathrm{tr}(\Lambda^2 D) = (\mathrm{tr}\,D)^2 -
\mathrm{tr}(D^2)$ for the diagonal spinor Satake matrix $D$. -/
theorem two_mul_trace_exterior2DiagMatrix {K : Type*} [CommRing K] (S : GSp4SatakeParam K) :
    2 * (exterior2DiagMatrix S).trace =
      spinorTrace S ^ 2 - (spinorDiagMatrix S * spinorDiagMatrix S).trace := by
  rw [exterior2DiagMatrix, Matrix.trace_diagonal, Fin.sum_univ_six, spinorTrace_eq]
  rw [spinorDiagMatrix, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_four]
  dsimp [exterior2Eigenvec, spinorEigenvec]
  ring

/-- Determinant identity $\det(\Lambda^2(\mathrm{spin}(S))) = \mu(S)^6$ on $\Lambda^2(K^4)$. -/
theorem det_exterior2DiagMatrix {K : Type*} [CommRing K] (S : GSp4SatakeParam K) :
    (exterior2DiagMatrix S).det = similitudeChar S ^ 6 := by
  rw [exterior2DiagMatrix, Matrix.det_diagonal, Fin.prod_univ_six]
  dsimp [exterior2Eigenvec, spinorEigenvec, similitudeChar]
  ring

/-- Coordinate vector $(0, 0, 1, 1, 0, 0) \in K^6$ of $e_0 \wedge e_3 + e_1 \wedge e_2$. -/
def symplecticInvariantVec6 (K : Type*) [CommRing K] : Fin 6 → K :=
  ![0, 0, 1, 1, 0, 0]

/-- Eigenvector equation $(\Lambda^2 D)(e_0 \wedge e_3 + e_1 \wedge e_2) =
\mu(S)\,(e_0 \wedge e_3 + e_1 \wedge e_2)$ isolating the symplectic invariant line. -/
theorem exterior2DiagMatrix_mulVec_invariantVec6 {K : Type*} [CommRing K]
    (S : GSp4SatakeParam K) :
    (exterior2DiagMatrix S).mulVec (symplecticInvariantVec6 K) =
      similitudeChar S • symplecticInvariantVec6 K := by
  ext k
  rw [exterior2DiagMatrix, Matrix.mulVec_diagonal]
  fin_cases k
  all_goals dsimp [exterior2Eigenvec, spinorEigenvec, symplecticInvariantVec6, similitudeChar]
  all_goals ring

/-- Similitude-normalized exterior-square eigenvalues $\mu(S)^{-1} \Lambda^2(\mathrm{spin}(S))$. -/
def twistedExterior2Eigenvec {K : Type*} [Field K] (S : GSp4SatakeParam K) : Fin 6 → K :=
  fun k ↦ (similitudeChar S)⁻¹ * exterior2Eigenvec S k

/-- Exact evaluation $(\alpha_2^{-1}, \alpha_1^{-1}, 1, 1, \alpha_1, \alpha_2)$ of the
similitude-twisted exterior-square eigenvalues when $\alpha_0, \alpha_1, \alpha_2 \ne 0$. -/
theorem twistedExterior2Eigenvec_eq {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    twistedExterior2Eigenvec S = ![S.alpha2⁻¹, S.alpha1⁻¹, 1, 1, S.alpha1, S.alpha2] := by
  ext k
  rw [twistedExterior2Eigenvec, exterior2Eigenvec_eq]
  fin_cases k
  all_goals dsimp [similitudeChar]
  all_goals field_simp

/-- Five-tuple $(1, \alpha_1, \alpha_1^{-1}, \alpha_2, \alpha_2^{-1})$ of eigenvalues on
$\Lambda^2_0(\mathrm{spin}) \otimes \mu^{-1}$. -/
def standardEigenvec {K : Type*} [Field K] (S : GSp4SatakeParam K) : Fin 5 → K :=
  ![1, S.alpha1, S.alpha1⁻¹, S.alpha2, S.alpha2⁻¹]

/-- Unit determinant $\prod_{i=0}^4 \lambda_i = 1$ of the $5$-dimensional standard eigenvalues. -/
theorem prod_standardEigenvec {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    (∏ i : Fin 5, standardEigenvec S i) = 1 := by
  rw [Fin.prod_univ_five]
  dsimp [standardEigenvec]
  field_simp

/-- Additive trace decomposition $\mathrm{tr}(\Lambda^2(\mathrm{spin}) \otimes \mu^{-1}) =
\mathrm{tr}(\Lambda^2_0(\mathrm{spin}) \otimes \mu^{-1}) + 1$ corresponding to $6 = 5 \oplus 1$. -/
theorem sum_standardEigenvec_add_one {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    (∑ i : Fin 5, standardEigenvec S i) + 1 = ∑ k : Fin 6, twistedExterior2Eigenvec S k := by
  rw [twistedExterior2Eigenvec_eq S h0 h1 h2, Fin.sum_univ_five, Fin.sum_univ_six]
  dsimp [standardEigenvec]
  ring

/-- Degree-$6$ reverse characteristic polynomial of
$\Lambda^2(\mathrm{spin}(S)) \otimes \mu(S)^{-1}$. -/
noncomputable def twistedExterior2Poly {K : Type*} [Field K] (S : GSp4SatakeParam K) :
    Polynomial K :=
  ∏ k : Fin 6, (1 - Polynomial.C (twistedExterior2Eigenvec S k) * Polynomial.X)

/-- Andrianov's degree-$5$ standard Euler polynomial
$Z_{F, p}(X) = (1 - X)(1 - \alpha_1 X)(1 - \alpha_1^{-1} X)(1 - \alpha_2 X)(1 - \alpha_2^{-1} X)$.
-/
noncomputable def standardEulerPoly {K : Type*} [Field K] (S : GSp4SatakeParam K) :
    Polynomial K :=
  (1 - Polynomial.X) *
    (1 - Polynomial.C S.alpha1 * Polynomial.X) *
    (1 - Polynomial.C S.alpha1⁻¹ * Polynomial.X) *
    (1 - Polynomial.C S.alpha2 * Polynomial.X) *
    (1 - Polynomial.C S.alpha2⁻¹ * Polynomial.X)

/-- Product representation of `standardEulerPoly` over the $5$-tuple `standardEigenvec`. -/
theorem standardEulerPoly_eq_prod_standardEigenvec {K : Type*} [Field K]
    (S : GSp4SatakeParam K) :
    standardEulerPoly S =
      ∏ i : Fin 5, (1 - Polynomial.C (standardEigenvec S i) * Polynomial.X) := by
  rw [standardEulerPoly, Fin.prod_univ_five]
  dsimp [standardEigenvec]
  simp only [map_one, one_mul]

/-- Exact $6 = 5 \oplus 1$ characteristic-polynomial decomposition
$\det(I_6 - X\,\mu(S)^{-1} \Lambda^2(\mathrm{spin}(S))) = (1 - X)\,Z_{F, p}(X)$. -/
theorem twistedExterior2Poly_eq_mul_standardEulerPoly {K : Type*} [Field K]
    (S : GSp4SatakeParam K) (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    twistedExterior2Poly S = (1 - Polynomial.X) * standardEulerPoly S := by
  rw [twistedExterior2Poly, twistedExterior2Eigenvec_eq S h0 h1 h2, Fin.prod_univ_six,
    standardEulerPoly]
  dsimp
  simp only [map_one, one_mul]
  ring

/-! ### Similitude-twist invariance, Weyl symmetries, and skew-palindromic self-duality -/

/-- Character twist scaling $\alpha_0 \mapsto c\,\alpha_0$ while fixing $(\alpha_1, \alpha_2)$. -/
def similitudeTwist {K : Type*} [CommRing K] (c : K) (S : GSp4SatakeParam K) :
    GSp4SatakeParam K :=
  ⟨c * S.alpha0, S.alpha1, S.alpha2⟩

/-- Zeroth coordinate of a similitude-twisted Satake parameter. -/
@[scoped simp] theorem similitudeTwist_alpha0 {K : Type*} [CommRing K] (c : K)
    (S : GSp4SatakeParam K) : (similitudeTwist c S).alpha0 = c * S.alpha0 := rfl

/-- First root coordinate of a similitude-twisted Satake parameter. -/
@[scoped simp] theorem similitudeTwist_alpha1 {K : Type*} [CommRing K] (c : K)
    (S : GSp4SatakeParam K) : (similitudeTwist c S).alpha1 = S.alpha1 := rfl

/-- Second root coordinate of a similitude-twisted Satake parameter. -/
@[scoped simp] theorem similitudeTwist_alpha2 {K : Type*} [CommRing K] (c : K)
    (S : GSp4SatakeParam K) : (similitudeTwist c S).alpha2 = S.alpha2 := rfl

/-- Multiplicative action $(c_1 c_2) \cdot S = c_1 \cdot (c_2 \cdot S)$ of similitude twists. -/
theorem similitudeTwist_mul {K : Type*} [CommRing K] (c1 c2 : K) (S : GSp4SatakeParam K) :
    similitudeTwist (c1 * c2) S = similitudeTwist c1 (similitudeTwist c2 S) := by
  simp only [similitudeTwist, mul_assoc]

/-- Quadratic scaling $\mu(c \cdot S) = c^2 \mu(S)$ of the similitude character. -/
theorem similitudeChar_similitudeTwist {K : Type*} [CommRing K] (c : K)
    (S : GSp4SatakeParam K) :
    similitudeChar (similitudeTwist c S) = c ^ 2 * similitudeChar S := by
  simp only [similitudeChar, similitudeTwist_alpha0, similitudeTwist_alpha1,
    similitudeTwist_alpha2]
  ring

/-- Scalar multiplication $\mathrm{spin}(c \cdot S) = c \cdot \mathrm{spin}(S)$ under twisting. -/
theorem spinorDiagMatrix_similitudeTwist {K : Type*} [CommRing K] (c : K)
    (S : GSp4SatakeParam K) :
    spinorDiagMatrix (similitudeTwist c S) = c • spinorDiagMatrix S := by
  rw [spinorDiagMatrix, spinorDiagMatrix, ← Matrix.diagonal_smul]
  congr 1
  ext r
  fin_cases r
  all_goals dsimp [spinorEigenvec, similitudeTwist]
  all_goals ring

/-- Linear scaling $\mathrm{tr}(\mathrm{spin}(c \cdot S)) = c\,\mathrm{tr}(\mathrm{spin}(S))$ of
the spinor trace under twisting $\alpha_0$ by $c$. -/
theorem spinorTrace_similitudeTwist {K : Type*} [CommRing K] (c : K) (S : GSp4SatakeParam K) :
    spinorTrace (similitudeTwist c S) = c * spinorTrace S := by
  rw [spinorTrace_eq, spinorTrace_eq]
  simp only [similitudeTwist_alpha0, similitudeTwist_alpha1, similitudeTwist_alpha2]
  ring

/-- Complete twist invariance $Z_{c \cdot F, p}(X) = Z_{F, p}(X)$ under arbitrary scaling of
$\alpha_0$. -/
theorem standardEulerPoly_twist_invariant {K : Type*} [Field K] (c : K)
    (S : GSp4SatakeParam K) :
    standardEulerPoly (similitudeTwist c S) = standardEulerPoly S := by
  simp only [standardEulerPoly, similitudeTwist_alpha1, similitudeTwist_alpha2]

/-- Twist invariance of `twistedExterior2Poly` for nonzero $c, \alpha_0, \alpha_1, \alpha_2$. -/
theorem twistedExterior2Poly_twist_invariant {K : Type*} [Field K] (c : K)
    (S : GSp4SatakeParam K) (hc : c ≠ 0) (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0)
    (h2 : S.alpha2 ≠ 0) :
    twistedExterior2Poly (similitudeTwist c S) = twistedExterior2Poly S := by
  have hc0 : (similitudeTwist c S).alpha0 ≠ 0 := mul_ne_zero hc h0
  rw [twistedExterior2Poly_eq_mul_standardEulerPoly (similitudeTwist c S) hc0 h1 h2]
  rw [twistedExterior2Poly_eq_mul_standardEulerPoly S h0 h1 h2]
  rw [standardEulerPoly_twist_invariant]

/-- Weyl transposition $(\alpha_0, \alpha_1, \alpha_2) \mapsto (\alpha_0, \alpha_2, \alpha_1)$. -/
def weylSwap12 {K : Type*} (S : GSp4SatakeParam K) : GSp4SatakeParam K :=
  ⟨S.alpha0, S.alpha2, S.alpha1⟩

/-- First Weyl root reflection $(\alpha_0, \alpha_1, \alpha_2) \mapsto
(\alpha_0 \alpha_1, \alpha_1^{-1}, \alpha_2)$ in $W(\mathrm{GSp}_4)$. -/
def weylInv1 {K : Type*} [Field K] (S : GSp4SatakeParam K) : GSp4SatakeParam K :=
  ⟨S.alpha0 * S.alpha1, S.alpha1⁻¹, S.alpha2⟩

/-- Second Weyl root reflection $(\alpha_0, \alpha_1, \alpha_2) \mapsto
(\alpha_0 \alpha_2, \alpha_1, \alpha_2^{-1})$ in $W(\mathrm{GSp}_4)$. -/
def weylInv2 {K : Type*} [Field K] (S : GSp4SatakeParam K) : GSp4SatakeParam K :=
  ⟨S.alpha0 * S.alpha2, S.alpha1, S.alpha2⁻¹⟩

/-- Invariance of $\mu$ and $Z_{F, p}(X)$ under swapping $\alpha_1$ and $\alpha_2$. -/
theorem standardEulerPoly_weylSwap12 {K : Type*} [Field K] (S : GSp4SatakeParam K) :
    similitudeChar (weylSwap12 S) = similitudeChar S ∧
      standardEulerPoly (weylSwap12 S) = standardEulerPoly S := by
  constructor
  · simp only [similitudeChar, weylSwap12]
    ring
  · simp only [standardEulerPoly, weylSwap12]
    ring

/-- Invariance of $\mu$ and $Z_{F, p}(X)$ under both Weyl root reflections for $\alpha_i \ne 0$. -/
theorem standardEulerPoly_weylInv {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    similitudeChar (weylInv1 S) = similitudeChar S ∧
      standardEulerPoly (weylInv1 S) = standardEulerPoly S ∧
      similitudeChar (weylInv2 S) = similitudeChar S ∧
      standardEulerPoly (weylInv2 S) = standardEulerPoly S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [similitudeChar, weylInv1]
    field_simp
  · simp only [standardEulerPoly, weylInv1, inv_inv]
    ring
  · simp only [similitudeChar, weylInv2]
    field_simp
  · simp only [standardEulerPoly, weylInv2, inv_inv]
    ring

private theorem poly5_coeff {R : Type*} [CommRing R] (c1 c2 c3 c4 : R) (n : ℕ) :
    (1 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c4 * Polynomial.X ^ 4 -
        Polynomial.X ^ 5).coeff n =
      (if n = 0 then 1 else 0) + (if n = 1 then c1 else 0) + (if n = 2 then c2 else 0) +
        (if n = 3 then c3 else 0) + (if n = 4 then c4 else 0) - (if n = 5 then 1 else 0) := by
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, mul_ite, mul_one, mul_zero]
  have h1 : (if 1 = n then c1 else 0) = if n = 1 then c1 else 0 := by
    by_cases h : n = 1
    · subst h
      rfl
    · simp [h, Ne.symm h]
  rw [h1]

private theorem standardEulerPoly_expanded {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    standardEulerPoly S =
      1 + Polynomial.C (-(1 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹))) * Polynomial.X +
        Polynomial.C (2 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹) +
          (S.alpha1 + S.alpha1⁻¹) * (S.alpha2 + S.alpha2⁻¹)) * Polynomial.X ^ 2 +
        Polynomial.C (-(2 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹) +
          (S.alpha1 + S.alpha1⁻¹) * (S.alpha2 + S.alpha2⁻¹))) * Polynomial.X ^ 3 +
        Polynomial.C (1 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹)) * Polynomial.X ^ 4 -
        Polynomial.X ^ 5 := by
  have hq1 :
      (1 - Polynomial.C S.alpha1 * Polynomial.X) * (1 - Polynomial.C S.alpha1⁻¹ * Polynomial.X) =
        1 - Polynomial.C (S.alpha1 + S.alpha1⁻¹) * Polynomial.X + Polynomial.X ^ 2 := by
    have hp1 : Polynomial.C S.alpha1 * Polynomial.C S.alpha1⁻¹ = (1 : Polynomial K) := by
      rw [← Polynomial.C.map_mul, mul_inv_cancel₀ h1, map_one]
    calc
      (1 - Polynomial.C S.alpha1 * Polynomial.X) * (1 - Polynomial.C S.alpha1⁻¹ * Polynomial.X)
        = 1 - (Polynomial.C S.alpha1 + Polynomial.C S.alpha1⁻¹) * Polynomial.X +
            (Polynomial.C S.alpha1 * Polynomial.C S.alpha1⁻¹) * Polynomial.X ^ 2 := by ring
      _ = 1 - Polynomial.C (S.alpha1 + S.alpha1⁻¹) * Polynomial.X + Polynomial.X ^ 2 := by
            rw [← Polynomial.C.map_add, hp1, one_mul]
  have hq2 :
      (1 - Polynomial.C S.alpha2 * Polynomial.X) * (1 - Polynomial.C S.alpha2⁻¹ * Polynomial.X) =
        1 - Polynomial.C (S.alpha2 + S.alpha2⁻¹) * Polynomial.X + Polynomial.X ^ 2 := by
    have hp2 : Polynomial.C S.alpha2 * Polynomial.C S.alpha2⁻¹ = (1 : Polynomial K) := by
      rw [← Polynomial.C.map_mul, mul_inv_cancel₀ h2, map_one]
    calc
      (1 - Polynomial.C S.alpha2 * Polynomial.X) * (1 - Polynomial.C S.alpha2⁻¹ * Polynomial.X)
        = 1 - (Polynomial.C S.alpha2 + Polynomial.C S.alpha2⁻¹) * Polynomial.X +
            (Polynomial.C S.alpha2 * Polynomial.C S.alpha2⁻¹) * Polynomial.X ^ 2 := by ring
      _ = 1 - Polynomial.C (S.alpha2 + S.alpha2⁻¹) * Polynomial.X + Polynomial.X ^ 2 := by
            rw [← Polynomial.C.map_add, hp2, one_mul]
  have hpair :
      standardEulerPoly S =
        (1 - Polynomial.X) *
          ((1 - Polynomial.C S.alpha1 * Polynomial.X) *
            (1 - Polynomial.C S.alpha1⁻¹ * Polynomial.X)) *
          ((1 - Polynomial.C S.alpha2 * Polynomial.X) *
            (1 - Polynomial.C S.alpha2⁻¹ * Polynomial.X)) := by
    unfold standardEulerPoly
    ring
  rw [hpair, hq1, hq2]
  simp only [map_neg, map_add, map_mul, map_ofNat, map_one]
  ring

/-- Constant term $Z_{F, p}(0) = 1$ of the standard Euler polynomial. -/
@[scoped simp] theorem standardEulerPoly_coeff_zero {K : Type*} [Field K]
    (S : GSp4SatakeParam K) : (standardEulerPoly S).coeff 0 = 1 := by
  unfold standardEulerPoly
  simp

/-- Top coefficient $[X^5]\,Z_{F, p}(X) = -1$ when $\alpha_1, \alpha_2 \ne 0$. -/
theorem standardEulerPoly_coeff_five {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) : (standardEulerPoly S).coeff 5 = -1 := by
  rw [standardEulerPoly_expanded S h1 h2, poly5_coeff]
  simp

/-- Explicit formulas for the internal coefficients $[X^1], [X^2], [X^3], [X^4]$ of
`standardEulerPoly` in terms of $\alpha_1 + \alpha_1^{-1}$ and $\alpha_2 + \alpha_2^{-1}$. -/
theorem standardEulerPoly_middle_coeffs {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    (standardEulerPoly S).coeff 1 =
        -(1 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹)) ∧
      (standardEulerPoly S).coeff 2 =
        2 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹) +
          (S.alpha1 + S.alpha1⁻¹) * (S.alpha2 + S.alpha2⁻¹) ∧
      (standardEulerPoly S).coeff 3 = -(standardEulerPoly S).coeff 2 ∧
      (standardEulerPoly S).coeff 4 = -(standardEulerPoly S).coeff 1 := by
  rw [standardEulerPoly_expanded S h1 h2]
  simp only [poly5_coeff]
  refine ⟨by simp, by simp, by simp, by simp⟩

/-- Exact degree $\deg Z_{F, p}(X) = 5$ of the standard Euler polynomial for $\alpha_i \ne 0$. -/
theorem standardEulerPoly_natDegree {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) : (standardEulerPoly S).natDegree = 5 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [standardEulerPoly_expanded S h1 h2, poly5_coeff]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega]
  · rw [standardEulerPoly_coeff_five S h1 h2]
    exact neg_ne_zero.mpr one_ne_zero

/-- Skew-palindromic coefficient symmetry $[X^{5 - i}]\,Z_{F, p}(X) = -[X^i]\,Z_{F, p}(X)$ for all
$0 \le i \le 5$ when $\alpha_1, \alpha_2 \ne 0$. -/
theorem standardEulerPoly_coeff_skew_palindromic {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) {i : ℕ} (hi : i ≤ 5) :
    (standardEulerPoly S).coeff (5 - i) = -(standardEulerPoly S).coeff i := by
  rw [standardEulerPoly_expanded S h1 h2, poly5_coeff, poly5_coeff]
  interval_cases i
  all_goals simp

/-- Scalar evaluation $Z_{F, p}(x)$ of the degree-$5$ standard Euler polynomial at $x \in K$. -/
noncomputable def standardEulerEval {K : Type*} [Field K] (S : GSp4SatakeParam K) (x : K) : K :=
  (standardEulerPoly S).eval x

private theorem standardEulerEval_raw {K : Type*} [Field K] (S : GSp4SatakeParam K) (x : K) :
    standardEulerEval S x =
      (1 - x) * (1 - S.alpha1 * x) * (1 - S.alpha1⁻¹ * x) *
        (1 - S.alpha2 * x) * (1 - S.alpha2⁻¹ * x) := by
  unfold standardEulerEval standardEulerPoly
  simp

/-- Explicit degree-$5$ product evaluation of `standardEulerEval` at $x \in K$ for nonzero root
parameters $\alpha_1, \alpha_2 \ne 0$. -/
theorem standardEulerEval_eq {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) (x : K) :
    standardEulerEval S x =
        (1 - x) * (1 - S.alpha1 * x) * (1 - S.alpha1⁻¹ * x) *
          (1 - S.alpha2 * x) * (1 - S.alpha2⁻¹ * x) ∧
      (standardEulerPoly S).natDegree = 5 :=
  ⟨standardEulerEval_raw S x, standardEulerPoly_natDegree S h1 h2⟩

/-- Reciprocal functional symmetry $x^5 Z_{F, p}(x^{-1}) = -Z_{F, p}(x)$ for $x, \alpha_i \ne 0$. -/
theorem standardEulerEval_inv_functional_eq {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) {x : K} (hx : x ≠ 0) :
    x ^ 5 * standardEulerEval S x⁻¹ = -standardEulerEval S x := by
  rw [standardEulerEval_raw, standardEulerEval_raw]
  field_simp
  ring

/-! ### Böcherer--Schmidt exterior-square Hecke coefficient formula -/

/-- Normalized genus-$2$ Hecke eigenvalue ratios $(A_1, A_2)$ governing the explicit coefficients
of the degree-$5$ standard Euler polynomial in Böcherer--Schmidt form. -/
structure StandardHeckeRatios (K : Type*) where
  /-- Normalized squared linear Hecke ratio $A_1 = e_1(\beta)^2 / \mu$. -/
  normSqP : K
  /-- Normalized quadratic exterior Hecke ratio $A_2 = e_2(\beta) / \mu$. -/
  normQuadP : K

/-- Böcherer--Schmidt degree-$5$ standard polynomial
$1 + (1 - A_2) X + (A_1 - A_2) X^2 + (A_2 - A_1) X^3 + (A_2 - 1) X^4 - X^5$. -/
noncomputable def boechererSchmidtPoly {K : Type*} [CommRing K]
    (R : StandardHeckeRatios K) : Polynomial K :=
  1 + Polynomial.C (1 - R.normQuadP) * Polynomial.X +
    Polynomial.C (R.normSqP - R.normQuadP) * Polynomial.X ^ 2 +
    Polynomial.C (R.normQuadP - R.normSqP) * Polynomial.X ^ 3 +
    Polynomial.C (R.normQuadP - 1) * Polynomial.X ^ 4 -
    Polynomial.X ^ 5

/-- Constant term $[X^0] = 1$ of `boechererSchmidtPoly`. -/
@[scoped simp]
theorem boechererSchmidtPoly_coeff_zero {K : Type*} [CommRing K] (R : StandardHeckeRatios K) :
    (boechererSchmidtPoly R).coeff 0 = 1 := by
  unfold boechererSchmidtPoly
  simp

/-- Skew-palindromic coefficient identity $[X^{5 - i}] = -[X^i]$ for `boechererSchmidtPoly`
over any commutative ring. -/
theorem boechererSchmidtPoly_coeff_skew_palindromic {K : Type*} [CommRing K]
    (R : StandardHeckeRatios K) {i : ℕ} (hi : i ≤ 5) :
    (boechererSchmidtPoly R).coeff (5 - i) = -(boechererSchmidtPoly R).coeff i := by
  rw [boechererSchmidtPoly, poly5_coeff, poly5_coeff]
  interval_cases i
  all_goals dsimp
  all_goals ring

/-- Second elementary symmetric sum $e_2(\beta) = \mathrm{tr}(\Lambda^2(\mathrm{spin}(S)))$. -/
def spinorSecondElemSym {K : Type*} [CommRing K] (S : GSp4SatakeParam K) : K :=
  (exterior2DiagMatrix S).trace

/-- Quadratic scaling $e_2(c \cdot \beta) = c^2 e_2(\beta)$ of `spinorSecondElemSym` under
twisting $\alpha_0 \mapsto c\,\alpha_0$. -/
theorem spinorSecondElemSym_similitudeTwist {K : Type*} [CommRing K] (c : K)
    (S : GSp4SatakeParam K) :
    spinorSecondElemSym (similitudeTwist c S) = c ^ 2 * spinorSecondElemSym S := by
  rw [spinorSecondElemSym, spinorSecondElemSym, exterior2DiagMatrix, exterior2DiagMatrix]
  rw [Matrix.trace_diagonal, Matrix.trace_diagonal, Fin.sum_univ_six, Fin.sum_univ_six]
  dsimp [exterior2Eigenvec, spinorEigenvec, similitudeTwist]
  ring

/-- Map sending $S$ to its normalized spinor symmetric ratios $(e_1^2 / \mu, e_2 / \mu)$. -/
def heckeRatiosOfSatake {K : Type*} [Field K] (S : GSp4SatakeParam K) : StandardHeckeRatios K :=
  { normSqP := spinorTrace S ^ 2 / similitudeChar S
    normQuadP := spinorSecondElemSym S / similitudeChar S }

/-- Twist invariance of `heckeRatiosOfSatake` under scaling $\alpha_0 \mapsto c\,\alpha_0$
($c \ne 0$). -/
theorem heckeRatiosOfSatake_twist_invariant {K : Type*} [Field K] (c : K)
    (S : GSp4SatakeParam K) (hc : c ≠ 0) (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0)
    (h2 : S.alpha2 ≠ 0) :
    heckeRatiosOfSatake (similitudeTwist c S) = heckeRatiosOfSatake S ∧
      similitudeChar (similitudeTwist c S) ≠ 0 := by
  have hmu : similitudeChar S ≠ 0 := similitudeChar_ne_zero S h0 h1 h2
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have he2 := spinorSecondElemSym_similitudeTwist c S
  refine ⟨?_, ?_⟩
  · unfold heckeRatiosOfSatake
    rw [spinorTrace_similitudeTwist, similitudeChar_similitudeTwist, he2]
    congr 1
    · rw [mul_pow, mul_div_mul_left _ _ hc2]
    · rw [mul_div_mul_left _ _ hc2]
  · rw [similitudeChar_similitudeTwist]
    exact mul_ne_zero hc2 hmu

/-- Symmetric-sum formula $A_2 = 2 + (\alpha_1 + \alpha_1^{-1}) + (\alpha_2 + \alpha_2^{-1})$. -/
theorem heckeRatiosOfSatake_normQuadP_eq {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    (heckeRatiosOfSatake S).normQuadP =
      2 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹) := by
  unfold heckeRatiosOfSatake spinorSecondElemSym exterior2DiagMatrix
  rw [Matrix.trace_diagonal, Fin.sum_univ_six, exterior2Eigenvec_eq]
  dsimp [similitudeChar]
  field_simp
  ring

/-- Product identity $A_1 - 2 A_2 = (\alpha_1 + \alpha_1^{-1})(\alpha_2 + \alpha_2^{-1})$. -/
theorem heckeRatiosOfSatake_normSqP_sub_two_normQuadP {K : Type*} [Field K]
    (S : GSp4SatakeParam K) (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    (heckeRatiosOfSatake S).normSqP - 2 * (heckeRatiosOfSatake S).normQuadP =
      (S.alpha1 + S.alpha1⁻¹) * (S.alpha2 + S.alpha2⁻¹) := by
  have hq := heckeRatiosOfSatake_normQuadP_eq S h0 h1 h2
  have hs : (heckeRatiosOfSatake S).normSqP =
      (2 + (S.alpha1 + S.alpha1⁻¹)) * (2 + (S.alpha2 + S.alpha2⁻¹)) := by
    unfold heckeRatiosOfSatake
    rw [spinorTrace_eq]
    simp only [similitudeChar]
    field_simp
    ring
  rw [hs, hq]
  ring

/-- Böcherer--Schmidt exterior-square polynomial theorem: `boechererSchmidtPoly` evaluated on
`heckeRatiosOfSatake S` coincides identically with `standardEulerPoly S`. -/
theorem boecherer_schmidt_standard_poly_eq {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    boechererSchmidtPoly (heckeRatiosOfSatake S) = standardEulerPoly S := by
  have hA2 := heckeRatiosOfSatake_normQuadP_eq S h0 h1 h2
  have hDiff := heckeRatiosOfSatake_normSqP_sub_two_normQuadP S h0 h1 h2
  have hA1 : (heckeRatiosOfSatake S).normSqP =
      2 * (2 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹)) +
        (S.alpha1 + S.alpha1⁻¹) * (S.alpha2 + S.alpha2⁻¹) := by
    linear_combination hDiff + 2 * hA2
  rw [standardEulerPoly_expanded S h1 h2, boechererSchmidtPoly, hA1, hA2]
  simp only [map_neg, map_add, map_sub, map_mul, map_ofNat, map_one]
  ring

/-- Classical genus-$2$ weight-$k$ Hecke ratios $A_1 = \lambda_F(p)^2 / p^{2k - 3}$ and
$A_2 = (\lambda_F(p)^2 - \lambda_F(p^2) - p^{2k - 4}) / p^{2k - 3}$. -/
def classicalHeckeRatios {K : Type*} [Field K] (p k : ℕ) (lambdaP lambdaP2 : K) :
    StandardHeckeRatios K :=
  { normSqP := lambdaP ^ 2 / (p : K) ^ (2 * k - 3)
    normQuadP := (lambdaP ^ 2 - lambdaP2 - (p : K) ^ (2 * k - 4)) / (p : K) ^ (2 * k - 3) }

/-- Identification of classical weight-$(m + 2)$ Siegel Hecke ratios ($p \ge 2$) with
`heckeRatiosOfSatake` and Andrianov's standard Euler polynomial. -/
theorem boecherer_schmidt_classical_weight_eq {K : Type*} [Field K] [CharZero K]
    (p m : ℕ) (hp : 2 ≤ p) (lambdaP lambdaP2 : K)
    (S : GSp4SatakeParam K) (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0)
    (hmu : similitudeChar S = (p : K) ^ (2 * m + 1))
    (he1 : spinorTrace S = lambdaP)
    (he2 : spinorSecondElemSym S = lambdaP ^ 2 - lambdaP2 - (p : K) ^ (2 * m)) :
    classicalHeckeRatios p (m + 2) lambdaP lambdaP2 = heckeRatiosOfSatake S ∧
      boechererSchmidtPoly (classicalHeckeRatios p (m + 2) lambdaP lambdaP2) =
        standardEulerPoly S ∧
      (p : K) ^ (2 * m + 1) ≠ 0 := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpow : (p : K) ^ (2 * m + 1) ≠ 0 := pow_ne_zero (2 * m + 1) hp0
  have he3 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  have he4 : 2 * (m + 2) - 4 = 2 * m := by omega
  have hratios : classicalHeckeRatios p (m + 2) lambdaP lambdaP2 = heckeRatiosOfSatake S := by
    unfold classicalHeckeRatios heckeRatiosOfSatake
    rw [he3, he4, he1, he2, hmu]
  refine ⟨hratios, ?_, hpow⟩
  rw [hratios, boecherer_schmidt_standard_poly_eq S h0 h1 h2]

/-! ### Yoshida lift embedding and Rankin--Selberg standard factorization -/

/-- Pair $(\gamma_1, \gamma_2)$ of unitarily normalized $\mathrm{GL}_2 \times \mathrm{GL}_2$
Satake parameters underlying a Yoshida lift to $\mathrm{GSp}_4$. -/
structure YoshidaLiftPair (K : Type*) where
  /-- First $\mathrm{GL}_2$ Satake root $\gamma_1$. -/
  gamma1 : K
  /-- Second $\mathrm{GL}_2$ Satake root $\gamma_2$. -/
  gamma2 : K

/-- Embedding $(\gamma_1, \gamma_2) \mapsto (\gamma_1, \gamma_1^{-1} \gamma_2,
\gamma_1^{-1} \gamma_2^{-1})$ of a Yoshida pair into $\mathrm{GSp}_4$ Satake parameters. -/
def satakeOfYoshida {K : Type*} [Field K] (Y : YoshidaLiftPair K) : GSp4SatakeParam K :=
  ⟨Y.gamma1, Y.gamma1⁻¹ * Y.gamma2, Y.gamma1⁻¹ * Y.gamma2⁻¹⟩

/-- Unit similitude $\mu = 1$, spinor eigenvalues $(\gamma_1, \gamma_2, \gamma_2^{-1},
\gamma_1^{-1})$, and additive spinor trace of a Yoshida lift. -/
theorem satakeOfYoshida_spinor_props {K : Type*} [Field K] (Y : YoshidaLiftPair K)
    (h1 : Y.gamma1 ≠ 0) (h2 : Y.gamma2 ≠ 0) :
    similitudeChar (satakeOfYoshida Y) = 1 ∧
      spinorEigenvec (satakeOfYoshida Y) = ![Y.gamma1, Y.gamma2, Y.gamma2⁻¹, Y.gamma1⁻¹] ∧
      spinorTrace (satakeOfYoshida Y) = (Y.gamma1 + Y.gamma1⁻¹) + (Y.gamma2 + Y.gamma2⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [similitudeChar, satakeOfYoshida]
    field_simp
  · ext r
    fin_cases r
    all_goals dsimp [spinorEigenvec, satakeOfYoshida]
    all_goals field_simp
  · rw [spinorTrace_eq]
    simp only [satakeOfYoshida]
    field_simp
    ring

/-- Degree-$4$ $\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin--Selberg Euler polynomial
$(1 - \gamma_1 \gamma_2 X)(1 - \gamma_1 \gamma_2^{-1} X)(1 - \gamma_1^{-1} \gamma_2 X)
(1 - \gamma_1^{-1} \gamma_2^{-1} X)$. -/
noncomputable def rankinSelbergPoly2 {K : Type*} [Field K] (Y : YoshidaLiftPair K) :
    Polynomial K :=
  (1 - Polynomial.C (Y.gamma1 * Y.gamma2) * Polynomial.X) *
    (1 - Polynomial.C (Y.gamma1 * Y.gamma2⁻¹) * Polynomial.X) *
    (1 - Polynomial.C (Y.gamma1⁻¹ * Y.gamma2) * Polynomial.X) *
    (1 - Polynomial.C (Y.gamma1⁻¹ * Y.gamma2⁻¹) * Polynomial.X)

/-- Factor-exchange involution $(\gamma_1, \gamma_2) \mapsto (\gamma_2, \gamma_1)$ on Yoshida
pairs. -/
def yoshidaSwap {K : Type*} (Y : YoshidaLiftPair K) : YoshidaLiftPair K :=
  ⟨Y.gamma2, Y.gamma1⟩

/-- Symmetry of `rankinSelbergPoly2` under exchanging the two $\mathrm{GL}_2$ components. -/
theorem rankinSelbergPoly2_yoshidaSwap {K : Type*} [Field K] (Y : YoshidaLiftPair K) :
    rankinSelbergPoly2 (yoshidaSwap Y) = rankinSelbergPoly2 Y := by
  simp only [rankinSelbergPoly2, yoshidaSwap, mul_comm]
  ring

/-- Yoshida lift standard Euler polynomial factorization
$Z_{Y(f_1, f_2), p}(X) = (1 - X)\,\mathrm{rankinSelbergPoly2}(Y)(X)$ of degree $5$. -/
theorem yoshida_standard_poly_factorization {K : Type*} [Field K] (Y : YoshidaLiftPair K)
    (h1 : Y.gamma1 ≠ 0) (h2 : Y.gamma2 ≠ 0) :
    standardEulerPoly (satakeOfYoshida Y) = (1 - Polynomial.X) * rankinSelbergPoly2 Y ∧
      (standardEulerPoly (satakeOfYoshida Y)).natDegree = 5 := by
  refine ⟨?_, ?_⟩
  · unfold standardEulerPoly satakeOfYoshida rankinSelbergPoly2
    have hi1 : (Y.gamma1⁻¹ * Y.gamma2)⁻¹ = Y.gamma1 * Y.gamma2⁻¹ := by rw [mul_inv, inv_inv]
    have hi2 : (Y.gamma1⁻¹ * Y.gamma2⁻¹)⁻¹ = Y.gamma1 * Y.gamma2 := by
      rw [mul_inv, inv_inv, inv_inv]
    simp only [hi1, hi2]
    ring
  · exact standardEulerPoly_natDegree (satakeOfYoshida Y)
      (mul_ne_zero (inv_ne_zero h1) h2) (mul_ne_zero (inv_ne_zero h1) (inv_ne_zero h2))

/-- Reciprocal local standard Euler factor $Z_{F, p}(x)^{-1}$ evaluated at $x \in K$. -/
noncomputable def standardEulerFactor {K : Type*} [Field K] (S : GSp4SatakeParam K) (x : K) : K :=
  (standardEulerEval S x)⁻¹

/-- Reciprocal local Riemann zeta factor $(1 - x)^{-1}$ evaluated at $x \in K$. -/
def localZetaFactor {K : Type*} [Field K] (x : K) : K :=
  (1 - x)⁻¹

/-- Reciprocal local $\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin--Selberg Euler factor. -/
noncomputable def rankinSelbergFactor2 {K : Type*} [Field K] (Y : YoshidaLiftPair K) (x : K) : K :=
  ((rankinSelbergPoly2 Y).eval x)⁻¹

/-- Reciprocal Euler-factor factorization $L_p(s, Y(f_1, f_2), \mathrm{std}) =
\zeta_p(s)\,L_p(s, f_1 \times f_2)$ away from the five local root hyperplanes. -/
theorem yoshida_standard_factor_eq {K : Type*} [Field K] (Y : YoshidaLiftPair K) (x : K)
    (h1 : Y.gamma1 ≠ 0) (h2 : Y.gamma2 ≠ 0) (hx : x ≠ 1)
    (hrs1 : Y.gamma1 * Y.gamma2 * x ≠ 1) (hrs2 : Y.gamma1 * Y.gamma2⁻¹ * x ≠ 1)
    (hrs3 : Y.gamma1⁻¹ * Y.gamma2 * x ≠ 1) (hrs4 : Y.gamma1⁻¹ * Y.gamma2⁻¹ * x ≠ 1) :
    standardEulerFactor (satakeOfYoshida Y) x =
        localZetaFactor x * rankinSelbergFactor2 Y x ∧
      standardEulerEval (satakeOfYoshida Y) x *
        (localZetaFactor x * rankinSelbergFactor2 Y x) = 1 := by
  have heval : standardEulerEval (satakeOfYoshida Y) x =
      (1 - x) * (rankinSelbergPoly2 Y).eval x := by
    rw [standardEulerEval, (yoshida_standard_poly_factorization Y h1 h2).1]
    simp
  have hz0 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hr0 : (rankinSelbergPoly2 Y).eval x ≠ 0 := by
    unfold rankinSelbergPoly2
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hrs1.symm)
      (sub_ne_zero.mpr hrs2.symm)) (sub_ne_zero.mpr hrs3.symm)) (sub_ne_zero.mpr hrs4.symm)
  have hfac : standardEulerFactor (satakeOfYoshida Y) x =
      localZetaFactor x * rankinSelbergFactor2 Y x := by
    unfold standardEulerFactor localZetaFactor rankinSelbergFactor2
    rw [heval, mul_inv]
  have hne : standardEulerEval (satakeOfYoshida Y) x ≠ 0 := by
    rw [heval]
    exact mul_ne_zero hz0 hr0
  refine ⟨hfac, ?_⟩
  rw [← hfac, standardEulerFactor, mul_inv_cancel₀ hne]

/-- Diagonal Yoshida pair $(\gamma, \gamma)$ representing self-convolution $f_1 = f_2$. -/
def diagonalYoshidaPair {K : Type*} (g : K) : YoshidaLiftPair K :=
  ⟨g, g⟩

/-- Degree-$3$ $\mathrm{GL}_2$ symmetric-square Euler polynomial
$(1 - X)(1 - \gamma^2 X)(1 - \gamma^{-2} X)$. -/
noncomputable def symmetricSquarePoly2 {K : Type*} [Field K] (g : K) : Polynomial K :=
  (1 - Polynomial.X) *
    (1 - Polynomial.C (g ^ 2) * Polynomial.X) *
    (1 - Polynomial.C (g ^ 2)⁻¹ * Polynomial.X)

/-- Diagonal Yoshida specialization $Z_{Y(f_1, f_1), p}(X) = (1 - X)^2
L_p(X, \mathrm{Sym}^2 f_1)^{-1} = (1 - X)^3 (1 - \gamma^2 X)(1 - \gamma^{-2} X)$. -/
theorem yoshida_diagonal_standard_poly_eq {K : Type*} [Field K] (g : K) (hg : g ≠ 0) :
    standardEulerPoly (satakeOfYoshida (diagonalYoshidaPair g)) =
        (1 - Polynomial.X) ^ 2 * symmetricSquarePoly2 g ∧
      standardEulerPoly (satakeOfYoshida (diagonalYoshidaPair g)) =
        (1 - Polynomial.X) ^ 3 *
          (1 - Polynomial.C (g ^ 2) * Polynomial.X) *
          (1 - Polynomial.C (g ^ 2)⁻¹ * Polynomial.X) := by
  have hfact := (yoshida_standard_poly_factorization (diagonalYoshidaPair g) hg hg).1
  have hrs : rankinSelbergPoly2 (diagonalYoshidaPair g) =
      (1 - Polynomial.X) * symmetricSquarePoly2 g := by
    unfold rankinSelbergPoly2 diagonalYoshidaPair symmetricSquarePoly2
    have hgi : g * g⁻¹ = 1 := mul_inv_cancel₀ hg
    have hig : g⁻¹ * g = 1 := inv_mul_cancel₀ hg
    have hg2 : g⁻¹ * g⁻¹ = (g ^ 2)⁻¹ := by rw [sq, mul_inv]
    have hgg : g * g = g ^ 2 := (sq g).symm
    rw [hgi, hig, hg2, hgg]
    simp only [map_one, one_mul]
    ring
  rw [hfact, hrs]
  constructor
  · ring
  · unfold symmetricSquarePoly2
    ring

/-! ### Archimedean positivity, Cauchy--MacMahon expansion, ground realizations, and sharpness -/

/-- Complete homogeneous symmetric sum $\sum_{i + j = m} a^i a^{-j}$ for $(a, a^{-1})$. -/
def quadHomogCoeff {K : Type*} [Field K] (a : K) (m : ℕ) : K :=
  ∑ ij ∈ Finset.antidiagonal m, a ^ ij.1 * (a⁻¹) ^ ij.2

/-- Degree-$0$ normalization $h_0(a, a^{-1}) = 1$ of `quadHomogCoeff`. -/
@[scoped simp]
theorem quadHomogCoeff_zero {K : Type*} [Field K] (a : K) :
    quadHomogCoeff a 0 = 1 := by
  simp [quadHomogCoeff]

private theorem quadHomogCoeff_one_raw {K : Type*} [Field K] (a : K) :
    quadHomogCoeff a 1 = a + a⁻¹ := by
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  have hmem : ((0, 1) : ℕ × ℕ) ∉ ({(1, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [quadHomogCoeff, ha1, Finset.sum_insert hmem, Finset.sum_singleton]
  dsimp
  ring

/-- Degree-$1$ trace formula $h_1(a, a^{-1}) = a + a^{-1}$ of `quadHomogCoeff` for $a \ne 0$. -/
theorem quadHomogCoeff_one {K : Type*} [Field K] (a : K) (ha : a ≠ 0) :
    quadHomogCoeff a 1 = a + a⁻¹ ∧ a * a⁻¹ = 1 :=
  ⟨quadHomogCoeff_one_raw a, mul_inv_cancel₀ ha⟩

/-- Complete homogeneous symmetric coefficient
$h_m(1, \alpha_1, \alpha_1^{-1}, \alpha_2, \alpha_2^{-1})$ of degree $m$ for $\mathrm{GSp}_4$. -/
def completeHomogStdCoeff {K : Type*} [Field K] (S : GSp4SatakeParam K) (m : ℕ) : K :=
  ∑ kl ∈ Finset.antidiagonal m,
    ∑ pq ∈ Finset.antidiagonal kl.2,
      quadHomogCoeff S.alpha1 pq.1 * quadHomogCoeff S.alpha2 pq.2

/-- Degree-$0$ normalization $h_0(1, \alpha_1, \alpha_1^{-1}, \alpha_2, \alpha_2^{-1}) = 1$. -/
@[scoped simp]
theorem completeHomogStdCoeff_zero {K : Type*} [Field K] (S : GSp4SatakeParam K) :
    completeHomogStdCoeff S 0 = 1 := by
  simp [completeHomogStdCoeff]

/-- Identification of $h_1(1, \alpha_1^{\pm 1}, \alpha_2^{\pm 1})$ with
$1 + (\alpha_1 + \alpha_1^{-1}) + (\alpha_2 + \alpha_2^{-1}) = A_2 - 1$. -/
theorem completeHomogStdCoeff_one_eq_heckeRatio {K : Type*} [Field K] (S : GSp4SatakeParam K)
    (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0) :
    completeHomogStdCoeff S 1 =
        1 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹) ∧
      completeHomogStdCoeff S 1 = (heckeRatiosOfSatake S).normQuadP - 1 := by
  have hc1 : completeHomogStdCoeff S 1 =
      1 + (S.alpha1 + S.alpha1⁻¹) + (S.alpha2 + S.alpha2⁻¹) := by
    have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    have hmem : ((0, 1) : ℕ × ℕ) ∉ ({(1, 0)} : Finset (ℕ × ℕ)) := by decide
    rw [completeHomogStdCoeff, ha1, Finset.sum_insert hmem, Finset.sum_singleton]
    dsimp
    rw [ha1, Finset.sum_insert hmem, Finset.sum_singleton, Finset.sum_singleton]
    dsimp
    rw [quadHomogCoeff_zero, quadHomogCoeff_zero, quadHomogCoeff_one_raw, quadHomogCoeff_one_raw]
    ring
  refine ⟨hc1, ?_⟩
  rw [hc1, heckeRatiosOfSatake_normQuadP_eq S h0 h1 h2]
  ring

private theorem summable_and_tsum_quadHomogCoeff (a x : ℝ)
    (hx1 : |a * x| < 1) (hx2 : |a⁻¹ * x| < 1) :
    Summable (fun m : ℕ ↦ ‖quadHomogCoeff a m * x ^ m‖) ∧
      (∑' m : ℕ, quadHomogCoeff a m * x ^ m) = ((1 - a * x) * (1 - a⁻¹ * x))⁻¹ := by
  let f : ℕ → ℝ := fun i ↦ (a * x) ^ i
  let g : ℕ → ℝ := fun j ↦ (a⁻¹ * x) ^ j
  have hf_norm : Summable (fun i : ℕ ↦ ‖f i‖) := by
    have heq : (fun i : ℕ ↦ ‖f i‖) = fun i : ℕ ↦ |a * x| ^ i :=
      funext fun i ↦ abs_pow (a * x) i
    rw [heq]
    exact summable_geometric_of_lt_one (abs_nonneg (a * x)) hx1
  have hg_norm : Summable (fun j : ℕ ↦ ‖g j‖) := by
    have heq : (fun j : ℕ ↦ ‖g j‖) = fun j : ℕ ↦ |a⁻¹ * x| ^ j :=
      funext fun j ↦ abs_pow (a⁻¹ * x) j
    rw [heq]
    exact summable_geometric_of_lt_one (abs_nonneg (a⁻¹ * x)) hx2
  have hconv : ∀ m : ℕ, quadHomogCoeff a m * x ^ m =
      ∑ ij ∈ Finset.antidiagonal m, f ij.1 * g ij.2 := by
    intro m
    rw [quadHomogCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
    rw [← hsum, pow_add]
    simp only [f, g, mul_pow]
    ring
  have hsum_norm : Summable (fun m : ℕ ↦ ‖quadHomogCoeff a m * x ^ m‖) := by
    simp_rw [hconv]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm
  refine ⟨hsum_norm, ?_⟩
  simp_rw [hconv]
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm]
  rw [(hasSum_geometric_of_abs_lt_one hx1).tsum_eq]
  rw [(hasSum_geometric_of_abs_lt_one hx2).tsum_eq]
  rw [mul_inv]

private theorem completeHomogStdCoeff_mul_pow_conv (S : GSp4SatakeParam ℝ) (x : ℝ) (m : ℕ) :
    completeHomogStdCoeff S m * x ^ m =
      ∑ kl ∈ Finset.antidiagonal m,
        x ^ kl.1 * (∑ pq ∈ Finset.antidiagonal kl.2,
          (quadHomogCoeff S.alpha1 pq.1 * x ^ pq.1) *
            (quadHomogCoeff S.alpha2 pq.2 * x ^ pq.2)) := by
  rw [completeHomogStdCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hkl_sum : kl.1 + kl.2 = m := Finset.mem_antidiagonal.mp hkl
  rw [← hkl_sum, pow_add, ← mul_assoc, mul_comm _ (x ^ kl.1), mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hpq_sum : pq.1 + pq.2 = kl.2 := Finset.mem_antidiagonal.mp hpq
  rw [← hpq_sum, pow_add]
  ring

/-- Summability of the $5$-variable Cauchy--MacMahon complete homogeneous power series when all
five standard root multiples lie strictly inside the unit interval. -/
theorem summable_completeHomogStdCoeff (S : GSp4SatakeParam ℝ) (x : ℝ)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0)
    (hx : |x| < 1) (ha1 : |S.alpha1 * x| < 1) (ha1i : |S.alpha1⁻¹ * x| < 1)
    (ha2 : |S.alpha2 * x| < 1) (ha2i : |S.alpha2⁻¹ * x| < 1) :
    Summable (fun m : ℕ ↦ completeHomogStdCoeff S m * x ^ m) ∧
      (standardEulerPoly S).natDegree = 5 := by
  have hq1 := (summable_and_tsum_quadHomogCoeff S.alpha1 x ha1 ha1i).1
  have hq2 := (summable_and_tsum_quadHomogCoeff S.alpha2 x ha2 ha2i).1
  have hw_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hq1 hq2
  have hx_norm : Summable (fun k : ℕ ↦ ‖x ^ k‖) := by
    have heq : (fun k : ℕ ↦ ‖x ^ k‖) = fun k : ℕ ↦ |x| ^ k := funext fun k ↦ abs_pow x k
    rw [heq]
    exact summable_geometric_of_lt_one (abs_nonneg x) hx
  refine ⟨?_, standardEulerPoly_natDegree S h1 h2⟩
  simp_rw [completeHomogStdCoeff_mul_pow_conv S x]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hx_norm hw_norm).of_norm

/-- Unconditional $5$-variable Cauchy--MacMahon `HasSum` expansion of $Z_{F, p}(x)^{-1}$ in
complete homogeneous symmetric polynomials. -/
theorem hasSum_completeHomogStdCoeff (S : GSp4SatakeParam ℝ) (x : ℝ)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0)
    (hx : |x| < 1) (ha1 : |S.alpha1 * x| < 1) (ha1i : |S.alpha1⁻¹ * x| < 1)
    (ha2 : |S.alpha2 * x| < 1) (ha2i : |S.alpha2⁻¹ * x| < 1) :
    HasSum (fun m : ℕ ↦ completeHomogStdCoeff S m * x ^ m) (standardEulerFactor S x) ∧
      (standardEulerPoly S).natDegree = 5 := by
  have q1 := summable_and_tsum_quadHomogCoeff S.alpha1 x ha1 ha1i
  have q2 := summable_and_tsum_quadHomogCoeff S.alpha2 x ha2 ha2i
  have hw_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm q1.1 q2.1
  have hx_norm : Summable (fun k : ℕ ↦ ‖x ^ k‖) := by
    have heq : (fun k : ℕ ↦ ‖x ^ k‖) = fun k : ℕ ↦ |x| ^ k := funext fun k ↦ abs_pow x k
    rw [heq]
    exact summable_geometric_of_lt_one (abs_nonneg x) hx
  have hsum := summable_completeHomogStdCoeff S x h1 h2 hx ha1 ha1i ha2 ha2i
  refine ⟨?_, hsum.2⟩
  rw [Summable.hasSum_iff hsum.1]
  simp_rw [completeHomogStdCoeff_mul_pow_conv S x]
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx_norm hw_norm]
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm q1.1 q2.1]
  rw [(hasSum_geometric_of_abs_lt_one hx).tsum_eq, q1.2, q2.2]
  rw [standardEulerFactor, standardEulerEval_raw]
  simp only [mul_inv, mul_assoc]

/-- `tsum` identity $\sum_{m=0}^\infty h_m(1, \alpha_1^{\pm 1}, \alpha_2^{\pm 1})\,x^m =
Z_{F, p}(x)^{-1}$ paired with `Summable` and `hasSum_completeHomogStdCoeff`. -/
theorem tsum_completeHomogStdCoeff_eq_standardEulerFactor (S : GSp4SatakeParam ℝ) (x : ℝ)
    (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0)
    (hx : |x| < 1) (ha1 : |S.alpha1 * x| < 1) (ha1i : |S.alpha1⁻¹ * x| < 1)
    (ha2 : |S.alpha2 * x| < 1) (ha2i : |S.alpha2⁻¹ * x| < 1) :
    Summable (fun m : ℕ ↦ completeHomogStdCoeff S m * x ^ m) ∧
      (∑' m : ℕ, completeHomogStdCoeff S m * x ^ m) = standardEulerFactor S x :=
  ⟨(summable_completeHomogStdCoeff S x h1 h2 hx ha1 ha1i ha2 ha2i).1,
    (hasSum_completeHomogStdCoeff S x h1 h2 hx ha1 ha1i ha2 ha2i).1.tsum_eq⟩

/-- Local prime-power parameter $p^{-s} \in \mathbb{R}$ at base $p$ and exponent $s$. -/
noncomputable def localPrimeScale (p : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) ^ (-s)

/-- Evaluation $Z_{F, p}(p^{-s})$ of the standard Euler polynomial at $X = p^{-s}$. -/
noncomputable def localStandardEulerEval (p : ℕ) (S : GSp4SatakeParam ℝ) (s : ℝ) : ℝ :=
  standardEulerEval S (localPrimeScale p s)

/-- Local real-analytic standard Euler factor $L_p(s, F, \mathrm{std}) = Z_{F, p}(p^{-s})^{-1}$. -/
noncomputable def localStandardEulerFactor (p : ℕ) (S : GSp4SatakeParam ℝ) (s : ℝ) : ℝ :=
  standardEulerFactor S (localPrimeScale p s)

/-- $m$-th prime-power Dirichlet series term
$h_m(1, \alpha_1^{\pm 1}, \alpha_2^{\pm 1})\,(p^{-s})^m$ of the local standard Euler factor. -/
noncomputable def localStandardSeriesTerm (p : ℕ) (S : GSp4SatakeParam ℝ) (s : ℝ) (m : ℕ) : ℝ :=
  completeHomogStdCoeff S m * (localPrimeScale p s) ^ m

/-- Exact Ramanujan--Petersson temperedness $|\alpha_1| = |\alpha_2| = 1$ over $\mathbb{R}$. -/
def IsRamanujanSatake (S : GSp4SatakeParam ℝ) : Prop :=
  |S.alpha1| = 1 ∧ |S.alpha2| = 1

/-- Generalized Ramanujan exponent bound $p^{-\sigma} \le |\alpha_i| \le p^\sigma$ ($i = 1, 2$). -/
def IsExponentBoundedSatake (p : ℕ) (sigma : ℝ) (S : GSp4SatakeParam ℝ) : Prop :=
  (p : ℝ) ^ (-sigma) ≤ |S.alpha1| ∧
    |S.alpha1| ≤ (p : ℝ) ^ sigma ∧
    (p : ℝ) ^ (-sigma) ≤ |S.alpha2| ∧
    |S.alpha2| ≤ (p : ℝ) ^ sigma

/-- Ramanujan-tempered real Satake parameters satisfy `IsExponentBoundedSatake` with $\sigma = 0$.
-/
theorem isExponentBoundedSatake_zero_of_ramanujan (p : ℕ) (hp : 2 ≤ p)
    (S : GSp4SatakeParam ℝ) (hram : IsRamanujanSatake S) :
    IsExponentBoundedSatake p 0 S ∧ 0 < (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  refine ⟨?_, hp_pos⟩
  unfold IsExponentBoundedSatake
  rw [hram.1, hram.2, neg_zero, Real.rpow_zero]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem abs_mul_localPrimeScale_lt_one {p : ℕ} (hp : 2 ≤ p) {sigma s : ℝ}
    (hsigma : 0 ≤ sigma) (hs : sigma < s) {a : ℝ}
    (hlo : (p : ℝ) ^ (-sigma) ≤ |a|) (hhi : |a| ≤ (p : ℝ) ^ sigma) :
    a ≠ 0 ∧ |localPrimeScale p s| < 1 ∧ |a * localPrimeScale p s| < 1 ∧
      |a⁻¹ * localPrimeScale p s| < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp1
  have hs0 : 0 < s := lt_of_le_of_lt hsigma hs
  have ha_ne : a ≠ 0 := abs_pos.mp (lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 (-sigma)) hlo)
  have hps_pos : 0 < localPrimeScale p s := Real.rpow_pos_of_pos hp0 (-s)
  have hps_lt : localPrimeScale p s < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs0)
  have habs_ps : |localPrimeScale p s| < 1 := by
    rw [abs_of_pos hps_pos]
    exact hps_lt
  have hprod_lt : (p : ℝ) ^ sigma * localPrimeScale p s < 1 := by
    rw [localPrimeScale, ← Real.rpow_add hp0, ← sub_eq_add_neg]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (sub_neg.mpr hs)
  have ha_mul : |a * localPrimeScale p s| < 1 := by
    rw [abs_mul, abs_of_pos hps_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hhi (le_of_lt hps_pos)) hprod_lt
  have hainv_le : |a⁻¹| ≤ (p : ℝ) ^ sigma := by
    rw [abs_inv]
    have hinv : |a|⁻¹ ≤ ((p : ℝ) ^ (-sigma))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hp0 (-sigma)) hlo
    rwa [← Real.rpow_neg (le_of_lt hp0), neg_neg] at hinv
  have hainv_mul : |a⁻¹ * localPrimeScale p s| < 1 := by
    rw [abs_mul, abs_of_pos hps_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hainv_le (le_of_lt hps_pos)) hprod_lt
  exact ⟨ha_ne, habs_ps, ha_mul, hainv_mul⟩

/-- Strict positivity $Z_{F, p}(p^{-s}) > 0$ and $L_p(s, F, \mathrm{std}) > 0$ on $s > \sigma \ge 0$
for exponent-bounded real Satake parameters at $p \ge 2$. -/
theorem localStandardEulerFactor_pos_of_exponentBounded (p : ℕ) (hp : 2 ≤ p)
    (sigma s : ℝ) (hsigma : 0 ≤ sigma) (hs : sigma < s) (S : GSp4SatakeParam ℝ)
    (hb : IsExponentBoundedSatake p sigma S) :
    0 < localStandardEulerEval p S s ∧ 0 < localStandardEulerFactor p S s := by
  have hb1 := abs_mul_localPrimeScale_lt_one hp hsigma hs hb.1 hb.2.1
  have hb2 := abs_mul_localPrimeScale_lt_one hp hsigma hs hb.2.2.1 hb.2.2.2
  have f0 : 0 < 1 - localPrimeScale p s := sub_pos.mpr (lt_of_abs_lt hb1.2.1)
  have f1 : 0 < 1 - S.alpha1 * localPrimeScale p s := sub_pos.mpr (lt_of_abs_lt hb1.2.2.1)
  have f2 : 0 < 1 - S.alpha1⁻¹ * localPrimeScale p s := sub_pos.mpr (lt_of_abs_lt hb1.2.2.2)
  have f3 : 0 < 1 - S.alpha2 * localPrimeScale p s := sub_pos.mpr (lt_of_abs_lt hb2.2.2.1)
  have f4 : 0 < 1 - S.alpha2⁻¹ * localPrimeScale p s := sub_pos.mpr (lt_of_abs_lt hb2.2.2.2)
  have hev : 0 < localStandardEulerEval p S s := by
    rw [localStandardEulerEval, standardEulerEval_raw]
    exact mul_pos (mul_pos (mul_pos (mul_pos f0 f1) f2) f3) f4
  exact ⟨hev, inv_pos.mpr hev⟩

/-- Strict positivity of `localStandardEulerFactor` on $s \ge 1$ when $0 \le \sigma < 1$, and on
$s > 0$ for Ramanujan-tempered parameters. -/
theorem localStandardEulerFactor_pos_on_one_le (p : ℕ) (hp : 2 ≤ p)
    (sigma s : ℝ) (hsigma0 : 0 ≤ sigma) (hsigma1 : sigma < 1) (hs1 : 1 ≤ s)
    (S R : GSp4SatakeParam ℝ) (hb : IsExponentBoundedSatake p sigma S)
    (hram : IsRamanujanSatake R) {t : ℝ} (ht : 0 < t) :
    0 < localStandardEulerFactor p S s ∧ 0 < localStandardEulerFactor p R t :=
  ⟨(localStandardEulerFactor_pos_of_exponentBounded p hp sigma s hsigma0
      (lt_of_lt_of_le hsigma1 hs1) S hb).2,
    (localStandardEulerFactor_pos_of_exponentBounded p hp 0 t le_rfl ht R
      (isExponentBoundedSatake_zero_of_ramanujan p hp R hram).1).2⟩

/-- Summability of `localStandardSeriesTerm` on $s > \sigma \ge 0$ for $p \ge 2$. -/
theorem summable_localStandardSeriesTerm (p : ℕ) (hp : 2 ≤ p) (sigma s : ℝ)
    (hsigma : 0 ≤ sigma) (hs : sigma < s) (S : GSp4SatakeParam ℝ)
    (hb : IsExponentBoundedSatake p sigma S) :
    Summable (localStandardSeriesTerm p S s) := by
  have hb1 := abs_mul_localPrimeScale_lt_one hp hsigma hs hb.1 hb.2.1
  have hb2 := abs_mul_localPrimeScale_lt_one hp hsigma hs hb.2.2.1 hb.2.2.2
  exact (summable_completeHomogStdCoeff S (localPrimeScale p s) hb1.1 hb2.1
    hb1.2.1 hb1.2.2.1 hb1.2.2.2 hb2.2.2.1 hb2.2.2.2).1

/-- `HasSum` convergence of `localStandardSeriesTerm` to $L_p(s, F, \mathrm{std})$ on
$s > \sigma \ge 0$ for $p \ge 2$. -/
theorem hasSum_localStandardSeriesTerm (p : ℕ) (hp : 2 ≤ p) (sigma s : ℝ)
    (hsigma : 0 ≤ sigma) (hs : sigma < s) (S : GSp4SatakeParam ℝ)
    (hb : IsExponentBoundedSatake p sigma S) :
    HasSum (localStandardSeriesTerm p S s) (localStandardEulerFactor p S s) := by
  have hb1 := abs_mul_localPrimeScale_lt_one hp hsigma hs hb.1 hb.2.1
  have hb2 := abs_mul_localPrimeScale_lt_one hp hsigma hs hb.2.2.1 hb.2.2.2
  exact (hasSum_completeHomogStdCoeff S (localPrimeScale p s) hb1.1 hb2.1
    hb1.2.1 hb1.2.2.1 hb1.2.2.2 hb2.2.2.1 hb2.2.2.2).1

/-- Summability and `tsum` evaluation of `localStandardSeriesTerm` paired with
`hasSum_localStandardSeriesTerm`. -/
theorem tsum_localStandardSeriesTerm_eq (p : ℕ) (hp : 2 ≤ p) (sigma s : ℝ)
    (hsigma : 0 ≤ sigma) (hs : sigma < s) (S : GSp4SatakeParam ℝ)
    (hb : IsExponentBoundedSatake p sigma S) :
    Summable (localStandardSeriesTerm p S s) ∧
      (∑' m : ℕ, localStandardSeriesTerm p S s m) = localStandardEulerFactor p S s :=
  ⟨summable_localStandardSeriesTerm p hp sigma s hsigma hs S hb,
    (hasSum_localStandardSeriesTerm p hp sigma s hsigma hs S hb).tsum_eq⟩

/-! ### Ground rational realizations at p = 2, 3, 5 with pairwise-distinct coordinates -/

/-- Closed rational $\mathrm{GSp}_4$ Satake parameter $(5/7, 3/5, 4/3)$ for $p = 2$ evaluation. -/
def primeTwoSplitSatake : GSp4SatakeParam ℚ :=
  { alpha0 := 5 / 7, alpha1 := 3 / 5, alpha2 := 4 / 3 }

/-- Closed rational $\mathrm{GSp}_4$ Satake parameter $(7/11, 5/4, 3/2)$ for $p = 3$ evaluation. -/
def primeThreeSatake : GSp4SatakeParam ℚ :=
  { alpha0 := 7 / 11, alpha1 := 5 / 4, alpha2 := 3 / 2 }

/-- Closed rational $\mathrm{GSp}_4$ Satake parameter $(11/13, 7/5, 9/4)$ for $p = 5$ evaluation.
-/
def primeFiveSatake : GSp4SatakeParam ℚ :=
  { alpha0 := 11 / 13, alpha1 := 7 / 5, alpha2 := 9 / 4 }

/-- Closed rational Böcherer--Schmidt Hecke ratios $(784/45, 127/20)$ for `primeTwoSplitSatake`. -/
def primeTwoHeckeRatios : StandardHeckeRatios ℚ :=
  { normSqP := 784 / 45, normQuadP := 127 / 20 }

/-- Closed rational Böcherer--Schmidt Hecke ratios $(135/8, 373/60)$ for `primeThreeSatake`. -/
def primeThreeHeckeRatios : StandardHeckeRatios ℚ :=
  { normSqP := 135 / 8, normQuadP := 373 / 60 }

/-- Closed rational Böcherer--Schmidt Hecke ratios $(676/35, 8579/1260)$ for `primeFiveSatake`. -/
def primeFiveHeckeRatios : StandardHeckeRatios ℚ :=
  { normSqP := 676 / 35, normQuadP := 8579 / 1260 }

/-- Closed rational Yoshida lift pair $(3/5, 4/5)$ for $p = 2$ evaluation. -/
def yoshidaPrimeTwoPair : YoshidaLiftPair ℚ :=
  { gamma1 := 3 / 5, gamma2 := 4 / 5 }

/-- Closed rational Yoshida lift pair $(5/7, 6/5)$ for $p = 3$ evaluation. -/
def yoshidaPrimeThreePair : YoshidaLiftPair ℚ :=
  { gamma1 := 5 / 7, gamma2 := 6 / 5 }

/-- Closed rational Yoshida lift pair $(7/9, 8/5)$ for $p = 5$ evaluation. -/
def yoshidaPrimeFivePair : YoshidaLiftPair ℚ :=
  { gamma1 := 7 / 9, gamma2 := 8 / 5 }

private theorem heckeRatiosOfSatake_rat_eq (a0 a1 a2 : ℚ) :
    heckeRatiosOfSatake ⟨a0, a1, a2⟩ =
      { normSqP := (a0 * (1 + a1) * (1 + a2)) ^ 2 / (a0 ^ 2 * a1 * a2)
        normQuadP := (a0 ^ 2 * a1 + a0 ^ 2 * a2 + 2 * (a0 ^ 2 * a1 * a2) +
          a0 ^ 2 * a1 ^ 2 * a2 + a0 ^ 2 * a1 * a2 ^ 2) / (a0 ^ 2 * a1 * a2) } := by
  unfold heckeRatiosOfSatake spinorSecondElemSym exterior2DiagMatrix
  rw [spinorTrace_eq, Matrix.trace_diagonal, Fin.sum_univ_six, exterior2Eigenvec_eq]
  dsimp [similitudeChar]
  congr 2
  ring

/-- Exact rational evaluations of `primeTwoSplitSatake` and `primeThreeSatake` Hecke ratios and
their Böcherer--Schmidt polynomials at $X = 1/2$ and $X = 1/3$. -/
theorem ground_satake_and_hecke_evaluations :
    heckeRatiosOfSatake primeTwoSplitSatake = primeTwoHeckeRatios ∧
      (boechererSchmidtPoly primeTwoHeckeRatios).eval (1 / 2 : ℚ) = 7 / 576 ∧
      heckeRatiosOfSatake primeThreeSatake = primeThreeHeckeRatios ∧
      (boechererSchmidtPoly primeThreeHeckeRatios).eval (1 / 3 : ℚ) = 539 / 4860 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [primeTwoSplitSatake, heckeRatiosOfSatake_rat_eq, primeTwoHeckeRatios]
    norm_num
  · unfold boechererSchmidtPoly primeTwoHeckeRatios
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    norm_num
  · rw [primeThreeSatake, heckeRatiosOfSatake_rat_eq, primeThreeHeckeRatios]
    norm_num
  · unfold boechererSchmidtPoly primeThreeHeckeRatios
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    norm_num

/-- Exact rational evaluations of `primeFiveSatake` Hecke ratios and ground standard Euler
polynomials at $X = 1/2$ and $X = 1/5$. -/
theorem ground_satake_three_five_evaluations :
    heckeRatiosOfSatake primeFiveSatake = primeFiveHeckeRatios ∧
      (boechererSchmidtPoly primeFiveHeckeRatios).eval (1 / 5 : ℚ) = 5412 / 21875 ∧
      standardEulerEval primeTwoSplitSatake (1 / 2 : ℚ) = 7 / 576 ∧
      standardEulerEval primeFiveSatake (1 / 5 : ℚ) = 5412 / 21875 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [primeFiveSatake, heckeRatiosOfSatake_rat_eq, primeFiveHeckeRatios]
    norm_num
  · unfold boechererSchmidtPoly primeFiveHeckeRatios
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    norm_num
  · rw [standardEulerEval_raw, primeTwoSplitSatake]
    norm_num
  · rw [standardEulerEval_raw, primeFiveSatake]
    norm_num

/-- Exact rational evaluations of all three ground `YoshidaLiftPair` realizations at
$X = 1/2, 1/3, 1/5$ verifying $(1 - X)\,\mathrm{rankinSelbergPoly2}(Y)(X)$. -/
theorem ground_yoshida_evaluations :
    standardEulerEval (satakeOfYoshida yoshidaPrimeTwoPair) (1 / 2 : ℚ) =
        (1 / 2 : ℚ) * (rankinSelbergPoly2 yoshidaPrimeTwoPair).eval (1 / 2 : ℚ) ∧
      standardEulerEval (satakeOfYoshida yoshidaPrimeTwoPair) (1 / 2 : ℚ) = -19 / 5760 ∧
      standardEulerEval (satakeOfYoshida yoshidaPrimeThreePair) (1 / 3 : ℚ) = 12221 / 119070 ∧
      standardEulerEval (satakeOfYoshida yoshidaPrimeFivePair) (1 / 5 : ℚ) =
        10635677 / 39690000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [standardEulerEval, (yoshida_standard_poly_factorization yoshidaPrimeTwoPair
      (by simp [yoshidaPrimeTwoPair]) (by simp [yoshidaPrimeTwoPair])).1]
    simp only [eval_mul, eval_sub, eval_one, eval_X]
    norm_num
  · rw [standardEulerEval_raw]
    unfold satakeOfYoshida yoshidaPrimeTwoPair
    norm_num
  · rw [standardEulerEval_raw]
    unfold satakeOfYoshida yoshidaPrimeThreePair
    norm_num
  · rw [standardEulerEval_raw]
    unfold satakeOfYoshida yoshidaPrimeFivePair
    norm_num

/-! ### Four boundary and sharpness obstructions -/

/-- Sharpness 1 (6-dimensional vs 5-dimensional exterior square): `twistedExterior2Poly` differs
from `standardEulerPoly` by $-X \cdot Z_{F, p}(X)$ and never agrees at nonzero nonvanishing $x$. -/
theorem sharpness_six_vs_five_exterior_discrepancy {K : Type*} [Field K]
    (S : GSp4SatakeParam K) (h0 : S.alpha0 ≠ 0) (h1 : S.alpha1 ≠ 0) (h2 : S.alpha2 ≠ 0)
    {x : K} (hx : x ≠ 0) (hev : standardEulerEval S x ≠ 0) :
    twistedExterior2Poly S - standardEulerPoly S = -Polynomial.X * standardEulerPoly S ∧
      (twistedExterior2Poly S).eval x ≠ standardEulerEval S x ∧
      (twistedExterior2Poly primeTwoSplitSatake).eval (1 / 2 : ℚ) ≠
        standardEulerEval primeTwoSplitSatake (1 / 2 : ℚ) := by
  have hpoly : twistedExterior2Poly S - standardEulerPoly S =
      -Polynomial.X * standardEulerPoly S := by
    rw [twistedExterior2Poly_eq_mul_standardEulerPoly S h0 h1 h2]
    ring
  refine ⟨hpoly, ?_, ?_⟩
  · intro heq
    have hsub : (twistedExterior2Poly S - standardEulerPoly S).eval x = 0 := by
      simp only [eval_sub]
      exact sub_eq_zero.mpr heq
    rw [hpoly] at hsub
    simp only [eval_mul, eval_neg, eval_X] at hsub
    have hmul : -x * standardEulerEval S x = 0 := hsub
    exact mul_ne_zero (neg_ne_zero.mpr hx) hev hmul
  · rw [twistedExterior2Poly_eq_mul_standardEulerPoly primeTwoSplitSatake
      (by simp [primeTwoSplitSatake]) (by simp [primeTwoSplitSatake])
      (by simp [primeTwoSplitSatake])]
    simp only [eval_mul, eval_sub, eval_one, eval_X]
    change (1 - (1 / 2 : ℚ)) * standardEulerEval primeTwoSplitSatake (1 / 2 : ℚ) ≠
      standardEulerEval primeTwoSplitSatake (1 / 2 : ℚ)
    rw [ground_satake_three_five_evaluations.2.2.1]
    norm_num

/-- Sharpness 2 (failure of quadratic-twist invariance for the spinor trace): twisting by $c = -1$
negates any nonzero spinor trace while leaving `standardEulerPoly` strictly invariant. -/
theorem sharpness_spinorTrace_quadratic_twist_noninvariant {K : Type*} [Field K] [CharZero K]
    (S : GSp4SatakeParam K) (htr : spinorTrace S ≠ 0) :
    spinorTrace (similitudeTwist (-1) S) ≠ spinorTrace S ∧
      standardEulerPoly (similitudeTwist (-1) S) = standardEulerPoly S ∧
      spinorTrace (similitudeTwist (-1) primeTwoSplitSatake) ≠
        spinorTrace primeTwoSplitSatake := by
  refine ⟨?_, standardEulerPoly_twist_invariant (-1) S, ?_⟩
  · rw [spinorTrace_similitudeTwist]
    intro heq
    have h2 : (2 : K) * spinorTrace S = 0 := by linear_combination heq.symm
    exact mul_ne_zero two_ne_zero htr h2
  · rw [spinorTrace_similitudeTwist, spinorTrace_eq]
    unfold primeTwoSplitSatake
    norm_num

/-- Sharpness 3 (trivial eigenvalue zero at $X = 1$, i.e. $s = 0$): $Z_{F, p}(1) = 0$ for every
Satake parameter, making $s > 0$ the sharp positivity threshold for Ramanujan parameters. -/
theorem sharpness_vanishing_at_zero_threshold (p : ℕ) (hp : 2 ≤ p) (S : GSp4SatakeParam ℝ) :
    standardEulerEval S 1 = 0 ∧
      localStandardEulerEval p S 0 = 0 ∧
      ¬ (0 < localStandardEulerEval p S 0) ∧
      (IsRamanujanSatake S → ∀ s : ℝ, 0 < s → 0 < localStandardEulerEval p S s) := by
  have hev1 : standardEulerEval S 1 = 0 := by
    rw [standardEulerEval_raw]
    ring
  have hev0 : localStandardEulerEval p S 0 = 0 := by
    have hp0 : (p : ℝ) ^ (-(0 : ℝ)) = 1 := by simp
    unfold localStandardEulerEval localPrimeScale
    rw [hp0, hev1]
  have hnot : ¬ (0 < localStandardEulerEval p S 0) := by
    rw [hev0]
    exact lt_irrefl 0
  refine ⟨hev1, hev0, hnot, fun hram s hs ↦ ?_⟩
  have hb := (isExponentBoundedSatake_zero_of_ramanujan p hp S hram).1
  exact (localStandardEulerFactor_pos_of_exponentBounded p hp 0 s le_rfl hs S hb).1

/-- Saito--Kurokawa / CAP Satake parameter $(\alpha_0, p, \alpha_2)$ with untempered root
$\alpha_1 = p$ at prime $p$. -/
def saitoKurokawaSatake (p : ℕ) (alpha0 alpha2 : ℝ) : GSp4SatakeParam ℝ :=
  ⟨alpha0, (p : ℝ), alpha2⟩

/-- Sharpness 4 (Saito--Kurokawa / CAP pole and series divergence at $s = 1$): when $\alpha_1 = p$
and $\alpha_2 > 0$ at $p \ge 2$, $Z_{F, p}(p^{-1}) = 0$, the geometric mode
$m \mapsto (\alpha_1 p^{-1})^m$ is non-summable, and `localStandardSeriesTerm` diverges at $s = 1$.
-/
theorem sharpness_saitoKurokawa_divergence_at_one (p : ℕ) (hp : 2 ≤ p) (alpha0 alpha2 : ℝ)
    (ha2 : 0 < alpha2) :
    localStandardEulerEval p (saitoKurokawaSatake p alpha0 alpha2) 1 = 0 ∧
      ¬ Summable (fun m : ℕ ↦ ((saitoKurokawaSatake p alpha0 alpha2).alpha1 *
        localPrimeScale p 1) ^ m) ∧
      ¬ Summable (localStandardSeriesTerm p (saitoKurokawaSatake p alpha0 alpha2) 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hscale : localPrimeScale p 1 = (p : ℝ)⁻¹ := Real.rpow_neg_one (p : ℝ)
  have hev : localStandardEulerEval p (saitoKurokawaSatake p alpha0 alpha2) 1 = 0 := by
    rw [localStandardEulerEval, hscale, standardEulerEval_raw]
    simp only [saitoKurokawaSatake, mul_inv_cancel₀ hp_ne, sub_self, mul_zero, zero_mul]
  have hgeom : ¬ Summable (fun m : ℕ ↦ ((saitoKurokawaSatake p alpha0 alpha2).alpha1 *
      localPrimeScale p 1) ^ m) := by
    rw [hscale]
    simp only [saitoKurokawaSatake, mul_inv_cancel₀ hp_ne, one_pow]
    exact one_ne_zero ∘ tendsto_nhds_unique tendsto_const_nhds ∘ Summable.tendsto_atTop_zero
  refine ⟨hev, hgeom, ?_⟩
  intro hsum
  have hge1 : ∀ m : ℕ, 1 ≤ localStandardSeriesTerm p (saitoKurokawaSatake p alpha0 alpha2) 1 m := by
    intro m
    have hq_nonneg : ∀ {b : ℝ}, 0 ≤ b → ∀ n : ℕ, 0 ≤ quadHomogCoeff b n := fun hb n ↦
      Finset.sum_nonneg fun ij _ ↦
        mul_nonneg (pow_nonneg hb ij.1) (pow_nonneg (inv_nonneg.mpr hb) ij.2)
    have hqp_ge : (p : ℝ) ^ m ≤ quadHomogCoeff (p : ℝ) m := by
      have hmem : (m, 0) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (Nat.add_zero m)
      calc
        (p : ℝ) ^ m = (p : ℝ) ^ (m, 0).1 * ((p : ℝ)⁻¹) ^ (m, 0).2 := by simp
        _ ≤ ∑ ij ∈ Finset.antidiagonal m, (p : ℝ) ^ ij.1 * ((p : ℝ)⁻¹) ^ ij.2 :=
          Finset.single_le_sum
            (fun ij _ ↦ mul_nonneg (pow_nonneg (le_of_lt hp_pos) ij.1)
              (pow_nonneg (inv_nonneg.mpr (le_of_lt hp_pos)) ij.2)) hmem
    have hcoeff_ge : (p : ℝ) ^ m ≤
        completeHomogStdCoeff (saitoKurokawaSatake p alpha0 alpha2) m := by
      unfold completeHomogStdCoeff saitoKurokawaSatake
      dsimp
      let gTerm : ℕ × ℕ → ℝ := fun kl ↦
        ∑ pq ∈ Finset.antidiagonal kl.2, quadHomogCoeff (p : ℝ) pq.1 * quadHomogCoeff alpha2 pq.2
      have hkl : (0, m) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (Nat.zero_add m)
      have hpq : (m, 0) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (Nat.add_zero m)
      have dinner : (p : ℝ) ^ m ≤ gTerm (0, m) :=
        calc
          (p : ℝ) ^ m = (p : ℝ) ^ m * 1 := (mul_one _).symm
          _ ≤ quadHomogCoeff (p : ℝ) (m, 0).1 * quadHomogCoeff alpha2 (m, 0).2 := by
            rw [quadHomogCoeff_zero]
            exact mul_le_mul_of_nonneg_right hqp_ge zero_le_one
          _ ≤ gTerm (0, m) :=
            Finset.single_le_sum
              (fun pq _ ↦ mul_nonneg (hq_nonneg (le_of_lt hp_pos) pq.1)
                (hq_nonneg (le_of_lt ha2) pq.2)) hpq
      exact le_trans dinner (Finset.single_le_sum (f := gTerm)
        (fun kl _ ↦ Finset.sum_nonneg fun pq _ ↦
          mul_nonneg (hq_nonneg (le_of_lt hp_pos) pq.1) (hq_nonneg (le_of_lt ha2) pq.2)) hkl)
    rw [localStandardSeriesTerm, hscale]
    calc
      (1 : ℝ) = (p : ℝ) ^ m * ((p : ℝ)⁻¹) ^ m := by
        rw [← mul_pow, mul_inv_cancel₀ hp_ne, one_pow]
      _ ≤ completeHomogStdCoeff (saitoKurokawaSatake p alpha0 alpha2) m * ((p : ℝ)⁻¹) ^ m :=
        mul_le_mul_of_nonneg_right hcoeff_ge (pow_nonneg (inv_nonneg.mpr (le_of_lt hp_pos)) m)
  have htend := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have hdist := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans zero_le_one (hge1 N))] at hdist
  linarith [hge1 N]

end NumberTheory.Automorphic.ExteriorStdPol4
