module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducibility of Siegel Degenerate Principal Series on Quasi-Split Unitary Groups

This module formalizes Siegel parabolic geometry, Kudla--Rallis Bruhat and Jacquet filtrations,
Shimura--Tan Gindikin--Karpelevich rational intertwining polynomials in $X = q^{-2s}$, and Tan's
complete real reducibility locus classification for $I_r(s, \chi) =
\mathrm{Ind}_{P_r}^{U(r,r)}(\chi(\det)|\det|_{E_v}^s)$ on $U(r, r)(F_v)$ of split rank $r \ge 2$:
1. Block-matrix skew-Hermitian geometry ($J_r$, $M_r \simeq \mathrm{GL}_r(E_v)$, $N_r \simeq
   \mathrm{Herm}_r(E_v)$, Weyl inversion, and Levi conjugation).
2. Relative split rank $r$ vs. absolute rank $2r$, $C_r$ root dimensions, and modular exponent $r$.
3. Bruhat double cosets $P_r \backslash U(r, r) / P_r$ ($0 \le t \le r$), cell dimensions
   $2t(r - t) + t^2$, Jacquet exponents $s - r/2 + t$, and Levi central-character collisions.
4. Gindikin--Karpelevich polynomials in $\mathbb{Q}[X]$, $C_r$ root telescoping, positive roots,
   and unitary-axis ($s = 0$, $X = 1$) holomorphy dichotomy.
5. Non-self-dual irreducibility, Tan's critical window $0 \le m \le 2r$ with $m \equiv \epsilon
   \pmod 2$ at $s_0 = (m - r)/2$, vector-space filtration subquotients and spherical uniqueness on
   `Fin (r + 1) → K`, and sharpness contrasts including $r \ge 2$ versus $r = 1$.

## References
* S. S. Kudla and S. Rallis, Israel J. Math. **78** (1992), 209--256.
* S. S. Kudla and W. J. Sweet, Jr., Israel J. Math. **98** (1997), 253--306.
* V. Tan, Canad. J. Math. **51** (1999), no. 1, 164--196, Proposition 2.1 and Theorem 3.2.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace PadicGroups.SiegelDegenerateReducibility
/-! ### 1. Siegel Skew-Hermitian Geometry and Parabolic Block Matrices -/
/-- Split skew-Hermitian form matrix $J_r = \begin{pmatrix} 0 & I_r \\ -I_r & 0 \end{pmatrix}$. -/
def siegelSkewMatrix (E : Type*) [CommRing E] (r : ℕ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E := Matrix.fromBlocks 0 1 (-1) 0
/-- Explicit inverse $-J_r = \begin{pmatrix} 0 & -I_r \\ I_r & 0 \end{pmatrix}$ of $J_r$. -/
def siegelSkewInv (E : Type*) [CommRing E] (r : ℕ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E := Matrix.fromBlocks 0 (-1) 1 0
/-- Block-diagonal matrix $\mathrm{diag}(a, d)$ on $E^r \oplus E^r$. -/
def siegelLeviMatrix {E : Type*} [CommRing E] {r : ℕ} (a d : Matrix (Fin r) (Fin r) E) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E := Matrix.fromBlocks a 0 0 d
/-- Siegel Levi embedding $m(a) = \mathrm{diag}(a, (a^{-1})^*)$ for $a \in \mathrm{GL}_r(E)$. -/
def siegelLeviUnit {E : Type*} [CommRing E] [StarRing E] {r : ℕ}
    (a : (Matrix (Fin r) (Fin r) E)ˣ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E :=
  Matrix.fromBlocks a.val 0 0 ((↑a⁻¹ : Matrix (Fin r) (Fin r) E).conjTranspose)
/-- Siegel unipotent matrix $n(b) = \begin{pmatrix} I_r & b \\ 0 & I_r \end{pmatrix}$. -/
def siegelUnipotentMatrix {E : Type*} [CommRing E] {r : ℕ} (b : Matrix (Fin r) (Fin r) E) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E := Matrix.fromBlocks 1 b 0 1
/-- The split skew-Hermitian matrix satisfies $J_r^2 = -I_{2r}$. -/
theorem siegelSkewMatrix_mul_self (E : Type*) [CommRing E] (r : ℕ) :
    siegelSkewMatrix E r * siegelSkewMatrix E r = -1 := by
  rw [siegelSkewMatrix, Matrix.fromBlocks_multiply]
  simp only [mul_zero, mul_one, mul_neg, zero_add, add_zero, neg_zero]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
/-- Right inverse identity $J_r \cdot (-J_r) = I_{2r}$. -/
@[scoped simp]
theorem siegelSkewMatrix_mul_inv (E : Type*) [CommRing E] (r : ℕ) :
    siegelSkewMatrix E r * siegelSkewInv E r = 1 := by
  rw [siegelSkewMatrix, siegelSkewInv, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]
/-- Left inverse identity $(-J_r) \cdot J_r = I_{2r}$. -/
@[scoped simp]
theorem siegelSkewInv_mul_self (E : Type*) [CommRing E] (r : ℕ) :
    siegelSkewInv E r * siegelSkewMatrix E r = 1 := by
  rw [siegelSkewMatrix, siegelSkewInv, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]
/-- Skew-Hermitian symmetry $J_r^* = -J_r$ under conjugate transpose. -/
@[scoped simp]
theorem conjTranspose_siegelSkewMatrix (E : Type*) [CommRing E] [StarRing E] (r : ℕ) :
    (siegelSkewMatrix E r).conjTranspose = -siegelSkewMatrix E r := by
  rw [siegelSkewMatrix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
  simp
/-- Identity property $\mathrm{diag}(1, 1) = I_{2r}$ of the block-diagonal Levi constructor. -/
@[scoped simp]
theorem siegelLeviMatrix_one (E : Type*) [CommRing E] (r : ℕ) :
    siegelLeviMatrix (1 : Matrix (Fin r) (Fin r) E) 1 = 1 := Matrix.fromBlocks_one
/-- Block-diagonal multiplication $\mathrm{diag}(a_1, d_1)\,\mathrm{diag}(a_2, d_2)$. -/
theorem siegelLeviMatrix_mul {E : Type*} [CommRing E] {r : ℕ}
    (a₁ d₁ a₂ d₂ : Matrix (Fin r) (Fin r) E) :
    siegelLeviMatrix a₁ d₁ * siegelLeviMatrix a₂ d₂ = siegelLeviMatrix (a₁ * a₂) (d₁ * d₂) := by
  simp [siegelLeviMatrix, Matrix.fromBlocks_multiply]
/-- Longest Weyl conjugation $J_r^{-1}\,\mathrm{diag}(a, d)\,J_r = \mathrm{diag}(d, a)$. -/
theorem siegelSkew_conj_leviMatrix {E : Type*} [CommRing E] {r : ℕ}
    (a d : Matrix (Fin r) (Fin r) E) :
    siegelSkewInv E r * siegelLeviMatrix a d * siegelSkewMatrix E r = siegelLeviMatrix d a := by
  simp [siegelSkewInv, siegelLeviMatrix, siegelSkewMatrix, Matrix.fromBlocks_multiply]
/-- Identity preservation $m(1) = I_{2r}$ for the Siegel Levi unit embedding. -/
@[scoped simp]
theorem siegelLeviUnit_one (E : Type*) [CommRing E] [StarRing E] (r : ℕ) :
    siegelLeviUnit (1 : (Matrix (Fin r) (Fin r) E)ˣ) = 1 := by
  simp [siegelLeviUnit, Matrix.fromBlocks_one]
/-- Group homomorphism $m(a b) = m(a)\,m(b)$ of $\mathrm{GL}_r(E) \hookrightarrow U(r, r)$. -/
theorem siegelLeviUnit_mul {E : Type*} [CommRing E] [StarRing E] {r : ℕ}
    (a b : (Matrix (Fin r) (Fin r) E)ˣ) :
    siegelLeviUnit (a * b) = siegelLeviUnit a * siegelLeviUnit b := by
  simp [siegelLeviUnit, Matrix.fromBlocks_multiply, mul_inv_rev]
/-- Every Siegel Levi element $m(a)$ preserves $J_r$: $m(a)^* J_r m(a) = J_r$. -/
theorem siegelLeviUnit_preserves_skew {E : Type*} [CommRing E] [StarRing E] {r : ℕ}
    (a : (Matrix (Fin r) (Fin r) E)ˣ) :
    (siegelLeviUnit a).conjTranspose * siegelSkewMatrix E r * siegelLeviUnit a =
      siegelSkewMatrix E r := by
  rw [siegelLeviUnit, siegelSkewMatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose, mul_zero, zero_mul,
    mul_one, mul_neg, neg_mul, neg_zero, add_zero, zero_add]
  have h1 : (a.val).conjTranspose * (↑a⁻¹ : Matrix (Fin r) (Fin r) E).conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  rw [h1, a.inv_mul]
/-- Longest Weyl conjugation on $M_r$ maps $m(a)$ to $\mathrm{diag}((a^{-1})^*, a)$. -/
theorem siegelSkew_conj_leviUnit {E : Type*} [CommRing E] [StarRing E] {r : ℕ}
    (a : (Matrix (Fin r) (Fin r) E)ˣ) :
    siegelSkewInv E r * siegelLeviUnit a * siegelSkewMatrix E r =
      siegelLeviMatrix ((↑a⁻¹ : Matrix (Fin r) (Fin r) E).conjTranspose) a.val :=
  siegelSkew_conj_leviMatrix a.val ((↑a⁻¹ : Matrix (Fin r) (Fin r) E).conjTranspose)
/-- Unipotent identity $n(0) = I_{2r}$ on the Siegel radical. -/
@[scoped simp]
theorem siegelUnipotentMatrix_zero (E : Type*) [CommRing E] (r : ℕ) :
    siegelUnipotentMatrix (0 : Matrix (Fin r) (Fin r) E) = 1 := Matrix.fromBlocks_one
/-- Additive-to-multiplicative homomorphism $n(b_1 + b_2) = n(b_1)\,n(b_2)$ of $N_r$. -/
theorem siegelUnipotentMatrix_add {E : Type*} [CommRing E] {r : ℕ}
    (b₁ b₂ : Matrix (Fin r) (Fin r) E) :
    siegelUnipotentMatrix (b₁ + b₂) = siegelUnipotentMatrix b₁ * siegelUnipotentMatrix b₂ := by
  rw [siegelUnipotentMatrix, siegelUnipotentMatrix, siegelUnipotentMatrix,
    Matrix.fromBlocks_multiply]
  simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [add_comm b₁ b₂]
/-- Unipotent inversion identity $n(b)\,n(-b) = I_{2r}$. -/
theorem siegelUnipotentMatrix_mul_neg {E : Type*} [CommRing E] {r : ℕ}
    (b : Matrix (Fin r) (Fin r) E) :
    siegelUnipotentMatrix b * siegelUnipotentMatrix (-b) = 1 := by
  rw [← siegelUnipotentMatrix_add, add_neg_cancel, siegelUnipotentMatrix_zero]
/-- Every Siegel unipotent matrix has determinant $1$. -/
@[scoped simp]
theorem det_siegelUnipotentMatrix {E : Type*} [CommRing E] {r : ℕ}
    (b : Matrix (Fin r) (Fin r) E) : (siegelUnipotentMatrix b).det = 1 := by
  rw [siegelUnipotentMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
/-- Exact characterization of $N_r \subset U(r, r)$: $n(b)^* J_r n(b) = J_r \iff b^* = b$. -/
theorem siegelUnipotent_preserves_skew_iff {E : Type*} [CommRing E] [StarRing E] {r : ℕ}
    (b : Matrix (Fin r) (Fin r) E) :
    (siegelUnipotentMatrix b).conjTranspose * siegelSkewMatrix E r * siegelUnipotentMatrix b =
        siegelSkewMatrix E r ↔ b.IsHermitian := by
  rw [siegelUnipotentMatrix, siegelSkewMatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, mul_one, mul_zero, mul_neg,
    neg_zero, zero_mul, neg_one_mul, zero_add, add_zero]
  constructor
  · intro h
    have h₂₂ := congr_arg (fun M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) E ↦
      fun i j : Fin r ↦ M (Sum.inr i) (Sum.inr j)) h
    have hsub : -b + b.conjTranspose = 0 := Matrix.ext fun i j ↦ congr_fun (congr_fun h₂₂ i) j
    exact (neg_add_eq_zero.mp hsub).symm
  · intro hb
    rw [hb.eq, neg_add_cancel]
/-- Adjoint Levi conjugation $m(a)\,n(b)\,m(a^{-1}) = n(a b a^*)$ on $N_r$. -/
theorem siegelLeviUnit_conj_unipotent {E : Type*} [CommRing E] [StarRing E] {r : ℕ}
    (a : (Matrix (Fin r) (Fin r) E)ˣ) (b : Matrix (Fin r) (Fin r) E) :
    siegelLeviUnit a * siegelUnipotentMatrix b * siegelLeviUnit a⁻¹ =
      siegelUnipotentMatrix (a.val * b * (a.val).conjTranspose) := by
  rw [siegelLeviUnit, siegelUnipotentMatrix, siegelLeviUnit, inv_inv,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, siegelUnipotentMatrix]
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
  have h2 : (↑a⁻¹ : Matrix (Fin r) (Fin r) E).conjTranspose * (a.val).conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  rw [a.mul_inv, h2]
/-! ### 2. Relative Split Rank, Local Quadratic Parameters, and Modular Exponent -/
/-- Numerical invariants of $I_r(s, \chi)$ on $U(r, r)(F_v)$: split rank $r$, residue cardinality
$q$, inertial degree $f_{E/F}$, ramification index $e_{E/F}$, and order of $\chi|_{F_v^\times}$. -/
structure SiegelLeviParam where
  /-- Relative $F_v$-split rank $r$ of the quasi-split unitary group $U(r, r)(F_v)$. -/
  splitRank : ℕ
  /-- Finite residue field cardinality $q$ of the base non-archimedean local field $F_v$. -/
  residueCard : ℕ
  /-- Inertial degree $f_{E/F} \in \{1, 2\}$ of the quadratic extension $E_v / F_v$. -/
  inertialDeg : ℕ
  /-- Ramification index $e_{E/F} \in \{1, 2\}$ of the quadratic extension $E_v / F_v$. -/
  ramificationIdx : ℕ
  /-- Order of $\chi|_{F_v^\times}$ ($1$ trivial, $2$ quadratic, $\ge 3$ non-self-dual). -/
  restrictionOrder : ℕ
/-- Extensionality for `SiegelLeviParam`. -/
@[scoped ext]
theorem SiegelLeviParam.ext {P Q : SiegelLeviParam} (h₁ : P.splitRank = Q.splitRank)
    (h₂ : P.residueCard = Q.residueCard) (h₃ : P.inertialDeg = Q.inertialDeg)
    (h₄ : P.ramificationIdx = Q.ramificationIdx) (h₅ : P.restrictionOrder = Q.restrictionOrder) :
    P = Q := by cases P with | mk _ _ _ _ _ => cases Q with | mk _ _ _ _ _ => congr
/-- Pointed spectral evaluation configuration pairing `SiegelLeviParam` with Bruhat stratum $t$
and rational spectral parameter $s = \text{spectralNumer} / \text{spectralDenom}$. -/
structure SiegelSeriesPoint where
  /-- Underlying Siegel Levi and local quadratic extension parameter tuple. -/
  param : SiegelLeviParam
  /-- Kudla--Rallis Bruhat double-coset stratum index $t \in \{0, \dots, r\}$. -/
  stratumIdx : ℕ
  /-- Signed integer numerator of the rational spectral parameter $s \in \mathbb{Q}$. -/
  spectralNumer : ℤ
  /-- Positive natural denominator of the rational spectral parameter $s \in \mathbb{Q}$. -/
  spectralDenom : ℕ
/-- Extensionality for `SiegelSeriesPoint`. -/
@[scoped ext]
theorem SiegelSeriesPoint.ext {p q : SiegelSeriesPoint} (h₁ : p.param = q.param)
    (h₂ : p.stratumIdx = q.stratumIdx) (h₃ : p.spectralNumer = q.spectralNumer)
    (h₄ : p.spectralDenom = q.spectralDenom) : p = q := by
  cases p with | mk _ _ _ _ => cases q with | mk _ _ _ _ => congr
/-- Parity $\epsilon \in \{0, 1\}$ of $\chi|_{F_v^\times} = \omega_{E_v/F_v}^\epsilon$. -/
def charParity (P : SiegelLeviParam) : ℕ := (P.restrictionOrder + 1) % 2
/-- Rational spectral coordinate $s = \text{num} / \text{den} \in \mathbb{Q}$. -/
def seriesSpectralCoord (pt : SiegelSeriesPoint) : ℚ :=
  (pt.spectralNumer : ℚ) / (pt.spectralDenom : ℚ)
/-- Structural admissibility: $r \ge 2$, $q \ge 2$, $f_{E/F} \in \{1, 2\}$, $f_{E/F} e_{E/F} = 2$,
and $1 \le \text{restrictionOrder}$. -/
def IsAdmissibleSiegelParam (P : SiegelLeviParam) : Prop :=
  2 ≤ P.splitRank ∧ 2 ≤ P.residueCard ∧ (P.inertialDeg = 1 ∨ P.inertialDeg = 2) ∧
    P.inertialDeg * P.ramificationIdx = 2 ∧ 1 ≤ P.restrictionOrder
/-- Conjugate-self-dual regime $\chi|_{F_v^\times} \in \{1, \omega_{E_v/F_v}\}$. -/
def IsConjugateSelfDualParam (P : SiegelLeviParam) : Prop :=
  IsAdmissibleSiegelParam P ∧ (P.restrictionOrder = 1 ∨ P.restrictionOrder = 2)
/-- Non-conjugate-self-dual regime $\chi|_{F_v^\times} \notin \{1, \omega_{E_v/F_v}\}$. -/
def IsNonSelfDualParam (P : SiegelLeviParam) : Prop :=
  IsAdmissibleSiegelParam P ∧ 3 ≤ P.restrictionOrder
/-- Admissibility of a pointed Siegel series configuration (`t ≤ r` and `1 ≤ spectralDenom`). -/
def IsAdmissibleSeriesPoint (pt : SiegelSeriesPoint) : Prop :=
  IsAdmissibleSiegelParam pt.param ∧ pt.stratumIdx ≤ pt.param.splitRank ∧ 1 ≤ pt.spectralDenom
/-- Ground producer 1: $r = 2$, $q = 3$, inert ($f = 2, e = 1$), even parity ($\epsilon = 0$). -/
def siegelParamRankTwoInert : SiegelLeviParam := ⟨2, 3, 2, 1, 1⟩
/-- Ground producer 2: $r = 4$, $q = 5$, ramified ($f = 1, e = 2$), odd parity ($\epsilon = 1$). -/
def siegelParamRankFourRamified : SiegelLeviParam := ⟨4, 5, 1, 2, 2⟩
/-- Ground producer 3: $r = 3$, $q = 7$, inert ($f = 2, e = 1$), odd parity ($\epsilon = 1$). -/
def siegelParamRankThreeInertOdd : SiegelLeviParam := ⟨3, 7, 2, 1, 2⟩
/-- Ground producer 4: $r = 3$, $q = 7$, inert, order-$3$ non-conjugate-self-dual. -/
def siegelParamRankThreeNonSelfDual : SiegelLeviParam := ⟨3, 7, 2, 1, 3⟩
/-- Ground producer 5: $r = 5$, $q = 11$, ramified, order-$4$ non-conjugate-self-dual. -/
def siegelParamRankFiveNonSelfDual : SiegelLeviParam := ⟨5, 11, 1, 2, 4⟩
/-- Ground producer 1 for `SiegelSeriesPoint`: $r = 2$ inert at $t = 1$, $s = -1$. -/
def criticalPointRankTwoBottom : SiegelSeriesPoint := ⟨siegelParamRankTwoInert, 1, -1, 1⟩
/-- Ground producer 2 for `SiegelSeriesPoint`: $r = 4$ ramified at $t = 2$, $s = 1/2$. -/
def criticalPointRankFourHalf : SiegelSeriesPoint := ⟨siegelParamRankFourRamified, 2, 1, 2⟩
/-- Ground producer 3 for `SiegelSeriesPoint`: $r = 3$ inert odd at $t = 2$, $s = 1$. -/
def criticalPointRankThreeOne : SiegelSeriesPoint := ⟨siegelParamRankThreeInertOdd, 2, 1, 1⟩
/-- Ground producer 4 for `SiegelSeriesPoint`: $r = 3$ non-self-dual at $t = 3$, $s = 3/4$. -/
def offLocusPointRankThree : SiegelSeriesPoint := ⟨siegelParamRankThreeNonSelfDual, 3, 3, 4⟩
/-- Field-by-field distinctness and non-vanishing of the primary `SiegelLeviParam` producers. -/
theorem siegelLeviParam_producers_distinct_nonzero :
    siegelParamRankTwoInert.splitRank ≠ siegelParamRankFourRamified.splitRank ∧
      siegelParamRankTwoInert.residueCard ≠ siegelParamRankFourRamified.residueCard ∧
      siegelParamRankTwoInert.inertialDeg ≠ siegelParamRankFourRamified.inertialDeg ∧
      siegelParamRankThreeInertOdd.ramificationIdx ≠
        siegelParamRankThreeInertOdd.restrictionOrder ∧
      siegelParamRankTwoInert.restrictionOrder ≠ siegelParamRankFourRamified.restrictionOrder :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Field-by-field distinctness and non-vanishing of the primary `SiegelSeriesPoint` producers. -/
theorem siegelSeriesPoint_producers_distinct_nonzero :
    criticalPointRankTwoBottom.param ≠ criticalPointRankFourHalf.param ∧
      criticalPointRankTwoBottom.stratumIdx ≠ criticalPointRankFourHalf.stratumIdx ∧
      criticalPointRankTwoBottom.spectralNumer ≠ criticalPointRankFourHalf.spectralNumer ∧
      criticalPointRankTwoBottom.spectralDenom ≠ criticalPointRankFourHalf.spectralDenom ∧
      criticalPointRankTwoBottom.spectralNumer ≠ 0 := by
  refine ⟨fun h ↦ ?_, by decide, by decide, by decide, by decide⟩
  have hr := congr_arg SiegelLeviParam.splitRank h
  norm_num [criticalPointRankTwoBottom, criticalPointRankFourHalf,
    siegelParamRankTwoInert, siegelParamRankFourRamified] at hr
/-- Unconditional admissibility of `siegelParamRankTwoInert`. -/
theorem isAdmissibleSiegelParam_rankTwoInert :
    IsAdmissibleSiegelParam siegelParamRankTwoInert := by
  norm_num [IsAdmissibleSiegelParam, siegelParamRankTwoInert]
/-- Unconditional admissibility of `siegelParamRankFourRamified`. -/
theorem isAdmissibleSiegelParam_rankFourRamified :
    IsAdmissibleSiegelParam siegelParamRankFourRamified := by
  norm_num [IsAdmissibleSiegelParam, siegelParamRankFourRamified]
/-- Unconditional conjugate-self-duality of `siegelParamRankTwoInert`. -/
theorem isConjugateSelfDualParam_rankTwoInert :
    IsConjugateSelfDualParam siegelParamRankTwoInert :=
  ⟨isAdmissibleSiegelParam_rankTwoInert, Or.inl rfl⟩
/-- Unconditional conjugate-self-duality of `siegelParamRankFourRamified`. -/
theorem isConjugateSelfDualParam_rankFourRamified :
    IsConjugateSelfDualParam siegelParamRankFourRamified :=
  ⟨isAdmissibleSiegelParam_rankFourRamified, Or.inr rfl⟩
/-- Unconditional conjugate-self-duality of `siegelParamRankThreeInertOdd`. -/
theorem isConjugateSelfDualParam_rankThreeInertOdd :
    IsConjugateSelfDualParam siegelParamRankThreeInertOdd := by
  norm_num [IsConjugateSelfDualParam, IsAdmissibleSiegelParam, siegelParamRankThreeInertOdd]
/-- Unconditional non-conjugate-self-duality of `siegelParamRankThreeNonSelfDual`. -/
theorem isNonSelfDualParam_rankThreeNonSelfDual :
    IsNonSelfDualParam siegelParamRankThreeNonSelfDual := by
  norm_num [IsNonSelfDualParam, IsAdmissibleSiegelParam, siegelParamRankThreeNonSelfDual]
/-- Unconditional non-conjugate-self-duality of `siegelParamRankFiveNonSelfDual`. -/
theorem isNonSelfDualParam_rankFiveNonSelfDual :
    IsNonSelfDualParam siegelParamRankFiveNonSelfDual := by
  norm_num [IsNonSelfDualParam, IsAdmissibleSiegelParam, siegelParamRankFiveNonSelfDual]
/-- Unconditional admissibility of `criticalPointRankTwoBottom`. -/
theorem isAdmissibleSeriesPoint_rankTwoBottom :
    IsAdmissibleSeriesPoint criticalPointRankTwoBottom :=
  ⟨isAdmissibleSiegelParam_rankTwoInert, by decide, by decide⟩
/-- Unconditional admissibility of `criticalPointRankFourHalf`. -/
theorem isAdmissibleSeriesPoint_rankFourHalf :
    IsAdmissibleSeriesPoint criticalPointRankFourHalf :=
  ⟨isAdmissibleSiegelParam_rankFourRamified, by decide, by decide⟩
/-- Unconditional admissibility of `criticalPointRankThreeOne`. -/
theorem isAdmissibleSeriesPoint_rankThreeOne :
    IsAdmissibleSeriesPoint criticalPointRankThreeOne :=
  ⟨isConjugateSelfDualParam_rankThreeInertOdd.1, by decide, by decide⟩
/-- Absolute reductive rank $2r$ of $U(r, r)$ over the algebraic closure $\overline{F}_v$. -/
def absoluteUnitaryRank (r : ℕ) : ℕ := 2 * r
/-- Dimension $4r^2$ of $U(r, r)$ as an $F_v$-group, matching $(2r)^2$. -/
def unitaryGroupDimF (r : ℕ) : ℕ := 4 * r * r
/-- Dimension $2r^2$ over $F_v$ of the Siegel Levi subgroup $M_r \simeq \mathrm{GL}_r(E_v)$. -/
def siegelLeviDimF (r : ℕ) : ℕ := 2 * r * r
/-- Dimension $r^2$ over $F_v$ of the Hermitian Siegel unipotent radical $N_r$. -/
def siegelUnipotentDimF (r : ℕ) : ℕ := r * r
/-- Dimension $3r^2$ over $F_v$ of the Siegel parabolic subgroup $P_r = M_r N_r$. -/
def siegelParabolicDimF (r : ℕ) : ℕ := 3 * r * r
/-- Dimension $2r(r - 1) + r$ over $F_v$ of the maximal Borel unipotent radical of $U(r, r)$. -/
def borelPositiveUnipotentDimF (r : ℕ) : ℕ := 2 * r * (r - 1) + r
/-- Modular character exponent $r$ of $P_r$: $\delta_{P_r}(m(a)) = |\det a|_{E_v}^r$. -/
def siegelModularExponent (P : SiegelLeviParam) : ℕ := P.splitRank
/-- Residue cardinality $q_E = q^{f_{E/F}}$ of $E_v / F_v$. -/
def extensionResidueCard (P : SiegelLeviParam) : ℕ := P.residueCard ^ P.inertialDeg
/-- Real evaluation $\delta_{P_r}(m(a)) = q_E^{-r \cdot v_E(\det a)}$ of the Siegel modulus. -/
noncomputable def siegelModulusAtVal (P : SiegelLeviParam) (vDetE : ℤ) : ℝ :=
  (extensionResidueCard P : ℝ) ^ (-(siegelModularExponent P : ℤ) * vDetE)
/-- For $r \ge 2$, $r < 2r$ and both Borel $C_r$ and Siegel decompositions recover $4r^2$. -/
theorem unitaryRank_and_parabolic_dim_identities {r : ℕ} (hr : 2 ≤ r) :
    r < absoluteUnitaryRank r ∧
      siegelParabolicDimF r = siegelLeviDimF r + siegelUnipotentDimF r ∧
      unitaryGroupDimF r = siegelParabolicDimF r + siegelUnipotentDimF r ∧
      unitaryGroupDimF r = absoluteUnitaryRank r + 2 * borelPositiveUnipotentDimF r := by
  unfold absoluteUnitaryRank siegelParabolicDimF siegelLeviDimF siegelUnipotentDimF
    unitaryGroupDimF borelPositiveUnipotentDimF
  refine ⟨by omega, by ring, by ring, ?_⟩
  zify [(by omega : 1 ≤ r)]
  ring
/-- Unit-valuation triviality $\delta_{P_r}(m(a)) = 1$ when $v_E(\det a) = 0$. -/
@[scoped simp]
theorem siegelModulusAtVal_zero (P : SiegelLeviParam) : siegelModulusAtVal P 0 = 1 := by
  simp [siegelModulusAtVal]
/-- Positivity, multiplicativity, and base uniformity of $\delta_{P_r}$ on $F_v^\times$. -/
theorem siegelModulusAtVal_mul_and_baseUniformity {P : SiegelLeviParam}
    (hP : IsAdmissibleSiegelParam P) (v₁ v₂ k : ℤ) :
    2 ≤ siegelModularExponent P ∧ 0 < siegelModulusAtVal P v₁ ∧
      siegelModulusAtVal P (v₁ + v₂) = siegelModulusAtVal P v₁ * siegelModulusAtVal P v₂ ∧
      siegelModulusAtVal P ((P.ramificationIdx : ℤ) * k) =
        (P.residueCard : ℝ) ^ (-(2 * (siegelModularExponent P : ℤ) * k)) := by
  rcases hP with ⟨hr, hq, _, hef, _⟩
  have hq_pos : (0 : ℝ) < (P.residueCard : ℝ) := by exact_mod_cast (by omega : 0 < P.residueCard)
  have hqE_pos : (0 : ℝ) < (extensionResidueCard P : ℝ) := by
    unfold extensionResidueCard
    positivity
  refine ⟨hr, zpow_pos hqE_pos _, ?_, ?_⟩
  · unfold siegelModulusAtVal
    rw [mul_add, zpow_add₀ hqE_pos.ne']
  · unfold siegelModulusAtVal extensionResidueCard siegelModularExponent
    rw [Nat.cast_pow, ← zpow_natCast (P.residueCard : ℝ) P.inertialDeg, ← zpow_mul]
    congr 1
    have hef_int : (P.inertialDeg : ℤ) * (P.ramificationIdx : ℤ) = 2 := by exact_mod_cast hef
    calc
      (P.inertialDeg : ℤ) * (-(P.splitRank : ℤ) * ((P.ramificationIdx : ℤ) * k))
        = -(((P.inertialDeg : ℤ) * (P.ramificationIdx : ℤ)) * (P.splitRank : ℤ) * k) := by ring
      _ = -(2 * (P.splitRank : ℤ) * k) := by rw [hef_int]
/-! ### 3. Kudla--Rallis Bruhat Double-Coset Filtration and Orbit Dimensions -/
/-- Cardinality $r + 1$ of the Siegel Bruhat double-coset space $P_r \backslash U(r, r) / P_r$. -/
def bruhatCosetCount (r : ℕ) : ℕ := r + 1
/-- Dimension $2 t (r - t) + t^2$ over $F_v$ of the $t$-th Bruhat cell $P_r \eta_t P_r / P_r$. -/
def bruhatCellDimF (r t : ℕ) : ℕ := 2 * t * (r - t) + t * t
/-- Codimension $(r - t)^2$ over $F_v$ of the $t$-th Bruhat cell inside $P_r \backslash U(r, r)$. -/
def bruhatCellCodimF (r t : ℕ) : ℕ := (r - t) * (r - t)
/-- Total $F_v$-dimension $3r^2 + 2t(r - t) + t^2$ of $P_r \eta_t P_r$ inside $U(r, r)$. -/
def bruhatDoubleCosetDimF (r t : ℕ) : ℕ := siegelParabolicDimF r + bruhatCellDimF r t
/-- Cardinality of `Fin (bruhatCosetCount r)` recovers the $r + 1$ Kudla--Rallis double cosets. -/
@[scoped simp]
theorem card_fin_bruhatCosetCount (r : ℕ) :
    Fintype.card (Fin (bruhatCosetCount r)) = r + 1 := by
  rw [bruhatCosetCount]
  exact Fintype.card_fin (r + 1)
/-- Closed-cell dimension `bruhatCellDimF r 0 = 0` at $t = 0$ ($\eta_0 = I_{2r}$). -/
@[scoped simp]
theorem bruhatCellDimF_at_bottom (r : ℕ) : bruhatCellDimF r 0 = 0 := by simp [bruhatCellDimF]
/-- Open big-cell dimension `bruhatCellDimF r r = r^2` at $t = r$, exhausting $4r^2$. -/
theorem bruhatCellDimF_at_open_cell (r : ℕ) :
    bruhatCellDimF r r = siegelUnipotentDimF r ∧
      bruhatCellCodimF r r = 0 ∧
      bruhatDoubleCosetDimF r r = unitaryGroupDimF r := by
  refine ⟨by simp [bruhatCellDimF, siegelUnipotentDimF], by simp [bruhatCellCodimF], ?_⟩
  unfold bruhatDoubleCosetDimF siegelParabolicDimF bruhatCellDimF unitaryGroupDimF
  rw [Nat.sub_self]
  ring
/-- Complementary cell-dimension plus codimension identity across all strata $0 \le t \le r$. -/
theorem bruhatCellDimF_add_codim {r t : ℕ} (ht : t ≤ r) :
    bruhatCellDimF r t + bruhatCellCodimF r t = siegelUnipotentDimF r := by
  unfold bruhatCellDimF bruhatCellCodimF siegelUnipotentDimF
  zify [ht]
  ring
/-- Strict monotonicity and odd-step growth $d_r(t + 1) - d_r(t) = 2(r - t) - 1$ ($0 \le t < r$). -/
theorem bruhatCellDimF_strictMono_step {r t : ℕ} (ht : t < r) :
    bruhatCellDimF r t < bruhatCellDimF r (t + 1) ∧
      bruhatCellDimF r (t + 1) - bruhatCellDimF r t = 2 * (r - t) - 1 := by
  have hle1 : t ≤ r := Nat.le_of_lt ht
  have hle2 : t + 1 ≤ r := ht
  have hpos : 1 ≤ 2 * (r - t) := by omega
  have hdiff : (bruhatCellDimF r (t + 1) : ℤ) - (bruhatCellDimF r t : ℤ) =
      2 * ((r : ℤ) - (t : ℤ)) - 1 := by
    unfold bruhatCellDimF
    zify [hle1, hle2]
    ring
  have hlt : bruhatCellDimF r t < bruhatCellDimF r (t + 1) := by
    have hgt : (0 : ℤ) < (bruhatCellDimF r (t + 1) : ℤ) - (bruhatCellDimF r t : ℤ) := by
      rw [hdiff]
      omega
    omega
  refine ⟨hlt, ?_⟩
  zify [Nat.le_of_lt hlt, hle1, hpos]
  exact hdiff
/-! ### 4. Normalized Jacquet Filtration Exponents and Central-Character Collisions -/
/-- Normalized Kudla--Rallis Jacquet filtration exponent $s - r/2 + t \in \mathbb{Q}$. -/
def jacquetStratumExponent (r t : ℕ) (s : ℚ) : ℚ := s - (r : ℚ) / 2 + (t : ℚ)
/-- Real-valued companion $s - r/2 + t \in \mathbb{R}$ of the normalized Jacquet exponent. -/
noncomputable def jacquetStratumExponentReal (r t : ℕ) (s : ℝ) : ℝ := s - (r : ℝ) / 2 + (t : ℝ)
/-- Normalized upper-block inducing exponent $\alpha_t(s) = s - t/2 \in \mathbb{Q}$. -/
def leviUpperExponent (t : ℕ) (s : ℚ) : ℚ := s - (t : ℚ) / 2
/-- Normalized lower-block inducing exponent $\beta_{r, t}(s) = -s - (r - t)/2 \in \mathbb{Q}$. -/
def leviLowerExponent (r t : ℕ) (s : ℚ) : ℚ := -s - ((r : ℚ) - (t : ℚ)) / 2
/-- Central character exponent $(r - 2t)s - t(r - t) \in \mathbb{Q}$ of $\mathrm{Gr}_t(J_{N_r})$. -/
def jacquetCentralExponent (r t : ℕ) (s : ℚ) : ℚ :=
  ((r : ℚ) - 2 * (t : ℚ)) * s - (t : ℚ) * ((r : ℚ) - (t : ℚ))
/-- Compatibility of rational and real Jacquet stratum exponents under `Rat.cast`. -/
@[scoped simp]
theorem cast_jacquetStratumExponent (r t : ℕ) (s : ℚ) :
    ((jacquetStratumExponent r t s : ℚ) : ℝ) = jacquetStratumExponentReal r t (s : ℝ) := by
  simp [jacquetStratumExponent, jacquetStratumExponentReal]
/-- Strict monotonicity of `jacquetStratumExponent r t s` in the Bruhat index $t$. -/
theorem jacquetStratumExponent_strictMono (r : ℕ) (s : ℚ) :
    StrictMono (fun t : ℕ ↦ jacquetStratumExponent r t s) := fun t₁ t₂ ht ↦ by
  unfold jacquetStratumExponent
  linarith [show (t₁ : ℚ) < (t₂ : ℚ) by exact_mod_cast ht]
/-- Contragredient anti-symmetry $\mathcal{E}_r(r - t, -s) = -\mathcal{E}_r(t, s)$ ($t \le r$). -/
theorem jacquetStratumExponent_contragredient {r t : ℕ} (ht : t ≤ r) (s : ℚ) :
    jacquetStratumExponent r (r - t) (-s) = -jacquetStratumExponent r t s := by
  unfold jacquetStratumExponent
  rw [Nat.cast_sub ht]
  ring
private lemma sum_fin_natCast_rat (n : ℕ) :
    (∑ i : Fin n, (i.1 : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    ring
/-- The sum of all $r + 1$ Jacquet stratum exponents equals $(r + 1)s$, vanishing iff $s = 0$. -/
theorem sum_jacquetStratumExponent (r : ℕ) (s : ℚ) :
    (∑ i : Fin (r + 1), jacquetStratumExponent r i.1 s) = ((r : ℚ) + 1) * s ∧
      ((∑ i : Fin (r + 1), jacquetStratumExponent r i.1 s) = 0 ↔ s = 0) := by
  have hsum : (∑ i : Fin (r + 1), jacquetStratumExponent r i.1 s) = ((r : ℚ) + 1) * s := by
    unfold jacquetStratumExponent
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_fin_natCast_rat (r + 1)]
    push_cast
    ring
  exact ⟨hsum, by rw [hsum, mul_eq_zero, or_iff_right (by positivity : ((r : ℚ) + 1) ≠ 0)]⟩
/-- Weighted rank combination $(r - t)\alpha_t(s) + t\beta_{r, t}(s)$ gives central exponent. -/
theorem leviBlockExponents_weighted_sum (r t : ℕ) (s : ℚ) :
    ((r : ℚ) - (t : ℚ)) * leviUpperExponent t s + (t : ℚ) * leviLowerExponent r t s =
      jacquetCentralExponent r t s := by
  unfold leviUpperExponent leviLowerExponent jacquetCentralExponent
  ring
/-- Central-character collision characterization at $t = 0$ and $t = r$. -/
theorem jacquetCentralExponent_collision_iff {r t u : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r)
    (hu : u < r) (s : ℚ) :
    -((r : ℚ) - (t : ℚ)) / 2 ≤ 0 ∧
      (jacquetCentralExponent r t s = jacquetCentralExponent r 0 s ↔
        s = -((r : ℚ) - (t : ℚ)) / 2) ∧
      (jacquetCentralExponent r u s = jacquetCentralExponent r r s ↔ s = (u : ℚ) / 2) := by
  unfold jacquetCentralExponent
  have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have htr_q : (t : ℚ) ≤ (r : ℚ) := by exact_mod_cast htr
  have hru_ne : (r : ℚ) - (u : ℚ) ≠ 0 := by linarith [show (u : ℚ) < (r : ℚ) by exact_mod_cast hu]
  refine ⟨by linarith, ⟨fun h ↦ ?_, fun hs ↦ ?_⟩, ⟨fun h ↦ ?_, fun hs ↦ ?_⟩⟩
  · have hlin : (t : ℚ) * (2 * s + ((r : ℚ) - (t : ℚ))) = 0 := by
      push_cast at h
      linarith
    rcases mul_eq_zero.mp hlin with h0 | h0
    · exact absurd h0 ht_ne
    · linarith
  · rw [hs]
    push_cast
    ring
  · rcases mul_eq_zero.mp (by linarith : ((r : ℚ) - (u : ℚ)) * (2 * s - (u : ℚ)) = 0) with h0 | h0
    · exact absurd h0 hru_ne
    · linarith
  · rw [hs]
    ring
/-! ### 5. Gindikin--Karpelevich Rational Intertwining Factors and Root Telescoping -/
/-- Local quadratic Dirichlet-Euler uniformizer eigenvalue $\lambda(f_{E/F}, \delta) \in
\{1, -1, 0\} \subset \mathbb{Q}$ of $\omega_{E_v/F_v}^\delta$. -/
def quadraticEulerSign (inertialDeg shift : ℕ) : ℚ :=
  if shift % 2 = 0 then 1 else if inertialDeg = 2 then -1 else 0
/-- Elementary inverse Euler linear factor $1 - c X \in \mathbb{Q}[X]$. -/
noncomputable def gkLinearFactor (c : ℚ) : Polynomial ℚ := 1 - Polynomial.C c * Polynomial.X
/-- Collapsed $r$-factor Shimura--Tan numerator polynomial $P^{\mathrm{num}}(X)$. -/
noncomputable def gkNumeratorPoly (P : SiegelLeviParam) : Polynomial ℚ :=
  ∏ i : Fin P.splitRank, gkLinearFactor (quadraticEulerSign P.inertialDeg (charParity P + i.1) *
    ((P.residueCard : ℚ) ^ (-((P.splitRank - i.1 : ℕ) : ℤ))))
/-- Collapsed $r$-factor Shimura--Tan denominator polynomial $P^{\mathrm{den}}(X)$. -/
noncomputable def gkDenominatorPoly (P : SiegelLeviParam) : Polynomial ℚ :=
  ∏ i : Fin P.splitRank, gkLinearFactor (quadraticEulerSign P.inertialDeg (charParity P + i.1) *
    ((P.residueCard : ℚ) ^ ((P.splitRank - 1 - i.1 : ℕ) : ℤ)))
/-- Rational Gindikin--Karpelevich factor $c_r(X) = P^{\mathrm{num}}(X) / P^{\mathrm{den}}(X)$. -/
noncomputable def gkCFunctionEval (P : SiegelLeviParam) (x : ℚ) : ℚ :=
  (gkNumeratorPoly P).eval x / (gkDenominatorPoly P).eval x
/-- Real spectral variable $X(s) = q^{-2s} \in \mathbb{R}_{> 0}$ for residue cardinality $q$. -/
noncomputable def gkSpectralVarReal (q : ℕ) (s : ℝ) : ℝ := (q : ℝ) ^ (-(2 * s))
/-- Inverse $L$-factor numerator product across all $r$ long $C_r$ roots $2e_j$ in $N_r$. -/
noncomputable def gkLongRootNumPoly (r q f eps : ℕ) : Polynomial ℚ :=
  ∏ j : Fin r, gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-(2 * (j.1 : ℤ) + 1))))
/-- Inverse $L$-factor denominator product across all $r$ long $C_r$ roots $2e_j$ in $N_r$. -/
noncomputable def gkLongRootDenPoly (r q f eps : ℕ) : Polynomial ℚ :=
  ∏ j : Fin r, gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-(2 * (j.1 : ℤ)))))
/-- Quadratic-base-change numerator product across $\binom{r}{2}$ short $C_r$ roots $e_i + e_j$. -/
noncomputable def gkShortRootNumPoly (r q f eps : ℕ) : Polynomial ℚ :=
  ∏ j : Fin r, ∏ i : Fin j.1,
    (gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-((i.1 : ℤ) + (j.1 : ℤ) + 1)))) *
      gkLinearFactor (quadraticEulerSign f (eps + 1) *
        ((q : ℚ) ^ (-((i.1 : ℤ) + (j.1 : ℤ) + 1)))))
/-- Quadratic-base-change denominator product on $\binom{r}{2}$ short $C_r$ roots $e_i + e_j$. -/
noncomputable def gkShortRootDenPoly (r q f eps : ℕ) : Polynomial ℚ :=
  ∏ j : Fin r, ∏ i : Fin j.1,
    (gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-((i.1 : ℤ) + (j.1 : ℤ))))) *
      gkLinearFactor (quadraticEulerSign f (eps + 1) * ((q : ℚ) ^ (-((i.1 : ℤ) + (j.1 : ℤ))))))
/-- Unshifted $r$-factor Shimura--Tan numerator polynomial in $U = q^{-(2s - (r - 1))}$. -/
noncomputable def gkCollapsedNumUnshifted (r q f eps : ℕ) : Polynomial ℚ :=
  ∏ i : Fin r, gkLinearFactor (quadraticEulerSign f (eps + i.1) *
    ((q : ℚ) ^ (-(2 * (r : ℤ) - 1 - (i.1 : ℤ)))))
/-- Unshifted $r$-factor Shimura--Tan denominator polynomial in $U = q^{-(2s - (r - 1))}$. -/
noncomputable def gkCollapsedDenUnshifted (r q f eps : ℕ) : Polynomial ℚ :=
  ∏ i : Fin r, gkLinearFactor (quadraticEulerSign f (eps + i.1) * ((q : ℚ) ^ (-(i.1 : ℤ))))
/-- Pointwise polynomial evaluation of `gkLinearFactor c` at $x \in \mathbb{Q}$. -/
@[scoped simp]
theorem eval_gkLinearFactor (c x : ℚ) : (gkLinearFactor c).eval x = 1 - c * x := by
  simp [gkLinearFactor]
/-- Non-zero residue base and constant-term normalization $P^{\mathrm{num}}(0) = 1$ at $X = 0$. -/
theorem eval_zero_gkNumeratorPoly {P : SiegelLeviParam} (hP : IsAdmissibleSiegelParam P) :
    (P.residueCard : ℚ) ≠ 0 ∧ (gkNumeratorPoly P).eval 0 = 1 := by
  have hq := hP.2.1
  refine ⟨by exact_mod_cast (by omega : P.residueCard ≠ 0), ?_⟩
  unfold gkNumeratorPoly
  rw [Polynomial.eval_prod]
  simp [eval_gkLinearFactor]
/-- Non-zero residue base and constant-term normalization $P^{\mathrm{den}}(0) = 1$ at $X = 0$. -/
theorem eval_zero_gkDenominatorPoly {P : SiegelLeviParam} (hP : IsAdmissibleSiegelParam P) :
    (P.residueCard : ℚ) ≠ 0 ∧ (gkDenominatorPoly P).eval 0 = 1 := by
  have hq := hP.2.1
  refine ⟨by exact_mod_cast (by omega : P.residueCard ≠ 0), ?_⟩
  unfold gkDenominatorPoly
  rw [Polynomial.eval_prod]
  simp [eval_gkLinearFactor]
private lemma quadraticEulerSign_eq_of_mod_eq (f a b : ℕ) (h : a % 2 = b % 2) :
    quadraticEulerSign f a = quadraticEulerSign f b := by
  unfold quadraticEulerSign
  rw [h]
private lemma gkFactor_zpow_congr (c : ℚ) (q : ℕ) {e₁ e₂ : ℤ} (h : e₁ = e₂) :
    gkLinearFactor (c * ((q : ℚ) ^ e₁)) = gkLinearFactor (c * ((q : ℚ) ^ e₂)) := h ▸ rfl
private lemma gkLinearFactor_pair_swap (f eps m : ℕ) (w : ℚ) :
    gkLinearFactor (quadraticEulerSign f (eps + m) * w) *
        gkLinearFactor (quadraticEulerSign f (eps + m + 1) * w) =
      gkLinearFactor (quadraticEulerSign f eps * w) *
        gkLinearFactor (quadraticEulerSign f (eps + 1) * w) := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [quadraticEulerSign_eq_of_mod_eq f (eps + m) eps (by omega),
      quadraticEulerSign_eq_of_mod_eq f (eps + m + 1) (eps + 1) (by omega)]
  · rw [quadraticEulerSign_eq_of_mod_eq f (eps + m) (eps + 1) (by omega),
      quadraticEulerSign_eq_of_mod_eq f (eps + m + 1) eps (by omega), mul_comm]
private lemma short_row_telescope (m q : ℕ) (sgn : ℚ) :
    (∏ i : Fin m, gkLinearFactor (sgn * ((q : ℚ) ^ (-((i.1 : ℤ) + (m : ℤ) + 1))))) *
        gkLinearFactor (sgn * ((q : ℚ) ^ (-(m : ℤ)))) =
      (∏ i : Fin m, gkLinearFactor (sgn * ((q : ℚ) ^ (-((i.1 : ℤ) + (m : ℤ)))))) *
        gkLinearFactor (sgn * ((q : ℚ) ^ (-(2 * (m : ℤ))))) := by
  induction m with
  | zero => simp
  | succ k ih =>
    clear ih
    rw [mul_comm, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_add]
    have htail :
        (∏ i : Fin k, gkLinearFactor (sgn * ((q : ℚ) ^ (-((i.1 : ℤ) + ((k + 1 : ℕ) : ℤ) + 1))))) =
          ∏ i : Fin k,
            gkLinearFactor (sgn * ((q : ℚ) ^ (-((i.succ.1 : ℤ) + ((k + 1 : ℕ) : ℤ))))) :=
      Finset.prod_congr rfl fun i _ ↦ gkFactor_zpow_congr sgn q (by
        have hs : (i.succ.1 : ℤ) = (i.1 : ℤ) + 1 := by exact_mod_cast Fin.val_succ i
        rw [hs]
        ring)
    have hend := gkFactor_zpow_congr sgn q (by
      push_cast
      ring : -((k : ℤ) + ((k + 1 : ℕ) : ℤ) + 1) = -(2 * ((k + 1 : ℕ) : ℤ)))
    rw [htail, hend, mul_assoc]
private lemma collapsed_num_step (m q f eps : ℕ) :
    gkCollapsedNumUnshifted (m + 1) q f eps *
        gkLinearFactor (quadraticEulerSign f (eps + m + 1) * ((q : ℚ) ^ (-(m : ℤ)))) =
      gkCollapsedNumUnshifted m q f eps *
        gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-(2 * (m : ℤ) + 1)))) *
        gkLinearFactor (quadraticEulerSign f (eps + 1) * ((q : ℚ) ^ (-(2 * (m : ℤ))))) := by
  cases m with
  | zero =>
    unfold gkCollapsedNumUnshifted
    rw [Fin.prod_univ_one]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add, add_zero, mul_zero, mul_one,
      sub_zero, neg_zero, zpow_zero, Finset.univ_eq_empty, Finset.prod_empty]
    rw [(by norm_num : -((2 : ℤ) - 1) = -1)]
    ring
  | succ k =>
    unfold gkCollapsedNumUnshifted
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, zero_add, add_zero]
    have hf0 := gkFactor_zpow_congr (quadraticEulerSign f eps) q (by
      push_cast
      ring : -(2 * ((k + 1 + 1 : ℕ) : ℤ) - 1 - (0 : ℕ)) = -(2 * ((k + 1 : ℕ) : ℤ) + 1))
    have hf1 := gkFactor_zpow_congr (quadraticEulerSign f (eps + 1)) q (by
      push_cast
      ring : -(2 * ((k + 1 + 1 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ)) = -(2 * ((k + 1 : ℕ) : ℤ)))
    have hmid : (∏ i : Fin k, gkLinearFactor (quadraticEulerSign f (eps + (i.1 + 1 + 1)) *
          ((q : ℚ) ^ (-(2 * ((k + 1 + 1 : ℕ) : ℤ) - 1 - ((i.1 + 1 + 1 : ℕ) : ℤ)))))) =
        ∏ i : Fin k, gkLinearFactor (quadraticEulerSign f (eps + i.1) *
          ((q : ℚ) ^ (-(2 * ((k + 1 : ℕ) : ℤ) - 1 - (i.1 : ℤ))))) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [quadraticEulerSign_eq_of_mod_eq f (eps + (i.1 + 1 + 1)) (eps + i.1) (by omega)]
        exact gkFactor_zpow_congr _ q (by
          push_cast
          ring)
    have hlast : gkLinearFactor (quadraticEulerSign f (eps + (k + 1) + 1) *
        ((q : ℚ) ^ (-((k + 1 : ℕ) : ℤ)))) = gkLinearFactor (quadraticEulerSign f (eps + k) *
          ((q : ℚ) ^ (-(2 * ((k + 1 : ℕ) : ℤ) - 1 - (k : ℤ))))) := by
      rw [quadraticEulerSign_eq_of_mod_eq f (eps + (k + 1) + 1) (eps + k) (by omega)]
      exact gkFactor_zpow_congr _ q (by
        push_cast
        ring)
    rw [hf0, hf1, hmid, hlast]
    ring
/-- **Root-by-Root $C_r$ Gindikin--Karpelevich Telescoping Theorem**: for $q \ge 2$, the full
product of $r$ long and $\binom{r}{2}$ short $C_r$ root factors cancels identically in
$\mathbb{Q}[X]$ to the $r$-factor Shimura--Tan ratio. -/
theorem gkRootProduct_telescopes_poly (r : ℕ) {q : ℕ} (hq : 2 ≤ q) (f eps : ℕ) :
    (q : ℚ) ≠ 0 ∧
      gkLongRootNumPoly r q f eps * gkShortRootNumPoly r q f eps *
          gkCollapsedDenUnshifted r q f eps =
        gkLongRootDenPoly r q f eps * gkShortRootDenPoly r q f eps *
          gkCollapsedNumUnshifted r q f eps := by
  refine ⟨by exact_mod_cast (by omega : q ≠ 0), ?_⟩
  induction r with
  | zero =>
    simp [gkLongRootNumPoly, gkShortRootNumPoly, gkCollapsedDenUnshifted,
      gkLongRootDenPoly, gkShortRootDenPoly, gkCollapsedNumUnshifted]
  | succ m ih =>
    let lN := gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-(2 * (m : ℤ) + 1))))
    let lD := gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-(2 * (m : ℤ)))))
    let sN0 := ∏ i : Fin m,
      gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-((i.1 : ℤ) + (m : ℤ) + 1))))
    let sN1 := ∏ i : Fin m,
      gkLinearFactor (quadraticEulerSign f (eps + 1) * ((q : ℚ) ^ (-((i.1 : ℤ) + (m : ℤ) + 1))))
    let sD0 := ∏ i : Fin m,
      gkLinearFactor (quadraticEulerSign f eps * ((q : ℚ) ^ (-((i.1 : ℤ) + (m : ℤ)))))
    let sD1 := ∏ i : Fin m,
      gkLinearFactor (quadraticEulerSign f (eps + 1) * ((q : ℚ) ^ (-((i.1 : ℤ) + (m : ℤ)))))
    let cM := gkLinearFactor (quadraticEulerSign f (eps + m) * ((q : ℚ) ^ (-(m : ℤ))))
    let cM1 := gkLinearFactor (quadraticEulerSign f (eps + m + 1) * ((q : ℚ) ^ (-(m : ℤ))))
    have hLN : gkLongRootNumPoly (m + 1) q f eps = gkLongRootNumPoly m q f eps * lN :=
      Fin.prod_univ_castSucc _
    have hLD : gkLongRootDenPoly (m + 1) q f eps = gkLongRootDenPoly m q f eps * lD :=
      Fin.prod_univ_castSucc _
    have hSN : gkShortRootNumPoly (m + 1) q f eps = gkShortRootNumPoly m q f eps * (sN0 * sN1) := by
      unfold gkShortRootNumPoly
      rw [Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
      rfl
    have hSD : gkShortRootDenPoly (m + 1) q f eps = gkShortRootDenPoly m q f eps * (sD0 * sD1) := by
      unfold gkShortRootDenPoly
      rw [Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
      rfl
    have hCD : gkCollapsedDenUnshifted (m + 1) q f eps = gkCollapsedDenUnshifted m q f eps * cM :=
      Fin.prod_univ_castSucc _
    have hnz : cM1 ≠ 0 := fun hzero ↦ by
      have hev := congr_arg (Polynomial.eval 0) hzero
      simp [cM1, eval_gkLinearFactor] at hev
    have hrow : gkCollapsedNumUnshifted m q f eps * lN * sN0 * sN1 * cM =
        lD * (sD0 * sD1) * gkCollapsedNumUnshifted (m + 1) q f eps := by
      apply mul_right_cancel₀ hnz
      have hswap := gkLinearFactor_pair_swap f eps m ((q : ℚ) ^ (-(m : ℤ)))
      have hstep := collapsed_num_step m q f eps
      have ht0 := short_row_telescope m q (quadraticEulerSign f eps)
      have ht1 := short_row_telescope m q (quadraticEulerSign f (eps + 1))
      let eM := (q : ℚ) ^ (-(m : ℤ))
      let e2M := (q : ℚ) ^ (-(2 * (m : ℤ)))
      calc
        gkCollapsedNumUnshifted m q f eps * lN * sN0 * sN1 * cM * cM1
          = gkCollapsedNumUnshifted m q f eps * lN * sN0 * sN1 * (cM * cM1) := by ring
        _ = gkCollapsedNumUnshifted m q f eps * lN *
              (sN0 * gkLinearFactor (quadraticEulerSign f eps * eM)) *
              (sN1 * gkLinearFactor (quadraticEulerSign f (eps + 1) * eM)) := by
            dsimp only [cM, cM1, eM]
            rw [hswap]
            ring
        _ = lD * (sD0 * sD1) * (gkCollapsedNumUnshifted m q f eps * lN *
              gkLinearFactor (quadraticEulerSign f (eps + 1) * e2M)) := by
            dsimp only [lD, sN0, sN1, sD0, sD1, eM, e2M]
            rw [ht0, ht1]
            ring
        _ = lD * (sD0 * sD1) * gkCollapsedNumUnshifted (m + 1) q f eps * cM1 := by
            dsimp only [lN, cM1, e2M]
            rw [← hstep]
            ring
    rw [hLN, hLD, hSN, hSD, hCD]
    calc
      gkLongRootNumPoly m q f eps * lN * (gkShortRootNumPoly m q f eps * (sN0 * sN1)) *
          (gkCollapsedDenUnshifted m q f eps * cM)
        = (gkLongRootNumPoly m q f eps * gkShortRootNumPoly m q f eps *
            gkCollapsedDenUnshifted m q f eps) * (lN * sN0 * sN1 * cM) := by ring
      _ = gkLongRootDenPoly m q f eps * gkShortRootDenPoly m q f eps *
            (gkCollapsedNumUnshifted m q f eps * lN * sN0 * sN1 * cM) := by
          rw [ih]
          ring
      _ = gkLongRootDenPoly m q f eps * lD * (gkShortRootDenPoly m q f eps * (sD0 * sD1)) *
            gkCollapsedNumUnshifted (m + 1) q f eps := by
          rw [hrow]
          ring
private lemma odd_quadraticEulerSign_nonpos (f shift : ℕ) (hodd : shift % 2 = 1) :
    quadraticEulerSign f shift ≤ 0 := by
  unfold quadraticEulerSign
  have hne : ¬ (shift % 2 = 0) := by omega
  simp only [hne, ↓reduceIte]
  split_ifs
  · norm_num
  · norm_num
private lemma one_sub_eulerSign_mul_pos {f shift : ℕ} {w : ℚ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    0 < 1 - quadraticEulerSign f shift * w := by
  rcases Nat.mod_two_eq_zero_or_one shift with hev | hodd
  · have hsgn : quadraticEulerSign f shift = 1 := by simp [quadraticEulerSign, hev]
    rw [hsgn, one_mul]
    linarith
  · have hnp := mul_nonpos_of_nonpos_of_nonneg (odd_quadraticEulerSign_nonpos f shift hodd) hw0
    linarith
private lemma charParity_lt_two (P : SiegelLeviParam) : charParity P < 2 :=
  Nat.mod_lt _ (by omega)
/-- For $x > 0$ and admissible $P$, $P^{\mathrm{num}}(x) = 0$ iff $x = q^{r - i}$ for an index
$0 \le i < r$ with $i \equiv \epsilon \pmod 2$. -/
theorem eval_gkNumeratorPoly_eq_zero_iff {P : SiegelLeviParam} (hP : IsAdmissibleSiegelParam P)
    {x : ℚ} (hx : 0 < x) :
    (gkNumeratorPoly P).eval x = 0 ↔
      ∃ i : Fin P.splitRank, i.1 % 2 = charParity P ∧
        x = (P.residueCard : ℚ) ^ (P.splitRank - i.1) := by
  rcases hP with ⟨_, hq, _, _, _⟩
  have hq_pos : (0 : ℚ) < (P.residueCard : ℚ) := by exact_mod_cast (by omega : 0 < P.residueCard)
  have hcp := charParity_lt_two P
  unfold gkNumeratorPoly
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    rw [eval_gkLinearFactor] at hi
    rcases Nat.mod_two_eq_zero_or_one (charParity P + i.1) with hev | hodd
    · have hsgn : quadraticEulerSign P.inertialDeg (charParity P + i.1) = 1 := by
        simp [quadraticEulerSign, hev]
      rw [hsgn, one_mul, zpow_neg, zpow_natCast] at hi
      have hpow_ne : ((P.residueCard : ℚ) ^ (P.splitRank - i.1)) ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hmul : ((P.residueCard : ℚ) ^ (P.splitRank - i.1))⁻¹ * x = 1 := by linarith
      exact ⟨i, by omega, ((inv_mul_eq_one₀ hpow_ne).mp hmul).symm⟩
    · have hzpos : 0 < (P.residueCard : ℚ) ^ (-((P.splitRank - i.1 : ℕ) : ℤ)) := zpow_pos hq_pos _
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (odd_quadraticEulerSign_nonpos P.inertialDeg (charParity P + i.1) hodd) hzpos.le) hx.le
      linarith
  · rintro ⟨i, hipar, rfl⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [eval_gkLinearFactor]
    have hev : (charParity P + i.1) % 2 = 0 := by omega
    have hsgn : quadraticEulerSign P.inertialDeg (charParity P + i.1) = 1 := by
      simp [quadraticEulerSign, hev]
    have hpow_ne : ((P.residueCard : ℚ) ^ (P.splitRank - i.1)) ≠ 0 := pow_ne_zero _ hq_pos.ne'
    rw [hsgn, one_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ hpow_ne, sub_self]
/-- Unitary-axis ($s = 0$, $X = 1$) Gindikin--Karpelevich dichotomy: $P^{\mathrm{num}}(1) > 0$,
whereas $P^{\mathrm{den}}(1) = 0 \iff r \not\equiv \epsilon \pmod 2$. -/
theorem eval_one_gkNumerator_pos_and_denominator_zero_iff {P : SiegelLeviParam}
    (hP : IsAdmissibleSiegelParam P) :
    0 < (gkNumeratorPoly P).eval 1 ∧
      ((gkDenominatorPoly P).eval 1 = 0 ↔ P.splitRank % 2 ≠ charParity P) := by
  rcases hP with ⟨hr, hq, _, _, _⟩
  have hq_gt1 : (1 : ℚ) < (P.residueCard : ℚ) := by exact_mod_cast (by omega : 1 < P.residueCard)
  have hq_pos : (0 : ℚ) < (P.residueCard : ℚ) := by linarith
  have hcp := charParity_lt_two P
  constructor
  · unfold gkNumeratorPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    rw [eval_gkLinearFactor, mul_one]
    have hz_lt1 : (P.residueCard : ℚ) ^ (-((P.splitRank - i.1 : ℕ) : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq_gt1 (by omega))
    exact one_sub_eulerSign_mul_pos (zpow_pos hq_pos _).le hz_lt1
  · unfold gkDenominatorPoly
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, _, hi⟩
      rw [eval_gkLinearFactor, mul_one] at hi
      rcases Nat.mod_two_eq_zero_or_one (charParity P + i.1) with hev | hodd
      · have hsgn : quadraticEulerSign P.inertialDeg (charParity P + i.1) = 1 := by
          simp [quadraticEulerSign, hev]
        rw [hsgn, one_mul, zpow_natCast] at hi
        by_cases hlast : i.1 = P.splitRank - 1
        · omega
        · linarith [one_lt_pow₀ hq_gt1 (by omega : P.splitRank - 1 - i.1 ≠ 0)]
      · have hz_pos : 0 < (P.residueCard : ℚ) ^ ((P.splitRank - 1 - i.1 : ℕ) : ℤ) :=
          zpow_pos hq_pos _
        linarith [mul_nonpos_of_nonpos_of_nonneg
          (odd_quadraticEulerSign_nonpos P.inertialDeg (charParity P + i.1) hodd) hz_pos.le]
    · intro hne
      let ilast : Fin P.splitRank := ⟨P.splitRank - 1, by omega⟩
      refine ⟨ilast, Finset.mem_univ ilast, ?_⟩
      rw [eval_gkLinearFactor, mul_one]
      have hev : (charParity P + ilast.1) % 2 = 0 := by dsimp only [ilast]
                                                        omega
      rw [(by simp [quadraticEulerSign, hev] :
          quadraticEulerSign P.inertialDeg (charParity P + ilast.1) = 1), one_mul]
      have hexp0 : P.splitRank - 1 - ilast.1 = 0 := by dsimp only [ilast]
                                                       omega
      rw [hexp0]
      simp
/-- Strict positivity and non-vanishing of $P^{\mathrm{den}}(x)$ and $c_r(x)$ throughout the
Langlands region $0 < x < q^{-(r - 1)}$ ($\mathrm{Re}(s) > (r - 1)/2$). -/
theorem gkCFunctionEval_pos_of_langlands_region {P : SiegelLeviParam}
    (hP : IsAdmissibleSiegelParam P) {x : ℚ} (hx0 : 0 < x)
    (hx_lang : x < ((P.residueCard : ℚ) ^ (P.splitRank - 1))⁻¹) :
    (gkDenominatorPoly P).eval x ≠ 0 ∧ 0 < gkCFunctionEval P x := by
  rcases hP with ⟨_, hq, _, _, _⟩
  have hq_gt1 : (1 : ℚ) < (P.residueCard : ℚ) := by exact_mod_cast (by omega : 1 < P.residueCard)
  have hq_pos : (0 : ℚ) < (P.residueCard : ℚ) := by linarith
  have hden_pos : 0 < (gkDenominatorPoly P).eval x := by
    unfold gkDenominatorPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    rw [eval_gkLinearFactor, mul_assoc, zpow_natCast]
    have hpow_le : (P.residueCard : ℚ) ^ (P.splitRank - 1 - i.1) ≤
        (P.residueCard : ℚ) ^ (P.splitRank - 1) := pow_le_pow_right₀ hq_gt1.le (by omega)
    have hpow_pos : 0 < (P.residueCard : ℚ) ^ (P.splitRank - 1) := pow_pos hq_pos _
    have hprod_lt1 : (P.residueCard : ℚ) ^ (P.splitRank - 1 - i.1) * x < 1 := by
      calc
        (P.residueCard : ℚ) ^ (P.splitRank - 1 - i.1) * x
          ≤ (P.residueCard : ℚ) ^ (P.splitRank - 1) * x :=
            mul_le_mul_of_nonneg_right hpow_le hx0.le
        _ < (P.residueCard : ℚ) ^ (P.splitRank - 1) *
              ((P.residueCard : ℚ) ^ (P.splitRank - 1))⁻¹ :=
            mul_lt_mul_of_pos_left hx_lang hpow_pos
        _ = 1 := mul_inv_cancel₀ hpow_pos.ne'
    exact one_sub_eulerSign_mul_pos (mul_nonneg (pow_nonneg hq_pos.le _) hx0.le) hprod_lt1
  have hnum_pos : 0 < (gkNumeratorPoly P).eval x := by
    unfold gkNumeratorPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    rw [eval_gkLinearFactor, mul_assoc, zpow_neg, zpow_natCast]
    have hx_lt1 : x < 1 :=
      lt_of_lt_of_le hx_lang (inv_le_one_of_one_le₀ (one_le_pow₀ hq_gt1.le))
    have hinv_le1 : ((P.residueCard : ℚ) ^ (P.splitRank - i.1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hq_gt1.le)
    have hinv_nn : 0 ≤ ((P.residueCard : ℚ) ^ (P.splitRank - i.1))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg hq_pos.le _)
    have hlt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hinv_le1 hx_lt1 hx0.le zero_lt_one
    rw [mul_one] at hlt
    exact one_sub_eulerSign_mul_pos (mul_nonneg hinv_nn hx0.le) hlt
  exact ⟨hden_pos.ne', div_pos hnum_pos hden_pos⟩
/-! ### 6. Tan's Complete Reducibility Locus Classification and Contragredient Symmetry -/
/-- Critical Hermitian dimension window $0 \le m \le 2r$ with $m \equiv \epsilon \pmod 2$. -/
def IsCriticalHermitianDim (P : SiegelLeviParam) (m : ℤ) : Prop :=
  IsConjugateSelfDualParam P ∧ 0 ≤ m ∧ m ≤ 2 * (P.splitRank : ℤ) ∧ m % 2 = (charParity P : ℤ)
/-- Rational critical reducibility predicate for $I_r(s, \chi)$ ($s \in \mathbb{Q}$). -/
def IsTanReducibleRational (P : SiegelLeviParam) (s : ℚ) : Prop :=
  IsConjugateSelfDualParam P ∧
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ 2 * (P.splitRank : ℤ) ∧ m % 2 = (charParity P : ℤ) ∧
      s = ((m : ℚ) - (P.splitRank : ℚ)) / 2
/-- Real critical reducibility predicate for $I_r(s, \chi)$ ($s \in \mathbb{R}$). -/
def IsTanReducibleReal (P : SiegelLeviParam) (s : ℝ) : Prop :=
  IsConjugateSelfDualParam P ∧
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ 2 * (P.splitRank : ℤ) ∧ m % 2 = (charParity P : ℤ) ∧
      s = ((m : ℝ) - (P.splitRank : ℝ)) / 2
/-- Gindikin--Karpelevich--Knapp--Stein spectral degeneracy condition at $s_0 = (m - r)/2$. -/
def HasGKSpectralDegeneracy (P : SiegelLeviParam) (m : ℤ) : Prop :=
  IsConjugateSelfDualParam P ∧
    ((gkNumeratorPoly P).eval ((P.residueCard : ℚ) ^ (-(m - (P.splitRank : ℤ)))) = 0 ∨
      (gkNumeratorPoly P).eval ((P.residueCard : ℚ) ^ (m - (P.splitRank : ℤ))) = 0 ∨
      (m = (P.splitRank : ℤ) ∧ (gkDenominatorPoly P).eval 1 ≠ 0))
/-- Explicit finite set of rational reducibility points of $I_r(s, \chi)$. -/
def tanReducibleFinset (P : SiegelLeviParam) : Finset ℚ :=
  if P.restrictionOrder = 1 ∨ P.restrictionOrder = 2 then
    ((Finset.range (2 * P.splitRank + 1)).filter (fun m ↦ m % 2 = charParity P)).image
      (fun m : ℕ ↦ ((m : ℚ) - (P.splitRank : ℚ)) / 2)
  else ∅
/-- Unconditional ground-producer witness 1 for `IsCriticalHermitianDim`. -/
theorem isCriticalHermitianDim_rankTwoInert_two :
    IsCriticalHermitianDim siegelParamRankTwoInert 2 :=
  ⟨isConjugateSelfDualParam_rankTwoInert, by norm_num, by decide, by decide⟩
/-- Unconditional ground-producer witness 2 for `IsCriticalHermitianDim`. -/
theorem isCriticalHermitianDim_rankFourRamified_five :
    IsCriticalHermitianDim siegelParamRankFourRamified 5 :=
  ⟨isConjugateSelfDualParam_rankFourRamified, by norm_num, by decide, by decide⟩
/-- Unconditional ground-producer witness 1 for `IsTanReducibleRational`. -/
theorem isTanReducibleRational_rankTwoBottom :
    IsTanReducibleRational criticalPointRankTwoBottom.param
      (seriesSpectralCoord criticalPointRankTwoBottom) := by
  refine ⟨isConjugateSelfDualParam_rankTwoInert, 0, by norm_num, by decide, by decide, ?_⟩
  norm_num [criticalPointRankTwoBottom, siegelParamRankTwoInert, seriesSpectralCoord]
/-- Unconditional ground-producer witness 2 for `IsTanReducibleRational` at $s = 1/2$. -/
theorem isTanReducibleRational_rankFourHalf :
    IsTanReducibleRational criticalPointRankFourHalf.param
      (seriesSpectralCoord criticalPointRankFourHalf) := by
  refine ⟨isConjugateSelfDualParam_rankFourRamified, 5, by norm_num, by decide, by decide, ?_⟩
  norm_num [criticalPointRankFourHalf, siegelParamRankFourRamified, seriesSpectralCoord]
/-- Unconditional ground-producer witness 1 for `IsTanReducibleReal` at $s = 1/2$. -/
theorem isTanReducibleReal_rankFourHalf :
    IsTanReducibleReal siegelParamRankFourRamified (1 / 2 : ℝ) := by
  refine ⟨isConjugateSelfDualParam_rankFourRamified, 5, by norm_num, by decide, by decide, ?_⟩
  norm_num [siegelParamRankFourRamified]
/-- Unconditional ground-producer witness 2 for `IsTanReducibleReal` at $s = -1$. -/
theorem isTanReducibleReal_rankTwoBottom :
    IsTanReducibleReal siegelParamRankTwoInert (-1 : ℝ) := by
  refine ⟨isConjugateSelfDualParam_rankTwoInert, 0, by norm_num, by decide, by decide, ?_⟩
  norm_num [siegelParamRankTwoInert]
/-- Unconditional ground-producer witness 1 for `HasGKSpectralDegeneracy` at $m = 0$. -/
theorem hasGKSpectralDegeneracy_rankTwoBottom :
    HasGKSpectralDegeneracy siegelParamRankTwoInert 0 := by
  refine ⟨isConjugateSelfDualParam_rankTwoInert, Or.inl ?_⟩
  have hxpos : (0 : ℚ) < (siegelParamRankTwoInert.residueCard : ℚ) ^
      (-((0 : ℤ) - (siegelParamRankTwoInert.splitRank : ℤ))) := by
    norm_num [siegelParamRankTwoInert]
  rw [eval_gkNumeratorPoly_eq_zero_iff isAdmissibleSiegelParam_rankTwoInert hxpos]
  refine ⟨⟨0, by decide⟩, by decide, ?_⟩
  norm_num [siegelParamRankTwoInert]
/-- Unconditional ground-producer witness 2 for `HasGKSpectralDegeneracy` at $m = 5$. -/
theorem hasGKSpectralDegeneracy_rankFourHalf :
    HasGKSpectralDegeneracy siegelParamRankFourRamified 5 := by
  refine ⟨isConjugateSelfDualParam_rankFourRamified, Or.inr (Or.inl ?_)⟩
  have hxpos : (0 : ℚ) < (siegelParamRankFourRamified.residueCard : ℚ) ^
      ((5 : ℤ) - (siegelParamRankFourRamified.splitRank : ℤ)) := by
    norm_num [siegelParamRankFourRamified]
  rw [eval_gkNumeratorPoly_eq_zero_iff isAdmissibleSiegelParam_rankFourRamified hxpos]
  refine ⟨⟨3, by decide⟩, by decide, ?_⟩
  norm_num [siegelParamRankFourRamified]
/-- **Non-Conjugate-Self-Dual Irreducibility Theorem (Tan 1999, Prop. 2.1)**: when
`IsNonSelfDualParam P`, the real and rational reducibility loci of $I_r(s, \chi)$ are empty. -/
theorem empty_reducibility_locus_of_nonSelfDual {P : SiegelLeviParam}
    (hP : IsNonSelfDualParam P) :
    {s : ℝ | IsTanReducibleReal P s} = ∅ ∧
      {s : ℚ | IsTanReducibleRational P s} = ∅ ∧
      tanReducibleFinset P = ∅ := by
  rcases hP with ⟨_, hord⟩
  have hnot : ¬ (P.restrictionOrder = 1 ∨ P.restrictionOrder = 2) := by omega
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun _ hs ↦ hnot hs.1.2,
    Set.eq_empty_iff_forall_notMem.mpr fun _ hs ↦ hnot hs.1.2, ?_⟩
  simp [tanReducibleFinset, hnot]
/-- Uniformizer obstruction: for $q \ge 2$, $q^{-2s} = q^{-(m - r)}$ forces $s = (m - r)/2$. -/
theorem uniformizer_rpow_eq_forces_half_integer {q r : ℕ} (hq : 2 ≤ q) (s : ℝ) (m : ℤ)
    (habs : gkSpectralVarReal q s = (q : ℝ) ^ (-((m : ℝ) - (r : ℝ)))) :
    1 < (q : ℝ) ∧ s = ((m : ℝ) - (r : ℝ)) / 2 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  refine ⟨hq1, ?_⟩
  unfold gkSpectralVarReal at habs
  have hinj : -(2 * s) = -((m : ℝ) - (r : ℝ)) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(Real.rpow_lt_rpow_left_iff hq1).mpr hlt]
    · linarith [(Real.rpow_lt_rpow_left_iff hq1).mpr hgt]
  linarith
private lemma gkNumerator_zero_of_nat_lt_rank {P : SiegelLeviParam}
    (hadm : IsAdmissibleSiegelParam P) (k : ℕ) (hkr : k < P.splitRank)
    (hkpar : k % 2 = charParity P) {e : ℤ} (he : e = ((P.splitRank - k : ℕ) : ℤ)) :
    (gkNumeratorPoly P).eval ((P.residueCard : ℚ) ^ e) = 0 := by
  rcases hadm with ⟨hr, hq, hf, hef, hord1⟩
  have hq_pos : (0 : ℚ) < (P.residueCard : ℚ) := by exact_mod_cast (by omega : 0 < P.residueCard)
  rw [eval_gkNumeratorPoly_eq_zero_iff ⟨hr, hq, hf, hef, hord1⟩ (zpow_pos hq_pos _)]
  refine ⟨⟨k, hkr⟩, hkpar, ?_⟩
  dsimp only
  rw [he, zpow_natCast]
/-- **Tan's Complete Reducibility Locus Equivalence Theorem (Tan 1999, Prop. 2.1 & Thm. 3.2)**:
for conjugate-self-dual $P$ and $m \in \mathbb{Z}$, Gindikin--Karpelevich--Knapp--Stein spectral
degeneracy at $s_0 = (m - r)/2$ holds iff $0 \le m \le 2r$ and $m \equiv \epsilon \pmod 2$. -/
theorem tan_gk_degeneracy_iff_criticalHermitianDim {P : SiegelLeviParam}
    (hP : IsConjugateSelfDualParam P) (m : ℤ) :
    HasGKSpectralDegeneracy P m ↔ IsCriticalHermitianDim P m := by
  rcases hP.1 with ⟨hr, hq, hf, hef, hord1⟩
  have hadm : IsAdmissibleSiegelParam P := ⟨hr, hq, hf, hef, hord1⟩
  have hq_gt1 : (1 : ℚ) < (P.residueCard : ℚ) := by exact_mod_cast (by omega : 1 < P.residueCard)
  have hq_pos : (0 : ℚ) < (P.residueCard : ℚ) := by linarith
  have hstrict := zpow_right_strictMono₀ hq_gt1
  have hcp := charParity_lt_two P
  refine ⟨fun ⟨_, hdeg⟩ ↦ ?_, fun ⟨_, hm0, hm2r, hmpar⟩ ↦ ⟨hP, ?_⟩⟩
  · rcases hdeg with hnum1 | hnum2 | ⟨hmr, hden1⟩
    · rcases (eval_gkNumeratorPoly_eq_zero_iff hadm (zpow_pos hq_pos _)).mp hnum1 with
        ⟨i, hipar, hpow⟩
      rw [← zpow_natCast] at hpow
      have hexp := hstrict.injective hpow
      have hipar_z : (i.1 : ℤ) % 2 = (charParity P : ℤ) := by exact_mod_cast hipar
      exact ⟨hP, by omega, by omega, by omega⟩
    · rcases (eval_gkNumeratorPoly_eq_zero_iff hadm (zpow_pos hq_pos _)).mp hnum2 with
        ⟨i, hipar, hpow⟩
      rw [← zpow_natCast] at hpow
      have hexp := hstrict.injective hpow
      have hipar_z : (i.1 : ℤ) % 2 = (charParity P : ℤ) := by exact_mod_cast hipar
      exact ⟨hP, by omega, by omega, by omega⟩
    · have hrpar : P.splitRank % 2 = charParity P := by
        by_contra hne
        exact hden1 ((eval_one_gkNumerator_pos_and_denominator_zero_iff hadm).2.mpr hne)
      exact ⟨hP, by omega, by omega, hmr ▸ by exact_mod_cast hrpar⟩
  · by_cases hlt : m < (P.splitRank : ℤ)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨Int.toNat m, by omega⟩
      exact Or.inl (gkNumerator_zero_of_nat_lt_rank hadm k (by omega) (by omega) (by omega))
    · by_cases heq : m = (P.splitRank : ℤ)
      · exact Or.inr (Or.inr ⟨heq, fun hzero ↦ by
          have hne := (eval_one_gkNumerator_pos_and_denominator_zero_iff hadm).2.mp hzero
          omega⟩)
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * (P.splitRank : ℤ) - m = (k : ℤ) :=
          ⟨Int.toNat (2 * (P.splitRank : ℤ) - m), by omega⟩
        exact Or.inr (Or.inl
          (gkNumerator_zero_of_nat_lt_rank hadm k (by omega) (by omega) (by omega)))
/-- Contragredient symmetry $s \mapsto -s$ of Tan's rational and real reducibility loci. -/
theorem isTanReducible_neg_iff (P : SiegelLeviParam) (s : ℚ) (x : ℝ) :
    (IsTanReducibleRational P (-s) ↔ IsTanReducibleRational P s) ∧
      (IsTanReducibleReal P (-x) ↔ IsTanReducibleReal P x) := by
  have hsym_q : ∀ u : ℚ, IsTanReducibleRational P u → IsTanReducibleRational P (-u) := by
    rintro u ⟨hP, m, hm0, hm2r, hmpar, rfl⟩
    have hcp := charParity_lt_two P
    refine ⟨hP, 2 * (P.splitRank : ℤ) - m, by omega, by omega, by omega, ?_⟩
    push_cast
    ring
  have hsym_r : ∀ y : ℝ, IsTanReducibleReal P y → IsTanReducibleReal P (-y) := by
    rintro y ⟨hP, m, hm0, hm2r, hmpar, rfl⟩
    have hcp := charParity_lt_two P
    refine ⟨hP, 2 * (P.splitRank : ℤ) - m, by omega, by omega, by omega, ?_⟩
    push_cast
    ring
  exact ⟨⟨fun h ↦ by simpa using hsym_q (-s) h, hsym_q s⟩,
    ⟨fun h ↦ by simpa using hsym_r (-x) h, hsym_r x⟩⟩
/-- Exact agreement between `s ∈ tanReducibleFinset P` and `IsTanReducibleRational P s`. -/
theorem mem_tanReducibleFinset_iff {P : SiegelLeviParam} (hP : IsAdmissibleSiegelParam P)
    (s : ℚ) : s ∈ tanReducibleFinset P ↔ IsTanReducibleRational P s := by
  unfold tanReducibleFinset IsTanReducibleRational IsConjugateSelfDualParam
  by_cases hcsd : P.restrictionOrder = 1 ∨ P.restrictionOrder = 2
  · simp only [hcsd, ↓reduceIte, Finset.mem_image]
    refine ⟨fun ⟨m, hm, hs⟩ ↦ ?_, fun ⟨_, m, hm0, hm2r, hmpar, hs⟩ ↦ ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range] at hm
      exact ⟨⟨hP, trivial⟩, (m : ℤ), by omega, by omega, by exact_mod_cast hm.2, hs.symm⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨Int.toNat m, by omega⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by exact_mod_cast hmpar⟩,
        hs.symm⟩
  · simp [hcsd]
private lemma card_parity_filter (r eps : ℕ) (heps : eps < 2) :
    ((Finset.range (2 * r + 1)).filter (fun m ↦ m % 2 = eps)).card = r + (1 - eps) := by
  have hbij : ((Finset.range (2 * r + 1)).filter (fun m ↦ m % 2 = eps)) =
      (Finset.range (r + (1 - eps))).image (fun k ↦ 2 * k + eps) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨fun ⟨_, _⟩ ↦ ⟨m / 2, Finset.mem_range.mpr (by omega), by omega⟩, fun ⟨k, hk, hm⟩ ↦ ?_⟩
    rw [Finset.mem_range] at hk
    exact ⟨by omega, by omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
/-- Exact finite locus cardinalities: $r + 1$ for even parity and $r$ for odd parity. -/
theorem card_tanReducibleFinset {P : SiegelLeviParam} (hP : IsConjugateSelfDualParam P) :
    (charParity P = 0 → (tanReducibleFinset P).card = P.splitRank + 1) ∧
      (charParity P = 1 → (tanReducibleFinset P).card = P.splitRank) := by
  have hcsd := hP.2
  have hinj : Function.Injective (fun m : ℕ ↦ ((m : ℚ) - (P.splitRank : ℚ)) / 2) :=
    fun a b hab ↦ by exact_mod_cast (by linarith : (a : ℚ) = b)
  unfold tanReducibleFinset
  simp only [hcsd, ↓reduceIte, Finset.card_image_of_injective _ hinj]
  refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · rw [hev, card_parity_filter P.splitRank 0 (by omega)]
  · rw [hodd, card_parity_filter P.splitRank 1 (by omega), Nat.sub_self, add_zero]
/-- Inert quadratic specialization ($f_{E/F} = 2, e_{E/F} = 1$): for $r \ge 2$, $q \ge 2$,
$d \in \{1, 2\}$, and $m \le 2r$ with $m \bmod 2 = (d + 1) \bmod 2$, the parameter
$(r, q, 2, 1, d)$ exhibits Gindikin--Karpelevich degeneracy and lies in `tanReducibleFinset`. -/
theorem inert_gkDegeneracy_and_mem_tanFinset {r q d m : ℕ} (hr : 2 ≤ r) (hq : 2 ≤ q)
    (hd : d = 1 ∨ d = 2) (hm : m ≤ 2 * r) (hpar : m % 2 = (d + 1) % 2) :
    IsConjugateSelfDualParam ⟨r, q, 2, 1, d⟩ ∧
      HasGKSpectralDegeneracy ⟨r, q, 2, 1, d⟩ (m : ℤ) ∧
      (((m : ℚ) - (r : ℚ)) / 2) ∈ tanReducibleFinset ⟨r, q, 2, 1, d⟩ := by
  have hd1 : 1 ≤ d := hd.elim (fun h ↦ h.symm ▸ le_rfl) (fun h ↦ h.symm ▸ Nat.le_succ 1)
  have hcsd : IsConjugateSelfDualParam ⟨r, q, 2, 1, d⟩ := ⟨⟨hr, hq, Or.inr rfl, rfl, hd1⟩, hd⟩
  have hpar_z : (m : ℤ) % 2 = (charParity ⟨r, q, 2, 1, d⟩ : ℤ) := by
    unfold charParity
    exact_mod_cast hpar
  have hcrit : IsCriticalHermitianDim ⟨r, q, 2, 1, d⟩ (m : ℤ) :=
    ⟨hcsd, by omega, by exact_mod_cast hm, hpar_z⟩
  exact ⟨hcsd, (tan_gk_degeneracy_iff_criticalHermitianDim hcsd (m : ℤ)).mpr hcrit,
    (mem_tanReducibleFinset_iff hcsd.1 _).mpr ⟨hcsd, (m : ℤ), hcrit.2.1, hcrit.2.2.1,
      hcrit.2.2.2, rfl⟩⟩
/-! ### 7. Vector-Space Filtration Subquotients and Unramified Spherical Uniqueness -/
/-- Ascending $k$-th Kudla--Rallis Bruhat filtration submodule on `Fin (r + 1) → K`. -/
def bruhatFiltrationSubmodule (K : Type*) [Field K] (r k : ℕ) :
    Submodule K (Fin (r + 1) → K) :=
  LinearMap.ker ({
    toFun := fun v i ↦ if k < i.1 then v i else 0
    map_add' := fun u w ↦ funext fun i ↦ by
      simp only [Pi.add_apply]
      split_ifs
      · rfl
      · exact (add_zero 0).symm
    map_smul' := fun c u ↦ funext fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs
      · rfl
      · exact (mul_zero c).symm
  } : Module.End K (Fin (r + 1) → K))
/-- Pointwise coordinate-vanishing characterization of `bruhatFiltrationSubmodule K r k`. -/
@[scoped simp]
theorem mem_bruhatFiltrationSubmodule_iff (K : Type*) [Field K] (r k : ℕ)
    (v : Fin (r + 1) → K) :
    v ∈ bruhatFiltrationSubmodule K r k ↔ ∀ i : Fin (r + 1), k < i.1 → v i = 0 := by
  rw [bruhatFiltrationSubmodule, LinearMap.mem_ker]
  change (fun i : Fin (r + 1) ↦ if k < i.1 then v i else 0) = 0 ↔ _
  rw [funext_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · simpa only [Pi.zero_apply, hi, ↓reduceIte] using h i
  · split_ifs with hi
    · exact h i hi
    · rfl
/-- Graded projection mapping `bruhatFiltrationSubmodule K r t` onto its $t$-th coordinate. -/
def stratumGradedProj (K : Type*) [Field K] {r t : ℕ} (ht : t ≤ r) :
    bruhatFiltrationSubmodule K r t →ₗ[K] K where
  toFun v := v.1 ⟨t, Nat.lt_succ_of_le ht⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Diagonal Jacquet-Euler operator scaling coordinate $t$ by `jacquetStratumExponent r t s`. -/
def jacquetEulerEnd (K : Type*) [Field K] (r : ℕ) (s : ℚ) : Module.End K (Fin (r + 1) → K) where
  toFun v i := (jacquetStratumExponent r i.1 s : K) * v i
  map_add' u w := funext fun i ↦ mul_add _ (u i) (w i)
  map_smul' c u := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Stratum intertwining transition endomorphism on `Fin (r + 1) → K` at $s_0 = (m - r)/2$. -/
noncomputable def intertwiningStratumEnd (K : Type*) [Field K] (P : SiegelLeviParam) (m : ℤ) :
    Module.End K (Fin (P.splitRank + 1) → K) where
  toFun v i :=
    if i.1 < P.splitRank then
      ((1 - quadraticEulerSign P.inertialDeg (charParity P + i.1) *
          ((P.residueCard : ℚ) ^ (-(m - (i.1 : ℤ)))) : ℚ) : K) * v i
    else v i
  map_add' u w := funext fun i ↦ by
    simp only [Pi.add_apply]
    split_ifs
    · exact mul_add _ (u i) (w i)
    · rfl
  map_smul' c u := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · rfl
/-- Constant Iwasawa spherical basis vector $(1, \dots, 1) \in (\mathrm{Fin}\,(r + 1) \to K)$. -/
def sphericalBasisVec (K : Type*) [Field K] (r : ℕ) : Fin (r + 1) → K := fun _ ↦ 1
/-- Unramified $K_r$-spherical fixed line $\mathrm{span}_K\{\mathbf{1}\}$. -/
def sphericalFixedSubmodule (K : Type*) [Field K] (r : ℕ) : Submodule K (Fin (r + 1) → K) :=
  Submodule.span K {sphericalBasisVec K r}
/-- Evaluation-at-the-identity functional $v \mapsto v(0)$ on `Fin (r + 1) → K`. -/
def sphericalEvalAtOne (K : Type*) [Field K] (r : ℕ) : (Fin (r + 1) → K) →ₗ[K] K :=
  LinearMap.proj (0 : Fin (r + 1))
/-- Exhaustiveness `bruhatFiltrationSubmodule K r r = ⊤` at the open Bruhat stratum $k = r$. -/
@[scoped simp]
theorem bruhatFiltrationSubmodule_top (K : Type*) [Field K] (r : ℕ) :
    bruhatFiltrationSubmodule K r r = ⊤ := by
  ext v
  simp only [mem_bruhatFiltrationSubmodule_iff, Submodule.mem_top, iff_true]
  intro i hi
  omega
private lemma exists_nonzero_coord_of_ne_zero {K : Type*} [Zero K] {n : ℕ} {v : Fin n → K}
    (hv : v ≠ 0) : ∃ i : Fin n, v i ≠ 0 := by
  by_contra hall
  exact hv (funext fun i ↦ not_ne_iff.mp fun hni ↦ hall ⟨i, hni⟩)
private lemma fin_ne_of_val_gt {n : ℕ} {i j : Fin n} (h : j.1 < i.1) : i ≠ j :=
  fun heq ↦ Nat.ne_of_gt h (congr_arg Fin.val heq)
/-- Strict step growth, proper non-triviality ($m < r$), and graded subquotient surjectivity. -/
theorem bruhatFiltration_strictFlag_and_proj_surjective (K : Type*) [Field K]
    {r t m : ℕ} (ht : t < r) (hm : m < r) :
    bruhatFiltrationSubmodule K r t < bruhatFiltrationSubmodule K r (t + 1) ∧
      ⊥ < bruhatFiltrationSubmodule K r m ∧
      bruhatFiltrationSubmodule K r m < ⊤ ∧
      LinearMap.range (stratumGradedProj K (Nat.le_of_lt ht)) = ⊤ := by
  classical
  refine ⟨lt_of_le_not_ge (fun v hv ↦ (mem_bruhatFiltrationSubmodule_iff K r (t + 1) v).mpr
    fun i hi ↦ (mem_bruhatFiltrationSubmodule_iff K r t v).mp hv i (by omega)) ?_, ?_, ?_, ?_⟩
  · intro hge
    let idx : Fin (r + 1) := ⟨t + 1, by omega⟩
    let e : Fin (r + 1) → K := Pi.single idx 1
    have he_in : e ∈ bruhatFiltrationSubmodule K r (t + 1) :=
      (mem_bruhatFiltrationSubmodule_iff K r (t + 1) e).mpr fun i hi ↦
        Pi.single_eq_of_ne (M := fun _ : Fin (r + 1) ↦ K) (fin_ne_of_val_gt hi) 1
    have he_low := (mem_bruhatFiltrationSubmodule_iff K r t e).mp (hge he_in) idx
      (Nat.lt_succ_self t)
    simp [e] at he_low
  · rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff]
    let z0 : Fin (r + 1) := ⟨0, Nat.zero_lt_succ r⟩
    let e0 : Fin (r + 1) → K := Pi.single z0 1
    exact ⟨e0, (mem_bruhatFiltrationSubmodule_iff K r m e0).mpr fun i hi ↦
      Pi.single_eq_of_ne (M := fun _ : Fin (r + 1) ↦ K)
        (fin_ne_of_val_gt (Nat.lt_of_le_of_lt (Nat.zero_le m) hi)) 1,
      fun h0 ↦ by simpa [e0] using congr_fun h0 z0⟩
  · rw [lt_top_iff_ne_top]
    intro htop
    let er : Fin (r + 1) → K := Pi.single ⟨r, Nat.lt_succ_self r⟩ 1
    have her : er ∈ bruhatFiltrationSubmodule K r m := htop.symm ▸ Submodule.mem_top
    have h10 := (mem_bruhatFiltrationSubmodule_iff K r m er).mp her ⟨r, Nat.lt_succ_self r⟩ hm
    simp [er] at h10
  · rw [LinearMap.range_eq_top]
    intro c
    let idx : Fin (r + 1) := ⟨t, by omega⟩
    let v : Fin (r + 1) → K := Pi.single idx c
    have hv : v ∈ bruhatFiltrationSubmodule K r t :=
      (mem_bruhatFiltrationSubmodule_iff K r t v).mpr fun i hi ↦
        Pi.single_eq_of_ne (M := fun _ : Fin (r + 1) ↦ K) (fin_ne_of_val_gt hi) c
    exact ⟨⟨v, hv⟩, by simp [stratumGradedProj, v, idx]⟩
/-- Over `[Field K] [CharZero K]`, `jacquetEulerEnd` preserves filtration steps and has nontrivial
kernel iff $s = r/2 - t$ for some $0 \le t \le r$. -/
theorem jacquetEulerEnd_invariance_and_ker_iff (K : Type*) [Field K] [CharZero K]
    (r k : ℕ) (s : ℚ) :
    (∀ v ∈ bruhatFiltrationSubmodule K r k,
        jacquetEulerEnd K r s v ∈ bruhatFiltrationSubmodule K r k) ∧
      (LinearMap.ker (jacquetEulerEnd K r s) ≠ ⊥ ↔
        ∃ t ≤ r, s = (r : ℚ) / 2 - (t : ℚ)) := by
  classical
  refine ⟨fun v hv ↦ (mem_bruhatFiltrationSubmodule_iff K r k _).mpr fun i hi ↦ ?_, ?_⟩
  · change (jacquetStratumExponent r i.1 s : K) * v i = 0
    rw [(mem_bruhatFiltrationSubmodule_iff K r k v).mp hv i hi, mul_zero]
  · rw [Submodule.ne_bot_iff]
    constructor
    · rintro ⟨v, hv_ker, hv_ne⟩
      rcases exists_nonzero_coord_of_ne_zero hv_ne with ⟨i, hvi⟩
      have hi0 := congr_fun hv_ker i
      change (jacquetStratumExponent r i.1 s : K) * v i = 0 at hi0
      rcases mul_eq_zero.mp hi0 with hexp | hvz
      · have hq0 := Rat.cast_eq_zero.mp hexp
        unfold jacquetStratumExponent at hq0
        exact ⟨i.1, Nat.le_of_lt_succ i.2, by linarith⟩
      · exact absurd hvz hvi
    · rintro ⟨t, htr, rfl⟩
      let idx : Fin (r + 1) := ⟨t, Nat.lt_succ_of_le htr⟩
      let e : Fin (r + 1) → K := Pi.single idx 1
      refine ⟨e, ?_, fun h0 ↦ by simpa [e] using congr_fun h0 idx⟩
      ext i
      change (jacquetStratumExponent r i.1 ((r : ℚ) / 2 - (t : ℚ)) : K) * e i = 0
      by_cases hi : i = idx
      · subst hi
        have hz : jacquetStratumExponent r idx.1 ((r : ℚ) / 2 - (t : ℚ)) = 0 := by
          unfold jacquetStratumExponent
          dsimp only [idx]
          ring
        rw [hz, Rat.cast_zero, zero_mul]
      · dsimp only [e]
        rw [Pi.single_eq_of_ne (M := fun _ : Fin (r + 1) ↦ K) hi, mul_zero]
/-- Over `[Field K] [CharZero K]`, `intertwiningStratumEnd` has nontrivial kernel iff $0 \le m < r$
and $m \equiv \epsilon \pmod 2$. -/
theorem intertwiningStratumEnd_ker_nontrivial_iff (K : Type*) [Field K] [CharZero K]
    {P : SiegelLeviParam} (hP : IsConjugateSelfDualParam P) (m : ℤ) :
    LinearMap.ker (intertwiningStratumEnd K P m) ≠ ⊥ ↔
      (0 ≤ m ∧ m < (P.splitRank : ℤ) ∧ m % 2 = (charParity P : ℤ)) := by
  classical
  rcases hP.1 with ⟨_, hq, _, _, _⟩
  have hq_gt1 : (1 : ℚ) < (P.residueCard : ℚ) := by exact_mod_cast (by omega : 1 < P.residueCard)
  have hq_pos : (0 : ℚ) < (P.residueCard : ℚ) := by linarith
  have hstrict := zpow_right_strictMono₀ hq_gt1
  have hcp := charParity_lt_two P
  rw [Submodule.ne_bot_iff]
  refine ⟨fun ⟨v, hv_ker, hv_ne⟩ ↦ ?_, fun ⟨hm0, hmr, hmpar⟩ ↦ ?_⟩
  · rcases exists_nonzero_coord_of_ne_zero hv_ne with ⟨i, hvi⟩
    have hi0 := congr_fun hv_ker i
    dsimp [intertwiningStratumEnd] at hi0
    split_ifs at hi0 with hilt
    · rcases mul_eq_zero.mp hi0 with hfac | hvz
      · have hq0 := Rat.cast_eq_zero.mp hfac
        rcases Nat.mod_two_eq_zero_or_one (charParity P + i.1) with hev | hodd
        · rw [(by simp [quadraticEulerSign, hev] :
            quadraticEulerSign P.inertialDeg (charParity P + i.1) = 1), one_mul] at hq0
          have hz1 : (P.residueCard : ℚ) ^ (-(m - (i.1 : ℤ))) = (P.residueCard : ℚ) ^ (0 : ℤ) := by
            simpa using (sub_eq_zero.mp hq0).symm
          have hexp := hstrict.injective hz1
          have hipar_z : (i.1 : ℤ) % 2 = (charParity P : ℤ) :=
            by exact_mod_cast (by omega : i.1 % 2 = charParity P)
          exact ⟨by omega, by omega, by omega⟩
        · linarith [mul_nonpos_of_nonpos_of_nonneg
            (odd_quadraticEulerSign_nonpos P.inertialDeg (charParity P + i.1) hodd)
            (zpow_pos hq_pos (-(m - (i.1 : ℤ)))).le]
      · exact absurd hvz hvi
    · exact absurd hi0 hvi
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨Int.toNat m, by omega⟩
    have hkr : k < P.splitRank := by omega
    let idx : Fin (P.splitRank + 1) := ⟨k, by omega⟩
    refine ⟨Pi.single idx 1, ?_, fun h0 ↦ by simpa using congr_fun h0 idx⟩
    ext i
    dsimp [intertwiningStratumEnd]
    by_cases hi : i = idx
    · subst hi
      simp only [show idx.1 < P.splitRank from hkr, ↓reduceIte]
      have hev : (charParity P + idx.1) % 2 = 0 := by
        dsimp only [idx]
        omega
      rw [(by simp [quadraticEulerSign, hev] :
        quadraticEulerSign P.inertialDeg (charParity P + idx.1) = 1)]
      simp [idx]
    · split_ifs
      · rw [Pi.single_eq_of_ne (M := fun _ : Fin (P.splitRank + 1) ↦ K) hi, mul_zero]
      · exact Pi.single_eq_of_ne (M := fun _ : Fin (P.splitRank + 1) ↦ K) hi 1
/-- **Unramified Iwasawa Spherical Uniqueness**: $v = v(0) \cdot \mathbf{1}$ on
`sphericalFixedSubmodule`, with trivial intersection against proper Bruhat steps $k < r$. -/
theorem sphericalFixedSubmodule_uniqueness_and_disjointness (K : Type*) [Field K]
    {r k : ℕ} (hk : k < r) :
    (∀ v ∈ sphericalFixedSubmodule K r,
        v = sphericalEvalAtOne K r v • sphericalBasisVec K r) ∧
      sphericalFixedSubmodule K r ⊓ bruhatFiltrationSubmodule K r k = ⊥ := by
  constructor
  · intro v hv
    rw [sphericalFixedSubmodule, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    simp [sphericalEvalAtOne, sphericalBasisVec]
  · rw [eq_bot_iff]
    rintro v ⟨hvs, hvf⟩
    change v ∈ Submodule.span K {sphericalBasisVec K r} at hvs
    rw [Submodule.mem_span_singleton] at hvs
    rcases hvs with ⟨c, rfl⟩
    have htop := (mem_bruhatFiltrationSubmodule_iff K r k _).mp hvf ⟨r, Nat.lt_succ_self r⟩ hk
    simp only [Pi.smul_apply, sphericalBasisVec, smul_eq_mul, mul_one] at htop
    rw [htop, zero_smul]
    exact Submodule.zero_mem _
/-! ### 8. Sharpness Counterexamples and the Rank $r \ge 2$ versus $r = 1$ Contrast -/
/-- Strict non-unitary interior critical reducibility predicate ($s \neq 0$ and $|s| < r / 2$). -/
def IsInteriorCriticalRational (P : SiegelLeviParam) (s : ℚ) : Prop :=
  IsTanReducibleRational P s ∧ s ≠ 0 ∧ |s| < (P.splitRank : ℚ) / 2
/-- Finite set of half-integers $(m - r)/2$ ($0 \le m \le 2r$, $m \equiv \epsilon \pmod 2$). -/
def criticalWindowFinset (r parity : ℕ) : Finset ℚ :=
  ((Finset.range (2 * r + 1)).filter (fun m ↦ m % 2 = parity % 2)).image
    (fun m : ℕ ↦ ((m : ℚ) - (r : ℚ)) / 2)
/-- Strict non-unitary interior subset ($s \neq 0$ and $|s| < r/2$) of `criticalWindowFinset`. -/
def interiorCriticalFinset (r parity : ℕ) : Finset ℚ :=
  (criticalWindowFinset r parity).filter (fun s ↦ s ≠ 0 ∧ |s| < (r : ℚ) / 2)
/-- Unconditional ground-producer witness 1 for `IsInteriorCriticalRational`. -/
theorem isInteriorCriticalRational_rankFourHalf :
    IsInteriorCriticalRational criticalPointRankFourHalf.param
      (seriesSpectralCoord criticalPointRankFourHalf) := by
  refine ⟨isTanReducibleRational_rankFourHalf, ?_, ?_⟩
  · norm_num [criticalPointRankFourHalf, seriesSpectralCoord]
  · norm_num [criticalPointRankFourHalf, siegelParamRankFourRamified, seriesSpectralCoord]
/-- Unconditional ground-producer witness 2 for `IsInteriorCriticalRational`. -/
theorem isInteriorCriticalRational_rankThreeOne :
    IsInteriorCriticalRational criticalPointRankThreeOne.param
      (seriesSpectralCoord criticalPointRankThreeOne) := by
  refine ⟨⟨isConjugateSelfDualParam_rankThreeInertOdd, 5, by norm_num, by decide, by decide, ?_⟩,
    by norm_num [criticalPointRankThreeOne, seriesSpectralCoord],
    by norm_num [criticalPointRankThreeOne, siegelParamRankThreeInertOdd, seriesSpectralCoord]⟩
  norm_num [criticalPointRankThreeOne, siegelParamRankThreeInertOdd, seriesSpectralCoord]
/-- **Sharpness 1 (Stable-Range Irreducibility)**: for $|s| > r/2$, irreducible. -/
theorem not_isTanReducibleRational_outside_window (P : SiegelLeviParam) {s : ℚ}
    (hs : (P.splitRank : ℚ) / 2 < |s|) : ¬ IsTanReducibleRational P s := by
  rintro ⟨_, m, hm0, hm2r, _, rfl⟩
  have hm0_q : (0 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm0
  have hm2r_q : (m : ℚ) ≤ 2 * (P.splitRank : ℚ) := by exact_mod_cast hm2r
  have habs : |((m : ℚ) - (P.splitRank : ℚ)) / 2| ≤ (P.splitRank : ℚ) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith
/-- **Sharpness 2 (Parity-Mismatch Irreducibility at $s = 0$ and $s = r/2$)**. -/
theorem reducibility_at_origin_and_endpoint_iff {P : SiegelLeviParam}
    (hP : IsConjugateSelfDualParam P) :
    (IsTanReducibleRational P 0 ↔ P.splitRank % 2 = charParity P) ∧
      (IsTanReducibleRational P ((P.splitRank : ℚ) / 2) ↔ charParity P = 0) := by
  have hcp := charParity_lt_two P
  constructor
  · refine ⟨fun ⟨_, m, _, _, hmpar, hs⟩ ↦ ?_, fun hrpar ↦ ⟨hP, (P.splitRank : ℤ), by omega,
      by omega, by exact_mod_cast hrpar, ?_⟩⟩
    · have hmr_z : m = (P.splitRank : ℤ) := by exact_mod_cast (by linarith : (m : ℚ) = P.splitRank)
      exact_mod_cast (hmr_z ▸ hmpar)
    · push_cast
      ring
  · refine ⟨fun ⟨_, m, _, _, hmpar, hs⟩ ↦ ?_, fun hev ↦ ⟨hP, 2 * (P.splitRank : ℤ), by omega,
      by omega, by omega, ?_⟩⟩
    · have hm2r_z : m = 2 * (P.splitRank : ℤ) :=
        by exact_mod_cast (by linarith : (m : ℚ) = 2 * P.splitRank)
      rw [hm2r_z] at hmpar
      omega
    · push_cast
      ring
/-- **Sharpness 3 (Off-Grid Rational Irreducibility)** on `offLocusPointRankThree`. -/
theorem not_isTanReducibleRational_offLocusPointRankThree :
    ¬ IsTanReducibleRational offLocusPointRankThree.param
        (seriesSpectralCoord offLocusPointRankThree) := by
  rintro ⟨_, m, _, _, _, hs⟩
  norm_num [offLocusPointRankThree, siegelParamRankThreeNonSelfDual, seriesSpectralCoord] at hs
  have hmul_z : 2 * m = 9 := by exact_mod_cast (by linarith : (2 : ℚ) * m = 9)
  omega
private lemma interiorCriticalFinset_one_eq_empty (parity : ℕ) :
    interiorCriticalFinset 1 parity = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  unfold interiorCriticalFinset criticalWindowFinset at hs
  rw [Finset.mem_filter, Finset.mem_image] at hs
  rcases hs with ⟨⟨m, hm, rfl⟩, hsne, habs⟩
  rw [Finset.mem_filter, Finset.mem_range] at hm
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · norm_num at habs
  · norm_num at hsne
  · norm_num at habs
/-- **Sharpness 4 (Rank $r \ge 2$ versus Rank $r = 1$ Contrast)**: empty interior at $r = 1$,
whereas `2 ≤ (interiorCriticalFinset r 1).card` for all $r \ge 2$. -/
theorem rank_one_vs_higher_rank_interior_contrast {r : ℕ} (hr : 2 ≤ r) :
    interiorCriticalFinset 1 0 = ∅ ∧ interiorCriticalFinset 1 1 = ∅ ∧
      (((r : ℚ) - 1) / 2) ∈ interiorCriticalFinset r 1 ∧
      (-(((r : ℚ) - 1) / 2)) ∈ interiorCriticalFinset r 1 ∧
      2 ≤ (interiorCriticalFinset r 1).card := by
  have hr_q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hp_mem : (((r : ℚ) - 1) / 2) ∈ interiorCriticalFinset r 1 := by
    unfold interiorCriticalFinset criticalWindowFinset
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨2 * r - 1,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩, by linarith, ?_⟩
    · rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    · rw [abs_of_pos (by linarith)]
      linarith
  have hm_mem : (-(((r : ℚ) - 1) / 2)) ∈ interiorCriticalFinset r 1 := by
    unfold interiorCriticalFinset criticalWindowFinset
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨1,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩, by linarith, ?_⟩
    · push_cast
      ring
    · rw [abs_neg, abs_of_pos (by linarith)]
      linarith
  have hsub : ({(((r : ℚ) - 1) / 2), -(((r : ℚ) - 1) / 2)} : Finset ℚ) ⊆
      interiorCriticalFinset r 1 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hp_mem
    · exact Finset.mem_singleton.mp hx1 ▸ hm_mem
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (by linarith)] at hcard
  exact ⟨interiorCriticalFinset_one_eq_empty 0, interiorCriticalFinset_one_eq_empty 1,
    hp_mem, hm_mem, hcard⟩

end PadicGroups.SiegelDegenerateReducibility
