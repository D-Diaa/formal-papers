module

public import PaperLib.AlgebraicGeometry.Modules.Oper.Basic
public import PaperLib.LinearAlgebra.Matrix.ParabolicGauge
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine Connections, Loop-Algebra Pencils, Extracted Differentials, and Parabolic Curvature

This module develops the Lie-algebraic and differential-algebraic structures governing
$\mathfrak{sl}_n$-valued loop connections with spectral parameter $\lambda$, their curvature
Laurent-mode decompositions, extracted holomorphic differentials under lower-triangular gauge
transformations, nilpotent commutator rigidity, non-commutative parabolic curvature identities,
and cyclic spectral shift operators.

## Main declarations

- `LieAlgebra.AffineLoopConnection`, `LieAlgebra.laurentPencil`, `LieAlgebra.laurentPencil_def`,
  `LieAlgebra.laurentPencil_apply`, `LieAlgebra.laurentConnOne`, `LieAlgebra.laurentConnOne_def`,
  `LieAlgebra.laurentConnOne_apply`, `LieAlgebra.laurentConnTwo`, `LieAlgebra.laurentConnTwo_def`,
  `LieAlgebra.laurentConnTwo_apply`, `LieAlgebra.trace_laurentPencil`,
  `LieAlgebra.trace_laurentConnOne_eq_zero`, `LieAlgebra.trace_laurentConnTwo_eq_zero`,
  `LieAlgebra.spectralGauge_laurentPencil`, `LieAlgebra.laurentCurvature`,
  `LieAlgebra.laurentCurvature_def`, `LieAlgebra.laurentCurvature_eq_modes`,
  `LieAlgebra.laurentCurvature_of_phi2_eq_zero`, `LieAlgebra.laurentCurvature_eq_zero_iff_modes`,
  `LieAlgebra.laurentCurvature_eq_zero_of_phi2_eq_zero_iff`:
  six-component affine connection data $(\Phi_1, \Phi_2, \Phi_1^*, \Phi_2^*, A_1, A_2)$,
  Laurent-polynomial connection pencils $\lambda B_1 + B_0 + \lambda^{-1} B_{-1}$ in
  $M_n(R[\lambda, \lambda^{-1}])$, trace formulas, spatial gauge transformations, and curvature
  mode decompositions.
- `LieAlgebra.mem_strictLowerTriangular_iff_isLowerTriangular_and_diag_eq_zero`,
  `LieAlgebra.trace_eq_zero_of_mem_strictLowerTriangular`,
  `LieAlgebra.pow_diag_eq_zero_of_isLowerTriangular_of_diag_eq_zero`,
  `LieAlgebra.isLowerTriangular_of_mul_eq_one`, `LieAlgebra.isLowerTriangular_map_derivation`:
  bridge lemmas connecting `Matrix.IsLowerTriangular` and `TauCeti.strictLowerTriangular`,
  inverse and entrywise-derivation closure, diagonal vanishing of powers, and tracelessness.
- `LieAlgebra.extractedDiff`, `LieAlgebra.extractedDiff_def`, `LieAlgebra.extractedDiff_one`,
  `LieAlgebra.connExtractedDiff`, `LieAlgebra.connExtractedDiff_def`,
  `LieAlgebra.connConjExtractedDiff`, `LieAlgebra.connConjExtractedDiff_def`,
  `LieAlgebra.extractedDiff_conj_gl`,
  `LieAlgebra.extractedDiff_gaugeTransform_of_isLowerTriangular`,
  `LieAlgebra.extractedDiff_map_derivation_eq_zero`:
  extracted trace invariants $t_k(\Phi_1, A_1) = \mathrm{tr}(\Phi_1^{k-1} A_1)$ and
  ${}_k t(\Phi_2^*, A_1) = \mathrm{tr}((\Phi_2^*)^{k-1} A_1)$, together with their invariance
  under lower-triangular gauge transformations.
- `LieAlgebra.IsPrincipalLowerNilpotent`, `LieAlgebra.isPrincipalLowerNilpotent_iff`,
  `LieAlgebra.isPrincipalLowerNilpotent_principalNilpotentSubdiag`,
  `LieAlgebra.eq_zero_of_isPrincipalLowerNilpotent_comm_transpose`:
  principal lower nilpotent matrices and commutator vanishing rigidity against strictly
  upper-triangular matrices.
- `LieAlgebra.pow_comm_of_comm_pow_smul_eq_zero`,
  `LieAlgebra.pow_succ_comm_smul_eq_comm_pow_smul`,
  `LieAlgebra.end_pow_succ_comm_apply_eq`:
  non-commutative covariant derivative commutator identities for parabolic curvature extraction.
- `LieAlgebra.cyclicShiftMatrix`, `LieAlgebra.cyclicShiftMatrix_def`,
  `LieAlgebra.cyclicShiftMatrix_apply`, `LieAlgebra.spectralCyclicShift`,
  `LieAlgebra.spectralCyclicShift_def`, `LieAlgebra.spectralCyclicShift_apply`,
  `LieAlgebra.spectralCyclicShift_eq_parabolicCompanion`,
  `LieAlgebra.charpoly_spectralCyclicShift`, `LieAlgebra.det_spectralCyclicShift`,
  `LieAlgebra.spectralCyclicShift_pow_eq_smul_one`,
  `LieAlgebra.diagonal_mul_cyclicShiftMatrix`,
  `LieAlgebra.diagonal_mul_spectralCyclicShift`,
  `LieAlgebra.symmGaugeHiggsOne`, `LieAlgebra.symmGaugeHiggsOne_def`,
  `LieAlgebra.symmGaugeHiggsOne_apply`, `LieAlgebra.symmGaugeHiggsOneAdj`,
  `LieAlgebra.symmGaugeHiggsOneAdj_def`, `LieAlgebra.symmGaugeHiggsOneAdj_apply`,
  `LieAlgebra.symmGaugeConn`, `LieAlgebra.symmGaugeConn_def`, `LieAlgebra.symmGaugeConn_apply`,
  `LieAlgebra.symmGauge_curvature_bracket`, `LieAlgebra.symmGauge_higgs_bracket`:
  periodic spectral shift matrices $T(\lambda)$ and $2 \times 2$ symmetric Toda gauge brackets.
-/

public section

namespace LieAlgebra

open Matrix

/-! ### Section 1: Affine connection data, Laurent-polynomial loop pencils, and curvature -/

section LoopPencil

/-- Algebraic rank-`n` affine loop connection
$(\Phi_1, \Phi_2, \Phi_1^*, \Phi_2^*, A_1, A_2)$ over a type `R`, storing the $(1, 0)$ and
$(0, 1)$ Higgs components, their adjoints, and the $(1, 0)$ and $(0, 1)$ connection matrices. -/
@[ext]
structure AffineLoopConnection (n : ℕ) (R : Type*) where
  /-- $(1, 0)$-Higgs field component $\Phi_1 \in M_n(R)$. -/
  phi1 : Matrix (Fin n) (Fin n) R
  /-- $(0, 1)$-Higgs field component $\Phi_2 \in M_n(R)$. -/
  phi2 : Matrix (Fin n) (Fin n) R
  /-- Adjoint $(0, 1)$-Higgs field component $\Phi_1^* \in M_n(R)$. -/
  phi1Star : Matrix (Fin n) (Fin n) R
  /-- Adjoint $(1, 0)$-Higgs field component $\Phi_2^* \in M_n(R)$. -/
  phi2Star : Matrix (Fin n) (Fin n) R
  /-- $(1, 0)$-connection component $A_1 \in M_n(R)$. -/
  A1 : Matrix (Fin n) (Fin n) R
  /-- $(0, 1)$-connection component $A_2 \in M_n(R)$. -/
  A2 : Matrix (Fin n) (Fin n) R

/-- Three-term Laurent-polynomial matrix pencil
$\mathcal{P}(\lambda) = \lambda B_1 + B_0 + \lambda^{-1} B_{-1} \in M_n(R[\lambda, \lambda^{-1}])$.
-/
noncomputable def laurentPencil {n : ℕ} {R : Type*} [CommRing R]
    (B₁ B₀ Bm1 : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R) :=
  (LaurentPolynomial.T 1 : LaurentPolynomial R) • B₁.map LaurentPolynomial.C +
    B₀.map LaurentPolynomial.C +
    (LaurentPolynomial.T (-1) : LaurentPolynomial R) • Bm1.map LaurentPolynomial.C

/-- Definitional unfolding of `LieAlgebra.laurentPencil`. -/
lemma laurentPencil_def {n : ℕ} {R : Type*} [CommRing R]
    (B₁ B₀ Bm1 : Matrix (Fin n) (Fin n) R) :
    laurentPencil B₁ B₀ Bm1 =
      (LaurentPolynomial.T 1 : LaurentPolynomial R) • B₁.map LaurentPolynomial.C +
        B₀.map LaurentPolynomial.C +
        (LaurentPolynomial.T (-1) : LaurentPolynomial R) • Bm1.map LaurentPolynomial.C := by
  unfold laurentPencil
  rfl

/-- Entrywise evaluation of `LieAlgebra.laurentPencil`. -/
@[simp, grind =]
lemma laurentPencil_apply {n : ℕ} {R : Type*} [CommRing R]
    (B₁ B₀ Bm1 : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    laurentPencil B₁ B₀ Bm1 i j =
      LaurentPolynomial.T 1 * LaurentPolynomial.C (B₁ i j) +
        LaurentPolynomial.C (B₀ i j) +
        LaurentPolynomial.T (-1) * LaurentPolynomial.C (Bm1 i j) := by
  rw [laurentPencil_def]
  simp [smul_eq_mul]

/-- First loop-algebra connection component
$\mathcal{A}_1(\lambda) = \lambda \Phi_1 + A_1 + \lambda^{-1} \Phi_2^*$. -/
noncomputable def laurentConnOne {n : ℕ} {R : Type*} [CommRing R]
    (conn : AffineLoopConnection n R) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R) :=
  laurentPencil conn.phi1 conn.A1 conn.phi2Star

/-- Definitional unfolding of `LieAlgebra.laurentConnOne`. -/
lemma laurentConnOne_def {n : ℕ} {R : Type*} [CommRing R]
    (conn : AffineLoopConnection n R) :
    laurentConnOne conn = laurentPencil conn.phi1 conn.A1 conn.phi2Star := by
  unfold laurentConnOne
  rfl

/-- Entrywise evaluation of `LieAlgebra.laurentConnOne`. -/
@[simp, grind =]
lemma laurentConnOne_apply {n : ℕ} {R : Type*} [CommRing R]
    (conn : AffineLoopConnection n R) (i j : Fin n) :
    laurentConnOne conn i j =
      LaurentPolynomial.T 1 * LaurentPolynomial.C (conn.phi1 i j) +
        LaurentPolynomial.C (conn.A1 i j) +
        LaurentPolynomial.T (-1) * LaurentPolynomial.C (conn.phi2Star i j) := by
  rw [laurentConnOne_def, laurentPencil_apply]

/-- Second loop-algebra connection component
$\mathcal{A}_2(\lambda) = \lambda \Phi_2 + A_2 + \lambda^{-1} \Phi_1^*$. -/
noncomputable def laurentConnTwo {n : ℕ} {R : Type*} [CommRing R]
    (conn : AffineLoopConnection n R) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R) :=
  laurentPencil conn.phi2 conn.A2 conn.phi1Star

/-- Definitional unfolding of `LieAlgebra.laurentConnTwo`. -/
lemma laurentConnTwo_def {n : ℕ} {R : Type*} [CommRing R]
    (conn : AffineLoopConnection n R) :
    laurentConnTwo conn = laurentPencil conn.phi2 conn.A2 conn.phi1Star := by
  unfold laurentConnTwo
  rfl

/-- Entrywise evaluation of `LieAlgebra.laurentConnTwo`. -/
@[simp, grind =]
lemma laurentConnTwo_apply {n : ℕ} {R : Type*} [CommRing R]
    (conn : AffineLoopConnection n R) (i j : Fin n) :
    laurentConnTwo conn i j =
      LaurentPolynomial.T 1 * LaurentPolynomial.C (conn.phi2 i j) +
        LaurentPolynomial.C (conn.A2 i j) +
        LaurentPolynomial.T (-1) * LaurentPolynomial.C (conn.phi1Star i j) := by
  rw [laurentConnTwo_def, laurentPencil_apply]

/-- Trace formula for a three-term Laurent-polynomial matrix pencil. -/
theorem trace_laurentPencil {n : ℕ} {R : Type*} [CommRing R]
    (B₁ B₀ Bm1 : Matrix (Fin n) (Fin n) R) :
    (laurentPencil B₁ B₀ Bm1).trace =
      LaurentPolynomial.T 1 * LaurentPolynomial.C B₁.trace +
        LaurentPolynomial.C B₀.trace +
        LaurentPolynomial.T (-1) * LaurentPolynomial.C Bm1.trace := by
  rw [laurentPencil_def, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul]
  simp [Matrix.trace, smul_eq_mul, map_sum]

/-- If $\Phi_1, A_1, \Phi_2^*$ are traceless, then $\mathcal{A}_1(\lambda)$ lies in
$\mathfrak{sl}_n(R[\lambda, \lambda^{-1}])$. -/
theorem trace_laurentConnOne_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (conn : AffineLoopConnection n R)
    (h1 : conn.phi1.trace = 0) (h0 : conn.A1.trace = 0) (hm1 : conn.phi2Star.trace = 0) :
    (laurentConnOne conn).trace = 0 := by
  rw [laurentConnOne_def, trace_laurentPencil, h1, h0, hm1]
  simp

/-- If $\Phi_2, A_2, \Phi_1^*$ are traceless, then $\mathcal{A}_2(\lambda)$ lies in
$\mathfrak{sl}_n(R[\lambda, \lambda^{-1}])$. -/
theorem trace_laurentConnTwo_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (conn : AffineLoopConnection n R)
    (h1 : conn.phi2.trace = 0) (h0 : conn.A2.trace = 0) (hm1 : conn.phi1Star.trace = 0) :
    (laurentConnTwo conn).trace = 0 := by
  rw [laurentConnTwo_def, trace_laurentPencil, h1, h0, hm1]
  simp

private lemma map_C_mul {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map LaurentPolynomial.C =
      A.map LaurentPolynomial.C * B.map LaurentPolynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply, map_sum]

private lemma map_C_add {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).map LaurentPolynomial.C =
      A.map LaurentPolynomial.C + B.map LaurentPolynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp

private lemma map_C_sub {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (A - B).map LaurentPolynomial.C =
      A.map LaurentPolynomial.C - B.map LaurentPolynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp

private lemma map_C_zero {n : ℕ} {R : Type*} [CommRing R] :
    (0 : Matrix (Fin n) (Fin n) R).map LaurentPolynomial.C = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  simp

/-- Spatial gauge action of $P \in \mathrm{SL}_n(R)$ on a Laurent-polynomial matrix pencil
$\mathcal{P}(\lambda) = \lambda B_1 + B_0 + \lambda^{-1} B_{-1}$, treating the spectral
parameter $\lambda$ as constant under $d \in \mathrm{Der}_k(R, R)$. -/
theorem spectralGauge_laurentPencil {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R)
    (B₁ B₀ Bm1 : Matrix (Fin n) (Fin n) R) :
    P.1.map LaurentPolynomial.C * laurentPencil B₁ B₀ Bm1 *
        (P⁻¹).1.map LaurentPolynomial.C -
      (P.1.map d).map LaurentPolynomial.C * (P⁻¹).1.map LaurentPolynomial.C =
    laurentPencil (P.1 * B₁ * (P⁻¹).1) (gaugeTransform d P B₀) (P.1 * Bm1 * (P⁻¹).1) := by
  rw [laurentPencil_def, laurentPencil_def, gaugeTransform_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← map_C_mul,
    map_C_sub]
  abel

/-- Algebraic loop-connection curvature
$\mathcal{F}(\lambda) = d_1(\mathcal{A}_2(\lambda)) - d_2(\mathcal{A}_1(\lambda)) +
[\mathcal{A}_1(\lambda), \mathcal{A}_2(\lambda)] \in M_n(R[\lambda, \lambda^{-1}])$,
treating the spectral parameter $\lambda$ as constant under $d_1, d_2 \in \mathrm{Der}_k(R, R)$.
-/
noncomputable def laurentCurvature {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d₁ d₂ : Derivation k R R) (conn : AffineLoopConnection n R) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R) :=
  laurentPencil (conn.phi2.map d₁) (conn.A2.map d₁) (conn.phi1Star.map d₁) -
    laurentPencil (conn.phi1.map d₂) (conn.A1.map d₂) (conn.phi2Star.map d₂) +
    ⁅laurentConnOne conn, laurentConnTwo conn⁆

/-- Definitional unfolding of `LieAlgebra.laurentCurvature`. -/
lemma laurentCurvature_def {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d₁ d₂ : Derivation k R R) (conn : AffineLoopConnection n R) :
    laurentCurvature d₁ d₂ conn =
      laurentPencil (conn.phi2.map d₁) (conn.A2.map d₁) (conn.phi1Star.map d₁) -
        laurentPencil (conn.phi1.map d₂) (conn.A1.map d₂) (conn.phi2Star.map d₂) +
        ⁅laurentConnOne conn, laurentConnTwo conn⁆ := by
  unfold laurentCurvature
  rfl

private lemma laurentPencil_mul {n : ℕ} {R : Type*} [CommRing R]
    (B₁ B₀ Bm1 C₁ C₀ Cm1 : Matrix (Fin n) (Fin n) R) :
    laurentPencil B₁ B₀ Bm1 * laurentPencil C₁ C₀ Cm1 =
      (LaurentPolynomial.T 2 : LaurentPolynomial R) • (B₁ * C₁).map LaurentPolynomial.C +
      (LaurentPolynomial.T 1 : LaurentPolynomial R) •
        (B₁ * C₀ + B₀ * C₁).map LaurentPolynomial.C +
      (B₀ * C₀ + B₁ * Cm1 + Bm1 * C₁).map LaurentPolynomial.C +
      (LaurentPolynomial.T (-1) : LaurentPolynomial R) •
        (B₀ * Cm1 + Bm1 * C₀).map LaurentPolynomial.C +
      (LaurentPolynomial.T (-2) : LaurentPolynomial R) • (Bm1 * Cm1).map LaurentPolynomial.C := by
  have hT2 : (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T 1 =
      LaurentPolynomial.T 2 := (LaurentPolynomial.T_add 1 1).symm
  have hT1m1 : (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  have hTm11 : (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  have hTm2 : (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T (-1) =
      LaurentPolynomial.T (-2) := (LaurentPolynomial.T_add (-1) (-1)).symm
  rw [laurentPencil_def, laurentPencil_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hT2, hT1m1, hTm11, hTm2, one_smul, ← map_C_mul, map_C_add, smul_add]
  abel

private lemma laurentPencil_sub {n : ℕ} {R : Type*} [CommRing R]
    (B₁ B₀ Bm1 C₁ C₀ Cm1 : Matrix (Fin n) (Fin n) R) :
    laurentPencil B₁ B₀ Bm1 - laurentPencil C₁ C₀ Cm1 =
      (LaurentPolynomial.T 1 : LaurentPolynomial R) • (B₁ - C₁).map LaurentPolynomial.C +
      (B₀ - C₀).map LaurentPolynomial.C +
      (LaurentPolynomial.T (-1) : LaurentPolynomial R) • (Bm1 - Cm1).map LaurentPolynomial.C := by
  rw [laurentPencil_def, laurentPencil_def]
  simp only [map_C_sub, smul_sub]
  abel

/-- Laurent-mode decomposition of `laurentCurvature d₁ d₂ conn` into its five powers
$\lambda^2, \lambda^1, \lambda^0, \lambda^{-1}, \lambda^{-2}$. In particular, the $\lambda^0$
coefficient is $d_1 A_2 - d_2 A_1 + [A_1, A_2] + [\Phi_1, \Phi_1^*] + [\Phi_2^*, \Phi_2]$. -/
theorem laurentCurvature_eq_modes {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d₁ d₂ : Derivation k R R) (conn : AffineLoopConnection n R) :
    laurentCurvature d₁ d₂ conn =
      (LaurentPolynomial.T 2 : LaurentPolynomial R) •
        (⁅conn.phi1, conn.phi2⁆).map LaurentPolynomial.C +
      (LaurentPolynomial.T 1 : LaurentPolynomial R) •
        (conn.phi2.map d₁ - conn.phi1.map d₂ + ⁅conn.phi1, conn.A2⁆ +
          ⁅conn.A1, conn.phi2⁆).map LaurentPolynomial.C +
      (conn.A2.map d₁ - conn.A1.map d₂ + ⁅conn.A1, conn.A2⁆ +
        ⁅conn.phi1, conn.phi1Star⁆ + ⁅conn.phi2Star, conn.phi2⁆).map LaurentPolynomial.C +
      (LaurentPolynomial.T (-1) : LaurentPolynomial R) •
        (conn.phi1Star.map d₁ - conn.phi2Star.map d₂ + ⁅conn.A1, conn.phi1Star⁆ +
          ⁅conn.phi2Star, conn.A2⁆).map LaurentPolynomial.C +
      (LaurentPolynomial.T (-2) : LaurentPolynomial R) •
        (⁅conn.phi2Star, conn.phi1Star⁆).map LaurentPolynomial.C := by
  rw [laurentCurvature_def, laurentConnOne_def, laurentConnTwo_def, Ring.lie_def,
    laurentPencil_sub, laurentPencil_mul, laurentPencil_mul]
  simp only [Ring.lie_def, map_C_add, map_C_sub, smul_add, smul_sub]
  abel

/-- In the trivial higher complex structure regime ($\Phi_2 = 0$ and $\Phi_2^* = 0$), the loop
curvature collapses to a three-term Laurent pencil whose $\lambda^0$ mode retains the Higgs
commutator $[\Phi_1, \Phi_1^*]$. -/
theorem laurentCurvature_of_phi2_eq_zero {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d₁ d₂ : Derivation k R R) (conn : AffineLoopConnection n R)
    (h2 : conn.phi2 = 0) (h2s : conn.phi2Star = 0) :
    laurentCurvature d₁ d₂ conn =
      laurentPencil
        (-conn.phi1.map d₂ + ⁅conn.phi1, conn.A2⁆)
        (conn.A2.map d₁ - conn.A1.map d₂ + ⁅conn.A1, conn.A2⁆ + ⁅conn.phi1, conn.phi1Star⁆)
        (conn.phi1Star.map d₁ + ⁅conn.A1, conn.phi1Star⁆) := by
  have hmap0 : ∀ (d : Derivation k R R), (0 : Matrix (Fin n) (Fin n) R).map d = 0 := fun d ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp
  rw [laurentCurvature_eq_modes, laurentPencil_def, h2, h2s, hmap0 d₁, hmap0 d₂]
  simp only [Ring.lie_def, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, sub_self,
    map_C_zero, smul_zero]

private lemma coeff_T_mul_C {R : Type*} [CommRing R] (k : ℤ) (c : R) (m : ℤ) :
    (LaurentPolynomial.T k * LaurentPolynomial.C c).coeff m = if k = m then c else 0 := by
  rw [LaurentPolynomial.T_mul, ← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

private lemma laurent_five_mode_coeff {R : Type*} [CommRing R]
    (c₂ c₁ c₀ cm1 cm2 : R) (m : ℤ) :
    (LaurentPolynomial.T 2 * LaurentPolynomial.C c₂ +
      LaurentPolynomial.T 1 * LaurentPolynomial.C c₁ +
      LaurentPolynomial.C c₀ +
      LaurentPolynomial.T (-1) * LaurentPolynomial.C cm1 +
      LaurentPolynomial.T (-2) * LaurentPolynomial.C cm2).coeff m =
    (if (2 : ℤ) = m then c₂ else 0) + (if (1 : ℤ) = m then c₁ else 0) +
      (if m = 0 then c₀ else 0) + (if (-1 : ℤ) = m then cm1 else 0) +
      (if (-2 : ℤ) = m then cm2 else 0) := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul_C,
    LaurentPolynomial.C_apply]

/-- Zero-curvature equivalence: `laurentCurvature d₁ d₂ conn = 0` holds if and only if all five
Laurent-mode coefficients ($\lambda^2, \lambda^1, \lambda^0, \lambda^{-1}, \lambda^{-2}$) vanish.
-/
theorem laurentCurvature_eq_zero_iff_modes {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d₁ d₂ : Derivation k R R) (conn : AffineLoopConnection n R) :
    laurentCurvature d₁ d₂ conn = 0 ↔
      ⁅conn.phi1, conn.phi2⁆ = 0 ∧
      conn.phi2.map d₁ - conn.phi1.map d₂ + ⁅conn.phi1, conn.A2⁆ + ⁅conn.A1, conn.phi2⁆ = 0 ∧
      conn.A2.map d₁ - conn.A1.map d₂ + ⁅conn.A1, conn.A2⁆ +
        ⁅conn.phi1, conn.phi1Star⁆ + ⁅conn.phi2Star, conn.phi2⁆ = 0 ∧
      conn.phi1Star.map d₁ - conn.phi2Star.map d₂ + ⁅conn.A1, conn.phi1Star⁆ +
        ⁅conn.phi2Star, conn.A2⁆ = 0 ∧
      ⁅conn.phi2Star, conn.phi1Star⁆ = 0 := by
  rw [laurentCurvature_eq_modes]
  constructor
  · intro h
    have hentry : ∀ (i j : Fin n) (m : ℤ),
        ((LaurentPolynomial.T 2 : LaurentPolynomial R) *
            LaurentPolynomial.C (⁅conn.phi1, conn.phi2⁆ i j) +
          LaurentPolynomial.T 1 *
            LaurentPolynomial.C ((conn.phi2.map d₁ - conn.phi1.map d₂ +
              ⁅conn.phi1, conn.A2⁆ + ⁅conn.A1, conn.phi2⁆) i j) +
          LaurentPolynomial.C ((conn.A2.map d₁ - conn.A1.map d₂ + ⁅conn.A1, conn.A2⁆ +
            ⁅conn.phi1, conn.phi1Star⁆ + ⁅conn.phi2Star, conn.phi2⁆) i j) +
          LaurentPolynomial.T (-1) *
            LaurentPolynomial.C ((conn.phi1Star.map d₁ - conn.phi2Star.map d₂ +
              ⁅conn.A1, conn.phi1Star⁆ + ⁅conn.phi2Star, conn.A2⁆) i j) +
          LaurentPolynomial.T (-2) *
            LaurentPolynomial.C (⁅conn.phi2Star, conn.phi1Star⁆ i j)).coeff m = 0 := by
      intro i j m
      have hij := congr_fun (congr_fun h i) j
      simpa [smul_eq_mul] using congr_arg (fun p : LaurentPolynomial R ↦ p.coeff m) hij
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Matrix.ext fun i j ↦ ?_
      have := hentry i j 2
      rw [laurent_five_mode_coeff] at this
      simpa using this
    · refine Matrix.ext fun i j ↦ ?_
      have := hentry i j 1
      rw [laurent_five_mode_coeff] at this
      simpa using this
    · refine Matrix.ext fun i j ↦ ?_
      have := hentry i j 0
      rw [laurent_five_mode_coeff] at this
      simpa using this
    · refine Matrix.ext fun i j ↦ ?_
      have := hentry i j (-1)
      rw [laurent_five_mode_coeff] at this
      simpa using this
    · refine Matrix.ext fun i j ↦ ?_
      have := hentry i j (-2)
      rw [laurent_five_mode_coeff] at this
      simpa using this
  · rintro ⟨h2, h1, h0, hm1, hm2⟩
    rw [h2, h1, h0, hm1, hm2]
    simp

/-- Zero-curvature equivalence when $\Phi_2 = \Phi_2^* = 0$: flatness reduces to the three
equations for the $\lambda^1$, $\lambda^0$, and $\lambda^{-1}$ modes, with $[\Phi_1, \Phi_1^*]$
contributing to the $\lambda^0$ mode. -/
theorem laurentCurvature_eq_zero_of_phi2_eq_zero_iff
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {n : ℕ} (d₁ d₂ : Derivation k R R) (conn : AffineLoopConnection n R)
    (h2 : conn.phi2 = 0) (h2s : conn.phi2Star = 0) :
    laurentCurvature d₁ d₂ conn = 0 ↔
      (-conn.phi1.map d₂ + ⁅conn.phi1, conn.A2⁆ = 0) ∧
      (conn.A2.map d₁ - conn.A1.map d₂ + ⁅conn.A1, conn.A2⁆ + ⁅conn.phi1, conn.phi1Star⁆ = 0) ∧
      (conn.phi1Star.map d₁ + ⁅conn.A1, conn.phi1Star⁆ = 0) := by
  have hmap0 : ∀ (d : Derivation k R R), (0 : Matrix (Fin n) (Fin n) R).map d = 0 := fun d ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp
  rw [laurentCurvature_eq_zero_iff_modes, h2, h2s, hmap0 d₁, hmap0 d₂]
  simp only [Ring.lie_def, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, sub_self, true_and,
    and_true]

end LoopPencil

/-! ### Section 2: Triangular matrices and gauge invariance of extracted differentials -/

section TriangularAndExtractedDiff

/-- Bridge between `TauCeti.strictLowerTriangular` and Mathlib's `Matrix.IsLowerTriangular` with
vanishing diagonal. -/
theorem mem_strictLowerTriangular_iff_isLowerTriangular_and_diag_eq_zero
    {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m] [LinearOrder m]
    {M : Matrix m m R} :
    M ∈ TauCeti.strictLowerTriangular R m ↔ M.IsLowerTriangular ∧ ∀ i, M i i = 0 := by
  rw [TauCeti.mem_strictLowerTriangular_iff]
  constructor
  · intro h
    exact ⟨fun i j hij ↦ h i j (le_of_lt hij), fun i ↦ h i i le_rfl⟩
  · rintro ⟨htri, hdiag⟩ i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact htri hlt
    · exact hdiag i

/-- Every matrix in `TauCeti.strictLowerTriangular` has trace zero. -/
theorem trace_eq_zero_of_mem_strictLowerTriangular
    {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m] [LinearOrder m]
    {A : Matrix m m R} (hA : A ∈ TauCeti.strictLowerTriangular R m) :
    A.trace = 0 := by
  rw [Matrix.trace]
  exact Finset.sum_eq_zero fun i _ ↦ (TauCeti.mem_strictLowerTriangular_iff.mp hA) i i le_rfl

/-- Every positive power of a lower-triangular matrix with zero diagonal has zero diagonal. -/
theorem pow_diag_eq_zero_of_isLowerTriangular_of_diag_eq_zero
    {m R : Type*} [Fintype m] [DecidableEq m] [LinearOrder m] [Semiring R]
    {A : Matrix m m R} (hA : A.IsLowerTriangular) (hAd : ∀ i, A i i = 0)
    {k : ℕ} (hk : 1 ≤ k) (i : m) :
    (A ^ k) i i = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ, Matrix.mul_apply_diag_of_isLowerTriangular (hA.pow r) hA, hAd i, mul_zero]

/-- If `P` is lower triangular and `P * Q = 1` over a commutative ring, then `Q` is also lower
triangular. -/
theorem isLowerTriangular_of_mul_eq_one {m R : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
    [CommRing R] {P Q : Matrix m m R} (hP : P.IsLowerTriangular) (hPQ : P * Q = 1) :
    Q.IsLowerTriangular := by
  let _ : Invertible P := Invertible.mk Q (mul_eq_one_comm.mp hPQ) hPQ
  have hQ : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  rw [← hQ]
  exact Matrix.blockTriangular_inv_of_blockTriangular hP

/-- Entrywise application of a derivation preserves `Matrix.IsLowerTriangular`. -/
lemma isLowerTriangular_map_derivation {k R m : Type*} [CommSemiring k] [CommSemiring R]
    [Algebra k R] [LT m] (d : Derivation k R R)
    {P : Matrix m m R} (hP : P.IsLowerTriangular) :
    (P.map d).IsLowerTriangular :=
  hP.map d

/-- Extracted differential invariant of order `k` associated to $(\Phi, A)$, defined by
$t_k(\Phi, A) = \mathrm{tr}(\Phi^{k-1} A)$. -/
def extractedDiff {n : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (Φ A : Matrix (Fin n) (Fin n) R) : R :=
  (Φ ^ (k - 1) * A).trace

/-- Definitional unfolding of `LieAlgebra.extractedDiff`. -/
lemma extractedDiff_def {n : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (Φ A : Matrix (Fin n) (Fin n) R) :
    extractedDiff k Φ A = (Φ ^ (k - 1) * A).trace := by
  unfold extractedDiff
  rfl

/-- At order `k = 1`, `extractedDiff 1 Φ A = A.trace`. -/
@[simp]
lemma extractedDiff_one {n : ℕ} {R : Type*} [Semiring R]
    (Φ A : Matrix (Fin n) (Fin n) R) :
    extractedDiff 1 Φ A = A.trace := by
  simp [extractedDiff_def]

/-- Extracted differential $t_k = \mathrm{tr}(\Phi_1^{k-1} A_1)$ of an affine loop connection. -/
def connExtractedDiff {n : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (conn : AffineLoopConnection n R) : R :=
  extractedDiff k conn.phi1 conn.A1

/-- Definitional unfolding of `LieAlgebra.connExtractedDiff`. -/
lemma connExtractedDiff_def {n : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (conn : AffineLoopConnection n R) :
    connExtractedDiff k conn = extractedDiff k conn.phi1 conn.A1 := by
  unfold connExtractedDiff
  rfl

/-- Conjugated extracted differential ${}_k t = \mathrm{tr}((\Phi_2^*)^{k-1} A_1)$ of an affine
loop connection. -/
def connConjExtractedDiff {n : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (conn : AffineLoopConnection n R) : R :=
  extractedDiff k conn.phi2Star conn.A1

/-- Definitional unfolding of `LieAlgebra.connConjExtractedDiff`. -/
lemma connConjExtractedDiff_def {n : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (conn : AffineLoopConnection n R) :
    connConjExtractedDiff k conn = extractedDiff k conn.phi2Star conn.A1 := by
  unfold connConjExtractedDiff
  rfl

private lemma conj_pow_of_mul_eq_one {n : ℕ} {R : Type*} [Ring R]
    {P Q Φ : Matrix (Fin n) (Fin n) R} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    ∀ m : ℕ, (P * Φ * Q) ^ m = P * Φ ^ m * Q
  | 0 => by simp [hPQ]
  | m + 1 => by
    rw [pow_succ, conj_pow_of_mul_eq_one hPQ hQP m, pow_succ]
    calc
      (P * Φ ^ m * Q) * (P * Φ * Q)
        = P * Φ ^ m * (Q * P) * Φ * Q := by simp only [Matrix.mul_assoc]
      _ = P * (Φ ^ m * Φ) * Q := by rw [hQP]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Adjoint conjugation invariance of `extractedDiff` under any invertible matrix
`P : GeneralLinearGroup (Fin n) R`. -/
theorem extractedDiff_conj_gl {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix.GeneralLinearGroup (Fin n) R)
    (k : ℕ) (Φ₁ A₁ : Matrix (Fin n) (Fin n) R) :
    extractedDiff k (P.1 * Φ₁ * (↑P⁻¹ : Matrix (Fin n) (Fin n) R))
      (P.1 * A₁ * (↑P⁻¹ : Matrix (Fin n) (Fin n) R)) = extractedDiff k Φ₁ A₁ := by
  rw [extractedDiff_def, extractedDiff_def, conj_pow_of_mul_eq_one P.mul_inv P.inv_mul]
  have hPinvP : (↑P⁻¹ : Matrix (Fin n) (Fin n) R) * P.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    (P.1 * Φ₁ ^ (k - 1) * (↑P⁻¹ : Matrix (Fin n) (Fin n) R) *
        (P.1 * A₁ * (↑P⁻¹ : Matrix (Fin n) (Fin n) R))).trace
      = (P.1 * (Φ₁ ^ (k - 1) * A₁) * (↑P⁻¹ : Matrix (Fin n) (Fin n) R)).trace := by
        congr 1
        calc
          P.1 * Φ₁ ^ (k - 1) * (↑P⁻¹ : Matrix (Fin n) (Fin n) R) *
              (P.1 * A₁ * (↑P⁻¹ : Matrix (Fin n) (Fin n) R))
            = P.1 * (Φ₁ ^ (k - 1) * ((↑P⁻¹ : Matrix (Fin n) (Fin n) R) * P.1) * A₁) *
                (↑P⁻¹ : Matrix (Fin n) (Fin n) R) := by
              simp only [Matrix.mul_assoc]
          _ = P.1 * (Φ₁ ^ (k - 1) * A₁) * (↑P⁻¹ : Matrix (Fin n) (Fin n) R) := by
              rw [hPinvP, Matrix.mul_one]
    _ = ((↑P⁻¹ : Matrix (Fin n) (Fin n) R) * (P.1 * (Φ₁ ^ (k - 1) * A₁))).trace :=
        Matrix.trace_mul_comm _ _
    _ = (Φ₁ ^ (k - 1) * A₁).trace := by
        rw [← Matrix.mul_assoc, hPinvP, one_mul]

/-- Gauge invariance of all extracted differentials `extractedDiff m` under lower-triangular
gauge transformations `P : SpecialLinearGroup (Fin n) R` when `Φ₁` is strictly lower
triangular (`Φ₁.IsLowerTriangular` with zero diagonal). -/
theorem extractedDiff_gaugeTransform_of_isLowerTriangular
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (d : Derivation k R R) (P : SpecialLinearGroup (Fin n) R)
    (hP : P.1.IsLowerTriangular)
    {Φ₁ : Matrix (Fin n) (Fin n) R} (hΦ : Φ₁.IsLowerTriangular) (hΦd : ∀ i, Φ₁ i i = 0)
    (m : ℕ) (A₁ : Matrix (Fin n) (Fin n) R) :
    extractedDiff m (P.1 * Φ₁ * (P⁻¹).1) (gaugeTransform d P A₁) =
      extractedDiff m Φ₁ A₁ := by
  have hPPinv : P.1 * (P⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, P.2, one_smul]
  have hPinvP : (P⁻¹).1 * P.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, P.2, one_smul]
  have hPinv : (P⁻¹).1.IsLowerTriangular := isLowerTriangular_of_mul_eq_one hP hPPinv
  rw [extractedDiff_def, extractedDiff_def, gaugeTransform_def,
    conj_pow_of_mul_eq_one hPPinv hPinvP, Matrix.mul_sub, Matrix.trace_sub]
  have hconj :
      (P.1 * Φ₁ ^ (m - 1) * (P⁻¹).1 * (P.1 * A₁ * (P⁻¹).1)).trace =
        (Φ₁ ^ (m - 1) * A₁).trace := by
    calc
      (P.1 * Φ₁ ^ (m - 1) * (P⁻¹).1 * (P.1 * A₁ * (P⁻¹).1)).trace
        = (P.1 * (Φ₁ ^ (m - 1) * A₁) * (P⁻¹).1).trace := by
          congr 1
          calc
            P.1 * Φ₁ ^ (m - 1) * (P⁻¹).1 * (P.1 * A₁ * (P⁻¹).1)
              = P.1 * (Φ₁ ^ (m - 1) * ((P⁻¹).1 * P.1) * A₁) * (P⁻¹).1 := by
                simp only [Matrix.mul_assoc]
            _ = P.1 * (Φ₁ ^ (m - 1) * A₁) * (P⁻¹).1 := by
                rw [hPinvP, Matrix.mul_one]
      _ = ((P⁻¹).1 * (P.1 * (Φ₁ ^ (m - 1) * A₁))).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Φ₁ ^ (m - 1) * A₁).trace := by
          rw [← Matrix.mul_assoc, hPinvP, one_mul]
  rw [hconj]
  rcases Nat.eq_zero_or_pos (m - 1) with hm0 | hmpos
  · have htr := trace_map_derivation_mul_inv d P
    have hone : (1 : Matrix (Fin n) (Fin n) R) * (P.1.map d * (P⁻¹).1) =
        P.1.map d * (P⁻¹).1 := one_mul _
    rw [hm0, pow_zero, Matrix.mul_one, hPPinv, hone, htr, sub_zero]
  · have hpow_tri : (Φ₁ ^ (m - 1)).IsLowerTriangular := hΦ.pow (m - 1)
    have hpow_diag : ∀ i, (Φ₁ ^ (m - 1)) i i = 0 :=
      pow_diag_eq_zero_of_isLowerTriangular_of_diag_eq_zero hΦ hΦd hmpos
    have hleft_tri : (P.1 * Φ₁ ^ (m - 1) * (P⁻¹).1).IsLowerTriangular :=
      (hP.mul hpow_tri).mul hPinv
    have hleft_diag : ∀ i, (P.1 * Φ₁ ^ (m - 1) * (P⁻¹).1) i i = 0 := fun i ↦ by
      rw [Matrix.mul_apply_diag_of_isLowerTriangular (hP.mul hpow_tri) hPinv,
        Matrix.mul_apply_diag_of_isLowerTriangular hP hpow_tri, hpow_diag i, mul_zero, zero_mul]
    have hright_tri : (P.1.map d * (P⁻¹).1).IsLowerTriangular :=
      (hP.map d).mul hPinv
    have hvan :
        (P.1 * Φ₁ ^ (m - 1) * (P⁻¹).1 * (P.1.map d * (P⁻¹).1)).trace = 0 := by
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply_diag_of_isLowerTriangular hleft_tri hright_tri,
        hleft_diag i, zero_mul]
    rw [hvan, sub_zero]

/-- For `m ≥ 2`, strictly lower-triangular `Φ₁`, and lower-triangular `B`, the extracted
differential `extractedDiff m Φ₁ (B.map d)` vanishes identically. -/
theorem extractedDiff_map_derivation_eq_zero
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
    (d : Derivation k R R)
    {Φ₁ : Matrix (Fin n) (Fin n) R} (hΦ : Φ₁.IsLowerTriangular) (hΦd : ∀ i, Φ₁ i i = 0)
    {B : Matrix (Fin n) (Fin n) R} (hB : B.IsLowerTriangular)
    {m : ℕ} (hm : 2 ≤ m) :
    extractedDiff m Φ₁ (B.map d) = 0 := by
  rw [extractedDiff_def, Matrix.trace]
  have hpow_tri : (Φ₁ ^ (m - 1)).IsLowerTriangular := hΦ.pow (m - 1)
  have hpow_diag : ∀ i, (Φ₁ ^ (m - 1)) i i = 0 :=
    pow_diag_eq_zero_of_isLowerTriangular_of_diag_eq_zero hΦ hΦd (by omega)
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply_diag_of_isLowerTriangular hpow_tri (hB.map d),
    hpow_diag i, zero_mul]

end TriangularAndExtractedDiff

/-! ### Section 3: Principal lower nilpotent matrices and commutator vanishing -/

section NilpotentCommutator

/-- A square matrix $\Phi \in M_n(R)$ is *principal lower nilpotent* if it is strictly lower
triangular (`Φ.IsLowerTriangular` with zero diagonal) and every immediate subdiagonal entry
$\Phi_{i+1, i}$ ($i + 1 < n$) is nonzero. -/
def IsPrincipalLowerNilpotent {n : ℕ} {R : Type*} [Zero R]
    (Φ : Matrix (Fin n) (Fin n) R) : Prop :=
  Φ.IsLowerTriangular ∧ (∀ i : Fin n, Φ i i = 0) ∧
    ∀ i : Fin n, (h : i.1 + 1 < n) → Φ ⟨i.1 + 1, h⟩ i ≠ 0

/-- Definitional unfolding of `LieAlgebra.IsPrincipalLowerNilpotent`. -/
lemma isPrincipalLowerNilpotent_iff {n : ℕ} {R : Type*} [Zero R]
    (Φ : Matrix (Fin n) (Fin n) R) :
    IsPrincipalLowerNilpotent Φ ↔
      Φ.IsLowerTriangular ∧ (∀ i : Fin n, Φ i i = 0) ∧
        ∀ i : Fin n, (h : i.1 + 1 < n) → Φ ⟨i.1 + 1, h⟩ i ≠ 0 :=
  Iff.rfl

/-- Over any nontrivial semiring `R`, `Matrix.principalNilpotentSubdiag R n` is principal lower
nilpotent. -/
theorem isPrincipalLowerNilpotent_principalNilpotentSubdiag
    (R : Type*) [Semiring R] [Nontrivial R] (n : ℕ) :
    IsPrincipalLowerNilpotent (PaperLib.Matrix.principalNilpotentSubdiag R n) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hne : i.1 ≠ j.1 + 1 := by
      have : i.1 < j.1 := hij
      omega
    simp [PaperLib.Matrix.principalNilpotentSubdiag_apply, hne]
  · simp [PaperLib.Matrix.principalNilpotentSubdiag_apply]
  · simp [PaperLib.Matrix.principalNilpotentSubdiag_apply]

/-- Commutator rigidity against principal lower nilpotent elements: over a ring without zero
divisors, if $\Phi$ is principal lower nilpotent, $A$ is strictly lower triangular (so
$A^{\mathsf T}$ is strictly upper triangular), and $[\Phi, A^{\mathsf T}]$ is strictly lower
triangular, then $A = 0$. -/
theorem eq_zero_of_isPrincipalLowerNilpotent_comm_transpose
    {n : ℕ} {R : Type*} [Ring R] [NoZeroDivisors R]
    {Φ A : Matrix (Fin n) (Fin n) R}
    (hΦ : IsPrincipalLowerNilpotent Φ)
    (hA : A.IsLowerTriangular) (hAd : ∀ i, A i i = 0)
    (hcomm : ⁅Φ, Aᵀ⁆.IsLowerTriangular) (hcommd : ∀ i, ⁅Φ, Aᵀ⁆ i i = 0) :
    A = 0 := by
  have hΦstrict : ∀ i j : Fin n, i ≤ j → Φ i j = 0 := fun i j hij ↦ by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact hΦ.1 hlt
    · exact hΦ.2.1 i
  have hAstrict : ∀ i j : Fin n, i ≤ j → A i j = 0 := fun i j hij ↦ by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact hA hlt
    · exact hAd i
  have hCstrict : ∀ i j : Fin n, i ≤ j → ⁅Φ, Aᵀ⁆ i j = 0 := fun i j hij ↦ by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact hcomm hlt
    · exact hcommd i
  suffices h : ∀ (w : ℕ) (i j : Fin n),
      n * (n - (i.1 - j.1)) + (n - 1 - i.1) = w → A i j = 0 by
    refine Matrix.ext fun i j ↦ ?_
    exact h _ i j rfl
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro i j hw
    by_cases hij : i ≤ j
    · exact hAstrict i j hij
    · have hji : j.1 < i.1 := not_le.mp hij
      have hj1 : j.1 + 1 < n := by omega
      let r : Fin n := ⟨j.1 + 1, hj1⟩
      have hri : r ≤ i := Fin.le_def.mpr (by dsimp [r]; omega)
      have h0 : ⁅Φ, Aᵀ⁆ r i = 0 := hCstrict r i hri
      rw [Ring.lie_def, Matrix.sub_apply, sub_eq_zero, Matrix.mul_apply, Matrix.mul_apply] at h0
      have hleft : ∑ k : Fin n, Φ r k * Aᵀ k i = Φ r j * A i j := by
        rw [Finset.sum_eq_single j]
        · rfl
        · intro k _ hkj
          by_cases hrk : r ≤ k
          · rw [hΦstrict r k hrk, zero_mul]
          · have hlt : k.1 < j.1 := by
              have : k.1 < r.1 := not_le.mp hrk
              dsimp [r] at this
              have : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
              omega
            have hwlt : n * (n - (i.1 - k.1)) + (n - 1 - i.1) < w := by
              have hdiff : n - (i.1 - k.1) + 1 ≤ n - (i.1 - j.1) := by omega
              have hbound : n - 1 - i.1 < n := by omega
              nlinarith
            rw [Matrix.transpose_apply, ih _ hwlt i k rfl, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hright : ∑ k : Fin n, Aᵀ r k * Φ k i = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hki : k ≤ i
        · rw [hΦstrict k i hki, mul_zero]
        · have hik : i.1 < k.1 := not_le.mp hki
          have hwlt : n * (n - (k.1 - r.1)) + (n - 1 - k.1) < w := by
            by_cases hstep : k.1 = i.1 + 1
            · have heq1 : n - (k.1 - r.1) = n - (i.1 - j.1) := by dsimp [r]; omega
              have hlt2 : n - 1 - k.1 < n - 1 - i.1 := by omega
              nlinarith
            · have hlt1 : n - (k.1 - r.1) + 1 ≤ n - (i.1 - j.1) := by dsimp [r]; omega
              have hbound : n - 1 - k.1 < n := by omega
              nlinarith
          rw [Matrix.transpose_apply, ih _ hwlt k r rfl, zero_mul]
      rw [hleft, hright] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hΦ.2.2 j hj1)

end NilpotentCommutator

/-! ### Section 4: Non-commutative covariant derivative parabolic curvature identity -/

section ParabolicCurvature

private lemma pow_succ_comm_eq {E : Type*} [Ring E] (nabla nablaBar : E) (k : ℕ) :
    ⁅nabla ^ (k + 1), nablaBar⁆ =
      nabla * ⁅nabla ^ k, nablaBar⁆ + ⁅nabla, nablaBar⁆ * nabla ^ k := by
  simp only [Ring.lie_def, pow_succ', mul_sub, sub_mul, mul_assoc]
  abel

/-- If `⁅nabla, nablaBar⁆` annihilates `nabla ^ i • s` for all `i < m`, then
`⁅nabla ^ k, nablaBar⁆` annihilates `s` for every `k ≤ m`. -/
theorem pow_comm_of_comm_pow_smul_eq_zero
    {E M : Type*} [Ring E] [AddCommGroup M] [Module E M]
    (nabla nablaBar : E) (s : M) (m : ℕ)
    (hvan : ∀ i < m, ⁅nabla, nablaBar⁆ • ((nabla ^ i) • s) = 0) :
    ∀ {k : ℕ}, k ≤ m → ⁅nabla ^ k, nablaBar⁆ • s = 0
  | 0, _ => by simp [Ring.lie_def]
  | k + 1, hk => by
    rw [pow_succ_comm_eq, add_smul, mul_smul, mul_smul,
      pow_comm_of_comm_pow_smul_eq_zero nabla nablaBar s m hvan (by omega),
      smul_zero, zero_add, hvan k (by omega)]

/-- Parabolic curvature extraction formula: if `⁅nabla, nablaBar⁆` annihilates `nabla ^ i • s`
for all `i < m`, then `⁅nabla ^ (m + 1), nablaBar⁆ • s = ⁅nabla, nablaBar⁆ • ((nabla ^ m) • s)`.
-/
theorem pow_succ_comm_smul_eq_comm_pow_smul
    {E M : Type*} [Ring E] [AddCommGroup M] [Module E M]
    (nabla nablaBar : E) (s : M) (m : ℕ)
    (hvan : ∀ i < m, ⁅nabla, nablaBar⁆ • ((nabla ^ i) • s) = 0) :
    ⁅nabla ^ (m + 1), nablaBar⁆ • s = ⁅nabla, nablaBar⁆ • ((nabla ^ m) • s) := by
  rw [pow_succ_comm_eq, add_smul, mul_smul, mul_smul,
    pow_comm_of_comm_pow_smul_eq_zero nabla nablaBar s m hvan le_rfl,
    smul_zero, zero_add]

/-- Endomorphism specialization of `pow_succ_comm_smul_eq_comm_pow_smul` for `k`-linear
covariant derivative operators `nabla nablaBar : Module.End k M`. -/
theorem end_pow_succ_comm_apply_eq
    {k M : Type*} [Semiring k] [AddCommGroup M] [Module k M]
    (nabla nablaBar : Module.End k M) (s : M) (m : ℕ)
    (hvan : ∀ i < m, (nabla * nablaBar - nablaBar * nabla) ((nabla ^ i) s) = 0) :
    (nabla ^ (m + 1) * nablaBar - nablaBar * nabla ^ (m + 1)) s =
      (nabla * nablaBar - nablaBar * nabla) ((nabla ^ m) s) :=
  pow_succ_comm_smul_eq_comm_pow_smul nabla nablaBar s m hvan

end ParabolicCurvature

/-! ### Section 5: Periodic spectral shift matrices and `2 × 2` symmetric Toda gauge -/

section CyclicShiftAndSymmetricGauge

/-- Cyclic subdiagonal permutation matrix $T \in M_n(R)$ with $T_{i, j} = 1$ when
$i \equiv j + 1 \pmod n$ and $0$ otherwise. -/
def cyclicShiftMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ if i.1 = (j.1 + 1) % n then 1 else 0

/-- Definitional unfolding of `LieAlgebra.cyclicShiftMatrix`. -/
lemma cyclicShiftMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    cyclicShiftMatrix R n = fun i j ↦ if i.1 = (j.1 + 1) % n then 1 else 0 := by
  unfold cyclicShiftMatrix
  rfl

/-- Entrywise evaluation of `LieAlgebra.cyclicShiftMatrix`. -/
@[simp, grind =]
lemma cyclicShiftMatrix_apply (R : Type*) [Semiring R] (n : ℕ) (i j : Fin n) :
    cyclicShiftMatrix R n i j = if i.1 = (j.1 + 1) % n then 1 else 0 := by
  rw [cyclicShiftMatrix_def]

/-- Spectral cyclic shift matrix $T(\lambda) \in M_n(R[\lambda, \lambda^{-1}])$ having $1$ on the
first subdiagonal, $\lambda = T_1$ in the top-right corner $(0, n-1)$, and $0$ elsewhere. -/
noncomputable def spectralCyclicShift (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R) :=
  fun i j ↦
    if i.1 = j.1 + 1 then 1
    else if i.1 = 0 ∧ j.1 + 1 = n then LaurentPolynomial.T 1
    else 0

/-- Definitional unfolding of `LieAlgebra.spectralCyclicShift`. -/
lemma spectralCyclicShift_def (R : Type*) [CommRing R] (n : ℕ) :
    spectralCyclicShift R n =
      fun i j ↦
        if i.1 = j.1 + 1 then 1
        else if i.1 = 0 ∧ j.1 + 1 = n then LaurentPolynomial.T 1
        else 0 := by
  unfold spectralCyclicShift
  rfl

/-- Entrywise evaluation of `LieAlgebra.spectralCyclicShift`. -/
@[simp, grind =]
lemma spectralCyclicShift_apply (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) :
    spectralCyclicShift R n i j =
      if i.1 = j.1 + 1 then 1
      else if i.1 = 0 ∧ j.1 + 1 = n then LaurentPolynomial.T 1
      else 0 := by
  rw [spectralCyclicShift_def]

/-- In dimension `m + 1`, `spectralCyclicShift R (m + 1)` coincides with the parabolic companion
matrix `Matrix.parabolicCompanion` of `(0, ..., 0, λ)`. -/
theorem spectralCyclicShift_eq_parabolicCompanion (R : Type*) [CommRing R] (m : ℕ) :
    spectralCyclicShift R (m + 1) =
      Matrix.parabolicCompanion
        (fun i : Fin (m + 1) ↦ if i = Fin.last m then LaurentPolynomial.T 1 else 0) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [spectralCyclicShift_apply, Matrix.parabolicCompanion_apply]
  by_cases hj : j.1 + 1 < m + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    by_cases hij : i.1 = j.1 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    · have hfalse : ¬ (i.1 = 0 ∧ j.1 + 1 = m + 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    have hj_last : j.1 = m := by omega
    have h1 : i.1 ≠ j.1 + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases hi0 : i.1 = 0
    · have hj1 : j.1 + 1 = m + 1 := by omega
      have hrev : i.rev = Fin.last m := by
        simp [Fin.ext_iff, Fin.val_rev, Fin.val_last, hi0]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi0, hj1⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hrev h)]
    · have h2 : ¬ (i.1 = 0 ∧ j.1 + 1 = m + 1) := fun h ↦ hi0 h.1
      have hrev : i.rev ≠ Fin.last m := by
        simp [Fin.ext_iff, Fin.val_rev, Fin.val_last]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hrev)]

/-- Characteristic polynomial $\chi_{T(\lambda)}(X) = X^{m+1} - \lambda$ of the spectral cyclic
shift matrix in dimension `m + 1`. -/
theorem charpoly_spectralCyclicShift (R : Type*) [CommRing R] (m : ℕ) :
    (spectralCyclicShift R (m + 1)).charpoly =
      Polynomial.X ^ (m + 1) - Polynomial.C (LaurentPolynomial.T 1) := by
  rw [spectralCyclicShift_eq_parabolicCompanion, Matrix.charpoly_parabolicCompanion]
  congr 1
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro i _ hi
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), map_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Determinant $\det T(\lambda) = (-1)^m \lambda$ of the spectral cyclic shift matrix in
dimension `m + 1`. -/
theorem det_spectralCyclicShift (R : Type*) [CommRing R] (m : ℕ) :
    (spectralCyclicShift R (m + 1)).det =
      (-1 : LaurentPolynomial R) ^ m * LaurentPolynomial.T 1 := by
  rw [spectralCyclicShift_eq_parabolicCompanion, Matrix.det_parabolicCompanion]
  simp

private lemma spectralCyclicShift_pow_apply (R : Type*) [CommRing R] (m : ℕ) :
    ∀ {k : ℕ}, k ≤ m + 1 → ∀ (i j : Fin (m + 1)),
      ((spectralCyclicShift R (m + 1)) ^ k) i j =
        if i.1 = j.1 + k then 1
        else if i.1 + (m + 1) = j.1 + k then LaurentPolynomial.T 1
        else 0
  | 0, _, i, j => by
    simp only [pow_zero, Nat.add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      have hne2 : i.1 + (m + 1) ≠ j.1 := by omega
      simp [Matrix.one_apply_ne hij, hne, hne2]
  | k + 1, hk, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    by_cases hj : j.1 + 1 < m + 1
    · let l : Fin (m + 1) := ⟨j.1 + 1, hj⟩
      rw [Finset.sum_eq_single l]
      · rw [spectralCyclicShift_pow_apply R m (by omega) i l, spectralCyclicShift_apply]
        have hl1 : l.1 = j.1 + 1 := rfl
        rw [hl1]
        split_ifs <;> first | exact mul_one _ | omega
      · intro s _ hsl
        have hsne : s.1 ≠ j.1 + 1 := fun h ↦ hsl (Fin.ext h)
        have hfalse : ¬ (s.1 = 0 ∧ j.1 + 1 = m + 1) := by omega
        have hzero : spectralCyclicShift R (m + 1) s j = 0 := by
          rw [spectralCyclicShift_apply]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse)]
        rw [hzero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hjm : j.1 = m := by omega
      rw [Finset.sum_eq_single 0]
      · rw [spectralCyclicShift_pow_apply R m (by omega) i 0, spectralCyclicShift_apply]
        simp only [Fin.val_zero, zero_add]
        have hR :
            (if (0 : ℕ) = j.1 + 1 then (1 : LaurentPolynomial R)
             else if True ∧ j.1 + 1 = m + 1 then LaurentPolynomial.T 1 else 0) =
            LaurentPolynomial.T 1 := by
          rw [ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨trivial, by omega⟩ h)]
        rw [hR]
        by_cases hik : i.1 = k
        · have h1 : i.1 ≠ j.1 + (k + 1) := by omega
          have h2 : i.1 + (m + 1) = j.1 + (k + 1) := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), one_mul]
        · have h1 : i.1 + (m + 1) ≠ k := by omega
          have h2 : i.1 ≠ j.1 + (k + 1) := by omega
          have h3 : i.1 + (m + 1) ≠ j.1 + (k + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h3), zero_mul]
      · intro s _ hs0
        have hsne0 : s.1 ≠ 0 := fun h ↦ hs0 (Fin.ext h)
        have hsne1 : s.1 ≠ j.1 + 1 := by omega
        have hfalse : ¬ (s.1 = 0 ∧ j.1 + 1 = m + 1) := fun h ↦ hsne0 h.1
        have hzero : spectralCyclicShift R (m + 1) s j = 0 := by
          rw [spectralCyclicShift_apply]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsne1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse)]
        rw [hzero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Periodicity identity $T(\lambda)^{m+1} = \lambda I_{m+1}$ for the spectral cyclic shift
matrix in dimension `m + 1`. -/
theorem spectralCyclicShift_pow_eq_smul_one (R : Type*) [CommRing R] (m : ℕ) :
    (spectralCyclicShift R (m + 1)) ^ (m + 1) =
      (LaurentPolynomial.T 1 : LaurentPolynomial R) •
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (LaurentPolynomial R)) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [spectralCyclicShift_pow_apply R m le_rfl i j]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have h1 : i.1 ≠ j.1 + (m + 1) := by omega
    have h2 : i.1 + (m + 1) ≠ j.1 + (m + 1) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-- Diagonal-shift intertwining law
$\mathrm{diag}(a) T = T \, \mathrm{diag}(j \mapsto a_{(j+1) \bmod (m+1)})$. -/
theorem diagonal_mul_cyclicShiftMatrix {R : Type*} [Semiring R] (m : ℕ)
    (a : Fin (m + 1) → R) :
    Matrix.diagonal a * cyclicShiftMatrix R (m + 1) =
      cyclicShiftMatrix R (m + 1) *
        Matrix.diagonal (fun j : Fin (m + 1) ↦
          a ⟨(j.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, cyclicShiftMatrix_apply]
  split_ifs with h
  · simp only [mul_one, one_mul]
    congr 1
    exact Fin.ext h
  · simp

/-- Spectral diagonal-shift intertwining law
$\mathrm{diag}(a) T(\lambda) = T(\lambda) \, \mathrm{diag}(j \mapsto a_{(j+1) \bmod (m+1)})$. -/
theorem diagonal_mul_spectralCyclicShift {R : Type*} [CommRing R] (m : ℕ)
    (a : Fin (m + 1) → R) :
    Matrix.diagonal (LaurentPolynomial.C ∘ a) * spectralCyclicShift R (m + 1) =
      spectralCyclicShift R (m + 1) *
        Matrix.diagonal (fun j : Fin (m + 1) ↦
          LaurentPolynomial.C (a ⟨(j.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, spectralCyclicShift_apply,
    Function.comp_apply]
  split_ifs with h1 h2
  · have hmod : (j.1 + 1) % (m + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hid : i = ⟨(j.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hid, mul_comm]
  · have hi0 : i = 0 := Fin.ext h2.1
    have hjmod : (⟨(j.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 := by
      ext; dsimp; rw [h2.2, Nat.mod_self]
    rw [hi0, hjmod, mul_comm]
  · simp

/-- Symmetric `2 × 2` Higgs matrix $\Phi_1(a_2) = \begin{pmatrix} 0 & a_2 \\ 1 & 0 \end{pmatrix}$.
-/
def symmGaugeHiggsOne {R : Type*} [Ring R] (a₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, a₂; 1, 0]

/-- Definitional unfolding of `LieAlgebra.symmGaugeHiggsOne`. -/
lemma symmGaugeHiggsOne_def {R : Type*} [Ring R] (a₂ : R) :
    symmGaugeHiggsOne a₂ = !![0, a₂; 1, 0] := by
  unfold symmGaugeHiggsOne
  rfl

/-- Entrywise evaluation of `LieAlgebra.symmGaugeHiggsOne`. -/
@[simp, grind =]
lemma symmGaugeHiggsOne_apply {R : Type*} [Ring R] (a₂ : R) (i j : Fin 2) :
    symmGaugeHiggsOne a₂ i j = (!![0, a₂; 1, 0] : Matrix (Fin 2) (Fin 2) R) i j := by
  rw [symmGaugeHiggsOne_def]

/-- Adjoint symmetric `2 × 2` Higgs matrix
$\Phi_1^*(a_2^*) = \begin{pmatrix} 0 & 1 \\ a_2^* & 0 \end{pmatrix}$. -/
def symmGaugeHiggsOneAdj {R : Type*} [Ring R] (a₂Star : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; a₂Star, 0]

/-- Definitional unfolding of `LieAlgebra.symmGaugeHiggsOneAdj`. -/
lemma symmGaugeHiggsOneAdj_def {R : Type*} [Ring R] (a₂Star : R) :
    symmGaugeHiggsOneAdj a₂Star = !![0, 1; a₂Star, 0] := by
  unfold symmGaugeHiggsOneAdj
  rfl

/-- Entrywise evaluation of `LieAlgebra.symmGaugeHiggsOneAdj`. -/
@[simp, grind =]
lemma symmGaugeHiggsOneAdj_apply {R : Type*} [Ring R] (a₂Star : R) (i j : Fin 2) :
    symmGaugeHiggsOneAdj a₂Star i j = (!![0, 1; a₂Star, 0] : Matrix (Fin 2) (Fin 2) R) i j := by
  rw [symmGaugeHiggsOneAdj_def]

/-- Diagonal `2 × 2` symmetric gauge connection matrix
$A(u) = \begin{pmatrix} u & 0 \\ 0 & -u \end{pmatrix}$. -/
def symmGaugeConn {R : Type*} [Ring R] (u : R) : Matrix (Fin 2) (Fin 2) R :=
  !![u, 0; 0, -u]

/-- Definitional unfolding of `LieAlgebra.symmGaugeConn`. -/
lemma symmGaugeConn_def {R : Type*} [Ring R] (u : R) :
    symmGaugeConn u = !![u, 0; 0, -u] := by
  unfold symmGaugeConn
  rfl

/-- Entrywise evaluation of `LieAlgebra.symmGaugeConn`. -/
@[simp, grind =]
lemma symmGaugeConn_apply {R : Type*} [Ring R] (u : R) (i j : Fin 2) :
    symmGaugeConn u i j = (!![u, 0; 0, -u] : Matrix (Fin 2) (Fin 2) R) i j := by
  rw [symmGaugeConn_def]

/-- Zero-curvature diagonal bracket identity for the `2 × 2` symmetric Toda gauge:
$d_1 A(u_2) - d_2 A(u_1) + [A(u_1), A(u_2)] + [\Phi_1(a_2), \Phi_1^*(a_2^*)]$ is diagonal with
entries $\pm(d_1 u_2 - d_2 u_1 + a_2 a_2^* - 1)$. -/
theorem symmGauge_curvature_bracket
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (d₁ d₂ : Derivation k R R) (u₁ u₂ a₂ a₂Star : R) :
    (symmGaugeConn u₂).map d₁ - (symmGaugeConn u₁).map d₂ +
      ⁅symmGaugeConn u₁, symmGaugeConn u₂⁆ +
      ⁅symmGaugeHiggsOne a₂, symmGaugeHiggsOneAdj a₂Star⁆ =
    !![d₁ u₂ - d₂ u₁ + (a₂ * a₂Star - 1), 0;
       0, -(d₁ u₂ - d₂ u₁ + (a₂ * a₂Star - 1))] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Holomorphic Higgs compatibility bracket in the `2 × 2` symmetric Toda gauge:
$d_2 \Phi_1(a_2) + [A(u_2), \Phi_1(a_2)] = \begin{pmatrix} 0 & d_2 a_2 + 2 u_2 a_2 \\ -2 u_2 & 0
\end{pmatrix}$. -/
theorem symmGauge_higgs_bracket
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (d₂ : Derivation k R R) (u₂ a₂ : R) :
    (symmGaugeHiggsOne a₂).map d₂ +
      ⁅symmGaugeConn u₂, symmGaugeHiggsOne a₂⁆ =
    !![0, d₂ a₂ + 2 * u₂ * a₂; -2 * u₂, 0] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end CyclicShiftAndSymmetricGauge

/-! ### Section 6: Positive and negative non-vacuity witnesses -/

section Witnesses

/-- Positive non-vacuity witness: over any nontrivial ring `R`,
`Matrix.principalNilpotentSubdiag R 3` is principal lower nilpotent and nonzero. -/
theorem exists_isPrincipalLowerNilpotent_three (R : Type*) [Ring R] [Nontrivial R] :
    ∃ Φ : Matrix (Fin 3) (Fin 3) R, IsPrincipalLowerNilpotent Φ ∧ Φ ≠ 0 := by
  refine ⟨PaperLib.Matrix.principalNilpotentSubdiag R 3,
    isPrincipalLowerNilpotent_principalNilpotentSubdiag R 3, fun h ↦ ?_⟩
  have h10 := congr_fun (congr_fun h 1) 0
  simp [PaperLib.Matrix.principalNilpotentSubdiag_apply] at h10

/-- Negative non-vacuity witness: over any ring `R`, the zero matrix in $M_3(R)$ is not
principal lower nilpotent. -/
theorem exists_not_isPrincipalLowerNilpotent_three (R : Type*) [Ring R] :
    ∃ Φ : Matrix (Fin 3) (Fin 3) R, ¬ IsPrincipalLowerNilpotent Φ := by
  refine ⟨0, fun h ↦ ?_⟩
  exact h.2.2 0 (by decide) rfl

/-- Separation witness: over any nontrivial commutative ring `R`, the identity matrix in
$M_2(R)$ is lower triangular (`Matrix.IsLowerTriangular 1`) but does not lie in
`TauCeti.strictLowerTriangular R (Fin 2)`. -/
theorem exists_isLowerTriangular_not_mem_strictLowerTriangular
    (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ M : Matrix (Fin 2) (Fin 2) R,
      M.IsLowerTriangular ∧ M ∉ TauCeti.strictLowerTriangular R (Fin 2) := by
  refine ⟨1, Matrix.blockTriangular_one, fun h ↦ ?_⟩
  have h00 := (TauCeti.mem_strictLowerTriangular_iff.mp h) 0 0 le_rfl
  simp at h00

/-- Negative witness: over any nontrivial ring `R`, the strictly upper-triangular matrix unit
`!![0, 1; 0, 0]` fails `Matrix.IsLowerTriangular`. -/
theorem exists_not_isLowerTriangular_two (R : Type*) [Ring R] [Nontrivial R] :
    ∃ M : Matrix (Fin 2) (Fin 2) R, ¬ M.IsLowerTriangular := by
  refine ⟨!![0, 1; 0, 0], fun h ↦ ?_⟩
  have h01 := h (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  simp at h01

/-- Positive witness for six-component traceless affine loop connections in rank `2`: over `ℤ`,
there exists `conn : AffineLoopConnection 2 ℤ` with nonzero Higgs and connection components such
that both `(laurentConnOne conn).trace = 0` and `(laurentConnTwo conn).trace = 0`. -/
theorem exists_affineLoopConnection_traceless_two :
    ∃ conn : AffineLoopConnection 2 ℤ,
      conn.phi1 ≠ 0 ∧ conn.A1 ≠ 0 ∧
        (laurentConnOne conn).trace = 0 ∧ (laurentConnTwo conn).trace = 0 := by
  let conn : AffineLoopConnection 2 ℤ :=
    { phi1 := symmGaugeHiggsOne 2
      phi2 := symmGaugeHiggsOne 5
      phi1Star := symmGaugeHiggsOneAdj 2
      phi2Star := symmGaugeHiggsOneAdj 5
      A1 := symmGaugeConn 1
      A2 := symmGaugeConn (-1) }
  refine ⟨conn, ?_, ?_, ?_, ?_⟩
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [conn] at h10
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [conn] at h00
  · refine trace_laurentConnOne_eq_zero conn ?_ ?_ ?_ <;>
      simp [conn, Matrix.trace, Fin.sum_univ_two]
  · refine trace_laurentConnTwo_eq_zero conn ?_ ?_ ?_ <;>
      simp [conn, Matrix.trace, Fin.sum_univ_two]

/-- Negative witness for loop flatness: in rank `2` over `ℤ`, taking $\Phi_1 = E_{1, 0}$,
$\Phi_1^* = E_{0, 1}$, and $\Phi_2 = \Phi_2^* = A_1 = A_2 = 0$ yields a non-vanishing Higgs
commutator $[\Phi_1, \Phi_1^*] \neq 0$ and therefore non-vanishing loop curvature
`laurentCurvature 0 0 conn ≠ 0`. -/
theorem exists_affineLoopConnection_laurentCurvature_ne_zero :
    ∃ conn : AffineLoopConnection 2 ℤ,
      conn.phi1 ≠ 0 ∧ conn.phi1Star ≠ 0 ∧ conn.phi2 = 0 ∧ conn.phi2Star = 0 ∧
        ⁅conn.phi1, conn.phi1Star⁆ ≠ 0 ∧
        laurentCurvature (0 : Derivation ℤ ℤ ℤ) 0 conn ≠ 0 := by
  let conn : AffineLoopConnection 2 ℤ :=
    { phi1 := !![0, 0; 1, 0]
      phi2 := 0
      phi1Star := !![0, 1; 0, 0]
      phi2Star := 0
      A1 := 0
      A2 := 0 }
  have hcomm : ⁅conn.phi1, conn.phi1Star⁆ ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [conn, Ring.lie_def] at h00
  refine ⟨conn, ?_, ?_, rfl, rfl, hcomm, ?_⟩
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [conn] at h10
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [conn] at h01
  · intro hflat
    have hmodes := (laurentCurvature_eq_zero_of_phi2_eq_zero_iff (0 : Derivation ℤ ℤ ℤ) 0
      conn rfl rfl).mp hflat
    have h0 : ⁅conn.phi1, conn.phi1Star⁆ = 0 := by
      have hmid := hmodes.2.1
      have hmap0 : (0 : Matrix (Fin 2) (Fin 2) ℤ).map (0 : Derivation ℤ ℤ ℤ) = 0 := by
        refine Matrix.ext fun i j ↦ ?_
        simp
      simpa [conn, hmap0, Ring.lie_def] using hmid
    exact hcomm h0

end Witnesses

end LieAlgebra
