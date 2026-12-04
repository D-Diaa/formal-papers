/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.ParametricLinear
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Piecewise
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Anti-Stabilizing CARE Solutions, Chang Decoupling, and Smooth Parameter Dependence

This module develops the anti-stabilizing continuous-time algebraic Riccati equation (CARE)
theory, spectral disjointness and Chang block-diagonalization of the Hamiltonian block matrix,
time-varying Chang decoupling for differential Riccati trajectories, and $C^1$ smooth parameter
dependence of the stabilizing and anti-stabilizing CARE solutions over $\mathbb{R}$:

1. **Anti-stabilizing CARE, negation duality, and existence/uniqueness**:
   - `Matrix.IsAntiStabilizingCARE` (with `_def` and `@[simp, grind =] _iff` APIs) characterizing
     symmetric CARE solutions $P_b$ whose closed-loop matrix $A - B R^{-1} B^\top P_b$ has
     Hurwitz-stable negation.
   - Exact negation duality `Matrix.isAntiStabilizingCARE_iff_isStabilizingCARE_neg` relating
     `IsAntiStabilizingCARE A B R Q P` to `IsStabilizingCARE (-A) (-B) R Q (-P)`, yielding
     uniqueness (`Matrix.eq_of_isAntiStabilizingCARE`), Kleinman–Newton existence/uniqueness
     (`Matrix.existsUnique_isAntiStabilizingCARE_of_isContinuousStabilizable`), strict negative
     definiteness under observability
     (`Matrix.existsUnique_negDef_isContinuousARE_of_isObservable`), and `CFC.sqrt Q` observable
     existence/uniqueness theorems
     (`Matrix.existsUnique_posDef_isContinuousARE_of_isObservable_sqrt`,
     `Matrix.existsUnique_negDef_isContinuousARE_of_isObservable_sqrt`).
2. **Spectral disjointness, Chang block similarity, and Hamiltonian hyperbolicity**:
   - Semidefiniteness of stabilizing (`Matrix.posSemidef_of_isStabilizingCARE`) and
     anti-stabilizing (`Matrix.negSemidef_of_isAntiStabilizingCARE`) CARE solutions when
     $Q \succeq 0$ and $R \succ 0$.
   - Invertibility (`Matrix.isUnit_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE`) and strict
     positive definiteness (`Matrix.posDef_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE`) of
     the spectral gap $P_a - P_b$.
   - The Chang similarity matrices `Matrix.changBlockMatrix` and `Matrix.changInvMatrix`, inverse
     identities (`Matrix.changBlockMatrix_mul_changInvMatrix`,
     `Matrix.changInvMatrix_mul_changBlockMatrix`, `Matrix.isUnit_changBlockMatrix`,
     `Matrix.inv_changBlockMatrix`), block-diagonalization of the LQR Hamiltonian block matrix
     (`Matrix.hamiltonianFromBlocks_mul_changBlockMatrix`), and Hamiltonian spectral hyperbolicity
     (`Matrix.re_ne_zero_of_hamiltonianFromBlocks_eigenvector`,
     `Matrix.isUnit_hamiltonianFromBlocks_of_isControllable`).
3. **Time-varying Chang decoupling and $C^1$ smoothness of $P_a(\tau), P_b(\tau)$**:
   - `Matrix.IsDifferentialRiccatiSolOn` and `Matrix.chang_decoupling_iff` showing that the
     time-varying Chang transformation decouples the $\varepsilon$-Hamiltonian ODE on any subset
     $S \subseteq \mathbb{R}$ into independent $\varepsilon$-closed-loop ODEs along differential
     Riccati solutions.
   - `Matrix.contDiffOn_stabilizingCARE` and `Matrix.contDiffOn_antiStabilizingCARE` establishing
     `ContDiffOn ℝ 1` regularity on $[0, 1]$ via $C^1$ affine-tail extension off $[0, 1]$ and the
     implicit function theorem.
4. **Concrete `Fin 2` witnesses**:
   - Positive `Fin 2` algebraic, time-varying $C^1$, and Chang-decoupling witnesses, together with
     an uncontrollable/unobservable `Fin 2` sharpness counterexample with invertible Hamiltonian
     matrix possessing a purely imaginary eigenvalue.

## Main declarations

- `Matrix.IsAntiStabilizingCARE`, `Matrix.isAntiStabilizingCARE_def`,
  `Matrix.isAntiStabilizingCARE_iff`, `Matrix.isContinuousARE_neg_iff`,
  `Matrix.isAntiStabilizingCARE_iff_isStabilizingCARE_neg`, `Matrix.eq_of_isAntiStabilizingCARE`,
  `Matrix.isContinuousStabilizable_neg_right_iff`,
  `Matrix.isContinuousDetectable_neg_right_iff`,
  `Matrix.existsUnique_isAntiStabilizingCARE_of_isContinuousStabilizable`,
  `Matrix.existsUnique_negDef_isContinuousARE_of_isObservable`,
  `Matrix.existsUnique_posDef_isContinuousARE_of_isObservable_sqrt`,
  `Matrix.existsUnique_negDef_isContinuousARE_of_isObservable_sqrt`.
- `Matrix.posSemidef_of_isStabilizingCARE`, `Matrix.negSemidef_of_isAntiStabilizingCARE`,
  `Matrix.isUnit_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE`,
  `Matrix.posDef_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE`, `Matrix.changBlockMatrix`,
  `Matrix.changBlockMatrix_def`, `Matrix.changInvMatrix`, `Matrix.changInvMatrix_def`,
  `Matrix.changBlockMatrix_mul_changInvMatrix`, `Matrix.changInvMatrix_mul_changBlockMatrix`,
  `Matrix.isUnit_changBlockMatrix`, `Matrix.inv_changBlockMatrix`,
  `Matrix.hamiltonianFromBlocks_mul_changBlockMatrix`,
  `Matrix.re_ne_zero_of_hamiltonianFromBlocks_eigenvector_of_care`,
  `Matrix.re_ne_zero_of_hamiltonianFromBlocks_eigenvector`,
  `Matrix.isUnit_hamiltonianFromBlocks_of_isControllable`.
- `Matrix.IsDifferentialRiccatiSolOn`, `Matrix.isDifferentialRiccatiSolOn_def`,
  `Matrix.isDifferentialRiccatiSolOn_iff`,
  `Matrix.isDifferentialRiccatiSolOn_iff_exists_hasDerivWithinAt`, `Matrix.chang_decoupling_iff`,
  `Matrix.contDiffOn_matrix_iff_entries`, `Matrix.contDiffOn_stabilizingCARE`,
  `Matrix.contDiffOn_antiStabilizingCARE`.
- `Matrix.splqr_antistabilizing_fin_two_witness`,
  `Matrix.splqr_timeVarying_chang_smoothness_fin_two_witness`,
  `Matrix.splqr_uncontrollable_imaginary_eigenvalue_fin_two_sharpness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator MatrixOrder

namespace Matrix

/-! ### 1. Anti-Stabilizing CARE, Negation Duality, and Existence/Uniqueness -/

section AntiStabilizingDefs

variable {n m : Type*} [Fintype n] [Fintype m]

/-- `P` is an **anti-stabilizing CARE solution** for `(A, B, R, Q)` if `IsContinuousARE A B R Q P`
and `-(careClosedLoop A B R P)` is Hurwitz stable (i.e., every complex eigenvalue of
`careClosedLoop A B R P` has strictly positive real part). -/
def IsAntiStabilizingCARE [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q P : Matrix n n ℝ) : Prop :=
  IsContinuousARE A B R Q P ∧ (-(careClosedLoop A B R P)).IsHurwitzStable

/-- Definitional unfolding of `Matrix.IsAntiStabilizingCARE`. -/
theorem isAntiStabilizingCARE_def [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Q P : Matrix n n ℝ) :
    IsAntiStabilizingCARE A B R Q P =
      (IsContinuousARE A B R Q P ∧ (-(careClosedLoop A B R P)).IsHurwitzStable) := rfl

/-- Characterization of `Matrix.IsAntiStabilizingCARE`. -/
@[simp, grind =]
theorem isAntiStabilizingCARE_iff [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {Q P : Matrix n n ℝ} :
    IsAntiStabilizingCARE A B R Q P ↔
      IsContinuousARE A B R Q P ∧ (-(careClosedLoop A B R P)).IsHurwitzStable := Iff.rfl

/-- Negation invariance of `Matrix.IsContinuousARE` under `(A, B, P) ↦ (-A, -B, -P)`. -/
theorem isContinuousARE_neg_iff [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q P : Matrix n n ℝ) :
    IsContinuousARE (-A) (-B) R Q (-P) ↔ IsContinuousARE A B R Q P := by
  have hsymm : (-P).IsSymm ↔ P.IsSymm := by
    simp only [IsSymm, transpose_neg, neg_inj]
  have hres : careResidual (-A) (-B) R⁻¹ Q (-P) = careResidual A B R⁻¹ Q P := by
    simp only [careResidual_def, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  simp only [isContinuousARE_iff, hsymm, hres]

/-- **Anti-stabilizing / stabilizing CARE negation duality**: `P` is an anti-stabilizing CARE
solution for `(A, B, R, Q)` if and only if `-P` is a stabilizing CARE solution for
`(-A, -B, R, Q)`. -/
theorem isAntiStabilizingCARE_iff_isStabilizingCARE_neg [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Q P : Matrix n n ℝ) :
    IsAntiStabilizingCARE A B R Q P ↔ IsStabilizingCARE (-A) (-B) R Q (-P) := by
  have hcl : careClosedLoop (-A) (-B) R (-P) = -(careClosedLoop A B R P) := by
    simp only [careClosedLoop_def, careGain_def, transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc]
    abel
  simp only [isAntiStabilizingCARE_iff, isStabilizingCARE_iff, isContinuousARE_neg_iff, hcl]

/-- **Uniqueness of anti-stabilizing CARE solutions** when `R.IsSymm`. -/
theorem eq_of_isAntiStabilizingCARE [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {Q P₁ P₂ : Matrix n n ℝ}
    (hR : R.IsSymm) (h₁ : IsAntiStabilizingCARE A B R Q P₁)
    (h₂ : IsAntiStabilizingCARE A B R Q P₂) : P₁ = P₂ :=
  neg_inj.mp (eq_of_isStabilizingCARE hR
    ((isAntiStabilizingCARE_iff_isStabilizingCARE_neg A B R Q P₁).mp h₁)
    ((isAntiStabilizingCARE_iff_isStabilizingCARE_neg A B R Q P₂).mp h₂))

/-- Right-hand negation invariance of `Matrix.IsContinuousStabilizable`. -/
theorem isContinuousStabilizable_neg_right_iff [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) :
    IsContinuousStabilizable A (-B) ↔ IsContinuousStabilizable A B := by
  simpa using isContinuousStabilizable_smul_right_iff A B (s := -1) (by norm_num)

/-- Right-hand negation invariance of `Matrix.IsContinuousDetectable`. -/
theorem isContinuousDetectable_neg_right_iff [DecidableEq n] {p : Type*} [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsContinuousDetectable A (-C) ↔ IsContinuousDetectable A C := by
  simpa using isContinuousDetectable_smul_right_iff A C (s := -1) (by norm_num)

/-- **Kleinman–Newton existence and uniqueness of the anti-stabilizing CARE solution**: if
`R.PosDef`, `(-A, B)` is continuously stabilizable, and `(-A, C)` is continuously detectable, then
there exists a unique `P : Matrix n n ℝ` satisfying `(-P).PosSemidef ∧ IsAntiStabilizingCARE A B R
(Cᵀ * C) P`. -/
theorem existsUnique_isAntiStabilizingCARE_of_isContinuousStabilizable [DecidableEq n]
    [DecidableEq m] {p : Type*} [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsContinuousStabilizable (-A) B)
    (hdet : IsContinuousDetectable (-A) C) :
    ∃! P : Matrix n n ℝ, (-P).PosSemidef ∧ IsAntiStabilizingCARE A B R (Cᵀ * C) P := by
  have hstab' : IsContinuousStabilizable (-A) (-B) :=
    (isContinuousStabilizable_neg_right_iff (-A) B).mpr hstab
  obtain ⟨Pstar, ⟨hPstar_psd, hPstar_stab⟩, huniq⟩ :=
    existsUnique_isStabilizingCARE_of_isContinuousStabilizable hR hstab' hdet
  refine ⟨-Pstar, ⟨by rw [neg_neg]; exact hPstar_psd, ?_⟩, fun P ⟨hP_nsd, hP_anti⟩ ↦ ?_⟩
  · exact (isAntiStabilizingCARE_iff_isStabilizingCARE_neg A B R (Cᵀ * C) (-Pstar)).mpr
      (by rw [neg_neg]; exact hPstar_stab)
  · exact neg_eq_iff_eq_neg.mp (huniq (-P) ⟨hP_nsd,
      (isAntiStabilizingCARE_iff_isStabilizingCARE_neg A B R (Cᵀ * C) P).mp hP_anti⟩)

/-- **Existence, uniqueness, and strict negative definiteness of the CARE solution under
observability**: if `R.PosDef`, `(-A, B)` is continuously stabilizable, and `(A, C)` is observable,
then there exists a unique `P_b : Matrix n n ℝ` with `(-P_b).PosDef ∧ IsContinuousARE A B R
(Cᵀ * C) P_b`, and any such `P_b` is automatically anti-stabilizing. -/
theorem existsUnique_negDef_isContinuousARE_of_isObservable [DecidableEq n] [DecidableEq m]
    {p : Type*} [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsContinuousStabilizable (-A) B) (hobs : IsObservable A C) :
    (∃! P_b : Matrix n n ℝ, (-P_b).PosDef ∧ IsContinuousARE A B R (Cᵀ * C) P_b) ∧
      ∀ P_b : Matrix n n ℝ, (-P_b).PosDef → IsContinuousARE A B R (Cᵀ * C) P_b →
        IsAntiStabilizingCARE A B R (Cᵀ * C) P_b := by
  have hstab' : IsContinuousStabilizable (-A) (-B) :=
    (isContinuousStabilizable_neg_right_iff (-A) B).mpr hstab
  have hobs' : IsObservable (-A) C := (isObservable_neg_iff A C).mpr hobs
  obtain ⟨⟨Pstar, ⟨hPstar_pos, hPstar_care⟩, huniq⟩, hall_stab⟩ :=
    existsUnique_posDef_isContinuousARE_of_isObservable hR hstab' hobs'
  refine ⟨⟨-Pstar, ⟨by rw [neg_neg]; exact hPstar_pos, ?_⟩, fun P ⟨hP_neg, hP_care⟩ ↦ ?_⟩,
    fun P hP_neg hP_care ↦ ?_⟩
  · simpa only [neg_neg] using (isContinuousARE_neg_iff (-A) (-B) R (Cᵀ * C) Pstar).mpr hPstar_care
  · exact neg_eq_iff_eq_neg.mp (huniq (-P) ⟨hP_neg,
      (isContinuousARE_neg_iff A B R (Cᵀ * C) P).mpr hP_care⟩)
  · exact (isAntiStabilizingCARE_iff_isStabilizingCARE_neg A B R (Cᵀ * C) P).mpr
      (hall_stab (-P) hP_neg ((isContinuousARE_neg_iff A B R (Cᵀ * C) P).mpr hP_care))

/-- **Square-root observable existence and uniqueness of the positive-definite stabilizing CARE
solution**: for `Q.PosSemidef`, if `R.PosDef`, `(A, B)` is continuously stabilizable, and
`(A, CFC.sqrt Q)` is observable, then there exists a unique `P : Matrix n n ℝ` with
`P.PosDef ∧ IsContinuousARE A B R Q P`, which is automatically stabilizing. -/
theorem existsUnique_posDef_isContinuousARE_of_isObservable_sqrt [DecidableEq n] [DecidableEq m]
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hQ : Q.PosSemidef)
    (hstab : IsContinuousStabilizable A B) (hobs : IsObservable A (CFC.sqrt Q)) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ IsContinuousARE A B R Q P) ∧
      ∀ P : Matrix n n ℝ, P.PosDef → IsContinuousARE A B R Q P →
        IsStabilizingCARE A B R Q P := by
  have hCTC : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have hsymm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
    rw [hsymm]; simpa only [hsymm] using hQ.sqrt_mul_transpose_sqrt
  have h := existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hobs
  rwa [hCTC] at h

/-- **Square-root observable existence and uniqueness of the negative-definite anti-stabilizing
CARE solution**: for `Q.PosSemidef`, if `R.PosDef`, `(-A, B)` is continuously stabilizable, and
`(A, CFC.sqrt Q)` is observable, then there exists a unique `P_b : Matrix n n ℝ` with
`(-P_b).PosDef ∧ IsContinuousARE A B R Q P_b`, which is automatically anti-stabilizing. -/
theorem existsUnique_negDef_isContinuousARE_of_isObservable_sqrt [DecidableEq n] [DecidableEq m]
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hQ : Q.PosSemidef)
    (hstab : IsContinuousStabilizable (-A) B) (hobs : IsObservable A (CFC.sqrt Q)) :
    (∃! P_b : Matrix n n ℝ, (-P_b).PosDef ∧ IsContinuousARE A B R Q P_b) ∧
      ∀ P_b : Matrix n n ℝ, (-P_b).PosDef → IsContinuousARE A B R Q P_b →
        IsAntiStabilizingCARE A B R Q P_b := by
  have hCTC : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have hsymm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
    rw [hsymm]; simpa only [hsymm] using hQ.sqrt_mul_transpose_sqrt
  have h := existsUnique_negDef_isContinuousARE_of_isObservable hR hstab hobs
  rwa [hCTC] at h

end AntiStabilizingDefs

/-! ### 2. Spectral Disjointness, Chang Block Similarity, and Hamiltonian Hyperbolicity -/

section ChangDefinitions

/-- The **Chang similarity block matrix** `Matrix.fromBlocks 1 1 P_a P_b` on `n ⊕ n`. -/
def changBlockMatrix {n : Type*} [DecidableEq n] (P_a P_b : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 1 P_a P_b

/-- Definitional formula for `Matrix.changBlockMatrix`. -/
theorem changBlockMatrix_def {n : Type*} [DecidableEq n] (P_a P_b : Matrix n n ℝ) :
    changBlockMatrix P_a P_b = Matrix.fromBlocks 1 1 P_a P_b := rfl

/-- The explicit inverse block matrix of `Matrix.changBlockMatrix P_a P_b` when `P_a - P_b` is
invertible. -/
def changInvMatrix {n : Type*} [Fintype n] [DecidableEq n] (P_a P_b : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (-(P_a - P_b)⁻¹ * P_b) (P_a - P_b)⁻¹ ((P_a - P_b)⁻¹ * P_a) (-(P_a - P_b)⁻¹)

/-- Definitional formula for `Matrix.changInvMatrix`. -/
theorem changInvMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (P_a P_b : Matrix n n ℝ) :
    changInvMatrix P_a P_b =
      Matrix.fromBlocks (-(P_a - P_b)⁻¹ * P_b) (P_a - P_b)⁻¹
        ((P_a - P_b)⁻¹ * P_a) (-(P_a - P_b)⁻¹) := rfl

end ChangDefinitions

section SpectralDisjointnessAndChang

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma posSemidef_transpose_mul_mul_local {p q : Type*} [Finite p] [Fintype q]
    (M : Matrix q p ℝ) {S : Matrix q q ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

/-- Every stabilizing CARE solution for `Q.PosSemidef` and `R.PosDef` is positive semidefinite. -/
theorem posSemidef_of_isStabilizingCARE [DecidableEq n] [DecidableEq m]
    {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : IsStabilizingCARE A B R Q P) :
    P.PosSemidef := by
  obtain ⟨⟨hPsymm, hres⟩, hcl⟩ := hP
  have hlyap : -((careClosedLoop A B R P)ᵀ * P + P * careClosedLoop A B R P) =
      Q + (careGain B R P)ᵀ * R * careGain B R P := by
    have hid : (careClosedLoop A B R P)ᵀ * P + P * careClosedLoop A B R P +
        (Q + (careGain B R P)ᵀ * R * careGain B R P) = 0 := by
      have hRinv : R * R⁻¹ = 1 := mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
      have hcalc : (careClosedLoop A B R P)ᵀ * P + P * careClosedLoop A B R P +
          (Q + (careGain B R P)ᵀ * R * careGain B R P) = careResidual A B R⁻¹ Q P := by
        rw [careClosedLoop_def, careGain_def, careResidual_def, transpose_sub, transpose_mul,
          transpose_mul, transpose_mul, transpose_transpose, hPsymm.eq,
          hR.isHermitian.isSymm.inv.eq]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc R R⁻¹ (Bᵀ * P), hRinv, Matrix.one_mul]
        abel
      rw [hcalc, hres]
    exact neg_eq_iff_add_eq_zero.mpr hid
  refine hcl.posSemidef_of_lyapunov_nonpos hPsymm ?_
  rw [hlyap]
  exact hQ.add (posSemidef_transpose_mul_mul_local (careGain B R P) hR.posSemidef)

/-- Every anti-stabilizing CARE solution for `Q.PosSemidef` and `R.PosDef` is negative
semidefinite (`(-P).PosSemidef`). -/
theorem negSemidef_of_isAntiStabilizingCARE [DecidableEq n] [DecidableEq m]
    {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : IsAntiStabilizingCARE A B R Q P) :
    (-P).PosSemidef :=
  posSemidef_of_isStabilizingCARE hQ hR
    ((isAntiStabilizingCARE_iff_isStabilizingCARE_neg A B R Q P).mp hP)

private lemma isControllable_one [DecidableEq n] (M : Matrix n n ℝ) :
    IsControllable M (1 : Matrix n n ℝ) := by
  rw [isControllable_iff_forall_exists_control_zero]
  intro x
  exact ⟨1, fun _ ↦ x, by simp⟩

/-- **Spectral disjointness (invertibility of the Riccati gap)**: if `R⁻¹.IsSymm`, `P_a` is a
stabilizing CARE solution, and `P_b` is an anti-stabilizing CARE solution, then `P_a - P_b` is
invertible (`IsUnit (P_a - P_b)`). -/
theorem isUnit_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE [DecidableEq n] [DecidableEq m]
    {A Q P_a P_b : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hRinv : R⁻¹.IsSymm) (ha : IsStabilizingCARE A B R Q P_a)
    (hb : IsAntiStabilizingCARE A B R Q P_b) :
    IsUnit (P_a - P_b) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp ?_
  suffices hker : ∀ v : n → ℝ, (P_a - P_b) *ᵥ v = 0 → v = 0 by
    intro v₁ v₂ hv
    exact sub_eq_zero.mp (hker (v₁ - v₂) (by rw [mulVec_sub, hv, sub_self]))
  intro v hv0
  set F_a : Matrix n n ℝ := careClosedLoop A B R P_a
  set F_b : Matrix n n ℝ := careClosedLoop A B R P_b
  have hsylv : F_aᵀ * (P_a - P_b) + (P_a - P_b) * F_b = 0 :=
    careClosedLoop_sub_sylvester_eq_zero hRinv ha.1 hb.1
  let FbCLM : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap F_b.mulVecLin
  let y : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • FbCLM) v
  have hy0 : y 0 = v := by simp [y]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (F_b *ᵥ y t) t := fun t ↦ by
    refine ((hasDerivAt_exp_smul_const' FbCLM t).clm_apply (hasDerivAt_const t v)).congr_deriv ?_
    rw [ContinuousLinearMap.mul_def]
    simp only [y, FbCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      mulVecLin_apply, map_zero, add_zero]
  let z : ℝ → n → ℝ := fun t ↦ (P_a - P_b) *ᵥ y t
  have hz0 : z 0 = 0 := by simp [z, hy0, hv0]
  have hz_deriv : ∀ t : ℝ, HasDerivAt z ((-F_aᵀ) *ᵥ z t) t := fun t ↦ by
    let hlin : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap (P_a - P_b).mulVecLin
    refine (hlin.hasFDerivAt.comp_hasDerivAt t (hy_deriv t)).congr_deriv ?_
    change (P_a - P_b) *ᵥ (F_b *ᵥ y t) = (-F_aᵀ) *ᵥ ((P_a - P_b) *ᵥ y t)
    rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right hsylv, ← Matrix.neg_mul, ← mulVec_mulVec]
  have hz_zero : ∀ t : ℝ, z t = 0 := fun t ↦ by
    have hz_sol : ODE.IsLinearSol (LinearMap.toContinuousLinearMap (-F_aᵀ).mulVecLin) 0 z :=
      ODE.isLinearSol_iff.mpr fun s ↦ (hz_deriv s).congr_deriv (by
        simp only [Pi.zero_apply, add_zero, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply])
    simpa [hz0] using ODE.eq_exp_smul_of_isLinearSol_zero hz_sol t 0
  have hy_deriv_Fa : ∀ t : ℝ, HasDerivAt y (F_a *ᵥ y t) t := fun t ↦ by
    refine (hy_deriv t).congr_deriv ?_
    have hdiff_F : F_b - F_a = B * R⁻¹ * Bᵀ * (P_a - P_b) := by
      simp only [F_a, F_b, careClosedLoop_def, careGain_def, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have hsub0 : (F_b - F_a) *ᵥ y t = 0 := by
      rw [hdiff_F, ← mulVec_mulVec, show (P_a - P_b) *ᵥ y t = z t from rfl, hz_zero t,
        mulVec_zero]
    exact sub_eq_zero.mp (by rwa [sub_mulVec] at hsub0)
  have hy_top : Tendsto y atTop (𝓝 0) := ha.2.tendsto_atTop_zero hy_deriv_Fa
  have hy_neg_top : Tendsto (fun s : ℝ ↦ y (-s)) atTop (𝓝 0) := by
    refine hb.2.tendsto_atTop_zero fun s ↦ ?_
    refine ((hy_deriv (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
    rw [neg_one_smul, neg_mulVec]
  let V_a : Matrix n n ℝ := infiniteControllabilityGramian F_aᵀ (1 : Matrix n n ℝ)
  have hVa_symm : V_a.IsSymm := isSymm_infiniteControllabilityGramian F_aᵀ (1 : Matrix n n ℝ)
  have hVa_pos : V_a.PosDef :=
    ha.2.transpose.posDef_infiniteControllabilityGramian (isControllable_one F_aᵀ)
  have hVa_lyap : F_aᵀ * V_a + V_a * F_a = -1 := by
    simpa only [V_a, transpose_transpose, transpose_one, Matrix.mul_one] using
      ha.2.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix n n ℝ)
  let φ : ℝ → ℝ := fun t ↦ y t ⬝ᵥ (V_a *ᵥ y t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-(y t ⬝ᵥ y t)) t := fun t ↦ by
    have hVy : HasDerivAt (fun τ ↦ V_a *ᵥ y τ) (V_a *ᵥ (F_a *ᵥ y t)) t := by
      let hlin : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap V_a.mulVecLin
      exact hlin.hasFDerivAt.comp_hasDerivAt t (hy_deriv_Fa t)
    have h1 : HasDerivAt φ
        ((F_a *ᵥ y t) ⬝ᵥ (V_a *ᵥ y t) + y t ⬝ᵥ (V_a *ᵥ (F_a *ᵥ y t))) t := by
      simpa only [φ, dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum fun i _ ↦
          (hasDerivAt_pi.mp (hy_deriv_Fa t) i).mul (hasDerivAt_pi.mp hVy i)
    refine h1.congr_deriv ?_
    have hquad : (F_a *ᵥ y t) ⬝ᵥ (V_a *ᵥ y t) + y t ⬝ᵥ (V_a *ᵥ (F_a *ᵥ y t)) =
        y t ⬝ᵥ ((F_aᵀ * V_a + V_a * F_a) *ᵥ y t) := by
      rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec (y t) F_aᵀ, ← mulVec_transpose, transpose_transpose]
    rw [hquad, hVa_lyap, neg_mulVec, one_mulVec, dotProduct_neg]
  have hφ_anti : Antitone φ :=
    antitone_of_deriv_nonpos (fun t ↦ (hφ_deriv t).differentiableAt) fun t ↦ by
      rw [(hφ_deriv t).deriv]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y t i))
  have hφ_cont : Continuous (fun w : n → ℝ ↦ w ⬝ᵥ (V_a *ᵥ w)) :=
    continuous_id.dotProduct (LinearMap.toContinuousLinearMap V_a.mulVecLin).continuous
  have hφ0_ge : 0 ≤ φ 0 :=
    le_of_tendsto (by simpa only [φ, Function.comp_def, mulVec_zero, dotProduct_zero] using
      (hφ_cont.tendsto 0).comp hy_top) ((eventually_ge_atTop (0 : ℝ)).mono fun _ hs ↦ hφ_anti hs)
  have hφ0_le : φ 0 ≤ 0 :=
    ge_of_tendsto (by simpa only [φ, Function.comp_def, mulVec_zero, dotProduct_zero] using
      (hφ_cont.tendsto 0).comp hy_neg_top)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hs ↦ hφ_anti (neg_nonpos.mpr hs))
  have hφ0 : v ⬝ᵥ (V_a *ᵥ v) = 0 := by
    have : φ 0 = 0 := le_antisymm hφ0_le hφ0_ge
    simpa only [φ, hy0] using this
  have hVav : V_a *ᵥ v = 0 :=
    hVa_pos.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hφ0)
  exact hVa_pos.mulVec_injective (by simpa only [mulVec_zero] using hVav)

/-- **Strict positive definiteness of the Riccati spectral gap**: if `Q.PosSemidef`, `R.PosDef`,
`P_a` is a stabilizing CARE solution, and `P_b` is an anti-stabilizing CARE solution, then
`(P_a - P_b).PosDef`. -/
theorem posDef_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE [DecidableEq n] [DecidableEq m]
    {A Q P_a P_b : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (ha : IsStabilizingCARE A B R Q P_a)
    (hb : IsAntiStabilizingCARE A B R Q P_b) :
    (P_a - P_b).PosDef := by
  have hpsd : (P_a - P_b).PosSemidef := by
    rw [sub_eq_add_neg]
    exact (posSemidef_of_isStabilizingCARE hQ hR ha).add
      (negSemidef_of_isAntiStabilizingCARE hQ hR hb)
  have hunit : IsUnit (P_a - P_b) :=
    isUnit_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE hR.isHermitian.isSymm.inv ha hb
  exact hpsd.posDef_iff_mulVec_injective.mpr (Matrix.mulVec_injective_iff_isUnit.mpr hunit)

/-- Right-inverse identity `changBlockMatrix P_a P_b * changInvMatrix P_a P_b = 1` when
`IsUnit (P_a - P_b)`. -/
theorem changBlockMatrix_mul_changInvMatrix [DecidableEq n] {P_a P_b : Matrix n n ℝ}
    (h : IsUnit (P_a - P_b)) :
    changBlockMatrix P_a P_b * changInvMatrix P_a P_b = 1 := by
  have hd : IsUnit (P_a - P_b).det := (isUnit_iff_isUnit_det _).mp h
  have hmul : (P_a - P_b) * (P_a - P_b)⁻¹ = 1 := mul_nonsing_inv _ hd
  have hinv : (P_a - P_b)⁻¹ * (P_a - P_b) = 1 := nonsing_inv_mul _ hd
  rw [changBlockMatrix_def, changInvMatrix_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · calc (1 : Matrix n n ℝ) * (-(P_a - P_b)⁻¹ * P_b) + 1 * ((P_a - P_b)⁻¹ * P_a)
        = (P_a - P_b)⁻¹ * (P_a - P_b) := by
            simp only [Matrix.one_mul, Matrix.mul_sub, neg_mul]; abel
      _ = 1 := hinv
  · simp [sub_eq_add_neg]
  · have hsplit : P_a = (P_a - P_b) + P_b := by abel
    calc P_a * (-(P_a - P_b)⁻¹ * P_b) + P_b * ((P_a - P_b)⁻¹ * P_a)
        = ((P_a - P_b) + P_b) * (-(P_a - P_b)⁻¹ * P_b) +
            P_b * ((P_a - P_b)⁻¹ * ((P_a - P_b) + P_b)) := by nth_rw 1 [hsplit]; nth_rw 4 [hsplit]
      _ = -((P_a - P_b) * (P_a - P_b)⁻¹) * P_b + P_b * ((P_a - P_b)⁻¹ * (P_a - P_b)) := by
            simp only [add_mul, mul_add, mul_neg, neg_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hmul, hinv, neg_one_mul, Matrix.mul_one, neg_add_cancel]
  · calc P_a * (P_a - P_b)⁻¹ + P_b * -(P_a - P_b)⁻¹
        = (P_a - P_b) * (P_a - P_b)⁻¹ := by simp only [sub_mul, mul_neg]; abel
      _ = 1 := hmul

/-- Left-inverse identity `changInvMatrix P_a P_b * changBlockMatrix P_a P_b = 1` when
`IsUnit (P_a - P_b)`. -/
theorem changInvMatrix_mul_changBlockMatrix [DecidableEq n] {P_a P_b : Matrix n n ℝ}
    (h : IsUnit (P_a - P_b)) :
    changInvMatrix P_a P_b * changBlockMatrix P_a P_b = 1 := by
  have hd : IsUnit (P_a - P_b).det := (isUnit_iff_isUnit_det _).mp h
  have hinv : (P_a - P_b)⁻¹ * (P_a - P_b) = 1 := nonsing_inv_mul _ hd
  rw [changInvMatrix_def, changBlockMatrix_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · calc -(P_a - P_b)⁻¹ * P_b * 1 + (P_a - P_b)⁻¹ * P_a
        = (P_a - P_b)⁻¹ * (P_a - P_b) := by
            simp only [Matrix.mul_one, Matrix.mul_sub, neg_mul]; abel
      _ = 1 := hinv
  · simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]
  · calc (P_a - P_b)⁻¹ * P_a * 1 + -(P_a - P_b)⁻¹ * P_b
        = (P_a - P_b)⁻¹ * (P_a - P_b) := by
            simp only [Matrix.mul_one, Matrix.mul_sub, neg_mul]; abel
      _ = 1 := hinv

/-- Invertibility of `Matrix.changBlockMatrix P_a P_b` when `IsUnit (P_a - P_b)`. -/
theorem isUnit_changBlockMatrix [DecidableEq n] {P_a P_b : Matrix n n ℝ}
    (h : IsUnit (P_a - P_b)) :
    IsUnit (changBlockMatrix P_a P_b) :=
  ⟨⟨changBlockMatrix P_a P_b, changInvMatrix P_a P_b,
    changBlockMatrix_mul_changInvMatrix h, changInvMatrix_mul_changBlockMatrix h⟩, rfl⟩

/-- Matrix inverse formula `(changBlockMatrix P_a P_b)⁻¹ = changInvMatrix P_a P_b` when
`IsUnit (P_a - P_b)`. -/
theorem inv_changBlockMatrix [DecidableEq n] {P_a P_b : Matrix n n ℝ}
    (h : IsUnit (P_a - P_b)) :
    (changBlockMatrix P_a P_b)⁻¹ = changInvMatrix P_a P_b :=
  Matrix.inv_eq_right_inv (changBlockMatrix_mul_changInvMatrix h)

private lemma hamiltonianFromBlocks_mul_changBlockMatrix_add_residual [DecidableEq n]
    (A Q P_a P_b : Matrix n n ℝ) (B : Matrix n m ℝ) (R_inv : Matrix m m ℝ) :
    Matrix.fromBlocks A (-(B * R_inv * Bᵀ)) (-Q) (-Aᵀ) * changBlockMatrix P_a P_b +
        Matrix.fromBlocks 0 0
          (careResidual A B R_inv Q P_a) (careResidual A B R_inv Q P_b) =
      changBlockMatrix P_a P_b *
        Matrix.fromBlocks (A - B * (R_inv * Bᵀ * P_a)) 0 0 (A - B * (R_inv * Bᵀ * P_b)) := by
  rw [changBlockMatrix_def, fromBlocks_multiply, fromBlocks_add, fromBlocks_multiply]
  congr 1
  · simp [Matrix.mul_assoc, sub_eq_add_neg]
  · simp [Matrix.mul_assoc, sub_eq_add_neg]
  · simp only [Matrix.mul_one, careResidual_def, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.mul_zero]; abel
  · simp only [Matrix.mul_one, careResidual_def, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.mul_zero]; abel

/-- **Chang block-diagonalization similarity identity**: for any two CARE solutions `P_a, P_b` of
`(A, B, R, Q)`, `Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ) * changBlockMatrix P_a P_b`
equals `changBlockMatrix P_a P_b * Matrix.fromBlocks (careClosedLoop A B R P_a) 0 0
(careClosedLoop A B R P_b)`. -/
theorem hamiltonianFromBlocks_mul_changBlockMatrix [DecidableEq n] [DecidableEq m]
    {A Q P_a P_b : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (ha : IsContinuousARE A B R Q P_a) (hb : IsContinuousARE A B R Q P_b) :
    Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ) * changBlockMatrix P_a P_b =
      changBlockMatrix P_a P_b *
        Matrix.fromBlocks (careClosedLoop A B R P_a) 0 0 (careClosedLoop A B R P_b) := by
  have h := hamiltonianFromBlocks_mul_changBlockMatrix_add_residual A Q P_a P_b B R⁻¹
  rw [ha.2, hb.2, fromBlocks_zero, add_zero] at h
  simpa only [careClosedLoop_def, careGain_def] using h

/-- **Hamiltonian spectral hyperbolicity from stabilizing and anti-stabilizing CARE solutions**: if
`R⁻¹.IsSymm`, `P_a` is stabilizing, and `P_b` is anti-stabilizing, then every complex eigenvalue
`μ` of `Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)` has `μ.re ≠ 0`. -/
theorem re_ne_zero_of_hamiltonianFromBlocks_eigenvector_of_care [DecidableEq n] [DecidableEq m]
    {A Q P_a P_b : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hRinv : R⁻¹.IsSymm) (ha : IsStabilizingCARE A B R Q P_a)
    (hb : IsAntiStabilizingCARE A B R Q P_b) {μ : ℂ} {z : n ⊕ n → ℂ} (hz : z ≠ 0)
    (heig : (Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)).map (algebraMap ℝ ℂ) *ᵥ z =
      μ • z) :
    μ.re ≠ 0 := by
  let f : ℝ →+* ℂ := algebraMap ℝ ℂ
  let H : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)
  let T : Matrix (n ⊕ n) (n ⊕ n) ℝ := changBlockMatrix P_a P_b
  let D : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    Matrix.fromBlocks (careClosedLoop A B R P_a) 0 0 (careClosedLoop A B R P_b)
  have hT_unit : IsUnit T :=
    isUnit_changBlockMatrix (isUnit_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE hRinv ha hb)
  have hsimC : H.map f * T.map f = T.map f * D.map f := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hamiltonianFromBlocks_mul_changBlockMatrix ha.1 hb.1]
  have hTC_det : IsUnit (T.map f).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit).map f
  let w : n ⊕ n → ℂ := (T.map f)⁻¹ *ᵥ z
  have hw_ne : w ≠ 0 := fun hw0 ↦ hz <| by
    rw [← Matrix.one_mulVec z, ← mul_nonsing_inv _ hTC_det, ← Matrix.mulVec_mulVec]
    change T.map f *ᵥ w = 0
    rw [hw0, Matrix.mulVec_zero]
  have hDw : D.map f *ᵥ w = μ • w := by
    have hconj : D.map f * (T.map f)⁻¹ = (T.map f)⁻¹ * H.map f := by
      calc D.map f * (T.map f)⁻¹
          = (T.map f)⁻¹ * (T.map f * D.map f) * (T.map f)⁻¹ := by
              rw [← Matrix.mul_assoc, nonsing_inv_mul _ hTC_det, Matrix.one_mul]
        _ = (T.map f)⁻¹ * H.map f * (T.map f * (T.map f)⁻¹) := by
              rw [← hsimC]; simp only [Matrix.mul_assoc]
        _ = (T.map f)⁻¹ * H.map f := by rw [mul_nonsing_inv _ hTC_det, Matrix.mul_one]
    calc D.map f *ᵥ w = (D.map f * (T.map f)⁻¹) *ᵥ z := by rw [Matrix.mulVec_mulVec]
      _ = (T.map f)⁻¹ *ᵥ (H.map f *ᵥ z) := by rw [hconj, ← Matrix.mulVec_mulVec]
      _ = μ • w := by rw [heig, Matrix.mulVec_smul]
  let w₁ : n → ℂ := fun i ↦ w (Sum.inl i)
  let w₂ : n → ℂ := fun i ↦ w (Sum.inr i)
  have hw₁_eig : (careClosedLoop A B R P_a).map f *ᵥ w₁ = μ • w₁ := by
    ext i
    simpa [D, w₁, w₂, Matrix.fromBlocks_map, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using congrFun hDw (Sum.inl i)
  have hw₂_eig : (careClosedLoop A B R P_b).map f *ᵥ w₂ = μ • w₂ := by
    ext i
    simpa [D, w₁, w₂, Matrix.fromBlocks_map, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using congrFun hDw (Sum.inr i)
  by_cases hw₁ : w₁ = 0
  · have hw₂ : w₂ ≠ 0 := fun hw₂0 ↦ hw_ne <| by
      ext x; rcases x with i | i <;> [exact congrFun hw₁ i; exact congrFun hw₂0 i]
    have hneg_eig : (-(careClosedLoop A B R P_b)).map f *ᵥ w₂ = (-μ) • w₂ := by
      have hmap_neg : (-(careClosedLoop A B R P_b)).map f = -(careClosedLoop A B R P_b).map f := by
        ext i j; simp
      rw [hmap_neg, neg_mulVec, hw₂_eig, neg_smul]
    have hre := (isHurwitzStable_iff_forall_eigenvector _).mp hb.2 (-μ) w₂ hw₂ hneg_eig
    rw [Complex.neg_re] at hre
    linarith
  · exact ((isHurwitzStable_iff_forall_eigenvector _).mp ha.2 μ w₁ hw₁ hw₁_eig).ne

private lemma exists_stabilizing_and_antiStabilizing_of_sqrt [DecidableEq n] [DecidableEq m]
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hQ : Q.PosSemidef)
    (hctrl : IsControllable A B) (hobs : IsObservable A (CFC.sqrt Q)) :
    ∃ P_a P_b : Matrix n n ℝ,
      IsStabilizingCARE A B R Q P_a ∧ IsAntiStabilizingCARE A B R Q P_b := by
  obtain ⟨⟨P_a, ⟨hPa_pos, hPa_care⟩, _⟩, hall_a⟩ :=
    existsUnique_posDef_isContinuousARE_of_isObservable_sqrt hR hQ
      hctrl.isContinuousStabilizable hobs
  obtain ⟨⟨P_b, ⟨hPb_neg, hPb_care⟩, _⟩, hall_b⟩ :=
    existsUnique_negDef_isContinuousARE_of_isObservable_sqrt hR hQ
      ((isControllable_neg_iff A B).mpr hctrl).isContinuousStabilizable hobs
  exact ⟨P_a, P_b, hall_a P_a hPa_pos hPa_care, hall_b P_b hPb_neg hPb_care⟩

/-- **Hamiltonian spectral hyperbolicity under controllability and observability**: if `R.PosDef`,
`Q.PosSemidef`, `(A, B)` is controllable, and `(A, CFC.sqrt Q)` is observable, then every complex
eigenvalue `μ` of `Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)` has `μ.re ≠ 0`. -/
theorem re_ne_zero_of_hamiltonianFromBlocks_eigenvector [DecidableEq n] [DecidableEq m]
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hQ : Q.PosSemidef)
    (hctrl : IsControllable A B) (hobs : IsObservable A (CFC.sqrt Q))
    {μ : ℂ} {z : n ⊕ n → ℂ} (hz : z ≠ 0)
    (heig : (Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)).map (algebraMap ℝ ℂ) *ᵥ z =
      μ • z) :
    μ.re ≠ 0 := by
  obtain ⟨P_a, P_b, ha, hb⟩ := exists_stabilizing_and_antiStabilizing_of_sqrt hR hQ hctrl hobs
  exact re_ne_zero_of_hamiltonianFromBlocks_eigenvector_of_care hR.isHermitian.isSymm.inv ha hb hz
    heig

/-- **Invertibility of the Hamiltonian matrix under controllability and observability**: if
`R.PosDef`, `Q.PosSemidef`, `(A, B)` is controllable, and `(A, CFC.sqrt Q)` is observable, then
`Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)` is a unit. -/
theorem isUnit_hamiltonianFromBlocks_of_isControllable [DecidableEq n] [DecidableEq m]
    {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hQ : Q.PosSemidef)
    (hctrl : IsControllable A B) (hobs : IsObservable A (CFC.sqrt Q)) :
    IsUnit (Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)) := by
  obtain ⟨P_a, P_b, ha, hb⟩ := exists_stabilizing_and_antiStabilizing_of_sqrt hR hQ hctrl hobs
  let T := changBlockMatrix P_a P_b
  let F_a := careClosedLoop A B R P_a
  let F_b := careClosedLoop A B R P_b
  let D := Matrix.fromBlocks F_a 0 0 F_b
  have hT : IsUnit T := isUnit_changBlockMatrix
    (isUnit_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE hR.isHermitian.isSymm.inv ha hb)
  have hFa_det : IsUnit F_a.det := ha.2.isUnit_det
  have hFb_det : IsUnit F_b.det :=
    (isUnit_iff_isUnit_det F_b).mp ((IsUnit.neg_iff F_b).mp hb.2.isUnit)
  have hD : IsUnit D := by
    refine ⟨⟨D, Matrix.fromBlocks F_a⁻¹ 0 0 F_b⁻¹, ?_, ?_⟩, rfl⟩
    · simp only [D, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        mul_nonsing_inv _ hFa_det, mul_nonsing_inv _ hFb_det, ← fromBlocks_one]
    · simp only [D, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        nonsing_inv_mul _ hFa_det, nonsing_inv_mul _ hFb_det, ← fromBlocks_one]
  obtain ⟨uT, huT⟩ := hT
  obtain ⟨uD, huD⟩ := hD
  have hmul : Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ) *
      (uT : Matrix (n ⊕ n) (n ⊕ n) ℝ) = ((uT * uD : Units _) : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
    simpa only [huT, huD, Units.val_mul] using hamiltonianFromBlocks_mul_changBlockMatrix ha.1 hb.1
  have hHeq : Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ) = (uT * uD * uT⁻¹ : Units _) := by
    have h1 : ((uT * uD * uT⁻¹ : Units _) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ) := by
      rw [Units.val_mul (uT * uD) uT⁻¹, ← hmul, Matrix.mul_assoc, ← Units.val_mul uT uT⁻¹,
        mul_inv_cancel, Units.val_one, Matrix.mul_one]
    exact h1.symm
  exact hHeq ▸ Units.isUnit _

end SpectralDisjointnessAndChang

/-! ### 3. Time-Varying Chang Decoupling and $C^1$ Smoothness of $P_a(\tau), P_b(\tau)$ -/

section DifferentialRiccatiAndChangDecoupling

variable {n m : Type*} [Fintype n] [Fintype m]

/-- `P : ℝ → Matrix n n ℝ` solves the **singularly perturbed differential Riccati equation** with
parameter `ε` on `S ⊆ ℝ` if at every `τ ∈ S`, `HasDerivWithinAt P (-(ε⁻¹ • careResidual (A τ)
(B τ) (R_inv τ) (Q τ) (P τ))) S τ` (matching `ε • P'(τ) = -careResidual ...` for `ε ≠ 0`). -/
def IsDifferentialRiccatiSolOn (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (R_inv : ℝ → Matrix m m ℝ) (Q P : ℝ → Matrix n n ℝ) (S : Set ℝ) (ε : ℝ) : Prop :=
  ∀ τ ∈ S, HasDerivWithinAt P
    (-(ε⁻¹ • careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P τ))) S τ

/-- Definitional unfolding of `Matrix.IsDifferentialRiccatiSolOn`. -/
theorem isDifferentialRiccatiSolOn_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (R_inv : ℝ → Matrix m m ℝ) (Q P : ℝ → Matrix n n ℝ) (S : Set ℝ) (ε : ℝ) :
    IsDifferentialRiccatiSolOn A B R_inv Q P S ε =
      (∀ τ ∈ S, HasDerivWithinAt P
        (-(ε⁻¹ • careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P τ))) S τ) := rfl

/-- Characterization of `Matrix.IsDifferentialRiccatiSolOn`. -/
@[simp, grind =]
theorem isDifferentialRiccatiSolOn_iff {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R_inv : ℝ → Matrix m m ℝ} {Q P : ℝ → Matrix n n ℝ} {S : Set ℝ} {ε : ℝ} :
    IsDifferentialRiccatiSolOn A B R_inv Q P S ε ↔
      ∀ τ ∈ S, HasDerivWithinAt P
        (-(ε⁻¹ • careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P τ))) S τ := Iff.rfl

/-- For `ε ≠ 0`, `IsDifferentialRiccatiSolOn A B R_inv Q P S ε` holds if and only if at every
`τ ∈ S`, `P` admits a derivative `P'` within `S` satisfying `ε • P' = -careResidual ...`. -/
theorem isDifferentialRiccatiSolOn_iff_exists_hasDerivWithinAt {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R_inv : ℝ → Matrix m m ℝ} {Q P : ℝ → Matrix n n ℝ}
    {S : Set ℝ} {ε : ℝ} (hε : ε ≠ 0) :
    IsDifferentialRiccatiSolOn A B R_inv Q P S ε ↔
      ∀ τ ∈ S, ∃ P' : Matrix n n ℝ, HasDerivWithinAt P P' S τ ∧
        ε • P' = -careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P τ) := by
  refine ⟨fun h τ hτ ↦ ⟨_, h τ hτ, ?_⟩, fun h τ hτ ↦ ?_⟩
  · rw [smul_neg, smul_smul, mul_inv_cancel₀ hε, one_smul]
  · obtain ⟨P', hP', heq⟩ := h τ hτ
    have hP'_eq : P' = -(ε⁻¹ • careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P τ)) := by
      have h1 := congrArg (fun M ↦ ε⁻¹ • M) heq
      simpa only [smul_smul, inv_mul_cancel₀ hε, one_smul, smul_neg] using h1
    rwa [← hP'_eq]

private lemma hasDerivWithinAt_sq_matrix_mulVec {k : Type*} [Fintype k]
    {M : ℝ → Matrix k k ℝ} {v : ℝ → k → ℝ} {M' : Matrix k k ℝ} {v' : k → ℝ}
    {S : Set ℝ} {τ : ℝ}
    (hM : HasDerivWithinAt M M' S τ) (hv : HasDerivWithinAt v v' S τ) :
    HasDerivWithinAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v τ + M τ *ᵥ v') S τ := by
  let entryCLM (i j : k) : Matrix k k ℝ →L[ℝ] ℝ :=
    ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix k k ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  rw [hasDerivWithinAt_pi]
  intro i
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j : k, M s i j * v s j)
      (∑ j : k, (M' i j * v τ j + M τ i j * v' j)) S τ :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      ((entryCLM i j).hasFDerivAt.comp_hasDerivWithinAt τ hM).mul (hasDerivWithinAt_pi.mp hv j)
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hsum

private lemma fromBlocks_mulVec_sum_elim {p : Type*} [Fintype p]
    (A B C D : Matrix p p ℝ) (u v : p → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim u v = Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  ext i
  rcases i with i | i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma hasDerivWithinAt_matrix_inv {k : Type*} [Fintype k] [DecidableEq k]
    {X : ℝ → Matrix k k ℝ} {X' : Matrix k k ℝ} {I : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X X' I t) (hXu : IsUnit (X t)) :
    HasDerivWithinAt (fun s ↦ (X s)⁻¹) (-(X t)⁻¹ * X' * (X t)⁻¹) I t := by
  rw [show (fun s ↦ (X s)⁻¹) = Ring.inverse ∘ X from
    funext fun s ↦ Matrix.nonsing_inv_eq_ringInverse (X s)]
  obtain ⟨u, hu⟩ := hXu
  have hF : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix k k ℝ) (↑u⁻¹) (↑u⁻¹)) (X t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hval : ((u⁻¹ : (Matrix k k ℝ)ˣ) : Matrix k k ℝ) = (X t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  refine (hF.comp_hasDerivWithinAt t hX).congr_deriv ?_
  simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hval, neg_mul]

/-- **Time-varying Chang decoupling equivalence**: when `P_a, P_b` solve the `ε`-differential
Riccati equation on `S` and `IsUnit (P_a τ - P_b τ)` for all `τ ∈ S`, curves `(x, p)` and
`(x_a, x_b)` related on `S` by `x τ = x_a τ + x_b τ` and `p τ = P_a τ *ᵥ x_a τ + P_b τ *ᵥ x_b τ`
satisfy the `ε`-Hamiltonian ODE on `S` if and only if `(x_a, x_b)` satisfy the decoupled
`ε`-closed-loop ODEs on `S`. -/
theorem chang_decoupling_iff [DecidableEq n] [DecidableEq m]
    {A Q P_a P_b : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {x p x_a x_b : ℝ → n → ℝ} {S : Set ℝ} {ε : ℝ}
    (hPa : IsDifferentialRiccatiSolOn A B (fun τ ↦ (R τ)⁻¹) Q P_a S ε)
    (hPb : IsDifferentialRiccatiSolOn A B (fun τ ↦ (R τ)⁻¹) Q P_b S ε)
    (hdiff : ∀ τ ∈ S, IsUnit (P_a τ - P_b τ))
    (hx : ∀ τ ∈ S, x τ = x_a τ + x_b τ)
    (hp : ∀ τ ∈ S, p τ = P_a τ *ᵥ x_a τ + P_b τ *ᵥ x_b τ) :
    (∀ τ ∈ S,
      HasDerivWithinAt x
        (ε⁻¹ • (A τ *ᵥ x τ - (B τ * (R τ)⁻¹ * (B τ)ᵀ) *ᵥ p τ)) S τ ∧
      HasDerivWithinAt p
        (ε⁻¹ • (-Q τ *ᵥ x τ - (A τ)ᵀ *ᵥ p τ)) S τ) ↔
    (∀ τ ∈ S,
      HasDerivWithinAt x_a
        (ε⁻¹ • (careClosedLoop (A τ) (B τ) (R τ) (P_a τ) *ᵥ x_a τ)) S τ ∧
      HasDerivWithinAt x_b
        (ε⁻¹ • (careClosedLoop (A τ) (B τ) (R τ) (P_b τ) *ᵥ x_b τ)) S τ) := by
  let T : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s ↦ changBlockMatrix (P_a s) (P_b s)
  let Y : ℝ → n ⊕ n → ℝ := fun s ↦ Sum.elim (x s) (p s)
  let Z : ℝ → n ⊕ n → ℝ := fun s ↦ Sum.elim (x_a s) (x_b s)
  let ResB : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun τ ↦
    Matrix.fromBlocks 0 0
      (careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P_a τ))
      (careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P_b τ))
  let ClB : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun τ ↦
    Matrix.fromBlocks (careClosedLoop (A τ) (B τ) (R τ) (P_a τ)) 0 0
      (careClosedLoop (A τ) (B τ) (R τ) (P_b τ))
  let HamB : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun τ ↦
    Matrix.fromBlocks (A τ) (-(B τ * (R τ)⁻¹ * (B τ)ᵀ)) (-Q τ) (-(A τ)ᵀ)
  let fbC : Matrix n n ℝ →L[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.fromBlocks 0 0 M 0
      map_add' := fun u v ↦ by simp [fromBlocks_add]
      map_smul' := fun r u ↦ by simp [fromBlocks_smul] }
  let fbD : Matrix n n ℝ →L[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.fromBlocks 0 0 0 M
      map_add' := fun u v ↦ by simp [fromBlocks_add]
      map_smul' := fun r u ↦ by simp [fromBlocks_smul] }
  let inlCLM : (n → ℝ) →L[ℝ] (n ⊕ n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Sum.elim u 0
      map_add' := fun u v ↦ by ext i; rcases i with i | i <;> simp
      map_smul' := fun r u ↦ by ext i; rcases i with i | i <;> simp }
  let inrCLM : (n → ℝ) →L[ℝ] (n ⊕ n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Sum.elim 0 v
      map_add' := fun u v ↦ by ext i; rcases i with i | i <;> simp
      map_smul' := fun r u ↦ by ext i; rcases i with i | i <;> simp }
  let projL : (n ⊕ n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun w i ↦ w (Sum.inl i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let projR : (n ⊕ n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun w i ↦ w (Sum.inr i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hY_eq : ∀ s ∈ S, Y s = T s *ᵥ Z s := fun s hs ↦ by
    ext i
    rcases i with i | i <;>
      simp [Y, T, Z, changBlockMatrix_def, fromBlocks_mulVec_sum_elim, hx s hs, hp s hs]
  have hZ_eq : ∀ s ∈ S, Z s = (T s)⁻¹ *ᵥ Y s := fun s hs ↦ by
    rw [hY_eq s hs, Matrix.mulVec_mulVec, inv_changBlockMatrix (hdiff s hs),
      changInvMatrix_mul_changBlockMatrix (hdiff s hs), Matrix.one_mulVec]
  have hinl_inr : ∀ u v : n → ℝ, inlCLM u + inrCLM v = Sum.elim u v := fun u v ↦ by
    ext i; rcases i with i | i <;> simp [inlCLM, inrCLM]
  have hT_deriv : ∀ τ ∈ S, HasDerivWithinAt T (-(ε⁻¹ • ResB τ)) S τ := fun τ hτ ↦ by
    have hT_fun : T = fun s ↦ Matrix.fromBlocks 1 1 0 0 + (fbC (P_a s) + fbD (P_b s)) := by
      funext s; simp [T, fbC, fbD, changBlockMatrix_def, fromBlocks_add]
    rw [hT_fun]
    refine ((hasDerivWithinAt_const τ S (Matrix.fromBlocks (1 : Matrix n n ℝ) 1 0 0)).add
      ((fbC.hasFDerivAt.comp_hasDerivWithinAt τ (hPa τ hτ)).add
        (fbD.hasFDerivAt.comp_hasDerivWithinAt τ (hPb τ hτ)))).congr_deriv ?_
    rw [zero_add]
    change Matrix.fromBlocks 0 0 (-(ε⁻¹ • careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P_a τ))) 0 +
        Matrix.fromBlocks 0 0 0 (-(ε⁻¹ • careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P_b τ))) =
      -(ε⁻¹ • ResB τ)
    simp only [ResB, fromBlocks_add, fromBlocks_smul, fromBlocks_neg, add_zero, zero_add,
      smul_zero, neg_zero]
  have halg : ∀ τ : ℝ, HamB τ * T τ + ResB τ = T τ * ClB τ := fun τ ↦ by
    simpa only [HamB, T, ResB, ClB, careClosedLoop_def, careGain_def] using
      hamiltonianFromBlocks_mul_changBlockMatrix_add_residual (A τ) (Q τ) (P_a τ) (P_b τ) (B τ)
        (R τ)⁻¹
  constructor
  · intro hham τ hτ
    obtain ⟨hx_d, hp_d⟩ := hham τ hτ
    have hTu : IsUnit (T τ) := isUnit_changBlockMatrix (hdiff τ hτ)
    have hTdet : IsUnit (T τ).det := (isUnit_iff_isUnit_det _).mp hTu
    have hTinv_d := hasDerivWithinAt_matrix_inv (hT_deriv τ hτ) hTu
    have hY_d : HasDerivWithinAt Y (ε⁻¹ • (HamB τ *ᵥ Y τ)) S τ := by
      have hY_fun : Y = fun s ↦ inlCLM (x s) + inrCLM (p s) := funext fun s ↦ (hinl_inr _ _).symm
      have hd := (inlCLM.hasFDerivAt.comp_hasDerivWithinAt τ hx_d).add
        (inrCLM.hasFDerivAt.comp_hasDerivWithinAt τ hp_d)
      rw [hY_fun]
      refine hd.congr_deriv ?_
      change inlCLM _ + inrCLM _ = _
      dsimp only [Y, HamB]
      simp_rw [hinl_inr]
      rw [fromBlocks_mulVec_sum_elim]
      ext i
      rcases i with i | i <;> · simp [neg_mulVec, sub_eq_add_neg]; ring
    have hZ_d := (hasDerivWithinAt_sq_matrix_mulVec hTinv_d hY_d).congr_of_eventuallyEq_of_mem
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hZ_eq s hs) hτ
    have hZ_val :
        (-(T τ)⁻¹ * -(ε⁻¹ • ResB τ) * (T τ)⁻¹) *ᵥ Y τ +
          (T τ)⁻¹ *ᵥ (ε⁻¹ • (HamB τ *ᵥ Y τ)) = ε⁻¹ • (ClB τ *ᵥ Z τ) := by
      rw [hY_eq τ hτ]
      calc (-(T τ)⁻¹ * -(ε⁻¹ • ResB τ) * (T τ)⁻¹) *ᵥ (T τ *ᵥ Z τ) +
            (T τ)⁻¹ *ᵥ (ε⁻¹ • (HamB τ *ᵥ (T τ *ᵥ Z τ)))
          = ε⁻¹ • (((T τ)⁻¹ * (HamB τ * T τ + ResB τ)) *ᵥ Z τ) := by
              simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
                nonsing_inv_mul _ hTdet, Matrix.mul_one, neg_mul, mul_neg, neg_neg,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
                Matrix.add_mulVec, Matrix.smul_mulVec]
              rw [← smul_add, add_comm]
        _ = ε⁻¹ • (((T τ)⁻¹ * T τ * ClB τ) *ᵥ Z τ) := by rw [halg τ, Matrix.mul_assoc]
        _ = ε⁻¹ • (ClB τ *ᵥ Z τ) := by rw [nonsing_inv_mul _ hTdet, Matrix.one_mul]
    rw [hZ_val] at hZ_d
    refine ⟨(projL.hasFDerivAt.comp_hasDerivWithinAt τ hZ_d).congr_deriv ?_,
      (projR.hasFDerivAt.comp_hasDerivWithinAt τ hZ_d).congr_deriv ?_⟩
    · ext i; simp [projL, ClB, Z, fromBlocks_mulVec_sum_elim]
    · ext i; simp [projR, ClB, Z, fromBlocks_mulVec_sum_elim]
  · intro hdec τ hτ
    obtain ⟨hxa_d, hxb_d⟩ := hdec τ hτ
    have hZ_d : HasDerivWithinAt Z (ε⁻¹ • (ClB τ *ᵥ Z τ)) S τ := by
      have hZ_fun : Z = fun s ↦ inlCLM (x_a s) + inrCLM (x_b s) :=
        funext fun s ↦ (hinl_inr _ _).symm
      have hd := (inlCLM.hasFDerivAt.comp_hasDerivWithinAt τ hxa_d).add
        (inrCLM.hasFDerivAt.comp_hasDerivWithinAt τ hxb_d)
      rw [hZ_fun]
      refine hd.congr_deriv ?_
      change inlCLM _ + inrCLM _ = _
      dsimp only [Z, ClB]
      simp_rw [hinl_inr]
      rw [fromBlocks_mulVec_sum_elim]
      ext i
      rcases i with i | i <;> simp
    have hY_d :=
      (hasDerivWithinAt_sq_matrix_mulVec (hT_deriv τ hτ) hZ_d).congr_of_eventuallyEq_of_mem
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hY_eq s hs) hτ
    have hY_val :
        (-(ε⁻¹ • ResB τ)) *ᵥ Z τ + T τ *ᵥ (ε⁻¹ • (ClB τ *ᵥ Z τ)) = ε⁻¹ • (HamB τ *ᵥ Y τ) := by
      rw [hY_eq τ hτ]
      calc (-(ε⁻¹ • ResB τ)) *ᵥ Z τ + T τ *ᵥ (ε⁻¹ • (ClB τ *ᵥ Z τ))
          = ε⁻¹ • (((T τ * ClB τ) - ResB τ) *ᵥ Z τ) := by
              simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mulVec,
                Matrix.sub_mulVec, neg_mulVec]
              rw [← neg_one_smul ℝ, smul_comm (-1 : ℝ) ε⁻¹, ← smul_add, neg_one_smul,
                add_comm, ← sub_eq_add_neg]
        _ = ε⁻¹ • ((HamB τ * T τ) *ᵥ Z τ) := by rw [← halg τ, add_sub_cancel_right]
        _ = ε⁻¹ • (HamB τ *ᵥ (T τ *ᵥ Z τ)) := by rw [Matrix.mulVec_mulVec]
    rw [hY_val] at hY_d
    refine ⟨(projL.hasFDerivAt.comp_hasDerivWithinAt τ hY_d).congr_deriv ?_,
      (projR.hasFDerivAt.comp_hasDerivWithinAt τ hY_d).congr_deriv ?_⟩
    · ext i
      simp [projL, HamB, Y, fromBlocks_mulVec_sum_elim, neg_mulVec, sub_eq_add_neg]
    · ext i
      simp [projR, HamB, Y, fromBlocks_mulVec_sum_elim, neg_mulVec, sub_eq_add_neg]

/-- Entrywise characterization of `ContDiffOn ℝ k` for matrix-valued curves `ℝ → Matrix p q ℝ`. -/
theorem contDiffOn_matrix_iff_entries {p q : Type*} [Fintype p] [Fintype q]
    {k : ℕ∞ω} {M : ℝ → Matrix p q ℝ} {S : Set ℝ} :
    ContDiffOn ℝ k M S ↔ ∀ i : p, ∀ j : q, ContDiffOn ℝ k (fun t ↦ M t i j) S := by
  let e : Matrix p q ℝ ≃L[ℝ] (p → q → ℝ) :=
    ({ toFun := fun A i j ↦ A i j
       invFun := fun f ↦ Matrix.of f
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix p q ℝ ≃ₗ[ℝ] (p → q → ℝ)).toContinuousLinearEquiv
  rw [← e.comp_contDiffOn_iff, contDiffOn_pi]
  refine forall_congr' fun i ↦ ?_
  rw [contDiffOn_pi]
  rfl

private lemma exists_contDiff_one_extension_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    ∃ g_ext : ℝ → E, ContDiff ℝ 1 g_ext ∧ EqOn g_ext g (Icc (0 : ℝ) 1) := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨hdiff, hcont_d⟩ := (contDiffOn_one_iff_derivWithin huniq).mp hg
  let d₀ : E := derivWithin g (Icc (0 : ℝ) 1) 0
  let d₁ : E := derivWithin g (Icc (0 : ℝ) 1) 1
  let g_ext : ℝ → E := fun τ ↦
    if τ < 0 then g 0 + τ • d₀ else if τ ≤ 1 then g τ else g 1 + (τ - 1) • d₁
  let dg_ext : ℝ → E := fun τ ↦
    if τ < 0 then d₀ else if τ ≤ 1 then derivWithin g (Icc (0 : ℝ) 1) τ else d₁
  have heq : EqOn g_ext g (Icc (0 : ℝ) 1) := fun τ hτ ↦ by
    dsimp only [g_ext]
    split_ifs with h1 h2
    · linarith [hτ.1]
    · rfl
    · push Not at h2; linarith [hτ.2]
  have hd_left : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ g 0 + τ • d₀) d₀ s := fun s ↦
    ((hasDerivAt_const s (g 0)).add ((hasDerivAt_id s).smul_const d₀)).congr_deriv (by simp)
  have hd_right : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ g 1 + (τ - 1) • d₁) d₁ s := fun s ↦
    ((hasDerivAt_const s (g 1)).add (((hasDerivAt_id s).sub_const 1).smul_const d₁)).congr_deriv
      (by simp)
  have hIcc_at : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g_ext (derivWithin g (Icc (0 : ℝ) 1) t) (Icc (0 : ℝ) 1) t := fun t ht ↦
    (hdiff t ht).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht
  have hd_all : ∀ τ : ℝ, HasDerivAt g_ext (dg_ext τ) τ := fun τ ↦ by
    rcases lt_trichotomy τ 0 with hlt0 | rfl | hgt0
    · have hev : g_ext =ᶠ[𝓝 τ] fun s ↦ g 0 + s • d₀ := by
        filter_upwards [isOpen_Iio.mem_nhds hlt0] with s (hs : s < 0); simp [g_ext, hs]
      rw [show dg_ext τ = d₀ by simp [dg_ext, hlt0]]
      exact (hd_left τ).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt g_ext d₀ (Iic (0 : ℝ)) 0 := by
        refine (hd_left 0).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (le_refl (0 : ℝ))
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ 0)
        rcases lt_or_eq_of_le hs with hlt | rfl <;> simp [g_ext, *]
      have hright : HasDerivWithinAt g_ext d₀ (Ici (0 : ℝ)) 0 := by
        have h0 := hIcc_at 0 ⟨le_rfl, zero_le_one⟩
        rwa [hasDerivWithinAt_iff_tendsto, ← nhdsWithin_Icc_eq_nhdsGE zero_lt_one,
          ← hasDerivWithinAt_iff_tendsto]
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      rwa [show dg_ext 0 = d₀ by simp [dg_ext]; rfl]
    · rcases lt_trichotomy τ 1 with hlt1 | rfl | hgt1
      · have hev : g_ext =ᶠ[𝓝 τ] g := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt0, hlt1⟩] with s hs; exact heq ⟨hs.1.le, hs.2.le⟩
        have hAt : HasDerivAt g (derivWithin g (Icc (0 : ℝ) 1) τ) τ :=
          ((hdiff τ ⟨hgt0.le, hlt1.le⟩).hasDerivWithinAt.mono Ioo_subset_Icc_self).hasDerivAt
            (isOpen_Ioo.mem_nhds ⟨hgt0, hlt1⟩)
        rw [show dg_ext τ = derivWithin g (Icc (0 : ℝ) 1) τ by
          simp [dg_ext, not_lt.mpr hgt0.le, hlt1.le]]
        exact hAt.congr_of_eventuallyEq hev
      · have hleft : HasDerivWithinAt g_ext d₁ (Iic (1 : ℝ)) 1 := by
          have h1 := hIcc_at 1 ⟨zero_le_one, le_rfl⟩
          rwa [hasDerivWithinAt_iff_tendsto, ← nhdsWithin_Icc_eq_nhdsLE zero_lt_one,
            ← hasDerivWithinAt_iff_tendsto]
        have hright : HasDerivWithinAt g_ext d₁ (Ici (1 : ℝ)) 1 := by
          refine (hd_right 1).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (le_refl (1 : ℝ))
          filter_upwards [self_mem_nhdsWithin] with s (hs : 1 ≤ s)
          rcases lt_or_eq_of_le hs with hgt | rfl
          · simp [g_ext, not_lt.mpr (zero_le_one.trans hgt.le), not_le.mpr hgt]
          · simp [g_ext]
        have hunion := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        rwa [show dg_ext 1 = d₁ by simp [dg_ext, not_lt.mpr zero_le_one]; rfl]
      · have hev : g_ext =ᶠ[𝓝 τ] fun s ↦ g 1 + (s - 1) • d₁ := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt1] with s (hs : 1 < s)
          simp [g_ext, not_lt.mpr (zero_le_one.trans hs.le), not_le.mpr hs]
        rw [show dg_ext τ = d₁ by
          simp [dg_ext, not_lt.mpr (zero_le_one.trans hgt1.le), not_le.mpr hgt1]]
        exact (hd_right τ).congr_of_eventuallyEq hev
  have hcont_dg : Continuous dg_ext := by
    let clamp : ℝ → ℝ := fun τ ↦ max 0 (min τ 1)
    have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Icc (0 : ℝ) 1 := fun τ ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
    let dg_mid : ℝ → E := fun τ ↦ derivWithin g (Icc (0 : ℝ) 1) (clamp τ)
    have hmid_cont : Continuous dg_mid := hcont_d.comp_continuous hclamp_cont hclamp_mem
    have hmid_eq : ∀ τ ∈ Icc (0 : ℝ) 1, dg_mid τ = derivWithin g (Icc (0 : ℝ) 1) τ := fun τ hτ ↦ by
      have hc : clamp τ = τ := by simp [clamp, min_eq_left hτ.2, max_eq_right hτ.1]
      simp [dg_mid, hc]
    let rightTail : ℝ → E := fun τ ↦ if τ ≤ 1 then dg_mid τ else d₁
    have hright_cont : Continuous rightTail :=
      Continuous.if_le hmid_cont continuous_const continuous_id continuous_const fun τ hτ ↦ by
        subst hτ; exact hmid_eq 1 ⟨zero_le_one, le_rfl⟩
    have hdg_eq : dg_ext = fun τ ↦ if τ ≤ 0 then d₀ else rightTail τ := funext fun τ ↦ by
      rcases lt_trichotomy τ 0 with hlt | rfl | hgt
      · simp [dg_ext, hlt, hlt.le]
      · simp [dg_ext, rightTail, zero_le_one, d₀]
      · rcases le_or_gt τ 1 with hle1 | hgt1
        · simp [dg_ext, rightTail, not_lt.mpr hgt.le, not_le.mpr hgt, hle1,
            hmid_eq τ ⟨hgt.le, hle1⟩]
        · simp [dg_ext, rightTail, not_lt.mpr hgt.le, not_le.mpr hgt, not_le.mpr hgt1]
    rw [hdg_eq]
    refine Continuous.if_le continuous_const hright_cont continuous_id continuous_const
      fun τ hτ ↦ ?_
    subst hτ; simp [rightTail, zero_le_one, hmid_eq 0 ⟨le_rfl, zero_le_one⟩, d₀]
  refine ⟨g_ext, contDiff_one_iff_deriv.mpr ⟨fun τ ↦ (hd_all τ).differentiableAt, ?_⟩, heq⟩
  rwa [show deriv g_ext = dg_ext from funext fun τ ↦ (hd_all τ).deriv]

private lemma isOpen_setOf_isHurwitzStable [DecidableEq n] :
    IsOpen {M : Matrix n n ℝ | M.IsHurwitzStable} := by
  rw [isOpen_iff_mem_nhds]
  intro M₀ hM₀
  let V : Matrix n n ℝ := infiniteControllabilityGramian M₀ᵀ (1 : Matrix n n ℝ)
  have hV_symm : V.IsSymm := isSymm_infiniteControllabilityGramian M₀ᵀ (1 : Matrix n n ℝ)
  have hV_pos : V.PosDef :=
    hM₀.transpose.posDef_infiniteControllabilityGramian (isControllable_one M₀ᵀ)
  have hV_lyap : -(M₀ᵀ * V + V * M₀) = 1 := by
    have h := hM₀.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix n n ℝ)
    rw [transpose_transpose, transpose_one, Matrix.mul_one] at h
    exact neg_eq_iff_add_eq_zero.mpr (by rw [h, neg_add_cancel])
  let Φ : Matrix n n ℝ → selfAdjoint (Matrix n n ℝ) := fun M ↦
    ⟨-(Mᵀ * V + V * M), by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_add, transpose_mul,
        transpose_mul, transpose_transpose, hV_symm.eq, add_comm]⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    have htr : Continuous (Matrix.transpose : Matrix n n ℝ → Matrix n n ℝ) :=
      ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
         map_smul' := fun r M ↦ by simp } :
        Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ).toContinuousLinearMap.continuous
    exact ((htr.mul continuous_const).add (continuous_const.mul continuous_id)).neg
  have hΦ0 : (Φ M₀ : Matrix n n ℝ).PosDef := by
    change (-(M₀ᵀ * V + V * M₀)).PosDef; rw [hV_lyap]; exact PosDef.one
  have hopen := (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := n) (𝕜 := ℝ)).preimage hΦ_cont
  filter_upwards [hopen.mem_nhds hΦ0] with M hM
  exact isHurwitzStable_of_posDef_lyapunov hV_pos hM

private lemma isSymm_of_careResidual_zero_of_isHurwitzStable [DecidableEq n]
    {A W Q X : Matrix n n ℝ} (hW : W.IsSymm) (hQ : Q.IsSymm)
    (hres : Aᵀ * X + X * A - X * W * X + Q = 0) (hAcl : (A - W * X).IsHurwitzStable) :
    X.IsSymm := by
  let M : Matrix n n ℝ := A - W * X
  have hlyap : Mᵀ * (X - Xᵀ) + (X - Xᵀ) * M = 0 := by
    have hresT : Xᵀ * A + Aᵀ * Xᵀ - Xᵀ * W * Xᵀ + Q = 0 := by
      have h := congrArg Matrix.transpose hres
      simpa only [transpose_add, transpose_sub, transpose_mul, transpose_transpose,
        hW.eq, hQ.eq, transpose_zero, Matrix.mul_assoc] using h
    have hMT : Mᵀ = Aᵀ - Xᵀ * W := by rw [transpose_sub, transpose_mul, hW.eq]
    calc Mᵀ * (X - Xᵀ) + (X - Xᵀ) * M
        = (Aᵀ * X + X * A - X * W * X + Q) - (Xᵀ * A + Aᵀ * Xᵀ - Xᵀ * W * Xᵀ + Q) := by
            rw [hMT]; dsimp only [M]; noncomm_ring
      _ = 0 := by rw [hres, hresT, sub_self]
  have hzero : X - Xᵀ = 0 := hAcl.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero
    (by simpa only [transpose_transpose] using hlyap)
  exact (sub_eq_zero.mp hzero).symm

private lemma isOpen_setOf_isUnit_matrix {p : Type*} [Fintype p] [DecidableEq p] :
    IsOpen {M : Matrix p p ℝ | IsUnit M} := by
  have hdet : Continuous (Matrix.det : Matrix p p ℝ → ℝ) := by
    rw [show (Matrix.det : Matrix p p ℝ → ℝ) = fun M ↦
      ∑ σ : Equiv.Perm p, Equiv.Perm.sign σ • ∏ i : p, M (σ i) i from funext Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ ↦ (continuous_finsetProd _ fun i _ ↦ ?_).const_smul _
    exact ({ toFun := fun M : Matrix p p ℝ ↦ M (σ i) i,
             map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix p p ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap.continuous
  rw [show {M : Matrix p p ℝ | IsUnit M} = Matrix.det ⁻¹' {c : ℝ | c ≠ 0} by
    ext M; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]]
  exact isOpen_ne.preimage hdet

/-- **`C^1` smoothness of the unique positive-definite stabilizing CARE solution on `[0, 1]`**:
if `A, B, Q, R` are `ContDiffOn ℝ 1` on `Icc 0 1` with pointwise `R.PosDef`, `Q.PosSemidef`,
`IsControllable (A τ) (B τ)`, and `IsObservable (A τ) (CFC.sqrt (Q τ))`, then the unique
positive-definite CARE solution `P_a : ℝ → Matrix n n ℝ` satisfies `ContDiffOn ℝ 1 P_a (Icc 0 1)`.
-/
theorem contDiffOn_stabilizingCARE [DecidableEq n] [DecidableEq m]
    {A Q P_a : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1)) (hB : ContDiffOn ℝ 1 B (Icc (0 : ℝ) 1))
    (hQ : ContDiffOn ℝ 1 Q (Icc (0 : ℝ) 1)) (hR : ContDiffOn ℝ 1 R (Icc (0 : ℝ) 1))
    (hR_pos : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef)
    (hQ_psd : ∀ τ ∈ Icc (0 : ℝ) 1, (Q τ).PosSemidef)
    (hctrl : ∀ τ ∈ Icc (0 : ℝ) 1, IsControllable (A τ) (B τ))
    (hobs : ∀ τ ∈ Icc (0 : ℝ) 1, IsObservable (A τ) (CFC.sqrt (Q τ)))
    (hPa : ∀ τ ∈ Icc (0 : ℝ) 1,
      (P_a τ).PosDef ∧ IsContinuousARE (A τ) (B τ) (R τ) (Q τ) (P_a τ)) :
    ContDiffOn ℝ 1 P_a (Icc (0 : ℝ) 1) := by
  obtain ⟨A_ext, hA_ext, hA_eq⟩ := exists_contDiff_one_extension_Icc hA
  obtain ⟨B_ext, hB_ext, hB_eq⟩ := exists_contDiff_one_extension_Icc hB
  obtain ⟨Q_ext, hQ_ext, hQ_eq⟩ := exists_contDiff_one_extension_Icc hQ
  obtain ⟨R_ext, hR_ext, hR_eq⟩ := exists_contDiff_one_extension_Icc hR
  let S_unit : Set ℝ := {τ : ℝ | IsUnit (R_ext τ)}
  have hS_unit : IsOpen S_unit := isOpen_setOf_isUnit_matrix.preimage hR_ext.continuous
  let W_ext : ℝ → Matrix n n ℝ := fun τ ↦ B_ext τ * (R_ext τ)⁻¹ * (B_ext τ)ᵀ
  have hW_ext : ContDiffOn ℝ 1 W_ext S_unit := by
    have hRinv_ext : ContDiffOn ℝ 1 (fun τ ↦ (R_ext τ)⁻¹) S_unit := fun τ hτ ↦
      (contDiffAt_inv_of_isUnit hτ).comp_contDiffWithinAt τ hR_ext.contDiffWithinAt
    rw [contDiffOn_matrix_iff_entries]; intro i j
    have hfun : (fun τ ↦ W_ext τ i j) =
        fun τ ↦ ∑ k : m, ∑ l : m, B_ext τ i k * (R_ext τ)⁻¹ k l * B_ext τ j l := by
      funext τ; simp only [W_ext, Matrix.mul_apply, transpose_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hfun]; refine ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ ?_
    exact ((contDiffOn_matrix_iff_entries.mp hB_ext.contDiffOn i k).mul
      (contDiffOn_matrix_iff_entries.mp hRinv_ext k l)).mul
      (contDiffOn_matrix_iff_entries.mp hB_ext.contDiffOn j l)
  let trCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
       map_smul' := fun r M ↦ by simp } :
      Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ).toContinuousLinearMap
  let F : ℝ × Matrix n n ℝ → Matrix n n ℝ := fun z ↦
    (A_ext z.1)ᵀ * z.2 + z.2 * A_ext z.1 - z.2 * W_ext z.1 * z.2 + Q_ext z.1
  have hF : ContDiffOn ℝ 1 F (S_unit ×ˢ univ) := by
    have hA1 : ContDiffOn ℝ 1 (fun z : ℝ × Matrix n n ℝ ↦ A_ext z.1) (S_unit ×ˢ univ) :=
      hA_ext.contDiffOn.comp contDiffOn_fst (fun z hz ↦ hz.1)
    have hAT1 : ContDiffOn ℝ 1 (fun z : ℝ × Matrix n n ℝ ↦ (A_ext z.1)ᵀ) (S_unit ×ˢ univ) :=
      trCLM.contDiff.comp_contDiffOn hA1
    have hW1 : ContDiffOn ℝ 1 (fun z : ℝ × Matrix n n ℝ ↦ W_ext z.1) (S_unit ×ˢ univ) :=
      hW_ext.comp contDiffOn_fst (fun z hz ↦ hz.1)
    have hQ1 : ContDiffOn ℝ 1 (fun z : ℝ × Matrix n n ℝ ↦ Q_ext z.1) (S_unit ×ˢ univ) :=
      hQ_ext.contDiffOn.comp contDiffOn_fst (fun z hz ↦ hz.1)
    exact ((hAT1.mul contDiffOn_snd).add (contDiffOn_snd.mul hA1)).sub
      ((contDiffOn_snd.mul hW1).mul contDiffOn_snd) |>.add hQ1
  intro τ₀ hτ₀
  let P₀ : Matrix n n ℝ := P_a τ₀
  have hτ₀_unit : τ₀ ∈ S_unit := by
    change IsUnit (R_ext τ₀); rw [hR_eq hτ₀]; exact (hR_pos τ₀ hτ₀).isUnit
  have hu : (τ₀, P₀) ∈ S_unit ×ˢ univ := ⟨hτ₀_unit, mem_univ _⟩
  have hPa₀_stab : IsStabilizingCARE (A τ₀) (B τ₀) (R τ₀) (Q τ₀) P₀ :=
    (existsUnique_posDef_isContinuousARE_of_isObservable_sqrt (hR_pos τ₀ hτ₀) (hQ_psd τ₀ hτ₀)
      (hctrl τ₀ hτ₀).isContinuousStabilizable (hobs τ₀ hτ₀)).2 P₀ (hPa τ₀ hτ₀).1 (hPa τ₀ hτ₀).2
  let Acl₀ : Matrix n n ℝ := careClosedLoop (A τ₀) (B τ₀) (R τ₀) P₀
  have hW₀_symm : (W_ext τ₀).IsSymm := by
    dsimp only [W_ext]; rw [hB_eq hτ₀, hR_eq hτ₀, IsSymm, transpose_mul, transpose_mul,
      transpose_transpose, (hR_pos τ₀ hτ₀).isHermitian.isSymm.inv.eq, Matrix.mul_assoc]
  let sylvCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix n n ℝ) Acl₀ᵀ +
      (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip Acl₀
  have hL_fderiv : HasFDerivAt (fun P : Matrix n n ℝ ↦ F (τ₀, P)) sylvCLM P₀ := by
    let mulL (M : Matrix n n ℝ) := ContinuousLinearMap.mul ℝ (Matrix n n ℝ) M
    let mulR (M : Matrix n n ℝ) := (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip M
    have h1 : HasFDerivAt (fun P : Matrix n n ℝ ↦ (A_ext τ₀)ᵀ * P) (mulL (A_ext τ₀)ᵀ) P₀ :=
      (mulL (A_ext τ₀)ᵀ).hasFDerivAt
    have h2 : HasFDerivAt (fun P : Matrix n n ℝ ↦ P * A_ext τ₀) (mulR (A_ext τ₀)) P₀ :=
      (mulR (A_ext τ₀)).hasFDerivAt
    have h3 : HasFDerivAt (fun P : Matrix n n ℝ ↦ P * W_ext τ₀ * P)
        (mulL (P₀ * W_ext τ₀) + mulR (W_ext τ₀ * P₀)) P₀ := by
      refine (((mulR (W_ext τ₀)).hasFDerivAt (x := P₀)).mul'
        (hasFDerivAt_id (𝕜 := ℝ) P₀)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
      change (P₀ * W_ext τ₀) * H + (H * W_ext τ₀) * P₀ = (P₀ * W_ext τ₀) * H + H * (W_ext τ₀ * P₀)
      rw [Matrix.mul_assoc H (W_ext τ₀) P₀]
    refine (((h1.add h2).sub h3).add (hasFDerivAt_const (Q_ext τ₀) P₀)).congr_fderiv
      (ContinuousLinearMap.ext fun H ↦ ?_)
    have hAcl₀_eq : Acl₀ = A_ext τ₀ - W_ext τ₀ * P₀ := by
      simp only [Acl₀, W_ext, careClosedLoop_def, careGain_def, hA_eq hτ₀, hB_eq hτ₀,
        hR_eq hτ₀, Matrix.mul_assoc]
    have hAcl₀T : Acl₀ᵀ = (A_ext τ₀)ᵀ - P₀ * W_ext τ₀ := by
      rw [hAcl₀_eq, transpose_sub, transpose_mul, hW₀_symm.eq, (hPa τ₀ hτ₀).2.1.eq]
    change ((A_ext τ₀)ᵀ * H + H * A_ext τ₀) - ((P₀ * W_ext τ₀) * H + H * (W_ext τ₀ * P₀)) + 0 =
      Acl₀ᵀ * H + H * Acl₀
    rw [hAcl₀T, hAcl₀_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  let cdf := hF.contDiffAt ((hS_unit.prod isOpen_univ).mem_nhds hu)
  have hi : (fderiv ℝ F (τ₀, P₀) ∘L ContinuousLinearMap.inr ℝ ℝ (Matrix n n ℝ)).IsInvertible := by
    have hinj : Function.Injective (sylvCLM : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro X hX; rw [LinearMap.mem_ker] at hX
      have hX' : Acl₀ᵀ * X + X * Acl₀ = 0 := hX
      exact hPa₀_stab.2.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero
        (by simpa only [transpose_transpose] using hX')
    refine ⟨(LinearEquiv.ofBijective (sylvCLM : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ)
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, ?_⟩
    have hinr_d : HasFDerivAt (fun P : Matrix n n ℝ ↦ (τ₀, P))
        (ContinuousLinearMap.inr ℝ ℝ (Matrix n n ℝ)) P₀ :=
      ((hasFDerivAt_const τ₀ P₀).prodMk (hasFDerivAt_id P₀)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have heq := ((cdf.differentiableAt one_ne_zero).hasFDerivAt.comp P₀ hinr_d).unique hL_fderiv
    exact (ContinuousLinearMap.ext fun _ ↦ rfl).trans heq.symm
  obtain ⟨U, hU_open, hτ₀_U, hψ_cd⟩ :=
    hF.exists_isOpen_contDiffOn_implicitFunction (hS_unit.prod isOpen_univ) hu one_ne_zero hi
  let ψ : ℝ → Matrix n n ℝ := cdf.implicitFunction one_ne_zero hi
  have hF₀ : F (τ₀, P₀) = 0 := by
    simpa only [F, careResidual_def, W_ext, hA_eq hτ₀, hB_eq hτ₀, hR_eq hτ₀, hQ_eq hτ₀,
      Matrix.mul_assoc] using (hPa τ₀ hτ₀).2.2
  have hψ_cont : ContinuousAt ψ τ₀ :=
    (hψ_cd.continuousOn.continuousWithinAt hτ₀_U).continuousAt (hU_open.mem_nhds hτ₀_U)
  let M : ℝ → Matrix n n ℝ := fun τ ↦ A_ext τ - W_ext τ * ψ τ
  have hM_cont : ContinuousAt M τ₀ :=
    hA_ext.continuous.continuousAt.sub
      (((hW_ext.continuousOn.continuousWithinAt hτ₀_unit).continuousAt
        (hS_unit.mem_nhds hτ₀_unit)).mul hψ_cont)
  have hM₀ : M τ₀ = Acl₀ := by
    have hψ₀ : ψ τ₀ = P₀ := cdf.implicitFunction_apply_self one_ne_zero hi
    simp only [M, Acl₀, W_ext, careClosedLoop_def, careGain_def, hψ₀, hA_eq hτ₀, hB_eq hτ₀,
      hR_eq hτ₀, Matrix.mul_assoc]
  have hM_hurw : ∀ᶠ τ in 𝓝 τ₀, (M τ).IsHurwitzStable :=
    hM_cont.preimage_mem_nhds (isOpen_setOf_isHurwitzStable.mem_nhds (hM₀ ▸ hPa₀_stab.2))
  have hev_eq : P_a =ᶠ[𝓝[Icc (0 : ℝ) 1] τ₀] ψ := by
    have hnhds : ∀ᶠ τ in 𝓝 τ₀, F (τ, ψ τ) = 0 ∧ (M τ).IsHurwitzStable := by
      filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero hi, hM_hurw] with τ h1 h2
      exact ⟨h1.trans hF₀, h2⟩
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with τ ⟨hFτ, hMτ⟩ hτ
    have hWτ_symm : (B τ * (R τ)⁻¹ * (B τ)ᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        (hR_pos τ hτ).isHermitian.isSymm.inv.eq, Matrix.mul_assoc]
    have hresτ : (A τ)ᵀ * ψ τ + ψ τ * A τ - ψ τ * (B τ * (R τ)⁻¹ * (B τ)ᵀ) * ψ τ + Q τ = 0 := by
      simpa only [F, W_ext, hA_eq hτ, hB_eq hτ, hR_eq hτ, hQ_eq hτ] using hFτ
    have hMτ_eq : M τ = A τ - (B τ * (R τ)⁻¹ * (B τ)ᵀ) * ψ τ := by
      simp only [M, W_ext, hA_eq hτ, hB_eq hτ, hR_eq hτ]
    have hψ_symm : (ψ τ).IsSymm :=
      isSymm_of_careResidual_zero_of_isHurwitzStable hWτ_symm (hQ_psd τ hτ).isHermitian.isSymm
        hresτ (hMτ_eq ▸ hMτ)
    have hψ_stab : IsStabilizingCARE (A τ) (B τ) (R τ) (Q τ) (ψ τ) := by
      refine ⟨⟨hψ_symm, ?_⟩, ?_⟩
      · simpa only [careResidual_def, Matrix.mul_assoc] using hresτ
      · simpa only [careClosedLoop_def, careGain_def, hMτ_eq, Matrix.mul_assoc] using hMτ
    have hPaτ_stab : IsStabilizingCARE (A τ) (B τ) (R τ) (Q τ) (P_a τ) :=
      (existsUnique_posDef_isContinuousARE_of_isObservable_sqrt (hR_pos τ hτ) (hQ_psd τ hτ)
        (hctrl τ hτ).isContinuousStabilizable (hobs τ hτ)).2 (P_a τ) (hPa τ hτ).1 (hPa τ hτ).2
    exact eq_of_isStabilizingCARE (hR_pos τ hτ).isHermitian.isSymm hPaτ_stab hψ_stab
  exact ((hψ_cd.contDiffAt (hU_open.mem_nhds hτ₀_U)).contDiffWithinAt).congr_of_eventuallyEq_of_mem
    hev_eq hτ₀

/-- **`C^1` smoothness of the unique negative-definite anti-stabilizing CARE solution on `[0, 1]`**:
if `A, B, Q, R` are `ContDiffOn ℝ 1` on `Icc 0 1` with pointwise `R.PosDef`, `Q.PosSemidef`,
`IsControllable (A τ) (B τ)`, and `IsObservable (A τ) (CFC.sqrt (Q τ))`, then the unique
negative-definite CARE solution `P_b : ℝ → Matrix n n ℝ` satisfies `ContDiffOn ℝ 1 P_b (Icc 0 1)`.
-/
theorem contDiffOn_antiStabilizingCARE [DecidableEq n] [DecidableEq m]
    {A Q P_b : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1))
    (hB : ContDiffOn ℝ 1 B (Icc (0 : ℝ) 1))
    (hQ : ContDiffOn ℝ 1 Q (Icc (0 : ℝ) 1))
    (hR : ContDiffOn ℝ 1 R (Icc (0 : ℝ) 1))
    (hR_pos : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).PosDef)
    (hQ_psd : ∀ τ ∈ Icc (0 : ℝ) 1, (Q τ).PosSemidef)
    (hctrl : ∀ τ ∈ Icc (0 : ℝ) 1, IsControllable (A τ) (B τ))
    (hobs : ∀ τ ∈ Icc (0 : ℝ) 1, IsObservable (A τ) (CFC.sqrt (Q τ)))
    (hPb : ∀ τ ∈ Icc (0 : ℝ) 1,
      (-P_b τ).PosDef ∧ IsContinuousARE (A τ) (B τ) (R τ) (Q τ) (P_b τ)) :
    ContDiffOn ℝ 1 P_b (Icc (0 : ℝ) 1) := by
  have hneg_cd : ContDiffOn ℝ 1 (fun τ ↦ -P_b τ) (Icc (0 : ℝ) 1) :=
    contDiffOn_stabilizingCARE hA.neg hB.neg hQ hR hR_pos hQ_psd
      (fun τ hτ ↦ by
        rw [← neg_one_smul ℝ (B τ), isControllable_smul_right_iff (-A τ) (B τ) (by norm_num)]
        exact (isControllable_neg_iff (A τ) (B τ)).mpr (hctrl τ hτ))
      (fun τ hτ ↦ (isObservable_neg_iff (A τ) (CFC.sqrt (Q τ))).mpr (hobs τ hτ))
      (fun τ hτ ↦ ⟨(hPb τ hτ).1, (isContinuousARE_neg_iff (A τ) (B τ) (R τ) (Q τ) (P_b τ)).mpr
        (hPb τ hτ).2⟩)
  simpa only [neg_neg] using hneg_cd.neg

end DifferentialRiccatiAndChangDecoupling

/-! ### 4. Concrete `Fin 2` Positive and Sharpness Witnesses -/

section FinTwoWitnesses

private lemma isObservable_cfc_sqrt_one {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) :
    IsObservable M (CFC.sqrt (1 : Matrix p p ℝ)) := by
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  have hsqrt1 : CFC.sqrt (1 : Matrix p p ℝ) = 1 := CFC.sqrt_one
  simpa [hsqrt1] using hx 0

/-- **Positive `Fin 2` witness for anti-stabilizing CARE, spectral gap, Chang similarity, and
Hamiltonian hyperbolicity**: for `(A, B, R, Q) = (1, 1, 1, 1)` on `Fin 2`,
`P_a = (1 + √2) • 1` is stabilizing, `P_b = (1 - √2) • 1` is anti-stabilizing, `P_a - P_b` is
positive definite and invertible, `changBlockMatrix P_a P_b` block-diagonalizes the Hamiltonian
block matrix, and `Matrix.fromBlocks 1 (-(1 * 1⁻¹ * 1ᵀ)) (-1) (-1ᵀ)` is invertible with no
eigenvalues on the imaginary axis. -/
theorem splqr_antistabilizing_fin_two_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P_a : Matrix (Fin 2) (Fin 2) ℝ := (1 + Real.sqrt 2 : ℝ) • I2
    let P_b : Matrix (Fin 2) (Fin 2) ℝ := (1 - Real.sqrt 2 : ℝ) • I2
    let H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks I2 (-(I2 * I2⁻¹ * I2ᵀ)) (-I2) (-I2ᵀ)
    IsStabilizingCARE I2 I2 I2 I2 P_a ∧
      IsAntiStabilizingCARE I2 I2 I2 I2 P_b ∧
      (P_a - P_b).PosDef ∧ IsUnit (P_a - P_b) ∧
      IsUnit (changBlockMatrix P_a P_b) ∧
      H * changBlockMatrix P_a P_b =
        changBlockMatrix P_a P_b *
          Matrix.fromBlocks (careClosedLoop I2 I2 I2 P_a) 0 0 (careClosedLoop I2 I2 I2 P_b) ∧
      IsUnit H ∧
      ∀ μ : ℂ, ∀ z : Fin 2 ⊕ Fin 2 → ℂ, z ≠ 0 →
        H.map (algebraMap ℝ ℂ) *ᵥ z = μ • z → μ.re ≠ 0 := by
  intro I2 P_a P_b H
  have ha : IsStabilizingCARE I2 I2 I2 I2 P_a := isStabilizingCARE_sqrtTwo_smul_one_fin_two
  have hcare_b : IsContinuousARE I2 I2 I2 I2 P_b := isContinuousARE_neg_sqrtTwo_smul_one_fin_two
  have hcl_b : -(careClosedLoop I2 I2 I2 P_b) = (-Real.sqrt 2) • I2 := by
    rw [careClosedLoop_def, careGain_def]; ext i j; simp [I2, P_b]; ring
  have hb : IsAntiStabilizingCARE I2 I2 I2 I2 P_b := by
    refine ⟨hcare_b, ?_⟩
    rw [hcl_b, isHurwitzStable_smul_one_iff]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hgap_pos : (P_a - P_b).PosDef :=
    posDef_sub_of_isStabilizingCARE_of_isAntiStabilizingCARE PosDef.one.posSemidef PosDef.one ha hb
  have hobs : IsObservable I2 (CFC.sqrt I2) := isObservable_cfc_sqrt_one I2
  have hctrl : IsControllable I2 I2 := isControllable_one I2
  exact ⟨ha, hb, hgap_pos, hgap_pos.isUnit, isUnit_changBlockMatrix hgap_pos.isUnit,
    hamiltonianFromBlocks_mul_changBlockMatrix ha.1 hcare_b,
    isUnit_hamiltonianFromBlocks_of_isControllable PosDef.one PosDef.one.posSemidef hctrl hobs,
    fun μ z hz heig ↦ re_ne_zero_of_hamiltonianFromBlocks_eigenvector PosDef.one
      PosDef.one.posSemidef hctrl hobs hz heig⟩

/-- **Time-varying `C^1` smoothness witness on `Fin 2`**: for `A(τ) = τ • 1`, `B = 1`, `R = 1`,
`Q = 1`, the explicit branches `P_a(τ) = (τ + √(τ^2 + 1)) • 1` and
`P_b(τ) = (τ - √(τ^2 + 1)) • 1` are stabilizing and anti-stabilizing CARE solutions on `[0, 1]`
and satisfy `ContDiffOn ℝ 1 P_a (Icc 0 1)` and `ContDiffOn ℝ 1 P_b (Icc 0 1)`. -/
theorem splqr_timeVarying_chang_smoothness_fin_two_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦ τ • I2
    let P_a : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦ (τ + Real.sqrt (τ ^ 2 + 1)) • I2
    let P_b : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦ (τ - Real.sqrt (τ ^ 2 + 1)) • I2
    (∀ τ ∈ Icc (0 : ℝ) 1,
      IsStabilizingCARE (A τ) I2 I2 I2 (P_a τ) ∧ IsAntiStabilizingCARE (A τ) I2 I2 I2 (P_b τ)) ∧
      ContDiffOn ℝ 1 P_a (Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ 1 P_b (Icc (0 : ℝ) 1) := by
  intro I2 A P_a P_b
  have hsqrt_pos : ∀ τ : ℝ, 0 < Real.sqrt (τ ^ 2 + 1) := fun τ ↦ Real.sqrt_pos.mpr (by positivity)
  have hsqrt_sq : ∀ τ : ℝ, Real.sqrt (τ ^ 2 + 1) ^ 2 = τ ^ 2 + 1 := fun τ ↦
    Real.sq_sqrt (by positivity)
  have hlt : ∀ τ : ℝ, |τ| < Real.sqrt (τ ^ 2 + 1) := fun τ ↦ by
    have hsq : |τ| ^ 2 < Real.sqrt (τ ^ 2 + 1) ^ 2 := by rw [sq_abs, hsqrt_sq]; linarith
    nlinarith [hsqrt_pos τ, abs_nonneg τ]
  have hPa_pos : ∀ τ : ℝ, (P_a τ).PosDef := fun τ ↦
    PosDef.one.smul (by linarith [neg_abs_le τ, hlt τ])
  have hPb_neg : ∀ τ : ℝ, (-P_b τ).PosDef := fun τ ↦ by
    have heq : -P_b τ = (Real.sqrt (τ ^ 2 + 1) - τ) • I2 := by
      dsimp only [P_b]; rw [← neg_smul, neg_sub]
    rw [heq]
    exact PosDef.one.smul (by linarith [le_abs_self τ, hlt τ])
  have hPa_care : ∀ τ : ℝ, IsContinuousARE (A τ) I2 I2 I2 (P_a τ) := fun τ ↦
    ⟨isSymm_one.smul _, by
      rw [careResidual_def]; ext i j
      fin_cases i <;> fin_cases j <;> simp [A, P_a, I2] <;> nlinarith [hsqrt_sq τ]⟩
  have hPb_care : ∀ τ : ℝ, IsContinuousARE (A τ) I2 I2 I2 (P_b τ) := fun τ ↦
    ⟨isSymm_one.smul _, by
      rw [careResidual_def]; ext i j
      fin_cases i <;> fin_cases j <;> simp [A, P_b, I2] <;> nlinarith [hsqrt_sq τ]⟩
  have hA_cd : ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1) := (contDiff_id.smul contDiff_const).contDiffOn
  have hconst_cd : ContDiffOn ℝ 1 (fun _ : ℝ ↦ I2) (Icc (0 : ℝ) 1) := contDiffOn_const
  have hobs : ∀ τ ∈ Icc (0 : ℝ) 1, IsObservable (A τ) (CFC.sqrt I2) := fun τ _ ↦
    isObservable_cfc_sqrt_one (A τ)
  have hctrl : ∀ τ ∈ Icc (0 : ℝ) 1, IsControllable (A τ) I2 := fun τ _ ↦ isControllable_one (A τ)
  refine ⟨fun τ hτ ↦ ⟨?_, ?_⟩,
    contDiffOn_stabilizingCARE hA_cd hconst_cd hconst_cd hconst_cd
      (fun _ _ ↦ PosDef.one) (fun _ _ ↦ PosDef.one.posSemidef) hctrl hobs
      (fun τ _ ↦ ⟨hPa_pos τ, hPa_care τ⟩),
    contDiffOn_antiStabilizingCARE hA_cd hconst_cd hconst_cd hconst_cd
      (fun _ _ ↦ PosDef.one) (fun _ _ ↦ PosDef.one.posSemidef) hctrl hobs
      (fun τ _ ↦ ⟨hPb_neg τ, hPb_care τ⟩)⟩
  · exact (existsUnique_posDef_isContinuousARE_of_isObservable_sqrt PosDef.one PosDef.one.posSemidef
      (hctrl τ hτ).isContinuousStabilizable (hobs τ hτ)).2 (P_a τ) (hPa_pos τ) (hPa_care τ)
  · exact (existsUnique_negDef_isContinuousARE_of_isObservable_sqrt PosDef.one PosDef.one.posSemidef
      ((isControllable_neg_iff (A τ) I2).mpr (hctrl τ hτ)).isContinuousStabilizable
      (hobs τ hτ)).2 (P_b τ) (hPb_neg τ) (hPb_care τ)

/-- **Sharpness counterexample on `Fin 2` separating Hamiltonian invertibility from spectral
hyperbolicity**: for the undamped harmonic oscillator `A = [[0, 1], [-1, 0]]` with `B = 0`, `R = 1`,
`Q = 0`, `(A, B)` is not controllable, `H = Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)`
is still invertible (`IsUnit H`), yet `H` admits the purely imaginary eigenvalue `Complex.I`
(`Complex.I.re = 0`), and `P = 0` solves the CARE without being stabilizing or anti-stabilizing. -/
theorem splqr_uncontrollable_imaginary_eigenvalue_fin_two_sharpness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)
    ¬ IsControllable A B ∧
      IsUnit H ∧
      (∃ z : Fin 2 ⊕ Fin 2 → ℂ, z ≠ 0 ∧
        H.map (algebraMap ℝ ℂ) *ᵥ z = Complex.I • z ∧ Complex.I.re = 0) ∧
      IsContinuousARE A B R Q 0 ∧
      ¬ IsStabilizingCARE A B R Q 0 ∧
      ¬ IsAntiStabilizingCARE A B R Q 0 := by
  intro A B R Q H
  have hnctrl : ¬ IsControllable A B := by
    rw [isControllable_iff_forall_exists_control_zero]
    intro h
    obtain ⟨N, u, hu⟩ := h (fun _ ↦ 1)
    have hzero : ∀ k : ℕ, controlTrajectory A B 0 u k = 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => simp [B, ih]
    rw [hzero N] at hu
    exact zero_ne_one (congrFun hu 0)
  have hAA : A * (-A) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hAT : -Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hH_eq : H = Matrix.fromBlocks A 0 0 A := by
    simp only [H, B, Q, Matrix.zero_mul, neg_zero, hAT]
  have hH_unit : IsUnit H := by
    refine ⟨⟨H, Matrix.fromBlocks (-A) 0 0 (-A), ?_, ?_⟩, rfl⟩
    · simp only [hH_eq, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hAA, ← fromBlocks_one]
    · have hAA' : (-A) * A = 1 := by simpa only [neg_mul, mul_neg] using hAA
      simp only [hH_eq, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hAA', ← fromBlocks_one]
  let v : Fin 2 → ℂ := fun | 0 => 1 | 1 => Complex.I
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hz_eig : H.map (algebraMap ℝ ℂ) *ᵥ Sum.elim v 0 = Complex.I • Sum.elim v 0 := by
    ext x; rcases x with i | i <;> fin_cases i <;> simp [H, B, Q, A, v,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hcare0 : IsContinuousARE A B R Q 0 := by simp [isContinuousARE_iff, careResidual_def, Q]
  have hn_stab : ¬ IsStabilizingCARE A B R Q 0 := by
    rintro ⟨-, hcl⟩
    rw [show careClosedLoop A B R 0 = A by simp [careClosedLoop_def, careGain_def, B],
      isHurwitzStable_iff_forall_eigenvector] at hcl
    simpa using hcl Complex.I v hv_ne (by
      ext i; fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hn_anti : ¬ IsAntiStabilizingCARE A B R Q 0 := by
    rintro ⟨-, hcl⟩
    rw [show -(careClosedLoop A B R 0) = -A by simp [careClosedLoop_def, careGain_def, B],
      isHurwitzStable_iff_forall_eigenvector] at hcl
    simpa using hcl (-Complex.I) v hv_ne (by
      ext i; fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  exact ⟨hnctrl, hH_unit, ⟨Sum.elim v 0, fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl 0)), hz_eig,
    Complex.I_re⟩, hcare0, hn_stab, hn_anti⟩

end FinTwoWitnesses

end Matrix
