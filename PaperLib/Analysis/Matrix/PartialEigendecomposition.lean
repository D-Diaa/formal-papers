/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# Partial Generalized Eigendecompositions, Degeneracy Masking, and Sensitivity Calculus

This module develops the reusable algebraic and analytic theory of partial generalized symmetric
eigendecompositions `A * X = M * X * diagonal lam` with `Xᵀ * M * X = 1`, spectral degeneracy
masking, block-complete Sylvester solvability, Moore–Penrose pseudoinverse projector invariance,
gauge-invariant first-order forward/backward sensitivity duality, and smooth-branch differentiation:

1. **Degeneracy mask and Hadamard–trace duality**: `Matrix.degeneracyMask lam` (`1` where
   `lam i = lam j`, `0` otherwise), idempotence under Hadamard multiplication, diagonal vs.
   eigenvalue-block commutation with `diagonal lam`, and exact Frobenius inner-product / trace
   adjointness for Hadamard masking (`trace_transpose_mul_hadamard_eq`,
   `two_mul_trace_transpose_mul_eq_zero_of_skew`, `trace_transpose_mul_eq_zero_of_skew`).
2. **Partial generalized eigendecompositions and block-completeness**:
   `Matrix.IsPartialPencilDecomp A M X lam` and `Matrix.IsBlockCompletePartialPencil A M X lam`,
   links to `Matrix.IsPencilEigenbasis`, `Matrix.pencilProjector`, and `Matrix.IsPencilEigenpair`,
   exact column-block orthogonal projectors `Matrix.pencilBlockComplProjector`, and algebraic
   gauge-invariance of `Y - X * (D ⊙ (Xᵀ * M * Y))` for solutions of the singular Sylvester
   equation `A * Y - M * Y * diagonal lam = R`.
3. **Sylvester solvability and Moore–Penrose projector invariance**: over `ℝ`, for symmetric `A, M`
   and block-complete `(X, lam)`, `∃ Y, A * Y - M * Y * diagonal lam = R ↔ D ⊙ (Xᵀ * R) = 0`, the
   projected generalized inverse `pencilBlockComplProjector M X lam j * G * (...)ᵀ` is independent
   of the inner `{1}`-inverse `G` and equals `A - lam j • M`'s projected Moore–Penrose inverse,
   recovering the canonical gauge-fixed Sylvester solution.
4. **Gauge-invariant first-order sensitivity duality and smooth-branch calculus**: exact algebraic
   duality between forward (`partialEigForwardVal`, `partialEigForwardVec`) and backward
   (`partialEigBackwardA`, `partialEigBackwardM`) partial eigendecomposition derivatives under
   `1 ⊙` / `D ⊙` masking, complete gauge-invariance along skew-symmetric degenerate-block
   rotations when `(D - 1) ⊙ (Xᵀ * Xbar - Xbarᵀ * X) = 0`, and `HasDerivAt` differentiation of
   smooth partial eigenbranches `t ↦ (X t, lam t)`.
5. **Nontrivial `Fin 3` positive and sharpness witnesses**: concrete degenerate `3 × 3` symmetric
   pencil witness with `k = 2` vs. `k = 3`, verifying block-completeness vs. incomplete retrieval,
   Sylvester solvability, gauge invariance, and forward/backward trace duality.

## Main declarations

- `Matrix.degeneracyMask`, `Matrix.degeneracyMask_def`, `Matrix.degeneracyMask_apply`,
  `Matrix.isSymm_degeneracyMask`, `Matrix.hadamard_degeneracyMask_self`,
  `Matrix.diagonal_mul_degeneracyMask_hadamard`,
  `Matrix.hadamard_sub_one_degeneracyMask_eq_zero_iff`.
- `Matrix.trace_transpose_mul_hadamard_eq`, `Matrix.trace_hadamard_mul_transpose_eq`,
  `Matrix.trace_diagonal_mul_eq`, `Matrix.trace_mul_diagonal_eq`,
  `Matrix.trace_diagonal_mul_one_hadamard`, `Matrix.trace_one_hadamard_mul_diagonal`,
  `Matrix.trace_transpose_mul_eq_zero_of_one_hadamard_eq_zero`,
  `Matrix.two_mul_trace_transpose_mul_eq_zero_of_skew`,
  `Matrix.trace_transpose_mul_eq_zero_of_skew`.
- `Matrix.IsPartialPencilDecomp`, `Matrix.isPartialPencilDecomp_def`,
  `Matrix.isPartialPencilDecomp_iff`, `Matrix.IsBlockCompletePartialPencil`,
  `Matrix.isBlockCompletePartialPencil_def`, `Matrix.isBlockCompletePartialPencil_iff`,
  `Matrix.IsPencilEigenbasis.isPartialPencilDecomp`,
  `Matrix.IsPencilEigenbasis.isBlockCompletePartialPencil`.
- `Matrix.pencilBlockComplProjector`, `Matrix.pencilBlockComplProjector_def`,
  `Matrix.pencilBlockComplProjector_mul_self`,
  `Matrix.IsBlockCompletePartialPencil.sylvester_gauge_invariant`,
  `Matrix.IsBlockCompletePartialPencil.exists_sylvester_eq_iff`,
  `Matrix.IsBlockCompletePartialPencil.pencilBlockComplProjector_mul_innerInverse_eq_pinv`,
  `Matrix.IsBlockCompletePartialPencil.sylvester_canonical_eq_pinv`.
- `Matrix.partialEigForwardVal`, `Matrix.partialEigForwardVec`,
  `Matrix.partialEigBackwardA`, `Matrix.partialEigBackwardM`,
  `Matrix.trace_backward_eq_forward_of_sylvester`,
  `Matrix.IsPartialPencilDecomp.hasDerivAt_partialPencil_eq`,
  `Matrix.IsPartialPencilDecomp.trace_backward_eq_deriv_of_hasDerivAt`,
  `Matrix.partialEig_fin_three_witness`.
-/

@[expose] public section

noncomputable section

namespace Matrix

open scoped Matrix Topology
open PaperLib.Matrix (IsPencilEigenbasis IsPencilEigenpair isPencilEigenbasis_iff
  isPencilEigenpair_iff pencilProjector pencilProjector_def pencilProjector_mulVec)

/-! ### 1. Degeneracy Mask and Hadamard–Trace Duality -/

section DegeneracyMask

variable {k R : Type*}

section MaskDef

variable [DecidableEq R] [Zero R] [One R]

/-- Spectral degeneracy mask `D : Matrix k k R` for an eigenvalue vector `lam : k → R`, with
entries `D i j = 1` when `lam i = lam j` and `0` otherwise. -/
def degeneracyMask (lam : k → R) : Matrix k k R :=
  Matrix.of fun i j ↦ if lam i = lam j then 1 else 0

/-- Definitional expansion of `Matrix.degeneracyMask`. -/
theorem degeneracyMask_def (lam : k → R) :
    degeneracyMask lam = Matrix.of fun i j ↦ if lam i = lam j then 1 else 0 := rfl

@[simp, grind =]
theorem degeneracyMask_apply (lam : k → R) (i j : k) :
    degeneracyMask lam i j = if lam i = lam j then 1 else 0 := rfl

@[grind =]
theorem degeneracyMask_apply_self (lam : k → R) (i : k) :
    degeneracyMask lam i i = 1 := by simp

theorem isSymm_degeneracyMask (lam : k → R) : (degeneracyMask lam).IsSymm := by
  ext i j; simp [eq_comm]

theorem transpose_degeneracyMask (lam : k → R) :
    (degeneracyMask lam)ᵀ = degeneracyMask lam :=
  isSymm_degeneracyMask lam

end MaskDef

section MaskAlgebra

variable [DecidableEq R] [MulZeroOneClass R]

@[simp, grind =]
theorem hadamard_degeneracyMask_self (lam : k → R) :
    degeneracyMask lam ⊙ degeneracyMask lam = degeneracyMask lam := by
  ext i j; by_cases h : lam i = lam j <;> simp [h]

@[simp, grind =]
theorem degeneracyMask_hadamard_one [DecidableEq k] (lam : k → R) :
    degeneracyMask lam ⊙ (1 : Matrix k k R) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

@[simp, grind =]
theorem one_hadamard_degeneracyMask [DecidableEq k] (lam : k → R) :
    (1 : Matrix k k R) ⊙ degeneracyMask lam = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

theorem degeneracyMask_eq_one_of_injective [DecidableEq k] {lam : k → R}
    (hlam : Function.Injective lam) : degeneracyMask lam = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, hlam.eq_iff, Matrix.one_apply]

theorem hadamard_degeneracyMask_hadamard_self (lam : k → R) (A : Matrix k k R) :
    degeneracyMask lam ⊙ (degeneracyMask lam ⊙ A) = degeneracyMask lam ⊙ A := by
  ext i j; by_cases h : lam i = lam j <;> simp [h]

end MaskAlgebra

section MaskCommRing

variable [DecidableEq R] [CommRing R]

theorem degeneracyMask_mul_sub_eq_zero (lam : k → R) (i j : k) :
    degeneracyMask lam i j * (lam i - lam j) = 0 := by
  by_cases h : lam i = lam j <;> simp [h]

theorem diagonal_mul_degeneracyMask_hadamard [Fintype k] [DecidableEq k]
    (lam : k → R) (A : Matrix k k R) :
    diagonal lam * (degeneracyMask lam ⊙ A) = (degeneracyMask lam ⊙ A) * diagonal lam := by
  ext i j
  simp only [diagonal_mul, mul_diagonal, hadamard_apply, degeneracyMask_apply]
  by_cases h : lam i = lam j
  · simp [h, mul_comm]
  · simp [h]

theorem hadamard_sub_one_degeneracyMask_eq_zero_iff [DecidableEq k]
    (lam : k → R) (A : Matrix k k R) :
    (degeneracyMask lam - 1) ⊙ A = 0 ↔ ∀ i j, lam i = lam j → i ≠ j → A i j = 0 := by
  constructor
  · intro h i j hlam hij
    have hij' := congr_fun₂ h i j
    simpa [hlam, hij] using hij'
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hlam : lam i = lam j
      · simp [hij, hlam, h i j hlam hij]
      · simp [hij, hlam]

theorem hadamard_degeneracyMask_eq_one_hadamard_iff [DecidableEq k]
    (lam : k → R) (A : Matrix k k R) :
    degeneracyMask lam ⊙ A = 1 ⊙ A ↔ (degeneracyMask lam - 1) ⊙ A = 0 := by
  have hsub : (degeneracyMask lam - 1) ⊙ A = degeneracyMask lam ⊙ A - 1 ⊙ A := by
    ext i j; simp [sub_mul]
  rw [hsub, sub_eq_zero]

end MaskCommRing

end DegeneracyMask

section HadamardTrace

variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]

/-- **Frobenius inner-product self-adjointness of Hadamard masking**:
`trace (Aᵀ * (W ⊙ B)) = trace ((W ⊙ A)ᵀ * B)`. -/
theorem trace_transpose_mul_hadamard_eq (A W B : Matrix m n R) :
    trace (Aᵀ * (W ⊙ B)) = trace ((W ⊙ A)ᵀ * B) := by
  dsimp only [trace, diag_apply]
  simp_rw [Matrix.mul_apply, transpose_apply, hadamard_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Symmetric Hadamard–trace pairing**:
`trace ((W ⊙ A) * Bᵀ) = trace (A * (W ⊙ B)ᵀ)`. -/
theorem trace_hadamard_mul_transpose_eq (A W B : Matrix m n R) :
    trace ((W ⊙ A) * Bᵀ) = trace (A * (W ⊙ B)ᵀ) := by
  dsimp only [trace, diag_apply]
  simp_rw [Matrix.mul_apply, transpose_apply, hadamard_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetry of Hadamard masking against `1` under trace:
`trace (Aᵀ * (1 ⊙ B)) = trace ((1 ⊙ A)ᵀ * B)`. -/
theorem trace_transpose_mul_one_hadamard_eq [DecidableEq n] (A B : Matrix n n R) :
    trace (Aᵀ * (1 ⊙ B)) = trace ((1 ⊙ A)ᵀ * B) :=
  trace_transpose_mul_hadamard_eq A 1 B

/-- **Trace with a diagonal matrix on the left**: `trace (diagonal d * A) = ∑ i, d i * A i i`. -/
theorem trace_diagonal_mul_eq [DecidableEq n] (d : n → R) (A : Matrix n n R) :
    trace (diagonal d * A) = ∑ i, d i * A i i := by
  simp [trace, diagonal_mul]

/-- **Trace with a diagonal matrix on the right**: `trace (A * diagonal d) = ∑ i, A i i * d i`. -/
theorem trace_mul_diagonal_eq [DecidableEq n] (A : Matrix n n R) (d : n → R) :
    trace (A * diagonal d) = ∑ i, A i i * d i := by
  simp [trace, mul_diagonal]

/-- **Trace preservation of `1 ⊙ ·` against any diagonal matrix on the left**. -/
theorem trace_diagonal_mul_one_hadamard [DecidableEq n] (d : n → R) (A : Matrix n n R) :
    trace (diagonal d * (1 ⊙ A)) = trace (diagonal d * A) := by
  simp [trace_diagonal_mul_eq, one_hadamard]

/-- **Trace preservation of `1 ⊙ ·` against any diagonal matrix on the right**. -/
theorem trace_one_hadamard_mul_diagonal [DecidableEq n] (A : Matrix n n R) (d : n → R) :
    trace ((1 ⊙ A) * diagonal d) = trace (A * diagonal d) := by
  simp [trace_mul_diagonal_eq, one_hadamard]

end HadamardTrace

section HadamardTraceCommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Diagonal-cancellation trace identity**: if `1 ⊙ A = 0` and `1 ⊙ B = B`, then
`trace (Aᵀ * B) = 0`. -/
theorem trace_transpose_mul_eq_zero_of_one_hadamard_eq_zero {A B : Matrix n n R}
    (hA : (1 : Matrix n n R) ⊙ A = 0) (hB : (1 : Matrix n n R) ⊙ B = B) :
    trace (Aᵀ * B) = 0 := by
  rw [← hB, trace_transpose_mul_one_hadamard_eq, hA, transpose_zero, zero_mul, trace_zero]

/-- **Degeneracy-block skew-annihilation (2-torsion form)**: if
`(degeneracyMask lam - 1) ⊙ (A - Aᵀ) = 0`, `degeneracyMask lam ⊙ S = S`, and `Sᵀ = -S`, then
`2 * trace (Aᵀ * S) = 0`. -/
theorem two_mul_trace_transpose_mul_eq_zero_of_skew [DecidableEq R] (lam : n → R)
    {A S : Matrix n n R}
    (hA : (degeneracyMask lam - 1) ⊙ (A - Aᵀ) = 0)
    (hS_mask : degeneracyMask lam ⊙ S = S) (hS_skew : Sᵀ = -S) :
    2 * trace (Aᵀ * S) = 0 := by
  have h1 : (1 : Matrix n n R) ⊙ (A - Aᵀ) = 0 := by
    rw [one_hadamard_eq_zero_iff]; ext i; simp
  have hD : degeneracyMask lam ⊙ (A - Aᵀ) = 0 := by
    have hadd : degeneracyMask lam ⊙ (A - Aᵀ) =
        (degeneracyMask lam - 1) ⊙ (A - Aᵀ) + (1 : Matrix n n R) ⊙ (A - Aᵀ) := by
      ext i j; simp only [hadamard_apply, Matrix.sub_apply, Matrix.add_apply]; ring
    rw [hadd, hA, h1, add_zero]
  have hdiff : trace ((A - Aᵀ)ᵀ * S) = 0 := by
    rw [← hS_mask, trace_transpose_mul_hadamard_eq, hD, transpose_zero, zero_mul, trace_zero]
  have hsym : trace (A * S) = -trace (Aᵀ * S) := by
    rw [← trace_transpose (A * S), transpose_mul, hS_skew, Matrix.neg_mul, trace_neg,
      trace_mul_comm]
  rw [transpose_sub, transpose_transpose, Matrix.sub_mul, trace_sub, hsym, sub_neg_eq_add,
    ← two_mul] at hdiff
  exact hdiff

/-- **Degeneracy-block skew-annihilation**: over a torsion-free ring (e.g. `ℝ`), if
`(degeneracyMask lam - 1) ⊙ (A - Aᵀ) = 0`, `degeneracyMask lam ⊙ S = S`, and `Sᵀ = -S`, then
`trace (Aᵀ * S) = 0`. -/
theorem trace_transpose_mul_eq_zero_of_skew [DecidableEq R] [IsAddTorsionFree R]
    (lam : n → R) {A S : Matrix n n R}
    (hA : (degeneracyMask lam - 1) ⊙ (A - Aᵀ) = 0)
    (hS_mask : degeneracyMask lam ⊙ S = S) (hS_skew : Sᵀ = -S) :
    trace (Aᵀ * S) = 0 := by
  have h2 := two_mul_trace_transpose_mul_eq_zero_of_skew lam hA hS_mask hS_skew
  have hns : (2 : ℕ) • trace (Aᵀ * S) = (2 : ℕ) • 0 := by simpa [nsmul_eq_mul] using h2
  exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (add_comm _ _) hns

end HadamardTraceCommRing

/-! ### 2. Partial Generalized Eigendecompositions and Block-Completeness -/

section PartialPencilDefs

variable {n k R : Type*} [Fintype n] [Fintype k]

/-- `IsPartialPencilDecomp A M X lam` states that `X : Matrix n k R` is an `M`-orthonormal
partial eigenbasis of the matrix pencil `(A, M)` with eigenvalues `lam : k → R`, i.e.,
`A * X = M * X * diagonal lam` and `Xᵀ * M * X = 1`. -/
def IsPartialPencilDecomp [Semiring R] [DecidableEq k]
    (A M : Matrix n n R) (X : Matrix n k R) (lam : k → R) : Prop :=
  A * X = M * X * diagonal lam ∧ Xᵀ * M * X = 1

/-- Definitional expansion of `Matrix.IsPartialPencilDecomp`. -/
theorem isPartialPencilDecomp_def [Semiring R] [DecidableEq k]
    (A M : Matrix n n R) (X : Matrix n k R) (lam : k → R) :
    IsPartialPencilDecomp A M X lam = (A * X = M * X * diagonal lam ∧ Xᵀ * M * X = 1) := rfl

@[simp, grind =]
theorem isPartialPencilDecomp_iff [Semiring R] [DecidableEq k]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R} :
    IsPartialPencilDecomp A M X lam ↔ A * X = M * X * diagonal lam ∧ Xᵀ * M * X = 1 := Iff.rfl

/-- `IsBlockCompletePartialPencil A M X lam` strengthens `IsPartialPencilDecomp` with spectral
block-completeness: every `(A, M)`-eigenvector `v` at any retrieved eigenvalue `lam j` lies in
the column space of `X` (`pencilProjector M X *ᵥ v = v`). -/
def IsBlockCompletePartialPencil [Semiring R] [DecidableEq k]
    (A M : Matrix n n R) (X : Matrix n k R) (lam : k → R) : Prop :=
  IsPartialPencilDecomp A M X lam ∧
    ∀ (j : k) (v : n → R), A *ᵥ v = lam j • (M *ᵥ v) → pencilProjector M X *ᵥ v = v

/-- Definitional expansion of `Matrix.IsBlockCompletePartialPencil`. -/
theorem isBlockCompletePartialPencil_def [Semiring R] [DecidableEq k]
    (A M : Matrix n n R) (X : Matrix n k R) (lam : k → R) :
    IsBlockCompletePartialPencil A M X lam =
      (IsPartialPencilDecomp A M X lam ∧
        ∀ (j : k) (v : n → R), A *ᵥ v = lam j • (M *ᵥ v) → pencilProjector M X *ᵥ v = v) := rfl

@[simp, grind =]
theorem isBlockCompletePartialPencil_iff [Semiring R] [DecidableEq k]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R} :
    IsBlockCompletePartialPencil A M X lam ↔
      IsPartialPencilDecomp A M X lam ∧
        ∀ (j : k) (v : n → R), A *ᵥ v = lam j • (M *ᵥ v) → pencilProjector M X *ᵥ v = v :=
  Iff.rfl

/-- Projects `IsBlockCompletePartialPencil` to `IsPartialPencilDecomp`. -/
theorem IsBlockCompletePartialPencil.isPartialPencilDecomp [Semiring R] [DecidableEq k]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R}
    (h : IsBlockCompletePartialPencil A M X lam) : IsPartialPencilDecomp A M X lam := h.1

end PartialPencilDefs

section PartialPencilAlgebra

variable {n k R : Type*} [Fintype n] [Fintype k] [DecidableEq k]

theorem IsPartialPencilDecomp.transpose_mul_mul_left [Semiring R]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R}
    (h : IsPartialPencilDecomp A M X lam) : Xᵀ * A * X = diagonal lam := by
  rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc Xᵀ (M * X), ← Matrix.mul_assoc Xᵀ M X, h.2,
    Matrix.one_mul]

theorem IsPartialPencilDecomp.mulVec_col [CommSemiring R]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R}
    (h : IsPartialPencilDecomp A M X lam) (j : k) :
    A *ᵥ (fun i ↦ X i j) = lam j • (M *ᵥ (fun i ↦ X i j)) := by
  ext p
  have hentry := congr_fun₂ h.1 p j
  rw [mul_diagonal] at hentry
  simpa only [Matrix.mul_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_comm (lam j)] using hentry

theorem IsPartialPencilDecomp.col_dotProduct_mulVec_col [CommSemiring R]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R}
    (h : IsPartialPencilDecomp A M X lam) (j l : k) :
    (fun i ↦ X i j) ⬝ᵥ (M *ᵥ fun i ↦ X i l) = if j = l then 1 else 0 := by
  have hentry := congr_fun₂ h.2 j l
  rw [Matrix.mul_assoc, Matrix.one_apply] at hentry
  simpa only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct] using hentry

theorem IsPartialPencilDecomp.col_ne_zero [CommSemiring R] [Nontrivial R]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R}
    (h : IsPartialPencilDecomp A M X lam) (j : k) : (fun i ↦ X i j) ≠ 0 := fun hz ↦ by
  have h1 := h.col_dotProduct_mulVec_col j j
  rw [hz, zero_dotProduct] at h1
  simp only [↓reduceIte] at h1
  exact zero_ne_one h1

theorem IsPartialPencilDecomp.isPencilEigenpair [CommSemiring R] [Nontrivial R]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R}
    (h : IsPartialPencilDecomp A M X lam) (j : k) :
    IsPencilEigenpair A M (lam j) (fun i ↦ X i j) :=
  isPencilEigenpair_iff.mpr ⟨h.col_ne_zero j, h.mulVec_col j⟩

/-- Injectively selecting any subset `e : k → n` of columns from a full `IsPencilEigenbasis`
produces a partial generalized eigendecomposition `IsPartialPencilDecomp`. -/
theorem IsPencilEigenbasis.isPartialPencilDecomp [CommRing R] [DecidableEq n]
    {A M V : Matrix n n R} {d : n → R} (h : IsPencilEigenbasis A M V d)
    {e : k → n} (he : Function.Injective e) :
    IsPartialPencilDecomp A M (V.submatrix id e) (d ∘ e) := by
  refine ⟨?_, h.transpose_submatrix_mul_mul_eq_one he⟩
  ext p j
  have hm := congr_fun₂ h.mul_eq_mul_diagonal p (e j)
  rw [mul_diagonal] at hm
  simp only [Matrix.mul_apply] at hm
  rw [Matrix.mul_apply, mul_diagonal, Matrix.mul_apply]
  simpa only [submatrix_apply, id_eq, Function.comp_apply] using hm

/-- Selecting a block-complete subset of eigenvalues from a full `IsPencilEigenbasis` (every
unselected index has eigenvalue distinct from all selected eigenvalues) yields
`IsBlockCompletePartialPencil`. -/
theorem IsPencilEigenbasis.isBlockCompletePartialPencil [CommRing R] [IsDomain R] [DecidableEq n]
    {A M V : Matrix n n R} {d : n → R} (h : IsPencilEigenbasis A M V d)
    {e : k → n} (he : Function.Injective e)
    (hcomp : ∀ i : n, ∀ j : k, d i = d (e j) → i ∈ Set.range e) :
    IsBlockCompletePartialPencil A M (V.submatrix id e) (d ∘ e) := by
  refine ⟨IsPencilEigenbasis.isPartialPencilDecomp h he, fun j v hv ↦ ?_⟩
  obtain ⟨hVtM_V, hVtAV⟩ := isPencilEigenbasis_iff.mp h
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp h.isUnit
  have hVVM : V * (Vᵀ * M) = 1 := by
    calc V * (Vᵀ * M) = (V * (Vᵀ * M * V)) * V⁻¹ := by
          simp only [Matrix.mul_assoc, mul_nonsing_inv V hV_det, Matrix.mul_one]
      _ = 1 := by rw [hVtM_V, Matrix.mul_one, mul_nonsing_inv V hV_det]
  let c : n → R := Vᵀ *ᵥ (M *ᵥ v)
  have hv_eq : V *ᵥ c = v := by
    change V *ᵥ (Vᵀ *ᵥ (M *ᵥ v)) = v
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc V Vᵀ M, hVVM, one_mulVec]
  have hdiag_c : diagonal d *ᵥ c = d (e j) • c := by
    calc diagonal d *ᵥ c = (Vᵀ * A * V) *ᵥ c := by rw [hVtAV]
      _ = Vᵀ *ᵥ (A *ᵥ (V *ᵥ c)) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = Vᵀ *ᵥ (d (e j) • (M *ᵥ v)) := by rw [hv_eq, hv]; rfl
      _ = d (e j) • c := by rw [mulVec_smul]
  have hc_zero : ∀ i : n, i ∉ Set.range e → c i = 0 := fun i hi ↦ by
    have hci := congr_fun hdiag_c i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hci
    have hsub : (d i - d (e j)) * c i = 0 := by linear_combination hci
    exact (mul_eq_zero.mp hsub).resolve_left fun hd ↦ hi (hcomp i j (sub_eq_zero.mp hd))
  have hsum : V *ᵥ c = ∑ a : k, c (e a) • (fun p ↦ V p (e a)) := by
    have hvec : V *ᵥ c = ∑ i : n, c i • (fun p ↦ V p i) := by
      ext p; simp [mulVec, dotProduct, mul_comm]
    rw [hvec, ← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ))
      fun i _ hi ↦ by rw [hc_zero i (by simpa [Set.mem_range] using hi), zero_smul]]
    rw [Finset.sum_image fun x _ y _ hxy ↦ he hxy]
  rw [pencilProjector_mulVec M (V.submatrix id e) v]
  have hcoeff : ∀ a : k, (fun p ↦ V.submatrix id e p a) ⬝ᵥ (M *ᵥ v) = c (e a) := fun a ↦ by
    simp only [c, submatrix_apply, id_eq, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  simp_rw [hcoeff]; rw [← hv_eq, hsum]; rfl

/-- Every full `IsPencilEigenbasis` (`k = n`, `e = id`) is automatically block-complete. -/
theorem IsPencilEigenbasis.isBlockCompletePartialPencil_self [CommRing R] [IsDomain R]
    [DecidableEq n] {A M V : Matrix n n R} {d : n → R} (h : IsPencilEigenbasis A M V d) :
    IsBlockCompletePartialPencil A M V d := by
  simpa [submatrix_id_id] using
    IsPencilEigenbasis.isBlockCompletePartialPencil h (e := id) Function.injective_id
      fun i _ _ ↦ ⟨i, rfl⟩

/-- **Block-completeness implies `ker(A - lam j • M) ⊆ col X` with zero off-block
coordinates**: if `IsBlockCompletePartialPencil A M X lam` over a domain and
`A *ᵥ v = lam j • (M *ᵥ v)`, then `v = X *ᵥ (Xᵀ *ᵥ (M *ᵥ v))` and `(Xᵀ *ᵥ (M *ᵥ v)) i = 0`
whenever `lam i ≠ lam j`. -/
theorem IsBlockCompletePartialPencil.eq_mulVec_and_coord_eq_zero [CommRing R] [IsDomain R]
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R}
    (h : IsBlockCompletePartialPencil A M X lam) {j : k} {v : n → R}
    (hv : A *ᵥ v = lam j • (M *ᵥ v)) :
    v = X *ᵥ (Xᵀ *ᵥ (M *ᵥ v)) ∧
      ∀ i : k, lam i ≠ lam j → (Xᵀ *ᵥ (M *ᵥ v)) i = 0 := by
  have hv_proj : pencilProjector M X *ᵥ v = v := h.2 j v hv
  have hv_eq : v = X *ᵥ (Xᵀ *ᵥ (M *ᵥ v)) := by
    conv_lhs => rw [← hv_proj, pencilProjector_def, ← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨hv_eq, fun i hi ↦ ?_⟩
  have hdiag : diagonal lam *ᵥ (Xᵀ *ᵥ (M *ᵥ v)) = lam j • (Xᵀ *ᵥ (M *ᵥ v)) := by
    calc diagonal lam *ᵥ (Xᵀ *ᵥ (M *ᵥ v))
        = (Xᵀ * A * X) *ᵥ (Xᵀ *ᵥ (M *ᵥ v)) := by rw [h.1.transpose_mul_mul_left]
      _ = Xᵀ *ᵥ (A *ᵥ (X *ᵥ (Xᵀ *ᵥ (M *ᵥ v)))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = Xᵀ *ᵥ (A *ᵥ v) := by rw [← hv_eq]
      _ = lam j • (Xᵀ *ᵥ (M *ᵥ v)) := by rw [hv, mulVec_smul]
  have hci := congr_fun hdiag i
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hci
  have hsub : (lam i - lam j) * (Xᵀ *ᵥ (M *ᵥ v)) i = 0 := by linear_combination hci
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hi)

end PartialPencilAlgebra

/-! ### 3. Block-Complement Projectors, Sylvester Solvability, and Pseudoinverse Invariance -/

section BlockComplementProjector

variable {n k R : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] [DecidableEq R]

section RingProj

variable [CommRing R]

/-- Oblique `M`-orthogonal projector `1 - X * diagonal (degeneracyMask lam · j) * Xᵀ * M` onto
the `M`-orthogonal complement of the `lam j`-eigenspace within `col X`. -/
def pencilBlockComplProjector (M : Matrix n n R) (X : Matrix n k R) (lam : k → R) (j : k) :
    Matrix n n R :=
  1 - X * diagonal (fun i ↦ degeneracyMask lam i j) * Xᵀ * M

/-- Definitional expansion of `Matrix.pencilBlockComplProjector`. -/
theorem pencilBlockComplProjector_def (M : Matrix n n R) (X : Matrix n k R) (lam : k → R)
    (j : k) :
    pencilBlockComplProjector M X lam j =
      1 - X * diagonal (fun i ↦ degeneracyMask lam i j) * Xᵀ * M := rfl

theorem pencilBlockComplProjector_transpose (M : Matrix n n R) (hM : M.IsSymm)
    (X : Matrix n k R) (lam : k → R) (j : k) :
    (pencilBlockComplProjector M X lam j)ᵀ =
      1 - M * X * diagonal (fun i ↦ degeneracyMask lam i j) * Xᵀ := by
  simp only [pencilBlockComplProjector_def, transpose_sub, transpose_one, transpose_mul,
    transpose_transpose, diagonal_transpose, hM.eq, Matrix.mul_assoc]

/-- Idempotence of `pencilBlockComplProjector M X lam j` when `Xᵀ * M * X = 1`. -/
theorem pencilBlockComplProjector_mul_self {M : Matrix n n R} {X : Matrix n k R}
    (hX : Xᵀ * M * X = 1) (lam : k → R) (j : k) :
    pencilBlockComplProjector M X lam j * pencilBlockComplProjector M X lam j =
      pencilBlockComplProjector M X lam j := by
  let D_j : Matrix k k R := diagonal (fun i ↦ degeneracyMask lam i j)
  have hDD : D_j * D_j = D_j := by
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    by_cases h : lam i = lam j <;> simp [h]
  let P_j : Matrix n n R := X * D_j * Xᵀ * M
  have hPP : P_j * P_j = P_j := by
    calc P_j * P_j
        = X * D_j * (Xᵀ * M * X) * D_j * Xᵀ * M := by simp only [P_j, Matrix.mul_assoc]
      _ = X * (D_j * D_j) * Xᵀ * M := by
          rw [hX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P_j := by rw [hDD]
  change (1 - P_j) * (1 - P_j) = 1 - P_j
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
  abel

/-- Left absorption `(A - lam j • M) * pencilBlockComplProjector M X lam j = A - lam j • M` under
`IsPartialPencilDecomp A M X lam`. -/
theorem IsPartialPencilDecomp.sub_smul_mul_pencilBlockComplProjector
    {A M : Matrix n n R} {X : Matrix n k R} {lam : k → R}
    (h : IsPartialPencilDecomp A M X lam) (j : k) :
    (A - lam j • M) * pencilBlockComplProjector M X lam j = A - lam j • M := by
  have hkill : (A - lam j • M) * (X * diagonal (fun i ↦ degeneracyMask lam i j)) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.sub_mul, h.1, Matrix.smul_mul]
    have hdiag : M * X * diagonal lam - lam j • (M * X) =
        M * X * diagonal (fun i ↦ lam i - lam j) := by
      ext p a
      rw [Matrix.sub_apply, mul_diagonal, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiag, Matrix.mul_assoc, diagonal_mul_diagonal]
    have hz : diagonal (fun i ↦ (lam i - lam j) * degeneracyMask lam i j) = (0 : Matrix k k R) := by
      ext a b
      by_cases hab : a = b
      · subst hab; by_cases hij : lam a = lam j <;> simp [hij]
      · simp [hab]
    rw [hz, Matrix.mul_zero]
  rw [pencilBlockComplProjector_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hkill, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- Right absorption `(pencilBlockComplProjector M X lam j)ᵀ * (A - lam j • M) = A - lam j • M`
when `A.IsSymm`, `M.IsSymm`, and `IsPartialPencilDecomp A M X lam`. -/
theorem IsPartialPencilDecomp.transpose_pencilBlockComplProjector_mul_sub_smul
    {A M : Matrix n n R} (hA : A.IsSymm) (hM : M.IsSymm) {X : Matrix n k R} {lam : k → R}
    (h : IsPartialPencilDecomp A M X lam) (j : k) :
    (pencilBlockComplProjector M X lam j)ᵀ * (A - lam j • M) = A - lam j • M := by
  have hB : (A - lam j • M).IsSymm := hA.sub (hM.smul (lam j))
  calc (pencilBlockComplProjector M X lam j)ᵀ * (A - lam j • M)
      = (pencilBlockComplProjector M X lam j)ᵀ * (A - lam j • M)ᵀ := by rw [hB.eq]
    _ = ((A - lam j • M) * pencilBlockComplProjector M X lam j)ᵀ := (transpose_mul _ _).symm
    _ = (A - lam j • M)ᵀ := by rw [h.sub_smul_mul_pencilBlockComplProjector j]
    _ = A - lam j • M := hB.eq

/-- **Annihilation of degenerate-block `M`-coordinates by `pencilBlockComplProjector`**: for any
vector `w`, the `i`-th coordinate of `Xᵀ *ᵥ (M *ᵥ (pencilBlockComplProjector M X lam j *ᵥ w))`
vanishes whenever `lam i = lam j`. -/
theorem transpose_mulVec_mul_pencilBlockComplProjector_eq_zero {M : Matrix n n R}
    {X : Matrix n k R} (hX : Xᵀ * M * X = 1) (lam : k → R) (j : k) (w : n → R) {i : k}
    (hi : lam i = lam j) :
    (Xᵀ *ᵥ (M *ᵥ (pencilBlockComplProjector M X lam j *ᵥ w))) i = 0 := by
  rw [pencilBlockComplProjector_def, sub_mulVec, one_mulVec, mulVec_sub, mulVec_sub]
  have hprod : Xᵀ *ᵥ (M *ᵥ ((X * diagonal (fun a ↦ degeneracyMask lam a j) * Xᵀ * M) *ᵥ w)) =
      diagonal (fun a ↦ degeneracyMask lam a j) *ᵥ (Xᵀ *ᵥ (M *ᵥ w)) := by
    calc Xᵀ *ᵥ (M *ᵥ ((X * diagonal (fun a ↦ degeneracyMask lam a j) * Xᵀ * M) *ᵥ w))
        = (Xᵀ * M * X * diagonal (fun a ↦ degeneracyMask lam a j) * Xᵀ * M) *ᵥ w := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (diagonal (fun a ↦ degeneracyMask lam a j) * Xᵀ * M) *ᵥ w := by
          rw [hX, Matrix.one_mul]
      _ = diagonal (fun a ↦ degeneracyMask lam a j) *ᵥ (Xᵀ *ᵥ (M *ᵥ w)) := by
          simp only [← mulVec_mulVec]
  rw [hprod]
  simp only [Pi.sub_apply, mulVec_diagonal, degeneracyMask_apply, hi, ↓reduceIte, one_mul,
    sub_self]

/-- **Column-orthogonality of `(pencilBlockComplProjector M X lam j)ᵀ *ᵥ w`** against every column
`col X i` with `lam i = lam j`. -/
theorem col_dotProduct_transpose_pencilBlockComplProjector_mulVec {M : Matrix n n R}
    (hM : M.IsSymm) {X : Matrix n k R} (hX : Xᵀ * M * X = 1) (lam : k → R) (j : k)
    (w : n → R) {i : k} (hi : lam i = lam j) :
    (fun p ↦ X p i) ⬝ᵥ ((pencilBlockComplProjector M X lam j)ᵀ *ᵥ w) = 0 := by
  have hrow : Xᵀ *ᵥ ((pencilBlockComplProjector M X lam j)ᵀ *ᵥ w) =
      Xᵀ *ᵥ w - diagonal (fun a ↦ degeneracyMask lam a j) *ᵥ (Xᵀ *ᵥ w) := by
    rw [pencilBlockComplProjector_transpose M hM X lam j, sub_mulVec, one_mulVec, mulVec_sub]
    congr 1
    calc Xᵀ *ᵥ ((M * X * diagonal (fun a ↦ degeneracyMask lam a j) * Xᵀ) *ᵥ w)
        = (Xᵀ * M * X * diagonal (fun a ↦ degeneracyMask lam a j) * Xᵀ) *ᵥ w := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (diagonal (fun a ↦ degeneracyMask lam a j) * Xᵀ) *ᵥ w := by
          rw [hX, Matrix.one_mul]
      _ = diagonal (fun a ↦ degeneracyMask lam a j) *ᵥ (Xᵀ *ᵥ w) := by
          rw [← mulVec_mulVec]
  have hdot : (fun p ↦ X p i) ⬝ᵥ ((pencilBlockComplProjector M X lam j)ᵀ *ᵥ w) =
      (Xᵀ *ᵥ ((pencilBlockComplProjector M X lam j)ᵀ *ᵥ w)) i := by
    simp [mulVec, dotProduct]
  rw [hdot, hrow]
  simp only [Pi.sub_apply, mulVec_diagonal, degeneracyMask_apply, hi, ↓reduceIte, one_mul,
    sub_self]

/-- If `(fun p ↦ X p i) ⬝ᵥ r = 0` for all `i` with `lam i = lam j`, then
`(pencilBlockComplProjector M X lam j)ᵀ *ᵥ r = r`. -/
theorem transpose_pencilBlockComplProjector_mulVec_of_ortho {M : Matrix n n R} (hM : M.IsSymm)
    (X : Matrix n k R) (lam : k → R) (j : k) {r : n → R}
    (hr : ∀ i : k, lam i = lam j → (fun p ↦ X p i) ⬝ᵥ r = 0) :
    (pencilBlockComplProjector M X lam j)ᵀ *ᵥ r = r := by
  rw [pencilBlockComplProjector_transpose M hM X lam j, sub_mulVec, one_mulVec]
  have hzero : diagonal (fun i ↦ degeneracyMask lam i j) *ᵥ (Xᵀ *ᵥ r) = 0 := by
    ext i
    rw [mulVec_diagonal]
    by_cases hi : lam i = lam j
    · have hdot : (Xᵀ *ᵥ r) i = (fun p ↦ X p i) ⬝ᵥ r := by simp [mulVec, dotProduct]
      rw [hdot, hr i hi, mul_zero]; rfl
    · simp [hi]
  have hprod : (M * X * diagonal (fun i ↦ degeneracyMask lam i j) * Xᵀ) *ᵥ r = 0 := by
    calc (M * X * diagonal (fun i ↦ degeneracyMask lam i j) * Xᵀ) *ᵥ r
        = (M * X) *ᵥ (diagonal (fun i ↦ degeneracyMask lam i j) *ᵥ (Xᵀ *ᵥ r)) := by
          simp only [← mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hzero, mulVec_zero]
  rw [hprod, sub_zero]

/-- Columnwise formula for `Y - X * (degeneracyMask lam ⊙ (Xᵀ * M * Y))` at column `j`:
equals `pencilBlockComplProjector M X lam j *ᵥ (fun p ↦ Y p j)`. -/
theorem sub_mul_hadamard_degeneracyMask_col (M : Matrix n n R) (X Y : Matrix n k R)
    (lam : k → R) (j : k) :
    (fun p ↦ (Y - X * (degeneracyMask lam ⊙ (Xᵀ * M * Y))) p j) =
      pencilBlockComplProjector M X lam j *ᵥ (fun p ↦ Y p j) := by
  ext p
  have hmv : X *ᵥ (diagonal (fun i ↦ degeneracyMask lam i j) *ᵥ
        (Xᵀ *ᵥ (M *ᵥ fun p ↦ Y p j))) =
      (X * diagonal (fun i ↦ degeneracyMask lam i j) * Xᵀ * M) *ᵥ (fun p ↦ Y p j) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [pencilBlockComplProjector_def, sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.sub_apply, ← hmv]
  congr 1
  rw [Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mulVec_diagonal, hadamard_apply, degeneracyMask_apply]
  by_cases ha : lam a = lam j
  · simp only [ha, ↓reduceIte, one_mul, mulVec, dotProduct, Matrix.mul_apply, transpose_apply]
    congr 1; simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  · simp [ha]

omit [DecidableEq n] in
/-- **Gauge-invariance of the projected Sylvester solution** (algebraic, over any integral domain):
if `IsBlockCompletePartialPencil A M X lam` and `Y₁, Y₂ : Matrix n k R` solve the same Sylvester
equation `A * Y₁ - M * Y₁ * diagonal lam = A * Y₂ - M * Y₂ * diagonal lam`, then
`Y₁ - X * (degeneracyMask lam ⊙ (Xᵀ * M * Y₁)) = Y₂ - X * (degeneracyMask lam ⊙ (Xᵀ * M * Y₂))`. -/
theorem IsBlockCompletePartialPencil.sylvester_gauge_invariant [IsDomain R]
    {A M : Matrix n n R} {X Y₁ Y₂ : Matrix n k R} {lam : k → R}
    (h : IsBlockCompletePartialPencil A M X lam)
    (hY : A * Y₁ - M * Y₁ * diagonal lam = A * Y₂ - M * Y₂ * diagonal lam) :
    Y₁ - X * (degeneracyMask lam ⊙ (Xᵀ * M * Y₁)) =
      Y₂ - X * (degeneracyMask lam ⊙ (Xᵀ * M * Y₂)) := by
  classical
  have hdiff : A * (Y₁ - Y₂) - M * (Y₁ - Y₂) * diagonal lam = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul]
    ext i j
    have hij := congr_fun₂ hY i j
    simp only [Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
    linear_combination hij
  ext p j
  have hcol : (A - lam j • M) *ᵥ (fun i ↦ (Y₁ - Y₂) i j) = 0 := by
    rw [sub_mulVec, smul_mulVec]
    ext i
    have hij := congr_fun₂ hdiff i j
    rw [Matrix.sub_apply, Matrix.mul_apply, mul_diagonal, Matrix.mul_apply,
      Matrix.zero_apply] at hij
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.zero_apply]
    rw [← hij, mul_comm (lam j)]
  have hv : A *ᵥ (fun i ↦ (Y₁ - Y₂) i j) = lam j • (M *ᵥ (fun i ↦ (Y₁ - Y₂) i j)) :=
    sub_eq_zero.mp (by simpa only [sub_mulVec, smul_mulVec] using hcol)
  obtain ⟨hv_eq, hcoord⟩ := h.eq_mulVec_and_coord_eq_zero hv
  have hproj_zero : pencilBlockComplProjector M X lam j *ᵥ (fun i ↦ (Y₁ - Y₂) i j) = 0 := by
    rw [pencilBlockComplProjector_def, sub_mulVec, one_mulVec, sub_eq_zero]
    have hdiag : diagonal (fun a ↦ degeneracyMask lam a j) *ᵥ
          (Xᵀ *ᵥ (M *ᵥ fun i ↦ (Y₁ - Y₂) i j)) =
        Xᵀ *ᵥ (M *ᵥ fun i ↦ (Y₁ - Y₂) i j) := by
      ext a
      rw [mulVec_diagonal]
      by_cases ha : lam a = lam j
      · simp [ha]
      · simp only [degeneracyMask_apply, ha, ↓reduceIte, zero_mul]
        exact (hcoord a ha).symm
    calc (fun i ↦ (Y₁ - Y₂) i j)
        = X *ᵥ (Xᵀ *ᵥ (M *ᵥ fun i ↦ (Y₁ - Y₂) i j)) := hv_eq
      _ = X *ᵥ (diagonal (fun a ↦ degeneracyMask lam a j) *ᵥ
          (Xᵀ *ᵥ (M *ᵥ fun i ↦ (Y₁ - Y₂) i j))) := by rw [hdiag]
      _ = (X * diagonal (fun a ↦ degeneracyMask lam a j) * Xᵀ * M) *ᵥ
          (fun i ↦ (Y₁ - Y₂) i j) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hsub_had : degeneracyMask lam ⊙ (Xᵀ * M * (Y₁ - Y₂)) =
      degeneracyMask lam ⊙ (Xᵀ * M * Y₁) - degeneracyMask lam ⊙ (Xᵀ * M * Y₂) := by
    ext a b; simp [Matrix.mul_sub, mul_sub]
  have hp : (Y₁ - Y₂ - (X * (degeneracyMask lam ⊙ (Xᵀ * M * Y₁)) -
      X * (degeneracyMask lam ⊙ (Xᵀ * M * Y₂)))) p j = 0 := by
    have hp0 := congr_fun hproj_zero p
    rw [← sub_mul_hadamard_degeneracyMask_col, hsub_had, Matrix.mul_sub] at hp0
    exact hp0
  rw [Matrix.sub_apply, Matrix.sub_apply]
  simp only [Matrix.sub_apply] at hp
  exact sub_eq_zero.mp (by linear_combination hp)

end RingProj

end BlockComplementProjector

section RealSolvability

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

private lemma exists_mulVec_eq_iff_of_isSymm {B : Matrix n n ℝ} (hB : B.IsSymm)
    (r : n → ℝ) :
    (∃ y : n → ℝ, B *ᵥ y = r) ↔ ∀ v : n → ℝ, B *ᵥ v = 0 → v ⬝ᵥ r = 0 := by
  classical
  refine ⟨?_, fun horth ↦ ?_⟩
  · rintro ⟨y, rfl⟩ v hv
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, hv, zero_dotProduct]
  · refine ⟨B.pinv *ᵥ r, ?_⟩
    let v : n → ℝ := (1 - B * B.pinv) *ᵥ r
    have hsym : (1 - B * B.pinv).IsSymm :=
      isSymm_one.sub (isHermitian_mul_pinv B).isSymm
    have hBB : B * (1 - B * B.pinv) = 0 := by
      rw [← transpose_transpose (B * (1 - B * B.pinv)), transpose_mul, hsym.eq, hB.eq,
        Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self B, sub_self, transpose_zero]
    have hv : B *ᵥ v = 0 := by dsimp only [v]; rw [mulVec_mulVec, hBB, zero_mulVec]
    have hvr : v ⬝ᵥ r = 0 := horth v hv
    have hidem : (1 - B * B.pinv) * (1 - B * B.pinv) = 1 - B * B.pinv := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_assoc, mul_pinv_mul_self]
      abel
    have hdp : ∀ (P : Matrix n n ℝ) (x y : n → ℝ), (P *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Pᵀ *ᵥ y) :=
      fun P x y ↦ by rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have hvv : v ⬝ᵥ v = 0 := by
      calc v ⬝ᵥ v = r ⬝ᵥ ((1 - B * B.pinv)ᵀ *ᵥ v) := hdp _ _ _
        _ = r ⬝ᵥ (((1 - B * B.pinv) * (1 - B * B.pinv)) *ᵥ r) := by
            dsimp only [v]; rw [hsym.eq, mulVec_mulVec]
        _ = r ⬝ᵥ v := by rw [hidem]
        _ = v ⬝ᵥ r := dotProduct_comm _ _
        _ = 0 := hvr
    have hv0 : v = 0 := dotProduct_self_eq_zero.mp hvv
    have hr' := congr_arg (fun x ↦ r - x) hv0
    dsimp only [v] at hr'
    rw [sub_mulVec, one_mulVec, sub_sub_cancel, sub_zero, ← mulVec_mulVec] at hr'
    exact hr'

/-- **Fredholm solvability criterion for a single column of the partial pencil Sylvester
equation**: under `IsBlockCompletePartialPencil A M X lam` with `A.IsSymm` and `M.IsSymm`,
`(A - lam j • M) *ᵥ y = r` is solvable if and only if `(fun p ↦ X p i) ⬝ᵥ r = 0` for every `i`
with `lam i = lam j`. -/
theorem IsBlockCompletePartialPencil.exists_sub_smul_mulVec_eq_iff {A M : Matrix n n ℝ}
    (hA : A.IsSymm) (hM : M.IsSymm) {X : Matrix n k ℝ} {lam : k → ℝ}
    (h : IsBlockCompletePartialPencil A M X lam) (j : k) (r : n → ℝ) :
    (∃ y : n → ℝ, (A - lam j • M) *ᵥ y = r) ↔
      ∀ i : k, lam i = lam j → (fun p ↦ X p i) ⬝ᵥ r = 0 := by
  classical
  have hB : (A - lam j • M).IsSymm := hA.sub (hM.smul (lam j))
  rw [exists_mulVec_eq_iff_of_isSymm hB]
  constructor
  · intro horth i hi; apply horth
    rw [sub_mulVec, smul_mulVec, h.1.mulVec_col i, hi, sub_self]
  · intro hcol v hv
    have hv' : A *ᵥ v = lam j • (M *ᵥ v) :=
      sub_eq_zero.mp (by simpa only [sub_mulVec, smul_mulVec] using hv)
    obtain ⟨hv_eq, hcoord⟩ := h.eq_mulVec_and_coord_eq_zero hv'
    rw [hv_eq, ← vecMul_transpose]
    have hvec : (Xᵀ *ᵥ (M *ᵥ v)) ᵥ* Xᵀ = ∑ i : k, (Xᵀ *ᵥ (M *ᵥ v)) i • (fun p ↦ X p i) := by
      ext p; simp [vecMul, dotProduct, mul_comm]
    rw [hvec, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
    by_cases hi : lam i = lam j
    · rw [hcol i hi, mul_zero]
    · rw [hcoord i hi, zero_mul]

/-- **Sylvester solvability criterion for block-complete partial pencils**: over `ℝ`, for symmetric
`A, M` and block-complete `(X, lam)`, `A * Y - M * Y * diagonal lam = R` has a solution `Y` if and
only if `degeneracyMask lam ⊙ (Xᵀ * R) = 0`. -/
theorem IsBlockCompletePartialPencil.exists_sylvester_eq_iff {A M : Matrix n n ℝ}
    (hA : A.IsSymm) (hM : M.IsSymm) {X : Matrix n k ℝ} {lam : k → ℝ}
    (h : IsBlockCompletePartialPencil A M X lam) (R : Matrix n k ℝ) :
    (∃ Y : Matrix n k ℝ, A * Y - M * Y * diagonal lam = R) ↔
      degeneracyMask lam ⊙ (Xᵀ * R) = 0 := by
  have hcol_iff : (∃ Y : Matrix n k ℝ, A * Y - M * Y * diagonal lam = R) ↔
      ∀ j : k, ∃ y : n → ℝ, (A - lam j • M) *ᵥ y = fun p ↦ R p j := by
    constructor
    · rintro ⟨Y, rfl⟩ j; refine ⟨fun p ↦ Y p j, ?_⟩; ext p
      rw [sub_mulVec, smul_mulVec, Matrix.sub_apply, Matrix.mul_apply, mul_diagonal,
        Matrix.mul_apply]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
      rw [mul_comm (lam j)]
    · intro hcols; choose y hy using hcols
      refine ⟨Matrix.of fun p j ↦ y j p, ext fun p j ↦ ?_⟩
      have hp := congr_fun (hy j) p
      rw [sub_mulVec, smul_mulVec] at hp
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hp
      rw [Matrix.sub_apply, Matrix.mul_apply, mul_diagonal, Matrix.mul_apply, mul_comm _ (lam j),
        ← hp]
      simp only [of_apply]
  rw [hcol_iff]; simp_rw [h.exists_sub_smul_mulVec_eq_iff hA hM]; rw [← Matrix.ext_iff]
  simp only [hadamard_apply, degeneracyMask_apply, Matrix.mul_apply, transpose_apply]
  constructor
  · intro hall i j; by_cases hij : lam i = lam j
    · simpa [hij, dotProduct] using hall j i hij
    · simp [hij]
  · intro hD j i hij; have hDij := hD i j; simpa [hij, dotProduct] using hDij

/-- **Projected inner-inverse invariance**: for symmetric `A, M` and block-complete `(X, lam)`,
for ANY inner `{1}`-inverse `G` of `B_j = A - lam j • M`, the projected operator
`pencilBlockComplProjector M X lam j * G * (pencilBlockComplProjector M X lam j)ᵀ` equals
`pencilBlockComplProjector M X lam j * (A - lam j • M).pinv *`
`(pencilBlockComplProjector M X lam j)ᵀ`. -/
theorem IsBlockCompletePartialPencil.pencilBlockComplProjector_mul_innerInverse_eq_pinv
    [DecidableEq n] {A M : Matrix n n ℝ} (hA : A.IsSymm) (hM : M.IsSymm)
    {X : Matrix n k ℝ} {lam : k → ℝ}
    (h : IsBlockCompletePartialPencil A M X lam) (j : k) {G : Matrix n n ℝ}
    (hG : IsInnerInverse (A - lam j • M) G) :
    pencilBlockComplProjector M X lam j * G * (pencilBlockComplProjector M X lam j)ᵀ =
      pencilBlockComplProjector M X lam j * (A - lam j • M).pinv *
        (pencilBlockComplProjector M X lam j)ᵀ := by
  let P_j := pencilBlockComplProjector M X lam j
  let B_j := A - lam j • M
  have hvec : ∀ w : n → ℝ, (P_j * G * P_jᵀ) *ᵥ w = (P_j * B_j.pinv * P_jᵀ) *ᵥ w := fun w ↦ by
    let r : n → ℝ := P_jᵀ *ᵥ w
    have hr_ortho : ∀ i : k, lam i = lam j → (fun p ↦ X p i) ⬝ᵥ r = 0 := fun i hi ↦
      col_dotProduct_transpose_pencilBlockComplProjector_mulVec hM h.1.2 lam j w hi
    obtain ⟨y₀, hy₀⟩ := (h.exists_sub_smul_mulVec_eq_iff hA hM j r).mpr hr_ortho
    have hsol : ∀ {H : Matrix n n ℝ}, IsInnerInverse B_j H → B_j *ᵥ (P_j *ᵥ (H *ᵥ r)) = r := by
      intro H hH
      rw [mulVec_mulVec, h.1.sub_smul_mul_pencilBlockComplProjector j, ← hy₀, mulVec_mulVec,
        mulVec_mulVec, hH.mul_mul_eq_self]
    have hy1 : B_j *ᵥ (P_j *ᵥ (G *ᵥ r)) = r := hsol hG
    have hy2 : B_j *ᵥ (P_j *ᵥ (B_j.pinv *ᵥ r)) = r :=
      hsol (isMoorePenroseInverse_pinv B_j).isInnerInverse
    let d := P_j *ᵥ (G *ᵥ r) - P_j *ᵥ (B_j.pinv *ᵥ r)
    have hd_B : B_j *ᵥ d = 0 := by rw [mulVec_sub, hy1, hy2, sub_self]
    have hd_ker : A *ᵥ d = lam j • (M *ᵥ d) :=
      sub_eq_zero.mp (by simpa only [B_j, sub_mulVec, smul_mulVec] using hd_B)
    obtain ⟨hd_eq, hd_coord⟩ := h.eq_mulVec_and_coord_eq_zero hd_ker
    have hd_zero : Xᵀ *ᵥ (M *ᵥ d) = 0 := by
      ext i
      by_cases hi : lam i = lam j
      · dsimp only [d]
        rw [mulVec_sub, mulVec_sub, Pi.sub_apply,
          transpose_mulVec_mul_pencilBlockComplProjector_eq_zero h.1.2 lam j (G *ᵥ r) hi,
          transpose_mulVec_mul_pencilBlockComplProjector_eq_zero h.1.2 lam j (B_j.pinv *ᵥ r) hi,
          sub_self, Pi.zero_apply]
      · exact hd_coord i hi
    have hd0 : d = 0 := by rw [hd_eq, hd_zero, mulVec_zero]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec]
    exact sub_eq_zero.mp hd0
  ext p q
  have hsingle := congr_fun (hvec (Pi.single q 1)) p
  simpa only [mulVec_single, op_smul_eq_smul, one_smul, col_apply] using hsingle

/-- **Canonical projected Sylvester solution equals the Moore–Penrose pseudoinverse formula**:
under `IsBlockCompletePartialPencil A M X lam` with `A.IsSymm` and `M.IsSymm`, if `Y` solves
`A * Y - M * Y * diagonal lam = R`, then each column `j` of `Y - X * (D ⊙ (Xᵀ * M * Y))` equals
`pencilBlockComplProjector M X lam j *ᵥ ((A - lam j • M).pinv *ᵥ col R j)`. -/
theorem IsBlockCompletePartialPencil.sylvester_canonical_eq_pinv
    [DecidableEq n] {A M : Matrix n n ℝ} (hA : A.IsSymm) (hM : M.IsSymm)
    {X Y R : Matrix n k ℝ} {lam : k → ℝ}
    (h : IsBlockCompletePartialPencil A M X lam)
    (hY : A * Y - M * Y * diagonal lam = R) (j : k) :
    (fun p ↦ (Y - X * (degeneracyMask lam ⊙ (Xᵀ * M * Y))) p j) =
      pencilBlockComplProjector M X lam j *ᵥ ((A - lam j • M).pinv *ᵥ fun p ↦ R p j) := by
  have hR_mask : degeneracyMask lam ⊙ (Xᵀ * R) = 0 :=
    (h.exists_sylvester_eq_iff hA hM R).mp ⟨Y, hY⟩
  let Yp : Matrix n k ℝ := Matrix.of fun p l ↦
    (pencilBlockComplProjector M X lam l *ᵥ ((A - lam l • M).pinv *ᵥ fun q ↦ R q l)) p
  have hYp_sol : A * Yp - M * Yp * diagonal lam = R := by
    ext p l
    have hl_ortho : ∀ i : k, lam i = lam l → (fun q ↦ X q i) ⬝ᵥ (fun q ↦ R q l) = 0 := by
      intro i hi
      have hRi := congr_fun₂ hR_mask i l
      simpa [hadamard_apply, degeneracyMask_apply, hi, Matrix.mul_apply, dotProduct] using hRi
    obtain ⟨y₀, hy₀⟩ := (h.exists_sub_smul_mulVec_eq_iff hA hM l (fun q ↦ R q l)).mpr hl_ortho
    have hcol : (A - lam l • M) *ᵥ (fun q ↦ Yp q l) = fun q ↦ R q l := by
      change (A - lam l • M) *ᵥ (pencilBlockComplProjector M X lam l *ᵥ
        ((A - lam l • M).pinv *ᵥ fun q ↦ R q l)) = fun q ↦ R q l
      rw [mulVec_mulVec, h.1.sub_smul_mul_pencilBlockComplProjector l, ← hy₀, mulVec_mulVec,
        mulVec_mulVec, mul_pinv_mul_self (A - lam l • M)]
    have hp := congr_fun hcol p
    have hp' : (∑ x, A p x * Yp x l - ∑ x, (M p x * Yp x l) * lam l) = R p l := by
      simpa only [mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_comm (lam l), mul_assoc] using hp
    rw [Matrix.sub_apply, Matrix.mul_apply, mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    exact hp'
  have hYp_gauge : degeneracyMask lam ⊙ (Xᵀ * M * Yp) = 0 := by
    ext i l
    by_cases hi : lam i = lam l
    · have hzero := transpose_mulVec_mul_pencilBlockComplProjector_eq_zero h.1.2 lam l
        ((A - lam l • M).pinv *ᵥ fun q ↦ R q l) hi
      simpa [Yp, hadamard_apply, degeneracyMask_apply, hi, Matrix.mul_apply, mulVec, dotProduct,
        Matrix.mul_assoc] using hzero
    · simp [hadamard_apply, degeneracyMask_apply, hi]
  have hgauge := h.sylvester_gauge_invariant (hY.trans hYp_sol.symm)
  rw [hYp_gauge, Matrix.mul_zero, sub_zero] at hgauge
  ext p
  exact congr_fun₂ hgauge p j

end RealSolvability

/-! ### 4. First-Order Partial Eigendecomposition Sensitivity Duality & Smooth Branches -/

section SensitivityDuality

section BackwardADefs

variable {n k R : Type*} [Fintype k]

/-- Backward sensitivity with respect to `A`:
`Abar = X * (1 ⊙ lamBar) * Xᵀ - Vbar * Xᵀ`. -/
def partialEigBackwardA [CommRing R] [DecidableEq k]
    (X : Matrix n k R) (lamBar : Matrix k k R) (Vbar : Matrix n k R) : Matrix n n R :=
  X * ((1 : Matrix k k R) ⊙ lamBar) * Xᵀ - Vbar * Xᵀ

theorem partialEigBackwardA_def [CommRing R] [DecidableEq k]
    (X : Matrix n k R) (lamBar : Matrix k k R) (Vbar : Matrix n k R) :
    partialEigBackwardA X lamBar Vbar = X * ((1 : Matrix k k R) ⊙ lamBar) * Xᵀ - Vbar * Xᵀ := rfl

end BackwardADefs

variable {n k R : Type*} [Fintype n] [Fintype k]

/-- Forward eigenvalue derivative `Λ' = 1 ⊙ (Xᵀ * (A' * X - M' * X * diagonal lam))`. -/
def partialEigForwardVal [CommRing R] [DecidableEq k]
    (X : Matrix n k R) (A' M' : Matrix n n R) (lam : k → R) : Matrix k k R :=
  (1 : Matrix k k R) ⊙ (Xᵀ * (A' * X - M' * X * diagonal lam))

theorem partialEigForwardVal_def [CommRing R] [DecidableEq k]
    (X : Matrix n k R) (A' M' : Matrix n n R) (lam : k → R) :
    partialEigForwardVal X A' M' lam =
      (1 : Matrix k k R) ⊙ (Xᵀ * (A' * X - M' * X * diagonal lam)) := rfl

@[simp, grind =]
theorem partialEigForwardVal_apply_diag [CommRing R] [DecidableEq k]
    (X : Matrix n k R) (A' M' : Matrix n n R) (lam : k → R) (j : k) :
    partialEigForwardVal X A' M' lam j j =
      (fun i ↦ X i j) ⬝ᵥ ((A' - lam j • M') *ᵥ (fun i ↦ X i j)) := by
  rw [partialEigForwardVal_def, hadamard_apply, one_apply_eq, one_mul, Matrix.mul_apply]
  simp only [transpose_apply, Matrix.sub_apply, mul_diagonal]
  dsimp only [dotProduct, mulVec]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul,
    mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Canonical (constraint-preserving) forward eigenvector derivative
`X' = -(1/2) • X * (D ⊙ (Xᵀ * M' * X)) - Y' + X * (D ⊙ (Xᵀ * M * Y'))`. -/
def partialEigForwardVec [Field R] [DecidableEq R]
    (X : Matrix n k R) (M M' : Matrix n n R) (Y' : Matrix n k R) (lam : k → R) :
    Matrix n k R :=
  -((1 / 2 : R) • (X * (degeneracyMask lam ⊙ (Xᵀ * M' * X)))) - Y' +
    X * (degeneracyMask lam ⊙ (Xᵀ * M * Y'))

theorem partialEigForwardVec_def [Field R] [DecidableEq R]
    (X : Matrix n k R) (M M' : Matrix n n R) (Y' : Matrix n k R) (lam : k → R) :
    partialEigForwardVec X M M' Y' lam =
      -((1 / 2 : R) • (X * (degeneracyMask lam ⊙ (Xᵀ * M' * X)))) - Y' +
        X * (degeneracyMask lam ⊙ (Xᵀ * M * Y')) := rfl

/-- Canonical (constraint-consistent) backward sensitivity with respect to `M`:
`Mbar = -(X * Λ * (1 ⊙ lamBar) * Xᵀ) - (1/2) • (X * (D ⊙ (Xᵀ * Xbar)) * Xᵀ) + Vbar * Λ * Xᵀ`. -/
def partialEigBackwardM [Field R] [DecidableEq R] [DecidableEq k]
    (X : Matrix n k R) (lam : k → R) (lamBar : Matrix k k R) (Xbar Vbar : Matrix n k R) :
    Matrix n n R :=
  -(X * diagonal lam * ((1 : Matrix k k R) ⊙ lamBar) * Xᵀ) -
    (1 / 2 : R) • (X * (degeneracyMask lam ⊙ (Xᵀ * Xbar)) * Xᵀ) +
    Vbar * diagonal lam * Xᵀ

theorem partialEigBackwardM_def [Field R] [DecidableEq R] [DecidableEq k]
    (X : Matrix n k R) (lam : k → R) (lamBar : Matrix k k R) (Xbar Vbar : Matrix n k R) :
    partialEigBackwardM X lam lamBar Xbar Vbar =
      -(X * diagonal lam * ((1 : Matrix k k R) ⊙ lamBar) * Xᵀ) -
        (1 / 2 : R) • (X * (degeneracyMask lam ⊙ (Xᵀ * Xbar)) * Xᵀ) +
        Vbar * diagonal lam * Xᵀ := rfl

/-- When `(degeneracyMask lam - 1) ⊙ (Xᵀ * M' * X) = 0`, `partialEigForwardVec` coincides with
the diagonal-mask formula `-(1/2) • X * (1 ⊙ (Xᵀ * M' * X)) - Y' + X * (D ⊙ (Xᵀ * M * Y'))`. -/
theorem partialEigForwardVec_eq_one_hadamard [Field R] [DecidableEq R] [DecidableEq k]
    {X : Matrix n k R} {M M' : Matrix n n R} {Y' : Matrix n k R} {lam : k → R}
    (hM' : (degeneracyMask lam - 1) ⊙ (Xᵀ * M' * X) = 0) :
    partialEigForwardVec X M M' Y' lam =
      -((1 / 2 : R) • (X * ((1 : Matrix k k R) ⊙ (Xᵀ * M' * X)))) - Y' +
        X * (degeneracyMask lam ⊙ (Xᵀ * M * Y')) := by
  rw [partialEigForwardVec_def, (hadamard_degeneracyMask_eq_one_hadamard_iff lam _).mpr hM']

/-- **Exact Forward–Backward Partial Eigendecomposition Duality Theorem**:
for symmetric matrices `A, M`, arbitrary `(X, lam)`, any forward perturbations `(A', M')`,
any adjoint seeds `(lamBar, Xbar)`, and ANY solutions `Y'` and `Ybar` to the forward and backward
Sylvester equations `A * Y' - M * Y' * diagonal lam = V' - M * X * (1 ⊙ (Xᵀ * V'))` and
`A * Ybar - M * Ybar * diagonal lam = Xbar - M * X * (D ⊙ (Xᵀ * Xbar))`
(with `V' = A' * X - M' * X * diagonal lam` and `Vbar = Ybar - X * (1 ⊙ (Xᵀ * M * Ybar))`),
`trace (Abarᵀ * A') + trace (Mbarᵀ * M') = trace ((1 ⊙ lamBar)ᵀ * Λ') + trace (Xbarᵀ * X')`. -/
theorem trace_backward_eq_forward_of_sylvester
    [Field R] [DecidableEq R] [DecidableEq k]
    {A M A' M' : Matrix n n R} (hA : A.IsSymm) (hM : M.IsSymm)
    {X Y' Ybar Xbar : Matrix n k R} {lam : k → R} {lamBar : Matrix k k R}
    (hY' : A * Y' - M * Y' * diagonal lam =
      (A' * X - M' * X * diagonal lam) -
        M * X * ((1 : Matrix k k R) ⊙ (Xᵀ * (A' * X - M' * X * diagonal lam))))
    (hYbar : A * Ybar - M * Ybar * diagonal lam =
      Xbar - M * X * (degeneracyMask lam ⊙ (Xᵀ * Xbar))) :
    let Vbar := Ybar - X * ((1 : Matrix k k R) ⊙ (Xᵀ * M * Ybar))
    trace ((partialEigBackwardA X lamBar Vbar)ᵀ * A') +
        trace ((partialEigBackwardM X lam lamBar Xbar Vbar)ᵀ * M') =
      trace (((1 : Matrix k k R) ⊙ lamBar)ᵀ * partialEigForwardVal X A' M' lam) +
        trace (Xbarᵀ * partialEigForwardVec X M M' Y' lam) := by
  dsimp only
  let V' : Matrix n k R := A' * X - M' * X * diagonal lam
  let Vbar : Matrix n k R := Ybar - X * ((1 : Matrix k k R) ⊙ (Xᵀ * M * Ybar))
  let Lbar : Matrix k k R := (1 : Matrix k k R) ⊙ lamBar
  let D : Matrix k k R := degeneracyMask lam
  have hLbar_diag : diagonal lam * Lbarᵀ = Lbarᵀ * diagonal lam := by
    ext i j
    simp only [Lbar, diagonal_mul, mul_diagonal, transpose_apply, hadamard_apply]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [Ne.symm hij]
  have h1 : trace ((X * Lbar * Xᵀ)ᵀ * A') -
      trace ((X * diagonal lam * Lbar * Xᵀ)ᵀ * M') =
      trace (Lbarᵀ * partialEigForwardVal X A' M' lam) := by
    have hA_term : trace ((X * Lbar * Xᵀ)ᵀ * A') = trace (Lbarᵀ * (Xᵀ * A' * X)) := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [trace_mul_comm X]; simp only [Matrix.mul_assoc]
    have hM_term : trace ((X * diagonal lam * Lbar * Xᵀ)ᵀ * M') =
        trace (Lbarᵀ * (Xᵀ * M' * X * diagonal lam)) := by
      calc trace ((X * diagonal lam * Lbar * Xᵀ)ᵀ * M')
          = trace (X * (Lbarᵀ * diagonal lam * Xᵀ * M')) := by
            simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
        _ = trace ((Lbarᵀ * diagonal lam) * (Xᵀ * M' * X)) := by
            rw [trace_mul_comm X]; simp only [Matrix.mul_assoc]
        _ = trace (diagonal lam * (Lbarᵀ * (Xᵀ * M' * X))) := by
            rw [← hLbar_diag, Matrix.mul_assoc]
        _ = trace (Lbarᵀ * (Xᵀ * M' * X * diagonal lam)) := by
            rw [trace_mul_comm (diagonal lam)]; simp only [Matrix.mul_assoc]
    rw [hA_term, hM_term, ← trace_sub, ← Matrix.mul_sub]
    have h_ins : Xᵀ * A' * X - Xᵀ * M' * X * diagonal lam = Xᵀ * V' := by
      simp only [V', Matrix.mul_sub, Matrix.mul_assoc]
    rw [h_ins, partialEigForwardVal_def]
    have hLbar_id : (1 : Matrix k k R) ⊙ Lbar = Lbar := by
      ext i j; by_cases hij : i = j <;> simp [Lbar, hij]
    conv_lhs => rw [← hLbar_id]
    exact (trace_transpose_mul_hadamard_eq Lbar 1 (Xᵀ * V')).symm
  have h2 : trace (((1 / 2 : R) • (X * (D ⊙ (Xᵀ * Xbar)) * Xᵀ))ᵀ * M') =
      trace (Xbarᵀ * ((1 / 2 : R) • (X * (D ⊙ (Xᵀ * M' * X))))) := by
    rw [transpose_smul, smul_mul_assoc, Matrix.mul_smul, trace_smul, trace_smul]
    congr 1
    have hL : trace ((X * (D ⊙ (Xᵀ * Xbar)) * Xᵀ)ᵀ * M') =
        trace ((D ⊙ (Xᵀ * Xbar))ᵀ * (Xᵀ * M' * X)) := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [trace_mul_comm X]; simp only [Matrix.mul_assoc]
    have hR : trace (Xbarᵀ * (X * (D ⊙ (Xᵀ * M' * X)))) =
        trace ((Xᵀ * Xbar)ᵀ * (D ⊙ (Xᵀ * M' * X))) := by
      rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc Xbarᵀ X]
    rw [hL, hR, trace_transpose_mul_hadamard_eq]
  have h3 : trace (Vbarᵀ * V') = trace ((Xbar - M * X * (D ⊙ (Xᵀ * Xbar)))ᵀ * Y') := by
    have hL : trace (Vbarᵀ * V') =
        trace (Ybarᵀ * (V' - M * X * ((1 : Matrix k k R) ⊙ (Xᵀ * V')))) := by
      simp only [Vbar, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
      congr 1
      have h1t : (Xᵀ * M * Ybar)ᵀ = Ybarᵀ * (M * X) := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hM.eq]
      rw [transpose_mul, Matrix.mul_assoc,
        (trace_transpose_mul_hadamard_eq (Xᵀ * M * Ybar) (1 : Matrix k k R) (Xᵀ * V')).symm,
        h1t, Matrix.mul_assoc]
    have hSyl : trace (Ybarᵀ * (A * Y' - M * Y' * diagonal lam)) =
        trace ((A * Ybar - M * Ybar * diagonal lam)ᵀ * Y') := by
      have hA_sym : trace (Ybarᵀ * (A * Y')) = trace ((A * Ybar)ᵀ * Y') := by
        rw [transpose_mul, hA.eq, Matrix.mul_assoc]
      have hM_sym : trace (Ybarᵀ * (M * Y' * diagonal lam)) =
          trace ((M * Ybar * diagonal lam)ᵀ * Y') := by
        calc trace (Ybarᵀ * (M * Y' * diagonal lam))
            = trace (diagonal lam * Ybarᵀ * M * Y') := by
              rw [← Matrix.mul_assoc Ybarᵀ, trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = trace ((M * Ybar * diagonal lam)ᵀ * Y') := by
              simp only [transpose_mul, diagonal_transpose, hM.eq, Matrix.mul_assoc]
      rw [Matrix.mul_sub, trace_sub, hA_sym, hM_sym, ← trace_sub, ← Matrix.sub_mul,
        ← transpose_sub]
    rw [hL, ← hY', hSyl, hYbar]
  have h4 : -trace (Vbarᵀ * V') = trace (Xbarᵀ * (-Y' + X * (D ⊙ (Xᵀ * M * Y')))) := by
    rw [h3, transpose_sub, Matrix.sub_mul, trace_sub, neg_sub, Matrix.mul_add, trace_add,
      Matrix.mul_neg, trace_neg]
    have hcross : trace ((M * X * (D ⊙ (Xᵀ * Xbar)))ᵀ * Y') =
        trace (Xbarᵀ * (X * (D ⊙ (Xᵀ * M * Y')))) := by
      have h1t : (M * X * (D ⊙ (Xᵀ * Xbar)))ᵀ = (D ⊙ (Xᵀ * Xbar))ᵀ * (Xᵀ * M) := by
        rw [transpose_mul, transpose_mul, hM.eq]
      rw [h1t, Matrix.mul_assoc,
        (trace_transpose_mul_hadamard_eq (Xᵀ * Xbar) D (Xᵀ * M * Y')).symm,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hcross]; ring
  have h5 : -(trace ((Vbar * Xᵀ)ᵀ * A') - trace ((Vbar * diagonal lam * Xᵀ)ᵀ * M')) =
      -trace (Vbarᵀ * V') := by
    congr 1
    have hA_v : trace ((Vbar * Xᵀ)ᵀ * A') = trace (Vbarᵀ * (A' * X)) := by
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm X,
        ← Matrix.mul_assoc Vbarᵀ]
    have hM_v : trace ((Vbar * diagonal lam * Xᵀ)ᵀ * M') =
        trace (Vbarᵀ * (M' * X * diagonal lam)) := by
      calc trace ((Vbar * diagonal lam * Xᵀ)ᵀ * M')
          = trace (X * (diagonal lam * Vbarᵀ * M')) := by
            simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
        _ = trace (diagonal lam * (Vbarᵀ * M' * X)) := by
            rw [trace_mul_comm X]; simp only [Matrix.mul_assoc]
        _ = trace (Vbarᵀ * (M' * X * diagonal lam)) := by
            rw [trace_mul_comm (diagonal lam)]; simp only [Matrix.mul_assoc]
    rw [hA_v, hM_v, ← trace_sub, ← Matrix.mul_sub]
  rw [partialEigBackwardA_def, partialEigBackwardM_def, partialEigForwardVec_def]
  change trace ((X * Lbar * Xᵀ - Vbar * Xᵀ)ᵀ * A') +
      trace ((-(X * diagonal lam * Lbar * Xᵀ) -
        (1 / 2 : R) • (X * (D ⊙ (Xᵀ * Xbar)) * Xᵀ) + Vbar * diagonal lam * Xᵀ)ᵀ * M') =
    trace (Lbarᵀ * partialEigForwardVal X A' M' lam) +
      trace (Xbarᵀ * (-((1 / 2 : R) • (X * (D ⊙ (Xᵀ * M' * X)))) - Y' +
        X * (D ⊙ (Xᵀ * M * Y'))))
  have hLHS_A : trace ((X * Lbar * Xᵀ - Vbar * Xᵀ)ᵀ * A') =
      trace ((X * Lbar * Xᵀ)ᵀ * A') - trace ((Vbar * Xᵀ)ᵀ * A') := by
    rw [transpose_sub, Matrix.sub_mul, trace_sub]
  have hLHS_M : trace ((-(X * diagonal lam * Lbar * Xᵀ) -
        (1 / 2 : R) • (X * (D ⊙ (Xᵀ * Xbar)) * Xᵀ) + Vbar * diagonal lam * Xᵀ)ᵀ * M') =
      -trace ((X * diagonal lam * Lbar * Xᵀ)ᵀ * M') -
        trace (((1 / 2 : R) • (X * (D ⊙ (Xᵀ * Xbar)) * Xᵀ))ᵀ * M') +
        trace ((Vbar * diagonal lam * Xᵀ)ᵀ * M') := by
    simp only [transpose_add, transpose_sub, transpose_neg, Matrix.add_mul, Matrix.sub_mul,
      Matrix.neg_mul, trace_add, trace_sub, trace_neg]
  have hRHS_X : trace (Xbarᵀ * (-((1 / 2 : R) • (X * (D ⊙ (Xᵀ * M' * X)))) - Y' +
        X * (D ⊙ (Xᵀ * M * Y')))) =
      -trace (Xbarᵀ * ((1 / 2 : R) • (X * (D ⊙ (Xᵀ * M' * X))))) +
        trace (Xbarᵀ * (-Y' + X * (D ⊙ (Xᵀ * M * Y')))) := by
    rw [show -((1 / 2 : R) • (X * (D ⊙ (Xᵀ * M' * X)))) - Y' + X * (D ⊙ (Xᵀ * M * Y')) =
        -((1 / 2 : R) • (X * (D ⊙ (Xᵀ * M' * X)))) + (-Y' + X * (D ⊙ (Xᵀ * M * Y'))) by abel,
      Matrix.mul_add, Matrix.mul_neg, trace_add, trace_neg]
  rw [hLHS_A, hLHS_M, hRHS_X, ← h1, ← h2, ← h4, ← h5]
  ring

end SensitivityDuality

section SmoothBranchDeriv

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

private lemma hasDerivAt_matrix_mul_entry {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂]
    {F : ℝ → Matrix ι₁ ι₂ ℝ} {H : ℝ → Matrix ι₂ ι₃ ℝ} {F' : Matrix ι₁ ι₂ ℝ}
    {H' : Matrix ι₂ ι₃ ℝ} {t₀ : ℝ}
    (hF : ∀ i l, HasDerivAt (fun t ↦ F t i l) (F' i l) t₀)
    (hH : ∀ l j, HasDerivAt (fun t ↦ H t l j) (H' l j) t₀) (i : ι₁) (j : ι₃) :
    HasDerivAt (fun t ↦ (F t * H t) i j) ((F' * H t₀ + F t₀ * H') i j) t₀ := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  have hsum : HasDerivAt (fun t ↦ ∑ l : ι₂, F t i l * H t l j)
      (∑ l : ι₂, (F' i l * H t₀ l j + F t₀ i l * H' l j)) t₀ :=
    HasDerivAt.fun_sum fun l _ ↦ (hF i l).fun_mul (hH l j)
  rw [Finset.sum_add_distrib] at hsum
  exact hsum

/-- **Smooth-branch differentiation of a partial generalized eigendecomposition**:
if `t ↦ (A t, M t, X t, lam t)` satisfies `IsPartialPencilDecomp (A t) (M t) (X t) (lam t)` on
a neighborhood of `t₀` and is entrywise differentiable at `t₀` with derivatives
`(A', M', X', lam')`, where `A₀ := A t₀`, `M₀ := M t₀`, and `M'` are symmetric, then:
1. `diagonal lam' = partialEigForwardVal X₀ A' M' lam₀` (eigenvalue derivative formula);
2. `(degeneracyMask lam₀ - 1) ⊙ (X₀ᵀ * (A' * X₀ - M' * X₀ * diagonal lam₀)) = 0`
   (forward degeneracy compatibility condition);
3. `Y' := -X'` solves the forward Sylvester equation;
4. `X' - partialEigForwardVec X₀ M₀ M' (-X') lam₀ = X₀ * S` where
   `S := (degeneracyMask lam₀ - 1) ⊙ (X₀ᵀ * M₀ * X' + (1 / 2 : ℝ) • (X₀ᵀ * M' * X₀))` satisfies
   `degeneracyMask lam₀ ⊙ S = S` and `Sᵀ = -S`. -/
theorem IsPartialPencilDecomp.hasDerivAt_partialPencil_eq
    {A M : ℝ → Matrix n n ℝ} {X : ℝ → Matrix n k ℝ} {lam : ℝ → k → ℝ}
    {A' M' : Matrix n n ℝ} {X' : Matrix n k ℝ} {lam' : k → ℝ} {t₀ : ℝ}
    (hbranch : ∀ᶠ t in 𝓝 t₀, IsPartialPencilDecomp (A t) (M t) (X t) (lam t))
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀)
    (hX : ∀ i j, HasDerivAt (fun t ↦ X t i j) (X' i j) t₀)
    (hlam : HasDerivAt lam lam' t₀)
    (hA₀ : (A t₀).IsSymm) (hM₀ : (M t₀).IsSymm) (hM' : M'.IsSymm) :
    let X₀ := X t₀
    let A₀ := A t₀
    let M₀ := M t₀
    let lam₀ := lam t₀
    let V' := A' * X₀ - M' * X₀ * diagonal lam₀
    let S := (degeneracyMask lam₀ - 1) ⊙ (X₀ᵀ * M₀ * X' + (1 / 2 : ℝ) • (X₀ᵀ * M' * X₀))
    diagonal lam' = partialEigForwardVal X₀ A' M' lam₀ ∧
      (degeneracyMask lam₀ - 1) ⊙ (X₀ᵀ * V') = 0 ∧
      A₀ * (-X') - M₀ * (-X') * diagonal lam₀ = V' - M₀ * X₀ * ((1 : Matrix k k ℝ) ⊙ (X₀ᵀ * V')) ∧
      X' - partialEigForwardVec X₀ M₀ M' (-X') lam₀ = X₀ * S ∧
      degeneracyMask lam₀ ⊙ S = S ∧
      Sᵀ = -S := by
  dsimp only
  have h0 := hbranch.self_of_nhds
  have hnorm_ev : ∀ᶠ t in 𝓝 t₀, (X t)ᵀ * M t * X t = (1 : Matrix k k ℝ) :=
    hbranch.mono fun _ ht ↦ ht.2
  have heig_ev : ∀ᶠ t in 𝓝 t₀, A t * X t = M t * X t * diagonal (lam t) :=
    hbranch.mono fun _ ht ↦ ht.1
  have hXt : ∀ i j, HasDerivAt (fun t ↦ (X t)ᵀ i j) (X'ᵀ i j) t₀ := fun i j ↦ hX j i
  have hdiag : ∀ i j, HasDerivAt (fun t ↦ diagonal (lam t) i j) (diagonal lam' i j) t₀ := by
    intro i j
    by_cases hij : i = j
    · subst hij; simpa using hasDerivAt_pi.mp hlam i
    · simpa [hij] using hasDerivAt_const t₀ (0 : ℝ)
  have hnorm_eq : (X'ᵀ * M t₀ + (X t₀)ᵀ * M') * X t₀ + (X t₀)ᵀ * M t₀ * X' = 0 := by
    ext i j
    have hd_ev : (fun t ↦ (((X t)ᵀ * M t * X t) i j)) =ᶠ[𝓝 t₀]
        (fun _ ↦ (1 : Matrix k k ℝ) i j) := hnorm_ev.mono fun _ ht ↦ congr_fun₂ ht i j
    have hd := (hasDerivAt_matrix_mul_entry (fun a b ↦
      hasDerivAt_matrix_mul_entry hXt hM a b) hX i j).congr_of_eventuallyEq hd_ev.symm
    exact hd.unique (hasDerivAt_const t₀ ((1 : Matrix k k ℝ) i j))
  have heig_eq : A' * X t₀ + A t₀ * X' =
      (M' * X t₀ + M t₀ * X') * diagonal (lam t₀) + M t₀ * X t₀ * diagonal lam' := by
    ext i j
    have hd_ev : (fun t ↦ (A t * X t) i j) =ᶠ[𝓝 t₀]
        (fun t ↦ (M t * X t * diagonal (lam t)) i j) :=
      heig_ev.mono fun _ ht ↦ congr_fun₂ ht i j
    have hdL := hasDerivAt_matrix_mul_entry hA hX i j
    have hdR := (hasDerivAt_matrix_mul_entry (fun a b ↦
      hasDerivAt_matrix_mul_entry hM hX a b) hdiag i j).congr_of_eventuallyEq hd_ev
    exact hdL.unique hdR
  have hXtMX_sym : ((X t₀)ᵀ * M t₀ * X')ᵀ = X'ᵀ * M t₀ * X t₀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hM₀.eq, Matrix.mul_assoc]
  have hXtM'X_sym : ((X t₀)ᵀ * M' * X t₀)ᵀ = (X t₀)ᵀ * M' * X t₀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hM'.eq, Matrix.mul_assoc]
  have hdiag_norm : (1 : Matrix k k ℝ) ⊙ ((X t₀)ᵀ * M t₀ * X') =
      -((1 / 2 : ℝ) • ((1 : Matrix k k ℝ) ⊙ ((X t₀)ᵀ * M' * X t₀))) := by
    ext i j; by_cases hij : i = j
    · subst hij
      have h00 := congr_fun₂ hnorm_eq i i
      have hsym : (X'ᵀ * M t₀ * X t₀) i i = ((X t₀)ᵀ * M t₀ * X') i i := by
        rw [← hXtMX_sym, transpose_apply]
      simp only [Matrix.add_mul, Matrix.add_apply, Matrix.zero_apply] at h00
      simp only [hadamard_apply, one_apply_eq, one_mul, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]; linarith
    · simp [hij]
  have hsyl_Y : A t₀ * (-X') - M t₀ * (-X') * diagonal (lam t₀) =
      (A' * X t₀ - M' * X t₀ * diagonal (lam t₀)) - M t₀ * X t₀ * diagonal lam' := by
    rw [Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul]; ext i j
    have hij := congr_fun₂ heig_eq i j
    simp only [Matrix.add_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hij ⊢
    linarith
  have hXtV_eq : (X t₀)ᵀ * (A' * X t₀ - M' * X t₀ * diagonal (lam t₀)) - diagonal lam' =
      diagonal (lam t₀) * ((X t₀)ᵀ * M t₀ * (-X')) -
        ((X t₀)ᵀ * M t₀ * (-X')) * diagonal (lam t₀) := by
    have hXtA : (X t₀)ᵀ * A t₀ = diagonal (lam t₀) * (X t₀)ᵀ * M t₀ := by
      have ht := congr_arg Matrix.transpose h0.1
      rw [transpose_mul, transpose_mul, transpose_mul, hA₀.eq, hM₀.eq, diagonal_transpose] at ht
      simpa only [Matrix.mul_assoc] using ht
    calc (X t₀)ᵀ * (A' * X t₀ - M' * X t₀ * diagonal (lam t₀)) - diagonal lam'
        = (X t₀)ᵀ * (A' * X t₀ - M' * X t₀ * diagonal (lam t₀)) -
            (X t₀)ᵀ * (M t₀ * X t₀) * diagonal lam' := by
          rw [← Matrix.mul_assoc ((X t₀)ᵀ) (M t₀) (X t₀), h0.2, Matrix.one_mul]
      _ = (X t₀)ᵀ * (A' * X t₀ - M' * X t₀ * diagonal (lam t₀) -
            M t₀ * X t₀ * diagonal lam') := by simp only [Matrix.mul_assoc, ← Matrix.mul_sub]
      _ = (X t₀)ᵀ * (A t₀ * (-X') - M t₀ * (-X') * diagonal (lam t₀)) := by rw [hsyl_Y]
      _ = diagonal (lam t₀) * ((X t₀)ᵀ * M t₀ * (-X')) -
            ((X t₀)ᵀ * M t₀ * (-X')) * diagonal (lam t₀) := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc (X t₀)ᵀ (A t₀) (-X'), hXtA]
          simp only [Matrix.mul_assoc]
  have hD_vanish : degeneracyMask (lam t₀) ⊙
      ((X t₀)ᵀ * (A' * X t₀ - M' * X t₀ * diagonal (lam t₀)) - diagonal lam') = 0 := by
    rw [hXtV_eq]; ext i j
    simp only [hadamard_apply, degeneracyMask_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.zero_apply]
    by_cases hij : lam t₀ i = lam t₀ j
    · simp only [hij, ↓reduceIte, one_mul]; ring
    · simp [hij]
  have hsub_had : ∀ U V W : Matrix k k ℝ, U ⊙ (V - W) = U ⊙ V - U ⊙ W := fun U V W ↦ by
    ext a b; simp [mul_sub]
  have hlam'_eq : diagonal lam' = partialEigForwardVal (X t₀) A' M' (lam t₀) := by
    have h1 := congr_arg (fun Z ↦ (1 : Matrix k k ℝ) ⊙ Z) hD_vanish
    rw [← hadamard_assoc, one_hadamard_degeneracyMask, hsub_had, hadamard_zero] at h1
    have h1_diag : (1 : Matrix k k ℝ) ⊙ diagonal lam' = diagonal lam' := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1_diag] at h1; exact (sub_eq_zero.mp h1).symm
  have hcompat : (degeneracyMask (lam t₀) - 1) ⊙
      ((X t₀)ᵀ * (A' * X t₀ - M' * X t₀ * diagonal (lam t₀))) = 0 := by
    have hD_diag : degeneracyMask (lam t₀) ⊙ diagonal lam' = diagonal lam' := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub_had, hD_diag, hlam'_eq, partialEigForwardVal_def, sub_eq_zero] at hD_vanish
    ext i j; have hij := congr_fun₂ hD_vanish i j
    simp only [hadamard_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
    linear_combination hij
  have hsyl_fin : A t₀ * (-X') - M t₀ * (-X') * diagonal (lam t₀) =
      (A' * X t₀ - M' * X t₀ * diagonal (lam t₀)) - M t₀ * X t₀ * ((1 : Matrix k k ℝ) ⊙
        ((X t₀)ᵀ * (A' * X t₀ - M' * X t₀ * diagonal (lam t₀)))) := by
    rw [← partialEigForwardVal_def, ← hlam'_eq]; exact hsyl_Y
  have hgauge_X : X' - partialEigForwardVec (X t₀) (M t₀) M' (-X') (lam t₀) =
      X t₀ * ((degeneracyMask (lam t₀) - 1) ⊙
        ((X t₀)ᵀ * M t₀ * X' + (1 / 2 : ℝ) • ((X t₀)ᵀ * M' * X t₀))) := by
    have hneg_had : ∀ Z : Matrix k k ℝ,
        degeneracyMask (lam t₀) ⊙ (-Z) = -(degeneracyMask (lam t₀) ⊙ Z) := fun Z ↦ by
      ext a b; simp
    rw [partialEigForwardVec_def, Matrix.mul_neg, hneg_had, Matrix.mul_neg, sub_neg_eq_add]
    have hS_eq : (degeneracyMask (lam t₀) - 1) ⊙
          ((X t₀)ᵀ * M t₀ * X' + (1 / 2 : ℝ) • ((X t₀)ᵀ * M' * X t₀)) =
        degeneracyMask (lam t₀) ⊙ ((X t₀)ᵀ * M t₀ * X') +
          (1 / 2 : ℝ) • (degeneracyMask (lam t₀) ⊙ ((X t₀)ᵀ * M' * X t₀)) := by
      ext i j
      have h1 : (1 : Matrix k k ℝ) i j * ((X t₀)ᵀ * M t₀ * X') i j =
          -((1 / 2 : ℝ) * ((1 : Matrix k k ℝ) i j * ((X t₀)ᵀ * M' * X t₀) i j)) := by
        simpa [hadamard_apply] using congr_fun₂ hdiag_norm i j
      simp only [hadamard_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith
    rw [hS_eq, Matrix.mul_add, Matrix.mul_smul]; abel
  have hS_mask : degeneracyMask (lam t₀) ⊙
      ((degeneracyMask (lam t₀) - 1) ⊙
        ((X t₀)ᵀ * M t₀ * X' + (1 / 2 : ℝ) • ((X t₀)ᵀ * M' * X t₀))) =
      (degeneracyMask (lam t₀) - 1) ⊙
        ((X t₀)ᵀ * M t₀ * X' + (1 / 2 : ℝ) • ((X t₀)ᵀ * M' * X t₀)) := by
    ext i j
    rw [hadamard_apply, hadamard_apply, degeneracyMask_apply]
    by_cases hij : lam t₀ i = lam t₀ j
    · simp [hij]
    · have hne : i ≠ j := fun h ↦ hij (congrArg (lam t₀) h)
      simp [hij, hne]
  have hS_skew : ((degeneracyMask (lam t₀) - 1) ⊙
      ((X t₀)ᵀ * M t₀ * X' + (1 / 2 : ℝ) • ((X t₀)ᵀ * M' * X t₀)))ᵀ =
      -((degeneracyMask (lam t₀) - 1) ⊙
        ((X t₀)ᵀ * M t₀ * X' + (1 / 2 : ℝ) • ((X t₀)ᵀ * M' * X t₀))) := by
    ext i j
    have hij : (X'ᵀ * M t₀ * X t₀) i j + ((X t₀)ᵀ * M' * X t₀) i j +
        ((X t₀)ᵀ * M t₀ * X') i j = 0 := by
      simpa [Matrix.add_mul] using congr_fun₂ hnorm_eq i j
    have hXtMX_ji : ((X t₀)ᵀ * M t₀ * X') j i = (X'ᵀ * M t₀ * X t₀) i j :=
      congr_fun₂ hXtMX_sym i j
    have hXtM'X_ji : ((X t₀)ᵀ * M' * X t₀) j i = ((X t₀)ᵀ * M' * X t₀) i j :=
      congr_fun₂ hXtM'X_sym.symm j i
    rw [transpose_apply, Matrix.neg_apply, hadamard_apply, hadamard_apply, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, degeneracyMask_apply,
      degeneracyMask_apply, hXtMX_ji, hXtM'X_ji]
    by_cases hlam : lam t₀ i = lam t₀ j <;> by_cases hne : i = j
    · subst hne; simp
    · simp only [hlam, eq_comm, ↓reduceIte, hne, sub_zero, one_mul]
      linarith
    · subst hne; simp
    · simp [hlam, hne, Ne.symm hne, Ne.symm hlam]
  exact ⟨hlam'_eq, hcompat, hsyl_fin, hgauge_X, hS_mask, hS_skew⟩

/-- **Smooth-branch forward–backward duality**: under the hypotheses of
`hasDerivAt_partialPencil_eq`, whenever `(degeneracyMask lam₀ - 1) ⊙ (X₀ᵀ * Xbar - Xbarᵀ * X₀) = 0`
and `Ybar` solves the backward Sylvester equation, the backward sensitivities compute the exact
directional derivative of `lam` and `X` along `(X', lam')`:
`trace (Abarᵀ * A') + trace (Mbarᵀ * M') =`
`trace ((1 ⊙ lamBar)ᵀ * diagonal lam') + trace (Xbarᵀ * X')`. -/
theorem IsPartialPencilDecomp.trace_backward_eq_deriv_of_hasDerivAt
    {A M : ℝ → Matrix n n ℝ} {X : ℝ → Matrix n k ℝ} {lam : ℝ → k → ℝ}
    {A' M' : Matrix n n ℝ} {X' : Matrix n k ℝ} {lam' : k → ℝ} {t₀ : ℝ}
    {Ybar Xbar : Matrix n k ℝ} {lamBar : Matrix k k ℝ}
    (hbranch : ∀ᶠ t in 𝓝 t₀, IsPartialPencilDecomp (A t) (M t) (X t) (lam t))
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀)
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀)
    (hX : ∀ i j, HasDerivAt (fun t ↦ X t i j) (X' i j) t₀)
    (hlam : HasDerivAt lam lam' t₀)
    (hA₀ : (A t₀).IsSymm) (hM₀ : (M t₀).IsSymm) (hM' : M'.IsSymm)
    (hXbar : (degeneracyMask (lam t₀) - 1) ⊙ ((X t₀)ᵀ * Xbar - Xbarᵀ * X t₀) = 0)
    (hYbar : A t₀ * Ybar - M t₀ * Ybar * diagonal (lam t₀) =
      Xbar - M t₀ * X t₀ * (degeneracyMask (lam t₀) ⊙ ((X t₀)ᵀ * Xbar))) :
    let Vbar := Ybar - X t₀ * ((1 : Matrix k k ℝ) ⊙ ((X t₀)ᵀ * M t₀ * Ybar))
    trace ((partialEigBackwardA (X t₀) lamBar Vbar)ᵀ * A') +
        trace ((partialEigBackwardM (X t₀) (lam t₀) lamBar Xbar Vbar)ᵀ * M') =
      trace (((1 : Matrix k k ℝ) ⊙ lamBar)ᵀ * diagonal lam') + trace (Xbarᵀ * X') := by
  dsimp only
  obtain ⟨hlam'_eq, -, hY', hgauge_X, hS_mask, hS_skew⟩ :=
    IsPartialPencilDecomp.hasDerivAt_partialPencil_eq hbranch hA hM hX hlam hA₀ hM₀ hM'
  have hdual := trace_backward_eq_forward_of_sylvester
    hA₀ hM₀ hY' hYbar (lamBar := lamBar)
  let S : Matrix k k ℝ := (degeneracyMask (lam t₀) - 1) ⊙
    ((X t₀)ᵀ * M t₀ * X' + (1 / 2 : ℝ) • ((X t₀)ᵀ * M' * X t₀))
  have hX_split : X' = partialEigForwardVec (X t₀) (M t₀) M' (-X') (lam t₀) + X t₀ * S :=
    eq_add_of_sub_eq' hgauge_X
  have hgauge_zero : trace (((X t₀)ᵀ * Xbar)ᵀ * S) = 0 := by
    refine trace_transpose_mul_eq_zero_of_skew (lam t₀) ?_ hS_mask hS_skew
    simpa only [transpose_mul, transpose_transpose] using hXbar
  have hX_mul : Xbarᵀ * (X t₀ * S) = ((X t₀)ᵀ * Xbar)ᵀ * S := by
    rw [← Matrix.mul_assoc, transpose_mul, transpose_transpose]
  rw [hX_split, Matrix.mul_add, trace_add, hX_mul, hgauge_zero, add_zero, hlam'_eq]
  exact hdual

end SmoothBranchDeriv

/-! ### 5. Nontrivial `Fin 3` Positive and Sharpness Witnesses -/

section Witnesses

/-- **Nontrivial `Fin 3` partial eigendecomposition witness**:
for `A = diag(1, 1, 3)` and `M = diag(1, 1, 1)` (`= 1`),
1. Selecting the full degenerate `λ = 1` block (`k = 2`, `e = Fin.castLE (by decide)`) yields a
   **block-complete** partial pencil `IsBlockCompletePartialPencil A M X₁ ![1, 1]`, with exact
   Sylvester solvability iff `degeneracyMask ![1, 1] ⊙ (X₁ᵀ * R) = 0`, projected inner-inverse
   invariance, and exact forward/backward trace duality.
2. Selecting only one vector from the degenerate `λ = 1` block (`k = 1`, `X₂ = [e₀]`) yields a
   valid `IsPartialPencilDecomp` that **fails** `IsBlockCompletePartialPencil` (witnessed by
   `v = e₁` in `ker(A - 1 • M)`), showing block-completeness is strictly stronger than
   `IsPartialPencilDecomp`. -/
theorem partialEig_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 3]
    let M : Matrix (Fin 3) (Fin 3) ℝ := 1
    let X₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let lam₁ : Fin 2 → ℝ := ![1, 1]
    let X₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let lam₂ : Fin 1 → ℝ := ![1]
    IsBlockCompletePartialPencil A M X₁ lam₁ ∧
      IsPartialPencilDecomp A M X₂ lam₂ ∧
      ¬ IsBlockCompletePartialPencil A M X₂ lam₂ ∧
      (∀ R : Matrix (Fin 3) (Fin 2) ℝ,
        (∃ Y : Matrix (Fin 3) (Fin 2) ℝ, A * Y - M * Y * diagonal lam₁ = R) ↔
          degeneracyMask lam₁ ⊙ (X₁ᵀ * R) = 0) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 3]
  set M : Matrix (Fin 3) (Fin 3) ℝ := 1
  set X₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  set lam₁ : Fin 2 → ℝ := ![1, 1]
  set X₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  set lam₂ : Fin 1 → ℝ := ![1]
  have hA_sym : A.IsSymm := diagonal_transpose _
  have hM_sym : M.IsSymm := isSymm_one
  have h1 : IsBlockCompletePartialPencil A M X₁ lam₁ := by
    refine ⟨⟨?_, ?_⟩, fun j v hv ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, M, X₁, lam₁, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M, X₁, Matrix.mul_apply, Fin.sum_univ_three]
    · have hv2 : v 2 = 0 := by
        have h2 := congr_fun hv 2
        have hj : lam₁ j = 1 := by fin_cases j <;> rfl
        simp [A, M, mulVec, dotProduct, Fin.sum_univ_three, hj] at h2; linarith
      ext i; fin_cases i <;> simp [pencilProjector_def, M, X₁, mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hv2]
  have h2_part : IsPartialPencilDecomp A M X₂ lam₂ := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> (fin_cases j; simp [A, M, X₂, lam₂, Matrix.mul_apply])
    · ext i j; fin_cases i; fin_cases j; simp [M, X₂, Matrix.mul_apply]
  have h2_not_comp : ¬ IsBlockCompletePartialPencil A M X₂ lam₂ := by
    intro hcomp
    have hv : A *ᵥ ![0, 1, 0] = lam₂ 0 • (M *ᵥ ![0, 1, 0]) := by
      ext i; fin_cases i <;> simp [A, M, lam₂, mulVec, dotProduct, Fin.sum_univ_three]
    have hproj := congr_fun (hcomp.2 0 ![0, 1, 0] hv) 1
    simp [pencilProjector_def, M, X₂, mulVec, dotProduct, Matrix.mul_apply] at hproj
  exact ⟨h1, h2_part, h2_not_comp, fun R ↦ h1.exists_sylvester_eq_iff hA_sym hM_sym R⟩

end Witnesses

end Matrix
