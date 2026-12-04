/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic
public import PaperLib.Analysis.PDE.HyperbolicRelaxation
public import PaperLib.Analysis.PDE.VolpertHyperbolic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Dimensional Hyperbolicity, Change of Variables, and Riemann Invariants

This module develops pointwise and multi-dimensional hyperbolicity for first-order quasilinear
and conservation systems without strict eigenvalue separation, coordinate transformations of
quasilinear systems and eigenstructures, and the relationship between Riemann invariants,
sparsity of the transformed right eigenmatrix, and diagonalization of the transformed Jacobian.

Following standard conservation-law theory (Lax, Serre, Dafermos), a matrix $A \in \mathbb{R}^{m
\times m}$ is hyperbolic at a state if it admits a complete biorthogonal eigenbasis $L R = I$ with
real eigenvalues $A = R \Lambda L$, allowing repeated eigenvalues. A smooth change of state
variables $v = V(u)$ with invertible Jacobian $J_V = DV(u)$ transforms a quasilinear system
$\partial_t u + A(u)\,\partial_x u = 0$ into $\partial_t v + (J_V A J_V^{-1})\,\partial_x v = 0$
with transformed eigenmatrices $J_V R$ and $L J_V^{-1}$. When $V_i$ is a $k$-Riemann invariant
($\nabla V_i \cdot r_k = 0$), the $(i, k)$ entry of $J_V R$ vanishes, and complete off-diagonal
vanishing yields diagonalization; however, we also prove $2 \times 2$ lower-triangular rigidity
and exhibit explicit $2 \times 2$ and $3 \times 3$ counterexamples showing that a single Riemann
invariant neither diagonalizes $J_V A J_V^{-1}$ nor forces $(J_V A J_V^{-1})_{ik} = 0$ in
dimension $m \ge 3$.

## Main declarations

* `ConservationLaw.IsHyperbolicAt`, `ConservationLaw.IsHyperbolicAt.right_mul_left`,
  `ConservationLaw.IsHyperbolicAt.isRightEigenpair_col`,
  `ConservationLaw.IsHyperbolicAt.isLeftEigenpair_row`,
  `ConservationLaw.IsHyperbolicAt.of_isStrictlyHyperbolicAt`,
  `ConservationLaw.IsHyperbolicAt.isRealDiagonalizable`,
  `ConservationLaw.exists_isHyperbolicAt_iff_isRealDiagonalizable`,
  `ConservationLaw.isHyperbolicAt_tauCeti_iff`: pointwise diagonalizable real hyperbolicity and
  its bridges with `PaperLib.Analysis.PDE.HyperbolicGTV.IsStrictlyHyperbolicAt`,
  `Matrix.IsRealDiagonalizable`, and `PaperLib.PDE.IsHyperbolicAt`.
* `ConservationLaw.directionalFlux`, `ConservationLaw.directionalJacobian`,
  `ConservationLaw.directionalJacobian_eq_jacobianMatrix_directionalFlux`,
  `ConservationLaw.IsMultiDimHyperbolicAt`, `ConservationLaw.IsMultiDimHyperbolicOn`:
  directional flux, directional Jacobian matrix, Fréchet linearity identity, and unit-sphere
  multi-dimensional hyperbolicity.
* `ConservationLaw.transformedJacobian`, `ConservationLaw.transformedRightEig`,
  `ConservationLaw.transformedLeftEig`, `ConservationLaw.IsHyperbolicAt.changeOfVars`,
  `ConservationLaw.satisfiesQuasilinearSystem_changeOfVars`: transformed Jacobian and
  eigenmatrices, invariance of hyperbolicity, and PDE equivalence under state transformations.
* `ConservationLaw.transformedRightEig_jacobianMatrix_eq_zero`,
  `ConservationLaw.diagonal_of_isRiemannInvariant_offDiag`,
  `ConservationLaw.diagonal_of_isRiemannInvariant`: sparsity of the transformed right eigenmatrix
  and simultaneous diagonalization theorems under
  `PaperLib.PDE.VolpertHyperbolic.IsRiemannInvariantOn`.
* `ConservationLaw.transformedJacobian_eq_zero_of_isRiemannInvariant_fin_two`,
  `ConservationLaw.exists_not_diag_transformedJacobian_of_isRiemannInvariant_fin_two`,
  `ConservationLaw.exists_transformedJacobian_ne_zero_of_isRiemannInvariant`: $2 \times 2$
  rigidity, $2 \times 2$ off-diagonal non-diagonalization, and $3 \times 3$ same-entry
  non-vanishing counterexample, together with positive and negative witnesses for
  `IsHyperbolicAt`, `IsMultiDimHyperbolicAt`, and `IsMultiDimHyperbolicOn`.
-/

public section

open Filter Set Topology PaperLib.Analysis.PDE.HyperbolicGTV
open PaperLib.PDE.VolpertHyperbolic (IsRiemannInvariantOn isRiemannInvariantOn_iff)

namespace ConservationLaw

/-! ### Section 1: Pointwise and Multi-Dimensional Hyperbolicity -/

section Hyperbolicity

/-- Pointwise hyperbolicity of an $m \times m$ real matrix $A$ with real eigenvalues $\lambda$,
left eigenmatrix $L$, and right eigenmatrix $R$: $L R = I$ and $A = R\,\mathrm{diag}(\lambda)\,L$.
Unlike strict hyperbolicity, repeated eigenvalues are permitted. -/
def IsHyperbolicAt {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (L R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  L * R = 1 ∧ A = R * Matrix.diagonal lam * L

theorem isHyperbolicAt_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (L R : Matrix (Fin m) (Fin m) ℝ) :
    IsHyperbolicAt A lam L R = (L * R = 1 ∧ A = R * Matrix.diagonal lam * L) := by rfl

@[simp, grind =]
theorem isHyperbolicAt_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (L R : Matrix (Fin m) (Fin m) ℝ) :
    IsHyperbolicAt A lam L R ↔ L * R = 1 ∧ A = R * Matrix.diagonal lam * L := by exact Iff.rfl

/-- Right-left inverse identity $R L = I$ for a pointwise hyperbolic matrix. -/
theorem IsHyperbolicAt.right_mul_left {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {L R : Matrix (Fin m) (Fin m) ℝ} (h : IsHyperbolicAt A lam L R) : R * L = 1 :=
  mul_eq_one_comm.mp (isHyperbolicAt_iff A lam L R |>.mp h).1

/-- Matrix right-eigenvalue identity $A R = R\,\mathrm{diag}(\lambda)$. -/
theorem IsHyperbolicAt.mul_right_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {L R : Matrix (Fin m) (Fin m) ℝ} (h : IsHyperbolicAt A lam L R) :
    A * R = R * Matrix.diagonal lam := by
  rcases (isHyperbolicAt_iff A lam L R).mp h with ⟨hLR, hA⟩
  calc A * R = (R * Matrix.diagonal lam * L) * R := by rw [hA]
    _ = R * Matrix.diagonal lam * (L * R) := by simp only [Matrix.mul_assoc]
    _ = R * Matrix.diagonal lam := by rw [hLR, Matrix.mul_one]

/-- Matrix left-eigenvalue identity $L A = \mathrm{diag}(\lambda)\,L$. -/
theorem IsHyperbolicAt.left_mul_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {L R : Matrix (Fin m) (Fin m) ℝ} (h : IsHyperbolicAt A lam L R) :
    L * A = Matrix.diagonal lam * L := by
  rcases (isHyperbolicAt_iff A lam L R).mp h with ⟨hLR, hA⟩
  calc L * A = L * (R * Matrix.diagonal lam * L) := by rw [hA]
    _ = (L * R) * Matrix.diagonal lam * L := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal lam * L := by rw [hLR, Matrix.one_mul]

/-- The $k$-th column of $R$ forms a right eigenpair with $\lambda_k$ for $A$. -/
theorem IsHyperbolicAt.isRightEigenpair_col {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {L R : Matrix (Fin m) (Fin m) ℝ} (h : IsHyperbolicAt A lam L R)
    (k : Fin m) :
    IsRightEigenpair A (lam k) (fun j ↦ R j k) := by
  rw [isRightEigenpair_iff]
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · have h1 := congrFun (congrFun ((isHyperbolicAt_iff A lam L R).mp h).1 k) k
    have hcol : ∀ j, R j k = 0 := congrFun hzero
    simp [Matrix.mul_apply, hcol] at h1
  · ext i
    have hAR := congrFun (congrFun h.mul_right_eq i) k
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hAR
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hAR

/-- The $k$-th row of $L$ forms a left eigenpair with $\lambda_k$ for $A$. -/
theorem IsHyperbolicAt.isLeftEigenpair_row {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {L R : Matrix (Fin m) (Fin m) ℝ} (h : IsHyperbolicAt A lam L R)
    (k : Fin m) :
    IsLeftEigenpair A (lam k) (L k) := by
  rw [isLeftEigenpair_iff]
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · have h1 := congrFun (congrFun ((isHyperbolicAt_iff A lam L R).mp h).1 k) k
    have hrow : ∀ j, L k j = 0 := congrFun hzero
    simp [Matrix.mul_apply, hrow] at h1
  · ext j
    have hLA := congrFun (congrFun h.left_mul_eq k) j
    rw [Matrix.mul_apply, Matrix.diagonal_mul] at hLA
    simpa [Matrix.vecMul, dotProduct] using hLA

/-- Strict hyperbolicity implies pointwise hyperbolicity with $L_{ij} = l_i(j)$ and
$R_{ji} = r_i(j)$. -/
theorem IsHyperbolicAt.of_isStrictlyHyperbolicAt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {l r : Fin m → Fin m → ℝ}
    (h : IsStrictlyHyperbolicAt A lam l r) :
    IsHyperbolicAt A lam (Matrix.of fun i j ↦ l i j) (Matrix.of fun j i ↦ r i j) := by
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ l i j
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ r i j
  have hLR : L * R = 1 := by
    ext i j
    change l i ⬝ᵥ r j = (1 : Matrix (Fin m) (Fin m) ℝ) i j
    by_cases hij : i = j
    · subst hij; simp [h.2.2.2 i]
    · simp [hij, h.dotProduct_eq_zero_of_ne hij]
  have hRL : R * L = 1 := mul_eq_one_comm.mp hLR
  have hAR : A * R = R * Matrix.diagonal lam := by
    ext j i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hri := congrFun (isRightEigenpair_iff.mp (h.2.2.1 i)).2 j
    simpa [R, Matrix.mulVec, dotProduct, mul_comm] using hri
  rw [isHyperbolicAt_iff]
  refine ⟨hLR, ?_⟩
  calc A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (R * L) := by rw [hRL]
    _ = (A * R) * L := (Matrix.mul_assoc A R L).symm
    _ = R * Matrix.diagonal lam * L := by rw [hAR]

/-- Every pointwise hyperbolic matrix is real-diagonalizable in the sense of
`Matrix.IsRealDiagonalizable`. -/
theorem IsHyperbolicAt.isRealDiagonalizable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {L R : Matrix (Fin m) (Fin m) ℝ} (h : IsHyperbolicAt A lam L R) :
    A.IsRealDiagonalizable := by
  rcases (isHyperbolicAt_iff A lam L R).mp h with ⟨hLR, hA⟩
  have hdet : R.det * L.det = 1 := by
    simpa [Matrix.det_mul, mul_comm] using congrArg Matrix.det hLR
  have hR : IsUnit R.det := isUnit_iff_exists_inv.mpr ⟨L.det, hdet⟩
  have hRinv : R⁻¹ = L := Matrix.inv_eq_left_inv hLR
  refine ⟨R, lam, hR, ?_⟩
  rw [hRinv, hA]
  calc L * (R * Matrix.diagonal lam * L) * R
      = (L * R) * Matrix.diagonal lam * (L * R) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal lam := by rw [hLR, Matrix.one_mul, Matrix.mul_one]

/-- Existence of explicit pointwise hyperbolicity eigen-data `(lam, L, R)` is equivalent to
`Matrix.IsRealDiagonalizable`. -/
theorem exists_isHyperbolicAt_iff_isRealDiagonalizable {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ), IsHyperbolicAt A lam L R) ↔
      A.IsRealDiagonalizable := by
  constructor
  · rintro ⟨lam, L, R, h⟩
    exact h.isRealDiagonalizable
  · rintro ⟨V, d, hV, hdiag⟩
    refine ⟨d, V⁻¹, V, ?_⟩
    rw [isHyperbolicAt_iff]
    refine ⟨Matrix.nonsing_inv_mul V hV, ?_⟩
    calc A = (V * V⁻¹) * A * (V * V⁻¹) := by
          rw [Matrix.mul_nonsing_inv V hV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (V⁻¹ * A * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d * V⁻¹ := by rw [hdiag]

/-- Equivalence between `PaperLib.PDE.IsHyperbolicAt` (real diagonalizability of `A U₀`) and
the existence of explicit pointwise hyperbolicity eigen-data `(lam, L, R)`. -/
theorem isHyperbolicAt_tauCeti_iff {m : ℕ}
    (A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (U₀ : Fin m → ℝ) :
    PaperLib.PDE.IsHyperbolicAt A U₀ ↔
      ∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ),
        IsHyperbolicAt (A U₀) lam L R := by
  rw [PaperLib.PDE.isHyperbolicAt_iff]
  exact (exists_isHyperbolicAt_iff_isRealDiagonalizable (A U₀)).symm

/-- Directional flux $F \cdot n = \sum_{i=0}^{d-1} n_i F_i(u)$ for a $d$-dimensional flux
family $F$ in unit direction $n \in \mathbb{R}^d$. -/
def directionalFlux {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (n : EuclideanSpace ℝ (Fin d)) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ ∑ i : Fin d, n i * F i u k

theorem directionalFlux_def {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (n : EuclideanSpace ℝ (Fin d)) (u : Fin m → ℝ) :
    directionalFlux F n u = fun k ↦ ∑ i : Fin d, n i * F i u k := by rfl

@[simp, grind =]
theorem directionalFlux_apply {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (n : EuclideanSpace ℝ (Fin d)) (u : Fin m → ℝ) (k : Fin m) :
    directionalFlux F n u k = ∑ i : Fin d, n i * F i u k := by rfl

/-- Directional Jacobian matrix $\sum_{i=0}^{d-1} n_i\,D F_i(u)$ of a $d$-dimensional flux
family $F$ in direction $n \in \mathbb{R}^d$ at state $u$. -/
noncomputable def directionalJacobian {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (n : EuclideanSpace ℝ (Fin d)) (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ i : Fin d, n i • jacobianMatrix (F i) u

theorem directionalJacobian_def {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (n : EuclideanSpace ℝ (Fin d)) (u : Fin m → ℝ) :
    directionalJacobian F n u = ∑ i : Fin d, n i • jacobianMatrix (F i) u := by rfl

@[simp, grind =]
theorem directionalJacobian_apply {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (n : EuclideanSpace ℝ (Fin d)) (u : Fin m → ℝ) (h j : Fin m) :
    directionalJacobian F n u h j = ∑ i : Fin d, n i * jacobianMatrix (F i) u h j := by
  rw [directionalJacobian_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.smul_apply, smul_eq_mul]

/-- When every flux component $F_i$ is Fréchet differentiable at $u$, the directional Jacobian
equals the Jacobian matrix of the directional flux $F \cdot n$. -/
theorem directionalJacobian_eq_jacobianMatrix_directionalFlux {d m : ℕ}
    (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) (n : EuclideanSpace ℝ (Fin d)) (u : Fin m → ℝ)
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (F i) u) :
    directionalJacobian F n u = jacobianMatrix (directionalFlux F n) u := by
  ext h j
  rw [directionalJacobian_apply, jacobianMatrix_apply]
  have hcomp : ∀ i : Fin d,
      HasFDerivAt (fun v ↦ n i * F i v h) (n i • fderiv ℝ (fun v ↦ F i v h) u) u := fun i ↦ by
    have hfi : DifferentiableAt ℝ (fun v ↦ F i v h) u := (differentiableAt_pi.mp (hF i)) h
    exact hfi.hasFDerivAt.const_smul (n i)
  have hsum : HasFDerivAt (fun v ↦ ∑ i : Fin d, n i * F i v h)
      (∑ i : Fin d, n i • fderiv ℝ (fun v ↦ F i v h) u) u := by
    simpa [Finset.sum_apply] using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hcomp i
  have heq : (fun v ↦ directionalFlux F n v h) = fun v ↦ ∑ i : Fin d, n i * F i v h := by
    ext v; exact directionalFlux_apply F n v h
  rw [heq, hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, jacobianMatrix_apply]

/-- Multi-dimensional hyperbolicity of a $d$-dimensional flux family $F$ at state $u$:
for every Euclidean unit vector $\|n\| = 1$, the directional Jacobian is pointwise hyperbolic. -/
def IsMultiDimHyperbolicAt {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin m → ℝ) : Prop :=
  ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
    ∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ),
      IsHyperbolicAt (directionalJacobian F n u) lam L R

theorem isMultiDimHyperbolicAt_def {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin m → ℝ) :
    IsMultiDimHyperbolicAt F u =
      (∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ),
          IsHyperbolicAt (directionalJacobian F n u) lam L R) := by rfl

@[simp, grind =]
theorem isMultiDimHyperbolicAt_iff {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin m → ℝ) :
    IsMultiDimHyperbolicAt F u ↔
      ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ),
          IsHyperbolicAt (directionalJacobian F n u) lam L R := by exact Iff.rfl

/-- Multi-dimensional hyperbolicity of $F$ on a state domain $U \subseteq \mathbb{R}^m$. -/
def IsMultiDimHyperbolicOn {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (U : Set (Fin m → ℝ)) : Prop :=
  ∀ u ∈ U, IsMultiDimHyperbolicAt F u

theorem isMultiDimHyperbolicOn_def {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (U : Set (Fin m → ℝ)) :
    IsMultiDimHyperbolicOn F U = (∀ u ∈ U, IsMultiDimHyperbolicAt F u) := by rfl

@[simp, grind =]
theorem isMultiDimHyperbolicOn_iff {d m : ℕ} (F : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (U : Set (Fin m → ℝ)) :
    IsMultiDimHyperbolicOn F U ↔ ∀ u ∈ U, IsMultiDimHyperbolicAt F u := by exact Iff.rfl

/-- In one spatial dimension ($d = 1$), pointwise hyperbolicity of $Df_0(u)$ implies
multi-dimensional hyperbolicity at $u$. -/
theorem IsMultiDimHyperbolicAt.of_isHyperbolicAt_one {m : ℕ}
    {F : Fin 1 → (Fin m → ℝ) → (Fin m → ℝ)} {u : Fin m → ℝ}
    {lam : Fin m → ℝ} {L R : Matrix (Fin m) (Fin m) ℝ}
    (h : IsHyperbolicAt (jacobianMatrix (F 0) u) lam L R) :
    IsMultiDimHyperbolicAt F u := by
  rw [isMultiDimHyperbolicAt_iff]
  intro n hn
  have hsq : n 0 ^ 2 = 1 := by
    have hnorm := EuclideanSpace.real_norm_sq_eq n
    rw [hn, one_pow] at hnorm
    simpa using hnorm.symm
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · refine ⟨lam, L, R, ?_⟩
    have hd : directionalJacobian F n u = jacobianMatrix (F 0) u := by
      simp [directionalJacobian_def, hpos]
    rwa [hd]
  · refine ⟨-lam, L, R, ?_⟩
    have hd : directionalJacobian F n u = -jacobianMatrix (F 0) u := by
      simp [directionalJacobian_def, hneg]
    rw [hd, isHyperbolicAt_iff]
    rcases (isHyperbolicAt_iff (jacobianMatrix (F 0) u) lam L R).mp h with ⟨hLR, hA⟩
    refine ⟨hLR, ?_⟩
    have hdiag : Matrix.diagonal (-lam) = -Matrix.diagonal lam := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_neg, Matrix.neg_mul, ← hA]

end Hyperbolicity

/-! ### Section 2: Change of Variables and Eigenstructure Transformation -/

section ChangeOfVars

/-- Transformed Jacobian matrix $J_V A J_V^{-1}$ under a state change of variables with Jacobian
$J_V$ and inverse Jacobian $J_V^{-1}$. -/
def transformedJacobian {m : ℕ} (J_V A J_V_inv : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  J_V * A * J_V_inv

theorem transformedJacobian_def {m : ℕ} (J_V A J_V_inv : Matrix (Fin m) (Fin m) ℝ) :
    transformedJacobian J_V A J_V_inv = J_V * A * J_V_inv := by rfl

@[simp, grind =]
theorem transformedJacobian_apply {m : ℕ} (J_V A J_V_inv : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    transformedJacobian J_V A J_V_inv i j = (J_V * A * J_V_inv) i j := by rfl

/-- Transformed right eigenmatrix $J_V R$ under a state change of variables with Jacobian $J_V$. -/
def transformedRightEig {m : ℕ} (J_V R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  J_V * R

theorem transformedRightEig_def {m : ℕ} (J_V R : Matrix (Fin m) (Fin m) ℝ) :
    transformedRightEig J_V R = J_V * R := by rfl

@[simp, grind =]
theorem transformedRightEig_apply {m : ℕ} (J_V R : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    transformedRightEig J_V R i j = (J_V * R) i j := by rfl

/-- Transformed left eigenmatrix $L J_V^{-1}$ under a state change of variables with inverse
Jacobian $J_V^{-1}$. -/
def transformedLeftEig {m : ℕ} (L J_V_inv : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  L * J_V_inv

theorem transformedLeftEig_def {m : ℕ} (L J_V_inv : Matrix (Fin m) (Fin m) ℝ) :
    transformedLeftEig L J_V_inv = L * J_V_inv := by rfl

@[simp, grind =]
theorem transformedLeftEig_apply {m : ℕ} (L J_V_inv : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    transformedLeftEig L J_V_inv i j = (L * J_V_inv) i j := by rfl

/-- Invariance of pointwise hyperbolicity under an invertible change of variables:
$J_V A J_V^{-1}$ retains the eigenvalues $\lambda$ with transformed left and right eigenmatrices
$L J_V^{-1}$ and $J_V R$. -/
theorem IsHyperbolicAt.changeOfVars {m : ℕ} {A L R J_V J_V_inv : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hA : IsHyperbolicAt A lam L R) (hinv : J_V_inv * J_V = 1) :
    IsHyperbolicAt (transformedJacobian J_V A J_V_inv) lam
      (transformedLeftEig L J_V_inv) (transformedRightEig J_V R) := by
  rcases (isHyperbolicAt_iff A lam L R).mp hA with ⟨hLR, hdecomp⟩
  rw [isHyperbolicAt_iff]
  refine ⟨?_, ?_⟩
  · rw [transformedLeftEig_def, transformedRightEig_def]
    calc (L * J_V_inv) * (J_V * R) = L * (J_V_inv * J_V) * R := by simp only [Matrix.mul_assoc]
      _ = L * R := by rw [hinv, Matrix.mul_one]
      _ = 1 := hLR
  · rw [transformedJacobian_def, transformedRightEig_def, transformedLeftEig_def, hdecomp]
    simp only [Matrix.mul_assoc]

/-- Change-of-variables equivalence for classical solutions of 1D quasilinear systems: if $u$
solves $\partial_t u + A(u)\,\partial_x u = 0$ on $\Omega$, $V$ is differentiable along $u(\Omega)$,
and $B(V(u)) = J_V(u) A(u) J_V(u)^{-1}$, then $v = V \circ u$ solves
$\partial_t v + B(v)\,\partial_x v = 0$ on $\Omega$. -/
theorem satisfiesQuasilinearSystem_changeOfVars {m : ℕ}
    {A B J_V_inv : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {V : (Fin m → ℝ) → (Fin m → ℝ)} {u : ℝ → ℝ → Fin m → ℝ} {Ω : Set (ℝ × ℝ)}
    (hu : SatisfiesQuasilinearSystem A u Ω)
    (hV : ∀ p ∈ Ω, DifferentiableAt ℝ V (u p.1 p.2))
    (hinv : ∀ p ∈ Ω, J_V_inv (u p.1 p.2) * jacobianMatrix V (u p.1 p.2) = 1)
    (hB : ∀ p ∈ Ω, B (V (u p.1 p.2)) =
      transformedJacobian (jacobianMatrix V (u p.1 p.2)) (A (u p.1 p.2)) (J_V_inv (u p.1 p.2))) :
    SatisfiesQuasilinearSystem B (fun t x ↦ V (u t x)) Ω := by
  rw [satisfiesQuasilinearSystem_iff]
  intro p hp i
  have hup := hu p hp
  have hut : HasDerivAt (fun t ↦ u t p.2) (fun j ↦ deriv (fun t ↦ u t p.2 j) p.1) p.1 :=
    hasDerivAt_pi.mpr fun j ↦ (hup j).1.hasDerivAt
  have hux : HasDerivAt (fun x ↦ u p.1 x) (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) p.2 :=
    hasDerivAt_pi.mpr fun j ↦ (hup j).2.1.hasDerivAt
  have hdt : ∀ k : Fin m,
      HasDerivAt (fun t ↦ V (u t p.2) k)
        ((jacobianMatrix V (u p.1 p.2)).mulVec (fun j ↦ deriv (fun t ↦ u t p.2 j) p.1) k)
        p.1 := fun k ↦ by
    have hVk : DifferentiableAt ℝ (fun z ↦ V z k) (u p.1 p.2) :=
      (differentiableAt_pi.mp (hV p hp)) k
    have hd := hVk.hasFDerivAt.comp_hasDerivAt p.1 hut
    rwa [← jacobianMatrix_mulVec_eq_fderiv] at hd
  have hdx : ∀ k : Fin m,
      HasDerivAt (fun x ↦ V (u p.1 x) k)
        ((jacobianMatrix V (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) k)
        p.2 := fun k ↦ by
    have hVk : DifferentiableAt ℝ (fun z ↦ V z k) (u p.1 p.2) :=
      (differentiableAt_pi.mp (hV p hp)) k
    have hd := hVk.hasFDerivAt.comp_hasDerivAt p.2 hux
    rwa [← jacobianMatrix_mulVec_eq_fderiv] at hd
  refine ⟨(hdt i).differentiableAt, (hdx i).differentiableAt, ?_⟩
  have hdx_vec : (fun k : Fin m ↦ deriv (fun x ↦ V (u p.1 x) k) p.2) =
      (jacobianMatrix V (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) := by
    ext k; exact (hdx k).deriv
  have hsum_zero : (fun j : Fin m ↦ deriv (fun t ↦ u t p.2 j) p.1) +
      (A (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) = 0 := by
    ext j; exact (hup j).2.2
  rw [(hdt i).deriv, hdx_vec, hB p hp, transformedJacobian_def]
  calc (jacobianMatrix V (u p.1 p.2)).mulVec (fun j ↦ deriv (fun t ↦ u t p.2 j) p.1) i +
        (jacobianMatrix V (u p.1 p.2) * A (u p.1 p.2) * J_V_inv (u p.1 p.2)).mulVec
          ((jacobianMatrix V (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2)) i
      = (jacobianMatrix V (u p.1 p.2)).mulVec (fun j ↦ deriv (fun t ↦ u t p.2 j) p.1) i +
          (jacobianMatrix V (u p.1 p.2) * A (u p.1 p.2) *
            (J_V_inv (u p.1 p.2) * jacobianMatrix V (u p.1 p.2))).mulVec
            (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) i := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (jacobianMatrix V (u p.1 p.2)).mulVec (fun j ↦ deriv (fun t ↦ u t p.2 j) p.1) i +
          (jacobianMatrix V (u p.1 p.2)).mulVec
            ((A (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2)) i := by
          rw [hinv p hp, Matrix.mul_one, Matrix.mulVec_mulVec]
    _ = (jacobianMatrix V (u p.1 p.2)).mulVec
          ((fun j ↦ deriv (fun t ↦ u t p.2 j) p.1) +
            (A (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2)) i := by
          rw [Matrix.mulVec_add]; rfl
    _ = 0 := by rw [hsum_zero, Matrix.mulVec_zero]; rfl

end ChangeOfVars

/-! ### Section 3: Riemann Invariants, Eigenmatrix Sparsity, and Diagonalization -/

section RiemannInvariants

/-- If $V_i$ is a $k$-Riemann invariant (`PaperLib.PDE.VolpertHyperbolic.IsRiemannInvariantOn`)
on $U$ with respect to the $k$-th right eigenvector column $r(\cdot, k)$ of $R$, then the $(i, k)$
entry of the transformed right eigenmatrix $DV(u) R$ vanishes at every $u \in U$. -/
theorem transformedRightEig_jacobianMatrix_eq_zero {m : ℕ}
    {V : (Fin m → ℝ) → (Fin m → ℝ)} {r : (Fin m → ℝ) → Fin m → (Fin m → ℝ)}
    {R : Matrix (Fin m) (Fin m) ℝ} {U : Set (Fin m → ℝ)} {u : Fin m → ℝ} {i k : Fin m}
    (hu : u ∈ U) (hR : ∀ j : Fin m, R j k = r u k j)
    (hri : IsRiemannInvariantOn (fun z ↦ V z i) (fun z ↦ r z k) U) :
    transformedRightEig (jacobianMatrix V u) R i k = 0 := by
  rw [transformedRightEig_apply, Matrix.mul_apply]
  have hmul : ∑ j : Fin m, jacobianMatrix V u i j * R j k =
      (jacobianMatrix V u).mulVec (r u k) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR j]
  rw [hmul, jacobianMatrix_mulVec_eq_fderiv]
  exact ((isRiemannInvariantOn_iff (w := fun z ↦ V z i) (r := fun z ↦ r z k) (G := U)).mp hri
    u hu).2

/-- Simultaneous diagonalization of transformed right eigenmatrix, transformed left eigenmatrix,
and transformed Jacobian when all off-diagonal entries of $J_V R$ vanish. -/
theorem diagonal_of_isRiemannInvariant_offDiag {m : ℕ}
    {A L R J_V J_V_inv : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hA : IsHyperbolicAt A lam L R) (hinv : J_V_inv * J_V = 1)
    (hoff : ∀ i k : Fin m, i ≠ k → (J_V * R) i k = 0) :
    (transformedRightEig J_V R).IsDiag ∧
      (transformedLeftEig L J_V_inv).IsDiag ∧
      transformedJacobian J_V A J_V_inv = Matrix.diagonal lam := by
  have hcov := hA.changeOfVars hinv
  have hRL' : transformedRightEig J_V R * transformedLeftEig L J_V_inv = 1 := hcov.right_mul_left
  have hRdiag : (transformedRightEig J_V R).IsDiag := by
    intro i k hik
    rw [transformedRightEig_apply]
    exact hoff i k hik
  have hR_eq : transformedRightEig J_V R =
      Matrix.diagonal (transformedRightEig J_V R).diag := hRdiag.diagonal_diag.symm
  have hdiag_inv : ∀ i : Fin m,
      (transformedRightEig J_V R).diag i * transformedLeftEig L J_V_inv i i = 1 := fun i ↦ by
    have h1 := congrFun (congrFun hRL' i) i
    rw [hR_eq, Matrix.diagonal_mul] at h1
    simpa using h1
  have hLdiag : (transformedLeftEig L J_V_inv).IsDiag := by
    intro i k hik
    have h0 := congrFun (congrFun hRL' i) k
    rw [hR_eq, Matrix.diagonal_mul, Matrix.one_apply_ne hik] at h0
    have hne : (transformedRightEig J_V R).diag i ≠ 0 :=
      left_ne_zero_of_mul_eq_one (hdiag_inv i)
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hL_eq : transformedLeftEig L J_V_inv =
      Matrix.diagonal (transformedLeftEig L J_V_inv).diag := hLdiag.diagonal_diag.symm
  refine ⟨hRdiag, hLdiag, ?_⟩
  rw [(isHyperbolicAt_iff _ _ _ _).mp hcov |>.2, hR_eq, hL_eq,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i k
  by_cases hik : i = k
  · subst hik
    simp only [Matrix.diagonal_apply_eq]
    calc (transformedRightEig J_V R).diag i * lam i * transformedLeftEig L J_V_inv i i
        = lam i * ((transformedRightEig J_V R).diag i * transformedLeftEig L J_V_inv i i) := by
            ring
      _ = lam i := by rw [hdiag_inv i, mul_one]
  · simp [hik]

/-- Simultaneous diagonalization under a full coordinate system of off-diagonal Riemann
invariants $V_i$ ($i \neq k$) on $U$. -/
theorem diagonal_of_isRiemannInvariant {m : ℕ}
    {A L R J_V_inv : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {V : (Fin m → ℝ) → (Fin m → ℝ)} {r : (Fin m → ℝ) → Fin m → (Fin m → ℝ)}
    {U : Set (Fin m → ℝ)} {u : Fin m → ℝ}
    (hu : u ∈ U) (hA : IsHyperbolicAt A lam L R) (hR : ∀ j k : Fin m, R j k = r u k j)
    (hinv : J_V_inv * jacobianMatrix V u = 1)
    (hri : ∀ i k : Fin m, i ≠ k → IsRiemannInvariantOn (fun z ↦ V z i) (fun z ↦ r z k) U) :
    (transformedRightEig (jacobianMatrix V u) R).IsDiag ∧
      (transformedLeftEig L J_V_inv).IsDiag ∧
      transformedJacobian (jacobianMatrix V u) A J_V_inv = Matrix.diagonal lam := by
  refine diagonal_of_isRiemannInvariant_offDiag hA hinv fun i k hik ↦ ?_
  rw [← transformedRightEig_apply]
  exact transformedRightEig_jacobianMatrix_eq_zero hu (fun j ↦ hR j k) (hri i k hik)

/-- In dimension $m = 2$, $2 \times 2$ triangular rigidity forces $(J_V A J_V^{-1})_{ik} = 0$
whenever $i \neq k$ and $(J_V R)_{ik} = 0$, showing why $m \ge 3$ is minimal for same-entry
non-vanishing. -/
theorem transformedJacobian_eq_zero_of_isRiemannInvariant_fin_two
    {A L R J_V J_V_inv : Matrix (Fin 2) (Fin 2) ℝ} {lam : Fin 2 → ℝ} {i k : Fin 2}
    (hik : i ≠ k) (hA : IsHyperbolicAt A lam L R) (hinv : J_V_inv * J_V = 1)
    (hoff : (J_V * R) i k = 0) :
    transformedJacobian J_V A J_V_inv i k = 0 := by
  have hcov := hA.changeOfVars hinv
  have hRL' := hcov.right_mul_left
  have hRik : transformedRightEig J_V R i k = 0 := by
    rw [transformedRightEig_apply]; exact hoff
  have hsum : ∀ f : Fin 2 → ℝ, ∑ p : Fin 2, f p = f i + f k := fun f ↦ by
    fin_cases i <;> fin_cases k <;> simp_all [Fin.sum_univ_two, add_comm]
  have h1 : transformedRightEig J_V R i i * transformedLeftEig L J_V_inv i i +
      transformedRightEig J_V R i k * transformedLeftEig L J_V_inv k i = 1 := by
    have h := congrFun (congrFun hRL' i) i
    rwa [Matrix.mul_apply, hsum, Matrix.one_apply_eq] at h
  have h0 : transformedRightEig J_V R i i * transformedLeftEig L J_V_inv i k +
      transformedRightEig J_V R i k * transformedLeftEig L J_V_inv k k = 0 := by
    have h := congrFun (congrFun hRL' i) k
    rwa [Matrix.mul_apply, hsum, Matrix.one_apply_ne hik] at h
  rw [hRik, zero_mul, add_zero] at h1 h0
  have hLik : transformedLeftEig L J_V_inv i k = 0 :=
    (mul_eq_zero.mp h0).resolve_left (left_ne_zero_of_mul_eq_one h1)
  rw [(isHyperbolicAt_iff _ _ _ _).mp hcov |>.2]
  simp only [Matrix.mul_apply, hsum]
  rw [hRik, hLik]
  simp [hik]

end RiemannInvariants

/-! ### Section 4: Counterexamples and Positive/Negative Witnesses -/

section CounterexamplesAndWitnesses

private def shearMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private lemma shearMatrix2_sq : shearMatrix2 * shearMatrix2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix2, Matrix.mul_apply]

private lemma not_isHyperbolicAt_shearMatrix2 (lam : Fin 2 → ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ IsHyperbolicAt shearMatrix2 lam L R := by
  intro h
  rcases (isHyperbolicAt_iff shearMatrix2 lam L R).mp h with ⟨hLR, hA⟩
  have hsq : R * (Matrix.diagonal lam * Matrix.diagonal lam) * L = 0 := by
    calc R * (Matrix.diagonal lam * Matrix.diagonal lam) * L
        = R * Matrix.diagonal lam * 1 * Matrix.diagonal lam * L := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = R * Matrix.diagonal lam * (L * R) * Matrix.diagonal lam * L := by rw [hLR]
      _ = (R * Matrix.diagonal lam * L) * (R * Matrix.diagonal lam * L) := by
            simp only [Matrix.mul_assoc]
      _ = shearMatrix2 * shearMatrix2 := by rw [← hA]
      _ = 0 := shearMatrix2_sq
  have hDsq : Matrix.diagonal lam * Matrix.diagonal lam = 0 := by
    calc Matrix.diagonal lam * Matrix.diagonal lam
        = (L * R) * (Matrix.diagonal lam * Matrix.diagonal lam) * (L * R) := by
            rw [hLR, Matrix.one_mul, Matrix.mul_one]
      _ = L * (R * (Matrix.diagonal lam * Matrix.diagonal lam) * L) * R := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsq, Matrix.mul_zero, Matrix.zero_mul]
  have hlam : lam = 0 := by
    ext i
    have hi := congrFun (congrFun hDsq i) i
    rw [Matrix.diagonal_mul_diagonal] at hi
    simpa using hi
  rw [hlam] at hA
  have h01 := congrFun (congrFun hA 0) 1
  simp [shearMatrix2] at h01

private lemma fderiv_linear_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u w : Fin m → ℝ)
    (i : Fin m) :
    DifferentiableAt ℝ (fun z : Fin m → ℝ ↦ M.mulVec z i) u ∧
      fderiv ℝ (fun z : Fin m → ℝ ↦ M.mulVec z i) u w = M.mulVec w i := by
  let L : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin m, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j
  have hL : (L : (Fin m → ℝ) → ℝ) = fun z ↦ M.mulVec z i := by
    ext z; simp [L, Matrix.mulVec, dotProduct]
  have hfd := L.hasFDerivAt (x := u)
  rw [hL] at hfd
  exact ⟨hfd.differentiableAt, by rw [hfd.fderiv, hL]⟩

private lemma jacobianMatrix_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    jacobianMatrix (fun z ↦ M.mulVec z) u = M := by
  ext i j
  rw [jacobianMatrix_apply, (fderiv_linear_apply M u (Pi.single j 1) i).2]
  simp [Matrix.mulVec_single]

/-- Explicit $2 \times 2$ counterexample showing that even with strictly increasing eigenvalues
and a globally smooth bijective transformation $V$ such that $V_0$ is a $1$-Riemann invariant on
$\mathbb{R}^2$ ($0 \neq 1$, so $(J_V R)_{01} = 0$ and $(J_V A J_V^{-1})_{01} = 0$), the
transformed Jacobian remains non-diagonal because $(J_V A J_V^{-1})_{10} \neq 0$. -/
theorem exists_not_diag_transformedJacobian_of_isRiemannInvariant_fin_two :
    ∃ (A L R J_V_inv : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ)
      (V : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (r : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ))
      (u : Fin 2 → ℝ) (i k : Fin 2),
      i ≠ k ∧ StrictMono lam ∧ Differentiable ℝ V ∧ Function.Bijective V ∧
      IsHyperbolicAt A lam L R ∧ (∀ z j l, R j l = r z l j) ∧
      (∀ z, J_V_inv * jacobianMatrix V z = 1 ∧ jacobianMatrix V z * J_V_inv = 1) ∧
      IsRiemannInvariantOn (fun z ↦ V z i) (fun z ↦ r z k) univ ∧
      transformedRightEig (jacobianMatrix V u) R i k = 0 ∧
      transformedJacobian (jacobianMatrix V u) A J_V_inv k i ≠ 0 := by
  let lam : Fin 2 → ℝ := ![1, 2]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
  let J_V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun p q : Fin 2 ↦ if p = 1 ∧ q = 0 then 1 else if p = q then 1 else 0
  let J_V_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun p q : Fin 2 ↦ if p = 1 ∧ q = 0 then -1 else if p = q then 1 else 0
  let V : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ J_V.mulVec z
  let r : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) := fun _ l ↦ Pi.single l 1
  have hL_inv : J_V_inv * J_V = 1 := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [J_V, J_V_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_inv : J_V * J_V_inv = 1 := mul_eq_one_comm.mp hL_inv
  have hmono : StrictMono lam := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [lam] at hab ⊢
  have hdiff : Differentiable ℝ V := fun z ↦
    differentiableAt_pi.mpr fun p ↦ (fderiv_linear_apply J_V z 0 p).1
  have hbij : Function.Bijective V := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun w ↦ J_V_inv.mulVec w, fun z ↦ ?_, fun w ↦ ?_⟩
    · simp [V, Matrix.mulVec_mulVec, hL_inv]
    · simp [V, Matrix.mulVec_mulVec, hR_inv]
  refine ⟨A, 1, 1, J_V_inv, lam, V, r, 0, 0, 1, by decide, hmono, hdiff, hbij,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isHyperbolicAt_iff]; simp [A]
  · intro _ j l; simp [r, Matrix.one_apply, Pi.single_apply]
  · intro z; rw [jacobianMatrix_mulVec]; exact ⟨hL_inv, hR_inv⟩
  · rw [isRiemannInvariantOn_iff]
    intro z _
    have hfd := fderiv_linear_apply J_V z (r z 1) 0
    refine ⟨hfd.1, ?_⟩
    rw [hfd.2]
    simp [J_V, r, Matrix.mulVec, dotProduct]
  · rw [jacobianMatrix_mulVec, transformedRightEig_apply, Matrix.mul_one]
    simp [J_V]
  · rw [jacobianMatrix_mulVec, transformedJacobian_apply]
    simp only [A, lam, J_V, J_V_inv, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- Explicit $3 \times 3$ counterexample with $i \neq k$ ($i = 0, k = 1$), strictly increasing
eigenvalues, and a globally smooth bijective transformation $V$ where $V_0$ is a $1$-Riemann
invariant on $\mathbb{R}^3$ (so $(J_V R)_{01} = 0$), yet $(J_V A J_V^{-1})_{01} \neq 0$. -/
theorem exists_transformedJacobian_ne_zero_of_isRiemannInvariant :
    ∃ (A L R J_V_inv : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ)
      (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (r : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ))
      (u : Fin 3 → ℝ) (i k : Fin 3),
      i ≠ k ∧ StrictMono lam ∧ Differentiable ℝ V ∧ Function.Bijective V ∧
      IsHyperbolicAt A lam L R ∧ (∀ z j l, R j l = r z l j) ∧
      (∀ z, J_V_inv * jacobianMatrix V z = 1 ∧ jacobianMatrix V z * J_V_inv = 1) ∧
      IsRiemannInvariantOn (fun z ↦ V z i) (fun z ↦ r z k) univ ∧
      transformedRightEig (jacobianMatrix V u) R i k = 0 ∧
      transformedJacobian (jacobianMatrix V u) A J_V_inv i k ≠ 0 := by
  let lam : Fin 3 → ℝ := ![1, 2, 3]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
  let J_V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q : Fin 3 ↦
    if p = 0 ∧ q = 0 then 1 else if p = 0 ∧ q = 2 then 1
    else if p = 1 ∧ q = 1 then 1 else if p = 2 ∧ q = 1 then 1
    else if p = 2 ∧ q = 2 then 2 else 0
  let J_V_inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q : Fin 3 ↦
    if p = 0 ∧ q = 0 then 1 else if p = 0 ∧ q = 1 then 1 / 2
    else if p = 0 ∧ q = 2 then -(1 / 2) else if p = 1 ∧ q = 1 then 1
    else if p = 2 ∧ q = 1 then -(1 / 2) else if p = 2 ∧ q = 2 then 1 / 2 else 0
  let V : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦ J_V.mulVec z
  let r : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) := fun _ l ↦ Pi.single l 1
  have hL_inv : J_V_inv * J_V = 1 := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [J_V, J_V_inv, Matrix.mul_apply, Fin.sum_univ_three]
  have hR_inv : J_V * J_V_inv = 1 := mul_eq_one_comm.mp hL_inv
  have hmono : StrictMono lam := fun a b hab ↦ by
    (fin_cases a <;> fin_cases b <;> simp [lam] at hab ⊢); norm_num
  have hdiff : Differentiable ℝ V := fun z ↦
    differentiableAt_pi.mpr fun p ↦ (fderiv_linear_apply J_V z 0 p).1
  have hbij : Function.Bijective V := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun w ↦ J_V_inv.mulVec w, fun z ↦ ?_, fun w ↦ ?_⟩
    · simp [V, Matrix.mulVec_mulVec, hL_inv]
    · simp [V, Matrix.mulVec_mulVec, hR_inv]
  refine ⟨A, 1, 1, J_V_inv, lam, V, r, 0, 0, 1, by decide, hmono, hdiff, hbij,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isHyperbolicAt_iff]; simp [A]
  · intro _ j l; simp [r, Matrix.one_apply, Pi.single_apply]
  · intro z; rw [jacobianMatrix_mulVec]; exact ⟨hL_inv, hR_inv⟩
  · rw [isRiemannInvariantOn_iff]
    intro z _
    have hfd := fderiv_linear_apply J_V z (r z 1) 0
    refine ⟨hfd.1, ?_⟩
    rw [hfd.2]
    simp [J_V, r, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [jacobianMatrix_mulVec, transformedRightEig_apply, Matrix.mul_one]
    simp [J_V]
  · rw [jacobianMatrix_mulVec, transformedJacobian_apply]
    simp only [A, lam, J_V, J_V_inv, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num

/-- Positive witness for `IsHyperbolicAt` on $\mathbb{R}^2$. -/
theorem exists_isHyperbolicAt :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ),
      IsHyperbolicAt A lam L R :=
  ⟨Matrix.diagonal ![1, 2], ![1, 2], 1, 1, by rw [isHyperbolicAt_iff]; simp⟩

/-- Positive witness showing `IsHyperbolicAt` permits repeated eigenvalues where
`IsStrictlyHyperbolicAt` fails. -/
theorem exists_isHyperbolicAt_not_isStrictlyHyperbolicAt :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (l r : Fin 2 → Fin 2 → ℝ),
      IsHyperbolicAt A lam (Matrix.of fun i j ↦ l i j) (Matrix.of fun j i ↦ r i j) ∧
      ¬ IsStrictlyHyperbolicAt A lam l r := by
  let lam : Fin 2 → ℝ := ![1, 1]
  let l : Fin 2 → Fin 2 → ℝ := fun i ↦ Pi.single i 1
  refine ⟨1, lam, l, l, ?_, ?_⟩
  · rw [isHyperbolicAt_iff]
    have hI : (Matrix.of fun i j : Fin 2 ↦ l i j) = 1 := by
      ext i j; simp [l, Matrix.one_apply, Pi.single_apply, eq_comm]
    have hI' : (Matrix.of fun j i : Fin 2 ↦ l i j) = 1 := by
      ext j i; simp [l, Matrix.one_apply, Pi.single_apply]
    have hD : Matrix.diagonal lam = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lam]
    rw [hI, hI', hD]; simp
  · intro h
    have hlt := h.1 (show (0 : Fin 2) < 1 by decide)
    simp [lam] at hlt

/-- Negative witness for `IsHyperbolicAt` on $\mathbb{R}^2$: the nilpotent shear matrix admits no
real diagonalization. -/
theorem exists_not_isHyperbolicAt :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ∀ (lam : Fin 2 → ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ), ¬ IsHyperbolicAt A lam L R :=
  ⟨shearMatrix2, not_isHyperbolicAt_shearMatrix2⟩

/-- Positive witness for `IsMultiDimHyperbolicAt` on $\mathbb{R}^2$ ($d = 2, m = 2$). -/
theorem exists_isMultiDimHyperbolicAt :
    ∃ (F : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : Fin 2 → ℝ),
      IsMultiDimHyperbolicAt F u := by
  let D0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let D1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 4]
  let F : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i z ↦ if i = 0 then D0.mulVec z else D1.mulVec z
  refine ⟨F, 0, ?_⟩
  rw [isMultiDimHyperbolicAt_iff]
  intro n _
  refine ⟨fun k ↦ n 0 * ![1, 2] k + n 1 * ![3, 4] k, 1, 1, ?_⟩
  rw [isHyperbolicAt_iff]
  refine ⟨by simp, ?_⟩
  have hJ0 : jacobianMatrix (F 0) 0 = D0 := by simpa [F] using jacobianMatrix_mulVec D0 0
  have hJ1 : jacobianMatrix (F 1) 0 = D1 := by simpa [F] using jacobianMatrix_mulVec D1 0
  ext i j
  rw [directionalJacobian_apply, Fin.sum_univ_two, hJ0, hJ1]
  fin_cases i <;> fin_cases j <;> simp [D0, D1]

/-- Negative witness for `IsMultiDimHyperbolicAt` on $\mathbb{R}^2$ ($d = 2, m = 2$). -/
theorem exists_not_isMultiDimHyperbolicAt :
    ∃ (F : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : Fin 2 → ℝ),
      ¬ IsMultiDimHyperbolicAt F u := by
  let F : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun i z ↦ if i = 0 then shearMatrix2.mulVec z else 0
  refine ⟨F, 0, fun h ↦ ?_⟩
  let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hnsq : ‖n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [n, Fin.sum_univ_two]
  have hn : ‖n‖ = 1 := by
    rcases sq_eq_one_iff.mp hnsq with h1 | hneg
    · exact h1
    · linarith [norm_nonneg n]
  obtain ⟨lam, L, R, hhyp⟩ := (isMultiDimHyperbolicAt_iff F 0).mp h n hn
  have hJ0 : jacobianMatrix (F 0) 0 = shearMatrix2 := by
    simpa [F] using jacobianMatrix_mulVec shearMatrix2 0
  have hJ1 : jacobianMatrix (F 1) 0 = 0 := by
    ext i j; simp [F, jacobianMatrix_apply]
  have hdir : directionalJacobian F n 0 = shearMatrix2 := by
    ext i j
    rw [directionalJacobian_apply, Fin.sum_univ_two, hJ0, hJ1]
    simp [n]
  rw [hdir] at hhyp
  exact not_isHyperbolicAt_shearMatrix2 lam L R hhyp

/-- Positive witness for `IsMultiDimHyperbolicOn` on $\mathbb{R}^2$ ($d = 2, m = 2$). -/
theorem exists_isMultiDimHyperbolicOn :
    ∃ (F : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (U : Set (Fin 2 → ℝ)),
      U.Nonempty ∧ IsMultiDimHyperbolicOn F U := by
  let D0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let D1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 4]
  let F : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i z ↦ if i = 0 then D0.mulVec z else D1.mulVec z
  refine ⟨F, univ, univ_nonempty, ?_⟩
  rw [isMultiDimHyperbolicOn_iff]
  intro u _
  rw [isMultiDimHyperbolicAt_iff]
  intro n _
  refine ⟨fun k ↦ n 0 * ![1, 2] k + n 1 * ![3, 4] k, 1, 1, ?_⟩
  rw [isHyperbolicAt_iff]
  refine ⟨by simp, ?_⟩
  have hJ0 : jacobianMatrix (F 0) u = D0 := by simpa [F] using jacobianMatrix_mulVec D0 u
  have hJ1 : jacobianMatrix (F 1) u = D1 := by simpa [F] using jacobianMatrix_mulVec D1 u
  ext i j
  rw [directionalJacobian_apply, Fin.sum_univ_two, hJ0, hJ1]
  fin_cases i <;> fin_cases j <;> simp [D0, D1]

/-- Negative witness for `IsMultiDimHyperbolicOn` on $\mathbb{R}^2$ ($d = 2, m = 2$). -/
theorem exists_not_isMultiDimHyperbolicOn :
    ∃ (F : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (U : Set (Fin 2 → ℝ)),
      U.Nonempty ∧ ¬ IsMultiDimHyperbolicOn F U := by
  obtain ⟨F, u, hnot⟩ := exists_not_isMultiDimHyperbolicAt
  exact ⟨F, {u}, singleton_nonempty u, fun h ↦ hnot ((isMultiDimHyperbolicOn_iff F {u}).mp h u rfl)⟩

end CounterexamplesAndWitnesses

end ConservationLaw
