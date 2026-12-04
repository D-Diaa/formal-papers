/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.SymplecticGroup
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.RobustControl.HInftyCertificate

import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Closed-Loop LTI Transfer Matrices, H∞ Hamiltonian Matrices, and the Bruinsma–Steinbuch Test

This module formalizes continuous-time LTI transfer matrices, the strictly proper
$\mathcal{H}_\infty$ Hamiltonian matrix, the Bruinsma–Steinbuch imaginary-axis eigenvalue
characterization, the exact frequency-domain $\mathcal{H}_\infty$ norm certificate for
Hurwitz-stable systems, and concrete sign-sharpness and `Fin 2` witnesses.

In the closed-loop state-feedback definitions (`closedLoopTransferMatrix` and
`admissibleMixedGainSet`), the plant uses the convention $\dot{x} = A x + B_1 u + B_2 w$,
$z = C x + D u$, where $B_1$ is the control-input matrix and $B_2$ is the disturbance-input
matrix (opposite to the DGKF $(B_1 w + B_2 u)$ ordering).

## Main definitions

- `PaperLib.Matrix.ltiTransferMatrix`, `PaperLib.Matrix.closedLoopTransferMatrix`: transfer
  matrix $T(s) = H^{\mathbb{C}} (s I - F^{\mathbb{C}})^{-1} G^{\mathbb{C}}$ and its closed-loop
  specialization under state feedback $u = -K x$.
- `PaperLib.Matrix.hInftyHamiltonian`: the $2n \times 2n$ strictly proper $\mathcal{H}_\infty$
  Hamiltonian block matrix.
- `PaperLib.Matrix.ltiHInftyNorm`, `PaperLib.Matrix.admissibleMixedGainSet`: frequency-domain
  $\mathcal{H}_\infty$ norm and admissible mixed $\mathcal{H}_2/\mathcal{H}_\infty$ state-feedback
  gain set $\mathcal{K}_\gamma$.
- `PaperLib.Matrix.scalarNegOneMatrix`, `PaperLib.Matrix.mixedH2HInfWitnessAFinTwo`,
  `PaperLib.Matrix.mixedH2HInfWitnessB1FinTwo`, `PaperLib.Matrix.mixedH2HInfWitnessB2FinTwo`,
  `PaperLib.Matrix.mixedH2HInfWitnessCFinTwo`, `PaperLib.Matrix.mixedH2HInfWitnessDFinTwo`,
  `PaperLib.Matrix.mixedH2HInfWitnessKFinTwo`: scalar sign-sharpness and nontrivial `Fin 2`
  mixed $\mathcal{H}_2/\mathcal{H}_\infty$ state-space witnesses.

## Main results

- `PaperLib.Matrix.ltiTransferMatrix_def`, `PaperLib.Matrix.ltiTransferMatrix_apply`,
  `PaperLib.Matrix.closedLoopTransferMatrix_def`, `PaperLib.Matrix.closedLoopTransferMatrix_apply`,
  `PaperLib.Matrix.hInftyHamiltonian_def`, `PaperLib.Matrix.toBlocks₁₁_hInftyHamiltonian`,
  `PaperLib.Matrix.toBlocks₁₂_hInftyHamiltonian`, `PaperLib.Matrix.toBlocks₂₁_hInftyHamiltonian`,
  `PaperLib.Matrix.toBlocks₂₂_hInftyHamiltonian`: definitional, entrywise, and block-extraction
  API for transfer matrices and the Hamiltonian block matrix.
- `PaperLib.Matrix.isSymm_J_mul_hInftyHamiltonian`, `PaperLib.Matrix.transpose_mul_self_sub_mul`:
  symplectic generator symmetry $(J H_{\mathrm{cl}})^\top = J H_{\mathrm{cl}}$ and the orthogonal
  stage-cost identity $(C - D K)^\top (C - D K) = Q + K^\top R K$.
- `PaperLib.Matrix.isUnit_I_mul_smul_add_transpose_of_isUnit_sub`,
  `PaperLib.Matrix.neg_inv_I_mul_smul_add_transpose_eq_conjTranspose_inv`,
  `PaperLib.Matrix.IsHurwitzStable.isUnit_I_mul_smul_sub_map_ofReal`,
  `PaperLib.Matrix.IsHurwitzStable.isUnit_I_mul_smul_add_transpose_map_ofReal`: imaginary-axis
  resolvent invertibility for Hurwitz-stable real matrices and the conjugate-transpose inverse
  identity $-(i\omega I + (F^{\mathbb{C}})^\top)^{-1} = ((i\omega I - F^{\mathbb{C}})^{-1})^*$.
- `PaperLib.Matrix.hInftyHamiltonian_mulVec_eq_I_mul_iff`,
  `PaperLib.Matrix.exists_eigenvector_hInftyHamiltonian_I_mul_iff`,
  `PaperLib.Matrix.exists_eigenvector_hInftyHamiltonian_I_mul_iff_exists_singularValues_eq`: the
  Schur-complement elimination equations and the Bruinsma–Steinbuch equivalence between imaginary
  eigenvalues $i\omega$ of $H_{\mathrm{cl}}(F, G, H; \gamma)^{\mathbb{C}}$, eigenvalues
  $\gamma^2$ of $T(i\omega)^* T(i\omega)$, and positive singular values $\gamma$ of $T(i\omega)$
  via `LinearMap.singularValues`.
- `PaperLib.Matrix.ltiHInftyNorm_def`, `PaperLib.Matrix.ltiHInftyNorm_nonneg`,
  `PaperLib.Matrix.admissibleMixedGainSet_def`, `PaperLib.Matrix.mem_admissibleMixedGainSet_iff`,
  `PaperLib.Matrix.IsHurwitzStable.continuous_ltiTransferMatrix_I_mul`,
  `PaperLib.Matrix.tendsto_l2_opNorm_ltiTransferMatrix_cocompact`,
  `PaperLib.Matrix.IsHurwitzStable.tendsto_l2_opNorm_ltiTransferMatrix_cocompact`,
  `PaperLib.Matrix.IsHurwitzStable.bddAbove_range_l2_opNorm_ltiTransferMatrix`: continuity, decay at
  infinity, and boundedness of the frequency response on the imaginary axis.
- `PaperLib.Matrix.le_l2_opNorm_ltiTransferMatrix_of_hInftyHamiltonian_mulVec`,
  `PaperLib.Matrix.IsHurwitzStable.le_ltiHInftyNorm_of_hInftyHamiltonian_mulVec`,
  `PaperLib.Matrix.IsHurwitzStable.ltiHInftyNorm_lt_iff_forall_hInftyHamiltonian_I_mul_eq_zero`: the
  exact Bruinsma–Steinbuch $\mathcal{H}_\infty$ upper-bound certificate and lower-bound inequality.
- `PaperLib.Matrix.isHurwitzStable_scalarNegOneMatrix`,
  `PaperLib.Matrix.ltiHInftyNorm_scalarNegOne`,
  `PaperLib.Matrix.exists_eigenvector_hInftyHamiltonian_scalarNegOne_zero`,
  `PaperLib.Matrix.forall_wrongSignHamiltonian_scalarNegOne_I_mul_eq_zero`,
  `PaperLib.Matrix.isHurwitzStable_closedLoopWitnessFinTwo`,
  `PaperLib.Matrix.ltiHInftyNorm_closedLoopWitnessFinTwo`,
  `PaperLib.Matrix.mem_admissibleMixedGainSet_witnessFinTwo`,
  `PaperLib.Matrix.admissibleMixedGainSet_witnessFinTwo_nonempty`: sign-sharpness and nontrivial
  `Fin 2` witness results.

## References

- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control
  and Systems Theory*, Birkhäuser, Basel (2003), `doi:10.1007/978-3-0348-8081-7`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press (2012),
  `doi:10.1017/cbo9781139020411`.
-/

public section

noncomputable section

open Filter Topology _root_.Matrix
open scoped _root_.Matrix ComplexConjugate

namespace PaperLib.Matrix

/-! ### 1. LTI Transfer Matrices and the Strictly Proper H∞ Hamiltonian Matrix -/

section TransferMatrices

variable {n m p q : Type*} [Fintype n] [DecidableEq n]

/-- The complexified continuous-time LTI transfer matrix
`T(s) = H^ℂ * (s • 1 - F^ℂ)⁻¹ * G^ℂ` for a real state-space triple `(F, G, H)`. -/
@[expose]
def ltiTransferMatrix (F : Matrix n n ℝ) (G : Matrix n q ℝ) (H : Matrix m n ℝ) (s : ℂ) :
    Matrix m q ℂ :=
  H.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - F.map Complex.ofReal)⁻¹ * G.map Complex.ofReal

/-- Definitional expansion of `PaperLib.Matrix.ltiTransferMatrix`. -/
theorem ltiTransferMatrix_def (F : Matrix n n ℝ) (G : Matrix n q ℝ) (H : Matrix m n ℝ) (s : ℂ) :
    ltiTransferMatrix F G H s =
      H.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - F.map Complex.ofReal)⁻¹ *
        G.map Complex.ofReal := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.ltiTransferMatrix`. -/
@[grind =]
theorem ltiTransferMatrix_apply (F : Matrix n n ℝ) (G : Matrix n q ℝ) (H : Matrix m n ℝ)
    (s : ℂ) (i : m) (j : q) :
    ltiTransferMatrix F G H s i j =
      (H.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - F.map Complex.ofReal)⁻¹ *
        G.map Complex.ofReal) i j := rfl

/-- The closed-loop disturbance-to-output transfer matrix `T_{zw}(K; s)` under state feedback
`u = -K x` for the plant `dx/dt = A x + B₁ u + B₂ w`, `z = C x + D u`, equal to
`ltiTransferMatrix (A - B₁ * K) B₂ (C - D * K) s`. Here `B₁` is the control-input matrix and
`B₂` is the disturbance-input matrix (opposite to the DGKF `(B₁ w + B₂ u)` ordering). -/
@[expose]
def closedLoopTransferMatrix [Fintype p] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (C : Matrix m n ℝ) (D : Matrix m p ℝ) (K : Matrix p n ℝ) (s : ℂ) :
    Matrix m q ℂ :=
  ltiTransferMatrix (A - B₁ * K) B₂ (C - D * K) s

/-- Definitional expansion of `PaperLib.Matrix.closedLoopTransferMatrix`. -/
theorem closedLoopTransferMatrix_def [Fintype p] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (C : Matrix m n ℝ) (D : Matrix m p ℝ) (K : Matrix p n ℝ) (s : ℂ) :
    closedLoopTransferMatrix A B₁ B₂ C D K s =
      ltiTransferMatrix (A - B₁ * K) B₂ (C - D * K) s := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.closedLoopTransferMatrix`. -/
@[grind =]
theorem closedLoopTransferMatrix_apply [Fintype p] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (C : Matrix m n ℝ) (D : Matrix m p ℝ) (K : Matrix p n ℝ) (s : ℂ)
    (i : m) (j : q) :
    closedLoopTransferMatrix A B₁ B₂ C D K s i j =
      ltiTransferMatrix (A - B₁ * K) B₂ (C - D * K) s i j := rfl

end TransferMatrices

section HamiltonianBlockMatrix

variable {n m p q : Type*}

/-- The `2n × 2n` strictly proper `H∞` Hamiltonian block matrix
`[[F, γ⁻¹ • (G * Gᵀ)], [-(γ⁻¹ • (Hᵀ * H)), -Fᵀ]]`. -/
@[expose]
def hInftyHamiltonian [Fintype m] [Fintype q] (F : Matrix n n ℝ) (G : Matrix n q ℝ)
    (H : Matrix m n ℝ) (γ : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  _root_.Matrix.fromBlocks F (γ⁻¹ • (G * Gᵀ)) (-(γ⁻¹ • (Hᵀ * H))) (-Fᵀ)

/-- Definitional expansion of `PaperLib.Matrix.hInftyHamiltonian`. -/
theorem hInftyHamiltonian_def [Fintype m] [Fintype q] (F : Matrix n n ℝ) (G : Matrix n q ℝ)
    (H : Matrix m n ℝ) (γ : ℝ) :
    hInftyHamiltonian F G H γ =
      _root_.Matrix.fromBlocks F (γ⁻¹ • (G * Gᵀ)) (-(γ⁻¹ • (Hᵀ * H))) (-Fᵀ) := rfl

/-- Top-left block of `PaperLib.Matrix.hInftyHamiltonian`. -/
@[simp, grind =]
theorem toBlocks₁₁_hInftyHamiltonian [Fintype m] [Fintype q] (F : Matrix n n ℝ)
    (G : Matrix n q ℝ) (H : Matrix m n ℝ) (γ : ℝ) :
    (hInftyHamiltonian F G H γ).toBlocks₁₁ = F := rfl

/-- Top-right block of `PaperLib.Matrix.hInftyHamiltonian`. -/
@[simp, grind =]
theorem toBlocks₁₂_hInftyHamiltonian [Fintype m] [Fintype q] (F : Matrix n n ℝ)
    (G : Matrix n q ℝ) (H : Matrix m n ℝ) (γ : ℝ) :
    (hInftyHamiltonian F G H γ).toBlocks₁₂ = γ⁻¹ • (G * Gᵀ) := rfl

/-- Bottom-left block of `PaperLib.Matrix.hInftyHamiltonian`. -/
@[simp, grind =]
theorem toBlocks₂₁_hInftyHamiltonian [Fintype m] [Fintype q] (F : Matrix n n ℝ)
    (G : Matrix n q ℝ) (H : Matrix m n ℝ) (γ : ℝ) :
    (hInftyHamiltonian F G H γ).toBlocks₂₁ = -(γ⁻¹ • (Hᵀ * H)) := rfl

/-- Bottom-right block of `PaperLib.Matrix.hInftyHamiltonian`. -/
@[simp, grind =]
theorem toBlocks₂₂_hInftyHamiltonian [Fintype m] [Fintype q] (F : Matrix n n ℝ)
    (G : Matrix n q ℝ) (H : Matrix m n ℝ) (γ : ℝ) :
    (hInftyHamiltonian F G H γ).toBlocks₂₂ = -Fᵀ := rfl

/-- **Hamiltonian symplectic-generator property**: `J * hInftyHamiltonian F G H γ` is symmetric,
equivalently `H_clᵀ * J + J * H_cl = 0` for the canonical symplectic form `Matrix.J n ℝ`. -/
theorem isSymm_J_mul_hInftyHamiltonian [Fintype n] [DecidableEq n] [Fintype m] [Fintype q]
    (F : Matrix n n ℝ) (G : Matrix n q ℝ) (H : Matrix m n ℝ) (γ : ℝ) :
    (_root_.Matrix.J n ℝ * hInftyHamiltonian F G H γ).IsSymm := by
  rw [_root_.Matrix.IsSymm, _root_.Matrix.J, hInftyHamiltonian_def,
    _root_.Matrix.fromBlocks_multiply, _root_.Matrix.fromBlocks_transpose]
  simp only [_root_.Matrix.zero_mul, _root_.Matrix.neg_mul, _root_.Matrix.one_mul, zero_add,
    add_zero, _root_.Matrix.transpose_smul, _root_.Matrix.transpose_mul,
    _root_.Matrix.transpose_transpose, neg_neg]

/-- **Orthogonal closed-loop stage-cost factorization**: when `Cᵀ * C = Q`, `Dᵀ * C = 0`, and
`Dᵀ * D = R`, the closed-loop output weight satisfies `(C - D * K)ᵀ * (C - D * K) = Q + Kᵀ * R * K`.
-/
theorem transpose_mul_self_sub_mul [Fintype m] [Fintype p] {C : Matrix m n ℝ} {D : Matrix m p ℝ}
    {K : Matrix p n ℝ} {Q : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hQ : Cᵀ * C = Q) (hDC : Dᵀ * C = 0) (hR : Dᵀ * D = R) :
    (C - D * K)ᵀ * (C - D * K) = Q + Kᵀ * R * K := by
  have hCD : Cᵀ * D = 0 := by
    calc Cᵀ * D = (Dᵀ * C)ᵀ := by
          rw [_root_.Matrix.transpose_mul, _root_.Matrix.transpose_transpose]
      _ = 0 := by rw [hDC, _root_.Matrix.transpose_zero]
  calc (C - D * K)ᵀ * (C - D * K)
      = (Cᵀ - Kᵀ * Dᵀ) * (C - D * K) := by
          rw [_root_.Matrix.transpose_sub, _root_.Matrix.transpose_mul]
    _ = Cᵀ * C - Cᵀ * (D * K) - Kᵀ * Dᵀ * C + Kᵀ * Dᵀ * (D * K) := by
        rw [_root_.Matrix.sub_mul, _root_.Matrix.mul_sub, _root_.Matrix.mul_sub]
        abel
    _ = Cᵀ * C - (Cᵀ * D) * K - Kᵀ * (Dᵀ * C) + Kᵀ * (Dᵀ * D) * K := by
        simp only [_root_.Matrix.mul_assoc]
    _ = Q + Kᵀ * R * K := by
        rw [hQ, hCD, hDC, hR, _root_.Matrix.zero_mul, _root_.Matrix.mul_zero, sub_zero, sub_zero]

end HamiltonianBlockMatrix

/-! ### 2. Imaginary-Axis Resolvent Invertibility and Conjugate-Transpose Identity -/

section ImaginaryResolvent

private lemma conjTranspose_map_ofReal {r c : Type*} (M : Matrix r c ℝ) :
    (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
  ext i j
  simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.transpose_apply]

private lemma map_ofReal_mul {r s t : Type*} [Fintype s] (M : Matrix r s ℝ) (N : Matrix s t ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j
  simp [_root_.Matrix.mul_apply]

private lemma map_ofReal_smul {r c : Type*} (a : ℝ) (M : Matrix r c ℝ) :
    (a • M).map Complex.ofReal = (a : ℂ) • M.map Complex.ofReal := by
  ext i j
  simp

private lemma map_ofReal_neg {r c : Type*} (M : Matrix r c ℝ) :
    (-M).map Complex.ofReal = -M.map Complex.ofReal := by
  ext i j
  simp

private lemma conjTranspose_I_mul_smul_sub_map_ofReal {n : Type*} [DecidableEq n]
    (F : Matrix n n ℝ) (ω : ℝ) :
    ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal)ᴴ =
      -((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) + (F.map Complex.ofReal)ᵀ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.transpose_apply]
    ring
  · simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.transpose_apply, h, eq_comm]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `(iω I - F^ℂ)` is invertible for a real matrix `F`, then `iω I + (F^ℂ)ᵀ` is also invertible.
-/
theorem isUnit_I_mul_smul_add_transpose_of_isUnit_sub {F : Matrix n n ℝ} {ω : ℝ}
    (h : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal)) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) + (F.map Complex.ofReal)ᵀ) := by
  have hstar : IsUnit (((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal)ᴴ) :=
    h.star
  rw [conjTranspose_I_mul_smul_sub_map_ofReal] at hstar
  simpa only [neg_neg] using hstar.neg

/-- **Exact imaginary-axis resolvent conjugate-transpose identity**: whenever `iω I - F^ℂ` is
invertible, `-(iω I + (F^ℂ)ᵀ)⁻¹ = ((iω I - F^ℂ)⁻¹)ᴴ`. -/
theorem neg_inv_I_mul_smul_add_transpose_eq_conjTranspose_inv {F : Matrix n n ℝ} {ω : ℝ}
    (h : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal)) :
    -((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) + (F.map Complex.ofReal)ᵀ)⁻¹ =
      (((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal)⁻¹)ᴴ := by
  set M : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal
  set N : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) + (F.map Complex.ofReal)ᵀ
  have hMN : Mᴴ = -N := conjTranspose_I_mul_smul_sub_map_ofReal F ω
  have hleft : N * (-(M⁻¹)ᴴ) = 1 := by
    calc N * (-(M⁻¹)ᴴ) = (-N) * (M⁻¹)ᴴ := by rw [_root_.Matrix.mul_neg, _root_.Matrix.neg_mul]
      _ = Mᴴ * (M⁻¹)ᴴ := by rw [← hMN]
      _ = (M⁻¹ * M)ᴴ := by rw [_root_.Matrix.conjTranspose_mul]
      _ = (1 : Matrix n n ℂ)ᴴ := by
          rw [_root_.Matrix.nonsing_inv_mul M (_root_.Matrix.isUnit_iff_isUnit_det M |>.mp h)]
      _ = 1 := _root_.Matrix.conjTranspose_one
  have hNinv : N⁻¹ = -(M⁻¹)ᴴ := _root_.Matrix.inv_eq_right_inv hleft
  rw [hNinv, neg_neg]

/-- **Hurwitz imaginary-axis resolvent invertibility**: if `F : Matrix n n ℝ` is Hurwitz stable,
then `iω I - F^ℂ` is invertible for every real frequency `ω`. -/
theorem IsHurwitzStable.isUnit_I_mul_smul_sub_map_ofReal {F : Matrix n n ℝ}
    (hF : F.IsHurwitzStable) (ω : ℝ) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal) := by
  rw [_root_.Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : F.map (algebraMap ℝ ℂ) *ᵥ v = (Complex.I * (ω : ℂ)) • v := by
    have hsub : ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ)) *ᵥ v -
        (F.map Complex.ofReal) *ᵥ v = 0 := by
      simpa [_root_.Matrix.sub_mulVec] using hv
    have heq := sub_eq_zero.mp hsub
    simpa [_root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec, Complex.coe_algebraMap]
      using heq.symm
  have hlt := (isHurwitzStable_iff_forall_eigenvector F).mp hF (Complex.I * (ω : ℂ)) v hv_ne heig
  simp at hlt

/-- **Dual Hurwitz imaginary-axis resolvent invertibility**: if `F : Matrix n n ℝ` is Hurwitz
stable, then `iω I + (F^ℂ)ᵀ` is invertible for every real frequency `ω`. -/
theorem IsHurwitzStable.isUnit_I_mul_smul_add_transpose_map_ofReal {F : Matrix n n ℝ}
    (hF : F.IsHurwitzStable) (ω : ℝ) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) + (F.map Complex.ofReal)ᵀ) :=
  isUnit_I_mul_smul_add_transpose_of_isUnit_sub
    (IsHurwitzStable.isUnit_I_mul_smul_sub_map_ofReal hF ω)

end ImaginaryResolvent

/-! ### 3. Bruinsma–Steinbuch Imaginary-Axis Eigenvalue and Singular-Value Equivalence -/

section BruinsmaSteinbuch

variable {n m q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype q]

/-- **Schur-complement elimination equations** for the imaginary-axis eigenproblem of
`hInftyHamiltonian F G H γ`: when `iω I - F^ℂ` is invertible, a block vector `Sum.elim x y`
satisfies `H_cl^ℂ *ᵥ (x, y) = (iω) • (x, y)` if and only if
`x = γ⁻¹ • (((iω I - F^ℂ)⁻¹ * G^ℂ * (G^ℂ)ᵀ) *ᵥ y)` and
`y = -γ⁻¹ • (((iω I + (F^ℂ)ᵀ)⁻¹ * (H^ℂ)ᵀ * H^ℂ) *ᵥ x)`. -/
theorem hInftyHamiltonian_mulVec_eq_I_mul_iff (F : Matrix n n ℝ) (G : Matrix n q ℝ)
    (H : Matrix m n ℝ) (γ ω : ℝ)
    (hunit : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal))
    (x y : n → ℂ) :
    (hInftyHamiltonian F G H γ).map Complex.ofReal *ᵥ Sum.elim x y =
        (Complex.I * (ω : ℂ)) • Sum.elim x y ↔
      x = ((γ⁻¹ : ℝ) : ℂ) •
          ((((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal)⁻¹ *
            G.map Complex.ofReal * (G.map Complex.ofReal)ᵀ) *ᵥ y) ∧
        y = -(((γ⁻¹ : ℝ) : ℂ) •
          ((((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) + (F.map Complex.ofReal)ᵀ)⁻¹ *
            (H.map Complex.ofReal)ᵀ * H.map Complex.ofReal) *ᵥ x)) := by
  let Fc : Matrix n n ℂ := F.map Complex.ofReal
  let Gc : Matrix n q ℂ := G.map Complex.ofReal
  let Hc : Matrix m n ℂ := H.map Complex.ofReal
  let M : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - Fc
  let N : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) + Fcᵀ
  have hunitN : IsUnit N := isUnit_I_mul_smul_add_transpose_of_isUnit_sub hunit
  have hdetM : IsUnit M.det := (_root_.Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hdetN : IsUnit N.det := (_root_.Matrix.isUnit_iff_isUnit_det N).mp hunitN
  have hHmap : (hInftyHamiltonian F G H γ).map Complex.ofReal =
      _root_.Matrix.fromBlocks Fc (((γ⁻¹ : ℝ) : ℂ) • (Gc * Gcᵀ))
        (-(((γ⁻¹ : ℝ) : ℂ) • (Hcᵀ * Hc))) (-Fcᵀ) := by
    rw [hInftyHamiltonian_def, _root_.Matrix.fromBlocks_map]
    congr 1
    · rw [map_ofReal_smul, map_ofReal_mul, _root_.Matrix.transpose_map]
    · rw [map_ofReal_neg, map_ofReal_smul, map_ofReal_mul, _root_.Matrix.transpose_map]
    · rw [map_ofReal_neg, _root_.Matrix.transpose_map]
  have hsmul_elim : (Complex.I * (ω : ℂ)) • Sum.elim x y =
      Sum.elim ((Complex.I * (ω : ℂ)) • x) ((Complex.I * (ω : ℂ)) • y) := by
    ext (i | i) <;> simp
  have hblock : (hInftyHamiltonian F G H γ).map Complex.ofReal *ᵥ Sum.elim x y =
      (Complex.I * (ω : ℂ)) • Sum.elim x y ↔
      Fc *ᵥ x + (((γ⁻¹ : ℝ) : ℂ) • (Gc * Gcᵀ)) *ᵥ y = (Complex.I * (ω : ℂ)) • x ∧
        (-(((γ⁻¹ : ℝ) : ℂ) • (Hcᵀ * Hc))) *ᵥ x + (-Fcᵀ) *ᵥ y = (Complex.I * (ω : ℂ)) • y := by
    rw [hHmap, _root_.Matrix.fromBlocks_mulVec, hsmul_elim]
    constructor
    · intro h
      exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      ext (i | i)
      · exact congrFun h1 i
      · exact congrFun h2 i
  rw [hblock]
  have heq1 : Fc *ᵥ x + (((γ⁻¹ : ℝ) : ℂ) • (Gc * Gcᵀ)) *ᵥ y = (Complex.I * (ω : ℂ)) • x ↔
      M *ᵥ x = ((γ⁻¹ : ℝ) : ℂ) • ((Gc * Gcᵀ) *ᵥ y) := by
    have hMx : M *ᵥ x = (Complex.I * (ω : ℂ)) • x - Fc *ᵥ x := by
      simp [M, _root_.Matrix.sub_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec]
    rw [hMx, _root_.Matrix.smul_mulVec]
    constructor <;> intro h
    · exact (eq_sub_of_add_eq' h).symm
    · exact add_eq_of_eq_sub' h.symm
  have heq2 : (-(((γ⁻¹ : ℝ) : ℂ) • (Hcᵀ * Hc))) *ᵥ x + (-Fcᵀ) *ᵥ y = (Complex.I * (ω : ℂ)) • y ↔
      N *ᵥ y = -(((γ⁻¹ : ℝ) : ℂ) • ((Hcᵀ * Hc) *ᵥ x)) := by
    have hNy : N *ᵥ y = (Complex.I * (ω : ℂ)) • y + Fcᵀ *ᵥ y := by
      simp [N, _root_.Matrix.add_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec]
    rw [hNy, _root_.Matrix.neg_mulVec, _root_.Matrix.neg_mulVec, _root_.Matrix.smul_mulVec]
    constructor <;> intro h
    · have h' := congrArg (fun v ↦ v + Fcᵀ *ᵥ y) h
      simpa [add_assoc, neg_add_cancel, add_zero] using h'.symm
    · have h' := congrArg (fun v ↦ v - Fcᵀ *ᵥ y) h.symm
      simpa [sub_eq_add_neg, add_assoc] using h'
  rw [heq1, heq2]
  change (M *ᵥ x = ((γ⁻¹ : ℝ) : ℂ) • ((Gc * Gcᵀ) *ᵥ y) ∧
      N *ᵥ y = -(((γ⁻¹ : ℝ) : ℂ) • ((Hcᵀ * Hc) *ᵥ x))) ↔
    (x = ((γ⁻¹ : ℝ) : ℂ) • ((M⁻¹ * Gc * Gcᵀ) *ᵥ y) ∧
      y = -(((γ⁻¹ : ℝ) : ℂ) • ((N⁻¹ * Hcᵀ * Hc) *ᵥ x)))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' := congrArg (M⁻¹ *ᵥ ·) h1
      simpa [_root_.Matrix.mulVec_mulVec, _root_.Matrix.nonsing_inv_mul M hdetM,
        _root_.Matrix.one_mulVec, _root_.Matrix.mulVec_smul, _root_.Matrix.mul_assoc] using h1'
    · have h2' := congrArg (N⁻¹ *ᵥ ·) h2
      simpa [_root_.Matrix.mulVec_mulVec, _root_.Matrix.nonsing_inv_mul N hdetN,
        _root_.Matrix.one_mulVec, _root_.Matrix.mulVec_neg, _root_.Matrix.mulVec_smul,
        _root_.Matrix.mul_assoc] using h2'
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · rw [hx, _root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_mulVec]
      simp [_root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc M M⁻¹,
        _root_.Matrix.mul_nonsing_inv M hdetM]
    · rw [hy, _root_.Matrix.mulVec_neg, _root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_mulVec]
      simp [_root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc N N⁻¹,
        _root_.Matrix.mul_nonsing_inv N hdetN]

/-- **Bruinsma–Steinbuch imaginary-axis eigenvalue theorem**: for `γ > 0` and any real frequency
`ω` where `iω I - F^ℂ` is invertible, `iω` is an eigenvalue of
`hInftyHamiltonian F G H γ` (complexified) if and only if `γ^2` is an eigenvalue of the Hermitian
Gram matrix `T(iω)ᴴ * T(iω)`. -/
theorem exists_eigenvector_hInftyHamiltonian_I_mul_iff (F : Matrix n n ℝ) (G : Matrix n q ℝ)
    (H : Matrix m n ℝ) {γ : ℝ} (hγ : 0 < γ) (ω : ℝ)
    (hunit : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal)) :
    (∃ v : n ⊕ n → ℂ, v ≠ 0 ∧
        (hInftyHamiltonian F G H γ).map Complex.ofReal *ᵥ v = (Complex.I * (ω : ℂ)) • v) ↔
      (∃ u : q → ℂ, u ≠ 0 ∧
        ((ltiTransferMatrix F G H (Complex.I * (ω : ℂ)))ᴴ *
          ltiTransferMatrix F G H (Complex.I * (ω : ℂ))) *ᵥ u =
            ((γ ^ 2 : ℝ) : ℂ) • u) := by
  let Fc : Matrix n n ℂ := F.map Complex.ofReal
  let Gc : Matrix n q ℂ := G.map Complex.ofReal
  let Hc : Matrix m n ℂ := H.map Complex.ofReal
  let M : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - Fc
  let N : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) + Fcᵀ
  let T : Matrix m q ℂ := ltiTransferMatrix F G H (Complex.I * (ω : ℂ))
  have hinv_conj : -N⁻¹ = (M⁻¹)ᴴ := neg_inv_I_mul_smul_add_transpose_eq_conjTranspose_inv hunit
  have hGc_star : Gcᴴ = Gcᵀ := by
    dsimp only [Gc]
    rw [conjTranspose_map_ofReal, _root_.Matrix.transpose_map]
  have hHc_star : Hcᴴ = Hcᵀ := by
    dsimp only [Hc]
    rw [conjTranspose_map_ofReal, _root_.Matrix.transpose_map]
  have hT_def : T = Hc * M⁻¹ * Gc := rfl
  have hT_star : Tᴴ = Gcᵀ * (M⁻¹)ᴴ * Hcᵀ := by
    rw [hT_def, _root_.Matrix.conjTranspose_mul, _root_.Matrix.conjTranspose_mul, hGc_star,
      hHc_star, _root_.Matrix.mul_assoc]
  have hT_gram : Tᴴ * T = Gcᵀ * (M⁻¹)ᴴ * Hcᵀ * Hc * M⁻¹ * Gc := by
    rw [hT_star, hT_def]
    simp only [_root_.Matrix.mul_assoc]
  constructor
  · rintro ⟨v, hv_ne, hv⟩
    let x : n → ℂ := v ∘ Sum.inl
    let y : n → ℂ := v ∘ Sum.inr
    have hv_eq : v = Sum.elim x y := by
      ext (i | i) <;> rfl
    rw [hv_eq] at hv hv_ne
    obtain ⟨hx, hy⟩ := (hInftyHamiltonian_mulVec_eq_I_mul_iff F G H γ ω hunit x y).mp hv
    change x = ((γ⁻¹ : ℝ) : ℂ) • ((M⁻¹ * Gc * Gcᵀ) *ᵥ y) at hx
    change y = -(((γ⁻¹ : ℝ) : ℂ) • ((N⁻¹ * Hcᵀ * Hc) *ᵥ x)) at hy
    refine ⟨Gcᵀ *ᵥ y, ?_, ?_⟩
    · intro hu0
      apply hv_ne
      have hx0 : x = 0 := by
        rw [hx, ← _root_.Matrix.mulVec_mulVec y (M⁻¹ * Gc) Gcᵀ, hu0, _root_.Matrix.mulVec_zero,
          smul_zero]
      have hy0 : y = 0 := by
        rw [hy, hx0, _root_.Matrix.mulVec_zero, smul_zero, neg_zero]
      ext (i | i) <;> simp [hx0, hy0]
    · have hy' : y = ((γ⁻¹ : ℝ) : ℂ) • (((M⁻¹)ᴴ * Hcᵀ * Hc) *ᵥ x) := by
        calc y = -(((γ⁻¹ : ℝ) : ℂ) • ((N⁻¹ * Hcᵀ * Hc) *ᵥ x)) := hy
          _ = ((γ⁻¹ : ℝ) : ℂ) • (((-N⁻¹) * Hcᵀ * Hc) *ᵥ x) := by
              simp [_root_.Matrix.neg_mul, _root_.Matrix.neg_mulVec, smul_neg]
          _ = ((γ⁻¹ : ℝ) : ℂ) • (((M⁻¹)ᴴ * Hcᵀ * Hc) *ᵥ x) := by rw [hinv_conj]
      have hscaled : Gcᵀ *ᵥ y = ((γ⁻¹ * γ⁻¹ : ℝ) : ℂ) • ((Tᴴ * T) *ᵥ (Gcᵀ *ᵥ y)) := by
        calc Gcᵀ *ᵥ y
            = Gcᵀ *ᵥ (((γ⁻¹ : ℝ) : ℂ) • (((M⁻¹)ᴴ * Hcᵀ * Hc) *ᵥ x)) := by rw [hy']
          _ = ((γ⁻¹ : ℝ) : ℂ) • (Gcᵀ *ᵥ (((M⁻¹)ᴴ * Hcᵀ * Hc) *ᵥ x)) :=
              _root_.Matrix.mulVec_smul _ _ _
          _ = ((γ⁻¹ : ℝ) : ℂ) • (Gcᵀ *ᵥ (((M⁻¹)ᴴ * Hcᵀ * Hc) *ᵥ
                (((γ⁻¹ : ℝ) : ℂ) • ((M⁻¹ * Gc * Gcᵀ) *ᵥ y)))) := by rw [hx]
          _ = ((γ⁻¹ : ℝ) : ℂ) • (((γ⁻¹ : ℝ) : ℂ) •
                (Gcᵀ *ᵥ (((M⁻¹)ᴴ * Hcᵀ * Hc) *ᵥ ((M⁻¹ * Gc * Gcᵀ) *ᵥ y)))) := by
              rw [_root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_smul]
          _ = ((γ⁻¹ * γ⁻¹ : ℝ) : ℂ) • ((Tᴴ * T) *ᵥ (Gcᵀ *ᵥ y)) := by
              rw [smul_smul, Complex.ofReal_mul, hT_gram]
              congr 1
              simp only [_root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_assoc]
      have hmul := congrArg (((γ ^ 2 : ℝ) : ℂ) • ·) hscaled.symm
      rw [smul_smul] at hmul
      have hcoef : ((γ ^ 2 : ℝ) : ℂ) * ((γ⁻¹ * γ⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have hreal : γ ^ 2 * (γ⁻¹ * γ⁻¹) = 1 := by field_simp [hγ.ne']
        rw [hreal, Complex.ofReal_one]
      rw [hcoef, one_smul] at hmul
      exact hmul
  · rintro ⟨u, hu_ne, hu⟩
    change (Tᴴ * T) *ᵥ u = ((γ ^ 2 : ℝ) : ℂ) • u at hu
    let x : n → ℂ := ((γ⁻¹ : ℝ) : ℂ) • ((M⁻¹ * Gc) *ᵥ u)
    let y : n → ℂ := ((γ⁻¹ : ℝ) : ℂ) • (((M⁻¹)ᴴ * Hcᵀ * Hc) *ᵥ x)
    have hGy : Gcᵀ *ᵥ y = u := by
      have hcalc : Gcᵀ *ᵥ y = ((γ⁻¹ * γ⁻¹ : ℝ) : ℂ) • ((Tᴴ * T) *ᵥ u) := by
        dsimp only [y, x]
        rw [_root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_smul,
          smul_smul, ← Complex.ofReal_mul, hT_gram]
        congr 1
        simp only [_root_.Matrix.mulVec_mulVec, _root_.Matrix.mul_assoc]
      rw [hcalc, hu, smul_smul, ← Complex.ofReal_mul]
      have hreal : γ⁻¹ * γ⁻¹ * γ ^ 2 = 1 := by field_simp [hγ.ne']
      rw [hreal, Complex.ofReal_one, one_smul]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · intro hzero
      apply hu_ne
      have hy0 : y = 0 := funext fun i ↦ congrFun hzero (Sum.inr i)
      rw [← hGy, hy0, _root_.Matrix.mulVec_zero]
    · refine (hInftyHamiltonian_mulVec_eq_I_mul_iff F G H γ ω hunit x y).mpr ?_
      change x = ((γ⁻¹ : ℝ) : ℂ) • ((M⁻¹ * Gc * Gcᵀ) *ᵥ y) ∧
        y = -(((γ⁻¹ : ℝ) : ℂ) • ((N⁻¹ * Hcᵀ * Hc) *ᵥ x))
      refine ⟨?_, ?_⟩
      · dsimp only [x]
        congr 1
        rw [← _root_.Matrix.mulVec_mulVec y (M⁻¹ * Gc) Gcᵀ, hGy]
      · dsimp only [y]
        rw [← smul_neg, ← _root_.Matrix.neg_mulVec, ← _root_.Matrix.neg_mul,
          ← _root_.Matrix.neg_mul, hinv_conj]

/-- **Bruinsma–Steinbuch singular-value characterization**: for `γ > 0` and any real frequency `ω`
with `iω I - F^ℂ` invertible, `iω` is an eigenvalue of `(hInftyHamiltonian F G H γ).map ofReal` if
and only if `γ` is a singular value of `Matrix.toEuclideanLin (ltiTransferMatrix F G H (iω))`. -/
theorem exists_eigenvector_hInftyHamiltonian_I_mul_iff_exists_singularValues_eq
    [DecidableEq q] (F : Matrix n n ℝ) (G : Matrix n q ℝ) (H : Matrix m n ℝ)
    {γ : ℝ} (hγ : 0 < γ) (ω : ℝ)
    (hunit : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal)) :
    (∃ v : n ⊕ n → ℂ, v ≠ 0 ∧
        (hInftyHamiltonian F G H γ).map Complex.ofReal *ᵥ v = (Complex.I * (ω : ℂ)) • v) ↔
      ∃ i : ℕ,
        (_root_.Matrix.toEuclideanLin
            (ltiTransferMatrix F G H (Complex.I * (ω : ℂ)))).singularValues i = γ := by
  classical
  rw [exists_eigenvector_hInftyHamiltonian_I_mul_iff F G H hγ ω hunit]
  set T : Matrix m q ℂ := ltiTransferMatrix F G H (Complex.I * (ω : ℂ))
  set L : EuclideanSpace ℂ q →ₗ[ℂ] EuclideanSpace ℂ m := _root_.Matrix.toEuclideanLin T
  have hGram : LinearMap.adjoint L ∘ₗ L = _root_.Matrix.toEuclideanLin (Tᴴ * T) := by
    ext x i
    have hadj : LinearMap.adjoint L = _root_.Matrix.toEuclideanLin Tᴴ := by
      rw [_root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [LinearMap.comp_apply, hadj]
    change (WithLp.toLp 2 (Tᴴ *ᵥ (WithLp.toLp 2 (T *ᵥ x.ofLp)).ofLp)) i =
      (WithLp.toLp 2 ((Tᴴ * T) *ᵥ x.ofLp)) i
    simp only [_root_.Matrix.mulVec_mulVec]
  set E := Module.End.eigenspace (LinearMap.adjoint L ∘ₗ L) ((γ ^ 2 : ℝ) : ℂ)
  have hncard : {i | L.singularValues i = γ}.ncard = Module.finrank ℂ E :=
    LinearMap.ncard_ofPred_singularValues_eq L hγ
  have heig_iff : (∃ u : q → ℂ, u ≠ 0 ∧ (Tᴴ * T) *ᵥ u = ((γ ^ 2 : ℝ) : ℂ) • u) ↔
      ∃ v ∈ E, v ≠ 0 := by
    constructor
    · rintro ⟨u, hu_ne, hu⟩
      refine ⟨WithLp.toLp 2 u, ?_, fun h0 ↦ hu_ne (congrArg WithLp.ofLp h0)⟩
      rw [Module.End.mem_eigenspace_iff, hGram]
      ext i
      exact congrFun hu i
    · rintro ⟨u, hu_mem, hu_ne⟩
      rw [Module.End.mem_eigenspace_iff, hGram] at hu_mem
      refine ⟨u.ofLp, fun h0 ↦ hu_ne (by ext i; exact congrFun h0 i), ?_⟩
      ext i
      exact congrArg (fun z : EuclideanSpace ℂ q ↦ z i) hu_mem
  rw [heig_iff]
  constructor
  · rintro ⟨v, hv_mem, hv_ne⟩
    have hpos : 0 < Module.finrank ℂ E :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_mem⟩, Subtype.coe_ne_coe.mp hv_ne⟩
    rw [← hncard] at hpos
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    have hfin : {j : ℕ | L.singularValues j = γ}.Finite := by
      refine L.singularValues.support.finite_toSet.subset fun j hj ↦ ?_
      rw [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq.mp hj]
      exact hγ.ne'
    have hpos : 0 < {j : ℕ | L.singularValues j = γ}.ncard :=
      (Set.ncard_pos hfin).mpr ⟨i, hi⟩
    rw [hncard] at hpos
    obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨v, hv_mem, fun h0 ↦ hv_ne (Subtype.ext h0)⟩

end BruinsmaSteinbuch

/-! ### 4. Frequency-Domain H∞ Norm, Continuity, Decay, and Exact Certificate -/

section FrequencyDomainDefs

variable {n m p q : Type*} [Fintype n] [Fintype m] [Fintype q]

/-- The continuous-time frequency-domain `H∞` norm of the real LTI system `(F, G, H)`, defined as
`sup_{ω : ℝ} ‖ltiTransferMatrix F G H (iω)‖` in the `Matrix.Norms.L2Operator` norm. -/
@[expose]
def ltiHInftyNorm [DecidableEq n] (F : Matrix n n ℝ) (G : Matrix n q ℝ) (H : Matrix m n ℝ) : ℝ :=
  open scoped Classical _root_.Matrix.Norms.L2Operator in
  RobustControl.hInftyNorm (fun ω : ℝ ↦ ltiTransferMatrix F G H (Complex.I * (ω : ℂ)))

/-- Definitional expansion of `PaperLib.Matrix.ltiHInftyNorm`. -/
theorem ltiHInftyNorm_def [DecidableEq n] [DecidableEq q] (F : Matrix n n ℝ) (G : Matrix n q ℝ)
    (H : Matrix m n ℝ) :
    ltiHInftyNorm F G H =
      (open scoped _root_.Matrix.Norms.L2Operator in
        RobustControl.hInftyNorm (fun ω : ℝ ↦ ltiTransferMatrix F G H (Complex.I * (ω : ℂ)))) := by
  dsimp only [ltiHInftyNorm]
  congr!

/-- The admissible mixed `H₂/H∞` state-feedback gain set
`K_γ = {K | (A - B₁ * K).IsHurwitzStable ∧ ltiHInftyNorm (A - B₁ * K) B₂ (C - D * K) < γ}`
for the plant `dx/dt = A x + B₁ u + B₂ w`, `z = C x + D u` (with control-input matrix `B₁` and
disturbance-input matrix `B₂`, opposite to the DGKF `(B₁ w + B₂ u)` ordering). -/
@[expose]
def admissibleMixedGainSet [DecidableEq n] [Fintype p] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (C : Matrix m n ℝ) (D : Matrix m p ℝ) (γ : ℝ) : Set (Matrix p n ℝ) :=
  {K | (A - B₁ * K).IsHurwitzStable ∧ ltiHInftyNorm (A - B₁ * K) B₂ (C - D * K) < γ}

end FrequencyDomainDefs

section FrequencyDomainBasicLemmas

/-- The frequency-domain `H∞` norm `PaperLib.Matrix.ltiHInftyNorm` is always nonnegative. -/
theorem ltiHInftyNorm_nonneg {n m q : Type*} [Fintype n] [Fintype m] [Fintype q] [DecidableEq n]
    (F : Matrix n n ℝ) (G : Matrix n q ℝ) (H : Matrix m n ℝ) :
    0 ≤ ltiHInftyNorm F G H := by
  open scoped Classical _root_.Matrix.Norms.L2Operator in
  exact RobustControl.hInftyNorm_nonneg _

/-- Definitional expansion of `PaperLib.Matrix.admissibleMixedGainSet`. -/
theorem admissibleMixedGainSet_def {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [Fintype q] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    (C : Matrix m n ℝ) (D : Matrix m p ℝ) (γ : ℝ) :
    admissibleMixedGainSet A B₁ B₂ C D γ =
      {K | (A - B₁ * K).IsHurwitzStable ∧ ltiHInftyNorm (A - B₁ * K) B₂ (C - D * K) < γ} := rfl

/-- Membership characterization for `PaperLib.Matrix.admissibleMixedGainSet`. -/
@[grind =]
theorem mem_admissibleMixedGainSet_iff {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [Fintype q] {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ}
    {C : Matrix m n ℝ} {D : Matrix m p ℝ} {γ : ℝ} {K : Matrix p n ℝ} :
    K ∈ admissibleMixedGainSet A B₁ B₂ C D γ ↔
      (A - B₁ * K).IsHurwitzStable ∧ ltiHInftyNorm (A - B₁ * K) B₂ (C - D * K) < γ := Iff.rfl

/-- **Continuity of the imaginary-axis frequency response**: if `F` is Hurwitz stable, then
`ω ↦ ltiTransferMatrix F G H (Complex.I * ω)` is continuous on `ℝ`. -/
theorem IsHurwitzStable.continuous_ltiTransferMatrix_I_mul {n m q : Type*} [Fintype n]
    [DecidableEq n] {F : Matrix n n ℝ} (hF : F.IsHurwitzStable) (G : Matrix n q ℝ)
    (H : Matrix m n ℝ) :
    Continuous (fun ω : ℝ ↦ ltiTransferMatrix F G H (Complex.I * (ω : ℂ))) := by
  let M : ℝ → Matrix n n ℂ :=
    fun ω ↦ (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal
  have hM_cont : Continuous M :=
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub continuous_const
  have hinv_cont : Continuous (fun ω : ℝ ↦ (M ω)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro ω
    have hdet : (M ω).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((_root_.Matrix.isUnit_iff_isUnit_det (M ω)).mp
        (IsHurwitzStable.isUnit_I_mul_smul_sub_map_ofReal hF ω))
    have hcinv : ContinuousAt Ring.inverse (M ω).det := by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv (M ω) hcinv).comp hM_cont.continuousAt
  exact (continuous_const.matrix_mul hinv_cont).matrix_mul continuous_const

end FrequencyDomainBasicLemmas

section FrequencyDomainNormAndCertificate

variable {n m q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype q] [DecidableEq q]

open scoped _root_.Matrix.Norms.L2Operator in
/-- **High-frequency decay on the imaginary axis**: for any `F`, `G`, `H`, the `ℓ²` operator norm
`‖ltiTransferMatrix F G H (Complex.I * ω)‖` tends to `0` along `Filter.cocompact ℝ`. -/
theorem tendsto_l2_opNorm_ltiTransferMatrix_cocompact (F : Matrix n n ℝ) (G : Matrix n q ℝ)
    (H : Matrix m n ℝ) :
    Tendsto (fun ω : ℝ ↦ ‖ltiTransferMatrix F G H (Complex.I * (ω : ℂ))‖)
      (Filter.cocompact ℝ) (𝓝 0) := by
  let Fc : Matrix n n ℂ := F.map Complex.ofReal
  let Gc : Matrix n q ℂ := G.map Complex.ofReal
  let Hc : Matrix m n ℂ := H.map Complex.ofReal
  let C : ℝ := 2 * (‖Hc‖ * ‖Gc‖)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let R : ℝ := max (2 * ‖Fc‖ + 1) ((C + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hK : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  refine Filter.mem_of_superset hK.compl_mem_cocompact fun ω hω ↦ ?_
  have habs : R < |ω| := by
    by_contra hle
    exact hω (abs_le.mp (not_lt.mp hle))
  have hω_pos : 0 < |ω| := lt_trans hR_pos habs
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hω_pos)
  set s : ℂ := Complex.I * (ω : ℂ)
  have hs_norm : ‖s‖ = |ω| := by
    simp [s, Real.norm_eq_abs]
  have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero hω_ne
  set X : Matrix n n ℂ := s⁻¹ • Fc
  have hX_norm : ‖X‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, hs_norm]
    have h2F : 2 * ‖Fc‖ < |ω| :=
      lt_of_lt_of_le (by linarith [le_max_left (2 * ‖Fc‖ + 1) ((C + 1) / ε)]) habs.le
    rw [inv_mul_le_iff₀ hω_pos]
    linarith
  have hX_lt_one : ‖X‖ < 1 := lt_of_le_of_lt hX_norm (by norm_num)
  let u : (Matrix n n ℂ)ˣ := Units.oneSub X hX_lt_one
  have hu_val : (u : Matrix n n ℂ) = 1 - X := rfl
  have hM_eq : s • (1 : Matrix n n ℂ) - Fc = s • (1 - X) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  have hdet_one_sub : IsUnit (1 - X).det :=
    (_root_.Matrix.isUnit_iff_isUnit_det (1 - X)).mp ⟨u, hu_val⟩
  have hinv_one_sub : (1 - X)⁻¹ = (↑u⁻¹ : Matrix n n ℂ) := by
    refine _root_.Matrix.inv_eq_right_inv ?_
    change (u : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ) = 1
    exact u.mul_inv
  have hnorm_inv_one_sub : ‖(1 - X)⁻¹‖ ≤ 2 := by
    rw [hinv_one_sub]
    have hgeom : ‖(↑(Units.oneSub X hX_lt_one)⁻¹ : Matrix n n ℂ)‖ ≤ (1 - ‖X‖)⁻¹ := by
      have ht : (↑(Units.oneSub X hX_lt_one)⁻¹ : Matrix n n ℂ) = ∑' k : ℕ, X ^ k := rfl
      rw [ht]
      have htsum := tsum_geometric_le_of_norm_lt_one X hX_lt_one
      have h1_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := _root_.Matrix.l2_opNorm_one_le
      linarith
    refine hgeom.trans ?_
    exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
  have hinv_M : (s • (1 : Matrix n n ℂ) - Fc)⁻¹ = s⁻¹ • (1 - X)⁻¹ := by
    rw [hM_eq]
    refine _root_.Matrix.inv_eq_right_inv ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, inv_mul_cancel₀ hs_ne,
      one_smul, _root_.Matrix.mul_nonsing_inv (1 - X) hdet_one_sub]
  have hT_norm : ‖ltiTransferMatrix F G H s‖ ≤ C / |ω| := by
    rw [ltiTransferMatrix_def]
    change ‖Hc * (s • (1 : Matrix n n ℂ) - Fc)⁻¹ * Gc‖ ≤ C / |ω|
    have h1 : ‖Hc * (s • (1 : Matrix n n ℂ) - Fc)⁻¹ * Gc‖ ≤
        ‖Hc‖ * ‖(s • (1 : Matrix n n ℂ) - Fc)⁻¹‖ * ‖Gc‖ :=
      (_root_.Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (_root_.Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    have h2 : ‖(s • (1 : Matrix n n ℂ) - Fc)⁻¹‖ ≤ 2 * |ω|⁻¹ := by
      rw [hinv_M, norm_smul, norm_inv, hs_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right hnorm_inv_one_sub (inv_nonneg.mpr hω_pos.le)
    calc ‖Hc * (s • (1 : Matrix n n ℂ) - Fc)⁻¹ * Gc‖
        ≤ ‖Hc‖ * (2 * |ω|⁻¹) * ‖Gc‖ :=
          h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (norm_nonneg _))
      _ = C / |ω| := by dsimp [C]; ring
  change dist ‖ltiTransferMatrix F G H s‖ 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hCR : (C + 1) / ε < |ω| :=
    lt_of_le_of_lt (le_max_right (2 * ‖Fc‖ + 1) ((C + 1) / ε)) habs
  have hdiv_lt : C / |ω| < ε := by
    rw [div_lt_iff₀ hω_pos]
    have hmul := (div_lt_iff₀ hε).mp hCR
    linarith
  exact lt_of_le_of_lt hT_norm hdiv_lt

open scoped _root_.Matrix.Norms.L2Operator in
/-- Alias in dot-notation namespace `IsHurwitzStable` for high-frequency decay of the frequency
response. -/
theorem IsHurwitzStable.tendsto_l2_opNorm_ltiTransferMatrix_cocompact {F : Matrix n n ℝ}
    (_hF : F.IsHurwitzStable) (G : Matrix n q ℝ) (H : Matrix m n ℝ) :
    Tendsto (fun ω : ℝ ↦ ‖ltiTransferMatrix F G H (Complex.I * (ω : ℂ))‖)
      (Filter.cocompact ℝ) (𝓝 0) :=
  PaperLib.Matrix.tendsto_l2_opNorm_ltiTransferMatrix_cocompact F G H

open scoped _root_.Matrix.Norms.L2Operator in
/-- **Boundedness of the imaginary-axis frequency response**: when `F` is Hurwitz stable,
`Set.range (fun ω : ℝ ↦ ‖ltiTransferMatrix F G H (Complex.I * ω)‖)` is bounded above. -/
theorem IsHurwitzStable.bddAbove_range_l2_opNorm_ltiTransferMatrix {F : Matrix n n ℝ}
    (hF : F.IsHurwitzStable) (G : Matrix n q ℝ) (H : Matrix m n ℝ) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖ltiTransferMatrix F G H (Complex.I * (ω : ℂ))‖) := by
  let f : ℝ → ℝ := fun ω ↦ ‖ltiTransferMatrix F G H (Complex.I * (ω : ℂ))‖
  have hf_cont : Continuous f := (IsHurwitzStable.continuous_ltiTransferMatrix_I_mul hF G H).norm
  have hf_lim : Tendsto f (Filter.cocompact ℝ) (𝓝 0) :=
    PaperLib.Matrix.tendsto_l2_opNorm_ltiTransferMatrix_cocompact F G H
  have h1 : ∀ᶠ ω in Filter.cocompact ℝ, f ω < 1 :=
    hf_lim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp h1
  obtain ⟨M, hM⟩ := (hK_comp.image hf_cont).bddAbove
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨ω, rfl⟩
  by_cases hω : ω ∈ K
  · exact (hM ⟨ω, hω, rfl⟩).trans (le_max_left M 1)
  · exact (hK_sub hω).le.trans (le_max_right M 1)

open scoped _root_.Matrix.Norms.L2Operator in
private lemma l2_opNorm_eq_singularValues_zero (A : Matrix m q ℂ) :
    ‖A‖ = (_root_.Matrix.toEuclideanLin A).singularValues 0 := by
  rw [_root_.Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

open scoped _root_.Matrix.Norms.L2Operator in
/-- **Bruinsma–Steinbuch pointwise lower bound**: if `iω` is an eigenvalue of
`hInftyHamiltonian F G H γ` (with `γ > 0`) and `iω I - F^ℂ` is invertible, then
`γ ≤ ‖ltiTransferMatrix F G H (Complex.I * ω)‖`. -/
theorem le_l2_opNorm_ltiTransferMatrix_of_hInftyHamiltonian_mulVec
    (F : Matrix n n ℝ) (G : Matrix n q ℝ) (H : Matrix m n ℝ) {γ : ℝ} (hγ : 0 < γ) {ω : ℝ}
    (hunit : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - F.map Complex.ofReal))
    {v : n ⊕ n → ℂ} (hv_ne : v ≠ 0)
    (hv : (hInftyHamiltonian F G H γ).map Complex.ofReal *ᵥ v = (Complex.I * (ω : ℂ)) • v) :
    γ ≤ ‖ltiTransferMatrix F G H (Complex.I * (ω : ℂ))‖ := by
  obtain ⟨i, hi⟩ :=
    (exists_eigenvector_hInftyHamiltonian_I_mul_iff_exists_singularValues_eq F G H hγ ω hunit).mp
      ⟨v, hv_ne, hv⟩
  rw [l2_opNorm_eq_singularValues_zero, ← hi]
  exact LinearMap.singularValues_antitone
    (_root_.Matrix.toEuclideanLin (ltiTransferMatrix F G H (Complex.I * (ω : ℂ)))) (Nat.zero_le i)

open scoped _root_.Matrix.Norms.L2Operator in
/-- **Bruinsma–Steinbuch `H∞` lower-bound lemma**: if `F` is Hurwitz stable, `γ > 0`, and
`hInftyHamiltonian F G H γ` has a nonzero complex eigenvector at `iω`, then
`γ ≤ ‖ltiTransferMatrix F G H (Complex.I * ω)‖` and `γ ≤ ltiHInftyNorm F G H`. -/
theorem IsHurwitzStable.le_ltiHInftyNorm_of_hInftyHamiltonian_mulVec {F : Matrix n n ℝ}
    (hF : F.IsHurwitzStable) (G : Matrix n q ℝ) (H : Matrix m n ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ω : ℝ} {v : n ⊕ n → ℂ} (hv_ne : v ≠ 0)
    (hv : (hInftyHamiltonian F G H γ).map Complex.ofReal *ᵥ v = (Complex.I * (ω : ℂ)) • v) :
    γ ≤ ‖ltiTransferMatrix F G H (Complex.I * (ω : ℂ))‖ ∧ γ ≤ ltiHInftyNorm F G H := by
  have hpt : γ ≤ ‖ltiTransferMatrix F G H (Complex.I * (ω : ℂ))‖ :=
    le_l2_opNorm_ltiTransferMatrix_of_hInftyHamiltonian_mulVec F G H hγ
      (IsHurwitzStable.isUnit_I_mul_smul_sub_map_ofReal hF ω) hv_ne hv
  refine ⟨hpt, hpt.trans ?_⟩
  rw [ltiHInftyNorm_def]
  exact RobustControl.norm_le_hInftyNorm
    (IsHurwitzStable.bddAbove_range_l2_opNorm_ltiTransferMatrix hF G H) ω

end FrequencyDomainNormAndCertificate

section CertificateNoDecidableEq

variable {n m q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype q]

/-- **Exact Bruinsma–Steinbuch `H∞` upper-bound certificate**: for a Hurwitz-stable matrix `F` and
attenuation level `γ > 0`, `ltiHInftyNorm F G H < γ` holds if and only if
`(hInftyHamiltonian F G H γ).map Complex.ofReal` has no purely imaginary eigenvalues `iω` (`ω : ℝ`).
-/
theorem IsHurwitzStable.ltiHInftyNorm_lt_iff_forall_hInftyHamiltonian_I_mul_eq_zero
    {F : Matrix n n ℝ} (hF : F.IsHurwitzStable) (G : Matrix n q ℝ) (H : Matrix m n ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ltiHInftyNorm F G H < γ ↔
      ∀ (ω : ℝ) (v : n ⊕ n → ℂ),
        (hInftyHamiltonian F G H γ).map Complex.ofReal *ᵥ v = (Complex.I * (ω : ℂ)) • v →
          v = 0 := by
  classical
  open scoped _root_.Matrix.Norms.L2Operator in
  constructor
  · intro hlt ω v hv
    by_contra hv_ne
    have hle :=
      (IsHurwitzStable.le_ltiHInftyNorm_of_hInftyHamiltonian_mulVec hF G H hγ hv_ne hv).2
    linarith
  · intro hno_eig
    by_contra hge
    replace hge : γ ≤ ltiHInftyNorm F G H := not_lt.mp hge
    let f : ℝ → ℝ := fun ω ↦ ‖ltiTransferMatrix F G H (Complex.I * (ω : ℂ))‖
    have hf_cont : Continuous f := (IsHurwitzStable.continuous_ltiTransferMatrix_I_mul hF G H).norm
    have hf_lim : Tendsto f (Filter.cocompact ℝ) (𝓝 0) :=
      PaperLib.Matrix.tendsto_l2_opNorm_ltiTransferMatrix_cocompact F G H
    have hhalf_ev : ∀ᶠ ω in Filter.cocompact ℝ, f ω < γ / 2 :=
      hf_lim.eventually (gt_mem_nhds (half_pos hγ))
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp hhalf_ev
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK_comp.isBounded
    let ω₁ : ℝ := max R 0 + 1
    have hω₁_not_K : ω₁ ∉ K := by
      intro hmem
      have hdist : dist ω₁ 0 ≤ R := Metric.mem_closedBall.mp (hR hmem)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
      linarith [le_max_left R 0]
    have hf_ω₁ : f ω₁ < γ / 2 := hK_sub hω₁_not_K
    have hex_ge : ∃ ω₀ : ℝ, γ ≤ f ω₀ := by
      by_cases hK_ne : K.Nonempty
      · obtain ⟨ω_max, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont.continuousOn
        by_cases hbig : γ ≤ f ω_max
        · exact ⟨ω_max, hbig⟩
        · push Not at hbig
          have hub : ltiHInftyNorm F G H ≤ max (f ω_max) (γ / 2) := by
            rw [ltiHInftyNorm_def]
            refine (RobustControl.hInftyNorm_le_iff
              (IsHurwitzStable.bddAbove_range_l2_opNorm_ltiTransferMatrix hF G H)
              (by positivity)).mpr fun ω ↦ ?_
            by_cases hω : ω ∈ K
            · exact (hmax hω).trans (le_max_left _ _)
            · exact (hK_sub hω).le.trans (le_max_right _ _)
          have hlt_γ : max (f ω_max) (γ / 2) < γ := max_lt hbig (half_lt_self hγ)
          linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
        have hub : ltiHInftyNorm F G H ≤ γ / 2 := by
          rw [ltiHInftyNorm_def]
          refine (RobustControl.hInftyNorm_le_iff
            (IsHurwitzStable.bddAbove_range_l2_opNorm_ltiTransferMatrix hF G H)
            (by positivity)).mpr fun ω ↦ ?_
          have hω : ω ∉ K := by simp [hK_ne]
          exact (hK_sub hω).le
        linarith
    obtain ⟨ω₀, hω₀⟩ := hex_ge
    have hmem_Icc : γ ∈ Set.Icc (f ω₁) (f ω₀) := ⟨by linarith, hω₀⟩
    obtain ⟨ω_hit, _, hhit⟩ := intermediate_value_uIcc
      hf_cont.continuousOn (Set.Icc_subset_uIcc hmem_Icc)
    have hσ0 : (_root_.Matrix.toEuclideanLin
        (ltiTransferMatrix F G H (Complex.I * (ω_hit : ℂ)))).singularValues 0 = γ := by
      rw [← l2_opNorm_eq_singularValues_zero]
      exact hhit
    obtain ⟨v, hv_ne, hv⟩ :=
      (exists_eigenvector_hInftyHamiltonian_I_mul_iff_exists_singularValues_eq F G H hγ ω_hit
        (IsHurwitzStable.isUnit_I_mul_smul_sub_map_ofReal hF ω_hit)).mpr ⟨0, hσ0⟩
    exact hv_ne (hno_eig ω_hit v hv)

end CertificateNoDecidableEq

/-! ### 5. Sign-Sharpness Witness (`Fin 1`) and Nontrivial `Fin 2` Mixed H₂/H∞ Witness -/

section ScalarSignSharpness

/-- Scalar Hurwitz drift matrix `F = -1` on `Fin 1`. -/
@[expose]
def scalarNegOneMatrix : Matrix (Fin 1) (Fin 1) ℝ := -1

/-- `scalarNegOneMatrix` is Hurwitz stable. -/
theorem isHurwitzStable_scalarNegOneMatrix : scalarNegOneMatrix.IsHurwitzStable :=
  isHurwitzStable_neg_one

/-- For the scalar Hurwitz plant `F = -1`, `G = 1`, `H = 1` on `Fin 1`, the `H∞` norm equals `1`. -/
theorem ltiHInftyNorm_scalarNegOne :
    ltiHInftyNorm scalarNegOneMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  open scoped _root_.Matrix.Norms.L2Operator in
  let Gf : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
    fun ω ↦ ltiTransferMatrix scalarNegOneMatrix 1 1 (Complex.I * (ω : ℂ))
  have hGf_eq : ∀ ω : ℝ,
      Gf ω = _root_.Matrix.diagonal (fun _ : Fin 1 ↦ (Complex.I * (ω : ℂ) + 1)⁻¹) := by
    intro ω
    have hM : (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        scalarNegOneMatrix.map Complex.ofReal =
        _root_.Matrix.diagonal (fun _ : Fin 1 ↦ Complex.I * (ω : ℂ) + 1) := by
      ext i j
      fin_cases i; fin_cases j
      simp [scalarNegOneMatrix, sub_neg_eq_add]
    have hne : Complex.I * (ω : ℂ) + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hinv : (_root_.Matrix.diagonal (fun _ : Fin 1 ↦ Complex.I * (ω : ℂ) + 1))⁻¹ =
        _root_.Matrix.diagonal (fun _ : Fin 1 ↦ (Complex.I * (ω : ℂ) + 1)⁻¹) := by
      refine _root_.Matrix.inv_eq_right_inv ?_
      rw [_root_.Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i; fin_cases j
      simp [mul_inv_cancel₀ hne]
    dsimp only [Gf, ltiTransferMatrix]
    have hone : ((1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hone, _root_.Matrix.one_mul, _root_.Matrix.mul_one, hM, hinv]
  have hnorm : ∀ ω : ℝ, ‖Gf ω‖ = ‖(Complex.I * (ω : ℂ) + 1)⁻¹‖ := by
    intro ω
    rw [hGf_eq ω, _root_.Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl
    · exact norm_le_pi_norm (fun _ : Fin 1 ↦ (Complex.I * (ω : ℂ) + 1)⁻¹) 0
  have h0 : ‖Gf 0‖ = 1 := by simp [hnorm 0]
  have hle : ∀ ω : ℝ, ‖Gf ω‖ ≤ 1 := by
    intro ω
    rw [hnorm ω, norm_inv]
    have hge1 : 1 ≤ ‖Complex.I * (ω : ℂ) + 1‖ := by
      have hre : (1 : ℝ) ≤ (Complex.I * (ω : ℂ) + 1).re := by simp
      exact hre.trans (Complex.re_le_norm _)
    exact inv_le_one_of_one_le₀ hge1
  rw [ltiHInftyNorm_def]
  refine le_antisymm ?_ ?_
  · exact (RobustControl.hInftyNorm_le_iff
      (IsHurwitzStable.bddAbove_range_l2_opNorm_ltiTransferMatrix
        isHurwitzStable_scalarNegOneMatrix 1 1)
      zero_le_one).mpr hle
  · rw [← h0]
    exact RobustControl.norm_le_hInftyNorm
      (IsHurwitzStable.bddAbove_range_l2_opNorm_ltiTransferMatrix
        isHurwitzStable_scalarNegOneMatrix 1 1) 0

/-- At critical level `γ = 1` and frequency `ω = 0`, `hInftyHamiltonian (-1) 1 1 1` has a nonzero
eigenvector for eigenvalue `0 = i * 0`. -/
theorem exists_eigenvector_hInftyHamiltonian_scalarNegOne_zero :
    ∃ v : Fin 1 ⊕ Fin 1 → ℂ, v ≠ 0 ∧
      (hInftyHamiltonian scalarNegOneMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1).map Complex.ofReal *ᵥ v = 0 := by
  let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
  refine ⟨v, ?_, ?_⟩
  · intro h0
    have := congrFun h0 (Sum.inl 0)
    simp [v] at this
  · ext (i | i) <;> fin_cases i <;>
      simp [v, hInftyHamiltonian, scalarNegOneMatrix, _root_.Matrix.mulVec, dotProduct]

/-- **Sign-sharpness counterexample for the `(1, 2)` Hamiltonian block**: flipping the sign of the
`(1, 2)` block `+γ⁻¹ G Gᵀ` to `-γ⁻¹ G Gᵀ` for `F = -1`, `G = 1`, `H = 1`, `γ = 1` produces
`[[-1, -1], [-1, 1]]`, which has **no** purely imaginary eigenvalues even though
`ltiHInftyNorm (-1) 1 1 = 1 = γ`. -/
theorem forall_wrongSignHamiltonian_scalarNegOne_I_mul_eq_zero (ω : ℝ)
    (v : Fin 1 ⊕ Fin 1 → ℂ)
    (hv : (_root_.Matrix.fromBlocks scalarNegOneMatrix
        (-((1 : ℝ)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ)))
        (-((1 : ℝ)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))))
        (-scalarNegOneMatrixᵀ)).map Complex.ofReal *ᵥ v = (Complex.I * (ω : ℂ)) • v) :
    v = 0 := by
  set a : ℂ := v (Sum.inl 0)
  set b : ℂ := v (Sum.inr 0)
  have h1 : -a + -b = Complex.I * (ω : ℂ) * a := by
    simpa [a, b, scalarNegOneMatrix, _root_.Matrix.mulVec, dotProduct] using
      congrFun hv (Sum.inl 0)
  have h2 : -a + b = Complex.I * (ω : ℂ) * b := by
    simpa [a, b, scalarNegOneMatrix, _root_.Matrix.mulVec, dotProduct] using
      congrFun hv (Sum.inr 0)
  have hpoly : ((ω : ℂ) ^ 2 + 2) * a = 0 := by
    linear_combination (Complex.I * (ω : ℂ) - 1) * h1 - h2 + (ω : ℂ) ^ 2 * a * Complex.I_sq
  have hne : (ω : ℂ) ^ 2 + 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sq] at hre
    nlinarith
  have ha : a = 0 := (mul_eq_zero.mp hpoly).resolve_left hne
  have hb : b = 0 := by
    have h1' : -a + -b = Complex.I * (ω : ℂ) * a := h1
    rw [ha] at h1'
    linear_combination -h1'
  ext (i | i) <;> fin_cases i
  · exact ha
  · exact hb

end ScalarSignSharpness

section FinTwoWitness

/-- Open-loop unstable `Fin 2` state matrix `[[1, 0], [0, -2]]`. -/
@[expose]
def mixedH2HInfWitnessAFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -2

/-- Control-input matrix `[[1], [0]]` on `Fin 2 × Fin 1`. -/
@[expose]
def mixedH2HInfWitnessB1FinTwo : Matrix (Fin 2) (Fin 1) ℝ :=
  _root_.Matrix.of fun | 0, 0 => 1 | 1, 0 => 0

/-- Disturbance-input matrix `1 : Matrix (Fin 2) (Fin 2) ℝ`. -/
@[expose]
def mixedH2HInfWitnessB2FinTwo : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- State performance output matrix `[[1, 0], [0, 1], [0, 0]]` on `Fin 3 × Fin 2`. -/
@[expose]
def mixedH2HInfWitnessCFinTwo : Matrix (Fin 3) (Fin 2) ℝ :=
  _root_.Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => 0 | 2, 1 => 0

/-- Control performance feedthrough matrix `[[0], [0], [1]]` on `Fin 3 × Fin 1` (orthogonal to
`mixedH2HInfWitnessCFinTwo`). -/
@[expose]
def mixedH2HInfWitnessDFinTwo : Matrix (Fin 3) (Fin 1) ℝ :=
  _root_.Matrix.of fun | 0, 0 => 0 | 1, 0 => 0 | 2, 0 => 1

/-- Stabilizing state-feedback gain `[[3, 0]]` on `Fin 1 × Fin 2`, shifting the unstable pole `+1`
to `-2`. -/
@[expose]
def mixedH2HInfWitnessKFinTwo : Matrix (Fin 1) (Fin 2) ℝ :=
  _root_.Matrix.of fun | 0, 0 => 3 | 0, 1 => 0

private lemma closedLoopDrift_witnessFinTwo :
    mixedH2HInfWitnessAFinTwo - mixedH2HInfWitnessB1FinTwo * mixedH2HInfWitnessKFinTwo =
      (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedH2HInfWitnessAFinTwo, mixedH2HInfWitnessB1FinTwo, mixedH2HInfWitnessKFinTwo,
      _root_.Matrix.mul_apply]
  norm_num

/-- Closed-loop Hurwitz stability of the `Fin 2` mixed `H₂/H∞` witness under
`mixedH2HInfWitnessKFinTwo`. -/
theorem isHurwitzStable_closedLoopWitnessFinTwo :
    (mixedH2HInfWitnessAFinTwo -
      mixedH2HInfWitnessB1FinTwo * mixedH2HInfWitnessKFinTwo).IsHurwitzStable := by
  rw [closedLoopDrift_witnessFinTwo]
  exact (isHurwitzStable_smul_one_iff (-2)).mpr (by norm_num)

/-- Exact closed-loop `H∞` norm `√10 / 2` for the `Fin 2` mixed `H₂/H∞` witness. -/
theorem ltiHInftyNorm_closedLoopWitnessFinTwo :
    ltiHInftyNorm
      (mixedH2HInfWitnessAFinTwo - mixedH2HInfWitnessB1FinTwo * mixedH2HInfWitnessKFinTwo)
      mixedH2HInfWitnessB2FinTwo
      (mixedH2HInfWitnessCFinTwo - mixedH2HInfWitnessDFinTwo * mixedH2HInfWitnessKFinTwo) =
      Real.sqrt 10 / 2 := by
  open scoped _root_.Matrix.Norms.L2Operator in
  set F := mixedH2HInfWitnessAFinTwo - mixedH2HInfWitnessB1FinTwo * mixedH2HInfWitnessKFinTwo
  set B₂ := mixedH2HInfWitnessB2FinTwo
  set Ccl := mixedH2HInfWitnessCFinTwo - mixedH2HInfWitnessDFinTwo * mixedH2HInfWitnessKFinTwo
  have hF_eq : F = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := closedLoopDrift_witnessFinTwo
  have hCcl_gram : Cclᵀ * Ccl =
      _root_.Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (10 : ℝ) else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ccl, mixedH2HInfWitnessCFinTwo, mixedH2HInfWitnessDFinTwo, mixedH2HInfWitnessKFinTwo,
        _root_.Matrix.mul_apply, Function.swap, Fin.sum_univ_three]
    norm_num
  have hT_eq : ∀ ω : ℝ, ltiTransferMatrix F B₂ Ccl (Complex.I * (ω : ℂ)) =
      (Complex.I * (ω : ℂ) + 2)⁻¹ • Ccl.map Complex.ofReal := by
    intro ω
    have hM : (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - F.map Complex.ofReal =
        (Complex.I * (ω : ℂ) + 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hF_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sub_neg_eq_add]
    have hne : Complex.I * (ω : ℂ) + 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hinv : ((Complex.I * (ω : ℂ) + 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
        (Complex.I * (ω : ℂ) + 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      refine _root_.Matrix.inv_eq_right_inv ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, _root_.Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    have hB2 : B₂.map Complex.ofReal = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₂, mixedH2HInfWitnessB2FinTwo]
    rw [ltiTransferMatrix_def, hM, hinv, hB2, _root_.Matrix.mul_one, _root_.Matrix.mul_smul,
      _root_.Matrix.mul_one]
  have hCcl_norm : ‖Ccl.map Complex.ofReal‖ = Real.sqrt 10 := by
    have hsq : ‖(Ccl.map Complex.ofReal)ᴴ * Ccl.map Complex.ofReal‖ = 10 := by
      rw [conjTranspose_map_ofReal, ← map_ofReal_mul, hCcl_gram]
      have hdiag : (_root_.Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (10 : ℝ) else 1)).map
          Complex.ofReal =
          _root_.Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (10 : ℂ) else 1) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [hdiag, _root_.Matrix.l2_opNorm_diagonal]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
        fin_cases i <;> simp
      · have h0 := norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then (10 : ℂ) else 1) 0
        simpa using h0
    have hcstar := _root_.Matrix.l2_opNorm_conjTranspose_mul_self (Ccl.map Complex.ofReal)
    rw [hsq] at hcstar
    have hnn : 0 ≤ ‖Ccl.map Complex.ofReal‖ := norm_nonneg _
    exact (sq_eq_sq₀ hnn (by positivity)).mp (by rw [sq, ← hcstar, Real.sq_sqrt (by norm_num)])
  have hnorm_ω : ∀ ω : ℝ, ‖ltiTransferMatrix F B₂ Ccl (Complex.I * (ω : ℂ))‖ =
      ‖(Complex.I * (ω : ℂ) + 2)⁻¹‖ * Real.sqrt 10 := by
    intro ω
    rw [hT_eq ω, norm_smul, hCcl_norm]
  have h0 : ‖ltiTransferMatrix F B₂ Ccl (Complex.I * ((0 : ℝ) : ℂ))‖ = Real.sqrt 10 / 2 := by
    rw [hnorm_ω 0]
    simp [div_eq_inv_mul]
  have hle : ∀ ω : ℝ, ‖ltiTransferMatrix F B₂ Ccl (Complex.I * (ω : ℂ))‖ ≤ Real.sqrt 10 / 2 := by
    intro ω
    rw [hnorm_ω ω, norm_inv, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hge2 : (2 : ℝ) ≤ ‖Complex.I * (ω : ℂ) + 2‖ := by
      have hre : (2 : ℝ) ≤ (Complex.I * (ω : ℂ) + 2).re := by simp
      exact hre.trans (Complex.re_le_norm _)
    exact inv_anti₀ (by norm_num) hge2
  rw [ltiHInftyNorm_def]
  have hbdd := IsHurwitzStable.bddAbove_range_l2_opNorm_ltiTransferMatrix
    isHurwitzStable_closedLoopWitnessFinTwo B₂ Ccl
  refine le_antisymm ?_ ?_
  · exact (RobustControl.hInftyNorm_le_iff hbdd (by positivity)).mpr hle
  · rw [← h0]
    exact RobustControl.norm_le_hInftyNorm hbdd 0

/-- `mixedH2HInfWitnessKFinTwo` belongs to `admissibleMixedGainSet` for any attenuation bound
`γ > √10 / 2` (in particular at `γ = 2`). -/
theorem mem_admissibleMixedGainSet_witnessFinTwo :
    mixedH2HInfWitnessKFinTwo ∈
      admissibleMixedGainSet mixedH2HInfWitnessAFinTwo mixedH2HInfWitnessB1FinTwo
        mixedH2HInfWitnessB2FinTwo mixedH2HInfWitnessCFinTwo mixedH2HInfWitnessDFinTwo 2 := by
  rw [mem_admissibleMixedGainSet_iff]
  refine ⟨isHurwitzStable_closedLoopWitnessFinTwo, ?_⟩
  rw [ltiHInftyNorm_closedLoopWitnessFinTwo]
  have h4 : (4 : ℝ) = Real.sqrt 16 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : Real.sqrt 10 < 4 := by
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Nonemptiness of `admissibleMixedGainSet` on the nontrivial `Fin 2` witness at `γ = 2`. -/
theorem admissibleMixedGainSet_witnessFinTwo_nonempty :
    (admissibleMixedGainSet mixedH2HInfWitnessAFinTwo mixedH2HInfWitnessB1FinTwo
      mixedH2HInfWitnessB2FinTwo mixedH2HInfWitnessCFinTwo mixedH2HInfWitnessDFinTwo 2).Nonempty :=
  ⟨mixedH2HInfWitnessKFinTwo, mem_admissibleMixedGainSet_witnessFinTwo⟩

end FinTwoWitness

end PaperLib.Matrix
