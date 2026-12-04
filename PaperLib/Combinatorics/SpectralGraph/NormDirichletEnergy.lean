/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Normalized Graph Dirichlet Energy and Activation Contraction

This module defines the multi-channel normalized Dirichlet energy
`SimpleGraph.normDirichletEnergy` of a node feature matrix `X : Matrix V d ℝ` on a finite simple
graph `G : SimpleGraph V` via Fan Chung's normalized graph Laplacian `G.normLapMatrix`, establishes
its algebraic, edge-sum, spectral, and Cauchy–Schwarz identities, and proves the Oono–Suzuki (2019)
operator-norm and ReLU contraction inequalities.

## Main declarations

- **Normalized Dirichlet energy**: `SimpleGraph.normDirichletEnergy`,
  `SimpleGraph.normDirichletEnergy_def`, `SimpleGraph.normDirichletEnergy_eq_sum_cols`,
  `SimpleGraph.normDirichletEnergy_eq_half_sum`,
  `SimpleGraph.normDirichletEnergy_eq_sum_edgeFinset`, `SimpleGraph.normDirichletEnergy_nonneg`,
  `SimpleGraph.normDirichletEnergy_zero`, `SimpleGraph.normDirichletEnergy_neg`,
  `SimpleGraph.normDirichletEnergy_smul`, `SimpleGraph.normDirichletEnergy_add`,
  `SimpleGraph.normDirichletEnergy_sub`, `SimpleGraph.normDirichletEnergy_eq_zero_iff`,
  `SimpleGraph.normDirichletEnergy_le_two_mul_frobenius_sq`.
- **Spectral formula, cross-term Cauchy–Schwarz, and triangle inequalities**:
  `SimpleGraph.normDirichletEnergy_eq_sum_eigenvalues`,
  `SimpleGraph.trace_transpose_mul_cfc_normLapMatrix_mul`,
  `SimpleGraph.normDirichletEnergy_cfc`, `SimpleGraph.normDirichletEnergy_cfc_le`,
  `SimpleGraph.trace_transpose_mul_normLapMatrix_mul_le`,
  `SimpleGraph.sqrt_normDirichletEnergy_add_le`,
  `SimpleGraph.abs_sqrt_normDirichletEnergy_sub_le`,
  `SimpleGraph.normDirichletEnergy_add_le_two_mul`.
- **Oono–Suzuki linear-transform and ReLU inequalities**:
  `SimpleGraph.normDirichletEnergy_mul_le`, `SimpleGraph.normDirichletEnergy_relu_le`.
- **Concrete examples**: `SimpleGraph.normDirichletEnergy_top_fin_two_alt`,
  `SimpleGraph.normDirichletEnergy_relu_pathGraph_three`.
-/

public section

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace SimpleGraph

section NormDirichletEnergy

variable {V d : Type*} [Fintype V] [DecidableEq V] [Fintype d]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The multi-channel normalized Dirichlet energy `tr(Xᵀ ℒ(G) X)` of a feature matrix
`X : Matrix V d ℝ` on a finite simple graph `G`. -/
@[expose] noncomputable def normDirichletEnergy (X : Matrix V d ℝ) : ℝ :=
  (Xᵀ * G.normLapMatrix * X).trace

/-- Definitional expansion of `SimpleGraph.normDirichletEnergy`. -/
theorem normDirichletEnergy_def (X : Matrix V d ℝ) :
    G.normDirichletEnergy X = (Xᵀ * G.normLapMatrix * X).trace :=
  rfl

/-- Column-sum decomposition of `SimpleGraph.normDirichletEnergy`. -/
theorem normDirichletEnergy_eq_sum_cols (X : Matrix V d ℝ) :
    G.normDirichletEnergy X = ∑ c : d, dotProduct (X.col c) (G.normLapMatrix *ᵥ X.col c) := by
  rw [normDirichletEnergy_def, Matrix.trace]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Matrix.col_apply]

/-- Half-sum edge formula for `SimpleGraph.normDirichletEnergy`:
`E_G(X) = 2⁻¹ ∑ u v, 1_{u ~ v} ∑ c, (X u c / √(deg u) - X v c / √(deg v)) ^ 2`. -/
theorem normDirichletEnergy_eq_half_sum (X : Matrix V d ℝ) :
    G.normDirichletEnergy X =
      2⁻¹ * ∑ u : V, ∑ v : V,
        if G.Adj u v then
          ∑ c : d, (X u c / Real.sqrt (G.degree u) - X v c / Real.sqrt (G.degree v)) ^ 2
        else 0 := by
  rw [G.normDirichletEnergy_eq_sum_cols]
  simp_rw [G.dotProduct_normLapMatrix_mulVec_eq_half_sum, Matrix.col_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- Edge-finset formula for `SimpleGraph.normDirichletEnergy`. -/
theorem normDirichletEnergy_eq_sum_edgeFinset (X : Matrix V d ℝ) :
    G.normDirichletEnergy X =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ∑ c : d,
          (X u c / Real.sqrt (G.degree u) - X v c / Real.sqrt (G.degree v)) ^ 2,
          fun u v ↦ Finset.sum_congr rfl fun _ _ ↦ by ring⟩ e := by
  rw [G.normDirichletEnergy_eq_sum_cols]
  simp_rw [G.dotProduct_normLapMatrix_mulVec_eq_sum_edgeFinset, Matrix.col_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  refine Sym2.ind (fun u v ↦ ?_) e
  simp

/-- The normalized Dirichlet energy is always nonnegative. -/
theorem normDirichletEnergy_nonneg (X : Matrix V d ℝ) : 0 ≤ G.normDirichletEnergy X := by
  rw [G.normDirichletEnergy_eq_half_sum]
  positivity

/-- The normalized Dirichlet energy of the zero feature matrix vanishes. -/
@[simp]
theorem normDirichletEnergy_zero : G.normDirichletEnergy (0 : Matrix V d ℝ) = 0 := by
  simp [normDirichletEnergy_def]

/-- Negating the feature matrix leaves the normalized Dirichlet energy unchanged. -/
@[simp]
theorem normDirichletEnergy_neg (X : Matrix V d ℝ) :
    G.normDirichletEnergy (-X) = G.normDirichletEnergy X := by
  simp [normDirichletEnergy_def]

/-- Scaling a feature matrix multiplies its normalized Dirichlet energy by `c ^ 2`. -/
@[simp]
theorem normDirichletEnergy_smul (c : ℝ) (X : Matrix V d ℝ) :
    G.normDirichletEnergy (c • X) = c ^ 2 * G.normDirichletEnergy X := by
  simp only [normDirichletEnergy_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- Expansion of the normalized Dirichlet energy of a sum `X + Y`. -/
theorem normDirichletEnergy_add (X Y : Matrix V d ℝ) :
    G.normDirichletEnergy (X + Y) =
      G.normDirichletEnergy X + G.normDirichletEnergy Y +
        2 * (Xᵀ * G.normLapMatrix * Y).trace := by
  have hsym : (Yᵀ * G.normLapMatrix * X).trace = (Xᵀ * G.normLapMatrix * Y).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      G.isSymm_normLapMatrix.eq]
  simp only [normDirichletEnergy_def, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_add]
  linarith [hsym]

/-- Expansion of the normalized Dirichlet energy of a difference `X - Y`. -/
theorem normDirichletEnergy_sub (X Y : Matrix V d ℝ) :
    G.normDirichletEnergy (X - Y) =
      G.normDirichletEnergy X + G.normDirichletEnergy Y -
        2 * (Xᵀ * G.normLapMatrix * Y).trace := by
  have h := G.normDirichletEnergy_add X (-Y)
  simp only [← sub_eq_add_neg, normDirichletEnergy_neg, Matrix.mul_neg, Matrix.trace_neg] at h
  linarith

/-- The normalized Dirichlet energy vanishes iff every feature column normalized by `√(deg_G(v))`
is constant along edges. -/
theorem normDirichletEnergy_eq_zero_iff (X : Matrix V d ℝ) :
    G.normDirichletEnergy X = 0 ↔
      ∀ u v : V, G.Adj u v → ∀ c : d,
        X u c / Real.sqrt (G.degree u) = X v c / Real.sqrt (G.degree v) := by
  rw [G.normDirichletEnergy_eq_half_sum]
  simp (disch := intros; positivity) [Finset.sum_eq_zero_iff_of_nonneg, sub_eq_zero]

/-- Universal quadratic bound `E_G(X) ≤ 2 ‖X‖_F^2`. -/
theorem normDirichletEnergy_le_two_mul_frobenius_sq (X : Matrix V d ℝ) :
    G.normDirichletEnergy X ≤ 2 * ‖X‖ ^ 2 := by
  rw [G.normDirichletEnergy_eq_sum_cols]
  have hcol (c : d) :
      dotProduct (X.col c) (G.normLapMatrix *ᵥ X.col c) ≤ 2 * dotProduct (X.col c) (X.col c) :=
    G.dotProduct_normLapMatrix_mulVec_le_two_mul (X.col c)
  have hsum :
      ∑ c : d, dotProduct (X.col c) (G.normLapMatrix *ᵥ X.col c) ≤
        2 * ∑ c : d, dotProduct (X.col c) (X.col c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦ hcol c
  have hnorm : ∑ c : d, dotProduct (X.col c) (X.col c) = ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [dotProduct, Matrix.col_apply]
  linarith

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hconj : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj]

private lemma transpose_mul_unitary_eq_one (U : Matrix.unitaryGroup V ℝ) :
    (U : Matrix V V ℝ)ᵀ * (U : Matrix V V ℝ) = 1 := by
  have hconj : (U : Matrix V V ℝ)ᵀ = star (U : Matrix V V ℝ) := by
    ext i j; simp [Matrix.star_apply]
  rw [hconj, Unitary.coe_star_mul_self]

private lemma normLapMatrix_spectral_eq :
    G.normLapMatrix =
      (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal G.isHermitian_normLapMatrix.eigenvalues *
        (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  have hs := G.isHermitian_normLapMatrix.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hs

private lemma cfc_normLapMatrix_eq (f : ℝ → ℝ) :
    cfc f G.normLapMatrix =
      (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (f ∘ G.isHermitian_normLapMatrix.eigenvalues) *
        (G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
  have hcfc := G.isHermitian_normLapMatrix.cfc_eq f
  dsimp only [Matrix.IsHermitian.cfc] at hcfc
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hcfc

private lemma trace_transpose_mul_diagonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (d : m → ℝ) (A : Matrix m n ℝ) :
    (Aᵀ * Matrix.diagonal d * A).trace = ∑ i : m, ∑ c : n, d i * (A i c) ^ 2 := by
  rw [Matrix.trace]
  have hdiag (c : n) : (Aᵀ * Matrix.diagonal d * A) c c = ∑ i : m, d i * (A i c) ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  simp_rw [Matrix.diag_apply, hdiag]
  exact Finset.sum_comm

/-- Spectral representation of `SimpleGraph.normDirichletEnergy` in terms of the eigenvalues
`G.isHermitian_normLapMatrix.eigenvalues` and the orthonormal eigenbasis `U`. -/
theorem normDirichletEnergy_eq_sum_eigenvalues (X : Matrix V d ℝ) :
    G.normDirichletEnergy X =
      ∑ i : V, ∑ c : d, G.isHermitian_normLapMatrix.eigenvalues i *
        (((G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ * X) i c) ^ 2 := by
  let hL := G.isHermitian_normLapMatrix
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hprod :
      Xᵀ * (U * Matrix.diagonal hL.eigenvalues * Uᵀ) * X =
        (Uᵀ * X)ᵀ * Matrix.diagonal hL.eigenvalues * (Uᵀ * X) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [normDirichletEnergy_def]
  conv_lhs => rw [G.normLapMatrix_spectral_eq]
  change ((Xᵀ * (U * Matrix.diagonal hL.eigenvalues * Uᵀ)) * X).trace = _
  rw [hprod, trace_transpose_mul_diagonal_mul]

/-- Spectral representation of `tr(Xᵀ f(ℒ(G)) X)` for any scalar filter `f : ℝ → ℝ`. -/
theorem trace_transpose_mul_cfc_normLapMatrix_mul (f : ℝ → ℝ) (X : Matrix V d ℝ) :
    (Xᵀ * cfc f G.normLapMatrix * X).trace =
      ∑ i : V, ∑ c : d, f (G.isHermitian_normLapMatrix.eigenvalues i) *
        (((G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ * X) i c) ^ 2 := by
  let hL := G.isHermitian_normLapMatrix
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hprod :
      Xᵀ * (U * Matrix.diagonal (f ∘ hL.eigenvalues) * Uᵀ) * X =
        (Uᵀ * X)ᵀ * Matrix.diagonal (f ∘ hL.eigenvalues) * (Uᵀ * X) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  conv_lhs => rw [G.cfc_normLapMatrix_eq f]
  change ((Xᵀ * (U * Matrix.diagonal (f ∘ hL.eigenvalues) * Uᵀ)) * X).trace = _
  rw [hprod, trace_transpose_mul_diagonal_mul]
  simp only [Function.comp_apply]
  rfl

/-- Spectral representation of `E_G(f(ℒ(G)) X)` for any scalar filter `f : ℝ → ℝ`. -/
theorem normDirichletEnergy_cfc (f : ℝ → ℝ) (X : Matrix V d ℝ) :
    G.normDirichletEnergy (cfc f G.normLapMatrix * X) =
      ∑ i : V, ∑ c : d,
        G.isHermitian_normLapMatrix.eigenvalues i *
          (f (G.isHermitian_normLapMatrix.eigenvalues i)) ^ 2 *
          (((G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ * X) i c) ^ 2 := by
  let hL := G.isHermitian_normLapMatrix
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hU_mul : Uᵀ * U = 1 := transpose_mul_unitary_eq_one hL.eigenvectorUnitary
  rw [normDirichletEnergy_eq_sum_eigenvalues]
  have hUX :
      Uᵀ * (cfc f G.normLapMatrix * X) = Matrix.diagonal (f ∘ hL.eigenvalues) * (Uᵀ * X) := by
    conv_lhs => rw [G.cfc_normLapMatrix_eq f]
    calc Uᵀ * (U * Matrix.diagonal (f ∘ hL.eigenvalues) * Uᵀ * X)
        = (Uᵀ * U) * Matrix.diagonal (f ∘ hL.eigenvalues) * (Uᵀ * X) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (f ∘ hL.eigenvalues) * (Uᵀ * X) := by
          rw [hU_mul, one_mul]
  change ∑ i : V, ∑ c : d, hL.eigenvalues i * ((Uᵀ * (cfc f G.normLapMatrix * X)) i c) ^ 2 = _
  rw [hUX]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.diagonal_mul, Function.comp_apply]
  ring

private lemma sqrt_eigenvalue_nonneg_aux (i : V) :
    0 ≤ G.isHermitian_normLapMatrix.eigenvalues i := by
  have h := G.posSemidef_normLapMatrix.eigenvalues_nonneg i
  simpa using h

/-- Spectral multiplier bound for the normalized Dirichlet energy: if `f(λ)^2 ≤ M` on every
eigenvalue `λ` of `G.normLapMatrix`, then `E_G(f(ℒ(G)) X) ≤ M * E_G(X)`. -/
theorem normDirichletEnergy_cfc_le {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ i : V, (f (G.isHermitian_normLapMatrix.eigenvalues i)) ^ 2 ≤ M)
    (X : Matrix V d ℝ) :
    G.normDirichletEnergy (cfc f G.normLapMatrix * X) ≤ M * G.normDirichletEnergy X := by
  rw [G.normDirichletEnergy_cfc, G.normDirichletEnergy_eq_sum_eigenvalues, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hlam : 0 ≤ G.isHermitian_normLapMatrix.eigenvalues i := G.sqrt_eigenvalue_nonneg_aux i
  have hsq :
      0 ≤ (((G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ * X) i c) ^ 2 :=
    sq_nonneg _
  calc
    G.isHermitian_normLapMatrix.eigenvalues i *
        (f (G.isHermitian_normLapMatrix.eigenvalues i)) ^ 2 *
        (((G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ * X) i c) ^ 2
      ≤ G.isHermitian_normLapMatrix.eigenvalues i * M *
          (((G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ * X) i c) ^ 2 := by
        gcongr
        exact hf i
    _ = M * (G.isHermitian_normLapMatrix.eigenvalues i *
          (((G.isHermitian_normLapMatrix.eigenvectorUnitary : Matrix V V ℝ)ᵀ * X) i c) ^ 2) := by
        ring

/-- Cauchy–Schwarz inequality for the Dirichlet cross term:
`|tr(Xᵀ ℒ(G) Y)| ≤ √(E_G(X)) * √(E_G(Y))`. -/
theorem trace_transpose_mul_normLapMatrix_mul_le (X Y : Matrix V d ℝ) :
    |(Xᵀ * G.normLapMatrix * Y).trace| ≤
      Real.sqrt (G.normDirichletEnergy X) * Real.sqrt (G.normDirichletEnergy Y) := by
  let hL := G.isHermitian_normLapMatrix
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let s : V → ℝ := fun i ↦ Real.sqrt (hL.eigenvalues i)
  let A : Matrix V d ℝ := Matrix.diagonal s * (Uᵀ * X)
  let B : Matrix V d ℝ := Matrix.diagonal s * (Uᵀ * Y)
  have hdiag : Matrix.diagonal s * Matrix.diagonal s = Matrix.diagonal hL.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (G.sqrt_eigenvalue_nonneg_aux i)
  have hquad (P Q : Matrix V d ℝ) :
      (Pᵀ * G.normLapMatrix * Q).trace =
        ((Matrix.diagonal s * (Uᵀ * P))ᵀ * (Matrix.diagonal s * (Uᵀ * Q))).trace := by
    conv_lhs => rw [G.normLapMatrix_spectral_eq]
    change (Pᵀ * (U * Matrix.diagonal hL.eigenvalues * Uᵀ) * Q).trace = _
    congr 1
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    have hmid :
        Matrix.diagonal s * (Matrix.diagonal s * (Uᵀ * Q)) =
          Matrix.diagonal hL.eigenvalues * (Uᵀ * Q) := by
      rw [← Matrix.mul_assoc, hdiag]
    rw [hmid]
  have hcross : (Xᵀ * G.normLapMatrix * Y).trace = ⟪A, B⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hconj : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, hquad X Y]
  have hnormA : ‖A‖ ^ 2 = G.normDirichletEnergy X := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, normDirichletEnergy_def, hquad X X]
  have hnormB : ‖B‖ ^ 2 = G.normDirichletEnergy Y := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, normDirichletEnergy_def, hquad Y Y]
  rw [hcross, ← hnormA, ← hnormB, Real.sqrt_sq (norm_nonneg A), Real.sqrt_sq (norm_nonneg B)]
  exact abs_real_inner_le_norm A B

/-- Triangle inequality for the square root of the normalized Dirichlet energy:
`√(E_G(X + Y)) ≤ √(E_G(X)) + √(E_G(Y))`. -/
theorem sqrt_normDirichletEnergy_add_le (X Y : Matrix V d ℝ) :
    Real.sqrt (G.normDirichletEnergy (X + Y)) ≤
      Real.sqrt (G.normDirichletEnergy X) + Real.sqrt (G.normDirichletEnergy Y) := by
  have hX := G.normDirichletEnergy_nonneg X
  have hY := G.normDirichletEnergy_nonneg Y
  have hcross := (le_abs_self _).trans (G.trace_transpose_mul_normLapMatrix_mul_le X Y)
  have hsq :
      G.normDirichletEnergy (X + Y) ≤
        (Real.sqrt (G.normDirichletEnergy X) + Real.sqrt (G.normDirichletEnergy Y)) ^ 2 := by
    rw [G.normDirichletEnergy_add, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Reverse triangle inequality for the square root of the normalized Dirichlet energy:
`|√(E_G(X)) - √(E_G(Y))| ≤ √(E_G(X + Y))`. -/
theorem abs_sqrt_normDirichletEnergy_sub_le (X Y : Matrix V d ℝ) :
    |Real.sqrt (G.normDirichletEnergy X) - Real.sqrt (G.normDirichletEnergy Y)| ≤
      Real.sqrt (G.normDirichletEnergy (X + Y)) := by
  have h1 : Real.sqrt (G.normDirichletEnergy X) ≤
      Real.sqrt (G.normDirichletEnergy (X + Y)) + Real.sqrt (G.normDirichletEnergy Y) := by
    calc Real.sqrt (G.normDirichletEnergy X)
        = Real.sqrt (G.normDirichletEnergy ((X + Y) + (-Y))) := by simp
      _ ≤ Real.sqrt (G.normDirichletEnergy (X + Y)) + Real.sqrt (G.normDirichletEnergy (-Y)) :=
          G.sqrt_normDirichletEnergy_add_le (X + Y) (-Y)
      _ = Real.sqrt (G.normDirichletEnergy (X + Y)) + Real.sqrt (G.normDirichletEnergy Y) := by
          rw [G.normDirichletEnergy_neg]
  have h2 : Real.sqrt (G.normDirichletEnergy Y) ≤
      Real.sqrt (G.normDirichletEnergy (X + Y)) + Real.sqrt (G.normDirichletEnergy X) := by
    calc Real.sqrt (G.normDirichletEnergy Y)
        = Real.sqrt (G.normDirichletEnergy ((X + Y) + (-X))) := by simp
      _ ≤ Real.sqrt (G.normDirichletEnergy (X + Y)) + Real.sqrt (G.normDirichletEnergy (-X)) :=
          G.sqrt_normDirichletEnergy_add_le (X + Y) (-X)
      _ = Real.sqrt (G.normDirichletEnergy (X + Y)) + Real.sqrt (G.normDirichletEnergy X) := by
          rw [G.normDirichletEnergy_neg]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Quadratic sum inequality `E_G(X + Y) ≤ 2 E_G(X) + 2 E_G(Y)`. -/
theorem normDirichletEnergy_add_le_two_mul (X Y : Matrix V d ℝ) :
    G.normDirichletEnergy (X + Y) ≤
      2 * G.normDirichletEnergy X + 2 * G.normDirichletEnergy Y := by
  have h := G.sqrt_normDirichletEnergy_add_le X Y
  have hsq : G.normDirichletEnergy (X + Y) ≤
      (Real.sqrt (G.normDirichletEnergy X) + Real.sqrt (G.normDirichletEnergy Y)) ^ 2 := by
    calc G.normDirichletEnergy (X + Y)
        = (Real.sqrt (G.normDirichletEnergy (X + Y))) ^ 2 :=
          (Real.sq_sqrt (G.normDirichletEnergy_nonneg _)).symm
      _ ≤ (Real.sqrt (G.normDirichletEnergy X) + Real.sqrt (G.normDirichletEnergy Y)) ^ 2 := by
          gcongr
  have hXY : (Real.sqrt (G.normDirichletEnergy X) + Real.sqrt (G.normDirichletEnergy Y)) ^ 2 ≤
      2 * (Real.sqrt (G.normDirichletEnergy X)) ^ 2 +
        2 * (Real.sqrt (G.normDirichletEnergy Y)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (G.normDirichletEnergy X) -
      Real.sqrt (G.normDirichletEnergy Y))]
  rw [Real.sq_sqrt (G.normDirichletEnergy_nonneg X),
    Real.sq_sqrt (G.normDirichletEnergy_nonneg Y)] at hXY
  exact hsq.trans hXY

end NormDirichletEnergy

section OonoSuzuki

variable {V d : Type*} [Fintype V] [DecidableEq V] [Fintype d]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Oono–Suzuki linear transformation inequality**: for any graph `G`, node feature matrix
`X : Matrix V d ℝ`, and weight matrix `Θ : Matrix d h ℝ`,
`E_G(X Θ) ≤ (spectralNorm Θ)^2 * E_G(X)`. -/
theorem normDirichletEnergy_mul_le {h : Type*} [Fintype h] [DecidableEq h]
    (X : Matrix V d ℝ) (Θ : Matrix d h ℝ) :
    G.normDirichletEnergy (X * Θ) ≤ (Matrix.spectralNorm Θ) ^ 2 * G.normDirichletEnergy X := by
  classical
  rw [G.normDirichletEnergy_eq_half_sum, G.normDirichletEnergy_eq_half_sum]
  have hmul :
      2⁻¹ * ((Matrix.spectralNorm Θ) ^ 2 *
          ∑ u : V, ∑ v : V, if G.Adj u v then
            ∑ c : d, (X u c / Real.sqrt (G.degree u) - X v c / Real.sqrt (G.degree v)) ^ 2
          else 0) =
        (Matrix.spectralNorm Θ) ^ 2 *
          (2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then
            ∑ c : d, (X u c / Real.sqrt (G.degree u) - X v c / Real.sqrt (G.degree v)) ^ 2
          else 0) := by
    ring
  rw [← hmul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs
  · let r : EuclideanSpace ℝ d :=
      WithLp.toLp 2 fun c ↦ X u c / Real.sqrt (G.degree u) - X v c / Real.sqrt (G.degree v)
    have hnorm_r :
        ‖r‖ ^ 2 =
          ∑ c : d, (X u c / Real.sqrt (G.degree u) - X v c / Real.sqrt (G.degree v)) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, r, Real.norm_eq_abs, sq_abs]
    have hlin (c' : h) :
        (Θᵀ.toEuclideanLin r).ofLp c' =
          (X * Θ) u c' / Real.sqrt (G.degree u) - (X * Θ) v c' / Real.sqrt (G.degree v) := by
      change ∑ c : d, Θ c c' * r.ofLp c = _
      simp only [r, Matrix.mul_apply, Finset.sum_div]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    have hnorm_lhs :
        ‖Θᵀ.toEuclideanLin r‖ ^ 2 =
          ∑ c' : h,
            ((X * Θ) u c' / Real.sqrt (G.degree u) -
              (X * Θ) v c' / Real.sqrt (G.degree v)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, ← hlin c']
    have hbound : ‖Θᵀ.toEuclideanLin r‖ ≤ Matrix.spectralNorm Θ * ‖r‖ := by
      simpa [Matrix.spectralNorm_transpose] using Matrix.norm_toEuclideanLin_le_spectralNorm Θᵀ r
    have hsq : ‖Θᵀ.toEuclideanLin r‖ ^ 2 ≤ (Matrix.spectralNorm Θ * ‖r‖) ^ 2 := by
      gcongr
    rw [hnorm_lhs, mul_pow, hnorm_r] at hsq
    exact hsq
  · simp

/-- **Oono–Suzuki ReLU contraction inequality**: applying `NeuralNetwork.relu` entrywise never
increases the normalized Dirichlet energy, `E_G(relu ∘ X) ≤ E_G(X)`. -/
theorem normDirichletEnergy_relu_le (X : Matrix V d ℝ) :
    G.normDirichletEnergy (Matrix.of fun u c ↦ NeuralNetwork.relu (X u c)) ≤
      G.normDirichletEnergy X := by
  rw [G.normDirichletEnergy_eq_half_sum, G.normDirichletEnergy_eq_half_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs
  · refine Finset.sum_le_sum fun c _ ↦ ?_
    simp only [Matrix.of_apply]
    have hdu : 0 ≤ (Real.sqrt (G.degree u))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hdv : 0 ≤ (Real.sqrt (G.degree v))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hru :
        NeuralNetwork.relu (X u c) / Real.sqrt (G.degree u) =
          NeuralNetwork.relu (X u c / Real.sqrt (G.degree u)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (NeuralNetwork.relu _),
        mul_comm (X u c), ← NeuralNetwork.relu_mul_of_nonneg hdu]
    have hrv :
        NeuralNetwork.relu (X v c) / Real.sqrt (G.degree v) =
          NeuralNetwork.relu (X v c / Real.sqrt (G.degree v)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (NeuralNetwork.relu _),
        mul_comm (X v c), ← NeuralNetwork.relu_mul_of_nonneg hdv]
    rw [hru, hrv]
    have hlip :
        |NeuralNetwork.relu (X u c / Real.sqrt (G.degree u)) -
            NeuralNetwork.relu (X v c / Real.sqrt (G.degree v))| ≤
          |X u c / Real.sqrt (G.degree u) - X v c / Real.sqrt (G.degree v)| := by
      rw [NeuralNetwork.relu_def, NeuralNetwork.relu_def]
      exact abs_max_sub_max_le_abs _ _ 0
    rw [← sq_abs (NeuralNetwork.relu _ - NeuralNetwork.relu _),
      ← sq_abs (X u c / Real.sqrt (G.degree u) - X v c / Real.sqrt (G.degree v))]
    gcongr
  · exact le_rfl

end OonoSuzuki

section Examples

/-- Concrete sharpness example on `K_2`: the alternating signal `![![1], ![-1]]` achieves the
universal spectral upper bound `E_{K_2}(X) = 4 = 2 ‖X‖_F^2`. -/
theorem normDirichletEnergy_top_fin_two_alt :
    let G := (⊤ : SimpleGraph (Fin 2))
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    G.normDirichletEnergy X = 4 ∧ ‖X‖ ^ 2 = 2 := by
  intro G X
  refine ⟨?_, ?_⟩
  · dsimp only [G, X]
    rw [normDirichletEnergy_def, normLapMatrix_top_fin_two]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · dsimp only [X]
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two]
    norm_num

/-- Concrete strict-contraction example on `pathGraph 3`: applying ReLU to `![![-1], ![0], ![1]]`
strictly halves the normalized Dirichlet energy from `2` to `1`. -/
theorem normDirichletEnergy_relu_pathGraph_three :
    let G := pathGraph 3
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![-1], ![0], ![1]]
    let Y : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun u c ↦ NeuralNetwork.relu (X u c)
    G.normDirichletEnergy X = 2 ∧ G.normDirichletEnergy Y = 1 := by
  intro G X Y
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  have h2 : (pathGraph 3).degree 2 = 1 := by decide
  have hadj01 : (pathGraph 3).Adj 0 1 := by decide
  have hadj12 : (pathGraph 3).Adj 1 2 := by decide
  have hadj10 : (pathGraph 3).Adj 1 0 := hadj01.symm
  have hadj21 : (pathGraph 3).Adj 2 1 := hadj12.symm
  have hn00 : ¬ (pathGraph 3).Adj 0 0 := by decide
  have hn11 : ¬ (pathGraph 3).Adj 1 1 := by decide
  have hn22 : ¬ (pathGraph 3).Adj 2 2 := by decide
  have hn02 : ¬ (pathGraph 3).Adj 0 2 := by decide
  have hn20 : ¬ (pathGraph 3).Adj 2 0 := by decide
  have hx0 : X 0 0 = -1 := rfl
  have hx1 : X 1 0 = 0 := rfl
  have hx2 : X 2 0 = 1 := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [G]
    rw [normDirichletEnergy_eq_half_sum]
    simp only [Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue, hx0, hx1, hx2]
    simp only [h0, h1, h2, hadj01, hadj12, hadj10, hadj21, hn00, hn11, hn22, hn02, hn20,
      ↓reduceIte, Nat.cast_one, Real.sqrt_one, div_one, Nat.cast_ofNat, zero_div]
    norm_num
  · dsimp only [G, Y]
    rw [normDirichletEnergy_eq_half_sum]
    simp only [Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      hx0, hx1, hx2, NeuralNetwork.relu_def]
    simp only [h0, h1, h2, hadj01, hadj12, hadj10, hadj21, hn00, hn11, hn22, hn02, hn20,
      ↓reduceIte, Nat.cast_one, Real.sqrt_one, div_one, Nat.cast_ofNat]
    norm_num

end Examples

end SimpleGraph
