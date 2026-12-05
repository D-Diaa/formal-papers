/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianOperator

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Sum Hessian Operators, $(N+1)$-Dimensional Lift, and Elliptic Theory

Under standard Lean axioms, algebraic, cone-theoretic, and functional-analytic theory of the Sum
Hessian operators
$\tilde{S}_k(\alpha; \lambda) := S_k(\lambda) + \alpha S_{k-1}(\lambda)$ and
$\tilde{S}_k(\alpha; A) := S_k(A) + \alpha S_{k-1}(A)$ via the $(N+1)$-dimensional lift
$\lambda \mapsto (\lambda, \alpha)$, $A \mapsto \mathrm{diag}(A, \alpha)$.

## Main definitions

* `PaperLib.PDE.esymmVec`, `PaperLib.PDE.esymmErase₂`: vector-level elementary symmetric
  polynomials $\sigma_k(\lambda)$ and doubly-deleted invariants $\sigma_m(\lambda \mid i, j)$.
* `PaperLib.PDE.sumHessianVec`, `PaperLib.PDE.sumHessianVecErase`,
  `PaperLib.PDE.sumHessianVecErase₂`: vector-level Sum Hessian operators
  $\tilde{S}_k(\alpha; \lambda)$ and their singly- and doubly-deleted versions.
* `PaperLib.PDE.sumHessianMatrix`, `PaperLib.PDE.sumHessianTensor`: matrix-level Sum Hessian
  operator $\tilde{S}_k(\alpha; A)$ and Newton tensor $\tilde{T}_{k-1}(\alpha; A)$.
* `PaperLib.PDE.appendCoord`, `PaperLib.PDE.extendDiagMatrix`: $(N+1)$-dimensional coordinate
  extension and block-diagonal lift $\mathrm{diag}(A, \alpha)$.
* `PaperLib.PDE.IsStrictKAdmVec`, `PaperLib.PDE.IsSumHessianAdmVec`,
  `PaperLib.PDE.IsSumHessianAdmMatrix`, `PaperLib.PDE.sumHessianRoot`,
  `PaperLib.PDE.sumHessianSubCone`: Gårding and Sum Hessian admissible cones, $1$-homogeneous root
  operator, and open bounded sub-cones on bilinear forms.

## Main results

* `PaperLib.PDE.esymmVec_appendCoord`, `PaperLib.PDE.elemSymmMatrix_extendDiagMatrix`,
  `PaperLib.PDE.submatrix_newtonTensor_extendDiagMatrix`,
  `PaperLib.PDE.esymmErase_appendCoord_castSucc`: $(N+1)$-dimensional lift identities for
  elementary symmetric invariants, Newton tensors, and deleted invariants.
* `PaperLib.PDE.isSumHessianAdmVec_succ_of_pos`, `PaperLib.PDE.isSumHessianAdmVec_iff_forall_pos`,
  `PaperLib.PDE.isSumHessianAdmMatrix_iff_extendDiagMatrix`: cone stepping, positivity
  characterization, and lift equivalence for $\tilde{\Gamma}_k(\alpha)$.
* `PaperLib.PDE.sumHessianTensor_posDef`, `PaperLib.PDE.sumHessianVec_sq_ge_mul`: strict positive
  definiteness of $\tilde{T}_{k-1}(\alpha; A)$ and the Newton–Maclaurin inequality on
  $\tilde{\Gamma}_k(\alpha)$.
* `PaperLib.PDE.concaveOn_sumHessianRoot`, `PaperLib.PDE.exists_sumHessianSubCone_uniformElliptic`,
  `PaperLib.PDE.le_of_sumHessianMatrix_ge`: concavity, uniform ellipticity on sub-cones, and the
  comparison principle for Sum Hessian operators.

## References

* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. 155 (1985),
  261–301, DOI: `10.1007/bf02392544`.
* L. Gårding, *An inequality for hyperbolic polynomials*, Indiana Univ. Math. J. 8 (1959), no. 6,
  957–965, DOI: `10.1512/iumj.1959.8.58061`.
* N. S. Trudinger, *On the Dirichlet problem for Hessian equations*, Acta Math. 175 (1995), no. 2,
  151–164, DOI: `10.1007/bf02393303`.
* K.-S. Chou and X.-J. Wang, *A variational theory of the Hessian equation*, Comm. Pure Appl. Math.
  54 (2001), no. 9, 1029–1064, DOI: `10.1002/cpa.1016`.
-/

public section
noncomputable section

open Filter Matrix Metric Polynomial Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.PDE

open TauCeti.PDE

/-! ### 1. Vector-Level Elementary Symmetric and Sum Hessian Operators -/
section VectorOperators
variable {N : ℕ}

/-- Vector-level $k$-th elementary symmetric polynomial $\sigma_k(\lambda)$. -/
@[expose] def esymmVec (k : ℕ) (lam : Fin N → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ s, lam i

theorem esymmVec_def (k : ℕ) (lam : Fin N → ℝ) : esymmVec k lam =
    ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ s, lam i := rfl

@[simp] theorem esymmVec_zero (lam : Fin N → ℝ) : esymmVec 0 lam = 1 := by simp [esymmVec]

@[simp] theorem esymmVec_one (lam : Fin N → ℝ) : esymmVec 1 lam = ∑ i : Fin N, lam i := by
  simp [esymmVec, Finset.powersetCard_one]

theorem esymmVec_of_gt {k : ℕ} (hk : N < k) (lam : Fin N → ℝ) : esymmVec k lam = 0 := by
  rw [esymmVec, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- `esymmVec k lam` agrees with `elemSymmMatrix k (Matrix.diagonal lam)`. -/
theorem esymmVec_eq_elemSymmMatrix_diagonal (k : ℕ) (lam : Fin N → ℝ) :
    esymmVec k lam = elemSymmMatrix k (Matrix.diagonal lam) := by
  by_cases hk : k ≤ N
  · rw [elemSymmMatrix_of_le hk, esymmVec]
    have hcp : (Matrix.diagonal lam).charpoly =
        ((Finset.univ.val.map lam).map fun a ↦ X - C a).prod := by
      rw [Matrix.charpoly_diagonal]; simp [Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hcp, Multiset.prod_X_sub_C_coeff _ (by simp)]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub_self hk, Finset.esymm_map_val, ← mul_assoc, ← mul_pow]; simp
  · have hlt := Nat.lt_of_not_ge hk; rw [elemSymmMatrix_of_gt hlt, esymmVec_of_gt hlt]

/-- Deletion expansion $\sigma_{k+1}(\lambda) = \lambda_i \sigma_k(\lambda \mid i) +
\sigma_{k+1}(\lambda \mid i)$. -/
theorem esymmVec_eq_mul_erase_add (k : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    esymmVec (k + 1) lam = lam i * esymmErase k lam i + esymmErase (k + 1) lam i := by
  have h := congrFun (congrFun (newtonTensor_succ k (Matrix.diagonal lam)) i) i
  rw [newtonTensor_diagonal, newtonTensor_diagonal, Matrix.diagonal_mul_diagonal] at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.diagonal_apply_eq, ← esymmVec_eq_elemSymmMatrix_diagonal] at h; linarith only [h]

/-- Permutation invariance of `esymmVec`. -/
theorem esymmVec_perm (k : ℕ) (lam : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    esymmVec k (lam ∘ σ) = esymmVec k lam := by
  rw [esymmVec, esymmVec]; refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding)
    (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map, (Finset.mem_powersetCard.mp hs).2]⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h)
    (fun t ht ↦ ⟨t.map σ.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map, (Finset.mem_powersetCard.mp ht).2]⟩, by ext x; simp⟩)
    (fun s _ ↦ by rw [Finset.prod_map]; rfl)

/-- Doubly-deleted elementary symmetric polynomial $\sigma_m(\lambda \mid i, j)$. -/
@[expose] def esymmErase₂ (m : ℕ) (lam : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i = j then 0 else ∑ s ∈ ((Finset.univ.erase i).erase j).powersetCard m, ∏ r ∈ s, lam r

theorem esymmErase₂_def (m : ℕ) (lam : Fin N → ℝ) (i j : Fin N) : esymmErase₂ m lam i j =
    if i = j then 0 else ∑ s ∈ ((Finset.univ.erase i).erase j).powersetCard m, ∏ r ∈ s, lam r := rfl

@[simp] theorem esymmErase₂_self (m : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    esymmErase₂ m lam i i = 0 := by simp [esymmErase₂]

theorem esymmErase₂_symm (m : ℕ) (lam : Fin N → ℝ) (i j : Fin N) :
    esymmErase₂ m lam i j = esymmErase₂ m lam j i := by
  by_cases hij : i = j; · subst hij; simp
  · simp only [esymmErase₂, hij, Ne.symm hij, ↓reduceIte, Finset.erase_right_comm]

private lemma esymmErase_eq_sum (m : ℕ) (lam : Fin N → ℝ) (i : Fin N) :
    esymmErase m lam i = ∑ s ∈ (Finset.univ.erase i).powersetCard m, ∏ r ∈ s, lam r := rfl

private lemma esymmErase_zero_eq (lam : Fin N → ℝ) (i : Fin N) : esymmErase 0 lam i = 1 := by
  have h := (congrFun (congrFun (newtonTensor_diagonal 0 lam) i) i).symm
  rw [newtonTensor_zero] at h; simpa using h

/-- Double-deletion expansion for `i ≠ j`. -/
theorem esymmErase_succ_eq_mul_add_erase₂ (m : ℕ) (lam : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    esymmErase (m + 1) lam i = lam j * esymmErase₂ m lam i j + esymmErase₂ (m + 1) lam i j := by
  classical
  rw [esymmErase_eq_sum]; simp only [esymmErase₂, hij, ↓reduceIte]
  rw [← Finset.filter_union_filter_not_eq (fun t ↦ j ∈ t) ((Finset.univ.erase i).powersetCard _),
    Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]; congr 1
  · rw [Finset.mul_sum]; refine (Finset.sum_bij (fun s _ ↦ insert j s) ?_ ?_ ?_ ?_).symm
    · intro s hs; rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hc⟩
      have hj : j ∉ s := fun h ↦ Finset.notMem_erase j _ (hsub h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
        by rw [Finset.card_insert_of_notMem hj, hc]⟩, Finset.mem_insert_self j s⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
      · exact Finset.erase_subset j _ (hsub hxs)
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 : j ∉ s₁ := fun h ↦ Finset.notMem_erase j _ ((Finset.mem_powersetCard.mp hs₁).1 h)
      have h2 : j ∉ s₂ := fun h ↦ Finset.notMem_erase j _ ((Finset.mem_powersetCard.mp hs₂).1 h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase j) heq
    · intro t ht; rcases Finset.mem_filter.mp ht with ⟨htp, hjt⟩
      rcases Finset.mem_powersetCard.mp htp with ⟨hsub, hc⟩
      exact ⟨t.erase j, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j hsub,
        by rw [Finset.card_erase_of_mem hjt, hc]; simp⟩, Finset.insert_erase hjt⟩
    · intro s hs; rw [Finset.prod_insert fun h ↦
        Finset.notMem_erase j _ ((Finset.mem_powersetCard.mp hs).1 h)]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hs, hc⟩, hj⟩ ↦ ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hj (h ▸ hx), hs hx⟩, hc⟩,
      fun ⟨hs, hc⟩ ↦ ⟨⟨hs.trans (Finset.erase_subset j _), hc⟩,
        fun hj ↦ Finset.notMem_erase j _ (hs hj)⟩⟩

/-- Vector-level Sum Hessian operator $\tilde{S}_k(\alpha; \lambda)$. -/
@[expose] def sumHessianVec (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) : ℝ :=
  esymmVec k lam + if k = 0 then 0 else α * esymmVec (k - 1) lam

theorem sumHessianVec_def (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) : sumHessianVec k α lam =
    esymmVec k lam + if k = 0 then 0 else α * esymmVec (k - 1) lam := rfl

@[simp] theorem sumHessianVec_zero (α : ℝ) (lam : Fin N → ℝ) : sumHessianVec 0 α lam = 1 := by
  simp [sumHessianVec]

theorem sumHessianVec_succ (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) :
    sumHessianVec (k + 1) α lam = esymmVec (k + 1) lam + α * esymmVec k lam := by
  simp [sumHessianVec]

theorem sumHessianVec_one (α : ℝ) (lam : Fin N → ℝ) :
    sumHessianVec 1 α lam = (∑ i : Fin N, lam i) + α := by simp [sumHessianVec]

theorem sumHessianVec_perm (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    sumHessianVec k α (lam ∘ σ) = sumHessianVec k α lam := by simp [sumHessianVec, esymmVec_perm]

/-- Singly-deleted Sum Hessian vector operator ($S_k^{ii}(\lambda)$ for $k \ge 1$). -/
@[expose] def sumHessianVecErase (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  esymmErase k lam i + if k = 0 then 0 else α * esymmErase (k - 1) lam i

theorem sumHessianVecErase_def (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    sumHessianVecErase k α lam i =
      esymmErase k lam i + if k = 0 then 0 else α * esymmErase (k - 1) lam i := rfl

@[simp] theorem sumHessianVecErase_zero (α : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    sumHessianVecErase 0 α lam i = 1 := by simp [sumHessianVecErase, esymmErase_zero_eq]

theorem sumHessianVecErase_succ (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    sumHessianVecErase (k + 1) α lam i =
      esymmErase (k + 1) lam i + α * esymmErase k lam i := by simp [sumHessianVecErase]

/-- Doubly-deleted Sum Hessian vector operator (vanishing when `i = j`). -/
@[expose] def sumHessianVecErase₂ (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i j : Fin N) : ℝ :=
  esymmErase₂ k lam i j + if k = 0 then 0 else α * esymmErase₂ (k - 1) lam i j

theorem sumHessianVecErase₂_def (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i j : Fin N) :
    sumHessianVecErase₂ k α lam i j =
      esymmErase₂ k lam i j + if k = 0 then 0 else α * esymmErase₂ (k - 1) lam i j := rfl

@[simp] theorem sumHessianVecErase₂_self (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    sumHessianVecErase₂ k α lam i i = 0 := by simp [sumHessianVecErase₂]

theorem sumHessianVecErase₂_symm (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i j : Fin N) :
    sumHessianVecErase₂ k α lam i j = sumHessianVecErase₂ k α lam j i := by
  simp only [sumHessianVecErase₂, esymmErase₂_symm]

theorem sumHessianVecErase₂_succ (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i j : Fin N) :
    sumHessianVecErase₂ (k + 1) α lam i j =
      esymmErase₂ (k + 1) lam i j + α * esymmErase₂ k lam i j := by simp [sumHessianVecErase₂]
end VectorOperators

/-! ### 2. Matrix-Level Sum Hessian Operator and Newton Tensor -/
section MatrixOperators
variable {N : ℕ}
/-- Matrix-level Sum Hessian operator $\tilde{S}_k(\alpha; A) = S_k(A) + \alpha S_{k-1}(A)$. -/
@[expose] def sumHessianMatrix (k : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  elemSymmMatrix k A + if k = 0 then 0 else α * elemSymmMatrix (k - 1) A

theorem sumHessianMatrix_def (k : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : sumHessianMatrix k α A
    = elemSymmMatrix k A + if k = 0 then 0 else α * elemSymmMatrix (k - 1) A := rfl

@[simp] theorem sumHessianMatrix_zero (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    sumHessianMatrix 0 α A = 1 := by simp [sumHessianMatrix]

theorem sumHessianMatrix_succ (k : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    sumHessianMatrix (k + 1) α A = elemSymmMatrix (k + 1) A + α * elemSymmMatrix k A := by
  simp [sumHessianMatrix]

theorem sumHessianMatrix_one (hN : 1 ≤ N) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    sumHessianMatrix 1 α A = A.trace + α := by simp [sumHessianMatrix, hN]

/-- Sum Hessian Newton tensor $\tilde{T}_{k-1}(\alpha; A)$ ($0$ for $k = 0$). -/
@[expose] def sumHessianTensor (k : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  if k = 0 then 0 else newtonTensor (k - 1) A + if k ≤ 1 then 0 else α • newtonTensor (k - 2) A

theorem sumHessianTensor_def (k : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    sumHessianTensor k α A = if k = 0 then 0 else
      newtonTensor (k - 1) A + if k ≤ 1 then 0 else α • newtonTensor (k - 2) A := rfl

@[simp] theorem sumHessianTensor_zero (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    sumHessianTensor 0 α A = 0 := by simp [sumHessianTensor]

@[simp] theorem sumHessianTensor_one (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    sumHessianTensor 1 α A = 1 := by simp [sumHessianTensor]

theorem sumHessianTensor_succ_succ (k : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    sumHessianTensor (k + 2) α A = newtonTensor (k + 1) A + α • newtonTensor k A := by
  simp [sumHessianTensor]

theorem sumHessianMatrix_diagonal (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) :
    sumHessianMatrix k α (Matrix.diagonal lam) = sumHessianVec k α lam := by
  simp [sumHessianMatrix, sumHessianVec, esymmVec_eq_elemSymmMatrix_diagonal]

theorem sumHessianMatrix_conj_orth (k : ℕ) (α : ℝ) {A O : Matrix (Fin N) (Fin N) ℝ}
    (hO : Oᵀ * O = 1) : sumHessianMatrix k α (Oᵀ * A * O) = sumHessianMatrix k α A := by
  simp [sumHessianMatrix, elemSymmMatrix_conj_orth _ hO]

theorem sumHessianMatrix_eq_sumHessianVec_eigenvalues (k : ℕ) (α : ℝ)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    sumHessianMatrix k α A = sumHessianVec k α hA.eigenvalues := by
  simp [sumHessianMatrix, sumHessianVec, esymmVec, elemSymmMatrix_eq_esymm_eigenvalues_pub hA]

theorem sumHessianTensor_diagonal {k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) (lam : Fin N → ℝ) :
    sumHessianTensor k α (Matrix.diagonal lam) =
      Matrix.diagonal (fun i ↦ sumHessianVecErase (k - 1) α lam i) := by
  rcases Nat.exists_eq_add_of_le hk1 with ⟨m, rfl⟩; rw [Nat.add_comm 1 m]
  rcases m with _ | m; · simp [sumHessianTensor_one, sumHessianVecErase_zero]
  · rw [sumHessianTensor_succ_succ, newtonTensor_diagonal, newtonTensor_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, sumHessianVecErase_succ]

theorem sumHessianTensor_conj_orth (k : ℕ) (α : ℝ) {U A : Matrix (Fin N) (Fin N) ℝ}
    (hU : U * Uᵀ = 1) : sumHessianTensor k α (U * A * Uᵀ) = U * sumHessianTensor k α A * Uᵀ := by
  rcases k with _ | _ | k; · simp
  · simp [hU]
  · simp only [sumHessianTensor_succ_succ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, newtonTensor_conj_orth _ hU]

theorem sumHessianTensor_isHermitian (k : ℕ) (α : ℝ) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : (sumHessianTensor k α A).IsHermitian := by
  rcases k with _ | _ | k; · simp
  · simp
  · simp only [sumHessianTensor_succ_succ, Matrix.IsHermitian, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, star_trivial, (newtonTensor_isHermitian _ hA).eq]

/-- Directional derivative of `sumHessianMatrix k α` at `A` in direction `B`. -/
theorem hasDerivAt_sumHessianMatrix {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (α : ℝ)
    (A B : Matrix (Fin N) (Fin N) ℝ) : HasDerivAt (fun t : ℝ ↦ sumHessianMatrix k α (A + t • B))
      (sumHessianTensor k α A * B).trace 0 := by
  rcases Nat.exists_eq_add_of_le hk1 with ⟨m, rfl⟩; rw [Nat.add_comm 1 m]; rcases m with _ | m
  · simp only [sumHessianMatrix_succ, elemSymmMatrix_zero, mul_one]
    simpa using (hasDerivAt_elemSymmMatrix le_rfl hkN A B).add_const α
  · have h1 := hasDerivAt_elemSymmMatrix (k := 1 + (m + 1)) (by omega) hkN A B
    have h2 := (hasDerivAt_elemSymmMatrix (k := m + 1) (by omega) (by omega) A B).const_mul α
    simpa only [Nat.add_comm 1 (m + 1), sumHessianMatrix_succ] using (h1.fun_add h2).congr_deriv
      (by rw [Nat.add_comm 1 (m + 1), sumHessianTensor_succ_succ, Matrix.add_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; rfl)
end MatrixOperators

/-! ### 3. The $(N+1)$-Dimensional Block-Diagonal Lift -/
section DimensionLift
variable {N : ℕ}
/-- Append coordinate `α` at the end of `lam : Fin N → ℝ`. -/
@[expose] def appendCoord (α : ℝ) (lam : Fin N → ℝ) : Fin (N + 1) → ℝ := Fin.snoc lam α

theorem appendCoord_def (α : ℝ) (lam : Fin N → ℝ) : appendCoord α lam = Fin.snoc lam α := rfl

@[simp] theorem appendCoord_castSucc (α : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    appendCoord α lam i.castSucc = lam i := by simp [appendCoord]

@[simp] theorem appendCoord_last (α : ℝ) (lam : Fin N → ℝ) :
    appendCoord α lam (Fin.last N) = α := by simp [appendCoord]

/-- Block-diagonal $(N+1) \times (N+1)$ lift $\mathrm{diag}(A, \alpha)$. -/
@[expose] def extendDiagMatrix (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases α (fun _ ↦ 0) j)
    (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j) i

theorem extendDiagMatrix_def (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    extendDiagMatrix α A = Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases α (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j) i := rfl

@[simp] theorem extendDiagMatrix_castSucc_castSucc (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : extendDiagMatrix α A i.castSucc j.castSucc = A i j := by simp [extendDiagMatrix]

@[simp] theorem extendDiagMatrix_castSucc_last (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) : extendDiagMatrix α A i.castSucc (Fin.last N) = 0 := by simp [extendDiagMatrix]

@[simp] theorem extendDiagMatrix_last_castSucc (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (j : Fin N) : extendDiagMatrix α A (Fin.last N) j.castSucc = 0 := by simp [extendDiagMatrix]

@[simp] theorem extendDiagMatrix_last_last (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    extendDiagMatrix α A (Fin.last N) (Fin.last N) = α := by simp [extendDiagMatrix]

theorem extendDiagMatrix_add (α₁ α₂ : ℝ) (A₁ A₂ : Matrix (Fin N) (Fin N) ℝ) :
    extendDiagMatrix (α₁ + α₂) (A₁ + A₂) = extendDiagMatrix α₁ A₁ + extendDiagMatrix α₂ A₂ := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp

theorem extendDiagMatrix_smul (c α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    extendDiagMatrix (c * α) (c • A) = c • extendDiagMatrix α A := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp

theorem extendDiagMatrix_mul (α₁ α₂ : ℝ) (A₁ A₂ : Matrix (Fin N) (Fin N) ℝ) :
    extendDiagMatrix α₁ A₁ * extendDiagMatrix α₂ A₂ = extendDiagMatrix (α₁ * α₂) (A₁ * A₂) := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem extendDiagMatrix_one : extendDiagMatrix (1 : ℝ) (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

theorem extendDiagMatrix_diagonal (α : ℝ) (lam : Fin N → ℝ) :
    extendDiagMatrix α (Matrix.diagonal lam) = Matrix.diagonal (appendCoord α lam) := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp [Matrix.diagonal_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

theorem extendDiagMatrix_isHermitian (α : ℝ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (extendDiagMatrix α A).IsHermitian := by
  ext i j; have hA_sym : ∀ r c : Fin N, A c r = A r c := fun r c ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA r) c
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp [Matrix.conjTranspose_apply, hA_sym]

private lemma det_extendDiagMatrix (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (extendDiagMatrix α A).det = α * A.det := by
  rw [Matrix.det_succ_row (extendDiagMatrix α A) (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · have hsub : (extendDiagMatrix α A).submatrix (Fin.last N).succAbove
        (Fin.last N).succAbove = A := by ext i j; simp
    have hpow : (-1 : ℝ) ^ ((Fin.last N : Fin (N + 1)) + (Fin.last N : Fin (N + 1)) : ℕ) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsub, hpow, one_mul, extendDiagMatrix_last_last]
  · intro j _ hj; obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simp
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Lift identity on matrices: $S_m(\mathrm{diag}(A, \alpha)) = \tilde{S}_m(\alpha; A)$. -/
theorem elemSymmMatrix_extendDiagMatrix (m : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix m (extendDiagMatrix α A) = sumHessianMatrix m α A := by
  by_cases hm : m ≤ N + 1
  · let pL : ℝ[X] := ∑ r ∈ Finset.range (N + 2),
      Polynomial.C (elemSymmMatrix r (extendDiagMatrix α A)) * Polynomial.X ^ (N + 1 - r)
    let pR : ℝ[X] := (Polynomial.X + Polynomial.C α) * ∑ r ∈ Finset.range (N + 1),
      Polynomial.C (elemSymmMatrix r A) * Polynomial.X ^ (N - r)
    have heval_sum : ∀ (M : ℕ) (f : ℕ → ℝ) (t : ℝ), (∑ r ∈ Finset.range (M + 1),
        Polynomial.C (f r) * Polynomial.X ^ (M - r)).eval t =
        ∑ r ∈ Finset.range (M + 1), f r * t ^ (M - r) := fun M f t ↦ by
      rw [← Polynomial.coe_evalRingHom, map_sum]; simp
    have heval : ∀ t : ℝ, pL.eval t = pR.eval t := fun t ↦ by
      have hmat : t • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + extendDiagMatrix α A =
          extendDiagMatrix (t + α) (t • (1 : Matrix (Fin N) (Fin N) ℝ) + A) := by
        rw [← extendDiagMatrix_one, ← extendDiagMatrix_smul, ← extendDiagMatrix_add, mul_one]
      rw [heval_sum (N + 1) _ t, ← det_smul_one_add_eq_sum _ t, hmat, det_extendDiagMatrix,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        heval_sum N _ t, ← det_smul_one_add_eq_sum A t]
    have hcm : ∀ (M : ℕ) (f : ℕ → ℝ) {j : ℕ}, j ≤ M → (∑ r ∈ Finset.range (M + 1),
        Polynomial.C (f r) * Polynomial.X ^ (M - r)).coeff (M - j) = f j := fun M f j hj ↦ by
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
      · simp
      · intro r hr _; have := Finset.mem_range.mp hr; simp [show M - j ≠ M - r by omega]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (N + 1 - m)) (Polynomial.funext heval)
    rcases m with _ | m; · simp
    · rw [hcm (N + 1) _ hm] at hcoeff; rw [hcoeff]; dsimp only [pR]
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, show N + 1 - (m + 1) = N - m
        by omega, hcm N _ (by omega)]
      by_cases hmN : m + 1 ≤ N
      · rw [show N - m = (N - (m + 1)) + 1 by omega, Polynomial.coeff_X_mul, hcm N _ hmN,
          sumHessianMatrix_succ]
      · rw [show m = N by omega, Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_add,
          sumHessianMatrix_succ, elemSymmMatrix_of_gt (Nat.lt_succ_self N), zero_add]
  · have hgt : N + 1 < m := Nat.lt_of_not_ge hm
    rw [elemSymmMatrix_of_gt hgt, sumHessianMatrix, elemSymmMatrix_of_gt (by omega)]
    split_ifs with hm0; · simp [hm0] at hgt
    · rw [elemSymmMatrix_of_gt (by omega), mul_zero, add_zero]

/-- Lift identity on vectors: $\sigma_m(\lambda, \alpha) = \tilde{S}_m(\alpha; \lambda)$. -/
theorem esymmVec_appendCoord (m : ℕ) (α : ℝ) (lam : Fin N → ℝ) :
    esymmVec m (appendCoord α lam) = sumHessianVec m α lam := by
  rw [esymmVec_eq_elemSymmMatrix_diagonal, ← extendDiagMatrix_diagonal,
    elemSymmMatrix_extendDiagMatrix, sumHessianMatrix_diagonal]

private theorem newtonTensor_extendDiagMatrix (m : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonTensor m (extendDiagMatrix α A) =
      extendDiagMatrix (elemSymmMatrix m A) (sumHessianTensor (m + 1) α A) := by
  induction m with
  | zero => rw [newtonTensor_zero, elemSymmMatrix_zero, sumHessianTensor_one, extendDiagMatrix_one]
  | succ m ih =>
    rw [newtonTensor_succ, ih, extendDiagMatrix_mul, elemSymmMatrix_extendDiagMatrix,
      ← extendDiagMatrix_one, ← extendDiagMatrix_smul, mul_one]
    ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j
    · simp only [Matrix.sub_apply, extendDiagMatrix_last_last, sumHessianMatrix_succ]; ring
    · simp
    · simp
    · simp only [Matrix.sub_apply, extendDiagMatrix_castSucc_castSucc, sumHessianMatrix_succ]
      rcases m with _ | m
      · rw [sumHessianTensor_one]; simp only [sumHessianTensor_succ_succ, newtonTensor_succ,
          newtonTensor_zero, elemSymmMatrix_zero, Matrix.one_mul, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
      · simp only [sumHessianTensor_succ_succ, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          newtonTensor_succ, Matrix.sub_apply]; split_ifs <;> ring

/-- Top-left $N \times N$ block of `newtonTensor (k - 1) (extendDiagMatrix α A)`. -/
theorem submatrix_newtonTensor_extendDiagMatrix {k : ℕ} (hk1 : 1 ≤ k) (α : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (newtonTensor (k - 1) (extendDiagMatrix α A)).submatrix Fin.castSucc Fin.castSucc =
      sumHessianTensor k α A := by
  rw [newtonTensor_extendDiagMatrix, Nat.sub_add_cancel hk1]; ext i j; simp

/-- Deletion lift identity on vectors. -/
theorem esymmErase_appendCoord_castSucc (m : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    esymmErase m (appendCoord α lam) i.castSucc = sumHessianVecErase m α lam i := by
  have h1 := congrFun (congrFun (submatrix_newtonTensor_extendDiagMatrix
    (k := m + 1) (Nat.succ_pos m) α (Matrix.diagonal lam)) i) i
  simp only [Nat.add_sub_cancel, Matrix.submatrix_apply, extendDiagMatrix_diagonal,
    newtonTensor_diagonal, Matrix.diagonal_apply_eq,
    sumHessianTensor_diagonal (Nat.succ_pos m)] at h1; exact h1
end DimensionLift

/-! ### 4. Admissible Cones $\Gamma_k$ and $\tilde{\Gamma}_k(\alpha)$ -/
section AdmissibleCones
variable {N : ℕ}
/-- Vector-level strict Gårding cone $\Gamma_k$: $\sigma_m(\lambda) > 0$ for all $1 \le m \le k$. -/
@[expose] def IsStrictKAdmVec (k : ℕ) (lam : Fin N → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ k → 0 < esymmVec m lam

theorem isStrictKAdmVec_iff (k : ℕ) (lam : Fin N → ℝ) :
    IsStrictKAdmVec k lam ↔ ∀ m : ℕ, 1 ≤ m → m ≤ k → 0 < esymmVec m lam := Iff.rfl

theorem isStrictKAdmVec_iff_diagonal (k : ℕ) (lam : Fin N → ℝ) :
    IsStrictKAdmVec k lam ↔ IsStrictKAdmPV k (Matrix.diagonal lam) := by
  rw [isStrictKAdmVec_iff, pv_isStrictKAdm_iff]; simp [esymmVec_eq_elemSymmMatrix_diagonal]

/-- Vector-level strict Sum Hessian cone $\tilde{\Gamma}_k(\alpha)$. -/
@[expose] def IsSumHessianAdmVec (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) : Prop :=
  IsStrictKAdmVec (k - 1) lam ∧ 0 < sumHessianVec k α lam

theorem isSumHessianAdmVec_iff (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) :
    IsSumHessianAdmVec k α lam ↔ IsStrictKAdmVec (k - 1) lam ∧ 0 < sumHessianVec k α lam := Iff.rfl

/-- Matrix-level strict Sum Hessian cone $\tilde{\Gamma}_k(\alpha)$. -/
@[expose] def IsSumHessianAdmMatrix (k : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsStrictKAdmPV (k - 1) A ∧ 0 < sumHessianMatrix k α A

theorem isSumHessianAdmMatrix_iff (k : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsSumHessianAdmMatrix k α A ↔ IsStrictKAdmPV (k - 1) A ∧ 0 < sumHessianMatrix k α A := Iff.rfl

theorem isSumHessianAdmMatrix_diagonal (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) :
    IsSumHessianAdmMatrix k α (Matrix.diagonal lam) ↔ IsSumHessianAdmVec k α lam := by
  simp [IsSumHessianAdmMatrix, IsSumHessianAdmVec, isStrictKAdmVec_iff_diagonal,
    sumHessianMatrix_diagonal]

theorem isSumHessianAdmMatrix_iff_eigenvalues (k : ℕ) (α : ℝ) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : IsSumHessianAdmMatrix k α A ↔ IsSumHessianAdmVec k α hA.eigenvalues := by
  rw [IsSumHessianAdmMatrix, IsSumHessianAdmVec,
    sumHessianMatrix_eq_sumHessianVec_eigenvalues k α hA, pv_isStrictKAdm_iff, isStrictKAdmVec_iff]
  simp only [hA, true_and, esymmVec, elemSymmMatrix_eq_esymm_eigenvalues_pub hA]

private lemma esymmVec_pred_pos {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m - 1 ≤ k) {lam : Fin N → ℝ}
    (h : IsStrictKAdmVec k lam) : 0 < esymmVec (m - 1) lam := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2; · simp
  · exact h (m - 1) (by omega) hmk

private lemma newton_esymm_sq_ge {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k + 1 ≤ M) (lam : Fin M → ℝ) :
    esymmVec (k - 1) lam * esymmVec (k + 1) lam ≤ (esymmVec k lam) ^ 2 := by
  have h1 := Nat.choose_succ_right_eq M k
  have h2 : Nat.choose M k * k = Nat.choose M (k - 1) * (M - (k - 1)) := by
    have := Nat.choose_succ_right_eq M (k - 1); rwa [Nat.sub_add_cancel hk1] at this
  have hnat : Nat.choose M (k - 1) * Nat.choose M (k + 1) * ((k + 1) * (M - (k - 1))) =
      Nat.choose M k ^ 2 * (k * (M - k)) := calc
    Nat.choose M (k - 1) * Nat.choose M (k + 1) * ((k + 1) * (M - (k - 1)))
      = (Nat.choose M (k - 1) * (M - (k - 1))) * (Nat.choose M (k + 1) * (k + 1)) := by ring
    _ = (Nat.choose M k * k) * (Nat.choose M k * (M - k)) := by rw [← h2, ← h1]
    _ = Nat.choose M k ^ 2 * (k * (M - k)) := by ring
  have hch_nat : Nat.choose M (k - 1) * Nat.choose M (k + 1) ≤ Nat.choose M k ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hk1 (Nat.sub_pos_of_lt hkM))
    rw [← hnat]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ k) (by omega))
  have hch : (Nat.choose M (k - 1) : ℝ) * (Nat.choose M (k + 1) : ℝ) ≤
      (Nat.choose M k : ℝ) ^ 2 := by exact_mod_cast hch_nat
  have hnewt := newton_ineq_esymm hk1 hkM lam; simp only [← esymmVec_def] at hnewt
  have hck1 : (0 : ℝ) < Nat.choose M (k - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hck : (0 : ℝ) < Nat.choose M k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hck2 : (0 : ℝ) < Nat.choose M (k + 1) := Nat.cast_pos.mpr (Nat.choose_pos hkM)
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hck1 hck2) (sq_pos_of_pos hck)] at hnewt
  exact le_of_mul_le_mul_right
    (hnewt.trans (mul_le_mul_of_nonneg_left hch (sq_nonneg _))) (sq_pos_of_pos hck)

/-- **Cone stepping lemma**: if $\lambda \in \tilde{\Gamma}_k(\alpha)$ and
$\tilde{S}_{k+1}(\alpha; \lambda) > 0$, then $\lambda \in \tilde{\Gamma}_{k+1}(\alpha)$. -/
theorem isSumHessianAdmVec_succ_of_pos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N)
    {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ}
    (hAdm : IsSumHessianAdmVec k α lam) (hpos : 0 < sumHessianVec (k + 1) α lam) :
    IsSumHessianAdmVec (k + 1) α lam ∧ 0 < esymmVec k lam := by
  have hpred_pos := esymmVec_pred_pos hk1 le_rfl hAdm.1
  have hsk_pos : 0 < esymmVec k lam := by
    by_contra hle; push Not at hle; set s : ℝ := -esymmVec k lam
    have hk_pos : 0 < esymmVec k lam + α * esymmVec (k - 1) lam := by
      simpa [sumHessianVec, Nat.ne_of_gt hk1] using hAdm.2
    have hk1_pos : 0 < esymmVec (k + 1) lam + α * esymmVec k lam := by
      simpa [sumHessianVec_succ] using hpos
    have hmul : α * s ^ 2 < α * (esymmVec (k - 1) lam * esymmVec (k + 1) lam) := calc
      α * s ^ 2 = s * (α * s) := by ring
      _ < (α * esymmVec (k - 1) lam) * esymmVec (k + 1) lam := mul_lt_mul'
          (by linarith) (by linarith) (mul_nonneg hα.le (by linarith)) (mul_pos hα hpred_pos)
      _ = α * (esymmVec (k - 1) lam * esymmVec (k + 1) lam) := by ring
    have hsq_lt : (esymmVec k lam) ^ 2 < esymmVec (k - 1) lam * esymmVec (k + 1) lam := by
      simpa [s] using lt_of_mul_lt_mul_left hmul hα.le
    linarith [newton_esymm_sq_ge hk1 hkN lam]
  refine ⟨⟨fun m hm1 hmk ↦ ?_, hpos⟩, hsk_pos⟩
  rw [Nat.add_sub_cancel] at hmk; rcases eq_or_lt_of_le hmk with rfl | hlt; · exact hsk_pos
  · exact hAdm.1 m hm1 (by omega)

/-- Characterization of $\tilde{\Gamma}_k(\alpha)$ by $\tilde{S}_m(\alpha; \lambda) > 0$. -/
theorem isSumHessianAdmVec_iff_forall_pos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) (lam : Fin N → ℝ) :
    IsSumHessianAdmVec k α lam ↔ ∀ m : ℕ, 1 ≤ m → m ≤ k → 0 < sumHessianVec m α lam := by
  constructor
  · intro hAdm m hm1 hmk; rcases eq_or_lt_of_le hmk with rfl | hlt; · exact hAdm.2
    · rw [sumHessianVec, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      nlinarith [hAdm.1 m hm1 (by omega), esymmVec_pred_pos hm1 (by omega) hAdm.1]
  · intro hall
    suffices h : ∀ j : ℕ, 1 ≤ j → j ≤ k → IsSumHessianAdmVec j α lam from h k hk1 le_rfl
    intro j hj1 hjk; induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · exact ⟨fun m hm1 hm0 ↦ by omega, hall 1 le_rfl hjk⟩
      · exact (isSumHessianAdmVec_succ_of_pos hj_pos (hjk.trans hkN) hα
          (ih hj_pos (by omega)) (hall (j + 1) hj1 hjk)).1

/-- Cone lift equivalence on vectors. -/
theorem isSumHessianAdmVec_iff_appendCoord {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) (lam : Fin N → ℝ) :
    IsSumHessianAdmVec k α lam ↔ IsStrictKAdmVec k (appendCoord α lam) := by
  rw [isSumHessianAdmVec_iff_forall_pos hk1 hkN hα]
  simp only [IsStrictKAdmVec, esymmVec_appendCoord]

/-- Cone lift equivalence on matrices. -/
theorem isSumHessianAdmMatrix_iff_extendDiagMatrix {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsSumHessianAdmMatrix k α A ↔ IsStrictKAdmPV k (extendDiagMatrix α A) := by
  constructor
  · intro hA; have hHerm := hA.1.1
    rw [isSumHessianAdmMatrix_iff_eigenvalues k α hHerm,
      isSumHessianAdmVec_iff_forall_pos hk1 hkN hα] at hA
    refine (pv_isStrictKAdm_iff k _).mpr ⟨extendDiagMatrix_isHermitian α hHerm, fun m hm1 hmk ↦ ?_⟩
    rw [elemSymmMatrix_extendDiagMatrix, sumHessianMatrix_eq_sumHessianVec_eigenvalues m α hHerm]
    exact hA m hm1 hmk
  · intro hExt
    have hHerm : A.IsHermitian := by
      ext i j; simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hExt.1 i.castSucc) j.castSucc
    rw [isSumHessianAdmMatrix_iff_eigenvalues k α hHerm,
      isSumHessianAdmVec_iff_forall_pos hk1 hkN hα]; intro m hm1 hmk
    rw [← sumHessianMatrix_eq_sumHessianVec_eigenvalues m α hHerm,
      ← elemSymmMatrix_extendDiagMatrix]; exact hExt.2 m hm1 hmk

theorem IsStrictKAdmVec.isSumHessianAdmVec {k : ℕ} (hk1 : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    {lam : Fin N → ℝ} (hlam : IsStrictKAdmVec k lam) : IsSumHessianAdmVec k α lam := by
  refine ⟨fun m hm1 hmk ↦ hlam m hm1 (hmk.trans (Nat.sub_le k 1)), ?_⟩
  rw [sumHessianVec, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  nlinarith [hlam k hk1 le_rfl, esymmVec_pred_pos hk1 (Nat.sub_le k 1) hlam]

theorem IsStrictKAdmPV.isSumHessianAdmMatrix {k : ℕ} (hk1 : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmPV k A) : IsSumHessianAdmMatrix k α A := by
  rw [isSumHessianAdmMatrix_iff_eigenvalues k α hA.1]
  refine IsStrictKAdmVec.isSumHessianAdmVec hk1 hα fun m hm1 hmk ↦ ?_
  rw [esymmVec, ← elemSymmMatrix_eq_esymm_eigenvalues_pub hA.1]; exact hA.2 m hm1 hmk

theorem IsSumHessianAdmVec.mono {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ} (hlam : IsSumHessianAdmVec k α lam) :
    IsSumHessianAdmVec j α lam := by
  rw [isSumHessianAdmVec_iff_forall_pos hj1 (hjk.trans hkN) hα]
  rw [isSumHessianAdmVec_iff_forall_pos (hj1.trans hjk) hkN hα] at hlam
  exact fun m hm1 hmj ↦ hlam m hm1 (hmj.trans hjk)
end AdmissibleCones

/-! ### 5. Sum Hessian Identities, Positivity, and Newton–Maclaurin Inequality -/
section IdentitiesAndPositivity
variable {N : ℕ}
/-- Deletion expansion of `sumHessianVec`. -/
theorem sumHessianVec_eq_mul_erase_add (k : ℕ) (α : ℝ) (lam : Fin N → ℝ) (i : Fin N) :
    sumHessianVec (k + 1) α lam =
      lam i * sumHessianVecErase k α lam i + sumHessianVecErase (k + 1) α lam i := by
  simpa only [esymmVec_appendCoord, appendCoord_castSucc, esymmErase_appendCoord_castSucc] using
    esymmVec_eq_mul_erase_add k (appendCoord α lam) i.castSucc

private lemma sum_esymmErase (m : ℕ) (lam : Fin N → ℝ) :
    ∑ i : Fin N, esymmErase m lam i = ((N - m : ℕ) : ℝ) * esymmVec m lam := by
  by_cases hm : m + 1 ≤ N
  · have htr := trace_newtonTensor (k := m + 1) (Nat.succ_pos m) hm (Matrix.diagonal lam)
    rw [newtonTensor_diagonal] at htr
    have hcast : ((N - (m + 1) : ℕ) : ℝ) + 1 = ((N - m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N - (m + 1) + 1 = N - m)
    simpa [Matrix.trace, Matrix.diag, esymmVec_eq_elemSymmMatrix_diagonal, hcast] using htr
  · have hdiag : newtonTensor m (Matrix.diagonal lam) = 0 := newtonTensor_of_ge (by omega) _
    rw [newtonTensor_diagonal] at hdiag
    simp [fun i ↦ (by simpa using congrFun (congrFun hdiag i) i : esymmErase m lam i = 0),
      Nat.sub_eq_zero_of_le (by omega : N ≤ m)]

/-- Sum of single-deletion Sum Hessian invariants
$\sum_i \tilde{S}_{k-1}(\alpha; \lambda \mid i)$. -/
theorem sum_sumHessianVecErase {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (α : ℝ) (lam : Fin N → ℝ) :
    ∑ i : Fin N, sumHessianVecErase (k - 1) α lam i =
      ((N - k + 1 : ℕ) : ℝ) * sumHessianVec (k - 1) α lam +
        if k ≤ 1 then 0 else α * esymmVec (k - 2) lam := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp [sumHessianVecErase_zero, show (N : ℝ) = ((N - 1 + 1 : ℕ) : ℝ) by congr 1; omega]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hsub1 : k - 1 = (k - 2) + 1 := by omega
    have hsum : ∀ i : Fin N, sumHessianVecErase (k - 1) α lam i =
        esymmErase (k - 1) lam i + α * esymmErase (k - 2) lam i := fun i ↦ by
      rw [hsub1, sumHessianVecErase_succ, ← hsub1]
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_esymmErase]
    rw [hsub1, sumHessianVec_succ, ← hsub1, show ((N - (k - 1) : ℕ) : ℝ) =
      ((N - k + 1 : ℕ) : ℝ) by congr 1; omega,
      show ((N - (k - 2) : ℕ) : ℝ) = ((N - k + 1 : ℕ) : ℝ) + 1 by
        exact_mod_cast (by omega : N - (k - 2) = (N - k + 1) + 1)]; ring

/-- Euler identity for $\sum_i \lambda_i \tilde{S}_{k-1}(\alpha; \lambda \mid i)$. -/
theorem sum_mul_sumHessianVecErase {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (α : ℝ)
    (lam : Fin N → ℝ) : ∑ i : Fin N, lam i * sumHessianVecErase (k - 1) α lam i =
      (k : ℝ) * sumHessianVec k α lam - α * esymmVec (k - 1) lam := by
  have hmul_erase : ∀ r : ℕ, 1 ≤ r → r ≤ N →
      ∑ i : Fin N, lam i * esymmErase (r - 1) lam i = (r : ℝ) * esymmVec r lam := fun r hr1 hrN ↦ by
    have htr := trace_newtonTensor_mul_self hr1 hrN (Matrix.diagonal lam)
    rw [newtonTensor_diagonal, Matrix.diagonal_mul_diagonal] at htr
    simpa [Matrix.trace, Matrix.diag, mul_comm, esymmVec_eq_elemSymmMatrix_diagonal] using htr
  rcases eq_or_lt_of_le hk1 with rfl | hk2; · simp [sumHessianVecErase_zero, sumHessianVec_one]
  · have hsub1 : k - 1 = (k - 2) + 1 := by omega
    have hterm : ∀ i : Fin N, lam i * sumHessianVecErase (k - 1) α lam i =
        lam i * esymmErase (k - 1) lam i +
          α * (lam i * esymmErase ((k - 1) - 1) lam i) := fun i ↦ by
      rw [show (k - 1) - 1 = k - 2 by omega, hsub1, sumHessianVecErase_succ, ← hsub1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmul_erase k hk1 hkN, hmul_erase (k - 1) (by omega) (by omega),
      sumHessianVec, ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.cast_sub hk1, Nat.cast_one]; ring

/-- Positivity of deleted Sum Hessian invariants on $\tilde{\Gamma}_k(\alpha)$. -/
theorem sumHessianVecErase_pos_of_adm {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ} (hlam : IsSumHessianAdmVec k α lam) (i : Fin N) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < sumHessianVecErase (j - 1) α lam i := by
  intro j hj1 hjk; rw [← esymmErase_appendCoord_castSucc]
  have hstrict : IsStrictKAdmPV k (Matrix.diagonal (appendCoord α lam)) := by
    rw [← isStrictKAdmVec_iff_diagonal, ← isSumHessianAdmVec_iff_appendCoord hk1 hkN hα]; exact hlam
  exact esymmErase_pos_of_strict hk1 (by omega : k ≤ N + 1) hstrict i.castSucc j hj1 hjk

/-- Strict positive definiteness of $\tilde{T}_{k-1}(\alpha; A)$ on $\tilde{\Gamma}_k(\alpha)$. -/
theorem sumHessianTensor_posDef {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsSumHessianAdmMatrix k α A) :
    (sumHessianTensor k α A).PosDef := by
  have hpd := newtonTensor_posDef hk1 (by omega : k ≤ N + 1)
    ((isSumHessianAdmMatrix_iff_extendDiagMatrix hk1 hkN hα A).mp hA)
  rw [← submatrix_newtonTensor_extendDiagMatrix hk1 α A]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [submatrix_newtonTensor_extendDiagMatrix hk1 α A]
    exact sumHessianTensor_isHermitian k α hA.1.1
  · let y : Fin (N + 1) → ℝ := Fin.snoc x 0
    have hy_ne : y ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by simpa [y] using congrFun h0 i.castSucc)
    simpa [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fin.sum_univ_castSucc, y] using
      hpd.dotProduct_mulVec_pos hy_ne

/-- Newton–Maclaurin inequality on $\tilde{\Gamma}_k(\alpha)$. -/
theorem sumHessianVec_sq_ge_mul {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 < α) {lam : Fin N → ℝ} (hlam : IsSumHessianAdmVec k α lam) :
    sumHessianVec (k - 1) α lam * sumHessianVec (k + 1) α lam ≤ (sumHessianVec k α lam) ^ 2 := by
  have hpred_pos : 0 < sumHessianVec (k - 1) α lam := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2; · simp
    · exact ((isSumHessianAdmVec_iff_forall_pos hk1 hkN hα lam).mp hlam) (k - 1) (by omega)
        (by omega)
  by_cases hsucc : sumHessianVec (k + 1) α lam ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hpred_pos.le hsucc).trans (sq_nonneg _)
  · simpa only [esymmVec_appendCoord] using
      newton_esymm_sq_ge hk1 (by omega : k + 1 ≤ N + 1) (appendCoord α lam)
end IdentitiesAndPositivity

/-! ### 6. Concave Uniformly Elliptic Operator on `Bilin` and Comparison Principle -/
section EllipticOperatorAndComparison
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
local notation "E'" => EuclideanSpace ℝ (Fin (n + 2))
local notation "Bilin'" => (E' →L[ℝ] E' →L[ℝ] ℝ)
/-- Concave $1$-homogeneous Sum Hessian root operator on `Bilin`. -/
@[expose] def sumHessianRoot (k : ℕ) (α : ℝ) (B : Bilin) : ℝ :=
  (sumHessianMatrix k α (symMat B)) ^ ((1 : ℝ) / k)

theorem sumHessianRoot_def (k : ℕ) (α : ℝ) (B : Bilin) :
    sumHessianRoot k α B = (sumHessianMatrix k α (symMat B)) ^ ((1 : ℝ) / k) := rfl

/-- Open bounded sub-cone of $\tilde{\Gamma}_k(\alpha)$ in `Bilin`. -/
@[expose] def sumHessianSubCone (k : ℕ) (α c R : ℝ) : Set Bilin :=
  {B : Bilin | IsSumHessianAdmMatrix k α (symMat B) ∧ c < sumHessianRoot k α B ∧ ‖B‖ < R}

@[simp] theorem mem_sumHessianSubCone {k : ℕ} {α c R : ℝ} {B : Bilin} :
    B ∈ sumHessianSubCone (n := n) k α c R ↔
      IsSumHessianAdmMatrix k α (symMat B) ∧ c < sumHessianRoot k α B ∧ ‖B‖ < R := Iff.rfl

private def initProj : E' →L[ℝ] E where
  toFun x := WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.castSucc)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj i.castSucc).continuous)

private def appendZero (x : E) : E' := WithLp.toLp 2 (Fin.snoc x.ofLp 0)

private lemma norm_appendZero (x : E) : ‖appendZero x‖ = ‖x‖ := by
  have hsq : ‖appendZero x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [appendZero]
  nlinarith [norm_nonneg (appendZero x), norm_nonneg x]

private def lastRankOne : Bilin' :=
  (EuclideanSpace.proj (Fin.last (n + 1))).smulRight
    (EuclideanSpace.proj (Fin.last (n + 1)) : E' →L[ℝ] ℝ)

private def liftBilinLin : Bilin →L[ℝ] Bilin' :=
  ({ toFun := fun B ↦ ((B.comp initProj).flip.comp initProj).flip
     map_add' := fun _ _ ↦ by ext x y; rfl
     map_smul' := fun _ _ ↦ by ext x y; rfl } : Bilin →ₗ[ℝ] Bilin').toContinuousLinearMap

private def liftBilin (α : ℝ) (B : Bilin) : Bilin' := liftBilinLin B + α • lastRankOne

private lemma liftBilin_apply (α : ℝ) (B : Bilin) (x y : E') : liftBilin α B x y =
    B (initProj x) (initProj y) + α * (x (Fin.last (n + 1)) * y (Fin.last (n + 1))) := rfl

private lemma liftBilin_add_comb {a b : ℝ} (hab : a + b = 1) (α : ℝ) (B₁ B₂ : Bilin) :
    liftBilin α (a • B₁ + b • B₂) = a • liftBilin α B₁ + b • liftBilin α B₂ := by
  ext x y; simp only [liftBilin_apply, add_apply, smul_apply, smul_eq_mul]
  linarith [show α * (x (Fin.last (n + 1)) * y (Fin.last (n + 1))) =
    (a + b) * (α * (x (Fin.last (n + 1)) * y (Fin.last (n + 1)))) by rw [hab, one_mul]]

private lemma symMat_liftBilin (α : ℝ) (B : Bilin) :
    symMat (liftBilin α B) = extendDiagMatrix α (symMat B) := by
  have hc : ∀ i : Fin (n + 1), initProj (n := n) (EuclideanSpace.single i.castSucc 1) =
      EuclideanSpace.single i 1 := fun i ↦ by ext j; simp [initProj, Fin.castSucc_inj]
  have hl : initProj (n := n) (EuclideanSpace.single (Fin.last (n + 1)) 1) = 0 := by
    ext j; simp [initProj, Fin.castSucc_ne_last]
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp only [symMat_apply, liftBilin_apply, hl, hc, map_zero, zero_apply, PiLp.ofLp_single,
      Pi.single_apply, extendDiagMatrix_last_last, extendDiagMatrix_last_castSucc,
      extendDiagMatrix_castSucc_last, extendDiagMatrix_castSucc_castSucc,
      (Fin.castSucc_ne_last _).symm, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
  · ring

private lemma liftBilin_mem_kHessianCone {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {α : ℝ} (hα : 0 < α) {B : Bilin} (hB : IsSumHessianAdmMatrix k α (symMat B)) :
    liftBilin α B ∈ kHessianCone (n := n + 1) k := by
  rwa [mem_kHessianCone, symMat_liftBilin, ← isSumHessianAdmMatrix_iff_extendDiagMatrix hk1 hkN hα]

private lemma sumHessianRoot_eq_kHessianRoot_lift (k : ℕ) (α : ℝ) (B : Bilin) :
    sumHessianRoot k α B = kHessianRoot (n := n + 1) k (liftBilin α B) := by
  rw [sumHessianRoot_def, kHessianRoot_apply, symMat_liftBilin, elemSymmMatrix_extendDiagMatrix]

private lemma norm_liftBilin_le {α : ℝ} (hα : 0 < α) (B : Bilin) : ‖liftBilin α B‖ ≤ ‖B‖ + α := by
  have hpi : ∀ x : E', ‖initProj x‖ ≤ ‖x‖ := fun x ↦ by
    have hsq : ‖initProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [initProj, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_mk',
        PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x (Fin.last (n + 1)))]
    nlinarith [norm_nonneg (initProj x), norm_nonneg x]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg B]) fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [liftBilin_apply, Real.norm_eq_abs]
  have hB : |B (initProj x) (initProj y)| ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm₂ B (initProj x) (initProj y)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hpi x) (norm_nonneg B)) (hpi y) (norm_nonneg _)
        (by positivity))
  have hlast : |α * (x (Fin.last (n + 1)) * y (Fin.last (n + 1)))| ≤ α * ‖x‖ * ‖y‖ := by
    rw [abs_mul, abs_of_pos hα, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by simpa using PiLp.norm_apply_le x _)
      (by simpa using PiLp.norm_apply_le y _) (abs_nonneg _) (norm_nonneg _)) hα.le
  exact (abs_add_le _ _).trans (by linarith)

theorem isOpen_sumHessianSubCone (k : ℕ) (α c R : ℝ) :
    IsOpen (sumHessianSubCone (n := n) k α c R) := by
  have hcont_m : Continuous (fun B : Bilin ↦ sumHessianMatrix k α (symMat B)) := by
    by_cases hk0 : k = 0; · subst hk0; simp [sumHessianMatrix_zero, continuous_const]
    · simp only [sumHessianMatrix, hk0, ↓reduceIte]
      exact (contDiff_elemSymmMatrix_symMat k).continuous.add
        (continuous_const.mul (contDiff_elemSymmMatrix_symMat (k - 1)).continuous)
  have heq : sumHessianSubCone (n := n) k α c R =
      ((⋂ j ∈ Finset.Icc 1 (k - 1),
          (fun B : Bilin ↦ elemSymmMatrix j (symMat B)) ⁻¹' Ioi 0) ∩
        ((fun B : Bilin ↦ sumHessianMatrix k α (symMat B)) ⁻¹' Ioi 0)) ∩
      (((sumHessianRoot k α) ⁻¹' Ioi c) ∩ Metric.ball (0 : Bilin) R) := by
    ext B; simp only [mem_sumHessianSubCone, IsSumHessianAdmMatrix, pv_isStrictKAdm_iff,
      symMat_isHermitian, true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Icc,
      Set.mem_preimage, Set.mem_Ioi, Metric.mem_ball, dist_zero_right]; tauto
  rw [heq]; refine IsOpen.inter (IsOpen.inter (isOpen_biInter_finset fun j _ ↦ isOpen_Ioi.preimage
    (contDiff_elemSymmMatrix_symMat j).continuous) (isOpen_Ioi.preimage hcont_m)) ?_
  exact (isOpen_Ioi.preimage ((Real.continuous_rpow_const (by positivity)).comp hcont_m)).inter
    isOpen_ball

private lemma convex_comb_lt {a b x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < y) (hz : x < z) : x < a * y + b * z := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · rw [show b = 1 by linarith]; linarith
  · rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [show a = 1 by linarith]; linarith
    · calc x = a * x + b * x := by rw [← add_mul, hab, one_mul]
        _ < a * y + b * z := add_lt_add (mul_lt_mul_of_pos_left hx ha_pos)
            (mul_lt_mul_of_pos_left hz hb_pos)

theorem convex_sumHessianSubCone {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {α : ℝ} (hα : 0 < α) (c R : ℝ) : Convex ℝ (sumHessianSubCone (n := n) k α c R) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab
  have hc1 := liftBilin_mem_kHessianCone hk1 hkN hα hB₁.1
  have hc2 := liftBilin_mem_kHessianCone hk1 hkN hα hB₂.1
  refine ⟨?_, ?_, ?_⟩
  · rw [isSumHessianAdmMatrix_iff_extendDiagMatrix hk1 hkN hα, ← symMat_liftBilin,
      liftBilin_add_comb hab]; exact convex_kHessianCone (n := n + 1) (by omega) hc1 hc2 ha hb hab
  · rw [sumHessianRoot_eq_kHessianRoot_lift, liftBilin_add_comb hab]
    have hconc := (concaveOn_kHessianRoot (n := n + 1) hk1 (by omega)).2 hc1 hc2 ha hb hab
    simp only [smul_eq_mul, ← sumHessianRoot_eq_kHessianRoot_lift] at hconc
    exact (convex_comb_lt ha hb hab hB₁.2.1 hB₂.2.1).trans_le hconc
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [convex_comb_lt ha hb hab (neg_lt_neg hB₁.2.2) (neg_lt_neg hB₂.2.2)]

private lemma differentiableAt_kHessianRoot_lift {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {α : ℝ} (hα : 0 < α) {B : Bilin} (hB : IsSumHessianAdmMatrix k α (symMat B)) :
    DifferentiableAt ℝ (kHessianRoot (n := n + 1) k) (liftBilin α B) :=
  ((contDiffOn_kHessianRoot (n := n + 1) hk1).contDiffAt ((isOpen_kHessianCone (n := n + 1)
    k).mem_nhds (liftBilin_mem_kHessianCone hk1 hkN hα hB))).differentiableAt (by simp)

theorem differentiableOn_sumHessianRoot {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {α : ℝ} (hα : 0 < α) (c R : ℝ) :
    DifferentiableOn ℝ (sumHessianRoot (n := n) k α) (sumHessianSubCone k α c R) := by
  intro B hB; rw [show (sumHessianRoot (n := n) k α) = (kHessianRoot (n := n + 1) k) ∘ (liftBilin α)
    from funext fun M ↦ sumHessianRoot_eq_kHessianRoot_lift k α M]
  exact ((differentiableAt_kHessianRoot_lift hk1 hkN hα hB.1).comp B
    (liftBilinLin.differentiableAt.add (differentiableAt_const _))).differentiableWithinAt

theorem concaveOn_sumHessianRoot {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {α : ℝ} (hα : 0 < α) (c R : ℝ) :
    ConcaveOn ℝ (sumHessianSubCone (n := n) k α c R) (sumHessianRoot k α) := by
  refine ⟨convex_sumHessianSubCone hk1 hkN hα c R, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, sumHessianRoot_eq_kHessianRoot_lift, liftBilin_add_comb hab]
  exact (concaveOn_kHessianRoot (n := n + 1) hk1 (by omega)).2
    (liftBilin_mem_kHessianCone hk1 hkN hα hB₁.1)
    (liftBilin_mem_kHessianCone hk1 hkN hα hB₂.1) ha hb hab

/-- **Uniform ellipticity of `sumHessianRoot k α` on `sumHessianSubCone k α c R`**. -/
theorem exists_sumHessianSubCone_uniformElliptic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {α c R : ℝ} (hα : 0 < α) (hc : 0 < c) (hR : 0 < R) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      ∀ B ∈ sumHessianSubCone (n := n) k α c R,
        (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (gradMat (sumHessianRoot k α) B).toQuadraticForm' ξ) ∧
        (∀ η ξ : E, |η ⬝ᵥ (gradMat (sumHessianRoot k α) B *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) := by
  obtain ⟨lam, Lam, hlam, hLam, hUE⟩ := exists_kHessianSubCone_uniformElliptic
    (n := n + 1) hk1 (by omega : k ≤ n + 2) hc (by linarith : 0 < R + α)
  refine ⟨lam, Lam, hlam, hLam, fun B hB ↦ ?_⟩
  have hB_lift : liftBilin α B ∈ kHessianSubCone (n := n + 1) k c (R + α) :=
    ⟨liftBilin_mem_kHessianCone hk1 hkN hα hB.1,
      by rw [← sumHessianRoot_eq_kHessianRoot_lift]; exact hB.2.1,
      (norm_liftBilin_le hα B).trans_lt (by linarith [hB.2.2])⟩
  have hgrad : gradMat (sumHessianRoot k α) B = (gradMat (kHessianRoot (n := n + 1) k)
      (liftBilin α B)).submatrix Fin.castSucc Fin.castSucc := by
    ext i j; rw [gradMat_apply, Matrix.submatrix_apply, gradMat_apply]
    have hfd_lift : HasFDerivAt (liftBilin (n := n) α) liftBilinLin B :=
      (liftBilinLin.hasFDerivAt (x := B)).add_const (α • lastRankOne)
    rw [show (sumHessianRoot (n := n) k α) = (kHessianRoot (n := n + 1) k) ∘ (liftBilin α) from
      funext fun M ↦ sumHessianRoot_eq_kHessianRoot_lift k α M,
      ((differentiableAt_kHessianRoot_lift hk1 hkN hα hB.1).hasFDerivAt.comp B hfd_lift).fderiv,
      ContinuousLinearMap.comp_apply]
    have hbas : liftBilinLin (basisBilin i j) = basisBilin i.castSucc j.castSucc := by
      ext x y; change basisBilin i j (initProj x) (initProj y) = _
      rw [basisBilin_apply, basisBilin_apply]; rfl
    rw [hbas]
  have hdot : ∀ u v : E, u.ofLp ⬝ᵥ (gradMat (sumHessianRoot k α) B *ᵥ v.ofLp) =
      (appendZero u).ofLp ⬝ᵥ (gradMat (kHessianRoot (n := n + 1) k) (liftBilin α B) *ᵥ
        (appendZero v).ofLp) := fun u v ↦ by
    simp only [hgrad, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, appendZero,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, zero_mul, add_zero]
  obtain ⟨hlow, hup⟩ := hUE (liftBilin α B) hB_lift
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, hdot ξ ξ, ← norm_appendZero ξ]
    simpa only [Matrix.toQuadraticForm'_apply] using hlow (appendZero ξ)
  · rw [hdot η ξ, ← norm_appendZero η, ← norm_appendZero ξ]
    exact hup (appendZero η) (appendZero ξ)
end EllipticOperatorAndComparison

/-! ### 7. Comparison Principle and Non-Vacuity Witnesses -/
section ComparisonAndWitnesses
private lemma posSemidef_neg_hessianMatrix_of_isLocalMax_gen {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {D : Set (EuclideanSpace ℝ (Fin N))}
    (hD : IsOpen D) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hmax : IsLocalMax φ x₀) : (-euclidHessian φ x₀).PosSemidef := by
  have hφ_at := hφ.contDiffAt (hD.mem_nhds hx₀); have hsym := pv_hessian_isHerm hD hφ hx₀
  have hsym_ij : ∀ i j : Fin N, euclidHessian φ x₀ j i = euclidHessian φ x₀ i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hsym i) j
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hsym], fun w ↦ ?_⟩
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
  let ξ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 w
  have hle0 := TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax
    (Filter.eventually_of_mem (hD.mem_nhds hx₀) fun _ hy ↦
      (hφ.contDiffAt (hD.mem_nhds hy)).differentiableAt two_ne_zero) hmax ξ
  have hexpand : ξ = ∑ j : Fin N, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [ξ, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hdiff_fd : DifferentiableAt ℝ (_root_.fderiv ℝ φ) x₀ :=
    (hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : ∀ i j : Fin N, _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      euclidHessian φ x₀ i j := fun i j ↦ by
    rw [euclidHessian_apply, (hdiff_fd.hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j 1) x₀)).fderiv]; simp
  have hquad : _root_.fderiv ℝ (_root_.fderiv ℝ φ) x₀ ξ ξ = w ⬝ᵥ (euclidHessian φ x₀ *ᵥ w) := by
    conv_lhs => rw [hexpand]; simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hclm]
    simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym_ij]; ring
  linarith [hquad]

/-- **Comparison principle for the Sum Hessian operator** on bounded open `U ⊆ ℝ^N`. -/
theorem le_of_sumHessianMatrix_ge {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {α : ℝ} (hα : 0 ≤ α) {U : Set (EuclideanSpace ℝ (Fin N))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u U) (hu_cont : ContinuousOn u (closure U))
    (hv_c2 : ContDiffOn ℝ 2 v U) (hv_cont : ContinuousOn v (closure U))
    (hu_adm : ∀ x ∈ U, IsSumHessianAdmMatrix k α (euclidHessian u x))
    (hop : ∀ x ∈ U,
      sumHessianMatrix k α (euclidHessian v x) ≤ sumHessianMatrix k α (euclidHessian u x))
    (hbdry : ∀ x ∈ frontier U, u x ≤ v x) : ∀ x ∈ closure U, u x ≤ v x := by
  have hcl_cpt := Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  obtain ⟨R, hR_sub⟩ := hUb.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  set R' : ℝ := max R 1; have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm_le : ∀ x ∈ closure U, ‖x‖ ≤ R' := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR_sub hx)).trans (le_max_left R 1)
  intro x₀ hx₀; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / R' ^ 2; have hδ : 0 < δ := div_pos hε (sq_pos_of_pos hR'_pos)
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ δ * ((1 / 2 : ℝ) * ‖y‖ ^ 2) - (δ / 2) * R' ^ 2
  have hq_c2 : ContDiff ℝ 2 q := (contDiff_const.mul (contDiff_const.mul
    ((contDiff_norm_sq ℝ).of_le (by norm_cast)))).sub contDiff_const
  obtain ⟨xStar, hxStar_cl, hmax⟩ := hcl_cpt.exists_isMaxOn ⟨x₀, hx₀⟩
    ((hu_cont.add hq_c2.continuous.continuousOn).sub hv_cont)
  have hmax_le0 : (u xStar + q xStar) - v xStar ≤ 0 := by
    by_cases hxStar_U : xStar ∈ U
    · exfalso
      have hpsd := posSemidef_neg_hessianMatrix_of_isLocalMax_gen hUo hxStar_U
        ((hu_c2.add hq_c2.contDiffOn).sub hv_c2)
        (Filter.mem_of_superset (hUo.mem_nhds hxStar_U) fun y hy ↦ hmax (subset_closure hy))
      have hq_hess : euclidHessian q xStar = δ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        rw [show q = fun y ↦ δ * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + (-((δ / 2) * R' ^ 2)) from
          funext fun y ↦ sub_eq_add_neg _ _, euclidHessian_add_const,
          euclidHessian_const_mul_half_norm_sq]
      set P : Matrix (Fin N) (Fin N) ℝ := euclidHessian v xStar - (euclidHessian u xStar + δ • 1)
      have hP_psd : P.PosSemidef := by
        rwa [euclidHessian_sub hUo hxStar_U (hu_c2.add hq_c2.contDiffOn) hv_c2,
          pv_hessian_add hUo hu_c2 hq_c2.contDiffOn hxStar_U, hq_hess, neg_sub] at hpsd
      have hExt_u : IsKAdmissibleMatrix k (extendDiagMatrix α (euclidHessian u xStar)) := by
        have huA := hu_adm xStar hxStar_U
        refine (isKAdmissibleMatrix_iff k _).mpr ⟨extendDiagMatrix_isHermitian α huA.1.1,
          fun m hm1 hmk ↦ ?_⟩
        rw [elemSymmMatrix_extendDiagMatrix]
        rcases eq_or_lt_of_le hmk with rfl | hlt; · exact huA.2.le
        · rw [sumHessianMatrix, ite_eq_right_iff.mpr (fun h ↦ by omega)]
          have h2 : 0 < elemSymmMatrix (m - 1) (euclidHessian u xStar) := by
            rcases eq_or_lt_of_le hm1 with rfl | hm2; · simp
            · exact huA.1.2 (m - 1) (by omega) (by omega)
          nlinarith [huA.1.2 m hm1 (by omega)]
      have hδP_psd : (δ • (1 : Matrix (Fin N) (Fin N) ℝ) + P).PosSemidef :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by simp [Matrix.IsHermitian], fun x ↦ by
          simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
            smul_eq_mul]
          exact mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)⟩).add hP_psd
      have hExt_δP_psd : (extendDiagMatrix (0 : ℝ) (δ • 1 + P)).PosSemidef :=
        Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨extendDiagMatrix_isHermitian 0
          hδP_psd.isHermitian, fun y ↦ by simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc]
            using hδP_psd.dotProduct_mulVec_nonneg (y ∘ Fin.castSucc)⟩
      have hdecomp : extendDiagMatrix α (euclidHessian v xStar) =
          extendDiagMatrix α (euclidHessian u xStar) + extendDiagMatrix 0 (δ • 1 + P) := by
        rw [← extendDiagMatrix_add, add_zero]; congr 1; dsimp only [P]; abel
      have hadd := elemSymmMatrix_add_ge_of_isKAdmissible hk1 (by omega : k ≤ N + 1)
        hExt_u (Matrix.PosSemidef.isKAdmissibleMatrix hExt_δP_psd)
      rw [← hdecomp, elemSymmMatrix_extendDiagMatrix, elemSymmMatrix_extendDiagMatrix,
        elemSymmMatrix_extendDiagMatrix] at hadd
      have hδ_pos : 0 < sumHessianMatrix k 0 (δ • (1 : Matrix (Fin N) (Fin N) ℝ) + P) := by
        rw [sumHessianMatrix, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul, add_zero]
        have hP_adm : IsKAdmissibleMatrix k P := Matrix.PosSemidef.isKAdmissibleMatrix hP_psd
        have hge := elemSymmMatrix_add_ge_of_isKAdmissible hk1 hkN
          ((isKAdmissibleMatrix_one_matrix k).smulPV hδ.le) hP_adm
        have hP_nn := ((isKAdmissibleMatrix_iff k P).mp hP_adm).2 k hk1 le_rfl
        have hδ_val : 0 < elemSymmMatrix k (δ • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
          rw [pvElemSymm_smul, elemSymmMatrix_one_matrix]
          exact mul_pos (pow_pos hδ k) (Nat.cast_pos.mpr (Nat.choose_pos hkN))
        linarith
      exact not_lt_of_ge (hop xStar hxStar_U) (lt_of_lt_of_le (lt_add_of_pos_right _ hδ_pos) hadd)
    · have hn : ‖xStar‖ ^ 2 ≤ R' ^ 2 := sq_le_sq'
        (by linarith [norm_nonneg xStar, hnorm_le xStar hxStar_cl]) (hnorm_le xStar hxStar_cl)
      have hq_nonpos : q xStar ≤ 0 := by simp only [q]; nlinarith
      linarith [hbdry xStar ⟨hxStar_cl, by rwa [hUo.interior_eq]⟩]
  have hle : (u x₀ + q x₀) - v x₀ ≤ 0 := (hmax hx₀).trans hmax_le0
  have hsq : (δ / 2) * R' ^ 2 = ε / 2 := by dsimp only [δ]; field_simp [hR'_pos.ne']
  have hq0_ge : -(ε / 2) ≤ q x₀ := by simp only [q]; nlinarith [sq_nonneg ‖x₀‖]
  linarith [hε]

/-- Non-vacuity witness: `1 ∈ Γ̃_k(α)` for `1 ≤ k ≤ N`, `α ≥ 0`. -/
theorem isSumHessianAdmMatrix_one {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {α : ℝ} (hα : 0 ≤ α) :
    IsSumHessianAdmMatrix k α (1 : Matrix (Fin N) (Fin N) ℝ) :=
  IsStrictKAdmPV.isSumHessianAdmMatrix hk1 hα (pv_isStrictKAdm_one hkN)

/-- Non-vacuity counterexample: `-(c • 1)` fails `IsSumHessianAdmMatrix k α` when `α < c * N`. -/
theorem not_isSumHessianAdmMatrix_neg_smul_one {N k : ℕ} (hk1 : 1 ≤ k) (hN : 1 ≤ N)
    {α c : ℝ} (hc : 0 < c) (hαc : α < c * N) :
    ¬ IsSumHessianAdmMatrix k α (-(c • (1 : Matrix (Fin N) (Fin N) ℝ))) := by
  intro h; rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hpos := h.2; rw [sumHessianMatrix_one hN, Matrix.trace_neg, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at hpos; linarith
  · have h1 := h.1.2 1 le_rfl (by omega)
    rw [elemSymmMatrix_one hN, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] at h1
    linarith [mul_pos hc (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
end ComparisonAndWitnesses
end PaperLib.PDE
