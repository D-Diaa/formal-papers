/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GOETridiagonal
public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.MinorLaw
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Eigenvalue Bridges, $\lambda_1^*$ Stability, and Rayleigh Bounds for Real Symmetric Matrices

Establishes the spectral bridges and $\lambda_1^*$ perturbation theory complementing
`PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.MinorLaw`:

1. **Real/complex `eigenvalues₀` bridges and block conjugation invariance**:
   `ProbabilityTheory.coe_eigenvalues₀_unscaledGoeMatrix`,
   `ProbabilityTheory.eigenvalues₀_submatrix_equiv`,
   `ProbabilityTheory.eigenvalues₀_fromBlocks_unscaledGoeMinor`, and
   `ProbabilityTheory.eigenvalues₀_conj_orthogonal_fromBlocks`.
2. **Norm-eigenvalue functional $\lambda_1^*$, Hoffman--Wielandt Lipschitz stability, and Rayleigh
   characterizations**: `ProbabilityTheory.realSymMaxStar` (`√((λ₁(A)² + Tr(A²)) / 2)`), its exact
   rank-one positive-semidefinite evaluation `ProbabilityTheory.realSymMaxStar_smul_vecMulVec`, its
   `1`-Lipschitz Frobenius perturbation bound `ProbabilityTheory.abs_realSymMaxStar_sub_le` via
   `Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq`, submatrix Frobenius
   monotonicity `ProbabilityTheory.trace_sq_submatrix_le`, and the Rayleigh quotient
   characterizations `ProbabilityTheory.eigenvalues₀_zero_gt_iff_exists_rayleigh` and
   `ProbabilityTheory.eigenvalues₀_zero_ge_iff_exists_rayleigh`.

## Main declarations

* `ProbabilityTheory.coe_eigenvalues₀_unscaledGoeMatrix`,
  `ProbabilityTheory.eigenvalues₀_submatrix_equiv`,
  `ProbabilityTheory.eigenvalues₀_fromBlocks_unscaledGoeMinor`,
  `ProbabilityTheory.eigenvalues₀_conj_orthogonal_fromBlocks`.
* `ProbabilityTheory.realSymMaxStar`, `ProbabilityTheory.realSymMaxStar_def`,
  `ProbabilityTheory.realSymMaxStar_nonneg`, `ProbabilityTheory.realSymMaxStar_sq`,
  `ProbabilityTheory.realSymMaxStar_congr`, `ProbabilityTheory.realSymMaxStar_conj_orthogonal`,
  `ProbabilityTheory.realSymMaxStar_submatrix_equiv`,
  `ProbabilityTheory.abs_eigenvalues₀_zero_le_realSymMaxStar`,
  `ProbabilityTheory.eigenvalues₀_le_realSymMaxStar`,
  `ProbabilityTheory.realSymMaxStar_le_sqrt_trace_sq`,
  `ProbabilityTheory.sqrt_trace_sq_le_sqrt_two_mul_realSymMaxStar`,
  `ProbabilityTheory.abs_eigenvalues₀_le_sqrt_two_mul_realSymMaxStar`,
  `ProbabilityTheory.realSymMaxStar_eq_of_posSemidef_rank_le_one`,
  `ProbabilityTheory.realSymMaxStar_smul_vecMulVec`,
  `ProbabilityTheory.abs_realSymMaxStar_sub_le`,
  `ProbabilityTheory.trace_sq_submatrix_le`,
  `ProbabilityTheory.abs_realSymMaxStar_submatrix_sub_le`,
  `ProbabilityTheory.eigenvalues₀_zero_gt_iff_exists_rayleigh`,
  `ProbabilityTheory.eigenvalues₀_zero_ge_iff_exists_rayleigh`.
-/

public section

noncomputable section

open Filter Function Matrix ProbabilityTheory Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace ProbabilityTheory

/-! ### Section 1: Real and Complex `eigenvalues₀` Bridges and Block Invariance -/

private lemma real_eigenvalues₀_eq_of_charpoly_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcp : A.charpoly = B.charpoly) :
    ∀ k : Fin (Fintype.card ι),
      hA.eigenvalues₀ k = hB.eigenvalues₀ (k.cast (by
        have hlen := congrArg List.length
          ((hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans (by rw [hcp])).trans
            hB.sort_roots_charpoly_eq_eigenvalues₀)
        simpa using hlen)) := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  intro k
  have hk_len : k.val < (List.ofFn hB.eigenvalues₀).length := by
    simp [← hlist]
  have hget : (List.ofFn hA.eigenvalues₀)[k.val]'(by simp) =
      (List.ofFn hB.eigenvalues₀)[k.val]'hk_len := by
    simp only [hlist]
  rw [List.getElem_ofFn, List.getElem_ofFn] at hget
  exact hget.trans (congrArg hB.eigenvalues₀ (Fin.ext rfl))

/-- Casting a real symmetric `m × m` matrix to `ℂ` preserves its decreasingly ordered
eigenvalues `eigenvalues₀`. -/
theorem coe_eigenvalues₀_unscaledGoeMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsHermitian) (hAC : (A.map Complex.ofReal).IsHermitian) :
    hAC.eigenvalues₀ = hA.eigenvalues₀ := by
  have hcp : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    simpa [Complex.coe_algebraMap] using Matrix.charpoly_map A (algebraMap ℝ ℂ)
  have hroots : (A.map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map fun k ↦ (hA.eigenvalues₀ k : ℂ) := by
    rw [hcp, hA.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RCLike.ofReal_real_eq_id,
      id_eq, Complex.coe_algebraMap]
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have heq : Finset.univ.val.map hA.eigenvalues = Finset.univ.val.map hA.eigenvalues₀ := by
        simpa [RCLike.ofReal_real_eq_id] using
          hA.roots_charpoly_eq_eigenvalues.symm.trans hA.roots_charpoly_eq_eigenvalues₀
      calc Finset.univ.val.map (fun k ↦ (hA.eigenvalues k : ℂ))
          = (Finset.univ.val.map hA.eigenvalues).map Complex.ofReal := by
              rw [Multiset.map_map]; rfl
        _ = (Finset.univ.val.map hA.eigenvalues₀).map Complex.ofReal := by rw [heq]
        _ = Finset.univ.val.map (fun k ↦ (hA.eigenvalues₀ k : ℂ)) := by
              rw [Multiset.map_map]; rfl
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _
  have hms : Finset.univ.val.map hAC.eigenvalues₀ = Finset.univ.val.map hA.eigenvalues₀ := by
    have h1 := hAC.roots_charpoly_eq_eigenvalues₀
    rw [hroots] at h1
    have h2 : (Finset.univ.val.map hAC.eigenvalues₀).map Complex.ofReal =
        (Finset.univ.val.map hA.eigenvalues₀).map Complex.ofReal := by
      simpa [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1.symm
    exact Multiset.map_injective Complex.ofReal_injective h2
  have hsort (f : Fin (Fintype.card (Fin m)) → ℝ) (hf : Antitone f) :
      (Finset.univ.val.map f).sort (· ≥ ·) = List.ofFn f := by
    rw [Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hf.sortedGE_ofFn
  exact List.ofFn_inj.mp ((hsort hAC.eigenvalues₀ hAC.eigenvalues₀_antitone).symm.trans
    ((congrArg (fun s : Multiset ℝ ↦ s.sort (· ≥ ·)) hms).trans
      (hsort hA.eigenvalues₀ hA.eigenvalues₀_antitone)))

/-- Reindexing a real symmetric `m × m` matrix by a permutation `e : Fin m ≃ Fin m` preserves
`eigenvalues₀`. -/
theorem eigenvalues₀_submatrix_equiv {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (e : Fin m ≃ Fin m) :
    (hA.submatrix e).eigenvalues₀ = hA.eigenvalues₀ := by
  have hchar : (A.submatrix e e).charpoly = A.charpoly := by
    rw [show A.submatrix e e = Matrix.reindex e.symm e.symm A from rfl, Matrix.charpoly_reindex]
  funext k
  exact real_eigenvalues₀_eq_of_charpoly_eq (hA.submatrix e) hA hchar k

/-- The block decomposition `(unscaledGoeMinor (α \ γ) g, unscaledGoeOffDiag (α \ γ) γ g; ·,
unscaledGoeMinor γ g)` has the exact same decreasingly ordered eigenvalues as
`unscaledGoeMinor α g`. -/
theorem eigenvalues₀_fromBlocks_unscaledGoeMinor {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α)
    (g : Fin n × Fin n → ℝ) :
    let hFrom := isHermitian_fromBlocks_symm (isHermitian_unscaledGoeMinor (α \ γ) g)
      (unscaledGoeOffDiag (α \ γ) γ g) (isHermitian_unscaledGoeMinor γ g)
    ∀ k : Fin (Fintype.card (Fin (α \ γ).card ⊕ Fin γ.card)),
      hFrom.eigenvalues₀ k =
        (isHermitian_unscaledGoeMinor α g).eigenvalues₀
          (k.cast (by simp [Fintype.card_sum, Finset.card_sdiff_add_card_eq_card hγ])) := by
  intro hFrom k
  have hchar : (Matrix.fromBlocks (unscaledGoeMinor (α \ γ) g) (unscaledGoeOffDiag (α \ γ) γ g)
      (unscaledGoeOffDiag (α \ γ) γ g)ᵀ (unscaledGoeMinor γ g)).charpoly =
      (unscaledGoeMinor α g).charpoly := by
    rw [← unscaledGoeMinor_submatrix_blockEquiv hγ g,
      show (unscaledGoeMinor α g).submatrix (minorBlockEquiv hγ) (minorBlockEquiv hγ) =
        Matrix.reindex (minorBlockEquiv hγ).symm (minorBlockEquiv hγ).symm (unscaledGoeMinor α g)
        from rfl,
      Matrix.charpoly_reindex]
  exact real_eigenvalues₀_eq_of_charpoly_eq hFrom (isHermitian_unscaledGoeMinor α g) hchar k

/-- Simultaneous orthogonal block conjugation
`diag(Q₁, Q₂) * fromBlocks A V Vᵀ B * diag(Q₁ᵀ, Q₂ᵀ)` yields
`fromBlocks (Q₁ * A * Q₁ᵀ) (Q₁ * V * Q₂ᵀ) (Q₁ * V * Q₂ᵀ)ᵀ (Q₂ * B * Q₂ᵀ)` and preserves
`eigenvalues₀`. -/
theorem eigenvalues₀_conj_orthogonal_fromBlocks {k l : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin l) (Fin l) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (V : Matrix (Fin k) (Fin l) ℝ)
    (Q₁ : Matrix.orthogonalGroup (Fin k) ℝ) (Q₂ : Matrix.orthogonalGroup (Fin l) ℝ) :
    let hL := isHermitian_fromBlocks_symm (isHermitian_conj_orthogonal (Q := Q₁.1) hA)
      (Q₁.1 * V * Q₂.1ᵀ) (isHermitian_conj_orthogonal (Q := Q₂.1) hB)
    let hR := isHermitian_fromBlocks_symm hA V hB
    Matrix.fromBlocks Q₁.1 0 0 Q₂.1 * Matrix.fromBlocks A V Vᵀ B *
        (Matrix.fromBlocks Q₁.1 0 0 Q₂.1)ᵀ =
      Matrix.fromBlocks (Q₁.1 * A * Q₁.1ᵀ) (Q₁.1 * V * Q₂.1ᵀ)
        (Q₁.1 * V * Q₂.1ᵀ)ᵀ (Q₂.1 * B * Q₂.1ᵀ) ∧
    hL.eigenvalues₀ = hR.eigenvalues₀ := by
  have hQ₁t : Q₁.1ᵀ * Q₁.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp Q₁.2)
  have hQ₂t : Q₂.1ᵀ * Q₂.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp Q₂.2)
  have hmul :
      Matrix.fromBlocks Q₁.1 0 0 Q₂.1 * Matrix.fromBlocks A V Vᵀ B *
          (Matrix.fromBlocks Q₁.1 0 0 Q₂.1)ᵀ =
        Matrix.fromBlocks (Q₁.1 * A * Q₁.1ᵀ) (Q₁.1 * V * Q₂.1ᵀ)
          (Q₁.1 * V * Q₂.1ᵀ)ᵀ (Q₂.1 * B * Q₂.1ᵀ) := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨hmul, ?_⟩
  have hQtQ : (Matrix.fromBlocks Q₁.1 0 0 Q₂.1)ᵀ * Matrix.fromBlocks Q₁.1 0 0 Q₂.1 = 1 := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    simp [hQ₁t, hQ₂t, ← Matrix.fromBlocks_one]
  have hchar :
      (Matrix.fromBlocks (Q₁.1 * A * Q₁.1ᵀ) (Q₁.1 * V * Q₂.1ᵀ)
          (Q₁.1 * V * Q₂.1ᵀ)ᵀ (Q₂.1 * B * Q₂.1ᵀ)).charpoly =
        (Matrix.fromBlocks A V Vᵀ B).charpoly := by
    rw [← hmul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  funext i
  exact real_eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_fromBlocks_symm (isHermitian_conj_orthogonal (Q := Q₁.1) hA) (Q₁.1 * V * Q₂.1ᵀ)
      (isHermitian_conj_orthogonal (Q := Q₂.1) hB))
    (isHermitian_fromBlocks_symm hA V hB) hchar i

/-! ### Section 2: Norm-Eigenvalue Functional `λ₁^*`, Hoffman--Wielandt, and Rayleigh Quotient -/

private lemma trace_sq_realSym_eq_sum_entries {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ p : Fin m × Fin m, A p.1 p.2 ^ 2 := by
  rw [sq, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := congr_fun (congr_fun hA j) i
  simp only [Matrix.conjTranspose_apply, star_trivial] at hj
  rw [hj, sq]

private lemma frobenius_norm_sq_eq_trace_sq_realSym {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = (A ^ 2).trace := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow]
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc Real.sqrt (∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) ^ 2
      = ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := Real.sq_sqrt hnn
    _ = (A ^ 2).trace :=
      ((trace_sq_realSym_eq_sum_entries hA).trans (Fintype.sum_prod_type _)).symm

private lemma trace_sq_eq_sum_eigenvalues₀_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ k : Fin (Fintype.card (Fin m)), (hA.eigenvalues₀ k) ^ 2 := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary.1
  have hUtU : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hA.spectral_theorem
  have htr : (A ^ 2).trace = ∑ i : Fin m, (hA.eigenvalues i) ^ 2 := by
    rw [sq]
    conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal hA.eigenvalues * Uᵀ *
            (U * Matrix.diagonal hA.eigenvalues * Uᵀ)).trace
        = (U * Matrix.diagonal hA.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal hA.eigenvalues * Uᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues * Uᵀ).trace := by
          rw [hUtU, Matrix.mul_one]
      _ = (Uᵀ * (U * Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * U) * Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues).trace := by
          rw [hUtU, one_mul]
      _ = ∑ i : Fin m, (hA.eigenvalues i) ^ 2 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ (sq (hA.eigenvalues i)).symm
  rw [htr]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ by
    simp [Matrix.IsHermitian.eigenvalues, e]

/-- Norm-eigenvalue functional `λ₁^*(A) = √((λ₁(A)² + Tr(A²)) / 2)` for a real symmetric
`(N + 1) × (N + 1)` matrix `A`. -/
def realSymMaxStar {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) :
    ℝ :=
  Real.sqrt (((hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 + (A ^ 2).trace) / 2)

/-- Definitional expansion of `ProbabilityTheory.realSymMaxStar`. -/
theorem realSymMaxStar_def {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hA : A.IsHermitian) :
    realSymMaxStar A hA =
      Real.sqrt (((hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 + (A ^ 2).trace) / 2) := by
  rfl

/-- `realSymMaxStar A hA` is always nonnegative. -/
theorem realSymMaxStar_nonneg {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hA : A.IsHermitian) :
    0 ≤ realSymMaxStar A hA :=
  Real.sqrt_nonneg _

private lemma trace_sq_realSym_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsHermitian) :
    0 ≤ (A ^ 2).trace := by
  rw [trace_sq_realSym_eq_sum_entries hA]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared identity `realSymMaxStar A hA ^ 2 = (λ₁(A)² + Tr(A²)) / 2`. -/
theorem realSymMaxStar_sq {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) :
    realSymMaxStar A hA ^ 2 = ((hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 + (A ^ 2).trace) / 2 :=
  Real.sq_sqrt (div_nonneg (add_nonneg (sq_nonneg _) (trace_sq_realSym_nonneg A hA)) zero_le_two)

/-- `realSymMaxStar` depends only on the matrix `A`, not on the proof of `IsHermitian`. -/
theorem realSymMaxStar_congr {N : ℕ} {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    realSymMaxStar A hA = realSymMaxStar B hB := by
  subst hAB; rfl

/-- `realSymMaxStar` is invariant under orthogonal conjugation `U * A * Uᵀ`. -/
theorem realSymMaxStar_conj_orthogonal {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hA : A.IsHermitian) (U : Matrix.orthogonalGroup (Fin (N + 1)) ℝ) :
    realSymMaxStar (U.1 * A * U.1ᵀ) (isHermitian_conj_orthogonal (Q := U.1) hA) =
      realSymMaxStar A hA := by
  have hev : (isHermitian_conj_orthogonal (Q := U.1) hA).eigenvalues₀ = hA.eigenvalues₀ :=
    eigenvalues₀_conj_orthogonal hA U.2
  have htr : ((U.1 * A * U.1ᵀ) ^ 2).trace = (A ^ 2).trace := by
    rw [trace_sq_eq_sum_eigenvalues₀_sq _ (isHermitian_conj_orthogonal (Q := U.1) hA),
      trace_sq_eq_sum_eigenvalues₀_sq A hA, hev]
  rw [realSymMaxStar_def, realSymMaxStar_def, hev, htr]

/-- `realSymMaxStar` is invariant under simultaneous row-and-column permutation
`A.submatrix e e`. -/
theorem realSymMaxStar_submatrix_equiv {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hA : A.IsHermitian) (e : Fin (N + 1) ≃ Fin (N + 1)) :
    realSymMaxStar (A.submatrix e e) (hA.submatrix e) = realSymMaxStar A hA := by
  have hev : (hA.submatrix e).eigenvalues₀ = hA.eigenvalues₀ := eigenvalues₀_submatrix_equiv hA e
  have htr : ((A.submatrix e e) ^ 2).trace = (A ^ 2).trace := by
    rw [trace_sq_eq_sum_eigenvalues₀_sq _ (hA.submatrix e),
      trace_sq_eq_sum_eigenvalues₀_sq A hA, hev]
  rw [realSymMaxStar_def, realSymMaxStar_def, hev, htr]

private lemma eigenvalues₀_sq_le_trace_sq {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin (N + 1)))) :
    (hA.eigenvalues₀ i) ^ 2 ≤ (A ^ 2).trace := by
  rw [trace_sq_eq_sum_eigenvalues₀_sq A hA]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

/-- `|λ₁(A)| ≤ λ₁^*(A)`. -/
theorem abs_eigenvalues₀_zero_le_realSymMaxStar {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) :
    |hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤ realSymMaxStar A hA := by
  rw [← Real.sqrt_sq_eq_abs, realSymMaxStar_def]
  refine Real.sqrt_le_sqrt ?_
  linarith [eigenvalues₀_sq_le_trace_sq A hA ⟨0, Fintype.card_pos⟩]

/-- Every eigenvalue of `A` satisfies `λᵢ(A) ≤ λ₁^*(A)`. -/
theorem eigenvalues₀_le_realSymMaxStar {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin (N + 1)))) :
    hA.eigenvalues₀ i ≤ realSymMaxStar A hA :=
  (hA.eigenvalues₀_antitone (Fin.zero_le i)).trans
    ((le_abs_self _).trans (abs_eigenvalues₀_zero_le_realSymMaxStar A hA))

/-- `λ₁^*(A) ≤ √(Tr(A²))`. -/
theorem realSymMaxStar_le_sqrt_trace_sq {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hA : A.IsHermitian) :
    realSymMaxStar A hA ≤ Real.sqrt ((A ^ 2).trace) := by
  rw [realSymMaxStar_def]
  refine Real.sqrt_le_sqrt ?_
  linarith [eigenvalues₀_sq_le_trace_sq A hA ⟨0, Fintype.card_pos⟩]

/-- `√(Tr(A²)) ≤ √2 * λ₁^*(A)`. -/
theorem sqrt_trace_sq_le_sqrt_two_mul_realSymMaxStar {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) :
    Real.sqrt ((A ^ 2).trace) ≤ Real.sqrt 2 * realSymMaxStar A hA := by
  rw [realSymMaxStar_def, ← Real.sqrt_mul zero_le_two]
  refine Real.sqrt_le_sqrt ?_
  linarith [sq_nonneg (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩)]

/-- Every eigenvalue of `A` satisfies `|λᵢ(A)| ≤ √2 * λ₁^*(A)`. -/
theorem abs_eigenvalues₀_le_sqrt_two_mul_realSymMaxStar {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin (N + 1)))) :
    |hA.eigenvalues₀ i| ≤ Real.sqrt 2 * realSymMaxStar A hA := by
  refine le_trans ?_ (sqrt_trace_sq_le_sqrt_two_mul_realSymMaxStar A hA)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (eigenvalues₀_sq_le_trace_sq A hA i)

/-- For a positive-semidefinite real symmetric matrix `A` of rank at most `1`,
`λ₁^*(A) = √(Tr(A²))`. -/
theorem realSymMaxStar_eq_of_posSemidef_rank_le_one {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.PosSemidef) (hrank : A.rank ≤ 1) :
    realSymMaxStar A hA.isHermitian = Real.sqrt ((A ^ 2).trace) := by
  have htr : (A ^ 2).trace = (hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 := by
    rw [trace_sq_eq_sum_eigenvalues₀_sq A hA.isHermitian]
    rw [Finset.sum_eq_single ⟨0, Fintype.card_pos⟩]
    · intro k _ hk
      have hge : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hk (Fin.ext h))
      rw [hA.eigenvalues₀_eq_zero_of_rank_le hrank k hge, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [realSymMaxStar_def, htr]
  congr 1; ring

/-- For `c ≥ 0` and any `u : Fin (N + 1) → ℝ`, the rank-one outer product
`M = c • of (fun i j ↦ u i * u j)` has `λ₁^*(M) = c * ∑ i, u i ^ 2`. -/
theorem realSymMaxStar_smul_vecMulVec {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin (N + 1) → ℝ) :
    let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := c • Matrix.of fun i j ↦ u i * u j
    have hM : M.IsHermitian := by
      ext i j; simp [M, mul_comm]
    realSymMaxStar M hM = c * ∑ i : Fin (N + 1), u i ^ 2 := by
  intro M hM
  have hpsd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM, fun x ↦ ?_⟩
    have hdot : star x ⬝ᵥ M *ᵥ x = c * (∑ i : Fin (N + 1), x i * u i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, M, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        star_trivial, Finset.mul_sum]
      calc ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), x i * (c * (u i * u j) * x j)
          = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c * ((x i * u i) * (x j * u j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c * (∑ i : Fin (N + 1), x i * u i) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hdot]
    exact mul_nonneg hc (sq_nonneg _)
  have hrank : M.rank ≤ 1 := by
    have hfac : M = Matrix.vecMulVec (fun i ↦ c * u i) u := by
      ext i j; simp [M, Matrix.vecMulVec_apply, mul_assoc]
    rw [hfac]
    exact Matrix.rank_vecMulVec_le _ _
  have htr : (M ^ 2).trace = (c * ∑ i : Fin (N + 1), u i ^ 2) ^ 2 := by
    rw [trace_sq_realSym_eq_sum_entries hM, Fintype.sum_prod_type]
    simp only [M, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    calc ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (c * (u i * u j)) ^ 2
        = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (c * u i ^ 2) * (c * u j ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (c * ∑ i : Fin (N + 1), u i ^ 2) ^ 2 := by
          rw [sq, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
  rw [realSymMaxStar_eq_of_posSemidef_rank_le_one hpsd hrank, htr,
    Real.sqrt_sq (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]

/-- **Exact `1`-Lipschitz Frobenius bound for `realSymMaxStar`**:
`|λ₁^*(A) - λ₁^*(B)| ≤ √(Tr((A - B)²))`. -/
theorem abs_realSymMaxStar_sub_le {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |realSymMaxStar A hA - realSymMaxStar B hB| ≤ Real.sqrt (((A - B) ^ 2).trace) := by
  let emb : (Fin (Fintype.card (Fin (N + 1))) → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Unit ⊕ Fin (Fintype.card (Fin (N + 1)))) :=
    { toFun := fun v ↦ WithLp.toLp 2
        (Sum.elim (fun _ ↦ (Real.sqrt 2)⁻¹ * v ⟨0, Fintype.card_pos⟩)
          (fun k ↦ (Real.sqrt 2)⁻¹ * v k))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext (u | k) <;> simp [mul_add]
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective 2
        ext (u | k) <;> simp <;> ring }
  have hnorm_eq (C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hC : C.IsHermitian) :
      ‖emb hC.eigenvalues₀‖ = realSymMaxStar C hC := by
    have hsq : ‖emb hC.eigenvalues₀‖ ^ 2 = realSymMaxStar C hC ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique,
        realSymMaxStar_sq, trace_sq_eq_sum_eigenvalues₀_sq C hC]
      simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Sum.elim_inl,
        Sum.elim_inr, mul_pow, inv_pow, Real.sq_sqrt zero_le_two, ← Finset.mul_sum]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (realSymMaxStar_nonneg C hC)).mp hsq
  have hdiff_le :
      ‖emb hA.eigenvalues₀ - emb hB.eigenvalues₀‖ ≤ Real.sqrt (((A - B) ^ 2).trace) := by
    rw [← map_sub]
    refine Real.le_sqrt_of_sq_le ?_
    have hsq :
        ‖emb (hA.eigenvalues₀ - hB.eigenvalues₀)‖ ^ 2 =
          ((hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 +
            ∑ k : Fin (Fintype.card (Fin (N + 1))),
              (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2) / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Sum.elim_inl,
        Sum.elim_inr, Pi.sub_apply, mul_pow, inv_pow, Real.sq_sqrt zero_le_two,
        ← Finset.mul_sum]
      ring
    have hterm :
        (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2 ≤
          ∑ k : Fin (Fintype.card (Fin (N + 1))), (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin (N + 1)))))
    have hhw : ∑ k : Fin (Fintype.card (Fin (N + 1))),
          (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 ≤ ((A - B) ^ 2).trace := by
      rw [← frobenius_norm_sq_eq_trace_sq_realSym (hA.sub hB)]
      exact hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hB
    rw [hsq]
    linarith
  rw [← hnorm_eq A hA, ← hnorm_eq B hB, ← Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans hdiff_le

/-- Frobenius norm squared of a principal submatrix of a real symmetric matrix is bounded above by
the Frobenius norm squared of the ambient matrix. -/
theorem trace_sq_submatrix_le {k n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (f : Fin k ↪ Fin n) :
    ((M.submatrix f f) ^ 2).trace ≤ (M ^ 2).trace := by
  rw [trace_sq_realSym_eq_sum_entries (hM.submatrix f), trace_sq_realSym_eq_sum_entries hM]
  let g : Fin k × Fin k ↪ Fin n × Fin n :=
    ⟨fun p ↦ (f p.1, f p.2), fun p q hpq ↦ by
      rcases Prod.mk.inj hpq with ⟨h1, h2⟩
      exact Prod.ext (f.injective h1) (f.injective h2)⟩
  have hsub : ∑ p : Fin k × Fin k, (M.submatrix f f) p.1 p.2 ^ 2 =
      ∑ q ∈ Finset.univ.map g, M q.1 q.2 ^ 2 := by
    rw [Finset.sum_map]
    rfl
  rw [hsub]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Submatrix `1`-Lipschitz perturbation bound for `realSymMaxStar`:
`|λ₁^*(X_β) - λ₁^*(Y_β)| ≤ √(Tr((X - Y)²))`. -/
theorem abs_realSymMaxStar_submatrix_sub_le {k n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (f : Fin (k + 1) ↪ Fin n) :
    |realSymMaxStar (X.submatrix f f) (hX.submatrix f) -
        realSymMaxStar (Y.submatrix f f) (hY.submatrix f)| ≤
      Real.sqrt (((X - Y) ^ 2).trace) := by
  refine (abs_realSymMaxStar_sub_le (X.submatrix f f) (Y.submatrix f f)
    (hX.submatrix f) (hY.submatrix f)).trans ?_
  rw [show X.submatrix f f - Y.submatrix f f = (X - Y).submatrix f f from rfl]
  exact Real.sqrt_le_sqrt (trace_sq_submatrix_le (hX.sub hY) f)

private lemma dotProduct_mulVec_eq_re_inner {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    v ⬝ᵥ A *ᵥ v = ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply', conj_trivial, dotProduct]

private lemma exists_unit_eigenvector_zero {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) :
    ∃ v : Fin (N + 1) → ℝ, v ≠ 0 ∧ v ⬝ᵥ v = 1 ∧
      v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (N + 1))))
  let i₀ : Fin (N + 1) := e ⟨0, Fintype.card_pos⟩
  have hnorm : ⇑(hA.eigenvectorBasis i₀) ⬝ᵥ ⇑(hA.eigenvectorBasis i₀) = 1 := by
    have hinn := hA.eigenvectorBasis.inner_eq_one i₀
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hinn
  refine ⟨⇑(hA.eigenvectorBasis i₀), ?_, hnorm, ?_⟩
  · exact (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i₀)
  · have hmul : A *ᵥ ⇑(hA.eigenvectorBasis i₀) =
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • ⇑(hA.eigenvectorBasis i₀) := by
      rw [hA.mulVec_eigenvectorBasis i₀]
      dsimp only [i₀, e]
      rw [hA.eigenvalues_apply_equivOfCardEq]
    rw [hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]

private lemma rayleigh_le_eigenvalues₀_zero {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) (v : Fin (N + 1) → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (v ⬝ᵥ v) := by
  let w : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 v
  have hvv : v ⬝ᵥ v = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, w, sq]
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = Fintype.card (Fin (N + 1)) :=
    finrank_euclideanSpace
  have hspec := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn w
  rw [dotProduct_mulVec_eq_re_inner, real_inner_comm, show ⟪A.toEuclideanLin w, w⟫_ℝ =
      RCLike.re ⟪A.toEuclideanLin w, w⟫_ℝ from rfl, hspec]
  calc ∑ i, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr w i‖ ^ 2
      ≤ ∑ i, hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          ‖(hT.eigenvectorBasis hn).repr w i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (hA.eigenvalues₀_antitone (Fin.zero_le i)) (sq_nonneg _)
    _ = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          ∑ i, ‖(hT.eigenvectorBasis hn).repr w i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (v ⬝ᵥ v) := by
        rw [hvv]
        congr 1
        rw [← ((hT.eigenvectorBasis hn).repr.norm_map w), EuclideanSpace.real_norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]

/-- Rayleigh quotient characterization of `x < λ₁(A)` for real symmetric `(N + 1) × (N + 1)`
matrices. -/
theorem eigenvalues₀_zero_gt_iff_exists_rayleigh {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    x < hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ↔
      ∃ v : Fin (N + 1) → ℝ, v ≠ 0 ∧ x * (v ⬝ᵥ v) < v ⬝ᵥ (A *ᵥ v) := by
  constructor
  · intro hx
    obtain ⟨v, hv_ne, hvv, hv_eq⟩ := exists_unit_eigenvector_zero A hA
    exact ⟨v, hv_ne, by rw [hvv, mul_one, hv_eq]; exact hx⟩
  · rintro ⟨v, hv_ne, hv_lt⟩
    have hpos_v : 0 < v ⬝ᵥ v := by
      have hw : 0 < ‖WithLp.toLp 2 v‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr fun h ↦ hv_ne (congrArg (WithLp.ofLp (p := 2)) h)) 2
      rw [EuclideanSpace.real_norm_sq_eq] at hw
      simpa only [PiLp.toLp_apply, dotProduct, ← sq] using hw
    exact (mul_lt_mul_iff_left₀ hpos_v).mp
      (hv_lt.trans_le (rayleigh_le_eigenvalues₀_zero A hA v))

/-- Non-strict Rayleigh quotient characterization of `x ≤ λ₁(A)` for real symmetric
`(N + 1) × (N + 1)` matrices. -/
theorem eigenvalues₀_zero_ge_iff_exists_rayleigh {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    x ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ↔
      ∃ v : Fin (N + 1) → ℝ, v ≠ 0 ∧ x * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  constructor
  · intro hx
    obtain ⟨v, hv_ne, hvv, hv_eq⟩ := exists_unit_eigenvector_zero A hA
    exact ⟨v, hv_ne, by rw [hvv, mul_one, hv_eq]; exact hx⟩
  · rintro ⟨v, hv_ne, hv_le⟩
    have hpos_v : 0 < v ⬝ᵥ v := by
      have hw : 0 < ‖WithLp.toLp 2 v‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr fun h ↦ hv_ne (congrArg (WithLp.ofLp (p := 2)) h)) 2
      rw [EuclideanSpace.real_norm_sq_eq] at hw
      simpa only [PiLp.toLp_apply, dotProduct, ← sq] using hw
    exact (mul_le_mul_iff_left₀ hpos_v).mp
      (hv_le.trans (rayleigh_le_eigenvalues₀_zero A hA v))

end ProbabilityTheory
