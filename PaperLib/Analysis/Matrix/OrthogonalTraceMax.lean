/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.VonNeumannTrace

/-!
# Orthogonal Trace Maximization for Symmetric Matrices

This module proves the Anstreicher--Wolkowicz orthogonal trace maximization theorem (the symmetric
form of von Neumann's trace inequality): for real symmetric `n × n` matrices `A` and `B` with
spectral decompositions `A = V * diagonal lam * Vᵀ` and `B = W * diagonal xi * Wᵀ`, where
`V, W ∈ Matrix.orthogonalGroup (Fin n) ℝ` and `lam, xi : Fin n → ℝ` are arranged in descending
(`Antitone`) order, we have
`(U * A * Uᵀ * B).trace ≤ (diagonal lam * diagonal xi).trace`
for every `U ∈ Matrix.orthogonalGroup (Fin n) ℝ`, with equality attained at `U = W * Vᵀ`.

## Main declarations

* `Matrix.trace_orthogonal_conj_mul_le`: upper bound
  `(U * A * Uᵀ * B).trace ≤ (diagonal lam * diagonal xi).trace` for all
  `U ∈ Matrix.orthogonalGroup (Fin n) ℝ` and descending real eigenvalue sequences `lam, xi`.
* `Matrix.trace_orthogonal_conj_mul_eq_of_mul_transpose`: attainment at `U = W * Vᵀ`.
* `Matrix.isGreatest_trace_orthogonal_conj_mul` and `Matrix.sSup_trace_orthogonal_conj_mul`:
  characterization of the maximum over `Matrix.orthogonalGroup (Fin n) ℝ`.
* `Matrix.IsHermitian.trace_orthogonal_conj_mul_le`,
  `Matrix.IsHermitian.isGreatest_trace_orthogonal_conj_mul`, and
  `Matrix.IsHermitian.sSup_trace_orthogonal_conj_mul`: spectral forms directly in terms of
  `Matrix.IsHermitian.eigenvalues₀`.

## References

* K. Anstreicher and H. Wolkowicz, *On Lagrangian relaxation of quadratic matrix constraints*,
  SIAM J. Matrix Anal. Appl. 22 (2000), no. 1, 41--55.
* J. von Neumann, *Some matrix-inequalities and metrization of matric-space*, Tomsk Univ. Rev. 1
  (1937), 286--300.
-/

public section

namespace Matrix

private lemma orthogonalGroup_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.orthogonalGroup n ℝ) : U.1 * U.1ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self U
  simpa only [Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using h

private lemma orthogonalGroup_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.orthogonalGroup n ℝ) : U.1ᵀ * U.1 = 1 := by
  have h := Unitary.coe_star_mul_self U
  simpa only [Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using h

private lemma mem_orthogonalGroup_of_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M * Mᵀ = 1) : M ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hM

private lemma trace_orthogonal_conj_diagonal_eq_sum {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam xi : Fin n → ℝ) :
    (Q * diagonal lam * Qᵀ * diagonal xi).trace =
      ∑ i : Fin n, ∑ j : Fin n, xi i * lam j * (Q i j) ^ 2 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, diagonal_apply, transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]
  simp only [ite_true]
  ring

private lemma orthogonal_row_sq_sum_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) (i : Fin n) : ∑ j : Fin n, (Q i j) ^ 2 = 1 := by
  have h := congrFun (congrFun hQ i) i
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h
  simpa only [sq] using h

private lemma orthogonal_col_sq_sum_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (j : Fin n) : ∑ i : Fin n, (Q i j) ^ 2 = 1 := by
  have h := congrFun (congrFun hQ j) j
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h
  simpa only [sq] using h

private lemma sum_mul_mul_sq_le_of_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQl : Qᵀ * Q = 1) (hQr : Q * Qᵀ = 1) {lam xi : Fin n → ℝ}
    (hlam : Antitone lam) (hxi : Antitone xi) :
    ∑ i : Fin n, ∑ j : Fin n, xi i * lam j * (Q i j) ^ 2 ≤ ∑ i : Fin n, xi i * lam i := by
  cases n with
  | zero => simp
  | succ m =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let c₁ : ℝ := xi last
    let c₂ : ℝ := lam last
    have hxi_nn : ∀ i : Fin (m + 1), 0 ≤ xi i - c₁ := fun i ↦
      sub_nonneg.mpr (hxi (Fin.le_last i))
    have hlam_nn : ∀ j : Fin (m + 1), 0 ≤ lam j - c₂ := fun j ↦
      sub_nonneg.mpr (hlam (Fin.le_last j))
    let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦ (Q i j) ^ 2
    have hS : S.IsDoublySubstochastic := by
      have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ * 1 = 1 := by simp
      have hS' := Matrix.isDoublySubstochastic_sq_transpose_mul h1 hQl
      simpa only [Matrix.transpose_one, Matrix.one_mul] using hS'
    have hbound := Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq
      hxi_nn (fun _ _ hij ↦ sub_le_sub_right (hxi hij) c₁)
      hlam_nn (fun _ _ hij ↦ sub_le_sub_right (hlam hij) c₂) hS
    have hlhs : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (xi i - c₁) * (lam j - c₂) * S i j =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), xi i * lam j * (Q i j) ^ 2) -
          c₂ * ∑ i : Fin (m + 1), xi i - c₁ * ∑ j : Fin (m + 1), lam j +
            ((m + 1 : ℕ) : ℝ) * (c₁ * c₂) := by
      have h1 : ∀ i j : Fin (m + 1),
          (xi i - c₁) * (lam j - c₂) * S i j =
            xi i * lam j * (Q i j) ^ 2 - (xi i * c₂) * (Q i j) ^ 2 -
              (c₁ * lam j) * (Q i j) ^ 2 + (c₁ * c₂) * (Q i j) ^ 2 := fun i j ↦ by
        simp only [S, of_apply]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        orthogonal_row_sq_sum_eq_one hQr, mul_one]
      have hcol : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), c₁ * lam j * (Q i j) ^ 2 =
          c₁ * ∑ j : Fin (m + 1), lam j := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, orthogonal_col_sq_sum_eq_one hQl, mul_one, ← Finset.mul_sum]
      rw [hcol]
      simp [Finset.mul_sum, mul_comm]
    have hrhs : ∑ i : Fin (m + 1), (xi i - c₁) * (lam i - c₂) =
        (∑ i : Fin (m + 1), xi i * lam i) -
          c₂ * ∑ i : Fin (m + 1), xi i - c₁ * ∑ i : Fin (m + 1), lam i +
            ((m + 1 : ℕ) : ℝ) * (c₁ * c₂) := by
      have h2 : ∀ i : Fin (m + 1),
          (xi i - c₁) * (lam i - c₂) =
            xi i * lam i - c₂ * xi i - c₁ * lam i + c₁ * c₂ := fun i ↦ by ring
      simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith

/-- **Anstreicher--Wolkowicz orthogonal trace upper bound**: for real symmetric `n × n` matrices
`A = V * diagonal lam * Vᵀ` and `B = W * diagonal xi * Wᵀ` with `V, W ∈ O(n)` and descending
eigenvalue sequences `lam, xi : Fin n → ℝ`, every orthogonal matrix `U ∈ O(n)` satisfies
`(U * A * Uᵀ * B).trace ≤ (diagonal lam * diagonal xi).trace`. -/
theorem trace_orthogonal_conj_mul_le {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {V W : Matrix.orthogonalGroup (Fin n) ℝ}
    {lam xi : Fin n → ℝ}
    (hA : A = V.1 * diagonal lam * V.1ᵀ) (hB : B = W.1 * diagonal xi * W.1ᵀ)
    (hlam : Antitone lam) (hxi : Antitone xi)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (U.1 * A * U.1ᵀ * B).trace ≤ (diagonal lam * diagonal xi).trace := by
  let Q : Matrix (Fin n) (Fin n) ℝ := W.1ᵀ * U.1 * V.1
  have hQl : Qᵀ * Q = 1 := by
    calc
      Qᵀ * Q = V.1ᵀ * (U.1ᵀ * (W.1 * W.1ᵀ) * U.1) * V.1 := by
        simp only [Q, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = V.1ᵀ * (U.1ᵀ * U.1) * V.1 := by rw [orthogonalGroup_mul_transpose W, Matrix.mul_one]
      _ = 1 := by
        rw [orthogonalGroup_transpose_mul U, Matrix.mul_one, orthogonalGroup_transpose_mul V]
  have hQr : Q * Qᵀ = 1 := by
    calc
      Q * Qᵀ = W.1ᵀ * (U.1 * (V.1 * V.1ᵀ) * U.1ᵀ) * W.1 := by
        simp only [Q, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = W.1ᵀ * (U.1 * U.1ᵀ) * W.1 := by rw [orthogonalGroup_mul_transpose V, Matrix.mul_one]
      _ = 1 := by
        rw [orthogonalGroup_mul_transpose U, Matrix.mul_one, orthogonalGroup_transpose_mul W]
  have htr : (U.1 * A * U.1ᵀ * B).trace = (Q * diagonal lam * Qᵀ * diagonal xi).trace := by
    rw [hA, hB]
    have hWW : W.1 * W.1ᵀ = 1 := orthogonalGroup_mul_transpose W
    have h1 :
        U.1 * (V.1 * diagonal lam * V.1ᵀ) * U.1ᵀ * (W.1 * diagonal xi * W.1ᵀ) =
          (W.1 * (Q * diagonal lam * Qᵀ * diagonal xi)) * W.1ᵀ := by
      calc
        U.1 * (V.1 * diagonal lam * V.1ᵀ) * U.1ᵀ * (W.1 * diagonal xi * W.1ᵀ)
          = 1 * (U.1 * (V.1 * diagonal lam * V.1ᵀ) * U.1ᵀ * (W.1 * diagonal xi * W.1ᵀ)) := by
              rw [Matrix.one_mul]
        _ = (W.1 * W.1ᵀ) * (U.1 * (V.1 * diagonal lam * V.1ᵀ) * U.1ᵀ *
              (W.1 * diagonal xi * W.1ᵀ)) := by rw [hWW]
        _ = (W.1 * (Q * diagonal lam * Qᵀ * diagonal xi)) * W.1ᵀ := by
              simp only [Q, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, orthogonalGroup_transpose_mul W,
      Matrix.one_mul]
  rw [htr, trace_orthogonal_conj_diagonal_eq_sum]
  refine (sum_mul_mul_sq_le_of_orthogonal hQl hQr hlam hxi).trans_eq ?_
  simp only [Matrix.trace, diag_apply, diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Anstreicher--Wolkowicz attainment**: for `A = V * diagonal lam * Vᵀ` and
`B = W * diagonal xi * Wᵀ` with `V, W ∈ O(n)`, the orthogonal matrix `U* = W * Vᵀ` attains
`(U* * A * U*ᵀ * B).trace = (diagonal lam * diagonal xi).trace`. -/
theorem trace_orthogonal_conj_mul_eq_of_mul_transpose {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {V W : Matrix.orthogonalGroup (Fin n) ℝ}
    {lam xi : Fin n → ℝ}
    (hA : A = V.1 * diagonal lam * V.1ᵀ) (hB : B = W.1 * diagonal xi * W.1ᵀ) :
    ((W.1 * V.1ᵀ) * A * (W.1 * V.1ᵀ)ᵀ * B).trace = (diagonal lam * diagonal xi).trace := by
  rw [hA, hB]
  have h1 :
      (W.1 * V.1ᵀ) * (V.1 * diagonal lam * V.1ᵀ) * (W.1 * V.1ᵀ)ᵀ * (W.1 * diagonal xi * W.1ᵀ) =
        W.1 * (diagonal lam * diagonal xi) * W.1ᵀ := by
    have hV : V.1ᵀ * V.1 = 1 := orthogonalGroup_transpose_mul V
    calc
      (W.1 * V.1ᵀ) * (V.1 * diagonal lam * V.1ᵀ) * (W.1 * V.1ᵀ)ᵀ * (W.1 * diagonal xi * W.1ᵀ)
        = W.1 * (V.1ᵀ * V.1) * diagonal lam * (V.1ᵀ * V.1) * W.1ᵀ * W.1 * diagonal xi * W.1ᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = W.1 * diagonal lam * (W.1ᵀ * W.1) * diagonal xi * W.1ᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W.1 * (diagonal lam * diagonal xi) * W.1ᵀ := by
          rw [orthogonalGroup_transpose_mul W, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, orthogonalGroup_transpose_mul W,
    Matrix.one_mul]

/-- The set `{ (U * A * Uᵀ * B).trace | U ∈ O(n) }` has greatest element
`(diagonal lam * diagonal xi).trace`. -/
theorem isGreatest_trace_orthogonal_conj_mul {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {V W : Matrix.orthogonalGroup (Fin n) ℝ}
    {lam xi : Fin n → ℝ}
    (hA : A = V.1 * diagonal lam * V.1ᵀ) (hB : B = W.1 * diagonal xi * W.1ᵀ)
    (hlam : Antitone lam) (hxi : Antitone xi) :
    IsGreatest (Set.range fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 * A * U.1ᵀ * B).trace)
      (diagonal lam * diagonal xi).trace := by
  refine ⟨⟨W * star V, ?_⟩, ?_⟩
  · have hstar : (star V : Matrix.orthogonalGroup (Fin n) ℝ).1 = V.1ᵀ := rfl
    simpa only [Submonoid.coe_mul, hstar] using
      trace_orthogonal_conj_mul_eq_of_mul_transpose hA hB
  · rintro _ ⟨U, rfl⟩
    exact trace_orthogonal_conj_mul_le hA hB hlam hxi U

/-- Supremum formula for Anstreicher--Wolkowicz orthogonal trace maximization:
`⨆ U ∈ O(n), (U * A * Uᵀ * B).trace = (diagonal lam * diagonal xi).trace`. -/
theorem sSup_trace_orthogonal_conj_mul {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {V W : Matrix.orthogonalGroup (Fin n) ℝ}
    {lam xi : Fin n → ℝ}
    (hA : A = V.1 * diagonal lam * V.1ᵀ) (hB : B = W.1 * diagonal xi * W.1ᵀ)
    (hlam : Antitone lam) (hxi : Antitone xi) :
    sSup (Set.range fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 * A * U.1ᵀ * B).trace) =
      (diagonal lam * diagonal xi).trace :=
  (isGreatest_trace_orthogonal_conj_mul hA hB hlam hxi).csSup_eq

namespace IsHermitian

private lemma trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (M : Matrix ι ι ℝ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, diag_apply, submatrix_apply]
  exact e.sum_comp fun i ↦ M i i

private noncomputable def orderedEigenvectorOrthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Matrix.orthogonalGroup (Fin (Fintype.card ι)) ℝ :=
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ :=
    (hA.eigenvectorUnitary : Matrix ι ι ℝ).submatrix e e
  ⟨U, mem_orthogonalGroup_of_mul_transpose <| by
    have hmul : (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
      simpa only [Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using h
    have hUt : Uᵀ = (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.submatrix e e := rfl
    rw [hUt, Matrix.submatrix_mul_equiv _ _ e e e, hmul]
    ext i j
    simp only [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]⟩

private lemma submatrix_equiv_eq_diagonal_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
    A.submatrix e e =
      (orderedEigenvectorOrthogonal hA).1 * diagonal hA.eigenvalues₀ *
        (orderedEigenvectorOrthogonal hA).1ᵀ := by
  intro e
  have hspec : A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e]
  have hdiag : (diagonal hA.eigenvalues).submatrix e e = diagonal hA.eigenvalues₀ := by
    ext i j
    simp only [submatrix_apply, diagonal_apply, e.injective.eq_iff, Matrix.IsHermitian.eigenvalues]
    dsimp only [e]
    rw [Equiv.symm_apply_apply]
  rw [hdiag]
  rfl

/-- **Spectral Anstreicher--Wolkowicz inequality**: for any two real symmetric (`IsHermitian`)
matrices `A, B : Matrix ι ι ℝ` on a finite index type `ι`, and any `U ∈ O(ι)`,
`(U * A * Uᵀ * B).trace ≤ (diagonal hA.eigenvalues₀ * diagonal hB.eigenvalues₀).trace`. -/
theorem trace_orthogonal_conj_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (U : Matrix.orthogonalGroup ι ℝ) :
    (U.1 * A * U.1ᵀ * B).trace ≤
      (diagonal hA.eigenvalues₀ * diagonal hB.eigenvalues₀).trace := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let Uf : Matrix.orthogonalGroup (Fin (Fintype.card ι)) ℝ :=
    ⟨U.1.submatrix e e, mem_orthogonalGroup_of_mul_transpose <| by
      have hUt : (U.1.submatrix e e)ᵀ = U.1ᵀ.submatrix e e := rfl
      rw [hUt, Matrix.submatrix_mul_equiv _ _ e e e, orthogonalGroup_mul_transpose U]
      ext i j
      simp only [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]⟩
  have htr : (U.1 * A * U.1ᵀ * B).trace =
      (Uf.1 * A.submatrix e e * Uf.1ᵀ * B.submatrix e e).trace := by
    rw [← trace_submatrix_equiv e]
    congr 1
    have hUt : Uf.1ᵀ = U.1ᵀ.submatrix e e := rfl
    rw [hUt, Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_mul_equiv _ _ e e e,
      Matrix.submatrix_mul_equiv _ _ e e e]
  rw [htr]
  exact Matrix.trace_orthogonal_conj_mul_le
    (submatrix_equiv_eq_diagonal_eigenvalues₀ hA)
    (submatrix_equiv_eq_diagonal_eigenvalues₀ hB)
    hA.eigenvalues₀_antitone hB.eigenvalues₀_antitone Uf

/-- **Spectral Anstreicher--Wolkowicz maximum characterization**: for real symmetric matrices
`A, B : Matrix ι ι ℝ`, the set `{ (U * A * Uᵀ * B).trace | U ∈ O(ι) }` has greatest element
`(diagonal hA.eigenvalues₀ * diagonal hB.eigenvalues₀).trace`. -/
theorem isGreatest_trace_orthogonal_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsGreatest (Set.range fun U : Matrix.orthogonalGroup ι ℝ ↦ (U.1 * A * U.1ᵀ * B).trace)
      (diagonal hA.eigenvalues₀ * diagonal hB.eigenvalues₀).trace := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let Vf := orderedEigenvectorOrthogonal hA
  let Wf := orderedEigenvectorOrthogonal hB
  let Uf : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := Wf.1 * Vf.1ᵀ
  have hUf : Uf * Ufᵀ = 1 := by
    calc
      Uf * Ufᵀ = Wf.1 * (Vf.1ᵀ * Vf.1) * Wf.1ᵀ := by
        simp only [Uf, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by
        rw [orthogonalGroup_transpose_mul Vf, Matrix.mul_one, orthogonalGroup_mul_transpose Wf]
  let U : Matrix.orthogonalGroup ι ℝ :=
    ⟨Uf.submatrix e.symm e.symm, mem_orthogonalGroup_of_mul_transpose <| by
      have hUt : (Uf.submatrix e.symm e.symm)ᵀ = Ufᵀ.submatrix e.symm e.symm := rfl
      rw [hUt, Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm, hUf]
      ext i j
      simp only [submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]⟩
  refine ⟨⟨U, ?_⟩, ?_⟩
  · dsimp only
    have htr : (U.1 * A * U.1ᵀ * B).trace =
        (Uf * A.submatrix e e * Ufᵀ * B.submatrix e e).trace := by
      rw [← trace_submatrix_equiv e]
      congr 1
      have hU1 : U.1.submatrix e e = Uf := by
        ext i j; simp [U, submatrix_apply, e.symm_apply_apply]
      have hU2 : U.1ᵀ.submatrix e e = Ufᵀ := by
        ext i j; simp [U, transpose_apply, submatrix_apply, e.symm_apply_apply]
      rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
        ← Matrix.submatrix_mul_equiv _ _ e e e, hU1, hU2]
    rw [htr, submatrix_equiv_eq_diagonal_eigenvalues₀ hA,
      submatrix_equiv_eq_diagonal_eigenvalues₀ hB]
    exact Matrix.trace_orthogonal_conj_mul_eq_of_mul_transpose rfl rfl
  · rintro _ ⟨U', rfl⟩
    exact hA.trace_orthogonal_conj_mul_le hB U'

/-- **Spectral Anstreicher--Wolkowicz supremum formula**: for real symmetric matrices
`A, B : Matrix ι ι ℝ`,
`⨆ U ∈ O(ι), (U * A * Uᵀ * B).trace =
  (diagonal hA.eigenvalues₀ * diagonal hB.eigenvalues₀).trace`. -/
theorem sSup_trace_orthogonal_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    sSup (Set.range fun U : Matrix.orthogonalGroup ι ℝ ↦ (U.1 * A * U.1ᵀ * B).trace) =
      (diagonal hA.eigenvalues₀ * diagonal hB.eigenvalues₀).trace :=
  (hA.isGreatest_trace_orthogonal_conj_mul hB).csSup_eq

end IsHermitian

end Matrix
