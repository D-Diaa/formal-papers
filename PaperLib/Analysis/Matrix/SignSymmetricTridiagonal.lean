/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Sign-Symmetric Tridiagonal Matrices and Arscott's Spectral Theorem

This module establishes Arscott's spectral theorem and strict principal-minor interlacing for
real sign-symmetric tridiagonal matrices `Matrix.tridiagonalMatrix a b c n` satisfying
`0 < a i * c i` for all `i + 1 < n`, via diagonal similarity to unreduced real symmetric
tridiagonal matrices `Matrix.symTridiag`.

## Main declarations

- **Diagonal symmetrization similarity**: `Matrix.signSymScale`, `Matrix.signSymOffDiag`,
  `Matrix.signSymScale_pos`, `Matrix.signSymOffDiag_sq`,
  `Matrix.tridiagonalMatrix_diag_similar_symTridiag`, `Matrix.det_tridiagonalMatrix_sub_smul`,
  `Matrix.charpoly_tridiagonalMatrix_eq_symTridiag`,
  `Matrix.det_tridiagonalMatrix_sub_smul_succ`,
  `Matrix.charpoly_tridiagonalMatrix_eq_symTridiag_succ`.
- **Unreduced `symTridiag` simplicity and strict interlacing**: `Matrix.symTridiag_mulVec_eq`,
  `Matrix.eq_zero_of_symTridiag_mulVec_eq_smul_of_zero`,
  `Matrix.eq_zero_of_symTridiag_mulVec_eq_smul_of_last`,
  `Matrix.finrank_eigenspace_symTridiag_le_one`, `Matrix.strictAnti_eigenvalues₀_symTridiag`,
  `Matrix.strictMono_eigenvaluesInc_symTridiag`, `Matrix.det_symTridiag_sub_smul_eq_zero_iff`,
  `Matrix.charpoly_symTridiag_eq_prod_eigenvaluesInc`, `Matrix.nodup_roots_charpoly_symTridiag`,
  `Matrix.card_roots_charpoly_symTridiag`, `Matrix.StrictStepInterlaces`,
  `Matrix.strictStepInterlaces_symTridiag`, `Matrix.strictStepInterlaces_symTridiag_of_add_one`.
- **Arscott's theorem**: `Matrix.det_tridiagonalMatrix_sub_smul_eq_zero_iff`,
  `Matrix.det_tridiagonalMatrix_complex_sub_smul_eq_zero_iff`,
  `Matrix.arscott_distinct_real_roots`, `Matrix.arscott_succ_strict_interlacing`,
  `Matrix.arscott_three_term_recurrence_roots`.
- **Non-vacuity and sharpness witnesses**:
  `Matrix.exists_asymmetric_signSym_tridiagonal_fin_two_witness`,
  `Matrix.exists_asymmetric_signSym_tridiagonal_fin_three_witness`,
  `Matrix.exists_zero_offDiag_tridiagonal_repeated_root_witness`,
  `Matrix.exists_neg_signSym_tridiagonal_no_real_root_witness`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Polynomial

namespace Matrix

/-! ### 1. Diagonal Symmetrization Similarity -/

section DiagonalSymmetrization

/-- Cumulative positive diagonal similarity weights `d_0 = 1`, `d_{i+1} = d_i √(a_i / c_i)`
converting a sign-symmetric tridiagonal matrix into a symmetric tridiagonal matrix. -/
noncomputable def signSymScale (a c : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 1 (fun i s ↦ s * √(a i / c i))

/-- Definitional equation for `Matrix.signSymScale`. -/
theorem signSymScale_def (a c : ℕ → ℝ) :
    signSymScale a c = Nat.rec 1 (fun i s ↦ s * √(a i / c i)) := by rfl

@[simp, grind =]
theorem signSymScale_zero (a c : ℕ → ℝ) : signSymScale a c 0 = 1 := by rfl

@[simp, grind =]
theorem signSymScale_succ (a c : ℕ → ℝ) (i : ℕ) :
    signSymScale a c (i + 1) = signSymScale a c i * √(a i / c i) := by rfl

private lemma div_pos_of_mul_pos {x y : ℝ} (h : 0 < x * y) : 0 < x / y := by
  have hy : y ≠ 0 := right_ne_zero_of_mul h.ne'
  rw [show x / y = (x * y) / y ^ 2 by field_simp]
  exact div_pos h (sq_pos_of_ne_zero hy)

/-- When `0 < a k * c k` for all `k + 1 < n`, the scaling weights `signSymScale a c i` are
strictly positive for every `i < n`. -/
theorem signSymScale_pos {a c : ℕ → ℝ} {n i : ℕ}
    (hac : ∀ k, k + 1 < n → 0 < a k * c k) (hi : i < n) :
    0 < signSymScale a c i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [signSymScale_succ]
    exact mul_pos (ih (by omega)) (Real.sqrt_pos.mpr (div_pos_of_mul_pos (hac k hi)))

/-- Nonvanishing of `signSymScale a c i` for `i < n` under `∀ k, k + 1 < n → 0 < a k * c k`. -/
theorem signSymScale_ne_zero {a c : ℕ → ℝ} {n i : ℕ}
    (hac : ∀ k, k + 1 < n → 0 < a k * c k) (hi : i < n) :
    signSymScale a c i ≠ 0 :=
  (signSymScale_pos hac hi).ne'

/-- Symmetrized off-diagonal entry `c_i √(a_i / c_i)`, whose square equals `a_i c_i` whenever
`0 < a_i c_i`. -/
noncomputable def signSymOffDiag (a c : ℕ → ℝ) (i : ℕ) : ℝ :=
  c i * √(a i / c i)

/-- Definitional equation for `Matrix.signSymOffDiag`. -/
theorem signSymOffDiag_def (a c : ℕ → ℝ) :
    signSymOffDiag a c = fun i ↦ c i * √(a i / c i) := by rfl

@[simp, grind =]
theorem signSymOffDiag_apply (a c : ℕ → ℝ) (i : ℕ) :
    signSymOffDiag a c i = c i * √(a i / c i) := by rfl

/-- When `0 < a i * c i`, `(signSymOffDiag a c i) ^ 2 = a i * c i`. -/
theorem signSymOffDiag_sq {a c : ℕ → ℝ} {i : ℕ} (h : 0 < a i * c i) :
    (signSymOffDiag a c i) ^ 2 = a i * c i := by
  have hc : c i ≠ 0 := right_ne_zero_of_mul h.ne'
  rw [signSymOffDiag_apply, mul_pow, Real.sq_sqrt (div_pos_of_mul_pos h).le]
  field_simp

/-- When `0 < a i * c i`, `signSymOffDiag a c i ≠ 0`. -/
theorem signSymOffDiag_ne_zero {a c : ℕ → ℝ} {i : ℕ} (h : 0 < a i * c i) :
    signSymOffDiag a c i ≠ 0 := by
  intro h0
  have hsq := signSymOffDiag_sq h
  rw [h0, zero_pow two_ne_zero] at hsq
  exact h.ne hsq

private lemma signSymOffDiag_mul_sqrt {a c : ℕ → ℝ} {i : ℕ} (h : 0 < a i * c i) :
    signSymOffDiag a c i * √(a i / c i) = a i := by
  have hc : c i ≠ 0 := right_ne_zero_of_mul h.ne'
  rw [signSymOffDiag_apply, mul_assoc, Real.mul_self_sqrt (div_pos_of_mul_pos h).le,
    mul_div_cancel₀ _ hc]

/-- Shifting the diagonal of `tridiagonalMatrix a b c n` by `-Λ • 1` subtracts `Λ` from `b`. -/
theorem tridiagonalMatrix_sub_smul {R : Type*} [Ring R] (a b c : ℕ → R) (n : ℕ) (Λ : R) :
    tridiagonalMatrix a b c n - Λ • (1 : Matrix (Fin n) (Fin n) R) =
      tridiagonalMatrix a (fun i ↦ b i - Λ) c n := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    tridiagonalMatrix_apply, tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

/-- **Diagonal symmetrization similarity**: if `∀ i, i + 1 < n → 0 < a i * c i`, then
`Dinv * tridiagonalMatrix a b c n * D` equals
`symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1)`
for the invertible positive diagonal matrix `D = diagonal (fun i ↦ signSymScale a c i.1)`. -/
theorem tridiagonalMatrix_diag_similar_symTridiag (n : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    let D := diagonal (fun i : Fin n ↦ signSymScale a c i.1)
    let Dinv := diagonal (fun i : Fin n ↦ (signSymScale a c i.1)⁻¹)
    Dinv * D = 1 ∧ D * Dinv = 1 ∧ D.det ≠ 0 ∧
      Dinv * tridiagonalMatrix a b c n * D =
        symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1) := by
  dsimp only
  set D := diagonal (fun i : Fin n ↦ signSymScale a c i.1)
  set Dinv := diagonal (fun i : Fin n ↦ (signSymScale a c i.1)⁻¹)
  have hne : ∀ i : Fin n, signSymScale a c i.1 ≠ 0 := fun i ↦ signSymScale_ne_zero hac i.2
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hne]
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hne]
  have hdet : D.det ≠ 0 := by rw [det_diagonal, Finset.prod_ne_zero_iff]; exact fun i _ ↦ hne i
  refine ⟨hDinvD, hDDinv, hdet, ?_⟩
  ext i j
  rw [mul_assoc, diagonal_mul, mul_diagonal]
  by_cases hij : i = j
  · subst hij
    rw [tridiagonalMatrix_apply, symTridiag_apply_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    field_simp [hne i]
  · have hval : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    by_cases h1 : (i : ℕ) + 1 = j
    · have hsym := symTridiag_succ (fun k : Fin n ↦ b k.1)
        (fun k : Fin (n - 1) ↦ signSymOffDiag a c k.1) ⟨i.1, by omega⟩
      rw [show (⟨i.1, by omega⟩ : Fin n) = i from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext h1] at hsym
      rw [hsym, tridiagonalMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hval),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ← h1, signSymScale_succ, signSymOffDiag_apply]
      field_simp [hne i]
    · by_cases h2 : (j : ℕ) + 1 = i
      · have hsym := symTridiag_pred (fun k : Fin n ↦ b k.1)
          (fun k : Fin (n - 1) ↦ signSymOffDiag a c k.1) ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = i from Fin.ext h2,
          show (⟨j.1, by omega⟩ : Fin n) = j from rfl] at hsym
        have h2' : (i : ℕ) = (j : ℕ) + 1 := h2.symm
        rw [hsym, tridiagonalMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hval),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2' h),
          h2', signSymScale_succ]
        have hr : √(a j.1 / c j.1) ≠ 0 :=
          (Real.sqrt_pos.mpr (div_pos_of_mul_pos (hac j.1 (by omega)))).ne'
        rw [← mul_assoc]
        calc (signSymScale a c j.1 * √(a j.1 / c j.1))⁻¹ * a j.1 * signSymScale a c j.1
            = ((signSymScale a c j.1)⁻¹ * signSymScale a c j.1) *
                (a j.1 * (√(a j.1 / c j.1))⁻¹) := by rw [mul_inv]; ring
          _ = signSymOffDiag a c j.1 := by
                rw [inv_mul_cancel₀ (hne j), one_mul, ← div_eq_mul_inv, div_eq_iff hr,
                  signSymOffDiag_mul_sqrt (hac j.1 (by omega))]
      · rw [symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2, tridiagonalMatrix_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hval),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm h2))]
        ring

/-- Shifted determinant equality between `tridiagonalMatrix` and its diagonal symmetrization. -/
theorem det_tridiagonalMatrix_sub_smul (n : ℕ) (a b c : ℕ → ℝ) (Λ : ℝ)
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalMatrix a (fun i ↦ b i - Λ) c n).det =
      (symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1) - Λ • 1).det := by
  let D := diagonal (fun i : Fin n ↦ signSymScale a c i.1)
  let Dinv := diagonal (fun i : Fin n ↦ (signSymScale a c i.1)⁻¹)
  obtain ⟨hDinvD, _, _, hsim⟩ := tridiagonalMatrix_diag_similar_symTridiag n a b c hac
  have hconj : Dinv * (tridiagonalMatrix a b c n - Λ • 1) * D =
      symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1) - Λ • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    change Dinv * tridiagonalMatrix a b c n * D - Λ • (Dinv * D) = _
    rw [hsim, hDinvD]
  have hdet_mul : Dinv.det * D.det = 1 := by rw [← det_mul, hDinvD, det_one]
  rw [← tridiagonalMatrix_sub_smul, ← hconj, det_mul, det_mul]
  calc (tridiagonalMatrix a b c n - Λ • 1).det
      = (Dinv.det * D.det) * (tridiagonalMatrix a b c n - Λ • 1).det := by rw [hdet_mul, one_mul]
    _ = Dinv.det * (tridiagonalMatrix a b c n - Λ • 1).det * D.det := by ring

/-- Characteristic polynomial equality between `tridiagonalMatrix` and its diagonal
symmetrization. -/
theorem charpoly_tridiagonalMatrix_eq_symTridiag (n : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalMatrix a b c n).charpoly =
      (symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1)).charpoly := by
  let D := diagonal (fun i : Fin n ↦ signSymScale a c i.1)
  let Dinv := diagonal (fun i : Fin n ↦ (signSymScale a c i.1)⁻¹)
  obtain ⟨_, hDDinv, hdet, hsim⟩ := tridiagonalMatrix_diag_similar_symTridiag n a b c hac
  have hmul : tridiagonalMatrix a b c n * D =
      D * symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1) := by
    calc tridiagonalMatrix a b c n * D
        = (D * Dinv) * tridiagonalMatrix a b c n * D := by rw [hDDinv, Matrix.one_mul]
      _ = D * (Dinv * tridiagonalMatrix a b c n * D) := by simp only [Matrix.mul_assoc]
      _ = D * symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1) := by rw [hsim]
  exact charpoly_eq_of_mul_eq_mul hdet hmul

/-- `(N + 1) × (N + 1)` shifted determinant wrapper for `det_tridiagonalMatrix_sub_smul`. -/
theorem det_tridiagonalMatrix_sub_smul_succ (N : ℕ) (a b c : ℕ → ℝ) (Λ : ℝ)
    (hac : ∀ i < N, 0 < a i * c i) :
    (tridiagonalMatrix a (fun i ↦ b i - Λ) c (N + 1)).det =
      (symTridiag (N + 1) (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1) - Λ • 1).det :=
  det_tridiagonalMatrix_sub_smul (N + 1) a b c Λ fun i hi ↦ hac i (by omega)

/-- `(N + 1) × (N + 1)` characteristic polynomial wrapper for
`charpoly_tridiagonalMatrix_eq_symTridiag`. -/
theorem charpoly_tridiagonalMatrix_eq_symTridiag_succ (N : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ i < N, 0 < a i * c i) :
    (tridiagonalMatrix a b c (N + 1)).charpoly =
      (symTridiag (N + 1) (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1)).charpoly :=
  charpoly_tridiagonalMatrix_eq_symTridiag (N + 1) a b c fun i hi ↦ hac i (by omega)

end DiagonalSymmetrization

/-! ### 2. Unreduced Symmetric Tridiagonal Simplicity and Strict Interlacing -/

section UnreducedSymTridiag

private lemma sum_erase_unique_mul {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (g : Fin n → ℝ) (i q : Fin n) (hqi : q ≠ i) (hq : ∀ j : Fin n, P j ↔ j = q) :
    (∑ j ∈ Finset.univ.erase i, if P j then g j else 0) = g q := by
  rw [Finset.sum_eq_single q]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd ((hq q).mpr rfl) h
  · intro j _ hjq; exact ite_eq_right_iff.mpr fun h ↦ absurd ((hq j).mp h) hjq
  · intro hnm; exact absurd (Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩) hnm

/-- Entrywise evaluation of `symTridiag n d e *ᵥ v`. -/
theorem symTridiag_mulVec_eq {n : ℕ} (d : Fin n → ℝ) (e : Fin (n - 1) → ℝ)
    (v : Fin n → ℝ) (k : Fin n) :
    (symTridiag n d e *ᵥ v) k =
      (if h₁ : 0 < k.1 then e ⟨k.1 - 1, by omega⟩ * v ⟨k.1 - 1, by omega⟩ else 0) +
        d k * v k +
        (if h₂ : k.1 + 1 < n then e ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩ else 0) := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    symTridiag_apply_self]
  have hsplit : (∑ j ∈ Finset.univ.erase k, symTridiag n d e k j * v j) =
      (∑ j ∈ Finset.univ.erase k, if j.1 + 1 = k.1 then symTridiag n d e k j * v j else 0) +
        (∑ j ∈ Finset.univ.erase k, if k.1 + 1 = j.1 then symTridiag n d e k j * v j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases h1 : j.1 + 1 = k.1
    · simp [h1, show k.1 + 1 ≠ j.1 by omega]
    · by_cases h2 : k.1 + 1 = j.1
      · simp [h1, h2]
      · simp [h1, h2, symTridiag_eq_zero_of_dist_gt_one _ _ (Finset.mem_erase.mp hj).1.symm h2 h1]
  have hleft : (∑ j ∈ Finset.univ.erase k,
      if j.1 + 1 = k.1 then symTridiag n d e k j * v j else 0) =
      if h₁ : 0 < k.1 then e ⟨k.1 - 1, by omega⟩ * v ⟨k.1 - 1, by omega⟩ else 0 := by
    split_ifs with hk0
    · rw [sum_erase_unique_mul (fun j : Fin n ↦ j.1 + 1 = k.1)
        (fun j ↦ symTridiag n d e k j * v j) k ⟨k.1 - 1, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun j ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩)]
      have hpred := symTridiag_pred d e ⟨k.1 - 1, by omega⟩
      rw [show (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = k from Fin.ext (by dsimp; omega)] at hpred
      rw [hpred]
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hright : (∑ j ∈ Finset.univ.erase k,
      if k.1 + 1 = j.1 then symTridiag n d e k j * v j else 0) =
      if h₂ : k.1 + 1 < n then e ⟨k.1, by omega⟩ * v ⟨k.1 + 1, by omega⟩ else 0 := by
    split_ifs with hkn
    · rw [sum_erase_unique_mul (fun j : Fin n ↦ k.1 + 1 = j.1)
        (fun j ↦ symTridiag n d e k j * v j) k ⟨k.1 + 1, hkn⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun j ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩)]
      have hsucc := symTridiag_succ d e ⟨k.1, by omega⟩
      rw [show (⟨k.1, k.2⟩ : Fin n) = k from rfl] at hsucc
      rw [hsucc]
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hsplit, hleft, hright]; ring

/-- Forward zero-propagation for eigenvectors of an unreduced symmetric tridiagonal matrix:
if `v 0 = 0`, then `v = 0`. -/
theorem eq_zero_of_symTridiag_mulVec_eq_smul_of_zero {n : ℕ} {d : Fin n → ℝ}
    {e : Fin (n - 1) → ℝ} (he : ∀ i : Fin (n - 1), e i ≠ 0) {μ : ℝ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : symTridiag n d e *ᵥ v = μ • v) (hv0 : v ⟨0, hn⟩ = 0) :
    v = 0 := by
  have hzero : ∀ i : ℕ, (hi : i < n) → v ⟨i, hi⟩ = 0 := fun i ↦ by
    induction i using Nat.twoStepInduction with
    | zero => intro _; exact hv0
    | one =>
      intro hi; have hrow := congrFun hv ⟨0, hn⟩
      rw [symTridiag_mulVec_eq, Pi.smul_apply, smul_eq_mul, hv0] at hrow
      simp only [lt_irrefl, ↓reduceDIte, zero_add, mul_zero, hi] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (he ⟨0, by omega⟩)
    | more k ih0 ih1 =>
      intro hi; have hk0 := ih0 (by omega); have hk1 := ih1 (by omega)
      have hrow := congrFun hv ⟨k + 1, by omega⟩
      rw [symTridiag_mulVec_eq, Pi.smul_apply, smul_eq_mul] at hrow
      simp only [Nat.succ_pos k, ↓reduceDIte, Nat.add_sub_cancel, hk0, mul_zero, hk1, zero_add,
        show k + 1 + 1 < n from hi] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (he ⟨k + 1, by omega⟩)
  exact funext fun i ↦ hzero i.1 i.2

/-- Backward zero-propagation for eigenvectors of an unreduced symmetric tridiagonal matrix:
if `v (n - 1) = 0`, then `v = 0`. -/
theorem eq_zero_of_symTridiag_mulVec_eq_smul_of_last {n : ℕ} {d : Fin n → ℝ}
    {e : Fin (n - 1) → ℝ} (he : ∀ i : Fin (n - 1), e i ≠ 0) {μ : ℝ} {v : Fin n → ℝ}
    (hn : 0 < n) (hv : symTridiag n d e *ᵥ v = μ • v)
    (hvlast : v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0) :
    v = 0 := by
  have hzero : ∀ r : ℕ, (hr : r < n) → v ⟨n - 1 - r, by omega⟩ = 0 := fun r ↦ by
    induction r using Nat.twoStepInduction with
    | zero => intro _; simpa using hvlast
    | one =>
      intro hr; have hrow := congrFun hv ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      rw [symTridiag_mulVec_eq, Pi.smul_apply, smul_eq_mul, hvlast] at hrow
      simp only [show 0 < n - 1 by omega, ↓reduceDIte, mul_zero, add_zero,
        show ¬ (n - 1 + 1 < n) by omega] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (he ⟨n - 1 - 1, by omega⟩)
    | more k ih0 ih1 =>
      intro hr; have hk0 := ih0 (by omega); have hk1 := ih1 (by omega)
      have hrow := congrFun hv ⟨n - 1 - (k + 1), by omega⟩
      rw [symTridiag_mulVec_eq, Pi.smul_apply, smul_eq_mul] at hrow
      have hlt : n - 1 - (k + 1) + 1 < n := by omega
      simp only [show 0 < n - 1 - (k + 1) by omega, ↓reduceDIte, hlt, hk1, mul_zero,
        add_zero] at hrow
      rw [show (⟨n - 1 - (k + 1) + 1, hlt⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ from
        Fin.ext (by dsimp; omega), hk0, mul_zero, add_zero] at hrow
      have hres := (mul_eq_zero.mp hrow).resolve_left (he ⟨n - 1 - (k + 1) - 1, by omega⟩)
      rwa [show (⟨n - 1 - (k + 1) - 1, by omega⟩ : Fin n) = ⟨n - 1 - (k + 2), by omega⟩ from
        Fin.ext (by dsimp; omega)] at hres
  exact funext fun i ↦ by
    have h1 := hzero (n - 1 - i.1) (by omega)
    rwa [show (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i from
      Fin.ext (by dsimp; omega)] at h1

private lemma exists_smul_eq_of_symTridiag_mulVec {n : ℕ} {d : Fin n → ℝ}
    {e : Fin (n - 1) → ℝ} (he : ∀ i : Fin (n - 1), e i ≠ 0) {μ : ℝ} {v₁ v₂ : Fin n → ℝ}
    (hv₁ : symTridiag n d e *ᵥ v₁ = μ • v₁) (hv₂ : symTridiag n d e *ᵥ v₂ = μ • v₂)
    (hne : v₂ ≠ 0) : ∃ c : ℝ, v₁ = c • v₂ := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, Subsingleton.elim _ _⟩
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    have hv₂0 : v₂ ⟨0, hn0⟩ ≠ 0 := fun h ↦
      hne (eq_zero_of_symTridiag_mulVec_eq_smul_of_zero he hn0 hv₂ h)
    set c := v₁ ⟨0, hn0⟩ / v₂ ⟨0, hn0⟩
    have hdiff : symTridiag n d e *ᵥ (v₁ - c • v₂) = μ • (v₁ - c • v₂) := by
      rw [mulVec_sub, mulVec_smul, hv₁, hv₂, smul_sub, smul_comm c μ v₂]
    have h0 : (v₁ - c • v₂) ⟨0, hn0⟩ = 0 := by simp [c, div_mul_cancel₀ _ hv₂0]
    exact ⟨c, sub_eq_zero.mp (eq_zero_of_symTridiag_mulVec_eq_smul_of_zero he hn0 hdiff h0)⟩

/-- Every eigenspace of an unreduced symmetric tridiagonal matrix has dimension at most `1`. -/
theorem finrank_eigenspace_symTridiag_le_one {n : ℕ} {d : Fin n → ℝ}
    {e : Fin (n - 1) → ℝ} (he : ∀ i : Fin (n - 1), e i ≠ 0) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (symTridiag n d e)) μ) ≤ 1 := by
  rw [finrank_le_one_iff]
  by_cases hbot : Module.End.eigenspace (Matrix.toLin' (symTridiag n d e)) μ = ⊥
  · refine ⟨0, fun v ↦ ⟨0, ?_⟩⟩
    have hv0 : (v : Fin n → ℝ) = 0 := by simpa [hbot] using v.2
    ext; simp [hv0]
  · obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    refine ⟨⟨w, hw_mem⟩, fun v ↦ ?_⟩
    have hv_eig : symTridiag n d e *ᵥ (v : Fin n → ℝ) = μ • (v : Fin n → ℝ) := by
      simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply'] using v.2
    have hw_eig : symTridiag n d e *ᵥ w = μ • w := by
      simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply'] using hw_mem
    obtain ⟨c, hc⟩ := exists_smul_eq_of_symTridiag_mulVec he hv_eig hw_eig hw_ne
    exact ⟨c, Subtype.ext hc.symm⟩

private lemma eigenvector_eigenvalues₀ {n : ℕ} (d : Fin n → ℝ) (e : Fin (n - 1) → ℝ)
    (k : Fin (Fintype.card (Fin n))) :
    let hS : (symTridiag n d e).IsHermitian := isHermitian_symTridiag n d e
    let ek : Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k
    let v := (hS.eigenvectorBasis ek).ofLp
    v ≠ 0 ∧ symTridiag n d e *ᵥ v = hS.eigenvalues₀ k • v := by
  dsimp only
  have hS : (symTridiag n d e).IsHermitian := isHermitian_symTridiag n d e
  set ek : Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h1 := hS.eigenvectorBasis.norm_eq_one ek
    rw [show hS.eigenvectorBasis ek = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
    exact zero_ne_one h1
  · rw [← IsHermitian.eigenvalues_apply_equivOfCardEq hS k]
    exact hS.mulVec_eigenvectorBasis ek

/-- The descending eigenvalues `eigenvalues₀` of an unreduced symmetric tridiagonal matrix are
strictly decreasing (`StrictAnti`). -/
theorem strictAnti_eigenvalues₀_symTridiag {n : ℕ} {d : Fin n → ℝ} {e : Fin (n - 1) → ℝ}
    (he : ∀ i : Fin (n - 1), e i ≠ 0) :
    StrictAnti (isHermitian_symTridiag n d e).eigenvalues₀ := by
  have hS : (symTridiag n d e).IsHermitian := isHermitian_symTridiag n d e
  intro i j hij
  refine lt_of_le_of_ne (hS.eigenvalues₀_antitone hij.le) fun heq ↦ ?_
  set eEquiv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hvi := eigenvector_eigenvalues₀ d e i
  have hvj := eigenvector_eigenvalues₀ d e j
  dsimp only at hvi hvj
  rw [heq] at hvj
  obtain ⟨c, hc⟩ := exists_smul_eq_of_symTridiag_mulVec he hvj.2 hvi.2 hvi.1
  have hbasis : hS.eigenvectorBasis (eEquiv j) = c • hS.eigenvectorBasis (eEquiv i) :=
    WithLp.ofLp_injective 2 hc
  have hne_ij : eEquiv j ≠ eEquiv i := fun h ↦ hij.ne (eEquiv.injective h).symm
  have horth : ⟪hS.eigenvectorBasis (eEquiv j), hS.eigenvectorBasis (eEquiv i)⟫_ℝ = 0 :=
    hS.eigenvectorBasis.orthonormal.2 hne_ij
  rw [hbasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hS.eigenvectorBasis.orthonormal.1 (eEquiv i), one_pow, mul_one] at horth
  rw [horth, zero_smul] at hc
  exact hvj.1 hc

/-- The ascending eigenvalues `eigenvaluesInc` of an unreduced symmetric tridiagonal matrix are
strictly increasing (`StrictMono`). -/
theorem strictMono_eigenvaluesInc_symTridiag {n : ℕ} {d : Fin n → ℝ} {e : Fin (n - 1) → ℝ}
    (he : ∀ i : Fin (n - 1), e i ≠ 0) :
    StrictMono (isHermitian_symTridiag n d e).eigenvaluesInc := by
  intro i j hij
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def]
  exact strictAnti_eigenvalues₀_symTridiag he (Fin.rev_lt_rev.mpr hij)

/-- Factorization of the characteristic polynomial of any `symTridiag n d e` over its ascending
eigenvalues `eigenvaluesInc`. -/
theorem charpoly_symTridiag_eq_prod_eigenvaluesInc (n : ℕ) (d : Fin n → ℝ)
    (e : Fin (n - 1) → ℝ) :
    (symTridiag n d e).charpoly =
      ∏ j : Fin n, (Polynomial.X -
        Polynomial.C ((isHermitian_symTridiag n d e).eigenvaluesInc
          (Fin.cast (Fintype.card_fin n).symm j))) := by
  have hS : (symTridiag n d e).IsHermitian := isHermitian_symTridiag n d e
  rw [hS.charpoly_eq]
  let eqv : Fin n ≃ Fin n :=
    (finCongr (Fintype.card_fin n).symm).trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))
  refine (Fintype.prod_equiv eqv _ _ fun k ↦ ?_).symm
  have heq : eqv k =
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
        (Fin.cast (Fintype.card_fin n).symm k).rev := rfl
  rw [heq, IsHermitian.eigenvaluesInc_def,
    IsHermitian.eigenvalues_apply_equivOfCardEq hS (Fin.cast (Fintype.card_fin n).symm k).rev]
  rfl

/-- Characteristic equation equivalence for any symmetric tridiagonal matrix:
`det (S - Λ • 1) = 0 ↔ ∃ j, Λ = eigenvaluesInc j`. -/
theorem det_symTridiag_sub_smul_eq_zero_iff (n : ℕ) (d : Fin n → ℝ)
    (e : Fin (n - 1) → ℝ) (Λ : ℝ) :
    (symTridiag n d e - Λ • 1).det = 0 ↔
      ∃ j : Fin (Fintype.card (Fin n)),
        Λ = (isHermitian_symTridiag n d e).eigenvaluesInc j := by
  have hneg : symTridiag n d e - Λ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      -(Matrix.scalar (Fin n) Λ - symTridiag n d e) := by
    ext i j
    rw [Matrix.neg_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, diagonal_apply]
    split_ifs <;> ring
  rw [hneg, det_neg, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)),
    ← eval_charpoly, charpoly_symTridiag_eq_prod_eigenvaluesInc, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (Fintype.card_fin n).symm j, hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨Fin.cast (Fintype.card_fin n) j, by simpa using hj⟩⟩

/-- The roots multiset of the characteristic polynomial of an unreduced symmetric tridiagonal
matrix has no duplicates. -/
theorem nodup_roots_charpoly_symTridiag {n : ℕ} {d : Fin n → ℝ} {e : Fin (n - 1) → ℝ}
    (he : ∀ i : Fin (n - 1), e i ≠ 0) :
    (symTridiag n d e).charpoly.roots.Nodup := by
  have hS : (symTridiag n d e).IsHermitian := isHermitian_symTridiag n d e
  rw [hS.roots_charpoly_eq_eigenvalues₀]
  exact Multiset.Nodup.map (strictAnti_eigenvalues₀_symTridiag he).injective Finset.univ.nodup

/-- The characteristic polynomial of any `symTridiag n d e` has `n` real roots counted with
multiplicity. -/
theorem card_roots_charpoly_symTridiag (n : ℕ) (d : Fin n → ℝ) (e : Fin (n - 1) → ℝ) :
    (symTridiag n d e).charpoly.roots.card = n := by
  have hS : (symTridiag n d e).IsHermitian := isHermitian_symTridiag n d e
  rw [hS.roots_charpoly_eq_eigenvalues₀, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

section StrictInterlacing

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Strict single-step (codimension-one) eigenvalue interlacing: `|m| + 1 = |n|` and
`λᵢ(A) < λᵢ(B) < λ_{i+1}(A)` for all `i : Fin |m|`. -/
def StrictStepInterlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) : Prop :=
  ∃ hcard : Fintype.card m + 1 = Fintype.card n, ∀ i : Fin (Fintype.card m),
    hA.eigenvaluesInc (Fin.cast hcard i.castSucc) < hB.eigenvaluesInc i ∧
    hB.eigenvaluesInc i < hA.eigenvaluesInc (Fin.cast hcard i.succ)

/-- Definitional expansion of `Matrix.StrictStepInterlaces`. -/
theorem strictStepInterlaces_def {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) :
    StrictStepInterlaces hB hA =
      (∃ hcard : Fintype.card m + 1 = Fintype.card n, ∀ i : Fin (Fintype.card m),
        hA.eigenvaluesInc (Fin.cast hcard i.castSucc) < hB.eigenvaluesInc i ∧
        hB.eigenvaluesInc i < hA.eigenvaluesInc (Fin.cast hcard i.succ)) := by rfl

@[simp, grind =]
theorem strictStepInterlaces_iff {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    (hB : B.IsHermitian) (hA : A.IsHermitian) :
    StrictStepInterlaces hB hA ↔
      ∃ hcard : Fintype.card m + 1 = Fintype.card n, ∀ i : Fin (Fintype.card m),
        hA.eigenvaluesInc (Fin.cast hcard i.castSucc) < hB.eigenvaluesInc i ∧
        hB.eigenvaluesInc i < hA.eigenvaluesInc (Fin.cast hcard i.succ) := by
  rw [strictStepInterlaces_def]

theorem StrictStepInterlaces.card_succ_eq {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : StrictStepInterlaces hB hA) :
    Fintype.card m + 1 = Fintype.card n := h.1

theorem StrictStepInterlaces.lt_eigenvaluesInc {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : StrictStepInterlaces hB hA)
    (i : Fin (Fintype.card m)) :
    hA.eigenvaluesInc (Fin.cast h.card_succ_eq i.castSucc) < hB.eigenvaluesInc i := (h.2 i).1

theorem StrictStepInterlaces.eigenvaluesInc_lt {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : StrictStepInterlaces hB hA)
    (i : Fin (Fintype.card m)) :
    hB.eigenvaluesInc i < hA.eigenvaluesInc (Fin.cast h.card_succ_eq i.succ) := (h.2 i).2

/-- Strict single-step interlacing implies non-strict `StepInterlaces`. -/
theorem StrictStepInterlaces.stepInterlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : StrictStepInterlaces hB hA) :
    StepInterlaces hB hA :=
  ⟨h.card_succ_eq, fun i ↦ ⟨(h.lt_eigenvaluesInc i).le, (h.eigenvaluesInc_lt i).le⟩⟩

/-- Strict single-step interlacing implies general `Interlaces`. -/
theorem StrictStepInterlaces.interlaces {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : StrictStepInterlaces hB hA) :
    Interlaces hB hA :=
  h.stepInterlaces.interlaces

end StrictInterlacing

private lemma submatrix_castSucc_symTridiag (m : ℕ) (d : Fin (m + 1) → ℝ) (e : Fin m → ℝ) :
    (symTridiag (m + 1) d e).submatrix Fin.castSucc Fin.castSucc =
      symTridiag m (fun i ↦ d i.castSucc) (fun i ↦ e ⟨i.1, by omega⟩) := by
  ext i j; rw [submatrix_apply, symTridiag_def, symTridiag_def]
  simp only [of_apply, Fin.val_castSucc, Fin.castSucc_inj]

/-- No eigenvalue of the leading `m × m` principal submatrix of an unreduced `(m + 1) × (m + 1)`
symmetric tridiagonal matrix can coincide with an eigenvalue of the full matrix. -/
theorem symTridiag_no_common_eigenvalue_leading_submatrix {m : ℕ} (d : Fin (m + 1) → ℝ)
    (e : Fin m → ℝ) (he : ∀ i : Fin m, e i ≠ 0)
    (i : Fin (Fintype.card (Fin m))) (j : Fin (Fintype.card (Fin (m + 1)))) :
    (isHermitian_symTridiag m (fun r ↦ d r.castSucc)
      (fun r ↦ e ⟨r.1, by omega⟩)).eigenvaluesInc i ≠
      (isHermitian_symTridiag (m + 1) d e).eigenvaluesInc j := by
  intro heq
  set dm : Fin m → ℝ := fun r ↦ d r.castSucc
  set em : Fin (m - 1) → ℝ := fun r ↦ e ⟨r.1, by omega⟩
  have hm : 0 < m := by
    have hlt : (i : ℕ) < m := by simpa [Fintype.card_fin] using i.2
    omega
  have hem : ∀ r : Fin (m - 1), em r ≠ 0 := fun r ↦ he ⟨r.1, by omega⟩
  let hSm : (symTridiag m dm em).IsHermitian := isHermitian_symTridiag m dm em
  let hSn : (symTridiag (m + 1) d e).IsHermitian := isHermitian_symTridiag (m + 1) d e
  set μ : ℝ := hSm.eigenvaluesInc i
  have hwi := eigenvector_eigenvalues₀ dm em i.rev
  have hui := eigenvector_eigenvalues₀ d e j.rev
  dsimp only at hwi hui
  let w := (hSm.eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))) i.rev)).ofLp
  let u := (hSn.eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1)))) j.rev)).ofLp
  have hw_ne : w ≠ 0 := hwi.1
  have hu_ne : u ≠ 0 := hui.1
  have hw_eig : symTridiag m dm em *ᵥ w = μ • w :=
    hwi.2.trans (congrArg (· • w) (IsHermitian.eigenvaluesInc_def hSm i).symm)
  have hu_eig : symTridiag (m + 1) d e *ᵥ u = μ • u :=
    hui.2.trans (congrArg (· • u) ((IsHermitian.eigenvaluesInc_def hSn j).symm.trans heq.symm))
  set wExt : Fin (m + 1) → ℝ := fun k ↦ if hk : k.1 < m then w ⟨k.1, hk⟩ else 0
  have hmul : (symTridiag (m + 1) d e - μ • 1) *ᵥ wExt =
      Pi.single (Fin.last m) (e ⟨m - 1, by omega⟩ * w ⟨m - 1, by omega⟩) := by
    ext k
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      symTridiag_mulVec_eq]
    by_cases hk : k.1 < m
    · have hne_last : k ≠ Fin.last m := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Pi.single_eq_of_ne hne_last]
      have hrow := congrFun hw_eig ⟨k.1, hk⟩
      rw [symTridiag_mulVec_eq, Pi.smul_apply, smul_eq_mul] at hrow
      have hL : (if h₁ : 0 < k.1 then e ⟨k.1 - 1, by omega⟩ * wExt ⟨k.1 - 1, by omega⟩ else 0) =
          if h₁ : 0 < k.1 then em ⟨k.1 - 1, by omega⟩ * w ⟨k.1 - 1, by omega⟩ else 0 := by
        split_ifs with hk0 <;> [simp [wExt, em, show k.1 - 1 < m by omega]; rfl]
      have hD : d k * wExt k = dm ⟨k.1, hk⟩ * w ⟨k.1, hk⟩ := by simp [wExt, hk, dm, Fin.castSucc]
      have hR : (if h₂ : k.1 + 1 < m + 1 then e ⟨k.1, by omega⟩ * wExt ⟨k.1 + 1, h₂⟩ else 0) =
          if h₂ : k.1 + 1 < m then em ⟨k.1, by omega⟩ * w ⟨k.1 + 1, h₂⟩ else 0 := by
        by_cases hkm : k.1 + 1 < m
        · simp [show k.1 + 1 < m + 1 by omega, hkm, wExt, em]
        · split_ifs with hk1 <;> [simp [wExt, show k.1 + 1 = m by omega]; rfl]
      have hwExt_k : wExt k = w ⟨k.1, hk⟩ := by simp [wExt, hk]
      rw [hL, hD, hR, hwExt_k, hrow, sub_self]
    · have hk_eq : k = Fin.last m := Fin.ext (by dsimp; omega)
      subst hk_eq
      simp only [Pi.single_eq_same, Fin.val_last, hm, ↓reduceDIte, wExt, lt_irrefl, mul_zero,
        add_zero, sub_zero, show m - 1 < m from Nat.sub_lt hm Nat.one_pos]
  have hdot1 : u ⬝ᵥ ((symTridiag (m + 1) d e - μ • 1) *ᵥ wExt) =
      u (Fin.last m) * (e ⟨m - 1, by omega⟩ * w ⟨m - 1, by omega⟩) := by
    rw [hmul, dotProduct_single]
  have hdot2 : u ⬝ᵥ ((symTridiag (m + 1) d e - μ • 1) *ᵥ wExt) = 0 := by
    have hsymm : (symTridiag (m + 1) d e - μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))ᵀ =
        symTridiag (m + 1) d e - μ • 1 := by
      rw [transpose_sub, symTridiag_transpose, transpose_smul, transpose_one]
    have hTu : u ᵥ* (symTridiag (m + 1) d e - μ • 1) = 0 := by
      rw [← Matrix.mulVec_transpose, hsymm, sub_mulVec, smul_mulVec, one_mulVec, hu_eig, sub_self]
    rw [dotProduct_mulVec, hTu, zero_dotProduct]
  rcases mul_eq_zero.mp (hdot1.symm.trans hdot2) with hu_last | hew
  · exact hu_ne (eq_zero_of_symTridiag_mulVec_eq_smul_of_last (n := m + 1) he (Nat.succ_pos m)
      hu_eig (by simpa [Fin.last] using hu_last))
  · exact hw_ne (eq_zero_of_symTridiag_mulVec_eq_smul_of_last (n := m) hem hm hw_eig
      ((mul_eq_zero.mp hew).resolve_left (he ⟨m - 1, by omega⟩)))

/-- **Strict Cauchy interlacing for unreduced `symTridiag`**: the leading `m × m` principal
submatrix strictly single-step interlaces `symTridiag (m + 1) d e`. -/
theorem strictStepInterlaces_symTridiag {m : ℕ} (d : Fin (m + 1) → ℝ) (e : Fin m → ℝ)
    (he : ∀ i : Fin m, e i ≠ 0) :
    StrictStepInterlaces
      (isHermitian_symTridiag m (fun i ↦ d i.castSucc) (fun i ↦ e ⟨i.1, by omega⟩))
      (isHermitian_symTridiag (m + 1) d e) := by
  set dm : Fin m → ℝ := fun i ↦ d i.castSucc
  set em : Fin (m - 1) → ℝ := fun i ↦ e ⟨i.1, by omega⟩
  have hSm : (symTridiag m dm em).IsHermitian := isHermitian_symTridiag m dm em
  have hSn : (symTridiag (m + 1) d e).IsHermitian := isHermitian_symTridiag (m + 1) d e
  have hinter : Interlaces (hSn.submatrix Fin.castSuccEmb) hSn :=
    Interlaces.submatrix hSn Fin.castSuccEmb
  have hcongr : (hSn.submatrix Fin.castSuccEmb).eigenvaluesInc = hSm.eigenvaluesInc :=
    IsHermitian.eigenvaluesInc_congr (submatrix_castSucc_symTridiag m d e) _ hSm
  have hinter' : Interlaces hSm hSn := by
    refine ⟨hinter.card_le, fun i ↦ ?_⟩
    have hi := hinter.2 i
    rwa [hcongr] at hi
  have hcard : Fintype.card (Fin m) + 1 = Fintype.card (Fin (m + 1)) := by simp
  have hstep : StepInterlaces hSm hSn :=
    (stepInterlaces_iff_card_succ_eq_and_interlaces hSm hSn).mpr ⟨hcard, hinter'⟩
  refine ⟨hstep.1, fun i ↦ ?_⟩
  have hi := hstep.2 i
  exact ⟨lt_of_le_of_ne hi.1 (symTridiag_no_common_eigenvalue_leading_submatrix d e he i
      (Fin.cast hstep.1 i.castSucc)).symm,
    lt_of_le_of_ne hi.2 (symTridiag_no_common_eigenvalue_leading_submatrix d e he i
      (Fin.cast hstep.1 i.succ))⟩

/-- Parameterized `m + 1 = n` form of `strictStepInterlaces_symTridiag`. -/
theorem strictStepInterlaces_symTridiag_of_add_one {m n : ℕ} (hmn : m + 1 = n)
    (d : Fin n → ℝ) (e : Fin (n - 1) → ℝ) (he : ∀ i : Fin (n - 1), e i ≠ 0) :
    StrictStepInterlaces
      (isHermitian_symTridiag m (fun i ↦ d ⟨i.1, by omega⟩) (fun i ↦ e ⟨i.1, by omega⟩))
      (isHermitian_symTridiag n d e) := by
  subst hmn; exact strictStepInterlaces_symTridiag d e he

end UnreducedSymTridiag

/-! ### 3. Arscott's Theorem for Sign-Symmetric Tridiagonal Matrices -/

section Arscott

/-- Characteristic equation equivalence for a real sign-symmetric tridiagonal matrix:
`det (tridiagonalMatrix a (fun i ↦ b i - Λ) c n) = 0 ↔ ∃ j, Λ = eigenvaluesInc j`. -/
theorem det_tridiagonalMatrix_sub_smul_eq_zero_iff (n : ℕ) (a b c : ℕ → ℝ) (Λ : ℝ)
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalMatrix a (fun i ↦ b i - Λ) c n).det = 0 ↔
      ∃ j : Fin (Fintype.card (Fin n)),
        Λ = (isHermitian_symTridiag n (fun i ↦ b i.1)
          (fun i ↦ signSymOffDiag a c i.1)).eigenvaluesInc j := by
  rw [det_tridiagonalMatrix_sub_smul n a b c Λ hac, det_symTridiag_sub_smul_eq_zero_iff]

/-- Complex characteristic equation equivalence for a real sign-symmetric tridiagonal matrix:
every complex root of `(tridiagonalMatrix ...).det = 0` is a real eigenvalue of the symmetrized
matrix. -/
theorem det_tridiagonalMatrix_complex_sub_smul_eq_zero_iff (n : ℕ) (a b c : ℕ → ℝ) (Λ : ℂ)
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    (tridiagonalMatrix (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ) - Λ)
        (fun i ↦ (c i : ℂ)) n).det = 0 ↔
      ∃ j : Fin (Fintype.card (Fin n)),
        Λ = ((isHermitian_symTridiag n (fun i ↦ b i.1)
          (fun i ↦ signSymOffDiag a c i.1)).eigenvaluesInc j : ℂ) := by
  set Tc : Matrix (Fin n) (Fin n) ℂ := (tridiagonalMatrix a b c n).map Complex.ofRealHom
  have hmat : tridiagonalMatrix (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ) - Λ)
      (fun i ↦ (c i : ℂ)) n = -(Matrix.scalar (Fin n) Λ - Tc) := by
    rw [← tridiagonalMatrix_sub_smul]
    have hmap : tridiagonalMatrix (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ))
        (fun i ↦ (c i : ℂ)) n = Tc := (map_tridiagonalMatrix Complex.ofRealHom a b c n).symm
    rw [hmap]
    ext i j
    rw [Matrix.neg_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, diagonal_apply]
    split_ifs <;> ring
  have hcp : Tc.charpoly =
      ∏ j : Fin n, (Polynomial.X -
        Polynomial.C ((isHermitian_symTridiag n (fun i ↦ b i.1)
          (fun i ↦ signSymOffDiag a c i.1)).eigenvaluesInc
            (Fin.cast (Fintype.card_fin n).symm j) : ℂ)) := by
    rw [show Tc = (tridiagonalMatrix a b c n).map Complex.ofRealHom from rfl,
      charpoly_map, charpoly_tridiagonalMatrix_eq_symTridiag n a b c hac,
      charpoly_symTridiag_eq_prod_eigenvaluesInc, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hmat, det_neg, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)),
    ← eval_charpoly, hcp, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (Fintype.card_fin n).symm j, hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨Fin.cast (Fintype.card_fin n) j, by simpa using hj⟩⟩

private lemma arscott_eigenvaluesInc_spec (n : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    let hS := isHermitian_symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1)
    let μ : Fin n → ℝ := fun j ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)
    StrictMono μ ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c n).det = 0 ↔ ∃ j : Fin n, Λ = μ j) ∧
      (tridiagonalMatrix a b c n).charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (μ j)) ∧
      (∀ Λ : ℂ, (tridiagonalMatrix (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ) - Λ)
          (fun i ↦ (c i : ℂ)) n).det = 0 → ∃! j : Fin n, Λ = (μ j : ℂ)) := by
  have hS : (symTridiag n (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1)).IsHermitian :=
    isHermitian_symTridiag n _ _
  let μ : Fin n → ℝ := fun j ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)
  have he : ∀ i : Fin (n - 1), signSymOffDiag a c i.1 ≠ 0 :=
    fun i ↦ signSymOffDiag_ne_zero (hac i.1 (by omega))
  have hmono : StrictMono μ := fun _ _ hij ↦
    strictMono_eigenvaluesInc_symTridiag he (Fin.lt_def.mpr (Fin.lt_def.mp hij))
  refine ⟨hmono, ?_, ?_, ?_⟩
  · intro Λ
    rw [det_tridiagonalMatrix_sub_smul_eq_zero_iff n a b c Λ hac]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (Fintype.card_fin n) j,
        hj.trans (congrArg hS.eigenvaluesInc (Fin.ext rfl))⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.cast (Fintype.card_fin n).symm j, hj⟩⟩
  · rw [charpoly_tridiagonalMatrix_eq_symTridiag n a b c hac,
      charpoly_symTridiag_eq_prod_eigenvaluesInc]
  · intro Λ hdet
    rw [det_tridiagonalMatrix_complex_sub_smul_eq_zero_iff n a b c Λ hac] at hdet
    obtain ⟨j, hj⟩ := hdet
    refine ⟨Fin.cast (Fintype.card_fin n) j,
      hj.trans (congrArg (fun r : ℝ ↦ (r : ℂ)) (congrArg hS.eigenvaluesInc (Fin.ext rfl))),
      fun k hk ↦ ?_⟩
    have hreal : (μ k : ℂ) = (μ (Fin.cast (Fintype.card_fin n) j) : ℂ) := by
      rw [← hk]; exact hj.trans (congrArg (fun r : ℝ ↦ (r : ℂ))
        (congrArg hS.eigenvaluesInc (Fin.ext rfl)))
    exact hmono.injective (Complex.ofReal_injective hreal)

/-- **Arscott's distinct real roots theorem**: for any real sign-symmetric tridiagonal matrix
`tridiagonalMatrix a b c n` (`0 < a i * c i` for `i + 1 < n`), there exist `n` strictly
increasing real eigenvalues `μ : Fin n → ℝ` characterizing all real and complex roots of the
shifted determinant and factoring `charpoly` into distinct linear factors. -/
theorem arscott_distinct_real_roots (n : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ i, i + 1 < n → 0 < a i * c i) :
    ∃ μ : Fin n → ℝ, StrictMono μ ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c n).det = 0 ↔ ∃ j : Fin n, Λ = μ j) ∧
      (tridiagonalMatrix a b c n).charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (μ j)) ∧
      (∀ Λ : ℂ, (tridiagonalMatrix (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ) - Λ)
          (fun i ↦ (c i : ℂ)) n).det = 0 → ∃! j : Fin n, Λ = (μ j : ℂ)) :=
  ⟨_, arscott_eigenvaluesInc_spec n a b c hac⟩

/-- **Arscott's `(N + 1) × (N + 1)` theorem with strict principal-minor interlacing**:
for `∀ i < N, 0 < a i * c i`, the `N + 1` real roots `μ` of `tridiagonalMatrix a (b - Λ) c (N + 1)`
and the `N` real roots `ν` of the leading `N × N` minor satisfy `μ i.castSucc < ν i < μ i.succ`
for every `i : Fin N`. -/
theorem arscott_succ_strict_interlacing (N : ℕ) (a b c : ℕ → ℝ)
    (hac : ∀ i < N, 0 < a i * c i) :
    ∃ (μ : Fin (N + 1) → ℝ) (ν : Fin N → ℝ),
      StrictMono μ ∧ StrictMono ν ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c (N + 1)).det = 0 ↔
        ∃ j : Fin (N + 1), Λ = μ j) ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c N).det = 0 ↔
        ∃ i : Fin N, Λ = ν i) ∧
      (tridiagonalMatrix a b c (N + 1)).charpoly =
        ∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (μ j)) ∧
      (tridiagonalMatrix a b c N).charpoly =
        ∏ i : Fin N, (Polynomial.X - Polynomial.C (ν i)) ∧
      (∀ Λ : ℂ, (tridiagonalMatrix (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ) - Λ)
          (fun i ↦ (c i : ℂ)) (N + 1)).det = 0 → ∃! j : Fin (N + 1), Λ = (μ j : ℂ)) ∧
      (∀ i : Fin N, μ i.castSucc < ν i ∧ ν i < μ i.succ) := by
  have hacN1 : ∀ i, i + 1 < N + 1 → 0 < a i * c i := fun i hi ↦ hac i (by omega)
  have hacN : ∀ i, i + 1 < N → 0 < a i * c i := fun i hi ↦ hac i (by omega)
  obtain ⟨hμ, hdetN1, hcpN1, hcxN1⟩ := arscott_eigenvaluesInc_spec (N + 1) a b c hacN1
  obtain ⟨hν, hdetN, hcpN, _⟩ := arscott_eigenvaluesInc_spec N a b c hacN
  have heN1 : ∀ i : Fin N, signSymOffDiag a c i.1 ≠ 0 :=
    fun i ↦ signSymOffDiag_ne_zero (hac i.1 i.2)
  have hinter : StrictStepInterlaces
      (isHermitian_symTridiag N (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1))
      (isHermitian_symTridiag (N + 1) (fun i ↦ b i.1) (fun i ↦ signSymOffDiag a c i.1)) :=
    strictStepInterlaces_symTridiag (fun i : Fin (N + 1) ↦ b i.1)
      (fun i : Fin N ↦ signSymOffDiag a c i.1) heN1
  refine ⟨_, _, hμ, hν, hdetN1, hdetN, hcpN1, hcpN, hcxN1, fun i ↦ ?_⟩
  set i' : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm i
  have hlow := hinter.lt_eigenvaluesInc i'
  have hhigh := hinter.eigenvaluesInc_lt i'
  have hcastL : Fin.cast hinter.card_succ_eq i'.castSucc =
      Fin.cast (Fintype.card_fin (N + 1)).symm i.castSucc := Fin.ext rfl
  have hcastR : Fin.cast hinter.card_succ_eq i'.succ =
      Fin.cast (Fintype.card_fin (N + 1)).symm i.succ := Fin.ext rfl
  rw [hcastL] at hlow; rw [hcastR] at hhigh; exact ⟨hlow, hhigh⟩

/-- **Three-term recurrence Sturm-root corollary**: if `u : ℕ → ℝ → ℝ` satisfies the
Arscott three-term recurrence `u 0 Λ = 1`, `u 1 Λ = b 0 - Λ`, and
`u (k + 2) Λ = (b (k + 1) - Λ) * u (k + 1) Λ - a k * c k * u k Λ` for `k + 2 ≤ N + 1`, then
the roots of `u (N + 1)` and `u N` exist, are all real and simple, and strictly interlace. -/
theorem arscott_three_term_recurrence_roots (N : ℕ) (a b c : ℕ → ℝ) (u : ℕ → ℝ → ℝ)
    (hac : ∀ i < N, 0 < a i * c i)
    (h0 : ∀ Λ, u 0 Λ = 1) (h1 : ∀ Λ, u 1 Λ = b 0 - Λ)
    (hrec : ∀ Λ k, k + 2 ≤ N + 1 →
      u (k + 2) Λ = (b (k + 1) - Λ) * u (k + 1) Λ - a k * c k * u k Λ) :
    ∃ (μ : Fin (N + 1) → ℝ) (ν : Fin N → ℝ),
      StrictMono μ ∧ StrictMono ν ∧
      (∀ Λ : ℝ, u (N + 1) Λ = 0 ↔ ∃ j : Fin (N + 1), Λ = μ j) ∧
      (∀ Λ : ℝ, u N Λ = 0 ↔ ∃ i : Fin N, Λ = ν i) ∧
      (∀ i : Fin N, μ i.castSucc < ν i ∧ ν i < μ i.succ) := by
  obtain ⟨μ, ν, hμ, hν, hdetN1, hdetN, _, _, _, hinter⟩ :=
    arscott_succ_strict_interlacing N a b c hac
  have heqN1 : ∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c (N + 1)).det = u (N + 1) Λ :=
    fun Λ ↦ det_tridiagonalMatrix_eq_of_threeTerm (u := fun k ↦ u k Λ) (h0 Λ) (fun _ ↦ h1 Λ)
      (hrec Λ)
  have heqN : ∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c N).det = u N Λ :=
    fun Λ ↦ det_tridiagonalMatrix_eq_of_threeTerm (u := fun k ↦ u k Λ) (h0 Λ) (fun _ ↦ h1 Λ)
      (fun k hk ↦ hrec Λ k (by omega))
  exact ⟨μ, ν, hμ, hν, fun Λ ↦ (heqN1 Λ ▸ hdetN1 Λ), fun Λ ↦ (heqN Λ ▸ hdetN Λ), hinter⟩

end Arscott

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma det_tridiagonalMatrix_two (a b c : ℕ → ℝ) :
    (tridiagonalMatrix a b c 2).det = b 0 * b 1 - a 0 * c 0 := by
  rw [det_tridiagonalMatrix_add_two a b c 0, det_tridiagonalMatrix_one,
    det_tridiagonalMatrix_zero]
  ring

private lemma det_tridiagonalMatrix_three (a b c : ℕ → ℝ) :
    (tridiagonalMatrix a b c 3).det =
      b 2 * (b 0 * b 1 - a 0 * c 0) - a 1 * c 1 * b 0 := by
  rw [det_tridiagonalMatrix_add_two a b c 1, det_tridiagonalMatrix_two, det_tridiagonalMatrix_one]

/-- **Positive asymmetric `Fin 2` witness**: with `a = fun _ ↦ 1`, `b = fun _ ↦ 3`,
`c = fun _ ↦ 4`, the matrix `tridiagonalMatrix a b c 2` is non-symmetric (`a 0 ≠ c 0`), satisfies
`0 < a 0 * c 0`, has distinct real eigenvalues `1 < 5`, and is strictly interlaced by its `1 × 1`
leading minor root `3` (`1 < 3 < 5`). -/
theorem exists_asymmetric_signSym_tridiagonal_fin_two_witness :
    ∃ a b c : ℕ → ℝ,
      0 < a 0 * c 0 ∧ a 0 ≠ c 0 ∧ ¬ (tridiagonalMatrix a b c 2).IsSymm ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 2).det = 0 ↔ Λ = 1 ∨ Λ = 5) ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 1).det = 0 ↔ Λ = 3) ∧
      (1 : ℝ) < 3 ∧ (3 : ℝ) < 5 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 3, fun _ ↦ 4, by norm_num, by norm_num, fun hsym ↦ ?_,
    fun Λ ↦ ?_, fun Λ ↦ ?_, by norm_num, by norm_num⟩
  · have h := congrFun (congrFun hsym 0) 1
    simp [Matrix.transpose_apply, tridiagonalMatrix_apply] at h
  · rw [det_tridiagonalMatrix_two]; dsimp only
    rw [show (3 - Λ) * (3 - Λ) - 1 * 4 = (Λ - 1) * (Λ - 5) by ring, mul_eq_zero, sub_eq_zero,
      sub_eq_zero]
  · rw [det_tridiagonalMatrix_one, sub_eq_zero, eq_comm]

/-- **Positive asymmetric `Fin 3` witness (including negative off-diagonal pairs)**: with
`a 0 = -1, c 0 = -4` (`a 0 * c 0 = 4 > 0`), `a 1 = 1, c 1 = 5` (`a 1 * c 1 = 5 > 0`), and `b = 0`,
`tridiagonalMatrix a b c 3` is non-symmetric, satisfies all sign-symmetry hypotheses, has three
distinct real roots `-3 < 0 < 3`, and its `2 × 2` leading minor has roots `-2 < 2` strictly
interlacing `-3 < -2 < 0 < 2 < 3`. -/
theorem exists_asymmetric_signSym_tridiagonal_fin_three_witness :
    ∃ a b c : ℕ → ℝ,
      (∀ i < 2, 0 < a i * c i ∧ a i ≠ c i) ∧
      ¬ (tridiagonalMatrix a b c 3).IsSymm ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 3).det = 0 ↔
        Λ = -3 ∨ Λ = 0 ∨ Λ = 3) ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 2).det = 0 ↔ Λ = -2 ∨ Λ = 2) ∧
      ((-3 : ℝ) < -2 ∧ (-2 : ℝ) < 0 ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) < 3) := by
  let a : ℕ → ℝ := fun i ↦ if i = 0 then -1 else 1
  let b : ℕ → ℝ := fun _ ↦ 0
  let c : ℕ → ℝ := fun i ↦ if i = 0 then -4 else 5
  refine ⟨a, b, c, fun i hi ↦ ?_, fun hsym ↦ ?_, fun Λ ↦ ?_, fun Λ ↦ ?_,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · interval_cases i <;> norm_num [a, c]
  · have h := congrFun (congrFun hsym 0) 1
    simp [Matrix.transpose_apply, tridiagonalMatrix_apply, a, c] at h
  · rw [det_tridiagonalMatrix_three]; dsimp only [a, b, c]; norm_num
    rw [show -(Λ * (Λ * Λ - 4)) + 5 * Λ = -(Λ * ((Λ + 3) * (Λ - 3))) by ring,
      neg_eq_zero, mul_eq_zero, mul_eq_zero]
    exact ⟨by rintro (rfl | h | h); exacts [Or.inr (Or.inl rfl), Or.inl (by linarith),
        Or.inr (Or.inr (by linarith))],
      by rintro (rfl | rfl | rfl) <;> norm_num⟩
  · rw [det_tridiagonalMatrix_two]; dsimp only [a, b, c]; norm_num
    rw [show Λ * Λ - 4 = (Λ + 2) * (Λ - 2) by ring, mul_eq_zero]
    exact ⟨by rintro (h | h); exacts [Or.inl (by linarith), Or.inr (by linarith)],
      by rintro (rfl | rfl) <;> norm_num⟩

/-- **Negative sharpness witness (zero off-diagonal product)**: when `a = 0`, `b = 0`, `c = 1`,
so `a 0 * c 0 = 0`, the upper-triangular `2 × 2` matrix `tridiagonalMatrix a b c 2` has
characteristic polynomial `X ^ 2` with a repeated root `0`, failing root simplicity and strict
distinctness. -/
theorem exists_zero_offDiag_tridiagonal_repeated_root_witness :
    ∃ a b c : ℕ → ℝ,
      a 0 * c 0 = 0 ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 2).det = Λ ^ 2) ∧
      (tridiagonalMatrix a b c 2).charpoly = Polynomial.X ^ 2 ∧
      ¬ (tridiagonalMatrix a b c 2).charpoly.roots.Nodup ∧
      ¬ ∃ μ : Fin 2 → ℝ, StrictMono μ ∧
        ∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 2).det = 0 ↔ ∃ j : Fin 2, Λ = μ j := by
  let a : ℕ → ℝ := fun _ ↦ 0
  let b : ℕ → ℝ := fun _ ↦ 0
  let c : ℕ → ℝ := fun _ ↦ 1
  have hdet : ∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 2).det = Λ ^ 2 := fun Λ ↦ by
    rw [det_tridiagonalMatrix_two]; dsimp only [a, b, c]; ring
  have hupper : (tridiagonalMatrix a b c 2).IsUpperTriangular := by
    intro i j hij; rw [tridiagonalMatrix_apply]; fin_cases i <;> fin_cases j <;> simp_all [a, b, c]
  have hcp : (tridiagonalMatrix a b c 2).charpoly = Polynomial.X ^ 2 := by
    rw [charpoly_of_isUpperTriangular _ hupper, Fin.prod_univ_two]
    simp [tridiagonalMatrix_apply, b, pow_two]
  refine ⟨a, b, c, by simp [a], hdet, hcp, ?_, ?_⟩
  · rw [hcp, Polynomial.roots_X_pow]
    intro hnd; have h0 := Multiset.nodup_iff_count_le_one.mp hnd 0; simp at h0
  · rintro ⟨μ, hmono, hiff⟩
    have h0 := (hiff (μ 0)).mpr ⟨0, rfl⟩
    have h1 := (hiff (μ 1)).mpr ⟨1, rfl⟩
    rw [hdet, sq_eq_zero_iff] at h0 h1
    exact (hmono (by decide : (0 : Fin 2) < 1)).ne (h0.trans h1.symm)

/-- **Negative sharpness witness (opposite off-diagonal signs)**: when `a = -1`, `b = 0`, `c = 1`,
so `a 0 * c 0 = -1 < 0`, the `2 × 2` shifted determinant equals `Λ ^ 2 + 1`, which has no real
roots. -/
theorem exists_neg_signSym_tridiagonal_no_real_root_witness :
    ∃ a b c : ℕ → ℝ,
      a 0 * c 0 < 0 ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 2).det = Λ ^ 2 + 1) ∧
      (∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 2).det ≠ 0) := by
  let a : ℕ → ℝ := fun _ ↦ -1
  let b : ℕ → ℝ := fun _ ↦ 0
  let c : ℕ → ℝ := fun _ ↦ 1
  have hdet : ∀ Λ : ℝ, (tridiagonalMatrix a (fun i ↦ b i - Λ) c 2).det = Λ ^ 2 + 1 := fun Λ ↦ by
    rw [det_tridiagonalMatrix_two]; dsimp only [a, b, c]; ring
  exact ⟨a, b, c, by norm_num [a, c], hdet, fun Λ ↦ by rw [hdet]; positivity⟩

end Witnesses

end Matrix
