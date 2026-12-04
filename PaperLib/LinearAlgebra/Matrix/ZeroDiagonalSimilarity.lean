/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fillmore's Zero-Diagonal Orthogonal Similarity Theorem

This module develops trace and symmetry preservation under orthogonal matrix conjugation, the
existence of isotropic unit vectors for real symmetric trace-zero matrices, orthonormal basis
extension to orthogonal matrices, and Fillmore's theorem (1969): a real symmetric matrix (and more
generally any real square matrix) is orthogonally similar to a matrix with zero diagonal if and
only if its trace is zero.

## Main declarations

* `Matrix.IsSymm.mul_mul_transpose`: symmetry preservation under matrix congruence.
* `Matrix.IsSymm.conj_orthogonalGroup`, `Matrix.IsSymm.transpose_conj_orthogonalGroup`: symmetry
  preservation under orthogonal conjugation.
* `Matrix.trace_conj_orthogonalGroup`, `Matrix.trace_transpose_mul_mul_orthogonalGroup`: trace
  invariance under orthogonal conjugation.
* `Matrix.transpose_mul_mul_apply_self`: quadratic-form formula
  `(Qᵀ * A * Q) i i = Q.col i ⬝ᵥ A *ᵥ Q.col i`.
* `Matrix.exists_unitVec_dotProduct_mulVec_eq_zero`: every real symmetric trace-zero matrix on a
  nonempty finite index type admits an isotropic unit vector.
* `Matrix.exists_orthogonalGroup_col_eq`, `Matrix.exists_orthogonalGroup_col_zero_eq`: extending a
  unit vector to a prescribed column (in particular column `0`) of an orthogonal matrix.
* `Matrix.IsSymm.exists_orthogonalGroup_conj_diag_eq_zero`: Fillmore's theorem on `Fin n` by
  induction on dimension.
* `Matrix.IsSymm.trace_eq_zero_iff_exists_orthogonalGroup_diag_eq_zero`: Fillmore's theorem for
  real symmetric matrices over arbitrary finite index types `[Fintype ι] [DecidableEq ι]`.
* `Matrix.trace_eq_zero_iff_exists_orthogonalGroup_diag_eq_zero`: extension to arbitrary real
  square matrices via symmetric/skew-symmetric decomposition.
* `Matrix.finTwoSwapOrthogonal_mem_orthogonalGroup`,
  `Matrix.finTwoSwapOrthogonal_conj_diagonal`,
  `Matrix.exists_isSymm_diag_ne_zero_orthogonalGroup_conj_diag_eq_zero`,
  `Matrix.exists_isSymm_trace_ne_zero_not_exists_orthogonalGroup_diag_eq_zero`: nontrivial positive
  and sharpness witnesses on `Fin 2`.
-/

public section

namespace Matrix

/-! ### Section 1: Orthogonal Conjugation Symmetry and Trace Invariance -/

section OrthogonalConjugation

/-- Congruence `B * A * Bᵀ` preserves matrix symmetry over a commutative semiring. -/
theorem IsSymm.mul_mul_transpose {m n R : Type*} [Fintype n] [CommSemiring R]
    {A : Matrix n n R} (hA : A.IsSymm) (B : Matrix m n R) :
    (B * A * Bᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

private lemma isSymm_transpose_mul_mul {m n R : Type*} [Fintype m] [CommSemiring R]
    {A : Matrix m m R} (hA : A.IsSymm) (B : Matrix m n R) :
    (Bᵀ * A * B).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Orthogonal conjugation `Q * A * Qᵀ` preserves matrix symmetry. -/
theorem IsSymm.conj_orthogonalGroup {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (Q : orthogonalGroup ι R) :
    ((Q : Matrix ι ι R) * A * (Q : Matrix ι ι R)ᵀ).IsSymm :=
  hA.mul_mul_transpose (Q : Matrix ι ι R)

/-- Orthogonal conjugation `Qᵀ * A * Q` preserves matrix symmetry. -/
theorem IsSymm.transpose_conj_orthogonalGroup {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {A : Matrix ι ι R} (hA : A.IsSymm) (Q : orthogonalGroup ι R) :
    ((Q : Matrix ι ι R)ᵀ * A * (Q : Matrix ι ι R)).IsSymm :=
  isSymm_transpose_mul_mul hA (Q : Matrix ι ι R)

/-- Orthogonal conjugation `Q * A * Qᵀ` preserves the matrix trace. -/
theorem trace_conj_orthogonalGroup {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (Q : orthogonalGroup ι R) (A : Matrix ι ι R) :
    ((Q : Matrix ι ι R) * A * (Q : Matrix ι ι R)ᵀ).trace = A.trace := by
  have hQ : (Q : Matrix ι ι R)ᵀ * (Q : Matrix ι ι R) = 1 :=
    (mem_orthogonalGroup_iff' ι R).1 Q.2
  rw [trace_mul_cycle, hQ, Matrix.one_mul]

/-- Orthogonal conjugation `Qᵀ * A * Q` preserves the matrix trace. -/
theorem trace_transpose_mul_mul_orthogonalGroup {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (Q : orthogonalGroup ι R) (A : Matrix ι ι R) :
    ((Q : Matrix ι ι R)ᵀ * A * (Q : Matrix ι ι R)).trace = A.trace := by
  have hQ : (Q : Matrix ι ι R) * (Q : Matrix ι ι R)ᵀ = 1 :=
    (mem_orthogonalGroup_iff ι R).1 Q.2
  rw [trace_mul_cycle, hQ, Matrix.one_mul]

/-- The `(i, i)` entry of `Qᵀ * A * Q` equals the quadratic form `Q.col i ⬝ᵥ A *ᵥ Q.col i`. -/
theorem transpose_mul_mul_apply_self {ι R : Type*} [Fintype ι] [Semiring R]
    (Q A : Matrix ι ι R) (i : ι) :
    (Qᵀ * A * Q) i i = Q.col i ⬝ᵥ (A *ᵥ Q.col i) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, col_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc]

end OrthogonalConjugation

/-! ### Section 2: Isotropic Unit Vector for Real Symmetric Trace-Zero Matrices -/

section IsotropicUnitVector

/-- Every real symmetric matrix of trace zero on a nonempty finite index type admits an isotropic
unit vector `u` satisfying `u ⬝ᵥ u = 1` and `u ⬝ᵥ A *ᵥ u = 0`. -/
theorem exists_unitVec_dotProduct_mulVec_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (htr : A.trace = 0) :
    ∃ u : ι → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ A *ᵥ u = 0 := by
  classical
  have hAH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hsum : ∑ i, hAH.eigenvalues i = 0 := by
    simpa using (hAH.trace_eq_sum_eigenvalues).symm.trans htr
  by_cases hall : ∀ i, hAH.eigenvalues i = 0
  · have hA0 : A = 0 := hAH.eigenvalues_eq_zero_iff.mp (funext hall)
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨Pi.single i₀ 1, ?_, ?_⟩
    · simp [dotProduct_single]
    · simp [hA0]
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hneg : ∃ i, hAH.eigenvalues i < 0 := by
      by_contra hnone
      push Not at hnone
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnone i).1 hsum
      exact hk (hzero k (Finset.mem_univ k))
    have hpos : ∃ j, 0 < hAH.eigenvalues j := by
      by_contra hnone
      push Not at hnone
      have hnegsum : ∑ j, -hAH.eigenvalues j = 0 := by
        simp [Finset.sum_neg_distrib, hsum]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hnone j)).1
        hnegsum
      exact hk (neg_eq_zero.mp (hzero k (Finset.mem_univ k)))
    obtain ⟨i, hi⟩ := hneg
    obtain ⟨j, hj⟩ := hpos
    have hij : i ≠ j := fun h ↦ by linarith [h ▸ hi, hj]
    let μ : ℝ := hAH.eigenvalues i
    let ν : ℝ := hAH.eigenvalues j
    have hdiff : 0 < ν - μ := by dsimp [μ, ν]; linarith
    let a : ℝ := Real.sqrt (ν / (ν - μ))
    let b : ℝ := Real.sqrt (-μ / (ν - μ))
    have ha_sq : a ^ 2 = ν / (ν - μ) := Real.sq_sqrt (div_nonneg hj.le hdiff.le)
    have hb_sq : b ^ 2 = -μ / (ν - μ) :=
      Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hi.le) hdiff.le)
    have hab_sum : a ^ 2 + b ^ 2 = 1 := by
      rw [ha_sq, hb_sq]
      field_simp [hdiff.ne']
      ring
    have hab_eig : a ^ 2 * μ + b ^ 2 * ν = 0 := by
      rw [ha_sq, hb_sq]
      field_simp [hdiff.ne']
      ring
    let vi : ι → ℝ := (hAH.eigenvectorBasis i).ofLp
    let vj : ι → ℝ := (hAH.eigenvectorBasis j).ofLp
    have hvi_norm : vi ⬝ᵥ vi = 1 := by
      have h : inner ℝ (hAH.eigenvectorBasis i) (hAH.eigenvectorBasis i) = 1 :=
        hAH.eigenvectorBasis.inner_eq_one i
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      exact h
    have hvj_norm : vj ⬝ᵥ vj = 1 := by
      have h : inner ℝ (hAH.eigenvectorBasis j) (hAH.eigenvectorBasis j) = 1 :=
        hAH.eigenvectorBasis.inner_eq_one j
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      exact h
    have hvij_orth : vi ⬝ᵥ vj = 0 := by
      have h := hAH.eigenvectorBasis.orthonormal.2 hij
      simpa [vi, vj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
    have hvji_orth : vj ⬝ᵥ vi = 0 := by rw [dotProduct_comm, hvij_orth]
    have hAvi : A *ᵥ vi = μ • vi := hAH.mulVec_eigenvectorBasis i
    have hAvj : A *ᵥ vj = ν • vj := hAH.mulVec_eigenvectorBasis j
    refine ⟨a • vi + b • vj, ?_, ?_⟩
    · simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hvi_norm, hvj_norm, hvij_orth, hvji_orth, mul_one, mul_zero, add_zero, zero_add]
      linear_combination hab_sum
    · simp only [mulVec_add, mulVec_smul, hAvi, hAvj, smul_smul, dotProduct_add, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hvi_norm, hvj_norm, hvij_orth, hvji_orth,
        mul_one, mul_zero, add_zero, zero_add]
      linear_combination hab_eig

end IsotropicUnitVector

/-! ### Section 3: Orthogonal Extension of a Unit Vector -/

section OrthogonalExtension

/-- Any unit vector `u : ι → ℝ` (`u ⬝ᵥ u = 1`) on a finite index type appears as column `i₀` of
an orthogonal matrix `Q : orthogonalGroup ι ℝ`. -/
theorem exists_orthogonalGroup_col_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∃ Q : orthogonalGroup ι ℝ, (Q : Matrix ι ι ℝ).col i₀ = u := by
  let s : Set ι := {i₀}
  let v : ι → EuclideanSpace ℝ ι := fun _ ↦ WithLp.toLp 2 u
  have hv_norm : ‖WithLp.toLp 2 u‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp, star_trivial, hu, Real.sqrt_one]
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    · simp [s, v, hv_norm]
    · exfalso
      apply hij
      ext
      simp only [s, Set.mem_singleton_iff] at hi hj
      exact hi.trans hj.symm
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let Qmat : Matrix ι ι ℝ := (EuclideanSpace.basisFun ι ℝ).toBasis.toMatrix b.toBasis
  have hQmem : Qmat ∈ orthogonalGroup ι ℝ :=
    (EuclideanSpace.basisFun ι ℝ).toMatrix_orthonormalBasis_mem_orthogonal b
  refine ⟨⟨Qmat, hQmem⟩, funext fun k ↦ ?_⟩
  have hbi₀ : b i₀ = WithLp.toLp 2 u := hb i₀ (Set.mem_singleton i₀)
  change Qmat k i₀ = u k
  simp [Qmat, Module.Basis.toMatrix_apply, hbi₀]

/-- Any unit vector `u : Fin (n + 1) → ℝ` (`u ⬝ᵥ u = 1`) appears as column `0` of an orthogonal
matrix `Q : orthogonalGroup (Fin (n + 1)) ℝ`. -/
theorem exists_orthogonalGroup_col_zero_eq {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∃ Q : orthogonalGroup (Fin (n + 1)) ℝ, (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).col 0 = u :=
  exists_orthogonalGroup_col_eq 0 hu

end OrthogonalExtension

/-! ### Section 4: Fillmore's Theorem (1969) -/

section FillmoreTheorem

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv := fun x ↦ by
    rcases x with i | i
    · fin_cases i
      rfl
    · rfl
  right_inv := Fin.cases rfl (fun _ ↦ rfl)

private def orthogonalBlockCons {n : ℕ} {R : Type*} [CommRing R]
    (Q : orthogonalGroup (Fin n) R) : orthogonalGroup (Fin (n + 1)) R :=
  ⟨(fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 (Q : Matrix (Fin n) (Fin n) R)).reindex
      (finOneSumEquiv n) (finOneSumEquiv n), by
    let e := finOneSumEquiv n
    let L := fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 (Q : Matrix (Fin n) (Fin n) R)
    rw [mem_orthogonalGroup_iff]
    have hQQ : (Q : Matrix (Fin n) (Fin n) R) * (Q : Matrix (Fin n) (Fin n) R)ᵀ = 1 :=
      (mem_orthogonalGroup_iff (Fin n) R).1 Q.2
    have hLL : L * Lᵀ = 1 := by
      simp [L, fromBlocks_transpose, fromBlocks_multiply, hQQ, fromBlocks_one]
    have hmul : (L.reindex e e) * (L.reindex e e)ᵀ = (L * Lᵀ).reindex e e := by
      rw [transpose_reindex]
      simp only [← coe_reindexRingEquiv R e, ← map_mul]
    rw [hmul, hLL]
    simp⟩

private lemma orthogonalBlockCons_conj_diag_zero {n : ℕ} {R : Type*} [CommRing R]
    (Q : orthogonalGroup (Fin n) R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ((orthogonalBlockCons Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * B *
      (orthogonalBlockCons Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R)ᵀ) 0 0 = B 0 0 := by
  let e := finOneSumEquiv n
  let Qmat := (Q : Matrix (Fin n) (Fin n) R)
  let L := fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 Qmat
  have hL : (orthogonalBlockCons Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = L.reindex e e := rfl
  have hLt : (orthogonalBlockCons Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R)ᵀ = Lᵀ.reindex e e := by
    rw [hL, transpose_reindex]
  have hB : B = (B.reindex e.symm e.symm).reindex e e := by simp
  have hconj : (L.reindex e e) * B * (Lᵀ.reindex e e) =
      (L * (B.reindex e.symm e.symm) * Lᵀ).reindex e e := by
    conv_lhs => rw [hB]
    simp only [← coe_reindexRingEquiv R e, ← map_mul]
  rw [hLt, hL, hconj]
  have he0 : e.symm 0 = Sum.inl 0 := rfl
  rw [reindex_apply, submatrix_apply, he0, ← fromBlocks_toBlocks (B.reindex e.symm e.symm)]
  simp [L, fromBlocks_transpose, fromBlocks_multiply]
  rfl

private lemma orthogonalBlockCons_conj_diag_succ {n : ℕ} {R : Type*} [CommRing R]
    (Q : orthogonalGroup (Fin n) R) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin n) :
    ((orthogonalBlockCons Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * B *
      (orthogonalBlockCons Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R)ᵀ) i.succ i.succ =
      ((Q : Matrix (Fin n) (Fin n) R) * B.submatrix Fin.succ Fin.succ *
        (Q : Matrix (Fin n) (Fin n) R)ᵀ) i i := by
  let e := finOneSumEquiv n
  let Qmat := (Q : Matrix (Fin n) (Fin n) R)
  let L := fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 Qmat
  have hL : (orthogonalBlockCons Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = L.reindex e e := rfl
  have hLt : (orthogonalBlockCons Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R)ᵀ = Lᵀ.reindex e e := by
    rw [hL, transpose_reindex]
  have hB : B = (B.reindex e.symm e.symm).reindex e e := by simp
  have hconj : (L.reindex e e) * B * (Lᵀ.reindex e e) =
      (L * (B.reindex e.symm e.symm) * Lᵀ).reindex e e := by
    conv_lhs => rw [hB]
    simp only [← coe_reindexRingEquiv R e, ← map_mul]
  rw [hLt, hL, hconj]
  have hes : e.symm i.succ = Sum.inr i := rfl
  rw [reindex_apply, submatrix_apply, hes]
  have h22 : (B.reindex e.symm e.symm).toBlocks₂₂ = B.submatrix Fin.succ Fin.succ := rfl
  rw [← fromBlocks_toBlocks (B.reindex e.symm e.symm), h22]
  simp [L, Qmat, fromBlocks_transpose, fromBlocks_multiply]

/-- **Fillmore's Theorem (1969), finite dimension `Fin n`**: every real symmetric `n × n` matrix
with trace zero is orthogonally similar to a matrix with zero diagonal. -/
theorem IsSymm.exists_orthogonalGroup_conj_diag_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (htr : A.trace = 0) :
    ∃ Q : orthogonalGroup (Fin n) ℝ,
      ∀ i, ((Q : Matrix (Fin n) (Fin n) ℝ) * A * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) i i = 0 := by
  induction n with
  | zero => exact ⟨1, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u, hu1, huA⟩ := exists_unitVec_dotProduct_mulVec_eq_zero hA htr
    obtain ⟨Q₁, hQ₁⟩ := exists_orthogonalGroup_col_zero_eq hu1
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      (Q₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * A *
        (Q₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    have hB_symm : B.IsSymm := hA.transpose_conj_orthogonalGroup Q₁
    have hB_tr : B.trace = 0 := by
      dsimp [B]
      rw [trace_transpose_mul_mul_orthogonalGroup, htr]
    have hB00 : B 0 0 = 0 := by
      dsimp [B]
      rw [transpose_mul_mul_apply_self, hQ₁, huA]
    let B' : Matrix (Fin n) (Fin n) ℝ := B.submatrix Fin.succ Fin.succ
    have hB'_symm : B'.IsSymm := hB_symm.submatrix Fin.succ
    have hB'_tr : B'.trace = 0 := by
      have hsplit := trace_submatrix_succ B
      rw [hB00, hB_tr, zero_add] at hsplit
      exact hsplit
    obtain ⟨Q₂, hQ₂⟩ := ih hB'_symm hB'_tr
    let L₂ : orthogonalGroup (Fin (n + 1)) ℝ := orthogonalBlockCons Q₂
    let Q₁t : orthogonalGroup (Fin (n + 1)) ℝ :=
      ⟨(Q₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ, by
        rw [mem_orthogonalGroup_iff, transpose_transpose]
        exact (mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).1 Q₁.2⟩
    refine ⟨L₂ * Q₁t, fun i ↦ ?_⟩
    have hconj : ((L₂ * Q₁t : orthogonalGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * A *
        ((L₂ * Q₁t : orthogonalGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ =
        (L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * B *
          (L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ := by
      have hmul : ((L₂ * Q₁t : orthogonalGroup (Fin (n + 1)) ℝ) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
          (L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
            (Q₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ := rfl
      rw [hmul, transpose_mul, transpose_transpose]
      simp only [B, Matrix.mul_assoc]
    rw [hconj]
    induction i using Fin.cases with
    | zero =>
      rw [orthogonalBlockCons_conj_diag_zero, hB00]
    | succ j =>
      rw [orthogonalBlockCons_conj_diag_succ]
      exact hQ₂ j

/-- **Fillmore's Theorem (1969)** for real symmetric matrices over any finite index type:
a real symmetric matrix `A` is orthogonally similar to a matrix with zero diagonal if and only if
`A.trace = 0`. -/
theorem IsSymm.trace_eq_zero_iff_exists_orthogonalGroup_diag_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.trace = 0 ↔ ∃ Q : orthogonalGroup ι ℝ,
      ∀ i, ((Q : Matrix ι ι ℝ) * A * (Q : Matrix ι ι ℝ)ᵀ) i i = 0 := by
  constructor
  · intro htr
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := A.reindex e e
    have hA' : A'.IsSymm := hA.reindex e
    have htr' : A'.trace = 0 := by
      have hsum : A'.trace = A.trace := by
        simp only [trace, diag_apply, A']
        exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      exact hsum.trans htr
    obtain ⟨Q', hQ'⟩ := hA'.exists_orthogonalGroup_conj_diag_eq_zero htr'
    let Qmat : Matrix ι ι ℝ := (Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ).reindex
      e.symm e.symm
    have hQmem : Qmat ∈ orthogonalGroup ι ℝ := by
      rw [mem_orthogonalGroup_iff]
      have hQ'mul : (Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ) *
          (Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ)ᵀ = 1 :=
        (mem_orthogonalGroup_iff _ _).1 Q'.2
      have hmul : Qmat * Qmatᵀ =
          ((Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ) *
            (Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ)ᵀ).reindex
              e.symm e.symm := by
        dsimp only [Qmat]
        rw [transpose_reindex, ← coe_reindexRingEquiv ℝ e.symm, ← map_mul]
      rw [hmul, hQ'mul]
      simp
    refine ⟨⟨Qmat, hQmem⟩, fun i ↦ ?_⟩
    have hre : ((Qmat * A * Qmatᵀ).reindex e e) =
        (Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ) * A' *
          (Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ)ᵀ := by
      have hQ'eq : Qmat.reindex e e =
          (Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ) := by
        simp [Qmat]
      have hQt'eq : Qmatᵀ.reindex e e =
          (Q' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ)ᵀ := by
        rw [← transpose_reindex, hQ'eq]
      rw [← coe_reindexRingEquiv ℝ e, map_mul, map_mul, coe_reindexRingEquiv, hQ'eq, hQt'eq]
    have hentry : (Qmat * A * Qmatᵀ) i i = ((Qmat * A * Qmatᵀ).reindex e e) (e i) (e i) := by
      simp
    rw [hentry, hre]
    exact hQ' (e i)
  · rintro ⟨Q, hQ⟩
    rw [← trace_conj_orthogonalGroup Q A, trace]
    exact Finset.sum_eq_zero fun i _ ↦ hQ i

/-- **Fillmore's Theorem (1969)** for arbitrary real square matrices: any matrix `A : Matrix ι ι ℝ`
is orthogonally similar to a matrix with zero diagonal if and only if `A.trace = 0`. -/
theorem trace_eq_zero_iff_exists_orthogonalGroup_diag_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.trace = 0 ↔ ∃ Q : orthogonalGroup ι ℝ,
      ∀ i, ((Q : Matrix ι ι ℝ) * A * (Q : Matrix ι ι ℝ)ᵀ) i i = 0 := by
  constructor
  · intro htr
    let S : Matrix ι ι ℝ := (2 : ℝ)⁻¹ • (A + Aᵀ)
    let K : Matrix ι ι ℝ := (2 : ℝ)⁻¹ • (A - Aᵀ)
    have hS_symm : S.IsSymm := by
      ext i j
      simp [S, add_comm]
    have hS_tr : S.trace = 0 := by
      simp [S, htr]
    obtain ⟨Q, hQ⟩ := hS_symm.trace_eq_zero_iff_exists_orthogonalGroup_diag_eq_zero.mp hS_tr
    refine ⟨Q, fun i ↦ ?_⟩
    have hA_split : A = S + K := by
      ext j k
      change A j k = 2⁻¹ * (A j k + A k j) + 2⁻¹ * (A j k - A k j)
      ring
    have hK_skew : ((Q : Matrix ι ι ℝ) * K * (Q : Matrix ι ι ℝ)ᵀ)ᵀ =
        -((Q : Matrix ι ι ℝ) * K * (Q : Matrix ι ι ℝ)ᵀ) := by
      have hKt : Kᵀ = -K := by
        ext j k
        change 2⁻¹ * (A k j - A j k) = -(2⁻¹ * (A j k - A k j))
        ring
      rw [transpose_mul, transpose_mul, transpose_transpose, hKt, neg_mul, mul_neg,
        Matrix.mul_assoc]
    have hK_diag : ((Q : Matrix ι ι ℝ) * K * (Q : Matrix ι ι ℝ)ᵀ) i i = 0 := by
      have h := congrFun (congrFun hK_skew i) i
      change ((Q : Matrix ι ι ℝ) * K * (Q : Matrix ι ι ℝ)ᵀ) i i =
          -(((Q : Matrix ι ι ℝ) * K * (Q : Matrix ι ι ℝ)ᵀ) i i) at h
      linarith
    have hconj_add : (Q : Matrix ι ι ℝ) * A * (Q : Matrix ι ι ℝ)ᵀ =
        (Q : Matrix ι ι ℝ) * S * (Q : Matrix ι ι ℝ)ᵀ +
          (Q : Matrix ι ι ℝ) * K * (Q : Matrix ι ι ℝ)ᵀ := by
      rw [hA_split, Matrix.mul_add, Matrix.add_mul]
    change ((Q : Matrix ι ι ℝ) * A * (Q : Matrix ι ι ℝ)ᵀ) i i = 0
    rw [hconj_add]
    change ((Q : Matrix ι ι ℝ) * S * (Q : Matrix ι ι ℝ)ᵀ) i i +
        ((Q : Matrix ι ι ℝ) * K * (Q : Matrix ι ι ℝ)ᵀ) i i = 0
    rw [hQ i, hK_diag, add_zero]
  · rintro ⟨Q, hQ⟩
    rw [← trace_conj_orthogonalGroup Q A, trace]
    exact Finset.sum_eq_zero fun i _ ↦ hQ i

end FillmoreTheorem

/-! ### Section 5: Nontrivial Positive and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- The `2 × 2` rotation/reflection matrix `(1 / √2) • ![![1, -1], ![1, 1]]` lies in
`orthogonalGroup (Fin 2) ℝ`. -/
theorem finTwoSwapOrthogonal_mem_orthogonalGroup :
    (1 / Real.sqrt 2) • Matrix.of ![![(1 : ℝ), -1], ![1, 1]] ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 1]]
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hmul : ((1 / Real.sqrt 2) • M) * ((1 / Real.sqrt 2) • M)ᵀ = (1 / 2 : ℝ) • (M * Mᵀ) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hhalf]
  change ((1 / Real.sqrt 2) • M) * ((1 / Real.sqrt 2) • M)ᵀ = 1
  rw [hmul]
  ext i j
  simp_rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num

/-- Conjugating `Matrix.diagonal ![1, -1]` by `(1 / √2) • ![![1, -1], ![1, 1]]` yields the
zero-diagonal exchange matrix `Matrix.of ![![0, 1], ![1, 0]]`. -/
theorem finTwoSwapOrthogonal_conj_diagonal :
    let Q : orthogonalGroup (Fin 2) ℝ :=
      ⟨(1 / Real.sqrt 2) • Matrix.of ![![(1 : ℝ), -1], ![1, 1]],
        finTwoSwapOrthogonal_mem_orthogonalGroup⟩
    (Q : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![(1 : ℝ), -1] *
      (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
  intro Q
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 1]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hmul : (Q : Matrix (Fin 2) (Fin 2) ℝ) * D * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      (1 / 2 : ℝ) • (M * D * Mᵀ) := by
    change ((1 / Real.sqrt 2) • M) * D * ((1 / Real.sqrt 2) • M)ᵀ = _
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hhalf]
  change (Q : Matrix (Fin 2) (Fin 2) ℝ) * D * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      Matrix.of ![![0, 1], ![1, 0]]
  rw [hmul]
  ext i j
  simp_rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [M, D] <;> norm_num

/-- Nontrivial positive witness on `Fin 2`: `Matrix.diagonal ![1, -1]` is symmetric with trace `0`
and nonzero diagonal, and orthogonal conjugation sends it to `Matrix.of ![![0, 1], ![1, 0]]` with
zero diagonal. -/
theorem exists_isSymm_diag_ne_zero_orthogonalGroup_conj_diag_eq_zero :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A.trace = 0 ∧ (∃ i, A i i ≠ 0) ∧
        ∃ Q : orthogonalGroup (Fin 2) ℝ,
          (Q : Matrix (Fin 2) (Fin 2) ℝ) * A * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
            Matrix.of ![![(0 : ℝ), 1], ![1, 0]] ∧
          ∀ i, ((Q : Matrix (Fin 2) (Fin 2) ℝ) * A * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) i i = 0 := by
  refine ⟨Matrix.diagonal ![(1 : ℝ), -1], isSymm_diagonal _, ?_, ⟨0, by simp⟩, ?_⟩
  · simp
  · refine ⟨⟨(1 / Real.sqrt 2) • Matrix.of ![![(1 : ℝ), -1], ![1, 1]],
      finTwoSwapOrthogonal_mem_orthogonalGroup⟩, finTwoSwapOrthogonal_conj_diagonal, fun i ↦ ?_⟩
    rw [finTwoSwapOrthogonal_conj_diagonal]
    fin_cases i <;> simp

/-- Sharpness witness on `Fin 2`: `Matrix.diagonal ![1, 1]` is symmetric with trace `2 ≠ 0`, so no
orthogonal matrix conjugates it to a zero-diagonal matrix. -/
theorem exists_isSymm_trace_ne_zero_not_exists_orthogonalGroup_diag_eq_zero :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A.trace = 2 ∧ A.trace ≠ 0 ∧
        ¬ ∃ Q : orthogonalGroup (Fin 2) ℝ,
          ∀ i, ((Q : Matrix (Fin 2) (Fin 2) ℝ) * A * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) i i = 0 := by
  refine ⟨Matrix.diagonal ![(1 : ℝ), 1], isSymm_diagonal _, ?_, ?_, ?_⟩
  · simp; norm_num
  · simp
  · rw [← (isSymm_diagonal ![(1 : ℝ), 1]).trace_eq_zero_iff_exists_orthogonalGroup_diag_eq_zero]
    simp

end Witnesses

end Matrix
