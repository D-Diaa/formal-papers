/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.LinearAlgebra.Matrix.Minor

import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Rank-Sized Principal Minors, Block-Shear Congruence, and Diagonalization of Symmetric Matrices

Over an arbitrary field `K` (including characteristic `2`), every symmetric matrix
`C : Matrix ι ι K` of rank `r` admits a nonzero principal `r × r` minor, vanishes on every
principal minor of size strictly greater than `r`, reduces by an explicit lower unitriangular
block-shear congruence around any nonzero rank-sized principal minor to a block-diagonal matrix
`fromBlocks A 0 0 0`, and has all nonzero rank-sized principal minors equal up to squares of
nonzero scalars. When `2` is invertible in `K`, `C` is further congruent to a diagonal matrix
whose number of nonzero diagonal entries equals `C.rank`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Matrix.principalMinor_eq_zero_of_rank_lt`: every principal minor of size strictly exceeding
  `A.rank` vanishes over any field.
* `Matrix.IsSymm.exists_principalMinor_card_eq_rank_ne_zero`: every symmetric matrix `C` over an
  arbitrary field has a principal minor of cardinality `C.rank` that is nonzero.
* `Matrix.IsSymm.congr_fromBlocks_zero_of_principalMinor_ne_zero`: conjugating `C.submatrix e e`
  around a nonzero rank-sized principal minor `A` on `S` by `blockLowerShear (-(Bᵀ * A⁻¹))`
  produces `fromBlocks A 0 0 0`.
* `Matrix.IsSymm.det_principalMinor_eq_sq_mul`: over any field, any two nonzero rank-sized
  principal minors of a symmetric matrix differ by a nonzero square factor `c ^ 2`.
* `Matrix.IsSymm.exists_congr_diagonal`: over a field with `[Invertible (2 : K)]`, every
  symmetric matrix is congruent to `diagonal d` with `(Finset.univ.filter (d · ≠ 0)).card`
  equal to `C.rank`.
* `Matrix.symmetric_rank_minor_zmod_three_witness`,
  `Matrix.symmetric_congr_diagonal_char_two_sharpness_witness`,
  `Matrix.principalMinor_nonsymm_rank_sharpness_witness`: concrete positive witness on `Fin 3`
  over `ZMod 3` and sharpness witnesses for `[Invertible (2 : K)]` (hyperbolic plane over
  `ZMod 2`) and `IsSymm` (strictly upper triangular matrix over `ℚ`).

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  doi:10.1017/cbo9781139020411.
* N. Bourbaki, *Algèbre, Chapitre IX: Formes sesquilinéaires et formes quadratiques*, Springer
  (2007), ISBN 978-3-540-35338-6.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer (2002),
  doi:10.1007/978-1-4613-0041-0.

## Tags

symmetric matrix, principal minor, matrix rank, Schur complement, block shear, congruence,
diagonalization, characteristic two
-/

public section

namespace Matrix

/-! ### 1. Vanishing above rank and existence of a nonzero rank-sized principal minor -/

section RankAndMinor

/-- Every principal minor of size strictly greater than the rank of `A` vanishes over any
field. -/
theorem principalMinor_eq_zero_of_rank_lt {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) {S : Finset ι} (h : A.rank < S.card) :
    A.principalMinor S = 0 := by
  by_contra hne
  have hdet : (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det ≠ 0 := by
    rwa [← principalMinor_def]
  have hrank :
      (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).rank = Fintype.card S :=
    rank_of_det_ne_zero hdet
  have hle : (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).rank ≤ A.rank :=
    rank_submatrix_le A (Subtype.val : S → ι) (Subtype.val : S → ι)
  rw [hrank, Fintype.card_coe] at hle
  omega

/-- Over an arbitrary field (including characteristic `2`), every symmetric matrix `C` admits a
principal minor of size `C.rank` that is nonzero. -/
theorem IsSymm.exists_principalMinor_card_eq_rank_ne_zero {ι K : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι K} (hC : C.IsSymm) :
    ∃ S : Finset ι, S.card = C.rank ∧ C.principalMinor S ≠ 0 := by
  classical
  -- Step 1: Extract a maximal linearly independent subset `S` of rows of `C`.
  obtain ⟨b, -, -, hspan_sub, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K C.row)
      (Set.empty_subset (Set.univ : Set ι))
  let S : Finset ι := Finset.univ.filter (· ∈ b)
  have hb_eq : (S : Set ι) = b := by
    ext x
    simp [S]
  have hliS : LinearIndependent K (C.submatrix (Subtype.val : S → ι) id).row := by
    have hrow : (C.submatrix (Subtype.val : S → ι) id).row = fun i : S ↦ C.row i.1 := rfl
    rw [hrow]
    exact hli.mono (by rw [hb_eq])
  have hspan_row :
      Submodule.span K (Set.range (fun i : S ↦ C.row i.1)) =
        Submodule.span K (Set.range C.row) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact Set.mem_range_self i.1
    · rintro _ ⟨i, rfl⟩
      have hi : C.row i ∈ C.row '' (Set.univ : Set ι) := ⟨i, Set.mem_univ _, rfl⟩
      have hmem := hspan_sub hi
      rw [← hb_eq, Set.image_eq_range] at hmem
      exact hmem
  have hli_card :
      Fintype.card S = Module.finrank K (Submodule.span K (Set.range fun i : S ↦ C.row i.1)) := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp hliS
    rwa [Set.finrank] at h
  have hcard : S.card = C.rank := by
    rw [C.rank_eq_finrank_span_row, ← hspan_row, ← hli_card, Fintype.card_coe]
  have hRS_rank : (C.submatrix (Subtype.val : S → ι) id).rank = Fintype.card S :=
    hliS.rank_matrix
  -- Step 2: By symmetry, every column of `C[S, I]` lies in the span of the columns of `C[S, S]`.
  let Rsub : Matrix S ι K := C.submatrix Subtype.val id
  let Asub : Matrix S S K := C.submatrix Subtype.val Subtype.val
  have hcol_span :
      Submodule.span K (Set.range Rsub.col) ≤ Submodule.span K (Set.range Asub.col) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hCj : C.col j ∈ Submodule.span K (Set.range (fun s : S ↦ C.col s.1)) := by
      have hrow_j : C.row j ∈ Submodule.span K (Set.range (fun i : S ↦ C.row i.1)) := by
        rw [hspan_row]
        exact Submodule.subset_span (Set.mem_range_self j)
      have hcol_eq : ∀ k : ι, C.col k = C.row k := fun k ↦ by
        ext i
        exact hC.apply k i
      simpa only [hcol_eq] using hrow_j
    let π : (ι → K) →ₗ[K] (S → K) := LinearMap.funLeft K K (Subtype.val : S → ι)
    have hmap : π (C.col j) ∈ Submodule.map π
        (Submodule.span K (Set.range (fun s : S ↦ C.col s.1))) :=
      Submodule.mem_map_of_mem hCj
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  -- Step 3: Deduce `Asub.rank = |S|`, hence `Asub` is invertible with nonzero determinant.
  have hle_rank : Fintype.card S ≤ Asub.rank := by
    calc
      Fintype.card S = Rsub.rank := hRS_rank.symm
      _ = Module.finrank K (Submodule.span K (Set.range Rsub.col)) :=
        Rsub.rank_eq_finrank_span_cols
      _ ≤ Module.finrank K (Submodule.span K (Set.range Asub.col)) :=
        Submodule.finrank_mono hcol_span
      _ = Asub.rank := Asub.rank_eq_finrank_span_cols.symm
  have hA_rank : Asub.rank = Fintype.card S :=
    le_antisymm (rank_le_card_width Asub) hle_rank
  have hA_col_li : LinearIndependent K Asub.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Asub.rank_eq_finrank_span_cols, hA_rank]
  have hA_unit : IsUnit Asub := linearIndependent_col_iff_isUnit.mp hA_col_li
  have hA_det : Asub.det ≠ 0 := ((isUnit_iff_isUnit_det Asub).mp hA_unit).ne_zero
  exact ⟨S, hcard, by rwa [principalMinor_def]⟩

end RankAndMinor

/-! ### 2. Block-shear congruence and rank-sized minor comparison up to a square -/

section BlockShearCongruence

private lemma permMatrix_mul_mul_transpose {α β K : Type*} [CommRing K] [Fintype β]
    [DecidableEq β] (σ : α ≃ β) (M : Matrix β β K) :
    let P : Matrix α β K := Matrix.of fun i j ↦ if σ i = j then 1 else 0
    P * M * Pᵀ = M.submatrix σ σ := by
  intro P
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, P, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma transpose_neg_transpose_mul_inv {m n K : Type*} [CommRing K] [Fintype m]
    [DecidableEq m] {A : Matrix m m K} (B : Matrix m n K) (hA : A.IsSymm) :
    (-(Bᵀ * A⁻¹))ᵀ = -(A⁻¹ * B) := by
  rw [transpose_neg, transpose_mul, transpose_transpose, hA.inv.eq]

/-- Conjugating a symmetric matrix `C` (reindexed along `Equiv.sumCompl (· ∈ S)`) around a nonzero
rank-sized principal minor `A` by the unitriangular block shear `blockLowerShear (-(Bᵀ * A⁻¹))`
annihilates all blocks outside `A`. Holds over every field `K`, including characteristic `2`. -/
theorem IsSymm.congr_fromBlocks_zero_of_principalMinor_ne_zero
    {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι K} (hC : C.IsSymm) {S : Finset ι}
    (hcard : S.card = C.rank) (hpm : C.principalMinor S ≠ 0) :
    let e : S ⊕ {x : ι // x ∉ S} ≃ ι := Equiv.sumCompl (· ∈ S)
    let A : Matrix S S K := C.submatrix Subtype.val Subtype.val
    let B : Matrix S {x : ι // x ∉ S} K := C.submatrix Subtype.val Subtype.val
    blockLowerShear (-(Bᵀ * A⁻¹)) * C.submatrix e e *
      (blockLowerShear (-(Bᵀ * A⁻¹)))ᵀ = Matrix.fromBlocks A 0 0 0 := by
  intro e A B
  let D : Matrix {x : ι // x ∉ S} {x : ι // x ∉ S} K := C.submatrix Subtype.val Subtype.val
  have hblk : C.submatrix e e = Matrix.fromBlocks A B Bᵀ D := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        e, Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl, B]
      exact hC.apply j.1 i.1
    · rfl
  have hA : A.IsSymm := hC.submatrix Subtype.val
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rwa [← principalMinor_def])
  have hAunit : IsUnit A := (isUnit_iff_isUnit_det A).mpr hAdet
  have hC_abs : Bᵀ * A⁻¹ * A = Bᵀ := nonsing_inv_mul_cancel_right A Bᵀ hAdet
  have hB_abs : A * A⁻¹ * B = B := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left A B hAdet]
  have hrank_eq : (Matrix.fromBlocks A B Bᵀ D).rank = A.rank := by
    rw [← hblk, rank_submatrix, rank_of_isUnit A hAunit, Fintype.card_coe, hcard]
  have hD_eq : D = Bᵀ * A⁻¹ * B := (rank_fromBlocks_eq_rank_iff_of_isUnit₁₁ hAunit).mp hrank_eq
  have hshear := blockLowerShear_mul_fromBlocks_mul_blockUpperShear D hC_abs hB_abs
  rw [transpose_blockLowerShear, transpose_neg_transpose_mul_inv B hA, hblk, hshear,
    genSchurComplement₁₁_def, hD_eq, sub_self]

/-- Over an arbitrary field (including characteristic `2`), any two nonzero rank-sized principal
minors of a symmetric matrix `C` are equal up to the square of a nonzero scalar. -/
theorem IsSymm.det_principalMinor_eq_sq_mul
    {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι K} (hC : C.IsSymm) {S₁ S₂ : Finset ι}
    (h1 : S₁.card = C.rank) (h2 : S₂.card = C.rank)
    (hpm1 : C.principalMinor S₁ ≠ 0) (hpm2 : C.principalMinor S₂ ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ C.principalMinor S₂ = c ^ 2 * C.principalMinor S₁ := by
  -- Step 1: Block-shear both rank-sized pivots to `fromBlocks Aₖ 0 0 0` and compose congruences.
  let e₁ : S₁ ⊕ {x : ι // x ∉ S₁} ≃ ι := Equiv.sumCompl (· ∈ S₁)
  let e₂ : S₂ ⊕ {x : ι // x ∉ S₂} ≃ ι := Equiv.sumCompl (· ∈ S₂)
  let A₁ : Matrix S₁ S₁ K := C.submatrix Subtype.val Subtype.val
  let B₁ : Matrix S₁ {x : ι // x ∉ S₁} K := C.submatrix Subtype.val Subtype.val
  let A₂ : Matrix S₂ S₂ K := C.submatrix Subtype.val Subtype.val
  let B₂ : Matrix S₂ {x : ι // x ∉ S₂} K := C.submatrix Subtype.val Subtype.val
  let L₁ := blockLowerShear (-(B₁ᵀ * A₁⁻¹))
  let K₁ := blockLowerShear (B₁ᵀ * A₁⁻¹)
  let L₂ := blockLowerShear (-(B₂ᵀ * A₂⁻¹))
  have hc₁ : L₁ * C.submatrix e₁ e₁ * L₁ᵀ = Matrix.fromBlocks A₁ 0 0 0 :=
    hC.congr_fromBlocks_zero_of_principalMinor_ne_zero h1 hpm1
  have hc₂ : L₂ * C.submatrix e₂ e₂ * L₂ᵀ = Matrix.fromBlocks A₂ 0 0 0 :=
    hC.congr_fromBlocks_zero_of_principalMinor_ne_zero h2 hpm2
  have hK₁L₁ : K₁ * L₁ = 1 := by
    rw [← blockLowerShear_add, add_neg_cancel, blockLowerShear_zero]
  have hL₁T_K₁T : L₁ᵀ * K₁ᵀ = 1 := by
    calc
      L₁ᵀ * K₁ᵀ = (K₁ * L₁)ᵀ := (transpose_mul K₁ L₁).symm
      _ = 1 := by rw [hK₁L₁, transpose_one]
  have hC₁ : C.submatrix e₁ e₁ = K₁ * Matrix.fromBlocks A₁ 0 0 0 * K₁ᵀ := by
    calc
      C.submatrix e₁ e₁ = (K₁ * L₁) * C.submatrix e₁ e₁ * (L₁ᵀ * K₁ᵀ) := by
        rw [hK₁L₁, hL₁T_K₁T, Matrix.one_mul, Matrix.mul_one]
      _ = K₁ * (L₁ * C.submatrix e₁ e₁ * L₁ᵀ) * K₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = K₁ * Matrix.fromBlocks A₁ 0 0 0 * K₁ᵀ := by rw [hc₁]
  let σ : S₂ ⊕ {x : ι // x ∉ S₂} ≃ S₁ ⊕ {x : ι // x ∉ S₁} := e₂.trans e₁.symm
  have hsub : C.submatrix e₂ e₂ = (C.submatrix e₁ e₁).submatrix σ σ := by
    ext i j
    simp [σ]
  let Rσ : Matrix (S₂ ⊕ {x : ι // x ∉ S₂}) (S₁ ⊕ {x : ι // x ∉ S₁}) K :=
    Matrix.of fun i j ↦ if σ i = j then 1 else 0
  have hRσ : Rσ * (C.submatrix e₁ e₁) * Rσᵀ = C.submatrix e₂ e₂ := by
    rw [hsub]
    exact permMatrix_mul_mul_transpose σ (C.submatrix e₁ e₁)
  let P : Matrix (S₂ ⊕ {x : ι // x ∉ S₂}) (S₁ ⊕ {x : ι // x ∉ S₁}) K := L₂ * Rσ * K₁
  have hP_congr : P * Matrix.fromBlocks A₁ 0 0 0 * Pᵀ = Matrix.fromBlocks A₂ 0 0 0 := by
    calc
      P * Matrix.fromBlocks A₁ 0 0 0 * Pᵀ
          = L₂ * (Rσ * (K₁ * Matrix.fromBlocks A₁ 0 0 0 * K₁ᵀ) * Rσᵀ) * L₂ᵀ := by
        simp only [P, transpose_mul, Matrix.mul_assoc]
      _ = L₂ * (Rσ * C.submatrix e₁ e₁ * Rσᵀ) * L₂ᵀ := by rw [← hC₁]
      _ = L₂ * C.submatrix e₂ e₂ * L₂ᵀ := by rw [hRσ]
      _ = Matrix.fromBlocks A₂ 0 0 0 := hc₂
  -- Step 2: Extract the `(1, 1)` block identity `A₂ = P₁₁ * A₁ * P₁₁ᵀ` and reindex to `S₂`.
  have hA₂_eq : A₂ = P.toBlocks₁₁ * A₁ * P.toBlocks₁₁ᵀ := by
    have hPblk : P = Matrix.fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ :=
      (fromBlocks_toBlocks P).symm
    have hPmul :
        P * Matrix.fromBlocks A₁ 0 0 0 * Pᵀ =
          Matrix.fromBlocks (P.toBlocks₁₁ * A₁ * P.toBlocks₁₁ᵀ)
            (P.toBlocks₁₁ * A₁ * P.toBlocks₂₁ᵀ)
            (P.toBlocks₂₁ * A₁ * P.toBlocks₁₁ᵀ) (P.toBlocks₂₁ * A₁ * P.toBlocks₂₁ᵀ) := by
      conv_lhs => rw [hPblk, fromBlocks_transpose]
      simp [fromBlocks_multiply, Matrix.mul_assoc]
    have htop := congrArg Matrix.toBlocks₁₁ hP_congr
    rw [hPmul, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₁] at htop
    exact htop.symm
  have hcard12 : Fintype.card S₁ = Fintype.card S₂ := by
    rw [Fintype.card_coe, Fintype.card_coe, h1, h2]
  let τ : S₁ ≃ S₂ := Fintype.equivOfCardEq hcard12
  let Q : Matrix S₂ S₂ K := P.toBlocks₁₁.submatrix id τ.symm
  let A₁' : Matrix S₂ S₂ K := A₁.submatrix τ.symm τ.symm
  have hQ_eq : Q * A₁' * Qᵀ = A₂ := by
    calc
      Q * A₁' * Qᵀ
          = (P.toBlocks₁₁ * A₁).submatrix id τ.symm * P.toBlocks₁₁ᵀ.submatrix τ.symm id := by
        rw [Matrix.submatrix_mul_equiv P.toBlocks₁₁ A₁ id τ.symm τ.symm, Matrix.transpose_submatrix]
      _ = (P.toBlocks₁₁ * A₁ * P.toBlocks₁₁ᵀ).submatrix id id :=
        Matrix.submatrix_mul_equiv (P.toBlocks₁₁ * A₁) P.toBlocks₁₁ᵀ id τ.symm id
      _ = A₂ := by rw [Matrix.submatrix_id_id, ← hA₂_eq]
  -- Step 3: Take determinants to obtain `det C[S₂, S₂] = det(Q)² * det C[S₁, S₁]`.
  have hdet_eq : C.principalMinor S₂ = Q.det ^ 2 * C.principalMinor S₁ := by
    have h1' : C.principalMinor S₁ = A₁'.det := by
      rw [principalMinor_def]
      exact (det_submatrix_equiv_self τ.symm A₁).symm
    have h2' : C.principalMinor S₂ = A₂.det := principalMinor_def C S₂
    rw [h2', h1', ← hQ_eq, det_mul, det_mul, det_transpose]
    ring
  refine ⟨Q.det, ?_, hdet_eq⟩
  intro hQ0
  rw [hQ0, zero_pow two_ne_zero, zero_mul] at hdet_eq
  exact hpm2 hdet_eq

end BlockShearCongruence

/-! ### 3. Diagonalization under invertible `2` -/

section Diagonalization

/-- When `2` is invertible in `K`, every symmetric matrix `C` is congruent to a diagonal matrix
whose number of nonzero diagonal entries equals `C.rank`. -/
theorem IsSymm.exists_congr_diagonal {ι K : Type*} [Field K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] [DecidableEq ι] {C : Matrix ι ι K} (hC : C.IsSymm) :
    ∃ (P : Matrix ι ι K) (d : ι → K), IsUnit P ∧ Pᵀ * C * P = Matrix.diagonal d ∧
      (Finset.univ.filter fun i ↦ d i ≠ 0).card = C.rank := by
  obtain ⟨P, d, hP, hdiag⟩ := hC.exists_isUnit_transpose_mul_mul_eq_diagonal
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPTdet : IsUnit Pᵀ.det := by simpa only [det_transpose] using hPdet
  have hrank : (diagonal d).rank = C.rank := by
    rw [← hdiag, rank_mul_eq_left_of_isUnit_det _ _ hPdet,
      rank_mul_eq_right_of_isUnit_det _ _ hPTdet]
  have hcard : (Finset.univ.filter fun i ↦ d i ≠ 0).card = (diagonal d).rank := by
    rw [rank_diagonal, Fintype.card_subtype]
  exact ⟨P, d, hP, hdiag, hcard.trans hrank⟩

end Diagonalization

/-! ### 4. Positive and sharpness witnesses -/

section Witnesses

private lemma principalMinor_pair_eq {ι R : Type*} [CommRing R] [DecidableEq ι]
    (A : Matrix ι ι R) {a b : ι} (hab : a ≠ b) :
    A.principalMinor {a, b} = A a a * A b b - A a b * A b a := by
  let f : Fin 2 ≃ ({a, b} : Finset ι) :=
    { toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩]
      invFun := fun x ↦ if x.1 = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.2 with hx | hx
        · ext; simp [hx]
        · rw [Finset.mem_singleton] at hx
          ext; simp [hx, hab.symm] }
  rw [principalMinor_def, ← det_submatrix_equiv_self f]
  have hsub : (A.submatrix Subtype.val Subtype.val).submatrix f f =
      Matrix.of ![![A a a, A a b], ![A b a, A b b]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, det_fin_two_of]

private lemma principalMinor_univ_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) : A.principalMinor Finset.univ = A.det := by
  rw [principalMinor_def]
  let e : (Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact det_submatrix_equiv_self e A

/-- Positive witness on `Fin 3` over `ZMod 3`: `C = ![![1, 1, 1], ![1, 2, 1], ![1, 1, 1]]` is
symmetric of rank `2`, has nonzero rank-sized principal minor on `{0, 1}` (`= 1`), vanishing
principal minors on `{0, 2}` (`= 0`) and `Finset.univ` (`= 0`), satisfies the explicit block-shear
congruence to `Matrix.fromBlocks A 0 0 0`, and is congruent via unit `P` to
`Matrix.diagonal ![1, 1, 0]`. -/
theorem symmetric_rank_minor_zmod_three_witness :
    let C : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![1, 1, 1], ![1, 2, 1], ![1, 1, 1]]
    let S₁ : Finset (Fin 3) := {0, 1}
    let S₀ : Finset (Fin 3) := {0, 2}
    let e : S₁ ⊕ {x : Fin 3 // x ∉ S₁} ≃ Fin 3 := Equiv.sumCompl (· ∈ S₁)
    let A : Matrix S₁ S₁ (ZMod 3) := C.submatrix Subtype.val Subtype.val
    let B : Matrix S₁ {x : Fin 3 // x ∉ S₁} (ZMod 3) := C.submatrix Subtype.val Subtype.val
    let P : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![1, 2, 2], ![0, 1, 0], ![0, 0, 1]]
    let d : Fin 3 → ZMod 3 := ![1, 1, 0]
    C.IsSymm ∧ C.rank = 2 ∧ C.principalMinor S₁ = 1 ∧ C.principalMinor S₀ = 0 ∧
      C.principalMinor Finset.univ = 0 ∧
      blockLowerShear (-(Bᵀ * A⁻¹)) * C.submatrix e e *
        (blockLowerShear (-(Bᵀ * A⁻¹)))ᵀ = Matrix.fromBlocks A 0 0 0 ∧
      IsUnit P ∧ Pᵀ * C * P = Matrix.diagonal d ∧
      (Finset.univ.filter fun i ↦ d i ≠ 0).card = C.rank := by
  intro C S₁ S₀ e A B P d
  have hC : C.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hpm₁ : C.principalMinor S₁ = 1 := by
    rw [principalMinor_pair_eq C (by decide : (0 : Fin 3) ≠ 1)]
    decide
  have hpm₀ : C.principalMinor S₀ = 0 := by
    rw [principalMinor_pair_eq C (by decide : (0 : Fin 3) ≠ 2)]
    decide
  have hPdet : P.det = 1 := by
    rw [det_fin_three]
    decide
  have hP : IsUnit P := (isUnit_iff_isUnit_det P).mpr (by rw [hPdet]; exact isUnit_one)
  have hdiag : Pᵀ * C * P = Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_three, P, C, d, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two]
        decide
  have hPTdet : IsUnit Pᵀ.det := by
    rw [det_transpose, hPdet]
    exact isUnit_one
  have hfilt_eq : (Finset.univ.filter fun i : Fin 3 ↦ d i ≠ 0) = ({0, 1} : Finset (Fin 3)) := by
    ext i
    fin_cases i <;> simp [d]
  have hfilt_card : (Finset.univ.filter fun i : Fin 3 ↦ d i ≠ 0).card = 2 := by
    rw [hfilt_eq, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
  have hrank : C.rank = 2 := by
    have hr := congrArg Matrix.rank hdiag
    rw [rank_mul_eq_left_of_isUnit_det _ _ (by rw [hPdet]; exact isUnit_one),
      rank_mul_eq_right_of_isUnit_det _ _ hPTdet, rank_diagonal, Fintype.card_subtype] at hr
    exact hr.trans hfilt_card
  have hpm_univ : C.principalMinor Finset.univ = 0 :=
    principalMinor_eq_zero_of_rank_lt C (by rw [hrank]; decide)
  have hcard₁ : S₁.card = C.rank := by
    rw [hrank, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
  have hpm₁_ne : C.principalMinor S₁ ≠ 0 := by
    rw [hpm₁]
    exact one_ne_zero
  have hshear := hC.congr_fromBlocks_zero_of_principalMinor_ne_zero hcard₁ hpm₁_ne
  exact ⟨hC, hrank, hpm₁, hpm₀, hpm_univ, hshear, hP, hdiag, hfilt_card.trans hrank.symm⟩

/-- Sharpness witness for `[Invertible (2 : K)]` in `Matrix.IsSymm.exists_congr_diagonal`:
over `ZMod 2`, the hyperbolic plane `M = ![![0, 1], ![1, 0]]` is symmetric, has rank `2` and
nonzero full principal minor `1`, yet is not congruent via any unit `P` to any diagonal matrix
because `v ⬝ᵥ (M *ᵥ v) = 0` for every `v : Fin 2 → ZMod 2`. -/
theorem symmetric_congr_diagonal_char_two_sharpness_witness :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
    M.IsSymm ∧ M.rank = 2 ∧ M.principalMinor Finset.univ = 1 ∧
      ¬ ∃ (P : Matrix (Fin 2) (Fin 2) (ZMod 2)) (d : Fin 2 → ZMod 2),
        IsUnit P ∧ Pᵀ * M * P = Matrix.diagonal d := by
  intro M
  have hM : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : M.det = 1 := by
    rw [det_fin_two_of]
    decide
  have hMunit : IsUnit M := (isUnit_iff_isUnit_det M).mpr (by rw [hdet]; exact isUnit_one)
  have hMrank : M.rank = 2 := by
    rw [rank_of_isUnit M hMunit, Fintype.card_fin]
  have hpm : M.principalMinor Finset.univ = 1 := by
    rw [principalMinor_univ_eq, hdet]
  refine ⟨hM, hMrank, hpm, ?_⟩
  rintro ⟨P, d, hP, hdiag⟩
  have hquad_zero : ∀ v : Fin 2 → ZMod 2, v ⬝ᵥ (M *ᵥ v) = 0 := by
    intro v
    simp only [M, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      v 0 * (0 * v 0 + 1 * v 1) + v 1 * (1 * v 0 + 0 * v 1)
          = 2 * (v 0 * v 1) := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hd0 : d 0 = 0 := by
    have h00 := congrFun₂ hdiag 0 0
    rw [diagonal_apply_eq] at h00
    let v : Fin 2 → ZMod 2 := fun k ↦ P k 0
    have hcomp : (Pᵀ * M * P) 0 0 = v ⬝ᵥ (M *ᵥ v) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, v]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [← h00, hcomp, hquad_zero v]
  have hdet_diag : (Matrix.diagonal d).det = 0 := by
    rw [det_diagonal, Fin.prod_univ_two, hd0, zero_mul]
  have hdet_lhs : (Pᵀ * M * P).det ≠ 0 := by
    have hPdet : P.det ≠ 0 := ((isUnit_iff_isUnit_det P).mp hP).ne_zero
    rw [det_mul, det_mul, det_transpose, hdet, mul_one]
    exact mul_ne_zero hPdet hPdet
  exact hdet_lhs (by rw [hdiag, hdet_diag])

/-- Sharpness witness for `IsSymm` in `Matrix.IsSymm.exists_principalMinor_card_eq_rank_ne_zero`:
over `ℚ`, the non-symmetric matrix `N = ![![0, 1], ![0, 0]]` has `N.rank = 1`, yet every
principal minor of cardinality `1` vanishes. -/
theorem principalMinor_nonsymm_rank_sharpness_witness :
    let N : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
    ¬ N.IsSymm ∧ N.rank = 1 ∧
      ∀ S : Finset (Fin 2), S.card = N.rank → N.principalMinor S = 0 := by
  intro N
  have hnotSymm : ¬ N.IsSymm := by
    intro h
    have h01 := h.apply 0 1
    have hval01 : N 0 1 = 1 := rfl
    have hval10 : N 1 0 = 0 := rfl
    rw [hval01, hval10] at h01
    exact zero_ne_one h01
  have hNvec : N = Matrix.vecMulVec (Pi.single 0 (1 : ℚ)) (Pi.single 1 (1 : ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.vecMulVec]
  have hle : N.rank ≤ 1 := by
    rw [hNvec]
    exact rank_vecMulVec_le _ _
  have hne0 : N.rank ≠ 0 := by
    intro hr0
    have htop : LinearMap.range N.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hmem : N *ᵥ Pi.single 1 (1 : ℚ) ∈ LinearMap.range N.mulVecLin := ⟨Pi.single 1 1, rfl⟩
    rw [htop, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    have h01 : N 0 1 = 1 := rfl
    simp [mulVec, h01] at h0
  have hrank : N.rank = 1 := by omega
  refine ⟨hnotSymm, hrank, fun S hcard ↦ ?_⟩
  rw [hrank, Finset.card_eq_one] at hcard
  obtain ⟨i, rfl⟩ := hcard
  rw [principalMinor_def, det_eq_elem_of_subsingleton _ ⟨i, Finset.mem_singleton_self i⟩]
  fin_cases i <;> rfl

end Witnesses

end Matrix
