/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent

import PaperLib.LinearAlgebra.Permanent.KroneckerBounds
import Mathlib.GroupTheory.Perm.Finite

/-!
# Permanents of Block Triangular and Block Diagonal Matrices

This module develops the multiplicativity of the matrix permanent under block-triangular and
block-diagonal decompositions, together with arbitrary bijective submatrix reindexing invariance,
non-vacuity evaluations, and non-zero off-diagonal sharpness witnesses.

## Main declarations

* `Matrix.permanent_fromBlocks_zero₁₂`:
  `(fromBlocks A 0 C D).permanent = A.permanent * D.permanent`
  for a block lower-triangular matrix over a commutative semiring.
* `Matrix.permanent_fromBlocks_zero₂₁`:
  `(fromBlocks A B 0 D).permanent = A.permanent * D.permanent`
  for a block upper-triangular matrix over a commutative semiring.
* `Matrix.permanent_fromBlocks_zero`:
  `(fromBlocks A 0 0 D).permanent = A.permanent * D.permanent`.
* `Matrix.permanent_submatrix_equiv_block_diagonal`: `(M.submatrix e₁ e₂).permanent = M.permanent`
  for any bijections `e₁, e₂ : m ≃ n`.
* `Matrix.permanent_blockDiagonal'`:
  `(blockDiagonal' M).permanent = ∏ i, (M i).permanent` for heterogeneous square blocks.
* `Matrix.permanent_blockDiagonal`:
  `(blockDiagonal M).permanent = ∏ i, (M i).permanent` for homogeneous square blocks.
* `Matrix.permanent_fromBlocks_zero_fin_two_witness`: concrete `2 × 2` block-diagonal evaluation
  witness over `ℕ`.
* `Matrix.permanent_fromBlocks_nonzero_offdiag_sharpness`: sharpness witness over `ℕ` showing that
  nonzero off-diagonal blocks strictly violate multiplicativity (`2 ≠ 1`).
-/

public section

namespace Matrix

/-! ### 1. Two-by-two block triangular and block diagonal matrices -/

section FromBlocks

private def sumLeftFun {m n : Type*} (σ : Equiv.Perm (m ⊕ n))
    (hL : ∀ i : m, ∃ i' : m, σ (Sum.inl i) = Sum.inl i') (i : m) : m :=
  match h : σ (Sum.inl i) with
  | Sum.inl i' => i'
  | Sum.inr _ => False.elim (by obtain ⟨i', hi'⟩ := hL i; rw [hi'] at h; cases h)

private lemma sumLeftFun_spec {m n : Type*} (σ : Equiv.Perm (m ⊕ n))
    (hL : ∀ i : m, ∃ i' : m, σ (Sum.inl i) = Sum.inl i') (i : m) :
    Sum.inl (sumLeftFun σ hL i) = σ (Sum.inl i) := by
  dsimp [sumLeftFun]
  split
  · next h => exact h.symm
  · next h => exact False.elim (by obtain ⟨i', hi'⟩ := hL i; rw [hi'] at h; cases h)

private def sumRightFun {m n : Type*} (σ : Equiv.Perm (m ⊕ n))
    (hR : ∀ j : n, ∃ j' : n, σ (Sum.inr j) = Sum.inr j') (j : n) : n :=
  match h : σ (Sum.inr j) with
  | Sum.inr j' => j'
  | Sum.inl _ => False.elim (by obtain ⟨j', hj'⟩ := hR j; rw [hj'] at h; cases h)

private lemma sumRightFun_spec {m n : Type*} (σ : Equiv.Perm (m ⊕ n))
    (hR : ∀ j : n, ∃ j' : n, σ (Sum.inr j) = Sum.inr j') (j : n) :
    Sum.inr (sumRightFun σ hR j) = σ (Sum.inr j) := by
  dsimp [sumRightFun]
  split
  · next h => exact h.symm
  · next h => exact False.elim (by obtain ⟨j', hj'⟩ := hR j; rw [hj'] at h; cases h)

private lemma mapsTo_inr_of_isRight {m n : Type*} {σ : Equiv.Perm (m ⊕ n)}
    (h : ∀ j : n, (σ (Sum.inr j)).isRight = true) :
    Set.MapsTo σ (Set.range Sum.inr) (Set.range Sum.inr) := by
  rintro _ ⟨j, rfl⟩
  have hj := h j
  rcases hσ : σ (Sum.inr j) with i | j'
  · rw [hσ] at hj
    simp at hj
  · exact ⟨j', rfl⟩

private def sumPermToFun {m n : Type*} [Finite m] [Finite n]
    (p : {σ : Equiv.Perm (m ⊕ n) // ∀ j : n, (σ (Sum.inr j)).isRight = true}) :
    Equiv.Perm m × Equiv.Perm n :=
  let σ := p.1
  have hR : Set.MapsTo σ (Set.range Sum.inr) (Set.range Sum.inr) :=
    mapsTo_inr_of_isRight p.2
  have hL : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) :=
    (Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr σ).mpr hR
  have hL' : Set.MapsTo σ.symm (Set.range Sum.inl) (Set.range Sum.inl) :=
    (Equiv.Perm.perm_symm_mapsTo_iff_mapsTo (f := σ)).mpr hL
  have hR' : Set.MapsTo σ.symm (Set.range Sum.inr) (Set.range Sum.inr) :=
    (Equiv.Perm.perm_symm_mapsTo_iff_mapsTo (f := σ)).mpr hR
  have hexL : ∀ i : m, ∃ i' : m, σ (Sum.inl i) = Sum.inl i' := fun i ↦ by
    obtain ⟨i', hi'⟩ := hL ⟨i, rfl⟩
    exact ⟨i', hi'.symm⟩
  have hexL' : ∀ i : m, ∃ i' : m, σ.symm (Sum.inl i) = Sum.inl i' := fun i ↦ by
    obtain ⟨i', hi'⟩ := hL' ⟨i, rfl⟩
    exact ⟨i', hi'.symm⟩
  have hexR : ∀ j : n, ∃ j' : n, σ (Sum.inr j) = Sum.inr j' := fun j ↦ by
    obtain ⟨j', hj'⟩ := hR ⟨j, rfl⟩
    exact ⟨j', hj'.symm⟩
  have hexR' : ∀ j : n, ∃ j' : n, σ.symm (Sum.inr j) = Sum.inr j' := fun j ↦ by
    obtain ⟨j', hj'⟩ := hR' ⟨j, rfl⟩
    exact ⟨j', hj'.symm⟩
  ( { toFun := sumLeftFun σ hexL
      invFun := sumLeftFun σ.symm hexL'
      left_inv := fun i ↦ Sum.inl_injective <| by
        rw [sumLeftFun_spec, sumLeftFun_spec, Equiv.symm_apply_apply]
      right_inv := fun i ↦ Sum.inl_injective <| by
        rw [sumLeftFun_spec, sumLeftFun_spec, Equiv.apply_symm_apply] },
    { toFun := sumRightFun σ hexR
      invFun := sumRightFun σ.symm hexR'
      left_inv := fun j ↦ Sum.inr_injective <| by
        rw [sumRightFun_spec, sumRightFun_spec, Equiv.symm_apply_apply]
      right_inv := fun j ↦ Sum.inr_injective <| by
        rw [sumRightFun_spec, sumRightFun_spec, Equiv.apply_symm_apply] } )

private def sumPermInvFun {m n : Type*} (q : Equiv.Perm m × Equiv.Perm n) :
    {σ : Equiv.Perm (m ⊕ n) // ∀ j : n, (σ (Sum.inr j)).isRight = true} :=
  ⟨Equiv.sumCongr q.1 q.2, fun j ↦ by simp⟩

private lemma sumPermInvFun_injective {m n : Type*} :
    Function.Injective (sumPermInvFun (m := m) (n := n)) := by
  intro q₁ q₂ h
  have h' : ∀ x, Equiv.sumCongr q₁.1 q₁.2 x = Equiv.sumCongr q₂.1 q₂.2 x :=
    DFunLike.congr_fun (congrArg Subtype.val h)
  ext x
  · exact Sum.inl_injective (h' (Sum.inl x))
  · exact Sum.inr_injective (h' (Sum.inr x))

private lemma sumPerm_left_inv {m n : Type*} [Finite m] [Finite n]
    (p : {σ : Equiv.Perm (m ⊕ n) // ∀ j : n, (σ (Sum.inr j)).isRight = true}) :
    sumPermInvFun (sumPermToFun p) = p := by
  ext x
  rcases x with i | j
  · simp [sumPermInvFun, sumPermToFun, Equiv.sumCongr_apply, sumLeftFun_spec]
  · simp [sumPermInvFun, sumPermToFun, Equiv.sumCongr_apply, sumRightFun_spec]

private def sumPermEquiv (m n : Type*) [Finite m] [Finite n] :
    {σ : Equiv.Perm (m ⊕ n) // ∀ j : n, (σ (Sum.inr j)).isRight = true} ≃
      Equiv.Perm m × Equiv.Perm n where
  toFun := sumPermToFun
  invFun := sumPermInvFun
  left_inv := sumPerm_left_inv
  right_inv q := sumPermInvFun_injective (sumPerm_left_inv (sumPermInvFun q))

/-- The permanent of a `2 × 2` block lower-triangular matrix (whose upper-right block vanishes)
equals the product of the permanents of its two diagonal blocks. -/
theorem permanent_fromBlocks_zero₁₂ {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix m m R) (C : Matrix n m R) (D : Matrix n n R) :
    (fromBlocks A 0 C D).permanent = A.permanent * D.permanent := by
  let S : Finset (Equiv.Perm (m ⊕ n)) :=
    Finset.univ.filter fun σ ↦ ∀ j : n, (σ (Sum.inr j)).isRight = true
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (m ⊕ n))), σ ∉ S →
      (∏ x : m ⊕ n, (fromBlocks A 0 C D) (σ x) x) = 0 := by
    intro σ _ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hσ
    obtain ⟨j, hj⟩ := hσ
    rcases hval : σ (Sum.inr j) with i | j'
    · refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) ?_
      rw [hval, fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [hval] at hj
      simp at hj
  have hsub : (fromBlocks A 0 C D).permanent =
      ∑ σ ∈ S, ∏ x : m ⊕ n, (fromBlocks A 0 C D) (σ x) x := by
    rw [Matrix.permanent]
    exact (Finset.sum_subset (Finset.subset_univ S) hzero).symm
  let eS : {σ : Equiv.Perm (m ⊕ n) // σ ∈ S} ≃
      {σ : Equiv.Perm (m ⊕ n) // ∀ j : n, (σ (Sum.inr j)).isRight = true} :=
    Equiv.subtypeEquivRight fun σ ↦ by simp [S]
  have hcoe : (∑ σ ∈ S, ∏ x : m ⊕ n, (fromBlocks A 0 C D) (σ x) x) =
      ∑ p : Equiv.Perm m × Equiv.Perm n,
        ∏ x : m ⊕ n, (fromBlocks A 0 C D) (Equiv.sumCongr p.1 p.2 x) x := by
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv (eS.trans (sumPermEquiv m n)) _ _ fun σ ↦ ?_
    have hinv : (sumPermEquiv m n).symm ((sumPermEquiv m n) (eS σ)) = eS σ :=
      (sumPermEquiv m n).symm_apply_apply _
    have hcoe_eq : Equiv.sumCongr ((sumPermEquiv m n) (eS σ)).1
        ((sumPermEquiv m n) (eS σ)).2 = σ.1 := by
      simpa [sumPermEquiv, sumPermInvFun, eS] using congrArg Subtype.val hinv
    simp [Equiv.trans_apply, hcoe_eq]
  rw [hsub, hcoe]
  simp_rw [Fintype.prod_sum_type, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    fromBlocks_apply₁₁, fromBlocks_apply₂₂, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum, Matrix.permanent, Matrix.permanent]

/-- The permanent of a `2 × 2` block upper-triangular matrix (whose lower-left block vanishes)
equals the product of the permanents of its two diagonal blocks. -/
theorem permanent_fromBlocks_zero₂₁ {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) :
    (fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  rw [← permanent_transpose, fromBlocks_transpose, transpose_zero,
    permanent_fromBlocks_zero₁₂, permanent_transpose, permanent_transpose]

/-- The permanent of a `2 × 2` block diagonal matrix formed via `Matrix.fromBlocks` equals the
product of the permanents of its two diagonal blocks. -/
theorem permanent_fromBlocks_zero {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix m m R) (D : Matrix n n R) :
    (fromBlocks A 0 0 D).permanent = A.permanent * D.permanent :=
  permanent_fromBlocks_zero₁₂ A 0 D

end FromBlocks

/-! ### 2. Submatrix reindexing and multi-block diagonal matrices -/

section BlockDiagonal

/-- Permuting or reindexing the rows and columns of a square matrix by arbitrary bijections
`e₁, e₂ : m ≃ n` preserves its permanent. -/
theorem permanent_submatrix_equiv_block_diagonal {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (e₁ e₂ : m ≃ n) (M : Matrix n n R) :
    (M.submatrix e₁ e₂).permanent = M.permanent := by
  have hre : M.reindex e₁.symm e₂.symm = M.submatrix e₁ e₂ := rfl
  rw [← hre, permanent_reindex]

private lemma sigma_mk_cast {o : Type*} {m' : o → Type*} {p : Σ i, m' i} {i : o}
    (hp : p.1 = i) : (⟨i, cast (congrArg m' hp) p.2⟩ : Σ a, m' a) = p := by
  rcases p with ⟨j, y⟩
  cases hp
  rfl

private def sigmaPermEquiv (o : Type*) (m' : o → Type*) :
    {σ : Equiv.Perm (Σ i, m' i) // ∀ p : Σ i, m' i, (σ p).1 = p.1} ≃
      (∀ i : o, Equiv.Perm (m' i)) where
  toFun s i :=
    let σ := s.1
    have h : ∀ p : Σ a, m' a, (σ p).1 = p.1 := s.2
    have h_symm : ∀ p : Σ a, m' a, (σ.symm p).1 = p.1 := fun p ↦ by
      simpa [Equiv.apply_symm_apply] using (h (σ.symm p)).symm
    { toFun := fun x ↦ cast (congrArg m' (h ⟨i, x⟩)) (σ ⟨i, x⟩).2
      invFun := fun y ↦ cast (congrArg m' (h_symm ⟨i, y⟩)) (σ.symm ⟨i, y⟩).2
      left_inv := fun x ↦ by
        let fx : m' i := cast (congrArg m' (h ⟨i, x⟩)) (σ ⟨i, x⟩).2
        have hp : (⟨i, cast (congrArg m' (h_symm ⟨i, fx⟩)) (σ.symm ⟨i, fx⟩).2⟩ :
            Σ a, m' a) = ⟨i, x⟩ := by
          rw [sigma_mk_cast (h_symm ⟨i, fx⟩),
            show (⟨i, fx⟩ : Σ a, m' a) = σ ⟨i, x⟩ from sigma_mk_cast (h ⟨i, x⟩),
            Equiv.symm_apply_apply]
        exact eq_of_heq (Sigma.mk.inj hp).2
      right_inv := fun y ↦ by
        let gy : m' i := cast (congrArg m' (h_symm ⟨i, y⟩)) (σ.symm ⟨i, y⟩).2
        have hp : (⟨i, cast (congrArg m' (h ⟨i, gy⟩)) (σ ⟨i, gy⟩).2⟩ :
            Σ a, m' a) = ⟨i, y⟩ := by
          rw [sigma_mk_cast (h ⟨i, gy⟩),
            show (⟨i, gy⟩ : Σ a, m' a) = σ.symm ⟨i, y⟩ from sigma_mk_cast (h_symm ⟨i, y⟩),
            Equiv.apply_symm_apply]
        exact eq_of_heq (Sigma.mk.inj hp).2 }
  invFun τ := ⟨Equiv.sigmaCongrRight τ, fun ⟨_, _⟩ ↦ rfl⟩
  left_inv s := by
    apply Subtype.ext
    ext1 ⟨i, x⟩
    exact sigma_mk_cast (s.2 ⟨i, x⟩)
  right_inv τ := by
    ext i x
    rfl

/-- The permanent of a heterogeneous block diagonal matrix `Matrix.blockDiagonal' M` equals the
product of the permanents of its diagonal blocks. -/
theorem permanent_blockDiagonal' {o : Type*} {m' : o → Type*} {R : Type*}
    [Fintype o] [DecidableEq o] [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    [CommSemiring R] (M : ∀ i, Matrix (m' i) (m' i) R) :
    (blockDiagonal' M).permanent = ∏ i, (M i).permanent := by
  let S : Finset (Equiv.Perm (Σ i, m' i)) :=
    Finset.univ.filter fun σ ↦ ∀ p : Σ i, m' i, (σ p).1 = p.1
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Σ i, m' i))), σ ∉ S →
      (∏ p : Σ i, m' i, (blockDiagonal' M) (σ p) p) = 0 := by
    intro σ _ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hσ
    obtain ⟨p, hp⟩ := hσ
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    exact dite_eq_right hp
  have hsub : (blockDiagonal' M).permanent =
      ∑ σ ∈ S, ∏ p : Σ i, m' i, (blockDiagonal' M) (σ p) p := by
    rw [Matrix.permanent]
    exact (Finset.sum_subset (Finset.subset_univ S) hzero).symm
  let eS : {σ : Equiv.Perm (Σ i, m' i) // σ ∈ S} ≃
      {σ : Equiv.Perm (Σ i, m' i) // ∀ p : Σ i, m' i, (σ p).1 = p.1} :=
    Equiv.subtypeEquivRight fun σ ↦ by simp [S]
  have hcoe : (∑ σ ∈ S, ∏ p : Σ i, m' i, (blockDiagonal' M) (σ p) p) =
      ∑ τ : ∀ i, Equiv.Perm (m' i),
        ∏ p : Σ i, m' i, (blockDiagonal' M) (Equiv.sigmaCongrRight τ p) p := by
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv (eS.trans (sigmaPermEquiv o m')) _ _ fun σ ↦ ?_
    have hinv : (sigmaPermEquiv o m').symm ((sigmaPermEquiv o m') (eS σ)) = eS σ :=
      (sigmaPermEquiv o m').symm_apply_apply _
    have hcoe_eq : Equiv.sigmaCongrRight ((sigmaPermEquiv o m') (eS σ)) = σ.1 := by
      simpa [sigmaPermEquiv, eS] using congrArg Subtype.val hinv
    simp [Equiv.trans_apply, hcoe_eq]
  rw [hsub, hcoe]
  simp_rw [Fintype.prod_sigma, Equiv.sigmaCongrRight_apply, blockDiagonal'_apply_eq]
  exact (Fintype.prod_sum fun i (σᵢ : Equiv.Perm (m' i)) ↦ ∏ x : m' i, M i (σᵢ x) x).symm

/-- The permanent of a homogeneous block diagonal matrix `Matrix.blockDiagonal M` equals the
product of the permanents of its diagonal blocks. -/
theorem permanent_blockDiagonal {o m R : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] [CommSemiring R] (M : o → Matrix m m R) :
    (blockDiagonal M).permanent = ∏ i, (M i).permanent := by
  let e : (Σ _ : o, m) ≃ m × o := (Equiv.sigmaEquivProd o m).trans (Equiv.prodComm o m)
  have hre : (blockDiagonal' M).reindex e e = blockDiagonal M := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp [e, Matrix.reindex_apply, blockDiagonal'_eq_blockDiagonal]
  rw [← hre, permanent_reindex, permanent_blockDiagonal']

end BlockDiagonal

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: for concrete `2 × 2` blocks `A` and `D` over `ℕ`,
`A.permanent = 3`, `D.permanent = 7`, and `(fromBlocks A 0 0 D).permanent = 21`. -/
theorem permanent_fromBlocks_zero_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℕ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 1 else 1)
    let D : Matrix (Fin 2) (Fin 2) ℕ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 3)
    A.permanent = 3 ∧ D.permanent = 7 ∧ (fromBlocks A 0 0 D).permanent = 21 := by
  intro A D
  have hA : A.permanent = 3 := by decide
  have hD : D.permanent = 7 := by decide
  refine ⟨hA, hD, ?_⟩
  rw [permanent_fromBlocks_zero, hA, hD]; rfl

/-- Sharpness witness on `Fin 1 ⊕ Fin 1`: when both off-diagonal blocks are nonzero
(`A = B = C = D = 1` on `Fin 1`),
`(fromBlocks A B C D).permanent = 2 ≠ 1 = A.permanent * D.permanent`. -/
theorem permanent_fromBlocks_nonzero_offdiag_sharpness :
    let E : Matrix (Fin 1) (Fin 1) ℕ := 1
    (fromBlocks E E E E).permanent = 2 ∧
      E.permanent * E.permanent = 1 ∧
      (fromBlocks E E E E).permanent ≠ E.permanent * E.permanent := by
  intro E
  have hall : (fromBlocks E E E E).permanent = 2 := by decide
  have hprod : E.permanent * E.permanent = 1 := by simp [E]
  refine ⟨hall, hprod, ?_⟩
  rw [hall, hprod]
  norm_num

end Witnesses

end Matrix
