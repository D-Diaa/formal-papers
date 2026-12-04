/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Algebra.Order.Star.Rat
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank Identities for Partitioned Matrices and Generalized Inverses

This module develops exact rank identities and lower bounds for `2 × 2` partitioned matrices
`Matrix.fromBlocks A B C D` via Penrose `{1}`-inverses, reflexive `{1,2}`-inverses, and the
Moore–Penrose pseudoinverse `Matrix.pinv`:

1. **Block-triangular rank additivity**: rank additivity `A.rank + D.rank` for upper and lower
   block-triangular matrices with an invertible diagonal block.
2. **Marsaglia–Styan bordered-block rank identities**: exact formulas for
   `Matrix.fromBlocks A B C 0` and `Matrix.fromBlocks 0 B C D` via inner `{1}`-inverses,
   reflexive `{1,2}`-inverses, and `Matrix.pinv`, plus unconditional lower bounds
   `B.rank + C.rank ≤ ...` over arbitrary fields.
3. **Tian's range-inclusion Schur-complement rank formulas and equal-block reductions**:
   `(Matrix.fromBlocks A B C D).rank = A.rank + (D - C * A.pinv * B).rank` (and dual `(2,2)`
   forms) under range inclusions over star-ordered fields, plus
   `(Matrix.fromBlocks A A C D).rank = A.rank + (D - C).rank` and
   `(Matrix.fromBlocks A B A D).rank = A.rank + (D - B).rank` over arbitrary fields.
4. **Sharpness counterexample**: an explicit `ℚ` counterexample showing that equal-block rank
   additivity fails without `LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Matrix.rank_fromBlocks_zero₂₁_of_isUnit₂₂`,
  `PaperLib.Matrix.rank_fromBlocks_zero₂₁_of_isUnit₁₁`,
  `PaperLib.Matrix.rank_fromBlocks_zero₁₂_of_isUnit₁₁`,
  `PaperLib.Matrix.rank_fromBlocks_zero₁₂_of_isUnit₂₂`: block-triangular rank additivity around
  an invertible diagonal block.
* `PaperLib.Matrix.rank_fromBlocks_zero₂₂_of_isInnerInverse`,
  `PaperLib.Matrix.rank_fromBlocks_zero₂₂_of_isReflexiveInverse`,
  `PaperLib.Matrix.rank_fromBlocks_zero₂₂_pinv`,
  `PaperLib.Matrix.rank_add_rank_le_rank_fromBlocks_zero₂₂` (and `(1,1)`-zero duals):
  Marsaglia–Styan bordered-block rank identities and lower bounds.
* `PaperLib.Matrix.rank_fromBlocks_of_range_le`,
  `PaperLib.Matrix.rank_fromBlocks_of_range_transpose_le`,
  `PaperLib.Matrix.rank_fromBlocks_of_range_le₂₂`,
  `PaperLib.Matrix.rank_fromBlocks_of_range_transpose_le₂₂`: Tian's range-inclusion
  Schur-complement rank identities.
* `PaperLib.Matrix.rank_fromBlocks_self₁₂_of_range_conjTranspose_le`,
  `PaperLib.Matrix.rank_fromBlocks_self₁₂_of_range_transpose_le`,
  `PaperLib.Matrix.rank_fromBlocks_self₂₁_of_range_le`: equal-block rank additivity under
  row-space or column-space inclusion.
* `PaperLib.Matrix.exists_rank_fromBlocks_self₁₂_ne_rat`: rational sharpness counterexample for
  equal-block rank additivity.

## References

* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366, ISBN 978-0-387-00293-4.
* G. Marsaglia and G. P. H. Styan, *Equalities and inequalities for ranks of matrices*, Linear and
  Multilinear Algebra **2** (1974), 269–292, doi:10.1080/03081087408817070.
* G. Marsaglia and G. P. H. Styan, *Rank conditions for generalized inverses of partitioned
  matrices*, J. Statist. Comput. Simulation **3** (1974), 279–292.
* Y. Tian, *More on maximal and minimal ranks of Schur complements with applications*, Linear
  Algebra Appl. **379** (2004), 323–341.
* F. Zhang, *The Schur Complement and Its Applications*, Springer, 2005, doi:10.1007/b105056,
  ISBN 0-387-24271-6.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped _root_.Matrix

/-! ### 1. Block-triangular rank additivity -/

section BlockTriangularRank

/-- Upper block-triangular rank additivity around an invertible `(2,2)` block `D`:
`(fromBlocks A B 0 D).rank = A.rank + D.rank`. -/
theorem rank_fromBlocks_zero₂₁_of_isUnit₂₂ {m n q K : Type*} [Field K] [Finite m]
    [Fintype n] [Fintype q] [DecidableEq q] (A : Matrix m n K) (B : Matrix m q K)
    {D : Matrix q q K} (hD : IsUnit D) :
    (fromBlocks A B (0 : Matrix q n K) D).rank = A.rank + D.rank := by
  simpa only [Matrix.mul_zero, sub_zero] using
    rank_fromBlocks_of_isUnit₂₂ A B (0 : Matrix q n K) hD

/-- Upper block-triangular rank additivity around an invertible `(1,1)` block `A`:
`(fromBlocks A B 0 D).rank = A.rank + D.rank`. -/
theorem rank_fromBlocks_zero₂₁_of_isUnit₁₁ {m p q K : Type*} [Field K] [Fintype m]
    [DecidableEq m] [Finite p] [Fintype q] {A : Matrix m m K} (B : Matrix m q K)
    (D : Matrix p q K) (hA : IsUnit A) :
    (fromBlocks A B (0 : Matrix p m K) D).rank = A.rank + D.rank := by
  simpa only [Matrix.zero_mul, sub_zero] using
    rank_fromBlocks_of_isUnit₁₁ B (0 : Matrix p m K) D hA

/-- Lower block-triangular rank additivity around an invertible `(1,1)` block `A`:
`(fromBlocks A 0 C D).rank = A.rank + D.rank`. -/
theorem rank_fromBlocks_zero₁₂_of_isUnit₁₁ {m p q K : Type*} [Field K] [Fintype m]
    [DecidableEq m] [Finite p] [Fintype q] {A : Matrix m m K} (C : Matrix p m K)
    (D : Matrix p q K) (hA : IsUnit A) :
    (fromBlocks A (0 : Matrix m q K) C D).rank = A.rank + D.rank := by
  simpa only [Matrix.mul_zero, sub_zero] using
    rank_fromBlocks_of_isUnit₁₁ (0 : Matrix m q K) C D hA

/-- Lower block-triangular rank additivity around an invertible `(2,2)` block `D`:
`(fromBlocks A 0 C D).rank = A.rank + D.rank`. -/
theorem rank_fromBlocks_zero₁₂_of_isUnit₂₂ {m n q K : Type*} [Field K] [Finite m]
    [Fintype n] [Fintype q] [DecidableEq q] (A : Matrix m n K) (C : Matrix q n K)
    {D : Matrix q q K} (hD : IsUnit D) :
    (fromBlocks A (0 : Matrix m q K) C D).rank = A.rank + D.rank := by
  simpa only [Matrix.zero_mul, sub_zero] using
    rank_fromBlocks_of_isUnit₂₂ A (0 : Matrix m q K) C hD

end BlockTriangularRank

/-! ### 2. Marsaglia–Styan bordered-block rank identities -/

section BorderedRank

private lemma exists_isReflexiveInverse {m n K : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) : ∃ G : Matrix n m K, IsReflexiveInverse A G := by
  classical
  let f : (n → K) →ₗ[K] (m → K) := A.mulVecLin
  let W : Submodule K (m → K) := LinearMap.range f
  obtain ⟨s, hs⟩ :=
    LinearMap.exists_rightInverse_of_surjective f.rangeRestrict f.range_rangeRestrict
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  let g : (m → K) →ₗ[K] (n → K) := s.comp p
  have hfgf : (f.comp g).comp f = f := LinearMap.ext fun x ↦ by
    have hfx : p (f x) = f.rangeRestrict x := LinearMap.congr_fun hp (f.rangeRestrict x)
    have hsx : f.rangeRestrict (s (f.rangeRestrict x)) = f.rangeRestrict x :=
      LinearMap.congr_fun hs (f.rangeRestrict x)
    change f (s (p (f x))) = f x
    rw [hfx]; exact congrArg Subtype.val hsx
  have hgfg : (g.comp f).comp g = g := LinearMap.ext fun y ↦ by
    have hsy : f.rangeRestrict (s (p y)) = p y := LinearMap.congr_fun hs (p y)
    have hfsy : f (s (p y)) = W.subtype (p y) := congrArg W.subtype hsy
    have hpy : p (W.subtype (p y)) = p y := LinearMap.congr_fun hp (p y)
    change s (p (f (s (p y)))) = s (p y)
    rw [hfsy, hpy]
  refine ⟨LinearMap.toMatrix' g, ?_, ?_⟩
  · have h1 := congrArg LinearMap.toMatrix' hfgf
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      show LinearMap.toMatrix' f = A from LinearMap.toMatrix'_toLin' A] at h1
  · have h2 := congrArg LinearMap.toMatrix' hgfg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      show LinearMap.toMatrix' f = A from LinearMap.toMatrix'_toLin' A] at h2

private lemma finrank_submodule_prod {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (p₁ : Submodule K V₁) (p₂ : Submodule K V₂) :
    Module.finrank K ↥(p₁.prod p₂) = Module.finrank K p₁ + Module.finrank K p₂ :=
  (LinearEquiv.finrank_eq
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x ↦ ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).trans Module.finrank_prod

/-- **Marsaglia–Styan bordered-block rank identity for inner `{1}`-inverses.** Over a field `K`,
if `GB` is an inner `{1}`-inverse of `B` and `GC` is an inner `{1}`-inverse of `C`, then
`(fromBlocks A B C 0).rank = B.rank + C.rank + ((1 - B * GB) * A * (1 - GC * C)).rank`. -/
theorem rank_fromBlocks_zero₂₂_of_isInnerInverse {m n p q K : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (A : Matrix m n K) {B : Matrix m q K} {C : Matrix p n K}
    {GB : Matrix q m K} {GC : Matrix n p K}
    (hB : IsInnerInverse B GB) (hC : IsInnerInverse C GC) :
    (fromBlocks A B C (0 : Matrix p q K)).rank =
      B.rank + C.rank + ((1 - B * GB) * A * (1 - GC * C)).rank := by
  classical
  -- Step 1: Reduce `A` to `E = (1 - PB) * A * (1 - QC)` via unitriangular block shears.
  let PB : Matrix m m K := B * GB
  let QC : Matrix n n K := GC * C
  let E : Matrix m n K := (1 - PB) * A * (1 - QC)
  let M' : Matrix (m ⊕ p) (n ⊕ q) K := fromBlocks E B C 0
  have hshear : blockUpperShear (-((1 - PB) * A * GC)) * fromBlocks A B C (0 : Matrix p q K) *
      blockLowerShear (-(GB * A)) = M' := by
    simp only [M', E, PB, QC, blockUpperShear_def, blockLowerShear_def, fromBlocks_multiply]
    congr 1
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel_nf
    · simp
    · simp
    · simp
  have hrank_eq : (fromBlocks A B C (0 : Matrix p q K)).rank = M'.rank := by
    have hr := congrArg Matrix.rank hshear
    rwa [rank_mul_eq_left_of_isUnit_det _ _ (by rw [det_blockLowerShear]; exact isUnit_one),
      rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_blockUpperShear]; exact isUnit_one)] at hr
  -- Step 2: Record idempotent absorption identities for `E`, `B`, and `C`.
  have hPBB : PB * B = B := hB.mul_mul_eq_self
  have hPBE : PB * E = 0 := by
    have hPB2 : PB * PB = PB := hB.isIdempotentElem_mul_left
    calc PB * E = (PB - PB * PB) * A * (1 - QC) := by
          simp only [E, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
      _ = 0 := by rw [hPB2, sub_self, Matrix.zero_mul, Matrix.zero_mul]
  have h1PBB : (1 - PB) * B = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPBB, sub_self]
  have h1PBE : (1 - PB) * E = E := by rw [Matrix.sub_mul, Matrix.one_mul, hPBE, sub_zero]
  have hCQC : C * QC = C := hC.mul_mul_assoc
  have hC1QC : C * (1 - QC) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hCQC, sub_self]
  have hEQC : E * QC = 0 := by
    have hQC2 : QC * QC = QC := hC.isIdempotentElem_mul_right
    calc E * QC = (1 - PB) * A * (QC - QC * QC) := by
          simp only [E, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hQC2, sub_self, Matrix.mul_zero]
  have hE1QC : E * (1 - QC) = E := by rw [Matrix.mul_sub, Matrix.mul_one, hEQC, sub_zero]
  -- Step 3: Split the first block coordinate via the injective map `φ`.
  let φ : (m ⊕ p → K) →ₗ[K] ((m → K) × (m → K)) × (p → K) :=
    ((PB.mulVecLin.prod (1 - PB).mulVecLin).prodMap LinearMap.id).comp
      (LinearEquiv.sumArrowLequivProdArrow m p K K).toLinearMap
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz; rw [LinearMap.mem_ker] at hz
    have h1 : PB *ᵥ (z ∘ Sum.inl) = 0 := congrArg (Prod.fst ∘ Prod.fst) hz
    have h2 : (1 - PB) *ᵥ (z ∘ Sum.inl) = 0 := congrArg (Prod.snd ∘ Prod.fst) hz
    have hinl : z ∘ Sum.inl = 0 := by
      calc z ∘ Sum.inl = (PB + (1 - PB)) *ᵥ (z ∘ Sum.inl) := by simp [add_sub_cancel]
        _ = PB *ᵥ (z ∘ Sum.inl) + (1 - PB) *ᵥ (z ∘ Sum.inl) := add_mulVec _ _ _
        _ = 0 := by rw [h1, h2, add_zero]
    ext k; cases k with
    | inl i => exact congrFun hinl i
    | inr j => exact congrFun (congrArg Prod.snd hz) j
  have hφ_M' (x₁ : n → K) (x₂ : q → K) :
      φ (M' *ᵥ Sum.elim x₁ x₂) = ((B *ᵥ x₂, E *ᵥ x₁), C *ᵥ x₁) := by
    have hinl : (M' *ᵥ Sum.elim x₁ x₂) ∘ Sum.inl = E *ᵥ x₁ + B *ᵥ x₂ := by
      ext i; simp [M', fromBlocks_mulVec]
    have hinr : (M' *ᵥ Sum.elim x₁ x₂) ∘ Sum.inr = C *ᵥ x₁ := by
      ext j; simp [M', fromBlocks_mulVec]
    change ((PB *ᵥ ((M' *ᵥ Sum.elim x₁ x₂) ∘ Sum.inl),
        (1 - PB) *ᵥ ((M' *ᵥ Sum.elim x₁ x₂) ∘ Sum.inl)),
        (M' *ᵥ Sum.elim x₁ x₂) ∘ Sum.inr) = _
    rw [hinl, hinr, mulVec_add, mulVec_mulVec, mulVec_mulVec, hPBE, hPBB, zero_mulVec, zero_add,
      mulVec_add, mulVec_mulVec, mulVec_mulVec, h1PBE, h1PBB, zero_mulVec, add_zero]
  -- Step 4: Identify `φ(range M')` with `(range B × range E) × range C` and sum finranks.
  let pB := LinearMap.range B.mulVecLin
  let pE := LinearMap.range E.mulVecLin
  let pC := LinearMap.range C.mulVecLin
  have hmap : (LinearMap.range M'.mulVecLin).map φ = (pB.prod pE).prod pC := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [mulVecLin_apply, ← Sum.elim_comp_inl_inr x, hφ_M']
      exact ⟨⟨⟨x ∘ Sum.inr, rfl⟩, ⟨x ∘ Sum.inl, rfl⟩⟩, ⟨x ∘ Sum.inl, rfl⟩⟩
    · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, ⟨w, rfl⟩⟩
      let x₁ : n → K := QC *ᵥ w + (1 - QC) *ᵥ v
      refine ⟨M' *ᵥ Sum.elim x₁ u, ⟨Sum.elim x₁ u, rfl⟩, ?_⟩
      rw [hφ_M']
      simp only [x₁, mulVec_add, mulVec_mulVec, hEQC, hE1QC, hCQC, hC1QC, zero_mulVec,
        zero_add, add_zero]
      rfl
  rw [hrank_eq]
  calc M'.rank
      = Module.finrank K ((LinearMap.range M'.mulVecLin).map φ) :=
        (Submodule.equivMapOfInjective φ hφ_inj (LinearMap.range M'.mulVecLin)).finrank_eq
    _ = Module.finrank K ↥((pB.prod pE).prod pC) := by rw [hmap]
    _ = (B.rank + E.rank) + C.rank := by rw [finrank_submodule_prod, finrank_submodule_prod]; rfl
    _ = B.rank + C.rank + E.rank := Nat.add_right_comm B.rank E.rank C.rank

/-- **Marsaglia–Styan bordered-block rank identity for reflexive `{1,2}`-inverses.** Over a field
`K`, if `GB` and `GC` are reflexive `{1,2}`-inverses of `B` and `C`, then
`(fromBlocks A B C 0).rank = B.rank + C.rank + ((1 - B * GB) * A * (1 - GC * C)).rank`. -/
theorem rank_fromBlocks_zero₂₂_of_isReflexiveInverse {m n p q K : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (A : Matrix m n K) {B : Matrix m q K} {C : Matrix p n K}
    {GB : Matrix q m K} {GC : Matrix n p K}
    (hB : IsReflexiveInverse B GB) (hC : IsReflexiveInverse C GC) :
    (fromBlocks A B C (0 : Matrix p q K)).rank =
      B.rank + C.rank + ((1 - B * GB) * A * (1 - GC * C)).rank :=
  rank_fromBlocks_zero₂₂_of_isInnerInverse A hB.isInnerInverse hC.isInnerInverse

/-- **Marsaglia–Styan bordered-block rank identity for Moore–Penrose pseudoinverses.** Over a
star-ordered field `R`,
`(fromBlocks A B C 0).rank = B.rank + C.rank + ((1 - B * B.pinv) * A * (1 - C.pinv * C)).rank`. -/
theorem rank_fromBlocks_zero₂₂_pinv {m n p q R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (A : Matrix m n R) (B : Matrix m q R) (C : Matrix p n R) :
    (fromBlocks A B C (0 : Matrix p q R)).rank =
      B.rank + C.rank + ((1 - B * B.pinv) * A * (1 - C.pinv * C)).rank :=
  rank_fromBlocks_zero₂₂_of_isReflexiveInverse A (isReflexiveInverse_pinv B)
    (isReflexiveInverse_pinv C)

/-- Over any field `K`, `B.rank + C.rank ≤ (fromBlocks A B C 0).rank`. -/
theorem rank_add_rank_le_rank_fromBlocks_zero₂₂ {m n p q K : Type*} [Field K]
    [Finite m] [Fintype n] [Finite p] [Fintype q]
    (A : Matrix m n K) (B : Matrix m q K) (C : Matrix p n K) :
    B.rank + C.rank ≤ (fromBlocks A B C (0 : Matrix p q K)).rank := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype p
  obtain ⟨GB, hB⟩ := exists_isReflexiveInverse B
  obtain ⟨GC, hC⟩ := exists_isReflexiveInverse C
  rw [rank_fromBlocks_zero₂₂_of_isReflexiveInverse A hB hC]
  exact Nat.le_add_right _ _

/-- Dual `(1,1)`-zero **Marsaglia–Styan bordered-block rank identity** for inner `{1}`-inverses:
`(fromBlocks 0 B C D).rank = B.rank + C.rank + ((1 - C * GC) * D * (1 - GB * B)).rank`. -/
theorem rank_fromBlocks_zero₁₁_of_isInnerInverse {m n p q K : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {B : Matrix m q K} {C : Matrix p n K} (D : Matrix p q K)
    {GB : Matrix q m K} {GC : Matrix n p K}
    (hB : IsInnerInverse B GB) (hC : IsInnerInverse C GC) :
    (fromBlocks (0 : Matrix m n K) B C D).rank =
      B.rank + C.rank + ((1 - C * GC) * D * (1 - GB * B)).rank := by
  have hswap : (fromBlocks D C B (0 : Matrix m n K)).submatrix
      (Equiv.sumComm m p) (Equiv.sumComm n q) = fromBlocks (0 : Matrix m n K) B C D := by
    rw [Equiv.sumComm_apply, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap]
  rw [← hswap, rank_submatrix, rank_fromBlocks_zero₂₂_of_isInnerInverse D hC hB,
    Nat.add_comm C.rank B.rank]

/-- Dual `(1,1)`-zero **Marsaglia–Styan bordered-block rank identity** for reflexive
`{1,2}`-inverses:
`(fromBlocks 0 B C D).rank = B.rank + C.rank + ((1 - C * GC) * D * (1 - GB * B)).rank`. -/
theorem rank_fromBlocks_zero₁₁_of_isReflexiveInverse {m n p q K : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {B : Matrix m q K} {C : Matrix p n K} (D : Matrix p q K)
    {GB : Matrix q m K} {GC : Matrix n p K}
    (hB : IsReflexiveInverse B GB) (hC : IsReflexiveInverse C GC) :
    (fromBlocks (0 : Matrix m n K) B C D).rank =
      B.rank + C.rank + ((1 - C * GC) * D * (1 - GB * B)).rank :=
  rank_fromBlocks_zero₁₁_of_isInnerInverse D hB.isInnerInverse hC.isInnerInverse

/-- Dual `(1,1)`-zero **Marsaglia–Styan bordered-block rank identity** for Moore–Penrose
pseudoinverses:
`(fromBlocks 0 B C D).rank = B.rank + C.rank + ((1 - C * C.pinv) * D * (1 - B.pinv * B)).rank`. -/
theorem rank_fromBlocks_zero₁₁_pinv {m n p q R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (B : Matrix m q R) (C : Matrix p n R) (D : Matrix p q R) :
    (fromBlocks (0 : Matrix m n R) B C D).rank =
      B.rank + C.rank + ((1 - C * C.pinv) * D * (1 - B.pinv * B)).rank :=
  rank_fromBlocks_zero₁₁_of_isReflexiveInverse D (isReflexiveInverse_pinv B)
    (isReflexiveInverse_pinv C)

/-- Over any field `K`, `B.rank + C.rank ≤ (fromBlocks 0 B C D).rank`. -/
theorem rank_add_rank_le_rank_fromBlocks_zero₁₁ {m n p q K : Type*} [Field K]
    [Finite m] [Fintype n] [Finite p] [Fintype q]
    (B : Matrix m q K) (C : Matrix p n K) (D : Matrix p q K) :
    B.rank + C.rank ≤ (fromBlocks (0 : Matrix m n K) B C D).rank := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype p
  obtain ⟨GB, hB⟩ := exists_isReflexiveInverse B
  obtain ⟨GC, hC⟩ := exists_isReflexiveInverse C
  rw [rank_fromBlocks_zero₁₁_of_isReflexiveInverse D hB hC]
  exact Nat.le_add_right _ _

end BorderedRank

/-! ### 3. Tian's range-inclusion Schur rank identities and equal-block extensions -/

section RangeInclusionSchur

private lemma mul_pinv_mul_eq_of_range_le {m n q R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype q]
    {A : Matrix m n R} {B : Matrix m q R}
    (hB : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    A * A.pinv * B = B := by
  classical
  ext i j
  obtain ⟨y, hy⟩ := hB ⟨Pi.single j (1 : R), rfl⟩
  have hcol : (A * A.pinv * B) *ᵥ Pi.single j (1 : R) = B *ᵥ Pi.single j (1 : R) := by
    rw [← mulVec_mulVec, show B *ᵥ Pi.single j (1 : R) = A *ᵥ y from hy.symm,
      mulVec_mulVec, mul_pinv_mul_self]
  simpa only [mulVec_single_one, col_apply] using congrFun hcol i

private lemma mul_pinv_mul_eq_of_range_conjTranspose_le {m n p R : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n R} {C : Matrix p n R}
    (hC : LinearMap.range Cᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin) :
    C * A.pinv * A = C := by
  have hright := mul_pinv_mul_eq_of_range_le hC
  have hproj : Aᴴ * Aᴴ.pinv = A.pinv * A := by
    rw [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul A).eq]
  rw [hproj] at hright
  have hconj := congrArg Matrix.conjTranspose hright
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, (isHermitian_pinv_mul A).eq,
    ← Matrix.mul_assoc] at hconj

/-- **Tian's Moore–Penrose range-inclusion Schur rank formula.** Over a star-ordered field `R`,
if `LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin` and
`LinearMap.range Cᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin`, then
`(fromBlocks A B C D).rank = A.rank + (D - C * A.pinv * B).rank`. -/
theorem rank_fromBlocks_of_range_le {m n p q R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {A : Matrix m n R} {B : Matrix m q R} {C : Matrix p n R} (D : Matrix p q R)
    (hB : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin)
    (hC : LinearMap.range Cᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin) :
    (fromBlocks A B C D).rank = A.rank + (D - C * A.pinv * B).rank :=
  rank_fromBlocks_of_mul_eq D (mul_pinv_mul_eq_of_range_conjTranspose_le hC)
    (mul_pinv_mul_eq_of_range_le hB)

/-- Transpose form of `PaperLib.Matrix.rank_fromBlocks_of_range_le` over a star-ordered field with
trivial star involution (such as `ℚ` or `ℝ`). -/
theorem rank_fromBlocks_of_range_transpose_le {m n p q R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [TrivialStar R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {A : Matrix m n R} {B : Matrix m q R} {C : Matrix p n R} (D : Matrix p q R)
    (hB : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin)
    (hC : LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin) :
    (fromBlocks A B C D).rank = A.rank + (D - C * A.pinv * B).rank :=
  rank_fromBlocks_of_range_le D hB (by simpa only [conjTranspose_eq_transpose_of_trivial] using hC)

/-- Dual `(2,2)`-pivot **Tian Moore–Penrose range-inclusion Schur rank formula**: if
`LinearMap.range C.mulVecLin ≤ LinearMap.range D.mulVecLin` and
`LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.range Dᴴ.mulVecLin`, then
`(fromBlocks A B C D).rank = (A - B * D.pinv * C).rank + D.rank`. -/
theorem rank_fromBlocks_of_range_le₂₂ {m n p q R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n R) {B : Matrix m q R} {C : Matrix p n R} {D : Matrix p q R}
    (hC : LinearMap.range C.mulVecLin ≤ LinearMap.range D.mulVecLin)
    (hB : LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.range Dᴴ.mulVecLin) :
    (fromBlocks A B C D).rank = (A - B * D.pinv * C).rank + D.rank :=
  rank_fromBlocks_of_mul_eq₂₂ A (mul_pinv_mul_eq_of_range_conjTranspose_le hB)
    (mul_pinv_mul_eq_of_range_le hC)

/-- Transpose form of `PaperLib.Matrix.rank_fromBlocks_of_range_le₂₂` over a star-ordered field with
trivial star involution. -/
theorem rank_fromBlocks_of_range_transpose_le₂₂ {m n p q R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [TrivialStar R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n R) {B : Matrix m q R} {C : Matrix p n R} {D : Matrix p q R}
    (hC : LinearMap.range C.mulVecLin ≤ LinearMap.range D.mulVecLin)
    (hB : LinearMap.range Bᵀ.mulVecLin ≤ LinearMap.range Dᵀ.mulVecLin) :
    (fromBlocks A B C D).rank = (A - B * D.pinv * C).rank + D.rank :=
  rank_fromBlocks_of_range_le₂₂ A hC
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hB)

end RangeInclusionSchur

/-! ### 4. Equal-block rank reductions -/

section EqualBlockRank

private lemma exists_mul_eq_of_range_le {m n q K : Type*} [CommSemiring K]
    [Fintype n] [Fintype q] {A : Matrix m n K} {B : Matrix m q K}
    (hB : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    ∃ V : Matrix n q K, A * V = B := by
  classical
  have hex (j : q) : ∃ v : n → K, A *ᵥ v = B *ᵥ Pi.single j (1 : K) :=
    hB ⟨Pi.single j (1 : K), rfl⟩
  choose v hv using hex
  refine ⟨Matrix.of fun k j ↦ v j k, ?_⟩
  ext i j
  have hvj : A *ᵥ v j = B.col j := by simpa only [mulVec_single_one] using hv j
  simpa only [mulVec, dotProduct, col_apply, Matrix.mul_apply, Matrix.of_apply] using
    congrFun hvj i

private lemma rank_fromBlocks_self₁₂_of_mul_eq {m n p K : Type*} [Field K]
    [Fintype m] [Fintype n] [Finite p] {A : Matrix m n K} {C : Matrix p n K} (D : Matrix p n K)
    {U : Matrix p m K} (hU : U * A = C) :
    (fromBlocks A A C D).rank = A.rank + (D - C).rank := by
  classical
  cases nonempty_fintype p
  have hshear : blockLowerShear (-U) * fromBlocks A A C D * blockUpperShear (-1) =
      fromBlocks A 0 0 (D - C) := by
    simp only [blockLowerShear_def, blockUpperShear_def, fromBlocks_multiply, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_zero,
      hU, add_zero, neg_add_cancel]
    rw [neg_add_eq_sub, zero_add]
  have hr := congrArg Matrix.rank hshear
  rwa [rank_mul_eq_left_of_isUnit_det _ _ (by rw [det_blockUpperShear]; exact isUnit_one),
    rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_blockLowerShear]; exact isUnit_one),
    rank_fromBlocks_zero] at hr

/-- Over any field `K` with a ring involution, if
`LinearMap.range Cᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin`, then
`(fromBlocks A A C D).rank = A.rank + (D - C).rank`. -/
theorem rank_fromBlocks_self₁₂_of_range_conjTranspose_le {m n p K : Type*} [Field K]
    [StarRing K] [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n K} {C : Matrix p n K} (D : Matrix p n K)
    (hC : LinearMap.range Cᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin) :
    (fromBlocks A A C D).rank = A.rank + (D - C).rank := by
  obtain ⟨V, hV⟩ := exists_mul_eq_of_range_le hC
  exact rank_fromBlocks_self₁₂_of_mul_eq D
    (by simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hV)

/-- Over any field `K`, if `LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin`, then
`(fromBlocks A A C D).rank = A.rank + (D - C).rank`. -/
theorem rank_fromBlocks_self₁₂_of_range_transpose_le {m n p K : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n K} {C : Matrix p n K} (D : Matrix p n K)
    (hC : LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin) :
    (fromBlocks A A C D).rank = A.rank + (D - C).rank := by
  obtain ⟨V, hV⟩ := exists_mul_eq_of_range_le hC
  exact rank_fromBlocks_self₁₂_of_mul_eq D
    (by simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hV)

/-- Dual equal-block rank formula: over any field `K`, if
`LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin`, then
`(fromBlocks A B A D).rank = A.rank + (D - B).rank`. -/
theorem rank_fromBlocks_self₂₁_of_range_le {m n q K : Type*} [Field K]
    [Finite m] [Fintype n] [Fintype q]
    {A : Matrix m n K} {B : Matrix m q K} (D : Matrix m q K)
    (hB : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    (fromBlocks A B A D).rank = A.rank + (D - B).rank := by
  classical
  cases nonempty_fintype m
  obtain ⟨V, hV⟩ := exists_mul_eq_of_range_le hB
  have hshear : blockLowerShear (-1) * fromBlocks A B A D * blockUpperShear (-V) =
      fromBlocks A 0 0 (D - B) := by
    simp only [blockLowerShear_def, blockUpperShear_def, fromBlocks_multiply, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_zero,
      hV, add_zero, neg_add_cancel]
    rw [neg_add_eq_sub, zero_add]
  have hr := congrArg Matrix.rank hshear
  rwa [rank_mul_eq_left_of_isUnit_det _ _ (by rw [det_blockUpperShear]; exact isUnit_one),
    rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_blockLowerShear]; exact isUnit_one),
    rank_fromBlocks_zero] at hr

end EqualBlockRank

/-! ### 5. Rational sharpness counterexample and non-vacuity checks -/

section Witnesses

private lemma rank_eq_one_of_mul_fin_one {K m n : Type*} [Field K] [Fintype n]
    {M : Matrix m n K} (L : Matrix m (Fin 1) K) (R : Matrix (Fin 1) n K)
    (hfac : M = L * R) (hM : M ≠ 0) : M.rank = 1 := by
  refine le_antisymm (hfac ▸ (rank_mul_le_left L R).trans (L.rank_le_card_width.trans (by simp))) ?_
  by_contra hlt
  have hr0 : M.rank = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
  rw [← Nat.le_zero, M.rank_le_iff_exists_eq_mul 0] at hr0
  rcases hr0 with ⟨L₀, R₀, rfl⟩
  exact hM (Matrix.ext fun i j ↦ by simp [Matrix.mul_apply])

private lemma pinv_fin_two_one_e1_rat :
    (Matrix.of ![![(1 : ℚ)], ![0]]).pinv = Matrix.of ![![(1 : ℚ), 0]] := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, IsHermitian.ext fun i j ↦ ?_, IsHermitian.ext fun i j ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply]
  · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pinv_fin_one_two_e1_rat :
    (Matrix.of ![![(1 : ℚ), 0]]).pinv = Matrix.of ![![(1 : ℚ)], ![0]] := by
  have h := congrArg Matrix.conjTranspose pinv_fin_two_one_e1_rat
  rw [← pinv_conjTranspose] at h
  have hL : (Matrix.of ![![(1 : ℚ)], ![0]])ᴴ = Matrix.of ![![(1 : ℚ), 0]] := by
    ext i j; fin_cases i; fin_cases j <;> simp
  have hR : (Matrix.of ![![(1 : ℚ), 0]])ᴴ = Matrix.of ![![(1 : ℚ)], ![0]] := by
    ext i j; fin_cases j; fin_cases i <;> simp
  rwa [hL, hR] at h

private theorem rank_fromBlocks_zero₂₂_pinv_rat_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of ![![1], ![0]]
    let C : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of ![![1, 0]]
    B.rank = 1 ∧ C.rank = 1 ∧ ((1 - B * B.pinv) * A * (1 - C.pinv * C)).rank = 1 ∧
      (fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℚ)).rank = 3 := by
  intro A B C
  have hB_ne : B ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [B] at h00
  have hBr : B.rank = 1 := rank_eq_one_of_mul_fin_one B 1 (Matrix.mul_one B).symm hB_ne
  have hCB : C = Bᵀ := by ext i j; fin_cases i; fin_cases j <;> rfl
  have hCr : C.rank = 1 := by rw [hCB, rank_transpose, hBr]
  have hE_eq : (1 - B * B.pinv) * A * (1 - C.pinv * C) = Matrix.of ![![0, 0], ![0, 2]] := by
    rw [show B.pinv = Matrix.of ![![(1 : ℚ), 0]] from pinv_fin_two_one_e1_rat,
      show C.pinv = Matrix.of ![![(1 : ℚ)], ![0]] from pinv_fin_one_two_e1_rat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hEr : ((1 - B * B.pinv) * A * (1 - C.pinv * C)).rank = 1 := by
    rw [hE_eq]
    refine rank_eq_one_of_mul_fin_one (Matrix.of ![![(0 : ℚ)], ![2]])
      (Matrix.of ![![(0 : ℚ), 1]]) ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · intro h; have h11 := congrFun (congrFun h 1) 1; norm_num at h11
  have hM : (fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℚ)).rank = 3 := by
    rw [rank_fromBlocks_zero₂₂_pinv A B C, hBr, hCr, hEr]
  exact ⟨hBr, hCr, hEr, hM⟩

private theorem exists_rank_fromBlocks_zero₂₂_pinv_pos_rat :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 1) ℚ)
      (C : Matrix (Fin 1) (Fin 2) ℚ),
      0 < B.rank ∧ 0 < C.rank ∧ 0 < ((1 - B * B.pinv) * A * (1 - C.pinv * C)).rank ∧
        (fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℚ)).rank = 3 := by
  obtain ⟨hB, hC, hE, hM⟩ := rank_fromBlocks_zero₂₂_pinv_rat_witness
  exact ⟨_, _, _, hB.symm ▸ Nat.zero_lt_one, hC.symm ▸ Nat.zero_lt_one,
    hE.symm ▸ Nat.zero_lt_one, hM⟩

example :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 1) ℚ)
      (C : Matrix (Fin 1) (Fin 2) ℚ),
      0 < B.rank ∧ 0 < C.rank ∧ 0 < ((1 - B * B.pinv) * A * (1 - C.pinv * C)).rank ∧
        (fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℚ)).rank = 3 :=
  exists_rank_fromBlocks_zero₂₂_pinv_pos_rat

private theorem rank_fromBlocks_self₁₂_sharpness_rat :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 0]]
    let C : Matrix (Fin 2) (Fin 2) ℚ := 1
    let D : Matrix (Fin 2) (Fin 2) ℚ := 1
    A ≠ 0 ∧ ¬ (LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin) ∧
      (fromBlocks A A C D).rank ≠ A.rank + (D - C).rank := by
  intro A C D
  have hA_ne : A ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [A] at h00
  have hnot_range : ¬ (LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin) := by
    intro hle; obtain ⟨u, hu⟩ := hle ⟨![0, 1], rfl⟩
    have h1 := congrFun hu 1
    simp [A, C, mulVec, dotProduct, Function.swap] at h1
  have hAr : A.rank = 1 := by
    refine rank_eq_one_of_mul_fin_one (Matrix.of ![![(1 : ℚ)], ![0]])
      (Matrix.of ![![(1 : ℚ), 0]]) ?_ hA_ne
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hMr : (fromBlocks A A C D).rank = 2 := by
    simpa [C, D] using rank_fromBlocks_of_isUnit₂₂ A A C (isUnit_one : IsUnit D)
  have hne : (fromBlocks A A C D).rank ≠ A.rank + (D - C).rank := by
    rw [hMr, hAr, show D - C = 0 from sub_self 1, rank_zero]; omega
  exact ⟨hA_ne, hnot_range, hne⟩

/-- Rational sharpness counterexample showing that
`(fromBlocks A A C D).rank = A.rank + (D - C).rank` fails without
`LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin`. -/
theorem exists_rank_fromBlocks_self₁₂_ne_rat :
    ∃ A C D : Matrix (Fin 2) (Fin 2) ℚ,
      A ≠ 0 ∧ ¬ (LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin) ∧
        (fromBlocks A A C D).rank ≠ A.rank + (D - C).rank :=
  ⟨_, _, _, rank_fromBlocks_self₁₂_sharpness_rat⟩

end Witnesses

end PaperLib.Matrix
