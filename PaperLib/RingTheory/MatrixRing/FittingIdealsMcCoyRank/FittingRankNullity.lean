/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.FittingIdeal.Basic

import PaperLib.RingTheory.FittingIdeal.McCoy
import PaperLib.RingTheory.FittingIdeal.Projective
import PaperLib.RingTheory.Support.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# Minor Ideals of Matrix Presentations, Block Stabilization, and McCoy Rank

This module extends canonical `Submodule.minorsIdeal`
(`(LinearMap.range A.mulVecLin).minorsIdeal k`) and `TauCeti.fittingIdeal` over arbitrary
commutative rings (proved under standard Lean axioms), developing elementary matrix and block
stabilization moves, presentation independence, base-change annihilator bounds, constant-rank
projective refinements, and McCoy's classical annihilator-based rank-nullity theory.

## Main definitions

* `PaperLib.Matrix.mccoyRank`: the classical annihilator-based McCoy rank of a finite matrix over
  an arbitrary commutative ring (distinct from the unit-minor rank `Matrix.mcCoyRank` in
  `PaperLib.InformationTheory.Coding.FrobeniusDual`).

## Main results

* `PaperLib.Matrix.minorsIdeal_range_transpose`, `PaperLib.Matrix.minorsIdeal_range_map`,
  `PaperLib.Matrix.minorsIdeal_range_submatrix_le`,
  `PaperLib.Matrix.minorsIdeal_range_submatrix_equiv`, `PaperLib.Matrix.minorsIdeal_range_reindex`,
  `PaperLib.Matrix.minorsIdeal_range_eq_bot_of_card_lt_left`,
  `PaperLib.Matrix.minorsIdeal_range_eq_bot_of_card_lt_right`,
  `PaperLib.Matrix.minorsIdeal_range_zero`, `PaperLib.Matrix.minorsIdeal_range_one`: functorial,
  dimension-vanishing, and basic evaluations of matrix minor ideals.
* `PaperLib.Matrix.minorsIdeal_range_mul_le_left`,
  `PaperLib.Matrix.minorsIdeal_range_mul_le_right`,
  `PaperLib.Matrix.minorsIdeal_range_mul_units_left`,
  `PaperLib.Matrix.minorsIdeal_range_mul_units_right`,
  `PaperLib.Matrix.minorsIdeal_range_units_mul_mul`, `PaperLib.Matrix.minorsIdeal_range_swap_mul`,
  `PaperLib.Matrix.minorsIdeal_range_mul_swap`,
  `PaperLib.Matrix.minorsIdeal_range_submatrix_swap_left`,
  `PaperLib.Matrix.minorsIdeal_range_submatrix_swap_right`,
  `PaperLib.Matrix.minorsIdeal_range_rowScale_mul`,
  `PaperLib.Matrix.minorsIdeal_range_mul_rowScale`,
  `PaperLib.Matrix.minorsIdeal_range_transvection_mul`,
  `PaperLib.Matrix.minorsIdeal_range_mul_transvection`: rectangular Cauchy–Binet shrinkage and
  invariance under `GL`, swaps, unit scalings, and transvections.
* `PaperLib.Matrix.minorsIdeal_range_fromBlocks_one`,
  `PaperLib.Matrix.minorsIdeal_range_fromBlocks_upper_one`,
  `PaperLib.Matrix.minorsIdeal_range_fromBlocks_lower_one`,
  `PaperLib.Matrix.minorsIdeal_range_independentOfPresentation`: block stabilization and
  presentation independence of determinantal Fitting ideals.
* `PaperLib.Module.fittingIdeal_baseChange_annihilatorBounds`,
  `PaperLib.Module.projective_and_rankAtStalk_eq_iff_fittingIdeal_of_pos`,
  `PaperLib.Module.projective_and_rankAtStalk_zero_iff_fittingIdeal`: base-change annihilator
  sandwich bounds and sharp positive-rank / zero-rank constant-rank projective characterizations.
* `PaperLib.Matrix.le_mccoyRank_iff`, `PaperLib.Matrix.mccoyRank_eq_iff`,
  `PaperLib.Matrix.mccoyRank_eq_iff_injective`,
  `PaperLib.Matrix.mccoyRank_eq_left_iff_vecMul_injective`, `PaperLib.Matrix.mccoyRank_eq_rank`:
  threshold characterization, McCoy injectivity criteria, `GL`/transpose/submultiplicativity
  invariance, and field rank coincidence.

## References

* H. Fitting, *Die Determinantenideale eines Moduls*, Jahresbericht der Deutschen
  Mathematiker-Vereinigung, 46 (1936), 195–228.
* N. H. McCoy, *Remarks on divisors of zero*, Amer. Math. Monthly 49 (1942), 286–295,
  doi:10.1080/00029890.1942.11991226.
* D. G. Northcott, *Finite Free Resolutions*, Cambridge University Press, 1976,
  doi:10.1017/cbo9780511565892.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
-/

public section

noncomputable section

open Function LinearMap Matrix Module TensorProduct

namespace PaperLib

/-! ### 1. Minor Ideals of Matrices and Elementary Matrix Moves -/

namespace Matrix

section MinorIdeals

variable {R m n p : Type*} [CommRing R]

private lemma minorsIdeal_range_le_iff [Finite m] [Fintype n]
    {A : Matrix m n R} {k : ℕ} {I : Ideal R} :
    (LinearMap.range A.mulVecLin).minorsIdeal k ≤ I ↔
      ∀ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det ∈ I := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix, Ideal.span_le]
  exact ⟨fun h r c ↦ h ⟨(r, c), rfl⟩, by rintro h _ ⟨⟨r, c⟩, rfl⟩; exact h r c⟩

/-- Transposing a finite matrix preserves the `k`-th minor ideal of its column space. -/
theorem minorsIdeal_range_transpose [Fintype m] [Fintype n] (A : Matrix m n R) (k : ℕ) :
    (LinearMap.range Aᵀ.mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  rw [Matrix.mulVecLin_transpose, Matrix.minorsIdeal_range_vecMulLinear]

/-- Matrix minor ideals commute with base change along any ring homomorphism `f : R →+* S`. -/
theorem minorsIdeal_range_map {S : Type*} [CommRing S] [Finite m] [Fintype n] (f : R →+* S)
    (A : Matrix m n R) (k : ℕ) :
    (LinearMap.range (A.map f).mulVecLin).minorsIdeal k =
      ((LinearMap.range A.mulVecLin).minorsIdeal k).map f := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix,
    Matrix.minorsIdeal_range_eq_span_det_submatrix, Ideal.map_span]
  congr 1; ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨r, c⟩, rfl⟩
    exact ⟨(A.submatrix r c).det, ⟨(r, c), rfl⟩,
      by change f (A.submatrix r c).det = ((A.map f).submatrix r c).det; rw [RingHom.map_det]; rfl⟩
  · rintro ⟨x, ⟨⟨r, c⟩, rfl⟩, rfl⟩
    exact ⟨(r, c),
      by change ((A.map f).submatrix r c).det = f (A.submatrix r c).det; rw [RingHom.map_det]; rfl⟩

/-- Passing to any submatrix shrinks the column-space minor ideal. -/
theorem minorsIdeal_range_submatrix_le {m' n' : Type*} [Fintype n]
    [Finite m'] [Fintype n'] (A : Matrix m n R) (r : m' → m) (c : n' → n) (k : ℕ) :
    (LinearMap.range (A.submatrix r c).mulVecLin).minorsIdeal k ≤
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  refine minorsIdeal_range_le_iff.mpr fun r' c' ↦ ?_
  rw [Matrix.submatrix_submatrix]
  exact Matrix.det_submatrix_mem_minorsIdeal_range A _ _

/-- Reindexing rows and columns by equivalences preserves the column-space minor ideal. -/
theorem minorsIdeal_range_submatrix_equiv {m' n' : Type*} [Finite m] [Fintype n]
    [Finite m'] [Fintype n'] (A : Matrix m n R) (em : m' ≃ m) (en : n' ≃ n) (k : ℕ) :
    (LinearMap.range (A.submatrix em en).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  refine le_antisymm (minorsIdeal_range_submatrix_le A em en k) ?_
  have h := minorsIdeal_range_submatrix_le (A.submatrix em en) em.symm en.symm k
  have heq : (A.submatrix em en).submatrix em.symm en.symm = A := by ext i j; simp
  rwa [heq] at h

/-- Reindexing a matrix by equivalences preserves the column-space minor ideal. -/
theorem minorsIdeal_range_reindex {m' n' : Type*} [Finite m] [Fintype n]
    [Finite m'] [Fintype n'] (A : Matrix m n R) (em : m ≃ m') (en : n ≃ n') (k : ℕ) :
    (LinearMap.range (A.reindex em en).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_submatrix_equiv A em.symm en.symm k

/-- If `Fintype.card m < k`, then `(LinearMap.range A.mulVecLin).minorsIdeal k = ⊥`. -/
theorem minorsIdeal_range_eq_bot_of_card_lt_left [Fintype m] [Fintype n] (A : Matrix m n R)
    {k : ℕ} (hk : Fintype.card m < k) :
    (LinearMap.range A.mulVecLin).minorsIdeal k = ⊥ := by
  refine le_bot_iff.mp (minorsIdeal_range_le_iff.mpr fun r c ↦ Ideal.mem_bot.mpr ?_)
  have hninj : ¬ Function.Injective r := fun hr ↦
    hk.not_ge (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r hr)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hninj
  exact Matrix.det_zero_of_row_eq hne (funext fun t ↦ by simp [hij])

/-- If `Fintype.card n < k`, then `(LinearMap.range A.mulVecLin).minorsIdeal k = ⊥`. -/
theorem minorsIdeal_range_eq_bot_of_card_lt_right [Finite m] [Fintype n] (A : Matrix m n R)
    {k : ℕ} (hk : Fintype.card n < k) :
    (LinearMap.range A.mulVecLin).minorsIdeal k = ⊥ := by
  have := Fintype.ofFinite m
  rw [← minorsIdeal_range_transpose]
  exact minorsIdeal_range_eq_bot_of_card_lt_left Aᵀ hk

end MinorIdeals

/-- Every positive-order minor ideal of the zero matrix is `⊥`. -/
theorem minorsIdeal_range_zero (R m n : Type*) [CommRing R] [Finite m] [Fintype n]
    {k : ℕ} (hk : 0 < k) :
    (LinearMap.range (0 : Matrix m n R).mulVecLin).minorsIdeal k = ⊥ := by
  refine le_bot_iff.mp (minorsIdeal_range_le_iff.mpr fun r c ↦ Ideal.mem_bot.mpr ?_)
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hsub : (0 : Matrix m n R).submatrix r c = 0 := rfl
  rw [hsub, Matrix.det_zero]

/-- For the identity matrix on a finite type `n`,
`(LinearMap.range (1 : Matrix n n R).mulVecLin).minorsIdeal k` is `⊤` when `k ≤ Fintype.card n`
and `⊥` otherwise. -/
theorem minorsIdeal_range_one (R n : Type*) [CommRing R] [Fintype n] [DecidableEq n] (k : ℕ) :
    (LinearMap.range (1 : Matrix n n R).mulVecLin).minorsIdeal k =
      if k ≤ Fintype.card n then ⊤ else ⊥ := by
  split_ifs with hk
  · rw [Ideal.eq_top_iff_one]
    let e : Fin k ↪ n :=
      (Fin.castLEEmb hk).trans ((Fintype.equivFin n).symm.toEmbedding)
    have hsub : ((1 : Matrix n n R).submatrix e e) = 1 := by
      ext i j
      simp [Matrix.one_apply, e.injective.eq_iff]
    have hmem := Matrix.det_submatrix_mem_minorsIdeal_range (1 : Matrix n n R) e e
    rwa [hsub, Matrix.det_one] at hmem
  · exact minorsIdeal_range_eq_bot_of_card_lt_left (1 : Matrix n n R) (lt_of_not_ge hk)

section MinorIdeals

variable {R m n p : Type*} [CommRing R]

/-- Rectangular Cauchy–Binet shrinkage on the left: the `k`-th minor ideal of `A * B` is contained
in the `k`-th minor ideal of `B`. -/
theorem minorsIdeal_range_mul_le_left [Fintype n] [Fintype p]
    (A : Matrix m n R) (B : Matrix n p R) (k : ℕ) :
    (LinearMap.range (A * B).mulVecLin).minorsIdeal k ≤
      (LinearMap.range B.mulVecLin).minorsIdeal k := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.minorsIdeal_map_le A.mulVecLin (LinearMap.range B.mulVecLin) k

/-- Rectangular Cauchy–Binet shrinkage on the right: the `k`-th minor ideal of `A * B` is
contained in the `k`-th minor ideal of `A`. -/
theorem minorsIdeal_range_mul_le_right [Finite m] [Fintype n] [Fintype p]
    (A : Matrix m n R) (B : Matrix n p R) (k : ℕ) :
    (LinearMap.range (A * B).mulVecLin).minorsIdeal k ≤
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  have := Fintype.ofFinite m
  rw [← minorsIdeal_range_transpose, Matrix.transpose_mul, ← minorsIdeal_range_transpose A]
  exact minorsIdeal_range_mul_le_left Bᵀ Aᵀ k

/-- Left multiplication by an invertible matrix `U : GL m R` preserves minor ideals. -/
theorem minorsIdeal_range_mul_units_left [Fintype m] [DecidableEq m] [Fintype n]
    (U : GL m R) (A : Matrix m n R) (k : ℕ) :
    (LinearMap.range ((U : Matrix m m R) * A).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  refine le_antisymm (minorsIdeal_range_mul_le_left (U : Matrix m m R) A k) ?_
  have h := minorsIdeal_range_mul_le_left ((U⁻¹ : GL m R) : Matrix m m R)
    ((U : Matrix m m R) * A) k
  have hinv : ((U⁻¹ : GL m R) : Matrix m m R) * ((U : Matrix m m R) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  rwa [hinv] at h

/-- Right multiplication by an invertible matrix `V : GL n R` preserves minor ideals. -/
theorem minorsIdeal_range_mul_units_right [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (V : GL n R) (k : ℕ) :
    (LinearMap.range (A * (V : Matrix n n R)).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  refine le_antisymm (minorsIdeal_range_mul_le_right A (V : Matrix n n R) k) ?_
  have h := minorsIdeal_range_mul_le_right (A * (V : Matrix n n R))
    ((V⁻¹ : GL n R) : Matrix n n R) k
  have hinv : (A * (V : Matrix n n R)) * ((V⁻¹ : GL n R) : Matrix n n R) = A := by
    rw [Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
  rwa [hinv] at h

/-- Two-sided multiplication by invertible matrices `U : GL m R` and `V : GL n R` preserves
minor ideals. -/
theorem minorsIdeal_range_units_mul_mul [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : GL m R) (A : Matrix m n R) (V : GL n R) (k : ℕ) :
    (LinearMap.range ((U : Matrix m m R) * A * (V : Matrix n n R)).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  rw [minorsIdeal_range_mul_units_right, minorsIdeal_range_mul_units_left]

/-- Swapping two rows via `Matrix.swap` preserves minor ideals. -/
theorem minorsIdeal_range_swap_mul [Fintype m] [DecidableEq m] [Fintype n]
    (i₁ i₂ : m) (A : Matrix m n R) (k : ℕ) :
    (LinearMap.range (Matrix.swap R i₁ i₂ * A).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_mul_units_left (Matrix.GeneralLinearGroup.swap R i₁ i₂) A k

/-- Swapping two columns via `Matrix.swap` preserves minor ideals. -/
theorem minorsIdeal_range_mul_swap [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (j₁ j₂ : n) (k : ℕ) :
    (LinearMap.range (A * Matrix.swap R j₁ j₂).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_mul_units_right A (Matrix.GeneralLinearGroup.swap R j₁ j₂) k

/-- Row-swap permutation of `A` preserves minor ideals. -/
theorem minorsIdeal_range_submatrix_swap_left [Finite m] [DecidableEq m] [Fintype n]
    (A : Matrix m n R) (i₁ i₂ : m) (k : ℕ) :
    (LinearMap.range (A.submatrix (Equiv.swap i₁ i₂) _root_.id).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_submatrix_equiv A (Equiv.swap i₁ i₂) (Equiv.refl n) k

/-- Column-swap permutation of `A` preserves minor ideals. -/
theorem minorsIdeal_range_submatrix_swap_right [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (j₁ j₂ : n) (k : ℕ) :
    (LinearMap.range (A.submatrix _root_.id (Equiv.swap j₁ j₂)).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_submatrix_equiv A (Equiv.refl m) (Equiv.swap j₁ j₂) k

/-- Scaling a row by a unit `u : Rˣ` preserves minor ideals. -/
theorem minorsIdeal_range_rowScale_mul [Fintype m] [DecidableEq m] [Fintype n]
    (i : m) (u : Rˣ) (A : Matrix m n R) (k : ℕ) :
    (LinearMap.range (Matrix.rowScale i (u : R) * A).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_mul_units_left (Matrix.GeneralLinearGroup.rowScale i u) A k

/-- Scaling a column by a unit `u : Rˣ` preserves minor ideals. -/
theorem minorsIdeal_range_mul_rowScale [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (j : n) (u : Rˣ) (k : ℕ) :
    (LinearMap.range (A * Matrix.rowScale j (u : R)).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_mul_units_right A (Matrix.GeneralLinearGroup.rowScale j u) k

/-- Left multiplication by an elementary transvection `Matrix.transvection i₁ i₂ c` (`i₁ ≠ i₂`)
preserves minor ideals. -/
theorem minorsIdeal_range_transvection_mul [Fintype m] [DecidableEq m] [Fintype n]
    {i₁ i₂ : m} (h : i₁ ≠ i₂) (c : R) (A : Matrix m n R) (k : ℕ) :
    (LinearMap.range (Matrix.transvection i₁ i₂ c * A).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_mul_units_left (Matrix.GeneralLinearGroup.transvection i₁ i₂ h c) A k

/-- Right multiplication by an elementary transvection `Matrix.transvection j₁ j₂ c` (`j₁ ≠ j₂`)
preserves minor ideals. -/
theorem minorsIdeal_range_mul_transvection [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) {j₁ j₂ : n} (h : j₁ ≠ j₂) (c : R) (k : ℕ) :
    (LinearMap.range (A * Matrix.transvection j₁ j₂ c).mulVecLin).minorsIdeal k =
      (LinearMap.range A.mulVecLin).minorsIdeal k :=
  minorsIdeal_range_mul_units_right A (Matrix.GeneralLinearGroup.transvection j₁ j₂ h c) k

/-! ### 2. Block Stabilization and Presentation Independence -/

private lemma det_fromBlocks_unit_cons (A : Matrix m n R) {k : ℕ}
    (r : Fin k → m) (c : Fin k → n) :
    ((Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
        (1 : Matrix Unit Unit R)).submatrix
      (Fin.cons (Sum.inr ()) (Sum.inl ∘ r))
      (Fin.cons (Sum.inr ()) (Sum.inl ∘ c))).det = (A.submatrix r c).det := by
  let B := Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
    (1 : Matrix Unit Unit R)
  let M := B.submatrix (Fin.cons (Sum.inr ()) (Sum.inl ∘ r))
    (Fin.cons (Sum.inr ()) (Sum.inl ∘ c))
  change M.det = (A.submatrix r c).det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hMsub : M.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = A.submatrix r c := by
    ext i j; simp [M, B]
  have htail : ∑ j : Fin k, (-1 : R) ^ j.succ.val * M 0 j.succ *
      (M.submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [show M 0 j.succ = 0 by simp [M, B]]
  have hM00 : M 0 0 = 1 := by simp [M, B]
  rw [hM00, hMsub, htail]; simp

private lemma det_fromBlocks_unit_mem_of_unique_inr [Fintype n] (A : Matrix m n R) {k : ℕ}
    (row' : Fin (k + 1) → m ⊕ Unit) (col' : Fin (k + 1) → n ⊕ Unit)
    {i₀ j₀ : Fin (k + 1)} (hi₀ : row' i₀ = Sum.inr ()) (hj₀ : col' j₀ = Sum.inr ())
    (hrow_uniq : ∀ i, i ≠ i₀ → row' i ≠ Sum.inr ())
    (hcol_uniq : ∀ j, j ≠ j₀ → col' j ≠ Sum.inr ()) :
    ((Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
        (1 : Matrix Unit Unit R)).submatrix row' col').det ∈
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  let B := Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
    (1 : Matrix Unit Unit R)
  let M := B.submatrix row' col'
  change M.det ∈ (LinearMap.range A.mulVecLin).minorsIdeal k
  -- Step 1: Permute the unique `Sum.inr ()` row and column to index `(0, 0)`.
  let M' := M.submatrix (Equiv.swap 0 i₀) (Equiv.swap 0 j₀)
  have hdet_eq : M'.det = (Equiv.swap (0 : Fin (k + 1)) i₀).sign *
      (Equiv.swap (0 : Fin (k + 1)) j₀).sign * M.det := by
    have h1 := Matrix.det_permute (Equiv.swap (0 : Fin (k + 1)) i₀) M
    have h2 : M'.det = ((M.submatrix (Equiv.swap (0 : Fin (k + 1)) i₀) _root_.id)ᵀ.submatrix
        (Equiv.swap (0 : Fin (k + 1)) j₀) _root_.id).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [h2, Matrix.det_permute, Matrix.det_transpose, h1]; ring
  -- Step 2: Extract the complementary `k × k` indices in `m` and `n` and expand row `0`.
  have hrow_sub (i : Fin k) : ∃ a : m,
      row' (Equiv.swap (0 : Fin (k + 1)) i₀ i.succ) = Sum.inl a := by
    have hne : Equiv.swap (0 : Fin (k + 1)) i₀ i.succ ≠ i₀ := fun h ↦
      Fin.succ_ne_zero i ((Equiv.swap (0 : Fin (k + 1)) i₀).injective
        (h.trans (Equiv.swap_apply_left 0 i₀).symm))
    rcases h : row' (Equiv.swap (0 : Fin (k + 1)) i₀ i.succ) with a | u
    · exact ⟨a, rfl⟩
    · exact (hrow_uniq _ hne h).elim
  have hcol_sub (j : Fin k) : ∃ b : n,
      col' (Equiv.swap (0 : Fin (k + 1)) j₀ j.succ) = Sum.inl b := by
    have hne : Equiv.swap (0 : Fin (k + 1)) j₀ j.succ ≠ j₀ := fun h ↦
      Fin.succ_ne_zero j ((Equiv.swap (0 : Fin (k + 1)) j₀).injective
        (h.trans (Equiv.swap_apply_left 0 j₀).symm))
    rcases h : col' (Equiv.swap (0 : Fin (k + 1)) j₀ j.succ) with b | u
    · exact ⟨b, rfl⟩
    · exact (hcol_uniq _ hne h).elim
  choose r hr using hrow_sub
  choose c hc using hcol_sub
  have hM' : M'.det ∈ (LinearMap.range A.mulVecLin).minorsIdeal k := by
    have hM'00 : M' 0 0 = 1 := by simp [M', M, B, Equiv.swap_apply_left, hi₀, hj₀]
    have hdetM' : M'.det = (A.submatrix r c).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hhead : (-1 : R) ^ (0 : Fin (k + 1)).val * M' 0 0 *
          (M'.submatrix Fin.succ (0 : Fin (k + 1)).succAbove).det =
          (A.submatrix r c).det := by
        have hsub : M'.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = A.submatrix r c := by
          ext i j; simp [M', M, B, hr i, hc j]
        rw [hM'00, hsub]; simp
      have htail : ∑ j : Fin k, (-1 : R) ^ j.succ.val * M' 0 j.succ *
          (M'.submatrix Fin.succ j.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have h0 : M' 0 j.succ = 0 := by simp [M', M, B, Equiv.swap_apply_left, hi₀, hc j]
          rw [h0, mul_zero, zero_mul]
      rw [hhead, htail, add_zero]
    rw [hdetM']; exact Matrix.det_submatrix_mem_minorsIdeal_range A r c
  -- Step 3: Recover `M.det` up to unit permutation signs.
  have hsign (σ : Equiv.Perm (Fin (k + 1))) : (σ.sign : R) * (σ.sign : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hM_mul : M.det = (Equiv.swap (0 : Fin (k + 1)) i₀).sign *
      (Equiv.swap (0 : Fin (k + 1)) j₀).sign * M'.det := by
    rw [hdet_eq]
    calc M.det = 1 * 1 * M.det := by ring
      _ = (((Equiv.swap (0 : Fin (k + 1)) i₀).sign : R) * _) *
            (((Equiv.swap (0 : Fin (k + 1)) j₀).sign : R) * _) * M.det := by rw [hsign, hsign]
      _ = _ := by ring
  rw [hM_mul]; exact Ideal.mul_mem_left _ _ hM'

private lemma det_fromBlocks_unit_mem_of_no_inr [Fintype n] (A : Matrix m n R) {k : ℕ}
    (row' : Fin (k + 1) → m ⊕ Unit) (col' : Fin (k + 1) → n ⊕ Unit)
    (hrow : ∀ i, row' i ≠ Sum.inr ()) (hcol : ∀ j, col' j ≠ Sum.inr ()) :
    ((Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
        (1 : Matrix Unit Unit R)).submatrix row' col').det ∈
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  have hrow_inl (i : Fin (k + 1)) : ∃ a : m, row' i = Sum.inl a := by
    rcases h : row' i with a | u; exacts [⟨a, rfl⟩, (hrow i h).elim]
  have hcol_inl (j : Fin (k + 1)) : ∃ b : n, col' j = Sum.inl b := by
    rcases h : col' j with b | u; exacts [⟨b, rfl⟩, (hcol j h).elim]
  choose r hr using hrow_inl
  choose c hc using hcol_inl
  have hsub : (Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
      (1 : Matrix Unit Unit R)).submatrix row' col' = A.submatrix r c := by
    ext i j; simp [hr i, hc j]
  rw [hsub]
  exact Submodule.minorsIdeal_succ_le _ k (Matrix.det_submatrix_mem_minorsIdeal_range A r c)

private lemma det_fromBlocks_unit_mem [Fintype n] (A : Matrix m n R) {k : ℕ}
    (row' : Fin (k + 1) → m ⊕ Unit) (col' : Fin (k + 1) → n ⊕ Unit) :
    ((Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
        (1 : Matrix Unit Unit R)).submatrix row' col').det ∈
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  let B := Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
    (1 : Matrix Unit Unit R)
  let M := B.submatrix row' col'
  change M.det ∈ (LinearMap.range A.mulVecLin).minorsIdeal k
  by_cases hrow : ∃ i, row' i = Sum.inr ()
  · obtain ⟨i₀, hi₀⟩ := hrow
    by_cases hrow2 : ∃ i₁, i₁ ≠ i₀ ∧ row' i₁ = Sum.inr ()
    · obtain ⟨i₁, hne, hi₁⟩ := hrow2
      rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [M, B, hi₀, hi₁])]
      exact zero_mem _
    · push Not at hrow2
      by_cases hcol : ∃ j, col' j = Sum.inr ()
      · obtain ⟨j₀, hj₀⟩ := hcol
        by_cases hcol2 : ∃ j₁, j₁ ≠ j₀ ∧ col' j₁ = Sum.inr ()
        · obtain ⟨j₁, hne, hj₁⟩ := hcol2
          rw [Matrix.det_zero_of_column_eq hne fun i ↦ by
            rcases hri : row' i with a | u <;> simp [M, B, hri, hj₀, hj₁]]
          exact zero_mem _
        · push Not at hcol2
          exact det_fromBlocks_unit_mem_of_unique_inr A row' col' hi₀ hj₀ hrow2 hcol2
      · push Not at hcol
        rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ by
          rcases hj : col' j with b | u
          · simp [M, B, hi₀, hj]
          · exact (hcol j hj).elim]
        exact zero_mem _
  · push Not at hrow
    by_cases hcol : ∃ j, col' j = Sum.inr ()
    · obtain ⟨j₀, hj₀⟩ := hcol
      rw [Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ by
        rcases hi : row' i with a | u
        · simp [M, B, hi, hj₀]
        · exact (hrow i hi).elim]
      exact zero_mem _
    · push Not at hcol
      exact det_fromBlocks_unit_mem_of_no_inr A row' col' hrow hcol

private lemma minorsIdeal_range_fromBlocks_unit [Finite m] [Fintype n] (A : Matrix m n R) (k : ℕ) :
    (LinearMap.range (Matrix.fromBlocks A (0 : Matrix m Unit R) (0 : Matrix Unit n R)
        (1 : Matrix Unit Unit R)).mulVecLin).minorsIdeal (k + 1) =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  refine le_antisymm ?_ ?_
  · exact minorsIdeal_range_le_iff.mpr fun r c ↦ det_fromBlocks_unit_mem A r c
  · refine minorsIdeal_range_le_iff.mpr fun r c ↦ ?_
    rw [← det_fromBlocks_unit_cons A r c]
    exact Matrix.det_submatrix_mem_minorsIdeal_range _ _ _

/-- **Block stabilization (`Fin r`):** adjoining an `r × r` identity block shifts minor ideal
indices by `r`. -/
theorem minorsIdeal_range_fromBlocks_one [Finite m] [Fintype n] (A : Matrix m n R) (r k : ℕ) :
    (LinearMap.range (Matrix.fromBlocks A (0 : Matrix m (Fin r) R) (0 : Matrix (Fin r) n R)
        (1 : Matrix (Fin r) (Fin r) R)).mulVecLin).minorsIdeal (k + r) =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  induction r generalizing k with
  | zero =>
    let hm : m ≃ m ⊕ Fin 0 := (Equiv.sumEmpty m (Fin 0)).symm
    let hn : n ≃ n ⊕ Fin 0 := (Equiv.sumEmpty n (Fin 0)).symm
    let B0 := Matrix.fromBlocks A (0 : Matrix m (Fin 0) R) (0 : Matrix (Fin 0) n R)
      (1 : Matrix (Fin 0) (Fin 0) R)
    have hsub : B0.submatrix hm hn = A := by ext i j; simp [B0, hm, hn]
    rw [Nat.add_zero, ← minorsIdeal_range_submatrix_equiv B0 hm hn k, hsub]
  | succ r ih =>
    let eFin : Fin (r + 1) ≃ Fin r ⊕ Unit :=
      { toFun := Fin.lastCases (Sum.inr ()) Sum.inl
        invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last r)
        left_inv := fun i ↦ by refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun x ↦ by rcases x with a | u <;> simp }
    let em : (m ⊕ Fin r) ⊕ Unit ≃ m ⊕ Fin (r + 1) :=
      (Equiv.sumAssoc m (Fin r) Unit).trans (Equiv.sumCongr (.refl m) eFin.symm)
    let en : (n ⊕ Fin r) ⊕ Unit ≃ n ⊕ Fin (r + 1) :=
      (Equiv.sumAssoc n (Fin r) Unit).trans (Equiv.sumCongr (.refl n) eFin.symm)
    let B := Matrix.fromBlocks A (0 : Matrix m (Fin (r + 1)) R) (0 : Matrix (Fin (r + 1)) n R)
      (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    let B₀ := Matrix.fromBlocks A (0 : Matrix m (Fin r) R) (0 : Matrix (Fin r) n R)
      (1 : Matrix (Fin r) (Fin r) R)
    have hsub : B.submatrix em en =
        Matrix.fromBlocks B₀ (0 : Matrix (m ⊕ Fin r) Unit R) (0 : Matrix Unit (n ⊕ Fin r) R)
          (1 : Matrix Unit Unit R) := by
      ext x y; rcases x with (i | a) | u <;> rcases y with (j | b) | v <;>
        simp [B, B₀, em, en, Matrix.one_apply, eFin, (Fin.castSucc_lt_last _).ne,
          (Fin.castSucc_lt_last _).ne.symm]
    rw [← Nat.add_assoc, ← minorsIdeal_range_submatrix_equiv B em en (k + r + 1), hsub,
      minorsIdeal_range_fromBlocks_unit B₀ (k + r)]
    exact ih k

/-- Block stabilization for upper-triangular extension `fromBlocks A C 0 1`. -/
theorem minorsIdeal_range_fromBlocks_upper_one [Finite m] [Fintype n]
    (A : Matrix m n R) {r : ℕ} (C : Matrix m (Fin r) R) (k : ℕ) :
    (LinearMap.range (Matrix.fromBlocks A C (0 : Matrix (Fin r) n R)
        (1 : Matrix (Fin r) (Fin r) R)).mulVecLin).minorsIdeal (k + r) =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  classical
  have := Fintype.ofFinite m
  let U : GL (m ⊕ Fin r) R :=
    { val := Matrix.fromBlocks (1 : Matrix m m R) (-C) 0 (1 : Matrix (Fin r) (Fin r) R)
      inv := Matrix.fromBlocks (1 : Matrix m m R) C 0 (1 : Matrix (Fin r) (Fin r) R)
      val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  have hmul : (U : Matrix (m ⊕ Fin r) (m ⊕ Fin r) R) *
      Matrix.fromBlocks A C (0 : Matrix (Fin r) n R) (1 : Matrix (Fin r) (Fin r) R) =
      Matrix.fromBlocks A (0 : Matrix m (Fin r) R) (0 : Matrix (Fin r) n R)
        (1 : Matrix (Fin r) (Fin r) R) := by
    change Matrix.fromBlocks (1 : Matrix m m R) (-C) 0 (1 : Matrix (Fin r) (Fin r) R) *
      Matrix.fromBlocks A C (0 : Matrix (Fin r) n R) (1 : Matrix (Fin r) (Fin r) R) = _
    rw [Matrix.fromBlocks_multiply]; simp
  rw [← minorsIdeal_range_mul_units_left U _ (k + r), hmul]
  exact minorsIdeal_range_fromBlocks_one A r k

/-- Block stabilization for lower-triangular extension `fromBlocks A 0 B 1`. -/
theorem minorsIdeal_range_fromBlocks_lower_one [Finite m] [Fintype n]
    (A : Matrix m n R) {r : ℕ} (B : Matrix (Fin r) n R) (k : ℕ) :
    (LinearMap.range (Matrix.fromBlocks A (0 : Matrix m (Fin r) R) B
        (1 : Matrix (Fin r) (Fin r) R)).mulVecLin).minorsIdeal (k + r) =
      (LinearMap.range A.mulVecLin).minorsIdeal k := by
  have := Fintype.ofFinite m
  rw [← minorsIdeal_range_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one, minorsIdeal_range_fromBlocks_upper_one Aᵀ Bᵀ k,
    minorsIdeal_range_transpose]

/-- **Presentation independence of determinantal Fitting ideals.** Given any two finite exact
matrix presentations `(m₁ → R) →^{A} (n₁ → R) →^{π₁} M₁ → 0` and
`(m₂ → R) →^{B} (n₂ → R) →^{π₂} M₂ → 0` with an `R`-linear equivalence `e : M₁ ≃ₗ[R] M₂`,
`(LinearMap.range A.mulVecLin).minorsIdeal (Fintype.card n₁ - i) =
  (LinearMap.range B.mulVecLin).minorsIdeal (Fintype.card n₂ - i)` holds for all `i : ℕ`. -/
theorem minorsIdeal_range_independentOfPresentation {M₁ M₂ m₁ n₁ m₂ n₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A : Matrix n₁ m₁ R) (π₁ : (n₁ → R) →ₗ[R] M₁)
    (hex₁ : Function.Exact A.mulVecLin π₁) (hπ₁ : Function.Surjective π₁)
    (B : Matrix n₂ m₂ R) (π₂ : (n₂ → R) →ₗ[R] M₂)
    (hex₂ : Function.Exact B.mulVecLin π₂) (hπ₂ : Function.Surjective π₂)
    (e : M₁ ≃ₗ[R] M₂) (i : ℕ) :
    (LinearMap.range A.mulVecLin).minorsIdeal (Fintype.card n₁ - i) =
      (LinearMap.range B.mulVecLin).minorsIdeal (Fintype.card n₂ - i) := by
  let : Module.Finite R M₁ := Module.Finite.of_surjective π₁ hπ₁
  let : Module.Finite R M₂ := Module.Finite.of_surjective π₂ hπ₂
  nontriviality R
  have h₁ := TauCeti.fittingIdeal_eq_minorsIdeal_range_of_exact hex₁ hπ₁ i
  have h₂ := TauCeti.fittingIdeal_eq_minorsIdeal_range_of_exact hex₂ hπ₂ i
  rw [Module.finrank_pi] at h₁ h₂
  rw [← h₁, ← h₂, TauCeti.fittingIdeal_congr e i]

end MinorIdeals

end Matrix

namespace Module

section FittingExtensions

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma baseChange_surjective_fin {S : Type*} [CommRing S] [Algebra R S] {n : ℕ}
    (π : (Fin n → R) →ₗ[R] M) (hπ : Function.Surjective π) :
    Function.Surjective
      (Fintype.linearCombination S (fun i : Fin n ↦ (1 : S) ⊗ₜ[R] π (Pi.single i 1))) := by
  let ψ := Fintype.linearCombination S (fun i : Fin n ↦ (1 : S) ⊗ₜ[R] π (Pi.single i 1))
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _; induction z using TensorProduct.inductionOn with
  | tmul s m =>
    obtain ⟨x, rfl⟩ := hπ m; classical
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
    have htmul : s ⊗ₜ[R] π x = ψ (fun i ↦ s * algebraMap R S (x i)) := by
      conv_lhs => rw [hx, map_sum]
      rw [TensorProduct.tmul_sum]; simp only [ψ, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm _ s,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact htmul ▸ LinearMap.mem_range_self ψ _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- Combined base-change, annihilator-sandwich, and radical theorem along any ring extension
`Algebra R S` and finite generating surjection `π : (Fin n → R) →ₗ[R] M`. -/
theorem fittingIdeal_baseChange_annihilatorBounds [Module.Finite R M]
    (S : Type*) [CommRing S] [Algebra R S] {n : ℕ} (π : (Fin n → R) →ₗ[R] M)
    (hπ : Function.Surjective π) :
    (∀ i : ℕ, TauCeti.fittingIdeal S (S ⊗[R] M) i =
        (TauCeti.fittingIdeal R M i).map (algebraMap R S)) ∧
      (Module.annihilator S (S ⊗[R] M) ^ n ≤ TauCeti.fittingIdeal S (S ⊗[R] M) 0 ∧
        TauCeti.fittingIdeal S (S ⊗[R] M) 0 ≤ Module.annihilator S (S ⊗[R] M)) ∧
      (Module.annihilator R M ^ n).map (algebraMap R S) ≤ TauCeti.fittingIdeal S (S ⊗[R] M) 0 ∧
      (TauCeti.fittingIdeal S (S ⊗[R] M) 0).radical =
        (Module.annihilator S (S ⊗[R] M)).radical := by
  have hbc : ∀ i : ℕ, TauCeti.fittingIdeal S (S ⊗[R] M) i =
      (TauCeti.fittingIdeal R M i).map (algebraMap R S) :=
    TauCeti.fittingIdeal_baseChange M S
  exact ⟨hbc,
    ⟨Module.annihilator_pow_le_fittingIdeal_zero_of_surjective (baseChange_surjective_fin π hπ),
      TauCeti.fittingIdeal_zero_le_annihilator⟩,
    (hbc 0).symm ▸ Ideal.map_mono (Module.annihilator_pow_le_fittingIdeal_zero_of_surjective hπ),
    Module.radical_fittingIdeal_zero_eq_radical_annihilator⟩

/-- Sharp positive-rank (`r ≥ 1`) two-condition criterion for constant-rank finite projective
modules via `TauCeti.fittingIdeal`. -/
theorem projective_and_rankAtStalk_eq_iff_fittingIdeal_of_pos [Module.Finite R M]
    {r : ℕ} (hr : 1 ≤ r) :
    (Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) ↔
      TauCeti.fittingIdeal R M (r - 1) = ⊥ ∧ TauCeti.fittingIdeal R M r = ⊤ := by
  have htfae := TauCeti.constant_rank_projective_tfae (R := R) (M := M) r
  have hiff : (Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) ↔
      (r = 0 ∨ TauCeti.fittingIdeal R M (r - 1) = ⊥) ∧ TauCeti.fittingIdeal R M r = ⊤ :=
    htfae.out 1 4
  rw [hiff]
  have hne : r ≠ 0 := by omega
  simp [hne]

/-- Rank-zero specialization of constant-rank projectivity via `TauCeti.fittingIdeal`. -/
theorem projective_and_rankAtStalk_zero_iff_fittingIdeal [Module.Finite R M] :
    (Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = 0) ↔
      TauCeti.fittingIdeal R M 0 = ⊤ := by
  rw [TauCeti.projective_and_rankAtStalk_eq_iff_fittingIdeal (r := 0)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim, h⟩⟩

end FittingExtensions

end Module

/-! ### 3. Classical Annihilator-Based McCoy Rank -/

namespace Matrix

section McCoyRank

/-- The **classical McCoy rank** of a finite matrix `A : Matrix m n R` over a commutative ring `R`:
the largest `k ≤ min (Fintype.card m) (Fintype.card n)` such that
`((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥` when `Nontrivial R`, and `0` on
trivial rings (`Subsingleton R`). Note: this is the annihilator-based McCoy rank over arbitrary
commutative rings (coinciding with `Matrix.rank` over fields), distinct from the unit-minor rank
`Matrix.mcCoyRank` in `PaperLib.InformationTheory.Coding.FrobeniusDual`. -/
def mccoyRank {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] (A : Matrix m n R) : ℕ :=
  sSup {k : ℕ | Nontrivial R ∧ k ≤ min (Fintype.card m) (Fintype.card n) ∧
    ((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥}

/-- Definitional unfolding of `PaperLib.Matrix.mccoyRank`. -/
theorem mccoyRank_def {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) :
    mccoyRank A =
      sSup {k : ℕ | Nontrivial R ∧ k ≤ min (Fintype.card m) (Fintype.card n) ∧
        ((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥} := by
  unfold mccoyRank
  rfl

private lemma zero_mem_mccoyRankSet {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (hR : Nontrivial R) (A : Matrix m n R) :
    0 ∈ {k : ℕ | Nontrivial R ∧ k ≤ min (Fintype.card m) (Fintype.card n) ∧
      ((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥} := by
  refine ⟨hR, Nat.zero_le _, ?_⟩
  rw [Submodule.minorsIdeal_zero, eq_bot_iff]
  exact fun r hr ↦ by simpa using Submodule.mem_annihilator.mp hr (1 : R)

/-- Over a trivial ring (`Subsingleton R`), `mccoyRank A = 0`. -/
@[simp, grind =]
theorem mccoyRank_of_subsingleton {R m n : Type*} [CommRing R] [Subsingleton R]
    [Fintype m] [Fintype n] (A : Matrix m n R) :
    mccoyRank A = 0 := by
  rw [mccoyRank_def]
  have hempty :
      {k : ℕ | Nontrivial R ∧ k ≤ min (Fintype.card m) (Fintype.card n) ∧
        ((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hk ↦ @not_nontrivial R _ hk.1
  rw [hempty, csSup_empty, Nat.bot_eq_zero]

/-- `mccoyRank A` never exceeds `min (Fintype.card m) (Fintype.card n)`. -/
theorem mccoyRank_le_min {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) :
    mccoyRank A ≤ min (Fintype.card m) (Fintype.card n) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [mccoyRank_of_subsingleton]
    exact Nat.zero_le _
  · rw [mccoyRank_def]
    exact csSup_le ⟨0, zero_mem_mccoyRankSet hR A⟩ fun _ hk ↦ hk.2.1

/-- `mccoyRank A` never exceeds `Fintype.card m`. -/
theorem mccoyRank_le_left {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) :
    mccoyRank A ≤ Fintype.card m :=
  (mccoyRank_le_min A).trans (min_le_left _ _)

/-- `mccoyRank A` never exceeds `Fintype.card n`. -/
theorem mccoyRank_le_right {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) :
    mccoyRank A ≤ Fintype.card n :=
  (mccoyRank_le_min A).trans (min_le_right _ _)

/-- The minor ideal of order `mccoyRank A` always has zero annihilator. -/
theorem annihilator_minorsIdeal_range_mccoyRank {R m n : Type*} [CommRing R]
    [Fintype m] [Fintype n] (A : Matrix m n R) :
    ((LinearMap.range A.mulVecLin).minorsIdeal (mccoyRank A)).annihilator = ⊥ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [mccoyRank_def]
    exact (Nat.sSup_mem ⟨0, zero_mem_mccoyRankSet hR A⟩
      ⟨min (Fintype.card m) (Fintype.card n), fun _ hk ↦ hk.2.1⟩).2.2

/-- Over a nontrivial commutative ring, `k ≤ mccoyRank A` holds if and only if
`((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥`. -/
theorem le_mccoyRank_iff {R m n : Type*} [CommRing R] [Nontrivial R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (k : ℕ) :
    k ≤ mccoyRank A ↔ ((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥ := by
  constructor
  · intro hk
    have hle : (LinearMap.range A.mulVecLin).minorsIdeal (mccoyRank A) ≤
        (LinearMap.range A.mulVecLin).minorsIdeal k :=
      Submodule.minorsIdeal_antitone _ hk
    have hann : ((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator ≤
        ((LinearMap.range A.mulVecLin).minorsIdeal (mccoyRank A)).annihilator :=
      Submodule.annihilator_mono hle
    rw [annihilator_minorsIdeal_range_mccoyRank A, le_bot_iff] at hann
    exact hann
  · intro hk
    have hkmin : k ≤ min (Fintype.card m) (Fintype.card n) := by
      by_contra! hgt
      have hbot : (LinearMap.range A.mulVecLin).minorsIdeal k = ⊥ := by
        rcases min_lt_iff.mp hgt with hkm | hkn
        · exact minorsIdeal_range_eq_bot_of_card_lt_left A hkm
        · exact minorsIdeal_range_eq_bot_of_card_lt_right A hkn
      rw [hbot, Submodule.annihilator_bot] at hk
      exact top_ne_bot hk
    rw [mccoyRank_def]
    exact le_csSup ⟨min (Fintype.card m) (Fintype.card n), fun _ ht ↦ ht.2.1⟩
      ⟨‹Nontrivial R›, hkmin, hk⟩

/-- Over a nontrivial commutative ring, `mccoyRank A = k` iff
`((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥` and
`((LinearMap.range A.mulVecLin).minorsIdeal (k + 1)).annihilator ≠ ⊥`. -/
theorem mccoyRank_eq_iff {R m n : Type*} [CommRing R] [Nontrivial R] [Fintype m] [Fintype n]
    (A : Matrix m n R) (k : ℕ) :
    mccoyRank A = k ↔
      ((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥ ∧
        ((LinearMap.range A.mulVecLin).minorsIdeal (k + 1)).annihilator ≠ ⊥ := by
  simp only [← le_mccoyRank_iff A, ne_eq]
  omega

/-- **McCoy rank-nullity characterization of injectivity:** over a nontrivial commutative ring,
`A.mulVecLin` is injective if and only if `mccoyRank A = Fintype.card n`. -/
theorem mccoyRank_eq_iff_injective {R m n : Type*} [CommRing R] [Nontrivial R]
    [Fintype m] [Fintype n] (A : Matrix m n R) :
    mccoyRank A = Fintype.card n ↔ Function.Injective A.mulVecLin := by
  rw [Matrix.mulVecLin_injective_iff_annihilator_minorsIdeal_eq_bot, ← le_mccoyRank_iff]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (mccoyRank_le_right A) h⟩

/-- Row dual of `mccoyRank_eq_iff_injective`: `A.vecMul` is injective iff
`mccoyRank A = Fintype.card m`. -/
theorem mccoyRank_eq_left_iff_vecMul_injective {R m n : Type*} [CommRing R] [Nontrivial R]
    [Fintype m] [Fintype n] (A : Matrix m n R) :
    mccoyRank A = Fintype.card m ↔ Function.Injective A.vecMul := by
  rw [Matrix.vecMul_injective_iff_annihilator_minorsIdeal_eq_bot,
    Matrix.minorsIdeal_range_vecMulLinear, ← le_mccoyRank_iff]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (mccoyRank_le_left A) h⟩

private lemma mccoyRank_eq_of_minorsIdeal_eq {R m₁ n₁ m₂ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R)
    (h : ∀ k, (LinearMap.range A.mulVecLin).minorsIdeal k =
      (LinearMap.range B.mulVecLin).minorsIdeal k) :
    mccoyRank A = mccoyRank B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp
  · refine le_antisymm ((le_mccoyRank_iff B (mccoyRank A)).mpr ?_)
        ((le_mccoyRank_iff A (mccoyRank B)).mpr ?_)
    · rw [← h (mccoyRank A)]
      exact annihilator_minorsIdeal_range_mccoyRank A
    · rw [h (mccoyRank B)]
      exact annihilator_minorsIdeal_range_mccoyRank B

/-- Reindexing rows and columns by equivalences preserves `mccoyRank`. -/
theorem mccoyRank_submatrix_equiv {R m n m' n' : Type*} [CommRing R]
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n R) (em : m' ≃ m) (en : n' ≃ n) :
    mccoyRank (A.submatrix em en) = mccoyRank A :=
  mccoyRank_eq_of_minorsIdeal_eq _ A fun k ↦ minorsIdeal_range_submatrix_equiv A em en k

/-- Reindexing a matrix by equivalences preserves `mccoyRank`. -/
theorem mccoyRank_reindex {R m n m' n' : Type*} [CommRing R]
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n R) (em : m ≃ m') (en : n ≃ n') :
    mccoyRank (A.reindex em en) = mccoyRank A :=
  mccoyRank_submatrix_equiv A em.symm en.symm

/-- Left multiplication by an invertible matrix `U : GL m R` preserves `mccoyRank`. -/
theorem mccoyRank_units_mul {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n]
    (U : GL m R) (A : Matrix m n R) :
    mccoyRank ((U : Matrix m m R) * A) = mccoyRank A :=
  mccoyRank_eq_of_minorsIdeal_eq _ A fun k ↦ minorsIdeal_range_mul_units_left U A k

/-- Right multiplication by an invertible matrix `V : GL n R` preserves `mccoyRank`. -/
theorem mccoyRank_mul_units {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (V : GL n R) :
    mccoyRank (A * (V : Matrix n n R)) = mccoyRank A :=
  mccoyRank_eq_of_minorsIdeal_eq _ A fun k ↦ minorsIdeal_range_mul_units_right A V k

/-- Two-sided multiplication by `GL` matrices preserves `mccoyRank`. -/
theorem mccoyRank_units_mul_mul {R m n : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : GL m R) (A : Matrix m n R) (V : GL n R) :
    mccoyRank ((U : Matrix m m R) * A * (V : Matrix n n R)) = mccoyRank A := by
  rw [mccoyRank_mul_units, mccoyRank_units_mul]

/-- Transposing a matrix preserves `mccoyRank` over every commutative ring. -/
@[simp, grind =]
theorem mccoyRank_transpose {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m n R) :
    mccoyRank Aᵀ = mccoyRank A :=
  mccoyRank_eq_of_minorsIdeal_eq Aᵀ A fun k ↦ minorsIdeal_range_transpose A k

/-- Submultiplicative upper bound `mccoyRank (A * B) ≤ mccoyRank A` over arbitrary commutative
rings. -/
theorem mccoyRank_mul_le_left {R m n p : Type*} [CommRing R] [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n R) (B : Matrix n p R) :
    mccoyRank (A * B) ≤ mccoyRank A := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp
  · refine (le_mccoyRank_iff A (mccoyRank (A * B))).mpr ?_
    have hle := minorsIdeal_range_mul_le_right A B (mccoyRank (A * B))
    have hann := Submodule.annihilator_mono hle
    rw [annihilator_minorsIdeal_range_mccoyRank (A * B), le_bot_iff] at hann
    exact hann

/-- Submultiplicative upper bound `mccoyRank (A * B) ≤ mccoyRank B` over arbitrary commutative
rings. -/
theorem mccoyRank_mul_le_right {R m n p : Type*} [CommRing R] [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n R) (B : Matrix n p R) :
    mccoyRank (A * B) ≤ mccoyRank B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp
  · refine (le_mccoyRank_iff B (mccoyRank (A * B))).mpr ?_
    have hle := minorsIdeal_range_mul_le_left A B (mccoyRank (A * B))
    have hann := Submodule.annihilator_mono hle
    rw [annihilator_minorsIdeal_range_mccoyRank (A * B), le_bot_iff] at hann
    exact hann

/-- The McCoy rank of the zero matrix is `0` over any commutative ring. -/
@[simp, grind =]
theorem mccoyRank_zero (R m n : Type*) [CommRing R] [Fintype m] [Fintype n] :
    mccoyRank (0 : Matrix m n R) = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp
  · refine Nat.eq_zero_of_le_zero ?_
    by_contra! hpos
    have hdet : ((LinearMap.range (0 : Matrix m n R).mulVecLin).minorsIdeal 1).annihilator = ⊥ :=
      (le_mccoyRank_iff _ 1).mp hpos
    rw [minorsIdeal_range_zero R m n Nat.one_pos, Submodule.annihilator_bot] at hdet
    exact top_ne_bot hdet

/-- Over a nontrivial commutative ring, the McCoy rank of the identity matrix `1 : Matrix n n R`
is `Fintype.card n`. -/
@[simp, grind =]
theorem mccoyRank_one {R n : Type*} [CommRing R] [Nontrivial R] [Fintype n] [DecidableEq n] :
    mccoyRank (1 : Matrix n n R) = Fintype.card n := by
  rw [mccoyRank_eq_iff_injective, Matrix.mulVecLin_one]
  exact Function.injective_id

/-- **Coincidence with classical rank over a field:** for any finite matrix `A : Matrix m n K`
over a field `K`, `mccoyRank A = A.rank`. -/
theorem mccoyRank_eq_rank {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    mccoyRank A = A.rank := by
  classical
  have hcol : LinearMap.range A.mulVecLin = Submodule.span K (Set.range A.col) := by
    ext y; rw [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x = ∑ j : n, x j • Pi.single j 1 := by ext j; simp [Pi.single_apply]
      rw [hx, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro hy; induction hy using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        exact ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
      | zero => exact ⟨0, map_zero _⟩
      | add _ _ _ _ hx hy =>
        obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u + v, map_add _ _ _⟩
      | smul a _ _ hx => obtain ⟨u, rfl⟩ := hx; exact ⟨a • u, map_smul _ _ _⟩
  have hrank : Module.finrank K (LinearMap.range A.mulVecLin) = A.rank := by
    rw [hcol, ← Matrix.rank_eq_finrank_span_cols]
  have hiff (k : ℕ) : k ≤ mccoyRank A ↔ k ≤ A.rank := by
    rw [le_mccoyRank_iff, ← hrank]
    have hbot_iff :=
      Submodule.minorsIdeal_eq_bot_iff_finrank_lt (LinearMap.range A.mulVecLin) (p := k)
    by_cases hbot : (LinearMap.range A.mulVecLin).minorsIdeal k = ⊥
    · rw [hbot, Submodule.annihilator_bot]
      exact ⟨fun h ↦ (top_ne_bot h).elim, fun hk ↦ ((hbot_iff.mp hbot).not_ge hk).elim⟩
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hann : ((LinearMap.range A.mulVecLin).minorsIdeal k).annihilator = ⊥ :=
        eq_bot_iff.mpr fun r hr ↦ Ideal.mem_bot.mpr <|
          (mul_eq_zero.mp (by simpa using Submodule.mem_annihilator.mp hr x hx)).resolve_right hx0
      rw [hann]; exact ⟨fun _ ↦ not_lt.mp (fun hlt ↦ hbot (hbot_iff.mpr hlt)), fun _ ↦ rfl⟩
  exact le_antisymm ((hiff (mccoyRank A)).mp le_rfl) ((hiff A.rank).mpr le_rfl)

end McCoyRank

/-! ### 4. Non-Degenerate Witnesses -/

section Witnesses

/-- **Concrete `ℤ` matrix presentation witness:** the diagonal matrix `diag(2, 6)` presents
`M = (ℤ / 2ℤ) × (ℤ / 6ℤ)` with `TauCeti.fittingIdeal ℤ M 0 = (12)`, `Fitt₁ = (2)`,
`Fitt₂ = ⊤`, matching `minorsIdeal`, and `mccoyRank A = 2`. -/
private theorem witness_int_diag_two_six :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![(2 : ℤ), 6]
    let M := (ℤ ⧸ Ideal.span {(2 : ℤ)}) × (ℤ ⧸ Ideal.span {(6 : ℤ)})
    TauCeti.fittingIdeal ℤ M 0 = Ideal.span {(12 : ℤ)} ∧
      TauCeti.fittingIdeal ℤ M 1 = Ideal.span {(2 : ℤ)} ∧
      TauCeti.fittingIdeal ℤ M 2 = ⊤ ∧
      (LinearMap.range A.mulVecLin).minorsIdeal 2 = Ideal.span {(12 : ℤ)} ∧
      (LinearMap.range A.mulVecLin).minorsIdeal 1 = Ideal.span {(2 : ℤ)} ∧
      mccoyRank A = 2 ∧
      Function.Injective A.mulVecLin := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![(2 : ℤ), 6]
  set M := (ℤ ⧸ Ideal.span {(2 : ℤ)}) × (ℤ ⧸ Ideal.span {(6 : ℤ)})
  let π : (Fin 2 → ℤ) →ₗ[ℤ] M :=
    { toFun := fun v ↦ (Ideal.Quotient.mk _ (v 0), Ideal.Quotient.mk _ (v 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ : Function.Surjective π := by
    rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨![a, b], rfl⟩
  have hexact : Function.Exact A.mulVecLin π := by
    rw [LinearMap.exact_iff]; ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker, iff_comm]
    change (∃ x, A *ᵥ x = v) ↔ (Ideal.Quotient.mk _ (v 0), Ideal.Quotient.mk _ (v 1)) = (0, 0)
    rw [Prod.mk.injEq, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u 0, by rw [← hu]; simp [A, mulVec, dotProduct, mul_comm]⟩,
      ⟨u 1, by rw [← hu]; simp [A, mulVec, dotProduct, mul_comm]⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨![a, b], by
        ext i; fin_cases i <;> simp [A, mulVec, dotProduct, ha, hb, mul_comm]⟩⟩
  have hd2 : (LinearMap.range A.mulVecLin).minorsIdeal 2 = Ideal.span {(12 : ℤ)} := by
    refine le_antisymm (minorsIdeal_range_le_iff.mpr fun r c ↦ ?_) ?_
    · rw [Ideal.mem_span_singleton, Matrix.det_fin_two]
      have h2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      rcases h2 (r 0) with hr0 | hr0 <;> rcases h2 (r 1) with hr1 | hr1 <;>
        rcases h2 (c 0) with hc0 | hc0 <;> rcases h2 (c 1) with hc1 | hc1 <;>
        simp [A, hr0, hr1, hc0, hc1]
    · rw [Ideal.span_singleton_le_iff_mem]
      simpa [A, Matrix.det_fin_two] using
        Matrix.det_submatrix_mem_minorsIdeal_range A _root_.id _root_.id
  have hd1 : (LinearMap.range A.mulVecLin).minorsIdeal 1 = Ideal.span {(2 : ℤ)} := by
    rw [Matrix.minorsIdeal_one_range_eq_span_entries]
    refine le_antisymm (Ideal.span_le.mpr ?_)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rintro x ⟨i, j, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [A, SetLike.mem_coe, Ideal.mem_span_singleton]
    · exact Ideal.subset_span ⟨0, 0, by simp [A]⟩
  have hf0 : TauCeti.fittingIdeal ℤ M 0 = Ideal.span {(12 : ℤ)} := by
    have h := TauCeti.fittingIdeal_eq_minorsIdeal_range_of_exact hexact hπ 0
    rw [Module.finrank_fin_fun] at h
    simpa [hd2] using h
  have hf1 : TauCeti.fittingIdeal ℤ M 1 = Ideal.span {(2 : ℤ)} := by
    have h := TauCeti.fittingIdeal_eq_minorsIdeal_range_of_exact hexact hπ 1
    rw [Module.finrank_fin_fun] at h
    simpa [hd1] using h
  have hf2 : TauCeti.fittingIdeal ℤ M 2 = ⊤ := by
    have h := TauCeti.fittingIdeal_eq_minorsIdeal_range_of_exact hexact hπ 2
    rw [Module.finrank_fin_fun] at h
    simpa using h
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro u hu; ext i; fin_cases i
    · have h0 : 2 * u 0 = 0 := by simpa [A, mulVec, dotProduct] using congrFun hu 0
      simpa using show u 0 = 0 by omega
    · have h1 : 6 * u 1 = 0 := by simpa [A, mulVec, dotProduct] using congrFun hu 1
      simpa using show u 1 = 0 by omega
  exact ⟨hf0, hf1, hf2, hd2, hd1, (mccoyRank_eq_iff_injective A).mpr hinj, hinj⟩

/-- **Injective `ZMod 6` matrix witness:** `A = (2, 3)ᵀ` has zero-divisor minors `2` and `3`,
yet `minorsIdeal 1 = ⊤`, zero annihilator, injective `A.mulVecLin`, and `mccoyRank A = 1`. -/
private theorem witness_zmod_six_injective :
    let A : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of fun i _ ↦ ![(2 : ZMod 6), 3] i
    A 0 0 ∉ nonZeroDivisors (ZMod 6) ∧
      A 1 0 ∉ nonZeroDivisors (ZMod 6) ∧
      (LinearMap.range A.mulVecLin).minorsIdeal 1 = ⊤ ∧
      ((LinearMap.range A.mulVecLin).minorsIdeal 1).annihilator = ⊥ ∧
      Function.Injective A.mulVecLin ∧
      mccoyRank A = 1 := by
  dsimp only
  have : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  set A : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of fun i _ ↦ ![(2 : ZMod 6), 3] i
  obtain ⟨h2, h3, htop, hann, hinj⟩ := Matrix.mccoy_zmod_six_two_three_witness
  rw [Fintype.card_fin] at htop hann
  exact ⟨h2, h3, htop, hann, hinj, (mccoyRank_eq_iff_injective A).mpr hinj⟩

/-- **Non-injective `ZMod 6` matrix witness:** `B = (2, 4)ᵀ` has `minorsIdeal 1 = (2)`,
nonzero annihilator (`3 ∈ ann`), non-injective `B.mulVecLin`, and `mccoyRank B = 0`. -/
private theorem witness_zmod_six_non_injective :
    let B : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of fun i _ ↦ ![(2 : ZMod 6), 4] i
    (LinearMap.range B.mulVecLin).minorsIdeal 1 = Ideal.span {(2 : ZMod 6)} ∧
      ((LinearMap.range B.mulVecLin).minorsIdeal 1).annihilator ≠ ⊥ ∧
      ¬ Function.Injective B.mulVecLin ∧
      mccoyRank B = 0 := by
  dsimp only
  have : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  set B : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of fun i _ ↦ ![(2 : ZMod 6), 4] i
  obtain ⟨hspan, hann, hninj⟩ := Matrix.mccoy_zmod_six_two_four_witness
  rw [Fintype.card_fin] at hspan hann
  have hrk : mccoyRank B = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    by_contra! hpos
    exact hann ((le_mccoyRank_iff B 1).mp hpos)
  exact ⟨hspan, hann, hninj, hrk⟩

end Witnesses

end Matrix

namespace Module

/-- **Non-constant-rank projective witness over `ℤ × ℤ`:** the projective `(ℤ × ℤ)`-module
`M = (ℤ × ℤ) × ((ℤ × ℤ) / ((0, 1)))` has idempotent Fitting ideals `Fitt₀(M) = ⊥`,
`Fitt₁(M) = ((0, 1))`, and `Fitt₂(M) = ⊤`, and takes exact stalk ranks `2` and `1` at the two
factor primes `ker fst` and `ker snd`, hence has no constant rank. -/
private theorem witness_int_prod_nonconstRank_projective :
    let M := (ℤ × ℤ) × ((ℤ × ℤ) ⧸ Ideal.span {((0 : ℤ), (1 : ℤ))})
    Module.Projective (ℤ × ℤ) M ∧
      IsIdempotentElem ((0 : ℤ), (1 : ℤ)) ∧
      TauCeti.fittingIdeal (ℤ × ℤ) M 0 = ⊥ ∧
      TauCeti.fittingIdeal (ℤ × ℤ) M 1 = Ideal.span {((0 : ℤ), (1 : ℤ))} ∧
      TauCeti.fittingIdeal (ℤ × ℤ) M 2 = ⊤ ∧
      Module.rankAtStalk M ⟨RingHom.ker (RingHom.fst ℤ ℤ), RingHom.ker_isPrime (RingHom.fst ℤ ℤ)⟩ =
        2 ∧
      Module.rankAtStalk M ⟨RingHom.ker (RingHom.snd ℤ ℤ), RingHom.ker_isPrime (RingHom.snd ℤ ℤ)⟩ =
        1 ∧
      ¬ ∃ r : ℕ, ∀ p : PrimeSpectrum (ℤ × ℤ), Module.rankAtStalk M p = r :=
  ⟨TauCeti.projective_intProd_nonconstRank,
    by simp [IsIdempotentElem],
    TauCeti.fittingIdeal_intProd_nonconstRank_zero,
    TauCeti.fittingIdeal_intProd_nonconstRank_one,
    TauCeti.fittingIdeal_intProd_nonconstRank_two,
    TauCeti.rankAtStalk_intProd_nonconstRank_fst,
    TauCeti.rankAtStalk_intProd_nonconstRank_snd,
    TauCeti.not_exists_rankAtStalk_eq_intProd_nonconstRank⟩

end Module

end PaperLib

end
