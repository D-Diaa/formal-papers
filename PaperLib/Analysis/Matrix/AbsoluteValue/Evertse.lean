/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Ostrowski

import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Evertse
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Unitriangular Basis Replacements, Determinant Bounds, and Evertse's Lemma

In Diophantine approximation and the proof of Schmidt's Subspace Theorem, Evertse's lemma replaces
a linearly independent family `x : Fin m → V` in a `K`-vector space by a unitriangular linear
combination `y j = x j + ∑ l < j, ξ j l • x l` (`PaperLib.AbsoluteValue.unitriangularTransform ξ x`)
so that, after permuting the separating linear forms at each place `v ∈ T`, every evaluation
`v (L v (π v i) (y j))` is controlled by the minimum `min (μ v i) (μ v j)` of the row and column
scales rather than merely `μ v j`.

This module packages the algebraic invariants of the unitriangular basis replacement operator
(`unitriangularMatrix` of determinant `1`, preservation of initial-segment flags, full span, linear
independence, and dual-pairing determinants up to sign), proves coupled row-and-column
Leibniz-expansion determinant bounds (`v A.det ≤ m! * (∏ k, ν k) * (∏ j, M j)` generally and the
constant-free bound `(∏ k, ν k) * (∏ j, M j)` when `v` is nonarchimedean), packages simultaneous
Evertse triangularization with these algebraic invariants, diagonal product bounds, and
pairing-determinant bounds, and combines it with weak approximation to obtain unconditional
simultaneous Evertse triangularization over any finite set of pairwise inequivalent nontrivial
absolute values on a field.

## Main definitions
- `PaperLib.AbsoluteValue.unitriangularTransform`: unitriangular basis replacement
  `y j = x j + ∑ l < j, ξ j l • x l`.
- `PaperLib.AbsoluteValue.unitriangularMatrix`: upper-unitriangular `m × m` transition matrix
  `T(ξ)` with `1` on the diagonal and `ξ j l` at `(l, j)` for `l < j`.

## Main results
- `PaperLib.AbsoluteValue.det_unitriangularMatrix`,
  `PaperLib.AbsoluteValue.isUnit_unitriangularMatrix`: `(unitriangularMatrix ξ).det = 1` and
  invertibility over any commutative ring.
- `PaperLib.AbsoluteValue.span_image_Iio_unitriangularTransform`,
  `PaperLib.AbsoluteValue.span_range_unitriangularTransform`,
  `PaperLib.AbsoluteValue.linearIndependent_unitriangularTransform_iff`: flag, span, and
  linear-independence invariance under `unitriangularTransform`.
- `PaperLib.AbsoluteValue.dual_matrix_unitriangularTransform`,
  `PaperLib.AbsoluteValue.det_dual_unitriangularTransform`,
  `PaperLib.AbsoluteValue.apply_det_perm_dual_unitriangularTransform`: dual-pairing matrix
  factorization and determinant invariance under unitriangular replacement and row permutation.
- `PaperLib.AbsoluteValue.apply_det_le_factorial_mul_prod_mul_prod`,
  `PaperLib.IsNonarchimedean.apply_det_le_prod_mul_prod`,
  `PaperLib.IsNonarchimedean.apply_det_dual_le_prod_mul_prod`: archimedean and ultrametric
  Leibniz-expansion determinant bounds for entrywise bounds `v (A k j) ≤ ν k * M j`.
- `PaperLib.AbsoluteValue.exists_unitriangularTransform_evertse_of_approx`: simultaneous
  Evertse lemma packaging `unitriangularTransform ξ x` with span/linear-independence/determinant
  invariance, pointwise `min (μ v i) (μ v j)` bounds, diagonal product bounds, and
  pairing-determinant bounds.
- `PaperLib.AbsoluteValue.exists_unitriangularTransform_evertse_of_inequiv`: unconditional Evertse
  lemma for finite sets of pairwise inequivalent nontrivial real absolute values via weak
  approximation.

## References
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the Absolute Subspace Theorem*,
  J. Reine Angew. Math. **548** (2002), doi:10.1515/crll.2002.060.
* M. Ru and P. Vojta, *Schmidt's subspace theorem with moving targets*,
  Invent. Math. **127** (1997), no. 1, 51–65, doi:10.1007/s002220050114.
* P. Vojta, *A Refinement of Schmidt's Subspace Theorem*,
  Amer. J. Math. **111** (1989), no. 3, 489–518, doi:10.2307/2374670.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*,
  Cambridge University Press, 1985, doi:10.1017/cbo9780511810817, ISBN 9780521386326.
* X.-D. Zhang, *Matrix Analysis and Applications*,
  Cambridge University Press, 2017, doi:10.1017/9781108277587, ISBN 9781108417419.

## Tags
absolute value, unitriangular replacement, determinant bound, Evertse lemma
-/

public section

open Finset

namespace PaperLib.AbsoluteValue

/-! ### Unitriangular basis replacement and transition matrix -/

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {m : ℕ}

/-- Unitriangular replacement of an `m`-tuple `x : Fin m → V` with scalar coefficients `ξ`:
the `j`-th output vector is `x j + ∑ l < j, ξ j l • x l`. -/
def unitriangularTransform (ξ : Fin m → Fin m → R) (x : Fin m → V) : Fin m → V :=
  fun j ↦ x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l

/-- Explicit tuple formula for `unitriangularTransform`. -/
theorem unitriangularTransform_def (ξ : Fin m → Fin m → R) (x : Fin m → V) :
    unitriangularTransform ξ x = fun j ↦ x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l := by
  rfl

/-- Entrywise evaluation of `AbsoluteValue.unitriangularTransform ξ x` at index `j`. -/
@[simp, grind =]
theorem unitriangularTransform_apply (ξ : Fin m → Fin m → R) (x : Fin m → V) (j : Fin m) :
    unitriangularTransform ξ x j = x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l := by
  rfl

/-- With zero off-diagonal coefficients, unitriangular replacement acts as the identity on `V^m`. -/
@[simp, grind =]
theorem unitriangularTransform_zero_coeff (x : Fin m → V) :
    unitriangularTransform (0 : Fin m → Fin m → R) x = x := by
  ext j
  simp

/-- The initial vector at index `0` is unchanged under `unitriangularTransform`. -/
@[grind =]
theorem unitriangularTransform_zero_index (ξ : Fin (m + 1) → Fin (m + 1) → R)
    (x : Fin (m + 1) → V) :
    unitriangularTransform ξ x 0 = x 0 := by
  simp

end Semiring

section MatrixDefs

variable {R : Type*} [Zero R] [One R] {m : ℕ}

/-- Upper-unitriangular `m × m` transition matrix associated to `ξ : Fin m → Fin m → R`, with `1`
along the diagonal, `ξ j l` in row `l` and column `j` when `l < j`, and `0` below the diagonal. -/
def unitriangularMatrix (ξ : Fin m → Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun l j ↦ if l = j then 1 else if l < j then ξ j l else 0

/-- Explicit entrywise matrix formula for `unitriangularMatrix`. -/
theorem unitriangularMatrix_def (ξ : Fin m → Fin m → R) :
    unitriangularMatrix ξ =
      Matrix.of fun l j ↦ if l = j then 1 else if l < j then ξ j l else 0 := by
  rfl

/-- Entrywise evaluation of `AbsoluteValue.unitriangularMatrix ξ` at `(l, j)`. -/
@[simp, grind =]
theorem unitriangularMatrix_apply (ξ : Fin m → Fin m → R) (l j : Fin m) :
    unitriangularMatrix ξ l j = if l = j then 1 else if l < j then ξ j l else 0 := by
  rfl

/-- The diagonal of `unitriangularMatrix ξ` is identically `1`. -/
@[simp, grind =]
theorem unitriangularMatrix_diag (ξ : Fin m → Fin m → R) :
    (unitriangularMatrix ξ).diag = 1 := by
  ext j
  simp

/-- The upper-unitriangular transition matrix of the zero coefficient family is the identity
matrix. -/
@[simp, grind =]
theorem unitriangularMatrix_zero :
    unitriangularMatrix (0 : Fin m → Fin m → R) = 1 := by
  ext l j
  by_cases h : l = j <;> simp [Matrix.one_apply, h]

/-- The transition matrix `unitriangularMatrix ξ` is upper triangular (`BlockTriangular id`). -/
theorem isUpperTriangular_unitriangularMatrix (ξ : Fin m → Fin m → R) :
    (unitriangularMatrix ξ).BlockTriangular id := by
  intro l j hjl
  have hne : l ≠ j := hjl.ne'
  have hnlt : ¬ l < j := hjl.not_gt
  simp [hne, hnlt]

end MatrixDefs

section MatrixAction

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {m : ℕ}

/-- Column `j` of `unitriangularMatrix ξ` expresses `unitriangularTransform ξ x j` as a linear
combination of `x`. -/
theorem sum_unitriangularMatrix_smul (ξ : Fin m → Fin m → R) (x : Fin m → V) (j : Fin m) :
    ∑ l, unitriangularMatrix ξ l j • x l = unitriangularTransform ξ x j := by
  rw [← add_sum_erase _ _ (mem_univ j)]
  simp only [unitriangularMatrix_apply, ↓reduceIte, one_smul, unitriangularTransform_apply]
  congr 1
  have hne : ∀ l ∈ univ.erase j,
      (if l = j then (1 : R) else if l < j then ξ j l else 0) • x l =
        if l < j then ξ j l • x l else 0 := by
    intro l hl
    simp only [ne_of_mem_erase hl, ↓reduceIte]
    split_ifs <;> simp
  rw [sum_congr rfl hne, ← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩

end MatrixAction

section MatrixDet

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Every upper-unitriangular transition matrix has determinant `1`. -/
@[simp, grind =]
theorem det_unitriangularMatrix (ξ : Fin m → Fin m → R) :
    (unitriangularMatrix ξ).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_unitriangularMatrix ξ)]
  simp

/-- Over a commutative ring, `unitriangularMatrix ξ` is invertible in `Matrix (Fin m) (Fin m) R`. -/
theorem isUnit_unitriangularMatrix (ξ : Fin m → Fin m → R) :
    IsUnit (unitriangularMatrix ξ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_unitriangularMatrix]
  exact isUnit_one

end MatrixDet

section SpanInvariance

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {m : ℕ}

private lemma unitriangularTransform_sub_mem_span_Iio (ξ : Fin m → Fin m → R) (x : Fin m → V)
    (j : Fin m) :
    unitriangularTransform ξ x j - x j ∈ Submodule.span R (x '' Set.Iio j) := by
  rw [unitriangularTransform_apply, add_sub_cancel_left]
  exact sum_mem fun l hl ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨l, (mem_filter.mp hl).2, rfl⟩

/-- Unitriangular replacement preserves the submodule spanned by every strict initial segment
`Set.Iio j`. -/
@[grind =]
theorem span_image_Iio_unitriangularTransform (ξ : Fin m → Fin m → R) (x : Fin m → V)
    (j : Fin m) :
    Submodule.span R (unitriangularTransform ξ x '' Set.Iio j) =
      Submodule.span R (x '' Set.Iio j) :=
  Submodule.span_image_Iio_eq_span_image_Iio (unitriangularTransform_sub_mem_span_Iio ξ x) j

/-- Unitriangular replacement preserves the full submodule spanned by the family. -/
@[simp, grind =]
theorem span_range_unitriangularTransform (ξ : Fin m → Fin m → R) (x : Fin m → V) :
    Submodule.span R (Set.range (unitriangularTransform ξ x)) =
      Submodule.span R (Set.range x) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, unitriangularTransform_apply]
    exact add_mem (Submodule.subset_span ⟨j, rfl⟩)
      (sum_mem fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe]
    have hdiff : unitriangularTransform ξ x j - x j ∈
        Submodule.span R (Set.range (unitriangularTransform ξ x)) := by
      refine Submodule.span_mono
        (Set.image_subset_range (unitriangularTransform ξ x) (Set.Iio j)) ?_
      rw [span_image_Iio_unitriangularTransform]
      exact unitriangularTransform_sub_mem_span_Iio ξ x j
    have hy : unitriangularTransform ξ x j ∈
        Submodule.span R (Set.range (unitriangularTransform ξ x)) :=
      Submodule.subset_span ⟨j, rfl⟩
    simpa only [sub_sub_cancel] using sub_mem hy hdiff

end SpanInvariance

section CommRingInvariance

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {m : ℕ}

private lemma sum_smul_unitriangularTransform (ξ : Fin m → Fin m → R) (x : Fin m → V)
    (g : Fin m → R) :
    ∑ j, g j • unitriangularTransform ξ x j =
      ∑ l, (unitriangularMatrix ξ).mulVec g l • x l := by
  simp_rw [← sum_unitriangularMatrix_smul, smul_sum, smul_smul, mul_comm (g _),
    Matrix.mulVec, dotProduct, sum_smul]
  exact sum_comm

/-- Over a commutative ring, unitriangular replacement preserves linear independence. -/
@[simp, grind =]
theorem linearIndependent_unitriangularTransform_iff (ξ : Fin m → Fin m → R) (x : Fin m → V) :
    LinearIndependent R (unitriangularTransform ξ x) ↔ LinearIndependent R x := by
  obtain ⟨U, hU⟩ := isUnit_unitriangularMatrix ξ
  simp only [Fintype.linearIndependent_iff, sum_smul_unitriangularTransform]
  refine ⟨fun hy g hg j ↦ ?_, fun hx g hg j ↦ ?_⟩
  · have hUg : (U⁻¹ : Matrix (Fin m) (Fin m) R).mulVec g = 0 := by
      ext l
      refine hy ((U⁻¹ : Matrix (Fin m) (Fin m) R).mulVec g) ?_ l
      simpa [← hU, Matrix.mulVec_mulVec] using hg
    have hg0 : g = (unitriangularMatrix ξ).mulVec ((U⁻¹ : Matrix (Fin m) (Fin m) R).mulVec g) := by
      simp [← hU, Matrix.mulVec_mulVec]
    rw [hg0, hUg, Matrix.mulVec_zero, Pi.zero_apply]
  · have hMg : (unitriangularMatrix ξ).mulVec g = 0 := funext (hx _ hg)
    have hg0 : g = (U⁻¹ : Matrix (Fin m) (Fin m) R).mulVec ((unitriangularMatrix ξ).mulVec g) := by
      simp [← hU, Matrix.mulVec_mulVec]
    rw [hg0, hMg, Matrix.mulVec_zero, Pi.zero_apply]

/-- Evaluating `m` linear forms `L` on `unitriangularTransform ξ x` right-multiplies the pairing
matrix `(L k (x l))` by `unitriangularMatrix ξ`. -/
theorem dual_matrix_unitriangularTransform (L : Fin m → Module.Dual R V)
    (ξ : Fin m → Fin m → R) (x : Fin m → V) :
    Matrix.of (fun k j ↦ L k (unitriangularTransform ξ x j)) =
      Matrix.of (fun k l ↦ L k (x l)) * unitriangularMatrix ξ := by
  ext k j
  simp only [Matrix.of_apply, Matrix.mul_apply, ← sum_unitriangularMatrix_smul, map_sum, map_smul,
    smul_eq_mul, mul_comm]

/-- Unitriangular replacement leaves the determinant of any `m × m` dual-pairing matrix
unchanged. -/
theorem det_dual_unitriangularTransform (L : Fin m → Module.Dual R V)
    (ξ : Fin m → Fin m → R) (x : Fin m → V) :
    (Matrix.of fun k j ↦ L k (unitriangularTransform ξ x j)).det =
      (Matrix.of fun k j ↦ L k (x j)).det := by
  rw [dual_matrix_unitriangularTransform, Matrix.det_mul, det_unitriangularMatrix, mul_one]

/-- Permuting the linear forms `L` by `π` and replacing `x` by `unitriangularTransform ξ x`
preserves the absolute value of the dual-pairing determinant. -/
theorem apply_det_perm_dual_unitriangularTransform {S : Type*} [CommRing S] [PartialOrder S]
    [IsOrderedRing S] [NoZeroDivisors S] (v : AbsoluteValue R S)
    (L : Fin m → Module.Dual R V) (π : Equiv.Perm (Fin m)) (ξ : Fin m → Fin m → R)
    (x : Fin m → V) :
    v ((Matrix.of fun i j ↦ L (π i) (unitriangularTransform ξ x j)).det) =
      v ((Matrix.of fun k j ↦ L k (x j)).det) := by
  rw [det_dual_unitriangularTransform (fun i ↦ L (π i))]
  change v (((Matrix.of fun k j ↦ L k (x j)).submatrix π id).det) = _
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ
  · simp [hπ]
  · simp [hπ, v.map_neg]

end CommRingInvariance

/-! ### Coupled row-and-column determinant bounds -/

section DeterminantBounds

variable {R S : Type*} [CommRing R] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] {m : ℕ}

private lemma prod_perm_apply_le_prod_mul_prod (v : AbsoluteValue R S)
    (A : Matrix (Fin m) (Fin m) R) {ν M : Fin m → S}
    (hA : ∀ k j, v (A k j) ≤ ν k * M j) (σ : Equiv.Perm (Fin m)) :
    ∏ j, v (A (σ j) j) ≤ (∏ k, ν k) * (∏ j, M j) := by
  calc ∏ j, v (A (σ j) j)
      ≤ ∏ j, (ν (σ j) * M j) := by
        gcongr with j
        exact hA (σ j) j
    _ = (∏ j, ν (σ j)) * (∏ j, M j) := prod_mul_distrib
    _ = (∏ k, ν k) * (∏ j, M j) := by rw [Equiv.prod_comp σ ν]

/-- **Coupled Leibniz-expansion determinant bound**: if `v (A k j) ≤ ν k * M j` for all
`k, j : Fin m`, then `v A.det ≤ m! * (∏ k, ν k) * (∏ j, M j)`. -/
theorem apply_det_le_factorial_mul_prod_mul_prod (v : AbsoluteValue R S)
    (A : Matrix (Fin m) (Fin m) R) {ν M : Fin m → S}
    (hA : ∀ k j, v (A k j) ≤ ν k * M j) :
    v A.det ≤ m.factorial * (∏ k, ν k) * (∏ j, M j) := by
  rw [mul_assoc]
  simpa only [Fintype.card_fin] using
    Matrix.abv_det_le_factorial_mul_of_forall_perm A v
      (prod_perm_apply_le_prod_mul_prod v A hA)

end DeterminantBounds

end PaperLib.AbsoluteValue

namespace PaperLib.IsNonarchimedean

section DeterminantBounds

variable {R S : Type*} [CommRing R] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] {m : ℕ}

/-- **Ultrametric coupled determinant bound**: for a nonarchimedean absolute value `v`, if
`v (A k j) ≤ ν k * M j` for all `k, j : Fin m`, then `v A.det ≤ (∏ k, ν k) * (∏ j, M j)` without
the factorial factor. -/
theorem apply_det_le_prod_mul_prod {v : AbsoluteValue R S} (hv : IsNonarchimedean v)
    (A : Matrix (Fin m) (Fin m) R) {ν M : Fin m → S}
    (hA : ∀ k j, v (A k j) ≤ ν k * M j) :
    v A.det ≤ (∏ k, ν k) * (∏ j, M j) := by
  have hperm := PaperLib.AbsoluteValue.prod_perm_apply_le_prod_mul_prod v A hA
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim A.det 0, map_zero]
    exact (prod_nonneg fun j _ ↦ v.nonneg (A j j)).trans (hperm 1)
  · rw [Matrix.det_apply]
    obtain ⟨σ, -, hσ⟩ := hv.finset_image_add_of_nonempty _ (univ_nonempty (α := Equiv.Perm (Fin m)))
    rw [v.map_units_int_smul, v.map_prod] at hσ
    exact hσ.trans (hperm σ)

/-- Dual-pairing specialization of `PaperLib.IsNonarchimedean.apply_det_le_prod_mul_prod`: for a
nonarchimedean absolute value `v`, if `v (L k (x j)) ≤ ν k * M j` for all `k, j : Fin m`, then
`v ((Matrix.of fun k j ↦ L k (x j)).det) ≤ (∏ k, ν k) * (∏ j, M j)`. -/
theorem apply_det_dual_le_prod_mul_prod {V : Type*} [AddCommGroup V] [Module R V]
    {v : AbsoluteValue R S} (hv : IsNonarchimedean v)
    (L : Fin m → Module.Dual R V) (x : Fin m → V) {ν M : Fin m → S}
    (hLx : ∀ k j, v (L k (x j)) ≤ ν k * M j) :
    v ((Matrix.of fun k j ↦ L k (x j)).det) ≤ (∏ k, ν k) * (∏ j, M j) :=
  apply_det_le_prod_mul_prod hv (Matrix.of fun k j ↦ L k (x j)) hLx

end DeterminantBounds

end PaperLib.IsNonarchimedean

namespace PaperLib.AbsoluteValue

/-! ### Simultaneous Evertse lemma and weak-approximation corollary -/

section Evertse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Simultaneous Evertse's lemma with approximation**: given a simultaneous approximation
property over `T` in `R`, there exist coefficients `ξ : Fin m → Fin m → K` in `R` and permutations
`π v : Equiv.Perm (Fin m)` such that `y := unitriangularTransform ξ x` is linearly independent,
spans the same subspace as `x`, preserves the absolute value of every dual-pairing determinant,
satisfies both archimedean and ultrametric pointwise `min (μ v i) (μ v j)` bounds, and satisfies
the corresponding diagonal product and pairing-determinant bounds. -/
theorem exists_unitriangularTransform_evertse_of_approx {m : ℕ}
    {T : Set (AbsoluteValue K ℝ)} {R : Set K} {A : AbsoluteValue K ℝ → ℝ}
    (happrox : ∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, ∀ v ∈ T, v (ξ + γ v) ≤ A v)
    {L : AbsoluteValue K ℝ → Fin m → Module.Dual K V}
    (hL : ∀ v ∈ T, ∀ z : V, (∀ k, L v k z = 0) → z = 0) {x : Fin m → V}
    (hx : LinearIndependent K x) {ν μ : AbsoluteValue K ℝ → Fin m → ℝ}
    (hν : ∀ v ∈ T, ∀ k, 0 < ν v k) (hμ : ∀ v ∈ T, Monotone (μ v))
    (hLx : ∀ v ∈ T, ∀ k j, v (L v k (x j)) ≤ ν v k * μ v j) :
    ∃ (ξ : Fin m → Fin m → K) (π : AbsoluteValue K ℝ → Equiv.Perm (Fin m)),
      (∀ j l, ξ j l ∈ R) ∧
      LinearIndependent K (unitriangularTransform ξ x) ∧
      Submodule.span K (Set.range (unitriangularTransform ξ x)) =
        Submodule.span K (Set.range x) ∧
      (∀ v : AbsoluteValue K ℝ,
        v ((Matrix.of fun i j ↦ L v (π v i) (unitriangularTransform ξ x j)).det) =
          v ((Matrix.of fun k j ↦ L v k (x j)).det)) ∧
      (∀ v ∈ T, ∀ i j,
        v (L v (π v i) (unitriangularTransform ξ x j)) ≤
          2 ^ (2 * m + 1) * max 1 (A v) * (ν v (π v i) * min (μ v i) (μ v j))) ∧
      (∀ v ∈ T, IsNonarchimedean v → A v ≤ 1 → ∀ i j,
        v (L v (π v i) (unitriangularTransform ξ x j)) ≤
          ν v (π v i) * min (μ v i) (μ v j)) ∧
      (∀ v ∈ T,
        ∏ i, v (L v (π v i) (unitriangularTransform ξ x i)) ≤
          (2 ^ (2 * m + 1) * max 1 (A v)) ^ m * (∏ k, ν v k) * (∏ i, μ v i)) ∧
      (∀ v ∈ T, IsNonarchimedean v → A v ≤ 1 →
        ∏ i, v (L v (π v i) (unitriangularTransform ξ x i)) ≤
          (∏ k, ν v k) * (∏ i, μ v i)) ∧
      (∀ v ∈ T,
        v ((Matrix.of fun k j ↦ L v k (x j)).det) ≤
          m.factorial * (2 ^ (2 * m + 1) * max 1 (A v)) ^ m * (∏ k, ν v k) * (∏ i, μ v i)) ∧
      (∀ v ∈ T, IsNonarchimedean v → A v ≤ 1 →
        v ((Matrix.of fun k j ↦ L v k (x j)).det) ≤
          (∏ k, ν v k) * (∏ i, μ v i)) := by
  obtain ⟨ξ, π, hξR, hgen, hna⟩ :=
    _root_.AbsoluteValue.exists_evertse_of_approx happrox hL hx hν hμ hLx
  have hdet_eq : ∀ v : AbsoluteValue K ℝ,
      v ((Matrix.of fun i j ↦ L v (π v i) (unitriangularTransform ξ x j)).det) =
        v ((Matrix.of fun k j ↦ L v k (x j)).det) :=
    fun v ↦ apply_det_perm_dual_unitriangularTransform v (L v) (π v) ξ x
  refine ⟨ξ, π, hξR,
    (linearIndependent_unitriangularTransform_iff ξ x).mpr hx,
    span_range_unitriangularTransform ξ x,
    hdet_eq, hgen, hna,
    fun v hv ↦ ?_, fun v hv hvna hAv ↦ ?_, fun v hv ↦ ?_, fun v hv hvna hAv ↦ ?_⟩
  · -- Step 1: Archimedean diagonal product bound
    calc ∏ i, v (L v (π v i) (unitriangularTransform ξ x i))
        ≤ ∏ i : Fin m,
            (2 ^ (2 * m + 1) * max 1 (A v) * (ν v (π v i) * μ v i)) := by
          gcongr with i
          simpa only [unitriangularTransform_apply, min_self] using hgen v hv i i
      _ = (∏ _i : Fin m, (2 ^ (2 * m + 1) * max 1 (A v))) *
            ((∏ i, ν v (π v i)) * (∏ i, μ v i)) := by
          simp_rw [prod_mul_distrib]
      _ = (2 ^ (2 * m + 1) * max 1 (A v)) ^ m * (∏ k, ν v k) * (∏ i, μ v i) := by
          rw [prod_const, card_fin, Equiv.prod_comp (π v) (ν v), mul_assoc]
  · -- Step 2: Ultrametric diagonal product bound
    calc ∏ i, v (L v (π v i) (unitriangularTransform ξ x i))
        ≤ ∏ i : Fin m, (ν v (π v i) * μ v i) := by
          gcongr with i
          simpa only [unitriangularTransform_apply, min_self] using hna v hv hvna hAv i i
      _ = (∏ i, ν v (π v i)) * (∏ i, μ v i) := prod_mul_distrib
      _ = (∏ k, ν v k) * (∏ i, μ v i) := by rw [Equiv.prod_comp (π v) (ν v)]
  · -- Step 3: Archimedean pairing-determinant Hadamard bound
    rw [← hdet_eq v]
    have hbd (i j : Fin m) :
        v (L v (π v i) (unitriangularTransform ξ x j)) ≤
          (2 ^ (2 * m + 1) * max 1 (A v) * ν v (π v i)) * μ v j := by
      have hC : 0 ≤ 2 ^ (2 * m + 1) * max 1 (A v) * ν v (π v i) := by
        have := (hν v hv (π v i)).le
        have : (0 : ℝ) ≤ max 1 (A v) := zero_le_one.trans (le_max_left _ _)
        positivity
      calc v (L v (π v i) (unitriangularTransform ξ x j))
          ≤ 2 ^ (2 * m + 1) * max 1 (A v) * (ν v (π v i) * min (μ v i) (μ v j)) :=
            hgen v hv i j
        _ = (2 ^ (2 * m + 1) * max 1 (A v) * ν v (π v i)) * min (μ v i) (μ v j) := by ring
        _ ≤ (2 ^ (2 * m + 1) * max 1 (A v) * ν v (π v i)) * μ v j :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    calc v ((Matrix.of fun i j ↦ L v (π v i) (unitriangularTransform ξ x j)).det)
        ≤ m.factorial *
            (∏ i : Fin m, (2 ^ (2 * m + 1) * max 1 (A v) * ν v (π v i))) *
            (∏ j, μ v j) :=
          apply_det_le_factorial_mul_prod_mul_prod v _ hbd
      _ = m.factorial * (2 ^ (2 * m + 1) * max 1 (A v)) ^ m * (∏ k, ν v k) * (∏ i, μ v i) := by
          rw [prod_mul_distrib, prod_const, card_fin, Equiv.prod_comp (π v) (ν v)]
          ring
  · -- Step 4: Ultrametric pairing-determinant Hadamard bound
    rw [← hdet_eq v]
    have hbd (i j : Fin m) :
        v (L v (π v i) (unitriangularTransform ξ x j)) ≤ ν v (π v i) * μ v j :=
      (hna v hv hvna hAv i j).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (hν v hv (π v i)).le)
    calc v ((Matrix.of fun i j ↦ L v (π v i) (unitriangularTransform ξ x j)).det)
        ≤ (∏ i, ν v (π v i)) * (∏ j, μ v j) :=
          PaperLib.IsNonarchimedean.apply_det_le_prod_mul_prod hvna _ hbd
      _ = (∏ k, ν v k) * (∏ i, μ v i) := by rw [Equiv.prod_comp (π v) (ν v)]

/-- **Unconditional Evertse's lemma via weak approximation**: for any finite set `S` of nontrivial
real absolute values on a field `K` in which equivalent ones are equal, weak approximation
(`TauCeti.exists_forall_apply_sub_lt` at radius `1`) yields a simultaneous unitriangular replacement
`unitriangularTransform ξ x` over `K` with constant `2 ^ (2 * m + 1)` at archimedean places and
constant `1` at nonarchimedean places, together with the corresponding diagonal product and
pairing-determinant bounds. -/
theorem exists_unitriangularTransform_evertse_of_inequiv {m : ℕ}
    (S : Finset (AbsoluteValue K ℝ))
    (hS : ∀ v ∈ S, v.IsNontrivial)
    (hS' : ∀ v ∈ S, ∀ w ∈ S, v.IsEquiv w → v = w)
    {L : AbsoluteValue K ℝ → Fin m → Module.Dual K V}
    (hL : ∀ v ∈ S, ∀ z : V, (∀ k, L v k z = 0) → z = 0) {x : Fin m → V}
    (hx : LinearIndependent K x) {ν μ : AbsoluteValue K ℝ → Fin m → ℝ}
    (hν : ∀ v ∈ S, ∀ k, 0 < ν v k) (hμ : ∀ v ∈ S, Monotone (μ v))
    (hLx : ∀ v ∈ S, ∀ k j, v (L v k (x j)) ≤ ν v k * μ v j) :
    ∃ (ξ : Fin m → Fin m → K) (π : AbsoluteValue K ℝ → Equiv.Perm (Fin m)),
      LinearIndependent K (unitriangularTransform ξ x) ∧
      Submodule.span K (Set.range (unitriangularTransform ξ x)) =
        Submodule.span K (Set.range x) ∧
      (∀ v : AbsoluteValue K ℝ,
        v ((Matrix.of fun i j ↦ L v (π v i) (unitriangularTransform ξ x j)).det) =
          v ((Matrix.of fun k j ↦ L v k (x j)).det)) ∧
      (∀ v ∈ S, ∀ i j,
        v (L v (π v i) (unitriangularTransform ξ x j)) ≤
          2 ^ (2 * m + 1) * (ν v (π v i) * min (μ v i) (μ v j))) ∧
      (∀ v ∈ S, IsNonarchimedean v → ∀ i j,
        v (L v (π v i) (unitriangularTransform ξ x j)) ≤
          ν v (π v i) * min (μ v i) (μ v j)) ∧
      (∀ v ∈ S,
        ∏ i, v (L v (π v i) (unitriangularTransform ξ x i)) ≤
          (2 ^ (2 * m + 1)) ^ m * (∏ k, ν v k) * (∏ i, μ v i)) ∧
      (∀ v ∈ S, IsNonarchimedean v →
        ∏ i, v (L v (π v i) (unitriangularTransform ξ x i)) ≤
          (∏ k, ν v k) * (∏ i, μ v i)) ∧
      (∀ v ∈ S,
        v ((Matrix.of fun k j ↦ L v k (x j)).det) ≤
          m.factorial * (2 ^ (2 * m + 1)) ^ m * (∏ k, ν v k) * (∏ i, μ v i)) ∧
      (∀ v ∈ S, IsNonarchimedean v →
        v ((Matrix.of fun k j ↦ L v k (x j)).det) ≤
          (∏ k, ν v k) * (∏ i, μ v i)) := by
  have happrox : ∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ (Set.univ : Set K),
      ∀ v ∈ (S : Set (AbsoluteValue K ℝ)), v (ξ + γ v) ≤ (1 : ℝ) := by
    intro γ
    obtain ⟨ξ, hξ⟩ := TauCeti.exists_forall_apply_sub_lt S hS hS' (fun v ↦ -γ v) zero_lt_one
    exact ⟨ξ, trivial, fun v hv ↦ by simpa only [sub_neg_eq_add] using (hξ v hv).le⟩
  obtain ⟨ξ, π, -, hlin, hspan, hdet, hgen, hna, hprod, hprod_na, hdet_le, hdet_na⟩ :=
    exists_unitriangularTransform_evertse_of_approx happrox
      (fun v hv ↦ hL v hv) hx (fun v hv ↦ hν v hv) (fun v hv ↦ hμ v hv) (fun v hv ↦ hLx v hv)
  refine ⟨ξ, π, hlin, hspan, hdet,
    fun v hv i j ↦ by simpa only [max_self, mul_one] using hgen v hv i j,
    fun v hv hvna i j ↦ hna v hv hvna le_rfl i j,
    fun v hv ↦ by simpa only [max_self, mul_one] using hprod v hv,
    fun v hv hvna ↦ hprod_na v hv hvna le_rfl,
    fun v hv ↦ by simpa only [max_self, mul_one] using hdet_le v hv,
    fun v hv hvna ↦ hdet_na v hv hvna le_rfl⟩

end Evertse

/-! ### Concrete two-place non-vacuity witness on `ℚ²` -/

/-- Concrete non-vacuity and non-tautology witness for
`exists_unitriangularTransform_evertse_of_inequiv` on `K = ℚ`, `V = Fin 2 → ℚ`, and the two-place
set `S = {Rat.AbsoluteValue.real, Rat.AbsoluteValue.padic 2}`, using coordinate projections
`L v k = LinearMap.proj k` and basis `x 0 = (2, 0)`, `x 1 = (1, 1)`, where `ξ ≠ 0` is forced by
the `2`-adic scale `1 / 2` for every valid replacement. -/
theorem exists_evertse_rat_real_padic_two :
    ∃ (S : Finset (AbsoluteValue ℚ ℝ))
      (L : AbsoluteValue ℚ ℝ → Fin 2 → Module.Dual ℚ (Fin 2 → ℚ))
      (x ξ : Fin 2 → Fin 2 → ℚ)
      (π : AbsoluteValue ℚ ℝ → Equiv.Perm (Fin 2)),
      Rat.AbsoluteValue.real ∈ S ∧
      Rat.AbsoluteValue.padic 2 ∈ S ∧
      (∀ v ∈ S, v.IsNontrivial) ∧
      (∀ v ∈ S, ∀ w ∈ S, v.IsEquiv w → v = w) ∧
      L = (fun _ k ↦ LinearMap.proj k) ∧
      (∀ v ∈ S, ∀ z : Fin 2 → ℚ, (∀ k, L v k z = 0) → z = 0) ∧
      x = (fun j k ↦ if j = 0 then (if k = 0 then 2 else 0) else 1) ∧
      LinearIndependent ℚ x ∧
      LinearIndependent ℚ (unitriangularTransform ξ x) ∧
      ξ ≠ 0 ∧
      (∀ i j, Rat.AbsoluteValue.real
          (L Rat.AbsoluteValue.real (π Rat.AbsoluteValue.real i)
            (unitriangularTransform ξ x j)) ≤ 2 ^ 6) ∧
      (∀ j, Rat.AbsoluteValue.padic 2
          (L (Rat.AbsoluteValue.padic 2) (π (Rat.AbsoluteValue.padic 2) 0)
            (unitriangularTransform ξ x j)) ≤ 1 / 2) ∧
      (∀ (ξ' : Fin 2 → Fin 2 → ℚ) (π' : Equiv.Perm (Fin 2)),
        (∀ j, Rat.AbsoluteValue.padic 2
          (L (Rat.AbsoluteValue.padic 2) (π' 0) (unitriangularTransform ξ' x j)) ≤ 1 / 2) →
        ξ' ≠ 0) := by
  classical
  let instPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let vInf : AbsoluteValue ℚ ℝ := Rat.AbsoluteValue.real
  let vTwo : AbsoluteValue ℚ ℝ := Rat.AbsoluteValue.padic 2
  let S : Finset (AbsoluteValue ℚ ℝ) := {vInf, vTwo}
  let L : AbsoluteValue ℚ ℝ → Fin 2 → Module.Dual ℚ (Fin 2 → ℚ) := fun _ k ↦ LinearMap.proj k
  let x : Fin 2 → Fin 2 → ℚ := fun j k ↦ if j = 0 then (if k = 0 then 2 else 0) else 1
  let ν : AbsoluteValue ℚ ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
  let μ : AbsoluteValue ℚ ℝ → Fin 2 → ℝ := fun v j ↦
    if v = vTwo then (if j = 0 then 1 / 2 else 1) else 2
  have hv_std : ∀ v ∈ S, Rat.AbsoluteValue.IsStandard v := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact Rat.AbsoluteValue.IsStandard.real
    · rw [mem_singleton.mp hv]
      exact Rat.AbsoluteValue.IsStandard.padic 2
  have hS : ∀ v ∈ S, v.IsNontrivial := fun v hv ↦ (hv_std v hv).isNontrivial
  have hS' : ∀ v ∈ S, ∀ w ∈ S, v.IsEquiv w → v = w :=
    fun v hv w hw hvw ↦ (hv_std v hv).eq_of_isEquiv (hv_std w hw) hvw
  have hL : ∀ v ∈ S, ∀ z : Fin 2 → ℚ, (∀ k, L v k z = 0) → z = 0 :=
    fun _ _ z hz ↦ funext hz
  have hx : LinearIndependent ℚ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg1 : g 1 = 0 := by
      have h := congrFun hg 1
      simpa [x, Fin.sum_univ_two] using h
    have hg0 : g 0 = 0 := by
      have h := congrFun hg 0
      norm_num [Fin.sum_univ_two, x, hg1] at h
      exact h
    exact Fin.forall_fin_two.mpr ⟨hg0, hg1⟩
  have hν : ∀ v ∈ S, ∀ k, 0 < ν v k := fun _ _ _ ↦ one_pos
  have hμ : ∀ v ∈ S, Monotone (μ v) := by
    intro v _
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩
    by_cases hv : v = vTwo <;> norm_num [μ, hv]
  have hvTwo_two : vTwo 2 = 1 / 2 := by
    change (padicNorm 2 (2 : ℚ) : ℝ) = 1 / 2
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
    norm_num
  have hne : vInf ≠ vTwo := by
    intro h
    exact Rat.AbsoluteValue.not_real_isEquiv_padic 2
      (by simpa [vInf, vTwo, h] using _root_.AbsoluteValue.IsEquiv.refl vInf)
  have hLx : ∀ v ∈ S, ∀ k j, v (L v k (x j)) ≤ ν v k * μ v j := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · rw [Fin.forall_fin_two]
      norm_num [Fin.forall_fin_two, L, x, ν, μ, vInf, hne, Rat.AbsoluteValue.real_eq_abs]
    · rw [mem_singleton.mp hv, Fin.forall_fin_two]
      norm_num [Fin.forall_fin_two, L, x, ν, μ, hvTwo_two]
  obtain ⟨ξ, π, hlin, -, -, hreal, hna, -, -, -, -⟩ :=
    exists_unitriangularTransform_evertse_of_inequiv S hS hS' hL hx hν hμ hLx
  have hvTwo_na : IsNonarchimedean vTwo :=
    _root_.AbsoluteValue.isNonarchimedean_of_forall_natCast_le_one fun n ↦
      Rat.AbsoluteValue.padic_le_one 2 n
  have hpadic_bd : ∀ j, vTwo (L vTwo (π vTwo 0) (unitriangularTransform ξ x j)) ≤ 1 / 2 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have h := hna vTwo (mem_insert_of_mem (mem_singleton_self vTwo)) hvTwo_na 0 0
      simpa [ν, μ] using h
    · have h := hna vTwo (mem_insert_of_mem (mem_singleton_self vTwo)) hvTwo_na 0 1
      have hmin : min (μ vTwo 0) (μ vTwo 1) = 1 / 2 := by norm_num [μ]
      simpa [ν, hmin] using h
  have huniv : ∀ (ξ' : Fin 2 → Fin 2 → ℚ) (π' : Equiv.Perm (Fin 2)),
      (∀ j, vTwo (L vTwo (π' 0) (unitriangularTransform ξ' x j)) ≤ 1 / 2) → ξ' ≠ 0 := by
    intro ξ' π' hbd h0
    have h := hbd 1
    rw [h0, unitriangularTransform_zero_coeff] at h
    have h1 : vTwo (L vTwo (π' 0) (x 1)) = 1 := by simp [L, x]
    linarith
  have hξ_ne : ξ ≠ 0 := huniv ξ (π vTwo) hpadic_bd
  have hreal_bd : ∀ i j, vInf (L vInf (π vInf i) (unitriangularTransform ξ x j)) ≤ 2 ^ 6 := by
    intro i j
    have h := hreal vInf (mem_insert_self vInf _) i j
    have hmin : min (μ vInf i) (μ vInf j) = 2 := by simp [μ, hne]
    calc vInf (L vInf (π vInf i) (unitriangularTransform ξ x j))
        ≤ 2 ^ (2 * 2 + 1) * (1 * 2) := by simpa [ν, hmin] using h
      _ = 2 ^ 6 := by norm_num
  exact ⟨S, L, x, ξ, π, mem_insert_self vInf _, mem_insert_of_mem (mem_singleton_self vTwo),
    hS, hS', rfl, hL, rfl, hx, hlin, hξ_ne, hreal_bd, hpadic_bd, huniv⟩

end PaperLib.AbsoluteValue
