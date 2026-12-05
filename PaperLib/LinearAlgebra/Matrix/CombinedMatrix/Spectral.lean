/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CombinedMatrix.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Mathlib.Algebra.Field.ZMod

/-!
# Spectral, Galois, and Diagonalization Theory of Combined Matrices

This module develops the spectral theory, characteristic-polynomial factorization, Galois group
embeddings, triangular spectrum collapse, explicit `2 × 2` diagonalization, and unit-square
determinant specializations for the Fiedler–Markham combined matrix `PaperLib.Matrix.combined`.

## Main declarations

* `PaperLib.Matrix.isRoot_charpoly_combined_one`, `PaperLib.Matrix.one_mem_spectrum_combined`,
  `PaperLib.Matrix.hasEigenvector_combined_one` (and `_of_isUnit_det` over commutative rings): `1`
  is always a root of `(combined A).charpoly`, lies in `spectrum K (combined A)`, and has the
  all-ones vector as an eigenvector whenever `n` is nonempty and `A.det ≠ 0`.
* `PaperLib.Matrix.exists_charpoly_combined_eq_X_sub_one_mul`,
  `PaperLib.Matrix.exists_monoidHom_injective_gal_charpoly_combined`,
  `PaperLib.Matrix.exists_subgroup_perm_mulEquiv_gal_charpoly_combined`,
  `PaperLib.Matrix.natCard_gal_charpoly_combined_dvd_factorial`: splitting off the `(X - 1)` factor
  on `n` of cardinality `m + 1`, faithful embedding of `(combined A).charpoly.Gal` into
  `Equiv.Perm (Fin m)`, and divisibility `Nat.card (combined A).charpoly.Gal ∣ m!`.
* `PaperLib.Matrix.spectrum_combined_of_isUpperTriangular`,
  `PaperLib.Matrix.spectrum_combined_of_isLowerTriangular`,
  `PaperLib.Matrix.unique_gal_charpoly_combined_of_isUpperTriangular`,
  `PaperLib.Matrix.unique_gal_charpoly_combined_of_isLowerTriangular`,
  `PaperLib.Matrix.charpoly_reverse`: collapse of the spectrum to `{1}` and triviality of the
  Galois group for triangular matrices, plus invariance of `charpoly` under
  `PaperLib.Matrix.reverse`.
* `PaperLib.Matrix.charpoly_combined_fin_two`, `PaperLib.Matrix.spectrum_combined_fin_two`,
  `PaperLib.Matrix.combined_fin_two_mulVec_one_one`,
  `PaperLib.Matrix.combined_fin_two_mulVec_one_neg_one`,
  `PaperLib.Matrix.unique_gal_charpoly_combined_fin_two`, `PaperLib.Matrix.combinedDiagP`,
  `PaperLib.Matrix.combinedDiagPInv`, `PaperLib.Matrix.combinedDiagP_mul_inv`,
  `PaperLib.Matrix.combinedDiagPInv_mul`, `PaperLib.Matrix.isUnit_det_combinedDiagP`,
  `PaperLib.Matrix.combined_fin_two_eq_conj_diagonal`: complete `2 × 2` spectral theory and
  universal diagonalization by `combinedDiagP` whenever `(2 : K) ≠ 0`.
* `PaperLib.Matrix.trace_combined_fin_two_of_det_sq_eq_one`,
  `PaperLib.Matrix.det_combined_fin_two_of_det_sq_eq_one`,
  `PaperLib.Matrix.charpoly_combined_fin_two_of_det_sq_eq_one`,
  `PaperLib.Matrix.spectrum_combined_fin_two_of_det_sq_eq_one`,
  `PaperLib.Matrix.combined_fin_two_eq_conj_diagonal_of_det_sq_eq_one`: specialization to
  `A.det ^ 2 = 1` (covering `SL_2` and `O_2`).
* `PaperLib.Matrix.natCard_gal_charpoly_combined_fin_three_eq_two`,
  `PaperLib.Matrix.not_diagonalizable_combined_fin_two_zmod_two`: concrete `Fin 3` rational
  Galois-order sharpness result and `ZMod 2` characteristic-`2` sharpness result.

## References

* C. R. Johnson and H. Shapiro, *Mathematical Aspects of the Relative Gain Array
  $(A \circ A^{-T})$*, SIAM J. Algebraic Discrete Methods, 1986, DOI: `10.1137/0607069`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI: `10.1017/cbo9780511840371`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI: `10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open Polynomial
open scoped Polynomial Matrix

/-! ### 1. Eigenvalue `1`, factorization, and Galois group embeddings -/

section EigenvalueOne

variable {n R K : Type*} [Fintype n] [DecidableEq n]

/-- Over any commutative ring with `[Nonempty n]` and `IsUnit A.det`, `1` is a root of the
characteristic polynomial of `combined A`. -/
theorem isRoot_charpoly_combined_one_of_isUnit_det [CommRing R] [Nonempty n]
    {A : Matrix n n R} (hA : IsUnit A.det) : (combined A).charpoly.IsRoot 1 := by
  rw [Polynomial.IsRoot, eval_charpoly, map_one]
  have hmul : (1 - combined A) *ᵥ (1 : n → R) = 0 := by
    rw [sub_mulVec, one_mulVec, combined_mulVec_one hA, sub_self]
  let i₀ : n := Classical.arbitrary n
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul
    (by simp : (1 : n → R) i₀ ∈ nonZeroDivisors R)

/-- Over any field with `[Nonempty n]` and `A.det ≠ 0`, `1` is a root of
`(combined A).charpoly`. -/
theorem isRoot_charpoly_combined_one [Field K] [Nonempty n] {A : Matrix n n K} (hA : A.det ≠ 0) :
    (combined A).charpoly.IsRoot 1 :=
  isRoot_charpoly_combined_one_of_isUnit_det hA.isUnit

/-- Over any nontrivial commutative ring with `[Nonempty n]` and `IsUnit A.det`, `1` lies in
`spectrum R (combined A)`. -/
theorem one_mem_spectrum_combined_of_isUnit_det [CommRing R] [Nontrivial R] [Nonempty n]
    {A : Matrix n n R} (hA : IsUnit A.det) : (1 : R) ∈ spectrum R (combined A) :=
  mem_spectrum_of_isRoot_charpoly (isRoot_charpoly_combined_one_of_isUnit_det hA)

/-- Over any field with `[Nonempty n]` and `A.det ≠ 0`, `1` lies in `spectrum K (combined A)`. -/
theorem one_mem_spectrum_combined [Field K] [Nonempty n] {A : Matrix n n K} (hA : A.det ≠ 0) :
    (1 : K) ∈ spectrum K (combined A) :=
  mem_spectrum_of_isRoot_charpoly (isRoot_charpoly_combined_one hA)

/-- Over any nontrivial commutative ring with `[Nonempty n]` and `IsUnit A.det`, the all-ones
vector is a `1`-eigenvector of `(combined A).toLin'`. -/
theorem hasEigenvector_combined_one_of_isUnit_det [CommRing R] [Nontrivial R] [Nonempty n]
    {A : Matrix n n R} (hA : IsUnit A.det) :
    Module.End.HasEigenvector (combined A).toLin' 1 (1 : n → R) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [toLin'_apply, combined_mulVec_one hA, one_smul]
  · intro h0
    have h := congrFun h0 (Classical.arbitrary n)
    simp at h

/-- Over any field with `[Nonempty n]` and `A.det ≠ 0`, the all-ones vector is a `1`-eigenvector
of `(combined A).toLin'`. -/
theorem hasEigenvector_combined_one [Field K] [Nonempty n] {A : Matrix n n K} (hA : A.det ≠ 0) :
    Module.End.HasEigenvector (combined A).toLin' 1 (1 : n → K) :=
  hasEigenvector_combined_one_of_isUnit_det hA.isUnit

end EigenvalueOne

private lemma restrictDvd_X_sub_one_mul_injective {K : Type*} [Field K] (q : K[X]) :
    Function.Injective (Polynomial.Gal.restrictDvd (dvd_mul_left q (X - 1))) := by
  intro σ τ hst
  have h1 : Polynomial.Gal.restrictDvd (dvd_mul_right (X - 1) q) σ =
      Polynomial.Gal.restrictDvd (dvd_mul_right (X - 1) q) τ := by
    have : Unique (X - (1 : K[X])).Gal := by
      simpa only [C_1] using Polynomial.Gal.uniqueGalXSubC (1 : K)
    exact Subsingleton.elim _ _
  have hpair : Polynomial.Gal.restrictProd (X - 1) q σ =
      Polynomial.Gal.restrictProd (X - 1) q τ := by
    simp only [Polynomial.Gal.restrictProd, MonoidHom.prod_apply, Prod.mk.injEq]
    exact ⟨h1, hst⟩
  exact Polynomial.Gal.restrictProd_injective (X - 1) q hpair

private lemma exists_monoidHom_injective_gal_of_eq_X_sub_one_mul {K : Type*} [Field K]
    {p q : K[X]} {m : ℕ} (hpq : p = (X - 1) * q) (hdeg : q.natDegree = m) :
    ∃ f : p.Gal →* Equiv.Perm (Fin m), Function.Injective f := by
  classical
  subst hpq
  let fRes : ((X - 1) * q).Gal →* q.Gal :=
    Polynomial.Gal.restrictDvd (dvd_mul_left q (X - 1))
  have hfRes : Function.Injective fRes := restrictDvd_X_sub_one_mul_injective q
  let _ : Fact ((q.map (algebraMap K q.SplittingField)).Splits) :=
    ⟨Polynomial.SplittingField.splits q⟩
  let fAct : q.Gal →* Equiv.Perm (q.rootSet q.SplittingField) :=
    Polynomial.Gal.galActionHom q q.SplittingField
  have hfAct : Function.Injective fAct :=
    Polynomial.Gal.galActionHom_injective q q.SplittingField
  have hle : Fintype.card (q.rootSet q.SplittingField) ≤ m := by
    have hsub : (q.map (algebraMap K q.SplittingField)).roots.toFinset.card ≤
        (q.map (algebraMap K q.SplittingField)).roots.card :=
      Multiset.toFinset_card_le _
    have hroots : (q.map (algebraMap K q.SplittingField)).roots.card ≤
        (q.map (algebraMap K q.SplittingField)).natDegree :=
      Polynomial.card_roots' _
    have hmapdeg : (q.map (algebraMap K q.SplittingField)).natDegree ≤ q.natDegree :=
      Polynomial.natDegree_map_le
    have hcard_eq : Fintype.card (q.rootSet q.SplittingField) =
        (q.map (algebraMap K q.SplittingField)).roots.toFinset.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Polynomial.rootSet_def,
        Set.ncard_coe_finset, Polynomial.aroots_def]
    omega
  let eRoot : q.rootSet q.SplittingField ≃ Fin (Fintype.card (q.rootSet q.SplittingField)) :=
    Fintype.equivFin _
  let ι : q.rootSet q.SplittingField ↪ Fin m :=
    eRoot.toEmbedding.trans (Fin.castLEEmb hle)
  let fEmb : Equiv.Perm (q.rootSet q.SplittingField) →* Equiv.Perm (Fin m) :=
    Equiv.Perm.viaEmbeddingHom ι
  have hfEmb : Function.Injective fEmb := Equiv.Perm.viaEmbeddingHom_injective ι
  exact ⟨(fEmb.comp fAct).comp fRes, (hfEmb.comp hfAct).comp hfRes⟩

section GaloisFactorization

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- When `Fintype.card n = m + 1` and `A.det ≠ 0`, the characteristic polynomial of `combined A`
factors as `(X - 1) * q` with `q` monic of degree `m`. -/
theorem exists_charpoly_combined_eq_X_sub_one_mul {m : ℕ} (hcard : Fintype.card n = m + 1)
    {A : Matrix n n K} (hA : A.det ≠ 0) :
    ∃ q : K[X], (combined A).charpoly = (X - 1) * q ∧ q.Monic ∧ q.natDegree = m := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.succ_pos m)
  have hroot : (combined A).charpoly.IsRoot 1 := isRoot_charpoly_combined_one hA
  have hdvd : (X - C (1 : K)) ∣ (combined A).charpoly := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨q, hq⟩ := hdvd
  rw [map_one] at hq
  have hX1_monic : (X - (1 : K[X])).Monic := by simpa only [C_1] using monic_X_sub_C (1 : K)
  have hX1_ne : X - (1 : K[X]) ≠ 0 := hX1_monic.ne_zero
  have hX1_deg : (X - (1 : K[X])).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_sub_C (1 : K)
  have hmul_monic : ((X - (1 : K[X])) * q).Monic := hq ▸ (combined A).charpoly_monic
  have hmonic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hX1_monic.leadingCoeff, one_mul]
      at hmul_monic
    exact hmul_monic
  have hdeg : q.natDegree = m := by
    have hp : (combined A).charpoly.natDegree = m + 1 := by
      rw [charpoly_natDegree_eq_dim, hcard]
    have hmul : (combined A).charpoly.natDegree = (X - (1 : K[X])).natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hX1_ne hmonic.ne_zero]
    rw [hp, hX1_deg] at hmul
    omega
  exact ⟨q, hq, hmonic, hdeg⟩

/-- When `Fintype.card n = m + 1` and `A.det ≠ 0`, `(combined A).charpoly.Gal` admits an injective
group homomorphism into `Equiv.Perm (Fin m)`. -/
theorem exists_monoidHom_injective_gal_charpoly_combined {m : ℕ}
    (hcard : Fintype.card n = m + 1) {A : Matrix n n K} (hA : A.det ≠ 0) :
    ∃ f : (combined A).charpoly.Gal →* Equiv.Perm (Fin m), Function.Injective f := by
  obtain ⟨q, hq, _, hdeg⟩ := exists_charpoly_combined_eq_X_sub_one_mul hcard hA
  exact exists_monoidHom_injective_gal_of_eq_X_sub_one_mul hq hdeg

/-- When `Fintype.card n = m + 1` and `A.det ≠ 0`, `(combined A).charpoly.Gal` is isomorphic to a
subgroup of `Equiv.Perm (Fin m)`. -/
theorem exists_subgroup_perm_mulEquiv_gal_charpoly_combined {m : ℕ}
    (hcard : Fintype.card n = m + 1) {A : Matrix n n K} (hA : A.det ≠ 0) :
    ∃ H : Subgroup (Equiv.Perm (Fin m)), Nonempty (H ≃* (combined A).charpoly.Gal) := by
  obtain ⟨f, hf⟩ := exists_monoidHom_injective_gal_charpoly_combined hcard hA
  have hinj : Function.Injective f.rangeRestrict := fun a b h ↦ hf (congrArg Subtype.val h)
  exact ⟨f.range, ⟨(MulEquiv.ofBijective f.rangeRestrict ⟨hinj, f.rangeRestrict_surjective⟩).symm⟩⟩

/-- When `Fintype.card n = m + 1` and `A.det ≠ 0`, the cardinality of `(combined A).charpoly.Gal`
divides `m!`. -/
theorem natCard_gal_charpoly_combined_dvd_factorial {m : ℕ}
    (hcard : Fintype.card n = m + 1) {A : Matrix n n K} (hA : A.det ≠ 0) :
    Nat.card (combined A).charpoly.Gal ∣ m.factorial := by
  obtain ⟨H, ⟨e⟩⟩ := exists_subgroup_perm_mulEquiv_gal_charpoly_combined hcard hA
  rw [← Nat.card_congr e.toEquiv]
  have hdvd := Subgroup.card_subgroup_dvd_card H
  simpa [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] using hdvd

end GaloisFactorization

/-! ### 2. Triangular spectrum collapse and reversal invariance -/

section TriangularAndReverse

/-- Over a field with `[Nonempty n]`, the spectrum of `combined A` for an invertible
upper-triangular matrix is `{1}`. -/
theorem spectrum_combined_of_isUpperTriangular {n K : Type*} [Fintype n] [LinearOrder n]
    [Field K] [Nonempty n] {A : Matrix n n K} (hTri : A.IsUpperTriangular) (hA : A.det ≠ 0) :
    spectrum K (combined A) = {1} := by
  rw [combined_eq_one_of_isUpperTriangular hTri hA.isUnit,
    ← diagonal_one, spectrum_diagonal]
  ext x
  simp

/-- Over a field with `[Nonempty n]`, the spectrum of `combined A` for an invertible
lower-triangular matrix is `{1}`. -/
theorem spectrum_combined_of_isLowerTriangular {n K : Type*} [Fintype n] [LinearOrder n]
    [Field K] [Nonempty n] {A : Matrix n n K} (hTri : A.IsLowerTriangular) (hA : A.det ≠ 0) :
    spectrum K (combined A) = {1} := by
  rw [combined_eq_one_of_isLowerTriangular hTri hA.isUnit,
    ← diagonal_one, spectrum_diagonal]
  ext x
  simp

/-- The Galois group of `(combined A).charpoly` is trivial (`Unique`) for every invertible
upper-triangular matrix. -/
theorem unique_gal_charpoly_combined_of_isUpperTriangular {n K : Type*} [Fintype n] [LinearOrder n]
    [Field K] {A : Matrix n n K} (hTri : A.IsUpperTriangular) (hA : A.det ≠ 0) :
    Nonempty (Unique (combined A).charpoly.Gal) := by
  rw [combined_eq_one_of_isUpperTriangular hTri hA.isUnit, charpoly_one]
  have hsplits : ((X - (1 : K[X])) ^ Fintype.card n).Splits :=
    (Splits.X_sub_C (1 : K)).pow _
  exact ⟨Polynomial.Gal.uniqueGalOfSplits _ hsplits⟩

/-- The Galois group of `(combined A).charpoly` is trivial (`Unique`) for every invertible
lower-triangular matrix. -/
theorem unique_gal_charpoly_combined_of_isLowerTriangular {n K : Type*} [Fintype n] [LinearOrder n]
    [Field K] {A : Matrix n n K} (hTri : A.IsLowerTriangular) (hA : A.det ≠ 0) :
    Nonempty (Unique (combined A).charpoly.Gal) := by
  rw [combined_eq_one_of_isLowerTriangular hTri hA.isUnit, charpoly_one]
  have hsplits : ((X - (1 : K[X])) ^ Fintype.card n).Splits :=
    (Splits.X_sub_C (1 : K)).pow _
  exact ⟨Polynomial.Gal.uniqueGalOfSplits _ hsplits⟩

/-- Matrix reversal preserves characteristic polynomials over any commutative ring. -/
@[simp]
theorem charpoly_reverse {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (reverse A).charpoly = A.charpoly := by
  have hre : reverse A = reindex Fin.revPerm Fin.revPerm A := by
    ext i j
    simp [reverse_apply]
  rw [hre, charpoly_reindex]

end TriangularAndReverse

/-! ### 3. Explicit `2 × 2` spectral theory and universal diagonalization -/

section FinTwoSpectral

variable {K : Type*} [Field K]

/-- Characteristic polynomial of `combined A` for a `2 × 2` invertible matrix over a field:
`(X - 1) * (X - C ((A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det))`. -/
theorem charpoly_combined_fin_two {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    (combined A).charpoly =
      (X - 1) * (X - C ((A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det)) := by
  rw [charpoly_fin_two, trace_combined_fin_two hA, det_combined_fin_two hA]
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := det_fin_two A
  have hsum : 1 + (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det = 2 * (A 0 0 * A 1 1) / A.det := by
    field_simp
    rw [hdet]
    ring
  rw [← hsum, map_add, map_one]
  ring

/-- Spectrum of `combined A` for a `2 × 2` invertible matrix over a field:
`{1, (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det}`. -/
theorem spectrum_combined_fin_two {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    spectrum K (combined A) = {1, (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det} := by
  ext r
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_combined_fin_two hA, Polynomial.IsRoot,
    eval_mul, eval_sub, eval_X, eval_one, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The vector `![1, 1]` is fixed by `combined A` for any invertible `2 × 2` matrix over a
field. -/
theorem combined_fin_two_mulVec_one_one {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    combined A *ᵥ ![(1 : K), 1] = ![1, 1] := by
  have h1 : ![(1 : K), 1] = (1 : Fin 2 → K) := by
    ext i
    fin_cases i <;> rfl
  rw [h1, combined_mulVec_one hA.isUnit]

/-- The vector `![1, -1]` is a `μ`-eigenvector of `combined A` for
`μ = (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det` in every characteristic. -/
theorem combined_fin_two_mulVec_one_neg_one {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    combined A *ᵥ ![(1 : K), -1] =
      ((A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det) • ![1, -1] := by
  rw [combined_fin_two hA]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp; ring

/-- For any invertible `2 × 2` matrix over a field, `(combined A).charpoly.Gal` is trivial. -/
theorem unique_gal_charpoly_combined_fin_two {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    Nonempty (Unique (combined A).charpoly.Gal) := by
  rw [charpoly_combined_fin_two hA]
  have hsplits :
      ((X - (1 : K[X])) * (X - C ((A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det))).Splits :=
    (Splits.X_sub_C (1 : K)).mul (Splits.X_sub_C _)
  exact ⟨Polynomial.Gal.uniqueGalOfSplits _ hsplits⟩

variable (K)

/-- Universal `2 × 2` eigenvector basis matrix `[[1, -1], [1, 1]]` diagonalizing `combined A` when
`(2 : K) ≠ 0`. -/
@[expose]
def combinedDiagP : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![1, -1], ![1, 1]]

/-- Definitional expansion of `PaperLib.Matrix.combinedDiagP`. -/
theorem combinedDiagP_def :
    combinedDiagP K = Matrix.of ![![1, -1], ![1, 1]] :=
  rfl

@[simp, grind =] theorem combinedDiagP_zero_zero : combinedDiagP K 0 0 = 1 := rfl

@[simp, grind =] theorem combinedDiagP_zero_one : combinedDiagP K 0 1 = -1 := rfl

@[simp, grind =] theorem combinedDiagP_one_zero : combinedDiagP K 1 0 = 1 := rfl

@[simp, grind =] theorem combinedDiagP_one_one : combinedDiagP K 1 1 = 1 := rfl

/-- Explicit inverse `(2⁻¹ : K) • [[1, 1], [-1, 1]]` of `PaperLib.Matrix.combinedDiagP K` when
`(2 : K) ≠ 0`. -/
@[expose]
def combinedDiagPInv : Matrix (Fin 2) (Fin 2) K :=
  (2⁻¹ : K) • Matrix.of ![![1, 1], ![-1, 1]]

/-- Definitional expansion of `PaperLib.Matrix.combinedDiagPInv`. -/
theorem combinedDiagPInv_def :
    combinedDiagPInv K = (2⁻¹ : K) • Matrix.of ![![1, 1], ![-1, 1]] :=
  rfl

@[simp, grind =] theorem combinedDiagPInv_zero_zero : combinedDiagPInv K 0 0 = 2⁻¹ := by
  simp [combinedDiagPInv_def]

@[simp, grind =] theorem combinedDiagPInv_zero_one : combinedDiagPInv K 0 1 = 2⁻¹ := by
  simp [combinedDiagPInv_def]

@[simp, grind =] theorem combinedDiagPInv_one_zero : combinedDiagPInv K 1 0 = -2⁻¹ := by
  simp [combinedDiagPInv_def]

@[simp, grind =] theorem combinedDiagPInv_one_one : combinedDiagPInv K 1 1 = 2⁻¹ := by
  simp [combinedDiagPInv_def]

variable {K}

/-- Right inverse identity `combinedDiagP K * combinedDiagPInv K = 1` when `(2 : K) ≠ 0`. -/
theorem combinedDiagP_mul_inv (h2 : (2 : K) ≠ 0) :
    combinedDiagP K * combinedDiagPInv K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Left inverse identity `combinedDiagPInv K * combinedDiagP K = 1` when `(2 : K) ≠ 0`. -/
theorem combinedDiagPInv_mul (h2 : (2 : K) ≠ 0) :
    combinedDiagPInv K * combinedDiagP K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- `combinedDiagP K` has determinant `2`, hence a unit determinant whenever `(2 : K) ≠ 0`. -/
theorem isUnit_det_combinedDiagP (h2 : (2 : K) ≠ 0) : IsUnit (combinedDiagP K).det := by
  have hdet : (combinedDiagP K).det = 2 := by
    rw [det_fin_two]
    simp only [combinedDiagP_zero_zero, combinedDiagP_zero_one, combinedDiagP_one_zero,
      combinedDiagP_one_one]
    ring
  rw [hdet]
  exact h2.isUnit

/-- Universal diagonalization of `combined A` for any invertible `2 × 2` matrix over a field with
`(2 : K) ≠ 0`. -/
theorem combined_fin_two_eq_conj_diagonal (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 2) (Fin 2) K}
    (hA : A.det ≠ 0) :
    combined A =
      combinedDiagP K * diagonal ![1, (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det] *
        combinedDiagPInv K := by
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := det_fin_two A
  rw [combined_fin_two hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> rw [hdet] <;> ring

end FinTwoSpectral

/-! ### 4. Specialization to `A.det ^ 2 = 1` -/

section DetSqEqOne

/-- Over any commutative ring, if `A : Matrix (Fin 2) (Fin 2) R` satisfies `A.det ^ 2 = 1`, then
`(combined A).trace = 2 * A 0 0 * A 1 1 * A.det`. -/
theorem trace_combined_fin_two_of_det_sq_eq_one {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det ^ 2 = 1) :
    (combined A).trace = 2 * A 0 0 * A 1 1 * A.det := by
  have hunit : IsUnit A.det := IsUnit.of_mul_eq_one A.det (by rw [← sq, hdet])
  have hsmul := det_smul_combined_fin_two hunit
  have h00 := congrFun (congrFun hsmul 0) 0
  have h11 := congrFun (congrFun hsmul 1) 1
  change A.det * combined A 0 0 = A 0 0 * A 1 1 at h00
  change A.det * combined A 1 1 = A 0 0 * A 1 1 at h11
  calc
    (combined A).trace = combined A 0 0 + combined A 1 1 := trace_fin_two (combined A)
    _ = A.det ^ 2 * (combined A 0 0 + combined A 1 1) := by rw [hdet, one_mul]
    _ = A.det * ((A.det * combined A 0 0) + (A.det * combined A 1 1)) := by ring
    _ = A.det * (A 0 0 * A 1 1 + A 0 0 * A 1 1) := by rw [h00, h11]
    _ = 2 * A 0 0 * A 1 1 * A.det := by ring

/-- Over any commutative ring, if `A : Matrix (Fin 2) (Fin 2) R` satisfies `A.det ^ 2 = 1`, then
`(combined A).det = (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det`. -/
theorem det_combined_fin_two_of_det_sq_eq_one {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det ^ 2 = 1) :
    (combined A).det = (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det := by
  have hunit : IsUnit A.det := IsUnit.of_mul_eq_one A.det (by rw [← sq, hdet])
  have hmul : A.det ^ 2 * (combined A).det = (A.det • combined A).det := by
    rw [det_smul, Fintype.card_fin]
  rw [hdet, one_mul, det_smul_combined_fin_two hunit] at hmul
  nth_rw 2 [det_fin_two] at hmul
  have hA : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := det_fin_two A
  calc
    (combined A).det = (A 0 0 * A 1 1) ^ 2 - (A 0 1 * A 1 0) ^ 2 := by
      simpa [sq] using hmul
    _ = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 0 0 * A 1 1 + A 0 1 * A 1 0) := by ring
    _ = (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det := by rw [← hA, mul_comm]

/-- Over any commutative ring, if `A : Matrix (Fin 2) (Fin 2) R` satisfies `A.det ^ 2 = 1`, then
`(combined A).charpoly = (X - 1) * (X - C ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det))`. -/
theorem charpoly_combined_fin_two_of_det_sq_eq_one {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hdet : A.det ^ 2 = 1) :
    (combined A).charpoly =
      (X - 1) * (X - C ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det)) := by
  nontriviality R
  rw [charpoly_fin_two, trace_combined_fin_two_of_det_sq_eq_one hdet,
    det_combined_fin_two_of_det_sq_eq_one hdet]
  have hA : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := det_fin_two A
  have htr : 2 * A 0 0 * A 1 1 * A.det = 1 + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det := by
    calc
      2 * A 0 0 * A 1 1 * A.det =
          ((A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 1 1 + A 0 1 * A 1 0)) * A.det := by
        ring
      _ = (A.det + (A 0 0 * A 1 1 + A 0 1 * A 1 0)) * A.det := by rw [← hA]
      _ = A.det ^ 2 + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det := by ring
      _ = 1 + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det := by rw [hdet]
  rw [htr, map_add, map_one]
  ring

/-- Over a field, if `A : Matrix (Fin 2) (Fin 2) K` satisfies `A.det ^ 2 = 1`, then
`spectrum K (combined A) = {1, (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det}`. -/
theorem spectrum_combined_fin_two_of_det_sq_eq_one {K : Type*} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (hdet : A.det ^ 2 = 1) :
    spectrum K (combined A) = {1, (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det} := by
  have hne : A.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hdet
    exact zero_ne_one hdet
  have hinv : (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det =
      (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det := by
    rw [div_eq_iff hne, mul_assoc, ← sq, hdet, mul_one]
  rw [spectrum_combined_fin_two hne, hinv]

/-- Over a field with `(2 : K) ≠ 0`, if `A : Matrix (Fin 2) (Fin 2) K` satisfies `A.det ^ 2 = 1`,
then `combined A` is universally diagonalized with eigenvalues `1` and
`(A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det`. -/
theorem combined_fin_two_eq_conj_diagonal_of_det_sq_eq_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} (hdet : A.det ^ 2 = 1) :
    combined A =
      combinedDiagP K * diagonal ![1, (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det] *
        combinedDiagPInv K := by
  have hne : A.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hdet
    exact zero_ne_one hdet
  have hinv : (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det =
      (A 0 0 * A 1 1 + A 0 1 * A 1 0) * A.det := by
    rw [div_eq_iff hne, mul_assoc, ← sq, hdet, mul_one]
  simpa [hinv] using combined_fin_two_eq_conj_diagonal h2 hne

end DetSqEqOne

/-! ### 5. Spectral Galois and characteristic-`2` sharpness results -/

section SpectralWitnesses

private lemma nat_sq_ne_three_mul_sq (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 3 * b ^ 2 := by
  intro h
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow two_ne_zero] at h
    rcases mul_eq_zero.mp h.symm with h3 | hb2
    · norm_num at h3
    · exact hb (by simpa using hb2)
  have hfac := congrArg (fun k : ℕ ↦ k.factorization 3) h
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  rw [Nat.factorization_mul (by norm_num) hb2, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_three] at hfac
  omega

private lemma natCard_gal_eq_of_eq_X_sub_one_mul {K : Type*} [Field K]
    {p q : K[X]} (hpq : p = (X - 1) * q) (hp0 : p ≠ 0) :
    Nat.card p.Gal = Nat.card q.Gal := by
  subst hpq
  let f : ((X - 1) * q).Gal →* q.Gal := Polynomial.Gal.restrictDvd (dvd_mul_left q (X - 1))
  have hinj : Function.Injective f := restrictDvd_X_sub_one_mul_injective q
  have hsurj : Function.Surjective f :=
    Polynomial.Gal.restrictDvd_surjective (dvd_mul_left q (X - 1)) hp0
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

private lemma natCard_gal_fin_three_aux (A : Matrix (Fin 3) (Fin 3) ℚ)
    (hA : A = Matrix.of ![![1, 1, 0], ![1, 2, 1], ![0, 1, 2]]) :
    A.det = 1 ∧ Nat.card (combined A).charpoly.Gal = 2 := by
  have hdet : A.det = 1 := by
    rw [hA, det_fin_three]
    norm_num
  have hdet_ne : A.det ≠ 0 := by rw [hdet]; exact one_ne_zero
  let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![3, -2, 0], ![-2, 4, -1], ![0, -1, 2]]
  have hcomb : combined A = M := by
    ext i j
    rw [combined_fin_three_apply hdet_ne i j, hdet, hA]
    fin_cases i <;> fin_cases j <;> simp [M, Fin.succAbove] <;> norm_num
  set q : ℚ[X] := X ^ 2 - 8 * X + 13
  have hchar : (combined A).charpoly = (X - 1) * q := by
    have c00 : charmatrix M 0 0 = X - 3 := by simp [M, map_ofNat]
    have c01 : charmatrix M 0 1 = 2 := by simp [M, map_ofNat]
    have c02 : charmatrix M 0 2 = 0 := by simp [M]
    have c10 : charmatrix M 1 0 = 2 := by simp [M, map_ofNat]
    have c11 : charmatrix M 1 1 = X - 4 := by simp [M, map_ofNat]
    have c12 : charmatrix M 1 2 = 1 := by simp [M]
    have c20 : charmatrix M 2 0 = 0 := by simp [M]
    have c21 : charmatrix M 2 1 = 1 := by simp [M]
    have c22 : charmatrix M 2 2 = X - 2 := by simp [M, map_ofNat]
    rw [hcomb, charpoly, det_fin_three, c00, c01, c02, c10, c11, c12, c20, c21, c22]
    dsimp only [q]
    ring
  have hq_monic : q.Monic := by
    have hX1_monic : (X - (1 : ℚ[X])).Monic := by simpa only [C_1] using monic_X_sub_C (1 : ℚ)
    have hmul : ((X - (1 : ℚ[X])) * q).Monic := hchar ▸ (combined A).charpoly_monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hX1_monic.leadingCoeff, one_mul] at hmul
    exact hmul
  have hq_deg : q.natDegree = 2 := by
    have hmul : (combined A).charpoly.natDegree = 3 := by
      rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hX1_monic : (X - (1 : ℚ[X])).Monic := by simpa only [C_1] using monic_X_sub_C (1 : ℚ)
    have hX1_deg : (X - (1 : ℚ[X])).natDegree = 1 := by
      simpa only [C_1] using natDegree_X_sub_C (1 : ℚ)
    have hsum : (combined A).charpoly.natDegree = (X - (1 : ℚ[X])).natDegree + q.natDegree := by
      rw [hchar, Polynomial.natDegree_mul hX1_monic.ne_zero hq_monic.ne_zero]
    rw [hmul, hX1_deg] at hsum
    omega
  have hq_no_root : ∀ r : ℚ, ¬ q.IsRoot r := by
    intro r hr
    rw [Polynomial.IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat, eval_X,
      eval_ofNat] at hr
    have hsq : (r - 4) ^ 2 = 3 := by linarith
    set x : ℚ := r - 4
    have hx : (x.num : ℚ) ^ 2 = 3 * (x.den : ℚ) ^ 2 := by
      have hdiv : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
      have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      calc
        (x.num : ℚ) ^ 2 = ((x.num : ℚ) / (x.den : ℚ)) ^ 2 * (x.den : ℚ) ^ 2 := by
          field_simp
        _ = x ^ 2 * (x.den : ℚ) ^ 2 := by rw [hdiv]
        _ = 3 * (x.den : ℚ) ^ 2 := by rw [hsq]
    have hx_int : x.num ^ 2 = 3 * (x.den : ℤ) ^ 2 := by exact_mod_cast hx
    have hx_nat : x.num.natAbs ^ 2 = 3 * x.den ^ 2 := by
      have := congrArg Int.natAbs hx_int
      simpa [Int.natAbs_pow, Int.natAbs_mul] using this
    exact nat_sq_ne_three_mul_sq x.num.natAbs x.den x.den_nz hx_nat
  have hq_irr : Irreducible q := by
    rw [irreducible_iff]
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · by_contra hneither
      rw [not_or] at hneither
      have ha0 : a ≠ 0 := fun ha ↦ hq_monic.ne_zero (by rw [hab, ha, zero_mul])
      have hb0 : b ≠ 0 := fun hb ↦ hq_monic.ne_zero (by rw [hab, hb, mul_zero])
      have ha_deg : 0 < a.natDegree :=
        Nat.pos_of_ne_zero fun h0 ↦
          hneither.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_iff_natDegree_eq ha0 |>.mpr h0))
      have hb_deg : 0 < b.natDegree :=
        Nat.pos_of_ne_zero fun h0 ↦
          hneither.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_iff_natDegree_eq hb0 |>.mpr h0))
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hq_deg]
      have ha1 : a.natDegree = 1 := by omega
      obtain ⟨c, hc⟩ := Polynomial.exists_root_of_natDegree_eq_one ha1
      exact hq_no_root c (by rw [hab, Polynomial.IsRoot, eval_mul, hc.eq_zero, zero_mul])
  have hdvd2 : 2 ∣ Nat.card q.Gal := by
    simpa [hq_deg] using Polynomial.Gal.prime_degree_dvd_card hq_irr (hq_deg ▸ Nat.prime_two)
  have hdvd_p : Nat.card (combined A).charpoly.Gal ∣ 2 := by
    simpa [Nat.factorial_two] using
      natCard_gal_charpoly_combined_dvd_factorial (Fintype.card_fin 3) hdet_ne
  have hcard_eq : Nat.card (combined A).charpoly.Gal = Nat.card q.Gal :=
    natCard_gal_eq_of_eq_X_sub_one_mul hchar (combined A).charpoly_monic.ne_zero
  refine ⟨hdet, Nat.dvd_antisymm hdvd_p ?_⟩
  rw [hcard_eq]
  exact hdvd2

/-- Concrete `Fin 3` rational example showing sharpness of
`Nat.card (combined A).charpoly.Gal ∣ 2!`: `A = [[1, 1, 0], [1, 2, 1], [0, 1, 2]]` has `A.det = 1`
and Galois group of cardinality `2`. -/
theorem natCard_gal_charpoly_combined_fin_three_eq_two :
    let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 1, 0], ![1, 2, 1], ![0, 1, 2]]
    A.det = 1 ∧ Nat.card (combined A).charpoly.Gal = 2 :=
  natCard_gal_fin_three_aux _ rfl

private lemma not_diagonalizable_zmod_two_aux (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hA : A = Matrix.of ![![0, 1], ![1, 1]]) :
    A.det ≠ 0 ∧
      ¬ ∃ (P : GL (Fin 2) (ZMod 2)) (d : Fin 2 → ZMod 2),
        combined A = (P : Matrix (Fin 2) (Fin 2) (ZMod 2)) * diagonal d * (P⁻¹ : Matrix _ _ _) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet : A.det = 1 := by
    rw [hA, det_fin_two]
    simp only [Matrix.of_apply, cons_val_zero, cons_val_one, mul_one, zero_sub]
    rfl
  have hdet_ne : A.det ≠ 0 := by rw [hdet]; exact one_ne_zero
  refine ⟨hdet_ne, ?_⟩
  rintro ⟨P, d, hconj⟩
  have hchar_A : (combined A).charpoly = (X - 1) * (X - 1) := by
    have hval : (A 0 0 * A 1 1 + A 0 1 * A 1 0) / A.det = 1 := by
      rw [hdet, hA]
      simp
    simpa [hval] using charpoly_combined_fin_two hdet_ne
  have hspec_conj : ∀ r : ZMod 2,
      (combined A).charpoly.IsRoot r ↔ (diagonal d).charpoly.IsRoot r := by
    intro r
    rw [hconj, charpoly_units_conj P (diagonal d)]
  have hd : d = 1 := by
    ext i
    have hroot : (diagonal d).charpoly.IsRoot (d i) := by
      rw [charpoly_diagonal, Polynomial.IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hrootA := (hspec_conj (d i)).mpr hroot
    rw [hchar_A, Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_one, mul_eq_zero,
      sub_eq_zero] at hrootA
    exact hrootA.elim id id
  have hdiag1 : diagonal d = 1 := by
    rw [hd]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hdiag1, mul_one, ← Matrix.coe_units_inv, ← GeneralLinearGroup.coe_mul,
    mul_inv_cancel, GeneralLinearGroup.coe_one] at hconj
  have h00 := congrFun (congrFun hconj 0) 0
  rw [combined_fin_two hdet_ne, hdet] at h00
  simp [hA] at h00

/-- Sharpness example for `(2 : K) ≠ 0` in `combined_fin_two_eq_conj_diagonal`: over `ZMod 2`,
the invertible matrix `[[0, 1], [1, 1]]` has `A.det ≠ 0` yet `combined A` is not conjugate to any
diagonal matrix over `ZMod 2`. -/
theorem not_diagonalizable_combined_fin_two_zmod_two :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 1]]
    A.det ≠ 0 ∧
      ¬ ∃ (P : GL (Fin 2) (ZMod 2)) (d : Fin 2 → ZMod 2),
        combined A = (P : Matrix (Fin 2) (Fin 2) (ZMod 2)) * diagonal d * (P⁻¹ : Matrix _ _ _) :=
  not_diagonalizable_zmod_two_aux _ rfl

end SpectralWitnesses

end PaperLib.Matrix
