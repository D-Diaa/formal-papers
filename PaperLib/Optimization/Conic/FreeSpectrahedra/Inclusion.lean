/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.FreeSpectrahedra.Basic
public import PaperLib.Geometry.Convex.Polar

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Inclusion Constants of Free Spectrahedra and the Matrix Diamond Lower Bound

This module develops inclusion constants for monic and non-monic free spectrahedra as well as
maximal matrix convex sets (`PaperLib.Optimization.FreeSpectrahedra.maxMatrixConvex`), proves the
non-monic to monic reduction for pencils containing the origin in their level-one interior, and
establishes the Passer–Shalit–Solel quarter-circle lower bound for the free matrix diamond:

1. **Inclusion constant sets and maximal matrix convex sets**:
   `PaperLib.Optimization.FreeSpectrahedra.inclusionConstants`,
   `PaperLib.Optimization.FreeSpectrahedra.nonmonicInclusionConstants`,
   `PaperLib.Optimization.FreeSpectrahedra.maxConvexInclusionConstants`,
   `PaperLib.Optimization.FreeSpectrahedra.matrixCubeInclusionConstants`,
   `PaperLib.Optimization.FreeSpectrahedra.nonmonicMatrixCubeInclusionConstants`, and
   `PaperLib.Optimization.FreeSpectrahedra.matrixDiamondInclusionConstants`, together with `_def`
   and `@[grind =]` membership characterizations, polar/maximality bridge lemmas, and exact
   identifications for the matrix cube and matrix diamond.
2. **Non-monic vs. monic reduction**:
   `PaperLib.Optimization.FreeSpectrahedra.nonmonicInclusionConstants_subset_inclusionConstants`,
   `PaperLib.Optimization.FreeSpectrahedra.inclusionConstants_subset_nonmonicInclusionConstants`,
   `PaperLib.Optimization.FreeSpectrahedra.nonmonicInclusionConstants_eq_inclusionConstants`, and
   `PaperLib.Optimization.FreeSpectrahedra.nonmonicMatrixCubeInclusionConstants_eq` (reducing
   general Hermitian non-monic pairs `(B₀, B)` to monic pencils via spectral compression on the
   support of `B₀`).
3. **Passer–Shalit–Solel quarter-circle lower bound**:
   `PaperLib.Optimization.FreeSpectrahedra.quarterCircle_subset_matrixDiamondInclusionConstants`.

## Main declarations

- `PaperLib.Optimization.FreeSpectrahedra.inclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.inclusionConstants_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_inclusionConstants_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.zero_mem_inclusionConstants`.
- `PaperLib.Optimization.FreeSpectrahedra.nonmonicInclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.nonmonicInclusionConstants_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_nonmonicInclusionConstants_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.zero_mem_nonmonicInclusionConstants`.
- `PaperLib.Optimization.FreeSpectrahedra.maxConvexInclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.maxConvexInclusionConstants_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_maxConvexInclusionConstants_iff`,
  `PaperLib.Optimization.FreeSpectrahedra.zero_mem_maxConvexInclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_maxMatrixConvex_iff_oneSidedPolar`,
  `PaperLib.Optimization.FreeSpectrahedra.maxConvexInclusionConstants_subset_inclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixCubeInclusionConstants_eq_maxConvex`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixDiamondInclusionConstants_eq_maxConvex`.
- `PaperLib.Optimization.FreeSpectrahedra.matrixCubeInclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixCubeInclusionConstants_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_matrixCubeInclusionConstants_iff`.
- `PaperLib.Optimization.FreeSpectrahedra.nonmonicMatrixCubeInclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.nonmonicMatrixCubeInclusionConstants_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_nonmonicMatrixCubeInclusionConstants_iff`.
- `PaperLib.Optimization.FreeSpectrahedra.matrixDiamondInclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.matrixDiamondInclusionConstants_def`,
  `PaperLib.Optimization.FreeSpectrahedra.mem_matrixDiamondInclusionConstants_iff`.
- `PaperLib.Optimization.FreeSpectrahedra.nonmonicInclusionConstants_subset_inclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.inclusionConstants_subset_nonmonicInclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.nonmonicInclusionConstants_eq_inclusionConstants`,
  `PaperLib.Optimization.FreeSpectrahedra.nonmonicMatrixCubeInclusionConstants_eq`.
- `PaperLib.Optimization.FreeSpectrahedra.quarterCircle_subset_matrixDiamondInclusionConstants`.
-/

public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace PaperLib.Optimization.FreeSpectrahedra

/-! ### Private matrix and Kronecker helpers -/

private lemma sub_kronecker {α β γ δ : Type*} [Ring α] (A B : Matrix β γ α)
    (C : Matrix δ δ α) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨p, q⟩ ⟨r, t⟩; simp [Matrix.kroneckerMap_apply, sub_mul]

private lemma kronecker_sub {α β γ δ : Type*} [Ring α] (A : Matrix β β α)
    (B C : Matrix γ δ α) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨p, q⟩ ⟨r, t⟩; simp [Matrix.kroneckerMap_apply, mul_sub]

private lemma sum_kronecker {ι α β γ : Type*} [Semiring α]
    (s : Finset ι) (f : ι → Matrix β β α) (C : Matrix γ γ α) :
    (∑ i ∈ s, f i) ⊗ₖ C = ∑ i ∈ s, f i ⊗ₖ C := by
  induction s using Finset.cons_induction with
  | empty => ext ⟨p, q⟩ ⟨r, t⟩; simp [Matrix.kroneckerMap_apply]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_kronecker, ih]

private lemma kronecker_sum {ι α β γ : Type*} [Semiring α]
    (A : Matrix β β α) (s : Finset ι) (g : ι → Matrix γ γ α) :
    A ⊗ₖ (∑ i ∈ s, g i) = ∑ i ∈ s, A ⊗ₖ g i := by
  induction s using Finset.cons_induction with
  | empty => ext ⟨p, q⟩ ⟨r, t⟩; simp [Matrix.kroneckerMap_apply]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.kronecker_add, ih]

private lemma posSemidef_kronecker_one_fin_one_iff {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) :
    (M ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h ↦ (Matrix.posSemidef_iff_dotProduct_mulVec).2 ⟨hM, fun v ↦ ?_⟩,
    fun h ↦ h.kronecker Matrix.PosSemidef.one⟩
  let w : Fin d × Fin 1 → ℂ := fun p ↦ v p.1
  have hquad : star w ⬝ᵥ (M ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).mulVec w =
      star v ⬝ᵥ M.mulVec v := by
    simp [w, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  exact hquad ▸ h.dotProduct_mulVec_nonneg w

private lemma posSemidef_sub_smul_of_single_mem {g d : ℕ}
    {S : Set (Fin g → Matrix (Fin 1) (Fin 1) ℂ)}
    {B₀ : Matrix (Fin d) (Fin d) ℂ} {B : Fin g → Matrix (Fin d) (Fin d) ℂ}
    (hB₀ : B₀.IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (hsub : S ⊆ nonmonicFreeSpectrahedron B₀ B 1)
    {i : Fin g} {c : ℝ} (hc : (c • EuclideanSpace.single i (1 : ℝ)) ∈ levelOneSet S) :
    (B₀ - (c : ℂ) • B i).PosSemidef := by
  have hmem := hsub hc
  rw [mem_nonmonicFreeSpectrahedron_iff] at hmem
  have hsum : (∑ j : Fin g, B j ⊗ₖ levelOneVec (c • EuclideanSpace.single i (1 : ℝ)) j) =
      ((c : ℂ) • B i) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [levelOneVec_apply, Matrix.kronecker_smul, Matrix.smul_kronecker]
    · intro j _ hj; simp [levelOneVec_apply, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have heq : B₀ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      ∑ j, B j ⊗ₖ levelOneVec (c • EuclideanSpace.single i (1 : ℝ)) j =
      (B₀ - (c : ℂ) • B i) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hsum, sub_kronecker]
  have hherm : (B₀ - (c : ℂ) • B i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hB₀.eq, (hB i).eq]
  exact (posSemidef_kronecker_one_fin_one_iff hherm).mp (heq ▸ hmem.2)

private lemma kronecker_conj_nonmonic_pencil {d g n : ℕ}
    (K M : Matrix (Fin d) (Fin d) ℂ) (B : Fin g → Matrix (Fin d) (Fin d) ℂ)
    (X : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    (K ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, B i ⊗ₖ X i) *
        (K ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
      (K * M * Kᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) -
        ∑ i, (K * B i * Kᴴ) ⊗ₖ X i := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-! ### Inclusion constant sets and maximal matrix convex sets -/

section Definitions

/-- Monic inclusion constant set `Δ_A(g, d)` of all `s ∈ [0, 1]^g` such that every Hermitian
`d × d` tuple `B` with `freeSpectrahedron A 1 ⊆ freeSpectrahedron B 1` satisfies
`entrywiseSmul s '' freeSpectrahedron A n ⊆ freeSpectrahedron B n` for all `n`. -/
@[expose] def inclusionConstants {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (d : ℕ) : Set (Fin g → ℝ) :=
  {s | (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ (B : Fin g → Matrix (Fin d) (Fin d) ℂ), (∀ i, (B i).IsHermitian) →
      freeSpectrahedron A 1 ⊆ freeSpectrahedron B 1 →
      ∀ n : ℕ, entrywiseSmul s '' freeSpectrahedron A n ⊆ freeSpectrahedron B n}

/-- Definitional equality for `inclusionConstants`. -/
lemma inclusionConstants_def {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (d : ℕ) :
    inclusionConstants A d = {s | (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B : Fin g → Matrix (Fin d) (Fin d) ℂ), (∀ i, (B i).IsHermitian) →
        freeSpectrahedron A 1 ⊆ freeSpectrahedron B 1 →
        ∀ n : ℕ, entrywiseSmul s '' freeSpectrahedron A n ⊆ freeSpectrahedron B n} := rfl

/-- Membership characterization for `inclusionConstants`. -/
@[grind =]
lemma mem_inclusionConstants_iff {g : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Fin g → Matrix ι ι ℂ} {d : ℕ} {s : Fin g → ℝ} :
    s ∈ inclusionConstants A d ↔ (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B : Fin g → Matrix (Fin d) (Fin d) ℂ), (∀ i, (B i).IsHermitian) →
        freeSpectrahedron A 1 ⊆ freeSpectrahedron B 1 →
        ∀ n : ℕ, entrywiseSmul s '' freeSpectrahedron A n ⊆ freeSpectrahedron B n := .rfl

/-- The zero vector belongs to `inclusionConstants A d`. -/
lemma zero_mem_inclusionConstants {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (d : ℕ) : (0 : Fin g → ℝ) ∈ inclusionConstants A d := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun B _ _ n Y ⟨X, _, hY⟩ ↦ ?_⟩
  rw [← hY, zero_entrywiseSmul]; exact zero_mem_freeSpectrahedron B n

/-- Non-monic inclusion constant set `Δ̂_A(g, d)` quantifying over all Hermitian `(B₀, B)` of
size `d × d` with `freeSpectrahedron A 1 ⊆ nonmonicFreeSpectrahedron B₀ B 1`. -/
@[expose] def nonmonicInclusionConstants {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (d : ℕ) : Set (Fin g → ℝ) :=
  {s | (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ (B₀ : Matrix (Fin d) (Fin d) ℂ) (B : Fin g → Matrix (Fin d) (Fin d) ℂ),
      B₀.IsHermitian → (∀ i, (B i).IsHermitian) →
      freeSpectrahedron A 1 ⊆ nonmonicFreeSpectrahedron B₀ B 1 →
      ∀ n : ℕ, entrywiseSmul s '' freeSpectrahedron A n ⊆ nonmonicFreeSpectrahedron B₀ B n}

/-- Definitional equality for `nonmonicInclusionConstants`. -/
lemma nonmonicInclusionConstants_def {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (d : ℕ) :
    nonmonicInclusionConstants A d = {s | (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B₀ : Matrix (Fin d) (Fin d) ℂ) (B : Fin g → Matrix (Fin d) (Fin d) ℂ),
        B₀.IsHermitian → (∀ i, (B i).IsHermitian) →
        freeSpectrahedron A 1 ⊆ nonmonicFreeSpectrahedron B₀ B 1 →
        ∀ n : ℕ, entrywiseSmul s '' freeSpectrahedron A n ⊆ nonmonicFreeSpectrahedron B₀ B n} :=
  rfl

/-- Membership characterization for `nonmonicInclusionConstants`. -/
@[grind =]
lemma mem_nonmonicInclusionConstants_iff {g : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Fin g → Matrix ι ι ℂ} {d : ℕ} {s : Fin g → ℝ} :
    s ∈ nonmonicInclusionConstants A d ↔ (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B₀ : Matrix (Fin d) (Fin d) ℂ) (B : Fin g → Matrix (Fin d) (Fin d) ℂ),
        B₀.IsHermitian → (∀ i, (B i).IsHermitian) →
        freeSpectrahedron A 1 ⊆ nonmonicFreeSpectrahedron B₀ B 1 →
        ∀ n : ℕ, entrywiseSmul s '' freeSpectrahedron A n ⊆ nonmonicFreeSpectrahedron B₀ B n :=
  .rfl

/-- The zero vector belongs to `nonmonicInclusionConstants A d`. -/
lemma zero_mem_nonmonicInclusionConstants {g : ℕ} {ι : Type*} [DecidableEq ι]
    (A : Fin g → Matrix ι ι ℂ) (d : ℕ) :
    (0 : Fin g → ℝ) ∈ nonmonicInclusionConstants A d := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun B₀ B hB₀ _ hsub n Y ⟨X, _, hY⟩ ↦ ?_⟩
  rw [← hY, zero_entrywiseSmul]
  have h01 := hsub (zero_mem_freeSpectrahedron A 1)
  rw [mem_nonmonicFreeSpectrahedron_iff] at h01 ⊢
  have hB₀_psd : B₀.PosSemidef :=
    (posSemidef_kronecker_one_fin_one_iff hB₀).mp (by simpa using h01.2)
  refine ⟨fun _ ↦ Matrix.isHermitian_zero, ?_⟩
  simpa using hB₀_psd.kronecker (Matrix.PosSemidef.one (n := Fin n))

/-- Inclusion constant set for the maximal matrix convex set `maxMatrixConvex C`. -/
@[expose] def maxConvexInclusionConstants {g : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin g))) (d : ℕ) : Set (Fin g → ℝ) :=
  {s | (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ (B : Fin g → Matrix (Fin d) (Fin d) ℂ), (∀ i, (B i).IsHermitian) →
      C ⊆ levelOneSet (freeSpectrahedron B 1) →
      ∀ n : ℕ, entrywiseSmul s '' maxMatrixConvex C n ⊆ freeSpectrahedron B n}

/-- Definitional equality for `maxConvexInclusionConstants`. -/
lemma maxConvexInclusionConstants_def {g : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin g))) (d : ℕ) :
    maxConvexInclusionConstants C d = {s | (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B : Fin g → Matrix (Fin d) (Fin d) ℂ), (∀ i, (B i).IsHermitian) →
        C ⊆ levelOneSet (freeSpectrahedron B 1) →
        ∀ n : ℕ, entrywiseSmul s '' maxMatrixConvex C n ⊆ freeSpectrahedron B n} := rfl

/-- Membership characterization for `maxConvexInclusionConstants`. -/
@[grind =]
lemma mem_maxConvexInclusionConstants_iff {g : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin g))} {d : ℕ} {s : Fin g → ℝ} :
    s ∈ maxConvexInclusionConstants C d ↔ (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B : Fin g → Matrix (Fin d) (Fin d) ℂ), (∀ i, (B i).IsHermitian) →
        C ⊆ levelOneSet (freeSpectrahedron B 1) →
        ∀ n : ℕ, entrywiseSmul s '' maxMatrixConvex C n ⊆ freeSpectrahedron B n := .rfl

/-- The zero vector belongs to `maxConvexInclusionConstants C d`. -/
lemma zero_mem_maxConvexInclusionConstants {g : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin g))) (d : ℕ) :
    (0 : Fin g → ℝ) ∈ maxConvexInclusionConstants C d := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun B _ _ n Y ⟨X, _, hY⟩ ↦ ?_⟩
  rw [← hY, zero_entrywiseSmul]; exact zero_mem_freeSpectrahedron B n

/-- Monic inclusion constants for the `g`-variable free matrix cube. -/
@[expose] def matrixCubeInclusionConstants (g d : ℕ) : Set (Fin g → ℝ) :=
  inclusionConstants (matrixCubePencil g) d

/-- Definitional equality for `matrixCubeInclusionConstants`. -/
lemma matrixCubeInclusionConstants_def (g d : ℕ) :
    matrixCubeInclusionConstants g d = inclusionConstants (matrixCubePencil g) d := rfl

/-- Membership characterization for `matrixCubeInclusionConstants`. -/
@[grind =]
lemma mem_matrixCubeInclusionConstants_iff {g d : ℕ} {s : Fin g → ℝ} :
    s ∈ matrixCubeInclusionConstants g d ↔ (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B : Fin g → Matrix (Fin d) (Fin d) ℂ), (∀ i, (B i).IsHermitian) →
        matrixCube g 1 ⊆ freeSpectrahedron B 1 →
        ∀ n : ℕ, entrywiseSmul s '' matrixCube g n ⊆ freeSpectrahedron B n := by
  simp [matrixCubeInclusionConstants_def, inclusionConstants_def, matrixCube_eq_freeSpectrahedron]

/-- Non-monic inclusion constants for the `g`-variable free matrix cube. -/
@[expose] def nonmonicMatrixCubeInclusionConstants (g d : ℕ) : Set (Fin g → ℝ) :=
  nonmonicInclusionConstants (matrixCubePencil g) d

/-- Definitional equality for `nonmonicMatrixCubeInclusionConstants`. -/
lemma nonmonicMatrixCubeInclusionConstants_def (g d : ℕ) :
    nonmonicMatrixCubeInclusionConstants g d = nonmonicInclusionConstants (matrixCubePencil g) d :=
  rfl

/-- Membership characterization for `nonmonicMatrixCubeInclusionConstants`. -/
@[grind =]
lemma mem_nonmonicMatrixCubeInclusionConstants_iff {g d : ℕ} {s : Fin g → ℝ} :
    s ∈ nonmonicMatrixCubeInclusionConstants g d ↔ (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B₀ : Matrix (Fin d) (Fin d) ℂ) (B : Fin g → Matrix (Fin d) (Fin d) ℂ),
        B₀.IsHermitian → (∀ i, (B i).IsHermitian) →
        matrixCube g 1 ⊆ nonmonicFreeSpectrahedron B₀ B 1 →
        ∀ n : ℕ, entrywiseSmul s '' matrixCube g n ⊆ nonmonicFreeSpectrahedron B₀ B n := by
  simp [nonmonicMatrixCubeInclusionConstants_def, nonmonicInclusionConstants_def,
    matrixCube_eq_freeSpectrahedron]

/-- Monic inclusion constants for the `g`-variable free matrix diamond. -/
@[expose] def matrixDiamondInclusionConstants (g d : ℕ) : Set (Fin g → ℝ) :=
  inclusionConstants (matrixDiamondPencil g) d

/-- Definitional equality for `matrixDiamondInclusionConstants`. -/
lemma matrixDiamondInclusionConstants_def (g d : ℕ) :
    matrixDiamondInclusionConstants g d = inclusionConstants (matrixDiamondPencil g) d := rfl

/-- Membership characterization for `matrixDiamondInclusionConstants`. -/
@[grind =]
lemma mem_matrixDiamondInclusionConstants_iff {g d : ℕ} {s : Fin g → ℝ} :
    s ∈ matrixDiamondInclusionConstants g d ↔ (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (B : Fin g → Matrix (Fin d) (Fin d) ℂ), (∀ i, (B i).IsHermitian) →
        matrixDiamond g 1 ⊆ freeSpectrahedron B 1 →
        ∀ n : ℕ, entrywiseSmul s '' matrixDiamond g n ⊆ freeSpectrahedron B n := by
  simp [matrixDiamondInclusionConstants_def, inclusionConstants_def,
    matrixDiamond_eq_freeSpectrahedron]

/-- For a set `C` containing the origin, membership in `maxMatrixConvex C n` is
governed by the one-sided polar `InnerProductSpace.oneSidedPolar C`. -/
theorem mem_maxMatrixConvex_iff_oneSidedPolar {g n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin g))} (h0 : (0 : EuclideanSpace ℝ (Fin g)) ∈ C)
    {X : Fin g → Matrix (Fin n) (Fin n) ℂ} :
    X ∈ maxMatrixConvex C n ↔ (∀ i, (X i).IsHermitian) ∧
      ∀ y ∈ InnerProductSpace.oneSidedPolar C,
        (1 - ∑ i, ((y i : ℝ) : ℂ) • X i).PosSemidef := by
  rw [mem_maxMatrixConvex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h u c hc ↦ ?_⟩
  · simpa using h y 1 fun x hx ↦ by
      rw [real_inner_comm]; exact InnerProductSpace.mem_oneSidedPolar.mp hy x hx
  · have hscale : ∀ t : ℝ, 0 < t →
        t • (1 - ∑ i, (((t⁻¹ • u) i : ℝ) : ℂ) • X i) =
          t • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((u i : ℝ) : ℂ) • X i := fun t ht ↦ by
      rw [smul_sub, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext p q
      simp only [Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_inv]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul]
    have hc0 : 0 ≤ c := by simpa using hc 0 h0
    rcases hc0.eq_or_lt with rfl | hc_pos
    · have htend : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ •
          (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i, ((u i : ℝ) : ℂ) • X i) Filter.atTop
          (nhds ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
            ∑ i, ((u i : ℝ) : ℂ) • X i)) := by
        have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simp_rw [← one_div]
        exact (hlim.smul tendsto_const_nhds).sub tendsto_const_nhds
      refine (isClosed_setOfPred_posSemidef (n := Fin n)).mem_of_tendsto htend
        (Filter.Eventually.of_forall fun k ↦ ?_)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hmem : (((k : ℝ) + 1) • u) ∈ InnerProductSpace.oneSidedPolar C := by
        rw [InnerProductSpace.mem_oneSidedPolar]
        intro x hx; rw [real_inner_smul_right, real_inner_comm]
        exact (mul_nonpos_of_nonneg_of_nonpos hk_pos.le (hc x hx)).trans zero_le_one
      have hpsd := (h _ hmem).smul (inv_pos.mpr hk_pos).le
      have hinv_mem : ((((k : ℝ) + 1)⁻¹)⁻¹ • u) = (((k : ℝ) + 1) • u) := by rw [inv_inv]
      rw [← hinv_mem] at hpsd
      rwa [hscale _ (inv_pos.mpr hk_pos)] at hpsd
    · have hmem : (c⁻¹ • u) ∈ InnerProductSpace.oneSidedPolar C := by
        rw [InnerProductSpace.mem_oneSidedPolar]
        intro x hx; rw [real_inner_smul_right, real_inner_comm]
        exact (inv_mul_le_one₀ hc_pos).mpr (hc x hx)
      exact hscale c hc_pos ▸ (h _ hmem).smul hc_pos.le

/-- Inclusion constants of `maxMatrixConvex (levelOneSet (freeSpectrahedron A 1))`
are contained in `inclusionConstants A d` for any Hermitian tuple `A`. -/
theorem maxConvexInclusionConstants_subset_inclusionConstants {g : ℕ} {ι : Type*}
    [Finite ι] [DecidableEq ι] {A : Fin g → Matrix ι ι ℂ}
    (hA : ∀ i, (A i).IsHermitian) (d : ℕ) :
    maxConvexInclusionConstants (levelOneSet (freeSpectrahedron A 1)) d ⊆
      inclusionConstants A d := by
  intro s hs
  rw [mem_maxConvexInclusionConstants_iff] at hs
  rw [mem_inclusionConstants_iff]
  refine ⟨hs.1, fun B hB hsub n Y ⟨X, hX, hY⟩ ↦ ?_⟩
  have hmax : X ∈ maxMatrixConvex (levelOneSet (freeSpectrahedron A 1)) n :=
    freeSpectrahedron_subset_maxMatrixConvex hA Set.Subset.rfl n hX
  exact hY ▸ hs.2 B hB (fun x hx ↦ hsub hx) n ⟨X, hmax, rfl⟩

private lemma subset_freeSpectrahedron_fin_one_iff {g d : ℕ}
    {S : Set (Fin g → Matrix (Fin 1) (Fin 1) ℂ)}
    (hSherm : ∀ X ∈ S, ∀ i, (X i).IsHermitian)
    {B : Fin g → Matrix (Fin d) (Fin d) ℂ} :
    S ⊆ freeSpectrahedron B 1 ↔ levelOneSet S ⊆ levelOneSet (freeSpectrahedron B 1) := by
  refine ⟨fun h x hx ↦ h hx, fun h X hX ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin g) := WithLp.toLp 2 fun i ↦ (X i 0 0).re
  have hx_eq : levelOneVec x = X := by
    ext i a b; fin_cases a; fin_cases b
    have him : (X i 0 0).im = 0 := by
      have hH := congr_fun₂ (hSherm X hX i).eq 0 0
      simpa [Complex.star_def, Complex.conj_eq_iff_im] using hH
    simp [x, levelOneVec_apply, Complex.ext_iff, him]
  exact hx_eq ▸ h (by rwa [mem_levelOneSet_iff, hx_eq])

/-- The monic inclusion constants of the free matrix cube coincide with the inclusion constants
of the maximal matrix convex set over its level-one slice. -/
theorem matrixCubeInclusionConstants_eq_maxConvex (g d : ℕ) :
    matrixCubeInclusionConstants g d =
      maxConvexInclusionConstants (levelOneSet (matrixCube g 1)) d := by
  have hmax_eq : ∀ n : ℕ, maxMatrixConvex (levelOneSet (matrixCube g 1)) n = matrixCube g n := by
    intro n; ext X
    refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
    · rw [mem_maxMatrixConvex_iff] at hX
      rw [mem_matrixCube_iff]
      refine ⟨hX.1, fun j ↦ ⟨?_, ?_⟩⟩
      · have h1 := hX.2 (EuclideanSpace.single j (1 : ℝ)) 1 fun x hx ↦ by
          rw [mem_matrixCube_fin_one_iff] at hx
          simpa [PiLp.inner_apply, PiLp.ofLp_single] using (abs_le.mp (hx j)).2
        simpa [PiLp.ofLp_single] using h1
      · have h2 := hX.2 (-EuclideanSpace.single j (1 : ℝ)) 1 fun x hx ↦ by
          rw [mem_matrixCube_fin_one_iff] at hx
          simpa [PiLp.inner_apply, PiLp.ofLp_single] using neg_le.mp (abs_le.mp (hx j)).1
        simpa [PiLp.ofLp_single, sub_neg_eq_add] using h2
    · rw [matrixCube_eq_freeSpectrahedron] at hX ⊢
      refine freeSpectrahedron_subset_maxMatrixConvex (fun i ↦ ?_) (fun x hx ↦ ?_) n hX
      · rw [matrixCubePencil_apply, Matrix.isHermitian_diagonal_iff]
        rintro (j | j) <;> simp [IsSelfAdjoint]; split_ifs <;> simp
      · simpa [matrixCube_eq_freeSpectrahedron] using hx
  ext s
  rw [mem_matrixCubeInclusionConstants_iff, mem_maxConvexInclusionConstants_iff]
  simp_rw [hmax_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun B _ ↦ ?_
  rw [subset_freeSpectrahedron_fin_one_iff (fun X hX ↦ (mem_matrixCube_iff.mp hX).1)]

/-- The monic inclusion constants of the free matrix diamond coincide with the inclusion constants
of the maximal matrix convex set over its level-one slice. -/
theorem matrixDiamondInclusionConstants_eq_maxConvex (g d : ℕ) :
    matrixDiamondInclusionConstants g d =
      maxConvexInclusionConstants (levelOneSet (matrixDiamond g 1)) d := by
  have hmax_eq : ∀ n : ℕ,
      maxMatrixConvex (levelOneSet (matrixDiamond g 1)) n = matrixDiamond g n := by
    intro n; ext X
    refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
    · rw [mem_maxMatrixConvex_iff] at hX
      rw [mem_matrixDiamond_iff]
      refine ⟨hX.1, fun ε ↦ ?_⟩
      let u : EuclideanSpace ℝ (Fin g) := WithLp.toLp 2 fun i ↦ if ε i then (1 : ℝ) else -1
      have hu := hX.2 u 1 fun x hx ↦ by
        rw [mem_matrixDiamond_fin_one_iff] at hx
        simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact (Finset.sum_le_sum fun i _ ↦ by
          cases ε i <;> simp [mul_comm, neg_le_abs, le_abs_self]).trans hx
      simpa [u] using hu
    · rw [matrixDiamond_eq_freeSpectrahedron] at hX ⊢
      refine freeSpectrahedron_subset_maxMatrixConvex (fun i ↦ ?_) (fun x hx ↦ ?_) n hX
      · rw [matrixDiamondPencil_apply, Matrix.isHermitian_diagonal_iff]
        intro ε; simp [IsSelfAdjoint]; split_ifs <;> simp
      · simpa [matrixDiamond_eq_freeSpectrahedron] using hx
  ext s
  rw [mem_matrixDiamondInclusionConstants_iff, mem_maxConvexInclusionConstants_iff]
  simp_rw [hmax_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun B _ ↦ ?_
  rw [subset_freeSpectrahedron_fin_one_iff (fun X hX ↦ (mem_matrixDiamond_iff.mp hX).1)]

end Definitions

/-! ### Non-monic vs. monic reduction -/

section NonmonicReduction

private lemma eq_zero_of_diagonal_add_smul_posSemidef {d : ℕ} {lam : Fin d → ℝ}
    {M : Matrix (Fin d) (Fin d) ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsub : (Matrix.diagonal (fun j ↦ (lam j : ℂ)) - (δ : ℂ) • M).PosSemidef)
    (hadd : (Matrix.diagonal (fun j ↦ (lam j : ℂ)) + (δ : ℂ) • M).PosSemidef)
    {j k : Fin d} (hj : lam j = 0) : M j k = 0 := by
  have hjj : M j j = 0 := by
    have h1 := hsub.diag_nonneg (i := j)
    have h2 := hadd.diag_nonneg (i := j)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, hj, Complex.ofReal_zero, zero_sub, zero_add] at h1 h2
    rw [Complex.le_def] at h1 h2
    simp only [Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h1 h2
    exact Complex.ext ((mul_eq_zero.mp (by linarith)).resolve_left hδ.ne')
      ((mul_eq_zero.mp h2.2.symm).resolve_left hδ.ne')
  by_cases hkj : k = j
  · subst hkj; exact hjj
  · let P₂ : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun j ↦ (lam j : ℂ)) + (δ : ℂ) • M
    have hP₂_jj : P₂ j j = 0 := by simp [P₂, hj, hjj]
    have hP₂_jk : P₂ j k = (δ : ℂ) * M j k := by simp [P₂, Ne.symm hkj]
    have hP₂_kj : P₂ k j = star (P₂ j k) := by
      simpa [P₂] using congr_fun₂ hadd.isHermitian.eq.symm k j
    have hP₂_kk_nonneg := hadd.diag_nonneg (i := k)
    let r : ℝ := (P₂ k k).re
    have hr_nonneg : 0 ≤ r := (Complex.le_def.mp hP₂_kk_nonneg).1
    have hP₂_kk : P₂ k k = (r : ℂ) :=
      Complex.ext rfl (Complex.le_def.mp hP₂_kk_nonneg).2.symm
    let t : ℝ := (r + 1)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by linarith)
    let z : ℂ := -(t : ℂ) * star (P₂ j k)
    let v : Fin d → ℂ := Pi.single j (1 : ℂ) + Pi.single k z
    have hv := hadd.dotProduct_mulVec_nonneg v
    have hmulVec : ∀ a : Fin d, P₂.mulVec v a = P₂ a j + P₂ a k * z := fun a ↦ by
      simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have hquad : star v ⬝ᵥ P₂.mulVec v =
        ((t * Complex.normSq (P₂ j k) * (t * r - 2) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, v, Pi.add_apply, star_add, Pi.single_apply,
        apply_ite star, star_one, star_zero, add_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmulVec,
        hP₂_jj, hP₂_kj, hP₂_kk, zero_add]
      have hns : star (P₂ j k) * P₂ j k = (Complex.normSq (P₂ j k) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hstar_t : star (-(t : ℂ)) = -(t : ℂ) := by
        rw [star_neg, Complex.star_def, Complex.conj_ofReal]
      calc P₂ j k * z + star z * (star (P₂ j k) + (r : ℂ) * z)
          = ((t ^ 2 * r - 2 * t : ℝ) : ℂ) * (star (P₂ j k) * P₂ j k) := by
              simp only [z, star_mul, hstar_t, star_star]; push_cast; ring
        _ = ((t * Complex.normSq (P₂ j k) * (t * r - 2) : ℝ) : ℂ) := by
              rw [hns]; push_cast; ring
    rw [hquad, Complex.zero_le_real] at hv
    have htr : t * r < 1 := by
      rw [show t * r = r / (r + 1) from by simp [t, div_eq_inv_mul], div_lt_one (by linarith)]
      linarith
    have hnorm_nonpos : Complex.normSq (P₂ j k) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hprod : 0 < t * Complex.normSq (P₂ j k) := mul_pos ht_pos hpos
      nlinarith
    have hP₂_zero : P₂ j k = 0 :=
      Complex.normSq_eq_zero.mp (le_antisymm hnorm_nonpos (Complex.normSq_nonneg _))
    rw [hP₂_jk] at hP₂_zero
    exact (mul_eq_zero.mp hP₂_zero).resolve_left (Complex.ofReal_ne_zero.mpr hδ.ne')

private lemma nonmonicFreeSpectrahedron_eq_of_spectral_compression {g d : ℕ}
    {B₀ : Matrix (Fin d) (Fin d) ℂ} {B : Fin g → Matrix (Fin d) (Fin d) ℂ}
    (hB₀ : B₀.PosSemidef) (hB_herm : ∀ i, (B i).IsHermitian)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hB_pm : ∀ i : Fin g, (B₀ - (δ : ℂ) • B i).PosSemidef ∧ (B₀ + (δ : ℂ) • B i).PosSemidef) :
    ∃ C : Fin g → Matrix (Fin d) (Fin d) ℂ, (∀ i, (C i).IsHermitian) ∧
      ∀ n : ℕ, nonmonicFreeSpectrahedron B₀ B n = freeSpectrahedron C n := by
  let U : Matrix (Fin d) (Fin d) ℂ := hB₀.isHermitian.eigenvectorUnitary
  let lam : Fin d → ℝ := hB₀.isHermitian.eigenvalues
  have hlam : ∀ j, 0 ≤ lam j := hB₀.eigenvalues_nonneg
  have hUU : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hB₀.isHermitian.eigenvectorUnitary.2
  have hUHU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hB₀.isHermitian.eigenvectorUnitary.2
  let L : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ (lam j : ℂ)
  have hspec : B₀ = U * L * Uᴴ := by
    have hst := hB₀.isHermitian.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at hst
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun j ↦ if lam j = 0 then 0 else ((Real.sqrt (lam j))⁻¹ : ℂ)
  let S : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun j ↦ ((Real.sqrt (lam j) : ℝ) : ℂ)
  let P : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun j ↦ if lam j = 0 then 0 else (1 : ℂ)
  have hDS : D * S = P := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hj : lam j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hlam j) (Ne.symm hj))))
  have hSD : S * D = P := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    by_cases hj : lam j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hlam j) (Ne.symm hj))))
  have hSS : S * S = L := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam j)]
  have hPP : P * P = P := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; by_cases hj : lam j = 0 <;> simp [hj]
  have hD_herm : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro j; by_cases hj : lam j = 0 <;> simp [hj, IsSelfAdjoint]
  have hS_herm : S.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro j; simp [IsSelfAdjoint]
  have h_one_sub_P_psd : (1 - U * P * Uᴴ).PosSemidef := by
    have hdiag_psd : (1 - P).PosSemidef := by
      have heq : (1 - P) =
          Matrix.diagonal fun j ↦ ((if lam j = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        ext j k; by_cases hjk : j = k
        · subst hjk; by_cases hj : lam j = 0 <;> simp [P, hj]
        · simp [P, hjk]
      rw [heq, Matrix.posSemidef_diagonal_iff]
      intro j; rw [Complex.zero_le_real]; split_ifs <;> norm_num
    have heq : 1 - U * P * Uᴴ = U * (1 - P) * Uᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    exact heq ▸ hdiag_psd.mul_mul_conjTranspose_same U
  have hUHU_mul : ∀ X : Matrix (Fin d) (Fin d) ℂ, Uᴴ * (U * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hUHU, Matrix.one_mul]
  have hM_support : ∀ i : Fin g,
      P * (Uᴴ * B i * U) = Uᴴ * B i * U ∧ (Uᴴ * B i * U) * P = Uᴴ * B i * U := by
    intro i
    let M : Matrix (Fin d) (Fin d) ℂ := Uᴴ * B i * U
    have hM_eq : Uᴴ * (B i * U) = M := by dsimp only [M]; rw [← Matrix.mul_assoc]
    have hM_herm : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (hB_herm i).eq, hM_eq]
    have hM_sub : (L - (δ : ℂ) • M).PosSemidef := by
      have heq : Uᴴ * (B₀ - (δ : ℂ) • B i) * (Uᴴ)ᴴ = L - (δ : ℂ) • M := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, hspec]
        simp only [Matrix.mul_assoc, hUHU_mul, hUHU, Matrix.mul_one]; rw [hM_eq]
      exact heq ▸ (hB_pm i).1.mul_mul_conjTranspose_same Uᴴ
    have hM_add : (L + (δ : ℂ) • M).PosSemidef := by
      have heq : Uᴴ * (B₀ + (δ : ℂ) • B i) * (Uᴴ)ᴴ = L + (δ : ℂ) • M := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, hspec]
        simp only [Matrix.mul_assoc, hUHU_mul, hUHU, Matrix.mul_one]; rw [hM_eq]
      exact heq ▸ (hB_pm i).2.mul_mul_conjTranspose_same Uᴴ
    have hzero : ∀ j k : Fin d, lam j = 0 → M j k = 0 :=
      fun j k hj ↦ eq_zero_of_diagonal_add_smul_posSemidef hδ_pos hM_sub hM_add hj
    refine ⟨?_, ?_⟩
    · change P * M = M; ext j k; rw [Matrix.diagonal_mul]
      by_cases hj : lam j = 0 <;> simp [hj, hzero j k]
    · change M * P = M; ext j k; rw [Matrix.mul_diagonal]
      by_cases hk : lam k = 0
      · have hjk : M j k = 0 := by
          simpa [hzero k j hk] using (congr_fun₂ hM_herm.eq j k).symm
        simp [hk, hjk]
      · simp [hk]
  let C : Fin g → Matrix (Fin d) (Fin d) ℂ := fun i ↦ U * D * Uᴴ * B i * U * D * Uᴴ
  have hC_herm : ∀ i, (C i).IsHermitian := fun i ↦ by
    rw [Matrix.IsHermitian]
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_herm.eq, (hB_herm i).eq, Matrix.mul_assoc]
  let R : Matrix (Fin d) (Fin d) ℂ := U * S * Uᴴ
  let K : Matrix (Fin d) (Fin d) ℂ := U * D * Uᴴ
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hS_herm.eq, Matrix.mul_assoc]
  have hK_herm : K.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_herm.eq, Matrix.mul_assoc]
  have hRR : R * R = B₀ := by
    calc R * R = U * (S * (S * Uᴴ)) := by simp only [R, Matrix.mul_assoc, hUHU_mul]
      _ = U * (S * S) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = B₀ := by rw [hSS, hspec]
  have hKB₀K : K * B₀ * K = U * P * Uᴴ := by
    calc K * B₀ * K = U * (D * (S * (S * (D * Uᴴ)))) := by
          rw [hspec, ← hSS]; simp only [K, Matrix.mul_assoc, hUHU_mul]
      _ = U * (D * S) * (S * D) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (P * P) * Uᴴ := by rw [hDS, hSD]; simp only [Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hPP]
  have hRCR : ∀ i, R * C i * R = B i := fun i ↦ by
    obtain ⟨hPM, hMP⟩ := hM_support i
    calc R * C i * R = U * ((S * D) * (Uᴴ * B i * U) * (D * S)) * Uᴴ := by
          simp only [R, C, Matrix.mul_assoc, hUHU_mul]
      _ = U * (P * (Uᴴ * B i * U) * P) * Uᴴ := by rw [hDS, hSD]
      _ = (U * Uᴴ) * B i * (U * Uᴴ) := by rw [hPM, hMP]; simp only [Matrix.mul_assoc]
      _ = B i := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  refine ⟨C, hC_herm, fun m ↦ ?_⟩
  ext X; rw [mem_nonmonicFreeSpectrahedron_iff, mem_freeSpectrahedron_iff]
  refine and_congr_right fun _ ↦ ⟨fun hpsd ↦ ?_, fun hpsd ↦ ?_⟩
  · have hconj := kronecker_conj_nonmonic_pencil K B₀ B X
    rw [hK_herm.eq, hKB₀K] at hconj
    have hKC : ∀ i, K * B i * K = C i := fun i ↦ by simp only [K, C, Matrix.mul_assoc]
    simp_rw [hKC] at hconj
    have hpsd_conj := hpsd.mul_mul_conjTranspose_same (K ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
    rw [hconj] at hpsd_conj
    have hsplit : (1 : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) - ∑ i, C i ⊗ₖ X i =
        (1 - U * P * Uᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
          ((U * P * Uᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) - ∑ i, C i ⊗ₖ X i) := by
      rw [sub_kronecker, Matrix.one_kronecker_one, sub_add_sub_cancel]
    rw [hsplit]
    exact (h_one_sub_P_psd.kronecker Matrix.PosSemidef.one).add hpsd_conj
  · have hconj := kronecker_conj_nonmonic_pencil R 1 C X
    rw [hR_herm.eq, Matrix.mul_one, hRR] at hconj
    simp_rw [hRCR] at hconj
    rw [← Matrix.one_kronecker_one] at hpsd
    exact hconj ▸ hpsd.mul_mul_conjTranspose_same (R ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))

/-- Non-monic inclusion constants are always contained in monic inclusion constants
(by specializing the constant term `B₀` to `1`). -/
theorem nonmonicInclusionConstants_subset_inclusionConstants {g : ℕ} {ι : Type*}
    [DecidableEq ι] (A : Fin g → Matrix ι ι ℂ) (d : ℕ) :
    nonmonicInclusionConstants A d ⊆ inclusionConstants A d := by
  intro s hs
  rw [mem_nonmonicInclusionConstants_iff] at hs
  rw [mem_inclusionConstants_iff]
  refine ⟨hs.1, fun B hB hsub n ↦ ?_⟩
  rw [freeSpectrahedron_def] at hsub ⊢
  exact hs.2 1 B Matrix.isHermitian_one hB hsub n

/-- **Non-monic to monic inclusion reduction**: if `A` is Hermitian and
`0 ∈ interior (levelOneSet (freeSpectrahedron A 1))`, then every monic inclusion constant is also
a non-monic inclusion constant. -/
theorem inclusionConstants_subset_nonmonicInclusionConstants {g : ℕ} {ι : Type*}
    [DecidableEq ι] {A : Fin g → Matrix ι ι ℂ}
    (hA : ∀ i, (A i).IsHermitian)
    (h0 : (0 : EuclideanSpace ℝ (Fin g)) ∈ interior (levelOneSet (freeSpectrahedron A 1)))
    (d : ℕ) :
    inclusionConstants A d ⊆ nonmonicInclusionConstants A d := by
  intro s hs
  have hA' := hA
  rw [mem_inclusionConstants_iff] at hs
  rw [mem_nonmonicInclusionConstants_iff]
  refine ⟨hs.1, fun B₀ B hB₀_herm hB_herm hsub n ↦ ?_⟩
  have hB₀ : B₀.PosSemidef := by
    have h01 := hsub (zero_mem_freeSpectrahedron A 1)
    rw [mem_nonmonicFreeSpectrahedron_iff] at h01
    exact (posSemidef_kronecker_one_fin_one_iff hB₀_herm).mp (by simpa using h01.2)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hmem_pm : ∀ (i : Fin g) (c : ℝ), |c| < r →
      (c • EuclideanSpace.single i (1 : ℝ)) ∈ levelOneSet (freeSpectrahedron A 1) := by
    intro i c hc; refine hr_ball ?_
    rwa [mem_ball_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have hB_pm : ∀ i : Fin g,
      (B₀ - (δ : ℂ) • B i).PosSemidef ∧ (B₀ + (δ : ℂ) • B i).PosSemidef := fun i ↦ by
    have h1 := posSemidef_sub_smul_of_single_mem hB₀_herm hB_herm hsub
      (hmem_pm i δ (by rw [abs_of_pos hδ_pos]; dsimp only [δ]; linarith))
    have h2 := posSemidef_sub_smul_of_single_mem hB₀_herm hB_herm hsub
      (hmem_pm i (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; dsimp only [δ]; linarith))
    rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at h2
    exact ⟨h1, h2⟩
  obtain ⟨C, hC_herm, h_eq⟩ :=
    nonmonicFreeSpectrahedron_eq_of_spectral_compression hB₀ hB_herm hδ_pos hB_pm
  rw [h_eq n]
  exact hs.2 C hC_herm (h_eq 1 ▸ hsub) n

/-- **Non-monic to monic inclusion equality**: for any Hermitian pencil `A` with
`0 ∈ interior (levelOneSet (freeSpectrahedron A 1))`,
`nonmonicInclusionConstants A d = inclusionConstants A d`. -/
theorem nonmonicInclusionConstants_eq_inclusionConstants {g : ℕ} {ι : Type*}
    [DecidableEq ι] {A : Fin g → Matrix ι ι ℂ}
    (hA : ∀ i, (A i).IsHermitian)
    (h0 : (0 : EuclideanSpace ℝ (Fin g)) ∈ interior (levelOneSet (freeSpectrahedron A 1)))
    (d : ℕ) :
    nonmonicInclusionConstants A d = inclusionConstants A d :=
  Set.Subset.antisymm
    (nonmonicInclusionConstants_subset_inclusionConstants A d)
    (inclusionConstants_subset_nonmonicInclusionConstants hA h0 d)

/-- Equality of non-monic and monic inclusion constants for the free matrix cube. -/
theorem nonmonicMatrixCubeInclusionConstants_eq (g d : ℕ) :
    nonmonicMatrixCubeInclusionConstants g d = matrixCubeInclusionConstants g d := by
  rw [nonmonicMatrixCubeInclusionConstants_def, matrixCubeInclusionConstants_def]
  refine nonmonicInclusionConstants_eq_inclusionConstants (fun i ↦ ?_) ?_ d
  · rw [matrixCubePencil_apply, Matrix.isHermitian_diagonal_iff]
    rintro (j | j) <;> simp [IsSelfAdjoint]; split_ifs <;> simp
  · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin g)) 1 ⊆
        levelOneSet (freeSpectrahedron (matrixCubePencil g) 1) := by
      intro x hx
      rw [← matrixCube_eq_freeSpectrahedron, mem_matrixCube_fin_one_iff]
      intro i; rw [mem_ball_zero_iff] at hx
      exact (PiLp.norm_apply_le x i).trans hx.le
    exact interior_mono hball (mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds 0 zero_lt_one))

end NonmonicReduction

/-! ### Passer–Shalit–Solel quarter-circle lower bound -/

section QuarterCircleLowerBound

private lemma posSemidef_one_sub_sq_of_one_sub_of_one_add {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian)
    (h1 : (1 - M).PosSemidef) (h2 : (1 + M).PosSemidef) :
    (1 - M * M).PosSemidef := by
  have h1H : (1 - M)ᴴ = 1 - M := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM.eq]
  have h2H : (1 + M)ᴴ = 1 + M := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hM.eq]
  have hid : ((1 - M) * (1 + M) * (1 - M)ᴴ) + ((1 + M) * (1 - M) * (1 + M)ᴴ) =
      (2 : ℝ) • (1 - M * M) := by
    rw [h1H, h2H]
    have hring : (1 - M) * (1 + M) * (1 - M) + (1 + M) * (1 - M) * (1 + M) =
        (1 - M * M) + (1 - M * M) := by noncomm_ring
    rw [hring, ← two_smul ℝ (1 - M * M)]
  have hsum : ((2 : ℝ) • (1 - M * M)).PosSemidef := by
    rw [← hid]
    exact (h2.mul_mul_conjTranspose_same (1 - M)).add (h1.mul_mul_conjTranspose_same (1 + M))
  have hfinal : (2⁻¹ : ℝ) • ((2 : ℝ) • (1 - M * M)) = 1 - M * M := by
    rw [smul_smul]; norm_num
  exact hfinal ▸ hsum.smul (by norm_num)

private lemma sum_bool_sign_mul (g : ℕ) (i j : Fin g) :
    (∑ ε : Fin g → Bool, (if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) =
      if i = j then ((2 ^ g : ℕ) : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hterm : ∀ ε : Fin g → Bool,
        (if ε i then (1 : ℂ) else -1) * (if ε i then (1 : ℂ) else -1) = 1 :=
      fun ε ↦ by cases ε i <;> norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hij, ↓reduceIte]
    let e : (Fin g → Bool) ≃ (Fin g → Bool) :=
      { toFun := fun ε k ↦ if k = i then !(ε i) else ε k
        invFun := fun ε k ↦ if k = i then !(ε i) else ε k
        left_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    let S : ℂ := ∑ ε : Fin g → Bool,
      (if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)
    have hS : S = -S := by
      change (∑ ε : Fin g → Bool,
        (if ε i then (1 : ℂ) else -1) * (if ε j then (1 : ℂ) else -1)) = -S
      rw [← Equiv.sum_comp e, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have he_i : e ε i = !(ε i) := by simp [e]
      have he_j : e ε j = ε j := by simp [e, Ne.symm hij]
      rw [he_i, he_j]; cases ε i <;> cases ε j <;> norm_num
    have h2 : (2 : ℂ) * S = 0 := by
      have hadd : S + S = 0 := (congrArg (S + ·) hS).trans (add_neg_cancel S)
      rwa [← two_mul] at hadd
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma posSemidef_one_sub_sum_sq_of_mem_matrixDiamond {g n : ℕ}
    {X : Fin g → Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ matrixDiamond g n) :
    (1 - ∑ i, X i * X i).PosSemidef := by
  rw [mem_matrixDiamond_iff] at hX
  rcases hX with ⟨hXherm, hXε⟩
  let sign : Bool → ℂ := fun b ↦ if b then 1 else -1
  have hY_sq : ∀ ε : Fin g → Bool,
      (1 - (∑ i, sign (ε i) • X i) * (∑ i, sign (ε i) • X i)).PosSemidef := by
    intro ε
    let Y : Matrix (Fin n) (Fin n) ℂ := ∑ i, sign (ε i) • X i
    have hY_herm : Y.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_smul, (hXherm i).eq]; cases ε i <;> simp [sign]
    have h2 : (1 + Y).PosSemidef := by
      have hneg : (1 - ∑ i, sign (!(ε i)) • X i).PosSemidef := hXε (fun i ↦ !(ε i))
      have heq : (1 - ∑ i, sign (!(ε i)) • X i) = 1 + Y := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; cases ε i <;> simp [sign, neg_smul]
      exact heq ▸ hneg
    exact posSemidef_one_sub_sq_of_one_sub_of_one_add hY_herm (hXε ε) h2
  have hsum_psd : (∑ ε : Fin g → Bool,
      (1 - (∑ i, sign (ε i) • X i) * (∑ i, sign (ε i) • X i))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun ε _ ↦ hY_sq ε
  have hsum_eq : (∑ ε : Fin g → Bool,
      (1 - (∑ i, sign (ε i) • X i) * (∑ i, sign (ε i) • X i))) =
      ((2 ^ g : ℕ) : ℝ) • (1 - ∑ i, X i * X i) := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ _ε : Fin g → Bool, (1 : Matrix (Fin n) (Fin n) ℂ)) =
        ((2 ^ g : ℕ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    have h2 : (∑ ε : Fin g → Bool, (∑ i, sign (ε i) • X i) * (∑ j, sign (ε j) • X j)) =
        ((2 ^ g : ℕ) : ℝ) • (∑ i, X i * X i) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
      have hswap : (∑ i : Fin g, ∑ ε : Fin g → Bool, ∑ j : Fin g,
          (sign (ε i) * sign (ε j)) • (X i * X j)) =
          ∑ i : Fin g, ∑ j : Fin g,
            (∑ ε : Fin g → Bool, sign (ε i) * sign (ε j)) • (X i * X j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul (s := Finset.univ)).symm
      rw [hswap]
      have hdiag : (∑ i : Fin g, ∑ j : Fin g,
          (∑ ε : Fin g → Bool, sign (ε i) * sign (ε j)) • (X i * X j)) =
          ∑ i : Fin g, ((2 ^ g : ℕ) : ℂ) • (X i * X i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · dsimp only [sign]; rw [sum_bool_sign_mul]; simp
        · intro j _ hij; dsimp only [sign]; rw [sum_bool_sign_mul]; simp [hij.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdiag, ← Finset.smul_sum]; ext p q; simp [Complex.real_smul]
    rw [h1, h2, smul_sub]
  rw [hsum_eq] at hsum_psd
  have hpos : (0 : ℝ) < ((2 ^ g : ℕ) : ℝ) := by positivity
  have hfinal : (((2 ^ g : ℕ) : ℝ)⁻¹) • (((2 ^ g : ℕ) : ℝ) • (1 - ∑ i, X i * X i)) =
      1 - ∑ i, X i * X i := by
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  exact hfinal ▸ hsum_psd.smul (inv_pos.mpr hpos).le

/-- **Passer–Shalit–Solel Quarter-Circle Lower Bound**: the nonnegative Euclidean quarter-circle
`quarterCircle g` is contained in `matrixDiamondInclusionConstants g d` for every
dimension `d`. -/
theorem quarterCircle_subset_matrixDiamondInclusionConstants (g d : ℕ) :
    quarterCircle g ⊆ matrixDiamondInclusionConstants g d := by
  intro s hs
  rw [mem_quarterCircle_iff] at hs
  rw [mem_matrixDiamondInclusionConstants_iff]
  refine ⟨hs.1, fun B hB hsub n Y ⟨X, hX, hY⟩ ↦ ?_⟩
  rw [← hY, mem_freeSpectrahedron_iff]
  have hXherm : ∀ i, (X i).IsHermitian := (mem_matrixDiamond_iff.mp hX).1
  refine ⟨isHermitian_entrywiseSmul s hXherm, ?_⟩
  have hsub' : matrixDiamond g 1 ⊆ nonmonicFreeSpectrahedron 1 B 1 := by
    simpa [freeSpectrahedron_def] using hsub
  have hB_sq : ∀ i : Fin g, (1 - B i * B i).PosSemidef := fun i ↦ by
    have hmem_pm : ∀ c : ℝ, |c| ≤ 1 →
        (c • EuclideanSpace.single i (1 : ℝ)) ∈ levelOneSet (matrixDiamond g 1) := by
      intro c hc; rw [mem_matrixDiamond_fin_one_iff]
      have hsum : (∑ j : Fin g, |(c • EuclideanSpace.single i (1 : ℝ)) j|) = |c| := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hsum.le.trans hc
    have h1 : (1 - B i).PosSemidef := by
      have h := posSemidef_sub_smul_of_single_mem Matrix.isHermitian_one hB hsub'
        (hmem_pm 1 (by norm_num))
      rwa [Complex.ofReal_one, one_smul] at h
    have h2 : (1 + B i).PosSemidef := by
      have h := posSemidef_sub_smul_of_single_mem Matrix.isHermitian_one hB hsub'
        (hmem_pm (-1) (by norm_num))
      have h2_eq : (1 : Matrix (Fin d) (Fin d) ℂ) - ((-1 : ℝ) : ℂ) • B i = 1 + B i := by
        ext p q; simp
      exact h2_eq ▸ h
    exact posSemidef_one_sub_sq_of_one_sub_of_one_add (hB i) h1 h2
  have hB_sum_psd : (1 - ∑ i, ((s i ^ 2 : ℝ) : ℂ) • (B i * B i)).PosSemidef := by
    have hdecomp : (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, ((s i ^ 2 : ℝ) : ℂ) • (B i * B i) =
        (1 - ∑ i, s i ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          ∑ i, (s i ^ 2) • (1 - B i * B i) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]; rw [← Finset.sum_smul]
      ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rw [hdecomp]
    have hsum_terms : (∑ i : Fin g, (s i ^ 2) • (1 - B i * B i)).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hB_sq i).smul (sq_nonneg (s i))
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hs.2)).add hsum_terms
  have hX_sum_psd : (1 - ∑ i, X i * X i).PosSemidef :=
    posSemidef_one_sub_sum_sq_of_mem_matrixDiamond hX
  let I_d : Matrix (Fin d) (Fin d) ℂ := 1
  let I_n : Matrix (Fin n) (Fin n) ℂ := 1
  let Z : Fin g → Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ :=
    fun i ↦ (s i : ℂ) • (B i ⊗ₖ I_n) - I_d ⊗ₖ X i
  have hZ_psd : (∑ i, (Z i)ᴴ * Z i).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ Matrix.posSemidef_conjTranspose_mul_self (Z i)
  have htotal_psd : ((2 : ℝ) •
      ((1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ) -
        ∑ i, B i ⊗ₖ entrywiseSmul s X i)).PosSemidef := by
    have hid : (2 : ℝ) • ((1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ) -
          ∑ i, B i ⊗ₖ entrywiseSmul s X i) =
        (∑ i, (Z i)ᴴ * Z i) +
          (I_d - ∑ i, ((s i ^ 2 : ℝ) : ℂ) • (B i * B i)) ⊗ₖ I_n +
          I_d ⊗ₖ (I_n - ∑ i, X i * X i) := by
      have hterm : ∀ i : Fin g, (Z i)ᴴ * Z i =
          (((s i ^ 2 : ℝ) : ℂ) • (B i * B i)) ⊗ₖ I_n -
            (2 : ℂ) • (B i ⊗ₖ entrywiseSmul s X i) +
            I_d ⊗ₖ (X i * X i) := fun i ↦ by
        have hZH : (Z i)ᴴ = Z i := by
          simp only [Z, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_kronecker, Complex.star_def, Complex.conj_ofReal,
            (hB i).eq, (hXherm i).eq, I_d, I_n, Matrix.conjTranspose_one]
        have h11 : ((s i : ℂ) • (B i ⊗ₖ I_n)) * ((s i : ℂ) • (B i ⊗ₖ I_n)) =
            (((s i ^ 2 : ℝ) : ℂ) • (B i * B i)) ⊗ₖ I_n := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, ← Complex.ofReal_mul, ← sq, Matrix.smul_kronecker]
        have h12 : ((s i : ℂ) • (B i ⊗ₖ I_n)) * (I_d ⊗ₖ X i) =
            B i ⊗ₖ entrywiseSmul s X i := by
          rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            ← Matrix.kronecker_smul, entrywiseSmul_apply]
        have h21 : (I_d ⊗ₖ X i) * ((s i : ℂ) • (B i ⊗ₖ I_n)) =
            B i ⊗ₖ entrywiseSmul s X i := by
          rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            ← Matrix.kronecker_smul, entrywiseSmul_apply]
        have h22 : (I_d ⊗ₖ X i) * (I_d ⊗ₖ X i) = I_d ⊗ₖ (X i * X i) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        rw [hZH]; dsimp only [Z]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h11, h12, h21, h22]
        ext p q
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
        ← sum_kronecker, ← kronecker_sum]
      rw [sub_kronecker, kronecker_sub, Matrix.one_kronecker_one]
      ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_ofNat, I_d, I_n]
      ring
    rw [hid]
    exact (hZ_psd.add (hB_sum_psd.kronecker Matrix.PosSemidef.one)).add
      (Matrix.PosSemidef.one.kronecker hX_sum_psd)
  have hfinal : (2⁻¹ : ℝ) • ((2 : ℝ) •
      ((1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ) -
        ∑ i, B i ⊗ₖ entrywiseSmul s X i)) =
      1 - ∑ i, B i ⊗ₖ entrywiseSmul s X i := by
    rw [smul_smul]; norm_num
  exact hfinal ▸ htotal_psd.smul (by norm_num)

end QuarterCircleLowerBound

end PaperLib.Optimization.FreeSpectrahedra
